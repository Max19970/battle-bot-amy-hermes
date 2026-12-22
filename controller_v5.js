// battle.training Season 3 ("Combined Arms") tactical controller — v5
// Classic JS: globalThis.controller = { draft(h), hello(h), tick(o) }
// v5: 3-MBT united fist + inferred-missile wolf-pack anti-kite + squad-wide blind-fire counter-push + strict armor angling + dynamic HP-sharing + wide concave.
// All numeric parameters are read from h.rules at runtime; supports nature, city, and bridge maps.

(function () {
  "use strict";

  const FP = 65536;
  const FP_SHIFT = 16;
  const FULL = 4096;
  const HALF = 2048;
  const MASK = 4095;
  const TWO_PI = Math.PI * 2;
  const FRONT_ARC = 682; // ~60 deg (FULL / 6)
  const REAR_ARC = 1365; // ~120 deg (FULL / 3)
  const INF = 0x3fffffff;

  // Engine-compatible fixed-point trig table
  const SIN = new Int32Array(FULL);
  for (let i = 0; i < FULL; i++) {
    SIN[i] = Math.round(Math.sin((i / FULL) * TWO_PI) * FP);
  }
  function fxSin(a) { return SIN[a & MASK]; }
  function fxCos(a) { return SIN[(a + 1024) & MASK]; }
  function fxMul(a, b) { return Math.trunc((a * b) / FP); }
  function fxDiv(a, b) { return b === 0 ? 0 : Math.trunc((a * FP) / b); }
  function fxClamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }
  function angNorm(a) { return a & MASK; }
  function angDiff(a, b) {
    let d = (b - a) & MASK;
    return d > HALF ? d - FULL : d;
  }
  function angleTo(ax, ay, bx, by) {
    if (ax === bx && ay === by) return 0;
    return Math.round((Math.atan2(by - ay, bx - ax) / TWO_PI) * FULL) & MASK;
  }
  function dist(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay); }
  function tileCenter(t) { return (t << FP_SHIFT) + (FP >> 1); }

  function segmentHitT(ax, ay, bx, by, cx, cy, r) {
    const dx = bx - ax, dy = by - ay;
    const fxx = ax - cx, fyy = ay - cy;
    const Dx = dx >> 8, Dy = dy >> 8, Fx = fxx >> 8, Fy = fyy >> 8, R = r >> 8;
    const A = Dx * Dx + Dy * Dy;
    if (A === 0) return Fx * Fx + Fy * Fy <= R * R ? 0 : null;
    const B = 2 * (Fx * Dx + Fy * Dy);
    const C = Fx * Fx + Fy * Fy - R * R;
    const disc = B * B - 4 * A * C;
    if (disc < 0) return null;
    const sq = Math.floor(Math.sqrt(disc));
    const t0 = (-B - sq) / (2 * A);
    const t = t0 < 0 ? (C <= 0 ? 0 : null) : (t0 <= 1 ? t0 : null);
    return t === null ? null : Math.round(t * FP);
  }

  // Exact engine DDA tile traversal
  function traceSegment(w, h, ox, oy, tx, ty, visit, corner) {
    let ix = ox >> FP_SHIFT, iy = oy >> FP_SHIFT;
    const ex = tx >> FP_SHIFT, ey = ty >> FP_SHIFT;
    const dx = tx - ox, dy = ty - oy;
    const sx = dx > 0 ? 1 : dx < 0 ? -1 : 0;
    const sy = dy > 0 ? 1 : dy < 0 ? -1 : 0;
    const tile = (x, y) => (x < 0 || y < 0 || x >= w || y >= h ? -1 : y * w + x);
    const nextT = (i, s, o, d) => {
      if (s === 0) return 2147483647;
      const b = (s > 0 ? i + 1 : i) << FP_SHIFT;
      return fxDiv(b - o, d);
    };
    let tMaxX = nextT(ix, sx, ox, dx);
    let tMaxY = nextT(iy, sy, oy, dy);
    const limit = Math.abs(ex - ix) + Math.abs(ey - iy) + 2;
    for (let n = 0; n < limit && (ix !== ex || iy !== ey); n++) {
      let t;
      if (tMaxX === tMaxY) {
        t = tMaxX;
        if (t > FP) break;
        if (corner && corner(tile(ix + sx, iy), tile(ix, iy + sy), t)) return t;
        ix += sx;
        iy += sy;
        tMaxX = nextT(ix, sx, ox, dx);
        tMaxY = nextT(iy, sy, oy, dy);
      } else if (tMaxX < tMaxY) {
        t = tMaxX;
        if (t > FP) break;
        ix += sx;
        tMaxX = nextT(ix, sx, ox, dx);
      } else {
        t = tMaxY;
        if (t > FP) break;
        iy += sy;
        tMaxY = nextT(iy, sy, oy, dy);
      }
      const out = Math.min(FP, tMaxX, tMaxY);
      if (visit(tile(ix, iy), t, out)) return t;
    }
    return -1;
  }

  // ---------- Per-match state (reset cleanly in hello()) ----------
  let rules, map, side, W, H, N;
  let terrain, heights, ground, fog, isUrban, family;
  let passGrid, moveCost, wallAdj;
  let mySpawn, enemySpawn, mySpawnTile, enemySpawnTile;
  let objMeta;
  let centreIdx, nearFlankIdx, farFlankIdx, centreOpensAt;
  let mySpawnField, enemySpawnField;
  let overlookSpots; // precomputed high-ground standoff firing positions overlooking Centre
  let highSpots, mineSpots, artyPosts;

  // Reused A* scratch buffers
  let aG, aPar, aStamp, aCurStamp, aHeap, aHeapF;

  // Dynamic tactical memory
  let unitMem; // Map<unitId, per-unit navigation, wing, blind-fire state>
  let enemyMem; // Map<enemyId, tracked contact info>
  let enemyRosterSeen; // Map<enemyId, kind> (permanent for budget accounting!)
  let enemyKindsSeen; // Map<kind, Set<id>>
  let focusTargetId;
  let centreAnchorId;
  let flankAnchorId;
  let brokenTiles;
  let lastSmokeTick, lastMineTick;
  let globalBlindFireTick, globalBlindFireFrom, globalBlindFireTarget, globalBlindFireIsMissile;
  let lastEnemyMissileFireEst, inferredEnemyMissile, lastMissileHitTick, lastMissileVictimPos;
  let kiteSweepIdx, kiteSweepTick, aStarCallsThisTick = 0;
  let pendingShells; // [{ targetId, dmg, arriveTick }] for zero-overkill focus fire!
  let lastSawArmedGroundTick;

  function passableTile(tx, ty) {
    if (tx < 0 || ty < 0 || tx >= W || ty >= H) return false;
    const i = ty * W + tx;
    return passGrid[i] === 1 && !brokenTiles.has(i);
  }

  function heightAt(x, y) {
    const tx = fxClamp(x >> FP_SHIFT, 0, W - 1);
    const ty = fxClamp(y >> FP_SHIFT, 0, H - 1);
    return heights[ty * W + tx];
  }

  function groundAt(x, y) {
    const tx = fxClamp(x >> FP_SHIFT, 0, W - 1);
    const ty = fxClamp(y >> FP_SHIFT, 0, H - 1);
    return ground[ty * W + tx];
  }

  function nearestPassable(tx0, ty0) {
    const cx = fxClamp(tx0, 0, W - 1), cy = fxClamp(ty0, 0, H - 1);
    if (passableTile(cx, cy)) return [cx, cy];
    for (let r = 1; r < 24; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
          const nx = cx + dx, ny = cy + dy;
          if (passableTile(nx, ny)) return [nx, ny];
        }
      }
    }
    return [cx, cy];
  }

  function clampPassable(x, y, searchR) {
    let px = fxClamp(Math.round(x), Math.round(1.5 * FP), (W << FP_SHIFT) - Math.round(1.5 * FP));
    let py = fxClamp(Math.round(y), Math.round(1.5 * FP), (H << FP_SHIFT) - Math.round(1.5 * FP));
    if (passableTile(px >> FP_SHIFT, py >> FP_SHIFT)) return [px, py];
    const tx0 = px >> FP_SHIFT, ty0 = py >> FP_SHIFT;
    const lim = searchR || 5;
    let best = null, bestD = Infinity;
    for (let r = 1; r <= lim; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
          const nx = tx0 + dx, ny = ty0 + dy;
          if (!passableTile(nx, ny)) continue;
          const wx = tileCenter(nx), wy = tileCenter(ny);
          const dd = dist(wx, wy, px, py);
          if (dd < bestD) { bestD = dd; best = [wx, wy]; }
        }
      }
      if (best) return best;
    }
    const np = nearestPassable(tx0, ty0);
    return [tileCenter(np[0]), tileCenter(np[1])];
  }

  function clampInsideObj(x, y, ob, maxFrac) {
    const maxR = ob.radius * maxFrac;
    const d = dist(ob.x, ob.y, x, y);
    let px = x, py = y;
    if (d > maxR && d > 1) {
      const s = maxR / d;
      px = Math.round(ob.x + (x - ob.x) * s);
      py = Math.round(ob.y + (y - ob.y) * s);
    }
    px = fxClamp(px, FP, (W - 1) * FP);
    py = fxClamp(py, FP, (H - 1) * FP);
    if (passableTile(px >> FP_SHIFT, py >> FP_SHIFT)) return [px, py];
    const tx0 = px >> FP_SHIFT, ty0 = py >> FP_SHIFT;
    let best = [tileCenter(ob.tx), tileCenter(ob.ty)];
    let bestD = Infinity;
    for (let r = 1; r <= 4; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
          const nx = tx0 + dx, ny = ty0 + dy;
          if (!passableTile(nx, ny)) continue;
          const wx = tileCenter(nx), wy = tileCenter(ny);
          if (dist(wx, wy, ob.x, ob.y) <= ob.radius * 0.85) {
            const dd = dist(wx, wy, px, py);
            if (dd < bestD) { bestD = dd; best = [wx, wy]; }
          }
        }
      }
      if (bestD < Infinity) break;
    }
    return best;
  }

  const DX8 = [1, -1, 0, 0, 1, 1, -1, -1];
  const DY8 = [0, 0, 1, -1, 1, -1, 1, -1];

  function buildFlowFieldExact(seeds) {
    const distArr = new Int32Array(N);
    distArr.fill(INF);
    const heapNode = new Int32Array(N * 2);
    const heapDist = new Int32Array(N * 2);
    let hLen = 0;

    function push(node, d) {
      let k = hLen++;
      heapNode[k] = node;
      heapDist[k] = d;
      while (k > 0) {
        const p = (k - 1) >> 1;
        if (heapDist[p] <= d) break;
        heapNode[k] = heapNode[p];
        heapDist[k] = heapDist[p];
        k = p;
      }
      heapNode[k] = node;
      heapDist[k] = d;
    }

    for (let s = 0; s < seeds.length; s++) {
      const idx = seeds[s];
      if (idx < 0 || idx >= N || !passGrid[idx]) continue;
      if (distArr[idx] === 0) continue;
      distArr[idx] = 0;
      push(idx, 0);
    }

    while (hLen > 0) {
      const u = heapNode[0];
      const du = heapDist[0];
      hLen--;
      if (hLen > 0) {
        const ln = heapNode[hLen];
        const ld = heapDist[hLen];
        let k = 0;
        while (true) {
          const l = (k << 1) + 1;
          if (l >= hLen) break;
          const r = l + 1;
          let m = l;
          if (r < hLen && heapDist[r] < heapDist[l]) m = r;
          if (ld <= heapDist[m]) break;
          heapNode[k] = heapNode[m];
          heapDist[k] = heapDist[m];
          k = m;
        }
        heapNode[k] = ln;
        heapDist[k] = ld;
      }
      if (du !== distArr[u]) continue;
      const ux = u % W;
      const uy = (u - ux) / W;
      const hu = ground[u];

      for (let d = 0; d < 8; d++) {
        const nx = ux + DX8[d];
        const ny = uy + DY8[d];
        if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
        const v = ny * W + nx;
        if (!passGrid[v]) continue;
        if (d >= 4) {
          if (!passGrid[uy * W + nx] || !passGrid[ny * W + ux]) continue;
        }
        let step = moveCost[v];
        if (d >= 4) step = (step * 141) / 100 | 0;
        const dh = hu - ground[v];
        if (dh > 0) step += dh > 18 ? 36 : dh * 2;
        const nd = du + step;
        if (nd < distArr[v]) {
          distArr[v] = nd;
          if (hLen < heapNode.length) push(v, nd);
        }
      }
    }
    return distArr;
  }

  function isWalkableLine(ax, ay, bx, by, avoidWallHug) {
    const startTx = ax >> FP_SHIFT, startTy = ay >> FP_SHIFT;
    if (!passableTile(startTx, startTy)) return false;
    let ok = true;
    traceSegment(
      W, H, ax, ay, bx, by,
      (tile) => {
        if (tile < 0 || passGrid[tile] === 0 || brokenTiles.has(tile)) {
          ok = false;
          return true;
        }
        if (avoidWallHug && wallAdj[tile] >= 2) {
          ok = false;
          return true;
        }
        return false;
      },
      (a, b) => {
        if (a < 0 || b < 0 || passGrid[a] === 0 || passGrid[b] === 0 || brokenTiles.has(a) || brokenTiles.has(b)) {
          ok = false;
          return true;
        }
        return false;
      }
    );
    return ok;
  }

  function flowWaypoint(u, field) {
    const tx0 = fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const ty0 = fxClamp(u.y >> FP_SHIFT, 0, H - 1);
    const startIdx = ty0 * W + tx0;
    if (field[startIdx] >= INF) return null;

    let cx = tx0, cy = ty0, cIdx = startIdx;
    let bestWp = [tileCenter(tx0), tileCenter(ty0)];

    for (let step = 0; step < 9; step++) {
      let nBest = -1, nBestD = field[cIdx];
      for (let d = 0; d < 8; d++) {
        const nx = cx + DX8[d], ny = cy + DY8[d];
        if (!passableTile(nx, ny)) continue;
        if (d >= 4 && (!passableTile(nx, cy) || !passableTile(cx, ny))) continue;
        const ni = ny * W + nx;
        const nd = field[ni];
        if (nd < nBestD) {
          nBestD = nd;
          nBest = ni;
        }
      }
      if (nBest < 0) break;
      cx = nBest % W;
      cy = (nBest - cx) / W;
      cIdx = nBest;
      const wx = tileCenter(cx), wy = tileCenter(cy);
      if (step === 0 || isWalkableLine(u.x, u.y, wx, wy, false)) {
        bestWp = [wx, wy];
      } else {
        break;
      }
      if (nBestD === 0) break;
    }
    return bestWp;
  }

  function localAStar(sx, sy, gx, gy, maxExp) {
    const sIdx = sy * W + sx;
    if (!passableTile(gx, gy)) {
      const np = nearestPassable(gx, gy);
      gx = np[0]; gy = np[1];
    }
    const targetIdx = gy * W + gx;
    if (sIdx === targetIdx) return null;

    aCurStamp++;
    if (aCurStamp >= 0x7ffffff0) {
      aStamp.fill(0);
      aCurStamp = 1;
    }
    const st = aCurStamp;
    let hLen = 0;

    function hPush(node, f) {
      let k = hLen++;
      aHeap[k] = node;
      aHeapF[k] = f;
      while (k > 0) {
        const p = (k - 1) >> 1;
        if (aHeapF[p] <= f) break;
        aHeap[k] = aHeap[p];
        aHeapF[k] = aHeapF[p];
        k = p;
      }
      aHeap[k] = node;
      aHeapF[k] = f;
    }

    function heur(x, y) {
      const dx = Math.abs(x - gx), dy = Math.abs(y - gy);
      return 14 * (dx > dy ? dx : dy) + 6 * (dx > dy ? dy : dx);
    }

    aStamp[sIdx] = st;
    aG[sIdx] = 0;
    aPar[sIdx] = -1;
    hPush(sIdx, heur(sx, sy));

    let bestNode = sIdx;
    let bestH = heur(sx, sy);
    let exp = 0;

    while (hLen > 0 && exp < maxExp) {
      const u = aHeap[0];
      hLen--;
      if (hLen > 0) {
        const ln = aHeap[hLen], lf = aHeapF[hLen];
        let k = 0;
        while (true) {
          const l = (k << 1) + 1;
          if (l >= hLen) break;
          const r = l + 1;
          let m = l;
          if (r < hLen && aHeapF[r] < aHeapF[l]) m = r;
          if (lf <= aHeapF[m]) break;
          aHeap[k] = aHeap[m];
          aHeapF[k] = aHeapF[m];
          k = m;
        }
        aHeap[k] = ln;
        aHeapF[k] = lf;
      }
      if (u === targetIdx) { bestNode = u; break; }
      exp++;
      const ux = u % W, uy = (u - ux) / W;
      const hu = heur(ux, uy);
      if (hu < bestH) { bestH = hu; bestNode = u; }
      const gu = aG[u];
      for (let d = 0; d < 8; d++) {
        const nx = ux + DX8[d], ny = uy + DY8[d];
        if (!passableTile(nx, ny)) continue;
        if (d >= 4 && (!passableTile(nx, uy) || !passableTile(ux, ny))) continue;
        const v = ny * W + nx;
        let step = moveCost[v];
        if (d >= 4) step = (step * 141) / 100 | 0;
        const ng = gu + step;
        if (aStamp[v] !== st || ng < aG[v]) {
          aStamp[v] = st;
          aG[v] = ng;
          aPar[v] = u;
          if (hLen < aHeap.length) hPush(v, ng + heur(nx, ny));
        }
      }
    }

    if (bestNode === sIdx) return null;
    const path = [];
    let cur = bestNode;
    while (cur !== -1 && cur !== sIdx) {
      path.push(cur);
      cur = aPar[cur];
    }
    path.reverse();
    return path;
  }

  // Exact LOS check matching engine's lineOfSightUrban + smoke
  function hasLOS(ox, oy, oh, tx, ty, th, maxRange, smokes, isAir) {
    const d = dist(ox, oy, tx, ty);
    if (d > maxRange) return false;
    if (smokes && smokes.length && (!isAir || rules.smokeBlocksAir)) {
      for (let i = 0; i < smokes.length; i++) {
        const sm = smokes[i];
        if (segmentHitT(ox, oy, tx, ty, sm.x, sm.y, sm.radius) !== null) return false;
      }
    }
    const forestFactor = rules.forestSensorFactor ?? Math.round(0.85 * FP);
    const fogFactor = rules.fogSensorFactor ?? (FP >> 1);
    let effRange = maxRange;
    let fogged = false;
    const oTile = fxClamp(oy >> FP_SHIFT, 0, H - 1) * W + fxClamp(ox >> FP_SHIFT, 0, W - 1);
    if (fog && fog[oTile] === 1) {
      fogged = true;
      effRange = fxMul(effRange, fogFactor);
      if (d > effRange) return false;
    }
    const h0 = heightAt(ox, oy) + oh;
    const h1 = heightAt(tx, ty) + th;
    const targetTile = fxClamp(ty >> FP_SHIFT, 0, H - 1) * W + fxClamp(tx >> FP_SHIFT, 0, W - 1);
    const lineFP = (t) => h0 * FP + (h1 - h0) * t;
    const above = (tile, t) => tile >= 0 && (terrain[tile] === 6 || heights[tile] * FP > lineFP(t));
    let blocked = false;
    traceSegment(
      W, H, ox, oy, tx, ty,
      (tile, tIn, tOut) => {
        if (tile < 0) { blocked = true; return true; }
        if (tile === targetTile) return false;
        const tt = terrain[tile];
        if (tt === 6 || heights[tile] * FP > Math.min(lineFP(tIn), lineFP(tOut))) {
          blocked = true;
          return true;
        }
        if (tt === 1) {
          effRange = fxMul(effRange, forestFactor);
          if (d > effRange) { blocked = true; return true; }
        }
        if (!fogged && fog && fog[tile] === 1) {
          fogged = true;
          effRange = fxMul(effRange, fogFactor);
          if (d > effRange) { blocked = true; return true; }
        }
        return false;
      },
      (a, b, t) => {
        if (a === targetTile || b === targetTile) return false;
        if (above(a, t) && above(b, t)) { blocked = true; return true; }
        return false;
      }
    );
    if (blocked) return false;
    if (terrain[targetTile] === 1) {
      effRange = fxMul(effRange, forestFactor);
      if (d > effRange) return false;
    }
    if (!fogged && fog && fog[targetTile] === 1) {
      effRange = fxMul(effRange, fogFactor);
      if (d > effRange) return false;
    }
    return true;
  }

  // Exact direct-fire ballistics from arbitrary position (ux, uy), supporting the full muzzle+hitbox envelope!
  function checkDirectBallisticsFrom(ux, uy, uId, spec, gun, aimX, aimY, tgt, ownUnits, extraFFPad) {
    const tgtSpec = rules.units[tgt.kind];
    if (tgtSpec.air && !gun.antiAir) {
      return { ok: false, reason: "no_aa" };
    }
    const ang = angleTo(ux, uy, aimX, aimY);
    const muzzleOff = spec.radius + Math.round(0.2 * FP);
    const sx = ux + fxMul(muzzleOff, fxCos(ang));
    const sy = uy + fxMul(muzzleOff, fxSin(ang));

    // Effective shell travel range with heightAdvantage (exactBallistics checks aimX/aimY!)
    let maxR = gun.maxRange;
    let hasHA = false;
    const ha = rules.heightAdvantage;
    if (ha) {
      const fx0 = rules.exactBallistics ? aimX : sx + fxMul(gun.maxRange, fxCos(ang));
      const fy0 = rules.exactBallistics ? aimY : sy + fxMul(gun.maxRange, fxSin(ang));
      const farH = groundAt(fxClamp(fx0, 0, (W << FP_SHIFT) - 1), fxClamp(fy0, 0, (H << FP_SHIFT) - 1));
      if (groundAt(ux, uy) - farH >= ha.minDelta) {
        maxR = fxMul(maxR, ha.rangeBonus);
        hasHA = true;
      }
    }
    // Shell spawns at muzzleOff and hits target hitbox (tgtSpec.radius + 0.15*FP)
    const hitEdgeReach = maxR + tgtSpec.radius - Math.round(0.08 * FP);
    const dCenter = dist(ux, uy, aimX, aimY);
    const dMuzzle = dist(sx, sy, aimX, aimY);
    if (dMuzzle < gun.minRange || dMuzzle > hitEdgeReach) {
      return { ok: false, reason: "range", maxR, maxCenterR: muzzleOff + hitEdgeReach, d: dCenter, dMuzzle, hasHA };
    }

    // Friendly fire check along shell path
    if (rules.friendlyFire && ownUnits) {
      const checkDist = Math.min(maxR, dMuzzle + 2.5 * FP);
      const ex = sx + fxMul(checkDist, fxCos(ang));
      const ey = sy + fxMul(checkDist, fxSin(ang));
      const shellSpd = Math.max(1, gun.shellSpeed);
      for (let i = 0; i < ownUnits.length; i++) {
        const f = ownUnits[i];
        if (!f.alive || f.id === uId) continue;
        const fs = rules.units[f.kind];
        if (fs.air && !gun.antiAir) continue;
        const pad = fs.radius + Math.round(0.42 * FP) + (extraFFPad || 0);
        const dF = dist(sx, sy, f.x, f.y);
        if (dF <= dMuzzle + 2.5 * FP) {
          if (segmentHitT(sx, sy, ex, ey, f.x, f.y, pad) !== null) {
            return { ok: false, reason: "ff", blocker: f, maxR, maxCenterR: muzzleOff + hitEdgeReach, d: dCenter, dMuzzle, hasHA };
          }
          if (f.speed !== 0) {
            const ticksToF = Math.min(20, Math.max(1, Math.round(dF / shellSpd)));
            const pfx = f.x + fxMul(f.speed * ticksToF, fxCos(f.heading));
            const pfy = f.y + fxMul(f.speed * ticksToF, fxSin(f.heading));
            if (segmentHitT(sx, sy, ex, ey, pfx, pfy, pad) !== null) {
              return { ok: false, reason: "ff", blocker: f, maxR, maxCenterR: muzzleOff + hitEdgeReach, d: dCenter, dMuzzle, hasHA };
            }
          }
        }
      }
    }

    // Exact terrain / building / ruin / 4-forest check
    const z0 = heightAt(ux, uy) + spec.eyeHeight;
    const z0Fx = z0 << FP_SHIFT;
    const cx = fxClamp(aimX, 0, (W << FP_SHIFT) - 1);
    const cy = fxClamp(aimY, 0, (H << FP_SHIFT) - 1);
    const zt = groundAt(cx, cy) + 3;
    const ztFx = zt << FP_SHIFT;
    const forestMax = rules.forestStopsShellsAfter ?? 4;

    const zAtFx = (t) => z0Fx + Math.trunc(((ztFx - z0Fx) * t) / FP);
    const wall = (tile, t) => tile >= 0 && (terrain[tile] === 6 || (heights[tile] << FP_SHIFT) > zAtFx(t));

    const startTx = sx >> FP_SHIFT, startTy = sy >> FP_SHIFT;
    if (startTx < 0 || startTy < 0 || startTx >= W || startTy >= H) return { ok: false, reason: "terrain" };
    const hereIdx = startTy * W + startTx;
    if (terrain[hereIdx] === 6 || (heights[hereIdx] << FP_SHIFT) > z0Fx) {
      return { ok: false, reason: "terrain", maxR, maxCenterR: muzzleOff + hitEdgeReach, d: dCenter, dMuzzle, hasHA };
    }

    const tgtTile = (cy >> FP_SHIFT) * W + (cx >> FP_SHIFT);
    let forestCount = 0;
    let blocked = false;
    traceSegment(
      W, H, sx, sy, cx, cy,
      (tile, tIn, tOut) => {
        if (tile < 0) { blocked = true; return true; }
        if (tile === tgtTile) return false;
        const tt = terrain[tile];
        if (tt === 6 || (heights[tile] << FP_SHIFT) > Math.min(zAtFx(tIn), zAtFx(tOut))) {
          blocked = true;
          return true;
        }
        if (tt === 1 && forestMax > 0) {
          forestCount++;
          if (forestCount >= forestMax) { blocked = true; return true; }
        }
        return false;
      },
      (a, b, t) => {
        if (a === tgtTile || b === tgtTile) return false;
        if (wall(a, t) && wall(b, t)) { blocked = true; return true; }
        return false;
      }
    );
    if (blocked) return { ok: false, reason: "terrain", maxR, maxCenterR: muzzleOff + hitEdgeReach, d: dCenter, dMuzzle, hasHA };

    if (!tgtSpec.air) {
      const hitBand = rules.urban?.hitBand ?? 4;
      if (ztFx > ((heightAt(tgt.x, tgt.y) + tgtSpec.eyeHeight + hitBand) << FP_SHIFT)) {
        return { ok: false, reason: "terrain", maxR, maxCenterR: muzzleOff + hitEdgeReach, d: dCenter, dMuzzle, hasHA };
      }
    }

    return { ok: true, reason: null, maxR, maxCenterR: muzzleOff + hitEdgeReach, d: dCenter, dMuzzle, ang, hasHA };
  }

  function checkDirectBallistics(u, spec, gun, aimX, aimY, tgt, ownUnits, extraFFPad) {
    return checkDirectBallisticsFrom(u.x, u.y, u.id, spec, gun, aimX, aimY, tgt, ownUnits, extraFFPad);
  }

  function checkArtilleryArc(u, spec, ix, iy) {
    if (!isUrban || !rules.urban?.arcApex) return true;
    const ap = rules.urban.arcApex;
    const d = dist(u.x, u.y, ix, iy);
    const apex = ap.base + ap.perTile * (d >> FP_SHIFT);
    const zs = groundAt(u.x, u.y) + spec.eyeHeight;
    const zt = groundAt(ix, iy);
    const zAt = (t) => zs + Math.trunc(((zt - zs) * t) / FP) + Math.trunc((4 * apex * fxMul(t, FP - t)) / FP);
    const targetTile = fxClamp(iy >> FP_SHIFT, 0, H - 1) * W + fxClamp(ix >> FP_SHIFT, 0, W - 1);
    const over = (tile, t) => tile >= 0 && tile !== targetTile && heights[tile] > zAt(t);
    const hitT = traceSegment(
      W, H, u.x, u.y, ix, iy,
      (tile, tIn, tOut) => tile >= 0 && tile !== targetTile && heights[tile] > Math.min(zAt(tIn), zAt(tOut)),
      (a, b, tc) => over(a, tc) && over(b, tc)
    );
    return hitT < 0;
  }

  function predictTarget(u, shellSpeed, c, memEntry) {
    if (!c.speed || shellSpeed <= 0) return [c.x, c.y];
    let leadScale = 1.0;
    if (memEntry && memEntry.prevHeading !== undefined) {
      const turn = Math.abs(angDiff(memEntry.prevHeading, c.heading));
      if (turn > 18) leadScale = 0.72;
      else if (turn > 8) leadScale = 0.88;
    }
    const vx = fxMul(c.speed, fxCos(c.heading)) * leadScale;
    const vy = fxMul(c.speed, fxSin(c.heading)) * leadScale;
    let px = c.x, py = c.y;
    for (let it = 0; it < 3; it++) {
      const d = dist(u.x, u.y, px, py);
      const t = Math.min(35, d / shellSpeed);
      px = Math.round(c.x + vx * t);
      py = Math.round(c.y + vy * t);
    }
    px = fxClamp(px, FP, (W << FP_SHIFT) - FP);
    py = fxClamp(py, FP, (H << FP_SHIFT) - FP);
    const ts = rules.units[c.kind];
    if (!ts.air && !passableTile(px >> FP_SHIFT, py >> FP_SHIFT)) {
      return [c.x, c.y];
    }
    return [px, py];
  }

  function expectedFacing(target, fromX, fromY) {
    const toShooter = angleTo(target.x, target.y, fromX, fromY);
    const rel = Math.abs(angDiff(target.heading, toShooter));
    return rel <= FRONT_ARC ? 0 : rel >= REAR_ARC ? 2 : 1;
  }

  function expectedDamage(gunDamage, target, fromX, fromY) {
    const ts = rules.units[target.kind];
    let raw = gunDamage;
    if (ts.damageTaken !== undefined) raw = Math.round((raw * ts.damageTaken) / FP);
    const facing = expectedFacing(target, fromX, fromY);
    return Math.max(1, raw - ts.armor[facing]);
  }

  // Predictive collision guard: checks terrain, corners, enemies, AND both current & planned positions of friendlies!
  function wouldBlockAt(u, spec, nx, ny, ownUnits, contacts, plannedPos, padExtra) {
    const pad = padExtra || 3500;
    if (nx < spec.radius || ny < spec.radius || nx >= (W << FP_SHIFT) - spec.radius || ny >= (H << FP_SHIFT) - spec.radius) {
      return "edge";
    }
    if (spec.air) {
      for (let i = 0; i < ownUnits.length; i++) {
        const f = ownUnits[i];
        if (!f.alive || f.id === u.id || !rules.units[f.kind].air) continue;
        const minR = spec.radius + rules.units[f.kind].radius + pad;
        if (dist(f.x, f.y, nx, ny) < minR) return "unit";
        const pl = plannedPos && plannedPos.get(f.id);
        if (pl && dist(pl.x1, pl.y1, nx, ny) < minR) return "unit";
      }
      return null;
    }
    const tx = nx >> FP_SHIFT, ty = ny >> FP_SHIFT;
    if (!passableTile(tx, ty)) return "terrain";
    const ox = u.x >> FP_SHIFT, oy = u.y >> FP_SHIFT;
    if (ox !== tx && oy !== ty && !passableTile(tx, oy) && !passableTile(ox, ty)) {
      return "corner";
    }
    for (let i = 0; i < ownUnits.length; i++) {
      const f = ownUnits[i];
      if (!f.alive || f.id === u.id || rules.units[f.kind].air) continue;
      const minR = spec.radius + rules.units[f.kind].radius + pad;
      const curD = dist(f.x, f.y, u.x, u.y);
      const newD = dist(f.x, f.y, nx, ny);
      // JAM-BREAKER: block a step only when it moves CLOSER into the hull envelope.
      // Sliding at constant distance and pulling apart are allowed, so two touching
      // hulls can never deadlock each other's predictive guard forever.
      if (newD < minR && newD < curD - 4) return "unit";
      const pl = plannedPos && plannedPos.get(f.id);
      if (pl) {
        const pCurD = dist(pl.x1, pl.y1, u.x, u.y);
        const pNewD = dist(pl.x1, pl.y1, nx, ny);
        if (pNewD < minR && pNewD < pCurD - 4) return "unit";
      } else if (f.speed !== 0) {
        const fx1 = f.x + fxMul(f.speed, fxCos(f.heading));
        const fy1 = f.y + fxMul(f.speed, fxSin(f.heading));
        const fNewD = dist(fx1, fy1, nx, ny);
        const fCurD = dist(fx1, fy1, u.x, u.y);
        if (fNewD < minR && fNewD < fCurD - 4) return "unit";
      }
    }
    for (let i = 0; i < contacts.length; i++) {
      const e = contacts[i];
      if (rules.units[e.kind].air) continue;
      if (dist(e.x, e.y, nx, ny) < spec.radius + rules.units[e.kind].radius + 2500) return "unit";
    }
    return null;
  }

  function simulateStep(u, spec, throttle, steer) {
    const st = fxClamp(steer, -FP, FP);
    const th = fxClamp(throttle, -FP, FP);
    const nh = angNorm(u.heading + Math.trunc(fxMul(st, spec.turnRate * FP) / FP));
    const hereTile = fxClamp(u.y >> FP_SHIFT, 0, H - 1) * W + fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const tmul = spec.air ? FP : (rules.terrainSpeed[terrain[hereTile]] ?? FP);
    let effTh = th;
    if (effTh < 0 && rules.reverseSpeedFrac !== undefined) {
      effTh = fxMul(effTh, rules.reverseSpeedFrac);
    }
    let targetSpd = fxMul(fxMul(effTh, spec.maxSpeed), tmul);
    if (!spec.air && effTh !== 0) {
      const fwd = effTh > 0;
      if (fwd || rules.reverseSpeedFrac !== undefined) {
        const sgn = fwd ? 1 : -1;
        const ax = u.x + sgn * fxCos(nh), ay = u.y + sgn * fxSin(nh);
        const dh = heightAt(ax, ay) - heightAt(u.x, u.y);
        if (dh > 0) targetSpd = fxMul(targetSpd, fxClamp(FP - Math.trunc((dh * FP) / 40), Math.round(0.3 * FP), FP));
      }
    }
    const dv = targetSpd - u.speed;
    const acc = (dv > 0) === (u.speed >= 0) ? spec.accel : spec.accel * 2;
    let ns = u.speed + fxClamp(dv, -acc, acc);
    if (Math.abs(ns) < 8) ns = 0;
    const nx = u.x + fxMul(ns, fxCos(nh));
    const ny = u.y + fxMul(ns, fxSin(nh));
    return { nx, ny, nh, ns };
  }

  // Smooth, predictive, zero-bump steering with wing-aware separation and corridor yielding
  function computeDrive(u, spec, wpX, wpY, ownUnits, contacts, slow, reverseMode, faceAngle, plannedPos, unitWing) {
    // Reverse while keeping front armor angled toward faceAngle
    if (reverseMode && !spec.air && faceAngle !== undefined) {
      const toWp = angleTo(u.x, u.y, wpX, wpY);
      const backAng = angNorm(faceAngle + HALF);
      const backDiff = Math.abs(angDiff(toWp, backAng));
      if (backDiff < 950) {
        const wantHead = angNorm(toWp + HALF);
        const dFace = angDiff(wantHead, faceAngle);
        const clampedHead = angNorm(wantHead + fxClamp(dFace, -360, 360));
        const d = angDiff(u.heading, clampedHead);
        const steer = fxClamp(Math.round((d / Math.max(1, spec.turnRate)) * FP), -FP, FP);
        const throttle = Math.abs(d) > 650 ? 0 : -FP;
        const step = simulateStep(u, spec, throttle, steer);
        const step2x = step.nx + fxMul(step.ns, fxCos(step.nh));
        const step2y = step.ny + fxMul(step.ns, fxSin(step.nh));
        if (!wouldBlockAt(u, spec, step.nx, step.ny, ownUnits, contacts, plannedPos, 4500) &&
            !wouldBlockAt(u, spec, step2x, step2y, ownUnits, contacts, plannedPos, 2500)) {
          return { steer, throttle };
        }
        // If 2-tick reverse is blocked, try gentle 1-tick reverse; NEVER turn 180 deg and expose rear armor!
        const s1Only = simulateStep(u, spec, -Math.round(0.5 * FP), steer);
        if (!wouldBlockAt(u, spec, s1Only.nx, s1Only.ny, ownUnits, contacts, plannedPos, 2000)) {
          return { steer, throttle: -Math.round(0.5 * FP) };
        }
        // Reverse fully blocked: halt & keep front armor angled toward threat!
        const df = angDiff(u.heading, faceAngle);
        return { steer: fxClamp(Math.round((df / Math.max(1, spec.turnRate)) * FP), -FP, FP), throttle: 0 };
      }
    }

    let want = angleTo(u.x, u.y, wpX, wpY);
    const hereTile = fxClamp(u.y >> FP_SHIFT, 0, H - 1) * W + fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const onNarrow = !spec.air && (terrain[hereTile] === 7 || wallAdj[hereTile] >= 2);
    let yieldStop = false;
    let yieldSlow = false;

    // Strong proactive friendly hull separation (prevents bumps AND keeps firing lanes open!)
    let repX = 0, repY = 0;
    const myWing = (unitWing !== undefined && unitWing !== 0) ? unitWing : ((u.id & 1) ? 1 : -1);
    for (let i = 0; i < ownUnits.length; i++) {
      const f = ownUnits[i];
      if (!f.alive || f.id === u.id) continue;
      const fs = rules.units[f.kind];
      if (spec.air !== !!fs.air) continue;
      const pl = plannedPos && plannedPos.get(f.id);
      const fxPos = pl ? pl.x1 : f.x;
      const fyPos = pl ? pl.y1 : f.y;
      const dx = u.x - fxPos, dy = u.y - fyPos;
      const d = Math.hypot(dx, dy);
      const minPhys = spec.radius + fs.radius;
      const sep = minPhys + (onNarrow ? 0.85 : 2.15) * FP;
      if (d > 1 && d < sep) {
        const w = (sep - d) / sep;
        const toF = angleTo(u.x, u.y, fxPos, fyPos);
        const relAng = Math.abs(angDiff(want, toF));
        const ahead = relAng < 460;
        const veryAhead = relAng < 280;
        if (veryAhead && d < minPhys + (onNarrow ? 0.60 : 0.70) * FP) {
          if (pl || onNarrow || dist(fxPos, fyPos, wpX, wpY) < dist(u.x, u.y, wpX, wpY)) {
            if (d < minPhys + 0.35 * FP) yieldStop = true;
            else yieldSlow = true;
          }
        }
        if (onNarrow && ahead) {
          repX += (dx / d) * w * 0.45;
          repY += (dy / d) * w * 0.45;
        } else {
          repX += (dx / d) * w * 1.35;
          repY += (dy / d) * w * 1.35;
          if (ahead) {
            repX += (-dy / d) * w * 1.25 * myWing;
            repY += (dx / d) * w * 1.25 * myWing;
          }
        }
      }
    }
    if (repX !== 0 || repY !== 0) {
      const gx = fxCos(want) / FP + repX;
      const gy = fxSin(want) / FP + repY;
      want = Math.round((Math.atan2(gy, gx) / TWO_PI) * FULL) & MASK;
    }

    // Lookahead obstacle avoidance for ground hulls
    if (!spec.air) {
      const clearHeading = (ang) => {
        for (let k = 1; k <= 3; k++) {
          const ahead = Math.round(k * 0.65 * FP);
          const px = u.x + fxMul(ahead, fxCos(ang));
          const py = u.y + fxMul(ahead, fxSin(ang));
          if (!passableTile(px >> FP_SHIFT, py >> FP_SHIFT)) return false;
          if (k === 1) {
            const ox = u.x >> FP_SHIFT, oy = u.y >> FP_SHIFT;
            const tx = px >> FP_SHIFT, ty = py >> FP_SHIFT;
            if (ox !== tx && oy !== ty && !passableTile(tx, oy) && !passableTile(ox, ty)) return false;
          }
        }
        return true;
      };
      if (!clearHeading(want)) {
        const offs = [171, -171, 341, -341, 512, -512, 768, -768, 1024, -1024, 1365, -1365];
        for (let i = 0; i < offs.length; i++) {
          const cand = angNorm(want + offs[i]);
          if (clearHeading(cand)) { want = cand; break; }
        }
      }
    }

    const d = angDiff(u.heading, want);
    let steer = fxClamp(Math.round((d / Math.max(1, spec.turnRate)) * FP), -FP, FP);
    const ad = Math.abs(d);
    let throttle = yieldStop ? 0
      : ad > 780 ? 0
      : ad > 450 ? Math.round(0.25 * FP)
      : ad > 220 ? Math.round(0.65 * FP)
      : ((slow || yieldSlow) ? Math.round(0.40 * FP) : FP);

    // Exact 1-tick + 2-tick predictive collision guard (terrain + corners + planned friendly positions!)
    if (!spec.air) {
      const safeStep = (ct, cs) => {
        const s1 = simulateStep(u, spec, ct, cs);
        if (wouldBlockAt(u, spec, s1.nx, s1.ny, ownUnits, contacts, plannedPos, 4500)) return false;
        if (Math.abs(s1.ns) > 2500) {
          const nx2 = s1.nx + fxMul(s1.ns, fxCos(s1.nh));
          const ny2 = s1.ny + fxMul(s1.ns, fxSin(s1.nh));
          if (wouldBlockAt(u, spec, nx2, ny2, ownUnits, contacts, plannedPos, 2000) === "unit") return false;
        }
        return true;
      };
      if (!safeStep(throttle, steer)) {
        const prefTurn = myWing > 0 ? FP : -FP;
        const candidates = [
          [Math.round(0.35 * FP), prefTurn],
          [Math.round(0.35 * FP), -prefTurn],
          [-Math.round(0.55 * FP), -prefTurn],
          [-Math.round(0.55 * FP), prefTurn],
          [0, steer],
          [0, prefTurn],
          [0, -prefTurn],
          [0, 0]
        ];
        let found = false;
        for (let i = 0; i < candidates.length; i++) {
          const ct = candidates[i][0], cs = candidates[i][1];
          if (safeStep(ct, cs)) {
            throttle = ct;
            steer = cs;
            found = true;
            break;
          }
        }
        if (!found) {
          // Relaxed 1-tick check fallback
          for (let i = 0; i < candidates.length; i++) {
            const ct = candidates[i][0], cs = candidates[i][1];
            const s1 = simulateStep(u, spec, ct, cs);
            if (!wouldBlockAt(u, spec, s1.nx, s1.ny, ownUnits, contacts, plannedPos, 1500)) {
              throttle = ct;
              steer = cs;
              break;
            }
          }
        }
      }
    }

    return { steer, throttle };
  }

  // Pick a legal, combined-arms draft under h.draft
  // v4: ["mbt", "mbt", "scout", "drone"] (4+4+2+2 = 12)
  // - Drone (36t, eyeHeight=40) gives permanent vision over hills/buildings & is invincible vs 3x MBT!
  // - Scout (6 t/s, 30t sensor, antiAir=true) assassinates enemy drones in 1.0s & banks flanks!
  // - 2x MBT (320 HP, 31t max hit range) dominate range trades in wide zero-bump crossfire!
  function pickDraft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const legal = (arr) => {
      if (arr.length < d.min || arr.length > d.max) return false;
      let cost = 0;
      const counts = {};
      let armed = 0;
      for (const k of arr) {
        if (!d.roster.includes(k) || !h.rules.units[k]) return false;
        cost += d.costs[k] ?? 999;
        counts[k] = (counts[k] || 0) + 1;
        if (d.maxPerKind && d.maxPerKind[k] !== undefined && counts[k] > d.maxPerKind[k]) return false;
        const s = h.rules.units[k];
        if (s.gun.mode !== "none" || s.secondary || s.abilities?.mine) armed++;
      }
      if (cost > d.budget) return false;
      if (d.minArmed && armed < d.minArmed) return false;
      return true;
    };

    const candidates = [
      ["mbt", "mbt", "mbt"],
      ["mbt", "mbt", "scout", "drone"],
      ["mbt", "mbt", "scout", "scout"],
      ["mbt", "mbt", "apc"],
      ["mbt", "apc", "scout", "drone"]
    ];
    for (const c of candidates) {
      if (legal(c)) return c;
    }
    return undefined;
  }

  function getNavWaypoint(u, gx, gy, preferredField, tick, allowAStar) {
    const st = unitMem.get(u.id);
    gx = fxClamp(Math.round(gx), Math.round(1.5 * FP), (W << FP_SHIFT) - Math.round(1.5 * FP));
    gy = fxClamp(Math.round(gy), Math.round(1.5 * FP), (H << FP_SHIFT) - Math.round(1.5 * FP));

    const d = dist(u.x, u.y, gx, gy);
    if (d < 1.2 * FP) return [gx, gy];

    const utx = fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const uty = fxClamp(u.y >> FP_SHIFT, 0, H - 1);
    const startWall = wallAdj[uty * W + utx] >= 2;

    if (d < 22 * FP) {
      const avoidHug = !isUrban && d > 5 * FP && !startWall;
      if (isWalkableLine(u.x, u.y, gx, gy, avoidHug)) {
        return [gx, gy];
      }
    }

    if (preferredField) {
      const wp = flowWaypoint(u, preferredField);
      if (wp) return wp;
    }

    for (let i = 0; i < objMeta.length; i++) {
      const om = objMeta[i];
      if (dist(gx, gy, om.x, om.y) <= om.radius + 3 * FP) {
        const wp = flowWaypoint(u, om.field);
        if (wp) return wp;
      }
    }
    if (dist(gx, gy, mySpawn[0], mySpawn[1]) <= 6 * FP) {
      const wp = flowWaypoint(u, mySpawnField);
      if (wp) return wp;
    }
    if (dist(gx, gy, enemySpawn[0], enemySpawn[1]) <= 10 * FP) {
      const wp = flowWaypoint(u, enemySpawnField);
      if (wp) return wp;
    }

    const gtx = fxClamp(gx >> FP_SHIFT, 0, W - 1);
    const gty = fxClamp(gy >> FP_SHIFT, 0, H - 1);

    if (st && st.path && st.path.length > 0 && st.pathGoal) {
      const gMoved = Math.abs(st.pathGoal[0] - gtx) + Math.abs(st.pathGoal[1] - gty);
      if (gMoved <= 3 && tick - st.pathTick < 22) {
        while (st.path.length > 0) {
          const p0 = st.path[0];
          const px = p0 % W, py = (p0 - px) / W;
          if (Math.abs(px - utx) <= 1 && Math.abs(py - uty) <= 1 && st.path.length > 1) {
            st.path.shift();
          } else break;
        }
        if (st.path.length > 0) {
          let chosen = st.path[0];
          const lim = Math.min(6, st.path.length);
          for (let k = 1; k < lim; k++) {
            const pk = st.path[k];
            const px = pk % W, py = (pk - px) / W;
            if (isWalkableLine(u.x, u.y, tileCenter(px), tileCenter(py), false)) chosen = pk;
            else break;
          }
          const cx = chosen % W, cy = (chosen - cx) / W;
          return [tileCenter(cx), tileCenter(cy)];
        }
      }
    }

    if (allowAStar && d < 34 * FP && aStarCallsThisTick < 1 && (!st || !st.pathFailTick || tick - st.pathFailTick > 12)) {
      aStarCallsThisTick++;
      const path = localAStar(utx, uty, gtx, gty, 240);
      if (path && path.length > 0 && st) {
        st.path = path;
        st.pathGoal = [gtx, gty];
        st.pathTick = tick;
        st.pathFailTick = 0;
        let chosen = path[0];
        const lim = Math.min(6, path.length);
        for (let k = 1; k < lim; k++) {
          const pk = path[k];
          const px = pk % W, py = (pk - px) / W;
          if (isWalkableLine(u.x, u.y, tileCenter(px), tileCenter(py), false)) chosen = pk;
          else break;
        }
        const cx = chosen % W, cy = (chosen - cx) / W;
        return [tileCenter(cx), tileCenter(cy)];
      } else if (st) {
        st.pathFailTick = tick;
      }
    }

    let bestField = null, bestLd = Infinity;
    for (let i = 0; i < objMeta.length; i++) {
      const ld = dist(gx, gy, objMeta[i].x, objMeta[i].y);
      if (ld < bestLd) { bestLd = ld; bestField = objMeta[i].field; }
    }
    const ldE = dist(gx, gy, enemySpawn[0], enemySpawn[1]);
    if (ldE < bestLd) { bestLd = ldE; bestField = enemySpawnField; }
    const ldM = dist(gx, gy, mySpawn[0], mySpawn[1]);
    if (ldM < bestLd) { bestLd = ldM; bestField = mySpawnField; }
    if (bestField) {
      const wp = flowWaypoint(u, bestField);
      if (wp) return wp;
    }
    return [gx, gy];
  }

  // Find a nearby passable firing position with clear ballistics to tgt (used for standoff & stalemate breaking)
  function findClearFireSpot(u, spec, tgt, ownUnits, wing, desiredRange, insideObj) {
    const toMe = angleTo(tgt.x, tgt.y, u.x, u.y);
    let bestPt = null, bestSc = -1e9;
    const haDelta = rules.heightAdvantage?.minDelta ?? 20;
    const tgtG = groundAt(tgt.x, tgt.y);

    if (insideObj) {
      // Search 8 points inside the objective circle to break terrain/ridge stalemates without abandoning cap!
      const rad = insideObj.radius * 0.80;
      for (let k = 0; k < 8; k++) {
        const a = (k * 512) & MASK;
        const cx = Math.round(insideObj.x + fxMul(rad, fxCos(a)));
        const cy = Math.round(insideObj.y + fxMul(rad, fxSin(a)));
        if (!passableTile(cx >> FP_SHIFT, cy >> FP_SHIFT)) continue;
        const chk = checkDirectBallisticsFrom(cx, cy, u.id, spec, spec.gun, tgt.x, tgt.y, tgt, ownUnits, 0);
        if (!chk.ok) continue;
        const sc = 100 - dist(u.x, u.y, cx, cy) / FP * 3 + (groundAt(cx, cy) - tgtG) * 0.5;
        if (sc > bestSc) { bestSc = sc; bestPt = [cx, cy]; }
      }
      return bestPt;
    }

    // Arc around target at desired standoff range biased toward our wing
    const angOffsets = [wing * 140, 0, wing * 280, -wing * 140, wing * 420, -wing * 280];
    const rSteps = [desiredRange, desiredRange - 3.5 * FP, desiredRange + 2.0 * FP];
    for (let ri = 0; ri < rSteps.length; ri++) {
      const rr = rSteps[ri];
      for (let ai = 0; ai < angOffsets.length; ai++) {
        const a = angNorm(toMe + angOffsets[ai]);
        const cx = fxClamp(Math.round(tgt.x + fxMul(rr, fxCos(a))), 2 * FP, (W - 2) * FP);
        const cy = fxClamp(Math.round(tgt.y + fxMul(rr, fxSin(a))), 2 * FP, (H - 2) * FP);
        const tx = cx >> FP_SHIFT, ty = cy >> FP_SHIFT;
        if (!passableTile(tx, ty)) continue;
        if (wallAdj[ty * W + tx] >= 2 && !isUrban) continue;
        // Keep separation from friendly ground units
        let tooCloseAlly = false;
        for (let fi = 0; fi < ownUnits.length; fi++) {
          const f = ownUnits[fi];
          if (!f.alive || f.id === u.id || rules.units[f.kind].air) continue;
          if (dist(cx, cy, f.x, f.y) < 3.6 * FP) { tooCloseAlly = true; break; }
        }
        if (tooCloseAlly) continue;
        const chk = checkDirectBallisticsFrom(cx, cy, u.id, spec, spec.gun, tgt.x, tgt.y, tgt, ownUnits, 0);
        if (!chk.ok) continue;
        const dh = groundAt(cx, cy) - tgtG;
        const dMove = dist(u.x, u.y, cx, cy) / FP;
        const dFromTgt = dist(cx, cy, tgt.x, tgt.y) / FP;
        let sc = 80 - dMove * 2.2 - Math.abs(dFromTgt - desiredRange / FP) * 2.5;
        if (dh >= haDelta) sc += 32; // +15% range height advantage!
        else sc += fxClamp(dh, -15, 18) * 0.4;
        if (terrain[ty * W + tx] === 1) sc += 8; // light forest edge reduces enemy sensor!
        if (sc > bestSc) { bestSc = sc; bestPt = [cx, cy]; }
      }
      if (bestPt && bestSc > 65) break;
    }
    return bestPt;
  }

  globalThis.controller = {
    draft(h) {
      return pickDraft(h);
    },

    hello(h) {
      rules = h.rules;
      map = h.map;
      side = h.side;
      W = map.width;
      H = map.height;
      N = W * H;
      terrain = map.terrain;
      heights = map.heights;
      ground = map.ground || map.heights;
      fog = map.fog;
      isUrban = !!map.ground || map.family === "city" || map.family === "bridge";
      family = map.family || "nature";

      brokenTiles = new Set();
      passGrid = new Uint8Array(N);
      wallAdj = new Uint8Array(N);
      moveCost = new Uint16Array(N);

      for (let i = 0; i < N; i++) {
        const sp = rules.terrainSpeed[terrain[i]] ?? 0;
        passGrid[i] = sp > 0 ? 1 : 0;
      }

      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          const i = y * W + x;
          if (!passGrid[i]) continue;
          let adj = 0;
          if (x === 0 || y === 0 || x === W - 1 || y === H - 1) adj = 2;
          else {
            if (!passGrid[i - 1] || !passGrid[i + 1] || !passGrid[i - W] || !passGrid[i + W]) adj = 2;
            else if (!passGrid[i - W - 1] || !passGrid[i - W + 1] || !passGrid[i + W - 1] || !passGrid[i + W + 1]) adj = 1;
          }
          wallAdj[i] = adj;
          const sp = rules.terrainSpeed[terrain[i]] ?? FP;
          const base = Math.max(8, Math.round((16 * FP) / Math.max(1, sp)));
          moveCost[i] = base + (adj === 2 ? 7 : adj === 1 ? 2 : 0);
        }
      }

      const spMy = map.spawns[side];
      const spEn = map.spawns[1 - side];
      mySpawnTile = nearestPassable(spMy[0], spMy[1]);
      enemySpawnTile = nearestPassable(spEn[0], spEn[1]);
      mySpawn = [tileCenter(mySpawnTile[0]), tileCenter(mySpawnTile[1])];
      enemySpawn = [tileCenter(enemySpawnTile[0]), tileCenter(enemySpawnTile[1])];

      mySpawnField = buildFlowFieldExact([mySpawnTile[1] * W + mySpawnTile[0]]);
      enemySpawnField = buildFlowFieldExact([enemySpawnTile[1] * W + enemySpawnTile[0]]);

      const cxMap = (W << FP_SHIFT) >> 1;
      const cyMap = (H << FP_SHIFT) >> 1;
      centreOpensAt = rules.objectives?.centreOpensAt ?? 0;
      centreIdx = -1;
      nearFlankIdx = -1;
      farFlankIdx = -1;
      objMeta = [];

      const objs = h.objectives || [];
      let bestNearD = Infinity, bestFarD = Infinity;
      for (let i = 0; i < objs.length; i++) {
        const ob = objs[i];
        const isC = dist(ob.x, ob.y, cxMap, cyMap) <= 4 * FP;
        const tp = nearestPassable(ob.x >> FP_SHIFT, ob.y >> FP_SHIFT);
        const seeds = [];
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) {
            if (dx * dx + dy * dy > 4) continue;
            const nx = tp[0] + dx, ny = tp[1] + dy;
            if (nx >= 0 && ny >= 0 && nx < W && ny < H && passGrid[ny * W + nx]) {
              seeds.push(ny * W + nx);
            }
          }
        }
        if (!seeds.length) seeds.push(tp[1] * W + tp[0]);
        const field = buildFlowFieldExact(seeds);
        const meta = {
          idx: i, x: ob.x, y: ob.y, tx: tp[0], ty: tp[1],
          radius: ob.radius, weight: ob.weight,
          isCentre: isC, isNear: false, isFar: false, field
        };
        objMeta.push(meta);
        if (isC) centreIdx = i;
        else {
          const dMy = dist(ob.x, ob.y, mySpawn[0], mySpawn[1]);
          const dEn = dist(ob.x, ob.y, enemySpawn[0], enemySpawn[1]);
          if (dMy < bestNearD) { bestNearD = dMy; nearFlankIdx = i; }
          if (dEn < bestFarD) { bestFarD = dEn; farFlankIdx = i; }
        }
      }
      if (nearFlankIdx >= 0) objMeta[nearFlankIdx].isNear = true;
      if (farFlankIdx >= 0 && farFlankIdx !== nearFlankIdx) objMeta[farFlankIdx].isFar = true;
      if (centreIdx < 0 && objMeta.length > 0) centreIdx = 0;

      // Precompute standoff overlook spots around Centre for MBT range dominance (fast: ~90 checks)
      overlookSpots = [];
      highSpots = [];
      mineSpots = [];
      artyPosts = [];
      if (centreIdx >= 0) {
        const co = objMeta[centreIdx];
        const toMyAng = angleTo(co.x, co.y, mySpawn[0], mySpawn[1]);
        const toEnAng = angleTo(co.x, co.y, enemySpawn[0], enemySpawn[1]);
        const sideAxis = angNorm(toMyAng + 1024);
        const sCos = fxCos(sideAxis) / FP, sSin = fxSin(sideAxis) / FP;
        const cGround = groundAt(co.x, co.y);
        const haMin = rules.heightAdvantage?.minDelta ?? 20;
        const mbtSpec = rules.units.mbt;
        const fakeTgt = { kind: "mbt", x: co.x, y: co.y };

        for (let r = 20; r <= 32; r += 3) {
          for (let off = -720; off <= 720; off += 180) {
            const a = angNorm(toMyAng + off);
            const sx = (co.x + fxMul(r * FP, fxCos(a))) >> FP_SHIFT;
            const sy = (co.y + fxMul(r * FP, fxSin(a))) >> FP_SHIFT;
            if (sx < 3 || sy < 3 || sx >= W - 3 || sy >= H - 3) continue;
            const idx = sy * W + sx;
            if (!passGrid[idx] || (wallAdj[idx] >= 2 && !isUrban)) continue;
            if (mySpawnField[idx] >= INF) continue;
            const wx = tileCenter(sx), wy = tileCenter(sy);
            const chk = checkDirectBallisticsFrom(wx, wy, -1, mbtSpec, mbtSpec.gun, co.x, co.y, fakeTgt, null, 0);
            if (!chk.ok) continue;
            const dh = ground[idx] - cGround;
            const lat = (wx - co.x) * sCos + (wy - co.y) * sSin;
            let score = (dh >= haMin ? 50 : dh * 1.1) - Math.abs(r - 27) * 2.2 - mySpawnField[idx] * 0.02;
            if (terrain[idx] === 1) score += 10;
            overlookSpots.push({ x: wx, y: wy, wing: lat >= 0 ? 1 : -1, score, r, hasHA: dh >= haMin });
          }
        }
        overlookSpots.sort((a, b) => b.score - a.score);
        if (overlookSpots.length > 16) overlookSpots.length = 16;

        // Fallback spots if missile/engineer/artillery drafted
        const hasMissile = (h.units || []).some(u => u.kind === "missile");
        const hasEng = (h.units || []).some(u => u.kind === "engineer");
        const hasArty = (h.units || []).some(u => u.kind === "artillery");
        if (hasMissile) {
          highSpots = overlookSpots.slice(0, 6);
        }
        if (hasEng) {
          for (let r = 4; r <= 12; r += 2) {
            for (let off = -512; off <= 512; off += 256) {
              const a = angNorm(toEnAng + off);
              const sx = (co.x + fxMul(r * FP, fxCos(a))) >> FP_SHIFT;
              const sy = (co.y + fxMul(r * FP, fxSin(a))) >> FP_SHIFT;
              if (sx < 3 || sy < 3 || sx >= W - 3 || sy >= H - 3) continue;
              const idx = sy * W + sx;
              if (!passGrid[idx]) continue;
              if (enemySpawnField[idx] < INF) {
                mineSpots.push({ x: tileCenter(sx), y: tileCenter(sy), score: (terrain[idx] === 5 ? 20 : 0) - enemySpawnField[idx] * 0.01 });
              }
            }
          }
          mineSpots.sort((a, b) => b.score - a.score);
        }
        if (hasArty) {
          for (let r = 28; r <= 44; r += 4) {
            for (let off = -512; off <= 512; off += 256) {
              const a = angNorm(toMyAng + off);
              const sx = (co.x + fxMul(r * FP, fxCos(a))) >> FP_SHIFT;
              const sy = (co.y + fxMul(r * FP, fxSin(a))) >> FP_SHIFT;
              if (sx < 4 || sy < 4 || sx >= W - 4 || sy >= H - 4) continue;
              const idx = sy * W + sx;
              if (!passGrid[idx] || wallAdj[idx] >= 2) continue;
              if (mySpawnField[idx] >= INF) continue;
              let nearTower = false;
              for (let dy = -3; dy <= 3 && !nearTower; dy++) {
                for (let dx = -3; dx <= 3; dx++) {
                  const ni = (sy + dy) * W + (sx + dx);
                  if (heights[ni] - ground[ni] > 60) { nearTower = true; break; }
                }
              }
              if (!nearTower) artyPosts.push({ x: tileCenter(sx), y: tileCenter(sy), d: Math.abs(r - 36) });
            }
          }
          artyPosts.sort((a, b) => a.d - b.d);
        }
      }

      aG = new Int32Array(N);
      aPar = new Int32Array(N);
      aStamp = new Int32Array(N);
      aCurStamp = 0;
      aHeap = new Int32Array(2048);
      aHeapF = new Int32Array(2048);

      // Assign persistent wing (-1 left, +1 right) by initial lateral spawn position so units NEVER cross paths!
      const fwdAng = angleTo(mySpawn[0], mySpawn[1], enemySpawn[0], enemySpawn[1]);
      const latAng = angNorm(fwdAng + 1024);
      const lCos = fxCos(latAng) / FP, lSin = fxSin(latAng) / FP;
      const initMbts = (h.units || []).filter(u => u.kind === "mbt" || u.kind === "apc").slice().sort((a, b) => {
        const pa = (a.x - mySpawn[0]) * lCos + (a.y - mySpawn[1]) * lSin;
        const pb = (b.x - mySpawn[0]) * lCos + (b.y - mySpawn[1]) * lSin;
        return pa - pb;
      });
      const wingById = new Map();
      if (initMbts.length === 1) wingById.set(initMbts[0].id, 1);
      else if (initMbts.length === 2) {
        wingById.set(initMbts[0].id, -1);
        wingById.set(initMbts[1].id, 1);
      } else {
        for (let i = 0; i < initMbts.length; i++) {
          wingById.set(initMbts[i].id, i === 0 ? -1 : i === initMbts.length - 1 ? 1 : 0);
        }
      }

      unitMem = new Map();
      for (const u of h.units || []) {
        unitMem.set(u.id, {
          stuck: 0, backoffUntil: -1, backoffSteer: FP,
          path: null, pathGoal: null, pathTick: -999,
          lastX: u.x, lastY: u.y,
          prevHp: u.hp,
          lastHitTick: -999,
          underBlindFireUntil: -999,
          blindHitCount: 0,
          ffSide: wingById.get(u.id) || ((u.id & 1) ? 1 : -1),
          ffSideUntil: -999,
          wing: wingById.get(u.id) ?? ((u.id & 1) ? 1 : -1),
          fireSpot: null, fireSpotTick: -999,
          resupplying: false
        });
      }

      enemyMem = new Map();
      enemyRosterSeen = new Map();
      enemyKindsSeen = new Map();
      focusTargetId = 0;
      centreAnchorId = 0;
      flankAnchorId = 0;
      lastSmokeTick = -999;
      lastMineTick = -999;
      globalBlindFireTick = -999;
      globalBlindFireFrom = null;
      globalBlindFireTarget = null;
      globalBlindFireIsMissile = false;
      lastEnemyMissileFireEst = -999;
      inferredEnemyMissile = false;
      lastMissileHitTick = -999;
      lastMissileVictimPos = null;
      kiteSweepIdx = 0;
      kiteSweepTick = -999;
      pendingShells = [];
      lastSawArmedGroundTick = -999;
    },

    tick(o) {
      const tick = o.tick;
      aStarCallsThisTick = 0;
      const own = o.units;
      const aliveOwn = [];
      for (let i = 0; i < own.length; i++) if (own[i].alive) aliveOwn.push(own[i]);
      const contacts = o.contacts || [];
      const smokes = o.smokes || [];
      const incoming = o.incoming || [];
      const objs = o.objectives || [];

      // 1. Update contact memory & permanent enemy draft budget accounting
      const liveById = new Map();
      for (let i = 0; i < contacts.length; i++) {
        const c = contacts[i];
        liveById.set(c.id, c);
        const prev = enemyMem.get(c.id);
        const spec = rules.units[c.kind];
        enemyMem.set(c.id, {
          c, id: c.id, kind: c.kind,
          x: c.x, y: c.y, heading: c.heading, speed: c.speed,
          hpFrac: c.hpFrac,
          hpEst: Math.max(1, Math.round((c.hpFrac / FP) * spec.hp)),
          prevHeading: prev ? prev.heading : c.heading,
          lastSeen: tick,
          live: true,
          clearChecks: 0
        });
        if (!enemyRosterSeen.has(c.id)) {
          enemyRosterSeen.set(c.id, c.kind);
        }
        if (!enemyKindsSeen.has(c.kind)) enemyKindsSeen.set(c.kind, new Set());
        enemyKindsSeen.get(c.kind).add(c.id);
        if (!spec.air && (spec.gun.mode !== "none" || spec.secondary)) lastSawArmedGroundTick = tick;
      }

      // Prune stale ghosts ONLY after verified clear LOS confirms they left
      for (const [id, m] of enemyMem) {
        if (liveById.has(id)) continue;
        m.live = false;
        const age = tick - m.lastSeen;
        if (age > 480) { enemyMem.delete(id); continue; }
        if (age >= 6) {
          const ms = rules.units[m.kind];
          for (let i = 0; i < aliveOwn.length; i++) {
            const u = aliveOwn[i];
            const us = rules.units[u.kind];
            if (dist(u.x, u.y, m.x, m.y) < us.sensorRange * 0.88) {
              if (hasLOS(u.x, u.y, us.eyeHeight, m.x, m.y, ms.eyeHeight >> 1, us.sensorRange * 0.88, smokes, !!us.air)) {
                m.clearChecks = (m.clearChecks || 0) + 1;
                if (m.clearChecks >= 8) enemyMem.delete(id);
                break;
              }
            }
          }
        }
      }

      // Compute exact enemy composition intelligence from seen budget
      const draftBudget = rules.draft?.budget ?? 12;
      const draftCosts = rules.draft?.costs ?? {};
      let enemyBudgetSeen = 0;
      let enemyHasAA = false;
      let enemyHasMissile = false;
      let enemyHasArty = false;
      let enemyHasDrone = false;
      let enemyGroundHeaviesSeen = 0;
      for (const [, ek] of enemyRosterSeen) {
        enemyBudgetSeen += draftCosts[ek] ?? 2;
        const es = rules.units[ek];
        if (es.gun.antiAir || es.secondary?.antiAir || es.gun.lockTicks) enemyHasAA = true;
        if (ek === "missile") enemyHasMissile = true;
        if (ek === "artillery") enemyHasArty = true;
        if (ek === "drone") enemyHasDrone = true;
        if (ek === "mbt" || ek === "apc") enemyGroundHeaviesSeen++;
      }
      const enemyAllAccounted = enemyBudgetSeen >= draftBudget - 1;
      const enemyZeroAAConfirmed = enemyAllAccounted && !enemyHasAA;
      // Pure-kite is judged on CURRENT knowledge (enemyMem), not the ever-seen roster:
      // once the missile/artillery is dead and its ghost expires, the squad must stop
      // chasing enemy spawn and go back to the hill.
      let liveKiteCount = 0, liveHeavyCount = 0;
      for (const m of enemyMem.values()) {
        if (m.kind === "missile" || m.kind === "artillery") liveKiteCount++;
        else if (m.kind === "mbt" || m.kind === "apc") liveHeavyCount++;
      }
      const enemyIsPureKite = liveKiteCount > 0 && liveHeavyCount === 0 && (enemyAllAccounted || tick > 260);

      // 2. Track per-unit stuck state, collapsed bridges, AND unseen ("blind") incoming damage!
      for (let i = 0; i < aliveOwn.length; i++) {
        const u = aliveOwn[i];
        let st = unitMem.get(u.id);
        if (!st) {
          st = {
            stuck: 0, backoffUntil: -1, backoffSteer: FP,
            path: null, pathGoal: null, pathTick: -999,
            lastX: u.x, lastY: u.y, prevHp: u.hp,
            lastHitTick: -999, underBlindFireUntil: -999, blindHitCount: 0,
            ffSide: (u.id & 1) ? 1 : -1, ffSideUntil: -999,
            wing: (u.id & 1) ? 1 : -1, fireSpot: null, fireSpotTick: -999,
            resupplying: false
          };
          unitMem.set(u.id, st);
        }

        // Detect taking damage & attribute whether shooter was visible or a homing missile!
        if (u.hp < st.prevHp) {
          const dmgTaken = st.prevHp - u.hp;
          st.lastHitTick = tick;
          let visibleAttackers = 0;
          for (let ci = 0; ci < contacts.length; ci++) {
            const c = contacts[ci];
            const cs = rules.units[c.kind];
            if (cs.gun.mode === "none" && !cs.secondary) continue;
            const maxR = Math.max(cs.gun.maxRange || 0, cs.secondary?.maxRange || 0) * 1.18;
            if (dist(u.x, u.y, c.x, c.y) <= maxR) {
              visibleAttackers++;
            }
          }
          // Single-tick hit >= 46 on MBT (max MBT rear hit is 41) with < 2 visible shooters & no arty incoming = guided missile!
          const isMissileHit = (u.kind === "mbt" && dmgTaken >= 46 && !incoming.length && visibleAttackers < 2) ||
            (u.kind !== "mbt" && dmgTaken >= 55 && !incoming.length && visibleAttackers === 0);
          if (isMissileHit) {
            lastEnemyMissileFireEst = tick;
            inferredEnemyMissile = true;
            lastMissileHitTick = tick;
            lastMissileVictimPos = [u.x, u.y];
          }
          const nearSmoke = smokes.some(sm => dist(u.x, u.y, sm.x, sm.y) <= sm.radius + 5 * FP);
          const trulyBlind = visibleAttackers === 0 && (isMissileHit || (tick - lastSawArmedGroundTick > 22 && !nearSmoke));
          if (trulyBlind) {
            st.underBlindFireUntil = tick + 105;
            st.blindHitCount++;
            globalBlindFireTick = tick;
            globalBlindFireFrom = [u.x, u.y];
            globalBlindFireIsMissile = isMissileHit;
            // Best guess for hidden shooter direction: nearest recent ground enemyMem -> enemySpawn
            let gPt = enemySpawn;
            let bestMD = Infinity;
            for (const m of enemyMem.values()) {
              if (rules.units[m.kind].air) continue;
              if (tick - m.lastSeen > 220) continue;
              const dm = dist(u.x, u.y, m.x, m.y);
              if (dm < bestMD) { bestMD = dm; gPt = [m.x, m.y]; }
            }
            globalBlindFireTarget = gPt;
          }
        } else if (tick > st.underBlindFireUntil + 60) {
          st.blindHitCount = 0;
        }
        st.prevHp = u.hp;

        if (u.blocked) {
          st.stuck++;
          const ax = (u.x + fxMul(FP, fxCos(u.heading))) >> FP_SHIFT;
          const ay = (u.y + fxMul(FP, fxSin(u.heading))) >> FP_SHIFT;
          if (ax >= 0 && ay >= 0 && ax < W && ay < H && terrain[ay * W + ax] === 7 && st.stuck >= 4) {
            let unitThere = false;
            for (const f of aliveOwn) if (f.id !== u.id && dist(f.x, f.y, tileCenter(ax), tileCenter(ay)) < 1.5 * FP) unitThere = true;
            if (!unitThere) brokenTiles.add(ay * W + ax);
          }
        } else {
          st.stuck = 0;
        }
        st.lastX = u.x;
        st.lastY = u.y;
      }

      // 3. Classify alive squad
      const mbts = [], apcs = [], scouts = [], drones = [], missiles = [], artys = [], engs = [];
      const aliveGround = [];
      for (let i = 0; i < aliveOwn.length; i++) {
        const u = aliveOwn[i];
        if (!rules.units[u.kind].air) aliveGround.push(u);
        if (u.kind === "mbt") mbts.push(u);
        else if (u.kind === "apc") apcs.push(u);
        else if (u.kind === "scout") scouts.push(u);
        else if (u.kind === "drone") drones.push(u);
        else if (u.kind === "missile") missiles.push(u);
        else if (u.kind === "artillery") artys.push(u);
        else if (u.kind === "engineer") engs.push(u);
      }
      const haveSpotter = drones.length > 0 || scouts.length > 0;

      // 4. Objective state & score projection (zero debounce oscillation!)
      const nearObj = nearFlankIdx >= 0 ? objMeta[nearFlankIdx] : null;
      const farObj = farFlankIdx >= 0 ? objMeta[farFlankIdx] : null;
      const centreObj = centreIdx >= 0 ? objMeta[centreIdx] : null;

      const myScore = o.score[side];
      const enScore = o.score[1 - side];
      const scoreDiff = myScore - enScore;
      const ticksLeft = Math.max(0, rules.maxTicks - tick);
      const centreOpen = tick >= centreOpensAt;

      const myOnObj = new Int32Array(objs.length);
      const enOnObj = new Int32Array(objs.length);
      const myCapMult = new Int32Array(objs.length);
      const enCapMult = new Int32Array(objs.length);
      const enOwnedObj = new Uint8Array(objs.length);

      for (let i = 0; i < objs.length; i++) {
        const ob = objs[i];
        myCapMult[i] = 1;
        enCapMult[i] = 1;
        for (let j = 0; j < aliveGround.length; j++) {
          const u = aliveGround[j];
          if (dist(u.x, u.y, ob.x, ob.y) <= ob.radius - 0.1 * FP) {
            myOnObj[i]++;
            const cw = rules.units[u.kind].captureWeight ?? 1;
            if (cw > myCapMult[i]) myCapMult[i] = cw;
          }
        }
        for (let j = 0; j < contacts.length; j++) {
          const c = contacts[j];
          if (rules.units[c.kind].air) continue;
          if (dist(c.x, c.y, ob.x, ob.y) <= ob.radius + 0.4 * FP) {
            enOnObj[i]++;
            const cw = rules.units[c.kind].captureWeight ?? 1;
            if (cw > enCapMult[i]) enCapMult[i] = cw;
          }
        }
        if (enOnObj[i] > 0 || (ob.owner === 1 - side && myOnObj[i] === 0)) {
          enOwnedObj[i] = 1;
        }
      }

      let myIncome = 0, enIncome = 0;
      for (let i = 0; i < objs.length; i++) {
        const ob = objs[i];
        if (!centreOpen && i === centreIdx) continue;
        if (myOnObj[i] > 0 && enOnObj[i] === 0) myIncome += ob.weight * myCapMult[i];
        else if (enOnObj[i] > 0 && myOnObj[i] === 0) enIncome += ob.weight * enCapMult[i];
        else if (myOnObj[i] === 0 && ob.owner === 1 - side) enIncome += ob.weight;
      }
      const projectedDiff = scoreDiff + (myIncome - enIncome) * Math.min(ticksLeft, 1200);
      const aheadComfortable = scoreDiff > 220 && myIncome >= enIncome && projectedDiff > 450;
      const behindUrgent = projectedDiff < -160 || (centreOpen && enIncome > myIncome + 1 && scoreDiff < 200);

      // Count live/recent enemy ground threats near Centre
      let liveEnemyNearCentre = 0;
      let liveHeavyNearCentre = 0;
      let memEnemyNearCentre = 0;
      let enemyCentreSumX = 0, enemyCentreSumY = 0, enemyCentreCnt = 0;

      if (centreObj) {
        for (let i = 0; i < contacts.length; i++) {
          const c = contacts[i];
          if (rules.units[c.kind].air) continue;
          const dc = dist(c.x, c.y, centreObj.x, centreObj.y);
          if (dc <= 24 * FP) {
            liveEnemyNearCentre++;
            if (c.kind === "mbt" || c.kind === "apc") liveHeavyNearCentre++;
            enemyCentreSumX += c.x;
            enemyCentreSumY += c.y;
            enemyCentreCnt++;
          }
        }
        for (const m of enemyMem.values()) {
          if (rules.units[m.kind].air || m.live) continue;
          if (tick - m.lastSeen < 180 && dist(m.x, m.y, centreObj.x, centreObj.y) <= 22 * FP) {
            memEnemyNearCentre++;
            if (enemyCentreCnt === 0) {
              enemyCentreSumX += m.x;
              enemyCentreSumY += m.y;
              enemyCentreCnt++;
            }
          }
        }
      }
      const enemyHoldingCentre = centreIdx >= 0 && enOwnedObj[centreIdx] === 1;
      const centreContested = centreIdx >= 0 && objs[centreIdx].state === "contested";
      const smokeNearCentre = centreObj && smokes.some(sm => dist(sm.x, sm.y, centreObj.x, centreObj.y) <= 16 * FP);
      const centreConfirmedOurs = centreIdx >= 0 && objs[centreIdx].owner === side && objs[centreIdx].state === "held";
      const centreThreatened = liveEnemyNearCentre > 0 || memEnemyNearCentre > 0 || enemyHoldingCentre || centreContested || smokeNearCentre;
      const centreSecure = centreObj && centreOpen && myOnObj[centreIdx] > 0 && centreConfirmedOurs && !centreThreatened;

      // Count currently remembered/live enemy heavy hulls (to know if we're outnumbered 2v3!)
      let knownLiveOrFreshEnemyMbts = 0;
      for (const m of enemyMem.values()) {
        if (m.kind === "mbt" && (m.live || tick - m.lastSeen < 220)) knownLiveOrFreshEnemyMbts++;
      }
      const outnumberedOnMbts = knownLiveOrFreshEnemyMbts > mbts.length || (!enemyAllAccounted && mbts.length === 2 && tick < 550);

      // 5. Squad-Level Focus Fire Target Selection (concentrate BOTH MBTs to delete 1 target at a time!)
      let bestFocus = 0, bestFocusScore = -1e9;
      const heavies = mbts.length ? mbts : (missiles.length ? missiles : aliveOwn);
      for (let i = 0; i < contacts.length; i++) {
        const c = contacts[i];
        const cs = rules.units[c.kind];
        if (cs.air && mbts.length > 0 && scouts.length === 0 && apcs.length === 0 && missiles.length === 0) continue;
        if (cs.air) continue; // heavy focus target is ground; scout handles drones separately
        let reachCount = 0, clearCount = 0, minD = Infinity;
        for (let j = 0; j < heavies.length; j++) {
          const hU = heavies[j];
          const hs = rules.units[hU.kind];
          const d = dist(hU.x, hU.y, c.x, c.y);
          if (d < minD) minD = d;
          if (d <= hs.gun.maxRange + 5 * FP) {
            reachCount++;
            if (hs.gun.mode === "direct" && !hs.gun.lockTicks) {
              const chk = checkDirectBallistics(hU, hs, hs.gun, c.x, c.y, c, aliveOwn, 0);
              if (chk.ok) clearCount++;
            } else {
              clearCount++;
            }
          }
        }
        if (reachCount === 0 && minD > 42 * FP) continue;
        const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
        const stk = Math.ceil(hpEst / 25);
        let sc = clearCount * 60 + reachCount * 22 - (minD / FP) * 1.4;
        if (c.kind === "missile") sc += 75;
        else if (c.kind === "artillery") sc += 62;
        else if (c.kind === "mbt") sc += 48;
        else if (c.kind === "apc") sc += 44;
        else if (c.kind === "engineer") sc += 38;
        else if (c.kind === "scout") sc += 34; // killing enemy scout protects our drone!
        // Strong Lanchester focus-fire: delete wounded targets immediately!
        sc += (8 - Math.min(7, stk)) * 34;
        if (hpEst <= 50) sc += 55;
        if (c.id === focusTargetId) sc += 26;
        for (let k = 0; k < objs.length; k++) {
          if (dist(c.x, c.y, objs[k].x, objs[k].y) <= objs[k].radius + 2 * FP) {
            sc += objs[k].weight * 12;
          }
        }
        if (sc > bestFocusScore) { bestFocusScore = sc; bestFocus = c.id; }
      }
      focusTargetId = bestFocus;
      const focusContact = focusTargetId ? liveById.get(focusTargetId) : null;

      // Enemy drone tracking for Scout AA
      let bestEnemyDrone = null, bestEnemyDroneD = Infinity;
      for (let i = 0; i < contacts.length; i++) {
        if (!rules.units[contacts[i].kind].air) continue;
        const refX = scouts.length ? scouts[0].x : (centreObj ? centreObj.x : mySpawn[0]);
        const refY = scouts.length ? scouts[0].y : (centreObj ? centreObj.y : mySpawn[1]);
        const dd = dist(refX, refY, contacts[i].x, contacts[i].y);
        if (dd < bestEnemyDroneD) { bestEnemyDroneD = dd; bestEnemyDrone = contacts[i]; }
      }

      // 6. Pick Persistent Centre Anchor with Dynamic HP-Sharing Handoff
      const anchorPool = apcs.length ? apcs : (mbts.length ? mbts : (engs.length ? engs : scouts));
      if (centreObj && anchorPool.length > 0) {
        const curA = anchorPool.find(u => u.id === centreAnchorId);
        const curWoundedSwap = curA && (curA.hp / Math.max(1, curA.maxHp)) < 0.45 &&
          anchorPool.some(u => u.id !== curA.id && u.hp >= curA.hp + 45 && dist(u.x, u.y, centreObj.x, centreObj.y) <= centreObj.radius + 12 * FP);
        if (!curA || curWoundedSwap || (dist(curA.x, curA.y, centreObj.x, centreObj.y) > centreObj.radius + 10 * FP && myOnObj[centreIdx] > 0)) {
          let bestU = null, bestD = Infinity;
          for (let i = 0; i < anchorPool.length; i++) {
            const u = anchorPool[i];
            const d = dist(u.x, u.y, centreObj.x, centreObj.y);
            const hpF = u.hp / Math.max(1, u.maxHp);
            const scoreD = d - (d <= centreObj.radius ? 6 * FP : 0) - hpF * 8 * FP;
            if (scoreD < bestD) { bestD = scoreD; bestU = u; }
          }
          centreAnchorId = bestU ? bestU.id : 0;
        }
      } else {
        centreAnchorId = 0;
      }

      // Best strategic hunt target (for anti-kite assault or cleanup!)
      let globalHuntPt = null, globalHuntField = null;
      // Priority 1: Live or remembered enemy missile/artillery carrier!
      let bestHighVal = null, bestHVD = Infinity;
      for (const m of enemyMem.values()) {
        if (m.kind !== "missile" && m.kind !== "artillery") continue;
        const d = mbts.length ? dist(mbts[0].x, mbts[0].y, m.x, m.y) : dist(mySpawn[0], mySpawn[1], m.x, m.y);
        const scD = d - (m.live ? 12 * FP : 0);
        if (scD < bestHVD) { bestHVD = scD; bestHighVal = m; }
      }
      if (bestHighVal && (enemyIsPureKite || centreSecure || !centreThreatened)) {
        globalHuntPt = [bestHighVal.x, bestHighVal.y];
      } else if (nearObj && enOwnedObj[nearFlankIdx]) {
        globalHuntPt = [nearObj.x, nearObj.y];
        globalHuntField = nearObj.field;
      } else if (farObj && enOwnedObj[farFlankIdx]) {
        globalHuntPt = [farObj.x, farObj.y];
        globalHuntField = farObj.field;
      } else {
        let bestM = null, bestMD = Infinity;
        for (const m of enemyMem.values()) {
          if (rules.units[m.kind].air) continue;
          const dm = centreObj ? dist(m.x, m.y, centreObj.x, centreObj.y) : dist(m.x, m.y, mySpawn[0], mySpawn[1]);
          if (dm < bestMD) { bestMD = dm; bestM = m; }
        }
        if (bestM) globalHuntPt = [bestM.x, bestM.y];
        else if (enemyIsPureKite) { globalHuntPt = enemySpawn; globalHuntField = enemySpawnField; }
        else if (farObj && !aheadComfortable) { globalHuntPt = [farObj.x, farObj.y]; globalHuntField = farObj.field; }
      }

      // Decide MBT Strategic Mode:
      // - "assault_kite": enemy has live/inferred missile or artillery and no heavy contesting Centre -> WOLF-PACK RUSH!
      // - "standoff": we have a spotter AND enemy has heavy ground threats -> snipe from 29-31t!
      // - "centre": united 3-MBT fist holding Centre in a wide concave (NEVER split off before main fight is won!)
      // - "cleanup": only detach spare when safe/decisive or behindUrgent!
      const mbtRole = new Map();
      const liveEnemyHeavyNow = contacts.some(c => c.kind === "mbt" || c.kind === "apc");
      // Keep assault active while actively taking missile fire or hunting a live/recent missile carrier;
      // expire inferredEnemyMissile if no missile hit for 700 ticks (missile dead or wandered off).
      if (inferredEnemyMissile && tick - lastMissileHitTick > 700 && liveKiteCount === 0) {
        inferredEnemyMissile = false;
      }
      const wantAssaultKite = !liveEnemyHeavyNow && (
        enemyIsPureKite ||
        (liveKiteCount > 0 && enemyGroundHeaviesSeen === 0 && tick > 160) ||
        (inferredEnemyMissile && liveHeavyNearCentre === 0)
      );

      // Build sweep target when assaulting unseen missile carriers (bestHighVal -> enemySpawn -> farObj -> corners)
      let kiteHuntPt = (bestHighVal && (enemyIsPureKite || centreSecure || !centreThreatened))
        ? [bestHighVal.x, bestHighVal.y]
        : null;
      let kiteHuntField = null;
      if (wantAssaultKite && !kiteHuntPt) {
        const sweepList = [{ pt: enemySpawn, field: enemySpawnField }];
        if (farObj) sweepList.push({ pt: [farObj.x, farObj.y], field: farObj.field });
        const ex = enemySpawn[0], ey = enemySpawn[1];
        const c1 = clampPassable(ex, fxClamp(ey - 28 * FP, 4 * FP, (H - 4) * FP), 6);
        const c2 = clampPassable(ex, fxClamp(ey + 28 * FP, 4 * FP, (H - 4) * FP), 6);
        sweepList.push({ pt: c1, field: null }, { pt: c2, field: null });
        const curSw = sweepList[kiteSweepIdx % sweepList.length];
        const reached = mbts.some(m => dist(m.x, m.y, curSw.pt[0], curSw.pt[1]) < 14 * FP);
        if (reached && tick - kiteSweepTick > 80) {
          kiteSweepIdx = (kiteSweepIdx + 1) % sweepList.length;
          kiteSweepTick = tick;
        }
        const nextSw = sweepList[kiteSweepIdx % sweepList.length];
        kiteHuntPt = nextSw.pt;
        kiteHuntField = nextSw.field;
      }

      const canSnipeEnemies = haveSpotter && (
        (!centreOpen && liveEnemyNearCentre + memEnemyNearCentre > 0) ||
        (outnumberedOnMbts && liveHeavyNearCentre >= mbts.length && ticksLeft > 850 && !behindUrgent) ||
        (outnumberedOnMbts && focusContact && focusContact.kind === "mbt" && !centreConfirmedOurs && ticksLeft > 950)
      );

      // In 3x MBT without a spotter, NEVER split a tank to a distant weight-1 flank while enemy heavies are unaccounted!
      const enemyHeaviesStillDangerous = !haveSpotter && !wantAssaultKite && !behindUrgent &&
        (liveHeavyNearCentre > 0 || !enemyAllAccounted || enemyGroundHeaviesSeen >= 2);
      const allowFlankDetach = !enemyHeaviesStillDangerous ||
        (behindUrgent && mbts.length >= 2) ||
        (nearObj && nearObj.weight >= 2 && dist(nearObj.x, nearObj.y, centreObj ? centreObj.x : mySpawn[0], centreObj ? centreObj.y : mySpawn[1]) <= 22 * FP && mbts.length >= 3 && tick > 650 && !centreThreatened);

      if (wantAssaultKite) {
        // WOLF-PACK ANTI-KITE ASSAULT: MBTs (3.5 t/s) are FASTER than missiles (3.0 t/s)!
        // If we're actively taking missile fire, ALL MBTs charge together to trap & delete the missile carrier(s)!
        const activeMissileFire = tick - lastMissileHitTick < 280;
        for (let i = 0; i < mbts.length; i++) {
          const u = mbts[i];
          if (!activeMissileFire && scouts.length === 0 && centreObj && centreOpen && u.id === centreAnchorId && mbts.length >= 2 && scoreDiff < 800) {
            mbtRole.set(u.id, { mode: "centre", obj: centreObj, huntPt: null, huntField: null });
          } else {
            mbtRole.set(u.id, { mode: "assault_kite", obj: centreObj, huntPt: kiteHuntPt || enemySpawn, huntField: kiteHuntField || enemySpawnField });
          }
        }
      } else if (canSnipeEnemies) {
        for (let i = 0; i < mbts.length; i++) {
          mbtRole.set(mbts[i].id, { mode: "standoff", obj: centreObj, huntPt: null, huntField: null });
        }
      } else if (!centreSecure || mbts.length <= 1 || !allowFlankDetach) {
        const preOpenStage = !centreOpen && tick < centreOpensAt - 95 && haveSpotter && !enemyHoldingCentre;
        for (let i = 0; i < mbts.length; i++) {
          mbtRole.set(mbts[i].id, {
            mode: preOpenStage ? "standoff" : "centre",
            obj: centreObj, huntPt: null, huntField: null
          });
        }
      } else {
        // Safe to detach 1 spare MBT while anchor + wing hold Centre!
        const spares = [];
        for (let i = 0; i < mbts.length; i++) {
          if (mbts[i].id === centreAnchorId) {
            mbtRole.set(mbts[i].id, { mode: "centre", obj: centreObj, huntPt: null, huntField: null });
          } else {
            spares.push(mbts[i]);
          }
        }
        let chosenFlank = spares.find(u => u.id === flankAnchorId);
        if (!chosenFlank && spares.length > 0 && nearObj) chosenFlank = spares[0];
        flankAnchorId = chosenFlank ? chosenFlank.id : 0;

        for (let i = 0; i < spares.length; i++) {
          const sp = spares[i];
          const scoutHoldingNear = nearObj && scouts.some(s => dist(s.x, s.y, nearObj.x, nearObj.y) <= nearObj.radius + 8 * FP);
          if (sp.id === flankAnchorId && nearObj && myOnObj[nearFlankIdx] === 0 && !scoutHoldingNear) {
            mbtRole.set(sp.id, { mode: "hold_flank", obj: nearObj, huntPt: null, huntField: null });
          } else if (globalHuntPt && !enemyHeaviesStillDangerous) {
            mbtRole.set(sp.id, { mode: "hunt", obj: null, huntPt: globalHuntPt, huntField: globalHuntField });
          } else {
            mbtRole.set(sp.id, { mode: "centre", obj: centreObj, huntPt: null, huntField: null });
          }
        }
      }

      // Compute DYNAMIC LATERAL-SORTED TRUE CONCAVE around Centre (zero path-crossing, center recessed, wings forward!)
      const mbtCentreSlotPos = new Map();
      const mbtSlotOff = new Map();
      if (centreObj) {
        const fightAxis = enemyCentreCnt > 0
          ? angleTo(centreObj.x, centreObj.y, enemyCentreSumX / enemyCentreCnt, enemyCentreSumY / enemyCentreCnt)
          : angleTo(centreObj.x, centreObj.y, enemySpawn[0], enemySpawn[1]);
        const sideAxis = angNorm(fightAxis + 1024);
        const sideCos = fxCos(sideAxis) / FP, sideSin = fxSin(sideAxis) / FP;
        const centreMbts = mbts.filter(u => mbtRole.get(u.id)?.mode === "centre").slice().sort((a, b) => {
          const pa = (a.x - centreObj.x) * sideCos + (a.y - centreObj.y) * sideSin;
          const pb = (b.x - centreObj.x) * sideCos + (b.y - centreObj.y) * sideSin;
          return pa - pb;
        });
        const nC = centreMbts.length;
        const slotVals = nC === 1 ? [0] : nC === 2 ? [-1, 1] : [-1, 0, 1];
        const latSpread = isUrban ? Math.min(2.8 * FP, centreObj.radius * 0.68) : Math.min(3.1 * FP, centreObj.radius * 0.74);
        for (let i = 0; i < nC; i++) {
          const u = centreMbts[i];
          const sl = slotVals[i] ?? 0;
          mbtSlotOff.set(u.id, sl);
          const lat = sl * latSpread;
          // True concave arc: center tank recessed (-1.6t), wings forward (-0.5t) -> ALL 3 guns have clear LOS!
          const fwd = (nC >= 3 && sl === 0 ? -1.6 : -0.5) * FP;
          const rawX = Math.round(centreObj.x + fxMul(lat, fxCos(sideAxis)) + fxMul(fwd, fxCos(fightAxis)));
          const rawY = Math.round(centreObj.y + fxMul(lat, fxSin(sideAxis)) + fxMul(fwd, fxSin(fightAxis)));
          let slotPt = clampInsideObj(rawX, rawY, centreObj, 0.78);
          if (!isUrban) {
            const stx = slotPt[0] >> FP_SHIFT, sty = slotPt[1] >> FP_SHIFT;
            let bestSc = -1e9, bestP = slotPt;
            for (let dy = -1; dy <= 1; dy++) {
              for (let dx = -1; dx <= 1; dx++) {
                const nx = stx + dx, ny = sty + dy;
                if (!passableTile(nx, ny)) continue;
                const wx = tileCenter(nx), wy = tileCenter(ny);
                if (dist(wx, wy, centreObj.x, centreObj.y) > centreObj.radius * 0.80) continue;
                const ti = ny * W + nx;
                const sc = ground[ti] * 0.35 + (terrain[ti] === 1 ? 6 : 0) - Math.hypot(dx, dy) * 1.5;
                if (sc > bestSc) { bestSc = sc; bestP = [wx, wy]; }
              }
            }
            slotPt = bestP;
          }
          mbtCentreSlotPos.set(u.id, slotPt);
        }
      }

      // 7. Priority-ordered unit processing for predictive zero-bump collision avoidance!
      // Stationary / anchored / front-most units plan FIRST; trailing units see their planned next-tick coords!
      const orderedUnits = aliveOwn.slice().sort((a, b) => {
        const sa = rules.units[a.kind], sb = rules.units[b.kind];
        if (!!sa.air !== !!sb.air) return sa.air ? 1 : -1;
        const aAnc = a.id === centreAnchorId ? 0 : 1;
        const bAnc = b.id === centreAnchorId ? 0 : 1;
        if (aAnc !== bAnc) return aAnc - bAnc;
        const da = centreObj ? dist(a.x, a.y, centreObj.x, centreObj.y) : dist(a.x, a.y, enemySpawn[0], enemySpawn[1]);
        const db = centreObj ? dist(b.x, b.y, centreObj.x, centreObj.y) : dist(b.x, b.y, enemySpawn[0], enemySpawn[1]);
        return da - db;
      });

      // Prune arrived pending shells & build committed damage map for zero-overkill focus fire!
      const nextPending = [];
      const committedDmg = new Map();
      for (let pi = 0; pi < pendingShells.length; pi++) {
        const ps = pendingShells[pi];
        if (ps.arriveTick >= tick) {
          nextPending.push(ps);
          committedDmg.set(ps.targetId, (committedDmg.get(ps.targetId) || 0) + ps.dmg);
        }
      }
      pendingShells = nextPending;

      const plannedPos = new Map();
      let aStarBudget = 1;
      const orders = [];

      for (let ui = 0; ui < orderedUnits.length; ui++) {
        const u = orderedUnits[ui];
        const spec = rules.units[u.kind];
        const st = unitMem.get(u.id);
        const order = { id: u.id };

        const hpRatio = u.hp / Math.max(1, u.maxHp);
        const isStunned = (u.stunnedUntil ?? 0) > tick;
        const underBlindFire = tick < st.underBlindFireUntil;

        // ---------- A. Target Evaluation ----------
        let bestShoot = null, bestShootScore = -1e9;
        let bestBlocked = null, bestBlockedScore = -1e9;
        let nearestThreat = null, nearestThreatD = Infinity;
        let nearestEnemy = null, nearestEnemyD = Infinity;

        for (let ci = 0; ci < contacts.length; ci++) {
          const c = contacts[ci];
          const cs = rules.units[c.kind];
          const d = dist(u.x, u.y, c.x, c.y);
          if (d < nearestEnemyD) { nearestEnemyD = d; nearestEnemy = c; }
          const canHurtUs = spec.air
            ? (cs.gun.antiAir || cs.secondary?.antiAir || !!cs.gun.lockTicks)
            : (cs.gun.mode !== "none" || !!cs.secondary);
          if (canHurtUs && d < nearestThreatD) { nearestThreatD = d; nearestThreat = c; }

          if (spec.gun.mode === "direct" && !spec.gun.lockTicks) {
            if (cs.air && !spec.gun.antiAir) continue;
            const memE = enemyMem.get(c.id);
            const aimPt = predictTarget(u, spec.gun.shellSpeed, c, memE);
            const expDmg = expectedDamage(spec.gun.damage, c, u.x, u.y);
            const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
            // hpFrac is rounded to nearest 1/8th -> true HP can be up to hpEst + cs.hp/16!
            const hpUpper = Math.min(cs.hp, hpEst + ((cs.hp + 15) >> 4));
            const comm = committedDmg.get(c.id) || 0;
            const effHpUpper = hpUpper - comm;
            const effHp = hpEst - comm;

            let ts = expDmg * 2.3 - (d / FP) * 0.7;
            if (effHpUpper <= 0) {
              // Guaranteed dead even at upper quantization bound — switch to next target!
              ts -= 280;
            } else {
              if (c.id === focusTargetId) ts += (effHp <= 90 ? 110 : 75);
              if (effHpUpper <= expDmg) ts += 165; // guaranteed kill shot!
              else if (effHp <= expDmg * 2) ts += 55;
            }
            if (cs.air && spec.gun.antiAir) ts += 110; // scout prioritizes deleting drones!
            if (c.kind === "missile") ts += 48;
            else if (c.kind === "artillery") ts += 38;
            else if (c.kind === "engineer") ts += 26;
            else if (c.kind === "apc") ts += 24;
            else if (c.kind === "scout") ts += 28;
            else if (c.kind === "mbt") ts += (expDmg >= 15 ? 25 : -15);
            for (let k = 0; k < objs.length; k++) {
              if (dist(c.x, c.y, objs[k].x, objs[k].y) <= objs[k].radius + 2 * FP) ts += objs[k].weight * 10;
            }

            const chk = checkDirectBallistics(u, spec, spec.gun, aimPt[0], aimPt[1], c, aliveOwn, 0);
            if (chk.ok) {
              if (ts > bestShootScore) {
                bestShootScore = ts;
                bestShoot = { c, aimPt, chk, expDmg, hpEst, d };
              }
            } else if ((chk.reason === "ff" || chk.reason === "terrain") && d <= (chk.maxCenterR || spec.gun.maxRange) * 1.05) {
              if (ts > bestBlockedScore) {
                bestBlockedScore = ts;
                bestBlocked = { c, aimPt, chk, expDmg, hpEst, d };
              }
            }
          }
        }

        // Nearest remembered ground enemy (or any for drone/AA)
        let nearestMem = null, nearestMemD = Infinity;
        for (const m of enemyMem.values()) {
          if (rules.units[m.kind].air && !spec.gun.antiAir && !spec.gun.lockTicks && !spec.air) continue;
          const d = dist(u.x, u.y, m.x, m.y);
          if (d < nearestMemD) { nearestMemD = d; nearestMem = m; }
        }

        // ---------- B. Incoming Artillery Evasion ----------
        let evadeGoal = null;
        for (let ii = 0; ii < incoming.length; ii++) {
          const inc = incoming[ii];
          const dInc = dist(u.x, u.y, inc.x, inc.y);
          if (dInc < 4.8 * FP) {
            const awayAng = angleTo(inc.x, inc.y, u.x, u.y);
            const perp1 = angNorm(awayAng + 1024), perp2 = angNorm(awayAng - 1024);
            let bestAng = awayAng;
            if (dInc > 1.5 * FP) {
              const cands = [awayAng, perp1, perp2];
              let bScore = -1e9;
              for (const a of cands) {
                const gx = u.x + fxMul(6 * FP, fxCos(a)), gy = u.y + fxMul(6 * FP, fxSin(a));
                if (!spec.air && !passableTile(gx >> FP_SHIFT, gy >> FP_SHIFT)) continue;
                const align = -Math.abs(angDiff(u.heading, a));
                const awayBonus = a === awayAng ? 250 : 0;
                if (align + awayBonus > bScore) { bScore = align + awayBonus; bestAng = a; }
              }
            }
            evadeGoal = [
              fxClamp(u.x + fxMul(7 * FP, fxCos(bestAng)), 2 * FP, (W - 2) * FP),
              fxClamp(u.y + fxMul(7 * FP, fxSin(bestAng)), 2 * FP, (H - 2) * FP)
            ];
            break;
          }
        }

        // ---------- C. Role-Based Movement Selection ----------
        let goal = null;
        let prefField = null;
        let wantHalt = false;
        let wantReverse = false;
        let slowMove = false;
        // Optimal Front-Armor Bisector: weighted vector mean of all armed enemies within 32t!
        // Keeps ALL threats inside our ±60 deg front glacis (20 armor vs 10 side)!
        let faceThreatAng = undefined;
        let fSumX = 0, fSumY = 0;
        for (let ci = 0; ci < contacts.length; ci++) {
          const c = contacts[ci];
          const cs = rules.units[c.kind];
          if (cs.air) continue;
          const gDmg = Math.max(cs.gun.damage || 0, cs.secondary?.damage || 0);
          if (gDmg <= 0) continue;
          const dC = dist(u.x, u.y, c.x, c.y);
          if (dC > 33 * FP) continue;
          const w = gDmg / Math.max(4.0, dC / FP);
          const a = angleTo(u.x, u.y, c.x, c.y);
          fSumX += (fxCos(a) / FP) * w;
          fSumY += (fxSin(a) / FP) * w;
        }
        if (fSumX !== 0 || fSumY !== 0) {
          faceThreatAng = Math.round((Math.atan2(fSumY, fSumX) / TWO_PI) * FULL) & MASK;
        } else if (bestShoot) {
          faceThreatAng = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
        } else if (nearestThreat) {
          faceThreatAng = angleTo(u.x, u.y, nearestThreat.x, nearestThreat.y);
        }

        if (evadeGoal) {
          goal = evadeGoal;
        } else if (u.kind === "drone") {
          // ===== DRONE: Permanent 36t aerial vision, zero-AA close-recon, AA-safe evasion, smoke bypass =====
          // 1. AA Threat Envelope (skip completely once enemyZeroAAConfirmed!)
          let dangerX = 0, dangerY = 0, inAADanger = false;
          if (!enemyZeroAAConfirmed) {
            const enemyHasSpotterForMissile = enemyKindsSeen.has("drone") || enemyKindsSeen.has("scout");
            const missileReloadingSafe = (tick - lastEnemyMissileFireEst) < 120;
            for (const m of enemyMem.values()) {
              if (tick - m.lastSeen > 120) continue;
              const ms = rules.units[m.kind];
              let safeR = 0;
              if (ms.gun.antiAir) safeR = ms.gun.maxRange + 5.8 * FP; // 23.8t from scout, 19.8t from APC
              else if (ms.secondary?.antiAir) safeR = ms.secondary.maxRange + 5.0 * FP;
              else if (ms.gun.lockTicks) {
                // Missile only locks if enemy side SEES our drone!
                if (enemyHasSpotterForMissile && !missileReloadingSafe) {
                  // Only dangerous if enemy drone/scout is within ~34t of our drone
                  let enemySeesMe = false;
                  for (const sp of enemyMem.values()) {
                    if (tick - sp.lastSeen > 100) continue;
                    const sps = rules.units[sp.kind];
                    if (dist(u.x, u.y, sp.x, sp.y) < sps.sensorRange + 2 * FP) { enemySeesMe = true; break; }
                  }
                  safeR = enemySeesMe ? (ms.gun.maxRange + 2.5 * FP) : (ms.sensorRange + 5.0 * FP);
                } else {
                  safeR = ms.sensorRange + 5.0 * FP; // 23t (missile can't see drone without spotter!)
                }
              }
              if (safeR <= 0) continue;
              const d = dist(u.x, u.y, m.x, m.y);
              if (d < safeR) {
                inAADanger = true;
                const ang = angleTo(m.x, m.y, u.x, u.y);
                const mag = (safeR - d) / FP + 5;
                dangerX += (fxCos(ang) / FP) * mag;
                dangerY += (fxSin(ang) / FP) * mag;
              }
            }
          }

          if (inAADanger) {
            const escapeAng = Math.round((Math.atan2(dangerY, dangerX) / TWO_PI) * FULL) & MASK;
            goal = [u.x + fxMul(10 * FP, fxCos(escapeAng)), u.y + fxMul(10 * FP, fxSin(escapeAng))];
          } else if (tick - globalBlindFireTick < 65 && globalBlindFireTarget && contacts.length === 0) {
            // Emergency blind-fire illumination! Sprint immediately toward hidden shooter!
            goal = globalBlindFireTarget;
          } else {
            // Choose primary spot target: prioritize focus target / unseen recent ghost / missiles / MBTs
            let spotTarget = null, spotPri = -1e9;
            for (const m of enemyMem.values()) {
              if (rules.units[m.kind].air && enemyMem.size > 1) continue;
              const age = tick - m.lastSeen;
              let p = m.live ? 26 : (52 - age * 0.14); // strongly refresh recently lost ghosts!
              if (m.id === focusTargetId) p += 32;
              if (m.kind === "missile") p += 52;
              else if (m.kind === "artillery") p += 46;
              else if (m.kind === "mbt") p += 38;
              else if (m.kind === "apc") p += 32;
              else if (m.kind === "scout") p += 26;
              else if (m.kind === "engineer") p += 22;
              // Prefer enemies closest to our MBTs so our MBTs never lose sight during a fight!
              if (mbts.length > 0) {
                const dm = dist(mbts[0].x, mbts[0].y, m.x, m.y) / FP;
                if (dm < 36) p += (36 - dm) * 0.9;
              }
              if (p > spotPri) { spotPri = p; spotTarget = m; }
            }

            if (spotTarget) {
              // Check if smoke is blocking our LOS to spotTarget -> orbit around smoke tangent!
              let blockingSmoke = null;
              if (rules.smokeBlocksAir && smokes.length > 0) {
                for (let si = 0; si < smokes.length; si++) {
                  const sm = smokes[si];
                  if (segmentHitT(u.x, u.y, spotTarget.x, spotTarget.y, sm.x, sm.y, sm.radius + 0.6 * FP) !== null) {
                    blockingSmoke = sm;
                    break;
                  }
                }
              }

              // Standoff distance: fearless 13t vs confirmed zero-AA (punches through forest & fog!), 26t otherwise!
              const desiredStand = enemyZeroAAConfirmed ? 13.5 * FP : (enemyHasAA ? 26.5 * FP : 20.5 * FP);
              const dT = dist(u.x, u.y, spotTarget.x, spotTarget.y);

              if (blockingSmoke) {
                const toSm = angleTo(u.x, u.y, blockingSmoke.x, blockingSmoke.y);
                const perpA = angNorm(toSm + 1024 * st.wing);
                goal = [
                  blockingSmoke.x + fxMul(blockingSmoke.radius + 5.5 * FP, fxCos(perpA)),
                  blockingSmoke.y + fxMul(blockingSmoke.radius + 5.5 * FP, fxSin(perpA))
                ];
              } else if (dT > desiredStand + 2.5 * FP) {
                goal = [spotTarget.x, spotTarget.y];
              } else if (dT < desiredStand - 3.5 * FP) {
                const awayA = angleTo(spotTarget.x, spotTarget.y, u.x, u.y);
                goal = [u.x + fxMul(8 * FP, fxCos(awayA)), u.y + fxMul(8 * FP, fxSin(awayA))];
              } else {
                // Orbit smoothly on the side between target and our MBTs to keep widest possible coverage
                const toT = angleTo(u.x, u.y, spotTarget.x, spotTarget.y);
                const orbitA = angNorm(toT + 1024);
                goal = [u.x + fxMul(6 * FP, fxCos(orbitA)), u.y + fxMul(6 * FP, fxSin(orbitA))];
              }
            } else {
              // Aggressive opening recon sweep: straight over Centre -> enemy approach -> flanks!
              const midToEn = centreObj
                ? [Math.round((centreObj.x + enemySpawn[0]) * 0.5), Math.round((centreObj.y + enemySpawn[1]) * 0.5)]
                : enemySpawn;
              if (tick < 190 && centreObj) {
                goal = midToEn;
              } else {
                const patrolPts = [];
                if (centreObj) patrolPts.push([centreObj.x, centreObj.y]);
                patrolPts.push(midToEn);
                if (farObj) patrolPts.push([farObj.x, farObj.y]);
                if (nearObj) patrolPts.push([nearObj.x, nearObj.y]);
                patrolPts.push(enemySpawn);
                goal = patrolPts[Math.floor(tick / 200) % patrolPts.length];
              }
            }
          }
        } else if (u.kind === "scout") {
          // ===== SCOUT: Fast Flank Banker + Drone Assassin + Backup 30t Spotter =====
          const damaged = hpRatio < 0.45;
          // Nearest dangerous heavy ground enemy (MBT 30t gun, APC 14t gun)
          let nearHeavy = null, nearHeavyD = Infinity;
          for (let ci = 0; ci < contacts.length; ci++) {
            const c = contacts[ci];
            if (c.kind !== "mbt" && c.kind !== "apc") continue;
            const d = dist(u.x, u.y, c.x, c.y);
            if (d < nearHeavyD) { nearHeavyD = d; nearHeavy = c; }
          }
          // Check if enemy drone is huntable without suiciding into an enemy MBT
          let droneHuntSafe = false;
          if (bestEnemyDrone && !damaged && bestEnemyDroneD < 34 * FP) {
            droneHuntSafe = true;
            for (let ci = 0; ci < contacts.length; ci++) {
              const c = contacts[ci];
              if (c.kind === "mbt" && dist(c.x, c.y, bestEnemyDrone.x, bestEnemyDrone.y) < 19 * FP) {
                droneHuntSafe = false;
                break;
              }
            }
          }

          const nearSafe = nearObj && !contacts.some(c => !rules.units[c.kind].air && dist(c.x, c.y, nearObj.x, nearObj.y) < nearObj.radius + 17 * FP);
          const farSafe = farObj && !enOwnedObj[farFlankIdx] && !contacts.some(c => !rules.units[c.kind].air && dist(c.x, c.y, farObj.x, farObj.y) < farObj.radius + 17 * FP);
          const centreEmptySafe = centreObj && centreOpen && myOnObj[centreIdx] === 0 && !centreThreatened && (enemyIsPureKite || mbts.length === 0 || drones.length === 0);

          if (nearHeavy && nearHeavyD < (nearHeavy.kind === "mbt" ? (damaged ? 28 * FP : 23 * FP) : 16 * FP)) {
            // Kite cleanly away from enemy MBT/APC!
            const awayA = angleTo(nearHeavy.x, nearHeavy.y, u.x, u.y);
            // Bias escape toward safe flank if possible
            goal = clampPassable(u.x + fxMul(10 * FP, fxCos(awayA)), u.y + fxMul(10 * FP, fxSin(awayA)), 4);
          } else if (underBlindFire && damaged) {
            const backA = angleTo(globalBlindFireTarget ? globalBlindFireTarget[0] : enemySpawn[0], globalBlindFireTarget ? globalBlindFireTarget[1] : enemySpawn[1], u.x, u.y);
            goal = clampPassable(u.x + fxMul(10 * FP, fxCos(backA)), u.y + fxMul(10 * FP, fxSin(backA)), 4);
          } else if (droneHuntSafe) {
            // Priority AA Assassin: sprint to 14t of enemy drone and 2-shot delete it!
            const dDr = dist(u.x, u.y, bestEnemyDrone.x, bestEnemyDrone.y);
            if (dDr > spec.gun.maxRange * 0.78) {
              goal = [bestEnemyDrone.x, bestEnemyDrone.y];
            } else {
              wantHalt = true;
            }
          } else if (centreEmptySafe) {
            if (dist(u.x, u.y, centreObj.x, centreObj.y) > centreObj.radius * 0.60) {
              goal = [centreObj.x, centreObj.y];
              prefField = centreObj.field;
            } else {
              wantHalt = true;
            }
          } else if (nearObj && nearSafe && (myOnObj[nearFlankIdx] === 0 || dist(u.x, u.y, nearObj.x, nearObj.y) <= nearObj.radius)) {
            // Hold nearFlank solidly (100% capture duty cycle!)
            if (dist(u.x, u.y, nearObj.x, nearObj.y) > nearObj.radius * 0.62) {
              goal = [nearObj.x, nearObj.y];
              prefField = nearObj.field;
            } else {
              wantHalt = true;
            }
          } else if (drones.length === 0 && nearestMem && dist(u.x, u.y, nearestMem.x, nearestMem.y) > 26 * FP) {
            // If our drone died, scout takes backup 30t spotting duty at safe 25t standoff!
            goal = [nearestMem.x, nearestMem.y];
          } else if (bestShoot && bestShoot.c.kind !== "mbt" && !damaged) {
            if (bestShoot.d > spec.gun.maxRange * 0.78) goal = [bestShoot.c.x, bestShoot.c.y];
            else wantHalt = true;
          } else if (farSafe) {
            if (dist(u.x, u.y, farObj.x, farObj.y) > farObj.radius * 0.62) {
              goal = [farObj.x, farObj.y];
              prefField = farObj.field;
            } else {
              wantHalt = true;
            }
          } else if (nearObj && nearSafe) {
            if (dist(u.x, u.y, nearObj.x, nearObj.y) > nearObj.radius * 0.62) {
              goal = [nearObj.x, nearObj.y];
              prefField = nearObj.field;
            } else {
              wantHalt = true;
            }
          } else if (centreObj && !centreThreatened) {
            goal = [centreObj.x, centreObj.y];
            prefField = centreObj.field;
          } else {
            wantHalt = true;
          }
        } else if (u.kind === "apc") {
          const criticalHp = hpRatio < 0.35;
          if (criticalHp && nearestThreat && nearestThreatD < 20 * FP && u.id !== centreAnchorId) {
            const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
            goal = [u.x + fxMul(10 * FP, fxCos(awayA)), u.y + fxMul(10 * FP, fxSin(awayA))];
            wantReverse = true;
          } else if (centreObj && tick >= centreOpensAt - 120) {
            if (dist(u.x, u.y, centreObj.x, centreObj.y) > centreObj.radius * 0.60) {
              goal = [centreObj.x, centreObj.y];
              prefField = centreObj.field;
            } else wantHalt = true;
          } else if (nearObj) {
            if (dist(u.x, u.y, nearObj.x, nearObj.y) > nearObj.radius * 0.60) {
              goal = [nearObj.x, nearObj.y];
              prefField = nearObj.field;
            } else wantHalt = true;
          }
        } else if (u.kind === "missile") {
          if (u.ammo === 0 && ticksLeft > 800) st.resupplying = true;
          if (st.resupplying) {
            const cap = spec.ammo ?? 6;
            if (u.ammo >= Math.min(cap, 3)) st.resupplying = false;
            else {
              const dHome = dist(u.x, u.y, mySpawn[0], mySpawn[1]);
              if (dHome <= (rules.resupply?.radius ?? 3 * FP) * 0.75) wantHalt = true;
              else { goal = mySpawn; prefField = mySpawnField; }
            }
          }
          if (!st.resupplying) {
            if (nearestThreat && nearestThreatD < 18 * FP) {
              const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
              goal = [u.x + fxMul(10 * FP, fxCos(awayA)), u.y + fxMul(10 * FP, fxSin(awayA))];
              wantReverse = true;
            } else if (nearestEnemy) {
              if (nearestEnemyD > spec.gun.maxRange * 0.88) goal = [nearestEnemy.x, nearestEnemy.y];
              else if (nearestEnemyD < 22 * FP) {
                const awayA = angleTo(nearestEnemy.x, nearestEnemy.y, u.x, u.y);
                goal = [u.x + fxMul(8 * FP, fxCos(awayA)), u.y + fxMul(8 * FP, fxSin(awayA))];
              } else wantHalt = true;
            } else if (highSpots.length > 0) {
              goal = [highSpots[0].x, highSpots[0].y];
            } else if (centreObj) {
              const backA = angleTo(centreObj.x, centreObj.y, mySpawn[0], mySpawn[1]);
              goal = [centreObj.x + fxMul(22 * FP, fxCos(backA)), centreObj.y + fxMul(22 * FP, fxSin(backA))];
            }
          }
        } else if (u.kind === "artillery") {
          if (u.ammo === 0 && ticksLeft > 1000) st.resupplying = true;
          if (st.resupplying) {
            if (u.ammo >= 4) st.resupplying = false;
            else {
              const dHome = dist(u.x, u.y, mySpawn[0], mySpawn[1]);
              if (dHome <= (rules.resupply?.radius ?? 3 * FP) * 0.75) wantHalt = true;
              else { goal = mySpawn; prefField = mySpawnField; }
            }
          }
          if (!st.resupplying) {
            if (nearestThreat && nearestThreatD < spec.gun.minRange + 7 * FP) {
              const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
              goal = [u.x + fxMul(10 * FP, fxCos(awayA)), u.y + fxMul(10 * FP, fxSin(awayA))];
            } else if (artyPosts.length > 0) {
              const post = artyPosts[0];
              if (dist(u.x, u.y, post.x, post.y) > 3 * FP) goal = [post.x, post.y];
              else wantHalt = true;
            } else if (centreObj) {
              const backA = angleTo(centreObj.x, centreObj.y, mySpawn[0], mySpawn[1]);
              const px = centreObj.x + fxMul(32 * FP, fxCos(backA));
              const py = centreObj.y + fxMul(32 * FP, fxSin(backA));
              if (dist(u.x, u.y, px, py) > 4 * FP) goal = [px, py];
              else wantHalt = true;
            }
          }
        } else if (u.kind === "engineer") {
          if (u.charges.mine > 0 && mineSpots.length > 0 && tick < 1200) {
            let chosenMine = null;
            for (const ms of mineSpots) {
              const alreadyMined = (o.mines || []).some(m => dist(m.x, m.y, ms.x, ms.y) < 3.5 * FP);
              if (!alreadyMined) { chosenMine = ms; break; }
            }
            if (chosenMine && dist(u.x, u.y, chosenMine.x, chosenMine.y) > 1.5 * FP) goal = [chosenMine.x, chosenMine.y];
            else if (chosenMine) wantHalt = true;
          }
          if (!goal && !wantHalt) {
            if (centreObj && tick >= centreOpensAt - 120) {
              if (dist(u.x, u.y, centreObj.x, centreObj.y) > centreObj.radius * 0.65) {
                goal = [centreObj.x, centreObj.y];
                prefField = centreObj.field;
              } else wantHalt = true;
            } else if (nearObj) {
              if (dist(u.x, u.y, nearObj.x, nearObj.y) > nearObj.radius * 0.65) {
                goal = [nearObj.x, nearObj.y];
                prefField = nearObj.field;
              } else wantHalt = true;
            }
          }
        } else {
          // ===== MBT: Wide-Concave Standoff Sniper + Anti-Kite Hunter + Zero-Stalemate Anchor =====
          const role = mbtRole.get(u.id) || { mode: "centre", obj: centreObj, huntPt: null, huntField: null };
          const isCentreAnchor = u.id === centreAnchorId;
          const assignedObj = role.obj;
          const rawWing = mbtSlotOff.has(u.id) ? mbtSlotOff.get(u.id) : (st ? st.wing : 0);
          const wing = rawWing !== 0 ? rawWing : ((u.id & 1) ? 1 : -1);

          if (u.ammo === 0 && ticksLeft > 900 && mbts.length > 1 && !isCentreAnchor) st.resupplying = true;
          if (st.resupplying) {
            if (u.ammo >= 8 || ticksLeft < 600 || isCentreAnchor) st.resupplying = false;
            else {
              const dHome = dist(u.x, u.y, mySpawn[0], mySpawn[1]);
              if (dHome <= (rules.resupply?.radius ?? 3 * FP) * 0.75) wantHalt = true;
              else { goal = mySpawn; prefField = mySpawnField; }
            }
          }

          if (!st.resupplying) {
            const inAssigned = assignedObj && dist(u.x, u.y, assignedObj.x, assignedObj.y) <= assignedObj.radius * 0.82;
            const soleOnCentre = role.mode === "centre" && isCentreAnchor && centreObj && myOnObj[centreIdx] <= 1;
            const damaged = hpRatio < 0.36 && mbts.some(m => m.id !== u.id && m.hp > u.hp + 45);
            const slotTarget = (role.mode === "centre" && mbtCentreSlotPos.has(u.id))
              ? mbtCentreSlotPos.get(u.id)
              : (assignedObj ? [assignedObj.x, assignedObj.y] : null);
            const brakeTicks = Math.ceil(Math.abs(u.speed) / Math.max(1, spec.accel * 2));
            const aboutToFire = u.reload <= brakeTicks + 4;

            // 1. Friendly-Fire Lane Unblock (diagonal ±48 deg so front armor stays pointed at enemy!)
            if (bestBlocked && bestBlocked.chk.reason === "ff" && !bestShoot) {
              const blk = bestBlocked.chk.blocker;
              const toT = angleTo(u.x, u.y, bestBlocked.c.x, bestBlocked.c.y);
              let sideSign = tick < st.ffSideUntil ? st.ffSide : wing;
              if (blk && tick >= st.ffSideUntil) {
                const vx = bestBlocked.c.x - u.x, vy = bestBlocked.c.y - u.y;
                const bx = blk.x - u.x, by = blk.y - u.y;
                const cross = vx * by - vy * bx;
                sideSign = cross >= 0 ? -1 : 1;
                st.ffSide = sideSign;
                st.ffSideUntil = tick + 24;
              }
              const diagOff = isUrban ? 540 : 820; // ~48 deg front-armor on urban/bridge, ~72 deg fast lane-clear on open nature
              const sideA = angNorm(toT + diagOff * sideSign);
              let sx = u.x + fxMul(5.5 * FP, fxCos(sideA));
              let sy = u.y + fxMul(5.5 * FP, fxSin(sideA));
              if (!passableTile(sx >> FP_SHIFT, sy >> FP_SHIFT)) {
                const oppA = angNorm(toT - diagOff * sideSign);
                sx = u.x + fxMul(5.5 * FP, fxCos(oppA));
                sy = u.y + fxMul(5.5 * FP, fxSin(oppA));
              }
              goal = (soleOnCentre && centreObj) ? clampInsideObj(sx, sy, centreObj, 0.82) : clampPassable(sx, sy, 3);
            }
            // 2. SQUAD-WIDE BLIND FIRE REACTION (shatter forest/ridge one-way LOS & NEVER reverse vs missiles!)
            else if ((underBlindFire || (tick - globalBlindFireTick < 85 && !globalBlindFireIsMissile && !haveSpotter)) && !bestShoot && role.mode !== "assault_kite") {
              const threatPt = globalBlindFireTarget || (nearestMem ? [nearestMem.x, nearestMem.y] : enemySpawn);
              const toThreat = angleTo(u.x, u.y, threatPt[0], threatPt[1]);
              if (globalBlindFireIsMissile || inferredEnemyMissile) {
                // Missile hit -> NEVER reverse! Sprint straight toward enemySpawn/missile!
                goal = enemySpawn;
                prefField = enemySpawnField;
              } else if (damaged && !soleOnCentre) {
                // Wounded tank backs out in reverse (front armor locked) while healthy teammates counter-push!
                const awayA = angNorm(toThreat + HALF + 280 * wing);
                goal = clampPassable(u.x + fxMul(6.5 * FP, fxCos(awayA)), u.y + fxMul(6.5 * FP, fxSin(awayA)), 4);
                wantReverse = true;
              } else {
                // Healthy tanks COUNTER-PUSH 10t toward hidden shooter to break forest/ridge vision asymmetry!
                const crestA = angNorm(toThreat + 240 * rawWing);
                const cx = u.x + fxMul(10.0 * FP, fxCos(crestA));
                const cy = u.y + fxMul(10.0 * FP, fxSin(crestA));
                goal = clampPassable(cx, cy, 4);
              }
            }
            // 3. Wounded MBT HP-Sharing Kite (pull back slightly while staying inside firing range!)
            else if (damaged && !soleOnCentre && nearestThreat && nearestThreatD < 19 * FP && u.reload > brakeTicks + 10) {
              const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
              const rx = u.x + fxMul(6 * FP, fxCos(awayA));
              const ry = u.y + fxMul(6 * FP, fxSin(awayA));
              goal = (role.mode === "centre" && inAssigned && assignedObj)
                ? clampInsideObj(rx, ry, assignedObj, 0.84)
                : clampPassable(rx, ry, 4);
              wantReverse = true;
            }
            // 4. LIVE CLEAR SHOT: Precision Stop-and-Shoot + Range/Standoff Shoot-and-Scoot!
            else if (bestShoot) {
              const dT = bestShoot.d;
              const maxHitR = bestShoot.chk.maxCenterR || 30.8 * FP;
              const enemyIsMbt = bestShoot.c.kind === "mbt";
              const enemyIsShort = bestShoot.c.kind === "apc" || bestShoot.c.kind === "scout" || bestShoot.c.kind === "engineer";
              const enemyIsSoftLong = bestShoot.c.kind === "missile" || bestShoot.c.kind === "artillery";

              if (aboutToFire && dT > 5.0 * FP) {
                // STOP-AND-SHOOT: hard brake to 0 speed for 0-degree moveDispersion!
                wantHalt = true;
              } else if (role.mode === "assault_kite" || enemyIsSoftLong) {
                // Against missiles/artillery, KEEP PRESSING FORWARD between shots so they can't escape!
                if (dT > 18 * FP) {
                  const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
                  const offA = angNorm(toT + 1024 * wing);
                  goal = clampPassable(bestShoot.c.x + fxMul(4.5 * FP, fxCos(offA)), bestShoot.c.y + fxMul(4.5 * FP, fxSin(offA)), 4);
                } else {
                  wantHalt = true;
                }
              } else if (role.mode === "standoff" || (haveSpotter && enemyIsMbt && !inAssigned && dT > 19 * FP)) {
                // STANDOFF SHOOT-AND-SCOOT (THE 3x MBT KILLER!):
                // Target the 29.5..30.9t stealth band (or 31..34.8t with height advantage!)
                // Reverse right after firing if within 29.8t so enemy 30t muzzleReveal breaks!
                const stealthFloor = bestShoot.chk.hasHA ? 30.6 * FP : 29.8 * FP;
                const stealthCeil = maxHitR - 0.35 * FP;
                if (dT < stealthFloor && (enemyIsMbt || enemyIsShort)) {
                  const awayA = angleTo(bestShoot.c.x, bestShoot.c.y, u.x, u.y);
                  const spreadA = angNorm(awayA + 220 * wing);
                  goal = clampPassable(u.x + fxMul(5.5 * FP, fxCos(spreadA)), u.y + fxMul(5.5 * FP, fxSin(spreadA)), 4);
                  wantReverse = true;
                } else if (dT > stealthCeil) {
                  const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
                  const latA = angNorm(toT + 1024 * wing);
                  goal = clampPassable(
                    bestShoot.c.x - fxMul(stealthCeil - 0.5 * FP, fxCos(toT)) + fxMul(4.5 * FP, fxCos(latA)),
                    bestShoot.c.y - fxMul(stealthCeil - 0.5 * FP, fxSin(toT)) + fxMul(4.5 * FP, fxSin(latA)),
                    4
                  );
                } else {
                  // RIGHT INSIDE THE 30.0..30.9t STEALTH SWEET SPOT — HOLD PERFECTLY STILL AND FARM!
                  wantHalt = true;
                }
              } else if (role.mode === "centre" && centreObj && !inAssigned) {
                goal = slotTarget || [centreObj.x, centreObj.y];
                prefField = dist(u.x, u.y, centreObj.x, centreObj.y) > 7 * FP ? centreObj.field : null;
              } else if (role.mode === "hold_flank" && assignedObj && !inAssigned) {
                goal = [assignedObj.x, assignedObj.y];
                prefField = assignedObj.field;
              } else if (inAssigned) {
                // Inside objective: hold ground & angle front armor; if enemy MBT gets closer than 4t, edge back inside circle
                if (dT < 4.0 * FP && enemyIsMbt) {
                  const awayA = angleTo(bestShoot.c.x, bestShoot.c.y, u.x, u.y);
                  const rx = u.x + fxMul(2.8 * FP, fxCos(awayA));
                  const ry = u.y + fxMul(2.8 * FP, fxSin(awayA));
                  if (dist(rx, ry, assignedObj.x, assignedObj.y) <= assignedObj.radius * 0.80 && passableTile(rx >> FP_SHIFT, ry >> FP_SHIFT)) {
                    goal = [rx, ry];
                    wantReverse = true;
                  } else wantHalt = true;
                } else {
                  wantHalt = true;
                }
              } else if (dT > 24 * FP && !aheadComfortable) {
                const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
                const offA = angNorm(toT + 1024 * wing);
                goal = clampPassable(bestShoot.c.x + fxMul(4.5 * FP, fxCos(offA)), bestShoot.c.y + fxMul(4.5 * FP, fxSin(offA)), 4);
              } else {
                wantHalt = true;
              }
            }
            // 5. ENEMY IN RANGE BUT TERRAIN-OCCLUDED: Break stalemates cleanly (EVEN WHEN soleOnCentre!)
            else if (bestBlocked && bestBlocked.chk.reason === "terrain") {
              if (soleOnCentre && centreObj) {
                // Reposition WITHIN Centre capture circle to get clear ballistics (fixes m_331fa052a3c1 g1 deadlock!)
                if (!st.fireSpot || tick - st.fireSpotTick > 25) {
                  st.fireSpot = findClearFireSpot(u, spec, bestBlocked.c, aliveOwn, wing, 25 * FP, centreObj);
                  st.fireSpotTick = tick;
                }
                if (st.fireSpot && dist(u.x, u.y, st.fireSpot[0], st.fireSpot[1]) > 1.2 * FP) {
                  goal = st.fireSpot;
                } else {
                  wantHalt = true;
                }
              } else if (role.mode === "hold_flank" && inAssigned && aheadComfortable) {
                wantHalt = true;
              } else if (role.mode === "standoff") {
                if (!st.fireSpot || tick - st.fireSpotTick > 25) {
                  st.fireSpot = findClearFireSpot(u, spec, bestBlocked.c, aliveOwn, wing, 29.0 * FP, null);
                  st.fireSpotTick = tick;
                }
                goal = st.fireSpot || [bestBlocked.c.x, bestBlocked.c.y];
              } else if (role.mode === "centre" && centreObj && !inAssigned) {
                goal = slotTarget || [centreObj.x, centreObj.y];
                prefField = dist(u.x, u.y, centreObj.x, centreObj.y) > 7 * FP ? centreObj.field : null;
              } else {
                const toT = angleTo(u.x, u.y, bestBlocked.c.x, bestBlocked.c.y);
                const latA = angNorm(toT + 1024 * wing);
                goal = clampPassable(bestBlocked.c.x + fxMul(5.0 * FP, fxCos(latA)), bestBlocked.c.y + fxMul(5.0 * FP, fxSin(latA)), 4);
              }
            }
            // 6. STRATEGIC ROLE EXECUTION (Standoff positioning, Anti-Kite assault, Centre hold, Flank/Hunt)
            else {
              if (role.mode === "standoff") {
                const refTgt = focusContact || nearestMem;
                if (refTgt) {
                  const dRef = dist(u.x, u.y, refTgt.x, refTgt.y);
                  // Compute standoff firing spot at 29.2t on our wing!
                  if (!st.fireSpot || tick - st.fireSpotTick > 25 || dist(st.fireSpot[0], st.fireSpot[1], refTgt.x, refTgt.y) > 31.0 * FP) {
                    st.fireSpot = findClearFireSpot(u, spec, refTgt, aliveOwn, wing, 29.5 * FP, null);
                    st.fireSpotTick = tick;
                  }
                  if (st.fireSpot) {
                    if (dist(u.x, u.y, st.fireSpot[0], st.fireSpot[1]) > 1.8 * FP) {
                      goal = st.fireSpot;
                    } else {
                      wantHalt = true;
                    }
                  } else if (dRef > 28 * FP) {
                    // Advance in wide wing echelon toward refTgt
                    const toT = angleTo(u.x, u.y, refTgt.x, refTgt.y);
                    const latA = angNorm(toT + 1024 * wing);
                    goal = clampPassable(refTgt.x + fxMul(5.5 * FP, fxCos(latA)), refTgt.y + fxMul(5.5 * FP, fxSin(latA)), 4);
                  } else {
                    wantHalt = true;
                  }
                } else if (overlookSpots.length > 0) {
                  // Stage on our wing's highest-scoring precomputed Centre overlook!
                  let pick = overlookSpots.find(s => s.wing === wing) || overlookSpots[0];
                  if (dist(u.x, u.y, pick.x, pick.y) > 2.5 * FP) {
                    goal = [pick.x, pick.y];
                  } else {
                    wantHalt = true;
                  }
                } else if (centreObj) {
                  const backA = angleTo(centreObj.x, centreObj.y, mySpawn[0], mySpawn[1]);
                  const latA = angNorm(backA + 1024 * wing);
                  goal = clampPassable(
                    centreObj.x + fxMul(24 * FP, fxCos(backA)) + fxMul(5.0 * FP, fxCos(latA)),
                    centreObj.y + fxMul(24 * FP, fxSin(backA)) + fxMul(5.0 * FP, fxSin(latA)),
                    5
                  );
                }
              } else if (role.mode === "assault_kite" || role.mode === "hunt") {
                const hp = role.huntPt || (nearestMem ? [nearestMem.x, nearestMem.y] : enemySpawn);
                const dH = dist(u.x, u.y, hp[0], hp[1]);
                if (dH > 4.5 * FP) {
                  if (dH > 16 * FP && role.huntField) {
                    goal = hp;
                    prefField = role.huntField;
                  } else {
                    const toH = angleTo(u.x, u.y, hp[0], hp[1]);
                    const latA = angNorm(toH + 1024 * rawWing);
                    const offAmt = 4.2 * FP;
                    goal = rawWing === 0 ? hp : clampPassable(hp[0] + fxMul(offAmt, fxCos(latA)), hp[1] + fxMul(offAmt, fxSin(latA)), 4);
                  }
                } else if (nearestMem) {
                  goal = [nearestMem.x, nearestMem.y];
                } else {
                  goal = enemySpawn;
                  prefField = enemySpawnField;
                }
              } else if (role.mode === "centre" && centreObj) {
                let tgt = slotTarget || [centreObj.x, centreObj.y];
                if (smokeNearCentre && smokes.length > 0) {
                  const lookPt = nearestMem ? [nearestMem.x, nearestMem.y] : enemySpawn;
                  let blockedBySmoke = false;
                  for (let si = 0; si < smokes.length; si++) {
                    const sm = smokes[si];
                    if (segmentHitT(u.x, u.y, lookPt[0], lookPt[1], sm.x, sm.y, sm.radius + 0.5 * FP) !== null) {
                      blockedBySmoke = true;
                      break;
                    }
                  }
                  if (blockedBySmoke) {
                    const toLook = angleTo(centreObj.x, centreObj.y, lookPt[0], lookPt[1]);
                    const shiftA = angNorm(toLook + 1024 * wing);
                    const sx = centreObj.x + fxMul(4.2 * FP, fxCos(shiftA));
                    const sy = centreObj.y + fxMul(4.2 * FP, fxSin(shiftA));
                    tgt = isCentreAnchor ? clampInsideObj(sx, sy, centreObj, 0.80) : clampPassable(sx, sy, 4);
                  }
                }
                const dSlot = dist(u.x, u.y, tgt[0], tgt[1]);
                const dC = dist(u.x, u.y, centreObj.x, centreObj.y);
                const needMove = isCentreAnchor ? (dC > centreObj.radius * 0.78 || dSlot > 2.2 * FP) : (dSlot > 2.4 * FP);
                if (needMove) {
                  goal = tgt;
                  prefField = dC > 7.5 * FP ? centreObj.field : null;
                } else {
                  wantHalt = true;
                }
              } else if (role.mode === "hold_flank" && assignedObj) {
                const dO = dist(u.x, u.y, assignedObj.x, assignedObj.y);
                if (dO > assignedObj.radius * 0.62) {
                  goal = [assignedObj.x, assignedObj.y];
                  prefField = assignedObj.field;
                } else {
                  wantHalt = true;
                }
              }
            }
          }
        }

        // ---------- D. Execute Movement Orders & Record Predictive Next-Tick Position ----------
        if (o.canMove && !isStunned) {
          if (st.backoffUntil > tick && !spec.air && !wantHalt) {
            // Safe backoff: verify we aren't backing into a teammate!
            const sB = simulateStep(u, spec, -Math.round(0.60 * FP), st.backoffSteer);
            if (!wouldBlockAt(u, spec, sB.nx, sB.ny, aliveOwn, contacts, plannedPos, 3500)) {
              order.throttle = -Math.round(0.60 * FP);
              order.steer = st.backoffSteer;
            } else {
              order.throttle = 0;
              order.steer = st.backoffSteer;
            }
          } else if (wantHalt || !goal) {
            order.throttle = 0;
            const firingSoon = (spec.gun.mode === "direct" && (spec.gun.moveDispersion ?? 0) > 0 && bestShoot && u.reload <= 2);
            if (!firingSoon && !spec.air && (u.kind === "mbt" || u.kind === "apc")) {
              const fAng = faceThreatAng !== undefined
                ? faceThreatAng
                : (nearestMem ? angleTo(u.x, u.y, nearestMem.x, nearestMem.y) : angleTo(u.x, u.y, enemySpawn[0], enemySpawn[1]));
              const dFace = angDiff(u.heading, fAng);
              if (Math.abs(dFace) > 75) {
                order.steer = fxClamp(Math.round((dFace / Math.max(1, spec.turnRate)) * FP), -FP, FP);
              } else {
                order.steer = 0;
              }
            } else {
              order.steer = 0;
            }
          } else {
            let wp;
            if (spec.air) {
              wp = [
                fxClamp(Math.round(goal[0]), 2 * FP, (W - 2) * FP),
                fxClamp(Math.round(goal[1]), 2 * FP, (H - 2) * FP)
              ];
            } else {
              const canA = aStarBudget > 0 && ((tick + u.id) % 2 === 0 || st.stuck > 0);
              wp = getNavWaypoint(u, goal[0], goal[1], prefField, tick, canA);
              if (canA && st.pathTick === tick) aStarBudget--;
            }

            if (st.stuck >= 3 && !spec.air) {
              st.backoffUntil = tick + 9;
              st.backoffSteer = (st.wing >= 0 ? 1 : -1) * FP;
              const sB = simulateStep(u, spec, -Math.round(0.60 * FP), st.backoffSteer);
              if (!wouldBlockAt(u, spec, sB.nx, sB.ny, aliveOwn, contacts, plannedPos, 3500)) {
                order.throttle = -Math.round(0.60 * FP);
                order.steer = st.backoffSteer;
              } else {
                order.throttle = 0;
                order.steer = st.backoffSteer;
              }
            } else {
              const drv = computeDrive(u, spec, wp[0], wp[1], aliveOwn, contacts, slowMove, wantReverse, faceThreatAng, plannedPos, st.wing);
              order.steer = drv.steer;
              order.throttle = drv.throttle;
            }
          }
        }

        // ---------- E. Weapons & Abilities ----------
        if (spec.abilities) {
          if (u.charges.smoke > 0 && tick - lastSmokeTick > 180) {
            const woundedAllyNear = aliveOwn.some(f => f.id !== u.id && (f.kind === "mbt" || f.kind === "apc") && f.hp < f.maxHp * 0.5 && dist(u.x, u.y, f.x, f.y) < 8 * FP);
            const underFire = nearestThreat && nearestThreatD < 24 * FP;
            if ((underFire && woundedAllyNear) || (enemyHasMissile && nearestEnemy && dist(u.x, u.y, centreObj ? centreObj.x : u.x, centreObj ? centreObj.y : u.y) < 12 * FP)) {
              order.ability = "smoke";
              lastSmokeTick = tick;
            }
          }
          if (!order.ability && u.charges.mine > 0 && tick - lastMineTick > 25) {
            const herePass = passableTile(u.x >> FP_SHIFT, u.y >> FP_SHIFT);
            const farFromOwnMines = !(o.mines || []).some(m => dist(m.x, m.y, u.x, u.y) < 3.2 * FP);
            const nearChoke = (centreObj && dist(u.x, u.y, centreObj.x, centreObj.y) < 12 * FP) ||
              (nearObj && dist(u.x, u.y, nearObj.x, nearObj.y) < 8 * FP);
            if (herePass && farFromOwnMines && nearChoke) {
              order.ability = "mine";
              lastMineTick = tick;
            }
          }
        }

        if (spec.gun.lockTicks) {
          let lockCand = null;
          if (u.lockTarget && liveById.has(u.lockTarget)) {
            const lc = liveById.get(u.lockTarget);
            const dL = dist(u.x, u.y, lc.x, lc.y);
            if (dL >= spec.gun.minRange && dL <= spec.gun.maxRange) lockCand = lc;
          }
          if (!lockCand) {
            let bestLS = -1e9;
            for (let ci = 0; ci < contacts.length; ci++) {
              const c = contacts[ci];
              const d = dist(u.x, u.y, c.x, c.y);
              if (d < spec.gun.minRange || d > spec.gun.maxRange) continue;
              const cs = rules.units[c.kind];
              const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
              let ls = 0;
              if (c.kind === "missile") ls += 70;
              else if (c.kind === "artillery") ls += 65;
              else if (c.kind === "mbt") ls += 55;
              else if (c.kind === "apc") ls += 50;
              else if (c.kind === "engineer") ls += 48;
              else if (c.kind === "scout") ls += 35;
              else if (c.kind === "drone") ls += (scouts.length || apcs.length) ? -20 : 30;
              if (c.id === focusTargetId) ls += 25;
              if (hpEst <= 65) ls += 30;
              ls -= (d / FP) * 0.4;
              if (ls > bestLS) { bestLS = ls; lockCand = c; }
            }
          }
          if (lockCand && u.ammo !== 0) {
            order.target = lockCand.id;
            order.aimAt = [lockCand.x, lockCand.y];
            const dL = dist(u.x, u.y, lockCand.x, lockCand.y);
            const lockReady = (u.lockTarget === lockCand.id ? u.lockTicks + 1 : 1) >= spec.gun.lockTicks;
            if (lockReady && u.reload === 0 && dL >= spec.gun.minRange && dL <= spec.gun.maxRange) {
              order.fire = true;
            }
          }
        } else if (spec.gun.mode === "direct") {
          const aimObj = bestShoot || bestBlocked;
          if (aimObj) {
            order.aimAt = [Math.round(aimObj.aimPt[0]), Math.round(aimObj.aimPt[1])];
          } else if (focusContact) {
            order.aimAt = [Math.round(focusContact.x), Math.round(focusContact.y)];
          } else if (nearestMem) {
            order.aimAt = [Math.round(nearestMem.x), Math.round(nearestMem.y)];
          } else {
            const look = centreObj && dist(u.x, u.y, centreObj.x, centreObj.y) > 8 * FP ? centreObj : { x: enemySpawn[0], y: enemySpawn[1] };
            order.aimAt = [Math.round(look.x), Math.round(look.y)];
          }

          if (bestShoot && u.reload === 0 && u.ammo !== 0) {
            const ax = Math.round(bestShoot.aimPt[0]);
            const ay = Math.round(bestShoot.aimPt[1]);
            const wantAng = angleTo(u.x, u.y, ax, ay);

            const slewD = angDiff(u.turret, wantAng);
            let newTurret = angNorm(u.turret + fxClamp(slewD, -spec.turretRate, spec.turretRate));
            const usedSteer = order.steer ?? 0;
            const hullDelta = o.canMove && !isStunned ? Math.trunc(fxMul(fxClamp(usedSteer, -FP, FP), spec.turnRate * FP) / FP) : 0;
            const gunRidesHull = (u.kind === "scout" || !!spec.fixedGun);
            if (gunRidesHull) newTurret = angNorm(newTurret + hullDelta);

            const simMove = o.canMove && !isStunned
              ? simulateStep(u, spec, order.throttle ?? 0, usedSteer)
              : { ns: u.speed, nh: u.heading };
            const moveDisp = spec.gun.moveDispersion ?? 0;
            let spread = 0;
            if (moveDisp > 0 && (simMove.ns !== 0 || usedSteer !== 0)) {
              const spFrac = fxClamp(fxDiv(Math.abs(simMove.ns), Math.max(1, spec.maxSpeed)), 0, FP);
              const mFrac = Math.max(spFrac, Math.abs(usedSteer) >> 1);
              spread = Math.round((moveDisp * mFrac) / FP);
            }

            let aimErr = Math.abs(angDiff(newTurret, wantAng));
            if (usedSteer !== 0 && o.canMove && !isStunned && !evadeGoal) {
              const zeroTurret = angNorm(u.turret + fxClamp(slewD, -spec.turretRate, spec.turretRate));
              const zeroErr = Math.abs(angDiff(zeroTurret, wantAng));
              const spFrac0 = fxClamp(fxDiv(Math.abs(simMove.ns), Math.max(1, spec.maxSpeed)), 0, FP);
              const spread0 = moveDisp > 0 ? Math.round((moveDisp * spFrac0) / FP) : 0;
              if (zeroErr <= Math.min(spec.gun.aimTolerance, 24) && (zeroErr < aimErr || spread0 < spread)) {
                order.steer = 0;
                newTurret = zeroTurret;
                aimErr = zeroErr;
                spread = spread0;
              }
            }

            const tgtSpec = rules.units[bestShoot.c.kind];
            const hitR = tgtSpec.radius + Math.round(0.15 * FP);
            const latErr = bestShoot.d * ((spread + aimErr) / FULL) * TWO_PI;

            const tightAim = aimErr <= Math.min(spec.gun.aimTolerance, u.kind === "mbt" ? 18 : 48);
            const goodAccuracy = (u.kind === "scout")
              ? (latErr <= hitR * 1.35 || bestShoot.d < 9.5 * FP)
              : (latErr <= hitR * 0.92 || bestShoot.d < 6.5 * FP || !!evadeGoal || hpRatio < 0.25);

            let ffSafe = true;
            if (spread > 0 && rules.friendlyFire) {
              const extraPad = Math.round(bestShoot.d * (spread / FULL) * TWO_PI);
              const chk2 = checkDirectBallistics(u, spec, spec.gun, ax, ay, bestShoot.c, aliveOwn, extraPad);
              if (!chk2.ok && chk2.reason === "ff") ffSafe = false;
            }

            if (tightAim && goodAccuracy && ffSafe) {
              order.fire = true;
              const flightT = Math.max(1, Math.min(18, Math.ceil(bestShoot.d / Math.max(1, spec.gun.shellSpeed))));
              pendingShells.push({ targetId: bestShoot.c.id, dmg: bestShoot.expDmg, arriveTick: tick + flightT });
              committedDmg.set(bestShoot.c.id, (committedDmg.get(bestShoot.c.id) || 0) + bestShoot.expDmg);
            } else if (tightAim && !goodAccuracy && (u.kind === "mbt" || u.kind === "scout") && !evadeGoal && o.canMove && !isStunned) {
              order.throttle = 0;
              order.steer = 0;
            }
          }
        } else if (spec.gun.mode === "indirect") {
          if (spec.secondary && nearestEnemy && nearestEnemyD <= spec.secondary.maxRange && u.reload2 === 0) {
            const want = angleTo(u.x, u.y, nearestEnemy.x, nearestEnemy.y);
            const dH = angDiff(u.heading, want);
            if (Math.abs(dH) <= spec.secondary.aimTolerance) {
              order.fire = true;
            } else if (o.canMove && !isStunned) {
              order.steer = fxClamp(Math.round((dH / Math.max(1, spec.turnRate)) * FP), -FP, FP);
              order.throttle = 0;
            }
          } else if (u.reload === 0 && u.ammo !== 0) {
            let bestArty = null, bestAS = -1e9;
            const splashSafe = spec.gun.splash + 2.2 * FP;
            for (const m of enemyMem.values()) {
              const age = tick - m.lastSeen;
              if (age > 25) continue;
              const ms = rules.units[m.kind];
              if (ms.air) continue;
              const d = dist(u.x, u.y, m.x, m.y);
              if (d < spec.gun.minRange || d > spec.gun.maxRange) continue;
              const flight = Math.round(2 * rules.tickHz + (d / FP) * (rules.tickHz * 0.05));
              let ix = m.x, iy = m.y;
              const spdTiles = Math.abs(m.speed) / FP * rules.tickHz;
              if (m.live && spdTiles > 0.2 && spdTiles < 4.0) {
                ix = fxClamp(Math.round(m.x + fxMul(m.speed * Math.round(flight * 0.65), fxCos(m.heading))), FP, (W - 1) * FP);
                iy = fxClamp(Math.round(m.y + fxMul(m.speed * Math.round(flight * 0.65), fxSin(m.heading))), FP, (H - 1) * FP);
              }
              const dImp = dist(u.x, u.y, ix, iy);
              if (dImp < spec.gun.minRange || dImp > spec.gun.maxRange) continue;
              if (aliveOwn.some(f => !rules.units[f.kind].air && dist(f.x, f.y, ix, iy) < splashSafe)) continue;
              if (!checkArtilleryArc(u, spec, ix, iy)) continue;
              let as = 50 - spdTiles * 12 - age * 1.2;
              if (m.kind === "mbt") as += 35;
              else if (m.kind === "apc") as += 32;
              else if (m.kind === "missile" || m.kind === "artillery") as += 40;
              if (m.id === focusTargetId) as += 20;
              if (as > bestAS) { bestAS = as; bestArty = [ix, iy]; }
            }
            if (bestArty) order.fire = [Math.round(bestArty[0]), Math.round(bestArty[1])];
          }
        } else if (spec.gun.mode === "none" && spec.secondary && u.reload2 === 0) {
          if (nearestEnemy && nearestEnemyD <= spec.secondary.maxRange) {
            const want = angleTo(u.x, u.y, nearestEnemy.x, nearestEnemy.y);
            const dH = angDiff(u.heading, want);
            if (Math.abs(dH) <= spec.secondary.aimTolerance) {
              const chk = checkDirectBallistics(u, spec, spec.secondary, nearestEnemy.x, nearestEnemy.y, nearestEnemy, aliveOwn, 0);
              if (chk.ok) order.fire = true;
            } else if (wantHalt && o.canMove && !isStunned) {
              order.steer = fxClamp(Math.round((dH / Math.max(1, spec.turnRate)) * FP), -FP, FP);
            }
          }
        }

        // Record planned next-tick position so lower-priority units never collide with this unit!
        const finalStep = o.canMove && !isStunned
          ? simulateStep(u, spec, order.throttle ?? 0, order.steer ?? 0)
          : { nx: u.x, ny: u.y, nh: u.heading, ns: 0 };
        plannedPos.set(u.id, { x1: finalStep.nx, y1: finalStep.ny, radius: spec.radius, air: !!spec.air });

        orders.push(order);
      }

      return { units: orders };
    }
  };
})();