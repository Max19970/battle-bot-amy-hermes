// battle.training Season 3 ("Combined Arms") tactical controller — v3
// Classic JS: globalThis.controller = { draft(h), hello(h), tick(o) }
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
  let objMeta; // [{ idx, x, y, tx, ty, radius, weight, isCentre, isNear, isFar, field }]
  let centreIdx, nearFlankIdx, farFlankIdx, centreOpensAt;
  let mySpawnField, enemySpawnField;
  let highSpots; // precomputed overlook tiles near centre (for missile/fallback)
  let mineSpots; // precomputed choke tiles for engineer mines
  let artyPosts; // precomputed safe indirect-fire spots

  // Reused A* scratch buffers (zero allocations per tick)
  let aG, aPar, aStamp, aCurStamp, aHeap, aHeapF;
  let unitMem; // Map<unitId, per-unit navigation & micro state>
  let enemyMem; // Map<enemyId, tracked contact info>
  let enemyKindsSeen; // Map<kind, Set<id>>
  let focusTargetId;
  let centreAnchorId;
  let flankAnchorId;
  let brokenTiles; // Set<tileIdx> for collapsed bridges discovered at runtime
  let lastSmokeTick;
  let lastMineTick;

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

  // Clamp a desired world point to stay passable and inside an objective's capture circle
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
    // Search nearby passable tile still inside objective circle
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
          if (dist(wx, wy, ob.x, ob.y) <= ob.radius * 0.84) {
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

  // Exact binary-heap Dijkstra (100% optimal, zero stale-link bugs, fast in QuickJS)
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

  // Check if a straight line from (ax, ay) to (bx, by) is passable for a ground hull (no walls, no corner pinches)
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

  // Follow a precomputed flow field with greedy lookahead + string pulling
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

  // Bounded local A* (reuses global typed arrays, max ~650 expansions)
  function localAStar(sx, sy, gx, gy, maxExp) {
    const sIdx = sy * W + sx;
    const gIdx = gy * W + gx;
    if (sIdx === gIdx) return null;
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
      if (u === targetIdx) {
        bestNode = u;
        break;
      }
      exp++;
      const ux = u % W, uy = (u - ux) / W;
      const hu = heur(ux, uy);
      if (hu < bestH) {
        bestH = hu;
        bestNode = u;
      }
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

  // Exact LOS check (matching engine's lineOfSightUrban + smoke)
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

  // Exact direct-fire ballistic check (terrain, ruins, 4-forest, heightAdvantage, antiAir, friendlyFire)
  function checkDirectBallistics(u, spec, gun, aimX, aimY, tgt, ownUnits, extraFFPad) {
    const tgtSpec = rules.units[tgt.kind];
    if (tgtSpec.air && !gun.antiAir) {
      return { ok: false, reason: "no_aa" };
    }
    const ang = angleTo(u.x, u.y, aimX, aimY);
    const muzzleOff = spec.radius + Math.round(0.2 * FP);
    const sx = u.x + fxMul(muzzleOff, fxCos(ang));
    const sy = u.y + fxMul(muzzleOff, fxSin(ang));

    // Effective maxRange with heightAdvantage
    let maxR = gun.maxRange;
    const ha = rules.heightAdvantage;
    if (ha) {
      const fx0 = rules.exactBallistics ? aimX : sx + fxMul(gun.maxRange, fxCos(ang));
      const fy0 = rules.exactBallistics ? aimY : sy + fxMul(gun.maxRange, fxSin(ang));
      const farH = groundAt(fxClamp(fx0, 0, (W << FP_SHIFT) - 1), fxClamp(fy0, 0, (H << FP_SHIFT) - 1));
      if (groundAt(u.x, u.y) - farH >= ha.minDelta) {
        maxR = fxMul(maxR, ha.rangeBonus);
      }
    }
    const dMuzzle = dist(sx, sy, aimX, aimY);
    if (dMuzzle < gun.minRange || dMuzzle > maxR * 0.985) {
      return { ok: false, reason: "range", maxR, d: dMuzzle };
    }

    // Check friendly fire along the line (past aim point too in case of overshoot)
    if (rules.friendlyFire) {
      const checkDist = Math.min(maxR, dMuzzle + 3 * FP);
      const ex = sx + fxMul(checkDist, fxCos(ang));
      const ey = sy + fxMul(checkDist, fxSin(ang));
      const shellSpd = Math.max(1, gun.shellSpeed);
      for (let i = 0; i < ownUnits.length; i++) {
        const f = ownUnits[i];
        if (!f.alive || f.id === u.id) continue;
        const fs = rules.units[f.kind];
        if (fs.air && !gun.antiAir) continue;
        const pad = fs.radius + Math.round(0.45 * FP) + (extraFFPad || 0);
        const tNow = segmentHitT(sx, sy, ex, ey, f.x, f.y, pad);
        if (tNow !== null) {
          const dF = dist(sx, sy, f.x, f.y);
          if (dF <= dMuzzle + 2.5 * FP) {
            return { ok: false, reason: "ff", blocker: f, maxR, d: dMuzzle };
          }
        }
        if (f.speed !== 0) {
          const dF = dist(sx, sy, f.x, f.y);
          if (dF <= dMuzzle + 3 * FP) {
            const ticksToF = Math.min(20, Math.max(1, Math.round(dF / shellSpd)));
            const pfx = f.x + fxMul(f.speed * ticksToF, fxCos(f.heading));
            const pfy = f.y + fxMul(f.speed * ticksToF, fxSin(f.heading));
            if (segmentHitT(sx, sy, ex, ey, pfx, pfy, pad) !== null) {
              return { ok: false, reason: "ff", blocker: f, maxR, d: dMuzzle };
            }
          }
        }
      }
    }

    // Exact terrain / building / ruin / forest check
    const z0 = heightAt(u.x, u.y) + spec.eyeHeight;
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
      return { ok: false, reason: "terrain", maxR, d: dMuzzle };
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
    if (blocked) return { ok: false, reason: "terrain", maxR, d: dMuzzle };

    if (!tgtSpec.air) {
      const hitBand = rules.urban?.hitBand ?? 4;
      if (ztFx > ((heightAt(tgt.x, tgt.y) + tgtSpec.eyeHeight + hitBand) << FP_SHIFT)) {
        return { ok: false, reason: "terrain", maxR, d: dMuzzle };
      }
    }

    return { ok: true, reason: null, maxR, d: dMuzzle, ang };
  }

  // Exact indirect artillery arc check (for urban maps)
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

  // Iterative intercept lead prediction
  function predictTarget(u, shellSpeed, c, memEntry) {
    if (!c.speed || shellSpeed <= 0) return [c.x, c.y];
    let leadScale = 1.0;
    if (memEntry && memEntry.prevHeading !== undefined) {
      const turn = Math.abs(angDiff(memEntry.prevHeading, c.heading));
      if (turn > 18) leadScale = 0.72;
      else if (turn > 8) leadScale = 0.88;
    }
    const vx = (fxMul(c.speed, fxCos(c.heading)) * leadScale);
    const vy = (fxMul(c.speed, fxSin(c.heading)) * leadScale);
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

  // Exact next-tick physics check to prevent driving into buildings, corners, rocks, water, or units
  function wouldBlockAt(u, spec, nx, ny, ownUnits, contacts) {
    if (nx < spec.radius || ny < spec.radius || nx >= (W << FP_SHIFT) - spec.radius || ny >= (H << FP_SHIFT) - spec.radius) {
      return "edge";
    }
    if (spec.air) {
      for (let i = 0; i < ownUnits.length; i++) {
        const f = ownUnits[i];
        if (!f.alive || f.id === u.id || !rules.units[f.kind].air) continue;
        if (dist(f.x, f.y, nx, ny) < spec.radius + rules.units[f.kind].radius + 2048) return "unit";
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
      if (dist(f.x, f.y, nx, ny) < spec.radius + rules.units[f.kind].radius + 2048) return "unit";
    }
    for (let i = 0; i < contacts.length; i++) {
      const e = contacts[i];
      if (rules.units[e.kind].air) continue;
      if (dist(e.x, e.y, nx, ny) < spec.radius + rules.units[e.kind].radius + 2048) return "unit";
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

  // Smooth collision-free steering toward a local waypoint
  function computeDrive(u, spec, wpX, wpY, ownUnits, contacts, slow, reverseMode, faceAngle) {
    // Reverse while keeping front armor facing faceAngle
    if (reverseMode && !spec.air && faceAngle !== undefined) {
      const toWp = angleTo(u.x, u.y, wpX, wpY);
      const backAng = angNorm(faceAngle + HALF);
      const backDiff = Math.abs(angDiff(toWp, backAng));
      if (backDiff < 900) {
        const wantHead = angNorm(toWp + HALF);
        const dFace = angDiff(wantHead, faceAngle);
        const clampedHead = angNorm(wantHead + fxClamp(dFace, -340, 340));
        const d = angDiff(u.heading, clampedHead);
        const steer = fxClamp(Math.round((d / Math.max(1, spec.turnRate)) * FP), -FP, FP);
        const throttle = Math.abs(d) > 650 ? 0 : -FP;
        const step = simulateStep(u, spec, throttle, steer);
        if (!wouldBlockAt(u, spec, step.nx, step.ny, ownUnits, contacts)) {
          return { steer, throttle };
        }
      }
    }

    let want = angleTo(u.x, u.y, wpX, wpY);
    const hereTile = fxClamp(u.y >> FP_SHIFT, 0, H - 1) * W + fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const onNarrow = !spec.air && (terrain[hereTile] === 7 || wallAdj[hereTile] >= 2);
    let yieldSlow = false;

    // Friendly hull separation vector (prevents traffic jams at spawn, bridges, and Centre)
    let repX = 0, repY = 0;
    for (let i = 0; i < ownUnits.length; i++) {
      const f = ownUnits[i];
      if (!f.alive || f.id === u.id) continue;
      const fs = rules.units[f.kind];
      if (spec.air !== !!fs.air) continue;
      const dx = u.x - f.x, dy = u.y - f.y;
      const d = Math.hypot(dx, dy);
      const sep = spec.radius + fs.radius + (onNarrow ? 1.15 : 1.75) * FP;
      if (d > 1 && d < sep) {
        const w = (sep - d) / sep;
        const toF = angleTo(u.x, u.y, f.x, f.y);
        const ahead = Math.abs(angDiff(want, toF)) < 480;
        if (onNarrow && ahead) {
          // On a bridge or tight alley, yield longitudinally instead of swerving into wall/water!
          if (u.id > f.id || dist(f.x, f.y, wpX, wpY) < dist(u.x, u.y, wpX, wpY)) {
            yieldSlow = true;
          }
          repX += (dx / d) * w * 0.55;
          repY += (dy / d) * w * 0.55;
        } else {
          repX += (dx / d) * w * 1.45;
          repY += (dy / d) * w * 1.45;
          if (ahead) {
            const perp = u.id < f.id ? 1 : -1;
            repX += (-dy / d) * w * 1.35 * perp;
            repY += (dx / d) * w * 1.35 * perp;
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
    let throttle = ad > 800 ? 0 : ad > 450 ? Math.round(0.25 * FP) : ad > 220 ? Math.round(0.65 * FP) : ((slow || yieldSlow) ? Math.round(0.45 * FP) : FP);

    // Exact 1-tick collision guard: never step into a building/corner/rock/water/friendly!
    if (!spec.air) {
      const step = simulateStep(u, spec, throttle, steer);
      if (wouldBlockAt(u, spec, step.nx, step.ny, ownUnits, contacts)) {
        const candidates = [
          [0, steer],
          [0, steer >= 0 ? FP : -FP],
          [0, steer >= 0 ? -FP : FP],
          [Math.round(0.35 * FP), FP],
          [Math.round(0.35 * FP), -FP],
          [-Math.round(0.6 * FP), steer >= 0 ? -FP : FP],
          [-Math.round(0.6 * FP), steer >= 0 ? FP : -FP],
          [0, 0]
        ];
        for (let i = 0; i < candidates.length; i++) {
          const ct = candidates[i][0], cs = candidates[i][1];
          const s2 = simulateStep(u, spec, ct, cs);
          if (!wouldBlockAt(u, spec, s2.nx, s2.ny, ownUnits, contacts)) {
            throttle = ct;
            steer = cs;
            break;
          }
        }
      }
    }

    return { steer, throttle };
  }

  // Pick a legal, strong draft under h.draft
  // v3: Prioritize 3x MBT (480 HP, 3x 45-dmg guns, all ground cappers) to beat the 3-MBT ladder meta.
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
      ["mbt", "mbt", "apc"],
      ["mbt", "mbt", "drone", "scout"],
      ["mbt", "mbt", "scout", "scout"],
      ["mbt", "apc", "scout", "scout"]
    ];
    for (const c of candidates) {
      if (legal(c)) return c;
    }
    return undefined;
  }

  // Navigate ground unit toward arbitrary goal (gx, gy), optionally using a specific flow field
  function getNavWaypoint(u, gx, gy, preferredField, tick, allowAStar) {
    const st = unitMem.get(u.id);
    gx = fxClamp(gx, Math.round(1.5 * FP), (W << FP_SHIFT) - Math.round(1.5 * FP));
    gy = fxClamp(gy, Math.round(1.5 * FP), (H << FP_SHIFT) - Math.round(1.5 * FP));

    const d = dist(u.x, u.y, gx, gy);
    if (d < 1.2 * FP) return [gx, gy];

    const utx = fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const uty = fxClamp(u.y >> FP_SHIFT, 0, H - 1);
    const startWall = wallAdj[uty * W + utx] >= 2;

    // If straight line is completely clear, drive directly! Avoid hugging rock corners on open nature maps.
    if (d < 22 * FP) {
      const avoidHug = !isUrban && d > 5 * FP && !startWall;
      if (isWalkableLine(u.x, u.y, gx, gy, avoidHug)) {
        return [gx, gy];
      }
    }

    // If caller supplied a matching precomputed flow field, use it (O(1)!)
    if (preferredField) {
      const wp = flowWaypoint(u, preferredField);
      if (wp) return wp;
    }

    // Check if goal is close to any objective or spawn so we can use its exact O(1) flow field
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

    // Cached local A* for mid-range dynamic goals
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
            if (isWalkableLine(u.x, u.y, tileCenter(px), tileCenter(py), false)) {
              chosen = pk;
            } else break;
          }
          const cx = chosen % W, cy = (chosen - cx) / W;
          return [tileCenter(cx), tileCenter(cy)];
        }
      }
    }

    if (allowAStar && d < 32 * FP) {
      const path = localAStar(utx, uty, gtx, gty, 380);
      if (path && path.length > 0 && st) {
        st.path = path;
        st.pathGoal = [gtx, gty];
        st.pathTick = tick;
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
      }
    }

    // Fallback for far dynamic goals: route via nearest landmark flow field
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

      // Precompute spawn flow fields
      mySpawnField = buildFlowFieldExact([mySpawnTile[1] * W + mySpawnTile[0]]);
      enemySpawnField = buildFlowFieldExact([enemySpawnTile[1] * W + enemySpawnTile[0]]);

      // Analyse objectives & build flow field for each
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

      // Precompute fallback tactical spots (used if missile/engineer/artillery drafted)
      highSpots = [];
      mineSpots = [];
      artyPosts = [];
      const hasMissile = (h.units || []).some(u => u.kind === "missile");
      const hasEng = (h.units || []).some(u => u.kind === "engineer");
      const hasArty = (h.units || []).some(u => u.kind === "artillery");
      if (centreIdx >= 0 && (hasMissile || hasEng || hasArty)) {
        const co = objMeta[centreIdx];
        const toMyAng = angleTo(co.x, co.y, mySpawn[0], mySpawn[1]);
        const toEnAng = angleTo(co.x, co.y, enemySpawn[0], enemySpawn[1]);
        if (hasMissile) {
          for (let r = 14; r <= 26; r += 3) {
            for (let off = -680; off <= 680; off += 170) {
              const a = angNorm(toMyAng + off);
              const sx = (co.x + fxMul(r * FP, fxCos(a))) >> FP_SHIFT;
              const sy = (co.y + fxMul(r * FP, fxSin(a))) >> FP_SHIFT;
              if (sx < 3 || sy < 3 || sx >= W - 3 || sy >= H - 3) continue;
              const idx = sy * W + sx;
              if (!passGrid[idx] || wallAdj[idx] >= 2) continue;
              if (mySpawnField[idx] >= INF) continue;
              const wx = tileCenter(sx), wy = tileCenter(sy);
              if (hasLOS(wx, wy, 5, co.x, co.y, 3, 28 * FP, null, false)) {
                const score = ground[idx] * 2 - Math.abs(r - 20) * 2 - (terrain[idx] === 1 ? 6 : 0);
                highSpots.push({ x: wx, y: wy, score });
              }
            }
          }
          highSpots.sort((a, b) => b.score - a.score);
          if (highSpots.length > 6) highSpots.length = 6;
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
              if (!nearTower) {
                artyPosts.push({ x: tileCenter(sx), y: tileCenter(sy), d: Math.abs(r - 36) });
              }
            }
          }
          artyPosts.sort((a, b) => a.d - b.d);
        }
      }

      // Allocate reusable A* buffers once
      aG = new Int32Array(N);
      aPar = new Int32Array(N);
      aStamp = new Int32Array(N);
      aCurStamp = 0;
      aHeap = new Int32Array(2048);
      aHeapF = new Int32Array(2048);

      unitMem = new Map();
      for (const u of h.units || []) {
        unitMem.set(u.id, {
          stuck: 0, backoffUntil: -1, backoffSteer: FP,
          path: null, pathGoal: null, pathTick: -999,
          lastX: u.x, lastY: u.y, resupplying: false
        });
      }
      enemyMem = new Map();
      enemyKindsSeen = new Map();
      focusTargetId = 0;
      centreAnchorId = 0;
      flankAnchorId = 0;
      lastSmokeTick = -999;
      lastMineTick = -999;
    },

    tick(o) {
      const tick = o.tick;
      const own = o.units;
      const aliveOwn = [];
      for (let i = 0; i < own.length; i++) if (own[i].alive) aliveOwn.push(own[i]);
      const contacts = o.contacts || [];
      const smokes = o.smokes || [];
      const incoming = o.incoming || [];
      const objs = o.objectives || [];

      // 1. Update contact memory & track known enemy composition
      const liveById = new Map();
      for (let i = 0; i < contacts.length; i++) {
        const c = contacts[i];
        liveById.set(c.id, c);
        const prev = enemyMem.get(c.id);
        const spec = rules.units[c.kind];
        enemyMem.set(c.id, {
          c,
          id: c.id,
          kind: c.kind,
          x: c.x,
          y: c.y,
          heading: c.heading,
          speed: c.speed,
          hpFrac: c.hpFrac,
          hpEst: Math.max(1, Math.round((c.hpFrac / FP) * spec.hp)),
          prevHeading: prev ? prev.heading : c.heading,
          lastSeen: tick,
          live: true
        });
        if (!enemyKindsSeen.has(c.kind)) enemyKindsSeen.set(c.kind, new Set());
        enemyKindsSeen.get(c.kind).add(c.id);
      }

      // Prune ghosts if stale or if we have clear LOS to last position and they're gone
      for (const [id, m] of enemyMem) {
        if (liveById.has(id)) continue;
        m.live = false;
        const age = tick - m.lastSeen;
        if (age > 340) { enemyMem.delete(id); continue; }
        if (age >= 6) {
          const ms = rules.units[m.kind];
          for (let i = 0; i < aliveOwn.length; i++) {
            const u = aliveOwn[i];
            const us = rules.units[u.kind];
            if (dist(u.x, u.y, m.x, m.y) < us.sensorRange * 0.85) {
              if (hasLOS(u.x, u.y, us.eyeHeight, m.x, m.y, ms.eyeHeight >> 1, us.sensorRange * 0.85, smokes, !!us.air)) {
                if (age >= 12) enemyMem.delete(id);
                break;
              }
            }
          }
        }
      }

      // Track stuck counters & collapsed bridge tiles
      for (let i = 0; i < aliveOwn.length; i++) {
        const u = aliveOwn[i];
        const st = unitMem.get(u.id);
        if (!st) continue;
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

      // 2. Classify our alive squad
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

      // 3. Exact physical objective occupancy (eliminates 10-tick debounce oscillation!)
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
        // Fog-of-war intel: if engine reports enemy owns objective and we aren't standing on it, an enemy IS there!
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
      const aheadComfortable = scoreDiff > 250 && myIncome > enIncome && projectedDiff > 500;
      const behindUrgent = projectedDiff < -80 || (centreOpen && enIncome > myIncome);

      // 4. Assess Centre threat & assign persistent squad roles (ZERO abandonment / ZERO oscillation)
      let liveEnemyNearCentre = false;
      let memEnemyNearCentre = false;
      let enemyCentreSumX = 0, enemyCentreSumY = 0, enemyCentreCnt = 0;

      if (centreObj) {
        for (let i = 0; i < contacts.length; i++) {
          const c = contacts[i];
          if (rules.units[c.kind].air) continue;
          const dc = dist(c.x, c.y, centreObj.x, centreObj.y);
          if (dc <= 26 * FP) {
            liveEnemyNearCentre = true;
            enemyCentreSumX += c.x;
            enemyCentreSumY += c.y;
            enemyCentreCnt++;
          }
        }
        for (const m of enemyMem.values()) {
          if (rules.units[m.kind].air) continue;
          if (tick - m.lastSeen < 160 && dist(m.x, m.y, centreObj.x, centreObj.y) <= 22 * FP) {
            memEnemyNearCentre = true;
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
      const centreThreatened = liveEnemyNearCentre || memEnemyNearCentre || enemyHoldingCentre || centreContested || smokeNearCentre;
      const centreSecure = centreObj && centreOpen && myOnObj[centreIdx] > 0 && centreConfirmedOurs && !centreThreatened;

      // Pick persistent centreAnchorId (NEVER walks off Centre once assigned!)
      const anchorPool = apcs.length ? apcs : (mbts.length ? mbts : (engs.length ? engs : scouts));
      if (centreObj && anchorPool.length > 0) {
        const curA = anchorPool.find(u => u.id === centreAnchorId);
        // Keep current anchor if alive and already inside/very near Centre (or if we're in secure hold)
        if (!curA || (dist(curA.x, curA.y, centreObj.x, centreObj.y) > centreObj.radius + 8 * FP && myOnObj[centreIdx] > 0)) {
          let bestU = null, bestD = Infinity;
          for (let i = 0; i < anchorPool.length; i++) {
            const u = anchorPool[i];
            const d = dist(u.x, u.y, centreObj.x, centreObj.y);
            // Slight bonus for unit already inside Centre and healthier unit
            const scoreD = d - (d <= centreObj.radius ? 6 * FP : 0) - (u.hp / Math.max(1, u.maxHp)) * 2 * FP;
            if (scoreD < bestD) { bestD = scoreD; bestU = u; }
          }
          centreAnchorId = bestU ? bestU.id : 0;
        }
      } else {
        centreAnchorId = 0;
      }

      // Decide MBT roles:
      // - During pre-500 or active Centre contest/threat: ALL MBTs rally together to Centre in a concave firing arc!
      // - Once Centre is SECURE (we occupy Centre and no enemy near Centre):
      //   * centreAnchorId stays INSIDE Centre (NEVER leaves!)
      //   * spare MBT #1 (flankAnchorId) captures & HOLDS nearFlank (or fights enemy on near/far flank if losing income)
      //   * spare MBT #2 (when 3 MBTs alive!) hunts known enemies / enemy-owned farFlank / guards forward of Centre
      const mbtRole = new Map(); // id -> { mode: "centre"|"hold_flank"|"hunt", obj: objMeta|null, huntPt: [x,y]|null }
      const centreFightMbts = [];

      // Pick best enemy hunt point (live contact -> enemy-owned flank -> fresh enemyMem -> farFlank -> enemySpawn)
      let globalHuntPt = null;
      let globalHuntField = null;
      if (nearObj && enOwnedObj[nearFlankIdx]) {
        globalHuntPt = [nearObj.x, nearObj.y];
        globalHuntField = nearObj.field;
      } else if (farObj && enOwnedObj[farFlankIdx]) {
        globalHuntPt = [farObj.x, farObj.y];
        globalHuntField = farObj.field;
      } else {
        // Nearest remembered ground enemy to Centre
        let bestM = null, bestMD = Infinity;
        for (const m of enemyMem.values()) {
          if (rules.units[m.kind].air) continue;
          const dm = centreObj ? dist(m.x, m.y, centreObj.x, centreObj.y) : dist(m.x, m.y, mySpawn[0], mySpawn[1]);
          if (dm < bestMD) { bestMD = dm; bestM = m; }
        }
        if (bestM) {
          globalHuntPt = [bestM.x, bestM.y];
        } else if (farObj && !aheadComfortable) {
          globalHuntPt = [farObj.x, farObj.y];
          globalHuntField = farObj.field;
        }
      }

      if (!centreSecure || mbts.length <= 1) {
        // Rally ALL MBTs to Centre (never split 3 MBTs into a losing 2v3!)
        for (let i = 0; i < mbts.length; i++) {
          mbtRole.set(mbts[i].id, { mode: "centre", obj: centreObj, huntPt: null, huntField: null });
          centreFightMbts.push(mbts[i]);
        }
      } else {
        // Centre is SECURE and we have >= 2 MBTs!
        // Keep centreAnchorId anchored on Centre, deploy spares to lock in Flank + Hunt!
        const spares = [];
        for (let i = 0; i < mbts.length; i++) {
          if (mbts[i].id === centreAnchorId) {
            mbtRole.set(mbts[i].id, { mode: "centre", obj: centreObj, huntPt: null, huntField: null });
            centreFightMbts.push(mbts[i]);
          } else {
            spares.push(mbts[i]);
          }
        }

        // Choose flankAnchorId among spares (sticky to avoid swapping!)
        let chosenFlank = spares.find(u => u.id === flankAnchorId);
        if (!chosenFlank && spares.length > 0 && nearObj) {
          let bestD = Infinity;
          for (let i = 0; i < spares.length; i++) {
            const d = dist(spares[i].x, spares[i].y, nearObj.x, nearObj.y);
            if (d < bestD) { bestD = d; chosenFlank = spares[i]; }
          }
        }
        flankAnchorId = chosenFlank ? chosenFlank.id : 0;

        for (let i = 0; i < spares.length; i++) {
          const sp = spares[i];
          if (sp.id === flankAnchorId && nearObj) {
            // If we only have 1 spare MBT and we're STILL losing income even with nearObj (e.g. enemy APC on weight-2 farFlank while nearObj is weight-1?), hunt enemy!
            const nearW = nearObj.weight;
            const wouldStillLose = spares.length === 1 && projectedDiff < -100 && enIncome >= myIncome + (myOnObj[nearFlankIdx] > 0 ? 0 : nearW);
            if (wouldStillLose && globalHuntPt) {
              mbtRole.set(sp.id, { mode: "hunt", obj: null, huntPt: globalHuntPt, huntField: globalHuntField });
            } else {
              mbtRole.set(sp.id, { mode: "hold_flank", obj: nearObj, huntPt: null, huntField: null });
            }
          } else {
            // 2nd spare MBT (3 MBTs alive!): hunt enemy flankers/artillery/APC or take farFlank!
            if (globalHuntPt) {
              mbtRole.set(sp.id, { mode: "hunt", obj: null, huntPt: globalHuntPt, huntField: globalHuntField });
            } else if (farObj) {
              mbtRole.set(sp.id, { mode: "hold_flank", obj: farObj, huntPt: null, huntField: null });
            } else {
              mbtRole.set(sp.id, { mode: "centre", obj: centreObj, huntPt: null, huntField: null });
              centreFightMbts.push(sp);
            }
          }
        }
      }

      // Compute symmetric concave firing slots INSIDE centreObj for all centreFightMbts (zero path-crossing!)
      const mbtCentreSlotPos = new Map();
      const mbtSlotOffset = new Map();
      if (centreObj && centreFightMbts.length > 0) {
        const fightAxis = enemyCentreCnt > 0
          ? angleTo(centreObj.x, centreObj.y, enemyCentreSumX / enemyCentreCnt, enemyCentreSumY / enemyCentreCnt)
          : angleTo(centreObj.x, centreObj.y, enemySpawn[0], enemySpawn[1]);
        const sideAxis = angNorm(fightAxis + 1024);
        const sideCos = fxCos(sideAxis) / FP, sideSin = fxSin(sideAxis) / FP;

        // Order MBTs along the lateral axis so left stays left and right stays right (prevents friendly bumps!)
        const sortedC = centreFightMbts.slice().sort((a, b) => {
          const pa = (a.x - centreObj.x) * sideCos + (a.y - centreObj.y) * sideSin;
          const pb = (b.x - centreObj.x) * sideCos + (b.y - centreObj.y) * sideSin;
          return pa - pb;
        });

        const nC = sortedC.length;
        const slotVals = nC === 1 ? [0] : nC === 2 ? [-1, 1] : [-1, 0, 1];
        for (let i = 0; i < nC; i++) {
          const sl = slotVals[i] ?? 0;
          mbtSlotOffset.set(sortedC[i].id, sl);
          const lat = sl * 2.6 * FP;
          // Concave arc on our side of Centre: center recessed slightly so all 3 guns have clear LOS!
          const fwd = (nC >= 3 && sl === 0 ? -1.5 : -0.6) * FP;
          const rawX = Math.round(centreObj.x + fxMul(lat, fxCos(sideAxis)) + fxMul(fwd, fxCos(fightAxis)));
          const rawY = Math.round(centreObj.y + fxMul(lat, fxSin(sideAxis)) + fxMul(fwd, fxSin(fightAxis)));
          mbtCentreSlotPos.set(sortedC[i].id, clampInsideObj(rawX, rawY, centreObj, 0.76));
        }
      }

      // 5. Squad-level Focus Fire selection (concentrate all 3 MBT guns to delete 1 enemy at a time!)
      let bestFocus = 0, bestFocusScore = -1e9;
      const heavies = mbts.length ? mbts : (missiles.length ? missiles : aliveOwn);
      for (let i = 0; i < contacts.length; i++) {
        const c = contacts[i];
        const cs = rules.units[c.kind];
        if (cs.air && mbts.length > 0 && scouts.length === 0 && apcs.length === 0 && missiles.length === 0) continue;
        let reachCount = 0, clearCount = 0, minD = Infinity;
        for (let j = 0; j < heavies.length; j++) {
          const hU = heavies[j];
          const hs = rules.units[hU.kind];
          if (cs.air && !hs.gun.antiAir && !hs.gun.lockTicks) continue;
          const d = dist(hU.x, hU.y, c.x, c.y);
          if (d < minD) minD = d;
          if (d <= hs.gun.maxRange * 1.12) {
            reachCount++;
            if (hs.gun.mode === "direct" && !hs.gun.lockTicks) {
              const chk = checkDirectBallistics(hU, hs, hs.gun, c.x, c.y, c, aliveOwn, 0);
              if (chk.ok) clearCount++;
            } else {
              clearCount++;
            }
          }
        }
        if (reachCount === 0 && minD > 38 * FP) continue;
        const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
        const stk = Math.ceil(hpEst / 25); // shots to kill against front armor
        let sc = clearCount * 55 + reachCount * 22 - (minD / FP) * 1.3;
        // High priority threats
        if (c.kind === "missile") sc += 60;
        else if (c.kind === "artillery") sc += 52;
        else if (c.kind === "mbt") sc += 44;
        else if (c.kind === "apc") sc += 42;
        else if (c.kind === "engineer") sc += 38;
        else if (c.kind === "scout") sc += 24;
        else if (c.kind === "drone") sc += (scouts.length || apcs.length) ? 18 : -100;
        // Aggressive Lanchester focus-fire: finish wounded targets first!
        sc += (8 - Math.min(7, stk)) * 30;
        if (hpEst <= 50) sc += 45;
        if (c.id === focusTargetId) sc += 25; // hysteresis
        for (let k = 0; k < objs.length; k++) {
          if (dist(c.x, c.y, objs[k].x, objs[k].y) <= objs[k].radius + 2 * FP) {
            sc += objs[k].weight * 14;
          }
        }
        if (sc > bestFocusScore) { bestFocusScore = sc; bestFocus = c.id; }
      }
      focusTargetId = bestFocus;

      // Enemy drone check (for fallback AA units)
      let enemyDrone = null;
      for (let i = 0; i < contacts.length; i++) {
        if (rules.units[contacts[i].kind].air) { enemyDrone = contacts[i]; break; }
      }

      // Allow at most 1 local A* replan per tick to keep QuickJS budget tiny!
      let aStarBudget = 1;
      const orders = [];

      for (let ui = 0; ui < aliveOwn.length; ui++) {
        const u = aliveOwn[ui];
        const spec = rules.units[u.kind];
        const st = unitMem.get(u.id) || { stuck: 0, backoffUntil: -1, backoffSteer: FP, path: null, pathGoal: null, pathTick: -999, resupplying: false };
        if (!unitMem.has(u.id)) unitMem.set(u.id, st);
        const order = { id: u.id };

        const hpRatio = u.hp / Math.max(1, u.maxHp);
        const isStunned = (u.stunnedUntil ?? 0) > tick;

        // ---------- A. Target Evaluation for THIS Unit ----------
        let bestShoot = null;
        let bestShootScore = -1e9;
        let bestBlocked = null;
        let bestBlockedScore = -1e9;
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

            let ts = expDmg * 2.2 - (d / FP) * 0.8;
            if (c.id === focusTargetId) ts += (hpEst <= 90 ? 95 : 65);
            if (hpEst <= expDmg) ts += 140; // guaranteed kill shot!
            else if (hpEst <= expDmg * 2) ts += 45;
            if (cs.air && spec.gun.antiAir) ts += 65;
            if (c.kind === "missile") ts += 36;
            else if (c.kind === "artillery") ts += 30;
            else if (c.kind === "engineer") ts += 24;
            else if (c.kind === "apc") ts += 22;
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
            } else if ((chk.reason === "ff" || chk.reason === "terrain") && d <= (chk.maxR || spec.gun.maxRange) * 1.05) {
              if (ts > bestBlockedScore) {
                bestBlockedScore = ts;
                bestBlocked = { c, aimPt, chk, expDmg, hpEst, d };
              }
            }
          }
        }

        // Remembered nearest enemy if no live contacts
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
          if (dInc < 4.5 * FP) {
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

        // ---------- C. Role-Based Goal & Movement Selection ----------
        let goal = null;
        let prefField = null;
        let wantHalt = false;
        let wantReverse = false;
        let slowMove = false;
        const faceThreatAng = nearestThreat ? angleTo(u.x, u.y, nearestThreat.x, nearestThreat.y) : undefined;

        if (evadeGoal) {
          goal = evadeGoal;
        } else if (u.kind === "drone") {
          let spotTarget = null, spotPri = -1e9;
          for (const m of enemyMem.values()) {
            const age = tick - m.lastSeen;
            let p = (m.live ? 20 : 35 - age * 0.15);
            if (m.kind === "missile") p += 45;
            else if (m.kind === "artillery") p += 40;
            else if (m.kind === "mbt") p += 32;
            else if (m.kind === "apc") p += 28;
            else if (m.kind === "engineer") p += 20;
            if (p > spotPri) { spotPri = p; spotTarget = m; }
          }

          let dangerX = 0, dangerY = 0, inAADanger = false;
          for (const m of enemyMem.values()) {
            if (tick - m.lastSeen > 80) continue;
            const ms = rules.units[m.kind];
            let aaRange = 0;
            if (ms.gun.antiAir) aaRange = ms.gun.maxRange;
            else if (ms.secondary?.antiAir) aaRange = ms.secondary.maxRange;
            else if (ms.gun.lockTicks) aaRange = Math.min(ms.gun.maxRange, 28 * FP);
            if (aaRange <= 0) continue;
            const safeR = aaRange + 5.5 * FP;
            const d = dist(u.x, u.y, m.x, m.y);
            if (d < safeR) {
              inAADanger = true;
              const ang = angleTo(m.x, m.y, u.x, u.y);
              const mag = (safeR - d) / FP + 4;
              dangerX += (fxCos(ang) / FP) * mag;
              dangerY += (fxSin(ang) / FP) * mag;
            }
          }

          if (inAADanger) {
            const escapeAng = Math.round((Math.atan2(dangerY, dangerX) / TWO_PI) * FULL) & MASK;
            goal = [u.x + fxMul(10 * FP, fxCos(escapeAng)), u.y + fxMul(10 * FP, fxSin(escapeAng))];
          } else if (spotTarget) {
            const dT = dist(u.x, u.y, spotTarget.x, spotTarget.y);
            const desiredStand = Math.min(spec.sensorRange * 0.78, 27 * FP);
            if (dT > desiredStand + 3 * FP) {
              goal = [spotTarget.x, spotTarget.y];
            } else if (dT < desiredStand - 5 * FP) {
              const awayA = angleTo(spotTarget.x, spotTarget.y, u.x, u.y);
              goal = [u.x + fxMul(8 * FP, fxCos(awayA)), u.y + fxMul(8 * FP, fxSin(awayA))];
            } else {
              const toT = angleTo(u.x, u.y, spotTarget.x, spotTarget.y);
              const orbitA = angNorm(toT + 1024);
              goal = [u.x + fxMul(smokes.length && !spotTarget.live ? 10 * FP : 6 * FP, fxCos(orbitA)),
                      u.y + fxMul(smokes.length && !spotTarget.live ? 10 * FP : 6 * FP, fxSin(orbitA))];
            }
          } else {
            const patrolPts = [];
            if (centreObj) patrolPts.push([centreObj.x, centreObj.y]);
            if (farObj) patrolPts.push([farObj.x, farObj.y]);
            if (nearObj) patrolPts.push([nearObj.x, nearObj.y]);
            patrolPts.push(enemySpawn);
            goal = patrolPts[Math.floor(tick / 260) % patrolPts.length];
          }
        } else if (u.kind === "scout") {
          // SCOUT (fixed KOTH hold — ZERO debounce oscillation!):
          // Priority: empty safe Centre -> hunt enemy drone -> hold nearFlank solidly -> kite heavy threats
          const damaged = hpRatio < 0.45;
          const enemyOnNear = nearObj && contacts.some(c => !rules.units[c.kind].air && dist(c.x, c.y, nearObj.x, nearObj.y) < nearObj.radius + 10 * FP);
          const centreEmptySafe = centreObj && centreOpen && myOnObj[centreIdx] === 0 && !centreThreatened && (u.id === centreAnchorId || mbts.length === 0);

          if (nearestThreat && nearestThreatD < (damaged ? 22 * FP : 15 * FP) && !rules.units[nearestThreat.kind].air && nearestThreat.kind === "mbt") {
            const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
            goal = [u.x + fxMul(10 * FP, fxCos(awayA)), u.y + fxMul(10 * FP, fxSin(awayA))];
          } else if (centreEmptySafe) {
            if (dist(u.x, u.y, centreObj.x, centreObj.y) > centreObj.radius * 0.62) {
              goal = [centreObj.x, centreObj.y];
              prefField = centreObj.field;
            } else {
              wantHalt = true;
            }
          } else if (enemyDrone && !damaged && dist(u.x, u.y, enemyDrone.x, enemyDrone.y) < 32 * FP) {
            const dDr = dist(u.x, u.y, enemyDrone.x, enemyDrone.y);
            if (dDr > spec.gun.maxRange * 0.72) goal = [enemyDrone.x, enemyDrone.y];
            else wantHalt = true;
          } else if (nearObj && !enemyOnNear && (myOnObj[nearFlankIdx] === 0 || dist(u.x, u.y, nearObj.x, nearObj.y) <= nearObj.radius)) {
            // STAY INSIDE nearObj once inside (100% scoring duty cycle, never oscillate!)
            if (dist(u.x, u.y, nearObj.x, nearObj.y) > nearObj.radius * 0.62) {
              goal = [nearObj.x, nearObj.y];
              prefField = nearObj.field;
            } else {
              wantHalt = true;
            }
          } else if (bestShoot && bestShoot.c.kind !== "mbt" && !damaged) {
            if (bestShoot.d > spec.gun.maxRange * 0.8) goal = [bestShoot.c.x, bestShoot.c.y];
            else wantHalt = true;
          } else if (farObj && !enOwnedObj[farFlankIdx] && !contacts.some(c => dist(c.x, c.y, farObj.x, farObj.y) < 16 * FP)) {
            if (dist(u.x, u.y, farObj.x, farObj.y) > farObj.radius * 0.62) {
              goal = [farObj.x, farObj.y];
              prefField = farObj.field;
            } else {
              wantHalt = true;
            }
          } else if (centreObj) {
            goal = [centreObj.x, centreObj.y];
            prefField = centreObj.field;
          }
        } else if (u.kind === "apc") {
          // APC: 2x capture anchor! Grab nearFlank pre-400 -> anchor Centre forever once open!
          const criticalHp = hpRatio < 0.35;
          if (criticalHp && nearestThreat && nearestThreatD < 20 * FP && u.id !== centreAnchorId) {
            const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
            goal = [u.x + fxMul(10 * FP, fxCos(awayA)), u.y + fxMul(10 * FP, fxSin(awayA))];
            wantReverse = true;
          } else if (centreObj && tick >= centreOpensAt - 120) {
            if (dist(u.x, u.y, centreObj.x, centreObj.y) > centreObj.radius * 0.60) {
              goal = [centreObj.x, centreObj.y];
              prefField = centreObj.field;
            } else {
              wantHalt = true;
            }
          } else if (nearObj) {
            if (dist(u.x, u.y, nearObj.x, nearObj.y) > nearObj.radius * 0.60) {
              goal = [nearObj.x, nearObj.y];
              prefField = nearObj.field;
            } else {
              wantHalt = true;
            }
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
            if (nearestThreat && nearestThreatD < 14 * FP && hpRatio < 0.6 && u.id !== centreAnchorId) {
              const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
              goal = [u.x + fxMul(9 * FP, fxCos(awayA)), u.y + fxMul(9 * FP, fxSin(awayA))];
            } else if (centreObj && tick >= centreOpensAt - 120) {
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
          // MBT: Primary armored backbone!
          const role = mbtRole.get(u.id) || { mode: "centre", obj: centreObj, huntPt: null, huntField: null };
          const isCentreAnchor = u.id === centreAnchorId;
          const assignedObj = role.obj;
          const slotOff = mbtSlotOffset.get(u.id) ?? 0;

          // Safe ammo resupply: NEVER abandon Centre when sole anchor!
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
            const inAssigned = assignedObj && dist(u.x, u.y, assignedObj.x, assignedObj.y) <= assignedObj.radius * 0.80;
            const soleOnCentre = isCentreAnchor && centreObj && myOnObj[centreIdx] <= 1;
            const damaged = hpRatio < 0.34 && mbts.some(m => m.id !== u.id && m.hp > u.hp + 45);
            const slotTarget = (role.mode === "centre" && mbtCentreSlotPos.has(u.id))
              ? mbtCentreSlotPos.get(u.id)
              : (assignedObj ? [assignedObj.x, assignedObj.y] : null);

            // 1. Friendly-fire lane unblock: sidestep to the OPPOSITE side of the blocking ally!
            if (bestBlocked && bestBlocked.chk.reason === "ff" && !bestShoot) {
              const blk = bestBlocked.chk.blocker;
              const toT = angleTo(u.x, u.y, bestBlocked.c.x, bestBlocked.c.y);
              let sideSign = slotOff !== 0 ? slotOff : 1;
              if (blk) {
                const vx = bestBlocked.c.x - u.x, vy = bestBlocked.c.y - u.y;
                const bx = blk.x - u.x, by = blk.y - u.y;
                const cross = vx * by - vy * bx;
                sideSign = cross >= 0 ? -1 : 1;
              }
              const sideA = angNorm(toT + 1024 * sideSign);
              let sx = u.x + fxMul(4.5 * FP, fxCos(sideA));
              let sy = u.y + fxMul(4.5 * FP, fxSin(sideA));
              if (!passableTile(sx >> FP_SHIFT, sy >> FP_SHIFT)) {
                const oppA = angNorm(toT - 1024 * sideSign);
                sx = u.x + fxMul(4.5 * FP, fxCos(oppA));
                sy = u.y + fxMul(4.5 * FP, fxSin(oppA));
              }
              if (soleOnCentre && centreObj) {
                goal = clampInsideObj(sx, sy, centreObj, 0.80);
              } else {
                goal = [sx, sy];
              }
            }
            // 2. Damaged MBT micro-reverse (stay in firing range & NEVER abandon Centre if sole anchor!)
            else if (damaged && !soleOnCentre && nearestThreat && nearestThreatD < 18 * FP && u.reload > 14) {
              const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
              const rx = u.x + fxMul(5 * FP, fxCos(awayA));
              const ry = u.y + fxMul(5 * FP, fxSin(awayA));
              goal = (assignedObj && inAssigned) ? clampInsideObj(rx, ry, assignedObj, 0.85) : [rx, ry];
              wantReverse = true;
            }
            // 3. Live clear shot! Stop-and-shoot on fire ticks; advance into Centre/objective between shots!
            else if (bestShoot) {
              const brakeTicks = Math.ceil(Math.abs(u.speed) / Math.max(1, spec.accel * 2));
              const aboutToFire = u.reload <= brakeTicks + 3;
              const dTarget = bestShoot.d;
              const optimalRange = bestShoot.c.kind === "mbt" ? 22 * FP : 19 * FP;

              if (aboutToFire && dTarget > 5.5 * FP) {
                // STOP-AND-SHOOT: brake to 0 speed for 0-degree moveDispersion!
                wantHalt = true;
              } else if (role.mode === "centre" && centreObj && !inAssigned) {
                // CRITICAL v3 FIX: Keep pushing INTO Centre between shots (never halt 10-15 tiles outside Centre!)
                const tgt = slotTarget || [centreObj.x, centreObj.y];
                goal = tgt;
                prefField = dist(u.x, u.y, centreObj.x, centreObj.y) > 6 * FP ? centreObj.field : null;
              } else if (role.mode === "hold_flank" && assignedObj && !inAssigned) {
                goal = [assignedObj.x, assignedObj.y];
                prefField = assignedObj.field;
              } else if (inAssigned) {
                // Already securely inside our objective! Hold ground & face front armor (NEVER reverse out of Centre!)
                if (dTarget < 3.5 * FP && bestShoot.c.kind === "mbt") {
                  const awayA = angleTo(bestShoot.c.x, bestShoot.c.y, u.x, u.y);
                  const rx = u.x + fxMul(2.5 * FP, fxCos(awayA));
                  const ry = u.y + fxMul(2.5 * FP, fxSin(awayA));
                  if (dist(rx, ry, assignedObj.x, assignedObj.y) <= assignedObj.radius * 0.78) {
                    goal = [rx, ry];
                    wantReverse = true;
                  } else {
                    wantHalt = true;
                  }
                } else {
                  wantHalt = true;
                }
              } else if (dTarget > optimalRange && !aheadComfortable) {
                // Hunter / open-field advance in echelon
                const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
                const offA = angNorm(toT + 1024 * (slotOff !== 0 ? slotOff : 1));
                const spread = mbts.length > 1 ? 3.2 * FP : 0;
                goal = [
                  bestShoot.c.x + fxMul(spread, fxCos(offA)),
                  bestShoot.c.y + fxMul(spread, fxSin(offA))
                ];
              } else {
                wantHalt = true;
              }
            }
            // 4. Enemy in range but terrain-occluded: peek around cover ONLY if not abandoning held objective!
            else if (bestBlocked && bestBlocked.chk.reason === "terrain" && !soleOnCentre && !(role.mode === "hold_flank" && inAssigned && aheadComfortable)) {
              if (role.mode === "centre" && centreObj && !inAssigned) {
                goal = slotTarget || [centreObj.x, centreObj.y];
                prefField = dist(u.x, u.y, centreObj.x, centreObj.y) > 6 * FP ? centreObj.field : null;
              } else {
                goal = [bestBlocked.c.x, bestBlocked.c.y];
              }
            }
            // 5. Execute explicit strategic objective role (ZERO debounce flicker / ZERO voluntary abandonment!)
            else {
              if (role.mode === "centre" && centreObj) {
                let tgt = slotTarget || [centreObj.x, centreObj.y];
                // If wreck/ability smoke sits between us and the enemy approach while Centre is contested, shift laterally inside Centre to regain LOS!
                if (smokeNearCentre && !bestShoot && smokes.length > 0) {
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
                    const sSign = slotOff !== 0 ? slotOff : ((u.id & 1) ? 1 : -1);
                    const shiftA = angNorm(toLook + 1024 * sSign);
                    tgt = clampInsideObj(
                      centreObj.x + fxMul(3.6 * FP, fxCos(shiftA)),
                      centreObj.y + fxMul(3.6 * FP, fxSin(shiftA)),
                      centreObj, 0.78
                    );
                  }
                }
                const dSlot = dist(u.x, u.y, tgt[0], tgt[1]);
                const dC = dist(u.x, u.y, centreObj.x, centreObj.y);
                if (dC > centreObj.radius * 0.75 || dSlot > 2.2 * FP) {
                  goal = tgt;
                  prefField = dC > 6.5 * FP ? centreObj.field : null;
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
              } else if (role.mode === "hunt") {
                if (role.huntPt) {
                  const dH = dist(u.x, u.y, role.huntPt[0], role.huntPt[1]);
                  if (dH > 3.5 * FP) {
                    goal = role.huntPt;
                    prefField = role.huntField;
                  } else if (nearestMem) {
                    goal = [nearestMem.x, nearestMem.y];
                  } else {
                    goal = enemySpawn;
                    prefField = enemySpawnField;
                  }
                } else if (nearestMem) {
                  goal = [nearestMem.x, nearestMem.y];
                } else if (centreObj) {
                  goal = [centreObj.x, centreObj.y];
                  prefField = centreObj.field;
                }
              }
            }
          }
        }

        // ---------- D. Execute Movement Orders ----------
        if (o.canMove && !isStunned) {
          if (st.backoffUntil > tick && !spec.air && !wantHalt) {
            order.throttle = -Math.round(0.65 * FP);
            order.steer = st.backoffSteer;
          } else if (wantHalt || !goal) {
            order.throttle = 0;
            const firingSoon = (spec.gun.mode === "direct" && (spec.gun.moveDispersion ?? 0) > 0 && bestShoot && u.reload <= 1);
            if (!firingSoon && !spec.air && (u.kind === "mbt" || u.kind === "apc")) {
              const fAng = faceThreatAng !== undefined
                ? faceThreatAng
                : (nearestMem ? angleTo(u.x, u.y, nearestMem.x, nearestMem.y) : angleTo(u.x, u.y, enemySpawn[0], enemySpawn[1]));
              const dFace = angDiff(u.heading, fAng);
              if (Math.abs(dFace) > 140) {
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
                fxClamp(goal[0], 2 * FP, (W - 2) * FP),
                fxClamp(goal[1], 2 * FP, (H - 2) * FP)
              ];
            } else {
              const canA = aStarBudget > 0 && ((tick + u.id) % 2 === 0 || st.stuck > 0);
              wp = getNavWaypoint(u, goal[0], goal[1], prefField, tick, canA);
              if (canA && st.pathTick === tick) aStarBudget--;
            }

            if (st.stuck >= 4 && !spec.air) {
              st.backoffUntil = tick + 10;
              st.backoffSteer = ((u.id + (tick >> 4)) & 1) ? FP : -FP;
              order.throttle = -Math.round(0.65 * FP);
              order.steer = st.backoffSteer;
            } else {
              const drv = computeDrive(u, spec, wp[0], wp[1], aliveOwn, contacts, slowMove, wantReverse, faceThreatAng);
              order.steer = drv.steer;
              order.throttle = drv.throttle;
            }
          }
        }

        // ---------- E. Weapons & Abilities ----------
        // 1. Engineer abilities (smoke & mines)
        if (spec.abilities) {
          if (u.charges.smoke > 0 && tick - lastSmokeTick > 180) {
            const enemyHasMissile = enemyKindsSeen.has("missile");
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

        // 2. Lock-on Missile weapon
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
        }
        // 3. Direct-fire main gun (MBT, APC, Scout)
        else if (spec.gun.mode === "direct") {
          const aimObj = bestShoot || bestBlocked;
          if (aimObj) {
            order.aimAt = [Math.round(aimObj.aimPt[0]), Math.round(aimObj.aimPt[1])];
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

            // Predict EXACT turret angle after this tick's slew + hull turn!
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
              ? (latErr <= hitR * 1.45 || bestShoot.d < 10 * FP)
              : (latErr <= hitR * 0.92 || bestShoot.d < 6.5 * FP || !!evadeGoal || hpRatio < 0.25);

            let ffSafe = true;
            if (spread > 0 && rules.friendlyFire) {
              const extraPad = Math.round(bestShoot.d * (spread / FULL) * TWO_PI);
              const chk2 = checkDirectBallistics(u, spec, spec.gun, ax, ay, bestShoot.c, aliveOwn, extraPad);
              if (!chk2.ok && chk2.reason === "ff") ffSafe = false;
            }

            if (tightAim && goodAccuracy && ffSafe) {
              order.fire = true;
            } else if (tightAim && !goodAccuracy && u.kind === "mbt" && !evadeGoal && o.canMove && !isStunned) {
              order.throttle = 0;
              order.steer = 0;
            }
          }
        }
        // 4. Indirect Artillery + Secondary MG
        else if (spec.gun.mode === "indirect") {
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
            if (bestArty) {
              order.fire = [Math.round(bestArty[0]), Math.round(bestArty[1])];
            }
          }
        }
        // 5. Engineer Secondary MG
        else if (spec.gun.mode === "none" && spec.secondary && u.reload2 === 0) {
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

        orders.push(order);
      }

      return { units: orders };
    }
  };
})();
