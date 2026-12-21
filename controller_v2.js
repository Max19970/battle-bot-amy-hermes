// battle.training Season 3 ("Combined Arms") tactical controller — v2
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
  let highSpots; // precomputed overlook tiles near centre
  let mineSpots; // precomputed choke tiles for engineer mines
  let artyPosts; // precomputed safe indirect-fire spots

  // Reused A* scratch buffers (zero allocations per tick)
  let aG, aPar, aStamp, aCurStamp, aHeap, aHeapF;
  let unitMem; // Map<unitId, per-unit navigation & micro state>
  let enemyMem; // Map<enemyId, tracked contact info>
  let enemyKindsSeen; // Map<kind, Set<id>>
  let focusTargetId;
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

  // Dial's ring-bucket Dijkstra from a set of seed tiles (computed backwards: cost of moving TO goal)
  const BUCKETS = 256;
  const DX8 = [1, -1, 0, 0, 1, 1, -1, -1];
  const DY8 = [0, 0, 1, -1, 1, -1, 1, -1];

  function buildFlowField(seeds) {
    const distArr = new Int32Array(N);
    distArr.fill(INF);
    const head = new Int32Array(BUCKETS);
    head.fill(-1);
    const next = new Int32Array(N);
    next.fill(-1);
    const inQ = new Uint8Array(N);

    let count = 0;
    let cur = 0;
    for (let s = 0; s < seeds.length; s++) {
      const idx = seeds[s];
      if (idx < 0 || idx >= N || !passGrid[idx]) continue;
      if (distArr[idx] === 0) continue;
      distArr[idx] = 0;
      next[idx] = head[0];
      head[0] = idx;
      inQ[idx] = 1;
      count++;
    }

    while (count > 0) {
      let b = cur & 255;
      while (head[b] === -1) {
        cur++;
        b = cur & 255;
      }
      const u = head[b];
      head[b] = next[u];
      next[u] = -1;
      inQ[u] = 0;
      count--;
      const du = distArr[u];
      if (du < cur) continue; // stale entry if re-pushed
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
          // Strict corner rule: both orthogonal tiles must be passable
          if (!passGrid[uy * W + nx] || !passGrid[ny * W + ux]) continue;
        }
        let step = moveCost[v];
        if (d >= 4) step = (step * 141) / 100 | 0;
        // Moving FROM v TO u: uphill if ground[u] > ground[v]
        const dh = hu - ground[v];
        if (dh > 0) step += dh > 18 ? 36 : dh * 2;
        if (step < 1) step = 1;
        if (step > 250) step = 250;
        const nd = du + step;
        if (nd < distArr[v]) {
          distArr[v] = nd;
          const nb = nd & 255;
          // If already queued in an older bucket, leave stale link? Avoid corruption by using simple re-push only if not inQ,
          // OR safer: unlink not needed if we use binary heap, wait — reusing next[v] while inQ[v]===1 corrupts list!
          // So only use bucket queue when not already inQ, else skip? No! We MUST relax shorter paths!
          // Let's use a tiny flat binary heap instead: zero bugs, still ~1.5 ms!
          if (!inQ[v]) {
            next[v] = head[nb];
            head[nb] = v;
            inQ[v] = 1;
            count++;
          }
        }
      }
    }
    return distArr;
  }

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
    let bestDist = field[startIdx];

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
        bestDist = nBestD;
      } else {
        break;
      }
      if (nBestD === 0) break;
    }
    return bestWp;
  }

  // Bounded local A* (reuses global typed arrays, max ~600 expansions)
  function localAStar(sx, sy, gx, gy, maxExp) {
    const sIdx = sy * W + sx;
    const gIdx = gy * W + gx;
    if (sIdx === gIdx) return [tileCenter(gx), tileCenter(gy)];
    if (!passableTile(gx, gy)) {
      const np = nearestPassable(gx, gy);
      gx = np[0]; gy = np[1];
    }
    const targetIdx = gy * W + gx;
    if (sIdx === targetIdx) return [tileCenter(gx), tileCenter(gy)];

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
    // Reconstruct chain back from bestNode to sIdx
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
        // Check current position
        const tNow = segmentHitT(sx, sy, ex, ey, f.x, f.y, pad);
        if (tNow !== null) {
          // Only care if friendly is before target or right behind it
          const dF = dist(sx, sy, f.x, f.y);
          if (dF <= dMuzzle + 2.5 * FP) {
            return { ok: false, reason: "ff", blocker: f, maxR, d: dMuzzle };
          }
        }
        // Check predicted friendly position when shell passes f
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

    // Check height hit-band at target (for ground targets)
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
    // Dampen lead slightly if target was turning sharply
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
    // If ground target's predicted tile is impassable (e.g. about to stop at building), clamp back to current pos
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
    // Special case: reverse while keeping front armor facing faceAngle
    if (reverseMode && !spec.air && faceAngle !== undefined) {
      const toWp = angleTo(u.x, u.y, wpX, wpY);
      const backAng = angNorm(faceAngle + HALF);
      const backDiff = Math.abs(angDiff(toWp, backAng));
      if (backDiff < 900) {
        const wantHead = angNorm(toWp + HALF);
        // Blend slightly toward facing threat while backing toward wp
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

    // Friendly hull separation vector (prevents traffic jams at spawn and bridges)
    let repX = 0, repY = 0;
    for (let i = 0; i < ownUnits.length; i++) {
      const f = ownUnits[i];
      if (!f.alive || f.id === u.id) continue;
      const fs = rules.units[f.kind];
      if (spec.air !== !!fs.air) continue;
      const dx = u.x - f.x, dy = u.y - f.y;
      const d = Math.hypot(dx, dy);
      const sep = spec.radius + fs.radius + 1.6 * FP;
      if (d > 1 && d < sep) {
        const w = (sep - d) / sep;
        repX += (dx / d) * w * 1.4;
        repY += (dy / d) * w * 1.4;
        // Extra sidestep if friendly is directly in front of our desired direction
        const toF = angleTo(u.x, u.y, f.x, f.y);
        if (Math.abs(angDiff(want, toF)) < 512) {
          const perp = u.id < f.id ? 1 : -1;
          repX += (-dy / d) * w * 1.3 * perp;
          repY += (dx / d) * w * 1.3 * perp;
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
    let throttle = ad > 800 ? 0 : ad > 450 ? Math.round(0.25 * FP) : ad > 220 ? Math.round(0.65 * FP) : (slow ? Math.round(0.55 * FP) : FP);

    // Exact 1-tick collision guard: never step into a building/corner/rock/water/friendly!
    if (!spec.air) {
      let step = simulateStep(u, spec, throttle, steer);
      if (wouldBlockAt(u, spec, step.nx, step.ny, ownUnits, contacts)) {
        // Try reduced throttle or pure turn or reverse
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
      ["mbt", "mbt", "drone", "scout"],
      ["mbt", "mbt", "scout", "scout"],
      ["mbt", "mbt", "apc"],
      ["mbt", "mbt", "mbt"],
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

    // If straight line is completely clear, drive directly!
    if (d < 22 * FP && isWalkableLine(u.x, u.y, gx, gy, false)) {
      return [gx, gy];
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
    const utx = fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const uty = fxClamp(u.y >> FP_SHIFT, 0, H - 1);

    if (st && st.path && st.path.length > 0 && st.pathGoal) {
      const gMoved = Math.abs(st.pathGoal[0] - gtx) + Math.abs(st.pathGoal[1] - gty);
      if (gMoved <= 3 && tick - st.pathTick < 22) {
        // Advance along cached path
        while (st.path.length > 0) {
          const p0 = st.path[0];
          const px = p0 % W, py = (p0 - px) / W;
          if (Math.abs(px - utx) <= 1 && Math.abs(py - uty) <= 1 && st.path.length > 1) {
            st.path.shift();
          } else break;
        }
        if (st.path.length > 0) {
          // String-pull up to 6 steps along path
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
      const path = localAStar(utx, uty, gtx, gty, 650);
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

    // Fallback for far dynamic goals (e.g. across river/gorge): route via nearest landmark flow field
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
        // Seed passable tiles near objective center (radius 2 tiles) so units enter well inside capture circle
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

      // Precompute good high-ground overlook spots on our side of centre
      highSpots = [];
      mineSpots = [];
      artyPosts = [];
      if (centreIdx >= 0) {
        const co = objMeta[centreIdx];
        const toMyAng = angleTo(co.x, co.y, mySpawn[0], mySpawn[1]);
        const toEnAng = angleTo(co.x, co.y, enemySpawn[0], enemySpawn[1]);
        for (let r = 8; r <= 24; r += 3) {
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
              const score = ground[idx] * 2 - Math.abs(r - 16) * 2 - (terrain[idx] === 1 ? 6 : 0);
              highSpots.push({ x: wx, y: wy, score });
            }
          }
        }
        highSpots.sort((a, b) => b.score - a.score);
        if (highSpots.length > 8) highSpots.length = 8;

        // Precompute mine spots on the enemy side of centre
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

        // Precompute safe artillery posts 28..44 tiles behind centre
        for (let r = 28; r <= 44; r += 4) {
          for (let off = -512; off <= 512; off += 256) {
            const a = angNorm(toMyAng + off);
            const sx = (co.x + fxMul(r * FP, fxCos(a))) >> FP_SHIFT;
            const sy = (co.y + fxMul(r * FP, fxSin(a))) >> FP_SHIFT;
            if (sx < 4 || sy < 4 || sx >= W - 4 || sy >= H - 4) continue;
            const idx = sy * W + sx;
            if (!passGrid[idx] || wallAdj[idx] >= 2) continue;
            if (mySpawnField[idx] >= INF) continue;
            // Avoid standing right next to tall towers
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
          lastX: u.x, lastY: u.y, resupplying: false,
          roleObj: -1
        });
      }
      enemyMem = new Map();
      enemyKindsSeen = new Map();
      focusTargetId = 0;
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

      // Mark non-live remembered contacts; prune ghosts if we have direct LOS to their last spot and they're gone
      for (const [id, m] of enemyMem) {
        if (liveById.has(id)) continue;
        m.live = false;
        const age = tick - m.lastSeen;
        if (age > 340) { enemyMem.delete(id); continue; }
        // If one of our units has clear LOS to m's last spot and it's not seen, expire quickly (dead or moved away)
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

      // Track potential collapsed bridge tile if unit blocked while trying to enter a bridge tile
      for (let i = 0; i < aliveOwn.length; i++) {
        const u = aliveOwn[i];
        const st = unitMem.get(u.id);
        if (!st) continue;
        if (u.blocked) {
          st.stuck++;
          // Check if the tile directly ahead is terrain 7 (bridge) and no unit is there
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

      // 2. Strategic game-state analysis
      const myScore = o.score[side];
      const enScore = o.score[1 - side];
      const scoreDiff = myScore - enScore;
      const ticksLeft = Math.max(0, rules.maxTicks - tick);
      const centreOpen = tick >= centreOpensAt;
      const centreOpeningSoon = tick >= centreOpensAt - 180; // start moving toward centre ~9s before open!

      let myIncome = 0, enIncome = 0, totalWeight = 0;
      for (let i = 0; i < objs.length; i++) {
        const ob = objs[i];
        totalWeight += ob.weight;
        if (!centreOpen && i === centreIdx) continue;
        if (ob.owner === side && ob.state === "held") myIncome += ob.weight;
        else if (ob.owner === (1 - side) && ob.state === "held") enIncome += ob.weight;
      }
      const projectedDiff = scoreDiff + (myIncome - enIncome) * Math.min(ticksLeft, 1200);
      const aheadComfortable = scoreDiff > 150 && myIncome >= enIncome && projectedDiff > 300;
      const behindUrgent = projectedDiff < -100 || (tick > centreOpensAt + 200 && myIncome < enIncome);

      // Classify our alive squad
      const mbts = [], apcs = [], scouts = [], drones = [], missiles = [], artys = [], engs = [];
      for (let i = 0; i < aliveOwn.length; i++) {
        const u = aliveOwn[i];
        if (u.kind === "mbt") mbts.push(u);
        else if (u.kind === "apc") apcs.push(u);
        else if (u.kind === "scout") scouts.push(u);
        else if (u.kind === "drone") drones.push(u);
        else if (u.kind === "missile") missiles.push(u);
        else if (u.kind === "artillery") artys.push(u);
        else if (u.kind === "engineer") engs.push(u);
      }

      // 3. Squad-level Focus Fire selection
      // Pick one high-priority live enemy that our heavy hitters can reach/kill together
      let bestFocus = 0, bestFocusScore = -1e9;
      const heavies = mbts.length ? mbts : (missiles.length ? missiles : aliveOwn);
      for (let i = 0; i < contacts.length; i++) {
        const c = contacts[i];
        const cs = rules.units[c.kind];
        if (cs.air && mbts.length > 0 && scouts.length === 0 && apcs.length === 0 && missiles.length === 0) continue;
        let reachCount = 0, minD = Infinity;
        for (let j = 0; j < heavies.length; j++) {
          const hU = heavies[j];
          const hs = rules.units[hU.kind];
          if (cs.air && !hs.gun.antiAir && !hs.gun.lockTicks) continue;
          const d = dist(hU.x, hU.y, c.x, c.y);
          if (d < minD) minD = d;
          if (d <= hs.gun.maxRange * 1.1) reachCount++;
        }
        if (reachCount === 0 && minD > 38 * FP) continue;
        const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
        let sc = reachCount * 40 - (minD / FP) * 1.5;
        // High priority threats
        if (c.kind === "missile") sc += 55;
        else if (c.kind === "artillery") sc += 50;
        else if (c.kind === "engineer") sc += 42;
        else if (c.kind === "mbt") sc += 38;
        else if (c.kind === "apc") sc += 36;
        else if (c.kind === "scout") sc += 24;
        else if (c.kind === "drone") sc += (scouts.length || apcs.length) ? 18 : -100;
        // Strong focus-fire bonus for wounded units!
        sc += (1 - c.hpFrac / FP) * 55;
        if (hpEst <= 45) sc += 35;
        if (c.id === focusTargetId) sc += 15; // hysteresis
        // Bonus if enemy is inside an objective
        for (let k = 0; k < objs.length; k++) {
          if (dist(c.x, c.y, objs[k].x, objs[k].y) <= objs[k].radius + 2 * FP) {
            sc += objs[k].weight * 14;
          }
        }
        if (sc > bestFocusScore) { bestFocusScore = sc; bestFocus = c.id; }
      }
      focusTargetId = bestFocus;

      // Track whether any non-air friendly is already holding/going to near flank or centre
      const nearObj = nearFlankIdx >= 0 ? objMeta[nearFlankIdx] : null;
      const farObj = farFlankIdx >= 0 ? objMeta[farFlankIdx] : null;
      const centreObj = centreIdx >= 0 ? objMeta[centreIdx] : null;
      const nearHeld = nearObj && objs[nearFlankIdx].owner === side && objs[nearFlankIdx].state === "held";
      const centreHeld = centreObj && objs[centreIdx].owner === side && objs[centreIdx].state === "held";

      // Check if an enemy drone is alive/visible (priority target for AA scouts/APCs)
      let enemyDrone = null;
      for (let i = 0; i < contacts.length; i++) {
        if (rules.units[contacts[i].kind].air) { enemyDrone = contacts[i]; break; }
      }
      const enemyHasOnlyAir = contacts.length > 0 && contacts.every(c => rules.units[c.kind].air) &&
        [...enemyMem.values()].every(m => rules.units[m.kind].air);

      // Allow at most 1 local A* replan per tick to keep QuickJS p99 tiny!
      let aStarBudget = 1;
      const orders = [];

      // Sort heavies by index for deterministic lateral echelon spread
      const mbtIndex = new Map();
      mbts.forEach((u, idx) => mbtIndex.set(u.id, idx));

      for (let ui = 0; ui < aliveOwn.length; ui++) {
        const u = aliveOwn[ui];
        const spec = rules.units[u.kind];
        const st = unitMem.get(u.id) || { stuck: 0, backoffUntil: -1, backoffSteer: FP, path: null, pathGoal: null, pathTick: -999, resupplying: false };
        if (!unitMem.has(u.id)) unitMem.set(u.id, st);
        const order = { id: u.id };

        const hpRatio = u.hp / Math.max(1, u.maxHp);
        const isStunned = (u.stunnedUntil ?? 0) > tick;

        // ---------- A. Target Evaluation for THIS Unit ----------
        let bestShoot = null;   // best shootable live contact (clear ballistics + no FF)
        let bestShootScore = -1e9;
        let bestBlocked = null; // best live contact currently blocked by FF or terrain (so we can sidestep/peek)
        let bestBlockedScore = -1e9;
        let nearestThreat = null, nearestThreatD = Infinity;
        let nearestEnemy = null, nearestEnemyD = Infinity;

        for (let ci = 0; ci < contacts.length; ci++) {
          const c = contacts[ci];
          const cs = rules.units[c.kind];
          const d = dist(u.x, u.y, c.x, c.y);
          if (d < nearestEnemyD) { nearestEnemyD = d; nearestEnemy = c; }
          // Threat check: can this enemy hurt us?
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

            // Target score for this unit
            let ts = expDmg * 2.4 - (d / FP) * 0.9;
            if (c.id === focusTargetId) ts += 28;
            if (hpEst <= expDmg) ts += 55; // guaranteed kill shot!
            else if (hpEst <= expDmg * 2) ts += 22;
            if (cs.air && spec.gun.antiAir) ts += 65; // AA units shred drones!
            if (c.kind === "missile") ts += 34;
            else if (c.kind === "artillery") ts += 30;
            else if (c.kind === "engineer") ts += 24;
            else if (c.kind === "apc") ts += 20;
            else if (c.kind === "mbt") ts += (expDmg >= 15 ? 25 : -15); // scouts avoid shooting MBT front if better target exists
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
            // Sprint away from blast center; prefer direction aligned with current heading so we accelerate immediately!
            const awayAng = angleTo(inc.x, inc.y, u.x, u.y);
            const perp1 = angNorm(awayAng + 1024), perp2 = angNorm(awayAng - 1024);
            let bestAng = awayAng;
            if (dInc > 1.5 * FP) {
              // Pick between away, perp1, perp2 whichever is closest to current heading and passable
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
        let faceThreatAng = nearestThreat ? angleTo(u.x, u.y, nearestThreat.x, nearestThreat.y) : undefined;

        if (evadeGoal) {
          goal = evadeGoal;
        } else if (u.kind === "drone") {
          // DRONE: Flying 36-tile eye-in-the-sky; stay outside enemy AA (scout 18, apc 14, missile 40)!
          // Pick best spot target: enemy heavy / missile / artillery / APC, else scout around centre & enemy flank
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

          // Compute AA danger repulsion
          let dangerX = 0, dangerY = 0, inAADanger = false;
          for (const m of enemyMem.values()) {
            if (tick - m.lastSeen > 80) continue;
            const ms = rules.units[m.kind];
            let aaRange = 0;
            if (ms.gun.antiAir) aaRange = ms.gun.maxRange;
            else if (ms.secondary?.antiAir) aaRange = ms.secondary.maxRange;
            else if (ms.gun.lockTicks) aaRange = Math.min(ms.gun.maxRange, 28 * FP); // stay wide of missile if possible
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
              // Gentle lateral orbit (also sidesteps smoke!)
              const toT = angleTo(u.x, u.y, spotTarget.x, spotTarget.y);
              const orbitA = angNorm(toT + 1024);
              goal = [u.x + fxMul(6 * FP, fxCos(orbitA)), u.y + fxMul(6 * FP, fxSin(orbitA))];
              // Check if smoke is blocking LOS to spotTarget
              if (smokes.length && !spotTarget.live) {
                goal = [u.x + fxMul(10 * FP, fxCos(orbitA)), u.y + fxMul(10 * FP, fxSin(orbitA))];
              }
            }
          } else {
            // Early/quiet patrol: sweep across centre toward enemy flank and enemy spawn
            const patrolPts = [];
            if (centreObj) patrolPts.push([centreObj.x, centreObj.y]);
            if (farObj) patrolPts.push([farObj.x, farObj.y]);
            if (nearObj) patrolPts.push([nearObj.x, nearObj.y]);
            patrolPts.push(enemySpawn);
            const phase = Math.floor(tick / 260) % patrolPts.length;
            goal = patrolPts[phase];
          }
        } else if (u.kind === "scout") {
          // SCOUT: Early flank capper -> Drone hunter -> Flanker/Spotter -> Uncontested objective stealer
          const damaged = hpRatio < 0.45;
          const myFlankNeedsCap = nearObj && !(objs[nearFlankIdx].owner === side && objs[nearFlankIdx].state === "held");
          const enemyOnNear = nearObj && contacts.some(c => !rules.units[c.kind].air && dist(c.x, c.y, nearObj.x, nearObj.y) < nearObj.radius + 8 * FP);

          if (enemyDrone && !damaged && dist(u.x, u.y, enemyDrone.x, enemyDrone.y) < 34 * FP) {
            // Hunt enemy drone! (2 shots kill it!)
            const dDr = dist(u.x, u.y, enemyDrone.x, enemyDrone.y);
            if (dDr > spec.gun.maxRange * 0.72) goal = [enemyDrone.x, enemyDrone.y];
            else wantHalt = true;
          } else if (!centreOpen && myFlankNeedsCap && !enemyOnNear && apcs.length === 0) {
            // Pre-500: sprint straight to capture our near flank!
            goal = [nearObj.x, nearObj.y];
            prefField = nearObj.field;
          } else if (myFlankNeedsCap && !enemyOnNear && !damaged && (dist(u.x, u.y, nearObj.x, nearObj.y) < 28 * FP || nearObj.weight >= 2)) {
            goal = [nearObj.x, nearObj.y];
            prefField = nearObj.field;
          } else if (nearestThreat && nearestThreatD < (damaged ? 22 * FP : 16 * FP) && !rules.units[nearestThreat.kind].air) {
            // Kite away from heavy threats! Stay at 20-26 tiles (outside MBT 20 sensor, inside scout 30 sensor!)
            const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
            goal = [u.x + fxMul(10 * FP, fxCos(awayA)), u.y + fxMul(10 * FP, fxSin(awayA))];
          } else if (bestShoot && bestShoot.c.kind !== "mbt" && !damaged) {
            // Engage soft target (enemy scout, engineer, artillery, missile, drone)
            if (bestShoot.d > spec.gun.maxRange * 0.8) goal = [bestShoot.c.x, bestShoot.c.y];
            else wantHalt = true;
          } else if (farObj && !(objs[farFlankIdx].owner === side && objs[farFlankIdx].state === "held") && !contacts.some(c => dist(c.x, c.y, farObj.x, farObj.y) < 16 * FP)) {
            // Sneak-cap enemy flank if unguarded!
            goal = [farObj.x, farObj.y];
            prefField = farObj.field;
          } else if (centreObj && centreOpeningSoon && !centreHeld && !contacts.some(c => c.kind === "mbt" && dist(c.x, c.y, centreObj.x, centreObj.y) < 15 * FP)) {
            goal = [centreObj.x, centreObj.y];
            prefField = centreObj.field;
          } else if (nearestMem) {
            // Shadow enemy at standoff sensor range (~24 tiles)
            const dM = dist(u.x, u.y, nearestMem.x, nearestMem.y);
            if (dM > 26 * FP) goal = [nearestMem.x, nearestMem.y];
            else if (dM < 20 * FP) {
              const awayA = angleTo(nearestMem.x, nearestMem.y, u.x, u.y);
              goal = [u.x + fxMul(8 * FP, fxCos(awayA)), u.y + fxMul(8 * FP, fxSin(awayA))];
            } else wantHalt = true;
          } else if (centreObj) {
            // Screen ahead/flank of centre
            goal = [centreObj.x, centreObj.y];
            prefField = centreObj.field;
          }
        } else if (u.kind === "apc") {
          // APC: 2x capture machine! Grab near flank early -> hold Centre at 8 pts/tick -> survive!
          const criticalHp = hpRatio < 0.35;
          if (criticalHp && nearestThreat && nearestThreatD < 22 * FP) {
            const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
            goal = [u.x + fxMul(10 * FP, fxCos(awayA)), u.y + fxMul(10 * FP, fxSin(awayA))];
            wantReverse = true;
          } else if (!centreOpeningSoon && nearObj && !nearHeld) {
            goal = [nearObj.x, nearObj.y];
            prefField = nearObj.field;
          } else if (centreObj && centreOpeningSoon) {
            const dC = dist(u.x, u.y, centreObj.x, centreObj.y);
            if (dC > centreObj.radius * 0.55) {
              goal = [centreObj.x, centreObj.y];
              prefField = centreObj.field;
            } else {
              wantHalt = true;
            }
          } else if (nearObj) {
            goal = [nearObj.x, nearObj.y];
            prefField = nearObj.field;
          }
        } else if (u.kind === "missile") {
          // MISSILE: Stay 22..37 tiles behind cover, resupply if ammo === 0
          if (u.ammo === 0 && ticksLeft > 800) st.resupplying = true;
          if (st.resupplying) {
            const cap = spec.ammo ?? 6;
            if (u.ammo >= Math.min(cap, 3)) {
              st.resupplying = false;
            } else {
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
              if (nearestEnemyD > spec.gun.maxRange * 0.88) {
                goal = [nearestEnemy.x, nearestEnemy.y];
              } else if (nearestEnemyD < 22 * FP) {
                const awayA = angleTo(nearestEnemy.x, nearestEnemy.y, u.x, u.y);
                goal = [u.x + fxMul(8 * FP, fxCos(awayA)), u.y + fxMul(8 * FP, fxSin(awayA))];
              } else {
                wantHalt = true;
              }
            } else if (highSpots.length > 0) {
              goal = [highSpots[0].x, highSpots[0].y];
            } else if (centreObj) {
              // Hang back 22 tiles behind centre on our side
              const backA = angleTo(centreObj.x, centreObj.y, mySpawn[0], mySpawn[1]);
              goal = [centreObj.x + fxMul(22 * FP, fxCos(backA)), centreObj.y + fxMul(22 * FP, fxSin(backA))];
            }
          }
        } else if (u.kind === "artillery") {
          // ARTILLERY: Stay 28..45 tiles behind centre on open ground, evade close threats, resupply if out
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
          // ENGINEER: Lay mines on centre approaches -> support MBTs with smoke -> cap objectives
          if (u.charges.mine > 0 && mineSpots.length > 0 && tick < 1200) {
            // Find unmined mineSpot
            let chosenMine = null;
            for (const ms of mineSpots) {
              const alreadyMined = (o.mines || []).some(m => dist(m.x, m.y, ms.x, ms.y) < 3.5 * FP);
              if (!alreadyMined) { chosenMine = ms; break; }
            }
            if (chosenMine && dist(u.x, u.y, chosenMine.x, chosenMine.y) > 1.5 * FP) {
              goal = [chosenMine.x, chosenMine.y];
            } else if (chosenMine) {
              wantHalt = true;
            }
          }
          if (!goal && !wantHalt) {
            if (nearestThreat && nearestThreatD < 14 * FP && hpRatio < 0.6) {
              const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
              goal = [u.x + fxMul(9 * FP, fxCos(awayA)), u.y + fxMul(9 * FP, fxSin(awayA))];
            } else if (centreObj && centreOpeningSoon) {
              goal = [centreObj.x, centreObj.y];
              prefField = centreObj.field;
            } else if (nearObj && !nearHeld) {
              goal = [nearObj.x, nearObj.y];
              prefField = nearObj.field;
            } else if (centreObj) {
              goal = [centreObj.x, centreObj.y];
              prefField = centreObj.field;
            }
          }
        } else {
          // MBT: Primary armored backbone!
          // Check ammo resupply (only if 0 ammo and plenty of time and we have a healthy ally)
          if (u.ammo === 0 && ticksLeft > 900 && (mbts.length > 1 || apcs.length > 0)) st.resupplying = true;
          if (st.resupplying) {
            if (u.ammo >= 8 || ticksLeft < 600) st.resupplying = false;
            else {
              const dHome = dist(u.x, u.y, mySpawn[0], mySpawn[1]);
              if (dHome <= (rules.resupply?.radius ?? 3 * FP) * 0.75) wantHalt = true;
              else { goal = mySpawn; prefField = mySpawnField; }
            }
          }

          if (!st.resupplying) {
            const idx = mbtIndex.get(u.id) ?? 0;
            const echelonSign = (idx % 2 === 0) ? 1 : -1;
            const damaged = hpRatio < 0.34 && mbts.some(m => m.id !== u.id && m.hp > u.hp + 40);

            // Check if blocked by a friendly in our firing lane -> sidestep laterally!
            if (bestBlocked && bestBlocked.chk.reason === "ff" && !bestShoot) {
              const toT = angleTo(u.x, u.y, bestBlocked.c.x, bestBlocked.c.y);
              const sideA = angNorm(toT + 1024 * echelonSign);
              const sx = u.x + fxMul(5 * FP, fxCos(sideA));
              const sy = u.y + fxMul(5 * FP, fxSin(sideA));
              if (passableTile(sx >> FP_SHIFT, sy >> FP_SHIFT)) {
                goal = [sx, sy];
              } else {
                const oppA = angNorm(toT - 1024 * echelonSign);
                goal = [u.x + fxMul(5 * FP, fxCos(oppA)), u.y + fxMul(5 * FP, fxSin(oppA))];
              }
            } else if (damaged && nearestThreat && nearestThreatD < 25 * FP && u.reload > 12) {
              // Damaged MBT reverses (front armor facing threat!) while reloading to preserve 100% gun DPS
              const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
              goal = [u.x + fxMul(8 * FP, fxCos(awayA)), u.y + fxMul(8 * FP, fxSin(awayA))];
              wantReverse = true;
            } else if (bestShoot) {
              // We have a live, clear shot!
              const brakeTicks = Math.ceil(Math.abs(u.speed) / Math.max(1, spec.accel * 2));
              const aboutToFire = u.reload <= brakeTicks + 3;
              const dTarget = bestShoot.d;
              const optimalRange = bestShoot.c.kind === "mbt" ? 23 * FP : 20 * FP;

              if (aboutToFire && dTarget > 6 * FP) {
                // STOP-AND-SHOOT: brake to 0 speed for 0-degree moveDispersion!
                wantHalt = true;
              } else if (aheadComfortable && centreObj && dist(u.x, u.y, centreObj.x, centreObj.y) <= centreObj.radius + 8 * FP) {
                // Defending while ahead: hold our firing ground, face front armor!
                wantHalt = true;
              } else if (dTarget < 11 * FP && bestShoot.c.kind === "mbt") {
                // Don't face-hug enemy MBT; reverse slightly while keeping front armor
                const awayA = angleTo(bestShoot.c.x, bestShoot.c.y, u.x, u.y);
                goal = [u.x + fxMul(5 * FP, fxCos(awayA)), u.y + fxMul(5 * FP, fxSin(awayA))];
                wantReverse = true;
              } else if (dTarget > optimalRange && !aheadComfortable) {
                // Advance in echelon formation (spread laterally so 2 MBTs don't block each other!)
                const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
                const offA = angNorm(toT + 1024 * echelonSign);
                const spread = mbts.length > 1 ? 3.5 * FP : 0;
                goal = [
                  bestShoot.c.x + fxMul(spread, fxCos(offA)),
                  bestShoot.c.y + fxMul(spread, fxSin(offA))
                ];
              } else if (centreObj && centreOpen && !centreHeld && dist(u.x, u.y, centreObj.x, centreObj.y) > centreObj.radius * 0.7) {
                // Between shots (while reloading!), creep toward centre to capture/contest!
                goal = [centreObj.x, centreObj.y];
                prefField = centreObj.field;
              } else {
                wantHalt = true;
              }
            } else if (bestBlocked && bestBlocked.chk.reason === "terrain") {
              // Enemy is in range but behind a building/ridge — push around cover to get LOS!
              goal = [bestBlocked.c.x, bestBlocked.c.y];
            } else {
              // No immediate clear target — play objectives & strategic positioning!
              if (!centreOpeningSoon) {
                // Pre-deployment (ticks 0..320):
                // If no scout/APC is capturing near flank and near flank is close, send MBT #1 to flank, MBT #0 toward centre overlook!
                if (idx === 1 && scouts.length === 0 && apcs.length === 0 && nearObj && !nearHeld) {
                  goal = [nearObj.x, nearObj.y];
                  prefField = nearObj.field;
                } else if (highSpots.length > idx) {
                  // Stage on high ground overlooking centre!
                  const hs = highSpots[idx];
                  if (dist(u.x, u.y, hs.x, hs.y) > 2.5 * FP) goal = [hs.x, hs.y];
                  else wantHalt = true;
                } else if (centreObj) {
                  const backA = angleTo(centreObj.x, centreObj.y, mySpawn[0], mySpawn[1]);
                  const sideA = angNorm(backA + 1024 * echelonSign);
                  const gx = centreObj.x + fxMul(9 * FP, fxCos(backA)) + fxMul(3 * FP, fxCos(sideA));
                  const gy = centreObj.y + fxMul(9 * FP, fxSin(backA)) + fxMul(3 * FP, fxSin(sideA));
                  if (dist(u.x, u.y, gx, gy) > 3 * FP) { goal = [gx, gy]; prefField = centreObj.field; }
                  else wantHalt = true;
                }
              } else {
                // Centre is open or about to open!
                // Pick best objective to capture/defend
                const needCentre = centreObj && !centreHeld;
                const needNear = nearObj && !nearHeld;
                const needFar = farObj && !(objs[farFlankIdx].owner === side && objs[farFlankIdx].state === "held");

                if (needCentre) {
                  // Spread 2 MBTs slightly inside centre radius so they don't bump or block each other
                  const toEnA = angleTo(centreObj.x, centreObj.y, enemySpawn[0], enemySpawn[1]);
                  const sideA = angNorm(toEnA + 1024 * echelonSign);
                  const offR = mbts.length > 1 ? 2.5 * FP : 0;
                  const cx = centreObj.x + fxMul(offR, fxCos(sideA));
                  const cy = centreObj.y + fxMul(offR, fxSin(sideA));
                  if (dist(u.x, u.y, cx, cy) > 2.2 * FP) {
                    goal = [cx, cy];
                    prefField = dist(u.x, u.y, centreObj.x, centreObj.y) > 6 * FP ? centreObj.field : null;
                  } else {
                    wantHalt = true;
                  }
                } else if (idx === 1 && needNear && scouts.length === 0) {
                  goal = [nearObj.x, nearObj.y];
                  prefField = nearObj.field;
                } else if (aheadComfortable) {
                  // Ahead and holding centre: stay on/near centre overlooking enemy approaches!
                  const anchor = (idx === 1 && nearObj && objs[nearFlankIdx].owner === side && dist(u.x, u.y, nearObj.x, nearObj.y) < 16 * FP)
                    ? nearObj : centreObj;
                  if (anchor && dist(u.x, u.y, anchor.x, anchor.y) > anchor.radius * 0.7) {
                    goal = [anchor.x, anchor.y];
                    prefField = anchor.field;
                  } else {
                    wantHalt = true;
                  }
                } else if (nearestMem && (!centreHeld || dist(u.x, u.y, nearestMem.x, nearestMem.y) < 34 * FP)) {
                  // Pursue last-seen enemy to finish them off!
                  goal = [nearestMem.x, nearestMem.y];
                } else if (idx === 1 && needFar && behindUrgent) {
                  goal = [farObj.x, farObj.y];
                  prefField = farObj.field;
                } else if (centreObj) {
                  // Hold centre if nobody else is inside it
                  const someoneOnCentre = aliveOwn.some(f => f.id !== u.id && !rules.units[f.kind].air && dist(f.x, f.y, centreObj.x, centreObj.y) <= centreObj.radius - FP);
                  if (!someoneOnCentre) {
                    if (dist(u.x, u.y, centreObj.x, centreObj.y) > centreObj.radius * 0.5) {
                      goal = [centreObj.x, centreObj.y];
                      prefField = centreObj.field;
                    } else wantHalt = true;
                  } else if (needNear) {
                    goal = [nearObj.x, nearObj.y];
                    prefField = nearObj.field;
                  } else if (needFar) {
                    goal = [farObj.x, farObj.y];
                    prefField = farObj.field;
                  } else {
                    // Hold overwatch near centre
                    wantHalt = true;
                  }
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
            // Face front armor toward threat when halted (for MBT/APC), EXCEPT on fire tick!
            const firingSoon = (spec.gun.mode === "direct" && (spec.gun.moveDispersion ?? 0) > 0 && bestShoot && u.reload <= 1);
            if (!firingSoon && !spec.air && (u.kind === "mbt" || u.kind === "apc")) {
              const fAng = faceThreatAng !== undefined
                ? faceThreatAng
                : (nearestMem ? angleTo(u.x, u.y, nearestMem.x, nearestMem.y) : angleTo(u.x, u.y, enemySpawn[0], enemySpawn[1]));
              const dFace = angDiff(u.heading, fAng);
              if (Math.abs(dFace) > 140) { // Keep front armor within ~12 deg of threat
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
            // Smoke if an enemy missile is alive & close, OR a friendly MBT/APC is wounded under fire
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
          // Pick target: keep existing lockTarget if still valid & visible & in range!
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
            // Start locking early (even while reloading!) so lock completes right as reload reaches 0!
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
            const ax = Math.round(aimObj.aimPt[0]);
            const ay = Math.round(aimObj.aimPt[1]);
            order.aimAt = [ax, ay];
          } else if (nearestMem) {
            order.aimAt = [Math.round(nearestMem.x), Math.round(nearestMem.y)];
          } else {
            // Pre-aim toward enemy spawn / centre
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

            // Predict EXACT speed & dispersion on this tick!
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

            // If we can fire this tick by zeroing steer for 1 tick (kills hull-turn dispersion & scout gun drift!):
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

            // Fire if aimed tightly AND dispersion won't waste the shot!
            const tightAim = aimErr <= Math.min(spec.gun.aimTolerance, u.kind === "mbt" ? 18 : 48);
            const goodAccuracy = (u.kind === "scout")
              ? (latErr <= hitR * 1.45 || bestShoot.d < 10 * FP)
              : (latErr <= hitR * 0.92 || bestShoot.d < 6.5 * FP || !!evadeGoal || hpRatio < 0.25);

            // Re-check friendly fire with extra dispersion pad if moving!
            let ffSafe = true;
            if (spread > 0 && rules.friendlyFire) {
              const extraPad = Math.round(bestShoot.d * (spread / FULL) * TWO_PI);
              const chk2 = checkDirectBallistics(u, spec, spec.gun, ax, ay, bestShoot.c, aliveOwn, extraPad);
              if (!chk2.ok && chk2.reason === "ff") ffSafe = false;
            }

            if (tightAim && goodAccuracy && ffSafe) {
              order.fire = true;
            } else if (tightAim && !goodAccuracy && u.kind === "mbt" && !evadeGoal && o.canMove && !isStunned) {
              // Brake cleanly to fire a laser shot on the next 1-3 ticks!
              order.throttle = 0;
              order.steer = 0;
            }
          }
        }
        // 4. Indirect Artillery + Secondary MG
        else if (spec.gun.mode === "indirect") {
          // Close-range secondary MG self-defense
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
            // Find best indirect target (prefer stationary/slow targets, clear arc, no friendly in splash!)
            let bestArty = null, bestAS = -1e9;
            const splashSafe = spec.gun.splash + 2.2 * FP;
            for (const m of enemyMem.values()) {
              const age = tick - m.lastSeen;
              if (age > 25) continue;
              const ms = rules.units[m.kind];
              if (ms.air) continue;
              const d = dist(u.x, u.y, m.x, m.y);
              if (d < spec.gun.minRange || d > spec.gun.maxRange) continue;
              // Flight time = 2s + 0.05s/tile
              const flight = Math.round(2 * rules.tickHz + (d / FP) * (rules.tickHz * 0.05));
              // Lead only gently for slow movers; strongly prefer stationary targets!
              let ix = m.x, iy = m.y;
              const spdTiles = Math.abs(m.speed) / FP * rules.tickHz;
              if (m.live && spdTiles > 0.2 && spdTiles < 4.0) {
                ix = fxClamp(Math.round(m.x + fxMul(m.speed * Math.round(flight * 0.65), fxCos(m.heading))), FP, (W - 1) * FP);
                iy = fxClamp(Math.round(m.y + fxMul(m.speed * Math.round(flight * 0.65), fxSin(m.heading))), FP, (H - 1) * FP);
              }
              const dImp = dist(u.x, u.y, ix, iy);
              if (dImp < spec.gun.minRange || dImp > spec.gun.maxRange) continue;
              // Never splash friendlies!
              if (aliveOwn.some(f => !rules.units[f.kind].air && dist(f.x, f.y, ix, iy) < splashSafe)) continue;
              // Check urban arc clearance!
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
        // 5. Engineer Secondary MG (hull-fixed, AA capable!)
        else if (spec.gun.mode === "none" && spec.secondary && u.reload2 === 0) {
          if (nearestEnemy && nearestEnemyD <= spec.secondary.maxRange) {
            const want = angleTo(u.x, u.y, nearestEnemy.x, nearestEnemy.y);
            const dH = angDiff(u.heading, want);
            if (Math.abs(dH) <= spec.secondary.aimTolerance) {
              // Quick FF check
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
