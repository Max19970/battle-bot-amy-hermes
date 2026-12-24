// battle.training Armor Season 3 (s3.0.1) — amy-hermes controller_v11 (Combined Arms)
// Draft policy: always 3xMBT.
// v11 over v10: exact forestDepth BFS (<=2 tile forest-edge discipline vs air/missiles + open-ground flow fields),
// anti-2m2d post-kill centre-anchor + score-protect disengage (enIncome==0), missile 200t reload / 50t lock window micro,
// hit-triggered lane-locked HP relay (0.62/0.48, no cross-swap / no rear turns), tuned nature concave (7.2/0.6 mirror,
// 5.6/-0.8 anti-missile), 4.0t counter-smoke sidestep, cleaner pre-shot halt (brakeTicks+4), tighter bow alignment (55).

(function () {
  "use strict";

  const FP = 65536;
  const FP_SHIFT = 16;
  const FULL = 4096;
  const HALF = 2048;
  const MASK = 4095;
  const TWO_PI = Math.PI * 2;
  const INF = 0x3fffffff;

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
    if (d >= HALF) d -= FULL;
    return d;
  }
  function angleTo(ax, ay, bx, by) {
    return Math.round((Math.atan2(by - ay, bx - ax) / TWO_PI) * FULL) & MASK;
  }
  function dist(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay); }
  function tileCenter(t) { return (t << FP_SHIFT) + (FP >> 1); }

  function segmentHitT(ax, ay, bx, by, cx, cy, r) {
    const dx = bx - ax, dy = by - ay;
    const fx = ax - cx, fy = ay - cy;
    const a = dx * dx + dy * dy;
    const r2 = r * r;
    if (a < 1) return (fx * fx + fy * fy) <= r2 ? 0 : null;
    const b = 2 * (fx * dx + fy * dy);
    const c = fx * fx + fy * fy - r2;
    let disc = b * b - 4 * a * c;
    if (disc < 0) return null;
    disc = Math.sqrt(disc);
    const t1 = (-b - disc) / (2 * a);
    const t2 = (-b + disc) / (2 * a);
    if (t2 < 0 || t1 > 1) return null;
    return t1 < 0 ? 0 : t1;
  }

  function traceSegment(w, h, ox, oy, tx, ty, visit, corner) {
    let cx = ox >> FP_SHIFT, cy = oy >> FP_SHIFT;
    const ex = tx >> FP_SHIFT, ey = ty >> FP_SHIFT;
    const dx = tx - ox, dy = ty - oy;
    const adx = dx < 0 ? -dx : dx;
    const ady = dy < 0 ? -dy : dy;
    const sx = dx > 0 ? 1 : dx < 0 ? -1 : 0;
    const sy = dy > 0 ? 1 : dy < 0 ? -1 : 0;
    if (adx === 0 && ady === 0) {
      if (cx >= 0 && cy >= 0 && cx < w && cy < h) visit(cx, cy, 0, 1);
      return;
    }
    const nextX = sx > 0 ? ((cx + 1) << FP_SHIFT) - ox : sx < 0 ? ox - (cx << FP_SHIFT) : Infinity;
    const nextY = sy > 0 ? ((cy + 1) << FP_SHIFT) - oy : sy < 0 ? oy - (cy << FP_SHIFT) : Infinity;
    let txN = sx === 0 ? Infinity : nextX / adx;
    let tyN = sy === 0 ? Infinity : nextY / ady;
    const stepX = sx === 0 ? Infinity : FP / adx;
    const stepY = sy === 0 ? Infinity : FP / ady;
    let t = 0;
    let guard = w + h + 16;
    while (guard-- > 0) {
      const tNext = txN < tyN ? (txN < 1 ? txN : 1) : (tyN < 1 ? tyN : 1);
      if (cx >= 0 && cy >= 0 && cx < w && cy < h) {
        if (visit(cx, cy, t, tNext)) return;
      }
      if ((cx === ex && cy === ey) || tNext >= 1 - 1e-12) return;
      t = tNext;
      if (Math.abs(txN - tyN) < 1e-9) {
        if (corner && corner(cx + sx, cy, cx, cy + sy, t)) return;
        cx += sx; cy += sy;
        txN += stepX; tyN += stepY;
      } else if (txN < tyN) {
        cx += sx; txN += stepX;
      } else {
        cy += sy; tyN += stepY;
      }
    }
  }

  // ---------- Per-match state (cleanly reset in hello()) ----------
  let rules, map, side, W, H, N;
  let terrain, heights, ground, fog, isUrban, isBridge, family;
  let passGrid, wallAdj, moveCost, forestEdge, forestDepth;
  let brokenTiles;
  let mySpawn, enemySpawn, mySpawnTile, enemySpawnTile;
  let mySpawnField, enemySpawnField, centreOpenField;
  let enemyLeftPt, enemyRightPt, enemyLeftField, enemyRightField;
  let objMeta, centreIdx, nearFlankIdx, farFlankIdx, centreOpensAt;
  let packSweepPts; // ordered enemy-half sweep waypoints (all verified reachable!)
  let packSweepIdx, packSweepReachTick;
  let lastKitePos, lastKitePosTick;
  let unitMem, enemyMem, enemyRosterSeen, enemyKindsSeen, enemyDestroyedIds;
  let focusTargetId, centreAnchorId, flankAnchorId;
  let globalBlindFireTick, globalBlindFireTarget, globalBlindFireIsMissile;
  let inferredEnemyMissile, lastMissileHitTick, missileHitsTaken;
  let pendingShells, lastSawArmedGroundTick, prevSmokeCount, smokeDropTick, enemyHasAir;

  // Coarse 4x4 navigation grid (32x32 = 1024 cells) for instant map-wide pathfinding!
  let CW, CH, CN;
  let cAnchorX, cAnchorY, cPass, cAdj; // bitmask: 1=+x, 2=-x, 4=+y, 8=-y
  let cG, cPar, cStamp, cCurStamp, cHeap, cHeapF;

  // Cached concave slots
  let cachedSlots, cachedSlotWing, cachedSlotTick, cachedSlotAxis, cachedSlotCount;

  // O(N) Dial's bucket queue scratch buffers
  const BUCKETS = 128;
  const B_MASK = 127;
  let bucketHead, nextNode, prevNode, nodeBucket;
  let aG, aPar, aStamp, aCurStamp, aHeap, aHeapF;
  let aStarCallsThisTick = 0;
  let spotSearchCallsThisTick = 0;

  function passableTile(tx, ty) {
    if (tx < 0 || ty < 0 || tx >= W || ty >= H) return false;
    const idx = ty * W + tx;
    return passGrid[idx] === 1 && !brokenTiles.has(idx);
  }

  function groundAt(x, y) {
    const tx = fxClamp(x >> FP_SHIFT, 0, W - 1);
    const ty = fxClamp(y >> FP_SHIFT, 0, H - 1);
    return ground[ty * W + tx];
  }

  function nearestPassable(tx0, ty0) {
    tx0 = fxClamp(tx0, 1, W - 2);
    ty0 = fxClamp(ty0, 1, H - 2);
    if (passableTile(tx0, ty0)) return [tx0, ty0];
    for (let r = 1; r <= 16; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
          const x = tx0 + dx, y = ty0 + dy;
          if (passableTile(x, y)) return [x, y];
        }
      }
    }
    return [tx0, ty0];
  }

  function nearestReachable(tx0, ty0, reachField) {
    tx0 = fxClamp(tx0, 2, W - 3);
    ty0 = fxClamp(ty0, 2, H - 3);
    if (passGrid[ty0 * W + tx0] && reachField[ty0 * W + tx0] < INF) return [tx0, ty0];
    for (let r = 1; r <= 24; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
          const x = tx0 + dx, y = ty0 + dy;
          if (x < 2 || y < 2 || x >= W - 2 || y >= H - 2) continue;
          const idx = y * W + x;
          if (passGrid[idx] && reachField[idx] < INF) return [x, y];
        }
      }
    }
    return nearestPassable(tx0, ty0);
  }

  function clampPassable(x, y, searchR) {
    const tx0 = fxClamp(x >> FP_SHIFT, 1, W - 2);
    const ty0 = fxClamp(y >> FP_SHIFT, 1, H - 2);
    if (passableTile(tx0, ty0)) {
      return [fxClamp(Math.round(x), FP, (W - 1) * FP), fxClamp(Math.round(y), FP, (H - 1) * FP)];
    }
    const maxR = searchR || 5;
    let bestX = tx0, bestY = ty0, bestD = Infinity;
    for (let r = 1; r <= maxR; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
          const nx = tx0 + dx, ny = ty0 + dy;
          if (!passableTile(nx, ny)) continue;
          const d = dx * dx + dy * dy + (wallAdj[ny * W + nx] >= 2 ? 0.5 : 0);
          if (d < bestD) { bestD = d; bestX = nx; bestY = ny; }
        }
      }
      if (bestD < Infinity) break;
    }
    return [tileCenter(bestX), tileCenter(bestY)];
  }

  function clampOpenPassable(x, y, searchR) {
    const tx0 = fxClamp(x >> FP_SHIFT, 1, W - 2);
    const ty0 = fxClamp(y >> FP_SHIFT, 1, H - 2);
    if (passableTile(tx0, ty0) && terrain[ty0 * W + tx0] !== 1) {
      return [fxClamp(Math.round(x), FP, (W - 1) * FP), fxClamp(Math.round(y), FP, (H - 1) * FP)];
    }
    const maxR = searchR || 6;
    let bestX = -1, bestY = -1, bestD = Infinity;
    for (let r = 1; r <= maxR; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
          const nx = tx0 + dx, ny = ty0 + dy;
          if (!passableTile(nx, ny) || terrain[ny * W + nx] === 1) continue;
          const d = dx * dx + dy * dy + (wallAdj[ny * W + nx] >= 2 ? 0.8 : 0);
          if (d < bestD) { bestD = d; bestX = nx; bestY = ny; }
        }
      }
      if (bestX !== -1) return [tileCenter(bestX), tileCenter(bestY)];
    }
    if (forestDepth) {
      let eX = -1, eY = -1, eSc = Infinity;
      for (let r = 1; r <= maxR + 2; r++) {
        for (let dy = -r; dy <= r; dy++) {
          for (let dx = -r; dx <= r; dx++) {
            if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
            const nx = tx0 + dx, ny = ty0 + dy;
            if (!passableTile(nx, ny)) continue;
            const fd = forestDepth[ny * W + nx];
            if (fd <= 2) {
              const sc = dx * dx + dy * dy + fd * 12;
              if (sc < eSc) { eSc = sc; eX = nx; eY = ny; }
            }
          }
        }
        if (eSc < Infinity) break;
      }
      if (eSc < Infinity) return [tileCenter(eX), tileCenter(eY)];
    }
    return clampPassable(x, y, maxR);
  }

  function clampInsideObj(x, y, ob, maxFrac) {
    const rad = Math.round(ob.radius * (maxFrac ?? 0.78));
    let dx = x - ob.x, dy = y - ob.y;
    const d = Math.hypot(dx, dy);
    if (d > rad && d > 1) {
      dx = Math.round((dx * rad) / d);
      dy = Math.round((dy * rad) / d);
    }
    const cx = ob.x + dx, cy = ob.y + dy;
    const tx = cx >> FP_SHIFT, ty = cy >> FP_SHIFT;
    if (passableTile(tx, ty)) return [cx, cy];
    let bestX = ob.tx, bestY = ob.ty, bestD = Infinity;
    const rMax = Math.max(2, Math.ceil(rad / FP));
    for (let ry = -rMax; ry <= rMax; ry++) {
      for (let rx = -rMax; rx <= rMax; rx++) {
        const nx = ob.tx + rx, ny = ob.ty + ry;
        if (!passableTile(nx, ny)) continue;
        const wx = tileCenter(nx), wy = tileCenter(ny);
        if (dist(wx, wy, ob.x, ob.y) > rad) continue;
        const dd = dist(wx, wy, cx, cy);
        if (dd < bestD) { bestD = dd; bestX = nx; bestY = ny; }
      }
    }
    return [tileCenter(bestX), tileCenter(bestY)];
  }

  // O(N) Dial's bucket-queue 4-connected exact flow field
  function buildFlowFieldFast(seeds, avoidForest) {
    const distArr = new Int32Array(N);
    distArr.fill(INF);
    bucketHead.fill(-1);
    nodeBucket.fill(-1);
    let count = 0;

    function pushBucket(v, b) {
      const ob = nodeBucket[v];
      if (ob !== -1) {
        const p = prevNode[v], nx = nextNode[v];
        if (p !== -1) nextNode[p] = nx;
        else bucketHead[ob] = nx;
        if (nx !== -1) prevNode[nx] = p;
        count--;
      }
      const head = bucketHead[b];
      prevNode[v] = -1;
      nextNode[v] = head;
      if (head !== -1) prevNode[head] = v;
      bucketHead[b] = v;
      nodeBucket[v] = b;
      count++;
    }

    for (let i = 0; i < seeds.length; i++) {
      const s = seeds[i];
      if (s >= 0 && s < N && passGrid[s] && distArr[s] === INF) {
        distArr[s] = 0;
        pushBucket(s, 0);
      }
    }

    let curD = 0;
    const w = W, h = H;
    while (count > 0) {
      let b = curD & B_MASK;
      while (bucketHead[b] === -1) {
        curD++;
        b = curD & B_MASK;
      }
      const u = bucketHead[b];
      const nx = nextNode[u];
      bucketHead[b] = nx;
      if (nx !== -1) prevNode[nx] = -1;
      nodeBucket[u] = -1;
      count--;

      const ux = u % w;
      const uy = (u - ux) / w;
      const uh = ground[u];

      if (ux + 1 < w) {
        const v = u + 1;
        if (passGrid[v]) {
          const dh = uh - ground[v];
          const nd = curD + moveCost[v] + (avoidForest && terrain[v] === 1 ? (forestDepth && forestDepth[v] > 2 ? 32 : 18) : 0) + (dh > 1 ? (dh > 20 ? 12 : (dh >> 1)) : 0);
          if (nd < distArr[v]) { distArr[v] = nd; pushBucket(v, nd & B_MASK); }
        }
      }
      if (ux > 0) {
        const v = u - 1;
        if (passGrid[v]) {
          const dh = uh - ground[v];
          const nd = curD + moveCost[v] + (avoidForest && terrain[v] === 1 ? (forestDepth && forestDepth[v] > 2 ? 32 : 18) : 0) + (dh > 1 ? (dh > 20 ? 12 : (dh >> 1)) : 0);
          if (nd < distArr[v]) { distArr[v] = nd; pushBucket(v, nd & B_MASK); }
        }
      }
      if (uy + 1 < h) {
        const v = u + w;
        if (passGrid[v]) {
          const dh = uh - ground[v];
          const nd = curD + moveCost[v] + (avoidForest && terrain[v] === 1 ? (forestDepth && forestDepth[v] > 2 ? 32 : 18) : 0) + (dh > 1 ? (dh > 20 ? 12 : (dh >> 1)) : 0);
          if (nd < distArr[v]) { distArr[v] = nd; pushBucket(v, nd & B_MASK); }
        }
      }
      if (uy > 0) {
        const v = u - w;
        if (passGrid[v]) {
          const dh = uh - ground[v];
          const nd = curD + moveCost[v] + (avoidForest && terrain[v] === 1 ? (forestDepth && forestDepth[v] > 2 ? 32 : 18) : 0) + (dh > 1 ? (dh > 20 ? 12 : (dh >> 1)) : 0);
          if (nd < distArr[v]) { distArr[v] = nd; pushBucket(v, nd & B_MASK); }
        }
      }
    }
    return distArr;
  }

  // Build coarse 4x4 navigation graph (32x32 = 1024 cells) in <0.5ms in hello()
  function buildCoarseGrid() {
    CW = (W + 3) >> 2;
    CH = (H + 3) >> 2;
    CN = CW * CH;
    cAnchorX = new Int16Array(CN);
    cAnchorY = new Int16Array(CN);
    cPass = new Uint8Array(CN);
    cAdj = new Uint8Array(CN);

    for (let cy = 0; cy < CH; cy++) {
      for (let cx = 0; cx < CW; cx++) {
        const ci = cy * CW + cx;
        let bx = -1, by = -1, bestPen = 999;
        const x0 = cx << 2, y0 = cy << 2;
        const x1 = Math.min(W, x0 + 4), y1 = Math.min(H, y0 + 4);
        for (let y = y0; y < y1; y++) {
          for (let x = x0; x < x1; x++) {
            const idx = y * W + x;
            if (!passGrid[idx]) continue;
            const pen = wallAdj[idx] * 4 + Math.abs(x - (x0 + 1.5)) + Math.abs(y - (y0 + 1.5));
            if (pen < bestPen) { bestPen = pen; bx = x; by = y; }
          }
        }
        if (bx >= 0) {
          cPass[ci] = 1;
          cAnchorX[ci] = bx;
          cAnchorY[ci] = by;
        }
      }
    }

    for (let cy = 0; cy < CH; cy++) {
      for (let cx = 0; cx < CW; cx++) {
        const ci = cy * CW + cx;
        if (!cPass[ci]) continue;
        let mask = 0;
        // +x edge
        if (cx + 1 < CW && cPass[ci + 1]) {
          const ex = ((cx + 1) << 2) - 1;
          const y0 = cy << 2, y1 = Math.min(H, y0 + 4);
          for (let y = y0; y < y1; y++) {
            if (passGrid[y * W + ex] && passGrid[y * W + ex + 1]) { mask |= 1; break; }
          }
        }
        // -x edge
        if (cx > 0 && cPass[ci - 1]) {
          const ex = cx << 2;
          const y0 = cy << 2, y1 = Math.min(H, y0 + 4);
          for (let y = y0; y < y1; y++) {
            if (passGrid[y * W + ex] && passGrid[y * W + ex - 1]) { mask |= 2; break; }
          }
        }
        // +y edge
        if (cy + 1 < CH && cPass[ci + CW]) {
          const ey = ((cy + 1) << 2) - 1;
          const x0 = cx << 2, x1 = Math.min(W, x0 + 4);
          for (let x = x0; x < x1; x++) {
            if (passGrid[ey * W + x] && passGrid[(ey + 1) * W + x]) { mask |= 4; break; }
          }
        }
        // -y edge
        if (cy > 0 && cPass[ci - CW]) {
          const ey = cy << 2;
          const x0 = cx << 2, x1 = Math.min(W, x0 + 4);
          for (let x = x0; x < x1; x++) {
            if (passGrid[ey * W + x] && passGrid[(ey - 1) * W + x]) { mask |= 8; break; }
          }
        }
        cAdj[ci] = mask;
      }
    }

    cG = new Int32Array(CN);
    cPar = new Int32Array(CN);
    cStamp = new Int32Array(CN);
    cCurStamp = 0;
    cHeap = new Int32Array(CN + 16);
    cHeapF = new Int32Array(CN + 16);
  }

  // Instant map-wide coarse 4x4 A* (handles 128-tile city/bridge paths in <0.05ms!)
  function coarseAStarWaypoint(sx, sy, gx, gy) {
    let scx = fxClamp(sx >> 2, 0, CW - 1), scy = fxClamp(sy >> 2, 0, CH - 1);
    let gcx = fxClamp(gx >> 2, 0, CW - 1), gcy = fxClamp(gy >> 2, 0, CH - 1);
    const start = scy * CW + scx;
    const goal = gcy * CW + gcx;
    if (!cPass[start] || !cPass[goal] || start === goal) return null;

    if (++cCurStamp >= 0x3fffffff) { cStamp.fill(0); cCurStamp = 1; }
    const stamp = cCurStamp;
    let hSize = 0;
    cStamp[start] = stamp; cG[start] = 0; cPar[start] = -1;
    cHeap[0] = start;
    cHeapF[0] = Math.abs(scx - gcx) + Math.abs(scy - gcy);
    hSize = 1;

    let bestNode = start, bestH = cHeapF[0], exp = 0;
    while (hSize > 0 && exp < 420) {
      const u = cHeap[0];
      hSize--;
      if (hSize > 0) {
        const ln = cHeap[hSize], lf = cHeapF[hSize];
        let i = 0;
        while (true) {
          let l = (i << 1) + 1;
          if (l >= hSize) break;
          let r = l + 1;
          let c = (r < hSize && cHeapF[r] < cHeapF[l]) ? r : l;
          if (lf <= cHeapF[c]) break;
          cHeap[i] = cHeap[c]; cHeapF[i] = cHeapF[c];
          i = c;
        }
        cHeap[i] = ln; cHeapF[i] = lf;
      }
      exp++;
      if (u === goal) { bestNode = goal; break; }
      const ux = u % CW, uy = (u - ux) / CW;
      const hu = Math.abs(ux - gcx) + Math.abs(uy - gcy);
      if (hu < bestH) { bestH = hu; bestNode = u; }
      const gu = cG[u];
      const adj = cAdj[u];
      for (let k = 0; k < 4; k++) {
        if (!(adj & (1 << k))) continue;
        const v = k === 0 ? u + 1 : k === 1 ? u - 1 : k === 2 ? u + CW : u - CW;
        const ng = gu + 1;
        if (cStamp[v] !== stamp || ng < cG[v]) {
          cStamp[v] = stamp; cG[v] = ng; cPar[v] = u;
          const vx = v % CW, vy = (v - vx) / CW;
          const f = ng + Math.abs(vx - gcx) + Math.abs(vy - gcy);
          let i = hSize++;
          cHeap[i] = v; cHeapF[i] = f;
          while (i > 0) {
            const p = (i - 1) >> 1;
            if (cHeapF[p] <= f) break;
            cHeap[i] = cHeap[p]; cHeapF[i] = cHeapF[p];
            cHeap[p] = v; cHeapF[p] = f;
            i = p;
          }
        }
      }
    }
    if (bestNode === start) return null;
    // Walk back to pick a waypoint 2-3 coarse cells (8-12 tiles) ahead
    let cur = bestNode;
    const chain = [];
    while (cur !== -1 && cur !== start) {
      chain.push(cur);
      cur = cPar[cur];
    }
    if (!chain.length) return null;
    const pickIdx = Math.max(0, chain.length - Math.min(3, chain.length));
    const chosen = chain[pickIdx];
    return [cAnchorX[chosen], cAnchorY[chosen]];
  }

  function isWalkableLine(ax, ay, bx, by, avoidWallHug, maxForest) {
    let ok = true;
    let forestCnt = 0;
    const fLim = maxForest === undefined ? 999 : maxForest;
    let prevX = ax >> FP_SHIFT, prevY = ay >> FP_SHIFT;
    traceSegment(
      W, H, ax, ay, bx, by,
      (cx, cy) => {
        if (!passableTile(cx, cy)) { ok = false; return true; }
        if (cx !== prevX && cy !== prevY) {
          if (!passableTile(cx, prevY) || !passableTile(prevX, cy)) { ok = false; return true; }
        }
        if (avoidWallHug && wallAdj[cy * W + cx] >= 2) { ok = false; return true; }
        if (fLim < 999 && terrain[cy * W + cx] === 1) {
          if (++forestCnt > fLim) { ok = false; return true; }
        }
        prevX = cx; prevY = cy;
        return false;
      },
      (x1, y1, x2, y2) => {
        if (!passableTile(x1, y1) || !passableTile(x2, y2)) { ok = false; return true; }
        return false;
      }
    );
    return ok;
  }

  function flowWaypoint(u, field) {
    const ux = fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const uy = fxClamp(u.y >> FP_SHIFT, 0, H - 1);
    let curX = ux, curY = uy;
    let curD = field[curY * W + curX];
    if (curD >= INF) {
      const np = nearestPassable(ux, uy);
      curX = np[0]; curY = np[1];
      curD = field[curY * W + curX];
      if (curD >= INF) return null;
    }
    let bestX = curX, bestY = curY;
    for (let step = 0; step < 8; step++) {
      let nX = curX, nY = curY, nD = curD;
      if (passableTile(curX + 1, curY) && field[curY * W + curX + 1] < nD) { nD = field[curY * W + curX + 1]; nX = curX + 1; nY = curY; }
      if (passableTile(curX - 1, curY) && field[curY * W + curX - 1] < nD) { nD = field[curY * W + curX - 1]; nX = curX - 1; nY = curY; }
      if (passableTile(curX, curY + 1) && field[(curY + 1) * W + curX] < nD) { nD = field[(curY + 1) * W + curX]; nX = curX; nY = curY + 1; }
      if (passableTile(curX, curY - 1) && field[(curY - 1) * W + curX] < nD) { nD = field[(curY - 1) * W + curX]; nX = curX; nY = curY - 1; }
      if (nX === curX && nY === curY) break;
      const wx = tileCenter(nX), wy = tileCenter(nY);
      if (step === 0 || isWalkableLine(u.x, u.y, wx, wy, false)) {
        bestX = nX; bestY = nY;
        curX = nX; curY = nY; curD = nD;
      } else {
        break;
      }
    }
    return [tileCenter(bestX), tileCenter(bestY)];
  }

  function localAStar(sx, sy, gx, gy, maxExp) {
    sx = fxClamp(sx, 0, W - 1); sy = fxClamp(sy, 0, H - 1);
    gx = fxClamp(gx, 0, W - 1); gy = fxClamp(gy, 0, H - 1);
    if (!passableTile(gx, gy)) {
      const np = nearestPassable(gx, gy);
      gx = np[0]; gy = np[1];
    }
    const start = sy * W + sx;
    const goal = gy * W + gx;
    if (start === goal) return [goal];
    if (++aCurStamp >= 0x3fffffff) { aStamp.fill(0); aCurStamp = 1; }
    const stamp = aCurStamp;
    let hSize = 0;
    const hPush = (node, f) => {
      if (hSize >= aHeap.length) return;
      let i = hSize++;
      aHeap[i] = node; aHeapF[i] = f;
      while (i > 0) {
        const p = (i - 1) >> 1;
        if (aHeapF[p] <= f) break;
        aHeap[i] = aHeap[p]; aHeapF[i] = aHeapF[p];
        aHeap[p] = node; aHeapF[p] = f;
        i = p;
      }
    };
    const heur = (x, y) => (Math.abs(x - gx) + Math.abs(y - gy)) * 12;
    aStamp[start] = stamp; aG[start] = 0; aPar[start] = -1;
    hPush(start, heur(sx, sy));
    let exp = 0, bestNode = start, bestH = heur(sx, sy);
    const limit = maxExp || 180;
    const dx4 = [1, -1, 0, 0], dy4 = [0, 0, 1, -1];
    while (hSize > 0 && exp < limit) {
      const u = aHeap[0];
      hSize--;
      if (hSize > 0) {
        const ln = aHeap[hSize], lf = aHeapF[hSize];
        let i = 0;
        while (true) {
          let l = (i << 1) + 1;
          if (l >= hSize) break;
          let r = l + 1;
          let c = (r < hSize && aHeapF[r] < aHeapF[l]) ? r : l;
          if (lf <= aHeapF[c]) break;
          aHeap[i] = aHeap[c]; aHeapF[i] = aHeapF[c];
          i = c;
        }
        aHeap[i] = ln; aHeapF[i] = lf;
      }
      exp++;
      if (u === goal) { bestNode = goal; break; }
      const ux = u % W, uy = (u - ux) / W;
      const hu = heur(ux, uy);
      if (hu < bestH) { bestH = hu; bestNode = u; }
      const gu = aG[u];
      for (let k = 0; k < 4; k++) {
        const nx = ux + dx4[k], ny = uy + dy4[k];
        if (!passableTile(nx, ny)) continue;
        const v = ny * W + nx;
        const ng = gu + moveCost[v] + ((enemyHasAir || inferredEnemyMissile) && terrain[v] === 1 ? (forestDepth && forestDepth[v] > 2 ? 52 : 26) : 0);
        if (aStamp[v] !== stamp || ng < aG[v]) {
          aStamp[v] = stamp; aG[v] = ng; aPar[v] = u;
          hPush(v, ng + heur(nx, ny));
        }
      }
    }
    if (bestNode === start) return null;
    const path = [];
    let cur = bestNode;
    while (cur !== -1 && cur !== start) {
      path.push(cur);
      cur = aPar[cur];
    }
    path.reverse();
    return path;
  }

  function hasLOS(ox, oy, oh, tx, ty, th, maxRange, smokes, isAir) {
    const d = dist(ox, oy, tx, ty);
    if (d > maxRange) return false;
    if (smokes && smokes.length > 0 && (!isAir || rules.smokeBlocksAir)) {
      for (let i = 0; i < smokes.length; i++) {
        const sm = smokes[i];
        if (segmentHitT(ox, oy, tx, ty, sm.x, sm.y, sm.radius) !== null) return false;
      }
    }
    const h0 = groundAt(ox, oy) + oh;
    const h1 = groundAt(tx, ty) + th;
    let blocked = false, forestCount = 0, touchedFog = false;
    const otx = ox >> FP_SHIFT, oty = oy >> FP_SHIFT;
    const ttx = tx >> FP_SHIFT, tty = ty >> FP_SHIFT;
    traceSegment(
      W, H, ox, oy, tx, ty,
      (cx, cy, t0, t1) => {
        const idx = cy * W + cx;
        const ter = terrain[idx];
        if (ter === 6) { blocked = true; return true; }
        if (ter === 1) forestCount++;
        if (fog && fog[idx]) touchedFog = true;
        if ((cx !== otx || cy !== oty) && (cx !== ttx || cy !== tty)) {
          const lineH = h0 + (h1 - h0) * (t0 < t1 ? t0 : t1);
          if (heights[idx] > lineH) { blocked = true; return true; }
        }
        return false;
      },
      (x1, y1, x2, y2, tc) => {
        const lineH = h0 + (h1 - h0) * tc;
        const b1 = x1 >= 0 && y1 >= 0 && x1 < W && y1 < H && (terrain[y1 * W + x1] === 6 || heights[y1 * W + x1] > lineH);
        const b2 = x2 >= 0 && y2 >= 0 && x2 < W && y2 < H && (terrain[y2 * W + x2] === 6 || heights[y2 * W + x2] > lineH);
        if (b1 && b2) { blocked = true; return true; }
        return false;
      }
    );
    if (blocked) return false;
    let effRange = maxRange;
    if (touchedFog) effRange *= (rules.fogSensorFactor ?? 32768) / FP;
    const fFactor = (rules.forestSensorFactor ?? 55706) / FP;
    const tgtInForest = terrain[tty * W + ttx] === 1;
    const fPow = forestCount + (tgtInForest ? 1 : 0);
    if (fPow > 0) effRange *= Math.pow(fFactor, fPow);
    return d <= effRange;
  }

  function isSmokeBlockedOnly(ox, oy, oh, tx, ty, th, maxRange, smokes) {
    if (!smokes || smokes.length === 0) return false;
    if (dist(ox, oy, tx, ty) > maxRange) return false;
    let hitsSmoke = false;
    for (let i = 0; i < smokes.length; i++) {
      const sm = smokes[i];
      if (segmentHitT(ox, oy, tx, ty, sm.x, sm.y, sm.radius + 0.5 * FP) !== null) {
        hitsSmoke = true;
        break;
      }
    }
    if (!hitsSmoke) return false;
    return hasLOS(ox, oy, oh, tx, ty, th, maxRange, null, false);
  }

  function checkDirectBallisticsFrom(ux, uy, uId, spec, gun, aimX, aimY, tgt, ownUnits, extraFFPad) {
    const tgtSpec = tgt ? rules.units[tgt.kind] : null;
    const tgtR = tgtSpec ? tgtSpec.radius : 32768;
    const distAim = dist(ux, uy, aimX, aimY);
    if (distAim < (gun.minRange || 0)) return { ok: false, reason: "range" };
    const ang = angleTo(ux, uy, aimX, aimY);
    const ha = rules.heightAdvantage;
    const myG = groundAt(ux, uy);
    let maxR = gun.maxRange;
    let hasHA = false;
    if (ha) {
      const endX = fxClamp(ux + fxMul(gun.maxRange, fxCos(ang)), 0, (W << FP_SHIFT) - 1);
      const endY = fxClamp(uy + fxMul(gun.maxRange, fxSin(ang)), 0, (H << FP_SHIFT) - 1);
      if (myG - groundAt(endX, endY) >= ha.minDelta) {
        maxR = fxMul(gun.maxRange, ha.rangeBonus);
        hasHA = true;
      }
    }
    if (distAim > maxR + tgtR - 0.12 * FP) return { ok: false, reason: "range", maxCenterR: maxR + tgtR, hasHA };

    if (rules.friendlyFire && ownUnits) {
      const ffPad = (extraFFPad || 0) + 0.24 * FP;
      for (let i = 0; i < ownUnits.length; i++) {
        const f = ownUnits[i];
        if (!f.alive || f.id === uId) continue;
        const fs = rules.units[f.kind];
        if (fs.air) continue;
        const tHit = segmentHitT(ux, uy, aimX, aimY, f.x, f.y, fs.radius + ffPad);
        if (tHit !== null && tHit < 0.99) {
          return { ok: false, reason: "ff", blocker: f, maxCenterR: maxR + tgtR, hasHA };
        }
      }
    }

    const h0 = myG + spec.eyeHeight;
    const h1 = groundAt(aimX, aimY) + (isUrban ? 3 : 0);
    const forestStop = rules.forestStopsShellsAfter ?? 4;
    let forestHits = 0, blocked = false;
    const otx = ux >> FP_SHIFT, oty = uy >> FP_SHIFT;
    const ttx = aimX >> FP_SHIFT, tty = aimY >> FP_SHIFT;
    traceSegment(
      W, H, ux, uy, aimX, aimY,
      (cx, cy, t0, t1) => {
        if (cx === otx && cy === oty) return false;
        const idx = cy * W + cx;
        const ter = terrain[idx];
        if (ter === 6 || ter === 8) {
          if (cx === ttx && cy === tty) return false;
          blocked = true; return true;
        }
        if (ter === 1) {
          forestHits++;
          if (forestHits >= forestStop) { blocked = true; return true; }
        }
        if (cx !== ttx || cy !== tty) {
          const zMin = h0 + (h1 - h0) * (h1 < h0 ? t1 : t0);
          if (heights[idx] > zMin + 0.5) { blocked = true; return true; }
        }
        return false;
      },
      (x1, y1, x2, y2, tc) => {
        const z = h0 + (h1 - h0) * tc;
        const b1 = x1 >= 0 && y1 >= 0 && x1 < W && y1 < H && (terrain[y1 * W + x1] === 6 || terrain[y1 * W + x1] === 8 || heights[y1 * W + x1] > z + 0.5);
        const b2 = x2 >= 0 && y2 >= 0 && x2 < W && y2 < H && (terrain[y2 * W + x2] === 6 || terrain[y2 * W + x2] === 8 || heights[y2 * W + x2] > z + 0.5);
        if (b1 && b2) { blocked = true; return true; }
        return false;
      }
    );
    if (blocked) return { ok: false, reason: "terrain", maxCenterR: maxR + tgtR, hasHA, forestHits };
    return { ok: true, maxCenterR: maxR + tgtR, hasHA, forestHits };
  }

  function checkDirectBallistics(u, spec, gun, aimX, aimY, tgt, ownUnits, extraFFPad) {
    return checkDirectBallisticsFrom(u.x, u.y, u.id, spec, gun, aimX, aimY, tgt, ownUnits, extraFFPad);
  }

  function predictTarget(u, shellSpeed, c, memEntry) {
    if (!shellSpeed || Math.abs(c.speed) < 300) return [c.x, c.y];
    const d0 = dist(u.x, u.y, c.x, c.y);
    const t = Math.min(18, d0 / shellSpeed);
    const omega = memEntry ? fxClamp(angDiff(memEntry.prevHeading, c.heading), -90, 90) : 0;
    let px = c.x, py = c.y, hd = c.heading;
    const steps = Math.max(1, Math.min(14, Math.round(t)));
    for (let s = 0; s < steps; s++) {
      hd = angNorm(hd + omega);
      const nx = px + fxMul(c.speed, fxCos(hd));
      const ny = py + fxMul(c.speed, fxSin(hd));
      if (!rules.units[c.kind].air && !passableTile(nx >> FP_SHIFT, ny >> FP_SHIFT)) break;
      px = nx; py = ny;
    }
    return [fxClamp(Math.round(px), FP, (W - 1) * FP), fxClamp(Math.round(py), FP, (H - 1) * FP)];
  }

  // Extrapolate where an escaped missile/kite unit ran after ducking out of sight
  function extrapolateKitePos(m, tick) {
    if (m.live) return [m.x, m.y];
    const age = tick - m.lastSeen;
    if (age <= 2) return [m.x, m.y];
    const sp = Math.max(Math.abs(m.speed || 0), Math.round((rules.units[m.kind]?.maxSpeed || 9000) * 0.65));
    const steps = Math.min(age, 55);
    const stepDist = Math.min(14 * FP, Math.round(sp * steps * 0.65));
    // Blend last heading with retreat toward enemySpawn (especially if wounded!)
    const toSpawn = angleTo(m.x, m.y, enemySpawn[0], enemySpawn[1]);
    const hDiff = angDiff(m.heading, toSpawn);
    const blendAng = m.hpEst <= 50 ? angNorm(m.heading + Math.round(hDiff * 0.35)) : m.heading;
    let ex = m.x + fxMul(stepDist, fxCos(blendAng));
    let ey = m.y + fxMul(stepDist, fxSin(blendAng));
    ex = fxClamp(ex, 3 * FP, (W - 3) * FP);
    ey = fxClamp(ey, 3 * FP, (H - 3) * FP);
    return clampPassable(ex, ey, 6);
  }

  function expectedFacing(target, fromX, fromY) {
    const inc = angleTo(target.x, target.y, fromX, fromY);
    const diff = Math.abs(angDiff(target.heading, inc));
    if (diff <= 683) return 0;
    if (diff <= 1365) return 1;
    return 2;
  }

  function expectedDamage(gunDamage, target, fromX, fromY) {
    const ts = rules.units[target.kind];
    let dmg = gunDamage;
    if (ts.damageTaken) dmg = Math.round((dmg * ts.damageTaken) / FP);
    const f = expectedFacing(target, fromX, fromY);
    const arm = ts.armor ? ts.armor[f] : 0;
    return Math.max(1, dmg - arm);
  }

  function wouldBlockAt(u, spec, nx, ny, ownUnits, contacts, plannedPos, padExtra) {
    const ntx = nx >> FP_SHIFT, nty = ny >> FP_SHIFT;
    if (!passableTile(ntx, nty)) return "terrain";
    const otx = u.x >> FP_SHIFT, oty = u.y >> FP_SHIFT;
    if (otx !== ntx && oty !== nty && !passableTile(ntx, oty) && !passableTile(otx, nty)) return "corner";
    const pad = padExtra || 3000;
    const movedSq = (nx - u.x) * (nx - u.x) + (ny - u.y) * (ny - u.y);
    if (ownUnits && movedSq > 2500) {
      for (let i = 0; i < ownUnits.length; i++) {
        const f = ownUnits[i];
        if (!f.alive || f.id === u.id) continue;
        const fs = rules.units[f.kind];
        if (!!fs.air !== !!spec.air) continue;
        const pl = plannedPos && plannedPos.get(f.id);
        const fx = pl ? pl.x1 : f.x;
        const fy = pl ? pl.y1 : f.y;
        const minPhys = spec.radius + fs.radius;
        const newD = dist(nx, ny, fx, fy);
        if (newD < minPhys + pad) {
          const curD = dist(u.x, u.y, fx, fy);
          if (newD <= curD + 15) return "unit";
        }
      }
    }
    if (contacts && !spec.air) {
      for (let i = 0; i < contacts.length; i++) {
        const c = contacts[i];
        const cs = rules.units[c.kind];
        if (cs.air) continue;
        if (dist(nx, ny, c.x, c.y) < spec.radius + cs.radius + 2000) return "unit";
      }
    }
    return null;
  }

  function simulateStep(u, spec, throttle, steer) {
    const nh = angNorm(u.heading + Math.trunc(fxMul(fxClamp(steer, -FP, FP), spec.turnRate * FP) / FP));
    const revFrac = rules.reverseSpeedFrac ?? (FP >> 1);
    const tx = fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const ty = fxClamp(u.y >> FP_SHIFT, 0, H - 1);
    const tSpd = rules.terrainSpeed[terrain[ty * W + tx]] ?? FP;
    const maxF = fxMul(spec.maxSpeed, tSpd);
    const maxR = fxMul(maxF, revFrac);
    const desired = throttle >= 0 ? fxMul(maxF, throttle) : fxMul(maxR, throttle);
    let ns = u.speed;
    if (desired > ns) ns = Math.min(desired, ns + spec.accel);
    else if (desired < ns) ns = Math.max(desired, ns - spec.accel * 2);
    const nx = u.x + fxMul(ns, fxCos(nh));
    const ny = u.y + fxMul(ns, fxSin(nh));
    return { nx, ny, nh, ns };
  }

  function computeDrive(u, spec, wpX, wpY, ownUnits, contacts, slow, reverseMode, faceAngle, plannedPos, unitWing, antiDeadlock, armorLock) {
    if (!spec.air && faceAngle !== undefined) {
      const toWp = angleTo(u.x, u.y, wpX, wpY);
      const backAng = angNorm(faceAngle + HALF);
      const dToBack = Math.abs(angDiff(toWp, backAng));
      const dWp = dist(u.x, u.y, wpX, wpY);
      if ((reverseMode && dToBack < 980) || (armorLock && dWp <= 6.5 * FP && dToBack < 820)) {
        const wantHead = angNorm(toWp + HALF);
        const dFace = angDiff(wantHead, faceAngle);
        const clampedHead = angNorm(wantHead + fxClamp(dFace, -380, 380));
        const d = angDiff(u.heading, clampedHead);
        const steer = fxClamp(Math.round((d / Math.max(1, spec.turnRate)) * FP), -FP, FP);
        const throttle = Math.abs(d) > 650 ? 0 : -FP;
        const s1 = simulateStep(u, spec, throttle, steer);
        if (!wouldBlockAt(u, spec, s1.nx, s1.ny, ownUnits, contacts, plannedPos, 4000)) {
          return { steer, throttle };
        }
        const df = angDiff(u.heading, faceAngle);
        return { steer: fxClamp(Math.round((df / Math.max(1, spec.turnRate)) * FP), -FP, FP), throttle: 0 };
      }
    }

    let want = angleTo(u.x, u.y, wpX, wpY);
    const hereTile = fxClamp(u.y >> FP_SHIFT, 0, H - 1) * W + fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const onNarrow = !spec.air && (terrain[hereTile] === 7 || wallAdj[hereTile] >= 2);
    let yieldStop = false, yieldSlow = false;

    let repX = 0, repY = 0;
    const myWing = (unitWing !== undefined && unitWing !== 0) ? unitWing : ((u.id & 1) ? 1 : -1);
    for (let i = 0; i < ownUnits.length; i++) {
      const f = ownUnits[i];
      if (!f.alive || f.id === u.id) continue;
      const fs = rules.units[f.kind];
      if (spec.air !== !!fs.air) continue;
      const pl = plannedPos && plannedPos.get(f.id);
      const fxP = pl ? pl.x1 : f.x;
      const fyP = pl ? pl.y1 : f.y;
      const dx = u.x - fxP, dy = u.y - fyP;
      const d = Math.hypot(dx, dy);
      const minPhys = spec.radius + fs.radius;
      const sep = minPhys + (onNarrow ? 1.15 : 2.85) * FP;
      if (d > 1 && d < sep) {
        const w = (sep - d) / sep;
        const toF = angleTo(u.x, u.y, fxP, fyP);
        const relAng = Math.abs(angDiff(want, toF));
        const ahead = relAng < 520;
        const veryAhead = relAng < 280;
        if (veryAhead && d < minPhys + (onNarrow ? 0.45 : 0.65) * FP) {
          const dMe = dist(u.x, u.y, wpX, wpY);
          const dAl = dist(fxP, fyP, wpX, wpY);
          const allyHasPrio = (dAl < dMe - 4000) || (Math.abs(dAl - dMe) <= 4000 && f.id < u.id);
          if (allyHasPrio) {
            if (d < minPhys + (onNarrow ? 0.16 : 0.30) * FP) yieldStop = true;
            else yieldSlow = true;
          }
        }
        const pushStr = onNarrow ? 0.55 : 1.50;
        repX += (dx / d) * w * pushStr;
        repY += (dy / d) * w * pushStr;
        if (ahead) {
          repX += (-dy / d) * w * (onNarrow ? 0.80 : 1.55) * myWing;
          repY += (dx / d) * w * (onNarrow ? 0.80 : 1.55) * myWing;
        }
      }
    }
    if (repX !== 0 || repY !== 0) {
      if (antiDeadlock) {
        const repLen = Math.hypot(repX, repY);
        if (repLen > 0.88) { repX = (repX / repLen) * 0.88; repY = (repY / repLen) * 0.88; }
      }
      const gx = fxCos(want) / FP + repX;
      const gy = fxSin(want) / FP + repY;
      want = Math.round((Math.atan2(gy, gx) / TWO_PI) * FULL) & MASK;
    }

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
        const offs = [200, -200, 400, -400, 650, -650, 950, -950, 1280, -1280];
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
      : ad > 460 ? Math.round(0.30 * FP)
      : ad > 220 ? Math.round(0.72 * FP)
      : ((slow || yieldSlow) ? Math.round(0.45 * FP) : FP);

    if (!spec.air) {
      const safeStep = (ct, cs) => {
        const s1 = simulateStep(u, spec, ct, cs);
        if (wouldBlockAt(u, spec, s1.nx, s1.ny, ownUnits, contacts, plannedPos, 2800)) return false;
        if (Math.abs(s1.ns) > 3500) {
          const nx2 = s1.nx + fxMul(s1.ns, fxCos(s1.nh));
          const ny2 = s1.ny + fxMul(s1.ns, fxSin(s1.nh));
          if (wouldBlockAt(u, spec, nx2, ny2, ownUnits, contacts, plannedPos, 1500) === "unit") return false;
        }
        return true;
      };
      if (!safeStep(throttle, steer)) {
        const prefTurn = myWing > 0 ? FP : -FP;
        const turnDir = steer !== 0 ? (steer > 0 ? FP : -FP) : prefTurn;
        const candidates = antiDeadlock
          ? [
              [Math.round(0.48 * FP), turnDir],
              [Math.round(0.48 * FP), -turnDir],
              [0, turnDir],
              [0, -turnDir],
              [-Math.round(0.40 * FP), -turnDir],
              [0, 0]
            ]
          : [
              [Math.round(0.45 * FP), turnDir],
              [0, turnDir],
              [Math.round(0.45 * FP), -turnDir],
              [0, -turnDir],
              [-Math.round(0.40 * FP), -turnDir],
              [0, 0]
            ];
        let found = false;
        for (let i = 0; i < candidates.length; i++) {
          if (safeStep(candidates[i][0], candidates[i][1])) {
            throttle = candidates[i][0];
            steer = candidates[i][1];
            found = true;
            break;
          }
        }
        if (!found) {
          for (let i = 0; i < candidates.length; i++) {
            const s1 = simulateStep(u, spec, candidates[i][0], candidates[i][1]);
            if (!wouldBlockAt(u, spec, s1.nx, s1.ny, ownUnits, contacts, plannedPos, 1000)) {
              throttle = candidates[i][0];
              steer = candidates[i][1];
              found = true;
              break;
            }
          }
        }
        if (!found) {
          throttle = 0;
          steer = turnDir;
        }
      }
    }

    return { steer, throttle };
  }

  function pickDraft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const legal = (arr) => {
      if (!Array.isArray(arr) || arr.length < d.min || arr.length > d.max) return false;
      let cost = 0, armed = 0;
      const counts = {};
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
    const fam = h.map?.family || "nature";
    const objs = h.objectives || [];
    let centreW = 0, flankW = 0;
    for (let i = 0; i < objs.length; i++) {
      if (objs[i].weight >= 3) centreW = Math.max(centreW, objs[i].weight);
      else flankW += objs[i].weight;
    }
    // Policy (c) verified by 2400-game full matrix (15 drafts x 4 opps x 20 ranked seeds x 2 sides):
    // Always 3xMBT wins EV (70.0%), META (75.1%), TOT (77.5%), v3 slice (64.9% EV), and local-test (80-0-0, 447/143 dmg).
    const candidates = [
      ["mbt", "mbt", "mbt"],
      ["mbt", "mbt", "scout", "scout"],
      ["mbt", "mbt", "scout", "drone"]
    ];
    for (const c of candidates) if (legal(c)) return c;
    return undefined;
  }

  // Unified global + local navigation: NEVER stalls at >36 tiles!
  function getNavWaypoint(u, gx, gy, preferredField, tick, allowAStar) {
    const st = unitMem.get(u.id);
    gx = fxClamp(Math.round(gx), Math.round(1.5 * FP), (W << FP_SHIFT) - Math.round(1.5 * FP));
    gy = fxClamp(Math.round(gy), Math.round(1.5 * FP), (H << FP_SHIFT) - Math.round(1.5 * FP));

    const d = dist(u.x, u.y, gx, gy);
    if (d < 1.2 * FP) return [gx, gy];

    const utx = fxClamp(u.x >> FP_SHIFT, 0, W - 1);
    const uty = fxClamp(u.y >> FP_SHIFT, 0, H - 1);
    const startWall = wallAdj[uty * W + utx] >= 2;

    if (d < 24 * FP) {
      const avoidHug = !isUrban && d > 5 * FP && !startWall;
      const inForestNow = terrain[uty * W + utx] === 1;
      // Only strictly route around forest when enemy has drones/missiles (against 3xMBT mirrors, preserve wide 3-lane concave!)
      const maxF = (enemyHasAir || inferredEnemyMissile) ? (inForestNow ? 3 : 0) : 999;
      if (isWalkableLine(u.x, u.y, gx, gy, avoidHug, maxF)) return [gx, gy];
    }

    if (preferredField) {
      const wp = flowWaypoint(u, preferredField);
      if (wp) return wp;
    }

    // Check precomputed exact fields for close matches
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
    if (dist(gx, gy, enemySpawn[0], enemySpawn[1]) <= 8 * FP) {
      const wp = flowWaypoint(u, enemySpawnField);
      if (wp) return wp;
    }
    if (enemyLeftField && dist(gx, gy, enemyLeftPt[0], enemyLeftPt[1]) <= 8 * FP) {
      const wp = flowWaypoint(u, enemyLeftField);
      if (wp) return wp;
    }
    if (enemyRightField && dist(gx, gy, enemyRightPt[0], enemyRightPt[1]) <= 8 * FP) {
      const wp = flowWaypoint(u, enemyRightField);
      if (wp) return wp;
    }

    let gtx = fxClamp(gx >> FP_SHIFT, 0, W - 1);
    let gty = fxClamp(gy >> FP_SHIFT, 0, H - 1);

    // Reuse cached fine path
    if (st && st.path && st.path.length > 0 && st.pathGoal) {
      const gMoved = Math.abs(st.pathGoal[0] - gtx) + Math.abs(st.pathGoal[1] - gty);
      if (gMoved <= 4 && tick - st.pathTick < 26) {
        while (st.path.length > 0) {
          const p0 = st.path[0];
          const px = p0 % W, py = (p0 - px) / W;
          if (Math.abs(px - utx) <= 1 && Math.abs(py - uty) <= 1 && st.path.length > 1) st.path.shift();
          else break;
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

    // For long-range kite-hunt targets (>26t and far from any objective), use instant 4x4 Coarse Global A*!
    let nearAnyObj = false;
    for (let i = 0; i < objMeta.length; i++) {
      if (dist(gx, gy, objMeta[i].x, objMeta[i].y) <= objMeta[i].radius + 10 * FP) { nearAnyObj = true; break; }
    }
    let localGoalX = gtx, localGoalY = gty;
    if (d > 26 * FP && !nearAnyObj) {
      const cwp = coarseAStarWaypoint(utx, uty, gtx, gty);
      if (cwp) {
        const cwx = tileCenter(cwp[0]), cwy = tileCenter(cwp[1]);
        if (isWalkableLine(u.x, u.y, cwx, cwy, false)) return [cwx, cwy];
        localGoalX = cwp[0];
        localGoalY = cwp[1];
      }
    }

    if (allowAStar && aStarCallsThisTick < 1 && (!st || !st.pathFailTick || tick - st.pathFailTick > 10)) {
      aStarCallsThisTick++;
      const path = localAStar(utx, uty, localGoalX, localGoalY, 120);
      if (path && path.length > 0 && st) {
        st.path = path; st.pathGoal = [gtx, gty]; st.pathTick = tick; st.pathFailTick = 0;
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

    // Fallback to nearest precomputed flow field (now includes enemy left/right corners!)
    let bestField = null, bestLd = Infinity;
    for (let i = 0; i < objMeta.length; i++) {
      const ld = dist(gx, gy, objMeta[i].x, objMeta[i].y);
      if (ld < bestLd) { bestLd = ld; bestField = objMeta[i].field; }
    }
    if (dist(gx, gy, enemySpawn[0], enemySpawn[1]) < bestLd) {
      bestLd = dist(gx, gy, enemySpawn[0], enemySpawn[1]);
      bestField = enemySpawnField;
    }
    if (enemyLeftField && dist(gx, gy, enemyLeftPt[0], enemyLeftPt[1]) < bestLd) {
      bestLd = dist(gx, gy, enemyLeftPt[0], enemyLeftPt[1]);
      bestField = enemyLeftField;
    }
    if (enemyRightField && dist(gx, gy, enemyRightPt[0], enemyRightPt[1]) < bestLd) {
      bestLd = dist(gx, gy, enemyRightPt[0], enemyRightPt[1]);
      bestField = enemyRightField;
    }
    if (dist(gx, gy, mySpawn[0], mySpawn[1]) < bestLd) bestField = mySpawnField;
    if (bestField) {
      const wp = flowWaypoint(u, bestField);
      if (wp) return wp;
    }
    return [gx, gy];
  }

  function findTacticalFireSpot(u, spec, tgt, ownUnits, wing, insideObj, strictArmorCone) {
    if (spotSearchCallsThisTick >= 1) return null;
    spotSearchCallsThisTick++;

    const haDelta = rules.heightAdvantage?.minDelta ?? 20;
    const tgtG = groundAt(tgt.x, tgt.y);
    const toT = angleTo(u.x, u.y, tgt.x, tgt.y);
    let bestPt = null, bestSc = -1e9;

    if (insideObj) {
      const rad = insideObj.radius * 0.78;
      for (let k = 0; k < 8; k++) {
        const a = (k * 512) & MASK;
        const cx = Math.round(insideObj.x + fxMul(rad, fxCos(a)));
        const cy = Math.round(insideObj.y + fxMul(rad, fxSin(a)));
        const tx = cx >> FP_SHIFT, ty = cy >> FP_SHIFT;
        if (!passableTile(tx, ty)) continue;
        const chk = checkDirectBallisticsFrom(cx, cy, u.id, spec, spec.gun, tgt.x, tgt.y, tgt, ownUnits, 0);
        if (!chk.ok) continue;
        const ti = ty * W + tx;
        let sc = 80 - (dist(u.x, u.y, cx, cy) / FP) * 2.5 + (ground[ti] - tgtG) * 0.6;
        if (forestEdge[ti] === 2) sc += 28;
        else if (terrain[ti] === 1) sc += 14;
        if (sc > bestSc) { bestSc = sc; bestPt = [cx, cy]; }
      }
      return bestPt;
    }

    const cands = strictArmorCone
      ? [
          [toT + 420 * wing, 5.0],
          [toT + 560 * wing, 6.0],
          [toT + 260 * wing, 5.5],
          [toT - 420 * wing, 5.0],
          [toT, 5.0]
        ]
      : [
          [toT + 920 * wing, 5.5],
          [toT + 680 * wing, 6.5],
          [toT + 420 * wing, 6.5],
          [toT + 1200 * wing, 5.0],
          [toT - 680 * wing, 5.5],
          [toT, 5.5]
        ];
    for (let i = 0; i < cands.length; i++) {
      const a = angNorm(cands[i][0]);
      const r = Math.round(cands[i][1] * FP);
      const cx = fxClamp(u.x + fxMul(r, fxCos(a)), 2 * FP, (W - 2) * FP);
      const cy = fxClamp(u.y + fxMul(r, fxSin(a)), 2 * FP, (H - 2) * FP);
      const tx = cx >> FP_SHIFT, ty = cy >> FP_SHIFT;
      if (!passableTile(tx, ty)) continue;
      if (wallAdj[ty * W + tx] >= 2 && !isUrban) continue;
      let tooCloseAlly = false;
      for (let fi = 0; fi < ownUnits.length; fi++) {
        const f = ownUnits[fi];
        if (!f.alive || f.id === u.id || rules.units[f.kind].air) continue;
        if (dist(cx, cy, f.x, f.y) < 4.0 * FP) { tooCloseAlly = true; break; }
      }
      if (tooCloseAlly) continue;
      const chk = checkDirectBallisticsFrom(cx, cy, u.id, spec, spec.gun, tgt.x, tgt.y, tgt, ownUnits, 0);
      if (!chk.ok) continue;

      const ti = ty * W + tx;
      const dh = ground[ti] - tgtG;
      const dMove = dist(u.x, u.y, cx, cy) / FP;
      const dTgt = dist(cx, cy, tgt.x, tgt.y) / FP;
      let sc = 70 - dMove * 1.8 - Math.abs(dTgt - 17) * 0.9;
      if (dh >= haDelta) sc += 34;
      else sc += fxClamp(dh, -15, 18) * 0.7;
      if (enemyHasAir || inferredEnemyMissile) {
        if (terrain[ti] === 1) {
          const fd = forestDepth ? forestDepth[ti] : (forestEdge[ti] === 2 ? 1 : 3);
          sc -= (fd > 2 ? 120 : fd === 2 ? 52 : 22);
        }
      } else {
        if (forestEdge[ti] === 2) sc += 28;
        else if (terrain[ti] === 1) sc -= 18;
      }
      if (tgt.heading !== undefined) {
        const facing = expectedFacing(tgt, cx, cy);
        if (facing === 1) sc += 24;
        else if (facing === 2) sc += 34;
      }
      if (sc > bestSc) { bestSc = sc; bestPt = [cx, cy]; }
    }
    return bestPt;
  }

  function refineTacticalSlot(rawX, rawY, lookX, lookY, searchRad, ownUnits, excludeId) {
    const bx = fxClamp(rawX >> FP_SHIFT, 2, W - 3);
    const by = fxClamp(rawY >> FP_SHIFT, 2, H - 3);
    const lookG = groundAt(lookX, lookY);
    const mbtSpec = rules.units.mbt;
    const fakeTgt = { kind: "mbt", x: lookX, y: lookY };
    const avoidFor = enemyHasAir || inferredEnemyMissile;
    const rawTi = by * W + bx;
    const inForestRaw = avoidFor && terrain[rawTi] === 1;
    const r = inForestRaw ? Math.max(searchRad || 3, 5) : (searchRad || 3);
    const step = r >= 3 ? 2 : 1;
    const cands = [];
    for (let dy = -r; dy <= r; dy += step) {
      for (let dx = -r; dx <= r; dx += step) {
        const nx = bx + dx, ny = by + dy;
        if (nx < 2 || ny < 2 || nx >= W - 2 || ny >= H - 2) continue;
        const ti = ny * W + nx;
        if (!passGrid[ti] || brokenTiles.has(ti)) continue;
        if (wallAdj[ti] >= 2 && !isUrban) continue;
        const wx = tileCenter(nx), wy = tileCenter(ny);
        let allyPen = 0;
        if (ownUnits) {
          for (let i = 0; i < ownUnits.length; i++) {
            const f = ownUnits[i];
            if (!f.alive || f.id === excludeId || rules.units[f.kind].air) continue;
            const df = dist(wx, wy, f.x, f.y) / FP;
            if (df < 4.2) allyPen += (4.2 - df) * 20;
          }
        }
        let sc = (ground[ti] - lookG) * 0.55 - Math.hypot(dx, dy) * 2.0 - allyPen;
        if (avoidFor) {
          if (terrain[ti] === 1) {
            const fd = forestDepth ? forestDepth[ti] : (forestEdge[ti] === 2 ? 1 : 3);
            sc -= (fd > 2 ? 140 : fd === 2 ? 60 : 24);
          }
        } else {
          if (forestEdge[ti] === 2) sc += 28;
          else if (terrain[ti] === 1) sc -= 18;
        }
        cands.push({ nx, ny, wx, wy, sc });
      }
    }
    if (!cands.length) return [tileCenter(bx), tileCenter(by)];
    cands.sort((a, b) => b.sc - a.sc);
    const lim = Math.min(5, cands.length);
    let bestX = cands[0].nx, bestY = cands[0].ny, bestSc = -1e9;
    for (let i = 0; i < lim; i++) {
      const c = cands[i];
      let losBonus = 0;
      if (dist(c.wx, c.wy, lookX, lookY) <= mbtSpec.gun.maxRange) {
        const chk = checkDirectBallisticsFrom(c.wx, c.wy, excludeId, mbtSpec, mbtSpec.gun, lookX, lookY, fakeTgt, null, 0);
        losBonus = chk.ok ? 40 : -35;
      }
      const tot = c.sc + losBonus;
      if (tot > bestSc) { bestSc = tot; bestX = c.nx; bestY = c.ny; }
    }
    return [tileCenter(bestX), tileCenter(bestY)];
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
      family = map.family || "nature";
      isBridge = family === "bridge";
      isUrban = !!map.ground || family === "city" || isBridge;

      brokenTiles = new Set();
      passGrid = new Uint8Array(N);
      wallAdj = new Uint8Array(N);
      moveCost = new Uint16Array(N);
      forestEdge = new Uint8Array(N);
      forestDepth = new Uint8Array(N);

      for (let i = 0; i < N; i++) {
        passGrid[i] = (rules.terrainSpeed[terrain[i]] ?? 0) > 0 ? 1 : 0;
      }

      for (let y = 0; y < H; y++) {
        const row = y * W;
        for (let x = 0; x < W; x++) {
          const i = row + x;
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
          moveCost[i] = Math.min(48, base + (adj === 2 ? 7 : adj === 1 ? 2 : 0));

          if (terrain[i] === 1 && adj < 2 && x > 1 && y > 1 && x < W - 2 && y < H - 2) {
            const openAdj =
              (passGrid[i - 1] && terrain[i - 1] !== 1) ||
              (passGrid[i + 1] && terrain[i + 1] !== 1) ||
              (passGrid[i - W] && terrain[i - W] !== 1) ||
              (passGrid[i + W] && terrain[i + W] !== 1);
            forestEdge[i] = openAdj ? 2 : 1;
          }
        }
      }

      // Precompute exact Manhattan depth into forest (0 = open, 1-2 = forest edge, >2 = deep forest)
      {
        forestDepth.fill(15);
        const q = new Int32Array(N);
        let qh = 0, qt = 0;
        for (let i = 0; i < N; i++) {
          if (passGrid[i] && terrain[i] !== 1) {
            forestDepth[i] = 0;
            q[qt++] = i;
          }
        }
        while (qh < qt) {
          const cur = q[qh++];
          const nd = forestDepth[cur] + 1;
          if (nd >= 15) continue;
          const cx = cur % W, cy = (cur - cx) / W;
          if (cx + 1 < W) { const nb = cur + 1; if (passGrid[nb] && terrain[nb] === 1 && forestDepth[nb] > nd) { forestDepth[nb] = nd; q[qt++] = nb; } }
          if (cx - 1 >= 0) { const nb = cur - 1; if (passGrid[nb] && terrain[nb] === 1 && forestDepth[nb] > nd) { forestDepth[nb] = nd; q[qt++] = nb; } }
          if (cy + 1 < H) { const nb = cur + W; if (passGrid[nb] && terrain[nb] === 1 && forestDepth[nb] > nd) { forestDepth[nb] = nd; q[qt++] = nb; } }
          if (cy - 1 >= 0) { const nb = cur - W; if (passGrid[nb] && terrain[nb] === 1 && forestDepth[nb] > nd) { forestDepth[nb] = nd; q[qt++] = nb; } }
        }
      }

      bucketHead = new Int32Array(BUCKETS);
      nextNode = new Int32Array(N);
      prevNode = new Int32Array(N);
      nodeBucket = new Int32Array(N);

      buildCoarseGrid();

      const spMy = map.spawns[side];
      const spEn = map.spawns[1 - side];
      mySpawnTile = nearestPassable(spMy[0], spMy[1]);
      enemySpawnTile = nearestPassable(spEn[0], spEn[1]);
      mySpawn = [tileCenter(mySpawnTile[0]), tileCenter(mySpawnTile[1])];
      enemySpawn = [tileCenter(enemySpawnTile[0]), tileCenter(enemySpawnTile[1])];

      mySpawnField = buildFlowFieldFast([mySpawnTile[1] * W + mySpawnTile[0]]);
      enemySpawnField = buildFlowFieldFast([enemySpawnTile[1] * W + enemySpawnTile[0]], true);

      const cxMap = (W << FP_SHIFT) >> 1;
      const cyMap = (H << FP_SHIFT) >> 1;
      centreOpensAt = rules.objectives?.centreOpensAt ?? 0;
      centreIdx = -1; nearFlankIdx = -1; farFlankIdx = -1;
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
            if (nx >= 0 && ny >= 0 && nx < W && ny < H && passGrid[ny * W + nx]) seeds.push(ny * W + nx);
          }
        }
        if (!seeds.length) seeds.push(tp[1] * W + tp[0]);
        const field = buildFlowFieldFast(seeds);
        if (isC) centreOpenField = buildFlowFieldFast(seeds, true);
        objMeta.push({
          idx: i, x: ob.x, y: ob.y, tx: tp[0], ty: tp[1],
          radius: ob.radius, weight: ob.weight,
          isCentre: isC, isNear: false, isFar: false, field
        });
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

      // Precompute reachable Enemy-Bank Left & Right Corner flow fields (fixes bridge/city kite corners!)
      const fwdAng = angleTo(mySpawn[0], mySpawn[1], enemySpawn[0], enemySpawn[1]);
      const latAng = angNorm(fwdAng + 1024);
      const ex = enemySpawn[0], ey = enemySpawn[1];
      const leftRawX = (ex + fxMul(6 * FP, fxCos(fwdAng)) - fxMul(30 * FP, fxCos(latAng))) >> FP_SHIFT;
      const leftRawY = (ey + fxMul(6 * FP, fxSin(fwdAng)) - fxMul(30 * FP, fxSin(latAng))) >> FP_SHIFT;
      const rightRawX = (ex + fxMul(6 * FP, fxCos(fwdAng)) + fxMul(30 * FP, fxCos(latAng))) >> FP_SHIFT;
      const rightRawY = (ey + fxMul(6 * FP, fxSin(fwdAng)) + fxMul(30 * FP, fxSin(latAng))) >> FP_SHIFT;

      const ltTileRaw = nearestReachable(leftRawX, leftRawY, mySpawnField);
      const rtTileRaw = nearestReachable(rightRawX, rightRawY, mySpawnField);
      const openReachable = (tx, ty) => {
        const pt = clampOpenPassable(tileCenter(tx), tileCenter(ty), 8);
        const rx = fxClamp(pt[0] >> FP_SHIFT, 0, W - 1), ry = fxClamp(pt[1] >> FP_SHIFT, 0, H - 1);
        return mySpawnField[ry * W + rx] < 1e8 ? [rx, ry] : [tx, ty];
      };
      const ltTile = openReachable(ltTileRaw[0], ltTileRaw[1]);
      const rtTile = openReachable(rtTileRaw[0], rtTileRaw[1]);
      enemyLeftPt = [tileCenter(ltTile[0]), tileCenter(ltTile[1])];
      enemyRightPt = [tileCenter(rtTile[0]), tileCenter(rtTile[1])];
      enemyLeftField = buildFlowFieldFast([ltTile[1] * W + ltTile[0]], true);
      enemyRightField = buildFlowFieldFast([rtTile[1] * W + rtTile[0]], true);

      // Unified Pack-Hunt sweep route on the ENEMY'S HALF ONLY (clamped to open/forest-edge tiles!)
      const farO = farFlankIdx >= 0 ? objMeta[farFlankIdx] : null;
      const deepLeftRaw = nearestReachable(
        (ex + fxMul(14 * FP, fxCos(fwdAng)) - fxMul(42 * FP, fxCos(latAng))) >> FP_SHIFT,
        (ey + fxMul(14 * FP, fxSin(fwdAng)) - fxMul(42 * FP, fxSin(latAng))) >> FP_SHIFT,
        mySpawnField
      );
      const deepRightRaw = nearestReachable(
        (ex + fxMul(14 * FP, fxCos(fwdAng)) + fxMul(42 * FP, fxCos(latAng))) >> FP_SHIFT,
        (ey + fxMul(14 * FP, fxSin(fwdAng)) + fxMul(42 * FP, fxSin(latAng))) >> FP_SHIFT,
        mySpawnField
      );
      const deepLeft = openReachable(deepLeftRaw[0], deepLeftRaw[1]);
      const deepRight = openReachable(deepRightRaw[0], deepRightRaw[1]);
      packSweepPts = [
        { pt: enemySpawn, field: enemySpawnField },
        { pt: enemyLeftPt, field: enemyLeftField },
        { pt: [tileCenter(deepLeft[0]), tileCenter(deepLeft[1])], field: null },
        { pt: enemySpawn, field: enemySpawnField },
        { pt: enemyRightPt, field: enemyRightField },
        { pt: [tileCenter(deepRight[0]), tileCenter(deepRight[1])], field: null },
        { pt: farO ? [farO.x, farO.y] : enemySpawn, field: farO ? farO.field : enemySpawnField }
      ];
      packSweepIdx = 0;
      packSweepReachTick = -999;
      lastKitePos = null;
      lastKitePosTick = -999;

      aG = new Int32Array(N);
      aPar = new Int32Array(N);
      aStamp = new Int32Array(N);
      aCurStamp = 0;
      aHeap = new Int32Array(2048);
      aHeapF = new Int32Array(2048);

      const lCos = fxCos(latAng) / FP, lSin = fxSin(latAng) / FP;
      const initMbts = (h.units || []).filter(u => u.kind === "mbt" || u.kind === "apc").slice().sort((a, b) => {
        const pa = (a.x - mySpawn[0]) * lCos + (a.y - mySpawn[1]) * lSin;
        const pb = (b.x - mySpawn[0]) * lCos + (b.y - mySpawn[1]) * lSin;
        return pa - pb;
      });
      const wingById = new Map();
      if (initMbts.length === 1) wingById.set(initMbts[0].id, 0);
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
        const w = wingById.get(u.id) ?? ((u.id & 1) ? 1 : -1);
        unitMem.set(u.id, {
          stuck: 0, backoffUntil: -1, backoffSteer: FP,
          path: null, pathGoal: null, pathTick: -999, pathFailTick: 0,
          prevHp: u.hp,
          lastHitTick: -999,
          underBlindFireUntil: -999,
          sidestepUntil: -999,
          sidestepGoal: null,
          ffSide: w !== 0 ? w : ((u.id & 1) ? 1 : -1),
          ffSideUntil: -999,
          wing: w,
          fireSpot: null, fireSpotTick: -999,
          resupplying: false,
          noProg: 0, lastX: u.x, lastY: u.y
        });
      }

      enemyMem = new Map();
      enemyRosterSeen = new Map();
      enemyKindsSeen = new Map();
      enemyDestroyedIds = new Set();
      focusTargetId = 0;
      centreAnchorId = 0;
      flankAnchorId = 0;
      globalBlindFireTick = -999;
      globalBlindFireTarget = null;
      globalBlindFireIsMissile = false;
      inferredEnemyMissile = false;
      lastMissileHitTick = -999;
      missileHitsTaken = 0;
      pendingShells = [];
      lastSawArmedGroundTick = -999;
      prevSmokeCount = 0;
      smokeDropTick = -999;
      enemyHasAir = false;

      cachedSlots = new Map();
      cachedSlotWing = new Map();
      cachedSlotTick = -999;
      cachedSlotAxis = -9999;
      cachedSlotCount = -1;
    },

    tick(o) {
      const tick = o.tick;
      aStarCallsThisTick = 0;
      spotSearchCallsThisTick = 0;

      const own = o.units;
      const aliveOwn = [];
      const aliveGround = [];
      const mbts = [];
      for (let i = 0; i < own.length; i++) {
        const u = own[i];
        if (!u.alive) continue;
        aliveOwn.push(u);
        if (!rules.units[u.kind].air) aliveGround.push(u);
        if (u.kind === "mbt") mbts.push(u);
      }
      const contacts = o.contacts || [];
      const smokes = o.smokes || [];
      const incoming = o.incoming || [];
      if (smokes.length > prevSmokeCount) smokeDropTick = tick;
      prevSmokeCount = smokes.length;
      const objs = o.objectives || [];

      // 1. Contact memory, kill inference & enemy roster intelligence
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
          clearChecks: 0,
          blindShots: 0
        });
        if (!enemyRosterSeen.has(c.id)) enemyRosterSeen.set(c.id, c.kind);
        if (!enemyKindsSeen.has(c.kind)) enemyKindsSeen.set(c.kind, new Set());
        enemyKindsSeen.get(c.kind).add(c.id);
        if (spec.air) enemyHasAir = true;
        if (!spec.air && (spec.gun.mode !== "none" || spec.secondary)) lastSawArmedGroundTick = tick;
        if (c.kind === "missile" || c.kind === "artillery") {
          lastKitePos = [c.x, c.y];
          lastKitePosTick = tick;
        }
      }

      for (const [id, m] of enemyMem) {
        if (liveById.has(id)) continue;
        m.live = false;
        const age = tick - m.lastSeen;
        const isWoundedKite = (m.kind === "missile" || m.kind === "artillery") && m.hpEst <= 50;
        // Keep wounded missiles in memory longer so we NEVER forget a 4-HP missile!
        const maxAge = isWoundedKite ? 640 : 480;
        if (age > maxAge) { enemyMem.delete(id); continue; }
        // Check if wreck smoke just spawned right on top of m (means we killed it!)
        if (age <= 6 && !enemyDestroyedIds.has(id) && (rules.units[m.kind]?.hp || 0) >= 70) {
          for (let si = 0; si < smokes.length; si++) {
            const sm = smokes[si];
            if (dist(sm.x, sm.y, m.x, m.y) < 1.8 * FP && sm.until >= tick + 225) {
              enemyDestroyedIds.add(id);
              enemyMem.delete(id);
              break;
            }
          }
          if (enemyDestroyedIds.has(id)) continue;
        }
        if (age >= 8) {
          const ms = rules.units[m.kind];
          const expPt = (m.kind === "missile" || m.kind === "artillery") ? extrapolateKitePos(m, tick) : [m.x, m.y];
          for (let i = 0; i < aliveOwn.length; i++) {
            const u = aliveOwn[i];
            const us = rules.units[u.kind];
            if (dist(u.x, u.y, expPt[0], expPt[1]) < us.sensorRange * 0.85) {
              if (hasLOS(u.x, u.y, us.eyeHeight, expPt[0], expPt[1], ms.eyeHeight >> 1, us.sensorRange * 0.85, smokes, !!us.air)) {
                m.clearChecks = (m.clearChecks || 0) + 1;
                if (m.clearChecks >= (isWoundedKite ? 18 : 10)) enemyMem.delete(id);
                break;
              }
            }
          }
        }
      }

      const draftBudget = rules.draft?.budget ?? 12;
      const draftCosts = rules.draft?.costs ?? {};
      let enemyBudgetSeen = 0, enemyGroundHeaviesSeen = 0, enemyArmedSeenCount = 0;
      for (const [eid, ek] of enemyRosterSeen) {
        enemyBudgetSeen += draftCosts[ek] ?? 2;
        if (ek === "mbt" || ek === "apc") enemyGroundHeaviesSeen++;
        const es = rules.units[ek];
        if (es && !es.air && (es.gun.mode !== "none" || es.secondary)) enemyArmedSeenCount++;
      }
      const enemyAllAccounted = enemyBudgetSeen >= draftBudget - 1;
      let liveKiteCount = 0, liveHeavyCount = 0, liveArmedGroundMem = 0;
      for (const m of enemyMem.values()) {
        const ms = rules.units[m.kind];
        if (!ms.air && (ms.gun.mode !== "none" || ms.secondary)) liveArmedGroundMem++;
        if (m.kind === "missile" || m.kind === "artillery") liveKiteCount++;
        else if (m.kind === "mbt" || m.kind === "apc") liveHeavyCount++;
      }
      const seenMissileCount = enemyKindsSeen.get("missile")?.size || 0;
      const seenArtyCount = enemyKindsSeen.get("artillery")?.size || 0;
      const seenKiteTotal = seenMissileCount + seenArtyCount;
      const enemyIsPureKite = (liveKiteCount > 0 || (seenKiteTotal > 0 && enemyDestroyedIds.size < Math.max(2, seenKiteTotal))) &&
        enemyGroundHeaviesSeen === 0 && (enemyAllAccounted || tick > 200);

      // 2. Damage, blind fire, missile detection, and stuck detection
      for (let i = 0; i < aliveOwn.length; i++) {
        const u = aliveOwn[i];
        let st = unitMem.get(u.id);
        if (!st) {
          const w = (u.id & 1) ? 1 : -1;
          st = {
            stuck: 0, backoffUntil: -1, backoffSteer: FP,
            path: null, pathGoal: null, pathTick: -999, pathFailTick: 0,
            prevHp: u.hp, lastHitTick: -999, underBlindFireUntil: -999,
            sidestepUntil: -999, sidestepGoal: null,
            ffSide: w, ffSideUntil: -999, wing: w,
            fireSpot: null, fireSpotTick: -999,
            resupplying: false, noProg: 0, lastX: u.x, lastY: u.y,
            recentDmg: 0, relayUntil: -999, relaySlot: null
          };
          unitMem.set(u.id, st);
        }

        if (tick - st.lastHitTick > 120) st.recentDmg = 0;
        if (u.hp < st.prevHp) {
          const dmgTaken = st.prevHp - u.hp;
          st.lastHitTick = tick;
          st.recentDmg = (st.recentDmg || 0) + dmgTaken;
          const relayHpCap = Math.round(u.maxHp * (isBridge ? 0.48 : 0.62));
          if (u.kind === "mbt" && u.hp <= relayHpCap) {
            st.relayUntil = tick + (isBridge ? 55 : 85);
            st.relaySlot = [u.x, u.y];
          }
          let visibleAttackers = 0;
          for (let ci = 0; ci < contacts.length; ci++) {
            const c = contacts[ci];
            const cs = rules.units[c.kind];
            if (cs.gun.mode === "none" && !cs.secondary) continue;
            const maxR = Math.max(cs.gun.maxRange || 0, cs.secondary?.maxRange || 0) * 1.18;
            if (dist(u.x, u.y, c.x, c.y) <= maxR) visibleAttackers++;
          }

          const enemyCanHaveMissile = enemyKindsSeen.has("missile") || ((draftBudget - enemyBudgetSeen) >= (draftCosts.missile ?? 4));
          const isMissileHit = enemyCanHaveMissile && !incoming.length && (
            (u.kind === "mbt" && ((dmgTaken >= 48 && visibleAttackers === 0) || (dmgTaken >= 58 && visibleAttackers < 2))) ||
            (u.kind !== "mbt" && dmgTaken >= 55 && visibleAttackers === 0)
          );
          if (isMissileHit) {
            inferredEnemyMissile = true;
            lastMissileHitTick = tick;
            missileHitsTaken++;
          }

          if (visibleAttackers === 0) {
            st.underBlindFireUntil = tick + 95;
            globalBlindFireTick = tick;
            globalBlindFireIsMissile = isMissileHit;

            let gPt = enemySpawn, bestMD = Infinity;
            for (const m of enemyMem.values()) {
              if (rules.units[m.kind].air) continue;
              if (tick - m.lastSeen > 260) continue;
              const dm = dist(u.x, u.y, m.x, m.y);
              if (dm < bestMD) { bestMD = dm; gPt = [m.x, m.y]; }
            }
            globalBlindFireTarget = gPt;

            if (!isMissileHit) {
              const toThr = angleTo(u.x, u.y, gPt[0], gPt[1]);
              const sideSign = st.wing !== 0 ? st.wing : ((u.id & 1) ? 1 : -1);
              const candOffs = [1024 * sideSign, -1024 * sideSign, 1300 * sideSign, -1300 * sideSign, 680 * sideSign, -680 * sideSign];
              let bestSS = null;
              for (let ci2 = 0; ci2 < candOffs.length; ci2++) {
                const sAng = angNorm(toThr + candOffs[ci2]);
                const sx = u.x + fxMul(4.2 * FP, fxCos(sAng));
                const sy = u.y + fxMul(4.2 * FP, fxSin(sAng));
                const stx = sx >> FP_SHIFT, sty = sy >> FP_SHIFT;
                if (!passableTile(stx, sty)) continue;
                bestSS = [sx, sy]; break;
              }
              st.sidestepGoal = bestSS || clampPassable(u.x + fxMul(4.0 * FP, fxCos(angNorm(toThr + 1024 * sideSign))), u.y + fxMul(4.0 * FP, fxSin(angNorm(toThr + 1024 * sideSign))), 4);
              st.sidestepUntil = tick + 44;
            }
          }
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
      }

      // 3. Objective & score accounting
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
      const enOwnedObj = new Uint8Array(objs.length);

      for (let i = 0; i < objs.length; i++) {
        const ob = objs[i];
        for (let j = 0; j < aliveGround.length; j++) {
          if (dist(aliveGround[j].x, aliveGround[j].y, ob.x, ob.y) <= ob.radius - 0.1 * FP) myOnObj[i]++;
        }
        for (let j = 0; j < contacts.length; j++) {
          if (rules.units[contacts[j].kind].air) continue;
          if (dist(contacts[j].x, contacts[j].y, ob.x, ob.y) <= ob.radius + 0.4 * FP) enOnObj[i]++;
        }
        if (enOnObj[i] > 0 || (ob.owner === 1 - side && myOnObj[i] === 0)) enOwnedObj[i] = 1;
      }

      let myIncome = 0, enIncome = 0;
      for (let i = 0; i < objs.length; i++) {
        const ob = objs[i];
        if (!centreOpen && i === centreIdx) continue;
        if (myOnObj[i] > 0 && enOnObj[i] === 0) myIncome += ob.weight;
        else if (enOnObj[i] > 0 && myOnObj[i] === 0) enIncome += ob.weight;
        else if (myOnObj[i] === 0 && ob.owner === 1 - side) enIncome += ob.weight;
      }
      const projectedDiff = scoreDiff + (myIncome - enIncome) * Math.min(ticksLeft, 1200);
      const behindUrgent = projectedDiff < -160 || (centreOpen && enIncome > myIncome + 1 && scoreDiff < 200);

      let liveEnemyNearCentre = 0, liveHeavyNearCentre = 0, memEnemyNearCentre = 0;
      let enemyCentreSumX = 0, enemyCentreSumY = 0, enemyCentreCnt = 0;
      if (centreObj) {
        for (let i = 0; i < contacts.length; i++) {
          const c = contacts[i];
          if (rules.units[c.kind].air) continue;
          if (dist(c.x, c.y, centreObj.x, centreObj.y) <= 26 * FP) {
            liveEnemyNearCentre++;
            if (c.kind === "mbt" || c.kind === "apc") liveHeavyNearCentre++;
            enemyCentreSumX += c.x; enemyCentreSumY += c.y; enemyCentreCnt++;
          }
        }
        for (const m of enemyMem.values()) {
          if (rules.units[m.kind].air || m.live) continue;
          if (tick - m.lastSeen < 180 && dist(m.x, m.y, centreObj.x, centreObj.y) <= 24 * FP) {
            memEnemyNearCentre++;
            if (enemyCentreCnt === 0) {
              enemyCentreSumX += m.x; enemyCentreSumY += m.y; enemyCentreCnt++;
            }
          }
        }
      }
      const enemyHoldingCentre = centreIdx >= 0 && enOwnedObj[centreIdx] === 1;
      const centreContested = centreIdx >= 0 && objs[centreIdx].state === "contested";
      const centreConfirmedOurs = centreIdx >= 0 && objs[centreIdx].owner === side && objs[centreIdx].state === "held";
      const centreThreatened = liveEnemyNearCentre > 0 || memEnemyNearCentre > 0 || enemyHoldingCentre || centreContested;
      const centreSecure = centreObj && centreOpen && myOnObj[centreIdx] > 0 && centreConfirmedOurs && !centreThreatened;

      // 4. Squad-Level Focus Fire Target Selection (wounded missiles & centre MBTs prioritized!)
      let bestFocus = 0, bestFocusScore = -1e9;
      for (let i = 0; i < contacts.length; i++) {
        const c = contacts[i];
        const cs = rules.units[c.kind];
        if (cs.air) continue;
        let reachCount = 0, clearCount = 0, minD = Infinity;
        for (let j = 0; j < mbts.length; j++) {
          const hU = mbts[j];
          const hs = rules.units[hU.kind];
          const d = dist(hU.x, hU.y, c.x, c.y);
          if (d < minD) minD = d;
          if (d <= hs.gun.maxRange + 5 * FP) {
            reachCount++;
            if (checkDirectBallistics(hU, hs, hs.gun, c.x, c.y, c, aliveOwn, 0).ok) clearCount++;
          }
        }
        if (reachCount === 0 && minD > 42 * FP) continue;
        const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
        const stk = Math.ceil(hpEst / 25);
        let sc = clearCount * 68 + reachCount * 24 - (minD / FP) * 1.4;
        if (c.kind === "missile") sc += (hpEst <= 50 ? 155 : 95);
        else if (c.kind === "artillery") sc += (hpEst <= 50 ? 130 : 75);
        else if (c.kind === "mbt") sc += (liveHeavyNearCentre > 0 ? 78 : 52);
        else if (c.kind === "apc") sc += 46;
        else if (c.kind === "engineer") sc += 38;
        else if (c.kind === "scout") sc += 32;
        sc += (8 - Math.min(7, stk)) * 52;
        if (hpEst <= 80 && clearCount >= 2) sc += 120;
        if (hpEst <= 50) sc += 140;
        if (c.id === focusTargetId) sc += 55;
        if (sc > bestFocusScore) { bestFocusScore = sc; bestFocus = c.id; }
      }
      focusTargetId = bestFocus;
      const focusContact = focusTargetId ? liveById.get(focusTargetId) : null;

      // 5. Persistent Centre Anchor with HP-Sharing Handoff
      if (centreObj && mbts.length > 0) {
        const curA = mbts.find(u => u.id === centreAnchorId);
        const curASt = curA ? unitMem.get(curA.id) : null;
        const curARelay = curA && curASt && tick < curASt.relayUntil;
        const curWoundedSwap = curA && ((curA.hp / Math.max(1, curA.maxHp)) < 0.48 || curARelay) &&
          mbts.some(u => u.id !== curA.id && u.hp >= curA.hp + 42 && dist(u.x, u.y, centreObj.x, centreObj.y) <= centreObj.radius + 15 * FP);
        if (!curA || curWoundedSwap) {
          let bestU = null, bestSc = -1e9;
          for (let i = 0; i < mbts.length; i++) {
            const u = mbts[i];
            const st = unitMem.get(u.id);
            const d = dist(u.x, u.y, centreObj.x, centreObj.y) / FP;
            const hpF = u.hp / Math.max(1, u.maxHp);
            const sc = hpF * 28 - d + (st && st.wing === 0 ? 10 : 0) + (d <= centreObj.radius / FP ? 8 : 0);
            if (sc > bestSc) { bestSc = sc; bestU = u; }
          }
          centreAnchorId = bestU ? bestU.id : 0;
        }
      } else {
        centreAnchorId = 0;
      }

      // 6. Strategic Mode & Role Assignment (PACK-HUNT ANTI-KITE + LONE-MBT CLUTCH!)
      const mbtRole = new Map();
      const liveEnemyHeavyNow = contacts.some(c => c.kind === "mbt" || c.kind === "apc");
      const allSeenArmedDead = enemyAllAccounted && enemyArmedSeenCount > 0 && enemyDestroyedIds.size >= enemyArmedSeenCount;
      const canStillHaveMissile = enemyKindsSeen.has("missile") || ((draftBudget - enemyBudgetSeen) >= (draftCosts.missile ?? 4));
      if (inferredEnemyMissile && (!canStillHaveMissile || allSeenArmedDead || (tick - lastMissileHitTick > 1100 && liveKiteCount === 0 && seenKiteTotal === 0))) {
        inferredEnemyMissile = false;
      }

      // Find highest-priority kite target (wounded missile ALWAYS #1, then live missile, then closest mem missile)
      let bestKiteMem = null, bestKiteSc = -1e9;
      for (const m of enemyMem.values()) {
        if (m.kind !== "missile" && m.kind !== "artillery") continue;
        let dAvg = 0;
        for (let j = 0; j < mbts.length; j++) dAvg += dist(mbts[j].x, mbts[j].y, m.x, m.y);
        dAvg = mbts.length ? (dAvg / mbts.length) / FP : 0;
        let sc = -dAvg + (m.live ? 45 : 0) + (m.hpEst <= 50 ? 90 : 0) - (tick - m.lastSeen) * 0.12;
        if (sc > bestKiteSc) { bestKiteSc = sc; bestKiteMem = m; }
      }

      // Track missile threat position for strict front-armor facing
      let missileThreatPt = null;
      if (bestKiteMem) {
        missileThreatPt = extrapolateKitePos(bestKiteMem, tick);
      } else if (inferredEnemyMissile) {
        missileThreatPt = enemySpawn;
      }

      // Advance unified Pack-Hunt sweep index when ANY hunter reaches current sweep waypoint
      if (packSweepPts.length > 0 && !bestKiteMem) {
        const curWp = packSweepPts[packSweepIdx % packSweepPts.length];
        for (let i = 0; i < mbts.length; i++) {
          if (dist(mbts[i].x, mbts[i].y, curWp.pt[0], curWp.pt[1]) < 5.5 * FP) {
            packSweepIdx = (packSweepIdx + 1) % packSweepPts.length;
            packSweepReachTick = tick;
            break;
          }
        }
        if (tick - packSweepReachTick > 260 && (inferredEnemyMissile || enemyIsPureKite)) {
          packSweepIdx = (packSweepIdx + 1) % packSweepPts.length;
          packSweepReachTick = tick;
        }
      }

      const enemyOnlyDronesLeft = allSeenArmedDead || (
        enemyAllAccounted && liveArmedGroundMem === 0 &&
        (tick - lastSawArmedGroundTick > 200) && (tick - lastMissileHitTick > 260) &&
        centreSecure
      );

      // LONE-MBT CLUTCH: hold centre ONLY if we are already near centre AND either behind/contested on flanks
      // or not already deep in enemy half chasing a missile!
      const missileReload = rules.units.missile?.gun?.reload ?? 200;
      const missileLock = rules.units.missile?.gun?.lockTicks ?? 50;
      let totalMbtHp = 0;
      for (let mi = 0; mi < mbts.length; mi++) totalMbtHp += mbts[mi].hp;

      const loneMbtNearEnemyHalf = mbts.length === 1 && dist(mbts[0].x, mbts[0].y, enemySpawn[0], enemySpawn[1]) < 36 * FP;
      const loneMbtHoldCentre = mbts.length === 1 && centreObj && (
        (!loneMbtNearEnemyHalf && (!bestKiteMem || !bestKiteMem.live || dist(mbts[0].x, mbts[0].y, bestKiteMem.x, bestKiteMem.y) > 24 * FP) && (enIncome > 0 && scoreDiff < 600)) ||
        (centreOpen && scoreDiff >= 1200 && enIncome === 0 && !bestKiteMem)
      );

      const liveEnemyDrones = contacts.filter(c => rules.units[c.kind].air).length;
      const earlyDroneKiteHint = enemyHasAir && enemyGroundHeaviesSeen === 0 && !liveEnemyHeavyNow && (
        (liveEnemyDrones >= 2 && tick >= 210) || (liveEnemyDrones >= 1 && tick >= 280)
      );
      const wantAssaultKite = !aliveOwn.some(u => u.kind === 'missile' || u.kind === 'artillery') && !enemyOnlyDronesLeft && !liveEnemyHeavyNow && !loneMbtHoldCentre && (
        enemyIsPureKite ||
        earlyDroneKiteHint ||
        (liveKiteCount > 0 && enemyGroundHeaviesSeen === 0 && tick > 120) ||
        (inferredEnemyMissile && liveHeavyNearCentre === 0)
      );
      const sinceMissileHit = tick - lastMissileHitTick;
      const inMissileDangerWindow = (inferredEnemyMissile || liveKiteCount > 0) && lastMissileHitTick > 0 &&
        sinceMissileHit >= Math.max(20, missileReload - missileLock - 6) && sinceMissileHit <= missileReload + 35;
      // Score-protect disengage: if we already have a huge hill lead (>=3200) vs pure 2m2d and low remaining HP,
      // preserve our surviving MBT(s) out of 40t missile range near spawn instead of getting eliminated 200t before hill_locked!
      const scoreProtectEvade = centreOpen && enIncome === 0 && scoreDiff >= 3200 && (mbts.length === 1 || totalMbtHp <= 180) &&
        (inferredEnemyMissile || liveKiteCount > 0 || enemyIsPureKite) &&
        !(centreObj && enOwnedObj[centreIdx]) &&
        (!bestKiteMem || !bestKiteMem.live || mbts.every(u => dist(u.x, u.y, bestKiteMem.x, bestKiteMem.y) > 22 * FP));

      const enemyHeaviesDangerous = !wantAssaultKite && !behindUrgent &&
        (liveHeavyNearCentre > 0 || !enemyAllAccounted || enemyGroundHeaviesSeen >= 2);
      const allowFlankDetach = enemyOnlyDronesLeft || !enemyHeaviesDangerous ||
        (behindUrgent && mbts.length >= 2) ||
        (nearObj && nearObj.weight >= 2 && mbts.length >= 3 && tick > 560 && centreSecure);

      if (wantAssaultKite) {
        const activeKiteThreat = (tick - lastMissileHitTick < 480) || bestKiteMem !== null;
        const enemyCappingCentre = centreObj && centreOpen && enOwnedObj[centreIdx];

        // PACK-HUNT DOCTRINE:
        // - If we have 3 MBTs and centre is open (or about to open) and scoreDiff < 1200:
        //   Keep 1 healthy anchor on centre (scoring +3/+4 every tick!) OR if no missile spotted on bridge/city,
        //   send 2-tank Hunter Pack together onto ONE target/corner at a time!
        // - If a missile is spotted/wounded and close, OR before centre opens (tick < 440):
        //   ALL 2-3 tanks hunt in pack (2 direct pincer + 1 spawn cut-off) to crush the first missile fast!
        // Only keep a centre anchor during active kite hunt if enemy is capping centre OR we have 3 MBTs and enemy has flank income!
        // When enemy has 0 income (pure 2m+2d) or we only have 2 MBTs, commit FULL PACK to crush missiles first!
        const oneKiteDown = enemyDestroyedIds.size >= 1;
        // Keep 1 healthy anchor on centre when we have 3 MBTs and centre is open (banks hill points while 2 MBTs pincer-hunt),
        // or when we have 2 MBTs, 1 missile is already down, and we have a strong score lead or no live missile target.
        // Never park all 3 MBTs passively while a missile is still alive (1 resupplying missile deals >480 dmg before hill_locked).
        const keepCentreAnchor = centreObj && (
          enemyCappingCentre ||
          (mbts.length >= 3 && centreOpen && enIncome === 0 && !isBridge) ||
          (mbts.length >= 2 && centreOpen && enIncome === 0 && oneKiteDown && scoreDiff >= 2400 && (!bestKiteMem || !bestKiteMem.live)) ||
          (mbts.length >= 3 && centreOpen && enIncome > 0 && scoreDiff < 1400) ||
          (!activeKiteThreat && mbts.length >= 2 && centreOpen && scoreDiff < 1500)
        );

        let hunterIdx = 0;
        for (let i = 0; i < mbts.length; i++) {
          const u = mbts[i];
          if (scoreProtectEvade) {
            mbtRole.set(u.id, { mode: "evade_lock", obj: centreObj });
          } else if (keepCentreAnchor && u.id === centreAnchorId) {
            mbtRole.set(u.id, { mode: "centre", obj: centreObj });
          } else {
            const pSide = (hunterIdx % 2 === 0) ? -1 : 1;
            const isCutoff = hunterIdx === 2;
            hunterIdx++;
            mbtRole.set(u.id, {
              mode: "assault_kite",
              obj: centreObj,
              kiteTgt: bestKiteMem,
              pincerSide: pSide,
              isCutoff,
              leashed: false
            });
          }
        }
      } else if (enemyOnlyDronesLeft && mbts.length >= 2) {
        const spares = [];
        for (let i = 0; i < mbts.length; i++) {
          if (mbts[i].id === centreAnchorId) mbtRole.set(mbts[i].id, { mode: "centre", obj: centreObj });
          else spares.push(mbts[i]);
        }
        if (spares.length >= 1 && nearObj) mbtRole.set(spares[0].id, { mode: "hold_flank", obj: nearObj });
        if (spares.length >= 2 && farObj) mbtRole.set(spares[1].id, { mode: "hold_flank", obj: farObj });
        for (let i = 0; i < spares.length; i++) {
          if (!mbtRole.has(spares[i].id)) mbtRole.set(spares[i].id, { mode: "centre", obj: centreObj });
        }
      } else if (!centreSecure || mbts.length <= 1 || !allowFlankDetach) {
        for (let i = 0; i < mbts.length; i++) {
          mbtRole.set(mbts[i].id, { mode: "centre", obj: centreObj });
        }
      } else {
        const spares = [];
        for (let i = 0; i < mbts.length; i++) {
          if (mbts[i].id === centreAnchorId) mbtRole.set(mbts[i].id, { mode: "centre", obj: centreObj });
          else spares.push(mbts[i]);
        }
        const chosenFlank = spares.find(u => u.id === flankAnchorId) || spares[0];
        flankAnchorId = chosenFlank ? chosenFlank.id : 0;
        for (let i = 0; i < spares.length; i++) {
          const sp = spares[i];
          if (sp.id === flankAnchorId && nearObj && myOnObj[nearFlankIdx] === 0) {
            mbtRole.set(sp.id, { mode: "hold_flank", obj: nearObj });
          } else if (farObj && enOwnedObj[farFlankIdx] && !enemyHeaviesDangerous && sp.id !== flankAnchorId) {
            mbtRole.set(sp.id, { mode: "hold_flank", obj: farObj });
          } else {
            mbtRole.set(sp.id, { mode: "centre", obj: centreObj });
          }
        }
      }

      // 7. Cached WIDE 3-BARREL CONCAVE SLOTS around Centre
      // Crucial v7 fix: when fighting enemy MBT + missile, keep concave on OUR side of centre so our REAR is NEVER exposed to backline missiles!
      if (centreObj) {
        const fightAxis = enemyCentreCnt > 0
          ? angleTo(centreObj.x, centreObj.y, enemyCentreSumX / enemyCentreCnt, enemyCentreSumY / enemyCentreCnt)
          : angleTo(centreObj.x, centreObj.y, enemySpawn[0], enemySpawn[1]);
        const centreMbts = mbts.filter(u => mbtRole.get(u.id)?.mode === "centre");
        const needRecompute = (tick - cachedSlotTick >= 20) ||
          Math.abs(angDiff(fightAxis, cachedSlotAxis)) > 160 ||
          centreMbts.length !== cachedSlotCount;

        if (needRecompute) {
          cachedSlots.clear();
          cachedSlotWing.clear();
          cachedSlotTick = tick;
          cachedSlotAxis = fightAxis;
          cachedSlotCount = centreMbts.length;

          const sideAxis = angNorm(fightAxis + 1024);
          const sideCos = fxCos(sideAxis) / FP, sideSin = fxSin(sideAxis) / FP;
          const anchorU = centreMbts.find(u => u.id === centreAnchorId) || centreMbts[0];
          const wingMbts = centreMbts.filter(u => anchorU && u.id !== anchorU.id).sort((a, b) => {
            const pa = (a.x - centreObj.x) * sideCos + (a.y - centreObj.y) * sideSin;
            const pb = (b.x - centreObj.x) * sideCos + (b.y - centreObj.y) * sideSin;
            return pa - pb;
          });

          const lookX = enemyCentreCnt > 0 ? Math.round(enemyCentreSumX / enemyCentreCnt) : enemySpawn[0];
          const lookY = enemyCentreCnt > 0 ? Math.round(enemyCentreSumY / enemyCentreCnt) : enemySpawn[1];

          const missileBehind = inferredEnemyMissile || liveKiteCount > 0 || enemyHasAir;
          if (anchorU) {
            cachedSlotWing.set(anchorU.id, 0);
            const rec = isBridge ? 0.4 : (missileBehind ? 2.6 : 1.5);
            const rawAX = Math.round(centreObj.x - fxMul(rec * FP, fxCos(fightAxis)));
            const rawAY = Math.round(centreObj.y - fxMul(rec * FP, fxSin(fightAxis)));
            cachedSlots.set(anchorU.id, clampInsideObj(rawAX, rawAY, centreObj, 0.78));
          }

          const latDist = isBridge ? 2.4 * FP : isUrban ? 4.6 * FP : (missileBehind ? 5.6 * FP : 7.2 * FP);
          const fwdOff = isBridge ? -0.1 * FP : (missileBehind ? -0.8 * FP : (isUrban ? 1.1 * FP : 0.6 * FP));
          for (let i = 0; i < wingMbts.length; i++) {
            const u = wingMbts[i];
            const sl = wingMbts.length === 1 ? ((unitMem.get(u.id)?.wing || 1) >= 0 ? 1 : -1) : (i === 0 ? -1 : 1);
            cachedSlotWing.set(u.id, sl);
            const rawWX = Math.round(centreObj.x + fxMul(sl * latDist, fxCos(sideAxis)) + fxMul(fwdOff, fxCos(fightAxis)));
            const rawWY = Math.round(centreObj.y + fxMul(sl * latDist, fxSin(sideAxis)) + fxMul(fwdOff, fxSin(fightAxis)));
            const slotPt = isBridge
              ? clampInsideObj(rawWX, rawWY, centreObj, 0.85)
              : refineTacticalSlot(rawWX, rawWY, lookX, lookY, isUrban ? 2 : 3, aliveOwn, u.id);
            cachedSlots.set(u.id, slotPt);
          }
        }
      }

      // 7b. Combined-Arms Squad Coordination (v9)
      const myDrones = aliveOwn.filter(u => u.kind === "drone");
      const myMissiles = aliveOwn.filter(u => u.kind === "missile");
      const myScouts = aliveOwn.filter(u => u.kind === "scout");
      const myApcs = aliveOwn.filter(u => u.kind === "apc");
      const myArtys = aliveOwn.filter(u => u.kind === "artillery");
      const haveRangedSupport = myMissiles.length > 0 || myArtys.length > 0;
      const haveReconScouts = myScouts.length > 0 || myDrones.length > 0;

      // Count known live enemy MBTs & drones to detect 2xMBT vs 3xMBT outnumbered mirror
      let enemyMbtKnown = 0;
      let enemyDroneKnown = 0;
      for (const m of enemyMem.values()) {
        if (m.kind === "mbt" && (m.live || tick - m.lastSeen < 700)) enemyMbtKnown++;
        if (m.kind === "drone" && (m.live || tick - m.lastSeen < 500)) enemyDroneKnown++;
      }
      const enemyHasMissileKnown = [...enemyMem.values()].some(m => m.kind === "missile" && (tick - m.lastSeen < 600)) || inferredEnemyMissile;
      const enemyHasScoutOrApc = [...enemyMem.values()].some(m => (m.kind === "scout" || m.kind === "apc") && (tick - m.lastSeen < 500));
      const flankWeightSum = (nearObj ? nearObj.weight : 0) + (farObj ? farObj.weight : 0);
      const centreWeightVal = centreObj ? centreObj.weight : 0;
      const doubleFlankMatch = flankWeightSum >= centreWeightVal && nearObj && farObj;
      const mbtOutnumbered = mbts.length > 0 && mbts.length <= 2 && haveReconScouts && (enemyMbtKnown > mbts.length);

      // Enemy AA threats for drone safety
      const enemyAAThreats = [];
      for (const c of contacts) {
        if (c.kind === "scout" || c.kind === "apc" || c.kind === "missile" || c.kind === "artillery" || c.kind === "engineer") {
          enemyAAThreats.push(c);
        }
      }
      

      // Synchronized Missile Focus Target
      let missileFocusId = 0;
      if (myMissiles.length > 0 && contacts.length > 0) {
        const mSpec = rules.units.missile;
        const mMinR = mSpec.gun.minRange;
        const mMaxR = mSpec.gun.maxRange;
        let bestMSc = -1e9;
        for (let ci = 0; ci < contacts.length; ci++) {
          const c = contacts[ci];
          const cs = rules.units[c.kind];
          let inRangeCount = 0;
          let maxLockOnC = 0;
          let minD = Infinity;
          for (let mi = 0; mi < myMissiles.length; mi++) {
            const mu = myMissiles[mi];
            if (mu.ammo === 0) continue;
            const dm = dist(mu.x, mu.y, c.x, c.y);
            if (dm >= mMinR && dm <= mMaxR - 0.5 * FP) {
              inRangeCount++;
              if (dm < minD) minD = dm;
              if (mu.lockTarget === c.id && mu.lockTicks > maxLockOnC) maxLockOnC = mu.lockTicks;
            }
          }
          if (inRangeCount === 0) continue;
          const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
          let sc = inRangeCount * 90 + maxLockOnC * 3.5 - (hpEst * 0.45) - (minD / FP) * 0.6;
          if (c.kind === "missile") sc += 140;
          else if (c.kind === "artillery") sc += 120;
          else if (c.kind === "mbt") sc += (hpEst <= 70 ? 110 : 75);
          else if (c.kind === "apc") sc += 80;
          else if (c.kind === "drone") sc += (enemyHasMissileKnown ? 95 : 55);
          else if (c.kind === "scout") sc += 60;
          if (sc > bestMSc) { bestMSc = sc; missileFocusId = c.id; }
        }
      }

      // Helper: find cover standoff position behind buildings/ridges/open ground
      function findStandoffCover(u, threatX, threatY, prefMinT, prefMaxT, preferLOS) {
        const awayAng = angleTo(threatX, threatY, u.x, u.y);
        let bestPt = null, bestSc = -1e9;
        const stepTiles = 8;
        for (let k = 0; k < 12; k++) {
          const ang = angNorm(awayAng + (k - 6) * 280);
          const cx = fxClamp(Math.round(u.x + fxMul(stepTiles * FP, fxCos(ang))), 3 * FP, (W - 3) * FP);
          const cy = fxClamp(Math.round(u.y + fxMul(stepTiles * FP, fxSin(ang))), 3 * FP, (H - 3) * FP);
          const tx = cx >> FP_SHIFT, ty = cy >> FP_SHIFT;
          if (!passableTile(tx, ty)) continue;
          if (terrain[ty * W + tx] === 1) continue;
          const dt = dist(cx, cy, threatX, threatY) / FP;
          const midT = (prefMinT + prefMaxT) * 0.5;
          let sc = -Math.abs(dt - midT) * 4.5;
          if (dt < prefMinT) sc -= (prefMinT - dt) * 16;
          if (dt > prefMaxT) sc -= (dt - prefMaxT) * 10;
          const hasVis = hasLOS(threatX, threatY, 6, cx, cy, 5, 32 * FP, smokes, false);
          if (preferLOS) {
            if (hasVis) sc += 30;
          } else {
            if (!hasVis) sc += 55;
          }
          const edgeDist = Math.min(tx, ty, W - 1 - tx, H - 1 - ty);
          if (edgeDist < 6) sc -= (6 - edgeDist) * 12;
          sc -= (dist(cx, cy, mySpawn[0], mySpawn[1]) / FP) * 0.22;
          sc -= wallAdj[ty * W + tx] * 6;
          if (sc > bestSc) { bestSc = sc; bestPt = [cx, cy]; }
        }
        return bestPt || clampOpenPassable(mySpawn[0], mySpawn[1], 4);
      }

      let astarBudget = 1; // cap localAStar calls per tick for QuickJS speed safety

      // 8. Priority-ordered unit processing
      const orderedUnits = aliveOwn.slice().sort((a, b) => {
        const aAnc = a.id === centreAnchorId ? 0 : 1;
        const bAnc = b.id === centreAnchorId ? 0 : 1;
        if (aAnc !== bAnc) return aAnc - bAnc;
        const da = centreObj ? dist(a.x, a.y, centreObj.x, centreObj.y) : 0;
        const db = centreObj ? dist(b.x, b.y, centreObj.x, centreObj.y) : 0;
        return da - db;
      });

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
      const orders = [];
      const spawnAxisToEnemy = angleTo(mySpawn[0], mySpawn[1], enemySpawn[0], enemySpawn[1]);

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
        let liveGroundEnemiesInFight = 0;

        for (let ci = 0; ci < contacts.length; ci++) {
          const c = contacts[ci];
          const cs = rules.units[c.kind];
          const d = dist(u.x, u.y, c.x, c.y);
          const canHurt = cs.gun.mode !== "none" || !!cs.secondary;
          if (canHurt && d < nearestThreatD) { nearestThreatD = d; nearestThreat = c; }
          if (!cs.air && canHurt && d < 32 * FP) liveGroundEnemiesInFight++;

          if (spec.gun.mode === "direct" && !spec.gun.lockTicks) {
            if (cs.air && !spec.gun.antiAir) continue;
            const memE = enemyMem.get(c.id);
            const aimPt = predictTarget(u, spec.gun.shellSpeed, c, memE);
            const expDmg = expectedDamage(spec.gun.damage, c, u.x, u.y);
            const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
            const hpUpper = Math.min(cs.hp, hpEst + ((cs.hp + 15) >> 4));
            const comm = committedDmg.get(c.id) || 0;
            const effHpUpper = hpUpper - comm;
            const effHp = hpEst - comm;

            let ts = expDmg * 2.5 - (d / FP) * 0.65;
            if (effHpUpper <= 0) ts -= 280;
            else {
              if (c.id === focusTargetId) ts += (effHp <= 85 ? 230 : 175);
              if (effHpUpper <= expDmg) ts += 185;
              else if (effHp <= expDmg * 2) ts += 65;
            }
            if (c.kind === "missile") ts += (hpEst <= 50 ? 120 : 65);
            else if (c.kind === "artillery") ts += 50;
            else if (c.kind === "mbt") ts += (expDmg >= 20 ? 35 : 15);
            else if (c.kind === "apc") ts += 28;
            else if (c.kind === "engineer") ts += 28;
            else if (c.kind === "scout") ts += 24;

            const chk = checkDirectBallistics(u, spec, spec.gun, aimPt[0], aimPt[1], c, aliveOwn, 0);
            if (chk.ok) {
              if (ts > bestShootScore) { bestShootScore = ts; bestShoot = { c, aimPt, chk, expDmg, hpEst, d }; }
            } else if ((chk.reason === "ff" || chk.reason === "terrain") && d <= (chk.maxCenterR || spec.gun.maxRange) * 1.05) {
              if (ts > bestBlockedScore) { bestBlockedScore = ts; bestBlocked = { c, aimPt, chk, expDmg, hpEst, d }; }
            }
          }
        }

        // Nearest remembered ground enemy + SMOKE BLIND-FIRE candidate
        let nearestMem = null, nearestMemD = Infinity;
        let smokeBlindTarget = null, smokeBlindScore = -1e9;
        for (const m of enemyMem.values()) {
          if (rules.units[m.kind].air) continue;
          const d = dist(u.x, u.y, m.x, m.y);
          if (d < nearestMemD) { nearestMemD = d; nearestMem = m; }
          if (!bestShoot && smokes.length > 0 && !m.live && (tick - m.lastSeen) <= 225 && (m.blindShots || 0) < 8 && (u.ammo > 2 || m.hpEst <= 80)) {
            if (d <= spec.gun.maxRange * 1.02 && d > 1.5 * FP) {
              if (isSmokeBlockedOnly(u.x, u.y, spec.eyeHeight, m.x, m.y, rules.units[m.kind].eyeHeight >> 1, spec.gun.maxRange * 1.1, smokes)) {
                const chkB = checkDirectBallistics(u, spec, spec.gun, m.x, m.y, m, aliveOwn, 0.20 * FP);
                if (chkB.ok) {
                  const scB = 120 - (tick - m.lastSeen) * 0.45 - (d / FP) * 0.7 + (m.kind === "mbt" ? 30 : 15) + (m.hpEst <= 75 ? 35 : 0);
                  if (scB > smokeBlindScore) { smokeBlindScore = scB; smokeBlindTarget = { m, aimPt: [m.x, m.y], d }; }
                }
              }
            }
          }
        }

        // ---------- B. Incoming Artillery Evasion ----------
        let evadeGoal = null;
        for (let ii = 0; ii < incoming.length; ii++) {
          const inc = incoming[ii];
          const dInc = dist(u.x, u.y, inc.x, inc.y);
          if (dInc < 4.8 * FP) {
            const awayAng = angleTo(inc.x, inc.y, u.x, u.y);
            const cands = [awayAng, angNorm(awayAng + 1024), angNorm(awayAng - 1024)];
            let bestAng = awayAng, bSc = -1e9;
            for (const a of cands) {
              const gx = u.x + fxMul(6 * FP, fxCos(a)), gy = u.y + fxMul(6 * FP, fxSin(a));
              if (!passableTile(gx >> FP_SHIFT, gy >> FP_SHIFT)) continue;
              const sc = -Math.abs(angDiff(u.heading, a)) + (a === awayAng ? 250 : 0);
              if (sc > bSc) { bSc = sc; bestAng = a; }
            }
            evadeGoal = clampPassable(u.x + fxMul(7 * FP, fxCos(bestAng)), u.y + fxMul(7 * FP, fxSin(bestAng)), 4);
            break;
          }
        }

        // ---------- B2. Non-MBT Combined-Arms Brains (v9) ----------
        if (u.kind === "drone") {
          const dIdx = myDrones.indexOf(u);
          let gx, gy;
          let dangerAA = null, dangerAAD = Infinity;
          for (let ai = 0; ai < enemyAAThreats.length; ai++) {
            const e = enemyAAThreats[ai];
            const de = dist(u.x, u.y, e.x, e.y);
            const safeR = e.kind === "scout" ? 23.5 * FP : (e.kind === "apc" ? 19.5 * FP : (e.kind === "missile" ? 0 : 12.5 * FP));
            if (safeR > 0 && de < safeR && de < dangerAAD) { dangerAAD = de; dangerAA = e; }
          }
          let dangerMis = null, dangerMisD = Infinity;
          if (enemyHasMissileKnown && enemyHasAir) {
            for (const m of enemyMem.values()) {
              if (m.kind !== "missile") continue;
              const dm = dist(u.x, u.y, m.x, m.y);
              if (dm < 40.5 * FP && dm < dangerMisD) { dangerMisD = dm; dangerMis = m; }
            }
          }
          const knownGround = [];
          for (const m of enemyMem.values()) {
            if (!rules.units[m.kind].air && (m.live || tick - m.lastSeen < 360)) knownGround.push(m);
          }
          knownGround.sort((a, b) => {
            const pa = (a.kind === "missile" || a.kind === "artillery") ? 0 : 1;
            const pb = (b.kind === "missile" || b.kind === "artillery") ? 0 : 1;
            if (pa !== pb) return pa - pb;
            return (b.live ? 1 : 0) - (a.live ? 1 : 0);
          });

          if (dangerAA) {
            const away = angleTo(dangerAA.x, dangerAA.y, u.x, u.y);
            const tangent = angNorm(away + (dIdx % 2 === 0 ? 520 : -520));
            const desiredR = dangerAA.kind === "scout" ? 27.5 * FP : 23.5 * FP;
            gx = fxClamp(Math.round(dangerAA.x + fxMul(desiredR, fxCos(tangent))), 4 * FP, (W - 4) * FP);
            gy = fxClamp(Math.round(dangerAA.y + fxMul(desiredR, fxSin(tangent))), 4 * FP, (H - 4) * FP);
          } else if (knownGround.length > 0) {
            const tgt = knownGround[dIdx % knownGround.length];
            const standR = enemyHasScoutOrApc ? 29.5 * FP : 25.5 * FP;
            const homeAng = angleTo(tgt.x, tgt.y, mySpawn[0], mySpawn[1]);
            const orbitOff = (dIdx % 2 === 0 ? 480 : -480) + Math.round(Math.sin(tick * 0.018 + dIdx * 2) * 320);
            const a = angNorm(homeAng + orbitOff);
            gx = fxClamp(Math.round(tgt.x + fxMul(standR, fxCos(a))), 5 * FP, (W - 5) * FP);
            gy = fxClamp(Math.round(tgt.y + fxMul(standR, fxSin(a))), 5 * FP, (H - 5) * FP);
            if (dangerMis && tgt.kind !== "missile" && dist(gx, gy, dangerMis.x, dangerMis.y) < 39 * FP) {
              const awayM = angleTo(dangerMis.x, dangerMis.y, gx, gy);
              gx = fxClamp(Math.round(dangerMis.x + fxMul(41.5 * FP, fxCos(awayM))), 5 * FP, (W - 5) * FP);
              gy = fxClamp(Math.round(dangerMis.y + fxMul(41.5 * FP, fxSin(awayM))), 5 * FP, (H - 5) * FP);
            }
          } else {
            const sweepPts = [];
            if (centreObj) sweepPts.push([centreObj.x, centreObj.y]);
            if (farObj) sweepPts.push([farObj.x, farObj.y]);
            sweepPts.push([Math.round(enemySpawn[0] * 0.72 + mySpawn[0] * 0.28), Math.round(enemySpawn[1] * 0.72 + mySpawn[1] * 0.28)]);
            if (nearObj) sweepPts.push([nearObj.x, nearObj.y]);
            const phase = Math.floor(tick / 180);
            const pt = sweepPts[(phase + dIdx) % sweepPts.length] || enemySpawn;
            const swA = angNorm((tick * 12 + dIdx * 2048) & MASK);
            gx = fxClamp(Math.round(pt[0] + fxMul(12 * FP, fxCos(swA))), 6 * FP, (W - 6) * FP);
            gy = fxClamp(Math.round(pt[1] + fxMul(12 * FP, fxSin(swA))), 6 * FP, (H - 6) * FP);
          }

          for (let od = 0; od < myDrones.length; od++) {
            const other = myDrones[od];
            if (other.id === u.id) continue;
            const dd = dist(u.x, u.y, other.x, other.y);
            if (dd < 4 * FP && dd > 1) {
              gx += Math.round(((u.x - other.x) / dd) * 5 * FP);
              gy += Math.round(((u.y - other.y) / dd) * 5 * FP);
            }
          }
          const wantAng = angleTo(u.x, u.y, gx, gy);
          const diff = angDiff(u.heading, wantAng);
          if (o.canMove) {
            order.steer = fxClamp(Math.round((diff / Math.max(1, spec.turnRate)) * FP), -FP, FP);
            order.throttle = Math.abs(diff) > 1000 ? Math.round(FP * 0.3) : FP;
          }
          const finalStepD = o.canMove ? simulateStep(u, spec, order.throttle ?? 0, order.steer ?? 0) : { nx: u.x, ny: u.y, nh: u.heading, ns: 0 };
          plannedPos.set(u.id, { x1: finalStepD.nx, y1: finalStepD.ny, radius: spec.radius, air: true });
          orders.push(order);
          continue;
        }

        if (u.kind === "missile") {
          const mIdx = myMissiles.indexOf(u);
          const mMinR = spec.gun.minRange;
          const mMaxR = spec.gun.maxRange;
          const lockNeed = spec.gun.lockTicks;

          let lockTgt = null;
          if (u.ammo > 0) {
            if (u.lockTarget && u.lockTicks >= 14) {
              const curC = contacts.find(c => c.id === u.lockTarget);
              if (curC) {
                const dc = dist(u.x, u.y, curC.x, curC.y);
                if (dc >= mMinR && dc <= mMaxR - 0.5 * FP) lockTgt = curC;
              }
            }
            if (!lockTgt && missileFocusId) {
              const fc = contacts.find(c => c.id === missileFocusId);
              if (fc) {
                const df = dist(u.x, u.y, fc.x, fc.y);
                if (df >= mMinR && df <= mMaxR - 0.5 * FP) lockTgt = fc;
              }
            }
            if (!lockTgt) {
              let bestSc = -1e9;
              for (let ci = 0; ci < contacts.length; ci++) {
                const c = contacts[ci];
                const dc = dist(u.x, u.y, c.x, c.y);
                if (dc < mMinR || dc > mMaxR - 0.5 * FP) continue;
                const cs = rules.units[c.kind];
                const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
                let sc = 100 - hpEst * 0.5 - (dc / FP) * 0.5;
                if (u.lockTarget === c.id) sc += 80 + u.lockTicks * 3;
                if (c.kind === "missile") sc += 120;
                else if (c.kind === "artillery") sc += 100;
                else if (c.kind === "mbt") sc += 65;
                else if (c.kind === "drone") sc += 50;
                if (sc > bestSc) { bestSc = sc; lockTgt = c; }
              }
            }
          }

          if (lockTgt) {
            order.target = lockTgt.id;
            const dLock = dist(u.x, u.y, lockTgt.x, lockTgt.y);
            const willLock = (u.lockTarget === lockTgt.id) && (u.lockTicks >= lockNeed - 1);
            if (willLock && u.reload === 0 && u.ammo > 0 && dLock >= mMinR + 0.6 * FP && dLock <= mMaxR - 1.0 * FP) {
              order.fire = true;
            }
          }

          let mGoal = null, mField = null, mHalt = false;
          let nearGroundT = null, nearGroundD = Infinity;
          for (const c of contacts) {
            if (rules.units[c.kind].air) continue;
            const dc = dist(u.x, u.y, c.x, c.y);
            if (dc < nearGroundD) { nearGroundD = dc; nearGroundT = c; }
          }
          if (!nearGroundT) {
            for (const m of enemyMem.values()) {
              if (rules.units[m.kind].air || tick - m.lastSeen > 260) continue;
              const dm = dist(u.x, u.y, m.x, m.y);
              if (dm < nearGroundD) { nearGroundD = dm; nearGroundT = m; }
            }
          }

          if (u.ammo === 0) st.resupplying = true;
          if (st.resupplying) {
            const wantRounds = (ticksLeft < 900 || myMissiles.length === 1) ? 3 : 5;
            if (u.ammo >= wantRounds) st.resupplying = false;
          }

          // Split-flank sanctuary anchors (45-60t apart so enemy MBTs cannot catch both missiles!)
          const splitSign = (mIdx % 2 === 0) ? -1 : 1;
          const mapMidX = (W >> 1) * FP, mapMidY = (H >> 1) * FP;
          const axisToEn = angleTo(mySpawn[0], mySpawn[1], enemySpawn[0], enemySpawn[1]);
          const perpAng = angNorm(axisToEn + splitSign * 1024);
          const backFlankRawX = fxClamp(Math.round(mySpawn[0] + fxMul(26 * FP, fxCos(perpAng)) - fxMul(6 * FP, fxCos(axisToEn))), 6 * FP, (W - 6) * FP);
          const backFlankRawY = fxClamp(Math.round(mySpawn[1] + fxMul(26 * FP, fxSin(perpAng)) - fxMul(6 * FP, fxSin(axisToEn))), 6 * FP, (H - 6) * FP);
          const deepBackRawX = fxClamp(Math.round(mySpawn[0] - fxMul(16 * FP, fxCos(axisToEn)) + fxMul(12 * FP, fxCos(perpAng))), 5 * FP, (W - 5) * FP);
          const deepBackRawY = fxClamp(Math.round(mySpawn[1] - fxMul(16 * FP, fxSin(axisToEn)) + fxMul(12 * FP, fxSin(perpAng))), 5 * FP, (H - 5) * FP);
          const oppFlankRawX = fxClamp(Math.round(mapMidX + fxMul(34 * FP, fxCos(perpAng)) - fxMul(12 * FP, fxCos(axisToEn))), 6 * FP, (W - 6) * FP);
          const oppFlankRawY = fxClamp(Math.round(mapMidY + fxMul(34 * FP, fxSin(perpAng)) - fxMul(12 * FP, fxSin(axisToEn))), 6 * FP, (H - 6) * FP);

          const sanctuaries = [
            clampOpenPassable(backFlankRawX, backFlankRawY, 6),
            clampOpenPassable(deepBackRawX, deepBackRawY, 6),
            clampOpenPassable(oppFlankRawX, oppFlankRawY, 6),
            mySpawn,
          ];
          if (nearObj) sanctuaries.push([nearObj.x, nearObj.y]);
          if (farObj) sanctuaries.push([farObj.x, farObj.y]);
          if (centreObj) {
            const cToMe = angleTo(centreObj.x, centreObj.y, mySpawn[0], mySpawn[1]);
            for (const off of [0, splitSign * 512, splitSign * 920, -splitSign * 512]) {
              const ca = angNorm(cToMe + off);
              const rx = fxClamp(Math.round(centreObj.x + fxMul(33.5 * FP, fxCos(ca))), 5 * FP, (W - 5) * FP);
              const ry = fxClamp(Math.round(centreObj.y + fxMul(33.5 * FP, fxSin(ca))), 5 * FP, (H - 5) * FP);
              sanctuaries.push(clampOpenPassable(rx, ry, 5));
            }
          }

          // Pick best sanctuary when kiting: maximize distance from nearest enemy ground threat while staying <= 38.5t of a target & separated from ally missile!
          const pickBestSanctuary = (threat) => {
            let bPt = mySpawn, bSc = -1e9;
            for (let si = 0; si < sanctuaries.length; si++) {
              const sp = sanctuaries[si];
              const dt = dist(sp[0], sp[1], threat.x, threat.y) / FP;
              let sc = 120 - Math.abs(dt - 33.5) * 6.0;
              if (dt < 25) sc -= (25 - dt) * 20;
              if (dt > 37.8) sc -= (dt - 37.8) * 26;
              // Prefer cover (no direct LOS from threat!)
              if (!hasLOS(threat.x, threat.y, 6, sp[0], sp[1], 5, 33 * FP, smokes, false)) sc += 45;
              // Stay far from sibling missile so enemy cannot kill both!
              for (let om = 0; om < myMissiles.length; om++) {
                if (myMissiles[om].id === u.id) continue;
                const dm = dist(sp[0], sp[1], myMissiles[om].x, myMissiles[om].y) / FP;
                if (dm < 26) sc -= (26 - dm) * 4.5;
              }
              // Penalize walking THROUGH the threat to reach sanctuary
              const angToSp = angleTo(u.x, u.y, sp[0], sp[1]);
              const angToTh = angleTo(u.x, u.y, threat.x, threat.y);
              if (Math.abs(angDiff(angToSp, angToTh)) < 680) sc -= 120;
              sc -= (dist(u.x, u.y, sp[0], sp[1]) / FP) * 0.45;
              if (sc > bSc) { bSc = sc; bPt = sp; }
            }
            return bPt;
          };

          if (evadeGoal) {
            mGoal = evadeGoal;
          } else if (st.resupplying) {
            const resR = (rules.resupply?.radius ?? 3 * FP) * 0.72;
            if (dist(u.x, u.y, mySpawn[0], mySpawn[1]) <= resR) mHalt = true;
            else { mGoal = mySpawn; mField = mySpawnField; }
          } else if (nearGroundT && nearGroundD < 25.5 * FP) {
            // Active perimeter split-flank kiting! Never let MBTs close inside 27t!
            mGoal = pickBestSanctuary(nearGroundT);
          } else if (nearObj && mIdx === (myMissiles.length > 1 ? 1 : 0) && (!nearGroundT || dist(nearObj.x, nearObj.y, nearGroundT.x, nearGroundT.y) > 27 * FP) && (!myScouts.length && !myApcs.length || myOnObj[nearFlankIdx] === 0)) {
            const dObj = dist(u.x, u.y, nearObj.x, nearObj.y);
            if (dObj > nearObj.radius * 0.65) { mGoal = [nearObj.x, nearObj.y]; mField = objMeta[nearFlankIdx]?.field; }
            else mHalt = true;
          } else if (lockTgt) {
            const dT = dist(u.x, u.y, lockTgt.x, lockTgt.y);
            if (dT > 37.5 * FP) { mGoal = [lockTgt.x, lockTgt.y]; }
            else if (dT < 25 * FP && !rules.units[lockTgt.kind].air) { mGoal = pickBestSanctuary(lockTgt); }
            else if (hasLOS(lockTgt.x, lockTgt.y, 6, u.x, u.y, 5, 31 * FP, smokes, false) && !rules.units[lockTgt.kind].air) {
              mGoal = findStandoffCover(u, lockTgt.x, lockTgt.y, 29, 37, false);
            } else {
              mHalt = true;
            }
          } else {
            // Pre-split to our flank sanctuary early!
            const homeSanc = mIdx === 1 && nearObj ? [nearObj.x, nearObj.y] : sanctuaries[0];
            if (nearestMem && dist(u.x, u.y, nearestMem.x, nearestMem.y) > 36.5 * FP) {
              mGoal = [nearestMem.x, nearestMem.y];
            } else if (dist(u.x, u.y, homeSanc[0], homeSanc[1]) > 5 * FP) {
              mGoal = homeSanc;
            } else {
              mHalt = true;
            }
          }

          if (o.canMove && !isStunned) {
            if (mHalt || !mGoal) {
              order.throttle = 0; order.steer = 0;
            } else {
              const allowA = astarBudget > 0;
              if (allowA) astarBudget--;
              const wp = getNavWaypoint(u, mGoal[0], mGoal[1], mField, tick, allowA);
              const drv = computeDrive(u, spec, wp[0], wp[1], aliveOwn, contacts, false, false, undefined, plannedPos, (mIdx & 1) ? 1 : -1, st.stuck >= 4 || st.noProg >= 25);
              order.steer = drv.steer;
              order.throttle = drv.throttle;
            }
          }
          const finalStepM = o.canMove && !isStunned ? simulateStep(u, spec, order.throttle ?? 0, order.steer ?? 0) : { nx: u.x, ny: u.y, nh: u.heading, ns: 0 };
          plannedPos.set(u.id, { x1: finalStepM.nx, y1: finalStepM.ny, radius: spec.radius, air: false });
          orders.push(order);
          continue;
        }

        if (u.kind === "scout") {
          const sIdx = myScouts.indexOf(u);
          // 1. Target evaluation: PRIORITIZE ENEMY DRONES (2 shots = 1.0s kill!) and soft targets!
          let sShoot = null;
          let nearDrone = null, nearDroneD = Infinity;
          for (let ci = 0; ci < contacts.length; ci++) {
            const c = contacts[ci];
            if (!rules.units[c.kind].air) continue;
            const dc = dist(u.x, u.y, c.x, c.y);
            if (dc < nearDroneD) { nearDroneD = dc; nearDrone = c; }
            if (dc <= spec.gun.maxRange * 1.02) {
              const aimPt = predictTarget(u, spec.gun.shellSpeed, c, enemyMem.get(c.id));
              const chk = checkDirectBallistics(u, spec, spec.gun, aimPt[0], aimPt[1], c, aliveOwn, 0);
              if (chk.ok) {
                sShoot = { c, aimPt, chk, expDmg: spec.gun.damage * 2, hpEst: Math.max(1, Math.round((c.hpFrac / FP) * rules.units[c.kind].hp)), d: dc };
                break;
              }
            }
          }
          // Only take ground shots on non-MBT targets OR rear-exposed/low-HP MBT!
          if (!sShoot && bestShoot) {
            const bc = bestShoot.c;
            if (bc.kind !== "mbt" || bestShoot.expDmg >= 4 || bestShoot.hpEst <= 45 || mbts.length === 0) {
              sShoot = bestShoot;
            }
          }

          // 2. Threat & opportunity scanning
          let nearHeavy = null, nearHeavyD = Infinity;
          for (const c of contacts) {
            if (c.kind === "mbt" || c.kind === "apc") {
              const dc = dist(u.x, u.y, c.x, c.y);
              if (dc < nearHeavyD) { nearHeavyD = dc; nearHeavy = c; }
            }
          }
          if (!nearHeavy) {
            for (const m of enemyMem.values()) {
              if ((m.kind === "mbt" || m.kind === "apc") && tick - m.lastSeen < 90) {
                const dm = dist(u.x, u.y, m.x, m.y);
                if (dm < nearHeavyD) { nearHeavyD = dm; nearHeavy = m; }
              }
            }
          }
          let nearSoft = null, nearSoftD = Infinity;
          for (const c of contacts) {
            if (c.kind === "missile" || c.kind === "artillery") {
              const dc = dist(u.x, u.y, c.x, c.y);
              if (dc < nearSoftD) { nearSoftD = dc; nearSoft = c; }
            }
          }

          let sGoal = null, sField = null, sHalt = false;
          // Invisible-spotter safe distance vs MBT: 22.5t (> MBT's 20t sensor, < Scout's 30t sensor!)
          const nearHeavyHp = nearHeavy ? Math.round(((nearHeavy.hpFrac ?? FP) / FP) * rules.units[nearHeavy.kind].hp) : 999;
          const finishLowHeavy = nearHeavy && (nearHeavyHp <= 45 || (mbts.length === 0 && nearHeavyHp <= 65 && myScouts.length >= 2));
          const heavySafeDist = finishLowHeavy ? 10.0 * FP : ((nearHeavy && nearHeavy.kind === "mbt") ? 22.5 * FP : 16.5 * FP);

          if (evadeGoal) {
            sGoal = evadeGoal;
          } else if (u.hp <= 24 && mbts.length > 0 && nearHeavy && nearHeavyD < 26 * FP) {
            sGoal = findStandoffCover(u, nearHeavy.x, nearHeavy.y, 26, 32, false);
          } else if (nearHeavy && !finishLowHeavy && (nearHeavyD < 19.5 * FP || (nearHeavyD < heavySafeDist && (!nearDrone || nearDroneD > 16 * FP)))) {
            // Stay INVISIBLE to enemy MBT (>21t) while keeping it spotted (<29t) for our 2xMBT!
            sGoal = findStandoffCover(u, nearHeavy.x, nearHeavy.y, 23.5, 28.5, true);
          } else if (finishLowHeavy) {
            // Pincer-flank wounded MBT from opposite sides (sIdx 0 left, sIdx 1 right) to hit side/rear armor (6-8 dmg/s)!
            const hAng = nearHeavy.heading ?? angleTo(nearHeavy.x, nearHeavy.y, u.x, u.y);
            const flankOff = (sIdx % 2 === 0) ? 1400 : -1400;
            const fa = angNorm(hAng + flankOff);
            const fx = fxClamp(Math.round(nearHeavy.x + fxMul(10.5 * FP, fxCos(fa))), 3 * FP, (W - 3) * FP);
            const fy = fxClamp(Math.round(nearHeavy.y + fxMul(10.5 * FP, fxSin(fa))), 3 * FP, (H - 3) * FP);
            if (nearHeavyD < 14.5 * FP && sShoot && sShoot.expDmg >= 4 && u.reload <= 2) sHalt = true;
            else sGoal = clampOpenPassable(fx, fy, 3);
          } else if (nearDrone && nearDroneD < 38 * FP) {
            // Ruthless Drone Extermination!
            const dMem = enemyMem.get(nearDrone.id);
            const leadX = nearDrone.x + (dMem ? Math.round(dMem.vx * 14) : 0);
            const leadY = nearDrone.y + (dMem ? Math.round(dMem.vy * 14) : 0);
            if (sShoot && sShoot.c.id === nearDrone.id && nearDroneD < 16.0 * FP && u.reload <= 3) {
              sHalt = true; // 0 move dispersion!
            } else {
              sGoal = clampOpenPassable(leadX, leadY, 4);
            }
          } else if (nearSoft && (!nearHeavy || dist(nearSoft.x, nearSoft.y, nearHeavy.x, nearHeavy.y) > 23 * FP)) {
            // Dive INSIDE missile's 6t minRange (3.5t) so it literally cannot shoot us!
            if (nearSoft.kind === "missile" && nearSoftD > 4.2 * FP) {
              sGoal = [nearSoft.x, nearSoft.y];
            } else if (nearSoftD < 13 * FP && sShoot && u.reload <= 2) {
              sHalt = true;
            } else {
              sGoal = [nearSoft.x, nearSoft.y];
            }
          } else if (nearObj && sIdx === 0 && (doubleFlankMatch || (tick < 420 && nearObj.owner !== side && !enemyHasAir) || (mbts.length > 0 && enIncome <= myIncome && !enemyHasAir && !enemyHasMissileKnown)) && (!nearHeavy || dist(nearObj.x, nearObj.y, nearHeavy.x, nearHeavy.y) > 21 * FP)) {
            // Scout 0: cap & hold nearFlank on w2+w2 maps or before centre opens; on w1+w1 maps join the fight if enemy holds centre!
            if (dist(u.x, u.y, nearObj.x, nearObj.y) > nearObj.radius * 0.55) {
              sGoal = [nearObj.x, nearObj.y]; sField = objMeta[nearFlankIdx]?.field;
            } else sHalt = true;
          } else if (farObj && sIdx === 1 && (doubleFlankMatch || mbts.length > 0 || enIncome <= myIncome) && (!nearHeavy || dist(farObj.x, farObj.y, nearHeavy.x, nearHeavy.y) > 21 * FP)) {
            // Scout 1: wide-flank arc AROUND centreObj so we never eat MBT shots on the way to farObj!
            const dFar = dist(u.x, u.y, farObj.x, farObj.y);
            if (dFar > farObj.radius * 0.55) {
              const distToC = centreObj ? dist(u.x, u.y, centreObj.x, centreObj.y) : 99 * FP;
              const farToC = centreObj ? dist(farObj.x, farObj.y, centreObj.x, centreObj.y) : 99 * FP;
              // If still on our side and far from farObj, arc out via a flank waypoint on farObj's side of our spawn
              if (centreObj && dFar > 22 * FP && dist(u.x, u.y, mySpawn[0], mySpawn[1]) < dist(farObj.x, farObj.y, mySpawn[0], mySpawn[1]) * 0.65) {
                const arcX = Math.round(mySpawn[0] * 0.45 + farObj.x * 0.55 + (farObj.x - centreObj.x) * 0.35);
                const arcY = Math.round(mySpawn[1] * 0.45 + farObj.y * 0.55 + (farObj.y - centreObj.y) * 0.35);
                const arcPt = clampOpenPassable(arcX, arcY, 5);
                if (dist(u.x, u.y, arcPt[0], arcPt[1]) > 7 * FP) {
                  sGoal = arcPt; sField = null;
                } else {
                  sGoal = [farObj.x, farObj.y]; sField = objMeta[farFlankIdx]?.field;
                }
              } else {
                sGoal = [farObj.x, farObj.y]; sField = objMeta[farFlankIdx]?.field;
              }
            } else sHalt = true;
          } else if (nearHeavy && mbtOutnumbered) {
            // Dedicated INVISIBLE SPOTTER for our 2xMBT vs 3xMBT! Hold 24-28t with LOS!
            if (nearHeavyD > 28.5 * FP) sGoal = [nearHeavy.x, nearHeavy.y];
            else if (nearHeavyD < 23.0 * FP) sGoal = findStandoffCover(u, nearHeavy.x, nearHeavy.y, 24.5, 28.5, true);
            else sHalt = true;
          } else if (centreObj && centreOpen && myOnObj[centreIdx] === 0 && (!nearHeavy || dist(centreObj.x, centreObj.y, nearHeavy.x, nearHeavy.y) > 21 * FP)) {
            sGoal = [centreObj.x, centreObj.y]; sField = objMeta[centreIdx]?.field;
          } else if (nearestMem) {
            const dM = dist(u.x, u.y, nearestMem.x, nearestMem.y);
            const wantMax = nearestMem.kind === "mbt" ? 28.0 * FP : 24.0 * FP;
            const wantMin = nearestMem.kind === "mbt" ? 23.0 * FP : 16.0 * FP;
            if (dM > wantMax) sGoal = [nearestMem.x, nearestMem.y];
            else if (dM < wantMin && nearestMem.kind === "mbt") sGoal = findStandoffCover(u, nearestMem.x, nearestMem.y, 24, 28, true);
            else sHalt = true;
          } else {
            const rObj = sIdx === 0 ? (centreObj || nearObj) : (farObj || centreObj);
            if (rObj) { sGoal = [rObj.x, rObj.y]; sField = rObj === centreObj ? objMeta[centreIdx]?.field : objMeta[farFlankIdx]?.field; }
            else { sGoal = enemySpawn; sField = enemySpawnField; }
          }

          if (o.canMove && !isStunned) {
            if (sHalt || !sGoal) {
              order.throttle = 0;
              if (sShoot) {
                const wantA = angleTo(u.x, u.y, sShoot.aimPt[0], sShoot.aimPt[1]);
                order.steer = fxClamp(Math.round((angDiff(u.heading, wantA) / Math.max(1, spec.turnRate)) * FP), -FP, FP);
              } else order.steer = 0;
            } else {
              const allowA = astarBudget > 0;
              if (allowA) astarBudget--;
              const wp = getNavWaypoint(u, sGoal[0], sGoal[1], sField, tick, allowA);
              const drv = computeDrive(u, spec, wp[0], wp[1], aliveOwn, contacts, false, false, undefined, plannedPos, (sIdx & 1) ? 1 : -1, st.stuck >= 4 || st.noProg >= 25);
              order.steer = drv.steer;
              order.throttle = drv.throttle;
            }
          }
          if (sShoot) {
            const ax = Math.round(sShoot.aimPt[0]), ay = Math.round(sShoot.aimPt[1]);
            order.aimAt = [ax, ay];
            const wantAng = angleTo(u.x, u.y, ax, ay);
            const aimErr = Math.abs(angDiff(angNorm(u.turret + fxClamp(angDiff(u.turret, wantAng), -spec.turretRate, spec.turretRate)), wantAng));
            if (u.reload === 0 && aimErr <= spec.gun.aimTolerance) {
              order.fire = true;
            }
          }
          const finalStepS = o.canMove && !isStunned ? simulateStep(u, spec, order.throttle ?? 0, order.steer ?? 0) : { nx: u.x, ny: u.y, nh: u.heading, ns: 0 };
          plannedPos.set(u.id, { x1: finalStepS.nx, y1: finalStepS.ny, radius: spec.radius, air: false });
          orders.push(order);
          continue;
        }

        if (u.kind === "apc") {
          const aIdx = myApcs.indexOf(u);
          let aShoot = bestShoot;
          for (const c of contacts) {
            if (!rules.units[c.kind].air) continue;
            const dc = dist(u.x, u.y, c.x, c.y);
            if (dc <= spec.gun.maxRange) {
              const aimPt = predictTarget(u, spec.gun.shellSpeed, c, enemyMem.get(c.id));
              const chk = checkDirectBallistics(u, spec, spec.gun, aimPt[0], aimPt[1], c, aliveOwn, 0);
              if (chk.ok) { aShoot = { c, aimPt, chk, d: dc }; break; }
            }
          }
          let aGoal = null, aField = null, aHalt = false;
          const capObj = (aIdx === 0 && centreObj && (centreOpen || tick > 420)) ? centreObj : (nearObj || centreObj);
          const capIdx = capObj === centreObj ? centreIdx : nearFlankIdx;
          if (evadeGoal) aGoal = evadeGoal;
          else if (capObj && dist(u.x, u.y, capObj.x, capObj.y) > capObj.radius * 0.65) {
            aGoal = [capObj.x, capObj.y]; aField = objMeta[capIdx]?.field;
          } else {
            aHalt = true;
          }
          if (o.canMove && !isStunned) {
            if (aHalt || !aGoal) {
              order.throttle = 0;
              order.steer = aShoot ? fxClamp(Math.round((angDiff(u.heading, angleTo(u.x, u.y, aShoot.aimPt[0], aShoot.aimPt[1])) / Math.max(1, spec.turnRate)) * FP), -FP, FP) : 0;
            } else {
              const wp = getNavWaypoint(u, aGoal[0], aGoal[1], aField, tick, false);
              const drv = computeDrive(u, spec, wp[0], wp[1], aliveOwn, contacts, false, false, undefined, plannedPos, (aIdx & 1) ? 1 : -1, st.stuck >= 4);
              order.steer = drv.steer; order.throttle = drv.throttle;
            }
          }
          if (aShoot) {
            const ax = Math.round(aShoot.aimPt[0]), ay = Math.round(aShoot.aimPt[1]);
            order.aimAt = [ax, ay];
            const wantAng = angleTo(u.x, u.y, ax, ay);
            const aimErr = Math.abs(angDiff(angNorm(u.turret + fxClamp(angDiff(u.turret, wantAng), -spec.turretRate, spec.turretRate)), wantAng));
            if (u.reload === 0 && aimErr <= spec.gun.aimTolerance) order.fire = true;
          }
          const finalStepA = o.canMove && !isStunned ? simulateStep(u, spec, order.throttle ?? 0, order.steer ?? 0) : { nx: u.x, ny: u.y, nh: u.heading, ns: 0 };
          plannedPos.set(u.id, { x1: finalStepA.nx, y1: finalStepA.ny, radius: spec.radius, air: false });
          orders.push(order);
          continue;
        }

        if (u.kind === "artillery") {
          const arIdx = myArtys.indexOf(u);
          const minR = spec.gun.minRange, maxR = spec.gun.maxRange;
          let secTgt = null;
          if (spec.secondary) {
            for (const c of contacts) {
              const dc = dist(u.x, u.y, c.x, c.y);
              if (dc <= spec.secondary.maxRange) { secTgt = c; break; }
            }
          }
          if (secTgt) {
            order.aimAt = [Math.round(secTgt.x), Math.round(secTgt.y)];
            const wantA = angleTo(u.x, u.y, secTgt.x, secTgt.y);
            if (u.reload2 === 0 && Math.abs(angDiff(u.turret, wantA)) <= spec.secondary.aimTolerance) order.fire = true;
          } else if (u.ammo !== 0) {
            let bestAT = null, bestASc = -1e9;
            for (const c of contacts) {
              if (rules.units[c.kind].air) continue;
              const dc = dist(u.x, u.y, c.x, c.y);
              if (dc < minR + FP || dc > maxR - FP) continue;
              const cs = rules.units[c.kind];
              const hpEst = Math.max(1, Math.round((c.hpFrac / FP) * cs.hp));
              let sc = 100 - (Math.abs(c.speed) / FP) * 450 - hpEst * 0.35;
              if (c.kind === "missile" || c.kind === "artillery") sc += 75;
              else if (c.kind === "mbt") sc += 40;
              let nearAlly = false;
              for (const a of aliveGround) { if (dist(a.x, a.y, c.x, c.y) < 4.5 * FP) { nearAlly = true; break; } }
              if (nearAlly) continue;
              if (sc > bestASc) { bestASc = sc; bestAT = c; }
            }
            if (bestAT) {
              const m = enemyMem.get(bestAT.id);
              const dTiles = dist(u.x, u.y, bestAT.x, bestAT.y) / FP;
              const ft = Math.round(40 + dTiles);
              const px = fxClamp(Math.round(bestAT.x + (m ? m.vx * ft * 0.5 : 0)), 2 * FP, (W - 2) * FP);
              const py = fxClamp(Math.round(bestAT.y + (m ? m.vy * ft * 0.5 : 0)), 2 * FP, (H - 2) * FP);
              const pd = dist(u.x, u.y, px, py);
              if (pd >= minR + 0.5 * FP && pd <= maxR - 0.5 * FP) {
                order.aimAt = [px, py];
                if (u.reload === 0) order.fire = [px, py];
              }
            }
          }
          if (u.ammo === 0) st.resupplying = true;
          if (st.resupplying && u.ammo >= 6) st.resupplying = false;
          let arGoal = null, arField = null, arHalt = false;
          if (evadeGoal) arGoal = evadeGoal;
          else if (st.resupplying) {
            if (dist(u.x, u.y, mySpawn[0], mySpawn[1]) <= (rules.resupply?.radius ?? 3 * FP) * 0.72) arHalt = true;
            else { arGoal = mySpawn; arField = mySpawnField; }
          } else if (nearestThreat && !rules.units[nearestThreat.kind].air && nearestThreatD < 26 * FP) {
            arGoal = findStandoffCover(u, nearestThreat.x, nearestThreat.y, 36, 48, false);
          } else {
            const hx = Math.round(mySpawn[0] * 0.72 + (centreObj ? centreObj.x : enemySpawn[0]) * 0.28 + (arIdx === 0 ? -4 * FP : 4 * FP));
            const hy = Math.round(mySpawn[1] * 0.72 + (centreObj ? centreObj.y : enemySpawn[1]) * 0.28);
            const hpPt = clampOpenPassable(hx, hy, 4);
            if (dist(u.x, u.y, hpPt[0], hpPt[1]) > 5 * FP) arGoal = hpPt;
            else arHalt = true;
          }
          if (o.canMove && !isStunned) {
            if (arHalt || !arGoal) { order.throttle = 0; order.steer = 0; }
            else {
              const wp = getNavWaypoint(u, arGoal[0], arGoal[1], arField, tick, false);
              const drv = computeDrive(u, spec, wp[0], wp[1], aliveOwn, contacts, false, false, undefined, plannedPos, (arIdx & 1) ? 1 : -1, st.stuck >= 4);
              order.steer = drv.steer; order.throttle = drv.throttle;
            }
          }
          const finalStepAr = o.canMove && !isStunned ? simulateStep(u, spec, order.throttle ?? 0, order.steer ?? 0) : { nx: u.x, ny: u.y, nh: u.heading, ns: 0 };
          plannedPos.set(u.id, { x1: finalStepAr.nx, y1: finalStepAr.ny, radius: spec.radius, air: false });
          orders.push(order);
          continue;
        }

        // ---------- C. MBT Role & Tactical Movement ----------
        let goal = null, prefField = null;
        let wantHalt = false, wantReverse = false, slowMove = false;

        // Optimal Front-Armor Bisector (INCLUDES unseen missile threat vector so we take 50 dmg instead of 60-66!)
        let faceThreatAng = undefined;
        let fSumX = 0, fSumY = 0;
        for (let ci = 0; ci < contacts.length; ci++) {
          const c = contacts[ci];
          const cs = rules.units[c.kind];
          if (cs.air) continue;
          const gDmg = Math.max(cs.gun.damage || 0, cs.secondary?.damage || 0);
          if (gDmg <= 0) continue;
          const dC = dist(u.x, u.y, c.x, c.y);
          if (dC > 38 * FP) continue;
          const inEnemyRange = dC <= Math.max(cs.gun.maxRange || 0, cs.secondary?.maxRange || 0) + 2 * FP;
          const canShootUs = inEnemyRange && checkDirectBallisticsFrom(c.x, c.y, c.id, cs, cs.gun, u.x, u.y, u, null, 0).ok;
          const w = (gDmg / Math.max(4.0, dC / FP)) * (canShootUs ? 3.0 : 0.45);
          const a = angleTo(u.x, u.y, c.x, c.y);
          fSumX += (fxCos(a) / FP) * w;
          fSumY += (fxSin(a) / FP) * w;
        }
        // Add unseen missile threat weight so front armor stays locked against 70-dmg guided rounds!
        if (missileThreatPt && (inferredEnemyMissile || liveKiteCount > 0)) {
          const mA = angleTo(u.x, u.y, missileThreatPt[0], missileThreatPt[1]);
          const mW = fSumX === 0 && fSumY === 0 ? 10.0 : 3.2;
          fSumX += (fxCos(mA) / FP) * mW;
          fSumY += (fxSin(mA) / FP) * mW;
        }
        if (fSumX !== 0 || fSumY !== 0) faceThreatAng = Math.round((Math.atan2(fSumY, fSumX) / TWO_PI) * FULL) & MASK;
        else if (bestShoot) faceThreatAng = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
        else if (smokeBlindTarget) faceThreatAng = angleTo(u.x, u.y, smokeBlindTarget.m.x, smokeBlindTarget.m.y);
        else if (nearestThreat) faceThreatAng = angleTo(u.x, u.y, nearestThreat.x, nearestThreat.y);
        else if (nearestMem) faceThreatAng = angleTo(u.x, u.y, nearestMem.x, nearestMem.y);

        const underEnemyMbtSight = nearestThreat && nearestThreat.kind === "mbt" && nearestThreatD < 29 * FP;

        const role = mbtRole.get(u.id) || { mode: "centre", obj: centreObj };
        const isCentreAnchor = u.id === centreAnchorId;
        const assignedObj = role.obj;
        const slotWing = cachedSlotWing.has(u.id) ? cachedSlotWing.get(u.id) : st.wing;
        const wing = slotWing !== 0 ? slotWing : ((u.id & 1) ? 1 : -1);

        if (u.ammo === 0 && ticksLeft > 900 && mbts.length > 1 && !isCentreAnchor) st.resupplying = true;
        if (st.resupplying) {
          if (u.ammo >= 8 || ticksLeft < 600 || isCentreAnchor) st.resupplying = false;
          else {
            if (dist(u.x, u.y, mySpawn[0], mySpawn[1]) <= (rules.resupply?.radius ?? 3 * FP) * 0.75) wantHalt = true;
            else { goal = mySpawn; prefField = mySpawnField; }
          }
        }

        // Wreck-Smoke Lock-Breaker: dip into nearby smoke during missile danger window to break 50-tick lock!
        let smokeShelterPt = null;
        if (!evadeGoal && !st.resupplying && !bestShoot && smokes.length > 0 && (u.hp <= 115 || inMissileDangerWindow) && (inferredEnemyMissile || liveKiteCount > 0) && (role.mode !== "assault_kite" || inMissileDangerWindow)) {
          let bestSD = inMissileDangerWindow ? 7.5 * FP : 5.5 * FP;
          for (let si = 0; si < smokes.length; si++) {
            const sm = smokes[si];
            if (sm.until < tick + 25) continue;
            const dSm = dist(u.x, u.y, sm.x, sm.y);
            if (dSm < bestSD && dSm > 1.2 * FP) {
              if (!isCentreAnchor || !centreObj || dist(sm.x, sm.y, centreObj.x, centreObj.y) <= centreObj.radius * 0.85) {
                bestSD = dSm;
                smokeShelterPt = clampPassable(sm.x, sm.y, 2);
              }
            }
          }
        }

        if (evadeGoal) {
          goal = evadeGoal;
        } else if (mbtOutnumbered && nearestThreat && nearestThreat.kind === "mbt" && nearestThreatD < 23.5 * FP && !(u.reload <= 3 && bestShoot)) {
          // Outnumbered 2v3 vs 3xMBT: kite back to 25-29t with front armor locked while our scouts score both flanks!
          goal = findStandoffCover(u, nearestThreat.x, nearestThreat.y, 25.0, 29.0, true);
          wantReverse = true;
        } else if (mbtOutnumbered && bestShoot && bestShoot.c.kind === "mbt" && bestShoot.d >= 22.5 * FP && bestShoot.d <= 29.5 * FP) {
          // Sweet spot: inside our 30t gun range, outside enemy 20t sensor! Halt & snipe!
          wantHalt = true;

        } else if (smokeShelterPt) {
          goal = smokeShelterPt;
          if (faceThreatAng !== undefined && Math.abs(angDiff(angleTo(u.x, u.y, smokeShelterPt[0], smokeShelterPt[1]), angNorm(faceThreatAng + HALF))) < 900) {
            wantReverse = true;
          }
        } else if (!st.resupplying) {
          const inAssigned = assignedObj && dist(u.x, u.y, assignedObj.x, assignedObj.y) <= assignedObj.radius * 0.80;
          const soleOnCentre = role.mode === "centre" && isCentreAnchor && centreObj && myOnObj[centreIdx] <= 1;
          const hasHealthierPeer = mbts.length >= 2 && mbts.some(m => m.id !== u.id && m.hp >= u.hp + 42 && dist(u.x, u.y, m.x, m.y) < 15 * FP);
          const hitTriggeredRelay = tick < st.relayUntil && hasHealthierPeer;
          const damaged = (!isBridge || (!inferredEnemyMissile && !enemyHasAir)) && hasHealthierPeer && (
            hpRatio < (isBridge ? 0.48 : 0.62) || hitTriggeredRelay
          );
          const slotTarget = (role.mode === "centre" && cachedSlots.has(u.id))
            ? cachedSlots.get(u.id)
            : (assignedObj ? [assignedObj.x, assignedObj.y] : null);
          const brakeTicks = Math.ceil(Math.abs(u.speed) / Math.max(1, spec.accel * 2)) + 1;
          const isChasingSoft = bestShoot && (bestShoot.c.kind === "missile" || bestShoot.c.kind === "artillery");
          const aboutToFire = u.reload <= brakeTicks + (isChasingSoft && bestShoot.d < 15 * FP ? 1 : 4);
          // Same-lane healthy peer slot takeover (no cross-swap through choke, only during reload downtime!)
          let relayTakeoverSlot = null;
          if (!damaged && u.hp >= 115 && mbts.length >= 2 && faceThreatAng !== undefined && !isBridge) {
            const fCos = fxCos(faceThreatAng) / FP, fSin = fxSin(faceThreatAng) / FP;
            const sCos = -fSin, sSin = fCos;
            let bestRD = Infinity;
            for (let mi = 0; mi < mbts.length; mi++) {
              const m = mbts[mi];
              if (m.id === u.id || m.hp > u.hp - 42) continue;
              const mst = unitMem.get(m.id);
              if (!mst || tick >= mst.relayUntil || !mst.relaySlot) continue;
              const dm = dist(u.x, u.y, m.x, m.y);
              if (dm > 10 * FP || dm < 2.6 * FP) continue;
              const dxM = (m.x - u.x) / FP, dyM = (m.y - u.y) / FP;
              const fwdProj = dxM * fCos + dyM * fSin;
              const latProj = Math.abs(dxM * sCos + dyM * sSin);
              if (fwdProj > 0.8 && latProj <= 4.5 && dm < bestRD) {
                bestRD = dm;
                relayTakeoverSlot = mst.relaySlot;
              }
            }
          }

          let nearestAlly = null, nearestAllyD = Infinity;
          for (let fi = 0; fi < aliveGround.length; fi++) {
            const f = aliveGround[fi];
            if (f.id === u.id) continue;
            const df = dist(u.x, u.y, f.x, f.y);
            if (df < nearestAllyD) { nearestAllyD = df; nearestAlly = f; }
          }

          // 1. Smart Friendly-Fire Lane Unblock (verified passable + clear LOS, bridge-safe!)
          if (bestBlocked && bestBlocked.chk.reason === "ff" && !bestShoot) {
            const blk = bestBlocked.chk.blocker;
            const toT = angleTo(u.x, u.y, bestBlocked.c.x, bestBlocked.c.y);
            let sideSign = tick < st.ffSideUntil ? st.ffSide : wing;
            if (blk && tick >= st.ffSideUntil) {
              const vx = bestBlocked.c.x - u.x, vy = bestBlocked.c.y - u.y;
              const bx = blk.x - u.x, by = blk.y - u.y;
              sideSign = (vx * by - vy * bx) >= 0 ? -1 : 1;
              st.ffSide = sideSign;
              st.ffSideUntil = tick + 28;
            }
            const trySteps = isBridge
              ? [[1024 * sideSign, 2.4], [1024 * -sideSign, 2.4], [1024 * sideSign, 3.6], [1024 * -sideSign, 3.6], [640 * sideSign, 3.0], [640 * -sideSign, 3.0]]
              : [[(underEnemyMbtSight ? 560 : 820) * sideSign, 4.8], [(underEnemyMbtSight ? 560 : 820) * -sideSign, 4.8], [1024 * sideSign, 3.5], [1024 * -sideSign, 3.5]];
            let bestUnblk = null;
            for (let ti = 0; ti < trySteps.length; ti++) {
              const ang = angNorm(toT + trySteps[ti][0]);
              const rD = trySteps[ti][1] * FP;
              const cx = u.x + fxMul(rD, fxCos(ang));
              const cy = u.y + fxMul(rD, fxSin(ang));
              const tx = cx >> FP_SHIFT, ty = cy >> FP_SHIFT;
              if (!passableTile(tx, ty)) continue;
              if (soleOnCentre && centreObj && dist(cx, cy, centreObj.x, centreObj.y) > centreObj.radius * 0.85) continue;
              const chkU = checkDirectBallisticsFrom(cx, cy, u.id, spec, spec.gun, bestBlocked.c.x, bestBlocked.c.y, bestBlocked.c, aliveOwn, 0.2 * FP);
              if (chkU.ok) { bestUnblk = [cx, cy]; break; }
              if (!bestUnblk) bestUnblk = [cx, cy];
            }
            if (bestUnblk) {
              goal = bestUnblk;
            } else {
              const sideA = angNorm(toT + 880 * sideSign);
              goal = clampPassable(u.x + fxMul(4.5 * FP, fxCos(sideA)), u.y + fxMul(4.5 * FP, fxSin(sideA)), 3);
            }
          }
          // 2. Unseen Blind-Fire Sidestep & Smoke-Flank Counterplay
          else if (tick < st.sidestepUntil && st.sidestepGoal && !bestShoot && role.mode !== "assault_kite") {
            if (dist(u.x, u.y, st.sidestepGoal[0], st.sidestepGoal[1]) > 1.5 * FP) {
              goal = st.sidestepGoal;
            } else {
              st.sidestepUntil = -1;
            }
          }
          else if ((underBlindFire || (tick - globalBlindFireTick < 80 && !globalBlindFireIsMissile)) && !bestShoot && role.mode !== "assault_kite" && !loneMbtHoldCentre) {
            const threatPt = globalBlindFireTarget || (nearestMem ? [nearestMem.x, nearestMem.y] : enemySpawn);
            const toThreat = angleTo(u.x, u.y, threatPt[0], threatPt[1]);
            if (globalBlindFireIsMissile || inferredEnemyMissile) {
              if (soleOnCentre && centreObj) {
                wantHalt = true; // Hold centre facing missile front-on!
              } else {
                goal = enemySpawn; prefField = enemySpawnField;
              }
            } else if (smokeBlindTarget && aboutToFire) {
              wantHalt = true;
            } else if (damaged && !soleOnCentre) {
              const awayA = angNorm(toThreat + HALF + 320 * wing);
              goal = clampPassable(u.x + fxMul(6.5 * FP, fxCos(awayA)), u.y + fxMul(6.5 * FP, fxSin(awayA)), 4);
              wantReverse = true;
            } else {
              const flankA = angNorm(toThreat + 460 * wing);
              goal = clampPassable(u.x + fxMul(9.5 * FP, fxCos(flankA)), u.y + fxMul(9.5 * FP, fxSin(flankA)), 4);
            }
          }
          // 3. Smoke Blind-Fire Shot Window + Counter-Smoke Sidestep + Angle-Safe Peeker
          else if (smokeBlindTarget && role.mode !== "assault_kite") {
            if (aboutToFire) {
              wantHalt = true;
            } else if (damaged && !soleOnCentre) {
              const awayA = angleTo(smokeBlindTarget.m.x, smokeBlindTarget.m.y, u.x, u.y);
              goal = clampPassable(u.x + fxMul(4.5 * FP, fxCos(awayA)), u.y + fxMul(4.5 * FP, fxSin(awayA)), 3);
              wantReverse = true;
            } else if (!isBridge && !isCentreAnchor && u.hp >= 100 && mbts.length >= 2 && u.reload > brakeTicks + 8) {
              // Angle-Safe Smoke-Edge Peeker (42 deg = front armor locked while peeking around smoke!)
              const toM = angleTo(u.x, u.y, smokeBlindTarget.m.x, smokeBlindTarget.m.y);
              const peekA = angNorm(toM + 480 * wing);
              goal = clampPassable(u.x + fxMul(5.2 * FP, fxCos(peekA)), u.y + fxMul(5.2 * FP, fxSin(peekA)), 3);
            } else if (u.reload > brakeTicks + 6 && (tick - smokeDropTick < 180 || (tick + u.id * 17) % 50 < 24)) {
              // Counter-Smoke Sidestep: shift 2.4t laterally so enemy blind-shots at our old position miss!
              const toM = angleTo(u.x, u.y, smokeBlindTarget.m.x, smokeBlindTarget.m.y);
              const sideDir = ((u.id + Math.floor(tick / 70)) & 1) ? 1 : -1;
              const stepA = angNorm(toM + 1024 * sideDir);
              let sx = u.x + fxMul(4.0 * FP, fxCos(stepA));
              let sy = u.y + fxMul(4.0 * FP, fxSin(stepA));
              if (!passableTile(sx >> FP_SHIFT, sy >> FP_SHIFT)) {
                const oppA = angNorm(toM - 1024 * sideDir);
                sx = u.x + fxMul(4.0 * FP, fxCos(oppA));
                sy = u.y + fxMul(4.0 * FP, fxSin(oppA));
              }
              goal = (soleOnCentre && centreObj) ? clampInsideObj(sx, sy, centreObj, 0.80) : clampPassable(sx, sy, 2);
            } else {
              wantHalt = true;
            }
          }
          // 4. Wounded MBT HP-Relay Pullback (strict lane-locked reverse keeping front armor locked, NO rear turns!)
          else if (damaged && !soleOnCentre && nearestThreat && nearestThreatD < (isBridge ? 16 * FP : 27 * FP) && u.reload > brakeTicks + 7) {
            const thrAng = faceThreatAng !== undefined ? faceThreatAng : angleTo(u.x, u.y, nearestThreat.x, nearestThreat.y);
            const awayA = angNorm(thrAng + HALF);
            const rx = u.x + fxMul(6.5 * FP, fxCos(awayA));
            const ry = u.y + fxMul(6.5 * FP, fxSin(awayA));
            goal = (role.mode === "centre" && inAssigned && assignedObj)
              ? clampInsideObj(rx, ry, assignedObj, 0.82)
              : clampPassable(rx, ry, 4);
            wantReverse = true;
          }
          // 4b. Strict Forest-Edge Exit vs Air/Missiles: never sit >2 tiles deep in forest!
          else if ((enemyHasAir || inferredEnemyMissile || liveKiteCount > 0) && !bestShoot && !soleOnCentre && role.mode !== "assault_kite" && forestDepth && forestDepth[fxClamp(u.y >> FP_SHIFT, 0, H - 1) * W + fxClamp(u.x >> FP_SHIFT, 0, W - 1)] > 2) {
            const biasX = centreObj ? Math.round(u.x * 0.65 + centreObj.x * 0.35) : u.x;
            const biasY = centreObj ? Math.round(u.y * 0.65 + centreObj.y * 0.35) : u.y;
            goal = clampOpenPassable(biasX, biasY, 10);
          }
          // 5. LIVE CLEAR SHOT: Precision Stop-and-Shoot + Armor-Safe Reload-Cycle Micro
          else if (bestShoot) {
            const dT = bestShoot.d;
            const enemyIsSoftLong = bestShoot.c.kind === "missile" || bestShoot.c.kind === "artillery";
            const localMajority = aliveGround.length > liveGroundEnemiesInFight && liveGroundEnemiesInFight > 0;

            if (aboutToFire && dT > 5.0 * FP) {
              wantHalt = true;
            } else if (role.mode === "assault_kite" || enemyIsSoftLong) {
              // Keep pressing fleeing missiles down to 3.5t so they NEVER outrun sensor/gun range during our 100-tick reload!
              if (dT > 3.5 * FP) {
                const pSide = role.pincerSide ?? wing;
                const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
                const cutA = angNorm(toT + 200 * pSide);
                goal = dT < 13 * FP
                  ? [bestShoot.c.x, bestShoot.c.y]
                  : clampPassable(bestShoot.c.x + fxMul(3.0 * FP, fxCos(cutA + 1024 * pSide)), bestShoot.c.y + fxMul(3.0 * FP, fxSin(cutA + 1024 * pSide)), 4);
              } else wantHalt = true;
            } else if (nearestAlly && nearestAllyD < (isBridge ? 2.4 * FP : 2.8 * FP) && !soleOnCentre) {
              const toT = faceThreatAng !== undefined ? faceThreatAng : angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
              const awayF = angleTo(nearestAlly.x, nearestAlly.y, u.x, u.y);
              const sideSign = angDiff(toT, awayF) >= 0 ? 1 : -1;
              const offAng = isBridge ? 1024 : 520;
              const stepR = isBridge ? 2.6 * FP : 4.5 * FP;
              const safeA = angNorm(toT + offAng * sideSign);
              let gx = u.x + fxMul(stepR, fxCos(safeA));
              let gy = u.y + fxMul(stepR, fxSin(safeA));
              if (isBridge && !passableTile(gx >> FP_SHIFT, gy >> FP_SHIFT)) {
                const oppA = angNorm(toT - offAng * sideSign);
                gx = u.x + fxMul(stepR, fxCos(oppA));
                gy = u.y + fxMul(stepR, fxSin(oppA));
              }
              goal = clampPassable(gx, gy, 3);
            } else if (isBridge && slotTarget && dist(u.x, u.y, slotTarget[0], slotTarget[1]) > 1.8 * FP && u.reload > brakeTicks + 6) {
              goal = slotTarget;
            } else if (relayTakeoverSlot && u.reload > brakeTicks + 14 && dT > 6.5 * FP && dist(u.x, u.y, relayTakeoverSlot[0], relayTakeoverSlot[1]) > 2.2 * FP && dist(u.x, u.y, relayTakeoverSlot[0], relayTakeoverSlot[1]) < 7.5 * FP) {
              goal = relayTakeoverSlot;
            } else if (u.hp >= 115 && u.reload > brakeTicks + 8 && dT > 5.5 * FP && mbts.some(m => m.id !== u.id && m.hp <= 95 && dist(u.x, u.y, m.x, m.y) < 9 * FP && dist(m.x, m.y, bestShoot.c.x, bestShoot.c.y) < dT - 0.5 * FP)) {
              const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
              const advA = angNorm(toT + (isBridge ? 220 : 320) * wing);
              goal = clampPassable(u.x + fxMul(3.2 * FP, fxCos(advA)), u.y + fxMul(3.2 * FP, fxSin(advA)), 3);
            } else if (role.mode === "centre" && isCentreAnchor && centreObj && !inAssigned) {
              goal = slotTarget || [centreObj.x, centreObj.y];
              prefField = dist(u.x, u.y, centreObj.x, centreObj.y) > 8 * FP ? centreObj.field : null;
            } else if (!isCentreAnchor && !inAssigned && !isBridge) {
              // NEVER advance past centre toward enemy spawn if enemy has a missile behind their MBT!
              const enemyHasBackMissile = inferredEnemyMissile || liveKiteCount > 0;
              const hereIdx = fxClamp(u.y >> FP_SHIFT, 0, H - 1) * W + fxClamp(u.x >> FP_SHIFT, 0, W - 1);
              const alreadyGoodCover = forestEdge[hereIdx] === 2 || (ground[hereIdx] - groundAt(bestShoot.c.x, bestShoot.c.y) >= (rules.heightAdvantage?.minDelta ?? 20));
              if (!alreadyGoodCover || (localMajority && !enemyHasBackMissile)) {
                if (!st.fireSpot || tick - st.fireSpotTick > 30) {
                  const cand = findTacticalFireSpot(u, spec, bestShoot.c, aliveOwn, wing, null, underEnemyMbtSight || enemyHasBackMissile);
                  if (cand) { st.fireSpot = cand; st.fireSpotTick = tick; }
                }
                if (st.fireSpot && dist(u.x, u.y, st.fireSpot[0], st.fireSpot[1]) > 2.2 * FP) {
                  const moveAng = angleTo(u.x, u.y, st.fireSpot[0], st.fireSpot[1]);
                  const safeVsMbt = !underEnemyMbtSight || Math.abs(angDiff(moveAng, faceThreatAng)) <= 600;
                  const safeVsBack = !enemyHasBackMissile || Math.abs(angDiff(moveAng, spawnAxisToEnemy)) <= 900;
                  if (safeVsMbt && safeVsBack) goal = st.fireSpot;
                  else wantHalt = true;
                } else if (localMajority && !enemyHasBackMissile && dT > 14 * FP) {
                  const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
                  const advA = angNorm(toT + 460 * wing);
                  goal = clampPassable(u.x + fxMul(6.0 * FP, fxCos(advA)), u.y + fxMul(6.0 * FP, fxSin(advA)), 4);
                } else {
                  wantHalt = true;
                }
              } else {
                wantHalt = true;
              }
            } else {
              wantHalt = true;
            }
          }
          // 6. TERRAIN-OCCLUDED ENEMY IN RANGE
          else if (bestBlocked && bestBlocked.chk.reason === "terrain" && !(isBridge && centreObj && dist(u.x, u.y, centreObj.x, centreObj.y) > centreObj.radius * 1.25)) {
            if (!st.fireSpot || tick - st.fireSpotTick > 24) {
              const cand = findTacticalFireSpot(u, spec, bestBlocked.c, aliveOwn, wing, soleOnCentre ? centreObj : null, false);
              if (cand) { st.fireSpot = cand; st.fireSpotTick = tick; }
            }
            if (st.fireSpot && dist(u.x, u.y, st.fireSpot[0], st.fireSpot[1]) > 1.5 * FP) {
              goal = st.fireSpot;
            } else if (!soleOnCentre) {
              const toT = angleTo(u.x, u.y, bestBlocked.c.x, bestBlocked.c.y);
              const latA = angNorm(toT + 680 * wing);
              goal = clampPassable(u.x + fxMul(6.0 * FP, fxCos(latA)), u.y + fxMul(6.0 * FP, fxSin(latA)), 4);
            } else {
              wantHalt = true;
            }
          }
          // 7. STRATEGIC ROLE EXECUTION
          else {
            if (role.mode === "evade_lock") {
              // Score-protect disengage: preserve last low-HP MBT out of 40t missile range near spawn!
              const dSp = dist(u.x, u.y, mySpawn[0], mySpawn[1]);
              if (dSp > 6 * FP) {
                goal = mySpawn;
                prefField = mySpawnField;
              } else {
                wantHalt = true;
              }
            } else if (role.mode === "assault_kite") {
              if (role.kiteTgt) {
                const kt = role.kiteTgt;
                const expPt = extrapolateKitePos(kt, tick);
                const dK = dist(u.x, u.y, expPt[0], expPt[1]);
                const pSide = role.pincerSide ?? wing;
                const toK = angleTo(u.x, u.y, expPt[0], expPt[1]);
                const hasVel = kt.speed && kt.speed > (FP >> 5);
                const escA = hasVel ? kt.heading : angNorm(toK + 1024 * pSide);
                if (role.isCutoff) {
                  const midSpawnX = Math.round(expPt[0] * 0.55 + enemySpawn[0] * 0.45);
                  const midSpawnY = Math.round(expPt[1] * 0.55 + enemySpawn[1] * 0.45);
                  goal = clampOpenPassable(midSpawnX, midSpawnY, 7);
                } else if (pSide === 1 && dK > 13 * FP) {
                  const leadR = Math.min(14 * FP, dK * 0.55);
                  const lx = expPt[0] + fxMul(leadR, fxCos(escA));
                  const ly = expPt[1] + fxMul(leadR, fxSin(escA));
                  goal = clampOpenPassable(lx, ly, 7);
                } else if (dK > 12 * FP) {
                  const latA = angNorm(toK + 1024 * pSide);
                  goal = clampOpenPassable(expPt[0] + fxMul(4.0 * FP, fxCos(latA)), expPt[1] + fxMul(4.0 * FP, fxSin(latA)), 7);
                } else {
                  goal = clampOpenPassable(expPt[0], expPt[1], 5);
                }
              } else if (role.isCutoff) {
                goal = enemySpawn;
                prefField = enemySpawnField;
              } else {
                // Priority 1: Enemy-owned flank objective (airCannotCapture => missile was there & is bleeding points!)
                let enFlankObj = null, enFlankD = Infinity;
                for (let oi = 0; oi < objs.length; oi++) {
                  if (oi === centreIdx) continue;
                  if (enOwnedObj[oi]) {
                    const do2 = dist(u.x, u.y, objMeta[oi].x, objMeta[oi].y);
                    if (do2 < enFlankD) { enFlankD = do2; enFlankObj = objMeta[oi]; }
                  }
                }
                if (enFlankObj) {
                  goal = [enFlankObj.x, enFlankObj.y];
                  prefField = enFlankD > 10 * FP ? enFlankObj.field : null;
                } else if (lastKitePos && tick - lastKitePosTick < 420 && dist(u.x, u.y, lastKitePos[0], lastKitePos[1]) > 7.5 * FP) {
                  // Priority 2: Sweep toward last known missile sector instead of resetting to opposite corner
                  const pSide = role.pincerSide ?? wing;
                  const toLK = angleTo(u.x, u.y, lastKitePos[0], lastKitePos[1]);
                  const latA = angNorm(toLK + 1024 * pSide);
                  goal = clampOpenPassable(lastKitePos[0] + fxMul(4.5 * FP, fxCos(latA)), lastKitePos[1] + fxMul(4.5 * FP, fxSin(latA)), 6);
                } else if (role.leashed && centreObj) {
                  goal = slotTarget || [centreObj.x, centreObj.y];
                  prefField = dist(u.x, u.y, centreObj.x, centreObj.y) > 10 * FP ? (centreOpenField || centreObj.field) : null;
                } else {
                  const wpObj = packSweepPts[packSweepIdx % packSweepPts.length];
                  const pSide = role.pincerSide ?? wing;
                  const dW = dist(u.x, u.y, wpObj.pt[0], wpObj.pt[1]);
                  if (dW > 14 * FP && wpObj.field) {
                    goal = wpObj.pt;
                    prefField = wpObj.field;
                  } else {
                    const toW = angleTo(u.x, u.y, wpObj.pt[0], wpObj.pt[1]);
                    const latA = angNorm(toW + 1024 * pSide);
                    goal = clampOpenPassable(wpObj.pt[0] + fxMul(4.0 * FP, fxCos(latA)), wpObj.pt[1] + fxMul(4.0 * FP, fxSin(latA)), 6);
                    prefField = dW > 18 * FP ? wpObj.field : null;
                  }
                }
              }
            } else if (role.mode === "centre" && centreObj) {
              let tgt = slotTarget || [centreObj.x, centreObj.y];
              const dC = dist(u.x, u.y, centreObj.x, centreObj.y);

              // Anti-conga-line opening march on nature maps
              if (!isCentreAnchor && dC > 12 * FP && slotWing !== 0 && !isUrban) {
                const marchAxis = angleTo(u.x, u.y, centreObj.x, centreObj.y);
                const sideA = angNorm(marchAxis + 1024 * slotWing);
                const stepAhead = Math.min(dC - 4 * FP, 14 * FP);
                const latPt = clampPassable(
                  u.x + fxMul(stepAhead, fxCos(marchAxis)) + fxMul(6.0 * FP, fxCos(sideA)),
                  u.y + fxMul(stepAhead, fxSin(marchAxis)) + fxMul(6.0 * FP, fxSin(sideA)),
                  5
                );
                if (isWalkableLine(u.x, u.y, latPt[0], latPt[1], false)) tgt = latPt;
              }

              // Flank around wreck smoke to re-establish vision
              if (!isCentreAnchor && !isBridge && smokes.length > 0 && nearestMem && (tick - nearestMem.lastSeen) < 150) {
                if (isSmokeBlockedOnly(u.x, u.y, spec.eyeHeight, nearestMem.x, nearestMem.y, 3, spec.gun.maxRange, smokes)) {
                  const toM = angleTo(centreObj.x, centreObj.y, nearestMem.x, nearestMem.y);
                  const shA = angNorm(toM + 1024 * wing);
                  tgt = clampPassable(centreObj.x + fxMul(7.8 * FP, fxCos(shA)), centreObj.y + fxMul(7.8 * FP, fxSin(shA)), 4);
                }
              }

              // Gentle Squad Pace-Sync: NEVER full-halt in the lane (prevents rear-ending!),
              // only ease throttle slightly when 6+ tiles ahead of squad near centre (<17t) and clear of nearby allies!
              if (mbts.length >= 2 && contacts.length === 0 && tick < 260 && !isBridge && dC < 20 * FP && dC > centreObj.radius * 1.05) {
                let farPeerD = dC, allyCloseBehind = false;
                for (let mi = 0; mi < mbts.length; mi++) {
                  const m2 = mbts[mi];
                  if (m2.id === u.id) continue;
                  const dm2 = dist(m2.x, m2.y, centreObj.x, centreObj.y);
                  if (dm2 > farPeerD && dm2 < dC + 20 * FP) farPeerD = dm2;
                  if (dist(u.x, u.y, m2.x, m2.y) < 4.5 * FP) allyCloseBehind = true;
                }
                if (!allyCloseBehind && farPeerD - dC > 4.0 * FP) slowMove = true;
              }

              const dSlot = dist(u.x, u.y, tgt[0], tgt[1]);
              const needMove = (isCentreAnchor
                ? (dC > centreObj.radius * 0.76 || dSlot > 2.2 * FP)
                : (dSlot > 2.4 * FP));
              if (needMove) {
                goal = tgt;
                const cFld = (enemyHasAir || inferredEnemyMissile) && centreOpenField ? centreOpenField : centreObj.field;
                prefField = (isCentreAnchor && dC > 8 * FP) || (isUrban && dC > 10 * FP) || ((enemyHasAir || inferredEnemyMissile) && dC > 12 * FP) ? cFld : null;
              } else {
                wantHalt = true;
              }
            } else if (role.mode === "hold_flank" && assignedObj) {
              const dO = dist(u.x, u.y, assignedObj.x, assignedObj.y);
              if (dO > assignedObj.radius * 0.65) {
                goal = [assignedObj.x, assignedObj.y];
                prefField = assignedObj.field;
              } else {
                wantHalt = true;
              }
            }
          }
        }

        // ---------- D. Execute Movement Orders ----------
        if (o.canMove && !isStunned) {
          if (!wantHalt && goal && dist(u.x, u.y, goal[0], goal[1]) > 2.8 * FP) {
            if (dist(u.x, u.y, st.lastX, st.lastY) < 0.40 * FP) {
              st.noProg = (st.noProg || 0) + 1;
            } else {
              st.noProg = 0;
              st.lastX = u.x; st.lastY = u.y;
            }
          } else {
            st.noProg = 0;
            st.lastX = u.x; st.lastY = u.y;
          }
          if (st.noProg >= 65) {
            st.noProg = 0;
            st.lastX = u.x; st.lastY = u.y;
            st.path = null;
            if (role.mode === "assault_kite" && !bestKiteMem) {
              packSweepIdx = (packSweepIdx + 1) % packSweepPts.length;
              packSweepReachTick = tick;
            }
            st.backoffUntil = tick + 8;
            st.backoffSteer = (((u.id + tick) & 1) ? 1 : -1) * FP;
          }

          if (st.backoffUntil > tick && !wantHalt) {
            const sB = simulateStep(u, spec, -Math.round(0.55 * FP), st.backoffSteer);
            const sF = simulateStep(u, spec, Math.round(0.55 * FP), st.backoffSteer);
            if (!wouldBlockAt(u, spec, sB.nx, sB.ny, aliveOwn, contacts, plannedPos, 2400)) {
              order.throttle = -Math.round(0.55 * FP);
              order.steer = st.backoffSteer;
            } else if (!wouldBlockAt(u, spec, sF.nx, sF.ny, aliveOwn, contacts, plannedPos, 2400)) {
              order.throttle = Math.round(0.55 * FP);
              order.steer = st.backoffSteer;
            } else {
              order.throttle = 0;
              order.steer = st.backoffSteer;
            }
          } else if (wantHalt || !goal) {
            order.throttle = 0;
            const firingSoon = (bestShoot || smokeBlindTarget) && u.reload <= 2;
            if (!firingSoon) {
              const fAng = faceThreatAng !== undefined
                ? faceThreatAng
                : angleTo(u.x, u.y, enemySpawn[0], enemySpawn[1]);
              const dFace = angDiff(u.heading, fAng);
              if (Math.abs(dFace) > 55) {
                order.steer = fxClamp(Math.round((dFace / Math.max(1, spec.turnRate)) * FP), -FP, FP);
              } else {
                order.steer = 0;
              }
            } else {
              order.steer = 0;
            }
          } else {
            const canA = aStarCallsThisTick < 1 && ((tick + u.id) % 2 === 0 || st.stuck > 0);
            const wp = getNavWaypoint(u, goal[0], goal[1], prefField, tick, canA);

            if (st.stuck >= 3) {
              st.backoffUntil = tick + 6;
              st.backoffSteer = (wing >= 0 ? 1 : -1) * FP;
              const sB = simulateStep(u, spec, -Math.round(0.55 * FP), st.backoffSteer);
              if (!wouldBlockAt(u, spec, sB.nx, sB.ny, aliveOwn, contacts, plannedPos, 3000)) {
                order.throttle = -Math.round(0.55 * FP);
                order.steer = st.backoffSteer;
              } else {
                order.throttle = 0;
                order.steer = st.backoffSteer;
              }
            } else {
              const armorLockNow = role.mode !== "assault_kite" && (underEnemyMbtSight || underBlindFire || !!smokeBlindTarget || !!bestShoot || tick < st.relayUntil || inMissileDangerWindow);
              const drv = computeDrive(u, spec, wp[0], wp[1], aliveOwn, contacts, slowMove, wantReverse, faceThreatAng, plannedPos, wing, isBridge || role.mode === "assault_kite" || st.stuck >= 4 || st.noProg >= 25, armorLockNow);
              order.steer = drv.steer;
              order.throttle = drv.throttle;
            }
          }
        }

        // ---------- E. Weapons & Smoke Blind-Fire ----------
        let oppBlindTarget = null;
        if (!bestShoot && !smokeBlindTarget && u.reload === 0 && u.ammo > 2 && u.speed === 0) {
          let bestOBSc = -1e9;
          for (const m of enemyMem.values()) {
            if (rules.units[m.kind].air || m.live) continue;
            const mAge = tick - m.lastSeen;
            const wasSlow = (m.speed || 0) < (FP >> 4);
            if (mAge > (wasSlow ? 160 : 50) || (m.blindShots || 0) >= (wasSlow ? 4 : 2)) continue;
            const dm = dist(u.x, u.y, m.x, m.y);
            if (dm > spec.gun.maxRange * 1.02 || dm < 1.2 * FP) continue;
            const chkOB = checkDirectBallistics(u, spec, spec.gun, m.x, m.y, m, aliveOwn, 0.25 * FP);
            if (chkOB.ok) {
              const scOB = 100 - mAge * 0.5 - (dm / FP) * 0.6 + (m.hpEst <= 80 ? 35 : 0);
              if (scOB > bestOBSc) { bestOBSc = scOB; oppBlindTarget = { m, aimPt: [m.x, m.y], d: dm }; }
            }
          }
        }
        const fireObj = bestShoot || smokeBlindTarget || oppBlindTarget;
        if (fireObj) {
          order.aimAt = [Math.round(fireObj.aimPt[0]), Math.round(fireObj.aimPt[1])];
        } else if (bestBlocked) {
          order.aimAt = [Math.round(bestBlocked.aimPt[0]), Math.round(bestBlocked.aimPt[1])];
        } else if (focusContact) {
          order.aimAt = [Math.round(focusContact.x), Math.round(focusContact.y)];
        } else if (nearestMem) {
          order.aimAt = [Math.round(nearestMem.x), Math.round(nearestMem.y)];
        } else {
          const look = centreObj && dist(u.x, u.y, centreObj.x, centreObj.y) > 8 * FP ? centreObj : { x: enemySpawn[0], y: enemySpawn[1] };
          order.aimAt = [Math.round(look.x), Math.round(look.y)];
        }

        if (fireObj && u.reload === 0 && u.ammo !== 0) {
          const isBlind = !bestShoot && !!(smokeBlindTarget || oppBlindTarget);
          const ax = Math.round(fireObj.aimPt[0]);
          const ay = Math.round(fireObj.aimPt[1]);
          const wantAng = angleTo(u.x, u.y, ax, ay);
          const slewD = angDiff(u.turret, wantAng);
          const newTurret = angNorm(u.turret + fxClamp(slewD, -spec.turretRate, spec.turretRate));
          const usedSteer = order.steer ?? 0;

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

          const aimErr = Math.abs(angDiff(newTurret, wantAng));
          if (usedSteer !== 0 && o.canMove && !isStunned && !evadeGoal) {
            const spFrac0 = fxClamp(fxDiv(Math.abs(simMove.ns), Math.max(1, spec.maxSpeed)), 0, FP);
            const spread0 = moveDisp > 0 ? Math.round((moveDisp * spFrac0) / FP) : 0;
            if (aimErr <= Math.min(spec.gun.aimTolerance, 24) && spread0 < spread) {
              order.steer = 0;
              spread = spread0;
            }
          }

          const blindRef = smokeBlindTarget || oppBlindTarget;
          const tgtKind = isBlind ? blindRef.m.kind : bestShoot.c.kind;
          const tgtSpec = rules.units[tgtKind];
          const hitR = tgtSpec.radius + Math.round(0.15 * FP);
          const latErr = fireObj.d * ((spread + aimErr) / FULL) * TWO_PI;

          const fleetingKite = !isBlind && (tgtKind === "missile" || tgtKind === "artillery");
          const tightAim = aimErr <= Math.min(spec.gun.aimTolerance, isBlind ? 26 : (fleetingKite ? 24 : 18));
          const chasingKiteClose = !isBlind && (tgtKind === "missile" || tgtKind === "artillery") && fireObj.d < 15 * FP;
          const goodAccuracy = isBlind
            ? (spread === 0 && aimErr <= 12)
            : (latErr <= hitR * (chasingKiteClose ? 1.10 : 0.95) || fireObj.d < 7.0 * FP || !!evadeGoal || hpRatio < 0.25);

          let ffSafe = true;
          if (spread > 0 && rules.friendlyFire) {
            const extraPad = Math.round(fireObj.d * (spread / FULL) * TWO_PI);
            const chk2 = checkDirectBallistics(u, spec, spec.gun, ax, ay, isBlind ? blindRef.m : bestShoot.c, aliveOwn, extraPad);
            if (!chk2.ok && chk2.reason === "ff") ffSafe = false;
          }

          if (tightAim && goodAccuracy && ffSafe) {
            order.fire = true;
            if (isBlind) {
              blindRef.m.blindShots = (blindRef.m.blindShots || 0) + 1;
            } else {
              const flightT = Math.max(1, Math.min(18, Math.ceil(bestShoot.d / Math.max(1, spec.gun.shellSpeed))));
              pendingShells.push({ targetId: bestShoot.c.id, dmg: bestShoot.expDmg, arriveTick: tick + flightT });
              committedDmg.set(bestShoot.c.id, (committedDmg.get(bestShoot.c.id) || 0) + bestShoot.expDmg);
            }
          } else if (tightAim && !goodAccuracy && !evadeGoal && o.canMove && !isStunned) {
            order.throttle = 0;
            order.steer = 0;
          }
        }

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