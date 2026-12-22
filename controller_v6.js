// battle.training Armor Season 3 (s3.0.1) — amy-hermes controller_v6.js
// Classic JS: globalThis.controller = { draft(h), hello(h), tick(o) }
// Architecture: 3x MBT Wide-Concave Tactical Front, Forest-Edge & High-Ground Control,
// Strict Front-Armor Combat Discipline, Wreck-Smoke Blind-Fire & Counterplay, 3-Lane Anti-Kite Pincer.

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
  let passGrid, wallAdj, moveCost, forestEdge;
  let brokenTiles;
  let mySpawn, enemySpawn, mySpawnTile, enemySpawnTile;
  let mySpawnField, enemySpawnField;
  let objMeta, centreIdx, nearFlankIdx, farFlankIdx, centreOpensAt;
  let sweepRoutes;
  let unitMem, enemyMem, enemyRosterSeen, enemyKindsSeen;
  let focusTargetId, centreAnchorId, flankAnchorId;
  let globalBlindFireTick, globalBlindFireTarget, globalBlindFireIsMissile;
  let inferredEnemyMissile, lastMissileHitTick;
  let pendingShells, lastSawArmedGroundTick;

  // Cached concave slots (recomputed every 20 ticks or on major axis shift -> huge CPU savings!)
  let cachedSlots, cachedSlotWing, cachedSlotTick, cachedSlotAxis, cachedSlotCount;

  // O(N) Dial's bucket queue scratch buffers for ultra-fast hello() flow fields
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
    for (let r = 1; r <= 12; r++) {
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

  // O(N) Dial's bucket-queue 4-connected exact flow field (doubly-linked buckets, zero duplicates)
  function buildFlowFieldFast(seeds) {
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
          const nd = curD + moveCost[v] + (dh > 1 ? (dh > 20 ? 12 : (dh >> 1)) : 0);
          if (nd < distArr[v]) { distArr[v] = nd; pushBucket(v, nd & B_MASK); }
        }
      }
      if (ux > 0) {
        const v = u - 1;
        if (passGrid[v]) {
          const dh = uh - ground[v];
          const nd = curD + moveCost[v] + (dh > 1 ? (dh > 20 ? 12 : (dh >> 1)) : 0);
          if (nd < distArr[v]) { distArr[v] = nd; pushBucket(v, nd & B_MASK); }
        }
      }
      if (uy + 1 < h) {
        const v = u + w;
        if (passGrid[v]) {
          const dh = uh - ground[v];
          const nd = curD + moveCost[v] + (dh > 1 ? (dh > 20 ? 12 : (dh >> 1)) : 0);
          if (nd < distArr[v]) { distArr[v] = nd; pushBucket(v, nd & B_MASK); }
        }
      }
      if (uy > 0) {
        const v = u - w;
        if (passGrid[v]) {
          const dh = uh - ground[v];
          const nd = curD + moveCost[v] + (dh > 1 ? (dh > 20 ? 12 : (dh >> 1)) : 0);
          if (nd < distArr[v]) { distArr[v] = nd; pushBucket(v, nd & B_MASK); }
        }
      }
    }
    return distArr;
  }

  function isWalkableLine(ax, ay, bx, by, avoidWallHug) {
    let ok = true;
    let prevX = ax >> FP_SHIFT, prevY = ay >> FP_SHIFT;
    traceSegment(
      W, H, ax, ay, bx, by,
      (cx, cy) => {
        if (!passableTile(cx, cy)) { ok = false; return true; }
        if (cx !== prevX && cy !== prevY) {
          if (!passableTile(cx, prevY) || !passableTile(prevX, cy)) { ok = false; return true; }
        }
        if (avoidWallHug && wallAdj[cy * W + cx] >= 2) { ok = false; return true; }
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
    const limit = maxExp || 140;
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
        const ng = gu + moveCost[v];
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
    let t = Math.min(18, d0 / shellSpeed);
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
          // From standstill, accel=246 units/tick: ANY step that strictly increases distance (newD > curD + 15)
          // is actively separating and MUST be allowed so two tanks NEVER deadlock in a street!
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

  // Smooth, forward-biased, zero-bump drive controller (NEVER leaves unsafe full throttle!)
  function computeDrive(u, spec, wpX, wpY, ownUnits, contacts, slow, reverseMode, faceAngle, plannedPos, unitWing) {
    if (reverseMode && !spec.air && faceAngle !== undefined) {
      const toWp = angleTo(u.x, u.y, wpX, wpY);
      const backAng = angNorm(faceAngle + HALF);
      if (Math.abs(angDiff(toWp, backAng)) < 920) {
        const wantHead = angNorm(toWp + HALF);
        const dFace = angDiff(wantHead, faceAngle);
        const clampedHead = angNorm(wantHead + fxClamp(dFace, -340, 340));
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
          // Strict asymmetric tie-break: ONLY yield if ally is strictly closer to goal (or equal & lower id)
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
        const candidates = [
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
        // CRITICAL FIX: if completely boxed in, ALWAYS brake to 0 & pivot instead of ramming at full throttle!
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
      if (arr.length < d.min || arr.length > d.max) return false;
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
    const candidates = [
      ["mbt", "mbt", "mbt"],
      ["mbt", "mbt", "scout", "drone"],
      ["mbt", "mbt", "apc"],
      ["mbt", "apc", "scout", "drone"]
    ];
    for (const c of candidates) if (legal(c)) return c;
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

    if (d < 24 * FP) {
      const avoidHug = !isUrban && d > 5 * FP && !startWall;
      if (isWalkableLine(u.x, u.y, gx, gy, avoidHug)) return [gx, gy];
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
      if (gMoved <= 3 && tick - st.pathTick < 24) {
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

    if (allowAStar && d < 36 * FP && aStarCallsThisTick < 1 && (!st || !st.pathFailTick || tick - st.pathFailTick > 14)) {
      aStarCallsThisTick++;
      const path = localAStar(utx, uty, gtx, gty, 140);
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

    let bestField = null, bestLd = Infinity;
    for (let i = 0; i < objMeta.length; i++) {
      const ld = dist(gx, gy, objMeta[i].x, objMeta[i].y);
      if (ld < bestLd) { bestLd = ld; bestField = objMeta[i].field; }
    }
    if (dist(gx, gy, enemySpawn[0], enemySpawn[1]) < bestLd) {
      bestLd = dist(gx, gy, enemySpawn[0], enemySpawn[1]);
      bestField = enemySpawnField;
    }
    if (dist(gx, gy, mySpawn[0], mySpawn[1]) < bestLd) bestField = mySpawnField;
    if (bestField) {
      const wp = flowWaypoint(u, bestField);
      if (wp) return wp;
    }
    return [gx, gy];
  }

  // Fast tactical firing spot finder (strictly respects front-armor cone when enemy can shoot us!)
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

    // When under active MBT sight, ONLY consider forward-diagonal (±45 deg) moves so front armor stays locked!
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
      if (forestEdge[ti] === 2) sc += 32;
      else if (terrain[ti] === 1 && (chk.forestHits || 0) <= 2) sc += 18;
      if (tgt.heading !== undefined) {
        const facing = expectedFacing(tgt, cx, cy);
        if (facing === 1) sc += 24;
        else if (facing === 2) sc += 34;
      }
      if (sc > bestSc) { bestSc = sc; bestPt = [cx, cy]; }
    }
    return bestPt;
  }

  // Refine wing slot to best forest-edge / high-ground tile WITH VERIFIED CLEAR BALLISTICS to lookPt!
  function refineTacticalSlot(rawX, rawY, lookX, lookY, searchRad, ownUnits, excludeId) {
    const bx = fxClamp(rawX >> FP_SHIFT, 2, W - 3);
    const by = fxClamp(rawY >> FP_SHIFT, 2, H - 3);
    let bestX = bx, bestY = by, bestSc = -1e9;
    const lookG = groundAt(lookX, lookY);
    const mbtSpec = rules.units.mbt;
    const fakeTgt = { kind: "mbt", x: lookX, y: lookY };
    const r = searchRad || 3;
    // Step by 2 on open nature to keep CPU ultra-fast (~9-13 checks max)
    const step = r >= 3 ? 2 : 1;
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
        // Verify clear direct shot toward lookX, lookY (within 29t) so we NEVER park a wing behind a ridge!
        let losBonus = 0;
        if (dist(wx, wy, lookX, lookY) <= mbtSpec.gun.maxRange) {
          const chk = checkDirectBallisticsFrom(wx, wy, excludeId, mbtSpec, mbtSpec.gun, lookX, lookY, fakeTgt, null, 0);
          losBonus = chk.ok ? 40 : -35;
        }
        let sc = (ground[ti] - lookG) * 0.55 - Math.hypot(dx, dy) * 2.0 - allyPen + losBonus;
        if (forestEdge[ti] === 2) sc += 30;
        else if (terrain[ti] === 1) sc += 14;
        if (sc > bestSc) { bestSc = sc; bestX = nx; bestY = ny; }
      }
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

      bucketHead = new Int32Array(BUCKETS);
      nextNode = new Int32Array(N);
      prevNode = new Int32Array(N);
      nodeBucket = new Int32Array(N);

      const spMy = map.spawns[side];
      const spEn = map.spawns[1 - side];
      mySpawnTile = nearestPassable(spMy[0], spMy[1]);
      enemySpawnTile = nearestPassable(spEn[0], spEn[1]);
      mySpawn = [tileCenter(mySpawnTile[0]), tileCenter(mySpawnTile[1])];
      enemySpawn = [tileCenter(enemySpawnTile[0]), tileCenter(enemySpawnTile[1])];

      mySpawnField = buildFlowFieldFast([mySpawnTile[1] * W + mySpawnTile[0]]);
      enemySpawnField = buildFlowFieldFast([enemySpawnTile[1] * W + enemySpawnTile[0]]);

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

      // Precompute 3-lane enemy-half sweep routes
      const fwdAng = angleTo(mySpawn[0], mySpawn[1], enemySpawn[0], enemySpawn[1]);
      const latAng = angNorm(fwdAng + 1024);
      const ex = enemySpawn[0], ey = enemySpawn[1];
      const midX = centreIdx >= 0 ? objMeta[centreIdx].x : ((mySpawn[0] + ex) >> 1);
      const midY = centreIdx >= 0 ? objMeta[centreIdx].y : ((mySpawn[1] + ey) >> 1);
      const farO = farFlankIdx >= 0 ? objMeta[farFlankIdx] : null;
      const nearO = nearFlankIdx >= 0 ? objMeta[nearFlankIdx] : null;

      const mkPt = (bx, by, fwdT, latT) => clampPassable(
        bx + fxMul(fwdT * FP, fxCos(fwdAng)) + fxMul(latT * FP, fxCos(latAng)),
        by + fxMul(fwdT * FP, fxSin(fwdAng)) + fxMul(latT * FP, fxSin(latAng)),
        8
      );
      sweepRoutes = new Map();
      sweepRoutes.set(-1, [
        { pt: mkPt(midX, midY, 18, -22), field: null },
        { pt: mkPt(ex, ey, -2, -26), field: null },
        { pt: mkPt(ex, ey, 6, -10), field: enemySpawnField },
        { pt: farO ? [farO.x, farO.y] : mkPt(ex, ey, -8, 18), field: farO ? farO.field : null },
        { pt: mkPt(midX, midY, 22, -10), field: null }
      ]);
      sweepRoutes.set(0, [
        { pt: mkPt(midX, midY, 22, 0), field: enemySpawnField },
        { pt: enemySpawn, field: enemySpawnField },
        { pt: farO ? [farO.x, farO.y] : mkPt(ex, ey, -8, -18), field: farO ? farO.field : null },
        { pt: mkPt(ex, ey, -4, 22), field: null },
        { pt: nearO ? [nearO.x, nearO.y] : mkPt(midX, midY, 10, 0), field: nearO ? nearO.field : null }
      ]);
      sweepRoutes.set(1, [
        { pt: mkPt(midX, midY, 18, 22), field: null },
        { pt: mkPt(ex, ey, -2, 26), field: null },
        { pt: mkPt(ex, ey, 6, 10), field: enemySpawnField },
        { pt: farO ? [farO.x, farO.y] : mkPt(ex, ey, -8, -18), field: farO ? farO.field : null },
        { pt: mkPt(midX, midY, 22, 10), field: null }
      ]);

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
          sweepIdx: 0, sweepTick: -999,
          resupplying: false
        });
      }

      enemyMem = new Map();
      enemyRosterSeen = new Map();
      enemyKindsSeen = new Map();
      focusTargetId = 0;
      centreAnchorId = 0;
      flankAnchorId = 0;
      globalBlindFireTick = -999;
      globalBlindFireTarget = null;
      globalBlindFireIsMissile = false;
      inferredEnemyMissile = false;
      lastMissileHitTick = -999;
      pendingShells = [];
      lastSawArmedGroundTick = -999;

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
      const objs = o.objectives || [];

      // 1. Contact memory & enemy roster intelligence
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
        if (!spec.air && (spec.gun.mode !== "none" || spec.secondary)) lastSawArmedGroundTick = tick;
      }

      for (const [id, m] of enemyMem) {
        if (liveById.has(id)) continue;
        m.live = false;
        const age = tick - m.lastSeen;
        if (age > 480) { enemyMem.delete(id); continue; }
        if (age >= 8) {
          const ms = rules.units[m.kind];
          for (let i = 0; i < aliveOwn.length; i++) {
            const u = aliveOwn[i];
            const us = rules.units[u.kind];
            if (dist(u.x, u.y, m.x, m.y) < us.sensorRange * 0.85) {
              if (hasLOS(u.x, u.y, us.eyeHeight, m.x, m.y, ms.eyeHeight >> 1, us.sensorRange * 0.85, smokes, !!us.air)) {
                m.clearChecks = (m.clearChecks || 0) + 1;
                if (m.clearChecks >= 8) enemyMem.delete(id);
                break;
              }
            }
          }
        }
      }

      const draftBudget = rules.draft?.budget ?? 12;
      const draftCosts = rules.draft?.costs ?? {};
      let enemyBudgetSeen = 0, enemyGroundHeaviesSeen = 0;
      for (const [, ek] of enemyRosterSeen) {
        enemyBudgetSeen += draftCosts[ek] ?? 2;
        if (ek === "mbt" || ek === "apc") enemyGroundHeaviesSeen++;
      }
      const enemyAllAccounted = enemyBudgetSeen >= draftBudget - 1;
      let liveKiteCount = 0, liveHeavyCount = 0, liveArmedGroundMem = 0;
      for (const m of enemyMem.values()) {
        const ms = rules.units[m.kind];
        if (!ms.air && (ms.gun.mode !== "none" || ms.secondary)) liveArmedGroundMem++;
        if (m.kind === "missile" || m.kind === "artillery") liveKiteCount++;
        else if (m.kind === "mbt" || m.kind === "apc") liveHeavyCount++;
      }
      const enemyIsPureKite = liveKiteCount > 0 && liveHeavyCount === 0 && (enemyAllAccounted || tick > 220);

      // 2. Damage, blind fire (INCLUDING THROUGH SMOKE!), missiles, and stuck detection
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
            sweepIdx: 0, sweepTick: -999, resupplying: false,
            noProg: 0, lastX: u.x, lastY: u.y
          };
          unitMem.set(u.id, st);
        }

        if (u.hp < st.prevHp) {
          const dmgTaken = st.prevHp - u.hp;
          st.lastHitTick = tick;
          let visibleAttackers = 0;
          for (let ci = 0; ci < contacts.length; ci++) {
            const c = contacts[ci];
            const cs = rules.units[c.kind];
            if (cs.gun.mode === "none" && !cs.secondary) continue;
            const maxR = Math.max(cs.gun.maxRange || 0, cs.secondary?.maxRange || 0) * 1.18;
            if (dist(u.x, u.y, c.x, c.y) <= maxR) visibleAttackers++;
          }

          const isMissileHit = (u.kind === "mbt" && dmgTaken >= 46 && !incoming.length && visibleAttackers < 2) ||
            (u.kind !== "mbt" && dmgTaken >= 55 && !incoming.length && visibleAttackers === 0);
          if (isMissileHit) {
            inferredEnemyMissile = true;
            lastMissileHitTick = tick;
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
              // Forward-diagonal 48-deg sidestep: dodges enemy blind shots while keeping FRONT ARMOR locked!
              const sAng = angNorm(toThr + 560 * sideSign);
              let sx = u.x + fxMul(5.0 * FP, fxCos(sAng));
              let sy = u.y + fxMul(5.0 * FP, fxSin(sAng));
              if (!passableTile(sx >> FP_SHIFT, sy >> FP_SHIFT)) {
                const oppA = angNorm(toThr - 560 * sideSign);
                sx = u.x + fxMul(5.0 * FP, fxCos(oppA));
                sy = u.y + fxMul(5.0 * FP, fxSin(oppA));
              }
              st.sidestepGoal = clampPassable(sx, sy, 4);
              st.sidestepUntil = tick + 36;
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

      // 4. Squad-Level Focus Fire Target Selection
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
        let sc = clearCount * 65 + reachCount * 22 - (minD / FP) * 1.4;
        if (c.kind === "missile") sc += 85;
        else if (c.kind === "artillery") sc += 72;
        else if (c.kind === "mbt") sc += 50;
        else if (c.kind === "apc") sc += 44;
        else if (c.kind === "engineer") sc += 38;
        else if (c.kind === "scout") sc += 32;
        sc += (8 - Math.min(7, stk)) * 38;
        if (hpEst <= 50) sc += 65;
        if (c.id === focusTargetId) sc += 28;
        if (sc > bestFocusScore) { bestFocusScore = sc; bestFocus = c.id; }
      }
      focusTargetId = bestFocus;
      const focusContact = focusTargetId ? liveById.get(focusTargetId) : null;

      // 5. Persistent Centre Anchor with HP-Sharing Handoff
      if (centreObj && mbts.length > 0) {
        const curA = mbts.find(u => u.id === centreAnchorId);
        const curWoundedSwap = curA && (curA.hp / Math.max(1, curA.maxHp)) < 0.42 &&
          mbts.some(u => u.id !== curA.id && u.hp >= curA.hp + 45 && dist(u.x, u.y, centreObj.x, centreObj.y) <= centreObj.radius + 14 * FP);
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

      // 6. Strategic Mode & Role Assignment
      const mbtRole = new Map();
      const liveEnemyHeavyNow = contacts.some(c => c.kind === "mbt" || c.kind === "apc");
      if (inferredEnemyMissile && tick - lastMissileHitTick > 900 && liveKiteCount === 0) {
        inferredEnemyMissile = false;
      }
      const wantAssaultKite = !liveEnemyHeavyNow && (
        enemyIsPureKite ||
        (liveKiteCount > 0 && enemyGroundHeaviesSeen === 0 && tick > 140) ||
        (inferredEnemyMissile && liveHeavyNearCentre === 0)
      );

      let bestKiteMem = null, bestKiteD = Infinity;
      for (const m of enemyMem.values()) {
        if (m.kind !== "missile" && m.kind !== "artillery") continue;
        const d = mbts.length ? dist(mbts[0].x, mbts[0].y, m.x, m.y) : 0;
        const scD = d - (m.live ? 16 * FP : 0);
        if (scD < bestKiteD) { bestKiteD = scD; bestKiteMem = m; }
      }

      const enemyOnlyDronesLeft = enemyAllAccounted && liveArmedGroundMem === 0 &&
        (tick - lastSawArmedGroundTick > 280) && (tick - lastMissileHitTick > 350) &&
        centreSecure && !wantAssaultKite;

      const enemyHeaviesDangerous = !wantAssaultKite && !behindUrgent &&
        (liveHeavyNearCentre > 0 || !enemyAllAccounted || enemyGroundHeaviesSeen >= 2);
      const allowFlankDetach = enemyOnlyDronesLeft || !enemyHeaviesDangerous ||
        (behindUrgent && mbts.length >= 2) ||
        (nearObj && nearObj.weight >= 2 && mbts.length >= 3 && tick > 600 && centreSecure);

      if (wantAssaultKite) {
        const activeKiteThreat = (tick - lastMissileHitTick < 500) || bestKiteMem !== null;
        const enemyCappingCentre = centreObj && centreOpen && enOwnedObj[centreIdx];
        for (let i = 0; i < mbts.length; i++) {
          const u = mbts[i];
          if (enemyCappingCentre && (u.id === centreAnchorId || !activeKiteThreat)) {
            mbtRole.set(u.id, { mode: "centre", obj: centreObj });
          } else if (!activeKiteThreat && centreObj && centreOpen && u.id === centreAnchorId && mbts.length >= 2 && scoreDiff < 1200) {
            mbtRole.set(u.id, { mode: "centre", obj: centreObj });
          } else {
            mbtRole.set(u.id, { mode: "assault_kite", obj: centreObj, kiteTgt: bestKiteMem });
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
        let chosenFlank = spares.find(u => u.id === flankAnchorId) || spares[0];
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

      // 7. Cached WIDE 3-BARREL CONCAVE SLOTS around Centre (recomputed every 20 ticks -> fast!)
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

          if (anchorU) {
            cachedSlotWing.set(anchorU.id, 0);
            const rec = isBridge ? 1.0 : 1.5;
            const rawAX = Math.round(centreObj.x - fxMul(rec * FP, fxCos(fightAxis)));
            const rawAY = Math.round(centreObj.y - fxMul(rec * FP, fxSin(fightAxis)));
            cachedSlots.set(anchorU.id, clampInsideObj(rawAX, rawAY, centreObj, 0.72));
          }

          // Map-family-calibrated lateral spacing:
          // bridge (8-wide deck): ±2.6t; city (streets/plazas): ±4.2t; nature (open/forest): ±6.2t!
          const latDist = isBridge ? 2.6 * FP : isUrban ? 4.2 * FP : 6.2 * FP;
          const fwdOff = isBridge ? 0.4 * FP : isUrban ? 0.8 * FP : 1.5 * FP;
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
              if (c.id === focusTargetId) ts += (effHp <= 90 ? 115 : 80);
              if (effHpUpper <= expDmg) ts += 175;
              else if (effHp <= expDmg * 2) ts += 60;
            }
            if (c.kind === "missile") ts += 55;
            else if (c.kind === "artillery") ts += 45;
            else if (c.kind === "mbt") ts += (expDmg >= 20 ? 30 : 10);
            else if (c.kind === "apc") ts += 26;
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

        // Nearest remembered ground enemy + SMOKE BLIND-FIRE candidate!
        let nearestMem = null, nearestMemD = Infinity;
        let smokeBlindTarget = null, smokeBlindScore = -1e9;
        for (const m of enemyMem.values()) {
          if (rules.units[m.kind].air) continue;
          const d = dist(u.x, u.y, m.x, m.y);
          if (d < nearestMemD) { nearestMemD = d; nearestMem = m; }
          if (!bestShoot && smokes.length > 0 && !m.live && (tick - m.lastSeen) <= 135 && (m.blindShots || 0) < 3 && u.ammo > 3) {
            if (d <= spec.gun.maxRange * 1.02 && d > 3.5 * FP) {
              if (isSmokeBlockedOnly(u.x, u.y, spec.eyeHeight, m.x, m.y, rules.units[m.kind].eyeHeight >> 1, spec.gun.maxRange * 1.1, smokes)) {
                const chkB = checkDirectBallistics(u, spec, spec.gun, m.x, m.y, m, aliveOwn, 0.25 * FP);
                if (chkB.ok) {
                  const scB = 100 - (tick - m.lastSeen) * 0.7 - (d / FP) * 0.8 + (m.kind === "mbt" ? 25 : 15);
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

        // ---------- C. MBT Role & Tactical Movement ----------
        let goal = null, prefField = null;
        let wantHalt = false, wantReverse = false, slowMove = false;

        // Optimal Front-Armor Bisector
        let faceThreatAng = undefined;
        let fSumX = 0, fSumY = 0;
        for (let ci = 0; ci < contacts.length; ci++) {
          const c = contacts[ci];
          const cs = rules.units[c.kind];
          if (cs.air) continue;
          const gDmg = Math.max(cs.gun.damage || 0, cs.secondary?.damage || 0);
          if (gDmg <= 0) continue;
          const dC = dist(u.x, u.y, c.x, c.y);
          if (dC > 34 * FP) continue;
          const w = gDmg / Math.max(4.0, dC / FP);
          const a = angleTo(u.x, u.y, c.x, c.y);
          fSumX += (fxCos(a) / FP) * w;
          fSumY += (fxSin(a) / FP) * w;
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

        if (evadeGoal) {
          goal = evadeGoal;
        } else if (!st.resupplying) {
          const inAssigned = assignedObj && dist(u.x, u.y, assignedObj.x, assignedObj.y) <= assignedObj.radius * 0.80;
          const soleOnCentre = role.mode === "centre" && isCentreAnchor && centreObj && myOnObj[centreIdx] <= 1;
          const damaged = hpRatio < 0.40 && mbts.some(m => m.id !== u.id && m.hp > u.hp + 45);
          const slotTarget = (role.mode === "centre" && cachedSlots.has(u.id))
            ? cachedSlots.get(u.id)
            : (assignedObj ? [assignedObj.x, assignedObj.y] : null);
          const brakeTicks = Math.ceil(Math.abs(u.speed) / Math.max(1, spec.accel * 2)) + 1;
          const aboutToFire = u.reload <= brakeTicks + 3;

          let nearestAlly = null, nearestAllyD = Infinity;
          for (let fi = 0; fi < aliveGround.length; fi++) {
            const f = aliveGround[fi];
            if (f.id === u.id) continue;
            const df = dist(u.x, u.y, f.x, f.y);
            if (df < nearestAllyD) { nearestAllyD = df; nearestAlly = f; }
          }

          // 1. Friendly-Fire Lane Unblock (48-deg forward-diagonal on MBT sight so front armor stays protected!)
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
            const diagOff = underEnemyMbtSight ? 560 : (isUrban ? 660 : 880);
            const sideA = angNorm(toT + diagOff * sideSign);
            let sx = u.x + fxMul(6.0 * FP, fxCos(sideA));
            let sy = u.y + fxMul(6.0 * FP, fxSin(sideA));
            if (!passableTile(sx >> FP_SHIFT, sy >> FP_SHIFT)) {
              const oppA = angNorm(toT - diagOff * sideSign);
              sx = u.x + fxMul(6.0 * FP, fxCos(oppA));
              sy = u.y + fxMul(6.0 * FP, fxSin(oppA));
            }
            goal = (soleOnCentre && centreObj) ? clampInsideObj(sx, sy, centreObj, 0.80) : clampPassable(sx, sy, 4);
          }
          // 2. Unseen Blind-Fire Sidestep & Smoke-Flank Counterplay!
          else if (tick < st.sidestepUntil && st.sidestepGoal && !bestShoot && role.mode !== "assault_kite") {
            if (dist(u.x, u.y, st.sidestepGoal[0], st.sidestepGoal[1]) > 1.5 * FP) {
              goal = st.sidestepGoal;
            } else {
              st.sidestepUntil = -1;
            }
          }
          else if ((underBlindFire || (tick - globalBlindFireTick < 80 && !globalBlindFireIsMissile)) && !bestShoot && role.mode !== "assault_kite") {
            const threatPt = globalBlindFireTarget || (nearestMem ? [nearestMem.x, nearestMem.y] : enemySpawn);
            const toThreat = angleTo(u.x, u.y, threatPt[0], threatPt[1]);
            if (globalBlindFireIsMissile || inferredEnemyMissile) {
              goal = enemySpawn; prefField = enemySpawnField;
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
          // 3. Smoke Blind-Fire Shot Window
          else if (smokeBlindTarget && aboutToFire && role.mode !== "assault_kite") {
            wantHalt = true;
          }
          // 4. Wounded MBT HP-Sharing Pullback (controlled reverse keeping front armor locked!)
          else if (damaged && !soleOnCentre && nearestThreat && nearestThreatD < 20 * FP && u.reload > brakeTicks + 8) {
            const awayA = angleTo(nearestThreat.x, nearestThreat.y, u.x, u.y);
            const rx = u.x + fxMul(6.5 * FP, fxCos(awayA));
            const ry = u.y + fxMul(6.5 * FP, fxSin(awayA));
            goal = (role.mode === "centre" && inAssigned && assignedObj)
              ? clampInsideObj(rx, ry, assignedObj, 0.82)
              : clampPassable(rx, ry, 4);
            wantReverse = true;
          }
          // 5. LIVE CLEAR SHOT: Precision Stop-and-Shoot + Armor-Safe Reload-Cycle Micro!
          else if (bestShoot) {
            const dT = bestShoot.d;
            const enemyIsSoftLong = bestShoot.c.kind === "missile" || bestShoot.c.kind === "artillery";
            const localMajority = aliveGround.length > liveGroundEnemiesInFight && liveGroundEnemiesInFight > 0;

            if (aboutToFire && dT > 5.0 * FP) {
              wantHalt = true;
            } else if (role.mode === "assault_kite" || enemyIsSoftLong) {
              if (dT > 11 * FP) {
                const toT = angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
                const cutA = angNorm(toT + 340 * slotWing);
                goal = clampPassable(bestShoot.c.x + fxMul(4.5 * FP, fxCos(cutA + 1024 * wing)), bestShoot.c.y + fxMul(4.5 * FP, fxSin(cutA + 1024 * wing)), 4);
              } else wantHalt = true;
            } else if (nearestAlly && nearestAllyD < 2.8 * FP && !soleOnCentre && !isBridge) {
              // Armor-safe anti-bunching: step forward-diagonally or reverse-diagonally so front armor stays facing enemy!
              const toT = faceThreatAng !== undefined ? faceThreatAng : angleTo(u.x, u.y, bestShoot.c.x, bestShoot.c.y);
              const awayF = angleTo(nearestAlly.x, nearestAlly.y, u.x, u.y);
              const sideSign = angDiff(toT, awayF) >= 0 ? 1 : -1;
              const safeA = angNorm(toT + 500 * sideSign);
              goal = clampPassable(u.x + fxMul(4.5 * FP, fxCos(safeA)), u.y + fxMul(4.5 * FP, fxSin(safeA)), 3);
            } else if (role.mode === "centre" && isCentreAnchor && centreObj && !inAssigned) {
              goal = slotTarget || [centreObj.x, centreObj.y];
              prefField = dist(u.x, u.y, centreObj.x, centreObj.y) > 8 * FP ? centreObj.field : null;
            } else if (!isCentreAnchor && !inAssigned && !isBridge) {
              const hereIdx = fxClamp(u.y >> FP_SHIFT, 0, H - 1) * W + fxClamp(u.x >> FP_SHIFT, 0, W - 1);
              const alreadyGoodCover = forestEdge[hereIdx] === 2 || (ground[hereIdx] - groundAt(bestShoot.c.x, bestShoot.c.y) >= (rules.heightAdvantage?.minDelta ?? 20));
              if (!alreadyGoodCover || localMajority) {
                if (!st.fireSpot || tick - st.fireSpotTick > 30) {
                  // STRICT FRONT-ARMOR CONE when under enemy MBT fire (never expose 10-armor side!)
                  const cand = findTacticalFireSpot(u, spec, bestShoot.c, aliveOwn, wing, null, underEnemyMbtSight);
                  if (cand) { st.fireSpot = cand; st.fireSpotTick = tick; }
                }
                if (st.fireSpot && dist(u.x, u.y, st.fireSpot[0], st.fireSpot[1]) > 2.2 * FP) {
                  // Double-check front-armor cone before moving under MBT sight
                  const moveAng = angleTo(u.x, u.y, st.fireSpot[0], st.fireSpot[1]);
                  if (!underEnemyMbtSight || Math.abs(angDiff(moveAng, faceThreatAng)) <= 600) {
                    goal = st.fireSpot;
                  } else {
                    wantHalt = true;
                  }
                } else if (localMajority && dT > 14 * FP) {
                  // Exploit 3v2 / 2v1 mass: forward-diagonal 42-deg advance (front armor locked!)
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
          // 6. TERRAIN-OCCLUDED ENEMY IN RANGE: Break deadlock immediately (but NEVER stall a bridge approach!)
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
            if (role.mode === "assault_kite") {
              if (role.kiteTgt) {
                const kt = role.kiteTgt;
                const toK = angleTo(u.x, u.y, kt.x, kt.y);
                const latA = angNorm(toK + 1024 * slotWing);
                goal = slotWing === 0 ? [kt.x, kt.y]
                  : clampPassable(kt.x + fxMul(6.5 * FP, fxCos(latA)), kt.y + fxMul(6.5 * FP, fxSin(latA)), 5);
              } else {
                const route = sweepRoutes.get(st.wing) || sweepRoutes.get(0);
                let wpObj = route[st.sweepIdx % route.length];
                if (dist(u.x, u.y, wpObj.pt[0], wpObj.pt[1]) < 9.5 * FP) {
                  st.sweepIdx = (st.sweepIdx + 1) % route.length;
                  st.sweepTick = tick;
                  wpObj = route[st.sweepIdx % route.length];
                }
                goal = wpObj.pt;
                prefField = (dist(u.x, u.y, wpObj.pt[0], wpObj.pt[1]) > 18 * FP) ? wpObj.field : null;
              }
            } else if (role.mode === "centre" && centreObj) {
              let tgt = slotTarget || [centreObj.x, centreObj.y];
              const dC = dist(u.x, u.y, centreObj.x, centreObj.y);

              // ANTI-CONGA-LINE OPENING MARCH on nature maps
              if (!isCentreAnchor && dC > 12 * FP && slotWing !== 0 && !isUrban) {
                const marchAxis = angleTo(u.x, u.y, centreObj.x, centreObj.y);
                const sideA = angNorm(marchAxis + 1024 * slotWing);
                const stepAhead = Math.min(dC - 4 * FP, 14 * FP);
                const latPt = clampPassable(
                  u.x + fxMul(stepAhead, fxCos(marchAxis)) + fxMul(6.2 * FP, fxCos(sideA)),
                  u.y + fxMul(stepAhead, fxSin(marchAxis)) + fxMul(6.2 * FP, fxSin(sideA)),
                  5
                );
                if (isWalkableLine(u.x, u.y, latPt[0], latPt[1], false)) tgt = latPt;
              }

              // Flank around wreck smoke to re-establish vision!
              if (!isCentreAnchor && !isBridge && smokes.length > 0 && nearestMem && (tick - nearestMem.lastSeen) < 150) {
                if (isSmokeBlockedOnly(u.x, u.y, spec.eyeHeight, nearestMem.x, nearestMem.y, 3, spec.gun.maxRange, smokes)) {
                  const toM = angleTo(centreObj.x, centreObj.y, nearestMem.x, nearestMem.y);
                  const shA = angNorm(toM + 1024 * wing);
                  tgt = clampPassable(centreObj.x + fxMul(7.8 * FP, fxCos(shA)), centreObj.y + fxMul(7.8 * FP, fxSin(shA)), 4);
                }
              }

              const dSlot = dist(u.x, u.y, tgt[0], tgt[1]);
              const needMove = isCentreAnchor
                ? (dC > centreObj.radius * 0.76 || dSlot > 2.2 * FP)
                : (dSlot > 2.4 * FP);
              if (needMove) {
                goal = tgt;
                prefField = (isCentreAnchor && dC > 8 * FP) || (isUrban && dC > 10 * FP) ? centreObj.field : null;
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
          if (st.noProg >= 70) {
            st.noProg = 0;
            st.lastX = u.x; st.lastY = u.y;
            st.path = null;
            if (role.mode === "assault_kite") st.sweepIdx = (st.sweepIdx + 1) % 5;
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
              if (Math.abs(dFace) > 75) {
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
              const drv = computeDrive(u, spec, wp[0], wp[1], aliveOwn, contacts, slowMove, wantReverse, faceThreatAng, plannedPos, wing);
              order.steer = drv.steer;
              order.throttle = drv.throttle;
            }
          }
        }

        // ---------- E. Weapons & Smoke Blind-Fire ----------
        const fireObj = bestShoot || smokeBlindTarget;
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
          const isBlind = !bestShoot && !!smokeBlindTarget;
          const ax = Math.round(fireObj.aimPt[0]);
          const ay = Math.round(fireObj.aimPt[1]);
          const wantAng = angleTo(u.x, u.y, ax, ay);
          const slewD = angDiff(u.turret, wantAng);
          let newTurret = angNorm(u.turret + fxClamp(slewD, -spec.turretRate, spec.turretRate));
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

          let aimErr = Math.abs(angDiff(newTurret, wantAng));
          if (usedSteer !== 0 && o.canMove && !isStunned && !evadeGoal) {
            const spFrac0 = fxClamp(fxDiv(Math.abs(simMove.ns), Math.max(1, spec.maxSpeed)), 0, FP);
            const spread0 = moveDisp > 0 ? Math.round((moveDisp * spFrac0) / FP) : 0;
            if (aimErr <= Math.min(spec.gun.aimTolerance, 24) && spread0 < spread) {
              order.steer = 0;
              spread = spread0;
            }
          }

          const tgtKind = isBlind ? smokeBlindTarget.m.kind : bestShoot.c.kind;
          const tgtSpec = rules.units[tgtKind];
          const hitR = tgtSpec.radius + Math.round(0.15 * FP);
          const latErr = fireObj.d * ((spread + aimErr) / FULL) * TWO_PI;

          const tightAim = aimErr <= Math.min(spec.gun.aimTolerance, 18);
          const goodAccuracy = isBlind
            ? (spread === 0 && aimErr <= 12)
            : (latErr <= hitR * 0.95 || fireObj.d < 7.0 * FP || !!evadeGoal || hpRatio < 0.25);

          let ffSafe = true;
          if (spread > 0 && rules.friendlyFire) {
            const extraPad = Math.round(fireObj.d * (spread / FULL) * TWO_PI);
            const chk2 = checkDirectBallistics(u, spec, spec.gun, ax, ay, isBlind ? smokeBlindTarget.m : bestShoot.c, aliveOwn, extraPad);
            if (!chk2.ok && chk2.reason === "ff") ffSafe = false;
          }

          if (tightAim && goodAccuracy && ffSafe) {
            order.fire = true;
            if (isBlind) {
              smokeBlindTarget.m.blindShots = (smokeBlindTarget.m.blindShots || 0) + 1;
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