(() => {
"use strict";

let CELL = 15;

let activePalette = [];

function medianCut(pixels, n) {
  if (pixels.length === 0) return [[0, 0, 0]];
  const boxes = [pixels];

  while (boxes.length < n) {
    let bestIdx = 0, bestRange = -1;
    for (let i = 0; i < boxes.length; i++) {
      const b = boxes[i];
      if (b.length < 2) continue;
      for (let ch = 0; ch < 3; ch++) {
        let lo = 255, hi = 0;
        for (const p of b) { if (p[ch] < lo) lo = p[ch]; if (p[ch] > hi) hi = p[ch]; }
        const range = hi - lo;
        if (range > bestRange) { bestRange = range; bestIdx = i; }
      }
    }
    if (bestRange <= 0) break;

    const box = boxes[bestIdx];
    let splitCh = 0, splitRange = -1;
    for (let ch = 0; ch < 3; ch++) {
      let lo = 255, hi = 0;
      for (const p of box) { if (p[ch] < lo) lo = p[ch]; if (p[ch] > hi) hi = p[ch]; }
      if (hi - lo > splitRange) { splitRange = hi - lo; splitCh = ch; }
    }

    box.sort((a, b) => a[splitCh] - b[splitCh]);
    const mid = box.length >> 1;
    boxes[bestIdx] = box.slice(0, mid);
    boxes.push(box.slice(mid));
  }

  return boxes.map(b => {
    let r = 0, g = 0, bl = 0;
    for (const p of b) { r += p[0]; g += p[1]; bl += p[2]; }
    const len = b.length;
    return [Math.round(r / len), Math.round(g / len), Math.round(bl / len)];
  });
}

function buildPaletteFromImage(imgData, w, h, n) {
  const pixels = [];
  for (let i = 0; i < w * h; i++) {
    const off = i * 4;
    if (imgData[off + 3] < 30) continue;
    pixels.push([imgData[off], imgData[off + 1], imgData[off + 2]]);
  }
  if (pixels.length === 0) return [[0, 0, 0]];

  const sample = pixels.length > 10000
    ? pixels.filter((_, i) => i % Math.ceil(pixels.length / 10000) === 0)
    : pixels;

  return medianCut(sample, n);
}

const SHAPES = {
  I: [[0,0],[1,0],[2,0],[3,0]],
  O: [[0,0],[1,0],[0,1],[1,1]],
  T: [[0,0],[1,0],[2,0],[1,1]],
  S: [[1,0],[2,0],[0,1],[1,1]],
  Z: [[0,0],[1,0],[1,1],[2,1]],
  J: [[0,0],[0,1],[1,1],[2,1]],
  L: [[2,0],[0,1],[1,1],[2,1]]
};

function rotateCW(cells) {
  const my = Math.max(...cells.map(c => c[1]));
  return cells.map(([x, y]) => [my - y, x]);
}

function normalize(cells) {
  const mx = Math.min(...cells.map(c => c[0]));
  const my = Math.min(...cells.map(c => c[1]));
  return cells.map(([x, y]) => [x - mx, y - my]).sort((a, b) => a[1] - b[1] || a[0] - b[0]);
}

const VARIANTS = [];
for (const name of Object.keys(SHAPES)) {
  let cells = SHAPES[name];
  const seen = new Set();
  for (let r = 0; r < 4; r++) {
    const norm = normalize(cells);
    const key = norm.map(c => c.join(",")).join("|");
    if (!seen.has(key)) {
      seen.add(key);
      for (const [ax, ay] of norm) {
        VARIANTS.push({
          name,
          offsets: norm.map(([x, y]) => [x - ax, y - ay])
        });
      }
    }
    cells = rotateCW(cells);
  }
}

let numColors = 32;

function nearestPalette(r, g, b) {
  let best = 0, bestD = Infinity;
  for (let i = 0; i < activePalette.length; i++) {
    const p = activePalette[i];
    const dr = r - p[0], dg = g - p[1], db = b - p[2];
    const d = dr * dr + dg * dg + db * db;
    if (d < bestD) { bestD = d; best = i; }
  }
  return best;
}

const gc = document.getElementById("game");
const gx = gc.getContext("2d");
const pc = document.getElementById("preview");
const pctx = pc.getContext("2d");
const bpmSlider = document.getElementById("bpmSlider");
const bpmLabel = document.getElementById("bpmValue");
const startBtn = document.getElementById("startBtn");

let gridW, gridH;
let target = null;
let board = null;
let rawImgData = null;
let rawImgW = 0, rawImgH = 0;
let buildTally = null;
let queue = [];
let totalPieces = 0;
let placedCount = 0;
let running = false;
let planning = false;
let planToken = 0;
const pieceTally = { I: 0, O: 0, T: 0, S: 0, Z: 0, J: 0, L: 0 };
const PIECE_DISPLAY_COLORS = {
  I: "#00e5ff", O: "#ffe600", T: "#bb00ff",
  S: "#00e640", Z: "#ff2020", J: "#2060ff", L: "#ff8c00"
};
let anim = null;
let lastBeat = 0;

function resize() {
  gc.width = innerWidth;
  gc.height = innerHeight;
  gridW = Math.floor(gc.width / CELL);
  gridH = Math.floor(gc.height / CELL);
}
addEventListener("resize", () => { resize(); render(); });
resize();

const colorSlider = document.getElementById("colorSlider");
const colorLabel = document.getElementById("colorValue");

const sizeSlider = document.getElementById("sizeSlider");
const sizeLabel = document.getElementById("sizeValue");

bpmSlider.oninput = () => { bpmLabel.textContent = bpmSlider.value; };
sizeSlider.oninput = () => {
  sizeLabel.textContent = sizeSlider.value;
  CELL = +sizeSlider.value;
  resize();
  if (rawImgData) requantize();
  else render();
};
colorSlider.oninput = () => {
  colorLabel.textContent = colorSlider.value;
  numColors = +colorSlider.value;
  if (rawImgData) requantize();
};
document.getElementById("loadBtn").onclick = () => document.getElementById("fileInput").click();
document.getElementById("fileInput").onchange = e => {
  const f = e.target.files[0];
  if (!f) return;
  const img = new Image();
  img.onload = () => loadImage(img);
  img.src = URL.createObjectURL(f);
};
startBtn.onclick = toggleRun;

function loadImage(img) {
  rawImgW = Math.min(img.width, gridW);
  rawImgH = Math.min(img.height, gridH);

  const tmp = document.createElement("canvas");
  tmp.width = rawImgW; tmp.height = rawImgH;
  const tc = tmp.getContext("2d");
  tc.drawImage(img, 0, 0, rawImgW, rawImgH);
  rawImgData = tc.getImageData(0, 0, rawImgW, rawImgH).data;

  requantize();
}

function requantize() {
  const iw = rawImgW, ih = rawImgH;
  const px = rawImgData;
  activePalette = buildPaletteFromImage(px, iw, ih, numColors);
  const ox = Math.floor((gridW - iw) / 2);
  const oy = Math.floor((gridH - ih) / 2);

  target = Array.from({ length: gridH }, () => new Int16Array(gridW).fill(-1));
  for (let y = 0; y < ih; y++) {
    for (let x = 0; x < iw; x++) {
      const i = (y * iw + x) * 4;
      if (px[i + 3] < 30) continue;
      target[y + oy][x + ox] = nearestPalette(px[i], px[i + 1], px[i + 2]);
    }
  }

  pc.width = iw;
  pc.height = ih;
  pc.style.width = Math.min(280, iw * 2) + "px";
  pc.style.height = "auto";
  pc.classList.add("visible");
  const pd = pctx.createImageData(iw, ih);
  for (let y = 0; y < ih; y++) {
    for (let x = 0; x < iw; x++) {
      const ci = target[y + oy][x + ox];
      if (ci < 0) continue;
      const i = (y * iw + x) * 4;
      pd.data[i] = activePalette[ci][0];
      pd.data[i + 1] = activePalette[ci][1];
      pd.data[i + 2] = activePalette[ci][2];
      pd.data[i + 3] = 255;
    }
  }
  pctx.putImageData(pd, 0, 0);

  initBoard();
  queue = [];
  totalPieces = 0;
  placedCount = 0;
  render();
}

function initBoard() {
  board = Array.from({ length: gridH }, () => new Int16Array(gridW).fill(-1));
}

function topoSortQueue(q) {
  const n = q.length;
  if (n < 2) return q;

  const adj = Array.from({ length: n }, () => []);
  const indeg = new Int32Array(n);
  const edgeSet = new Set();

  const colMap = new Map();
  for (let i = 0; i < n; i++) {
    const seen = new Map();
    for (const [cx, cy] of q[i].cells) {
      if (!seen.has(cx) || cy > seen.get(cx)) seen.set(cx, cy);
    }
    for (const [col, maxY] of seen) {
      if (!colMap.has(col)) colMap.set(col, []);
      colMap.get(col).push({ i, maxY });
    }
  }

  for (const pieces of colMap.values()) {
    pieces.sort((a, b) => b.maxY - a.maxY);
    for (let k = 0; k < pieces.length - 1; k++) {
      const from = pieces[k].i, to = pieces[k + 1].i;
      const key = from * n + to;
      if (!edgeSet.has(key)) {
        edgeSet.add(key);
        adj[from].push(to);
        indeg[to]++;
      }
    }
  }

  const sorted = [];
  const bfs = [];
  const prio = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    let sx = 0, sy = 0;
    for (const [cx, cy] of q[i].cells) { sx += cx; sy += cy; }
    const mx = Math.floor((sx / q[i].cells.length) * 997);
    const my = Math.floor((sy / q[i].cells.length) * 991);
    prio[i] = pseudo01((mx * 73856093) ^ (my * 19349663) ^ (i * 83492791));
  }
  for (let i = 0; i < n; i++) {
    if (indeg[i] === 0) bfs.push(i);
  }
  const done = new Uint8Array(n);
  while (bfs.length) {
    let best = 0;
    for (let i = 1; i < bfs.length; i++) {
      if (prio[bfs[i]] > prio[bfs[best]]) best = i;
    }
    const u = bfs[best];
    bfs[best] = bfs[bfs.length - 1];
    bfs.pop();
    done[u] = 1;
    sorted.push(q[u]);
    for (const v of adj[u]) {
      if (--indeg[v] === 0) bfs.push(v);
    }
  }
  for (let i = 0; i < n; i++) {
    if (!done[i]) sorted.push(q[i]);
  }
  return sorted;
}

function countFreeConnected(sx, sy, used) {
  if (sx < 0 || sx >= gridW || sy < 0 || sy >= gridH || used[sy][sx]) return 999;
  let count = 0;
  const q = [sx, sy];
  const vis = new Set();
  vis.add(sy * gridW + sx);
  let qi = 0;
  while (qi < q.length && count < 5) {
    const x = q[qi++], y = q[qi++];
    count++;
    if (x > 0        && !used[y][x-1] && !vis.has(y*gridW+x-1))       { vis.add(y*gridW+x-1);       q.push(x-1,y); }
    if (x < gridW-1  && !used[y][x+1] && !vis.has(y*gridW+x+1))       { vis.add(y*gridW+x+1);       q.push(x+1,y); }
    if (y > 0        && !used[y-1][x] && !vis.has((y-1)*gridW+x))     { vis.add((y-1)*gridW+x);     q.push(x,y-1); }
    if (y < gridH-1  && !used[y+1][x] && !vis.has((y+1)*gridW+x))     { vis.add((y+1)*gridW+x);     q.push(x,y+1); }
  }
  return count;
}

function wouldCreateSmallIsland(abs, used) {
  for (const [cx, cy] of abs) used[cy][cx] = 1;
  let bad = false;
  const checked = new Set();
  for (let i = 0; i < abs.length && !bad; i++) {
    const [cx, cy] = abs[i];
    for (const [nx, ny] of [[cx-1,cy],[cx+1,cy],[cx,cy-1],[cx,cy+1]]) {
      if (nx < 0 || nx >= gridW || ny < 0 || ny >= gridH) continue;
      if (used[ny][nx]) continue;
      const k = ny * gridW + nx;
      if (checked.has(k)) continue;
      checked.add(k);
      const cc = countFreeConnected(nx, ny, used);
      if (cc > 0 && cc < 4) { bad = true; break; }
    }
  }
  for (const [cx, cy] of abs) used[cy][cx] = 0;
  return bad;
}

function freeCount(x, y, used) {
  let n = 0;
  if (x > 0 && !used[y][x-1]) n++;
  if (x < gridW-1 && !used[y][x+1]) n++;
  if (y > 0 && !used[y-1][x]) n++;
  if (y < gridH-1 && !used[y+1][x]) n++;
  return n;
}

function pseudo01(n) {
  let x = (n | 0) ^ 0x9e3779b9;
  x ^= x >>> 16;
  x = Math.imul(x, 0x7feb352d);
  x ^= x >>> 15;
  x = Math.imul(x, 0x846ca68b);
  x ^= x >>> 16;
  return (x >>> 0) / 4294967295;
}

function coveredTargetKeys(piece, tgt) {
  const out = [];
  for (const [cx, cy] of piece.cells) {
    if (cx >= 0 && cx < gridW && cy >= 0 && cy < gridH && tgt[cy][cx] >= 0) {
      out.push(cy * gridW + cx);
    }
  }
  return out;
}

function applyPieceToUsed(piece, used, tgt, val) {
  for (const [cx, cy] of piece.cells) {
    if (cx >= 0 && cx < gridW && cy >= 0 && cy < gridH && tgt[cy][cx] >= 0) {
      used[cy][cx] = val;
    }
  }
}

function pickNextCell(remaining, used) {
  let bestKey = -1;
  let bestFree = 5;
  let bestY = -1;
  for (const key of remaining) {
    const x = key % gridW, y = (key - x) / gridW;
    if (used[y][x]) continue;
    const f = freeCount(x, y, used);
    if (f < bestFree || (f === bestFree && y > bestY)) {
      bestFree = f;
      bestY = y;
      bestKey = key;
    }
  }
  return bestKey;
}

function countUncovered(tgt, used) {
  let n = 0;
  for (let y = 0; y < gridH; y++) {
    for (let x = 0; x < gridW; x++) {
      if (tgt[y][x] >= 0 && !used[y][x]) n++;
    }
  }
  return n;
}

function shouldYield(deadline) {
  return performance.now() >= deadline;
}

function nextDeadline() {
  return performance.now() + 10;
}

function yieldToBrowser() {
  return new Promise(resolve => setTimeout(resolve, 0));
}

async function buildQueue() {
  if (!target) return;
  queue = [];
  buildTally = { I: 0, O: 0, T: 0, S: 0, Z: 0, J: 0, L: 0 };
  const used = Array.from({ length: gridH }, () => new Uint8Array(gridW));
  const token = planToken;

  const remaining = new Set();
  for (let y = 0; y < gridH; y++)
    for (let x = 0; x < gridW; x++)
      if (target[y][x] >= 0) remaining.add(y * gridW + x);

  let deadline = nextDeadline();
  let guard = 0;
  const GUARD_LIMIT = Math.max(50000, remaining.size * 20);

  while (remaining.size > 0 && guard++ < GUARD_LIMIT) {
    if (token !== planToken) return false;
    if (shouldYield(deadline)) {
      await yieldToBrowser();
      deadline = nextDeadline();
    }

    let bestKey = pickNextCell(remaining, used);
    if (bestKey < 0) {
      break;
    }

    const bx = bestKey % gridW, by = (bestKey - bx) / gridW;
    let candidates = getPieceCandidates(bx, by, used, target, false, false);
    if (candidates.length === 0) candidates = getPieceCandidates(bx, by, used, target, true, false);
    if (candidates.length === 0) candidates = getPieceCandidates(bx, by, used, target, false, true);
    if (candidates.length === 0) candidates = getPieceCandidates(bx, by, used, target, true, true);
    if (candidates.length === 0) {
      remaining.delete(bestKey);
      continue;
    }

    const piece = candidates[0];
    const covered = coveredTargetKeys(piece, target);
    applyPieceToUsed(piece, used, target, 1);
    if (piece.name) buildTally[piece.name]++;
    for (const key of covered) remaining.delete(key);
    queue.push(piece);
  }

  const repaired = await repairHoles(used, target, queue, token);
  if (!repaired) return false;

  for (let sweep = 0; sweep < 3; sweep++) {
    const uncovered = countUncovered(target, used);
    if (uncovered === 0) break;
    const fixed = await repairHoles(used, target, queue, token);
    if (!fixed) return false;
    if (countUncovered(target, used) >= uncovered) break;
  }

  queue = topoSortQueue(queue);
  totalPieces = queue.length;
  placedCount = 0;
  return true;
}

async function repairHoles(used, tgt, q, token) {
  const owner = Array.from({ length: gridH }, () => new Int32Array(gridW).fill(-1));
  for (let i = 0; i < q.length; i++) {
    for (const [cx, cy] of q[i].cells) {
      if (tgt[cy][cx] >= 0) owner[cy][cx] = i;
    }
  }

  let prevUncovered = countUncovered(tgt, used);
  let deadline = nextDeadline();
  for (let pass = 0; pass < 8; pass++) {
    if (token !== planToken) return false;
    let found = false;
    const radius = Math.min(6, 2 + pass);
    for (let y = gridH - 1; y >= 0; y--) {
      if (token !== planToken) return false;
      if (shouldYield(deadline)) {
        await yieldToBrowser();
        deadline = nextDeadline();
      }
      for (let x = 0; x < gridW; x++) {
        if (token !== planToken) return false;
        if (tgt[y][x] < 0 || used[y][x]) continue;
        found = true;

        const toUndo = new Set();
        for (let dy = -radius; dy <= radius; dy++) {
          for (let dx = -radius; dx <= radius; dx++) {
            const nx = x + dx, ny = y + dy;
            if (nx >= 0 && nx < gridW && ny >= 0 && ny < gridH && owner[ny][nx] >= 0)
              toUndo.add(owner[ny][nx]);
          }
        }

        for (const idx of toUndo) {
          if (!q[idx]) continue;
          if (q[idx].name && buildTally && buildTally[q[idx].name] > 0) buildTally[q[idx].name]--;
          applyPieceToUsed(q[idx], used, tgt, 0);
          for (const [cx, cy] of q[idx].cells)
            if (tgt[cy][cx] >= 0) owner[cy][cx] = -1;
          q[idx] = null;
        }

        const cells = [];
        for (let sy = Math.max(0, y - (radius + 1)); sy <= Math.min(gridH - 1, y + (radius + 1)); sy++)
          for (let sx = Math.max(0, x - (radius + 1)); sx <= Math.min(gridW - 1, x + (radius + 1)); sx++)
            if (!used[sy][sx] && tgt[sy][sx] >= 0) cells.push(sy * gridW + sx);

        const local = new Set(cells);
        while (local.size > 0) {
          if (token !== planToken) return false;
          if (shouldYield(deadline)) {
            await yieldToBrowser();
            deadline = nextDeadline();
          }
          let bestKey = -1, bestF = 5;
          for (const key of local) {
            const lx = key % gridW, ly = (key - lx) / gridW;
            if (used[ly][lx]) { local.delete(key); continue; }
            const f = freeCount(lx, ly, used);
            if (f < bestF) { bestF = f; bestKey = key; }
          }
          if (bestKey < 0) break;
          const lx = bestKey % gridW, ly = (bestKey - lx) / gridW;
          local.delete(bestKey);
          if (used[ly][lx]) continue;

          let piece = fitPiece(lx, ly, used, tgt, false, true);
          if (!piece) piece = fitPiece(lx, ly, used, tgt, true, true);
          if (piece) {
            const ni = q.length;
            q.push(piece);
            applyPieceToUsed(piece, used, tgt, 1);
            for (const [cx, cy] of piece.cells)
              if (tgt[cy][cx] >= 0) { owner[cy][cx] = ni; local.delete(cy * gridW + cx); }
            if (piece.name && buildTally) buildTally[piece.name]++;
          }
        }
      }
    }
    if (!found) break;
    const uncovered = countUncovered(tgt, used);
    if (uncovered === 0) break;
    if (uncovered >= prevUncovered && pass >= 6) break;
    prevUncovered = uncovered;
  }

  // Hard closure: if any target holes remain, retile around each hole
  // with an expanding radius until that hole is covered.
  const maxRadius = Math.max(gridW, gridH);
  let closeAttempts = 0;
  while (countUncovered(tgt, used) > 0 && closeAttempts++ < 128) {
    if (token !== planToken) return false;
    if (shouldYield(deadline)) {
      await yieldToBrowser();
      deadline = nextDeadline();
    }

    let hx = -1, hy = -1;
    for (let y = gridH - 1; y >= 0 && hy < 0; y--) {
      for (let x = 0; x < gridW; x++) {
        if (tgt[y][x] >= 0 && !used[y][x]) { hx = x; hy = y; break; }
      }
    }
    if (hy < 0) break;

    let fixed = false;
    for (let radius = 3; radius <= maxRadius; radius += 2) {
      if (token !== planToken) return false;
      if (shouldYield(deadline)) {
        await yieldToBrowser();
        deadline = nextDeadline();
      }

      const toUndo = new Set();
      for (let dy = -radius; dy <= radius; dy++) {
        for (let dx = -radius; dx <= radius; dx++) {
          const nx = hx + dx, ny = hy + dy;
          if (nx >= 0 && nx < gridW && ny >= 0 && ny < gridH && owner[ny][nx] >= 0) {
            toUndo.add(owner[ny][nx]);
          }
        }
      }

      for (const idx of toUndo) {
        if (!q[idx]) continue;
        if (q[idx].name && buildTally && buildTally[q[idx].name] > 0) buildTally[q[idx].name]--;
        applyPieceToUsed(q[idx], used, tgt, 0);
        for (const [cx, cy] of q[idx].cells)
          if (tgt[cy][cx] >= 0) owner[cy][cx] = -1;
        q[idx] = null;
      }

      const cells = [];
      for (let sy = Math.max(0, hy - (radius + 1)); sy <= Math.min(gridH - 1, hy + (radius + 1)); sy++) {
        for (let sx = Math.max(0, hx - (radius + 1)); sx <= Math.min(gridW - 1, hx + (radius + 1)); sx++) {
          if (!used[sy][sx] && tgt[sy][sx] >= 0) cells.push(sy * gridW + sx);
        }
      }

      const local = new Set(cells);
      while (local.size > 0) {
        if (token !== planToken) return false;
        if (shouldYield(deadline)) {
          await yieldToBrowser();
          deadline = nextDeadline();
        }
        let bestKey = -1, bestF = 5;
        for (const key of local) {
          const lx = key % gridW, ly = (key - lx) / gridW;
          if (used[ly][lx]) { local.delete(key); continue; }
          const f = freeCount(lx, ly, used);
          if (f < bestF) { bestF = f; bestKey = key; }
        }
        if (bestKey < 0) break;
        const lx = bestKey % gridW, ly = (bestKey - lx) / gridW;
        local.delete(bestKey);
        if (used[ly][lx]) continue;

        let piece = fitPiece(lx, ly, used, tgt, false, true);
        if (!piece) piece = fitPiece(lx, ly, used, tgt, true, true);
        if (!piece) continue;

        const ni = q.length;
        q.push(piece);
        applyPieceToUsed(piece, used, tgt, 1);
        for (const [cx, cy] of piece.cells)
          if (tgt[cy][cx] >= 0) { owner[cy][cx] = ni; local.delete(cy * gridW + cx); }
        if (piece.name && buildTally) buildTally[piece.name]++;
      }

      if (used[hy][hx]) {
        fixed = true;
        break;
      }
    }
    if (!fixed) break;
  }

  const filtered = q.filter(p => p !== null);
  q.length = 0;
  for (const p of filtered) q.push(p);
  return true;
}

function fitPiece(ax, ay, used, tgt, allowOutside, includeRisky) {
  const candidates = getPieceCandidates(ax, ay, used, tgt, allowOutside, includeRisky);
  if (candidates.length === 0) return null;
  return candidates[0];
}

function getPieceCandidates(ax, ay, used, tgt, allowOutside, includeRisky) {
  const safe = [];
  const risky = [];
  for (const v of VARIANTS) {
    const abs = [];
    const counts = {};
    let ok = true;
    let inTarget = 0;

    for (const [dx, dy] of v.offsets) {
      const cx = ax + dx, cy = ay + dy;
      if (cx < 0 || cx >= gridW || cy < 0 || cy >= gridH) {
        ok = false;
        break;
      }
      const onTarget = tgt[cy][cx] >= 0;
      if (onTarget && used[cy][cx]) {
        ok = false;
        break;
      }
      if (!onTarget) {
        if (!allowOutside) { ok = false; break; }
      } else {
        inTarget++;
        const c = tgt[cy][cx];
        counts[c] = (counts[c] || 0) + 1;
      }
      abs.push([cx, cy]);
    }
    if (!ok || inTarget === 0) continue;

    let maxN = 0, dom = 0;
    for (const c in counts) {
      if (counts[c] > maxN) { maxN = counts[c]; dom = +c; }
    }

    let balanceBonus = 0;
    if (buildTally) {
      const vals = Object.values(buildTally);
      const avg = vals.reduce((a, b) => a + b, 0) / 7;
      const tc = buildTally[v.name] || 0;
      balanceBonus = Math.max(0, (avg - tc) * 3);
    }
    const score = inTarget * 50 + maxN * 5 + balanceBonus * 10;
    const entry = { cells: abs, colorIdx: dom, name: v.name, score, inTarget, maxN };
    if (!wouldCreateSmallIsland(abs, used)) {
      safe.push(entry);
    } else if (includeRisky) {
      // Penalize risky options but keep them available for backtracking branches.
      entry.score -= 1000;
      risky.push(entry);
    }
  }

  safe.sort((a, b) => {
    if (b.score !== a.score) return b.score - a.score;
    const ta = buildTally ? (buildTally[a.name] || 0) : 0;
    const tb = buildTally ? (buildTally[b.name] || 0) : 0;
    if (ta !== tb) return ta - tb;
    if (b.inTarget !== a.inTarget) return b.inTarget - a.inTarget;
    if (b.maxN !== a.maxN) return b.maxN - a.maxN;
    const order = { I: 0, O: 1, T: 2, S: 3, Z: 4, J: 5, L: 6 };
    return order[a.name] - order[b.name];
  });
  if (!includeRisky) return safe;
  for (const p of risky) safe.push(p);
  return safe;
}

async function toggleRun() {
  if (!target) { alert("Load an image first."); return; }
  if (running || planning) {
    running = false;
    planning = false;
    planToken++;
    startBtn.textContent = "Start";
    return;
  }

  planning = true;
  planToken++;
  const myToken = planToken;
  startBtn.textContent = "Planning...";
  initBoard();
  for (const k in pieceTally) pieceTally[k] = 0;
  render();

  const ok = await buildQueue();
  if (!ok || myToken !== planToken) {
    planning = false;
    startBtn.textContent = "Start";
    return;
  }

  planning = false;
  running = true;
  startBtn.textContent = "Stop";
  lastBeat = 0;
  anim = null;
  requestAnimationFrame(loop);
}

function loop(ts) {
  if (!running) { render(); return; }

  const bpm = +bpmSlider.value;
  const interval = 60000 / bpm;
  const animDur = interval * 0.75;

  if (anim) {
    anim.t = Math.min((ts - anim.start) / animDur, 1);
    if (anim.t >= 1) {
      commitPiece(anim);
      anim = null;
    }
    render();
    requestAnimationFrame(loop);
    return;
  }

  if (!lastBeat || ts - lastBeat >= interval) {
    lastBeat = ts;
    if (queue.length) {
      const p = queue.shift();
      const hOff = ((p.cells[0][0] * 31 + p.cells[0][1] * 17) % 9) - 4;
      let spawnY = -3;
      for (const [cx, cy] of p.cells) {
        for (let sy = cy - 1; sy >= 0; sy--) {
          if (board[sy][cx] >= 0) { spawnY = Math.max(spawnY, sy + 1); break; }
        }
      }
      spawnY = Math.min(spawnY, Math.min(...p.cells.map(c => c[1]))) - 2;
      anim = {
        cells: p.cells,
        colorIdx: p.colorIdx,
        name: p.name,
        start: ts,
        t: 0,
        hOffset: hOff,
        spawnY: Math.min(spawnY, -2)
      };
    } else {
      running = false;
      startBtn.textContent = "Start";
    }
  }

  render();
  requestAnimationFrame(loop);
}

function commitPiece(a) {
  placedCount++;
  if (a.name && pieceTally[a.name] !== undefined) pieceTally[a.name]++;
  for (const [cx, cy] of a.cells) {
    if (cy >= 0 && cy < gridH && cx >= 0 && cx < gridW && target[cy][cx] >= 0) {
      board[cy][cx] = target[cy][cx];
    }
  }
}

function easeOut(t) { return 1 - (1 - t) * (1 - t); }

function render() {
  gx.fillStyle = "#111";
  gx.fillRect(0, 0, gc.width, gc.height);

  gx.strokeStyle = "rgba(255,255,255,0.02)";
  gx.lineWidth = 0.5;
  for (let x = 0; x <= gridW; x++) {
    gx.beginPath(); gx.moveTo(x * CELL, 0); gx.lineTo(x * CELL, gridH * CELL); gx.stroke();
  }
  for (let y = 0; y <= gridH; y++) {
    gx.beginPath(); gx.moveTo(0, y * CELL); gx.lineTo(gridW * CELL, y * CELL); gx.stroke();
  }

  if (anim) {
    gx.globalAlpha = 0.1 + 0.15 * anim.t;
    for (const [cx, cy] of anim.cells) {
      const c = activePalette[anim.colorIdx] || [0,0,0];
      gx.fillStyle = `rgb(${c[0]},${c[1]},${c[2]})`;
      gx.fillRect(cx * CELL, cy * CELL, CELL, CELL);
    }
    gx.globalAlpha = 1;

    const SLIDE = 0.25;
    const topY = anim.spawnY * CELL;
    for (const [cx, cy] of anim.cells) {
      const destX = cx * CELL;
      const destY = cy * CELL;
      let curX, curY;

      if (anim.t <= SLIDE) {
        const st = easeOut(anim.t / SLIDE);
        curX = (cx * CELL + anim.hOffset * CELL) * (1 - st) + destX * st;
        curY = topY;
      } else {
        const dt = easeOut((anim.t - SLIDE) / (1 - SLIDE));
        curX = destX;
        curY = topY + (destY - topY) * dt;
      }
      drawBlock(curX, curY, anim.colorIdx, 0.5 + 0.5 * anim.t);
    }
  }

  if (board) {
    for (let y = 0; y < gridH; y++) {
      for (let x = 0; x < gridW; x++) {
        if (board[y][x] >= 0) drawBlock(x * CELL, y * CELL, board[y][x], 1);
      }
    }
  }

  if (totalPieces > 0) {
    const statX = 12, statY = gc.height - 14;
    gx.font = "11px monospace";
    gx.fillStyle = "rgba(255,255,255,0.4)";
    gx.fillText(`${placedCount} / ${totalPieces}`, statX, statY);

    const names = ["I","O","T","S","Z","J","L"];
    let tx = statX;
    const ty = statY - 18;
    for (const n of names) {
      gx.fillStyle = PIECE_DISPLAY_COLORS[n];
      gx.globalAlpha = 0.8;
      gx.fillText(n, tx, ty);
      gx.fillStyle = "rgba(255,255,255,0.5)";
      gx.fillText(`:${pieceTally[n]}`, tx + 7, ty);
      gx.globalAlpha = 1;
      const w = gx.measureText(`${n}:${pieceTally[n]}`).width;
      tx += w + 10;
    }
  }
}

function drawBlock(px, py, ci, alpha) {
  const c = activePalette[ci] || [0,0,0];
  gx.globalAlpha = alpha;
  gx.fillStyle = `rgb(${c[0]},${c[1]},${c[2]})`;
  gx.fillRect(px, py, CELL, CELL);
  gx.fillStyle = "rgba(255,255,255,0.15)";
  gx.fillRect(px, py, CELL, 1);
  gx.fillRect(px, py, 1, CELL);
  gx.fillStyle = "rgba(0,0,0,0.22)";
  gx.fillRect(px + CELL - 1, py, 1, CELL);
  gx.fillRect(px, py + CELL - 1, CELL, 1);
  gx.globalAlpha = 1;
}

render();

})();
