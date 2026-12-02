// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Reads every instance under /input/<id>/puzzle.txt and writes its answer as
// /output/<id>/solution.txt: one line a row, '#' filled, '.' empty.
//
// Method (written from scratch for this entry):
//   1. Exact line propagation. Each row/column is solved with a dynamic
//      program over its placements: a forward table (first j blocks inside
//      the first i cells) and a backward table (last j blocks inside the
//      cells from i on). A cell is forced filled when every consistent
//      placement covers it, forced empty when none does. Lines are kept in
//      a queue and re-solved only when one of their cells changes, until
//      a fixed point, a contradiction, or a complete grid.
//   2. Backtracking search. When propagation stalls, branch on the line
//      with the fewest unknown cells: count its consistent placements
//      (capped); when the count is small, try each placement in turn,
//      otherwise try one undecided cell filled, then empty. Every trial
//      re-propagates from the changed lines only.
//   3. Determinism. The search is budgeted by work (line solves and
//      search nodes), never by the wall clock, so two executions of the
//      program produce byte-identical outputs. If a puzzle exhausts its
//      work budget, the partial grid is written with unknown cells empty:
//      a validly formatted answer, worth no points for that instance, so
//      the run still answers every instance in the stated format.
//
// Runs as `node main.ts` on Node 22 (erasable TypeScript syntax only).
// Only Node built-ins are used; nothing is read outside /input, /output
// and this program's own directory, and nothing is read from the network.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

/** Branch over a line's placements only when it has at most this many. */
const PLACEMENT_CAP = 256;
/** Cap for placement counting (anything above it counts as "many"). */
const COUNT_CAP = 4096;
/** Deterministic search-node cap per puzzle. */
const MAX_NODES_PER_PUZZLE = 40000;
/** Deterministic line-solve cap for the whole run (all 10 instances). */
const MAX_SOLVES_TOTAL = 4000000;

let solvesTotal = 0;

type Puzzle = {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
};

type State = {
  grid: Int8Array;
  rowU: Int16Array;
  colU: Int16Array;
  unknown: number;
};

function newState(w: number, h: number): State {
  return {
    grid: new Int8Array(w * h),
    rowU: new Int16Array(h).fill(w),
    colU: new Int16Array(w).fill(h),
    unknown: w * h,
  };
}

function cloneState(s: State): State {
  return { grid: s.grid.slice(), rowU: s.rowU.slice(), colU: s.colU.slice(), unknown: s.unknown };
}

function copyStateInto(from: State, to: State): void {
  to.grid.set(from.grid);
  to.rowU.set(from.rowU);
  to.colU.set(from.colU);
  to.unknown = from.unknown;
}

function setCell(s: State, w: number, y: number, x: number, v: number): void {
  const i = y * w + x;
  if (s.grid[i] !== UNKNOWN) return;
  s.grid[i] = v;
  s.unknown -= 1;
  s.rowU[y] -= 1;
  s.colU[x] -= 1;
}

/** Prefix counts of known-empty / known-filled cells in a line. */
function prefixCounts(known: Int8Array, n: number): { emptyPref: Int16Array; filledPref: Int16Array } {
  const emptyPref = new Int16Array(n + 1);
  const filledPref = new Int16Array(n + 1);
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (known[i] === FILLED ? 1 : 0);
  }
  return { emptyPref, filledPref };
}

type Analysis = {
  ok: boolean;
  k: number;
  pref: Uint8Array;
  suff: Uint8Array;
};

/**
 * Forward/backward placement tables for one line.
 * pref[i][j]: the first j blocks fit inside the first i cells.
 * suff[i][j]: the last j blocks fit inside the cells from i on.
 * Both respect the line's known cells; ok is pref[n][k].
 */
function analyze(clue: number[], known: Int8Array, n: number): Analysis {
  const k = clue.length;
  const W = k + 1;
  const pref = new Uint8Array((n + 1) * W);
  const suff = new Uint8Array((n + 1) * W);
  const { emptyPref } = prefixCounts(known, n);
  const emptyIn = (a: number, b: number): number => emptyPref[b] - emptyPref[a];

  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    pref[i * W] = known[i - 1] !== FILLED && pref[(i - 1) * W] ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (known[i - 1] !== FILLED && pref[(i - 1) * W + j]) v = 1;
      if (v === 0) {
        const s = i - c;
        if (
          s >= 0 &&
          emptyIn(s, i) === 0 &&
          (s === 0 || known[s - 1] !== FILLED) &&
          pref[(s > 0 ? s - 1 : 0) * W + (j - 1)]
        ) {
          v = 1;
        }
      }
      pref[i * W + j] = v;
    }
  }

  suff[n * W] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suff[i * W] = known[i] !== FILLED && suff[(i + 1) * W] ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const c = clue[k - j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (known[i] !== FILLED && suff[(i + 1) * W + j]) v = 1;
      if (v === 0) {
        const e = i + c;
        if (
          e <= n &&
          emptyIn(i, e) === 0 &&
          (e === n || known[e] !== FILLED) &&
          suff[(e < n ? e + 1 : n) * W + (j - 1)]
        ) {
          v = 1;
        }
      }
      suff[i * W + j] = v;
    }
  }

  return { ok: pref[n * W + k] === 1, k, pref, suff };
}

/**
 * Forced cells of a line from its placement tables: a cell is forced
 * filled when every consistent placement covers it, forced empty when
 * none does. Returns null on contradiction.
 */
function forcedCells(a: Analysis, clue: number[], known: Int8Array, n: number): Int8Array | null {
  if (!a.ok) return null;
  const { k, pref, suff } = a;
  const W = k + 1;
  const { emptyPref } = prefixCounts(known, n);
  const emptyIn = (x: number, y: number): number => emptyPref[y] - emptyPref[x];
  const out = new Int8Array(n);
  for (let p = 0; p < n; p++) {
    if (known[p] !== UNKNOWN) {
      out[p] = known[p];
      continue;
    }
    let canFill = false;
    for (let b = 0; b < k && !canFill; b++) {
      const c = clue[b];
      const sMin = Math.max(0, p - c + 1);
      const sMax = Math.min(p, n - c);
      for (let s = sMin; s <= sMax; s++) {
        if (emptyIn(s, s + c) !== 0) continue;
        if (s > 0 && known[s - 1] === FILLED) continue;
        if (s + c < n && known[s + c] === FILLED) continue;
        if (!pref[(s > 0 ? s - 1 : 0) * W + b]) continue;
        if (!suff[(s + c < n ? s + c + 1 : n) * W + (k - b - 1)]) continue;
        canFill = true;
        break;
      }
    }
    let canEmpty = false;
    for (let b = 0; b <= k && !canEmpty; b++) {
      if (pref[p * W + b] && suff[(p + 1) * W + (k - b)]) canEmpty = true;
    }
    if (!canFill && !canEmpty) return null;
    out[p] = canFill && !canEmpty ? FILLED : !canFill && canEmpty ? EMPTY : UNKNOWN;
  }
  return out;
}

/** Number of placements of a line consistent with its known cells, capped. */
function countPlacements(clue: number[], known: Int8Array, n: number, cap: number): number {
  const k = clue.length;
  const W = k + 1;
  const { emptyPref } = prefixCounts(known, n);
  const emptyIn = (x: number, y: number): number => emptyPref[y] - emptyPref[x];
  const cnt = new Float64Array((n + 1) * W);
  cnt[0] = 1;
  for (let i = 1; i <= n; i++) {
    cnt[i * W] = known[i - 1] !== FILLED && cnt[(i - 1) * W] > 0 ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = known[i - 1] !== FILLED ? cnt[(i - 1) * W + j] : 0;
      const s = i - c;
      if (s >= 0 && emptyIn(s, i) === 0 && (s === 0 || known[s - 1] !== FILLED)) {
        v += cnt[(s > 0 ? s - 1 : 0) * W + (j - 1)];
      }
      cnt[i * W + j] = Math.min(v, cap);
    }
  }
  return cnt[n * W + k];
}

/**
 * Every placement of a line (as block start positions) consistent with its
 * known cells, at most `limit` of them, in start-ascending order.
 */
function enumeratePlacements(
  a: Analysis,
  clue: number[],
  known: Int8Array,
  n: number,
  limit: number,
): number[][] {
  const { k, pref, suff } = a;
  const W = k + 1;
  const { emptyPref, filledPref } = prefixCounts(known, n);
  const emptyIn = (x: number, y: number): number => emptyPref[y] - emptyPref[x];
  const filledIn = (x: number, y: number): number => filledPref[y] - filledPref[x];
  const out: number[][] = [];
  const chosen: number[] = [];

  const rec = (b: number, pos: number): void => {
    if (out.length >= limit) return;
    if (b === k) {
      if (filledIn(pos, n) === 0) out.push(chosen.slice());
      return;
    }
    const c = clue[b];
    let rem = 0;
    for (let j = b + 1; j < k; j++) rem += clue[j] + 1;
    const sMax = n - c - rem;
    for (let s = pos; s <= sMax; s++) {
      if (filledIn(pos, s) !== 0) break;
      if (emptyIn(s, s + c) !== 0) continue;
      if (s > 0 && known[s - 1] === FILLED) continue;
      if (s + c < n && known[s + c] === FILLED) continue;
      if (!pref[(s > 0 ? s - 1 : 0) * W + b]) continue;
      if (!suff[(s + c < n ? s + c + 1 : n) * W + (k - b - 1)]) continue;
      chosen.push(s);
      rec(b + 1, s + c + 1);
      chosen.pop();
      if (out.length >= limit) return;
    }
  };
  rec(0, 0);
  return out;
}

type PropResult = 'solved' | 'stuck' | 'contradiction' | 'budget';

/**
 * Propagate to a fixed point from the seeded lines. Lines are re-solved
 * only when one of their cells changes (the queue carries them, each at
 * most once at a time). Returns the run's status; the state is updated
 * in place.
 */
function propagate(p: Puzzle, s: State, seed: number[]): PropResult {
  const { width: w, height: h } = p;
  const total = h + w;
  const inQ = new Uint8Array(total);
  const queue: number[] = [];
  const push = (id: number): void => {
    if (!inQ[id]) {
      inQ[id] = 1;
      queue.push(id);
    }
  };
  for (const id of seed) push(id);
  const knownLine = new Int8Array(Math.max(w, h));
  let head = 0;
  while (head < queue.length) {
    const id = queue[head];
    head += 1;
    inQ[id] = 0;
    const isRow = id < h;
    const n = isRow ? w : h;
    const clue = isRow ? p.rows[id] : p.cols[id - h];
    for (let i = 0; i < n; i++) {
      knownLine[i] = isRow ? s.grid[id * w + i] : s.grid[i * w + (id - h)];
    }
    solvesTotal += 1;
    if (solvesTotal > MAX_SOLVES_TOTAL) return 'budget';
    const a = analyze(clue, knownLine, n);
    if (!a.ok) return 'contradiction';
    const forced = forcedCells(a, clue, knownLine, n);
    if (forced === null) return 'contradiction';
    for (let i = 0; i < n; i++) {
      if (forced[i] !== UNKNOWN && knownLine[i] === UNKNOWN) {
        const y = isRow ? id : i;
        const x = isRow ? i : id - h;
        setCell(s, w, y, x, forced[i]);
        push(isRow ? h + x : y);
      }
    }
    if (s.unknown === 0) return 'solved';
  }
  return s.unknown === 0 ? 'solved' : 'stuck';
}

let nodesUsed = 0;
let budgetHit = false;

/** Depth-first search from a propagated fixed point. True when solved. */
function dfs(p: Puzzle, s: State): boolean {
  if (budgetHit) return false;
  if (s.unknown === 0) return true;
  nodesUsed += 1;
  if (nodesUsed > MAX_NODES_PER_PUZZLE) {
    budgetHit = true;
    return false;
  }
  const { width: w, height: h } = p;
  let bestId = -1;
  let bestU = Infinity;
  for (let y = 0; y < h; y++) {
    const u = s.rowU[y];
    if (u > 0 && u < bestU) {
      bestU = u;
      bestId = y;
    }
  }
  for (let x = 0; x < w; x++) {
    const u = s.colU[x];
    if (u > 0 && u < bestU) {
      bestU = u;
      bestId = h + x;
    }
  }
  if (bestId < 0) return s.unknown === 0;
  const isRow = bestId < h;
  const n = isRow ? w : h;
  const clue = isRow ? p.rows[bestId] : p.cols[bestId - h];
  const known = new Int8Array(n);
  for (let i = 0; i < n; i++) {
    known[i] = isRow ? s.grid[bestId * w + i] : s.grid[i * w + (bestId - h)];
  }
  const a = analyze(clue, known, n);
  if (!a.ok) return false;
  const count = countPlacements(clue, known, n, COUNT_CAP);
  if (count === 0) return false;

  if (count <= PLACEMENT_CAP) {
    const placements = enumeratePlacements(a, clue, known, n, PLACEMENT_CAP);
    for (const starts of placements) {
      if (budgetHit) return false;
      const child = cloneState(s);
      const seed: number[] = [bestId];
      const lineVal = new Int8Array(n).fill(EMPTY);
      for (let b = 0; b < clue.length; b++) {
        for (let t = 0; t < clue[b]; t++) lineVal[starts[b] + t] = FILLED;
      }
      for (let i = 0; i < n; i++) {
        if (known[i] === UNKNOWN) {
          const y = isRow ? bestId : i;
          const x = isRow ? i : bestId - h;
          setCell(child, w, y, x, lineVal[i]);
          seed.push(isRow ? h + x : y);
        }
      }
      const r = propagate(p, child, seed);
      if (r === 'solved') {
        copyStateInto(child, s);
        return true;
      }
      if (r === 'budget') {
        budgetHit = true;
        return false;
      }
      if (r === 'stuck' && dfs(p, child)) {
        copyStateInto(child, s);
        return true;
      }
    }
    return false;
  }

  let cell = -1;
  for (let i = 0; i < n; i++) {
    if (known[i] === UNKNOWN) {
      cell = i;
      break;
    }
  }
  if (cell < 0) return false;
  const y0 = isRow ? bestId : cell;
  const x0 = isRow ? cell : bestId - h;
  for (const v of [FILLED, EMPTY]) {
    if (budgetHit) return false;
    const child = cloneState(s);
    setCell(child, w, y0, x0, v);
    const r = propagate(p, child, [bestId, isRow ? h + x0 : y0]);
    if (r === 'solved') {
      copyStateInto(child, s);
      return true;
    }
    if (r === 'budget') {
      budgetHit = true;
      return false;
    }
    if (r === 'stuck' && dfs(p, child)) {
      copyStateInto(child, s);
      return true;
    }
  }
  return false;
}

function solvePuzzle(p: Puzzle): { grid: Int8Array; solved: boolean } {
  nodesUsed = 0;
  budgetHit = false;
  const s = newState(p.width, p.height);
  const seed: number[] = [];
  for (let i = 0; i < p.height + p.width; i++) seed.push(i);
  const r = propagate(p, s, seed);
  if (r === 'solved') return { grid: s.grid, solved: true };
  if (r === 'stuck' && dfs(p, s)) return { grid: s.grid, solved: true };
  return { grid: s.grid, solved: false };
}

function readPuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(I, { withFileTypes: true })
  .filter((d) => d.isDirectory())
  .map((d) => d.name)
  .sort();
for (const id of ids) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid } = solvePuzzle(puzzle);
  const out: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
