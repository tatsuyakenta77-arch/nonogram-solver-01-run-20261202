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
//   2. Probing. At a stuck node, each undecided cell of the most
//      constrained line is tried both ways with propagation: a value that
//      contradicts proves the other value. Deductions are applied and the
//      probe repeats until it stalls, solves, or contradicts.
//   3. Backtracking search. When probing stalls, branch on the line with
//      the fewest consistent placements: try each placement in turn when
//      there are few, otherwise try one undecided cell filled, then empty.
//      Every trial re-propagates from the changed lines only.
//   4. Determinism. The search is budgeted by work (line solves, search
//      nodes, probe trials), never by the wall clock, so two executions of
//      the program produce byte-identical outputs. If a puzzle exhausts
//      its work budget, the partial grid is written with unknown cells
//      empty: a validly formatted answer, worth no points for that
//      instance, so the run still answers every instance in the stated
//      format.
//
// Runs as `node main.ts` on Node 22 (erasable TypeScript syntax only).
// Only Node built-ins are used; nothing is read outside /input, /output
// and this program's own directory, and nothing is read from the network.

import { chmodSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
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
/** Deterministic line-solve cap per puzzle and for the whole run. */
const MAX_SOLVES_PER_PUZZLE = 200000;
const MAX_SOLVES_TOTAL = 750000;
/** Probe only at shallow search depths (root and just below it). */
const PROBE_MAX_DEPTH = 3;
/** Deterministic probe-trial cap per puzzle. */
const PROBE_TRIALS_PER_PUZZLE = 20000;
/** Most undecided cells probed in one probe round. */
const PROBE_CELLS_PER_ROUND = 48;
/** Most probe rounds in one probe call. */
const PROBE_MAX_ROUNDS = 100;

/** Largest line length / clue count the scratch buffers support. */
const SCR_N = 256;
const SCR_K = 128;

/**
 * Shared scratch buffers for the line DP. analyze() fills them and the
 * helpers read them; every use consumes them before the next analyze()
 * call, and no call is re-entrant, so sharing is safe.
 */
const SCR = {
  pref: new Uint8Array((SCR_N + 1) * (SCR_K + 1)),
  suff: new Uint8Array((SCR_N + 1) * (SCR_K + 1)),
  emptyPref: new Int16Array(SCR_N + 1),
  filledPref: new Int16Array(SCR_N + 1),
  forced: new Int8Array(SCR_N),
  cnt: new Float64Array((SCR_N + 1) * (SCR_K + 1)),
  diff: new Int16Array(SCR_N + 1),
};

let solvesTotal = 0;
let solvesPuzzle = 0;
let solveBudgetHit = false;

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

/**
 * Forward/backward placement tables for one line, written into SCR.
 * pref[i][j]: the first j blocks fit inside the first i cells.
 * suff[i][j]: the last j blocks fit inside the cells from i on.
 * Both respect the line's known cells. Returns false on contradiction.
 */
function analyze(clue: number[], known: Int8Array, n: number): boolean {
  solvesTotal += 1;
  solvesPuzzle += 1;
  if (solvesTotal > MAX_SOLVES_TOTAL || solvesPuzzle > MAX_SOLVES_PER_PUZZLE) {
    solveBudgetHit = true;
  }
  const k = clue.length;
  const W = k + 1;
  const { pref, suff, emptyPref, filledPref } = SCR;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (known[i] === FILLED ? 1 : 0);
  }
  // Boundary cells: no block fits in zero cells (SCR is reused, so set them).
  for (let j = 0; j <= k; j++) {
    pref[j] = j === 0 ? 1 : 0;
    suff[n * W + j] = j === 0 ? 1 : 0;
  }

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
          emptyPref[i] - emptyPref[s] === 0 &&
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
          emptyPref[e] - emptyPref[i] === 0 &&
          (e === n || known[e] !== FILLED) &&
          suff[(e < n ? e + 1 : n) * W + (j - 1)]
        ) {
          v = 1;
        }
      }
      suff[i * W + j] = v;
    }
  }

  return pref[n * W + k] === 1;
}

/**
 * Forced cells of a line from the tables analyze() just wrote into SCR.
 * A cell is forced filled when every consistent placement covers it,
 * forced empty when none does. Writes into SCR.forced and returns it,
 * or null on contradiction. Callers consume the result before the next
 * analyze() call.
 */
function forcedCells(clue: number[], known: Int8Array, n: number): Int8Array | null {
  const k = clue.length;
  const W = k + 1;
  const { pref, suff, emptyPref, forced, diff } = SCR;
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let b = 0; b < k; b++) {
    const c = clue[b];
    for (let s = 0; s + c <= n; s++) {
      if (emptyPref[s + c] - emptyPref[s] !== 0) continue;
      if (s > 0 && known[s - 1] === FILLED) continue;
      if (s + c < n && known[s + c] === FILLED) continue;
      if (!pref[(s > 0 ? s - 1 : 0) * W + b]) continue;
      if (!suff[(s + c < n ? s + c + 1 : n) * W + (k - b - 1)]) continue;
      diff[s] += 1;
      diff[s + c] -= 1;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    if (known[p] !== UNKNOWN) {
      forced[p] = known[p];
      continue;
    }
    const canFill = run > 0;
    let canEmpty = false;
    for (let b = 0; b <= k && !canEmpty; b++) {
      if (pref[p * W + b] && suff[(p + 1) * W + (k - b)]) canEmpty = true;
    }
    if (!canFill && !canEmpty) return null;
    forced[p] = canFill && !canEmpty ? FILLED : !canFill && canEmpty ? EMPTY : UNKNOWN;
  }
  return forced;
}

/** Number of placements of a line consistent with its known cells, capped. */
function countPlacements(clue: number[], known: Int8Array, n: number, cap: number): number {
  const k = clue.length;
  const W = k + 1;
  const { emptyPref, cnt } = SCR;
  for (let j = 0; j <= k; j++) cnt[j] = j === 0 ? 1 : 0;
  for (let i = 1; i <= n; i++) {
    cnt[i * W] = known[i - 1] !== FILLED && cnt[(i - 1) * W] > 0 ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = known[i - 1] !== FILLED ? cnt[(i - 1) * W + j] : 0;
      const s = i - c;
      if (s >= 0 && emptyPref[i] - emptyPref[s] === 0 && (s === 0 || known[s - 1] !== FILLED)) {
        v += cnt[(s > 0 ? s - 1 : 0) * W + (j - 1)];
      }
      cnt[i * W + j] = Math.min(v, cap);
    }
  }
  return cnt[n * W + k];
}

/**
 * Every placement of a line (as block start positions) consistent with
 * its known cells, at most `limit` of them, in start-ascending order.
 * Reads the tables analyze() just wrote into SCR.
 */
function enumeratePlacements(
  clue: number[],
  known: Int8Array,
  n: number,
  limit: number,
): number[][] {
  const k = clue.length;
  const W = k + 1;
  const { pref, suff, emptyPref, filledPref } = SCR;
  const out: number[][] = [];
  const chosen: number[] = [];

  const rec = (b: number, pos: number): void => {
    if (out.length >= limit) return;
    if (pos > n) pos = n;
    if (b === k) {
      if (filledPref[n] - filledPref[pos] === 0) out.push(chosen.slice());
      return;
    }
    const c = clue[b];
    let rem = 0;
    for (let j = b + 1; j < k; j++) rem += clue[j] + 1;
    const sMax = n - c - rem;
    for (let s = pos; s <= sMax; s++) {
      if (filledPref[s] - filledPref[pos] !== 0) break;
      if (emptyPref[s + c] - emptyPref[s] !== 0) continue;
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
  const dirty = new Uint8Array(total);
  let cur: number[] = [];
  const mark = (id: number): void => {
    if (!dirty[id]) {
      dirty[id] = 1;
      cur.push(id);
    }
  };
  for (const id of seed) mark(id);
  const knownLine = new Int8Array(Math.max(w, h));
  // Rounds: each line is solved at most once a round, with the newest
  // values, however many of its cells changed since its last solve. The
  // fixed point reached is the same as a queue's, with far fewer solves.
  while (cur.length > 0) {
    const round = cur;
    cur = [];
    for (const id of round) {
      if (!dirty[id]) continue;
      dirty[id] = 0;
      const isRow = id < h;
      const n = isRow ? w : h;
      const clue = isRow ? p.rows[id] : p.cols[id - h];
      for (let i = 0; i < n; i++) {
        knownLine[i] = isRow ? s.grid[id * w + i] : s.grid[i * w + (id - h)];
      }
      if (!analyze(clue, knownLine, n)) return 'contradiction';
      if (solveBudgetHit) return 'budget';
      const forced = forcedCells(clue, knownLine, n);
      if (forced === null) return 'contradiction';
      for (let i = 0; i < n; i++) {
        if (forced[i] !== UNKNOWN && knownLine[i] === UNKNOWN) {
          const y = isRow ? id : i;
          const x = isRow ? i : id - h;
          setCell(s, w, y, x, forced[i]);
          mark(isRow ? h + x : y);
        }
      }
      if (s.unknown === 0) return 'solved';
    }
  }
  return s.unknown === 0 ? 'solved' : 'stuck';
}

/** The unsolved line with the fewest unknown cells, and its placement count. */
function pickBranchLine(p: Puzzle, s: State): { id: number; count: number } {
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
  if (bestId < 0) return { id: -1, count: 0 };
  const isRow = bestId < h;
  const n = isRow ? w : h;
  const clue = isRow ? p.rows[bestId] : p.cols[bestId - h];
  const knownLine = new Int8Array(n);
  for (let i = 0; i < n; i++) {
    knownLine[i] = isRow ? s.grid[bestId * w + i] : s.grid[i * w + (bestId - h)];
  }
  if (!analyze(clue, knownLine, n)) return { id: -2, count: 0 };
  return { id: bestId, count: countPlacements(clue, knownLine, n, COUNT_CAP) };
}

let nodesUsed = 0;
let budgetHit = false;
let probeTrialsUsed = 0;

/**
 * Probe the most constrained line: try each of its undecided cells both
 * ways with propagation; a value that contradicts proves the other one.
 * Applies every deduction found, re-propagates, and repeats until it
 * stalls, solves, or contradicts. Mutates the state in place.
 */
function probe(p: Puzzle, s: State): PropResult {
  const { width: w, height: h } = p;
  const knownLine = new Int8Array(Math.max(w, h));
  let rounds = 0;
  while (true) {
    if (s.unknown === 0) return 'solved';
    rounds += 1;
    if (rounds > PROBE_MAX_ROUNDS) return 'stuck';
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
    if (bestId < 0) return s.unknown === 0 ? 'solved' : 'stuck';
    const isRow = bestId < h;
    const n = isRow ? w : h;
    const clue = isRow ? p.rows[bestId] : p.cols[bestId - h];
    for (let i = 0; i < n; i++) {
      knownLine[i] = isRow ? s.grid[bestId * w + i] : s.grid[i * w + (bestId - h)];
    }
    const cells: number[] = [];
    for (let i = 0; i < n && cells.length < PROBE_CELLS_PER_ROUND; i++) {
      if (knownLine[i] === UNKNOWN) cells.push(i);
    }
    const forcedList: { y: number; x: number; v: number }[] = [];
    for (const cell of cells) {
      if (probeTrialsUsed >= PROBE_TRIALS_PER_PUZZLE) return 'stuck';
      const y = isRow ? bestId : cell;
      const x = isRow ? cell : bestId - h;
      let deduced: number | null = null;
      for (const v of [FILLED, EMPTY]) {
        const child = cloneState(s);
        setCell(child, w, y, x, v);
        probeTrialsUsed += 1;
        const r = propagate(p, child, [bestId, isRow ? h + x : y]);
        if (r === 'solved') {
          copyStateInto(child, s);
          return 'solved';
        }
        if (r === 'budget') return 'budget';
        if (r === 'contradiction') {
          deduced = v === FILLED ? EMPTY : FILLED;
          break;
        }
      }
      if (deduced !== null) forcedList.push({ y, x, v: deduced });
    }
    if (forcedList.length === 0) return 'stuck';
    const seed: number[] = [];
    for (const f of forcedList) {
      setCell(s, w, f.y, f.x, f.v);
      seed.push(f.y, h + f.x);
    }
    const r = propagate(p, s, seed);
    if (r !== 'stuck') return r;
  }
}

/** Depth-first search from a propagated fixed point. True when solved. */
function dfs(p: Puzzle, s: State, depth: number): boolean {
  if (budgetHit || solveBudgetHit) return false;
  if (s.unknown === 0) return true;
  nodesUsed += 1;
  if (nodesUsed > MAX_NODES_PER_PUZZLE) {
    budgetHit = true;
    return false;
  }
  if (depth <= PROBE_MAX_DEPTH) {
    const pr = probe(p, s);
    if (pr === 'solved') return true;
    if (pr === 'contradiction') return false;
    if (pr === 'budget') {
      budgetHit = true;
      return false;
    }
    if (s.unknown === 0) return true;
  }
  const { width: w, height: h } = p;
  const picked = pickBranchLine(p, s);
  if (picked.id === -2 || picked.id < 0 || solveBudgetHit) {
    if (solveBudgetHit) budgetHit = true;
    return picked.id === -2 ? false : s.unknown === 0;
  }
  const bestId = picked.id;
  const count = picked.count;
  if (count === 0) return false;
  const isRow = bestId < h;
  const n = isRow ? w : h;
  const clue = isRow ? p.rows[bestId] : p.cols[bestId - h];
  const known = new Int8Array(n);
  for (let i = 0; i < n; i++) {
    known[i] = isRow ? s.grid[bestId * w + i] : s.grid[i * w + (bestId - h)];
  }
  if (!analyze(clue, known, n)) return false;

  if (count <= PLACEMENT_CAP) {
    const placements = enumeratePlacements(clue, known, n, PLACEMENT_CAP);
    for (const starts of placements) {
      if (budgetHit || solveBudgetHit) {
        budgetHit = true;
        return false;
      }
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
      if (r === 'stuck' && dfs(p, child, depth + 1)) {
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
    if (budgetHit || solveBudgetHit) {
      budgetHit = true;
      return false;
    }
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
    if (r === 'stuck' && dfs(p, child, depth + 1)) {
      copyStateInto(child, s);
      return true;
    }
  }
  return false;
}

function solvePuzzle(p: Puzzle): { grid: Int8Array; solved: boolean } {
  nodesUsed = 0;
  budgetHit = false;
  solveBudgetHit = false;
  solvesPuzzle = 0;
  probeTrialsUsed = 0;
  const s = newState(p.width, p.height);
  const seed: number[] = [];
  for (let i = 0; i < p.height + p.width; i++) seed.push(i);
  const r = propagate(p, s, seed);
  if (r === 'solved') return { grid: s.grid, solved: true };
  if (r === 'stuck' && dfs(p, s, 0)) return { grid: s.grid, solved: true };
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
  const dest = join(O, id, 'solution.txt');
  writeFileSync(dest, out.join('\n') + '\n');
  chmodSync(dest, 0o644);
}
