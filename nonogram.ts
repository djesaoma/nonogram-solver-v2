import { Formula, SAT } from './sat.ts';

export type Puzzle = { width: number, height: number, rows: number[][], cols: number[][] };

export function parse(text: string): Puzzle {
  const lines = text.trim().split(/\r?\n/);
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clues = lines.slice(1).map(l => l.trim().split(/\s+/).map(Number).filter(x => x > 0));
  if (!Number.isInteger(width) || !Number.isInteger(height) || width < 1 || height < 1 || clues.length !== height + width) throw new Error('bad puzzle');
  return {width, height, rows: clues.slice(0, height), cols: clues.slice(height)};
}

// States are (next block, first available position); black intervals are jumps.
export function lineDomains(a: Int8Array, clue: number[]): {mask: Uint8Array, starts: number[][]} | null {
  const n = a.length, k = clue.length, stride = n + 1;
  const whites = new Int16Array(stride);
  for (let p = 0; p < n; p++) whites[p + 1] = whites[p] + (a[p] === 1 ? 1 : 0);
  const f = new Uint8Array((k + 1) * stride);
  f[k * stride + n] = 1;
  for (let p = n - 1; p >= 0; p--) f[k * stride + p] = a[p] !== 2 ? f[k * stride + p + 1] : 0;
  for (let j = k - 1; j >= 0; j--) {
    const off = j * stride, next = off + stride, len = clue[j];
    for (let p = n - 1; p >= 0; p--) {
      if (a[p] !== 2 && f[off + p + 1]) { f[off + p] = 1; continue; }
      const end = p + len;
      if (end > n || whites[end] !== whites[p]) continue;
      if (j === k - 1 ? f[next + end] : end < n && a[end] !== 2 && f[next + end + 1]) f[off + p] = 1;
    }
  }
  if (!f[0]) return null;
  const reached = new Uint8Array(f.length), mask = new Uint8Array(n), diff = new Int16Array(n + 1);
  const starts: number[][] = Array.from({length: k}, () => []);
  reached[0] = 1;
  for (let j = 0; j <= k; j++) {
    const off = j * stride, next = off + stride;
    for (let p = 0; p < n; p++) {
      if (!reached[off + p]) continue;
      if (a[p] !== 2 && f[off + p + 1]) { mask[p] |= 1; reached[off + p + 1] = 1; }
      if (j === k) continue;
      const end = p + clue[j];
      if (end > n || whites[end] !== whites[p]) continue;
      const target = j === k - 1 ? end : end + 1;
      if (target > n || (j < k - 1 && a[end] === 2) || !f[next + target]) continue;
      starts[j].push(p);
      diff[p]++; diff[end]--;
      if (j < k - 1) mask[end] |= 1;
      reached[next + target] = 1;
    }
  }
  let black = 0;
  for (let p = 0; p < n; p++) { black += diff[p]; if (black) mask[p] |= 2; }
  return {mask, starts};
}

export function propagate(p: Puzzle, grid: Int8Array): boolean {
  const w = p.width, h = p.height, queue = Array.from({length: h + w}, (_, i) => i);
  const queued = new Uint8Array(h + w).fill(1);
  for (let at = 0; at < queue.length; at++) {
    const line = queue[at], row = line < h, n = row ? w : h;
    queued[line] = 0;
    const a = new Int8Array(n);
    for (let i = 0; i < n; i++) a[i] = grid[row ? line * w + i : i * w + line - h];
    const d = lineDomains(a, row ? p.rows[line] : p.cols[line - h]);
    if (!d) return false;
    for (let i = 0; i < n; i++) if (d.mask[i] !== 3) {
      const cell = row ? line * w + i : i * w + line - h;
      if (grid[cell]) { if (grid[cell] !== d.mask[i]) return false; continue; }
      grid[cell] = d.mask[i];
      const other = row ? h + i : i;
      if (!queued[other]) { queued[other] = 1; queue.push(other); }
    }
  }
  return true;
}

export function encode(p: Puzzle, grid: Int8Array): {formula: Formula, cells: Int32Array} {
  const f = new Formula(), w = p.width, h = p.height;
  const cells = new Int32Array(w * h);
  const odds = new Float64Array(w * h);
  for (let i = 0; i < cells.length; i++) cells[i] = grid[i] ? (grid[i] === 2 ? 1 : -1) : f.variable(1, 1);
  for (let line = 0; line < h + w; line++) {
    const row = line < h, n = row ? w : h, clue = row ? p.rows[line] : p.cols[line - h];
    const ids = Array.from({length: n}, (_, i) => row ? line * w + i : i * w + line - h);
    const a = Int8Array.from(ids, i => grid[i]);
    const domain = lineDomains(a, clue);
    if (!domain) { f.add([]); continue; }
    if (!clue.length) { for (const id of ids) f.add([-cells[id]]); continue; }
    // A line is a monotone path through (blocks placed, spare whites used).
    // Explicit incoming/outgoing support deletes unreachable transitions in both
    // directions; per-cell transition support exposes those deletions to SAT.
    const k = clue.length, packed = clue.reduce((s, x) => s + x, 0) + k - 1;
    const slack = n - packed, stride = slack + 1;
    const prefix = [0];
    for (let j = 0; j < k; j++) prefix.push(prefix[j] + clue[j] + (j < k - 1 ? 1 : 0));
    const size = (k + 1) * stride;
    const vertical = new Uint8Array(size), horizontal = new Uint8Array(size);
    const forward = new Float64Array(size), backward = new Float64Array(size);
    for (let j = 0; j <= k; j++) for (let t = 0; t <= slack; t++) {
      const state = j * stride + t, x = prefix[j] + t;
      if (t < slack && a[x] !== 2) horizontal[state] = 1;
      if (j < k && domain.starts[j].includes(x)) vertical[state] = 1;
    }
    forward[0] = 1;
    for (let j = 0; j <= k; j++) for (let t = 0; t <= slack; t++) {
      const state = j * stride + t;
      if (!forward[state]) continue;
      if (horizontal[state]) forward[state + 1] += forward[state];
      if (vertical[state]) forward[state + stride] += forward[state];
    }
    backward[size - 1] = 1;
    for (let j = k; j >= 0; j--) for (let t = slack; t >= 0; t--) {
      const state = j * stride + t;
      if (horizontal[state]) backward[state] += backward[state + 1];
      if (vertical[state]) backward[state] += backward[state + stride];
    }
    const nodes = new Int32Array(size);
    const incoming: number[][] = Array.from({length: size}, () => []);
    const outgoing: number[][] = Array.from({length: size}, () => []);
    const black: number[][] = Array.from({length: n}, () => []);
    const white: number[][] = Array.from({length: n}, () => []);
    const blackCount = new Float64Array(n);
    for (let state = 0; state < size; state++) if (forward[state] && backward[state]) nodes[state] = state === 0 || state === size - 1 ? 1 : f.variable(-1, 0);
    const edge = (from: number, to: number, filled: boolean, x: number, len: number, separator: boolean): void => {
      if (!nodes[from] || !nodes[to]) return;
      const v = f.variable(filled ? 1 : -1, 0.05);
      incoming[to].push(v); outgoing[from].push(v);
      f.add([-v, nodes[from]]); f.add([-v, nodes[to]]);
      if (filled) {
        const count = forward[from] * backward[to];
        for (let pos = x; pos < x + len; pos++) { f.add([-v, cells[ids[pos]]]); black[pos].push(v); blackCount[pos] += count; }
        if (separator) { f.add([-v, -cells[ids[x + len]]]); white[x + len].push(v); }
      } else { f.add([-v, -cells[ids[x]]]); white[x].push(v); }
    };
    for (let j = 0; j <= k; j++) for (let t = 0; t <= slack; t++) {
      const state = j * stride + t, x = prefix[j] + t;
      if (horizontal[state]) edge(state, state + 1, false, x, 1, false);
      if (vertical[state]) edge(state, state + stride, true, x, clue[j], j < k - 1);
    }
    for (let state = 0; state < size; state++) if (nodes[state]) {
      if (state !== 0) f.add([-nodes[state], ...incoming[state]]);
      if (state !== size - 1) f.add([-nodes[state], ...outgoing[state]]);
    }
    for (let x = 0; x < n; x++) {
      f.add([-cells[ids[x]], ...black[x]]);
      f.add([cells[ids[x]], ...white[x]]);
      const probability = Math.min(1 - 1e-12, Math.max(1e-12, blackCount[x] / forward[size - 1]));
      odds[ids[x]] += Math.log(probability / (1 - probability));
    }
  }
  for (let i = 0; i < cells.length; i++) if (cells[i] > 1) {
    f.phase[cells[i]] = odds[i] >= 0 ? 1 : -1;
    f.priority[cells[i]] = 1 + Math.abs(odds[i]) / 4;
  }
  return {formula: f, cells};
}

export function verify(p: Puzzle, grid: Int8Array): boolean {
  for (let line = 0; line < p.height + p.width; line++) {
    const row = line < p.height, n = row ? p.width : p.height, got: number[] = [];
    let run = 0;
    for (let i = 0; i <= n; i++) {
      const v = i === n ? 1 : grid[row ? line * p.width + i : i * p.width + line - p.height];
      if (v === 2) run++;
      else { if (v !== 1) return false; if (run) { got.push(run); run = 0; } }
    }
    const want = row ? p.rows[line] : p.cols[line - p.height];
    if (got.length !== want.length || got.some((x, i) => x !== want[i])) return false;
  }
  return true;
}

export function solve(p: Puzzle, budget: number): {grid: Int8Array, stats: Record<string, number | string | boolean | null>} {
  const grid = new Int8Array(p.width * p.height);
  if (!propagate(p, grid)) throw new Error('inconsistent clues');
  if (verify(p, grid)) return {grid, stats: {solved: true, method: 'lines', work: 0}};
  const {formula, cells} = encode(p, grid);
  const variables = formula.n, clauses = formula.clauses.length;
  const sat = new SAT(formula, budget);
  sat.probe(Math.min(30000000, budget / 5));
  const result = sat.solve();
  if (result) for (let i = 0; i < grid.length; i++) {
    const lit = cells[i];
    grid[i] = (lit === 1 || (lit !== -1 && sat.literal(lit) === 1)) ? 2 : 1;
  }
  const solved = result === true && verify(p, grid);
  return {grid, stats: {solved, result, variables, clauses, work: sat.work, conflicts: sat.conflicts, decisions: sat.decisions, probes: sat.probes, shortcuts: sat.shortcuts, forced: sat.forced}};
}
