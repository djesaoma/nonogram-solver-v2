// Signed literals, packed clause storage, watched literals, first-UIP learning.
class Clauses {
  data = new Int32Array(65536);
  start = new Int32Array(16384);
  activity = new Float64Array(16384);
  quality = new Uint16Array(16384);
  deleted = new Uint8Array(16384);
  used = 0;
  length = 0;
  wasted = 0;

  push(lits: number[]): number {
    if (this.length === this.start.length) {
      const size = this.length * 2;
      const start = new Int32Array(size); start.set(this.start); this.start = start;
      const activity = new Float64Array(size); activity.set(this.activity); this.activity = activity;
      const quality = new Uint16Array(size); quality.set(this.quality); this.quality = quality;
      const deleted = new Uint8Array(size); deleted.set(this.deleted); this.deleted = deleted;
    }
    const required = this.used + lits.length + 1;
    if (required > this.data.length) {
      const data = new Int32Array(Math.max(required, this.data.length * 2));
      data.set(this.data.subarray(0, this.used)); this.data = data;
    }
    const id = this.length++;
    this.start[id] = this.used;
    this.data[this.used++] = lits.length;
    this.data.set(lits, this.used); this.used += lits.length;
    return id;
  }
  remove(id: number): void {
    if (!this.deleted[id]) { this.deleted[id] = 1; this.wasted += this.data[this.start[id]] + 1; }
  }
  compact(): void {
    if (this.wasted < this.used / 3) return;
    const data = new Int32Array(Math.max(65536, this.used - this.wasted + 32768));
    let at = 0;
    for (let id = 0; id < this.length; id++) if (!this.deleted[id]) {
      const p = this.start[id], size = this.data[p] + 1;
      data.set(this.data.subarray(p, p + size), at); this.start[id] = at; at += size;
    }
    this.data = data; this.used = at; this.wasted = 0;
  }
}

export class Formula {
  n = 1;
  clauses = new Clauses();
  phase: number[] = [0, 1];
  priority: number[] = [0, 0];
  constructor() { this.clauses.push([1]); }
  variable(phase = -1, priority = 0): number {
    const v = ++this.n; this.phase[v] = phase; this.priority[v] = priority; return v;
  }
  add(lits: number[]): void {
    const a: number[] = [];
    for (const q of lits) {
      if (q === 1) return;
      if (q === -1 || a.includes(q)) continue;
      if (a.includes(-q)) return;
      a.push(q);
    }
    this.clauses.push(a);
  }
}

export class SAT {
  n: number;
  clauses: Clauses;
  watch: Int32Array;
  next: Int32Array;
  value: Int8Array;
  phase: Int8Array;
  level: Int32Array;
  reason: Int32Array;
  seen: Uint8Array;
  activity: Float64Array;
  heap: number[] = [];
  position: Int32Array;
  eligible: Uint8Array;
  projected: Int32Array;
  epoch = 0;
  trail: number[] = [];
  limits: number[] = [];
  head = 0;
  increment = 1;
  clauseIncrement = 1;
  learned: number[] = [];
  original: number;
  work = 0;
  conflicts = 0;
  decisions = 0;
  probes = 0;
  shortcuts = 0;
  forced = 0;
  budget: number;
  inconsistent = false;

  constructor(f: Formula, budget: number) {
    this.n = f.n; this.clauses = f.clauses; this.original = f.clauses.length; this.budget = budget;
    this.watch = new Int32Array((this.n + 1) * 2 + 2).fill(-1);
    this.next = new Int32Array(this.clauses.start.length * 2).fill(-1);
    this.value = new Int8Array(this.n + 1);
    this.phase = Int8Array.from(f.phase);
    this.level = new Int32Array(this.n + 1);
    this.reason = new Int32Array(this.n + 1).fill(-1);
    this.seen = new Uint8Array(this.n + 1);
    this.activity = Float64Array.from(f.priority);
    this.position = new Int32Array(this.n + 1).fill(-1);
    this.eligible = Uint8Array.from(f.priority, x => x >= 1 ? 1 : 0);
    this.projected = new Int32Array(this.n + 1);
    for (let id = 0; id < this.original; id++) {
      const p = this.clauses.start[id], len = this.clauses.data[p];
      if (!len) this.inconsistent = true;
      else if (len === 1) { if (!this.enqueue(this.clauses.data[p + 1], id)) this.inconsistent = true; }
      else this.attach(id);
    }
    for (let v = 1; v <= this.n; v++) this.insert(v);
  }
  index(lit: number): number { return lit > 0 ? lit * 2 : -lit * 2 + 1; }
  literal(lit: number): number { return lit > 0 ? this.value[lit] : -this.value[-lit]; }
  higher(a: number, b: number): boolean {
    return this.activity[a] > this.activity[b] || (this.activity[a] === this.activity[b] && a < b);
  }
  up(i: number): void {
    const v = this.heap[i];
    while (i > 0) {
      const p = (i - 1) >> 1, u = this.heap[p];
      if (!this.higher(v, u)) break;
      this.heap[i] = u; this.position[u] = i; i = p;
    }
    this.heap[i] = v; this.position[v] = i;
  }
  insert(v: number): void {
    if (!this.eligible[v] || this.position[v] >= 0) return;
    this.position[v] = this.heap.length; this.heap.push(v); this.up(this.heap.length - 1);
  }
  pop(): number {
    const top = this.heap[0], end = this.heap.pop()!; this.position[top] = -1;
    if (this.heap.length) {
      let i = 0;
      for (;;) {
        let j = i * 2 + 1;
        if (j >= this.heap.length) break;
        if (j + 1 < this.heap.length && this.higher(this.heap[j + 1], this.heap[j])) j++;
        if (!this.higher(this.heap[j], end)) break;
        this.heap[i] = this.heap[j]; this.position[this.heap[i]] = i; i = j;
      }
      this.heap[i] = end; this.position[end] = i;
    }
    return top;
  }
  bump(v: number, scale = 1): void {
    this.activity[v] += this.increment * scale;
    if (this.activity[v] > 1e90) {
      for (let i = 1; i <= this.n; i++) this.activity[i] *= 1e-90;
      this.increment *= 1e-90;
    }
    if (this.position[v] >= 0) this.up(this.position[v]);
  }
  attach(id: number): void {
    if (id * 2 + 1 >= this.next.length) {
      const next = new Int32Array(this.clauses.start.length * 2).fill(-1); next.set(this.next); this.next = next;
    }
    const p = this.clauses.start[id] + 1;
    for (let slot = 0; slot < 2; slot++) {
      const node = id * 2 + slot, i = this.index(-this.clauses.data[p + slot]);
      this.next[node] = this.watch[i]; this.watch[i] = node;
    }
  }
  enqueue(lit: number, why: number): boolean {
    const v = Math.abs(lit), s = lit > 0 ? 1 : -1;
    if (this.value[v]) return this.value[v] === s;
    this.value[v] = s; this.phase[v] = s; this.level[v] = this.limits.length;
    this.reason[v] = why; this.trail.push(lit); return true;
  }
  propagate(): number {
    let work = this.work;
    const db = this.clauses, data = db.data, starts = db.start;
    const values = this.value, next = this.next, watch = this.watch;
    while (this.head < this.trail.length) {
      const p = this.trail[this.head++], ix = p > 0 ? p * 2 : -p * 2 + 1;
      let node = watch[ix], previous = -1;
      while (node >= 0) {
        const after = next[node], id = node >> 1;
        work++;
        if (db.deleted[id]) {
          if (previous < 0) watch[ix] = after; else next[previous] = after;
          node = after; continue;
        }
        const slot = node & 1, header = starts[id], off = header + 1;
        const other = data[off + (slot ^ 1)], v = other > 0 ? values[other] : -values[-other];
        if (v === 1) { previous = node; node = after; continue; }
        const len = data[header];
        let j = 2;
        for (; j < len; j++) {
          const q = data[off + j]; work++;
          if ((q > 0 ? values[q] : -values[-q]) !== -1) break;
        }
        if (j < len) {
          const q = data[off + j]; data[off + slot] = q; data[off + j] = -p;
          if (previous < 0) watch[ix] = after; else next[previous] = after;
          const iy = q > 0 ? q * 2 + 1 : -q * 2;
          next[node] = watch[iy]; watch[iy] = node; node = after; continue;
        }
        if (v === -1 || !this.enqueue(other, id)) { this.work = work; return id; }
        previous = node; node = after;
      }
      if (work > this.budget) { this.work = work; return -2; }
    }
    this.work = work; return -1;
  }
  backtrack(to: number): void {
    if (this.limits.length <= to) return;
    const end = this.limits[to];
    for (let i = this.trail.length - 1; i >= end; i--) {
      const v = Math.abs(this.trail[i]); this.value[v] = 0; this.reason[v] = -1; this.insert(v);
    }
    this.trail.length = end; this.head = Math.min(this.head, end); this.limits.length = to;
  }
  redundant(root: number, mask: number, touched: number[]): boolean {
    const stack = [root], added: number[] = [], db = this.clauses;
    while (stack.length) {
      const v = stack.pop()!, id = this.reason[v];
      if (id < 0) { for (const q of added) this.seen[q] = 0; return false; }
      const off = db.start[id], len = db.data[off];
      for (let i = 1; i <= len; i++) {
        const q = Math.abs(db.data[off + i]); this.work++;
        if (q === v || !this.level[q] || this.seen[q]) continue;
        if (this.reason[q] < 0 || !(mask & (1 << (this.level[q] & 31)))) {
          for (const z of added) this.seen[z] = 0; return false;
        }
        this.seen[q] = 1; added.push(q); stack.push(q);
      }
    }
    for (const q of added) touched.push(q);
    return true;
  }
  analyze(conflict: number): {clause: number[], back: number, lbd: number} {
    const result = [0], touched: number[] = [], db = this.clauses;
    let paths = 0, at = this.trail.length - 1, p = 0;
    for (;;) {
      if (conflict >= this.original) db.activity[conflict] += this.clauseIncrement;
      const off = db.start[conflict], len = db.data[off]; this.work += len;
      for (let i = 1; i <= len; i++) {
        const q = db.data[off + i], v = Math.abs(q);
        if (v === Math.abs(p) || this.seen[v] || this.level[v] === 0) continue;
        this.seen[v] = 1; touched.push(v); this.bump(v);
        if (this.level[v] === this.limits.length) paths++; else result.push(q);
      }
      while (!this.seen[Math.abs(this.trail[at])]) at--;
      p = this.trail[at--]; this.seen[Math.abs(p)] = 0;
      // Stop at a grid-cell UIP, rather than at an encoding-only path node.
      if (--paths === 0 && this.eligible[Math.abs(p)]) break;
      conflict = this.reason[Math.abs(p)];
      if (conflict < 0) throw new Error('invalid implication graph');
    }
    result[0] = -p;
    // A path-node conflict should also raise the priorities of the cells that
    // made that node impossible; otherwise cell-only VSIDS sees very little of
    // a conflict hidden behind the line encoding. Bound this dependency walk.
    const pending: number[] = [];
    for (let i = 1; i < result.length; i++) if (!this.eligible[Math.abs(result[i])]) pending.push(Math.abs(result[i]));
    const stamp = ++this.epoch;
    let visited = 0;
    while (pending.length && visited < 768) {
      const v = pending.pop()!;
      if (this.projected[v] === stamp || !this.level[v]) continue;
      this.projected[v] = stamp; visited++;
      if (this.eligible[v]) { if (!this.seen[v]) this.bump(v, 0.25); continue; }
      const id = this.reason[v];
      if (id < 0) continue;
      const off = db.start[id], len = db.data[off]; this.work += len;
      for (let i = 1; i <= len; i++) { const q = Math.abs(db.data[off + i]); if (q !== v) pending.push(q); }
    }
    let mask = 0;
    for (let i = 1; i < result.length; i++) mask |= 1 << (this.level[Math.abs(result[i])] & 31);
    let out = 1;
    for (let i = 1; i < result.length; i++) {
      if (!this.redundant(Math.abs(result[i]), mask, touched)) result[out++] = result[i];
    }
    result.length = out;
    let back = 0, best = 1;
    const levels = new Set<number>();
    for (let i = 0; i < result.length; i++) {
      const lev = this.level[Math.abs(result[i])]; levels.add(lev);
      if (i && lev > back) { back = lev; best = i; }
    }
    if (result.length > 1) { const t = result[1]; result[1] = result[best]; result[best] = t; }
    for (const v of touched) this.seen[v] = 0;
    return {clause: result, back, lbd: levels.size};
  }
  reduce(): void {
    const db = this.clauses, locked = new Set<number>();
    for (const p of this.trail) if (this.reason[Math.abs(p)] >= 0) locked.add(this.reason[Math.abs(p)]);
    const candidates = this.learned.filter(id => db.data[db.start[id]] > 2 && db.quality[id] > 2 && !locked.has(id));
    candidates.sort((a, b) => db.quality[b] - db.quality[a] || db.activity[a] - db.activity[b] || a - b);
    for (let i = 0; i < candidates.length / 2; i++) db.remove(candidates[i]);
    this.learned = this.learned.filter(id => !db.deleted[id]);
    // Remove deleted watcher nodes before the backing arena can be compacted.
    for (let i = 0; i < this.watch.length; i++) {
      let node = this.watch[i], previous = -1;
      while (node >= 0) {
        const after = this.next[node];
        if (db.deleted[node >> 1]) { if (previous < 0) this.watch[i] = after; else this.next[previous] = after; }
        else previous = node;
        node = after;
      }
    }
    db.compact();
  }
  probe(allowance: number): void {
    const stop = Math.min(this.budget, this.work + allowance);
    const first = new Int8Array(this.n + 1), pairs = new Set<number>();
    const candidates: number[] = [];
    for (let v = 2; v <= this.n; v++) if (this.eligible[v]) candidates.push(v);
    candidates.sort((a, b) => this.activity[b] - this.activity[a] || a - b);
    const add = (lits: number[]): void => {
      const id = this.clauses.push(lits);
      this.clauses.quality[id] = lits.length;
      this.learned.push(id);
      if (lits.length > 1) this.attach(id); else if (!this.enqueue(lits[0], id)) this.inconsistent = true;
    };
    let conflict = this.propagate();
    if (conflict >= 0) { this.inconsistent = true; return; }
    for (const v of candidates) {
      if (this.work >= stop || conflict === -2) break;
      if (this.value[v]) continue;
      const sign = this.phase[v] > 0 ? 1 : -1, marked: number[] = [];
      for (let side = 0; side < 2; side++) {
        const lit = (side ? -sign : sign) * v, root = this.trail.length;
        this.limits.push(root); this.enqueue(lit, -1); this.probes++;
        conflict = this.propagate();
        if (conflict === -2) { this.backtrack(0); break; }
        if (conflict >= 0) {
          this.backtrack(0); add([-lit]); this.forced++;
          conflict = this.propagate();
          if (conflict >= 0) this.inconsistent = true;
          break;
        }
        const consequences: number[] = [], common: number[] = [];
        for (let at = root + 1; at < this.trail.length; at++) {
          const q = this.trail[at], u = Math.abs(q);
          if (!this.eligible[u]) continue;
          if (!side) { first[u] = q > 0 ? 1 : -1; marked.push(u); }
          else if (first[u] === (q > 0 ? 1 : -1)) common.push(q);
          // A chain of existing cell implications is already cheap. Add only
          // shortcuts whose immediate justification uses an automaton variable.
          const id = this.reason[u];
          if (id < 0) continue;
          const off = this.clauses.start[id], len = this.clauses.data[off];
          let auxiliary = false;
          for (let j = 1; j <= len; j++) if (!this.eligible[Math.abs(this.clauses.data[off + j])]) { auxiliary = true; break; }
          if (auxiliary) consequences.push(q);
        }
        this.backtrack(0);
        for (const q of consequences) {
          const a = this.index(-lit), b = this.index(q), stride = this.watch.length;
          const key = Math.min(a, b) * stride + Math.max(a, b);
          if (!pairs.has(key)) { pairs.add(key); add([-lit, q]); this.shortcuts++; }
        }
        for (const q of common) if (!this.literal(q)) { add([q]); this.forced++; }
        conflict = this.propagate();
        if (conflict >= 0) { this.inconsistent = true; break; }
      }
      for (const u of marked) first[u] = 0;
      if (this.inconsistent) return;
    }
  }
  solve(): boolean | null {
    if (this.inconsistent) return false;
    let nextRestart = 128, sinceRestart = 0, restartIndex = 0;
    for (;;) {
      if (this.work > this.budget) return null;
      const conflict = this.propagate();
      if (conflict === -2) return null;
      if (conflict >= 0) {
        this.conflicts++; sinceRestart++;
        if (this.limits.length === 0) return false;
        const a = this.analyze(conflict); this.backtrack(a.back);
        const id = this.clauses.push(a.clause);
        this.clauses.activity[id] = this.clauseIncrement; this.clauses.quality[id] = a.lbd;
        this.learned.push(id);
        if (a.clause.length > 1) this.attach(id);
        if (!this.enqueue(a.clause[0], id)) return false;
        this.increment /= 0.95; this.clauseIncrement /= 0.999;
        if (this.clauseIncrement > 1e70) {
          for (const c of this.learned) this.clauses.activity[c] *= 1e-70;
          this.clauseIncrement *= 1e-70;
        }
        if (this.conflicts % 4000 === 0) this.reduce();
      } else {
        if (sinceRestart >= nextRestart && this.limits.length) {
          this.backtrack(0); sinceRestart = 0; restartIndex++;
          let x = restartIndex + 1, size = 1, seq = 0;
          while (size < x) { size = 2 * size + 1; seq++; }
          while (size !== x) { size = (size - 1) >> 1; seq--; x = ((x - 1) % size) + 1; }
          nextRestart = 128 * Math.pow(2, seq); continue;
        }
        let v = 0;
        while (this.heap.length) { v = this.pop(); if (!this.value[v]) break; v = 0; }
        if (!v) {
          for (let q = 1; q <= this.n; q++) if (!this.value[q] && !this.eligible[q]) { this.eligible[q] = 1; this.insert(q); }
          if (!this.heap.length) return true;
          continue;
        }
        this.decisions++; this.limits.push(this.trail.length);
        this.enqueue(this.phase[v] > 0 ? v : -v, -1);
      }
    }
  }
}
