import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { parse, solve, verify } from './nonogram.ts';

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let remaining = 1100000000;
mkdirSync(output, {recursive: true});
for (const id of readdirSync(input).sort()) {
  let width = 1, height = 1;
  let puzzle: ReturnType<typeof parse> | null = null;
  let grid = new Int8Array(1).fill(1);
  let stats: Record<string, unknown> = {solved: false};
  try {
    puzzle = parse(readFileSync(join(input, id, 'puzzle.txt'), 'utf8'));
    width = puzzle.width; height = puzzle.height;
    grid = new Int8Array(width * height).fill(1);
    const allowance = Math.min(remaining, width * height > 3000 ? 240000000 : 70000000);
    const answer = solve(puzzle, allowance);
    stats = answer.stats;
    remaining = Math.max(0, remaining - Number(answer.stats.work));
    if (verify(puzzle, answer.grid)) grid = answer.grid;
  } catch (e) {
    stats = {solved: false, error: String(e)};
  }
  // The fallback is intentionally a valid-format grid, not a claimed solution.
  stats.verified = puzzle !== null && verify(puzzle, grid);
  let rendered = '';
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) rendered += grid[y * width + x] === 2 ? '#' : '.';
    rendered += '\n';
  }
  mkdirSync(join(output, id), {recursive: true});
  writeFileSync(join(output, id, 'solution.txt'), rendered);
  console.error(id, JSON.stringify(stats));
}
