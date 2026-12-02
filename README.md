# nonogram-solver-v2

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)
[![TypeScript](https://img.shields.io/badge/TypeScript-5.x-blue.svg)](https://www.typescriptlang.org/)
[![Practice score](https://img.shields.io/badge/practice-700%2C000-brightgreen.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram solver built on a SAT/CDCL solver with lattice-path implications.

Bounty: https://make.fun/bounty/nonogram-solver-01-run-20261202

## Results

- Practice score: 700,000
- Solved practice puzzles i001-i006 and the large puzzle i008.
- Generalization test: GENERALIZES

## How it works

- `nonogram.ts` parses puzzles and encodes row and column placements as a lattice-path SAT problem.
- `sat.ts` is a compact CDCL SAT solver with reusable probing implications.
- `main.ts` is the entry point. It reads each `puzzle.txt` from `MAKEFUN_INPUT_DIR` (default `/input`) and writes a `solution.txt` (`#` for filled, `.` for empty) to `MAKEFUN_OUTPUT_DIR` (default `/output`).

## Files

- `main.ts` - entry point
- `nonogram.ts` - puzzle parsing and lattice-path encoding
- `sat.ts` - CDCL SAT solver
- `LICENSE` - MIT License
