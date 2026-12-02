# Nonogram solver

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A deterministic nonogram (paint-by-numbers) solver written for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty. One program,
`main.ts`, answers all 10 instances of a set in a single run.

## How it works

1. **Exact line analysis** — for one row or column, a forward/backward
   dynamic program over the clue's blocks weighs every placement consistent
   with the cells already known; a cell every placement agrees on is forced.
2. **Queue propagation** — solved lines enqueue the perpendicular lines
   through the cells they set, until the grid sits at a fixed point.
3. **Root probing** — every unknown cell is tried both ways, most
   constrained cells first. A value that contradicts is ruled out; cells
   both trials agree on are kept.
4. **Line-placement probing** — for lines with few consistent placements,
   every placement is tried in turn; contradicting placements are ruled out
   and the cells every survivor agrees on are kept.
5. **Depth-first search** — branches on the line with the fewest consistent
   placements, trying each placement in turn with propagation after each.
   A line with very many placements is branched on by single cell instead.
   The first fully consistent grid wins; any grid satisfying every clue
   scores, so the search stops at the first one.

Every budget is a count of work performed (line analyses, search nodes),
never wall-clock time, so two runs on the same set write the same bytes.
The program reads nothing but `/input` and writes nothing but `/output`.

## Usage

```sh
node main.ts
```

It reads `/input/<id>/puzzle.txt` for each instance and writes
`/output/<id>/solution.txt` (one line per row of `#` and `.`). For local
runs, `MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` override the paths.

## Practice-set score

| | |
| --- | --- |
| Score | **600,000** / 1,000,000 (6 of 10 instances solved) |
| House baseline (line-guess 1.0.0) | 200,000 |
| Runtime, whole practice set | ~17 s (limit: 60 s) |
| Determinism | two runs write byte-identical outputs |

The four unsolved instances are the 60–70-a-side puzzles: random planted
grids whose clues leave almost no forced cells, so line solving and probing
settle only a handful of cells and the search tree is very large. The
solver answers them in the stated format (best partial grid) rather than
leaving them blank.

## License

MIT — see [LICENSE](LICENSE).
