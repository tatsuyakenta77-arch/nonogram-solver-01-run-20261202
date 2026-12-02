# nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/tatsuyakenta77-arch/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/tatsuyakenta77-arch/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

**A fast, exact nonogram (paint-by-numbers) solver.** It answers all 10 puzzles of a set in one run, well inside the 60-second wall budget, and its two executions are byte-identical.

## How it works

- **Exact line propagation.** Each row and column is solved with a dynamic program over its placements (forward and backward tables). A cell is forced filled when every consistent placement covers it, forced empty when none does. Lines are re-solved only when one of their cells changes, until a fixed point, a contradiction, or a complete grid.
- **Probing.** At a stuck node, each undecided cell of the most constrained line is tried both ways with propagation; a value that contradicts proves the other one. Deductions are applied and the probe repeats until it stalls, solves, or contradicts.
- **Backtracking search.** When probing stalls, it branches on the line with the fewest consistent placements — trying each placement in turn when there are few, otherwise trying one undecided cell filled, then empty. Every trial re-propagates from the changed lines only.
- **Determinism.** The search is budgeted by work (line solves, search nodes, probe trials), never by the wall clock, so two runs produce byte-identical outputs. If a puzzle exhausts its work budget, the partial grid is written with unknown cells empty: a validly formatted answer, so the run still answers every instance.

## Run it

```sh
node main.ts
```

It reads every instance under `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes its answer as `/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`): one line a row, `#` filled, `.` empty. Node 22 or later, no dependencies, no network.

## Practice score

On the kit's practice set: **500,000 / 1,000,000** — 5 of 10 instances solved (i001, i002, i003, i004, i006), every instance answered in the stated format, both runs byte-identical, ~20 s wall for the whole set. The house baseline (line-guess 1.0.0) scores 200,000 on the same set.

---

<sub>Entered on [make.fun](https://make.fun/?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
