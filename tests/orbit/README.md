# Rule 30 orbit checks

The [proof guide](../../lean/Rule30Orbit.md) gives the Lean targets. These tests include individual rows, finite windows and relaxed boundary conditions. The catalog imports none of the test files.

## Lean

With the pinned toolchain, from the repository root, run

```sh
cd lean
lake build Ruliology.CellularAutomata.Rule30Orbit
lake env python3 -B ../tests/orbit/check.py
```

The last command runs the original `Check.lean` in `--claim partial` mode. It also builds `OrbitExamples.lean` in temporary storage. To select a subset, append module basenames such as `Forks MovingMirror OrbitExamples`. The public theorem count includes helper lemmas.

## Python

Use Python 3.10 or later, standard library only, with assertions enabled. From this directory run

```sh
set -e
for test in family check_grow scanner debut slide leap parity pivots fork_tests \
            templates unmasked gaps/west gaps/budget gaps/synchronizer
do
  python3 -B "$test.py"
done
```

| Replay | What the finite checks show |
|---|---|
| `family.py`, `check_grow.py`, `ages.txt` | 1,060 visits share eastern prefix `0101` and give distinct 13-bit center words. Check all 256 completions of the other relevant eastern bits at each visit. The predecessors and age 68 give 1,061 different 14-bit words. Already ages 63 and 64 fail to have a common two-tick past. |
| `scanner.py`, `debut.py` | Scan comparisons can stall, separate or gain a backward step. Ages 67 and 69 stall at width 7 going to 8. Ages 632 and 767 gain a step at width 13 going to 14. The first-crossing search prints its age cutoff. |
| `slide.py`, `leap.py` | Generate the two-step register and integer weights, check a width-11 example at ages 79 and 517, and test a three-step inverse on synthetic words and actual rows. |
| `parity.py`, `pivots.py`, `fork_tests.py` | Separate marginal color counts from compatible pairs. Compare disagreements with the actual center and eastern neighbors. At ages 3148, 1313, 2132, 848 all six pairwise cancellation tests pass, yet the common center word breaks early. At ages 1571, 1512, 1022, 1311 there is a cost-five branch with six common center readings. A scalar Rule 30 simulation independently checks the observed bits. |
| `templates.py`, `unmasked.py` | Check short periodic reference covers and a finite eastern strip driven by arbitrary center words. |
| `gaps/west.py` | Two orders of return blocks have the same elapsed time, last block and initial width, yet their next extensions differ. See also `WidthWitness.width_separation` in the Lean examples. |
| `gaps/budget.py`, `gaps/synchronizer.py` | Count continuations for the specified gap grammar and check a spatial reference cycle for the gap-eight retreat bound. The grammar and the reference assumptions matter. |

## The 011 gap graph

This is an optional computational check. Run on a 64-bit machine with Bash, GNU C++17, Python 3, `cmp` and `sha256sum`. The full option uses several GB of temporary space and can require about 8 GB of available memory. Keep assertions enabled.

```sh
bash gaps/graphs.sh
bash gaps/graphs.sh full
```

The first command rebuilds the graph through width 68, writes and replays the rank file, compares the count transcript and independently lifts the strip one column at a time. The second repeats this and checks the width-85 path sets. Both use a fresh temporary directory. The large binary tables are generated locally.

The clock advances in physical ticks beside a center reading `011`. A pulse is a white eastern neighbor at a sampled white center. A gap of `g` samples takes `3g` ticks. The input restriction here is that all complete gaps under consideration lie in 6 through 17. At every width the outermost input remains free. The computed rank is nonincreasing along each edge. Only edges of equal rank lift to the next width.

At width 68 only resets with gaps 8 and 15 remain. Charge any other reset to the first width at which it drops rank and to its candidate source vertex there. A repeated charge cannot cross a lower-width rank drop, since the same source projects to the same lower-width states. In the resulting flat segment the charged source itself cannot recur after a strict drop. The source counts sum to 37,270 in `gaps/budget.txt`. This bounds the number of exceptions within the input restriction. It gives no time by which the last exception must occur. The abstract counting argument has a Lean counterpart in `RankBudget.Certificate.budget`. Lean does not validate the C++ graph or instantiate the certificate from that data.

For width 85, `gaps/paths.txt` records the possible counts of eights between two fifteens through count 27. The tested return blocks of 16 or 19 eights followed by a fifteen preserve the corresponding endpoint sets under each of the four transitions. This is freedom in a relaxed eastern graph. It does not demonstrate that a fixed finite western row, much less the single black cell, realizes any infinite concatenation.
