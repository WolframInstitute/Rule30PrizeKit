# Comparing visits to the single-cell Rule 30 orbit

[Rule30Orbit](Ruliology/CellularAutomata/Rule30Orbit.lean) collects partial results on [Problem 1](Ruliology/CellularAutomata/Rule30Prize.lean). It leaves the problem open. All names below are relative to `Ruliology.CellularAutomata.Rule30Orbit`. Each linked source is independently importable.

Write `c(t) = cell t 0`. The periodicity hypothesis is that there exist natural numbers `T, h` with `h > 0` and `c(t+h) = c(t)` for every `t ≥ T`. There is no minimality assumption. In the all-period tests each age indexes a row of the **same singleton orbit**. Ages can precede `T` unless a theorem specifies a lower bound.

## A four-visit test

Start with [Forks](Ruliology/CellularAutomata/Rule30Orbit/Forks.lean). A radius-`k` box is the row on sites `−k,…,k`. For rows agreeing at the center, a split at depth `d` means agreement through site `−d` and disagreement at `−(d+1)`.

Take four ages `x,y,z,u` sharing a box. Let the split depths of `(x,y), (x,z), (y,u)` be `d,r,s` with `d < min(r,s)`. These are exactly the conditions of `ForkGap.Branch`.

**`ForkWindow.quick`** proves that if `(r−d)+(s−d) ≤ 4`, then `k+3 ≤ T+h`. No common lag is required.

1. The box fixes the first `k+1` center readings. [`Grow.bound`](Ruliology/CellularAutomata/Rule30Orbit/Extension.lean) shows that `L ≥ 2` distinct infinite center futures sharing an initial word of length `n` satisfy `L+n ≤ T+h`. Thus if `T+h < k+3` the four futures agree forever.
2. With identical center futures, a western split at depth `d` requires a white center and different eastern neighbors at time offset `d`. On the side with the black neighbor, the later split requires a black center to reset that neighbor. Two equal black neighbors still agree on the update immediately following a reset.
3. `ForkWindow.hole` obtains an offset `i` with `d < i`, `i+1 < max(r,s)` and `i ≠ min(r,s)`. The center there is black for **every** visit in the box class. The four-unit budget leaves no such offset.

**What remains.** `ForkWindow.solution` needs these configurations for every `k`. Unbounded radii suffice by restriction. Under the periodic hypothesis, `ForkSupply.supply` gives, for each `k`, fixed `p,d` with `0 < p ≤ 2^k h`, `h ∣ p`, and `k ≤ d ≤ 2^k h`. For every pair of lower bounds `A,B` it supplies ages `x,x+p,z,z+p` with `A ≤ x < z` and split depths `d,s+p,s`, where `s ≥ B` and `s > d`. This supplies no short upper bound on `s−d`. Moreover, `ShiftLock.locked` shows that translated visits with the cross-match `Box x z p` cost at least `p+2`, already too much when `p ≥ 3`.

## Other entry points

| Source | What to check |
|---|---|
| [WestTree](Ruliology/CellularAutomata/Rule30Orbit/WestTree.lean) and [Relay](Ruliology/CellularAutomata/Rule30Orbit/Relay.lean) | `WestTree.period_bound` bounds a four-way tree of height `j` by `j < T+h` and `4^j ≤ (T+h) 3^j`. The counting proof tracks shared center futures. |
| [Ancestry](Ruliology/CellularAutomata/Rule30Orbit/Ancestry.lean) and [Discrepancy](Ruliology/CellularAutomata/Rule30Orbit/Discrepancy.lean) | `Balance.uniform` first chooses a divisibility scale and an imbalance bound under periodicity. Only then does it quantify over admissible lags and gaps. `Spectrum.iff_high` characterizes nonperiodicity of a binary trace by agreement tests at all scales. |
| [Mirrors](Ruliology/CellularAutomata/Rule30Orbit/Mirrors.lean) and [MovingMirror](Ruliology/CellularAutomata/Rule30Orbit/MovingMirror.lean) | Put `M_d(t) = cell t (−d) XOR cell t d`. Unconditionally, for every `a ≥ 1`, some `d ∈ [a,a+7]` makes `M_d XOR F(M_0,…,M_{d−1})` nonperiodic for **every** Boolean function `F`. See `MirrorEight.nonlinear`. Under center periodicity the interval shrinks to seven distances for `a ≥ 2`. The classification for the `011` clock has a separate hypothesis. |
| [MirrorRanks](Ruliology/CellularAutomata/Rule30Orbit/MirrorRanks.lean) | `Outer.forced_mirror` compares ages `x < y`. Equal center readings through offset `y+18` force a discrepancy at mirror 3 or 4 by then. The certificate tracks pairs of nine-bit windows with free exterior inputs. The rank check adapts Dusty Galindo’s paired-window method to the center and the two outer mirror XORs. |
| [Game](Ruliology/CellularAutomata/Rule30Orbit/Game.lean) and [Pairs](Ruliology/CellularAutomata/Rule30Orbit/Pairs.lean) | `DualLadder.fixed_pair` takes `H = h+2`. For every `N ≥ 2(7H² + 59H)` some word on sites `3,…,N+2` occurs arbitrarily late and eventually determines sites 1 and 2. The length bound is independent of `T`. The word and cutoff may depend on `N`. `Play.problem1_of_trees` gives a finite-tree criterion. |
| [Observations](Ruliology/CellularAutomata/Rule30Orbit/Observations.lean) and [Leading](Ruliology/CellularAutomata/Rule30Orbit/Leading.lean) | `ShortMark.timed` finds a spatial `010` starting in sites `k+1,…,k+5` between ages `A` and `4A+3k+37`. `Leading.bounded` shows that a first disagreement at `−j` and agreement through `+j` from `−j+1` force `j+2 ≤ T+h`. `LeadingStep.extend` specifies the extra predecessor pair needed to increase this depth. |
| [Slide](Ruliology/CellularAutomata/Rule30Orbit/Slide.lean) | `Slide.limit` and `Slide.growth` bound the number `L` of different words on sites `1,…,w` by `T+w+2+h·slots(w)` with `2844·250^w·slots(w) ≤ 10000·469^w`. The code scans right to left and tracks two inverse steps with 44 states. A sufficiently large **lower** bound on the singleton vocabulary is still needed. |
| [Returns](Ruliology/CellularAutomata/Rule30Orbit/Returns.lean) | `Rule30BinaryReturn.joint_excess` applies to a suffix starting at positive age of the joint trace `(c, c OR cell(+1))` tiled by two fixed nonempty words. The binary directive has factor complexity `p(n)−n → ∞`, even for unequal tile lengths. The aligned-period and `011` gap versions specialize this statement. |

## Conditional transfers

[Pulse](Ruliology/CellularAutomata/Rule30Orbit/Pulse.lean) assumes `Cut T gate` with `T ≥ 3`. A row with leftmost black cell at `−(T−2)` evolves next to a white wall. For every `k`, site `−1` emits `[b,b,!b]` at times `3k+1,3k+2,3k+3` with `b = gate (k+1)`. Under this assumption, the additive factor complexity of the gate tends to infinity, both with and without its first sample.

[Masks](Ruliology/CellularAutomata/Rule30Orbit/Masks.lean) converts the following hypotheses into the dyadic agreement test `Spectrum.High`.

- If some mirror XOR at distance 1 through 4 is not eventually periodic, that same distance passes the test at every scale.
- If masks on intervals `[a,b]` and `[c,d]` with `a < c` and `b < d` cannot both have eventually periodic traces, at least one passes the test. If the singleton mask on `[0,0]` reads the center, eventual center periodicity then forces every mask strictly on one side of the center to pass.
- If no bond trace can be eventually periodic together with the center, eventual center periodicity forces every bond trace to pass.

## Verification

From the repository root, build the standalone Lean catalog module and check a theorem in its declaring module.

```sh
cd lean
lake build Ruliology.CellularAutomata.Rule30Orbit
lake env lean --run ../Check.lean Ruliology.CellularAutomata.Rule30Orbit.Forks \
  --claim partial --headline Ruliology.CellularAutomata.Rule30Orbit.ForkWindow.quick
```

For another result, replace the module and headline with the corresponding names. The umbrella imports the proof modules. The lag and mirror proofs check the packed data. A partial check verifies the stated implication with its hypotheses. The existence of quick forks at unbounded radii remains open.
