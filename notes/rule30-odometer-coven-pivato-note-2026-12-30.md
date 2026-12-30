# Strengthening of Coven–Pivato–Yassawi in `Rule30PrizeKit`

**Date:** 30 December 2026  
**Source:** `equivalents/Rule30Equivalents/Odometer.lean` (commit `4648bc30`)

---

## 1. The Result in `Odometer.lean`
In the right-edge frame of Rule 30, `Odometer.lean` proves that for **every** nonzero finite configuration `a : ℕ` (`ha : a ≠ 0`), the orbit closure under the right-edge map `G` is topologically conjugate to the 2-adic odometer $(\mathbb{Z}_2, +1)$:
- `ψ_add_one` (L141): `ψ a (α + 1) = G (ψ a α)`
- `isClosedEmbedding_ψ` (L267): `Topology.IsClosedEmbedding (ψ a)` for all `a ≠ 0`
- `isClosedEmbedding_seed` (L298): `Topology.IsClosedEmbedding (ψ 1)`
- `range_seed` (L301): `Set.range (ψ 1) = closure (Set.range row)`

## 2. Relation to Coven–Pivato–Yassawi (2007)
Coven, Pivato, and Yassawi (2007, *"Ergodic theory of cellular automata"* / odometer dynamics) proved the **generic** version: a dense $G_\delta$ set of configurations has odometer dynamics. `Odometer.lean` proves it **unconditionally for every nonzero finite configuration** (`a ≠ 0`), including the single-black-cell seed (`a = 1`).

## 3. Consequence and Boundary
Because $(\mathbb{Z}_2, +1)$ is uniquely ergodic (with Haar measure as its unique invariant measure), `isClosedEmbedding_seed` + `range_seed` + `ψ_add_one` immediately give **exact single-orbit equidistribution** of the seed's orbit in the right-edge frame—for the actual seed, not merely for almost every configuration.

**Boundary:** This does **not** settle Problem 1 or Problem 2, because the center column `c(t)` reads `bit t` of `row t` (a moving diagonal coordinate along the orbit rather than a fixed bit).
