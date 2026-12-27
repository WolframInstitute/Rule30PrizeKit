module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# Bias contraction, Markov non-preservation, half-line equilibration, and Doob L^2 bounds for Rule 30

Probabilistic and measure-theoretic properties of Rule 30 on biased i.i.d. Bernoulli(p)
initial measures, irreducible 2-state stationary Markov initial measures, and left-uniform
half-line perturbations, formulated in exact integer arithmetic over finite light cones:

1. Layer-1 peeling, Bernoulli & spatial Walsh contraction, Markov `L^2` drop, and even-`t` affineness:
   - `layer1_peeling_identity`: proves `Z(t, 0) = z 0 ^^ (N_0(C_2) mod 2 && z 1) ^^ H_t(z 2, ...)`
     for every `t : Nat`, with `N_0(C_2)` depending only on coordinates `>= 2` (bridged to
     `Rule30Realization.evol` via `shiftedCone_eq_evol`).
   - `bernoulli_all_t_strict_contraction`: via the internal mod-2 Hockey-Stick/Lucas `2^(val2 t)`
     column-parity chain (`Rule30MahlerLucasEastAlgebra.{binom2, hockey_stick}`), proves strict
     center-bias contraction `|E_t(beta)| <= |beta| * (1 - 2 * q^(2^(val2 t) + 1))` with
     `q = min P (D - P)` in exact scaled integer form for every `t >= 1` and every `0 < P < D`.
   - `markov_layer1_l2_variance_drop`: proves the exact pointwise and global all-`t` `L^2`
     Layer-1 Markov variance-drop identity with strict positive lower bound whenever
     `(2*A != D \/ 2*G != D)` (no boundary obstruction at `2*A = D` or `2*G = D`).
   - `bernoulli_spatial_walsh_contraction`: proves Layer-1 peeling and the same all-`t` strict
     contraction for every nonempty finite spatial Walsh character (extending the uniform case
     `beta = 0` of `Rule30WalshFourier`).
   - `even_t_three_var_affineness`: for every even `t = 2*m` (`m >= 1`), proves `Z(2*m, 0)` is
     simultaneously affine in `(z 0, z 1, z 2)` with zero `z 1 * z 2` cross-term.

2. 1-step Markov invariance and cylinder defects:
   - `markov_one_step_invariant_iff_uniform`: via exact length-4 polynomial factorizations for
     `E1 - E0` and `C1 - C0`, proves 1-step center bias and nearest-neighbor correlation are both
     preserved if and only if `2*A = D /\ 2*G = D`.
   - `markov_one_step_nonpreservation`: via exact length-5 cylinder factorizations for the
     1-step Markov defects `D000` and `D010`, proves the 1-step pushforward satisfies the 1-step
     Markov cylinder identities on `000` and `010` if and only if `2*A = D /\ 2*G = D`.

3. Left-`mu_{1/2}` half-line equilibration and Rule 30 `K = 1` Doob `L^2` time-average bound:
   - `left_halfline_spatial_equilibration`: adapts the kit's left-permutive retrodiction
     (`Rule30EntropicBorders.uniform_four_pow_lightcone_preimages`, `Rule30Emulation.rule_leftPermutive`)
     to condition on an arbitrary fixed right configuration `xR`, proving the `k`-cell map
     `spatialMap xR t k` has a two-sided inverse on `Fin k -> Bool` and depends on `xR` only at
     coordinates `>= k - t` (so its `k` free inputs lie strictly left of `-B` whenever `t >= B + k`).
     The new content over `Rule30EntropicBorders` is conditioning on a fixed right configuration.
   - `left_halfline_temporal_equilibration_and_mse`: for any `B >= 0`, `T >= B + 1`, and any
     right configuration on `[-B, +inf)`, proves the tail center-column map on `Fin (T - (B + 1))`
     is an explicit bijection, yielding exact variance `2^m * (S_head^2 + m)`, sharp universal
     bound `2^m * (T + B*(B + 1))`, and exact `B = 0` identity `2^(T - 1) * T`.
   - `bernoulli_doob_k1_time_average_l2_bound`: instantiates finite-cone Doob martingale
     orthogonality directly on `Rule30Realization.evol` for biased Bernoulli(p), proving the exact
     finite integer `K = 1` `L^2` bound `S2 <= V_M + V_R \/ (S2 - V_M - V_R)^2 <= 4 * V_M * V_R`.

These are probabilistic partial results; Rule 30 Prize Problem 2 for the deterministic single-seed
center column remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BiasContraction

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window)
open Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra (binom2 xorSum hockey_stick pascal degree_outside)

/-! ### 1. Shifted Light-Cone Coordinates, `evol` Bridge & Layer-1 Peeling -/

/-- Shifted Rule 30 cone coordinates: `shiftedCone z 0 j = z j` and
    `shiftedCone z (s+1) j = rule (shiftedCone z s j) (shiftedCone z s (j+1)) (shiftedCone z s (j+2))`. -/
def shiftedCone (z : Nat → Bool) : Nat → Nat → Bool
  | 0, j => z j
  | s + 1, j => rule (shiftedCone z s j) (shiftedCone z s (j + 1)) (shiftedCone z s (j + 2))

/-- Zero out coordinates strictly below `k`. -/
def zeroBelow (k : Nat) (z : Nat → Bool) (i : Nat) : Bool :=
  if i < k then false else z i

/-- Update coordinate `idx` to `v`. -/
def updateCoord (z : Nat → Bool) (idx : Nat) (v : Bool) (i : Nat) : Bool :=
  if i == idx then v else z i

/-- Bridge lemma identifying `shiftedCone` with `Rule30Realization.evol`:
    for every bi-infinite initial row `x : Int → Bool` and all `t s j : Nat`,
      `shiftedCone (fun k => x ((k : Int) - (t : Int))) s j = evol x s ((j : Int) - (t : Int) + (s : Int))`. -/
theorem shiftedCone_eq_evol (x : Int → Bool) (t s j : Nat) :
    shiftedCone (fun k => x ((k : Int) - (t : Int))) s j =
      evol x s ((j : Int) - (t : Int) + (s : Int)) := by
  induction s generalizing j with
  | zero =>
    simp only [shiftedCone, evol]
    congr 1; omega
  | succ s ih =>
    simp only [shiftedCone, evol]
    rw [ih j, ih (j + 1), ih (j + 2)]
    congr 1
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega

theorem xorSum_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i, i < n → f i = g i) : xorSum f n = xorSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem xorSum_xor (n : Nat) (f g : Nat → Bool) :
    xorSum (fun i => f i ^^ g i) n = (xorSum f n ^^ xorSum g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum, ih]
    cases xorSum f n <;> cases xorSum g n <;> cases f n <;> cases g n <;> rfl

theorem xorSum_and_right (n : Nat) (f : Nat → Bool) (b : Bool) :
    xorSum (fun i => f i && b) n = (xorSum f n && b) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    simp only [xorSum, ih]
    cases xorSum f n <;> cases f n <;> cases b <;> rfl

private theorem xorSum_shift (n : Nat) (f : Nat → Bool) :
    xorSum f (n + 1) = (f 0 ^^ xorSum (fun i => f (i + 1)) n) := by
  induction n with
  | zero => simp [xorSum]
  | succ n ih =>
    conv => lhs; unfold xorSum
    rw [ih]
    conv => rhs; arg 2; unfold xorSum
    cases f 0 <;> cases xorSum (fun i => f (i + 1)) n <;> cases f (n + 1) <;> rfl

theorem xorSum_rev (n : Nat) (f : Nat → Bool) :
    xorSum (fun s => f (n - 1 - s)) n = xorSum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorSum_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have htail :
        xorSum (fun i => f (n + 1 - 1 - (i + 1))) n = xorSum (fun s => f (n - 1 - s)) n := by
      apply xorSum_congr
      intro i _
      have heq : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
      rw [heq]
    rw [htail, ih]
    simp only [xorSum]
    cases f n <;> cases xorSum f n <;> rfl

theorem xorSum_swap (n : Nat) (a b : Nat → Bool) :
    xorSum (fun s => a s && xorSum b s) n =
      xorSum (fun u => xorSum (fun r => a (u + 1 + r)) (n - 1 - u) && b u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum, ih]
    have hlast : n + 1 - 1 - n = 0 := by omega
    rw [hlast]
    simp only [xorSum, Bool.false_and, Bool.xor_false]
    have hdist :
        (a n && xorSum b n) = xorSum (fun u => a n && b u) n := by
      have hcomm : ∀ x y : Bool, (x && y) = (y && x) := by intro x y; cases x <;> cases y <;> rfl
      rw [hcomm, ← xorSum_and_right]
      apply xorSum_congr
      intro u _
      exact hcomm (b u) (a n)
    rw [hdist, ← xorSum_xor]
    apply xorSum_congr
    intro u hu
    have hsub : n + 1 - 1 - u = (n - 1 - u) + 1 := by omega
    rw [hsub]
    simp only [xorSum]
    have hidx : u + 1 + (n - 1 - u) = n := by omega
    rw [hidx]
    cases xorSum (fun r => a (u + 1 + r)) (n - 1 - u) <;> cases a n <;> cases b u <;> rfl

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : (-x) * (-x) = x * x := by grind
    rw [← hneg]
    exact Int.mul_nonneg (by omega) (by omega)

/-- `shiftedCone z s j` depends only on the cells `j, …, j + 2 * s` of `z`. -/
theorem shiftedCone_congr (z1 z2 : Nat → Bool) (s j : Nat)
    (h : ∀ k, j ≤ k → k ≤ j + 2 * s → z1 k = z2 k) :
    shiftedCone z1 s j = shiftedCone z2 s j := by
  induction s generalizing j with
  | zero => exact h j (Nat.le_refl j) (by omega)
  | succ s ih =>
    simp only [shiftedCone]
    rw [ih j (fun k h1 h2 => h k h1 (by omega)),
        ih (j + 1) (fun k h1 h2 => h k (by omega) (by omega)),
        ih (j + 2) (fun k h1 h2 => h k (by omega) (by omega))]

private theorem shiftedCone_telescope (z : Nat → Bool) (s j : Nat) :
    shiftedCone z s j = (z j ^^ xorSum (fun r => shiftedCone z r (j + 1) || shiftedCone z r (j + 2)) s) := by
  induction s with
  | zero => simp [shiftedCone, xorSum]
  | succ s ih =>
    simp only [shiftedCone, rule, xorSum, ih]
    cases z j <;> cases xorSum (fun r => shiftedCone z r (j + 1) || shiftedCone z r (j + 2)) s <;>
      cases (shiftedCone z s (j + 1) || shiftedCone z s (j + 2)) <;> rfl

private theorem shiftedCone_peel_col (z : Nat → Bool) (s j : Nat) :
    shiftedCone z s j = (z j ^^ shiftedCone (zeroBelow (j + 1) z) s j) := by
  rw [shiftedCone_telescope z s j, shiftedCone_telescope (zeroBelow (j + 1) z) s j]
  have hm : zeroBelow (j + 1) z j = false := by simp [zeroBelow]
  rw [hm, Bool.false_xor]
  congr 1
  apply xorSum_congr
  intro r _
  have h1 : shiftedCone z r (j + 1) = shiftedCone (zeroBelow (j + 1) z) r (j + 1) :=
    shiftedCone_congr _ _ r (j + 1) (fun k hk _ => by simp [zeroBelow]; omega)
  have h2 : shiftedCone z r (j + 2) = shiftedCone (zeroBelow (j + 1) z) r (j + 2) :=
    shiftedCone_congr _ _ r (j + 2) (fun k hk _ => by simp [zeroBelow]; omega)
  rw [h1, h2]

/-- Parity of zeros in column 2 over `0 <= s < t`: `N_0(C_2) mod 2`. -/
def col2ZeroParity (z : Nat → Bool) (t : Nat) : Bool :=
  xorSum (fun s => !(shiftedCone z s 2)) t

private theorem col2ZeroParity_congr (z1 z2 : Nat → Bool) (t : Nat)
    (h : ∀ k, 2 ≤ k → k ≤ 2 * t → z1 k = z2 k) :
    col2ZeroParity z1 t = col2ZeroParity z2 t := by
  apply xorSum_congr
  intro s hs
  congr 1
  exact shiftedCone_congr z1 z2 s 2 (fun k h1 h2 => h k h1 (by omega))

private theorem bool_or_xor_left (b a c : Bool) :
    ((b ^^ a) || c) = ((!c && b) ^^ (a || c)) := by
  cases b <;> cases a <;> cases c <;> rfl

/-- For every `t : Nat` and `z : Nat → Bool`:
      `shiftedCone z t 0 = z 0 ^^ (col2ZeroParity z t && z 1) ^^ shiftedCone (zeroBelow 2 z) t 0`,
    and `col2ZeroParity z t = col2ZeroParity (zeroBelow 2 z) t`. -/
theorem layer1_peeling_identity (z : Nat → Bool) (t : Nat) :
    shiftedCone z t 0 = (z 0 ^^ (col2ZeroParity z t && z 1) ^^ shiftedCone (zeroBelow 2 z) t 0) ∧
    col2ZeroParity z t = col2ZeroParity (zeroBelow 2 z) t := by
  have hN0 : col2ZeroParity z t = col2ZeroParity (zeroBelow 2 z) t :=
    col2ZeroParity_congr z (zeroBelow 2 z) t (fun k hk _ => by simp [zeroBelow]; omega)
  refine ⟨?_, hN0⟩
  rw [shiftedCone_telescope z t 0, shiftedCone_telescope (zeroBelow 2 z) t 0]
  have hm0 : zeroBelow 2 z 0 = false := by simp [zeroBelow]
  rw [hm0, Bool.false_xor]
  have hsum :
      xorSum (fun r => shiftedCone z r 1 || shiftedCone z r 2) t =
      ((col2ZeroParity z t && z 1) ^^
        xorSum (fun r => shiftedCone (zeroBelow 2 z) r 1 || shiftedCone (zeroBelow 2 z) r 2) t) := by
    have hstep :
        xorSum (fun r => shiftedCone z r 1 || shiftedCone z r 2) t =
        xorSum (fun r =>
          ((!(shiftedCone z r 2) && z 1) ^^
            (shiftedCone (zeroBelow 2 z) r 1 || shiftedCone (zeroBelow 2 z) r 2))) t := by
      apply xorSum_congr
      intro r _
      have h1 : shiftedCone z r 1 = (z 1 ^^ shiftedCone (zeroBelow 2 z) r 1) :=
        shiftedCone_peel_col z r 1
      have h2 : shiftedCone z r 2 = shiftedCone (zeroBelow 2 z) r 2 :=
        shiftedCone_congr z (zeroBelow 2 z) r 2 (fun k hk _ => by simp [zeroBelow]; omega)
      rw [h1, h2, bool_or_xor_left]
    rw [hstep, xorSum_xor, xorSum_and_right]
    rfl
  rw [hsum]
  cases z 0 <;> cases (col2ZeroParity z t && z 1) <;>
    cases xorSum (fun r => shiftedCone (zeroBelow 2 z) r 1 || shiftedCone (zeroBelow 2 z) r 2) t <;> rfl

/-! ### 2. Hockey-Stick Column-Parity Chain & Lucas `val2` Valuation -/

theorem hockey_stick_rev (n d : Nat) :
    xorSum (fun s => binom2 (n + d - 1 - s) d) n = binom2 (n + d) (d + 1) := by
  have hsplit : xorSum (fun x => binom2 x d) (n + d) = xorSum (fun s => binom2 (d + s) d) n := by
    induction n with
    | zero =>
      simp only [Nat.zero_add, xorSum]
      have h0 : ∀ x, x < d → binom2 x d = false := fun x hx => degree_outside hx
      have h' : xorSum (fun x => binom2 x d) d = xorSum (fun _ => false) d := xorSum_congr h0
      rw [h']
      have hz : ∀ m, xorSum (fun _ => false) m = false := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [xorSum, ihm]
      exact hz d
    | succ n ih =>
      have hadd : n + 1 + d = (n + d) + 1 := by omega
      rw [hadd]
      simp only [xorSum, ih]
      have harg : d + n = n + d := by omega
      rw [harg]
  have hhs := hockey_stick (n + d) d
  rw [← hhs, hsplit, ← xorSum_rev n (fun s => binom2 (d + s) d)]
  apply xorSum_congr
  intro s hs
  have harg : d + (n - 1 - s) = n + d - 1 - s := by omega
  rw [harg]

/-- Depth-`d` Hockey-Stick column-parity functional `K_d(t)` using `Rule30MahlerLucasEastAlgebra.binom2`. -/
def colParityKd (z : Nat → Bool) (t d : Nat) : Bool :=
  xorSum (fun s => binom2 (t - 1 - s) d && !(shiftedCone z s (2 * d + 2))) (t - d)

private theorem colParityKd_zero (z : Nat → Bool) (t : Nat) :
    colParityKd z t 0 = col2ZeroParity z t := by
  simp only [colParityKd, col2ZeroParity, Nat.sub_zero]
  apply xorSum_congr
  intro s _
  simp [binom2]

private theorem colParityKd_congr (z1 z2 : Nat → Bool) (t d : Nat)
    (h : ∀ k, 2 * d + 2 ≤ k → k ≤ 2 * t → z1 k = z2 k) :
    colParityKd z1 t d = colParityKd z2 t d := by
  apply xorSum_congr
  intro s hs
  congr 2
  exact shiftedCone_congr z1 z2 s (2 * d + 2) (fun k h1 h2 => h k h1 (by omega))

private theorem hockey_stick_parity_recursion (z : Nat → Bool) (t d : Nat) (hd : d < t) :
    (binom2 t (d + 1) = true →
      colParityKd z t d = (z (2 * d + 2) ^^ colParityKd (zeroBelow (2 * d + 3) z) t d)) ∧
    (binom2 t (d + 1) = false →
      colParityKd z t d =
        ((colParityKd z t (d + 1) && z (2 * d + 3)) ^^ colParityKd (zeroBelow (2 * d + 4) z) t d)) := by
  have hpeel1 :
      colParityKd z t d =
        ((binom2 t (d + 1) && z (2 * d + 2)) ^^ colParityKd (zeroBelow (2 * d + 3) z) t d) := by
    have hterm :
        colParityKd z t d =
        xorSum (fun s =>
          (binom2 (t - 1 - s) d && z (2 * d + 2)) ^^
          (binom2 (t - 1 - s) d && !(shiftedCone (zeroBelow (2 * d + 3) z) s (2 * d + 2)))) (t - d) := by
      apply xorSum_congr
      intro s _
      rw [shiftedCone_peel_col z s (2 * d + 2)]
      cases binom2 (t - 1 - s) d <;> cases z (2 * d + 2) <;>
        cases shiftedCone (zeroBelow (2 * d + 3) z) s (2 * d + 2) <;> rfl
    rw [hterm, xorSum_xor, xorSum_and_right]
    have hhs : xorSum (fun s => binom2 (t - 1 - s) d) (t - d) = binom2 t (d + 1) := by
      have h := hockey_stick_rev (t - d) d
      have htd : t - d + d = t := by omega
      rw [htd] at h
      exact h
    rw [hhs]
    rfl
  constructor
  · intro hodd
    rw [hpeel1, hodd, Bool.true_and]
  · intro heven
    rw [hpeel1, heven, Bool.false_and, Bool.false_xor]
    let z' := zeroBelow (2 * d + 3) z
    let z'' := zeroBelow (2 * d + 4) z
    have hnot_eq : ∀ s, s < t - d →
        (!(shiftedCone z' s (2 * d + 2))) =
          (true ^^ xorSum (fun u => shiftedCone z' u (2 * d + 3) || shiftedCone z' u (2 * d + 4)) s) := by
      intro s _
      rw [shiftedCone_telescope z' s (2 * d + 2)]
      have hz'0 : z' (2 * d + 2) = false := by simp [z', zeroBelow]
      rw [hz'0, Bool.false_xor]
      cases xorSum (fun u => shiftedCone z' u (2 * d + 3) || shiftedCone z' u (2 * d + 4)) s <;> rfl
    have hnot_eq2 : ∀ s, s < t - d →
        (!(shiftedCone z'' s (2 * d + 2))) =
          (true ^^ xorSum (fun u => shiftedCone z'' u (2 * d + 3) || shiftedCone z'' u (2 * d + 4)) s) := by
      intro s _
      rw [shiftedCone_telescope z'' s (2 * d + 2)]
      have hz''0 : z'' (2 * d + 2) = false := by simp [z'', zeroBelow]
      rw [hz''0, Bool.false_xor]
      cases xorSum (fun u => shiftedCone z'' u (2 * d + 3) || shiftedCone z'' u (2 * d + 4)) s <;> rfl
    have hrewrite : ∀ (w : Nat → Bool),
        (∀ s, s < t - d → (!(shiftedCone w s (2 * d + 2))) =
          (true ^^ xorSum (fun u => shiftedCone w u (2 * d + 3) || shiftedCone w u (2 * d + 4)) s)) →
        colParityKd w t d = xorSum (fun u =>
          binom2 (t - 1 - u) (d + 1) && (shiftedCone w u (2 * d + 3) || shiftedCone w u (2 * d + 4))) (t - d - 1) := by
      intro w hw
      have h1 : colParityKd w t d =
          xorSum (fun s =>
            binom2 (t - 1 - s) d ^^
            (binom2 (t - 1 - s) d &&
              xorSum (fun u => shiftedCone w u (2 * d + 3) || shiftedCone w u (2 * d + 4)) s)) (t - d) := by
        apply xorSum_congr
        intro s hs
        rw [hw s hs]
        cases binom2 (t - 1 - s) d <;>
          cases xorSum (fun u => shiftedCone w u (2 * d + 3) || shiftedCone w u (2 * d + 4)) s <;> rfl
      rw [h1, xorSum_xor]
      have hhs0 : xorSum (fun s => binom2 (t - 1 - s) d) (t - d) = false := by
        have h := hockey_stick_rev (t - d) d
        have htd : t - d + d = t := by omega
        rw [htd] at h
        rw [h, heven]
      rw [hhs0, Bool.false_xor, xorSum_swap]
      have htd_pos : t - d = (t - d - 1) + 1 := by omega
      rw [htd_pos]
      simp only [xorSum]
      have hlast : (t - d - 1) + 1 - 1 - (t - d - 1) = 0 := by omega
      rw [hlast]
      simp only [xorSum, Bool.false_and, Bool.xor_false]
      apply xorSum_congr
      intro u hu
      congr 1
      have hhs_u :
          xorSum (fun r => binom2 (t - 1 - (u + 1 + r)) d) ((t - d - 1) + 1 - 1 - u) =
          binom2 (t - 1 - u) (d + 1) := by
        have h := hockey_stick_rev (t - d - 1 - u) d
        have heq1 : t - d - 1 - u + d = t - 1 - u := by omega
        rw [heq1] at h
        rw [← h]
        have hlen : (t - d - 1) + 1 - 1 - u = t - d - 1 - u := by omega
        rw [hlen]
        apply xorSum_congr
        intro r _
        have harg : t - 1 - (u + 1 + r) = t - 1 - u - 1 - r := by omega
        rw [harg]
      exact hhs_u
    rw [hrewrite z' hnot_eq, hrewrite z'' hnot_eq2]
    have hstep :
        xorSum (fun u =>
          binom2 (t - 1 - u) (d + 1) && (shiftedCone z' u (2 * d + 3) || shiftedCone z' u (2 * d + 4))) (t - d - 1) =
        xorSum (fun u =>
          ((binom2 (t - 1 - u) (d + 1) && !(shiftedCone z u (2 * d + 4))) && z (2 * d + 3)) ^^
          (binom2 (t - 1 - u) (d + 1) &&
            (shiftedCone z'' u (2 * d + 3) || shiftedCone z'' u (2 * d + 4)))) (t - d - 1) := by
      apply xorSum_congr
      intro u _
      have hz'3 : shiftedCone z' u (2 * d + 3) = (z (2 * d + 3) ^^ shiftedCone z'' u (2 * d + 3)) := by
        rw [shiftedCone_peel_col z' u (2 * d + 3)]
        have hval : z' (2 * d + 3) = z (2 * d + 3) := by simp [z', zeroBelow]
        have hmf : shiftedCone (zeroBelow (2 * d + 4) z') u (2 * d + 3) = shiftedCone z'' u (2 * d + 3) :=
          shiftedCone_congr _ _ u (2 * d + 3) (fun k _ _ => by
            simp only [zeroBelow, z', z'']
            by_cases hk : k < 2 * d + 4
            · simp [hk]
            · have hk2 : ¬ (k < 2 * d + 3) := by omega
              simp [hk, hk2])
        rw [hval, hmf]
      have hz'4 : shiftedCone z' u (2 * d + 4) = shiftedCone z u (2 * d + 4) :=
        shiftedCone_congr _ _ u (2 * d + 4) (fun k hk _ => by simp [z', zeroBelow]; omega)
      have hz''4 : shiftedCone z'' u (2 * d + 4) = shiftedCone z u (2 * d + 4) :=
        shiftedCone_congr _ _ u (2 * d + 4) (fun k hk _ => by simp [z'', zeroBelow]; omega)
      rw [hz'3, hz'4, hz''4, bool_or_xor_left]
      cases binom2 (t - 1 - u) (d + 1) <;> cases shiftedCone z u (2 * d + 4) <;>
        cases z (2 * d + 3) <;> cases shiftedCone z'' u (2 * d + 3) <;> rfl
    rw [hstep, xorSum_xor, xorSum_and_right]
    have hKd :
        xorSum (fun u => binom2 (t - 1 - u) (d + 1) && !(shiftedCone z u (2 * d + 4))) (t - d - 1) =
        colParityKd z t (d + 1) := by
      simp only [colParityKd]
      have hlen : t - d - 1 = t - (d + 1) := by omega
      have hcol : 2 * (d + 1) + 2 = 2 * d + 4 := by omega
      rw [hlen, hcol]
    rw [hKd]

/-- 2-adic valuation `val2 t` (returns `0` for `t = 0`). -/
def val2 (t : Nat) : Nat :=
  if h : t > 0 ∧ t % 2 = 0 then
    have : t / 2 < t := by omega
    1 + val2 (t / 2)
  else 0
termination_by t

private theorem val2_odd {t : Nat} (h : t % 2 = 1) : val2 t = 0 := by
  unfold val2
  have hne : ¬ (t > 0 ∧ t % 2 = 0) := by omega
  simp [hne]

private theorem val2_double {t : Nat} (ht : t > 0) : val2 (2 * t) = 1 + val2 t := by
  conv => lhs; unfold val2
  have hcond : 2 * t > 0 ∧ (2 * t) % 2 = 0 := by omega
  simp only [hcond, and_self, dite_true]
  have hdiv : 2 * t / 2 = t := by omega
  rw [hdiv]

private theorem pow2_val2_le {t : Nat} (ht : t > 0) : 2 ^ val2 t ≤ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases he : t % 2 = 0
    · have ht2 : t / 2 > 0 := by omega
      have hlt : t / 2 < t := by omega
      have h2 : t = 2 * (t / 2) := by omega
      have hv : val2 t = 1 + val2 (t / 2) := by
        conv => lhs; rw [h2]
        exact val2_double ht2
      rw [hv, Nat.pow_add, Nat.pow_one]
      have hih := ih (t / 2) hlt ht2
      omega
    · have ho : t % 2 = 1 := by omega
      rw [val2_odd ho, Nat.pow_zero]
      omega

private theorem binom2_even_odd (n k : Nat) : binom2 (2 * n) (2 * k + 1) = false := by
  simp only [binom2, decide_eq_false_iff_not]
  intro h
  have h0 := congrArg (fun x : Nat => x.testBit 0) h
  rw [Nat.testBit_and] at h0
  have hn0 : (2 * n).testBit 0 = false := by
    rw [Nat.testBit_zero]; simp
  have hk0 : (2 * k + 1).testBit 0 = true := by
    rw [Nat.testBit_zero]; simp
  rw [hn0, hk0] at h0
  cases h0

private theorem binom2_even_even (n k : Nat) : binom2 (2 * n) (2 * k) = binom2 n k := by
  cases h1 : binom2 n k
  · simp only [binom2, decide_eq_false_iff_not] at h1 ⊢
    intro h2
    apply h1
    apply Nat.eq_of_testBit_eq
    intro j
    have hj := congrArg (fun x : Nat => x.testBit (j + 1)) h2
    rw [Nat.testBit_and] at hj ⊢
    have hmul : ∀ m, (2 * m).testBit (j + 1) = m.testBit j := by
      intro m; rw [Nat.testBit_succ, show 2 * m / 2 = m by omega]
    rw [hmul n, hmul k] at hj
    exact hj
  · simp only [binom2, decide_eq_true_eq] at h1 ⊢
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]; simp
    | succ j =>
      rw [Nat.testBit_and]
      have hmul : ∀ m, (2 * m).testBit (j + 1) = m.testBit j := by
        intro m; rw [Nat.testBit_succ, show 2 * m / 2 = m by omega]
      rw [hmul n, hmul k]
      have hj := congrArg (fun x : Nat => x.testBit j) h1
      rw [Nat.testBit_and] at hj
      exact hj

private theorem binom2_lucas_val2 (t : Nat) (ht : t > 0) :
    (∀ r, 1 ≤ r → r < 2 ^ val2 t → binom2 t r = false) ∧
    binom2 t (2 ^ val2 t) = true := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases he : t % 2 = 0
    · have ht2 : t / 2 > 0 := by omega
      have hlt : t / 2 < t := by omega
      have h2 : t = 2 * (t / 2) := by omega
      have hv : val2 t = 1 + val2 (t / 2) := by
        conv => lhs; rw [h2]
        exact val2_double ht2
      have ⟨hih_lt, hih_eq⟩ := ih (t / 2) hlt ht2
      constructor
      · intro r hr1 hr2
        rw [hv, Nat.pow_add, Nat.pow_one] at hr2
        by_cases hre : r % 2 = 0
        · have hr2' : r = 2 * (r / 2) := by omega
          rw [h2, hr2', binom2_even_even]
          exact hih_lt (r / 2) (by omega) (by omega)
        · have hr2' : r = 2 * (r / 2) + 1 := by omega
          rw [h2, hr2', binom2_even_odd]
      · rw [hv, Nat.pow_add, Nat.pow_one]
        have hrew : binom2 t (2 * 2 ^ val2 (t / 2)) = binom2 (2 * (t / 2)) (2 * 2 ^ val2 (t / 2)) := by
          rw [← h2]
        rw [hrew, binom2_even_even]
        exact hih_eq
    · have ho : t % 2 = 1 := by omega
      rw [val2_odd ho, Nat.pow_zero]
      constructor
      · intro r hr1 hr2; omega
      · simp only [binom2, decide_eq_true_eq]
        apply Nat.eq_of_testBit_eq
        intro j
        cases j with
        | zero =>
          rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
          simp [ho]
        | succ j =>
          rw [Nat.testBit_and]
          have h1j : (1 : Nat).testBit (j + 1) = false := by
            rw [Nat.testBit_succ]; simp
          rw [h1j, Bool.and_false]

/-! ### 3. Stationary 2-State Markov Weights, Parity Bound, Bernoulli Contraction & `L^2` Variance Drop -/

/-- Stationary initial weight numerator: `pi_0 = G / (A + G)`, `pi_1 = A / (A + G)`. -/
def markovInitWt (A G : Int) (b : Bool) : Int :=
  if b then A else G

/-- Transition weight numerator `D * M(b, b')`. -/
def markovTransWt (A G D : Int) (b b' : Bool) : Int :=
  match b, b' with
  | false, false => D - A
  | false, true  => A
  | true,  false => G
  | true,  true  => D - G

private theorem markovTransWt_sum (A G D : Int) (b : Bool) :
    markovTransWt A G D b false + markovTransWt A G D b true = D := by
  cases b <;> simp [markovTransWt] <;> omega

private theorem markovTransWt_ge_m {A G D m : Int}
    (h1 : m ≤ A) (h2 : m ≤ D - A) (h3 : m ≤ G) (h4 : m ≤ D - G) (b b' : Bool) :
    m ≤ markovTransWt A G D b b' := by
  cases b <;> cases b' <;> simp [markovTransWt] <;> first | exact h1 | exact h2 | exact h3 | exact h4

private theorem stationary_margin_bound {A G D m : Int}
    (hA0 : 0 < A) (hAD : A < D) (hG0 : 0 < G) (hGD : G < D)
    (h1 : m ≤ A) (h2 : m ≤ D - A) (h3 : m ≤ G) (h4 : m ≤ D - G) (b : Bool) :
    m * (A + G) ≤ markovInitWt A G b * D := by
  cases b <;> simp only [markovInitWt, Bool.false_eq_true, ↓reduceIte]
  · by_cases hAG : A + G ≤ D
    · have : m * (A + G) ≤ G * (A + G) := Int.mul_le_mul_of_nonneg_right h3 (by omega)
      have : G * (A + G) ≤ G * D := Int.mul_le_mul_of_nonneg_left hAG (by omega)
      omega
    · have h1' : m * (A + G) ≤ (D - A) * (A + G) := Int.mul_le_mul_of_nonneg_right h2 (by omega)
      have hdiff : G * D - (D - A) * (A + G) = A * (A + G - D) := by grind
      have hpos : 0 ≤ A * (A + G - D) := Int.mul_nonneg (by omega) (by omega)
      omega
  · by_cases hAG : A + G ≤ D
    · have : m * (A + G) ≤ A * (A + G) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      have : A * (A + G) ≤ A * D := Int.mul_le_mul_of_nonneg_left hAG (by omega)
      omega
    · have h1' : m * (A + G) ≤ (D - G) * (A + G) := Int.mul_le_mul_of_nonneg_right h4 (by omega)
      have hdiff : A * D - (D - G) * (A + G) = G * (A + G - D) := by grind
      have hpos : 0 ≤ G * (A + G - D) := Int.mul_nonneg (by omega) (by omega)
      omega

/-- Exact unnormalized stationary Markov weight on coordinates `k .. L - 1` (for `k < L`). -/
def markovWtFrom (A G D : Int) (k L : Nat) (z : Nat → Bool) : Int :=
  if h : k + 1 < L then
    have : L - (k + 1) < L - k := by omega
    markovTransWt A G D (z (k + 1)) (z k) * markovWtFrom A G D (k + 1) L z
  else
    markovInitWt A G (z k)
termination_by L - k

private theorem markovWtFrom_nonneg {A G D : Int}
    (hA0 : 0 ≤ A) (hAD : A ≤ D) (hG0 : 0 ≤ G) (hGD : G ≤ D)
    (k L : Nat) (z : Nat → Bool) : 0 ≤ markovWtFrom A G D k L z := by
  unfold markovWtFrom
  split
  · have ht : 0 ≤ markovTransWt A G D (z (k + 1)) (z k) := by
      cases z (k + 1) <;> cases z k <;> simp [markovTransWt] <;> omega
    exact Int.mul_nonneg ht (markovWtFrom_nonneg hA0 hAD hG0 hGD (k + 1) L z)
  · cases z k <;> simp [markovInitWt] <;> omega
termination_by L - k

private theorem markovWtFrom_congr (A G D : Int) (k L : Nat) (hkL : k < L) (z1 z2 : Nat → Bool)
    (h : ∀ i, k ≤ i → i < L → z1 i = z2 i) :
    markovWtFrom A G D k L z1 = markovWtFrom A G D k L z2 := by
  unfold markovWtFrom
  split
  · rename_i hlt
    rw [h (k + 1) (by omega) hlt, h k (by omega) hkL]
    congr 1
    exact markovWtFrom_congr A G D (k + 1) L hlt z1 z2 (fun i h1 h2 => h i (by omega) h2)
  · rw [h k (by omega) hkL]
termination_by L - k

/-- Exact sum over all Boolean assignments to coordinates `k, k + 1, ..., L - 1`. -/
def sumCone (k L : Nat) (z : Nat → Bool) (f : (Nat → Bool) → Int) : Int :=
  if h : k < L then
    have : L - (k + 1) < L - k := by omega
    sumCone (k + 1) L (updateCoord z k false) f + sumCone (k + 1) L (updateCoord z k true) f
  else f z
termination_by L - k

private theorem sumCone_congr (k L : Nat) (z : Nat → Bool) (f g : (Nat → Bool) → Int)
    (h : ∀ w, (∀ i, i < k ∨ L ≤ i → w i = z i) → f w = g w) :
    sumCone k L z f = sumCone k L z g := by
  unfold sumCone
  split
  · rename_i hlt
    have h1 := sumCone_congr (k + 1) L (updateCoord z k false) f g (fun w hw =>
      h w (fun i hi => by
        rw [hw i (by omega)]
        simp only [updateCoord]
        have hne : (i == k) = false := by
          cases hi with
          | inl hlt2 => exact beq_false_of_ne (by omega)
          | inr hge => exact beq_false_of_ne (by omega)
        simp [hne]))
    have h2 := sumCone_congr (k + 1) L (updateCoord z k true) f g (fun w hw =>
      h w (fun i hi => by
        rw [hw i (by omega)]
        simp only [updateCoord]
        have hne : (i == k) = false := by
          cases hi with
          | inl hlt2 => exact beq_false_of_ne (by omega)
          | inr hge => exact beq_false_of_ne (by omega)
        simp [hne]))
    dsimp only
    omega
  · exact h z (fun _ _ => rfl)
termination_by L - k

private theorem sumCone_add (k L : Nat) (z : Nat → Bool) (f g : (Nat → Bool) → Int) :
    sumCone k L z (fun w => f w + g w) = sumCone k L z f + sumCone k L z g := by
  unfold sumCone
  split
  · have h1 := sumCone_add (k + 1) L (updateCoord z k false) f g
    have h2 := sumCone_add (k + 1) L (updateCoord z k true) f g
    dsimp only
    omega
  · rfl
termination_by L - k

private theorem sumCone_mul_left (k L : Nat) (z : Nat → Bool) (c : Int) (f : (Nat → Bool) → Int) :
    sumCone k L z (fun w => c * f w) = c * sumCone k L z f := by
  unfold sumCone
  split
  · have h1 := sumCone_mul_left (k + 1) L (updateCoord z k false) c f
    have h2 := sumCone_mul_left (k + 1) L (updateCoord z k true) c f
    dsimp only
    rw [h1, h2, Int.mul_add]
  · rfl
termination_by L - k

private theorem sumCone_le (k L : Nat) (z : Nat → Bool) (f g : (Nat → Bool) → Int)
    (h : ∀ w, f w ≤ g w) : sumCone k L z f ≤ sumCone k L z g := by
  unfold sumCone
  split
  · have h1 := sumCone_le (k + 1) L (updateCoord z k false) f g h
    have h2 := sumCone_le (k + 1) L (updateCoord z k true) f g h
    dsimp only
    omega
  · exact h z
termination_by L - k

private theorem sumCone_abs_le (k L : Nat) (z : Nat → Bool) (f : (Nat → Bool) → Int) :
    (sumCone k L z f).natAbs ≤ (sumCone k L z (fun w => (f w).natAbs : (Nat → Bool) → Int)) := by
  unfold sumCone
  split
  · have h1 := sumCone_abs_le (k + 1) L (updateCoord z k false) f
    have h2 := sumCone_abs_le (k + 1) L (updateCoord z k true) f
    dsimp only
    omega
  · exact Int.le_refl _
termination_by L - k

private theorem sumCone_updateCoord_comm (k L idx : Nat) (hidx : idx < k) (v : Bool)
    (z : Nat → Bool) (f : (Nat → Bool) → Int) :
    sumCone k L (updateCoord z idx v) f = sumCone k L z (fun w => f (updateCoord w idx v)) := by
  unfold sumCone
  split
  · rename_i hlt
    have hcomm : ∀ b : Bool, updateCoord (updateCoord z idx v) k b = updateCoord (updateCoord z k b) idx v := by
      intro b; funext i; simp only [updateCoord]
      by_cases hi1 : i == k <;> by_cases hi2 : i == idx
      · have : i = k := eq_of_beq hi1
        have : i = idx := eq_of_beq hi2
        omega
      · simp [hi1, hi2]
      · simp [hi1, hi2]
      · simp [hi1, hi2]
    rw [hcomm false, hcomm true,
        sumCone_updateCoord_comm (k + 1) L idx (by omega) v (updateCoord z k false) f,
        sumCone_updateCoord_comm (k + 1) L idx (by omega) v (updateCoord z k true) f]
  · rfl
termination_by L - k

private theorem sumCone_markov_step (A G D : Int) (k L : Nat) (hk : k + 1 < L)
    (z : Nat → Bool) (g : (Nat → Bool) → Int)
    (hg : ∀ w v, g (updateCoord w k v) = g w) :
    sumCone k L z (fun w => markovWtFrom A G D k L w * g w) =
      D * sumCone (k + 1) L z (fun w => markovWtFrom A G D (k + 1) L w * g w) := by
  conv => lhs; unfold sumCone
  have hlt : k < L := by omega
  simp only [hlt, dite_true]
  rw [sumCone_updateCoord_comm (k + 1) L k (Nat.lt_succ_self k) false z,
      sumCone_updateCoord_comm (k + 1) L k (Nat.lt_succ_self k) true z,
      ← sumCone_add, ← sumCone_mul_left]
  apply sumCone_congr
  intro w _
  have hunf : ∀ b : Bool,
      markovWtFrom A G D k L (updateCoord w k b) =
        markovTransWt A G D (w (k + 1)) b * markovWtFrom A G D (k + 1) L w := by
    intro b
    conv => lhs; unfold markovWtFrom
    simp only [hk, dite_true]
    have h1 : updateCoord w k b (k + 1) = w (k + 1) := by
      simp [updateCoord, beq_false_of_ne (by omega : k + 1 ≠ k)]
    have h2 : updateCoord w k b k = b := by simp [updateCoord]
    have h3 : markovWtFrom A G D (k + 1) L (updateCoord w k b) = markovWtFrom A G D (k + 1) L w :=
      markovWtFrom_congr A G D (k + 1) L hk _ _ (fun i h1 _ => by
        simp [updateCoord, beq_false_of_ne (by omega : i ≠ k)])
    rw [h1, h2, h3]
  rw [hunf false, hunf true, hg w false, hg w true]
  have hts := markovTransWt_sum A G D (w (k + 1))
  grind

private theorem sumCone_markov_total (A G D : Int) (k L : Nat) (hkL : k < L) (z : Nat → Bool) :
    sumCone k L z (fun w => markovWtFrom A G D k L w) = (A + G) * D ^ (L - 1 - k) := by
  by_cases hstep : k + 1 < L
  · have h1 := sumCone_markov_step A G D k L hstep z (fun _ => 1) (fun _ _ => rfl)
    simp only [Int.mul_one] at h1
    rw [h1, sumCone_markov_total A G D (k + 1) L hstep z]
    have hexp : L - 1 - k = (L - 1 - (k + 1)) + 1 := by omega
    rw [hexp, Int.pow_succ]
    grind
  · have hkeq : L - 1 - k = 0 := by omega
    rw [hkeq, Int.pow_zero, Int.mul_one]
    conv => lhs; unfold sumCone
    simp only [hkL, dite_true]
    have hnot : ¬ (k + 1 < L) := hstep
    have heval : ∀ b : Bool,
        sumCone (k + 1) L (updateCoord z k b) (fun w => markovWtFrom A G D k L w) = markovInitWt A G b := by
      intro b
      unfold sumCone
      simp only [hnot, dite_false]
      unfold markovWtFrom
      simp only [hnot, dite_false]
      simp [updateCoord]
    rw [heval false, heval true]
    simp [markovInitWt]
    omega
termination_by L - k

private theorem sumCone_markov_drop_from (A G D : Int) (k j L : Nat) (hkj : k ≤ j) (hjL : j < L)
    (z : Nat → Bool) (g : (Nat → Bool) → Int)
    (hg : ∀ w1 w2, (∀ i, j ≤ i → i < L → w1 i = w2 i) → g w1 = g w2) :
    sumCone k L z (fun w => markovWtFrom A G D k L w * g w) =
      D ^ (j - k) * sumCone j L z (fun w => markovWtFrom A G D j L w * g w) := by
  by_cases hlt : k < j
  · have hstep : k + 1 < L := by omega
    rw [sumCone_markov_step A G D k L hstep z g (fun w v =>
      hg _ _ (fun i hi _ => by simp [updateCoord, beq_false_of_ne (by omega : i ≠ k)]))]
    rw [sumCone_markov_drop_from A G D (k + 1) j L (by omega) hjL z g hg]
    have hexp : j - k = (j - (k + 1)) + 1 := by omega
    rw [hexp, Int.pow_succ]
    grind
  · have hkeq : k = j := by omega
    subst hkeq
    simp
termination_by j - k

private theorem sumCone_markov_drop (A G D : Int) (j L : Nat) (hjL : j < L)
    (z : Nat → Bool) (g : (Nat → Bool) → Int)
    (hg : ∀ w1 w2, (∀ i, j ≤ i → i < L → w1 i = w2 i) → g w1 = g w2) :
    sumCone 0 L z (fun w => markovWtFrom A G D 0 L w * g w) =
      D ^ j * sumCone j L z (fun w => markovWtFrom A G D j L w * g w) :=
  sumCone_markov_drop_from A G D 0 j L (Nat.zero_le j) hjL z g hg

private theorem sumCone_markov_affine_ge
    {A G D m : Int}
    (hA0 : 0 < A) (hAD : A < D) (hG0 : 0 < G) (hGD : G < D)
    (hm0 : 0 ≤ m) (h1 : m ≤ A) (h2 : m ≤ D - A) (h3 : m ≤ G) (h4 : m ≤ D - G)
    (j L : Nat) (hjL : j < L) (z : Nat → Bool)
    (h c r : (Nat → Bool) → Bool)
    (hh : ∀ w, h w = ((c w && w j) ^^ r w))
    (hc : ∀ w v, c (updateCoord w j v) = c w)
    (hr : ∀ w v, r (updateCoord w j v) = r w)
    (b : Bool) :
    m * sumCone j L z (fun w => if c w == true then markovWtFrom A G D j L w else 0) ≤
      D * sumCone j L z (fun w => if h w == b then markovWtFrom A G D j L w else 0) := by
  by_cases hstep : j + 1 < L
  · conv => lhs; arg 2; unfold sumCone
    conv => rhs; arg 2; unfold sumCone
    simp only [hjL, dite_true]
    rw [sumCone_updateCoord_comm (j + 1) L j (Nat.lt_succ_self j) false z,
        sumCone_updateCoord_comm (j + 1) L j (Nat.lt_succ_self j) true z,
        sumCone_updateCoord_comm (j + 1) L j (Nat.lt_succ_self j) false z,
        sumCone_updateCoord_comm (j + 1) L j (Nat.lt_succ_self j) true z,
        ← sumCone_add, ← sumCone_add, ← sumCone_mul_left, ← sumCone_mul_left]
    apply sumCone_le
    intro w
    have hunf : ∀ v : Bool,
        markovWtFrom A G D j L (updateCoord w j v) =
          markovTransWt A G D (w (j + 1)) v * markovWtFrom A G D (j + 1) L w := by
      intro v
      conv => lhs; unfold markovWtFrom
      simp only [hstep, dite_true]
      have ha : updateCoord w j v (j + 1) = w (j + 1) := by
        simp [updateCoord, beq_false_of_ne (by omega : j + 1 ≠ j)]
      have hb : updateCoord w j v j = v := by simp [updateCoord]
      have hmc : markovWtFrom A G D (j + 1) L (updateCoord w j v) = markovWtFrom A G D (j + 1) L w :=
        markovWtFrom_congr A G D (j + 1) L hstep _ _ (fun i hi _ => by
          simp [updateCoord, beq_false_of_ne (by omega : i ≠ j)])
      rw [ha, hb, hmc]
    have hMnn : 0 ≤ markovWtFrom A G D (j + 1) L w :=
      markovWtFrom_nonneg (by omega) (by omega) (by omega) (by omega) (j + 1) L w
    have ht0 : m ≤ markovTransWt A G D (w (j + 1)) false := markovTransWt_ge_m h1 h2 h3 h4 _ false
    have ht1 : m ≤ markovTransWt A G D (w (j + 1)) true := markovTransWt_ge_m h1 h2 h3 h4 _ true
    have hts : markovTransWt A G D (w (j + 1)) false + markovTransWt A G D (w (j + 1)) true = D :=
      markovTransWt_sum A G D (w (j + 1))
    rw [hc w false, hc w true, hh (updateCoord w j false), hh (updateCoord w j true),
        hc w false, hc w true, hr w false, hr w true, hunf false, hunf true]
    have hsF : updateCoord w j false j = false := by simp [updateCoord]
    have hsT : updateCoord w j true j = true := by simp [updateCoord]
    rw [hsF, hsT]
    cases hcw : c w
    · simp only [Bool.false_and, Bool.false_xor]
      have h0nn : 0 ≤ markovTransWt A G D (w (j + 1)) false * markovWtFrom A G D (j + 1) L w :=
        Int.mul_nonneg (by omega) hMnn
      have h1nn : 0 ≤ markovTransWt A G D (w (j + 1)) true * markovWtFrom A G D (j + 1) L w :=
        Int.mul_nonneg (by omega) hMnn
      cases (r w == b)
      · simp
      · simp
        exact Int.mul_nonneg (by omega) (by omega)
    · simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
      have hL : m * (markovTransWt A G D (w (j + 1)) false * markovWtFrom A G D (j + 1) L w +
          markovTransWt A G D (w (j + 1)) true * markovWtFrom A G D (j + 1) L w) =
          D * (m * markovWtFrom A G D (j + 1) L w) := by grind
      rw [hL]
      cases rwv : r w <;> cases b <;> simp
      · exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right ht0 hMnn) (by omega)
      · exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right ht1 hMnn) (by omega)
      · exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right ht1 hMnn) (by omega)
      · exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right ht0 hMnn) (by omega)
  · conv => lhs; arg 2; unfold sumCone
    conv => rhs; arg 2; unfold sumCone
    simp only [hjL, dite_true]
    have hnot : ¬ (j + 1 < L) := hstep
    have hunf_s : ∀ (g : (Nat → Bool) → Int) (v : Bool),
        sumCone (j + 1) L (updateCoord z j v) g = g (updateCoord z j v) := by
      intro g v; unfold sumCone; simp only [hnot, dite_false]
    rw [hunf_s _ false, hunf_s _ true, hunf_s _ false, hunf_s _ true]
    have hunf_m : ∀ v : Bool, markovWtFrom A G D j L (updateCoord z j v) = markovInitWt A G v := by
      intro v; unfold markovWtFrom; simp only [hnot, dite_false]; simp [updateCoord]
    rw [hunf_m false, hunf_m true, hc z false, hc z true,
        hh (updateCoord z j false), hh (updateCoord z j true),
        hc z false, hc z true, hr z false, hr z true]
    have hsF : updateCoord z j false j = false := by simp [updateCoord]
    have hsT : updateCoord z j true j = true := by simp [updateCoord]
    rw [hsF, hsT]
    have hsmF := stationary_margin_bound hA0 hAD hG0 hGD h1 h2 h3 h4 false
    have hsmT := stationary_margin_bound hA0 hAD hG0 hGD h1 h2 h3 h4 true
    cases c z
    · simp only [Bool.false_and, Bool.false_xor]
      cases (r z == b)
      · simp
      · simp [markovInitWt]
        exact Int.mul_nonneg (by omega) (by omega)
    · simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
      have hinit_sum : markovInitWt A G false + markovInitWt A G true = A + G := by
        simp [markovInitWt]; omega
      rw [hinit_sum]
      cases r z <;> cases b <;> simp <;> grind

private def markovParityWt (A G D : Int) (t : Nat) (b : Bool) : Int :=
  sumCone 0 (2 * t + 1) (fun _ => false)
    (fun w => if col2ZeroParity w t == b then markovWtFrom A G D 0 (2 * t + 1) w else 0)

private def markovKdWt (A G D : Int) (t d : Nat) (b : Bool) : Int :=
  sumCone 0 (2 * t + 1) (fun _ => false)
    (fun w => if colParityKd w t d == b then markovWtFrom A G D 0 (2 * t + 1) w else 0)

private theorem markov_col2_parity_lower_bound
    {A G D m : Int}
    (hA0 : 0 < A) (hAD : A < D) (hG0 : 0 < G) (hGD : G < D)
    (hm0 : 0 ≤ m) (h1 : m ≤ A) (h2 : m ≤ D - A) (h3 : m ≤ G) (h4 : m ≤ D - G)
    (t : Nat) (ht : t > 0) (b : Bool) :
    m ^ (2 ^ val2 t) * (A + G) * D ^ (2 * t) ≤
      D ^ (2 ^ val2 t) * markovParityWt A G D t b := by
  have hp2_pos : 2 ^ val2 t ≥ 1 := Nat.one_le_pow _ _ (by omega)
  have hp2_le : 2 ^ val2 t ≤ t := pow2_val2_le ht
  have ⟨hluc_lt, hluc_eq⟩ := binom2_lucas_val2 t ht
  suffices hchain : ∀ k, k < 2 ^ val2 t → ∀ b' : Bool,
      m ^ (k + 1) * (A + G) * D ^ (2 * t) ≤
        D ^ (k + 1) * markovKdWt A G D t (2 ^ val2 t - 1 - k) b' by
    have h0 := hchain (2 ^ val2 t - 1) (by omega) b
    have hsub : 2 ^ val2 t - 1 - (2 ^ val2 t - 1) = 0 := by omega
    have hadd : 2 ^ val2 t - 1 + 1 = 2 ^ val2 t := by omega
    rw [hsub, hadd] at h0
    have heq : markovKdWt A G D t 0 b = markovParityWt A G D t b := by
      simp only [markovKdWt, markovParityWt]
      apply sumCone_congr
      intro w _; rw [colParityKd_zero]
    rw [heq] at h0
    exact h0
  intro k
  induction k with
  | zero =>
    intro _ b'
    let d := 2 ^ val2 t - 1
    have hd_lt : d < t := by omega
    have hd1 : d + 1 = 2 ^ val2 t := by omega
    have hodd : binom2 t (d + 1) = true := by rw [hd1]; exact hluc_eq
    have hjL : 2 * d + 2 < 2 * t + 1 := by omega
    have hdrop := sumCone_markov_drop A G D (2 * d + 2) (2 * t + 1) hjL (fun _ => false)
      (fun w => if colParityKd w t d == b' then 1 else 0)
      (fun w1 w2 hag => by
        have hK := colParityKd_congr w1 w2 t d (fun i hi1 hi2 => hag i hi1 (by omega))
        rw [hK])
    have haff := sumCone_markov_affine_ge hA0 hAD hG0 hGD hm0 h1 h2 h3 h4
      (2 * d + 2) (2 * t + 1) hjL (fun _ => false)
      (fun w => colParityKd w t d) (fun _ => true) (fun w => colParityKd (zeroBelow (2 * d + 3) w) t d)
      (fun w => by
        have hrec := (hockey_stick_parity_recursion w t d hd_lt).1 hodd
        simp only [Bool.true_and]; exact hrec)
      (fun _ _ => rfl)
      (fun w v => colParityKd_congr _ _ t d (fun i hi1 _ => by
        simp only [zeroBelow, updateCoord]
        by_cases hi : i < 2 * d + 3
        · simp [hi]
        · simp [hi, beq_false_of_ne (by omega : i ≠ 2 * d + 2)]))
      b'
    have htot := sumCone_markov_total A G D (2 * d + 2) (2 * t + 1) hjL (fun _ => false)
    have htot_eq : sumCone (2 * d + 2) (2 * t + 1) (fun _ => false)
        (fun w => if true == true then markovWtFrom A G D (2 * d + 2) (2 * t + 1) w else 0) =
        (A + G) * D ^ (2 * t - (2 * d + 2)) := by
      have h1' : sumCone (2 * d + 2) (2 * t + 1) (fun _ => false)
          (fun w => if true == true then markovWtFrom A G D (2 * d + 2) (2 * t + 1) w else 0) =
          sumCone (2 * d + 2) (2 * t + 1) (fun _ => false) (fun w => markovWtFrom A G D (2 * d + 2) (2 * t + 1) w) := by
        apply sumCone_congr; intro w _; simp
      rw [h1', htot]
      have hexp : 2 * t + 1 - 1 - (2 * d + 2) = 2 * t - (2 * d + 2) := by omega
      rw [hexp]
    rw [htot_eq] at haff
    have hkd_eq : markovKdWt A G D t d b' =
        D ^ (2 * d + 2) * sumCone (2 * d + 2) (2 * t + 1) (fun _ => false)
          (fun w => if colParityKd w t d == b' then markovWtFrom A G D (2 * d + 2) (2 * t + 1) w else 0) := by
      have hL : markovKdWt A G D t d b' =
          sumCone 0 (2 * t + 1) (fun _ => false)
            (fun w => markovWtFrom A G D 0 (2 * t + 1) w * (if colParityKd w t d == b' then 1 else 0)) := by
        simp only [markovKdWt]
        apply sumCone_congr; intro w _; cases (colParityKd w t d == b') <;> simp
      have hR : sumCone (2 * d + 2) (2 * t + 1) (fun _ => false)
            (fun w => markovWtFrom A G D (2 * d + 2) (2 * t + 1) w * (if colParityKd w t d == b' then 1 else 0)) =
          sumCone (2 * d + 2) (2 * t + 1) (fun _ => false)
            (fun w => if colParityKd w t d == b' then markovWtFrom A G D (2 * d + 2) (2 * t + 1) w else 0) := by
        apply sumCone_congr; intro w _; cases (colParityKd w t d == b') <;> simp
      rw [hL, hdrop, hR]
    have hDpow_nn : 0 ≤ D ^ (2 * d + 2) := Int.pow_nonneg (by omega)
    have hmul := Int.mul_le_mul_of_nonneg_left haff hDpow_nn
    have hpow_comb : D ^ (2 * d + 2) * D ^ (2 * t - (2 * d + 2)) = D ^ (2 * t) := by
      rw [← Int.pow_add]
      have hexp : 2 * d + 2 + (2 * t - (2 * d + 2)) = 2 * t := by omega
      rw [hexp]
    have hsub0 : 2 ^ val2 t - 1 - 0 = d := by omega
    rw [hsub0, hkd_eq]
    simp only [Nat.zero_add, Int.pow_one]
    calc m * (A + G) * D ^ (2 * t)
        = m * (A + G) * (D ^ (2 * d + 2) * D ^ (2 * t - (2 * d + 2))) := by rw [hpow_comb]
      _ = D ^ (2 * d + 2) * (m * ((A + G) * D ^ (2 * t - (2 * d + 2)))) := by grind
      _ ≤ D ^ (2 * d + 2) * (D * sumCone (2 * d + 2) (2 * t + 1) (fun _ => false)
            (fun w => if colParityKd w t d == b' then markovWtFrom A G D (2 * d + 2) (2 * t + 1) w else 0)) := hmul
      _ = D * (D ^ (2 * d + 2) * sumCone (2 * d + 2) (2 * t + 1) (fun _ => false)
            (fun w => if colParityKd w t d == b' then markovWtFrom A G D (2 * d + 2) (2 * t + 1) w else 0)) := by grind
  | succ k ih =>
    intro hlt b'
    let d := 2 ^ val2 t - 1 - (k + 1)
    have hd_lt : d < t := by omega
    have hd_succ : d + 1 = 2 ^ val2 t - 1 - k := by omega
    have heven : binom2 t (d + 1) = false := hluc_lt (d + 1) (by omega) (by omega)
    have hjL : 2 * d + 3 < 2 * t + 1 := by omega
    have hdrop_d := sumCone_markov_drop A G D (2 * d + 3) (2 * t + 1) hjL (fun _ => false)
      (fun w => if colParityKd w t d == b' then 1 else 0)
      (fun w1 w2 hag => by
        have hrec1 := (hockey_stick_parity_recursion w1 t d hd_lt).2 heven
        have hrec2 := (hockey_stick_parity_recursion w2 t d hd_lt).2 heven
        have h1' : colParityKd w1 t (d + 1) = colParityKd w2 t (d + 1) :=
          colParityKd_congr w1 w2 t (d + 1) (fun i hi1 hi2 => hag i (by omega) (by omega))
        have h2' : w1 (2 * d + 3) = w2 (2 * d + 3) := hag (2 * d + 3) (Nat.le_refl _) hjL
        have h3' : colParityKd (zeroBelow (2 * d + 4) w1) t d = colParityKd (zeroBelow (2 * d + 4) w2) t d :=
          colParityKd_congr _ _ t d (fun i _ hi2 => by
            simp only [zeroBelow]
            by_cases hi : i < 2 * d + 4
            · simp [hi]
            · simp [hi, hag i (by omega) (by omega)])
        rw [hrec1, hrec2, h1', h2', h3'])
    have hdrop_d1 := sumCone_markov_drop A G D (2 * d + 3) (2 * t + 1) hjL (fun _ => false)
      (fun w => if colParityKd w t (d + 1) == true then 1 else 0)
      (fun w1 w2 hag => by
        have h1' : colParityKd w1 t (d + 1) = colParityKd w2 t (d + 1) :=
          colParityKd_congr w1 w2 t (d + 1) (fun i hi1 hi2 => hag i (by omega) (by omega))
        rw [h1'])
    have haff := sumCone_markov_affine_ge hA0 hAD hG0 hGD hm0 h1 h2 h3 h4
      (2 * d + 3) (2 * t + 1) hjL (fun _ => false)
      (fun w => colParityKd w t d) (fun w => colParityKd w t (d + 1))
      (fun w => colParityKd (zeroBelow (2 * d + 4) w) t d)
      (fun w => (hockey_stick_parity_recursion w t d hd_lt).2 heven)
      (fun w v => colParityKd_congr _ _ t (d + 1) (fun i hi1 _ => by
        simp [updateCoord, beq_false_of_ne (by omega : i ≠ 2 * d + 3)]))
      (fun w v => colParityKd_congr _ _ t d (fun i _ _ => by
        simp only [zeroBelow, updateCoord]
        by_cases hi : i < 2 * d + 4
        · simp [hi]
        · simp [hi, beq_false_of_ne (by omega : i ≠ 2 * d + 3)]))
      b'
    have hkd_d : markovKdWt A G D t d b' =
        D ^ (2 * d + 3) * sumCone (2 * d + 3) (2 * t + 1) (fun _ => false)
          (fun w => if colParityKd w t d == b' then markovWtFrom A G D (2 * d + 3) (2 * t + 1) w else 0) := by
      have hL : markovKdWt A G D t d b' =
          sumCone 0 (2 * t + 1) (fun _ => false)
            (fun w => markovWtFrom A G D 0 (2 * t + 1) w * (if colParityKd w t d == b' then 1 else 0)) := by
        simp only [markovKdWt]; apply sumCone_congr; intro w _; cases (colParityKd w t d == b') <;> simp
      have hR : sumCone (2 * d + 3) (2 * t + 1) (fun _ => false)
            (fun w => markovWtFrom A G D (2 * d + 3) (2 * t + 1) w * (if colParityKd w t d == b' then 1 else 0)) =
          sumCone (2 * d + 3) (2 * t + 1) (fun _ => false)
            (fun w => if colParityKd w t d == b' then markovWtFrom A G D (2 * d + 3) (2 * t + 1) w else 0) := by
        apply sumCone_congr; intro w _; cases (colParityKd w t d == b') <;> simp
      rw [hL, hdrop_d, hR]
    have hkd_d1 : markovKdWt A G D t (d + 1) true =
        D ^ (2 * d + 3) * sumCone (2 * d + 3) (2 * t + 1) (fun _ => false)
          (fun w => if colParityKd w t (d + 1) == true then markovWtFrom A G D (2 * d + 3) (2 * t + 1) w else 0) := by
      have hL : markovKdWt A G D t (d + 1) true =
          sumCone 0 (2 * t + 1) (fun _ => false)
            (fun w => markovWtFrom A G D 0 (2 * t + 1) w * (if colParityKd w t (d + 1) == true then 1 else 0)) := by
        simp only [markovKdWt]; apply sumCone_congr; intro w _; cases (colParityKd w t (d + 1) == true) <;> simp
      have hR : sumCone (2 * d + 3) (2 * t + 1) (fun _ => false)
            (fun w => markovWtFrom A G D (2 * d + 3) (2 * t + 1) w * (if colParityKd w t (d + 1) == true then 1 else 0)) =
          sumCone (2 * d + 3) (2 * t + 1) (fun _ => false)
            (fun w => if colParityKd w t (d + 1) == true then markovWtFrom A G D (2 * d + 3) (2 * t + 1) w else 0) := by
        apply sumCone_congr; intro w _; cases (colParityKd w t (d + 1) == true) <;> simp
      rw [hL, hdrop_d1, hR]
    have hstep_full : m * markovKdWt A G D t (d + 1) true ≤ D * markovKdWt A G D t d b' := by
      rw [hkd_d, hkd_d1]
      have hDpow_nn : 0 ≤ D ^ (2 * d + 3) := Int.pow_nonneg (by omega)
      have hmul := Int.mul_le_mul_of_nonneg_left haff hDpow_nn
      grind
    have hih := ih (by omega) true
    rw [← hd_succ] at hih
    have hmul_ih := Int.mul_le_mul_of_nonneg_left hih hm0
    have hDpow_k_nn : 0 ≤ D ^ (k + 1) := Int.pow_nonneg (by omega)
    have hmul_step := Int.mul_le_mul_of_nonneg_left hstep_full hDpow_k_nn
    have hgoal_d : 2 ^ val2 t - 1 - (k + 1) = d := rfl
    rw [hgoal_d]
    calc m ^ (k + 1 + 1) * (A + G) * D ^ (2 * t)
        = m * (m ^ (k + 1) * (A + G) * D ^ (2 * t)) := by rw [Int.pow_succ]; grind
      _ ≤ m * (D ^ (k + 1) * markovKdWt A G D t (d + 1) true) := hmul_ih
      _ = D ^ (k + 1) * (m * markovKdWt A G D t (d + 1) true) := by grind
      _ ≤ D ^ (k + 1) * (D * markovKdWt A G D t d b') := hmul_step
      _ = D ^ (k + 1 + 1) * markovKdWt A G D t d b' := by rw [Int.pow_succ]; grind

/-- Exact Bernoulli(`p = P / D`) cone-last-bit factorization. -/

private theorem bern_prod_last (P D : Int) (k M : Nat) (w : Nat → Bool) (hkM : k < M) :
    markovWtFrom P (D - P) D k (M + 1) w =
      markovWtFrom P (D - P) D k M w * markovInitWt P (D - P) (w M) := by
  unfold markovWtFrom
  by_cases h1' : k + 1 < M
  · have h2' : k + 1 < M + 1 := by omega
    simp only [h1', h2', dite_true]
    rw [bern_prod_last P D (k + 1) M w h1']
    grind
  · have hkeq : k + 1 = M := by omega
    have h2' : k + 1 < M + 1 := by omega
    simp only [h1', h2', dite_true, dite_false]
    unfold markovWtFrom
    have h3' : ¬ (k + 1 + 1 < M + 1) := by omega
    simp only [h3', dite_false]
    rw [hkeq]
    cases w k <;> cases w M <;> simp [markovTransWt, markovInitWt] <;> grind
termination_by M - k

private theorem sumCone_bern_last (P D : Int) (k M : Nat) (z : Nat → Bool)
    (f : (Nat → Bool) → Int) (hkM : k ≤ M)
    (hf : ∀ w v, f (updateCoord w M v) = f w) :
    sumCone k (M + 1) z (fun w => f w * markovInitWt P (D - P) (w M)) =
      D * sumCone k M z f := by
  by_cases hlt : k < M
  · conv => lhs; unfold sumCone; simp only [show k < M + 1 by omega, dite_true]
    conv => rhs; arg 2; unfold sumCone; simp only [hlt, dite_true]
    rw [sumCone_bern_last P D (k + 1) M (updateCoord z k false) f (by omega) hf,
        sumCone_bern_last P D (k + 1) M (updateCoord z k true) f (by omega) hf]
    grind
  · have hkeq : k = M := by omega
    subst hkeq
    conv => lhs; unfold sumCone; simp only [Nat.lt_succ_self, dite_true]
    have hnot1 : ¬ (k + 1 < k + 1) := by omega
    have hnot2 : ¬ (k < k) := by omega
    have hs_eval : ∀ v : Bool,
        sumCone (k + 1) (k + 1) (updateCoord z k v) (fun w => f w * markovInitWt P (D - P) (w k)) =
        f z * markovInitWt P (D - P) v := by
      intro v; unfold sumCone; simp only [hnot1, dite_false]
      rw [hf z v]; simp [updateCoord]
    rw [hs_eval false, hs_eval true]
    conv => rhs; arg 2; unfold sumCone; simp only [hnot2, dite_false]
    simp [markovInitWt]; grind
termination_by M - k

private theorem bern_peeled_contraction
    {P D q : Int} (hP0 : 0 < P) (hPD : P < D)
    (hq0 : 0 ≤ q) (hq1 : q ≤ P) (hq2 : q ≤ D - P)
    (hq_eq : (D - 2 * P).natAbs = D - 2 * q)
    (t : Nat) (ht : t > 0) (L : Nat) (hL : 2 * t + 1 ≤ L)
    (flip1 : Bool) (H : (Nat → Bool) → Bool)
    (hH : ∀ w1 w2, (∀ i, 2 ≤ i → i < L → w1 i = w2 i) → H w1 = H w2) :
    let val := sumCone 0 L (fun _ => false) (fun w =>
      markovWtFrom P (D - P) D 0 L w *
        (if w 0 ^^ ((col2ZeroParity w t ^^ flip1) && w 1) ^^ H w then -1 else 1))
    D ^ (2 ^ val2 t + 1) * (val.natAbs : Int) ≤
      ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 t + 1) - 2 * q ^ (2 ^ val2 t + 1)) * D ^ (L - 1) := by
  intro val
  let beta : Int := D - 2 * P
  have h01 : val =
      sumCone 2 L (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 2 L w *
          ((if col2ZeroParity w t ^^ flip1 then beta * beta else beta * D) *
           (if H w then -1 else 1))) := by
    have hL2 : 0 < L := by omega
    have hL2' : 1 < L := by omega
    have hL2'' : 2 < L := by omega
    dsimp only [val]
    conv => lhs; unfold sumCone; simp only [hL2, dite_true]
    conv => lhs; arg 1; unfold sumCone; simp only [hL2', dite_true]
    conv => lhs; arg 2; unfold sumCone; simp only [hL2', dite_true]
    rw [sumCone_updateCoord_comm 2 L 1 (by omega) false,
        sumCone_updateCoord_comm 2 L 1 (by omega) true,
        sumCone_updateCoord_comm 2 L 1 (by omega) false,
        sumCone_updateCoord_comm 2 L 1 (by omega) true,
        sumCone_updateCoord_comm 2 L 0 (by omega) false,
        sumCone_updateCoord_comm 2 L 0 (by omega) false,
        sumCone_updateCoord_comm 2 L 0 (by omega) true,
        sumCone_updateCoord_comm 2 L 0 (by omega) true,
        ← sumCone_add, ← sumCone_add, ← sumCone_add]
    apply sumCone_congr
    intro w _
    have hm_unf : ∀ b0 b1 : Bool,
        markovWtFrom P (D - P) D 0 L (updateCoord (updateCoord w 0 b0) 1 b1) =
          (if b0 then P else D - P) * (if b1 then P else D - P) * markovWtFrom P (D - P) D 2 L w := by
      intro b0 b1
      conv => lhs; unfold markovWtFrom; simp only [hL2', dite_true]
      conv => lhs; arg 2; unfold markovWtFrom; simp only [hL2'', dite_true]
      have h0 : updateCoord (updateCoord w 0 b0) 1 b1 0 = b0 := by simp [updateCoord]
      have h1 : updateCoord (updateCoord w 0 b0) 1 b1 1 = b1 := by simp [updateCoord]
      have h2 : markovWtFrom P (D - P) D 2 L (updateCoord (updateCoord w 0 b0) 1 b1) =
          markovWtFrom P (D - P) D 2 L w :=
        markovWtFrom_congr P (D - P) D 2 L hL2'' _ _ (fun i hi _ => by
          simp [updateCoord, beq_false_of_ne (by omega : i ≠ 1), beq_false_of_ne (by omega : i ≠ 0)])
      rw [h0, h1, h2]
      cases b0 <;> cases b1 <;> cases (updateCoord (updateCoord w 0 _) 1 _ 2) <;>
        simp [markovTransWt] <;> grind
    have hN0_eq : ∀ b0 b1 : Bool,
        col2ZeroParity (updateCoord (updateCoord w 0 b0) 1 b1) t = col2ZeroParity w t := by
      intro b0 b1
      exact col2ZeroParity_congr _ _ t (fun k hk _ => by
        simp [updateCoord, beq_false_of_ne (by omega : k ≠ 1), beq_false_of_ne (by omega : k ≠ 0)])
    have hH_eq : ∀ b0 b1 : Bool,
        H (updateCoord (updateCoord w 0 b0) 1 b1) = H w := by
      intro b0 b1
      exact hH _ _ (fun i hi _ => by
        simp [updateCoord, beq_false_of_ne (by omega : i ≠ 1), beq_false_of_ne (by omega : i ≠ 0)])
    have hcoord0 : ∀ b0 b1 : Bool, updateCoord (updateCoord w 0 b0) 1 b1 0 = b0 := by
      intro b0 b1; simp [updateCoord]
    have hcoord1 : ∀ b0 b1 : Bool, updateCoord (updateCoord w 0 b0) 1 b1 1 = b1 := by
      intro b0 b1; simp [updateCoord]
    rw [hm_unf false false, hm_unf false true, hm_unf true false, hm_unf true true,
        hN0_eq false false, hN0_eq false true, hN0_eq true false, hN0_eq true true,
        hH_eq false false, hH_eq false true, hH_eq true false, hH_eq true true,
        hcoord0 false false, hcoord0 false true, hcoord0 true false, hcoord0 true true,
        hcoord1 false false, hcoord1 false true, hcoord1 true false, hcoord1 true true]
    cases (col2ZeroParity w t ^^ flip1) <;> cases H w <;>
      simp only [Bool.false_and, Bool.true_and, Bool.xor_false,
        Bool.xor_true, Bool.false_eq_true, ↓reduceIte] <;> grind
  have habs : (val.natAbs : Int) ≤
      sumCone 2 L (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 2 L w *
          (if col2ZeroParity w t ^^ flip1 then (beta.natAbs : Int) * (beta.natAbs : Int)
           else (beta.natAbs : Int) * D)) := by
    rw [h01]
    have hle1 := sumCone_abs_le 2 L (fun _ => false) (fun w =>
      markovWtFrom P (D - P) D 2 L w *
        ((if col2ZeroParity w t ^^ flip1 then beta * beta else beta * D) *
         (if H w then -1 else 1)))
    refine Int.le_trans hle1 (sumCone_le 2 L (fun _ => false) _ _ (fun w => ?_))
    have hMnn : 0 ≤ markovWtFrom P (D - P) D 2 L w :=
      markovWtFrom_nonneg (by omega) (by omega) (by omega) (by omega) 2 L w
    have hMabs : (markovWtFrom P (D - P) D 2 L w).natAbs = markovWtFrom P (D - P) D 2 L w := by omega
    have hDabs : (D.natAbs : Int) = D := by omega
    cases (col2ZeroParity w t ^^ flip1) <;> cases H w <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one, Int.mul_neg, Int.natAbs_neg,
        Int.natAbs_mul, Int.natCast_mul]
    all_goals rw [hMabs]
    all_goals try rw [hDabs]
    all_goals exact Int.le_refl _
  have hlift :
      D ^ 2 * sumCone 2 L (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 2 L w *
          (if col2ZeroParity w t ^^ flip1 then (beta.natAbs : Int) * (beta.natAbs : Int)
           else (beta.natAbs : Int) * D)) =
      (beta.natAbs : Int) * (D * D ^ L - 2 * q * sumCone 0 L (fun _ => false)
        (fun w => if col2ZeroParity w t == !flip1 then markovWtFrom P (D - P) D 0 L w else 0)) := by
    have hdrop := sumCone_markov_drop P (D - P) D 2 L (by omega) (fun _ => false)
      (fun w => if col2ZeroParity w t ^^ flip1 then (beta.natAbs : Int) * (beta.natAbs : Int)
                else (beta.natAbs : Int) * D)
      (fun w1 w2 hag => by
        have hN := col2ZeroParity_congr w1 w2 t (fun k hk1 hk2 => hag k hk1 (by omega))
        rw [hN])
    rw [← hdrop]
    have htot := sumCone_markov_total P (D - P) D 0 L (by omega) (fun _ => false)
    have htot' : sumCone 0 L (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 L w) = D ^ L := by
      rw [htot]
      have hPD_add : P + (D - P) = D := by omega
      have hexp : L = (L - 1 - 0) + 1 := by omega
      rw [hPD_add]
      conv => rhs; rw [hexp, Int.pow_succ]
      grind
    have hsplit :
        sumCone 0 L (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 L w *
            (if col2ZeroParity w t ^^ flip1 then (beta.natAbs : Int) * (beta.natAbs : Int)
             else (beta.natAbs : Int) * D)) =
        sumCone 0 L (fun _ => false) (fun w =>
          (beta.natAbs : Int) * D * markovWtFrom P (D - P) D 0 L w +
          (-(beta.natAbs : Int) * (2 * q)) *
            (if col2ZeroParity w t == !flip1 then markovWtFrom P (D - P) D 0 L w else 0)) := by
      apply sumCone_congr
      intro w _
      cases col2ZeroParity w t <;> cases flip1 <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] <;> grind
    rw [hsplit, sumCone_add, sumCone_mul_left, sumCone_mul_left, htot']
    grind
  have hpar_L :
      sumCone 0 L (fun _ => false)
        (fun w => if col2ZeroParity w t == !flip1 then markovWtFrom P (D - P) D 0 L w else 0) =
      D ^ (L - (2 * t + 1)) * markovParityWt P (D - P) D t (!flip1) := by
    suffices hgen : ∀ n,
        sumCone 0 (2 * t + 1 + n) (fun _ => false)
          (fun w => if col2ZeroParity w t == !flip1 then markovWtFrom P (D - P) D 0 (2 * t + 1 + n) w else 0) =
        D ^ n * markovParityWt P (D - P) D t (!flip1) by
      have hLeq : L = 2 * t + 1 + (L - (2 * t + 1)) := by omega
      conv => lhs; rw [hLeq]
      exact hgen (L - (2 * t + 1))
    intro n
    induction n with
    | zero => simp [markovParityWt]
    | succ n ih =>
      have hstep_n :
          sumCone 0 (2 * t + 1 + (n + 1)) (fun _ => false)
            (fun w => if col2ZeroParity w t == !flip1 then markovWtFrom P (D - P) D 0 (2 * t + 1 + (n + 1)) w else 0) =
          sumCone 0 ((2 * t + 1 + n) + 1) (fun _ => false)
            (fun w => (if col2ZeroParity w t == !flip1 then markovWtFrom P (D - P) D 0 (2 * t + 1 + n) w else 0) *
                      markovInitWt P (D - P) (w (2 * t + 1 + n))) := by
        have hlen : 2 * t + 1 + (n + 1) = (2 * t + 1 + n) + 1 := by omega
        rw [hlen]
        apply sumCone_congr
        intro w _
        have hp := bern_prod_last P D 0 (2 * t + 1 + n) w (by omega)
        cases (col2ZeroParity w t == !flip1)
        · simp
        · simp [hp]
      rw [hstep_n, sumCone_bern_last P D 0 (2 * t + 1 + n) (fun _ => false) _ (by omega) (fun w v => by
        have hN := col2ZeroParity_congr (updateCoord w (2 * t + 1 + n) v) w t (fun k _ hk2 => by
          simp [updateCoord, beq_false_of_ne (by omega : k ≠ 2 * t + 1 + n)])
        have hM := markovWtFrom_congr P (D - P) D 0 (2 * t + 1 + n) (by omega)
          (updateCoord w (2 * t + 1 + n) v) w (fun i _ hi2 => by
          simp [updateCoord, beq_false_of_ne (by omega : i ≠ 2 * t + 1 + n)])
        rw [hN, hM]), ih, Int.pow_succ]
      grind
  have hluc := markov_col2_parity_lower_bound hP0 hPD (by omega : 0 < D - P) (by omega : D - P < D)
    hq0 hq1 hq2 (by omega) (by omega) t ht (!flip1)
  have hAG_D : P + (D - P) = D := by omega
  rw [hAG_D] at hluc
  have hD2 : D ^ 2 * (val.natAbs : Int) ≤
      (beta.natAbs : Int) * (D * D ^ L - 2 * q * (D ^ (L - (2 * t + 1)) * markovParityWt P (D - P) D t (!flip1))) := by
    have hmul := Int.mul_le_mul_of_nonneg_left habs (Int.pow_nonneg (by omega : 0 ≤ D) : 0 ≤ D ^ 2)
    rw [hlift, hpar_L] at hmul
    exact hmul
  have hDpow_nn : 0 ≤ D ^ (2 ^ val2 t) := Int.pow_nonneg (by omega)
  have hmul2 := Int.mul_le_mul_of_nonneg_left hD2 hDpow_nn
  have hpow_L : D ^ (L - (2 * t + 1)) * (D * D ^ (2 * t)) = D ^ L := by
    have h1 : D * D ^ (2 * t) = D ^ (2 * t + 1) := by rw [Int.pow_succ]; grind
    rw [h1, ← Int.pow_add]
    have hexp : L - (2 * t + 1) + (2 * t + 1) = L := by omega
    rw [hexp]
  have hq_mul :
      q ^ (2 ^ val2 t) * D ^ L ≤
      D ^ (2 ^ val2 t) * (D ^ (L - (2 * t + 1)) * markovParityWt P (D - P) D t (!flip1)) := by
    have hnn : 0 ≤ D ^ (L - (2 * t + 1)) := Int.pow_nonneg (by omega)
    have h := Int.mul_le_mul_of_nonneg_left hluc hnn
    calc q ^ (2 ^ val2 t) * D ^ L
        = q ^ (2 ^ val2 t) * (D ^ (L - (2 * t + 1)) * (D * D ^ (2 * t))) := by rw [hpow_L]
      _ = D ^ (L - (2 * t + 1)) * (q ^ (2 ^ val2 t) * D * D ^ (2 * t)) := by grind
      _ ≤ D ^ (L - (2 * t + 1)) * (D ^ (2 ^ val2 t) * markovParityWt P (D - P) D t (!flip1)) := h
      _ = D ^ (2 ^ val2 t) * (D ^ (L - (2 * t + 1)) * markovParityWt P (D - P) D t (!flip1)) := by grind
  have hfinal_mulD :
      D * (D ^ (2 ^ val2 t + 1) * (val.natAbs : Int)) ≤
      D * (((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 t + 1) - 2 * q ^ (2 ^ val2 t + 1)) * D ^ (L - 1)) := by
    have hL_split : D * D ^ (L - 1) = D ^ L := by
      have hexp : L = (L - 1) + 1 := by omega
      conv => rhs; rw [hexp, Int.pow_succ]
      grind
    have h2q_nn : 0 ≤ (beta.natAbs : Int) * (2 * q) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    have hsub_le := Int.mul_le_mul_of_nonneg_left hq_mul h2q_nn
    have hLHS_eq : D * (D ^ (2 ^ val2 t + 1) * (val.natAbs : Int)) = D ^ (2 ^ val2 t) * (D ^ 2 * (val.natAbs : Int)) := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; grind
    have hRHS_eq : D * (((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 t + 1) - 2 * q ^ (2 ^ val2 t + 1)) * D ^ (L - 1)) =
        D ^ (2 ^ val2 t) * ((beta.natAbs : Int) * (D * D ^ L)) -
        (beta.natAbs : Int) * (2 * q) * (q ^ (2 ^ val2 t) * D ^ L) := by
      rw [Int.pow_succ, Int.pow_succ]
      have : D * D ^ (L - 1) = D ^ L := hL_split
      grind
    rw [hLHS_eq, hRHS_eq]
    have hmul2' : D ^ (2 ^ val2 t) * (D ^ 2 * (val.natAbs : Int)) ≤
        D ^ (2 ^ val2 t) * ((beta.natAbs : Int) * (D * D ^ L)) -
        (beta.natAbs : Int) * (2 * q) * (D ^ (2 ^ val2 t) * (D ^ (L - (2 * t + 1)) * markovParityWt P (D - P) D t (!flip1))) := by
      grind
    omega
  exact Int.le_of_mul_le_mul_left hfinal_mulD (by omega)

/-- For every `t >= 1` and every `0 < P < D`, setting `q := min P (D - P)`:
      `D^(2^(val2 t) + 1) * |E_t_bern_num| <= |D - 2*P| * (D^(2^(val2 t) + 1) - 2 * q^(2^(val2 t) + 1)) * D^(2*t)`. -/
theorem bernoulli_all_t_strict_contraction
    {P D : Int} (hP0 : 0 < P) (hPD : P < D)
    (t : Nat) (ht : t > 0) :
    let q := min P (D - P)
    let biasNum := sumCone 0 (2 * t + 1) (fun _ => false)
      (fun w => markovWtFrom P (D - P) D 0 (2 * t + 1) w * (if shiftedCone w t 0 then -1 else 1))
    D ^ (2 ^ val2 t + 1) * (biasNum.natAbs : Int) ≤
      ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 t + 1) - 2 * q ^ (2 ^ val2 t + 1)) * D ^ (2 * t) := by
  intro q biasNum
  have hq0 : 0 ≤ q := by dsimp only [q]; omega
  have hq1 : q ≤ P := Int.min_le_left P (D - P)
  have hq2 : q ≤ D - P := Int.min_le_right P (D - P)
  have hq_eq : ((D - 2 * P).natAbs : Int) = D - 2 * q := by dsimp only [q]; omega
  have h := bern_peeled_contraction hP0 hPD hq0 hq1 hq2 hq_eq t ht (2 * t + 1) (Nat.le_refl _)
    false (fun w => shiftedCone (zeroBelow 2 w) t 0)
    (fun w1 w2 hag => shiftedCone_congr _ _ t 0 (fun k _ hk2 => by
      simp only [zeroBelow]
      by_cases hk : k < 2
      · simp [hk]
      · simp [hk, hag k (by omega) (by omega)]))
  have heq : biasNum =
      sumCone 0 (2 * t + 1) (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 0 (2 * t + 1) w *
          (if w 0 ^^ ((col2ZeroParity w t ^^ false) && w 1) ^^ shiftedCone (zeroBelow 2 w) t 0 then -1 else 1)) := by
    dsimp only [biasNum]
    apply sumCone_congr
    intro w _
    have hp := (layer1_peeling_identity w t).1
    simp only [Bool.xor_false]
    rw [hp]
  rw [heq]
  have hsub : 2 * t + 1 - 1 = 2 * t := by omega
  rw [← hsub]
  exact h

/-- Layer-1 conditional expectation factor `D * Phi_{odd}(z2)` on Markov chain `M`. -/
def markovCondPhi (A G D : Int) (odd : Bool) (z2 : Bool) : Int :=
  let u := D - 2 * A
  let v := D - 2 * G
  match odd, z2 with
  | false, false => (D - A) * u - A * v
  | false, true  => G * u - (D - G) * v
  | true,  false => (D - A) * u + A * v
  | true,  true  => G * u + (D - G) * v

/-- 1. Exact pointwise `L^2` variance-drop identity for every `odd, z2 : Bool`:
       `D * ((if z2 then G else D - A)*u^2 + (if z2 then D - G else A)*v^2) - markovCondPhi^2
        = W(z2) * (if odd then (u - v)^2 else (u + v)^2)` where `W(false) = A*(D - A)`, `W(true) = G*(D - G)`.
    2. Global all-`t` (`t >= 1`) lower bound on the cone-summed variance drop for every
       `(A, G) in (0, D)^2`, strictly positive whenever `2*A != D \/ 2*G != D`. -/
theorem markov_layer1_l2_variance_drop
    {A G D m Wmin : Int}
    (hA0 : 0 < A) (hAD : A < D) (hG0 : 0 < G) (hGD : G < D)
    (hm0 : 0 ≤ m) (h1 : m ≤ A) (h2 : m ≤ D - A) (h3 : m ≤ G) (h4 : m ≤ D - G)
    (hW1 : Wmin ≤ A * (D - A)) (hW2 : Wmin ≤ G * (D - G)) (hW0 : 0 ≤ Wmin)
    (t : Nat) (ht : t > 0) :
    let u := D - 2 * A
    let v := D - 2 * G
    let W (z2 : Bool) : Int := if z2 then G * (D - G) else A * (D - A)
    (∀ odd z2 : Bool,
      D * ((if z2 then G else D - A) * (u * u) + (if z2 then D - G else A) * (v * v)) -
        markovCondPhi A G D odd z2 * markovCondPhi A G D odd z2 =
      W z2 * (if odd then (u - v) * (u - v) else (u + v) * (u + v))) ∧
    (D ^ (2 ^ val2 t) *
      sumCone 0 (2 * t + 1) (fun _ => false) (fun w =>
        markovWtFrom A G D 0 (2 * t + 1) w *
          (W (w 2) * (if col2ZeroParity w t then (u - v) * (u - v) else (u + v) * (u + v)))) ≥
      Wmin * ((u.natAbs : Int) + (v.natAbs : Int)) * ((u.natAbs : Int) + (v.natAbs : Int)) *
        m ^ (2 ^ val2 t) * (A + G) * D ^ (2 * t)) := by
  intro u v W
  constructor
  · intro odd z2
    cases odd <;> cases z2 <;> simp only [markovCondPhi, W, Bool.false_eq_true, ↓reduceIte] <;> grind
  · let bstar : Bool := decide ((u < 0) != (v < 0))
    have hsq_eq :
        (if bstar then (u - v) * (u - v) else (u + v) * (u + v)) =
        ((u.natAbs : Int) + (v.natAbs : Int)) * ((u.natAbs : Int) + (v.natAbs : Int)) := by
      dsimp only [bstar]
      by_cases hu : u < 0 <;> by_cases hv : v < 0
      · simp only [hu, hv, decide_true, bne_self_eq_false, Bool.false_eq_true]
        have hau : (u.natAbs : Int) = -u := by omega
        have hav : (v.natAbs : Int) = -v := by omega
        rw [hau, hav]; grind
      · simp only [hu, hv, decide_true, decide_false, Bool.bne_false, ↓reduceIte]
        have hau : (u.natAbs : Int) = -u := by omega
        have hav : (v.natAbs : Int) = v := by omega
        rw [hau, hav]; grind
      · simp only [hu, hv, decide_true, decide_false, Bool.false_bne, ↓reduceIte]
        have hau : (u.natAbs : Int) = u := by omega
        have hav : (v.natAbs : Int) = -v := by omega
        rw [hau, hav]; grind
      · simp only [hu, hv, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hau : (u.natAbs : Int) = u := by omega
        have hav : (v.natAbs : Int) = v := by omega
        rw [hau, hav]
    have hsum_ge :
        Wmin * ((u.natAbs : Int) + (v.natAbs : Int)) * ((u.natAbs : Int) + (v.natAbs : Int)) *
          markovParityWt A G D t bstar ≤
        sumCone 0 (2 * t + 1) (fun _ => false) (fun w =>
          markovWtFrom A G D 0 (2 * t + 1) w *
            (W (w 2) * (if col2ZeroParity w t then (u - v) * (u - v) else (u + v) * (u + v)))) := by
      simp only [markovParityWt]
      rw [← sumCone_mul_left]
      apply sumCone_le
      intro w
      have hMnn : 0 ≤ markovWtFrom A G D 0 (2 * t + 1) w :=
        markovWtFrom_nonneg (by omega) (by omega) (by omega) (by omega) 0 (2 * t + 1) w
      have hW_ge : Wmin ≤ W (w 2) := by cases w 2 <;> simp [W] <;> omega
      have hsq_nn : ∀ b : Bool, 0 ≤ (if b then (u - v) * (u - v) else (u + v) * (u + v)) := by
        intro b; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact int_sq_nonneg (u + v)
        · exact int_sq_nonneg (u - v)
      by_cases hmatch : col2ZeroParity w t = bstar
      · rw [hmatch, beq_self_eq_true]
        simp only [↓reduceIte, hsq_eq]
        have h1' : Wmin * (((u.natAbs : Int) + (v.natAbs : Int)) * ((u.natAbs : Int) + (v.natAbs : Int))) ≤
            W (w 2) * (((u.natAbs : Int) + (v.natAbs : Int)) * ((u.natAbs : Int) + (v.natAbs : Int))) :=
          Int.mul_le_mul_of_nonneg_right hW_ge (int_sq_nonneg _)
        have h2' := Int.mul_le_mul_of_nonneg_left h1' hMnn
        grind
      · have hne : (col2ZeroParity w t == bstar) = false := beq_false_of_ne hmatch
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
        exact Int.mul_nonneg hMnn (Int.mul_nonneg (by omega) (hsq_nn (col2ZeroParity w t)))
    have hluc := markov_col2_parity_lower_bound hA0 hAD hG0 hGD hm0 h1 h2 h3 h4 t ht bstar
    have hCnn : 0 ≤ Wmin * ((u.natAbs : Int) + (v.natAbs : Int)) * ((u.natAbs : Int) + (v.natAbs : Int)) :=
      Int.mul_nonneg (Int.mul_nonneg hW0 (by omega)) (by omega)
    have hDpow_nn : 0 ≤ D ^ (2 ^ val2 t) := Int.pow_nonneg (by omega)
    have hm1 := Int.mul_le_mul_of_nonneg_left hluc hCnn
    have hm2 := Int.mul_le_mul_of_nonneg_left hsum_ge hDpow_nn
    grind

/-! ### 4. Spatial `k`-Block Walsh Character Contraction & Even-`t` 3-Variable Affineness -/

/-- XOR of `shiftedCone z t j` over a list of nonnegative offsets `offs`. -/
def walshOffsetXor (z : Nat → Bool) (t : Nat) : List Nat → Bool
  | [] => false
  | j :: rest => shiftedCone z t j ^^ walshOffsetXor z t rest

/-- Parity of occurrences of offset `1` in `offs`. -/
def hasOneParity : List Nat → Bool
  | [] => false
  | j :: rest => (j == 1) ^^ hasOneParity rest

/-- Maximum offset in `offs`. -/
def maxOffset : List Nat → Nat
  | [] => 0
  | j :: rest => max j (maxOffset rest)

/-- For any `t >= 1` and any finite list `offs` of positive spatial offsets (`>= 1`):
    1. `shiftedCone z t 0 ^^ walshOffsetXor z t offs` peels at Layer 1 with coefficient
       `col2ZeroParity z t ^^ hasOneParity offs`.
    2. For every `0 < P < D`, setting `q := min P (D - P)` and `L := 2*t + 1 + maxOffset offs`,
       the biased Bernoulli(`P/D`) Walsh character obeys the all-`t` strict contraction bound. -/
theorem bernoulli_spatial_walsh_contraction
    (t : Nat) (ht : t > 0) (offs : List Nat) (hoffs : ∀ j ∈ offs, 1 ≤ j) :
    (∀ z,
      (shiftedCone z t 0 ^^ walshOffsetXor z t offs) =
        (z 0 ^^ ((col2ZeroParity z t ^^ hasOneParity offs) && z 1) ^^
          (shiftedCone (zeroBelow 2 z) t 0 ^^ walshOffsetXor (zeroBelow 2 z) t offs))) ∧
    (∀ {P D : Int}, 0 < P → P < D →
      let q := min P (D - P)
      let L := 2 * t + 1 + maxOffset offs
      let walsh_num := sumCone 0 L (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 0 L w * (if shiftedCone w t 0 ^^ walshOffsetXor w t offs then -1 else 1))
      D ^ (2 ^ val2 t + 1) * (walsh_num.natAbs : Int) ≤
        ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 t + 1) - 2 * q ^ (2 ^ val2 t + 1)) * D ^ (L - 1)) := by
  have hpeel_offs : ∀ (xs : List Nat), (∀ j ∈ xs, 1 ≤ j) → ∀ z,
      walshOffsetXor z t xs = ((hasOneParity xs && z 1) ^^ walshOffsetXor (zeroBelow 2 z) t xs) := by
    intro xs
    induction xs with
    | nil => intro _ z; rfl
    | cons j rest ih =>
      intro hxs z
      simp only [walshOffsetXor, hasOneParity]
      have hj1 : 1 ≤ j := hxs j (List.mem_cons_self ..)
      have hrest := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) z
      rw [hrest]
      by_cases hjeq : j = 1
      · subst hjeq
        simp only [beq_self_eq_true]
        rw [shiftedCone_peel_col z t 1]
        cases z 1 <;> cases shiftedCone (zeroBelow 2 z) t 1 <;>
          cases hasOneParity rest <;> cases walshOffsetXor (zeroBelow 2 z) t rest <;> rfl
      · have hne : (j == 1) = false := beq_false_of_ne hjeq
        have hj2 : 2 ≤ j := by omega
        have hZj : shiftedCone z t j = shiftedCone (zeroBelow 2 z) t j :=
          shiftedCone_congr z (zeroBelow 2 z) t j (fun k hk _ => by simp [zeroBelow]; omega)
        rw [hne, hZj]
        simp only [Bool.false_xor]
        cases shiftedCone (zeroBelow 2 z) t j <;> cases (hasOneParity rest && z 1) <;>
          cases walshOffsetXor (zeroBelow 2 z) t rest <;> rfl
  have hpeel : ∀ z,
      (shiftedCone z t 0 ^^ walshOffsetXor z t offs) =
        (z 0 ^^ ((col2ZeroParity z t ^^ hasOneParity offs) && z 1) ^^
          (shiftedCone (zeroBelow 2 z) t 0 ^^ walshOffsetXor (zeroBelow 2 z) t offs)) := by
    intro z
    rw [(layer1_peeling_identity z t).1, hpeel_offs offs hoffs z]
    cases z 0 <;> cases col2ZeroParity z t <;> cases hasOneParity offs <;> cases z 1 <;>
      cases shiftedCone (zeroBelow 2 z) t 0 <;> cases walshOffsetXor (zeroBelow 2 z) t offs <;> rfl
  refine ⟨hpeel, ?_⟩
  intro P D hP0 hPD q L walsh_num
  have hq0 : 0 ≤ q := by dsimp only [q]; omega
  have hq1 : q ≤ P := Int.min_le_left P (D - P)
  have hq2 : q ≤ D - P := Int.min_le_right P (D - P)
  have hq_eq : ((D - 2 * P).natAbs : Int) = D - 2 * q := by dsimp only [q]; omega
  have hH_dep : ∀ (xs : List Nat) (w1 w2 : Nat → Bool),
      (∀ i, 2 ≤ i → i < 2 * t + 1 + maxOffset xs → w1 i = w2 i) →
      walshOffsetXor (zeroBelow 2 w1) t xs = walshOffsetXor (zeroBelow 2 w2) t xs := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons j rest ih =>
      intro w1 w2 hag
      simp only [walshOffsetXor]
      have hmax1 : j ≤ maxOffset (j :: rest) := Nat.le_max_left _ _
      have hmax2 : maxOffset rest ≤ maxOffset (j :: rest) := Nat.le_max_right _ _
      have h1 : shiftedCone (zeroBelow 2 w1) t j = shiftedCone (zeroBelow 2 w2) t j :=
        shiftedCone_congr _ _ t j (fun k _ hk2 => by
          simp only [zeroBelow]
          by_cases hk : k < 2
          · simp [hk]
          · simp [hk, hag k (by omega) (by omega)])
      have h2 := ih w1 w2 (fun i hi1 hi2 => hag i hi1 (by omega))
      rw [h1, h2]
  have hbound := bern_peeled_contraction hP0 hPD hq0 hq1 hq2 hq_eq t ht L (by omega)
    (hasOneParity offs) (fun w => shiftedCone (zeroBelow 2 w) t 0 ^^ walshOffsetXor (zeroBelow 2 w) t offs)
    (fun w1 w2 hag => by
      have h1 : shiftedCone (zeroBelow 2 w1) t 0 = shiftedCone (zeroBelow 2 w2) t 0 :=
        shiftedCone_congr _ _ t 0 (fun k _ hk2 => by
          simp only [zeroBelow]
          by_cases hk : k < 2
          · simp [hk]
          · simp [hk, hag k (by omega) (by omega)])
      have h2 := hH_dep offs w1 w2 hag
      rw [h1, h2])
  have hval_eq : walsh_num =
      sumCone 0 L (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 0 L w *
          (if w 0 ^^ ((col2ZeroParity w t ^^ hasOneParity offs) && w 1) ^^
              (shiftedCone (zeroBelow 2 w) t 0 ^^ walshOffsetXor (zeroBelow 2 w) t offs)
           then -1 else 1)) := by
    dsimp only [walsh_num]
    apply sumCone_congr
    intro w _
    rw [hpeel w]
  rw [hval_eq]
  exact hbound

/-- For every even `t = 2 * m` (`m >= 1`), `col2ZeroParity z (2*m)` is independent of `z 2`,
    and `shiftedCone z (2*m) 0` is simultaneously affine in `(z 0, z 1, z 2)` with zero `z 1 * z 2`
    cross-term, with coefficients depending only on `z 3, ..., z (4*m)`. -/
theorem even_t_three_var_affineness (m : Nat) (hm : m ≥ 1) :
    let t := 2 * m
    let alpha (z : Nat → Bool) : Bool := col2ZeroParity (zeroBelow 3 z) t
    let gamma (z : Nat → Bool) : Bool :=
      shiftedCone (updateCoord (zeroBelow 3 z) 2 true) t 0 ^^ shiftedCone (zeroBelow 3 z) t 0
    let delta (z : Nat → Bool) : Bool := shiftedCone (zeroBelow 3 z) t 0
    (∀ z, col2ZeroParity z t = alpha z) ∧
    (∀ z, shiftedCone z t 0 = (z 0 ^^ (alpha z && z 1) ^^ (gamma z && z 2) ^^ delta z)) ∧
    (∀ z1 z2, (∀ k, 3 ≤ k → k ≤ 2 * t → z1 k = z2 k) →
      alpha z1 = alpha z2 ∧ gamma z1 = gamma z2 ∧ delta z1 = delta z2) := by
  intro t alpha gamma delta
  have heven : binom2 t 1 = false := binom2_even_odd m 0
  have hN0_indep : ∀ z, col2ZeroParity z t = alpha z := by
    intro z
    rw [← colParityKd_zero z t]
    have hrec := (hockey_stick_parity_recursion z t 0 (by omega)).2 heven
    rw [hrec]
    dsimp only [alpha]
    rw [← colParityKd_zero (zeroBelow 3 z) t]
    have hrec2 := (hockey_stick_parity_recursion (zeroBelow 3 z) t 0 (by omega)).2 heven
    rw [hrec2]
    have h1 : colParityKd z t 1 = colParityKd (zeroBelow 3 z) t 1 :=
      colParityKd_congr z (zeroBelow 3 z) t 1 (fun k hk _ => by simp [zeroBelow]; omega)
    have h2 : z 3 = zeroBelow 3 z 3 := by simp [zeroBelow]
    have h3 : colParityKd (zeroBelow 4 z) t 0 = colParityKd (zeroBelow 4 (zeroBelow 3 z)) t 0 :=
      colParityKd_congr _ _ t 0 (fun k _ _ => by
        simp only [zeroBelow]
        by_cases hk : k < 4
        · simp [hk]
        · have hk3 : ¬ (k < 3) := by omega
          simp [hk, hk3])
    rw [h1, h2, h3]
  refine ⟨hN0_indep, ?_, ?_⟩
  · intro z
    rw [(layer1_peeling_identity z t).1, hN0_indep z]
    have hsplit2 : shiftedCone (zeroBelow 2 z) t 0 = ((gamma z && z 2) ^^ delta z) := by
      cases hz2 : z 2
      · simp only [Bool.and_false, Bool.false_xor]
        apply shiftedCone_congr
        intro k _ _
        simp only [zeroBelow]
        by_cases hk2 : k < 2
        · have hk3 : k < 3 := by omega
          simp [hk2, hk3]
        · by_cases hk3 : k < 3
          · have hkeq : k = 2 := by omega
            subst hkeq; simp [hz2]
          · simp [hk2, hk3]
      · simp only [Bool.and_true]
        dsimp only [gamma, delta]
        have hset : shiftedCone (zeroBelow 2 z) t 0 = shiftedCone (updateCoord (zeroBelow 3 z) 2 true) t 0 := by
          apply shiftedCone_congr
          intro k _ _
          simp only [zeroBelow, updateCoord]
          by_cases hk2 : k < 2
          · have hk3 : k < 3 := by omega
            have hne : (k == 2) = false := beq_false_of_ne (by omega)
            simp [hk2, hk3, hne]
          · by_cases hk3 : k < 3
            · have hkeq : k = 2 := by omega
              subst hkeq; simp [hz2]
            · have hne : (k == 2) = false := beq_false_of_ne (by omega)
              simp [hk2, hk3, hne]
        rw [hset]
        cases shiftedCone (updateCoord (zeroBelow 3 z) 2 true) t 0 <;>
          cases shiftedCone (zeroBelow 3 z) t 0 <;> rfl
    rw [hsplit2]
    cases z 0 <;> cases (alpha z && z 1) <;> cases (gamma z && z 2) <;> cases delta z <;> rfl
  · intro z1 z2 hag
    have hmask : ∀ k, k ≤ 2 * t → zeroBelow 3 z1 k = zeroBelow 3 z2 k := by
      intro k hk
      simp only [zeroBelow]
      by_cases hk3 : k < 3
      · simp [hk3]
      · simp [hk3, hag k (by omega) hk]
    refine ⟨?_, ?_, ?_⟩
    · exact col2ZeroParity_congr _ _ t (fun k _ hk2 => hmask k hk2)
    · dsimp only [gamma]
      have h1 : shiftedCone (updateCoord (zeroBelow 3 z1) 2 true) t 0 =
          shiftedCone (updateCoord (zeroBelow 3 z2) 2 true) t 0 :=
        shiftedCone_congr _ _ t 0 (fun k _ hk2 => by
          simp only [updateCoord]
          by_cases hk : k == 2
          · simp [hk]
          · simp [hk, hmask k (by omega)])
      have h2 : shiftedCone (zeroBelow 3 z1) t 0 = shiftedCone (zeroBelow 3 z2) t 0 :=
        shiftedCone_congr _ _ t 0 (fun k _ hk2 => hmask k (by omega))
      rw [h1, h2]
    · exact shiftedCone_congr _ _ t 0 (fun k _ hk2 => hmask k (by omega))

/-! ### 5. Complete 1-Step Markov Non-Preservation & Unique Invariance of `mu_{1/2}` -/

/-- Exact 1-step pushforward cylinder weight numerator over `(A + G) * D^(ys.length + 1)`
    for any output word `ys : List Bool`, evaluated directly via `Rule30Jen.rule`
    and stationary Markov weights `markovInitWt` / `markovTransWt`. -/
def markovStep1Cyl (A G D : Int) (ys : List Bool) : Int :=
  let rec matchAll : List Bool → List Bool → Bool
    | [], _ => true
    | y :: yr, b0 :: b1 :: b2 :: br => (rule b0 b1 b2 == y) && matchAll yr (b1 :: b2 :: br)
    | _, _ => false
  let rec go (prev : Bool) (wt : Int) (acc : List Bool) : Nat → Int
    | 0 => if matchAll ys acc.reverse then wt else 0
    | n + 1 =>
      go false (wt * markovTransWt A G D prev false) (false :: acc) n +
      go true (wt * markovTransWt A G D prev true) (true :: acc) n
  go false (markovInitWt A G false) [false] (ys.length + 1) +
  go true (markovInitWt A G true) [true] (ys.length + 1)

private def sumBool (f : Bool → Int) : Int :=
  f false + f true

private def vec5 (b0 b1 b2 b3 b4 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | _ => false

private theorem markovStep1Cyl_E1_sub_E0 (A G D : Int) :
    (markovStep1Cyl A G D [false] - markovStep1Cyl A G D [true]) - (G - A) * D * D =
      2 * A * (D * D - 3 * G * D + 2 * A * G) := by
  dsimp [markovStep1Cyl, markovStep1Cyl.go, markovStep1Cyl.matchAll,
    markovInitWt, markovTransWt, rule]
  grind

private theorem markovStep1Cyl_C1_sub_C0 (A G D : Int) :
    ((markovStep1Cyl A G D [false, false] + markovStep1Cyl A G D [true, true]) -
     (markovStep1Cyl A G D [false, true] + markovStep1Cyl A G D [true, false])) -
    (G * (D - 2 * A) + A * (D - 2 * G)) * D * D =
      -4 * A * G * (D - A) * (D - A - G) := by
  dsimp [markovStep1Cyl, markovStep1Cyl.go, markovStep1Cyl.matchAll,
    markovInitWt, markovTransWt, rule]
  grind

private theorem markovStep1Cyl_D000 (A G D : Int) :
    markovStep1Cyl A G D [false, false, false] * markovStep1Cyl A G D [false] -
    markovStep1Cyl A G D [false, false] * markovStep1Cyl A G D [false, false] =
      A * G * (D - A) * (D - A) * (A - G) * (A - G) * (D * D - G * D + A * G) := by
  simp [markovStep1Cyl, markovStep1Cyl.go, markovStep1Cyl.matchAll,
    markovInitWt, markovTransWt, rule]
  grind

private theorem markovStep1Cyl_D010_sym (A D : Int) :
    markovStep1Cyl A A D [false, true, false] * markovStep1Cyl A A D [true] -
    markovStep1Cyl A A D [false, true] * markovStep1Cyl A A D [true, false] =
      A * A * A * A * (D - A) * (2 * A - D) * (2 * A * A - A * D + D * D) := by
  simp [markovStep1Cyl, markovStep1Cyl.go, markovStep1Cyl.matchAll,
    markovInitWt, markovTransWt, rule]
  grind

private theorem markovStep1Cyl_E1_sym (A D : Int) :
    markovStep1Cyl A A D [false] - markovStep1Cyl A A D [true] =
      2 * A * (D - 2 * A) * (D - A) := by
  dsimp [markovStep1Cyl, markovStep1Cyl.go, markovStep1Cyl.matchAll,
    markovInitWt, markovTransWt, rule]
  grind

private theorem sumCone5_eq_sumBool (f : (Nat → Bool) → Int)
    (hf : ∀ w1 w2, (∀ i, i < 5 → w1 i = w2 i) → f w1 = f w2) :
    sumCone 0 5 (fun _ => false) f =
      sumBool fun b0 => sumBool fun b1 => sumBool fun b2 => sumBool fun b3 => sumBool fun b4 =>
        f (vec5 b0 b1 b2 b3 b4) := by
  have h1 : ∀ z, sumCone 0 5 z f = sumCone 1 5 (updateCoord z 0 false) f + sumCone 1 5 (updateCoord z 0 true) f := by
    intro z; conv => lhs; unfold sumCone; simp only [show (0 : Nat) < 5 by omega, dite_true]
  have h2 : ∀ z, sumCone 1 5 z f = sumCone 2 5 (updateCoord z 1 false) f + sumCone 2 5 (updateCoord z 1 true) f := by
    intro z; conv => lhs; unfold sumCone; simp only [show (1 : Nat) < 5 by omega, dite_true]
  have h3 : ∀ z, sumCone 2 5 z f = sumCone 3 5 (updateCoord z 2 false) f + sumCone 3 5 (updateCoord z 2 true) f := by
    intro z; conv => lhs; unfold sumCone; simp only [show (2 : Nat) < 5 by omega, dite_true]
  have h4 : ∀ z, sumCone 3 5 z f = sumCone 4 5 (updateCoord z 3 false) f + sumCone 4 5 (updateCoord z 3 true) f := by
    intro z; conv => lhs; unfold sumCone; simp only [show (3 : Nat) < 5 by omega, dite_true]
  have h5 : ∀ z, sumCone 4 5 z f = f (updateCoord z 4 false) + f (updateCoord z 4 true) := by
    intro z; conv => lhs; unfold sumCone; simp only [show (4 : Nat) < 5 by omega, dite_true]
    unfold sumCone; simp
  have hmatch : ∀ b0 b1 b2 b3 b4 : Bool,
      f (updateCoord (updateCoord (updateCoord (updateCoord (updateCoord (fun _ => false) 0 b0) 1 b1) 2 b2) 3 b3) 4 b4) =
      f (vec5 b0 b1 b2 b3 b4) := by
    intro b0 b1 b2 b3 b4
    apply hf
    intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | i + 5 => omega
  rw [h1, h2, h2, h3, h3, h3, h3, h4, h4, h4, h4, h4, h4, h4, h4,
      h5, h5, h5, h5, h5, h5, h5, h5, h5, h5, h5, h5, h5, h5, h5, h5]
  simp only [hmatch, sumBool]

private theorem markovStep2_E2_sym (A D : Int) :
    sumCone 0 5 (fun _ => false) (fun w =>
      markovWtFrom A A D 0 5 w * (if shiftedCone w 2 0 then -1 else 1)) =
      2 * A * ((D - 2 * A) * (D - A)) * ((D - 2 * A) * (D - A)) := by
  rw [sumCone5_eq_sumBool]
  · have hwt5 : ∀ b0 b1 b2 b3 b4 : Bool,
        markovWtFrom A A D 0 5 (vec5 b0 b1 b2 b3 b4) =
          markovTransWt A A D b1 b0 * (markovTransWt A A D b2 b1 *
            (markovTransWt A A D b3 b2 * (markovTransWt A A D b4 b3 * markovInitWt A A b4))) := by
      intro b0 b1 b2 b3 b4
      unfold markovWtFrom; simp only [show (0 + 1 : Nat) < 5 by omega, dite_true]
      conv => lhs; arg 2; unfold markovWtFrom; simp only [show (1 + 1 : Nat) < 5 by omega, dite_true]
      conv => lhs; arg 2; arg 2; unfold markovWtFrom; simp only [show (2 + 1 : Nat) < 5 by omega, dite_true]
      conv => lhs; arg 2; arg 2; arg 2; unfold markovWtFrom; simp only [show (3 + 1 : Nat) < 5 by omega, dite_true]
      conv => lhs; arg 2; arg 2; arg 2; arg 2; unfold markovWtFrom; simp only [show ¬ ((4 + 1 : Nat) < 5) by omega, dite_false]
      rfl
    simp only [hwt5, sumBool, shiftedCone, vec5, rule, markovTransWt, markovInitWt]
    grind
  · intro w1 w2 hag
    rw [markovWtFrom_congr A A D 0 5 (by omega) w1 w2 (fun i _ hi => hag i hi),
        shiftedCone_congr w1 w2 2 0 (fun k _ hk => hag k (by omega))]

/-- For any irreducible 2-state stationary Markov measure (`0 < A < D`, `0 < G < D`),
    both the 1-step center bias and nearest-neighbor correlation are invariant if and only if
    `2 * A = D` and `2 * G = D` (`mu_M = mu_{1/2}`). -/
theorem markov_one_step_invariant_iff_uniform
    (A G D : Int) (hA0 : 0 < A) (hAD : A < D) (hG0 : 0 < G) (_hGD : G < D) :
    let E0 := (G - A) * D * D
    let E1 := markovStep1Cyl A G D [false] - markovStep1Cyl A G D [true]
    let C0 := (G * (D - 2 * A) + A * (D - 2 * G)) * D * D
    let C1 := (markovStep1Cyl A G D [false, false] + markovStep1Cyl A G D [true, true]) -
              (markovStep1Cyl A G D [false, true] + markovStep1Cyl A G D [true, false])
    (E1 = E0 ∧ C1 = C0) ↔ (2 * A = D ∧ 2 * G = D) := by
  intro E0 E1 C0 C1
  constructor
  · rintro ⟨hE, hC⟩
    have hE' : 2 * A * (D * D - 3 * G * D + 2 * A * G) = 0 := by
      have h := markovStep1Cyl_E1_sub_E0 A G D
      dsimp only [E0, E1] at hE; omega
    have hC' : -4 * A * G * (D - A) * (D - A - G) = 0 := by
      have h := markovStep1Cyl_C1_sub_C0 A G D
      dsimp only [C0, C1] at hC; omega
    have hDA : 0 < D - A := by omega
    have hAG : D - A - G = 0 := by
      have h1 : -4 * A * G * (D - A) ≠ 0 := by
        have hp : 0 < 4 * A * G * (D - A) :=
          Int.mul_pos (Int.mul_pos (by omega : 0 < 4 * A) hG0) hDA
        have hneg : -4 * A * G * (D - A) = -(4 * A * G * (D - A)) := by grind
        omega
      rcases Int.mul_eq_zero.mp hC' with h0 | h0
      · exact absurd h0 h1
      · exact h0
    have hGeq : G = D - A := by omega
    have hE2 : D * D - 3 * G * D + 2 * A * G = 0 := by
      rcases Int.mul_eq_zero.mp hE' with h0 | h0
      · omega
      · exact h0
    rw [hGeq] at hE2
    have hfac2 : D * D - 3 * (D - A) * D + 2 * A * (D - A) = (2 * A - D) * (2 * D - A) := by grind
    rw [hfac2] at hE2
    have h2DA : 2 * D - A ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hE2 with h0 | h0
    · exact ⟨by omega, by omega⟩
    · exact absurd h0 h2DA
  · rintro ⟨h2A, h2G⟩
    constructor
    · have h := markovStep1Cyl_E1_sub_E0 A G D
      have h0 : D * D - 3 * G * D + 2 * A * G = 0 := by grind
      rw [h0] at h
      dsimp only [E0, E1]; omega
    · have h := markovStep1Cyl_C1_sub_C0 A G D
      have h0 : D - A - G = 0 := by omega
      rw [h0] at h
      dsimp only [C0, C1]; omega

/-- For any irreducible 2-state stationary Markov measure (`0 < A < D`, `0 < G < D`),
    the 1-step pushforward satisfies the 1-step Markov cylinder identities on `000` and `010`
    (`P1(000)*P1(0) = P1(00)^2` and `P1(010)*P1(1) = P1(01)*P1(10)`) if and only if
    `2 * A = D` and `2 * G = D` (`mu_M = mu_{1/2}`). -/
theorem markov_one_step_nonpreservation
    (A G D : Int) (hA0 : 0 < A) (hAD : A < D) (hG0 : 0 < G) (hGD : G < D) :
    let D000 := markovStep1Cyl A G D [false, false, false] * markovStep1Cyl A G D [false] -
                markovStep1Cyl A G D [false, false] * markovStep1Cyl A G D [false, false]
    let D010 := markovStep1Cyl A G D [false, true, false] * markovStep1Cyl A G D [true] -
                markovStep1Cyl A G D [false, true] * markovStep1Cyl A G D [true, false]
    (D000 = 0 ∧ D010 = 0) ↔ (2 * A = D ∧ 2 * G = D) := by
  intro D000 D010
  constructor
  · rintro ⟨h000, h010⟩
    dsimp only [D000] at h000
    rw [markovStep1Cyl_D000] at h000
    have hDA : 0 < D - A := by omega
    have hDG : 0 < D - G := by omega
    have hD0 : 0 < D := by omega
    have hquad1 : 0 < D * D - G * D + A * G := by
      have h1 : 0 < D * (D - G) := Int.mul_pos hD0 hDG
      have h2 : 0 < A * G := Int.mul_pos hA0 hG0
      have h3 : D * D - G * D + A * G = D * (D - G) + A * G := by grind
      omega
    have hAG_eq : A = G := by
      have hAGpos : 0 < A * G := Int.mul_pos hA0 hG0
      have hpre : 0 < A * G * (D - A) * (D - A) :=
        Int.mul_pos (Int.mul_pos hAGpos hDA) hDA
      rcases Int.mul_eq_zero.mp h000 with hleft | hq
      · rcases Int.mul_eq_zero.mp hleft with hleft2 | hag
        · rcases Int.mul_eq_zero.mp hleft2 with hpre0 | hag2
          · omega
          · omega
        · omega
      · omega
    subst hAG_eq
    dsimp only [D010] at h010
    rw [markovStep1Cyl_D010_sym] at h010
    have hquad2 : 0 < 2 * A * A - A * D + D * D := by
      have h1 : 0 < A * A := Int.mul_pos hA0 hA0
      have h2 : 0 < (D - A) * (D - A) := Int.mul_pos hDA hDA
      have h3 : 0 < A * D := Int.mul_pos hA0 hD0
      have h4 : 2 * A * A - A * D + D * D = A * A + (D - A) * (D - A) + A * D := by grind
      omega
    have hA4 : 0 < A * A * A * A * (D - A) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hA0 hA0) hA0) hA0) hDA
    rcases Int.mul_eq_zero.mp h010 with hleft | hq2
    · rcases Int.mul_eq_zero.mp hleft with hpre0 | h2A
      · omega
      · exact ⟨by omega, by omega⟩
    · omega
  · rintro ⟨h2A, h2G⟩
    have hAG : A = G := by omega
    subst hAG
    constructor
    · dsimp only [D000]; rw [markovStep1Cyl_D000]; grind
    · dsimp only [D010]; rw [markovStep1Cyl_D010_sym]; grind

private theorem markov_symmetric_bias_creation (A D : Int) :
    let E1 := markovStep1Cyl A A D [false] - markovStep1Cyl A A D [true]
    let E2 := sumCone 0 5 (fun _ => false) (fun w =>
      markovWtFrom A A D 0 5 w * (if shiftedCone w 2 0 then -1 else 1))
    E1 = 2 * A * (D - 2 * A) * (D - A) ∧
    E2 = 2 * A * ((D - 2 * A) * (D - A)) * ((D - 2 * A) * (D - A)) ∧
    2 * A * E2 = E1 * E1 := by
  refine ⟨markovStep1Cyl_E1_sym A D, markovStep2_E2_sym A D, ?_⟩
  rw [markovStep1Cyl_E1_sym, markovStep2_E2_sym]
  grind

/-! ### 6. Left-`mu_{1/2}` Half-Line Exact Equilibration & Sharp MSE on `Rule30Realization.evol` -/

private def maskRightOf (cut : Int) (x : Int → Bool) (j : Int) : Bool :=
  if j ≤ cut then false else x j

private theorem evol_left_telescope (x : Int → Bool) (t : Nat) (i : Int) :
    evol x t i =
      (x (i - (t : Int)) ^^
        xorSum (fun s =>
          evol x s (i - (t : Int) + (s : Int) + 1) ||
          evol x s (i - (t : Int) + (s : Int) + 2)) t) := by
  induction t generalizing i with
  | zero => simp [evol, xorSum]
  | succ t ih =>
    simp only [evol, rule]
    rw [ih (i - 1)]
    have h1 : i - 1 - (t : Int) = i - ((t + 1 : Nat) : Int) := by omega
    rw [h1]
    simp only [xorSum]
    have hend1 : i - ((t + 1 : Nat) : Int) + (t : Int) + 1 = i := by omega
    have hend2 : i - ((t + 1 : Nat) : Int) + (t : Int) + 2 = i + 1 := by omega
    rw [hend1, hend2]
    cases x (i - ((t + 1 : Nat) : Int)) <;>
      cases xorSum (fun s =>
        evol x s (i - ((t + 1 : Nat) : Int) + (s : Int) + 1) ||
        evol x s (i - ((t + 1 : Nat) : Int) + (s : Int) + 2)) t <;>
      cases (evol x t i || evol x t (i + 1)) <;> rfl

private theorem evol_peel_left_edge (x : Int → Bool) (t : Nat) (i : Int) :
    evol x t i = (x (i - (t : Int)) ^^ evol (maskRightOf (i - (t : Int)) x) t i) := by
  rw [evol_left_telescope x t i, evol_left_telescope (maskRightOf (i - (t : Int)) x) t i]
  have hm : maskRightOf (i - (t : Int)) x (i - (t : Int)) = false := by
    simp [maskRightOf]
  rw [hm, Bool.false_xor]
  congr 1
  apply xorSum_congr
  intro s _
  have h1 : evol x s (i - (t : Int) + (s : Int) + 1) =
      evol (maskRightOf (i - (t : Int)) x) s (i - (t : Int) + (s : Int) + 1) :=
    (evol_window (fun j hj _ => by simp [maskRightOf]; omega)).symm
  have h2 : evol x s (i - (t : Int) + (s : Int) + 2) =
      evol (maskRightOf (i - (t : Int)) x) s (i - (t : Int) + (s : Int) + 2) :=
    (evol_window (fun j hj _ => by simp [maskRightOf]; omega)).symm
  rw [h1, h2]

/-- Patch `u : Fin k → Bool` onto coordinates `base, base + 1, ..., base + k - 1`. -/
def patchBlock (xR : Int → Bool) (base : Int) {k : Nat} (u : Fin k → Bool) (j : Int) : Bool :=
  if h : base ≤ j ∧ j < base + (k : Int) then
    u ⟨(j - base).toNat, by omega⟩
  else xR j

/-- Spatial output block `(evol ... t 0, ..., evol ... t (k - 1))` as a function of
    `u = (X(0, -t), ..., X(0, k - 1 - t))`. -/
def spatialMap (xR : Int → Bool) (t k : Nat) (u : Fin k → Bool) : Fin k → Bool :=
  fun j => evol (patchBlock xR (-(t : Int)) u) t (j.1 : Int)

private def spatialInvAux (xR : Int → Bool) (t k : Nat) (y : Fin k → Bool) :
    Nat → (Fin k → Bool)
  | 0 => fun _ => false
  | rem + 1 =>
    let uPrev := spatialInvAux xR t k y rem
    if h : rem < k then
      let idx : Nat := k - 1 - rem
      let mask := maskRightOf ((idx : Int) - (t : Int)) (patchBlock xR (-(t : Int)) uPrev)
      let val : Bool := y ⟨idx, by omega⟩ ^^ evol mask t (idx : Int)
      fun j => if j.1 == idx then val else uPrev j
    else uPrev

private theorem spatialInvAux_stable (xR : Int → Bool) (t k : Nat) (y : Fin k → Bool)
    (rem : Nat) (_hrem : rem ≤ k) (j : Fin k) (hj : k - rem ≤ j.1) :
    spatialInvAux xR t k y (rem + 1) j = spatialInvAux xR t k y rem j := by
  conv => lhs; unfold spatialInvAux
  dsimp only
  split
  · have hne : (j.1 == k - 1 - rem) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  · rfl

private theorem spatialInvAux_ge_eq (xR : Int → Bool) (t k : Nat) (y : Fin k → Bool)
    (rem1 rem2 : Nat) (h12 : rem1 ≤ rem2) (h2k : rem2 ≤ k) (j : Fin k) (hj : k - rem1 ≤ j.1) :
    spatialInvAux xR t k y rem2 j = spatialInvAux xR t k y rem1 j := by
  induction rem2 with
  | zero =>
    have : rem1 = 0 := by omega
    subst this; rfl
  | succ r ih =>
    by_cases heq : rem1 = r + 1
    · subst heq; rfl
    · rw [spatialInvAux_stable xR t k y r (by omega) j (by omega)]
      exact ih (by omega) (by omega)

/-- Conditioning the kit's left-permutive retrodiction
    (`Rule30EntropicBorders.uniform_four_pow_lightcone_preimages`, `Rule30Emulation.rule_leftPermutive`)
    on an arbitrary fixed right configuration `xR : Int → Bool` on coordinates `>= k - t`:
    1. `spatialMap xR t k` has a two-sided inverse `inv` on `Fin k → Bool` (exact bijection).
    2. `spatialMap xR t k` depends on `xR` only at coordinates `>= k - t` (so its `k` free inputs
       lie strictly left of `-B` whenever `t >= B + k`).
    The new content beyond `Rule30EntropicBorders` is conditioning on a fixed right configuration `xR`. -/
theorem left_halfline_spatial_equilibration (xR : Int → Bool) (t k : Nat) :
    (∃ inv : (Fin k → Bool) → (Fin k → Bool),
      (∀ y, spatialMap xR t k (inv y) = y) ∧
      (∀ u, inv (spatialMap xR t k u) = u)) ∧
    (∀ xR', (∀ j : Int, (k : Int) - (t : Int) ≤ j → xR j = xR' j) →
      ∀ u, spatialMap xR t k u = spatialMap xR' t k u) := by
  let inv : (Fin k → Bool) → (Fin k → Bool) := fun y => spatialInvAux xR t k y k
  have hright : ∀ y, spatialMap xR t k (inv y) = y := by
    intro y
    funext ⟨idx, hidx⟩
    simp only [spatialMap, inv]
    rw [evol_peel_left_edge]
    let rem := k - 1 - idx
    have hrem_lt : rem < k := by omega
    have hidx_eq : k - 1 - rem = idx := by omega
    have hpatch_at :
        patchBlock xR (-(t : Int)) (spatialInvAux xR t k y k) ((idx : Int) - (t : Int)) =
        spatialInvAux xR t k y k ⟨idx, hidx⟩ := by
      simp only [patchBlock]
      have hcond : -(t : Int) ≤ (idx : Int) - (t : Int) ∧ (idx : Int) - (t : Int) < -(t : Int) + (k : Int) := by omega
      simp only [hcond, and_self, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hpatch_at]
    have hval_eq : spatialInvAux xR t k y k ⟨idx, hidx⟩ = spatialInvAux xR t k y (rem + 1) ⟨idx, hidx⟩ :=
      spatialInvAux_ge_eq xR t k y (rem + 1) k (by omega) (Nat.le_refl k) ⟨idx, hidx⟩ (by dsimp only; omega)
    rw [hval_eq]
    conv => lhs; arg 1; unfold spatialInvAux; simp only [hrem_lt, dite_true, hidx_eq, beq_self_eq_true, ↓reduceIte]
    have hmask_eq :
        evol (maskRightOf ((idx : Int) - (t : Int)) (patchBlock xR (-(t : Int)) (spatialInvAux xR t k y rem))) t (idx : Int) =
        evol (maskRightOf ((idx : Int) - (t : Int)) (patchBlock xR (-(t : Int)) (spatialInvAux xR t k y k))) t (idx : Int) := by
      apply evol_window
      intro j _ _
      simp only [maskRightOf]
      by_cases hj : j ≤ (idx : Int) - (t : Int)
      · simp only [hj, ↓reduceIte]
      · simp only [hj, ↓reduceIte, patchBlock]
        by_cases hcond : -(t : Int) ≤ j ∧ j < -(t : Int) + (k : Int)
        · simp only [hcond, and_self, dite_true]
          symm
          exact spatialInvAux_ge_eq xR t k y rem k (by omega) (Nat.le_refl k)
            ⟨(j - -(t : Int)).toNat, by omega⟩ (by dsimp only; omega)
        · simp only [hcond, dite_false]
    rw [hmask_eq]
    cases y ⟨idx, hidx⟩ <;>
      cases evol (maskRightOf ((idx : Int) - (t : Int)) (patchBlock xR (-(t : Int)) (spatialInvAux xR t k y k))) t (idx : Int) <;>
      rfl
  have hleft : ∀ u, inv (spatialMap xR t k u) = u := by
    intro u
    suffices h : ∀ rem, rem ≤ k → ∀ j : Fin k, k - rem ≤ j.1 →
        spatialInvAux xR t k (spatialMap xR t k u) rem j = u j by
      funext j
      exact h k (Nat.le_refl k) j (by omega)
    intro rem
    induction rem with
    | zero => intro _ j hj; omega
    | succ rem ih =>
      intro hrem j hj
      by_cases hj_gt : k - rem ≤ j.1
      · rw [spatialInvAux_stable xR t k _ rem (by omega) j hj_gt]
        exact ih (by omega) j hj_gt
      · have hjeq : j.1 = k - 1 - rem := by omega
        have hrem_lt : rem < k := by omega
        unfold spatialInvAux
        simp only [hrem_lt, dite_true, hjeq, beq_self_eq_true, ↓reduceIte]
        simp only [spatialMap]
        rw [evol_peel_left_edge]
        have hpatch_at :
            patchBlock xR (-(t : Int)) u (((k - 1 - rem : Nat) : Int) - (t : Int)) = u j := by
          simp only [patchBlock]
          have hcond : -(t : Int) ≤ ((k - 1 - rem : Nat) : Int) - (t : Int) ∧
              ((k - 1 - rem : Nat) : Int) - (t : Int) < -(t : Int) + (k : Int) := by omega
          simp only [hcond, and_self, dite_true]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [hpatch_at]
        have hmask_eq :
            evol (maskRightOf (((k - 1 - rem : Nat) : Int) - (t : Int)) (patchBlock xR (-(t : Int)) u)) t ((k - 1 - rem : Nat) : Int) =
            evol (maskRightOf (((k - 1 - rem : Nat) : Int) - (t : Int))
              (patchBlock xR (-(t : Int)) (spatialInvAux xR t k (spatialMap xR t k u) rem))) t ((k - 1 - rem : Nat) : Int) := by
          apply evol_window
          intro p _ _
          simp only [maskRightOf]
          by_cases hp : p ≤ ((k - 1 - rem : Nat) : Int) - (t : Int)
          · simp only [hp, ↓reduceIte]
          · simp only [hp, ↓reduceIte, patchBlock]
            by_cases hcond : -(t : Int) ≤ p ∧ p < -(t : Int) + (k : Int)
            · simp only [hcond, and_self, dite_true]
              symm
              exact ih (by omega) ⟨(p - -(t : Int)).toNat, by omega⟩ (by dsimp only; omega)
            · simp only [hcond, dite_false]
        rw [hmask_eq]
        cases u j <;>
          cases evol (maskRightOf (((k - 1 - rem : Nat) : Int) - (t : Int))
            (patchBlock xR (-(t : Int)) (spatialInvAux xR t k (spatialMap xR t k u) rem))) t ((k - 1 - rem : Nat) : Int) <;>
          rfl
  refine ⟨⟨inv, hright, hleft⟩, ?_⟩
  intro xR' hxR u
  funext j
  simp only [spatialMap]
  apply evol_window
  intro p hp1 _
  simp only [patchBlock]
  by_cases hcond : -(t : Int) ≤ p ∧ p < -(t : Int) + (k : Int)
  · simp only [hcond, and_self, dite_true]
  · simp only [hcond, dite_false]
    exact hxR p (by omega)

/-- Patch `u : Fin m → Bool` onto coordinates `-(B + 1 + j)` for `j : Fin m`, leaving `[-B, +inf)` fixed. -/
def patchLeft (xR : Int → Bool) (B : Nat) {m : Nat} (u : Fin m → Bool) (i : Int) : Bool :=
  if h : -(B + m : Int) ≤ i ∧ i ≤ -(B + 1 : Int) then
    u ⟨(-(B + 1 : Int) - i).toNat, by omega⟩
  else xR i

/-- Temporal tail center-column map `u ↦ (evol (patchLeft xR B u) (B + 1 + j) 0)_{j : Fin m}`. -/
def temporalMap (xR : Int → Bool) (B m : Nat) (u : Fin m → Bool) : Fin m → Bool :=
  fun j => evol (patchLeft xR B u) (B + 1 + j.1) 0

private def temporalInvAux (xR : Int → Bool) (B m : Nat) (y : Fin m → Bool) :
    Nat → (Fin m → Bool)
  | 0 => fun _ => false
  | idx + 1 =>
    let uPrev := temporalInvAux xR B m y idx
    if h : idx < m then
      let mask := maskRightOf (-((B + 1 + idx : Nat) : Int)) (patchLeft xR B uPrev)
      let val : Bool := y ⟨idx, h⟩ ^^ evol mask (B + 1 + idx) 0
      fun j => if j.1 == idx then val else uPrev j
    else uPrev

private theorem temporalInvAux_stable (xR : Int → Bool) (B m : Nat) (y : Fin m → Bool)
    (idx : Nat) (j : Fin m) (hj : j.1 < idx) :
    temporalInvAux xR B m y (idx + 1) j = temporalInvAux xR B m y idx j := by
  conv => lhs; unfold temporalInvAux
  dsimp only
  split
  · have hne : (j.1 == idx) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  · rfl

private theorem temporalInvAux_le_eq (xR : Int → Bool) (B m : Nat) (y : Fin m → Bool)
    (n1 n2 : Nat) (h12 : n1 ≤ n2) (j : Fin m) (hj : j.1 < n1) :
    temporalInvAux xR B m y n2 j = temporalInvAux xR B m y n1 j := by
  induction n2 with
  | zero => omega
  | succ r ih =>
    by_cases heq : n1 = r + 1
    · subst heq; rfl
    · rw [temporalInvAux_stable xR B m y r j (by omega)]
      exact ih (by omega)

/-- Exact sum of `f : (Fin m → Bool) → Int` over all `2^m` Boolean vectors. -/
def sumVec : (m : Nat) → ((Fin m → Bool) → Int) → Int
  | 0, f => f (fun j => Fin.elim0 j)
  | m + 1, f =>
    sumVec m (fun v => f (Fin.cases false v)) +
    sumVec m (fun v => f (Fin.cases true v))

private theorem sumVec_const (m : Nat) (c : Int) :
    sumVec m (fun _ => c) = (2 ^ m : Int) * c := by
  induction m with
  | zero => simp [sumVec]
  | succ m ih => simp only [sumVec, ih, Int.pow_succ]; grind

private theorem sumVec_add (m : Nat) (f g : (Fin m → Bool) → Int) :
    sumVec m (fun v => f v + g v) = sumVec m f + sumVec m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumVec, ih]; omega

private theorem sumVec_mul_left (m : Nat) (c : Int) (f : (Fin m → Bool) → Int) :
    sumVec m (fun v => c * f v) = c * sumVec m f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumVec, ih]; grind

private def signSum : (m : Nat) → (Fin m → Bool) → Int
  | 0, _ => 0
  | m + 1, v => (if v 0 then -1 else 1) + signSum m (fun j => v j.succ)

private theorem sumVec_signSum_moments (m : Nat) :
    sumVec m (fun v => signSum m v) = 0 ∧
    sumVec m (fun v => signSum m v * signSum m v) = (2 ^ m : Int) * (m : Int) := by
  induction m with
  | zero => simp [sumVec, signSum]
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hF : ∀ v : Fin m → Bool, signSum (m + 1) (Fin.cases false v) = 1 + signSum m v := by
      intro v; simp [signSum]
    have hT : ∀ v : Fin m → Bool, signSum (m + 1) (Fin.cases true v) = -1 + signSum m v := by
      intro v; simp [signSum]
    constructor
    · simp only [sumVec, hF, hT, sumVec_add, sumVec_const, ih1]; grind
    · have hsqF : ∀ v : Fin m → Bool,
          signSum (m + 1) (Fin.cases false v) * signSum (m + 1) (Fin.cases false v) =
          1 + (2 * signSum m v + signSum m v * signSum m v) := by
        intro v; rw [hF]; grind
      have hsqT : ∀ v : Fin m → Bool,
          signSum (m + 1) (Fin.cases true v) * signSum (m + 1) (Fin.cases true v) =
          1 + (-2 * signSum m v + signSum m v * signSum m v) := by
        intro v; rw [hT]; grind
      simp only [sumVec, hsqF, hsqT, sumVec_add, sumVec_mul_left, sumVec_const, ih1, ih2, Int.pow_succ]
      push_cast; grind

private def vecToNat : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, v => (if v 0 then 1 else 0) + 2 * vecToNat m (fun j => v j.succ)

private def natToVec : (m : Nat) → Nat → (Fin m → Bool)
  | 0, _ => fun j => Fin.elim0 j
  | m + 1, n => Fin.cases (n % 2 == 1) (natToVec m (n / 2))

private theorem vecToNat_lt (m : Nat) (v : Fin m → Bool) : vecToNat m v < 2 ^ m := by
  induction m with
  | zero => simp [vecToNat]
  | succ m ih =>
    simp only [vecToNat, Nat.pow_succ]
    have h := ih (fun j => v j.succ)
    cases v 0 <;> simp <;> omega

private theorem natToVec_vecToNat (m : Nat) (v : Fin m → Bool) :
    natToVec m (vecToNat m v) = v := by
  induction m with
  | zero => funext j; exact Fin.elim0 j
  | succ m ih =>
    funext j
    refine Fin.cases ?_ ?_ j
    · simp only [vecToNat, natToVec, Fin.cases_zero]
      cases v 0 <;> simp
    · intro j'
      simp only [vecToNat, natToVec, Fin.cases_succ]
      have hdiv : ((if v 0 then 1 else 0) + 2 * vecToNat m (fun i => v i.succ)) / 2 =
          vecToNat m (fun i => v i.succ) := by
        cases v 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (fun i => v i.succ)) j'

private theorem vecToNat_natToVec (m : Nat) (n : Nat) (hn : n < 2 ^ m) :
    vecToNat m (natToVec m n) = n := by
  induction m generalizing n with
  | zero => simp at hn; simp [vecToNat, hn]
  | succ m ih =>
    simp only [vecToNat, natToVec, Fin.cases_zero, Fin.cases_succ]
    have hlt : n / 2 < 2 ^ m := by rw [Nat.pow_succ] at hn; omega
    rw [ih (n / 2) hlt]
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with hm | hm <;> simp [hm] <;> omega

/-- Exact sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

private theorem sumFin_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; omega

private theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih]; grind

private theorem sumFin_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

private theorem sumFin_const (n : Nat) (c : Int) : sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih]; push_cast; grind

private theorem sumFin_split_parity (n : Nat) (f : Nat → Int) :
    sumFin (2 * n) f = sumFin n (fun k => f (2 * k)) + sumFin n (fun k => f (2 * k + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h1]
    simp only [sumFin, ih]
    omega

private theorem sumVec_eq_sumFin (m : Nat) (f : (Fin m → Bool) → Int) :
    sumVec m f = sumFin (2 ^ m) (fun n => f (natToVec m n)) := by
  induction m with
  | zero => simp only [sumVec, Nat.pow_zero, sumFin, Int.zero_add]; rfl
  | succ m ih =>
    simp only [sumVec, ih]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hpow, sumFin_split_parity]
    congr 1
    · apply sumFin_congr
      intro k _
      congr 1; funext j
      refine Fin.cases ?_ ?_ j
      · simp [natToVec]
      · intro j'; simp [natToVec]
    · apply sumFin_congr
      intro k _
      congr 1; funext j
      refine Fin.cases ?_ ?_ j
      · simp [natToVec]
      · intro j'
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [natToVec, hdiv]

private theorem sumFin_indicator (n k : Nat) (hk : k < n) (c : Int) :
    sumFin n (fun i => if i == k then c else 0) = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumFin]
    by_cases hkn : k = n
    · subst hkn
      have h0 : sumFin k (fun i => if i == k then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => (0 : Int)) (fun i hi => by simp [beq_false_of_ne (by omega : i ≠ k)])]
        exact sumFin_zero k
      rw [h0]; simp
    · rw [ih (by omega), beq_false_of_ne (by omega : n ≠ k)]; simp

private theorem sumFin_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumFin]; exact (sumFin_zero m).symm
  | succ n ih => simp only [sumFin, ih, ← sumFin_add]

private theorem sumFin_bij (n : Nat) (p q : Nat → Nat)
    (hp : ∀ i, i < n → p i < n) (hq : ∀ j, j < n → q j < n)
    (hpq : ∀ j, j < n → p (q j) = j) (hqp : ∀ i, i < n → q (p i) = i)
    (f : Nat → Int) :
    sumFin n (fun i => f (p i)) = sumFin n f := by
  have h1 : sumFin n (fun i => f (p i)) =
      sumFin n (fun i => sumFin n (fun j => if j == p i then f j else 0)) := by
    apply sumFin_congr
    intro i hi
    symm
    have h' : sumFin n (fun j => if j == p i then f j else 0) =
        sumFin n (fun j => if j == p i then f (p i) else 0) :=
      sumFin_congr (fun j _ => by
        by_cases hjeq : j = p i
        · subst hjeq; simp
        · simp [beq_false_of_ne hjeq])
    rw [h', sumFin_indicator n (p i) (hp i hi) (f (p i))]
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro j hj
  have h' : sumFin n (fun i => if j == p i then f j else 0) =
      sumFin n (fun i => if i == q j then f j else 0) :=
    sumFin_congr (fun i hi => by
      by_cases hcond : i = q j
      · subst hcond; rw [hpq j hj]; simp
      · have hne : j ≠ p i := by
          intro heq; apply hcond; rw [heq, hqp i hi]
        simp [beq_false_of_ne hcond, beq_false_of_ne hne])
  rw [h', sumFin_indicator n (q j) (hq j hj) (f j)]

private theorem sumVec_bij (m : Nat) (phi psi : (Fin m → Bool) → (Fin m → Bool))
    (h1 : ∀ y, phi (psi y) = y) (h2 : ∀ x, psi (phi x) = x)
    (f : (Fin m → Bool) → Int) :
    sumVec m (fun u => f (phi u)) = sumVec m f := by
  rw [sumVec_eq_sumFin, sumVec_eq_sumFin]
  have hbij := sumFin_bij (2 ^ m)
    (fun i => vecToNat m (phi (natToVec m i)))
    (fun j => vecToNat m (psi (natToVec m j)))
    (fun i _ => vecToNat_lt m _)
    (fun j _ => vecToNat_lt m _)
    (fun j hj => by rw [natToVec_vecToNat, h1, vecToNat_natToVec m j hj])
    (fun i hi => by rw [natToVec_vecToNat, h2, vecToNat_natToVec m i hi])
    (fun j => f (natToVec m j))
  rw [← hbij]
  apply sumFin_congr
  intro i _
  rw [natToVec_vecToNat]

/-- Sum of `(-1)^{evol x t 0}` over `0 <= t < T`. -/
def centerSignSum (x : Int → Bool) : Nat → Int
  | 0 => 0
  | T + 1 => centerSignSum x T + (if evol x T 0 then -1 else 1)

private theorem centerSignSum_abs_le (x : Int → Bool) (n : Nat) :
    (centerSignSum x n).natAbs ≤ n := by
  induction n with
  | zero => simp [centerSignSum]
  | succ n ih =>
    simp only [centerSignSum]
    cases evol x n 0 <;> simp <;> omega

private theorem centerSignSum_split (x : Int → Bool) (a b : Nat) :
    centerSignSum x (a + b) =
      centerSignSum x a + signSum b (fun j => evol x (a + j.1) 0) := by
  induction b generalizing a with
  | zero => simp [signSum]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + 1) + b := by omega
    rw [h1, ih (a + 1)]
    simp only [centerSignSum, signSum]
    have hcongr :
        signSum b (fun j => evol x (a + 1 + j.1) 0) =
        signSum b (fun j => evol x (a + (j.succ).1) 0) := by
      congr 1; funext j; congr 1; simp only [Fin.val_succ]; omega
    rw [hcongr]
    have h0 : a + (0 : Fin (b + 1)).1 = a := by simp
    have hev0 : evol x (a + (0 : Fin (b + 1)).1) 0 = evol x a 0 :=
      congrArg (fun k => evol x k 0) h0
    simp only [hev0]
    omega

/-- For every `B : Nat`, `T >= B + 1`, `m = T - (B + 1)`, and any right configuration
    `xR : Int → Bool` on `[-B, +inf)`:
    1. `temporalMap xR B m` has a two-sided inverse on `Fin m → Bool` (exact bijection).
    2. Exact variance over uniform `u : Fin m → Bool`:
       `sumVec m (fun u => S_T(u)^2) = 2^m * (S_head^2 + m)`.
    3. Sharp universal bound: `sumVec m (fun u => S_T(u)^2) <= 2^m * (T + B*(B + 1))`.
    4. Exact `B = 0` identity (including `singleSeed` on `[0, +inf)`):
       `sumVec (T - 1) (fun u => S_T(u)^2) = 2^(T - 1) * T`. -/
theorem left_halfline_temporal_equilibration_and_mse
    (xR : Int → Bool) (B T : Nat) (hT : B + 1 ≤ T) :
    let m := T - (B + 1)
    let S_head := centerSignSum xR (B + 1)
    (∃ inv : (Fin m → Bool) → (Fin m → Bool),
      (∀ y, temporalMap xR B m (inv y) = y) ∧
      (∀ u, inv (temporalMap xR B m u) = u)) ∧
    (sumVec m (fun u => centerSignSum (patchLeft xR B u) T * centerSignSum (patchLeft xR B u) T) =
      (2 ^ m : Int) * (S_head * S_head + (m : Int))) ∧
    (sumVec m (fun u => centerSignSum (patchLeft xR B u) T * centerSignSum (patchLeft xR B u) T) ≤
      (2 ^ m : Int) * ((T : Int) + (B : Int) * ((B : Int) + 1))) ∧
    (B = 0 →
      sumVec m (fun u => centerSignSum (patchLeft xR B u) T * centerSignSum (patchLeft xR B u) T) =
        (2 ^ m : Int) * (T : Int)) := by
  intro m S_head
  let inv : (Fin m → Bool) → (Fin m → Bool) := fun y => temporalInvAux xR B m y m
  have hright : ∀ y, temporalMap xR B m (inv y) = y := by
    intro y
    funext ⟨idx, hidx⟩
    simp only [temporalMap, inv]
    rw [evol_peel_left_edge]
    have hpatch_at :
        patchLeft xR B (temporalInvAux xR B m y m) (0 - ((B + 1 + idx : Nat) : Int)) =
        temporalInvAux xR B m y m ⟨idx, hidx⟩ := by
      simp only [patchLeft]
      have hcond : -(B + m : Int) ≤ 0 - ((B + 1 + idx : Nat) : Int) ∧
          0 - ((B + 1 + idx : Nat) : Int) ≤ -(B + 1 : Int) := by omega
      simp only [hcond, and_self, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hpatch_at]
    have hval_eq : temporalInvAux xR B m y m ⟨idx, hidx⟩ = temporalInvAux xR B m y (idx + 1) ⟨idx, hidx⟩ :=
      temporalInvAux_le_eq xR B m y (idx + 1) m (by omega) ⟨idx, hidx⟩ (by dsimp only; omega)
    rw [hval_eq]
    conv => lhs; arg 1; unfold temporalInvAux; simp only [hidx, dite_true, beq_self_eq_true, ↓reduceIte]
    have hmask_eq :
        evol (maskRightOf (-((B + 1 + idx : Nat) : Int)) (patchLeft xR B (temporalInvAux xR B m y idx))) (B + 1 + idx) 0 =
        evol (maskRightOf (0 - ((B + 1 + idx : Nat) : Int)) (patchLeft xR B (temporalInvAux xR B m y m))) (B + 1 + idx) 0 := by
      apply evol_window
      intro p _ _
      simp only [maskRightOf]
      have hcut : (0 - ((B + 1 + idx : Nat) : Int)) = -((B + 1 + idx : Nat) : Int) := by omega
      rw [hcut]
      by_cases hp : p ≤ -((B + 1 + idx : Nat) : Int)
      · simp only [hp, ↓reduceIte]
      · simp only [hp, ↓reduceIte, patchLeft]
        by_cases hcond : -(B + m : Int) ≤ p ∧ p ≤ -(B + 1 : Int)
        · simp only [hcond, and_self, dite_true]
          symm
          exact temporalInvAux_le_eq xR B m y idx m (by omega)
            ⟨(-(B + 1 : Int) - p).toNat, by omega⟩ (by dsimp only; omega)
        · simp only [hcond, dite_false]
    rw [hmask_eq]
    cases y ⟨idx, hidx⟩ <;>
      cases evol (maskRightOf (0 - ((B + 1 + idx : Nat) : Int))
        (patchLeft xR B (temporalInvAux xR B m y m))) (B + 1 + idx) 0 <;> rfl
  have hleft : ∀ u, inv (temporalMap xR B m u) = u := by
    intro u
    suffices h : ∀ n, n ≤ m → ∀ j : Fin m, j.1 < n →
        temporalInvAux xR B m (temporalMap xR B m u) n j = u j by
      funext j
      exact h m (Nat.le_refl m) j j.2
    intro n
    induction n with
    | zero => intro _ j hj; omega
    | succ idx ih =>
      intro hidx_le j hj
      by_cases hj_lt : j.1 < idx
      · rw [temporalInvAux_stable xR B m _ idx j hj_lt]
        exact ih (by omega) j hj_lt
      · have hjeq : j.1 = idx := by omega
        have hidx_lt : idx < m := by omega
        unfold temporalInvAux
        simp only [hidx_lt, dite_true, hjeq, beq_self_eq_true, ↓reduceIte]
        simp only [temporalMap]
        rw [evol_peel_left_edge]
        have hpatch_at :
            patchLeft xR B u (0 - ((B + 1 + idx : Nat) : Int)) = u j := by
          simp only [patchLeft]
          have hcond : -(B + m : Int) ≤ 0 - ((B + 1 + idx : Nat) : Int) ∧
              0 - ((B + 1 + idx : Nat) : Int) ≤ -(B + 1 : Int) := by omega
          simp only [hcond, and_self, dite_true]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [hpatch_at]
        have hmask_eq :
            evol (maskRightOf (0 - ((B + 1 + idx : Nat) : Int)) (patchLeft xR B u)) (B + 1 + idx) 0 =
            evol (maskRightOf (-((B + 1 + idx : Nat) : Int))
              (patchLeft xR B (temporalInvAux xR B m (temporalMap xR B m u) idx))) (B + 1 + idx) 0 := by
          apply evol_window
          intro p _ _
          simp only [maskRightOf]
          have hcut : (0 - ((B + 1 + idx : Nat) : Int)) = -((B + 1 + idx : Nat) : Int) := by omega
          rw [hcut]
          by_cases hp : p ≤ -((B + 1 + idx : Nat) : Int)
          · simp only [hp, ↓reduceIte]
          · simp only [hp, ↓reduceIte, patchLeft]
            by_cases hcond : -(B + m : Int) ≤ p ∧ p ≤ -(B + 1 : Int)
            · simp only [hcond, and_self, dite_true]
              symm
              exact ih (by omega) ⟨(-(B + 1 : Int) - p).toNat, by omega⟩ (by dsimp only; omega)
            · simp only [hcond, dite_false]
        rw [hmask_eq]
        cases u j <;>
          cases evol (maskRightOf (-((B + 1 + idx : Nat) : Int))
            (patchLeft xR B (temporalInvAux xR B m (temporalMap xR B m u) idx))) (B + 1 + idx) 0 <;> rfl
  have hhead_eq : ∀ u : Fin m → Bool, centerSignSum (patchLeft xR B u) (B + 1) = S_head := by
    intro u
    suffices h : ∀ k, k ≤ B + 1 → centerSignSum (patchLeft xR B u) k = centerSignSum xR k from
      h (B + 1) (Nat.le_refl _)
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [centerSignSum]
      rw [ih (by omega)]
      have hev : evol (patchLeft xR B u) k 0 = evol xR k 0 :=
        (evol_window (fun p hp1 _ => by
          simp only [patchLeft]
          have hnot : ¬ (-(B + m : Int) ≤ p ∧ p ≤ -(B + 1 : Int)) := by omega
          simp only [hnot, dite_false])).symm
      rw [hev]
  have hvar :
      sumVec m (fun u => centerSignSum (patchLeft xR B u) T * centerSignSum (patchLeft xR B u) T) =
      (2 ^ m : Int) * (S_head * S_head + (m : Int)) := by
    have hT_eq : T = (B + 1) + m := by omega
    have hsplit : ∀ u : Fin m → Bool,
        centerSignSum (patchLeft xR B u) T = S_head + signSum m (temporalMap xR B m u) := by
      intro u
      rw [hT_eq, centerSignSum_split, hhead_eq u]
      rfl
    let gFn : (Fin m → Bool) → Int := fun v => (S_head + signSum m v) * (S_head + signSum m v)
    have hexp :
        sumVec m (fun u => centerSignSum (patchLeft xR B u) T * centerSignSum (patchLeft xR B u) T) =
        sumVec m (fun u => gFn (temporalMap xR B m u)) := by
      congr 1; funext u; rw [hsplit u]
    rw [hexp, sumVec_bij m (temporalMap xR B m) inv hright hleft gFn]
    dsimp only [gFn]
    have hsq : ∀ v : Fin m → Bool,
        (S_head + signSum m v) * (S_head + signSum m v) =
        S_head * S_head + (2 * S_head * signSum m v + signSum m v * signSum m v) := by
      intro v; grind
    simp only [hsq, sumVec_add, sumVec_mul_left, sumVec_const]
    have ⟨hm1, hm2⟩ := sumVec_signSum_moments m
    rw [hm1, hm2]
    grind
  refine ⟨⟨inv, hright, hleft⟩, hvar, ?_, ?_⟩
  · rw [hvar]
    have hhead_le : (S_head.natAbs : Int) ≤ (B + 1 : Int) := by
      have h := centerSignSum_abs_le xR (B + 1)
      omega
    have hsq_le : S_head * S_head ≤ ((B : Int) + 1) * ((B : Int) + 1) := by
      have habs : S_head * S_head = (S_head.natAbs : Int) * (S_head.natAbs : Int) := by
        cases Int.le_total 0 S_head with
        | inl h => have : (S_head.natAbs : Int) = S_head := by omega
                   rw [this]
        | inr h => have : (S_head.natAbs : Int) = -S_head := by omega
                   rw [this]; grind
      rw [habs]
      exact Int.mul_le_mul hhead_le hhead_le (Int.natCast_nonneg _) (by omega)
    have hpow_nn : (0 : Int) ≤ (2 ^ m : Int) := Int.pow_nonneg (by omega)
    have hinner : S_head * S_head + (m : Int) ≤ (T : Int) + (B : Int) * ((B : Int) + 1) := by
      have hTm : (m : Int) = (T : Int) - ((B : Int) + 1) := by omega
      grind
    exact Int.mul_le_mul_of_nonneg_left hinner hpow_nn
  · intro hB0
    subst hB0
    rw [hvar]
    have hS0 : S_head * S_head = 1 := by
      simp only [S_head, centerSignSum, Int.zero_add]
      cases evol xR 0 0 <;> rfl
    rw [hS0]
    have hTm : 1 + (m : Int) = (T : Int) := by omega
    rw [hTm]

/-! ### 7. Rule 30 `K = 1` Doob-Telescoping `L^2` Time-Average Bound on `Rule30Realization.evol` -/

private theorem doob_martingale_pythagoras
    (N L : Nat) (w : Nat → Int) (F : Nat → Nat → Nat)
    (hF_mono : ∀ n1 n2, n1 ≤ n2 → ∀ i j, i < N → j < N → F n2 i = F n2 j → F n1 i = F n1 j)
    (M : Nat → Nat → Int)
    (hM_adapt : ∀ t, t < L → ∀ i j, i < N → j < N → F (t + 1) i = F (t + 1) j → M t i = M t j)
    (hM_zero : ∀ t, t < L → ∀ c : Nat, sumFin N (fun i => if F t i == c then w i * M t i else 0) = 0) :
    sumFin N (fun i => w i * (sumFin L (fun t => M t i) * sumFin L (fun t => M t i))) =
      sumFin L (fun t => sumFin N (fun i => w i * (M t i * M t i))) := by
  have hortho : ∀ s t, s < t → t < L → sumFin N (fun i => w i * M s i * M t i) = 0 := by
    intro s t hst htL
    suffices h : ∀ cap, (∀ i, i < N → F t i < cap) →
        sumFin N (fun i => w i * M s i * M t i) = 0 by
      have hex : ∃ cap, ∀ i, i < N → F t i < cap := by
        clear hF_mono hM_adapt hM_zero hst htL h
        induction N with
        | zero => exact ⟨0, fun _ hi => by omega⟩
        | succ n ih =>
          rcases ih with ⟨cap, hcap⟩
          exact ⟨max cap (F t n + 1), fun i hi => by
            by_cases hin : i < n
            · exact Nat.lt_of_lt_of_le (hcap i hin) (Nat.le_max_left _ _)
            · have : i = n := by omega
              subst this
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩
      rcases hex with ⟨cap, hcap⟩
      exact h cap hcap
    intro cap hcap
    have hexpand :
        sumFin N (fun i => w i * M s i * M t i) =
        sumFin N (fun i => sumFin cap (fun c => if F t i == c then w i * M s i * M t i else 0)) := by
      apply sumFin_congr
      intro i hi
      have h' : sumFin cap (fun c => if F t i == c then w i * M s i * M t i else 0) =
          sumFin cap (fun c => if c == F t i then w i * M s i * M t i else 0) :=
        sumFin_congr (fun c _ => by
          by_cases hpc : F t i = c
          · subst hpc; simp
          · simp [beq_false_of_ne hpc, beq_false_of_ne (Ne.symm hpc)])
      rw [h', sumFin_indicator cap (F t i) (hcap i hi)]
    rw [hexpand, sumFin_swap]
    have hcell0 : ∀ c, c < cap →
        sumFin N (fun i => if F t i == c then w i * M s i * M t i else 0) = 0 := by
      intro c _
      by_cases hex : ∃ i0, i0 < N ∧ F t i0 = c
      · rcases hex with ⟨i0, hi0, hpi0⟩
        have hpull :
            sumFin N (fun i => if F t i == c then w i * M s i * M t i else 0) =
            M s i0 * sumFin N (fun i => if F t i == c then w i * M t i else 0) := by
          rw [← sumFin_mul_left]
          apply sumFin_congr
          intro i hi
          by_cases hpi : F t i = c
          · have hMs : M s i = M s i0 :=
              hM_adapt s (by omega) i i0 hi hi0 (hF_mono (s + 1) t (by omega) i i0 hi hi0 (by rw [hpi, hpi0]))
            rw [hpi, beq_self_eq_true, hMs]; simp only [↓reduceIte]; grind
          · rw [beq_false_of_ne hpi]; simp
        rw [hpull, hM_zero t htL c, Int.mul_zero]
      · rw [sumFin_congr (g := fun _ => (0 : Int)) (fun i hi => by
          have hne : F t i ≠ c := fun h => hex ⟨i, hi, h⟩
          simp [beq_false_of_ne hne])]
        exact sumFin_zero N
    rw [sumFin_congr (g := fun _ => (0 : Int)) hcell0]
    exact sumFin_zero cap
  suffices hpyth : ∀ k, k ≤ L →
      sumFin N (fun i => w i * (sumFin k (fun t => M t i) * sumFin k (fun t => M t i))) =
      sumFin k (fun t => sumFin N (fun i => w i * (M t i * M t i))) from
    hpyth L (Nat.le_refl L)
  intro k
  induction k with
  | zero => intro _; simp only [sumFin, Int.mul_zero]; exact sumFin_zero N
  | succ k ih =>
    intro hkL
    have hexpand :
        sumFin N (fun i => w i * (sumFin (k + 1) (fun t => M t i) * sumFin (k + 1) (fun t => M t i))) =
        sumFin N (fun i =>
          (w i * (sumFin k (fun t => M t i) * sumFin k (fun t => M t i)) +
           w i * (M k i * M k i)) +
          2 * (w i * sumFin k (fun t => M t i) * M k i)) := by
      apply sumFin_congr; intro i _; simp only [sumFin]; grind
    rw [hexpand, sumFin_add, sumFin_add, ih (by omega)]
    have hcross : sumFin N (fun i => 2 * (w i * sumFin k (fun t => M t i) * M k i)) = 0 := by
      rw [sumFin_mul_left]
      have hdist : sumFin N (fun i => w i * sumFin k (fun t => M t i) * M k i) =
          sumFin N (fun i => sumFin k (fun t => w i * M t i * M k i)) := by
        apply sumFin_congr
        intro i _
        suffices hgen : ∀ m, w i * sumFin m (fun t => M t i) * M k i =
            sumFin m (fun t => w i * M t i * M k i) from hgen k
        intro m
        induction m with
        | zero => simp [sumFin]
        | succ m ihm => simp only [sumFin, ← ihm]; grind
      rw [hdist, sumFin_swap]
      rw [sumFin_congr (fun t ht => hortho t k ht (by omega)), sumFin_zero k, Int.mul_zero]
    rw [hcross, Int.add_zero]
    simp only [sumFin]

private theorem l2_triangle_sq
    (N : Nat) (w : Nat → Int) (hw : ∀ i, i < N → 0 ≤ w i)
    (A B : Nat → Int) (VA VB : Int)
    (hVA : sumFin N (fun i => w i * (A i * A i)) ≤ VA)
    (hVB : sumFin N (fun i => w i * (B i * B i)) ≤ VB)
    (hVA0 : 0 ≤ VA) (_hVB0 : 0 ≤ VB) :
    let S2 := sumFin N (fun i => w i * ((A i + B i) * (A i + B i)))
    (S2 ≤ VA + VB) ∨ ((S2 - VA - VB) * (S2 - VA - VB) ≤ 4 * VA * VB) := by
  intro S2
  let AB := sumFin N (fun i => w i * A i * B i)
  let AA := sumFin N (fun i => w i * (A i * A i))
  let BB := sumFin N (fun i => w i * (B i * B i))
  have hquad : ∀ x y : Int, 0 ≤ x * x * AA - 2 * x * y * AB + y * y * BB := by
    intro x y
    have hsum_nn : ∀ n, (∀ i, i < n → 0 ≤ w i) →
        0 ≤ sumFin n (fun i => w i * ((x * A i - y * B i) * (x * A i - y * B i))) := by
      intro n
      induction n with
      | zero => intro _; simp [sumFin]
      | succ n ihn =>
        intro hwn; simp only [sumFin]
        have h1 := ihn (fun i hi => hwn i (by omega))
        have h2 := Int.mul_nonneg (hwn n (by omega)) (int_sq_nonneg (x * A n - y * B n))
        omega
    have hexp :
        sumFin N (fun i => w i * ((x * A i - y * B i) * (x * A i - y * B i))) =
        x * x * AA - 2 * x * y * AB + y * y * BB := by
      dsimp only [AA, AB, BB]
      clear hsum_nn hw hVA hVB hVA0
      induction N with
      | zero => simp [sumFin]
      | succ n ihn => simp only [sumFin, ihn]; grind
    rw [← hexp]; exact hsum_nn N hw
  have hAAnn : 0 ≤ AA := by have h := hquad 1 0; grind
  have hBBnn : 0 ≤ BB := by have h := hquad 0 1; grind
  have hcs : AB * AB ≤ AA * BB := by
    by_cases hAA0 : AA = 0
    · have h1 := hquad (BB + 1) 1
      have h2 := hquad (-(BB + 1)) 1
      rw [hAA0] at h1 h2
      have hAB0 : AB = 0 := by
        by_cases hpos : AB > 0
        · have : 2 * (BB + 1) * AB ≤ BB := by grind
          have : 2 * (BB + 1) * 1 ≤ 2 * (BB + 1) * AB := Int.mul_le_mul_of_nonneg_left hpos (by omega)
          omega
        · by_cases hneg : AB < 0
          · have : 2 * (BB + 1) * (-AB) ≤ BB := by grind
            have : 2 * (BB + 1) * 1 ≤ 2 * (BB + 1) * (-AB) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
          · omega
      rw [hAB0, hAA0]; simp
    · have hAApos : 0 < AA := by omega
      have hdisc := hquad AB AA
      have hfac : AB * AB * AA - 2 * AB * AA * AB + AA * AA * BB = AA * (AA * BB - AB * AB) := by grind
      rw [hfac] at hdisc
      have hdiff_nn : 0 ≤ AA * BB - AB * AB := by
        cases Int.le_total 0 (AA * BB - AB * AB) with
        | inl hge => exact hge
        | inr hle =>
          by_cases h0 : AA * BB - AB * AB = 0
          · omega
          · have hmul_neg : AA * (AA * BB - AB * AB) < 0 := by
              have : 0 < AA * (-(AA * BB - AB * AB)) := Int.mul_pos hAApos (by omega)
              grind
            omega
      omega
  have hS2_eq : S2 = AA + 2 * AB + BB := by
    dsimp only [S2, AA, AB, BB]
    clear hVA hVB hVA0 hcs hw hquad hAAnn hBBnn
    induction N with
    | zero => simp [sumFin]
    | succ n ihn => simp only [sumFin, ihn]; grind
  by_cases hle : S2 ≤ VA + VB
  · exact Or.inl hle
  · right
    have hAB_le_V : AB * AB ≤ VA * VB :=
      Int.le_trans hcs (Int.mul_le_mul hVA hVB hBBnn hVA0)
    have hdiff_pos : 0 < S2 - VA - VB := by omega
    have hdiff_le : S2 - VA - VB ≤ 2 * AB := by omega
    have hsq : (S2 - VA - VB) * (S2 - VA - VB) ≤ (2 * AB) * (2 * AB) :=
      Int.mul_le_mul hdiff_le hdiff_le (by omega) (by omega)
    have h4 : (2 * AB) * (2 * AB) = 4 * (AB * AB) := by grind
    have h4v : 4 * (AB * AB) ≤ 4 * VA * VB := by grind
    omega

/-- Exact unnormalized i.i.d. Bernoulli(`P/D`) weight of an `L`-bit integer `n`. -/
def bernNatWt (P D : Int) : Nat → Nat → Int
  | 0, _ => 1
  | L + 1, n => (if n % 2 = 1 then P else D - P) * bernNatWt P D L (n / 2)

private theorem bernNatWt_nonneg {P D : Int} (hP0 : 0 ≤ P) (hPD : P ≤ D) (L n : Nat) :
    0 ≤ bernNatWt P D L n := by
  induction L generalizing n with
  | zero => simp [bernNatWt]
  | succ L ih =>
    simp only [bernNatWt]
    have hbit : 0 ≤ (if n % 2 = 1 then P else D - P) := by split <;> omega
    exact Int.mul_nonneg hbit (ih (n / 2))

private theorem bernNatWt_sum (P D : Int) (L : Nat) :
    sumFin (2 ^ L) (fun n => bernNatWt P D L n) = D ^ L := by
  induction L with
  | zero => simp [sumFin, bernNatWt]
  | succ L ih =>
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
    rw [hpow, sumFin_split_parity]
    have h0 : sumFin (2 ^ L) (fun k => bernNatWt P D (L + 1) (2 * k)) =
        (D - P) * sumFin (2 ^ L) (fun k => bernNatWt P D L k) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro k _
      simp [bernNatWt, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]
    have h1 : sumFin (2 ^ L) (fun k => bernNatWt P D (L + 1) (2 * k + 1)) =
        P * sumFin (2 ^ L) (fun k => bernNatWt P D L k) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro k _
      simp [bernNatWt, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rw [h0, h1, ih, Int.pow_succ]
    grind

private theorem bernNatWt_split (P D : Int) (k L n : Nat) (hk : k ≤ L) :
    bernNatWt P D L n = bernNatWt P D k n * bernNatWt P D (L - k) (n / 2 ^ k) := by
  induction k generalizing L n with
  | zero => simp [bernNatWt]
  | succ k ih =>
    cases L with
    | zero => omega
    | succ L =>
      simp only [bernNatWt, Nat.succ_sub_succ_eq_sub]
      rw [ih L (n / 2) (by omega)]
      have hdiv : n / 2 / 2 ^ k = n / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hdiv]
      grind

private theorem sumFin_split_pow2 (k m : Nat) (f : Nat → Int) :
    sumFin (2 ^ (k + m)) f = sumFin (2 ^ m) (fun q => sumFin (2 ^ k) (fun r => f (r + q * 2 ^ k))) := by
  induction m generalizing f with
  | zero => simp [sumFin]
  | succ m ih =>
    have h1 : 2 ^ (k + (m + 1)) = 2 * 2 ^ (k + m) := by
      rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.pow_succ]; omega
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    -- Split by top bit: sumFin (A + A) f = sumFin A f + sumFin A (fun i => f (i + A))
    have hshift : ∀ (A : Nat) (g : Nat → Int),
        sumFin (A + A) g = sumFin A g + sumFin A (fun i => g (i + A)) := by
      intro A g
      suffices hs : ∀ B, sumFin (A + B) g = sumFin A g + sumFin B (fun i => g (i + A)) from hs A
      intro B
      induction B with
      | zero => simp [sumFin]
      | succ B ihB =>
        rw [show A + (B + 1) = (A + B) + 1 by omega]
        simp only [sumFin, ihB]
        have harg : B + A = A + B := by omega
        rw [harg]; omega
    have hL : 2 ^ (k + (m + 1)) = 2 ^ (k + m) + 2 ^ (k + m) := by omega
    have hR : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by omega
    rw [hL, hshift (2 ^ (k + m)) f, ih, ih]
    rw [hR, hshift (2 ^ m) (fun q => sumFin (2 ^ k) (fun r => f (r + q * 2 ^ k)))]
    congr 1
    apply sumFin_congr
    intro q _
    apply sumFin_congr
    intro r _
    congr 1
    have hmul : (q + 2 ^ m) * 2 ^ k = q * 2 ^ k + 2 ^ (k + m) := by
      rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ m)]
    omega

/-- Configuration encoded by a `(2*T - 1)`-bit integer `n`, placing bit `k` at site `k - (T - 1)`. -/
def coneCfg (T n : Nat) (p : Int) : Bool :=
  if -(T - 1 : Int) ≤ p ∧ p ≤ (T - 1 : Int) then
    n.testBit (p + (T - 1 : Int)).toNat
  else false

/-- Direct instantiation of right-to-left Doob martingale-difference orthogonality on
    `Rule30Realization.evol` under i.i.d. Bernoulli(`P / D`) for every `T >= 1` and `0 < P < D`:
    letting `S2` be the unnormalized second moment of `D * centerSignSum (coneCfg T n) T` over
    all `2^(2*T - 1)` cone assignments, `V_M = D^(2*T - 1) * T * 4 * P * (D - P)`, and
    `V_R = D^(2*T - 1) * T * T * (D - 2 * P)^2`:
      `S2 <= V_M + V_R \/ (S2 - V_M - V_R)^2 <= 4 * V_M * V_R`. -/
theorem bernoulli_doob_k1_time_average_l2_bound
    (P D : Int) (hP0 : 0 < P) (hPD : P < D) (T : Nat) (hT : T ≥ 1) :
    let L := 2 * T - 1
    let N := 2 ^ L
    let w (n : Nat) : Int := bernNatWt P D L n
    let S2 := sumFin N (fun n => w n * ((D * centerSignSum (coneCfg T n) T) * (D * centerSignSum (coneCfg T n) T)))
    let VM := D ^ L * (T : Int) * (4 * P * (D - P))
    let VR := D ^ L * ((T : Int) * (T : Int)) * ((D - 2 * P) * (D - 2 * P))
    (S2 ≤ VM + VR) ∨ ((S2 - VM - VR) * (S2 - VM - VR) ≤ 4 * VM * VR) := by
  intro L N w S2 VM VR
  let F (m n : Nat) : Nat := n / 2 ^ (T - m)
  let Y (t n : Nat) : Int := if evol (coneCfg T n) t 0 then -1 else 1
  let H (t n : Nat) : Int :=
    if evol (maskRightOf (-(t : Int)) (coneCfg T n)) t 0 then -1 else 1
  let R (t n : Nat) : Int := (D - 2 * P) * H t n
  let M (t n : Nat) : Int := D * Y t n - R t n
  have hF_mono : ∀ n1 n2, n1 ≤ n2 → ∀ i j, i < N → j < N → F n2 i = F n2 j → F n1 i = F n1 j := by
    intro n1 n2 h12 i j _ _ heq
    dsimp only [F] at heq ⊢
    have hsub : T - n1 = (T - n2) + ((T - n1) - (T - n2)) := by omega
    rw [hsub, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq]
  have htest_of_div : ∀ (k i j : Nat), i / 2 ^ k = j / 2 ^ k →
      ∀ b, k ≤ b → i.testBit b = j.testBit b := by
    intro k i j hdiv b hb
    have hshift : b = (b - k) + k := by omega
    rw [hshift, Nat.testBit_add, Nat.testBit_add, hdiv]
  have hH_dep : ∀ t, t < T → ∀ i j, F t i = F t j → H t i = H t j := by
    intro t ht i j hFij
    dsimp only [H]
    have hev : evol (maskRightOf (-(t : Int)) (coneCfg T i)) t 0 =
        evol (maskRightOf (-(t : Int)) (coneCfg T j)) t 0 := by
      apply evol_window
      intro p hp1 _
      simp only [maskRightOf]
      by_cases hp : p ≤ -(t : Int)
      · simp only [hp, ↓reduceIte]
      · simp only [hp, ↓reduceIte, coneCfg]
        by_cases hcond : -(T - 1 : Int) ≤ p ∧ p ≤ (T - 1 : Int)
        · simp only [hcond, and_self, ↓reduceIte]
          have hto : ((p + (T - 1 : Int)).toNat : Int) = p + (T - 1 : Int) := Int.toNat_of_nonneg (by omega)
          exact htest_of_div (T - t) i j hFij (p + (T - 1 : Int)).toNat (by omega)
        · simp only [hcond, ↓reduceIte]
    rw [hev]
  have hM_adapt : ∀ t, t < T → ∀ i j, i < N → j < N → F (t + 1) i = F (t + 1) j → M t i = M t j := by
    intro t ht i j _ _ hFij
    have hYeq : Y t i = Y t j := by
      dsimp only [Y]
      have hev : evol (coneCfg T i) t 0 = evol (coneCfg T j) t 0 := by
        apply evol_window
        intro p hp1 hp2
        simp only [coneCfg]
        have hcond : -(T - 1 : Int) ≤ p ∧ p ≤ (T - 1 : Int) := by omega
        simp only [hcond, and_self, ↓reduceIte]
        have hto : ((p + (T - 1 : Int)).toNat : Int) = p + (T - 1 : Int) := Int.toNat_of_nonneg (by omega)
        exact htest_of_div (T - (t + 1)) i j hFij (p + (T - 1 : Int)).toNat (by omega)
      rw [hev]
    have hFprev : F t i = F t j := hF_mono t (t + 1) (Nat.le_succ t) i j (by omega) (by omega) hFij
    have hHeq : H t i = H t j := hH_dep t ht i j hFprev
    dsimp only [M, R]
    rw [hYeq, hHeq]
  -- Exact expression for M t n in terms of bit (T - 1 - t) and H t n
  have hY_factor : ∀ t, t < T → ∀ n,
      Y t n = (if n.testBit (T - 1 - t) then -1 else 1) * H t n := by
    intro t ht n
    dsimp only [Y, H]
    rw [evol_peel_left_edge (coneCfg T n) t 0]
    have hbit : coneCfg T n (0 - (t : Int)) = n.testBit (T - 1 - t) := by
      simp only [coneCfg]
      have hcond : -(T - 1 : Int) ≤ 0 - (t : Int) ∧ 0 - (t : Int) ≤ (T - 1 : Int) := by omega
      simp only [hcond, and_self, ↓reduceIte]
      congr 1; omega
    have hcut : (0 - (t : Int)) = -(t : Int) := by omega
    rw [hbit, hcut]
    cases n.testBit (T - 1 - t) <;>
      cases evol (maskRightOf (-(t : Int)) (coneCfg T n)) t 0 <;> rfl
  -- Martingale zero conditional mean and exact variance E[M_t^2] = D^L * 4 * P * (D - P)
  have hM_zero : ∀ t, t < T → ∀ c : Nat,
      sumFin N (fun i => if F t i == c then w i * M t i else 0) = 0 := by
    intro t ht c
    let k := T - 1 - t
    have hL_split : L = (k + 1) + (L - (k + 1)) := by omega
    have hN_eq : N = 2 ^ ((k + 1) + (L - (k + 1))) := by dsimp only [N]; rw [← hL_split]
    rw [hN_eq, sumFin_split_pow2 (k + 1) (L - (k + 1))]
    have houter : ∀ q, q < 2 ^ (L - (k + 1)) →
        sumFin (2 ^ (k + 1)) (fun r =>
          if F t (r + q * 2 ^ (k + 1)) == c then w (r + q * 2 ^ (k + 1)) * M t (r + q * 2 ^ (k + 1)) else 0) = 0 := by
      intro q _
      have hFval : ∀ r, r < 2 ^ (k + 1) → F t (r + q * 2 ^ (k + 1)) = q := by
        intro r hr
        dsimp only [F]
        have hk1 : T - t = k + 1 := by omega
        rw [hk1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hr, Nat.zero_add]
      by_cases hqc : q = c
      · subst hqc
        have hstep : ∀ (A : Nat) (g : Nat → Int),
            sumFin (A + A) g = sumFin A (fun r => g r + g (r + A)) := by
          intro A g
          suffices hs : ∀ B, sumFin (A + B) g = sumFin A g + sumFin B (fun r => g (r + A)) by
            rw [hs A, ← sumFin_add]
          intro B
          induction B with
          | zero => simp [sumFin]
          | succ B ihB =>
            rw [show A + (B + 1) = (A + B) + 1 by omega]
            simp only [sumFin, ihB]
            rw [show B + A = A + B by omega]; omega
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        conv => lhs; arg 1; rw [h2k]
        rw [hstep (2 ^ k)]
        have hpair0 : ∀ r, r < 2 ^ k →
            (if F t (r + q * 2 ^ (k + 1)) == q then w (r + q * 2 ^ (k + 1)) * M t (r + q * 2 ^ (k + 1)) else 0) +
            (if F t ((r + 2 ^ k) + q * 2 ^ (k + 1)) == q then
              w ((r + 2 ^ k) + q * 2 ^ (k + 1)) * M t ((r + 2 ^ k) + q * 2 ^ (k + 1)) else 0) = 0 := by
          intro r hr
          have hr1 : r < 2 ^ (k + 1) := by rw [h2k]; omega
          have hr2 : r + 2 ^ k < 2 ^ (k + 1) := by rw [h2k]; omega
          rw [hFval r hr1, hFval (r + 2 ^ k) hr2, beq_self_eq_true]
          simp only [↓reduceIte]
          let n0 := r + q * 2 ^ (k + 1)
          let n1 := (r + 2 ^ k) + q * 2 ^ (k + 1)
          have hH01 : H t n1 = H t n0 := hH_dep t ht n1 n0 (by rw [hFval (r + 2 ^ k) hr2, hFval r hr1])
          have hb0 : n0.testBit k = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
            have hdiv : n0 / 2 ^ k = 2 * q := by
              dsimp only [n0]
              have hqpow : q * 2 ^ (k + 1) = (2 * q) * 2 ^ k := by rw [Nat.pow_succ]; grind
              rw [hqpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add]
            rw [hdiv]; omega
          have hb1 : n1.testBit k = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
            have hdiv : n1 / 2 ^ k = 2 * q + 1 := by
              dsimp only [n1]
              have hqpow : (r + 2 ^ k) + q * 2 ^ (k + 1) = r + (2 * q + 1) * 2 ^ k := by
                rw [Nat.pow_succ]; grind
              rw [hqpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add]
            rw [hdiv]; omega
          have hw0 : w n0 = (D - P) * (bernNatWt P D k r * bernNatWt P D (L - (k + 1)) q) := by
            dsimp only [w]
            rw [bernNatWt_split P D k L n0 (by omega)]
            have hlo : bernNatWt P D k n0 = bernNatWt P D k r := by
              suffices hg : ∀ j a b, a % 2 ^ j = b % 2 ^ j → bernNatWt P D j a = bernNatWt P D j b by
                apply hg k n0 r
                dsimp only [n0]
                have hqpow : q * 2 ^ (k + 1) = (2 * q) * 2 ^ k := by rw [Nat.pow_succ]; grind
                rw [hqpow, Nat.add_mul_mod_self_right]
              intro j
              induction j with
              | zero => intro _ _ _; rfl
              | succ j ihj =>
                intro a b hmod
                simp only [bernNatWt]
                have h2 : a % 2 = b % 2 := by
                  have ha := congrArg (· % 2) hmod
                  rw [Nat.mod_mod_of_dvd a ⟨2 ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩,
                      Nat.mod_mod_of_dvd b ⟨2 ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩] at ha
                  exact ha
                have hdiv : (a / 2) % 2 ^ j = (b / 2) % 2 ^ j := by
                  have hdiv' := congrArg (· / 2) hmod
                  have hlem : ∀ x, (x % 2 ^ (j + 1)) / 2 = (x / 2) % 2 ^ j := by
                    intro x
                    have hm : 0 < 2 ^ j := Nat.two_pow_pos j
                    have hde : x = (2 * 2 ^ j) * (x / (2 * 2 ^ j)) + x % (2 * 2 ^ j) := by
                      have := Nat.div_add_mod x (2 * 2 ^ j); omega
                    have hrlt : x % (2 * 2 ^ j) < 2 * 2 ^ j := Nat.mod_lt x (by omega)
                    have hx2 : x / 2 = 2 ^ j * (x / (2 * 2 ^ j)) + (x % (2 * 2 ^ j)) / 2 := by
                      conv => lhs; rw [hde]
                      rw [show (2 * 2 ^ j) * (x / (2 * 2 ^ j)) = 2 * (2 ^ j * (x / (2 * 2 ^ j))) by grind,
                          Nat.mul_add_div (by omega : 0 < 2)]
                    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
                    rw [hpow]
                    have h1 : (x / 2) % 2 ^ j = (x % (2 * 2 ^ j)) / 2 := by
                      rw [hx2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                    exact h1.symm
                  rw [hlem a, hlem b] at hdiv'
                  exact hdiv'
                rw [h2, ihj (a / 2) (b / 2) hdiv]
            rw [hlo]
            have hrem : L - k = (L - (k + 1)) + 1 := by omega
            have hdiv0 : n0 / 2 ^ k = 2 * q := by
              dsimp only [n0]
              have hqpow : q * 2 ^ (k + 1) = (2 * q) * 2 ^ k := by rw [Nat.pow_succ]; grind
              rw [hqpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add]
            rw [hrem, hdiv0]
            simp [bernNatWt, show 2 * q % 2 = 0 by omega, show 2 * q / 2 = q by omega]
            grind
          have hw1 : w n1 = P * (bernNatWt P D k r * bernNatWt P D (L - (k + 1)) q) := by
            dsimp only [w]
            rw [bernNatWt_split P D k L n1 (by omega)]
            have hlo : bernNatWt P D k n1 = bernNatWt P D k r := by
              suffices hg : ∀ j a b, a % 2 ^ j = b % 2 ^ j → bernNatWt P D j a = bernNatWt P D j b by
                apply hg k n1 r
                dsimp only [n1]
                have hqpow : (r + 2 ^ k) + q * 2 ^ (k + 1) = r + (2 * q + 1) * 2 ^ k := by
                  rw [Nat.pow_succ]; grind
                rw [hqpow, Nat.add_mul_mod_self_right]
              intro j
              induction j with
              | zero => intro _ _ _; rfl
              | succ j ihj =>
                intro a b hmod
                simp only [bernNatWt]
                have h2 : a % 2 = b % 2 := by
                  have ha := congrArg (· % 2) hmod
                  rw [Nat.mod_mod_of_dvd a ⟨2 ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩,
                      Nat.mod_mod_of_dvd b ⟨2 ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩] at ha
                  exact ha
                have hdiv : (a / 2) % 2 ^ j = (b / 2) % 2 ^ j := by
                  have hdiv' := congrArg (· / 2) hmod
                  have hlem : ∀ x, (x % 2 ^ (j + 1)) / 2 = (x / 2) % 2 ^ j := by
                    intro x
                    have hm : 0 < 2 ^ j := Nat.two_pow_pos j
                    have hde : x = (2 * 2 ^ j) * (x / (2 * 2 ^ j)) + x % (2 * 2 ^ j) := by
                      have := Nat.div_add_mod x (2 * 2 ^ j); omega
                    have hrlt : x % (2 * 2 ^ j) < 2 * 2 ^ j := Nat.mod_lt x (by omega)
                    have hx2 : x / 2 = 2 ^ j * (x / (2 * 2 ^ j)) + (x % (2 * 2 ^ j)) / 2 := by
                      conv => lhs; rw [hde]
                      rw [show (2 * 2 ^ j) * (x / (2 * 2 ^ j)) = 2 * (2 ^ j * (x / (2 * 2 ^ j))) by grind,
                          Nat.mul_add_div (by omega : 0 < 2)]
                    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
                    rw [hpow]
                    have h1 : (x / 2) % 2 ^ j = (x % (2 * 2 ^ j)) / 2 := by
                      rw [hx2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                    exact h1.symm
                  rw [hlem a, hlem b] at hdiv'
                  exact hdiv'
                rw [h2, ihj (a / 2) (b / 2) hdiv]
            rw [hlo]
            have hrem : L - k = (L - (k + 1)) + 1 := by omega
            have hdiv1 : n1 / 2 ^ k = 2 * q + 1 := by
              dsimp only [n1]
              have hqpow : (r + 2 ^ k) + q * 2 ^ (k + 1) = r + (2 * q + 1) * 2 ^ k := by
                rw [Nat.pow_succ]; grind
              rw [hqpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add]
            rw [hrem, hdiv1]
            simp only [bernNatWt, show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega, ↓reduceIte]
            grind
          have hM0 : M t n0 = 2 * P * H t n0 := by
            dsimp only [M, R]; rw [hY_factor t ht n0, hb0]; simp; grind
          have hM1 : M t n1 = -(2 * (D - P)) * H t n0 := by
            dsimp only [M, R]; rw [hY_factor t ht n1, hb1, hH01]; simp; grind
          rw [hw0, hw1, hM0, hM1]; grind
        rw [sumFin_congr (g := fun _ => (0 : Int)) hpair0, sumFin_zero]
      · rw [sumFin_congr (g := fun _ => (0 : Int)) (fun r hr => by rw [hFval r hr, beq_false_of_ne hqc]; simp)]
        exact sumFin_zero (2 ^ (k + 1))
    rw [sumFin_congr (g := fun _ => (0 : Int)) houter, sumFin_zero]
  -- Exact variance E[M_t^2] = D^L * (4 * P * (D - P))
  have hM_sq : ∀ t, t < T →
      sumFin N (fun n => w n * (M t n * M t n)) = D ^ L * (4 * P * (D - P)) := by
    intro t ht
    let k := T - 1 - t
    have hL_split : L = (k + 1) + (L - (k + 1)) := by omega
    have hN_eq : N = 2 ^ ((k + 1) + (L - (k + 1))) := by dsimp only [N]; rw [← hL_split]
    rw [hN_eq, sumFin_split_pow2 (k + 1) (L - (k + 1))]
    have hstep : ∀ (A : Nat) (g : Nat → Int),
        sumFin (A + A) g = sumFin A (fun r => g r + g (r + A)) := by
      intro A g
      suffices hs : ∀ B, sumFin (A + B) g = sumFin A g + sumFin B (fun r => g (r + A)) by
        rw [hs A, ← sumFin_add]
      intro B
      induction B with
      | zero => simp [sumFin]
      | succ B ihB =>
        rw [show A + (B + 1) = (A + B) + 1 by omega]
        simp only [sumFin, ihB]
        rw [show B + A = A + B by omega]; omega
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hinner : ∀ q, q < 2 ^ (L - (k + 1)) →
        sumFin (2 ^ (k + 1)) (fun r =>
          w (r + q * 2 ^ (k + 1)) * (M t (r + q * 2 ^ (k + 1)) * M t (r + q * 2 ^ (k + 1)))) =
        (D * (4 * P * (D - P)) * D ^ k) * bernNatWt P D (L - (k + 1)) q := by
      intro q _
      conv => lhs; arg 1; rw [h2k]
      rw [hstep (2 ^ k)]
      have hpair : ∀ r, r < 2 ^ k →
          w (r + q * 2 ^ (k + 1)) * (M t (r + q * 2 ^ (k + 1)) * M t (r + q * 2 ^ (k + 1))) +
          w ((r + 2 ^ k) + q * 2 ^ (k + 1)) * (M t ((r + 2 ^ k) + q * 2 ^ (k + 1)) * M t ((r + 2 ^ k) + q * 2 ^ (k + 1))) =
          (D * (4 * P * (D - P)) * bernNatWt P D (L - (k + 1)) q) * bernNatWt P D k r := by
        intro r hr
        let n0 := r + q * 2 ^ (k + 1)
        let n1 := (r + 2 ^ k) + q * 2 ^ (k + 1)
        have hH0sq : H t n0 * H t n0 = 1 := by
          dsimp only [H]; cases evol (maskRightOf (-(t : Int)) (coneCfg T n0)) t 0 <;> rfl
        have hH1sq : H t n1 * H t n1 = 1 := by
          dsimp only [H]; cases evol (maskRightOf (-(t : Int)) (coneCfg T n1)) t 0 <;> rfl
        have hb0 : n0.testBit k = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
          have hdiv : n0 / 2 ^ k = 2 * q := by
            dsimp only [n0]
            have hqpow : q * 2 ^ (k + 1) = (2 * q) * 2 ^ k := by rw [Nat.pow_succ]; grind
            rw [hqpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add]
          rw [hdiv]; omega
        have hb1 : n1.testBit k = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have hdiv : n1 / 2 ^ k = 2 * q + 1 := by
            dsimp only [n1]
            have hqpow : (r + 2 ^ k) + q * 2 ^ (k + 1) = r + (2 * q + 1) * 2 ^ k := by
              rw [Nat.pow_succ]; grind
            rw [hqpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add]
          rw [hdiv]; omega
        have hlo_mod : ∀ j a b, a % 2 ^ j = b % 2 ^ j → bernNatWt P D j a = bernNatWt P D j b := by
          intro j
          induction j with
          | zero => intro _ _ _; rfl
          | succ j ihj =>
            intro a b hmod
            simp only [bernNatWt]
            have h2 : a % 2 = b % 2 := by
              have ha := congrArg (· % 2) hmod
              rw [Nat.mod_mod_of_dvd a ⟨2 ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩,
                  Nat.mod_mod_of_dvd b ⟨2 ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩] at ha
              exact ha
            have hdiv : (a / 2) % 2 ^ j = (b / 2) % 2 ^ j := by
              have hdiv' := congrArg (· / 2) hmod
              have hlem : ∀ x, (x % 2 ^ (j + 1)) / 2 = (x / 2) % 2 ^ j := by
                intro x
                have hm : 0 < 2 ^ j := Nat.two_pow_pos j
                have hde : x = (2 * 2 ^ j) * (x / (2 * 2 ^ j)) + x % (2 * 2 ^ j) := by
                  have := Nat.div_add_mod x (2 * 2 ^ j); omega
                have hrlt : x % (2 * 2 ^ j) < 2 * 2 ^ j := Nat.mod_lt x (by omega)
                have hx2 : x / 2 = 2 ^ j * (x / (2 * 2 ^ j)) + (x % (2 * 2 ^ j)) / 2 := by
                  conv => lhs; rw [hde]
                  rw [show (2 * 2 ^ j) * (x / (2 * 2 ^ j)) = 2 * (2 ^ j * (x / (2 * 2 ^ j))) by grind,
                      Nat.mul_add_div (by omega : 0 < 2)]
                have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
                rw [hpow]
                have h1 : (x / 2) % 2 ^ j = (x % (2 * 2 ^ j)) / 2 := by
                  rw [hx2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                exact h1.symm
              rw [hlem a, hlem b] at hdiv'; exact hdiv'
            rw [h2, ihj (a / 2) (b / 2) hdiv]
        have hw0 : w n0 = (D - P) * (bernNatWt P D k r * bernNatWt P D (L - (k + 1)) q) := by
          dsimp only [w]; rw [bernNatWt_split P D k L n0 (by omega)]
          have hlo : bernNatWt P D k n0 = bernNatWt P D k r := hlo_mod k n0 r (by
            dsimp only [n0]; rw [show q * 2 ^ (k + 1) = (2 * q) * 2 ^ k by rw [Nat.pow_succ]; grind,
              Nat.add_mul_mod_self_right])
          rw [hlo, show L - k = (L - (k + 1)) + 1 by omega]
          have hdiv0 : n0 / 2 ^ k = 2 * q := by
            dsimp only [n0]; rw [show q * 2 ^ (k + 1) = (2 * q) * 2 ^ k by rw [Nat.pow_succ]; grind,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add]
          rw [hdiv0]; simp [bernNatWt, show 2 * q % 2 = 0 by omega, show 2 * q / 2 = q by omega]; grind
        have hw1 : w n1 = P * (bernNatWt P D k r * bernNatWt P D (L - (k + 1)) q) := by
          dsimp only [w]; rw [bernNatWt_split P D k L n1 (by omega)]
          have hlo : bernNatWt P D k n1 = bernNatWt P D k r := hlo_mod k n1 r (by
            dsimp only [n1]; rw [show (r + 2 ^ k) + q * 2 ^ (k + 1) = r + (2 * q + 1) * 2 ^ k by rw [Nat.pow_succ]; grind,
              Nat.add_mul_mod_self_right])
          rw [hlo, show L - k = (L - (k + 1)) + 1 by omega]
          have hdiv1 : n1 / 2 ^ k = 2 * q + 1 := by
            dsimp only [n1]; rw [show (r + 2 ^ k) + q * 2 ^ (k + 1) = r + (2 * q + 1) * 2 ^ k by rw [Nat.pow_succ]; grind,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.zero_add]
          rw [hdiv1]; simp only [bernNatWt, show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega,
            ↓reduceIte]; grind
        have hM0sq : M t n0 * M t n0 = 4 * P * P := by
          have hm0 : M t n0 = 2 * P * H t n0 := by
            dsimp only [M, R]; rw [hY_factor t ht n0, hb0]; simp; grind
          rw [hm0]; calc (2 * P * H t n0) * (2 * P * H t n0) = 4 * P * P * (H t n0 * H t n0) := by grind
            _ = 4 * P * P := by rw [hH0sq, Int.mul_one]
        have hM1sq : M t n1 * M t n1 = 4 * (D - P) * (D - P) := by
          have hm1 : M t n1 = -(2 * (D - P)) * H t n1 := by
            dsimp only [M, R]; rw [hY_factor t ht n1, hb1]; simp; grind
          rw [hm1]; calc (-(2 * (D - P)) * H t n1) * (-(2 * (D - P)) * H t n1)
              = 4 * (D - P) * (D - P) * (H t n1 * H t n1) := by grind
            _ = 4 * (D - P) * (D - P) := by rw [hH1sq, Int.mul_one]
        rw [hw0, hw1, hM0sq, hM1sq]; grind
      rw [sumFin_congr hpair, sumFin_mul_left, bernNatWt_sum P D k]
      grind
    rw [sumFin_congr hinner, sumFin_mul_left, bernNatWt_sum P D (L - (k + 1))]
    have hDpow : D * D ^ k * D ^ (L - (k + 1)) = D ^ L := by
      have h1 : D * D ^ k = D ^ (k + 1) := by rw [Int.pow_succ]; grind
      rw [h1, ← Int.pow_add, ← hL_split]
    calc D * (4 * P * (D - P)) * D ^ k * D ^ (L - (k + 1))
        = (D * D ^ k * D ^ (L - (k + 1))) * (4 * P * (D - P)) := by grind
      _ = D ^ L * (4 * P * (D - P)) := by rw [hDpow]
  -- Apply exact Doob Pythagoras to A(n) = sumFin T (fun t => M t n)
  let A (n : Nat) : Int := sumFin T (fun t => M t n)
  let B (n : Nat) : Int := sumFin T (fun t => R t n)
  have hVA_eq : sumFin N (fun n => w n * (A n * A n)) = VM := by
    have hpyth := doob_martingale_pythagoras N T w F hF_mono M hM_adapt hM_zero
    rw [hpyth, sumFin_congr hM_sq, sumFin_const]
    dsimp only [VM]; grind
  -- Bound E[B^2] <= VR via pointwise |sum_{t < T} H t n| <= T
  have hVB_le : sumFin N (fun n => w n * (B n * B n)) ≤ VR := by
    have hB_eq : ∀ n, B n = (D - 2 * P) * sumFin T (fun t => H t n) := by
      intro n; dsimp only [B, R]; rw [sumFin_mul_left]
    have hH_abs : ∀ m n, ((sumFin m (fun t => H t n)).natAbs : Int) ≤ (m : Int) := by
      intro m n
      induction m with
      | zero => simp [sumFin]
      | succ m ih =>
        simp only [sumFin]
        have hHm : H m n = 1 ∨ H m n = -1 := by
          dsimp only [H]
          cases evol (maskRightOf (-(m : Int)) (coneCfg T n)) m 0 <;> simp
        rcases hHm with h1 | h1 <;> rw [h1] <;> omega
    have hB_sq_le : ∀ n, B n * B n ≤ ((T : Int) * (T : Int)) * ((D - 2 * P) * (D - 2 * P)) := by
      intro n
      rw [hB_eq n]
      let hsum := sumFin T (fun t => H t n)
      have hsq_h : hsum * hsum ≤ (T : Int) * (T : Int) := by
        have habs : hsum * hsum = (hsum.natAbs : Int) * (hsum.natAbs : Int) := by
          cases Int.le_total 0 hsum with
          | inl h => have : (hsum.natAbs : Int) = hsum := by omega
                     rw [this]
          | inr h => have : (hsum.natAbs : Int) = -hsum := by omega
                     rw [this]; grind
        rw [habs]
        exact Int.mul_le_mul (hH_abs T n) (hH_abs T n) (Int.natCast_nonneg _) (by omega)
      have hmul := Int.mul_le_mul_of_nonneg_right hsq_h (int_sq_nonneg (D - 2 * P))
      calc ((D - 2 * P) * hsum) * ((D - 2 * P) * hsum)
          = (hsum * hsum) * ((D - 2 * P) * (D - 2 * P)) := by grind
        _ ≤ ((T : Int) * (T : Int)) * ((D - 2 * P) * (D - 2 * P)) := hmul
    have hle := sumFin_le N (fun n => w n * (B n * B n))
      (fun n => (((T : Int) * (T : Int)) * ((D - 2 * P) * (D - 2 * P))) * w n)
      (fun n _ => by
        have hwnn : 0 ≤ w n := bernNatWt_nonneg (by omega) (by omega) L n
        have hm := Int.mul_le_mul_of_nonneg_left (hB_sq_le n) hwnn
        grind)
    rw [sumFin_mul_left, bernNatWt_sum P D L] at hle
    dsimp only [VR]
    grind
  -- Identify A n + B n = D * centerSignSum (coneCfg T n) T
  have hAB_eq : ∀ n, A n + B n = D * centerSignSum (coneCfg T n) T := by
    intro n
    dsimp only [A, B]
    rw [← sumFin_add]
    have hstep : sumFin T (fun t => M t n + R t n) = D * sumFin T (fun t => Y t n) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro t _
      dsimp only [M]; omega
    rw [hstep]
    congr 1
    have hsum : ∀ m, sumFin m (fun t => Y t n) = centerSignSum (coneCfg T n) m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => simp only [sumFin, centerSignSum, Y, ih]
    exact hsum T
  have hS2_eq : S2 = sumFin N (fun n => w n * ((A n + B n) * (A n + B n))) := by
    dsimp only [S2]
    apply sumFin_congr
    intro n _
    rw [hAB_eq n]
  rw [hS2_eq]
  have hVM0 : 0 ≤ VM := by
    dsimp only [VM]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (by omega)) (by omega))
      (Int.mul_nonneg (by omega) (by omega))
  have hVR0 : 0 ≤ VR := by
    dsimp only [VR]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (by omega)) (int_sq_nonneg (T : Int)))
      (int_sq_nonneg (D - 2 * P))
  exact l2_triangle_sq N w (fun n _ => bernNatWt_nonneg (by omega) (by omega) L n)
    A B VM VR (by rw [hVA_eq]; exact Int.le_refl VM) hVB_le hVM0 hVR0

end Ruliology.CellularAutomata.Rule30BiasContraction
