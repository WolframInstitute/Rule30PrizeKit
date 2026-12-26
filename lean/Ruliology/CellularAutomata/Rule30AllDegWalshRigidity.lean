module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive
public import Ruliology.CellularAutomata.Rule30LinearCharts

/-!
# All-degree Boolean ANF and integer Walsh rigidity for quadratic left-permutive ECAs

This module studies the one-sided shift action `stepQlp g0 g1 g2` of the eight quadratic
left-permutive elementary cellular automata `Rule30QuadraticLeftPermutive.qlpRule g0 g1 g2`
(Wolfram rules `{30, 45, 75, 120, 135, 180, 210, 225}` by `Rule30QuadraticLeftPermutive.parameter_code_table`,
with `(false, true, true)` coinciding with `Rule30Jen.rule`). It reuses
`Rule30LinearCharts.flipAt` and `Rule30LinearCharts.shn`, complementing the lightcone preimage
retrodiction in `Rule30EntropicBorders` and the finite-window Walsh-Hadamard analyses in
`Rule30WalshFourier` and `Rule30FixedWalsh`.

The module proves four headline theorems:
- `cocycle_base_separation_and_deriv_zero`: identifies `stepQlp false true true` with
  `Rule30Jen.rule`, proves cocycle base separation at coordinate `2 * m - 1` for all `m ≥ 1`,
  establishes the coordinate-0 cocycle derivative identity for all eight quadratic rules, and
  proves coordinate-0 derivative equivariance for finite-window slices `tauSlice` (`N ≥ 1`).
- `boolean_cocycle_degree_obstruction`: for every quadratic rule, degree `d`, `k ≥ d + 1`,
  `d + 1 ≤ m ≤ k`, `N ≥ boundNA k d`, coefficient sequence with `α m = true`, tail `u`, and
  Boolean `A` depending only on the first `N` coordinates with ANF degree `≤ d`, the XOR of
  `cocycleLin` with `A ∘ tauSlice` cannot have ANF degree `≤ d` on `< N`.
- `boolean_slice_degree_preservation_invariance`: under the same setting with `N ≥ boundLB k d`,
  if `A` depends only on the first `N` coordinates and both `A` and `A ∘ tauSlice` have ANF
  degree `≤ d` on `< N`, then `A` is invariant under flipping any coordinate `< N - boundLB k d`
  (with later coordinates held fixed).
- `all_degree_walsh_eigenfunction_rigidity`: defining integer multilinear / Walsh degree `≤ d`
  (`HasIntDegLe`) via vanishing of all `(d + 1)`-fold mixed differences over strictly increasing
  distinct coordinates `i_0 < i_1 < ... < i_d < N` (avoiding repeated-toggle collapse), proves
  via a mod-2 / mod-4 descent that for every quadratic left-permutive rule (including Rule 30)
  and every `D ≥ 1`, every integer function depending only on the first `M` coordinates whose
  degree is `≤ D` before and after `iterQlp g0 g1 g2 D` on the explicit finite window is
  constant, and every Gaussian-integer (`Int × Int`) eigenfunction depending only on the first
  `M` coordinates whose components have degree `≤ D` on that window is constant.

Full ergodicity of one-sided Rule 30, arbitrary complex eigenfunctions of unbounded degree,
and Rule 30 Prize Problem 2 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AllDegWalshRigidity

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive
open Ruliology.CellularAutomata.Rule30LinearCharts

/-! ## Section 1: One-Sided Quadratic Left-Permutive Dynamics and Cocycle Derivatives -/

/-- One-sided shift step for the quadratic left-permutive rule `qlpRule g0 g1 g2`. -/
def stepQlp (g0 g1 g2 : Bool) (y : Nat → Bool) (i : Nat) : Bool :=
  qlpRule g0 g1 g2 (y i) (y (i + 1)) (y (i + 2))

/-- Iterated one-sided quadratic left-permutive step. -/
def iterQlp (g0 g1 g2 : Bool) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, y => y
  | t + 1, y => iterQlp g0 g1 g2 t (stepQlp g0 g1 g2 y)

/-- Iterated coordinate-0 cocycle `b_j(x) = ⊕_{t=0}^{j-1} nonlinear(g0, g1, g2, (T^t x)_0, (T^t x)_1)`. -/
def cocycleB (g0 g1 g2 : Bool) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | j + 1, x => xor (nonlinear g0 g1 g2 (x 0) (x 1)) (cocycleB g0 g1 g2 j (stepQlp g0 g1 g2 x))

/-- Boolean discrete derivative in coordinate `i` using `Rule30LinearCharts.flipAt`. -/
def dBit (i : Nat) (f : (Nat → Bool) → Bool) (x : Nat → Bool) : Bool :=
  xor (f (flipAt x i)) (f x)

/-- Splice the first `N` coordinates of `x` with tail `u` at coordinates `≥ N`. -/
def spliceTail (N : Nat) (x u : Nat → Bool) (i : Nat) : Bool :=
  if i < N then x i else u (i - N)

/-- Finite-window slice map `x ↦ iterQlp g0 g1 g2 k (spliceTail N x u)`. -/
def tauSlice (g0 g1 g2 : Bool) (k N : Nat) (u x : Nat → Bool) : Nat → Bool :=
  iterQlp g0 g1 g2 k (spliceTail N x u)

private theorem iterQlp_succ_right (g0 g1 g2 : Bool) : ∀ t y,
    iterQlp g0 g1 g2 (t + 1) y = stepQlp g0 g1 g2 (iterQlp g0 g1 g2 t y)
  | 0, _ => rfl
  | t + 1, y => iterQlp_succ_right g0 g1 g2 t (stepQlp g0 g1 g2 y)

private theorem iterQlp_shn (g0 g1 g2 : Bool) : ∀ t s y,
    iterQlp g0 g1 g2 t (shn s y) = shn s (iterQlp g0 g1 g2 t y)
  | 0, _, _ => rfl
  | t + 1, s, y => by
    unfold iterQlp
    have h1 : stepQlp g0 g1 g2 (shn s y) = shn s (stepQlp g0 g1 g2 y) := by
      funext i; unfold stepQlp qlpRule bxor shn; simp [Nat.add_assoc]
    rw [h1, iterQlp_shn g0 g1 g2 t s (stepQlp g0 g1 g2 y)]

private theorem iterQlp_cone_depend (g0 g1 g2 : Bool) : ∀ t y1 y2 i,
    (∀ j, i ≤ j → j ≤ i + 2 * t → y1 j = y2 j) →
    iterQlp g0 g1 g2 t y1 i = iterQlp g0 g1 g2 t y2 i
  | 0, y1, y2, i, h => h i (Nat.le_refl i) (by omega)
  | t + 1, y1, y2, i, h => by
    rw [iterQlp_succ_right, iterQlp_succ_right]
    unfold stepQlp qlpRule bxor
    rw [iterQlp_cone_depend g0 g1 g2 t y1 y2 i (fun j h1 h2 => h j h1 (by omega)),
        iterQlp_cone_depend g0 g1 g2 t y1 y2 (i + 1) (fun j h1 h2 => h j (by omega) (by omega)),
        iterQlp_cone_depend g0 g1 g2 t y1 y2 (i + 2) (fun j h1 h2 => h j (by omega) (by omega))]

private theorem cocycleB_depend (g0 g1 g2 : Bool) : ∀ j y1 y2,
    (∀ i < 2 * j, y1 i = y2 i) → cocycleB g0 g1 g2 j y1 = cocycleB g0 g1 g2 j y2
  | 0, _, _, _ => rfl
  | j + 1, y1, y2, h => by
    unfold cocycleB
    rw [h 0 (by omega), h 1 (by omega)]
    congr 1
    apply cocycleB_depend g0 g1 g2 j
    intro i hi
    unfold stepQlp qlpRule bxor
    rw [h i (by omega), h (i + 1) (by omega), h (i + 2) (by omega)]

/-- Key single-step identity: `(T^k y) 0 = y 0 ⊕ cocycleB g0 g1 g2 k (shn 1 y)`. -/
private theorem iterQlp_zero_eq_xor_cocycleB (g0 g1 g2 : Bool) : ∀ k y,
    iterQlp g0 g1 g2 k y 0 = xor (y 0) (cocycleB g0 g1 g2 k (shn 1 y))
  | 0, y => by simp [iterQlp, cocycleB]
  | k + 1, y => by
    unfold iterQlp cocycleB
    rw [iterQlp_zero_eq_xor_cocycleB g0 g1 g2 k (stepQlp g0 g1 g2 y)]
    have hsh : shn 1 (stepQlp g0 g1 g2 y) = stepQlp g0 g1 g2 (shn 1 y) := by
      funext i; unfold shn stepQlp; dsimp only
      rw [show 1 + (i + 1) = 1 + i + 1 by omega, show 1 + (i + 2) = 1 + i + 2 by omega]
    rw [hsh]
    change xor (xor (y 0) (nonlinear g0 g1 g2 (y 1) (y 2))) (cocycleB g0 g1 g2 k (stepQlp g0 g1 g2 (shn 1 y))) =
           xor (y 0) (xor (nonlinear g0 g1 g2 (y 1) (y 2)) (cocycleB g0 g1 g2 k (stepQlp g0 g1 g2 (shn 1 y))))
    cases y 0 <;> cases nonlinear g0 g1 g2 (y 1) (y 2) <;> cases cocycleB g0 g1 g2 k (stepQlp g0 g1 g2 (shn 1 y)) <;> rfl

/-- Generalized coordinate identity: `(T^k y) i = y i ⊕ cocycleB g0 g1 g2 k (shn (i + 1) y)`. -/
private theorem iterQlp_at_eq_xor_cocycleB (g0 g1 g2 : Bool) (k i : Nat) (y : Nat → Bool) :
    iterQlp g0 g1 g2 k y i = xor (y i) (cocycleB g0 g1 g2 k (shn (i + 1) y)) := by
  have h := iterQlp_zero_eq_xor_cocycleB g0 g1 g2 k (shn i y)
  rw [iterQlp_shn] at h
  have hsh : shn 1 (shn i y) = shn (i + 1) y := by
    funext j; unfold shn; rw [show i + (1 + j) = (i + 1) + j by omega]
  rw [hsh] at h; simpa [shn] using h

/-- Flipping coordinate `0` of `x` flips only output coordinate `0` of `tauSlice g0 g1 g2 k N u x` for `N ≥ 1`. -/
private theorem tauSlice_flipAt_zero (g0 g1 g2 : Bool) (k N : Nat) (hN : 1 ≤ N) (u x : Nat → Bool) :
    tauSlice g0 g1 g2 k N u (flipAt x 0) = flipAt (tauSlice g0 g1 g2 k N u x) 0 := by
  funext j
  unfold tauSlice flipAt
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]
    rw [iterQlp_zero_eq_xor_cocycleB, iterQlp_zero_eq_xor_cocycleB]
    have h0 : spliceTail N (fun i => if i = 0 then !(x i) else x i) u 0 = !(spliceTail N x u 0) := by
      unfold spliceTail; simp [show 0 < N by omega]
    have hrest : shn 1 (spliceTail N (fun i => if i = 0 then !(x i) else x i) u) = shn 1 (spliceTail N x u) := by
      funext i; unfold shn spliceTail; split <;> simp only [show 1 + i ≠ 0 by omega, ↓reduceIte]
    rw [h0, hrest]
    cases spliceTail N x u 0 <;> cases cocycleB g0 g1 g2 k (shn 1 (spliceTail N x u)) <;> rfl
  · simp only [hj, ↓reduceIte]
    apply iterQlp_cone_depend
    intro m hm _
    unfold spliceTail; split
    · simp [show m ≠ 0 by omega]
    · rfl

/-- Cumulative XOR of `cocycleB g0 g1 g2 1` through `cocycleB g0 g1 g2 m`. -/
def xorCocycleRange (g0 g1 g2 : Bool) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | m + 1, z => xor (xorCocycleRange g0 g1 g2 m z) (cocycleB g0 g1 g2 (m + 1) z)

private theorem cocycleB_deriv_zero (g0 g1 g2 : Bool) :
    ∀ (j : Nat) (x : Nat → Bool),
      dBit 0 (cocycleB g0 g1 g2 j) x =
      xor (if j % 2 = 1 then xor g1 (x 1) else false)
          (match j with | 0 => false | j' + 1 => xorCocycleRange g0 g1 g2 j' (shn 2 x)) := by
  -- Helper: flipping `x 0` leaves `(stepQlp g0 g1 g2 x) i` unchanged for ALL `i ≥ 1` and flips `(stepQlp g0 g1 g2 x) 0`!
  have hstep_flip0 : ∀ x, stepQlp g0 g1 g2 (flipAt x 0) = flipAt (stepQlp g0 g1 g2 x) 0 := by
    intro x; funext i; unfold stepQlp qlpRule bxor flipAt
    by_cases hi : i = 0
    · subst hi; simp
    · simp only [hi, show i + 1 ≠ 0 by omega, show i + 2 ≠ 0 by omega, ↓reduceIte]
  intro j; induction j with
  | zero => intro x; simp [dBit, cocycleB]
  | succ j ih =>
    intro x
    unfold dBit cocycleB
    rw [hstep_flip0]
    have hih := ih (stepQlp g0 g1 g2 x)
    unfold dBit at hih
    -- `∂_{x_0}(phi(x_0, x_1)) = c1 ⊕ x_1` (since `c3 = true`)!
    have hphi : xor (nonlinear g0 g1 g2 (flipAt x 0 0) (flipAt x 0 1)) (nonlinear g0 g1 g2 (x 0) (x 1)) = xor g1 (x 1) := by
      unfold flipAt nonlinear bxor; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega]
      cases g0 <;> cases g1 <;> cases g2 <;> cases x 0 <;> cases x 1 <;> rfl
    -- `(stepQlp g0 g1 g2 x) 1 = x 1 ⊕ phi(x 2, x 3)`!
    have hstep1 : stepQlp g0 g1 g2 x 1 = xor (x 1) (nonlinear g0 g1 g2 (x 2) (x 3)) := rfl
    have hsh2 : shn 2 (stepQlp g0 g1 g2 x) = stepQlp g0 g1 g2 (shn 2 x) := by
      funext i; unfold shn stepQlp; dsimp only
      rw [show 2 + (i + 1) = 2 + i + 1 by omega, show 2 + (i + 2) = 2 + i + 2 by omega]
    -- Also `xorCocycleRange g0 g1 g2 (j - 1) (stepQlp g0 g1 g2 z) ⊕ (if j % 2 = 1 then phi(z 0, z 1) else false) = xorCocycleRange g0 g1 g2 j z`?
    -- Check! `cocycleB g0 g1 g2 (r + 1) z = phi(z 0, z 1) ⊕ cocycleB g0 g1 g2 r (stepQlp g0 g1 g2 z)`.
    -- Summing over `r = 0 .. j - 1`: `xorCocycleRange g0 g1 g2 j z = (j mod 2) * phi(z 0, z 1) ⊕ xorCocycleRange g0 g1 g2 (j - 1) (stepQlp g0 g1 g2 z)`!!
    have hshift_sum : ∀ m z,
        xorCocycleRange g0 g1 g2 m z =
        xor (if m % 2 = 1 then nonlinear g0 g1 g2 (z 0) (z 1) else false)
            (match m with | 0 => false | m' + 1 => xorCocycleRange g0 g1 g2 m' (stepQlp g0 g1 g2 z)) := by
      intro m; induction m with
      | zero => intro z; rfl
      | succ m ihm =>
        intro z
        unfold xorCocycleRange
        rw [ihm z]
        unfold cocycleB
        cases m with
        | zero => simp [cocycleB]
        | succ m' =>
          change xor (xor (if (m' + 1) % 2 = 1 then nonlinear g0 g1 g2 (z 0) (z 1) else false)
                          (xorCocycleRange g0 g1 g2 m' (stepQlp g0 g1 g2 z)))
                     (xor (nonlinear g0 g1 g2 (z 0) (z 1)) (cocycleB g0 g1 g2 (m' + 1) (stepQlp g0 g1 g2 z))) =
                 xor (if (m' + 2) % 2 = 1 then nonlinear g0 g1 g2 (z 0) (z 1) else false)
                     (xor (xorCocycleRange g0 g1 g2 m' (stepQlp g0 g1 g2 z)) (cocycleB g0 g1 g2 (m' + 1) (stepQlp g0 g1 g2 z)))
          have hpar : ((m' + 1) % 2 = 1 ∧ (m' + 2) % 2 ≠ 1) ∨ ((m' + 1) % 2 ≠ 1 ∧ (m' + 2) % 2 = 1) := by omega
          rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [h1, h2, ↓reduceIte]
            cases nonlinear g0 g1 g2 (z 0) (z 1) <;> cases xorCocycleRange g0 g1 g2 m' (stepQlp g0 g1 g2 z) <;>
              cases cocycleB g0 g1 g2 (m' + 1) (stepQlp g0 g1 g2 z) <;> rfl
          · simp only [h1, h2, ↓reduceIte]
            cases nonlinear g0 g1 g2 (z 0) (z 1) <;> cases xorCocycleRange g0 g1 g2 m' (stepQlp g0 g1 g2 z) <;>
              cases cocycleB g0 g1 g2 (m' + 1) (stepQlp g0 g1 g2 z) <;> rfl
    -- Combine `hphi`, `hih`, `hstep1`, `hsh2`, `hshift_sum`!
    have hsplit : xor (xor (nonlinear g0 g1 g2 (flipAt x 0 0) (flipAt x 0 1)) (cocycleB g0 g1 g2 j (flipAt (stepQlp g0 g1 g2 x) 0)))
                      (xor (nonlinear g0 g1 g2 (x 0) (x 1)) (cocycleB g0 g1 g2 j (stepQlp g0 g1 g2 x))) =
                  xor (xor (nonlinear g0 g1 g2 (flipAt x 0 0) (flipAt x 0 1)) (nonlinear g0 g1 g2 (x 0) (x 1)))
                      (xor (cocycleB g0 g1 g2 j (flipAt (stepQlp g0 g1 g2 x) 0)) (cocycleB g0 g1 g2 j (stepQlp g0 g1 g2 x))) := by
      cases nonlinear g0 g1 g2 (flipAt x 0 0) (flipAt x 0 1) <;> cases cocycleB g0 g1 g2 j (flipAt (stepQlp g0 g1 g2 x) 0) <;>
        cases nonlinear g0 g1 g2 (x 0) (x 1) <;> cases cocycleB g0 g1 g2 j (stepQlp g0 g1 g2 x) <;> rfl
    rw [hsplit, hphi, hih, hstep1, hsh2]
    dsimp only
    rw [hshift_sum j (shn 2 x)]
    have hpar : (j % 2 = 1 ∧ (j + 1) % 2 ≠ 1) ∨ (j % 2 ≠ 1 ∧ (j + 1) % 2 = 1) := by omega
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, ↓reduceIte]
      rw [show shn 2 x 0 = x 2 from rfl, show shn 2 x 1 = x 3 from rfl]
      generalize nonlinear g0 g1 g2 (x 2) (x 3) = p
      generalize (match j with | 0 => false | j' + 1 => xorCocycleRange g0 g1 g2 j' (stepQlp g0 g1 g2 (shn 2 x))) = q
      cases g1 <;> cases x 1 <;> cases p <;> cases q <;> rfl
    · simp only [h1, h2, ↓reduceIte, Bool.false_xor]

/-- Base separation over GF(2) for every quadratic left-permutive rule and every `m ≥ 1`. -/
private theorem cocycleB_base_separation (g0 g1 g2 : Bool) :
    ∀ (m : Nat), 1 ≤ m →
      ∃ x : Nat → Bool,
        dBit (2 * m - 1) (cocycleB g0 g1 g2 m) x = true ∧
        ∀ j < m, dBit (2 * m - 1) (cocycleB g0 g1 g2 j) x = false := by
  -- First prove the exact closed-form derivative `dBit (2*m - 1) (cocycleB g0 g1 g2 m) x = decide (∀ t < m, iterQlp g0 g1 g2 t x (2*m - 2 - 2*t) = !g2)`!
  have hderiv_exact : ∀ (m : Nat) (x : Nat → Bool), 1 ≤ m →
      dBit (2 * m - 1) (cocycleB g0 g1 g2 m) x =
      decide (∀ t < m, iterQlp g0 g1 g2 t x (2 * m - 2 - 2 * t) = !g2) := by
    intro m; induction m with
    | zero => intro _ h; omega
    | succ m ihm =>
      intro x _
      cases m with
      | zero =>
        unfold dBit cocycleB flipAt nonlinear bxor
        simp only [show 2 * 1 - 1 = 1 by omega, show (0 : Nat) ≠ 1 by omega, ↓reduceIte]
        have hall : (∀ t < 1, iterQlp g0 g1 g2 t x (2 * 1 - 2 - 2 * t) = !g2) ↔ x 0 = !g2 :=
          ⟨fun h => h 0 (by omega), fun h t ht => by rw [show t = 0 by omega]; exact h⟩
        simp only [hall]
        cases g0 <;> cases g1 <;> cases g2 <;> cases x 0 <;> cases x 1 <;> rfl
      | succ m' =>
        let M := m' + 1
        -- `2 * (M + 1) - 1 = 2 * M + 1`. Flipping `x (2*M + 1)`:
        -- 1. Does NOT affect `x 0, x 1` (since `2*M + 1 ≥ 3`).
        -- 2. In `stepQlp g0 g1 g2 x`: leaves all `i ≠ 2*M - 1, 2*M, 2*M + 1` unchanged,
        --    flips `(stepQlp g0 g1 g2 x) (2*M - 1)` IFF `x (2*M) = !g2`!
        have hstep_b : ∀ i < 2 * M,
            stepQlp g0 g1 g2 (flipAt x (2 * M + 1)) i =
            if i = 2 * M - 1 ∧ x (2 * M) = !g2 then !(stepQlp g0 g1 g2 x i) else stepQlp g0 g1 g2 x i := by
          intro i hi
          unfold stepQlp qlpRule bxor flipAt
          by_cases h1 : i = 2 * M - 1
          · subst h1
            simp only [show 2 * M - 1 ≠ 2 * M + 1 by omega, show 2 * M - 1 + 1 ≠ 2 * M + 1 by omega,
              show 2 * M - 1 + 2 = 2 * M + 1 by omega, ↓reduceIte, true_and]
            rw [show 2 * M - 1 + 1 = 2 * M by omega]
            cases g0 <;> cases g1 <;> cases g2 <;> cases x (2 * M - 1) <;> cases x (2 * M) <;> cases x (2 * M + 1) <;> rfl
          · simp only [h1, false_and, ↓reduceIte, show i ≠ 2 * M + 1 by omega,
              show i + 1 ≠ 2 * M + 1 by omega, show i + 2 ≠ 2 * M + 1 by omega]
        unfold dBit cocycleB
        have hx0 : flipAt x (2 * (M + 1) - 1) 0 = x 0 := by unfold flipAt; simp [show (0 : Nat) ≠ 2 * (M + 1) - 1 by omega]
        have hx1 : flipAt x (2 * (M + 1) - 1) 1 = x 1 := by unfold flipAt; simp [show (1 : Nat) ≠ 2 * (M + 1) - 1 by omega]
        rw [hx0, hx1]
        have hxor_cancel : ∀ a b1 b2 : Bool, xor (xor a b1) (xor a b2) = xor b1 b2 := by
          intro a b1 b2; cases a <;> cases b1 <;> cases b2 <;> rfl
        rw [hxor_cancel, show 2 * (M + 1) - 1 = 2 * M + 1 by omega]
        by_cases hxM : x (2 * M) = !g2
        · -- `stepQlp g0 g1 g2 (flipAt x (2*M+1))` agrees on `< 2*M` with `flipAt (stepQlp g0 g1 g2 x) (2*M - 1)`!
          have heq_b : cocycleB g0 g1 g2 M (stepQlp g0 g1 g2 (flipAt x (2 * M + 1))) = cocycleB g0 g1 g2 M (flipAt (stepQlp g0 g1 g2 x) (2 * M - 1)) := by
            apply cocycleB_depend; intro i hi; rw [hstep_b i hi]; unfold flipAt
            by_cases h1 : i = 2 * M - 1 <;> simp [h1, hxM]
          rw [heq_b]
          have hrec := ihm (stepQlp g0 g1 g2 x) (by omega)
          unfold dBit at hrec; rw [hrec]
          have hiff : (∀ t < M, iterQlp g0 g1 g2 t (stepQlp g0 g1 g2 x) (2 * M - 2 - 2 * t) = !g2) ↔
                      (∀ t < M + 1, iterQlp g0 g1 g2 t x (2 * (M + 1) - 2 - 2 * t) = !g2) := by
            constructor
            · intro h t ht; cases t with
              | zero => rw [show 2 * (M + 1) - 2 - 2 * 0 = 2 * M by omega]; exact hxM
              | succ t' =>
                have := h t' (by omega)
                simpa [iterQlp, show 2 * (M + 1) - 2 - 2 * (t' + 1) = 2 * M - 2 - 2 * t' by omega] using this
            · intro h t ht
              have := h (t + 1) (by omega)
              simpa [iterQlp, show 2 * (M + 1) - 2 - 2 * (t + 1) = 2 * M - 2 - 2 * t by omega] using this
          by_cases h : ∀ t < M, iterQlp g0 g1 g2 t (stepQlp g0 g1 g2 x) (2 * M - 2 - 2 * t) = !g2
          · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
          · rw [decide_eq_false h, decide_eq_false (fun h' => h (hiff.mpr h'))]
        · -- `stepQlp g0 g1 g2 (flipAt x (2*M+1))` agrees on `< 2*M` with `stepQlp g0 g1 g2 x`!
          have heq_b : cocycleB g0 g1 g2 M (stepQlp g0 g1 g2 (flipAt x (2 * M + 1))) = cocycleB g0 g1 g2 M (stepQlp g0 g1 g2 x) := by
            apply cocycleB_depend; intro i hi; rw [hstep_b i hi]; simp [hxM]
          rw [heq_b, Bool.xor_self]
          symm; rw [decide_eq_false_iff_not]
          intro hall
          have h0 := hall 0 (by omega)
          rw [show 2 * (M + 1) - 2 - 2 * 0 = 2 * M by omega] at h0; exact hxM h0
  -- Now construct the witness `x` right-to-left (for `t = 0 .. m - 1`, set `x (2*m - 2 - 2*t)` so `iterQlp g0 g1 g2 t x (2*m - 2 - 2*t) = !g2`)!
  have hex : ∀ (m : Nat), 1 ≤ m →
      ∃ x : Nat → Bool, ∀ t < m, iterQlp g0 g1 g2 t x (2 * m - 2 - 2 * t) = !g2 := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ihm =>
      intro _
      cases m with
      | zero =>
        exact ⟨fun _ => !g2, fun t ht => by rw [show t = 0 by omega]; rfl⟩
      | succ m' =>
        obtain ⟨x', hx'⟩ := ihm (by omega)
        -- Shift `x'` right by 2, keeping `x 0` chosen so `iterQlp g0 g1 g2 (m'+1) x 0 = !g2`!
        let base (i : Nat) : Bool := if i < 2 then false else x' (i - 2)
        let bit0 : Bool := xor (!g2) (cocycleB g0 g1 g2 (m' + 1) (shn 1 base))
        let x (i : Nat) : Bool := if i = 0 then bit0 else base i
        refine ⟨x, fun t ht => ?_⟩
        by_cases ht_last : t = m' + 1
        · subst ht_last
          rw [show 2 * (m' + 2) - 2 - 2 * (m' + 1) = 0 by omega, iterQlp_zero_eq_xor_cocycleB]
          have hsh : shn 1 x = shn 1 base := by
            funext i; unfold shn; dsimp [x]; simp
          rw [hsh]; dsimp [x, bit0]
          cases !g2 <;> cases cocycleB g0 g1 g2 (m' + 1) (shn 1 base) <;> rfl
        · have hpos : 2 * (m' + 2) - 2 - 2 * t = 2 + (2 * (m' + 1) - 2 - 2 * t) := by omega
          rw [hpos]
          have heq : iterQlp g0 g1 g2 t x (2 + (2 * (m' + 1) - 2 - 2 * t)) =
                     iterQlp g0 g1 g2 t (shn 2 x) (2 * (m' + 1) - 2 - 2 * t) := by
            rw [iterQlp_shn]; rfl
          rw [heq]
          have hsh2 : shn 2 x = x' := by
            funext i; unfold shn; dsimp [x, base]; simp [show ¬ 2 + i < 2 by omega]
          rw [hsh2]; exact hx' t (by omega)
  intro m hm
  obtain ⟨x, hx⟩ := hex m hm
  refine ⟨x, ?_, ?_⟩
  · rw [hderiv_exact m x hm]; exact decide_eq_true hx
  · intro j hj
    unfold dBit
    have heq : cocycleB g0 g1 g2 j (flipAt x (2 * m - 1)) = cocycleB g0 g1 g2 j x := by
      apply cocycleB_depend; intro i hi; unfold flipAt; simp [show i ≠ 2 * m - 1 by omega]
    rw [heq, Bool.xor_self]

/-! ## Section 2: Boolean ANF Degree and Simultaneous Strong Induction over GF(2) -/

/-- Boolean function `f : (Nat → Bool) → Bool` has ANF degree `≤ d` on coordinates `[0 .. N)`:
defined inductively via discrete derivatives (`d = 0`: constant on `[0 .. N)`;
`d + 1`: every coordinate derivative `dBit i f` for `i < N` has ANF degree `≤ d` on `[0 .. N)`). -/
def HasANFDegLe : Nat → Nat → ((Nat → Bool) → Bool) → Prop
  | 0, N, f => ∀ i < N, ∀ x, dBit i f x = false
  | d + 1, N, f => ∀ i < N, HasANFDegLe d N (dBit i f)

private theorem hasANFDegLe_const (d N : Nat) : ∀ (b : Bool), HasANFDegLe d N (fun _ => b) := by
  induction d with
  | zero => intro b i _ x; simp [dBit]
  | succ d ih =>
    intro b i _
    have : dBit i (fun _ => b) = fun _ => false := by funext x; simp [dBit]
    rw [this]; exact ih false

private theorem hasANFDegLe_xor : ∀ (d N : Nat) (f g : (Nat → Bool) → Bool),
    HasANFDegLe d N f → HasANFDegLe d N g → HasANFDegLe d N (fun x => xor (f x) (g x))
  | 0, N, f, g, hf, hg => by
    intro i hi x
    have h1 := hf i hi x; have h2 := hg i hi x; unfold dBit at h1 h2 ⊢
    cases f (flipAt x i) <;> cases f x <;> cases g (flipAt x i) <;> cases g x <;> simp_all
  | d + 1, N, f, g, hf, hg => by
    intro i hi
    have hcomm : dBit i (fun x => xor (f x) (g x)) = fun x => xor (dBit i f x) (dBit i g x) := by
      funext x; unfold dBit; dsimp only
      cases f (flipAt x i) <;> cases f x <;> cases g (flipAt x i) <;> cases g x <;> rfl
    rw [hcomm]; exact hasANFDegLe_xor d N (dBit i f) (dBit i g) (hf i hi) (hg i hi)

private theorem hasANFDegLe_mono_deg : ∀ {d1 d2 N : Nat} {f : (Nat → Bool) → Bool},
    d1 ≤ d2 → HasANFDegLe d1 N f → HasANFDegLe d2 N f
  | 0, 0, _, _, _, hf => hf
  | 0, d2 + 1, N, f, _, hf => by
    intro i hi
    have : dBit i f = fun _ => false := by funext x; exact hf i hi x
    rw [this]; exact hasANFDegLe_const d2 N false
  | d1 + 1, 0, _, _, h, _ => by omega
  | d1 + 1, d2 + 1, N, f, h, hf => fun i hi => hasANFDegLe_mono_deg (by omega) (hf i hi)

private theorem hasANFDegLe_mono_N : ∀ {d N1 N2 : Nat} {f : (Nat → Bool) → Bool},
    N1 ≤ N2 → HasANFDegLe d N2 f → HasANFDegLe d N1 f
  | 0, _, _, _, hN, hf => fun i hi x => hf i (by omega) x
  | d + 1, _, _, _, hN, hf => fun i hi => hasANFDegLe_mono_N hN (hf i (by omega))

private theorem hasANFDegLe_coord (d N idx : Nat) (hd : 1 ≤ d) :
    HasANFDegLe d N (fun x => x idx) := by
  cases d with
  | zero => omega
  | succ d' =>
    intro i _
    have : dBit i (fun x => x idx) = fun _ => decide (idx = i) := by
      funext x; unfold dBit flipAt; by_cases h : idx = i <;> simp [h]
    rw [this]; exact hasANFDegLe_const d' N _

private theorem hasANFDegLe_prepend (b : Bool) : ∀ (d N : Nat) (f : (Nat → Bool) → Bool),
    HasANFDegLe d (N + 1) f →
    HasANFDegLe d N (fun x => f (fun i => if i = 0 then b else x (i - 1)))
  | 0, N, f, hf => by
    intro i hi x
    have h := hf (i + 1) (by omega) (fun j => if j = 0 then b else x (j - 1))
    unfold dBit at h ⊢; dsimp only
    have hfl : (fun j => if j = 0 then b else flipAt x i (j - 1)) =
               flipAt (fun j => if j = 0 then b else x (j - 1)) (i + 1) := by
      funext j; unfold flipAt
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hji : j = i + 1
        · subst hji; simp
        · simp [hj0, hji, show j - 1 ≠ i by omega]
    rw [hfl]; exact h
  | d + 1, N, f, hf => by
    intro i hi
    have hfl : dBit i (fun x => f (fun j => if j = 0 then b else x (j - 1))) =
               fun x => dBit (i + 1) f (fun j => if j = 0 then b else x (j - 1)) := by
      funext x; unfold dBit; dsimp only
      have h1 : (fun j => if j = 0 then b else flipAt x i (j - 1)) =
                flipAt (fun j => if j = 0 then b else x (j - 1)) (i + 1) := by
        funext j; unfold flipAt
        by_cases hj0 : j = 0
        · subst hj0; simp
        · by_cases hji : j = i + 1
          · subst hji; simp
          · simp [hj0, hji, show j - 1 ≠ i by omega]
      rw [h1]
    rw [hfl]; exact hasANFDegLe_prepend b d N (dBit (i + 1) f) (hf (i + 1) (by omega))

private theorem hasANFDegLe_fix_high (N M : Nat) (v : Nat → Bool) : ∀ (d : Nat) (f : (Nat → Bool) → Bool),
    HasANFDegLe d (N + M) f →
    HasANFDegLe d N (fun x => f (spliceTail N x v))
  | 0, f, hf => by
    intro i hi x
    have h := hf i (by omega) (spliceTail N x v)
    unfold dBit at h ⊢; dsimp only
    have hfl : spliceTail N (flipAt x i) v = flipAt (spliceTail N x v) i := by
      funext j; unfold spliceTail flipAt
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
    rw [hfl]; exact h
  | d + 1, f, hf => by
    intro i hi
    have hfl : dBit i (fun x => f (spliceTail N x v)) =
               fun x => dBit i f (spliceTail N x v) := by
      funext x; unfold dBit; dsimp only
      have h1 : spliceTail N (flipAt x i) v = flipAt (spliceTail N x v) i := by
        funext j; unfold spliceTail flipAt
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji]
      rw [h1]
    rw [hfl]; exact hasANFDegLe_fix_high N M v d (dBit i f) (hf i (by omega))

/-- Linear combination of cocycles `B_α(x) = ⊕_{j=1}^m α_j b_j(x)`. -/
def cocycleLin (g0 g1 g2 : Bool) (α : Nat → Bool) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | m + 1, x => xor (cocycleLin g0 g1 g2 α m x) (if α (m + 1) then cocycleB g0 g1 g2 (m + 1) x else false)

/-- Explicit finite window bounds `boundNA k d` and `boundLB k d` for the joint GF(2) degree induction. -/
def boundNA (k : Nat) : Nat → Nat
  | 0 => 2 * k
  | 1 => 2 * k + 2
  | d + 2 => boundNA k (d + 1) + boundLB k d + 2
where
  boundLB (k : Nat) : Nat → Nat
    | 0 => 0
    | 1 => 2 * k + 3
    | d + 2 => boundLB k (d + 1) + boundNA k (d + 2) + 1

def boundLB (k d : Nat) : Nat := boundNA.boundLB k d

/-- Key structural helper: `tauSlice g0 g1 g2 k (N + 1) u (prepend b x) = prepend_w (tauSlice g0 g1 g2 k N u x)`
on coordinates `≥ 1`! More precisely, `shn 1 (tauSlice g0 g1 g2 k (N + 1) u (prepend b x)) = tauSlice g0 g1 g2 k N u x`! -/
private theorem tauSlice_prepend_shn1 (g0 g1 g2 : Bool) (k N : Nat) (u x : Nat → Bool) (b : Bool) :
    shn 1 (tauSlice g0 g1 g2 k (N + 1) u (fun i => if i = 0 then b else x (i - 1))) = tauSlice g0 g1 g2 k N u x := by
  unfold tauSlice
  rw [← iterQlp_shn]
  congr 1; funext i; unfold shn spliceTail
  by_cases hi : i < N
  · simp [hi, show 1 + i < N + 1 by omega]
  · simp [hi, show ¬ 1 + i < N + 1 by omega, show 1 + i - (N + 1) = i - N by omega]

/-- Helper: `dBit 0 (cocycleLin g0 g1 g2 α m) x` matches `(const ⊕ β * x 1) ⊕ cocycleLin g0 g1 g2 γ (m - 1) (shn 2 x)`
with `γ (m - 1) = α m` (when `m ≥ 2`)! -/
private theorem dBit0_cocycleLin (g0 g1 g2 : Bool) (α : Nat → Bool) :
    ∀ m : Nat, 1 ≤ m →
      ∃ (c0_val c1_val : Bool) (γ : Nat → Bool),
        (2 ≤ m → γ (m - 1) = α m) ∧
        ∀ x : Nat → Bool,
          dBit 0 (cocycleLin g0 g1 g2 α m) x =
          xor (xor c0_val (c1_val && x 1)) (cocycleLin g0 g1 g2 γ (m - 1) (shn 2 x)) := by
  intro m; induction m with
  | zero => intro h; omega
  | succ m ihm =>
    intro _
    cases m with
    | zero =>
      -- `m + 1 = 1`: `cocycleLin g0 g1 g2 α 1 x = if α 1 then cocycleB g0 g1 g2 1 x else false`
      refine ⟨α 1 && g1, α 1, fun _ => false, fun h => by omega, fun x => ?_⟩
      unfold dBit; unfold cocycleLin
      cases hα : α 1
      · simp [cocycleLin]
      · simp only [↓reduceIte, cocycleLin, Bool.false_xor]
        have hd := cocycleB_deriv_zero g0 g1 g2 1 x
        unfold dBit at hd; rw [hd]; simp [xorCocycleRange]
    | succ m' =>
      obtain ⟨c0', c1', γ', hγ', hrec⟩ := ihm (by omega)
      -- Add `α (m' + 2) * dBit 0 (cocycleB g0 g1 g2 (m' + 2)) x`:
      let oddTop := decide ((m' + 2) % 2 = 1)
      let c0_new := xor c0' (α (m' + 2) && oddTop && g1)
      let c1_new := xor c1' (α (m' + 2) && oddTop)
      let γ_new (r : Nat) : Bool :=
        if r ≤ m' then xor (γ' r) (α (m' + 2)) else α (m' + 2)
      refine ⟨c0_new, c1_new, γ_new, fun _ => by dsimp [γ_new]; simp [show ¬ m' + 1 ≤ m' by omega], fun x => ?_⟩
      -- Expand `cocycleLin g0 g1 g2 α (m' + 2)`:
      have hlin_xor : dBit 0 (cocycleLin g0 g1 g2 α (m' + 2)) x =
          xor (dBit 0 (cocycleLin g0 g1 g2 α (m' + 1)) x)
              (if α (m' + 2) then dBit 0 (cocycleB g0 g1 g2 (m' + 2)) x else false) := by
        change xor (cocycleLin g0 g1 g2 α (m' + 2) (flipAt x 0)) (cocycleLin g0 g1 g2 α (m' + 2) x) =
          xor (xor (cocycleLin g0 g1 g2 α (m' + 1) (flipAt x 0)) (cocycleLin g0 g1 g2 α (m' + 1) x))
              (if α (m' + 2) then xor (cocycleB g0 g1 g2 (m' + 2) (flipAt x 0)) (cocycleB g0 g1 g2 (m' + 2) x) else false)
        change xor (xor (cocycleLin g0 g1 g2 α (m' + 1) (flipAt x 0)) (if α (m' + 2) then cocycleB g0 g1 g2 (m' + 2) (flipAt x 0) else false))
                   (xor (cocycleLin g0 g1 g2 α (m' + 1) x) (if α (m' + 2) then cocycleB g0 g1 g2 (m' + 2) x else false)) = _
        by_cases ha : α (m' + 2) = true
        · simp only [ha, ↓reduceIte]
          cases cocycleLin g0 g1 g2 α (m' + 1) (flipAt x 0) <;> cases cocycleLin g0 g1 g2 α (m' + 1) x <;>
            cases cocycleB g0 g1 g2 (m' + 2) (flipAt x 0) <;> cases cocycleB g0 g1 g2 (m' + 2) x <;> rfl
        · have haf : α (m' + 2) = false := Bool.eq_false_iff.mpr ha
          simp [haf]
      rw [hlin_xor, hrec x, cocycleB_deriv_zero g0 g1 g2 (m' + 2) x]
      -- Show `cocycleLin g0 g1 g2 γ_new (m' + 1) z = xor (cocycleLin g0 g1 g2 γ' m' z) (if α (m' + 2) then xorCocycleRange g0 g1 g2 (m' + 1) z else false)`!
      have hrange_eq : ∀ z, cocycleLin g0 g1 g2 γ_new (m' + 1) z =
          xor (cocycleLin g0 g1 g2 γ' m' z) (if α (m' + 2) then xorCocycleRange g0 g1 g2 (m' + 1) z else false) := by
        intro z
        have hgen : ∀ k ≤ m', cocycleLin g0 g1 g2 γ_new k z =
            xor (cocycleLin g0 g1 g2 γ' k z) (if α (m' + 2) then xorCocycleRange g0 g1 g2 k z else false) := by
          intro k; induction k with
          | zero => intro _; by_cases ha : α (m' + 2) = true <;> simp [ha, cocycleLin, xorCocycleRange]
          | succ k ihk =>
            intro hk
            unfold cocycleLin xorCocycleRange
            rw [ihk (by omega)]
            have hγk : γ_new (k + 1) = xor (γ' (k + 1)) (α (m' + 2)) := by
              dsimp [γ_new]; simp [show k + 1 ≤ m' by omega]
            rw [hγk]
            by_cases ha : α (m' + 2) = true
            · simp only [ha, ↓reduceIte, Bool.xor_true]
              cases γ' (k + 1) <;> cases cocycleLin g0 g1 g2 γ' k z <;>
                cases xorCocycleRange g0 g1 g2 k z <;> cases cocycleB g0 g1 g2 (k + 1) z <;> rfl
            · have haf : α (m' + 2) = false := Bool.eq_false_iff.mpr ha
              simp only [haf, ↓reduceIte, Bool.false_eq_true, Bool.xor_false]
        change xor (cocycleLin g0 g1 g2 γ_new m' z) (if γ_new (m' + 1) then cocycleB g0 g1 g2 (m' + 1) z else false) =
          xor (cocycleLin g0 g1 g2 γ' m' z) (if α (m' + 2) then xor (xorCocycleRange g0 g1 g2 m' z) (cocycleB g0 g1 g2 (m' + 1) z) else false)
        rw [hgen m' (Nat.le_refl m')]
        have hγtop : γ_new (m' + 1) = α (m' + 2) := by dsimp [γ_new]; simp [show ¬ (m' + 1 ≤ m') by omega]
        rw [hγtop]
        by_cases ha : α (m' + 2) = true
        · simp only [ha, ↓reduceIte]
          cases cocycleLin g0 g1 g2 γ' m' z <;> cases xorCocycleRange g0 g1 g2 m' z <;> cases cocycleB g0 g1 g2 (m' + 1) z <;> rfl
        · have haf : α (m' + 2) = false := Bool.eq_false_iff.mpr ha
          simp [haf]
      simp only [Nat.add_sub_cancel]
      rw [hrange_eq (shn 2 x)]
      dsimp only [c0_new, c1_new, oddTop]
      by_cases hodd : (m' + 2) % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte]
        by_cases ha : α (m' + 2) = true
        · simp only [ha, ↓reduceIte, Bool.true_and]
          generalize cocycleLin g0 g1 g2 γ' m' (shn 2 x) = u1
          generalize xorCocycleRange g0 g1 g2 (m' + 1) (shn 2 x) = u2
          cases c0' <;> cases c1' <;> cases g1 <;> cases x 1 <;> cases u1 <;> cases u2 <;> rfl
        · have haf : α (m' + 2) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.xor_false]
      · simp only [hodd, decide_false, ↓reduceIte]
        by_cases ha : α (m' + 2) = true
        · simp only [ha, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.xor_false]
          cases c0' <;> cases c1' <;> cases x 1 <;>
            cases cocycleLin g0 g1 g2 γ' m' (shn 2 x) <;> cases xorCocycleRange g0 g1 g2 (m' + 1) (shn 2 x) <;> rfl
        · have haf : α (m' + 2) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.xor_false]

/-- Helper: if `f` has `HasANFDegLe 0 N f` (constant on `[0 .. N)`), then flipping any coordinate `< N`
does not change `f`, and by induction `f` agrees on any two inputs agreeing on `≥ N`! -/
private theorem hasANFDegLe_zero_eq (N : Nat) (f : (Nat → Bool) → Bool) (hf : HasANFDegLe 0 N f) :
    ∀ x y : Nat → Bool, (∀ i, N ≤ i → x i = y i) → f x = f y := by
  have hstep : ∀ k ≤ N, ∀ x y : Nat → Bool, (∀ i, k ≤ i → x i = y i) → f x = f y := by
    intro k; induction k with
    | zero =>
      intro _ x y hxy
      have : x = y := funext fun i => hxy i (Nat.zero_le i)
      rw [this]
    | succ k ihk =>
      intro hk x y hxy
      let x' : Nat → Bool := if x k = y k then x else flipAt x k
      have hfx : f x = f x' := by
        dsimp [x']; split
        · rfl
        · have hd := hf k (by omega) x; unfold dBit at hd
          cases h1 : f (flipAt x k) <;> cases h2 : f x <;> simp_all
      rw [hfx]; apply ihk (by omega)
      intro i hi
      by_cases hik : i = k
      · subst hik; dsimp [x']; split
        · assumption
        · unfold flipAt; simp; cases hx : x i <;> cases hy : y i <;> simp_all
      · have hgt : k + 1 ≤ i := by omega
        dsimp [x']; split
        · exact hxy i hgt
        · unfold flipAt; simp [hik]; exact hxy i hgt
  exact hstep N (Nat.le_refl N)

/-- Function `f : (Nat → Bool) → α` depends only on coordinates `< N`. -/
def DependsOnlyLt {α : Type} (N : Nat) (f : (Nat → Bool) → α) : Prop :=
  ∀ x y : Nat → Bool, (∀ i < N, x i = y i) → f x = f y

/-- General right-to-left surjectivity of `stepQlp g0 g1 g2` on finite prefixes `< N` for ANY quadratic left-permutive rule. -/
private def stepQlpInvAux (g0 g1 g2 : Bool) (N : Nat) (u out : Nat → Bool) : Nat → Nat → Bool
  | 0, i => if i < N then false else u (i - N)
  | rem + 1, i =>
    let pos := N - (rem + 1)
    if i < pos then false
    else if i = pos then
      let b1 := stepQlpInvAux g0 g1 g2 N u out rem (pos + 1)
      let b2 := stepQlpInvAux g0 g1 g2 N u out rem (pos + 2)
      xor (out pos) (nonlinear g0 g1 g2 b1 b2)
    else stepQlpInvAux g0 g1 g2 N u out rem i

private theorem stepQlp_prefix_surjective (g0 g1 g2 : Bool) (N : Nat) (u out : Nat → Bool) :
    ∃ x : Nat → Bool, ∀ i < N, stepQlp g0 g1 g2 (spliceTail N x u) i = out i := by
  have hstab : ∀ r1 r2, r1 ≤ r2 → r2 ≤ N → ∀ i, N - r1 ≤ i →
      stepQlpInvAux g0 g1 g2 N u out r2 i = stepQlpInvAux g0 g1 g2 N u out r1 i := by
    intro r1 r2 hle h2; induction r2 with
    | zero => intro i _; rw [show r1 = 0 by omega]
    | succ r2 ih =>
      intro i hi
      by_cases heq : r1 = r2 + 1
      · subst heq; rfl
      · change (if i < N - (r2 + 1) then false
          else if i = N - (r2 + 1) then
            xor (out (N - (r2 + 1))) (nonlinear g0 g1 g2 (stepQlpInvAux g0 g1 g2 N u out r2 (N - (r2 + 1) + 1)) (stepQlpInvAux g0 g1 g2 N u out r2 (N - (r2 + 1) + 2)))
          else stepQlpInvAux g0 g1 g2 N u out r2 i) = stepQlpInvAux g0 g1 g2 N u out r1 i
        simp only [show ¬ i < N - (r2 + 1) by omega, show i ≠ N - (r2 + 1) by omega, ↓reduceIte]
        exact ih (by omega) (by omega) i hi
  have hagree : ∀ rem, rem ≤ N → ∀ i, N - rem ≤ i →
      stepQlpInvAux g0 g1 g2 N u out rem i = spliceTail N (stepQlpInvAux g0 g1 g2 N u out N) u i := by
    intro rem hrem i hi; unfold spliceTail
    by_cases hlt : i < N
    · simp only [hlt, ↓reduceIte]; exact (hstab rem N hrem (Nat.le_refl N) i hi).symm
    · simp only [hlt, ↓reduceIte]
      have h0 := hstab 0 rem (Nat.zero_le rem) hrem i (by omega)
      rw [h0]; unfold stepQlpInvAux; simp [hlt]
  refine ⟨stepQlpInvAux g0 g1 g2 N u out N, fun i hi => ?_⟩
  unfold stepQlp qlpRule bxor spliceTail
  simp only [hi, ↓reduceIte]
  have hstep : stepQlpInvAux g0 g1 g2 N u out (N - i) i = stepQlpInvAux g0 g1 g2 N u out N i := by
    have := hagree (N - i) (by omega) i (by omega)
    unfold spliceTail at this; simp only [hi, ↓reduceIte] at this; exact this
  rw [← hstep]
  have hsucc : N - i = (N - i - 1) + 1 := by omega
  have hrec : stepQlpInvAux g0 g1 g2 N u out (N - i) i = stepQlpInvAux g0 g1 g2 N u out ((N - i - 1) + 1) i :=
    congrArg (fun r => stepQlpInvAux g0 g1 g2 N u out r i) hsucc
  rw [hrec]
  change xor (if i < N - ((N - i - 1) + 1) then false
    else if i = N - ((N - i - 1) + 1) then
      xor (out (N - ((N - i - 1) + 1)))
        (nonlinear g0 g1 g2 (stepQlpInvAux g0 g1 g2 N u out (N - i - 1) (N - ((N - i - 1) + 1) + 1))
                  (stepQlpInvAux g0 g1 g2 N u out (N - i - 1) (N - ((N - i - 1) + 1) + 2)))
    else stepQlpInvAux g0 g1 g2 N u out (N - i - 1) i) _ = out i
  split
  · exfalso; omega
  · split
    · have hb1 := hagree (N - i - 1) (by omega) (i + 1) (by omega)
      have hb2 := hagree (N - i - 1) (by omega) (i + 2) (by omega)
      rw [show N - ((N - i - 1) + 1) = i by omega, hb1, hb2]
      unfold spliceTail
      change xor (xor (out i) (nonlinear g0 g1 g2 (if i + 1 < N then stepQlpInvAux g0 g1 g2 N u out N (i + 1) else u (i + 1 - N))
        (if i + 2 < N then stepQlpInvAux g0 g1 g2 N u out N (i + 2) else u (i + 2 - N))))
        (nonlinear g0 g1 g2 (if i + 1 < N then stepQlpInvAux g0 g1 g2 N u out N (i + 1) else u (i + 1 - N))
          (if i + 2 < N then stepQlpInvAux g0 g1 g2 N u out N (i + 2) else u (i + 2 - N))) = out i
      cases out i <;> cases nonlinear g0 g1 g2 (if i + 1 < N then stepQlpInvAux g0 g1 g2 N u out N (i + 1) else u (i + 1 - N))
        (if i + 2 < N then stepQlpInvAux g0 g1 g2 N u out N (i + 2) else u (i + 2 - N)) <;> rfl
    · exfalso; omega

/-- Iterated `tauSlice g0 g1 g2 k N u` is surjective on coordinates `< N` for all `k`, `N`, and `u`. -/
private theorem tauSlice_surjective (g0 g1 g2 : Bool) : ∀ (k N : Nat) (u out : Nat → Bool),
    ∃ x : Nat → Bool, ∀ i < N, tauSlice g0 g1 g2 k N u x i = out i
  | 0, N, u, out => ⟨out, fun i hi => by unfold tauSlice iterQlp spliceTail; simp [hi]⟩
  | k + 1, N, u, out => by
    -- `iterQlp g0 g1 g2 (k + 1) y = stepQlp g0 g1 g2 (iterQlp g0 g1 g2 k y)`!
    -- For `i < N`, `(stepQlp g0 g1 g2 (iterQlp g0 g1 g2 k (spliceTail N x u))) i` depends on `(iterQlp g0 g1 g2 k ...) j` for `j < N + 2`,
    -- and for `j ≥ N`, `(iterQlp g0 g1 g2 k (spliceTail N x u)) j = (iterQlp g0 g1 g2 k u) (j - N)`!
    let uk : Nat → Bool := iterQlp g0 g1 g2 k u
    obtain ⟨mid, hmid⟩ := stepQlp_prefix_surjective g0 g1 g2 N uk out
    obtain ⟨x, hx⟩ := tauSlice_surjective g0 g1 g2 k N u mid
    refine ⟨x, fun i hi => ?_⟩
    unfold tauSlice at hx ⊢
    rw [iterQlp_succ_right, ← hmid i hi]
    unfold stepQlp qlpRule bxor
    have hagree : ∀ j, j < N + 2 → iterQlp g0 g1 g2 k (spliceTail N x u) j = spliceTail N mid uk j := by
      intro j _
      change iterQlp g0 g1 g2 k (spliceTail N x u) j = if j < N then mid j else uk (j - N)
      by_cases hj : j < N
      · simp only [hj, ↓reduceIte]; exact hx j hj
      · simp only [hj, ↓reduceIte]; dsimp [uk]
        have hsh : iterQlp g0 g1 g2 k (spliceTail N x u) j = iterQlp g0 g1 g2 k (shn N (spliceTail N x u)) (j - N) := by
          have := congrFun (iterQlp_shn g0 g1 g2 k N (spliceTail N x u)) (j - N)
          unfold shn at this; rw [show N + (j - N) = j by omega] at this; exact this.symm
        have htail : shn N (spliceTail N x u) = u := by
          funext r; unfold shn spliceTail; simp [show ¬ N + r < N by omega]
        rw [hsh, htail]
    rw [hagree i (by omega), hagree (i + 1) (by omega), hagree (i + 2) (by omega)]

set_option maxHeartbeats 600000 in
/-- Joint strong induction on ANF degree `d` proving the cocycle degree obstruction and slice flip-invariance theorems. -/
private theorem simultaneous_strong_f2_induction_AB (g0 g1 g2 : Bool) :
    ∀ d k : Nat, d + 1 ≤ k →
      (∀ m, d + 1 ≤ m → m ≤ k → ∀ N, boundNA k d ≤ N → ∀ (α : Nat → Bool), α m = true →
        ∀ (u : Nat → Bool) (A : (Nat → Bool) → Bool), DependsOnlyLt N A → HasANFDegLe d N A →
          ¬ HasANFDegLe d N (fun x => xor (cocycleLin g0 g1 g2 α m x) (A (tauSlice g0 g1 g2 k N u x)))) ∧
      (∀ N, boundLB k d ≤ N → ∀ (u : Nat → Bool) (A : (Nat → Bool) → Bool), DependsOnlyLt N A → HasANFDegLe d N A →
        HasANFDegLe d N (fun x => A (tauSlice g0 g1 g2 k N u x)) →
          HasANFDegLe 0 (N - boundLB k d) A) := by
  have hdep_dBit : ∀ (N i : Nat) (f : (Nat → Bool) → Bool), DependsOnlyLt N f → DependsOnlyLt N (dBit i f) := by
    intro N i f hf x y hxy; unfold dBit
    rw [hf x y hxy, hf (flipAt x i) (flipAt y i) (fun j hj => by
      unfold flipAt; by_cases h : j = i
      · subst h; simp [hxy j hj]
      · simp [h, hxy j hj])]
  have hdep_prepend : ∀ (N : Nat) (b : Bool) (f : (Nat → Bool) → Bool), DependsOnlyLt (N + 1) f →
      DependsOnlyLt N (fun x => f (fun i => if i = 0 then b else x (i - 1))) := by
    intro N b f hf x y hxy; apply hf; intro i hi
    by_cases h0 : i = 0; subst h0; rfl; simp [h0, hxy (i - 1) (by omega)]
  have hdep_fix : ∀ (M K : Nat) (v : Nat → Bool) (f : (Nat → Bool) → Bool), DependsOnlyLt (M + K) f →
      DependsOnlyLt M (fun x => f (spliceTail M x v)) := by
    intro M K v f hf x y hxy; apply hf; intro i hi; unfold spliceTail
    by_cases h : i < M; simp [h, hxy i h]; simp [h]
  intro d; induction d using Nat.strongRecOn with
  | ind d ihd =>
    intro k hk
    -- First prove `A(k, d, m)`!
    have hA : ∀ m, d + 1 ≤ m → m ≤ k → ∀ N, boundNA k d ≤ N → ∀ (α : Nat → Bool), α m = true →
        ∀ (u : Nat → Bool) (A : (Nat → Bool) → Bool), DependsOnlyLt N A → HasANFDegLe d N A →
          ¬ HasANFDegLe d N (fun x => xor (cocycleLin g0 g1 g2 α m x) (A (tauSlice g0 g1 g2 k N u x))) := by
      intro m hdm hmk N hN α hα u A hAdep hAdeg hFdeg
      cases d with
      | zero =>
        obtain ⟨x, hx_m, hx_lt⟩ := cocycleB_base_separation g0 g1 g2 m (by omega)
        have hN2m : 2 * m ≤ N := by unfold boundNA at hN; omega
        have hd_F := hFdeg (2 * m - 1) (by omega) x
        have htau_eq : ∀ i, N ≤ i → tauSlice g0 g1 g2 k N u (flipAt x (2 * m - 1)) i = tauSlice g0 g1 g2 k N u x i := by
          intro i hi; unfold tauSlice
          apply iterQlp_cone_depend; intro j hj _; unfold spliceTail; simp [show ¬ j < N by omega]
        have hA_eq := hasANFDegLe_zero_eq N A hAdeg _ _ htau_eq
        have hlin_d : dBit (2 * m - 1) (cocycleLin g0 g1 g2 α m) x = true := by
          have hlt_zero : ∀ r < m, dBit (2 * m - 1) (cocycleLin g0 g1 g2 α r) x = false := by
            intro r; induction r with
            | zero => intro _; simp [dBit, cocycleLin]
            | succ r ihr =>
              intro hr
              have h1 := ihr (by omega); have h2 := hx_lt (r + 1) hr
              unfold dBit at h1 h2 ⊢; unfold cocycleLin
              cases hαr : α (r + 1)
              · simp [h1]
              · simp only [↓reduceIte]
                cases hA1 : cocycleLin g0 g1 g2 α r (flipAt x (2 * m - 1)) <;> cases hA2 : cocycleLin g0 g1 g2 α r x <;>
                  cases hB1 : cocycleB g0 g1 g2 (r + 1) (flipAt x (2 * m - 1)) <;> cases hB2 : cocycleB g0 g1 g2 (r + 1) x <;>
                  simp_all
          have hpre := hlt_zero (m - 1) (by omega)
          have hm_eq : m = (m - 1) + 1 := by omega
          unfold dBit
          have h1 : cocycleLin g0 g1 g2 α m (flipAt x (2 * m - 1)) = cocycleLin g0 g1 g2 α ((m - 1) + 1) (flipAt x (2 * m - 1)) :=
            congrArg (fun r => cocycleLin g0 g1 g2 α r (flipAt x (2 * m - 1))) hm_eq
          have h2 : cocycleLin g0 g1 g2 α m x = cocycleLin g0 g1 g2 α ((m - 1) + 1) x :=
            congrArg (fun r => cocycleLin g0 g1 g2 α r x) hm_eq
          rw [h1, h2]; unfold cocycleLin; rw [← hm_eq, hα]; simp only [↓reduceIte]
          unfold dBit at hpre hx_m
          have hxor4 : ∀ a1 a2 b1 b2 : Bool, xor a1 a2 = false → xor b1 b2 = true → xor (xor a1 b1) (xor a2 b2) = true := by
            decide
          exact hxor4 _ _ _ _ hpre hx_m
        unfold dBit at hd_F hlin_d; dsimp only at hd_F; rw [hA_eq] at hd_F
        have hxor3 : ∀ a1 a2 b : Bool, xor a1 a2 = true → xor (xor a1 b) (xor a2 b) = false → False := by
          decide
        exact hxor3 _ _ _ hlin_d hd_F
      | succ d' =>
        have hN_pos : 1 ≤ N := by
          cases d' <;> unfold boundNA at hN <;> omega
        have hd0_F : HasANFDegLe d' N (dBit 0 (fun x => xor (cocycleLin g0 g1 g2 α m x) (A (tauSlice g0 g1 g2 k N u x)))) :=
          hFdeg 0 (by omega)
        obtain ⟨c0v, c1v, γ, hγm, hd0_lin⟩ := dBit0_cocycleLin g0 g1 g2 α m (by omega)
        have hd0_eq : dBit 0 (fun x => xor (cocycleLin g0 g1 g2 α m x) (A (tauSlice g0 g1 g2 k N u x))) =
            fun x => xor (xor (xor c0v (c1v && x 1)) (cocycleLin g0 g1 g2 γ (m - 1) (shn 2 x)))
                         (dBit 0 A (tauSlice g0 g1 g2 k N u x)) := by
          funext x; unfold dBit; dsimp only
          rw [tauSlice_flipAt_zero g0 g1 g2 k N hN_pos u x]
          have h1 := hd0_lin x; unfold dBit at h1
          rw [← h1]
          cases cocycleLin g0 g1 g2 α m (flipAt x 0) <;> cases cocycleLin g0 g1 g2 α m x <;>
            cases A (flipAt (tauSlice g0 g1 g2 k N u x) 0) <;> cases A (tauSlice g0 g1 g2 k N u x) <;> rfl
        rw [hd0_eq] at hd0_F
        cases d' with
        | zero =>
          have hN2 : boundNA k 0 ≤ N - 2 := by unfold boundNA at hN ⊢; omega
          have hN_ge2 : 2 ≤ N := by unfold boundNA at hN; omega
          have hfix0 := hasANFDegLe_prepend false 0 (N - 1) _ (by rwa [show N - 1 + 1 = N by omega])
          have hfix01 := hasANFDegLe_prepend false 0 (N - 2) _ (by rwa [show N - 2 + 1 = N - 1 by omega])
          have hconst_A : HasANFDegLe 0 (N - 2) (fun z => xor c0v (dBit 0 A (tauSlice g0 g1 g2 k N u
              (fun i => if i = 0 then false else if i - 1 = 0 then false else z (i - 1 - 1))))) := by
            intro i hi z
            change xor (xor c0v (dBit 0 A (tauSlice g0 g1 g2 k N u (fun r => if r = 0 then false else if r - 1 = 0 then false else flipAt z i (r - 1 - 1)))))
                       (xor c0v (dBit 0 A (tauSlice g0 g1 g2 k N u (fun r => if r = 0 then false else if r - 1 = 0 then false else z (r - 1 - 1))))) = false
            have hteq : ∀ j, N ≤ j →
                tauSlice g0 g1 g2 k N u (fun r => if r = 0 then false else if r - 1 = 0 then false else flipAt z i (r - 1 - 1)) j =
                tauSlice g0 g1 g2 k N u (fun r => if r = 0 then false else if r - 1 = 0 then false else z (r - 1 - 1)) j := by
              intro j hj; unfold tauSlice
              apply iterQlp_cone_depend; intro r hr _; unfold spliceTail; simp [show ¬ r < N by omega]
            have hAe := hasANFDegLe_zero_eq N (dBit 0 A) (hAdeg 0 (by omega)) _ _ hteq
            rw [hAe]; cases c0v <;> cases dBit 0 A _ <;> rfl
          have hcomb := hasANFDegLe_xor 0 (N - 2) _ _ hfix01 hconst_A
          have hsimp : (fun z => xor (xor (xor c0v (c1v && (if (1 : Nat) = 0 then false else if 1 - 1 = 0 then false else z (1 - 1 - 1))))
                          (cocycleLin g0 g1 g2 γ (m - 1) (shn 2 (fun i => if i = 0 then false else if i - 1 = 0 then false else z (i - 1 - 1)))))
                          (dBit 0 A (tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else if i - 1 = 0 then false else z (i - 1 - 1))))) =
                       fun z => xor (cocycleLin g0 g1 g2 γ (m - 1) z)
                          (xor c0v (dBit 0 A (tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else if i - 1 = 0 then false else z (i - 1 - 1))))) := by
            funext z
            have hsh : shn 2 (fun i => if i = 0 then false else if i - 1 = 0 then false else z (i - 1 - 1)) = z := by
              funext j; unfold shn; simp
            rw [hsh]; simp
            cases c0v <;> cases cocycleLin g0 g1 g2 γ (m - 1) z <;> cases dBit 0 A _ <;> rfl
          have hzero : HasANFDegLe 0 (N - 2) (fun z => xor (cocycleLin g0 g1 g2 γ (m - 1) z) ((fun _ => false) (tauSlice g0 g1 g2 k (N - 2) u z))) := by
            have heq_f : (fun z => xor (cocycleLin g0 g1 g2 γ (m - 1) z) false) =
                fun z => xor (xor (xor (xor c0v (c1v && (if (1 : Nat) = 0 then false else if 1 - 1 = 0 then false else z (1 - 1 - 1))))
                          (cocycleLin g0 g1 g2 γ (m - 1) (shn 2 (fun i => if i = 0 then false else if i - 1 = 0 then false else z (i - 1 - 1)))))
                          (dBit 0 A (tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else if i - 1 = 0 then false else z (i - 1 - 1)))))
                          (xor c0v (dBit 0 A (tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else if i - 1 = 0 then false else z (i - 1 - 1))))) := by
              funext z; rw [congrFun hsimp z]
              cases cocycleLin g0 g1 g2 γ (m - 1) z <;> cases xor c0v (dBit 0 A _) <;> rfl
            exact heq_f ▸ hcomb
          exact (ihd 0 (by omega) k (by omega)).1 (m - 1) (by omega) (by omega) (N - 2) hN2 γ (by rw [hγm (by omega)]; exact hα) u (fun _ => false) (fun _ _ _ => rfl) (hasANFDegLe_const 0 _ false) hzero
        | succ d'' =>
          let A0 := dBit 0 A
          have hA0_indep0 : ∀ w, A0 (flipAt w 0) = A0 w := by
            intro w; unfold A0 dBit
            have hff : flipAt (flipAt w 0) 0 = w := by
              funext j; unfold flipAt; by_cases hj : j = 0 <;> simp [hj]
            rw [hff]; cases A w <;> cases A (flipAt w 0) <;> rfl
          let A1 (w' : Nat → Bool) : Bool := A0 (fun i => if i = 0 then false else w' (i - 1))
          have hA1_dep : DependsOnlyLt (N - 1) A1 :=
            hdep_prepend (N - 1) false A0 (by rw [show N - 1 + 1 = N by omega]; exact hdep_dBit N 0 A hAdep)
          have hA1_deg : HasANFDegLe (d'' + 1) (N - 1) A1 :=
            hasANFDegLe_prepend false (d'' + 1) (N - 1) A0 (by rw [show N - 1 + 1 = N by omega]; exact hAdeg 0 (by omega))
          have hA0_eq_A1 : ∀ x', A0 (tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else x' (i - 1))) =
              A1 (tauSlice g0 g1 g2 k (N - 1) u x') := by
            intro x'
            have hsh := tauSlice_prepend_shn1 g0 g1 g2 k (N - 1) u x' false
            rw [show N - 1 + 1 = N by omega] at hsh
            have hrew : (fun i => if i = 0 then false else tauSlice g0 g1 g2 k (N - 1) u x' (i - 1)) =
                if tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else x' (i - 1)) 0 = false
                then tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else x' (i - 1))
                else flipAt (tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else x' (i - 1))) 0 := by
              funext i; by_cases hi : i = 0
              · subst hi; simp only [↓reduceIte]
                split
                · rename_i h0; exact h0.symm
                · rename_i h0; unfold flipAt; simp only [↓reduceIte]
                  rw [(by cases h' : tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else x' (i - 1)) 0 <;> simp_all :
                    tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else x' (i - 1)) 0 = true)]; rfl
              · simp only [hi, ↓reduceIte]
                have := congrFun hsh (i - 1); unfold shn at this
                rw [show 1 + (i - 1) = i by omega] at this
                split
                · exact this.symm
                · unfold flipAt; simp only [hi, ↓reduceIte]; exact this.symm
            dsimp [A1]; rw [hrew]; split
            · rfl
            · exact (hA0_indep0 _).symm
          have hF1 : HasANFDegLe (d'' + 1) (N - 1)
              (fun x' => xor (xor (xor c0v (c1v && x' 0)) (cocycleLin g0 g1 g2 γ (m - 1) (shn 1 x')))
                             (A1 (tauSlice g0 g1 g2 k (N - 1) u x'))) := by
            have hpre := hasANFDegLe_prepend false (d'' + 1) (N - 1) _ (by rw [show N - 1 + 1 = N by omega]; exact hd0_F)
            have heq : (fun x' => xor (xor (xor c0v (c1v && x' 0)) (cocycleLin g0 g1 g2 γ (m - 1) (shn 1 x')))
                             (A1 (tauSlice g0 g1 g2 k (N - 1) u x'))) =
                       (fun x' => xor (xor (xor c0v (c1v && (if (1 : Nat) = 0 then false else x' (1 - 1))))
                             (cocycleLin g0 g1 g2 γ (m - 1) (shn 2 (fun i => if i = 0 then false else x' (i - 1)))))
                             (A0 (tauSlice g0 g1 g2 k N u (fun i => if i = 0 then false else x' (i - 1))))) := by
              funext x'; rw [hA0_eq_A1 x']
              have hsh : shn 2 (fun i => if i = 0 then false else x' (i - 1)) = shn 1 x' := by
                funext j; unfold shn; simp
              rw [hsh]; rfl
            rw [heq]; exact hpre
          have hd0_F1 := hF1 0 (by unfold boundNA at hN; omega)
          have hN1_pos : 1 ≤ N - 1 := by unfold boundNA at hN; omega
          have hd0_A1_tau : HasANFDegLe d'' (N - 1) (fun x' => dBit 0 A1 (tauSlice g0 g1 g2 k (N - 1) u x')) := by
            have hconst := hasANFDegLe_const d'' (N - 1) c1v
            have hcomb := hasANFDegLe_xor d'' (N - 1) _ _ hd0_F1 hconst
            have heq : (fun x' => dBit 0 A1 (tauSlice g0 g1 g2 k (N - 1) u x')) =
                fun x' => xor (dBit 0 (fun y => xor (xor (xor c0v (c1v && y 0)) (cocycleLin g0 g1 g2 γ (m - 1) (shn 1 y)))
                                                   (A1 (tauSlice g0 g1 g2 k (N - 1) u y))) x') c1v := by
              funext x'; unfold dBit; dsimp only
              rw [tauSlice_flipAt_zero g0 g1 g2 k (N - 1) hN1_pos u x']
              have hsh : shn 1 (flipAt x' 0) = shn 1 x' := by
                funext j; unfold shn flipAt; simp
              have hfl0 : flipAt x' 0 0 = !x' 0 := by unfold flipAt; simp
              rw [hsh, hfl0]
              cases c0v <;> cases c1v <;> cases x' 0 <;> cases cocycleLin g0 g1 g2 γ (m - 1) (shn 1 x') <;>
                cases A1 (flipAt (tauSlice g0 g1 g2 k (N - 1) u x') 0) <;> cases A1 (tauSlice g0 g1 g2 k (N - 1) u x') <;> rfl
            rw [heq]; exact hcomb
          have hN_eq : boundNA k (d'' + 1 + 1) = boundNA k (d'' + 1) + boundLB k d'' + 2 := by
            rw [boundNA]; rfl
          have hN_LB : boundLB k d'' ≤ N - 1 := by omega
          have hB_res := (ihd d'' (by omega) k (by omega)).2 (N - 1) hN_LB u (dBit 0 A1) (hdep_dBit (N - 1) 0 A1 hA1_dep) (hA1_deg 0 (by omega)) hd0_A1_tau
          let M := N - 1 - boundLB k d''
          have hM_def : M = N - 1 - boundLB k d'' := rfl
          have hM_ge : boundNA k (d'' + 1) + 1 ≤ M := by omega
          let zeroTail : Nat → Bool := fun _ => false
          let u_fixed : Nat → Bool := fun j => tauSlice g0 g1 g2 k (N - 1) u zeroTail (j + M)
          let u_in : Nat → Bool := spliceTail (boundLB k d'') zeroTail u
          have htau_M : ∀ x', tauSlice g0 g1 g2 k (N - 1) u (spliceTail M x' zeroTail) =
              spliceTail M (tauSlice g0 g1 g2 k M u_in x') u_fixed := by
            intro x'; funext j
            change tauSlice g0 g1 g2 k (N - 1) u (spliceTail M x' zeroTail) j =
              if j < M then tauSlice g0 g1 g2 k M u_in x' j else u_fixed (j - M)
            by_cases hj : j < M
            · simp only [hj, ↓reduceIte]; unfold tauSlice
              apply iterQlp_cone_depend; intro r hr _
              dsimp only [u_in]; unfold spliceTail
              by_cases hrM : r < M
              · simp only [hrM, ↓reduceIte, show r < N - 1 by omega]
              · by_cases hrN : r < N - 1
                · simp only [hrM, hrN, ↓reduceIte, show r - M < boundLB k d'' by omega]
                · simp only [hrM, hrN, ↓reduceIte, show ¬ r - M < boundLB k d'' by omega, show r - M - boundLB k d'' = r - (N - 1) by omega]
            · simp only [hj, ↓reduceIte]; dsimp [u_fixed]; rw [show j - M + M = j by omega]
              unfold tauSlice
              apply iterQlp_cone_depend; intro r hr _
              unfold spliceTail; by_cases hrN : r < N - 1
              · simp only [hrN, ↓reduceIte, show ¬ r < M by omega]; rfl
              · simp only [hrN, ↓reduceIte]
          let cTop' : Bool := dBit 0 A1 (spliceTail M zeroTail u_fixed)
          have hA1_lin0' : ∀ y : Nat → Bool,
              A1 (spliceTail M y u_fixed) =
              xor (cTop' && y 0) (A1 (spliceTail M (fun i => if i = 0 then false else y i) u_fixed)) := by
            intro y
            have hconst := hasANFDegLe_zero_eq M (dBit 0 A1) hB_res (spliceTail M y u_fixed) (spliceTail M zeroTail u_fixed)
              (fun j hj => by unfold spliceTail; simp [show ¬ j < M by omega])
            by_cases h0 : y 0 = false
            · have heq : (fun i => if i = 0 then false else y i) = y := by
                funext i; by_cases hi : i = 0; subst hi; simp [h0]; simp [hi]
              rw [heq, h0]; simp
            · have h0t : y 0 = true := by cases h' : y 0 <;> simp_all
              have hfl : spliceTail M (fun i => if i = 0 then false else y i) u_fixed = flipAt (spliceTail M y u_fixed) 0 := by
                funext i; unfold spliceTail flipAt
                by_cases hi : i = 0
                · subst hi; simp [show 0 < M by omega, h0t]
                · simp [hi]
              rw [hfl, h0t]; dsimp [cTop']; rw [← hconst]; unfold dBit
              cases A1 (flipAt (spliceTail M y u_fixed) 0) <;> cases A1 (spliceTail M y u_fixed) <;> rfl
          have hF1_M := hasANFDegLe_fix_high M (boundLB k d'') zeroTail (d'' + 1) _
            (by rw [show M + boundLB k d'' = N - 1 by omega]; exact hF1)
          have hF2 := hasANFDegLe_prepend false (d'' + 1) (M - 1) _
            (by rw [show M - 1 + 1 = M by omega]; exact hF1_M)
          let A2 (w'' : Nat → Bool) : Bool := A1 (spliceTail M (fun i => if i = 0 then false else w'' (i - 1)) u_fixed)
          have hA2_dep : DependsOnlyLt (M - 1) A2 :=
            hdep_prepend (M - 1) false _ (by rw [show M - 1 + 1 = M by omega]; exact hdep_fix M (boundLB k d'') u_fixed A1 (by rw [show M + boundLB k d'' = N - 1 by omega]; exact hA1_dep))
          have hA2_deg : HasANFDegLe (d'' + 1) (M - 1) A2 := by
            have h1 := hasANFDegLe_fix_high M (boundLB k d'') u_fixed (d'' + 1) A1
              (by rw [show M + boundLB k d'' = N - 1 by omega]; exact hA1_deg)
            exact hasANFDegLe_prepend false (d'' + 1) (M - 1) _ (by rw [show M - 1 + 1 = M by omega]; exact h1)
          let mTop : Nat := if cTop' then k else m - 1
          let δ (r : Nat) : Bool := if cTop' then (if r ≤ m - 1 then γ r else decide (r = k)) else γ r
          have hmTop_lo : (d'' + 1) + 1 ≤ mTop := by dsimp [mTop]; split <;> omega
          have hmTop_hi : mTop ≤ k := by dsimp [mTop]; split <;> omega
          have hδ_top : δ mTop = true := by
            dsimp [mTop, δ]; split
            · simp [show ¬ k ≤ m - 1 by omega]
            · rw [hγm (by omega)]; exact hα
          have hδ_eq : ∀ z, cocycleLin g0 g1 g2 δ mTop z = xor (cocycleLin g0 g1 g2 γ (m - 1) z) (cTop' && cocycleB g0 g1 g2 k z) := by
            intro z; cases hcT : cTop'
            · dsimp [mTop, δ]; simp [hcT]
            · dsimp [mTop, δ]; simp only [hcT, ↓reduceIte, Bool.true_and]
              have hsplit_lin : ∀ r, m - 1 ≤ r → r < k →
                  cocycleLin g0 g1 g2 (fun j => if j ≤ m - 1 then γ j else decide (j = k)) r z = cocycleLin g0 g1 g2 γ (m - 1) z := by
                intro r; induction r with
                | zero => intro h _; omega
                | succ r ihr =>
                  intro h1 h2
                  by_cases heq : r + 1 = m - 1
                  · rw [heq]
                    have hpre : ∀ s ≤ m - 1, cocycleLin g0 g1 g2 (fun j => if j ≤ m - 1 then γ j else decide (j = k)) s z = cocycleLin g0 g1 g2 γ s z := by
                      intro s; induction s with
                      | zero => intro _; rfl
                      | succ s ihs => intro hs; unfold cocycleLin; rw [ihs (by omega)]; simp [hs]
                    exact hpre (m - 1) (Nat.le_refl _)
                  · rw [cocycleLin, ihr (by omega) (by omega)]
                    simp [show ¬ r + 1 ≤ m - 1 by omega, show r + 1 ≠ k by omega]
              have hk_eq : k = (k - 1) + 1 := by omega
              have hstep_k : cocycleLin g0 g1 g2 (fun j => if j ≤ m - 1 then γ j else decide (j = k)) k z =
                  xor (cocycleLin g0 g1 g2 (fun j => if j ≤ m - 1 then γ j else decide (j = k)) (k - 1) z)
                      (if (if k ≤ m - 1 then γ k else decide (k = k)) then cocycleB g0 g1 g2 k z else false) := by
                have h1 : cocycleLin g0 g1 g2 (fun j => if j ≤ m - 1 then γ j else decide (j = k)) k z =
                    cocycleLin g0 g1 g2 (fun j => if j ≤ m - 1 then γ j else decide (j = k)) ((k - 1) + 1) z :=
                  congrArg (fun r => cocycleLin g0 g1 g2 (fun j => if j ≤ m - 1 then γ j else decide (j = k)) r z) hk_eq
                rw [h1, cocycleLin, ← hk_eq]
              rw [hstep_k, hsplit_lin (k - 1) (by omega) (by omega)]
              simp [show ¬ k ≤ m - 1 by omega]
          have hM1_2k : 2 * k ≤ M - 1 := by
            have hNA_ge : ∀ d0, 2 * k ≤ boundNA k d0 := by
              intro d0; induction d0 using Nat.strongRecOn with
              | ind d0 ih0 =>
                cases d0 with
                | zero => unfold boundNA; omega
                | succ d1 => cases d1 with | zero => unfold boundNA; omega | succ d2 => unfold boundNA; have := ih0 (d2 + 1) (by omega); omega
            have := hNA_ge (d'' + 1); omega
          have hcontra_deg : HasANFDegLe (d'' + 1) (M - 1)
              (fun z => xor (cocycleLin g0 g1 g2 δ mTop z) (A2 (tauSlice g0 g1 g2 k (M - 1) u_in z))) := by
            have hconst0 := hasANFDegLe_const (d'' + 1) (M - 1) c0v
            have hcomb := hasANFDegLe_xor (d'' + 1) (M - 1) _ _ hF2 hconst0
            have heq : (fun z => xor (cocycleLin g0 g1 g2 δ mTop z) (A2 (tauSlice g0 g1 g2 k (M - 1) u_in z))) =
                fun z => xor (xor (xor (xor c0v (c1v && spliceTail M (fun i => if i = 0 then false else z (i - 1)) zeroTail 0))
                                       (cocycleLin g0 g1 g2 γ (m - 1) (shn 1 (spliceTail M (fun i => if i = 0 then false else z (i - 1)) zeroTail))))
                                  (A1 (tauSlice g0 g1 g2 k (N - 1) u (spliceTail M (fun i => if i = 0 then false else z (i - 1)) zeroTail)))) c0v := by
              funext z
              rw [htau_M, hA1_lin0', hδ_eq z]
              have hsp0 : spliceTail M (fun i => if i = 0 then false else z (i - 1)) zeroTail 0 = false := by
                unfold spliceTail; simp [show 0 < M by omega]
              have hlin_z : cocycleLin g0 g1 g2 γ (m - 1) (shn 1 (spliceTail M (fun i => if i = 0 then false else z (i - 1)) zeroTail)) =
                            cocycleLin g0 g1 g2 γ (m - 1) z := by
                have hgen : ∀ r ≤ m - 1, cocycleLin g0 g1 g2 γ r (shn 1 (spliceTail M (fun i => if i = 0 then false else z (i - 1)) zeroTail)) = cocycleLin g0 g1 g2 γ r z := by
                  intro r; induction r with
                  | zero => intro _; rfl
                  | succ r ihr =>
                    intro hr; unfold cocycleLin; rw [ihr (by omega)]
                    congr 1; split
                    · apply cocycleB_depend; intro i hi; unfold shn spliceTail; simp [show 1 + i < M by omega]
                    · rfl
                exact hgen (m - 1) (Nat.le_refl _)
              have htau0 : tauSlice g0 g1 g2 k M u_in (fun i => if i = 0 then false else z (i - 1)) 0 = cocycleB g0 g1 g2 k z := by
                unfold tauSlice; rw [iterQlp_zero_eq_xor_cocycleB]
                have hs0 : spliceTail M (fun i => if i = 0 then false else z (i - 1)) u_in 0 = false := by
                  unfold spliceTail; simp [show 0 < M by omega]
                rw [hs0, Bool.false_xor]
                apply cocycleB_depend; intro i hi; unfold shn spliceTail; simp [show 1 + i < M by omega]
              have htau_sh : (fun i => if i = 0 then false else tauSlice g0 g1 g2 k M u_in (fun j => if j = 0 then false else z (j - 1)) i) =
                             (fun i => if i = 0 then false else tauSlice g0 g1 g2 k (M - 1) u_in z (i - 1)) := by
                funext i; by_cases hi : i = 0
                · subst hi; rfl
                · simp only [hi, ↓reduceIte]
                  have hsh := tauSlice_prepend_shn1 g0 g1 g2 k (M - 1) u_in z false
                  rw [show M - 1 + 1 = M by omega] at hsh
                  have := congrFun hsh (i - 1); unfold shn at this
                  rw [show 1 + (i - 1) = i by omega] at this; exact this
              rw [hsp0, hlin_z, htau0, htau_sh]; dsimp only [A2]
              cases c0v <;> cases c1v <;> cases cocycleLin g0 g1 g2 γ (m - 1) z <;>
                cases cTop' <;> cases cocycleB g0 g1 g2 k z <;> cases A1 _ <;> rfl
            rw [heq]; exact hcomb
          exact (ihd (d'' + 1) (by omega) k (by omega)).1 mTop hmTop_lo hmTop_hi (M - 1) (by omega) δ hδ_top u_in A2 hA2_dep hA2_deg hcontra_deg
    -- Now prove `B(k, d)` from `hA` and `ihd (d - 1)`!
    refine ⟨hA, ?_⟩
    intro N hN u A hAdep hAdeg hAtau
    cases d with
    | zero =>
      have hLB0 : boundLB k 0 = 0 := by unfold boundLB boundNA.boundLB; rfl
      rw [hLB0, Nat.sub_zero]; exact hAdeg
    | succ d' =>
      -- Step 1: Prove `dBit 0 A' w = false` for ANY `N' ≥ boundLB k (d' + 1)` and any `A'` with `DependsOnlyLt N' A'`!
      have hB_zero : ∀ (N' : Nat), boundLB k (d' + 1) ≤ N' → ∀ (u' : Nat → Bool) (A' : (Nat → Bool) → Bool),
          DependsOnlyLt N' A' → HasANFDegLe (d' + 1) N' A' →
          HasANFDegLe (d' + 1) N' (fun x => A' (tauSlice g0 g1 g2 k N' u' x)) →
          ∀ w, dBit 0 A' w = false := by
        intro N' hN' u' A' hA'dep hA'deg hA'tau w
        have hLB_step : boundLB k (d' + 1) = boundLB k d' + boundNA k (d' + 1) + 1 := by
          cases d' with
          | zero => unfold boundLB boundNA.boundLB boundNA; omega
          | succ d'' => rw [boundLB, boundNA.boundLB]; rfl
        have hN'_pos : 1 ≤ N' := by omega
        have hd0_tau : HasANFDegLe d' N' (fun x => dBit 0 A' (tauSlice g0 g1 g2 k N' u' x)) := by
          have h := hA'tau 0 (by omega)
          have heq : dBit 0 (fun x => A' (tauSlice g0 g1 g2 k N' u' x)) = fun x => dBit 0 A' (tauSlice g0 g1 g2 k N' u' x) := by
            funext x; unfold dBit; dsimp only; rw [tauSlice_flipAt_zero g0 g1 g2 k N' hN'_pos u' x]
          rw [heq] at h; exact h
        have hN'_prev : boundLB k d' ≤ N' := by omega
        have hconst := (ihd d' (by omega) k (by omega)).2 N' hN'_prev u' (dBit 0 A') (hdep_dBit N' 0 A' hA'dep) (hA'deg 0 (by omega)) hd0_tau
        let M := N' - boundLB k d'
        have hM_def : M = N' - boundLB k d' := rfl
        have hM_ge : boundNA k (d' + 1) + 1 ≤ M := by omega
        by_cases hval : dBit 0 A' w = false
        · exact hval
        · exfalso
          have htrue : dBit 0 A' w = true := by cases h' : dBit 0 A' w <;> simp_all
          -- Use `tauSlice_surjective` on `boundLB k d'` coordinates (`[M .. N')`) with tail `u'` to find `x_hi`
          -- such that `tauSlice g0 g1 g2 k (boundLB k d') u' x_hi` matches `shn M w` on `< boundLB k d'`!
          obtain ⟨x_hi, hx_hi⟩ := tauSlice_surjective g0 g1 g2 k (boundLB k d') u' (shn M w)
          let u_in : Nat → Bool := spliceTail (boundLB k d') x_hi u'
          -- For ANY `x` on `< M`, `tauSlice g0 g1 g2 k N' u' (spliceTail M x x_hi)` agrees on `< M` with `tauSlice g0 g1 g2 k M u_in x`,
          -- and agrees on `[M .. N')` with `w`!
          have htau_match : ∀ x i, i < N' →
              tauSlice g0 g1 g2 k N' u' (spliceTail M x x_hi) i =
              spliceTail M (tauSlice g0 g1 g2 k M u_in x) (shn M w) i := by
            intro x i hi
            change tauSlice g0 g1 g2 k N' u' (spliceTail M x x_hi) i =
              if i < M then tauSlice g0 g1 g2 k M u_in x i else shn M w (i - M)
            by_cases hiM : i < M
            · simp only [hiM, ↓reduceIte]; unfold tauSlice
              apply iterQlp_cone_depend; intro r hr _; dsimp only [u_in]; unfold spliceTail
              by_cases hrM : r < M
              · simp only [hrM, ↓reduceIte, show r < N' by omega]
              · by_cases hrN : r < N'
                · simp only [hrM, hrN, ↓reduceIte, show r - M < boundLB k d' by omega]
                · simp only [hrM, hrN, ↓reduceIte, show ¬ r - M < boundLB k d' by omega, show r - M - boundLB k d' = r - N' by omega]
            · simp only [hiM, ↓reduceIte]
              have h1 : tauSlice g0 g1 g2 k N' u' (spliceTail M x x_hi) i = tauSlice g0 g1 g2 k (boundLB k d') u' x_hi (i - M) := by
                unfold tauSlice
                have hsh := congrFun (iterQlp_shn g0 g1 g2 k M (spliceTail N' (spliceTail M x x_hi) u')) (i - M)
                unfold shn at hsh; rw [show M + (i - M) = i by omega] at hsh; rw [← hsh]
                apply iterQlp_cone_depend; intro r hr _
                change spliceTail N' (spliceTail M x x_hi) u' (M + r) = spliceTail (boundLB k d') x_hi u' r
                unfold spliceTail
                by_cases hrL : r < boundLB k d'
                · simp only [hrL, ↓reduceIte, show M + r < N' by omega, show ¬ M + r < M by omega, show M + r - M = r by omega]
                · simp only [hrL, ↓reduceIte, show ¬ M + r < N' by omega, show M + r - N' = r - boundLB k d' by omega]
              rw [h1, hx_hi (i - M) (by omega)]
          -- Thus on `y = tauSlice g0 g1 g2 k M u_in x`, `dBit 0 A' (spliceTail M y (shn M w)) = dBit 0 A' w = true`!
          have hA'_lin : ∀ y : Nat → Bool,
              A' (spliceTail M y (shn M w)) =
              xor (y 0) (A' (spliceTail M (fun i => if i = 0 then false else y i) (shn M w))) := by
            intro y
            have hd_eq : dBit 0 A' (spliceTail M y (shn M w)) = true := by
              rw [← htrue]
              have h1 := hasANFDegLe_zero_eq M (dBit 0 A') hconst (spliceTail M y (shn M w)) w
                (fun j hj => by unfold spliceTail shn; simp [show ¬ j < M by omega, show M + (j - M) = j by omega])
              exact h1
            by_cases h0 : y 0 = false
            · have heq : (fun i => if i = 0 then false else y i) = y := by
                funext i; by_cases hi : i = 0; subst hi; simp [h0]; simp [hi]
              rw [heq, h0]; simp
            · have h0t : y 0 = true := by cases h' : y 0 <;> simp_all
              have hfl : spliceTail M (fun i => if i = 0 then false else y i) (shn M w) = flipAt (spliceTail M y (shn M w)) 0 := by
                funext i; unfold spliceTail flipAt
                by_cases hi : i = 0
                · subst hi; simp [show 0 < M by omega, h0t]
                · simp [hi]
              rw [hfl, h0t]; unfold dBit at hd_eq
              have hxor : ∀ a b : Bool, xor a b = true → b = xor true a := by decide
              exact hxor _ _ hd_eq
          -- Now restrict `hA'tau` to `x = spliceTail M (prepend false z) x_hi` (on `M - 1 ≥ boundNA k (d' + 1)` bits)!
          have hF_M := hasANFDegLe_fix_high M (boundLB k d') x_hi (d' + 1) _
            (by rw [show M + boundLB k d' = N' by omega]; exact hA'tau)
          have hF_z := hasANFDegLe_prepend false (d' + 1) (M - 1) _
            (by rw [show M - 1 + 1 = M by omega]; exact hF_M)
          let A2 (w'' : Nat → Bool) : Bool := A' (spliceTail M (fun i => if i = 0 then false else w'' (i - 1)) (shn M w))
          have hA2_dep : DependsOnlyLt (M - 1) A2 :=
            hdep_prepend (M - 1) false _ (by rw [show M - 1 + 1 = M by omega]; exact hdep_fix M (boundLB k d') (shn M w) A' (by rw [show M + boundLB k d' = N' by omega]; exact hA'dep))
          have hA2_deg : HasANFDegLe (d' + 1) (M - 1) A2 := by
            have h1 := hasANFDegLe_fix_high M (boundLB k d') (shn M w) (d' + 1) A'
              (by rw [show M + boundLB k d' = N' by omega]; exact hA'deg)
            exact hasANFDegLe_prepend false (d' + 1) (M - 1) _ (by rw [show M - 1 + 1 = M by omega]; exact h1)
          -- Define `α_k r := decide (r = k)`, so `cocycleLin g0 g1 g2 α_k k z = cocycleB g0 g1 g2 k z`!
          let αk (r : Nat) : Bool := decide (r = k)
          have hαk_eq : ∀ z, cocycleLin g0 g1 g2 αk k z = cocycleB g0 g1 g2 k z := by
            intro z
            have hzero_lt : ∀ r < k, cocycleLin g0 g1 g2 αk r z = false := by
              intro r; induction r with
              | zero => intro _; rfl
              | succ r ihr => intro hr; unfold cocycleLin αk; rw [ihr (by omega)]; simp [show r + 1 ≠ k by omega]
            have hk_eq : k = (k - 1) + 1 := by omega
            have hstep_k : cocycleLin g0 g1 g2 αk k z = cocycleLin g0 g1 g2 αk ((k - 1) + 1) z :=
              congrArg (fun r => cocycleLin g0 g1 g2 αk r z) hk_eq
            rw [hstep_k]; unfold cocycleLin
            rw [← hk_eq, hzero_lt (k - 1) (by omega)]; simp [αk]
          have hM1_2k : 2 * k ≤ M - 1 := by
            have hNA_ge : ∀ d0, 2 * k ≤ boundNA k d0 := by
              intro d0; induction d0 using Nat.strongRecOn with
              | ind d0 ih0 =>
                cases d0 with
                | zero => unfold boundNA; omega
                | succ d1 => cases d1 with | zero => unfold boundNA; omega | succ d2 => unfold boundNA; have := ih0 (d2 + 1) (by omega); omega
            have := hNA_ge (d' + 1); omega
          have hcontra : HasANFDegLe (d' + 1) (M - 1)
              (fun z => xor (cocycleLin g0 g1 g2 αk k z) (A2 (tauSlice g0 g1 g2 k (M - 1) u_in z))) := by
            have heq : (fun z => xor (cocycleLin g0 g1 g2 αk k z) (A2 (tauSlice g0 g1 g2 k (M - 1) u_in z))) =
                fun z => A' (tauSlice g0 g1 g2 k N' u' (spliceTail M (fun i => if i = 0 then false else z (i - 1)) x_hi)) := by
              funext z
              rw [hA'dep _ _ (htau_match (fun i => if i = 0 then false else z (i - 1))), hA'_lin, hαk_eq z]
              have htau0 : tauSlice g0 g1 g2 k M u_in (fun i => if i = 0 then false else z (i - 1)) 0 = cocycleB g0 g1 g2 k z := by
                unfold tauSlice; rw [iterQlp_zero_eq_xor_cocycleB]
                have hs0 : spliceTail M (fun i => if i = 0 then false else z (i - 1)) u_in 0 = false := by
                  unfold spliceTail; simp [show 0 < M by omega]
                rw [hs0, Bool.false_xor]
                apply cocycleB_depend; intro i hi; unfold shn spliceTail; simp [show 1 + i < M by omega]
              have htau_sh : (fun i => if i = 0 then false else tauSlice g0 g1 g2 k M u_in (fun j => if j = 0 then false else z (j - 1)) i) =
                             (fun i => if i = 0 then false else tauSlice g0 g1 g2 k (M - 1) u_in z (i - 1)) := by
                funext i; by_cases hi : i = 0
                · subst hi; rfl
                · simp only [hi, ↓reduceIte]
                  have hsh := tauSlice_prepend_shn1 g0 g1 g2 k (M - 1) u_in z false
                  rw [show M - 1 + 1 = M by omega] at hsh
                  have := congrFun hsh (i - 1); unfold shn at this
                  rw [show 1 + (i - 1) = i by omega] at this; exact this
              rw [htau0, htau_sh]
            rw [heq]; exact hF_z
          exact hA k (by omega) (Nat.le_refl k) (M - 1) (by omega) αk (by simp [αk]) u_in A2 hA2_dep hA2_deg hcontra
      -- Step 2: Generalize from `i = 0` to all `i < N - boundLB k (d' + 1)` by induction on `i`!
      have hB_all : ∀ i, i < N - boundLB k (d' + 1) →
          ∀ (N' : Nat) (u' : Nat → Bool) (A' : (Nat → Bool) → Bool),
            i + boundLB k (d' + 1) ≤ N' → DependsOnlyLt N' A' → HasANFDegLe (d' + 1) N' A' →
            HasANFDegLe (d' + 1) N' (fun x => A' (tauSlice g0 g1 g2 k N' u' x)) →
            ∀ w, dBit i A' w = false := by
        intro i; induction i with
        | zero =>
          intro _ N' u' A' hN' hdep hdeg htau w
          exact hB_zero N' (by omega) u' A' hdep hdeg htau w
        | succ i ihi =>
          intro hi N' u' A' hN' hdep hdeg htau w
          -- By `hB_zero`, `A'` does NOT depend on coordinate `0` (`∀ y, dBit 0 A' y = false`)!
          have hind0 : ∀ y, A' (flipAt y 0) = A' y := by
            intro y
            have h0 := hB_zero N' (by omega) u' A' hdep hdeg htau y
            unfold dBit at h0
            have hxor : ∀ a b : Bool, xor a b = false → a = b := by decide
            exact hxor _ _ h0
          -- Define `A1 (w' : Nat → Bool) := A' (prepend false w')` on `N' - 1` bits!
          let A1 (w' : Nat → Bool) : Bool := A' (fun j => if j = 0 then false else w' (j - 1))
          have hA1_dep : DependsOnlyLt (N' - 1) A1 := hdep_prepend (N' - 1) false A' (by rwa [show N' - 1 + 1 = N' by omega])
          have hA1_deg : HasANFDegLe (d' + 1) (N' - 1) A1 := hasANFDegLe_prepend false (d' + 1) (N' - 1) A' (by rwa [show N' - 1 + 1 = N' by omega])
          have hA1_eq : ∀ y, A' y = A1 (shn 1 y) := by
            intro y
            have hrew : (fun j => if j = 0 then false else shn 1 y (j - 1)) =
                if y 0 = false then y else flipAt y 0 := by
              funext j; by_cases hj : j = 0
              · subst hj; simp only [↓reduceIte]
                split
                · rename_i h0; exact h0.symm
                · rename_i h0; unfold flipAt; simp only [↓reduceIte]
                  rw [(by cases h' : y 0 <;> simp_all : y 0 = true)]; rfl
              · simp only [hj, ↓reduceIte]; unfold shn; rw [show 1 + (j - 1) = j by omega]
                split
                · rfl
                · unfold flipAt; simp only [hj, ↓reduceIte]
            dsimp [A1]; rw [hrew]; split
            · rfl
            · exact (hind0 y).symm
          have hA1_tau : HasANFDegLe (d' + 1) (N' - 1) (fun x' => A1 (tauSlice g0 g1 g2 k (N' - 1) u' x')) := by
            have hpre := hasANFDegLe_prepend false (d' + 1) (N' - 1) _ (by rwa [show N' - 1 + 1 = N' by omega])
            have heq : (fun x' => A1 (tauSlice g0 g1 g2 k (N' - 1) u' x')) =
                fun x' => A' (tauSlice g0 g1 g2 k N' u' (fun j => if j = 0 then false else x' (j - 1))) := by
              funext x'
              rw [hA1_eq]
              have hsh := tauSlice_prepend_shn1 g0 g1 g2 k (N' - 1) u' x' false
              rw [show N' - 1 + 1 = N' by omega] at hsh; rw [hsh]
            rw [heq]; exact hpre
          have hres := ihi (by omega) (N' - 1) u' A1 (by omega) hA1_dep hA1_deg hA1_tau (shn 1 w)
          unfold dBit at hres ⊢
          rw [hA1_eq (flipAt w (i + 1)), hA1_eq w]
          have hsh_fl : shn 1 (flipAt w (i + 1)) = flipAt (shn 1 w) i := by
            funext j; unfold shn flipAt; by_cases hj : j = i
            · subst hj; simp [show 1 + j = j + 1 by omega]
            · simp [hj, show 1 + j ≠ i + 1 by omega]
          rw [hsh_fl]; exact hres
      intro i hi w
      exact hB_all i hi N u A (by omega) hAdep hAdeg hAtau w

/-- Rule 30 identification (`stepQlp false true true` equals `Rule30Jen.rule`), cocycle base
separation at coordinate `2 * m - 1` for all `m ≥ 1`, coordinate-0 cocycle derivative identity,
and coordinate-0 derivative equivariance on finite-window slices (`N ≥ 1`) for all eight
quadratic left-permutive rules `qlpRule g0 g1 g2`. -/
theorem cocycle_base_separation_and_deriv_zero :
    (∀ y i, stepQlp false true true y i = Rule30Jen.rule (y i) (y (i + 1)) (y (i + 2))) ∧
    (∀ g0 g1 g2 m, 1 ≤ m →
      ∃ x, dBit (2 * m - 1) (cocycleB g0 g1 g2 m) x = true ∧
           ∀ j < m, dBit (2 * m - 1) (cocycleB g0 g1 g2 j) x = false) ∧
    (∀ g0 g1 g2 j x,
      dBit 0 (cocycleB g0 g1 g2 j) x =
      xor (if j % 2 = 1 then xor g1 (x 1) else false)
          (match j with | 0 => false | j' + 1 => xorCocycleRange g0 g1 g2 j' (shn 2 x))) ∧
    (∀ g0 g1 g2 k N, 1 ≤ N → ∀ (A : (Nat → Bool) → Bool) (u x : Nat → Bool),
      dBit 0 (fun y => A (tauSlice g0 g1 g2 k N u y)) x = dBit 0 A (tauSlice g0 g1 g2 k N u x)) := by
  refine ⟨?_, cocycleB_base_separation, cocycleB_deriv_zero, ?_⟩
  · intro y i; unfold stepQlp qlpRule bxor Rule30Jen.rule
    cases y i <;> cases y (i + 1) <;> cases y (i + 2) <;> rfl
  · intro g0 g1 g2 k N hN A u x; unfold dBit; dsimp only; rw [tauSlice_flipAt_zero g0 g1 g2 k N hN u x]

/-- Boolean cocycle degree obstruction for all eight quadratic left-permutive rules (`qlpRule g0 g1 g2`,
including Rule 30 at `(false, true, true)`). For every `d`, `k ≥ d + 1`, `d + 1 ≤ m ≤ k`,
`N ≥ boundNA k d`, coefficient sequence `α` with `α m = true`, tail `u`, and Boolean function `A`
depending only on the first `N` coordinates with ANF degree `≤ d` on `< N`, the XOR of
`cocycleLin g0 g1 g2 α m` with `A ∘ tauSlice g0 g1 g2 k N u` does not have ANF degree `≤ d` on `< N`. -/
theorem boolean_cocycle_degree_obstruction (g0 g1 g2 : Bool) (d k : Nat) (hk : d + 1 ≤ k)
    (m : Nat) (hdm : d + 1 ≤ m) (hmk : m ≤ k) (N : Nat) (hN : boundNA k d ≤ N)
    (α : Nat → Bool) (hα : α m = true) (u : Nat → Bool) (A : (Nat → Bool) → Bool)
    (hAdep : DependsOnlyLt N A) (hAdeg : HasANFDegLe d N A) :
    ¬ HasANFDegLe d N (fun x => xor (cocycleLin g0 g1 g2 α m x) (A (tauSlice g0 g1 g2 k N u x))) :=
  (simultaneous_strong_f2_induction_AB g0 g1 g2 d k hk).1 m hdm hmk N hN α hα u A hAdep hAdeg

/-- Boolean slice degree-preservation invariance for all eight quadratic left-permutive rules
(`qlpRule g0 g1 g2`, including Rule 30 at `(false, true, true)`). For every `d`, `k ≥ d + 1`,
`N ≥ boundLB k d`, tail `u`, and Boolean function `A` depending only on the first `N` coordinates,
if both `A` and `A ∘ tauSlice g0 g1 g2 k N u` have ANF degree `≤ d` on `< N`, then `A` is
invariant under flipping any coordinate `< N - boundLB k d` (with coordinates `≥ N - boundLB k d`
held fixed). -/
theorem boolean_slice_degree_preservation_invariance (g0 g1 g2 : Bool) (d k : Nat) (hk : d + 1 ≤ k)
    (N : Nat) (hN : boundLB k d ≤ N) (u : Nat → Bool) (A : (Nat → Bool) → Bool)
    (hAdep : DependsOnlyLt N A) (hAdeg : HasANFDegLe d N A)
    (hAtau : HasANFDegLe d N (fun x => A (tauSlice g0 g1 g2 k N u x))) :
    HasANFDegLe 0 (N - boundLB k d) A :=
  (simultaneous_strong_f2_induction_AB g0 g1 g2 d k hk).2 N hN u A hAdep hAdeg hAtau

/-! ## Section 3: Strictly Increasing Mixed-Difference Integer Degree and All-Degree Walsh Rigidity -/

/-- Discrete integer difference in coordinate `i` using `Rule30LinearCharts.flipAt`. -/
def dInt (i : Nat) (F : (Nat → Bool) → Int) (x : Nat → Bool) : Int :=
  F (flipAt x i) - F x

/-- Strictly increasing mixed-difference characterization of integer multilinear / Walsh degree
`≤ d` on coordinates `[lo .. N)`: every `(d + 1)`-fold mixed difference over strictly increasing
distinct coordinates `lo ≤ i_0 < i_1 < ... < i_d < N` vanishes identically. -/
def HasIntDegLeFrom : Nat → Nat → Nat → ((Nat → Bool) → Int) → Prop
  | 0, lo, N, F => ∀ i, lo ≤ i → i < N → ∀ x, dInt i F x = 0
  | d + 1, lo, N, F => ∀ i, lo ≤ i → i < N → HasIntDegLeFrom d (i + 1) N (dInt i F)

/-- Integer multilinear / Walsh degree `≤ d` on coordinates `[0 .. N)` via distinct-coordinate
mixed differences. -/
def HasIntDegLe (d N : Nat) (F : (Nat → Bool) → Int) : Prop :=
  HasIntDegLeFrom d 0 N F

private theorem flipAt_comm (x : Nat → Bool) (i j : Nat) :
    flipAt (flipAt x i) j = flipAt (flipAt x j) i := by
  funext k; unfold flipAt
  by_cases h1 : k = i
  · subst h1; by_cases h2 : k = j <;> simp [h2]
  · by_cases h2 : k = j
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem flipAt_self_inv (x : Nat → Bool) (i : Nat) :
    flipAt (flipAt x i) i = x := by
  funext k; unfold flipAt; by_cases h : k = i <;> simp [h]

/-- Calibration check confirming `HasIntDegLe` does not collapse: the single coordinate `x_0`
has degree `≤ 1` (and not `≤ 0`) with nonzero first difference `1`, and the product `x_0 * x_1`
has degree `≤ 2` (and not `≤ 1`). -/
private theorem hasIntDegLe_calibration_checks :
    (∀ N, HasIntDegLe 1 N (fun x => if x 0 then (1 : Int) else 0)) ∧
    (∀ N, 1 ≤ N → ¬ HasIntDegLe 0 N (fun x => if x 0 then (1 : Int) else 0)) ∧
    (dInt 0 (fun x => if x 0 then (1 : Int) else 0) (fun _ => false) = 1) ∧
    (∀ N, HasIntDegLe 2 N (fun x => (if x 0 then (1 : Int) else 0) * (if x 1 then 1 else 0))) ∧
    (∀ N, 2 ≤ N → ¬ HasIntDegLe 1 N (fun x => (if x 0 then (1 : Int) else 0) * (if x 1 then 1 else 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N i _ _ j hj _ x
    unfold dInt flipAt
    by_cases hi : i = 0
    · subst hi; simp [show (0 : Nat) ≠ j by omega]
    · simp [show (0 : Nat) ≠ i by omega, show (0 : Nat) ≠ j by omega]
  · intro N hN h0
    have := h0 0 (Nat.le_refl 0) hN (fun _ => false)
    unfold dInt flipAt at this; simp at this
  · unfold dInt flipAt; simp
  · intro N i _ _ j hj _ k hk _ x
    unfold dInt flipAt
    have hk0 : (0 : Nat) ≠ k := by omega
    have hk1 : (1 : Nat) ≠ k := by omega
    simp [hk0, hk1]
  · intro N hN h1
    have := h1 0 (Nat.le_refl 0) (by omega) 1 (by omega) (by omega) (fun _ => false)
    unfold dInt flipAt at this; simp at this

private def iterDInt : List Nat → ((Nat → Bool) → Int) → (Nat → Bool) → Int
  | [], F => F
  | i :: is, F => iterDInt is (dInt i F)

private def iterDBit : List Nat → ((Nat → Bool) → Bool) → (Nat → Bool) → Bool
  | [], f => f
  | i :: is, f => iterDBit is (dBit i f)

private theorem dBit_comm (i j : Nat) (f : (Nat → Bool) → Bool) :
    dBit i (dBit j f) = dBit j (dBit i f) := by
  funext x; unfold dBit; rw [flipAt_comm x j i]
  cases f (flipAt (flipAt x i) j) <;> cases f (flipAt x i) <;> cases f (flipAt x j) <;> cases f x <;> rfl

private theorem dBit_self (i : Nat) (f : (Nat → Bool) → Bool) :
    dBit i (dBit i f) = fun _ => false := by
  funext x; unfold dBit; rw [flipAt_self_inv]
  cases f (flipAt x i) <;> cases f x <;> rfl

private theorem dBit_false (i : Nat) : dBit i (fun _ => false) = fun _ => false := by
  funext x; rfl

private theorem iterDBit_false (L : List Nat) : iterDBit L (fun _ => false) = fun _ => false := by
  induction L with
  | nil => rfl
  | cons i is ih => unfold iterDBit; rw [dBit_false, ih]

private theorem iterDBit_mod2 (L : List Nat) (F : (Nat → Bool) → Int) :
    iterDBit L (fun x => decide (F x % 2 ≠ 0)) = fun x => decide (iterDInt L F x % 2 ≠ 0) := by
  induction L generalizing F with
  | nil => rfl
  | cons i is ih =>
    unfold iterDBit iterDInt
    have hstep : dBit i (fun x => decide (F x % 2 ≠ 0)) = fun x => decide (dInt i F x % 2 ≠ 0) := by
      funext x; unfold dBit dInt
      by_cases h1 : F (flipAt x i) % 2 ≠ 0 <;> by_cases h2 : F x % 2 ≠ 0 <;> simp [h1, h2] <;> omega
    rw [hstep, ih]

private def insertUnique (a : Nat) : List Nat → Option (List Nat)
  | [] => some [a]
  | b :: bs =>
    if a = b then none
    else if a < b then some (a :: b :: bs)
    else match insertUnique a bs with
      | none => none
      | some cs => some (b :: cs)

private theorem insertUnique_spec (a : Nat) (L : List Nat) :
    (insertUnique a L = none → ∀ f, iterDBit (a :: L) f = fun _ => false) ∧
    (∀ L', insertUnique a L = some L' →
      L'.length = L.length + 1 ∧
      (∀ x ∈ L', x = a ∨ x ∈ L) ∧
      (L.Pairwise (· < ·) → L'.Pairwise (· < ·)) ∧
      (∀ f, iterDBit (a :: L) f = iterDBit L' f)) := by
  induction L with
  | nil =>
    constructor
    · intro h; simp [insertUnique] at h
    · intro L' h; simp [insertUnique] at h; subst h
      exact ⟨rfl, fun x hx => Or.inl (List.mem_singleton.mp hx), fun _ => List.pairwise_singleton _ _, fun _ => rfl⟩
  | cons b bs ih =>
    constructor
    · intro h f
      unfold insertUnique at h
      by_cases hab : a = b
      · subst hab; change iterDBit bs (dBit a (dBit a f)) = fun _ => false; rw [dBit_self, iterDBit_false]
      · simp only [hab, ↓reduceIte] at h
        by_cases hlt : a < b
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte] at h
          cases hrec : insertUnique a bs with
          | none =>
            change iterDBit bs (dBit b (dBit a f)) = fun _ => false
            rw [dBit_comm b a f]
            exact ih.1 hrec (dBit b f)
          | some cs => rw [hrec] at h; simp at h
    · intro L' h
      unfold insertUnique at h
      by_cases hab : a = b
      · simp [hab] at h
      · simp only [hab, ↓reduceIte] at h
        by_cases hlt : a < b
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
          refine ⟨rfl, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr hmem,
            fun hpw => ?_, fun _ => rfl⟩
          rcases List.pairwise_cons.mp hpw with ⟨hb_lt, hpw_bs⟩
          refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hlt
          · exact Nat.lt_trans hlt (hb_lt x hmem)
        · simp only [hlt, ↓reduceIte] at h
          cases hrec : insertUnique a bs with
          | none => rw [hrec] at h; simp at h
          | some cs =>
            rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
            obtain ⟨hlen, hmem, hpw_fn, hiter⟩ := ih.2 cs hrec
            refine ⟨by simp [hlen], fun x hx => ?_, fun hpw => ?_, fun f => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hcs
              · exact Or.inr List.mem_cons_self
              · rcases hmem x hcs with rfl | hbs
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem _ hbs)
            · rcases List.pairwise_cons.mp hpw with ⟨hb_lt, hpw_bs⟩
              refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw_fn hpw_bs⟩
              rcases hmem x hx with rfl | hbs
              · omega
              · exact hb_lt x hbs
            · change iterDBit bs (dBit b (dBit a f)) = iterDBit cs (dBit b f)
              rw [dBit_comm b a f]; exact hiter (dBit b f)

private def dedupSort : List Nat → Option (List Nat)
  | [] => some []
  | a :: as =>
    match dedupSort as with
    | none => none
    | some bs => insertUnique a bs

private theorem dedupSort_spec (M : List Nat) :
    (dedupSort M = none → ∀ f, iterDBit M f = fun _ => false) ∧
    (∀ L, dedupSort M = some L →
      L.length = M.length ∧ (∀ i ∈ L, i ∈ M) ∧ L.Pairwise (· < ·) ∧ ∀ f, iterDBit M f = iterDBit L f) := by
  induction M with
  | nil =>
    exact ⟨fun h => by simp [dedupSort] at h,
           fun L h => by simp [dedupSort] at h; subst h; exact ⟨rfl, fun _ h => h, List.Pairwise.nil, fun _ => rfl⟩⟩
  | cons a as ih =>
    constructor
    · intro h f
      unfold dedupSort at h
      cases hrec : dedupSort as with
      | none => unfold iterDBit; exact ih.1 hrec (dBit a f)
      | some bs =>
        rw [hrec] at h
        obtain ⟨_, _, _, hiter_as⟩ := ih.2 bs hrec
        have h1 : iterDBit (a :: as) f = iterDBit (a :: bs) f := hiter_as (dBit a f)
        rw [h1]; exact (insertUnique_spec a bs).1 h f
    · intro L h
      unfold dedupSort at h
      cases hrec : dedupSort as with
      | none => rw [hrec] at h; simp at h
      | some bs =>
        rw [hrec] at h
        obtain ⟨hlen_as, hmem_as, hpw_as, hiter_as⟩ := ih.2 bs hrec
        obtain ⟨hlen_u, hmem_u, hpw_u, hiter_u⟩ := (insertUnique_spec a bs).2 L h
        refine ⟨by simp [hlen_u, hlen_as], fun i hi => ?_, hpw_u hpw_as, fun f => ?_⟩
        · rcases hmem_u i hi with rfl | hbs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem_as i hbs)
        · have h1 : iterDBit (a :: as) f = iterDBit (a :: bs) f := hiter_as (dBit a f)
          rw [h1]; exact hiter_u f

private theorem iterDInt_eq_zero_of_hasIntDegLeFrom :
    ∀ (d lo N : Nat) (F : (Nat → Bool) → Int),
      HasIntDegLeFrom d lo N F →
      ∀ (L : List Nat), L.length = d + 1 → (∀ i ∈ L, lo ≤ i ∧ i < N) → L.Pairwise (· < ·) →
        ∀ x, iterDInt L F x = 0
  | 0, lo, N, F, hF, [i], _, hmem, _, x => hF i (hmem i List.mem_cons_self).1 (hmem i List.mem_cons_self).2 x
  | 0, _, _, _, _, [], hlen, _, _, _ => by simp at hlen
  | 0, _, _, _, _, _ :: _ :: _, hlen, _, _, _ => by simp at hlen
  | d + 1, lo, N, F, hF, i :: is, hlen, hmem, hpw, x => by
    have hi := hmem i List.mem_cons_self
    rcases List.pairwise_cons.mp hpw with ⟨hlt, hpw'⟩
    exact iterDInt_eq_zero_of_hasIntDegLeFrom d (i + 1) N (dInt i F) (hF i hi.1 hi.2) is
      (by simp at hlen; omega)
      (fun j hj => ⟨by have := hlt j hj; omega, (hmem j (List.mem_cons_of_mem _ hj)).2⟩)
      hpw' x
  | d + 1, _, _, _, _, [], hlen, _, _, _ => by simp at hlen

private theorem hasANFDegLe_of_iterDBit : ∀ (d N : Nat) (f : (Nat → Bool) → Bool),
    (∀ M : List Nat, M.length = d + 1 → (∀ i ∈ M, i < N) → ∀ x, iterDBit M f x = false) →
    HasANFDegLe d N f
  | 0, N, f, h => fun i hi x => h [i] rfl (fun j hj => by rcases List.mem_singleton.mp hj with rfl; exact hi) x
  | d + 1, N, f, h => fun i hi =>
    hasANFDegLe_of_iterDBit d N (dBit i f) fun M hlen hmem x =>
      h (i :: M) (by simp [hlen]) (fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hM
        · exact hi
        · exact hmem j hM) x

private theorem hasIntDegLe_mod2 (d N : Nat) (F : (Nat → Bool) → Int) (hF : HasIntDegLe d N F) :
    HasANFDegLe d N (fun x => decide (F x % 2 ≠ 0)) := by
  apply hasANFDegLe_of_iterDBit
  intro M hlen hmem x
  cases hds : dedupSort M with
  | none => exact congrFun ((dedupSort_spec M).1 hds (fun y => decide (F y % 2 ≠ 0))) x
  | some L =>
    obtain ⟨hLlen, hLmem, hLpw, hLiter⟩ := (dedupSort_spec M).2 L hds
    rw [congrFun (hLiter (fun y => decide (F y % 2 ≠ 0))) x, congrFun (iterDBit_mod2 L F) x]
    have hz := iterDInt_eq_zero_of_hasIntDegLeFrom d 0 N F hF L (by omega)
      (fun i hi => ⟨Nat.zero_le i, hmem i (hLmem i hi)⟩) hLpw x
    rw [hz]; decide

private theorem hasIntDegLeFrom_mono_lo : ∀ (d lo1 lo2 N : Nat) (F : (Nat → Bool) → Int),
    lo1 ≤ lo2 → HasIntDegLeFrom d lo1 N F → HasIntDegLeFrom d lo2 N F
  | 0, _, _, _, _, hle, hF => fun i hi1 hi2 x => hF i (by omega) hi2 x
  | d + 1, _, _, _, _, hle, hF => fun i hi1 hi2 => hF i (by omega) hi2

private theorem hasIntDegLeFrom_sub_const (c0 : Int) : ∀ (d lo N : Nat) (F : (Nat → Bool) → Int),
    HasIntDegLeFrom d lo N F → HasIntDegLeFrom d lo N (fun x => F x - c0)
  | 0, lo, N, F, hF => fun i hi1 hi2 x => by
    have := hF i hi1 hi2 x; unfold dInt at this ⊢; dsimp only at this ⊢; omega
  | d + 1, lo, N, F, hF => fun i hi1 hi2 => by
    have heq : dInt i (fun x => F x - c0) = dInt i F := by funext x; unfold dInt; dsimp only; omega
    rw [heq]; exact hF i hi1 hi2

private theorem hasIntDegLeFrom_div2 : ∀ (d lo N : Nat) (F : (Nat → Bool) → Int),
    (∀ x, F x % 2 = 0) → HasIntDegLeFrom d lo N F → HasIntDegLeFrom d lo N (fun x => F x / 2)
  | 0, lo, N, F, hev, hF => fun i hi1 hi2 x => by
    have := hF i hi1 hi2 x; unfold dInt at this ⊢; dsimp only at this ⊢; have h1 := hev (flipAt x i); have h2 := hev x; omega
  | d + 1, lo, N, F, hev, hF => fun i hi1 hi2 => by
    have hev' : ∀ x, dInt i F x % 2 = 0 := fun x => by unfold dInt; have h1 := hev (flipAt x i); have h2 := hev x; omega
    have heq : dInt i (fun x => F x / 2) = fun x => dInt i F x / 2 := by
      funext x; unfold dInt; dsimp only; have h1 := hev (flipAt x i); have h2 := hev x; omega
    rw [heq]; exact hasIntDegLeFrom_div2 d (i + 1) N (dInt i F) hev' (hF i hi1 hi2)

private theorem hasIntDegLeFrom_fix_high (M K : Nat) (v : Nat → Bool) :
    ∀ (d lo : Nat) (F : (Nat → Bool) → Int),
      HasIntDegLeFrom d lo (M + K) F → HasIntDegLeFrom d lo M (fun x => F (spliceTail M x v))
  | 0, lo, F, hF => fun i hi1 hi2 x => by
    have hsp : spliceTail M (flipAt x i) v = flipAt (spliceTail M x v) i := by
      funext j; unfold spliceTail flipAt
      by_cases hjm : j < M
      · by_cases hji : j = i
        · subst hji; simp [hjm]
        · simp [hjm, hji]
      · simp [hjm, show j ≠ i by omega]
    unfold dInt; dsimp only; rw [hsp]; exact hF i hi1 (by omega) (spliceTail M x v)
  | d + 1, lo, F, hF => fun i hi1 hi2 => by
    have heq : dInt i (fun x => F (spliceTail M x v)) = fun x => dInt i F (spliceTail M x v) := by
      funext x; unfold dInt; dsimp only
      have hsp : spliceTail M (flipAt x i) v = flipAt (spliceTail M x v) i := by
        funext j; unfold spliceTail flipAt
        by_cases hjm : j < M
        · by_cases hji : j = i
          · subst hji; simp [hjm]
          · simp [hjm, hji]
        · simp [hjm, show j ≠ i by omega]
      rw [hsp]
    rw [heq]; exact hasIntDegLeFrom_fix_high M K v d (i + 1) (dInt i F) (hF i hi1 (by omega))

private theorem hasIntDegLeFrom_prepend (b : Bool) :
    ∀ (d lo N : Nat) (F : (Nat → Bool) → Int),
      HasIntDegLeFrom d (lo + 1) (N + 1) F →
      HasIntDegLeFrom d lo N (fun x => F (fun j => if j = 0 then b else x (j - 1)))
  | 0, lo, N, F, hF => fun i hi1 hi2 x => by
    have hfl : (fun j => if j = 0 then b else flipAt x i (j - 1)) =
               flipAt (fun j => if j = 0 then b else x (j - 1)) (i + 1) := by
      funext j; unfold flipAt
      by_cases h0 : j = 0
      · subst h0; simp
      · by_cases h1 : j = i + 1
        · subst h1; simp
        · simp [h0, h1, show j - 1 ≠ i by omega]
    unfold dInt; dsimp only; rw [hfl]; exact hF (i + 1) (by omega) (by omega) _
  | d + 1, lo, N, F, hF => fun i hi1 hi2 => by
    have heq : dInt i (fun x => F (fun j => if j = 0 then b else x (j - 1))) =
               fun x => dInt (i + 1) F (fun j => if j = 0 then b else x (j - 1)) := by
      funext x; unfold dInt; dsimp only
      have hfl : (fun j => if j = 0 then b else flipAt x i (j - 1)) =
                 flipAt (fun j => if j = 0 then b else x (j - 1)) (i + 1) := by
        funext j; unfold flipAt
        by_cases h0 : j = 0
        · subst h0; simp
        · by_cases h1 : j = i + 1
          · subst h1; simp
          · simp [h0, h1, show j - 1 ≠ i by omega]
      rw [hfl]
    rw [heq]; exact hasIntDegLeFrom_prepend b d (i + 1) N (dInt (i + 1) F) (hF (i + 1) (by omega) (by omega))

private theorem hasIntDegLeFrom_zero_const : ∀ (d lo N : Nat), HasIntDegLeFrom d lo N (fun _ => (0 : Int))
  | 0, _, _ => fun _ _ _ _ => rfl
  | d + 1, lo, N => fun i _ _ => by
    have : dInt i (fun _ => (0 : Int)) = fun _ => 0 := by funext _; rfl
    rw [this]; exact hasIntDegLeFrom_zero_const d (i + 1) N

private theorem hasIntDegLeFrom_lin (a b : Int) :
    ∀ (d lo N : Nat) (F G : (Nat → Bool) → Int),
      HasIntDegLeFrom d lo N F → HasIntDegLeFrom d lo N G →
      HasIntDegLeFrom d lo N (fun x => a * F x + b * G x)
  | 0, lo, N, F, G, hF, hG => fun i hi1 hi2 x => by
    have h1 := hF i hi1 hi2 x; have h2 := hG i hi1 hi2 x
    unfold dInt at h1 h2 ⊢; grind
  | d + 1, lo, N, F, G, hF, hG => fun i hi1 hi2 => by
    have heq : dInt i (fun x => a * F x + b * G x) = fun x => a * dInt i F x + b * dInt i G x := by
      funext x; unfold dInt; grind
    rw [heq]; exact hasIntDegLeFrom_lin a b d (i + 1) N (dInt i F) (dInt i G) (hF i hi1 hi2) (hG i hi1 hi2)

/-- Integer slice-kernel vanishing for every quadratic left-permutive rule `qlpRule g0 g1 g2`,
every `d : Nat`, `N ≥ boundLB (d + 1) d + boundNA (d + 1) d`, and every tail `u`. -/
private theorem slice_kernel_vanishing_all_degrees (g0 g1 g2 : Bool)
    (d N : Nat) (hN : boundLB (d + 1) d + boundNA (d + 1) d ≤ N) (u : Nat → Bool)
    (G : (Nat → Bool) → Int) (hGdep : DependsOnlyLt N G) (hGdeg : HasIntDegLe d N G)
    (hHdeg : HasIntDegLe d N (fun x => (if cocycleB g0 g1 g2 (d + 1) x then -1 else 1) * G (tauSlice g0 g1 g2 (d + 1) N u x))) :
    ∀ w, G w = 0 := by
  let k := d + 1
  have hNk : boundLB k d + boundNA k d ≤ N := hN
  have hmain : ∀ (n : Nat) (G' : (Nat → Bool) → Int),
      DependsOnlyLt N G' → HasIntDegLe d N G' →
      HasIntDegLe d N (fun x => (if cocycleB g0 g1 g2 k x then -1 else 1) * G' (tauSlice g0 g1 g2 k N u x)) →
      ∀ w0, (G' w0).natAbs = n → G' w0 = 0 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro G' hdep hdeg hH w0 hn
      by_cases h0 : G' w0 = 0
      · exact h0
      · by_cases heven : ∀ w, G' w % 2 = 0
        · have hH_ev : ∀ x, ((if cocycleB g0 g1 g2 k x then -1 else 1) * G' (tauSlice g0 g1 g2 k N u x)) % 2 = 0 := by
            intro x; have := heven (tauSlice g0 g1 g2 k N u x); cases cocycleB g0 g1 g2 k x <;> simp <;> omega
          have hG2_dep : DependsOnlyLt N (fun w => G' w / 2) := fun x y hxy => by dsimp only; rw [hdep x y hxy]
          have hG2_deg : HasIntDegLe d N (fun w => G' w / 2) := hasIntDegLeFrom_div2 d 0 N G' heven hdeg
          have hH2_deg : HasIntDegLe d N (fun x => (if cocycleB g0 g1 g2 k x then -1 else 1) * (G' (tauSlice g0 g1 g2 k N u x) / 2)) := by
            have h1 := hasIntDegLeFrom_div2 d 0 N _ hH_ev hH
            have heq : (fun x => (if cocycleB g0 g1 g2 k x then -1 else 1) * (G' (tauSlice g0 g1 g2 k N u x) / 2)) =
                       fun x => ((if cocycleB g0 g1 g2 k x then -1 else 1) * G' (tauSlice g0 g1 g2 k N u x)) / 2 := by
              funext x; have := heven (tauSlice g0 g1 g2 k N u x); cases cocycleB g0 g1 g2 k x <;> simp <;> omega
            rw [heq]; exact h1
          have hlt : (G' w0 / 2).natAbs < n := by have := heven w0; omega
          have hz := ihn (G' w0 / 2).natAbs hlt (fun w => G' w / 2) hG2_dep hG2_deg hH2_deg w0 rfl
          have := heven w0; omega
        · exfalso
          have hex_odd : ∃ w1, G' w1 % 2 ≠ 0 :=
            Classical.byContradiction fun hno => heven fun w => Classical.byContradiction fun hne => hno ⟨w, hne⟩
          obtain ⟨w1, hw1_odd⟩ := hex_odd
          let Gbar (w : Nat → Bool) : Bool := decide (G' w % 2 ≠ 0)
          have hGbar_dep : DependsOnlyLt N Gbar := fun x y hxy => by dsimp [Gbar]; rw [hdep x y hxy]
          have hGbar_deg : HasANFDegLe d N Gbar := hasIntDegLe_mod2 d N G' hdeg
          have hGbar_tau : HasANFDegLe d N (fun x => Gbar (tauSlice g0 g1 g2 k N u x)) := by
            have h1 := hasIntDegLe_mod2 d N _ hH
            have heq : (fun x => Gbar (tauSlice g0 g1 g2 k N u x)) =
                fun x => decide (((if cocycleB g0 g1 g2 k x then -1 else 1) * G' (tauSlice g0 g1 g2 k N u x)) % 2 ≠ 0) := by
              funext x; dsimp [Gbar]; cases cocycleB g0 g1 g2 k x <;> simp <;> omega
            rw [heq]; exact h1
          have hAB := simultaneous_strong_f2_induction_AB g0 g1 g2 d k (Nat.le_refl k)
          have hconst := hAB.2 N (by omega) u Gbar hGbar_dep hGbar_deg hGbar_tau
          let M := N - boundLB k d
          obtain ⟨x_hi, hx_hi⟩ := tauSlice_surjective g0 g1 g2 k (boundLB k d) u (shn M w1)
          let u_in : Nat → Bool := spliceTail (boundLB k d) x_hi u
          let GM (y : Nat → Bool) : Int := G' (spliceTail M y (shn M w1))
          have hGM_odd : ∀ y, GM y % 2 ≠ 0 := by
            intro y
            have h1 := hasANFDegLe_zero_eq M Gbar hconst (spliceTail M y (shn M w1)) w1
              (fun j hj => by unfold spliceTail shn; simp [show ¬ j < M by omega, show M + (j - M) = j by omega])
            dsimp [Gbar, GM] at h1 ⊢
            rw [decide_eq_true hw1_odd] at h1
            exact of_decide_eq_true h1
          let G1 (y : Nat → Bool) : Int := (GM y - 1) / 2
          have hG1_dep : DependsOnlyLt M G1 := fun x y hxy => by
            dsimp [G1, GM]; apply congrArg (fun v => (v - 1) / 2); apply hdep; intro i hi
            unfold spliceTail; by_cases h : i < M; simp [h, hxy i h]; simp [h]
          have hG1_deg : HasIntDegLe d M G1 := by
            have h1 := hasIntDegLeFrom_fix_high M (boundLB k d) (shn M w1) d 0 G'
              (by rw [show M + boundLB k d = N by omega]; exact hdeg)
            exact hasIntDegLeFrom_div2 d 0 M _ (fun y => by have := hGM_odd y; omega)
              (hasIntDegLeFrom_sub_const 1 d 0 M GM h1)
          have htau_match : ∀ x i, i < N →
              tauSlice g0 g1 g2 k N u (spliceTail M x x_hi) i =
              spliceTail M (tauSlice g0 g1 g2 k M u_in x) (shn M w1) i := by
            intro x i hi
            change tauSlice g0 g1 g2 k N u (spliceTail M x x_hi) i =
              if i < M then tauSlice g0 g1 g2 k M u_in x i else shn M w1 (i - M)
            by_cases hiM : i < M
            · simp only [hiM, ↓reduceIte]; unfold tauSlice
              apply iterQlp_cone_depend; intro r hr _; dsimp only [u_in]; unfold spliceTail
              by_cases hrM : r < M
              · simp only [hrM, ↓reduceIte, show r < N by omega]
              · by_cases hrN : r < N
                · simp only [hrM, hrN, ↓reduceIte, show r - M < boundLB k d by omega]
                · simp only [hrM, hrN, ↓reduceIte, show ¬ r - M < boundLB k d by omega, show r - M - boundLB k d = r - N by omega]
            · simp only [hiM, ↓reduceIte]
              have h1 : tauSlice g0 g1 g2 k N u (spliceTail M x x_hi) i = tauSlice g0 g1 g2 k (boundLB k d) u x_hi (i - M) := by
                unfold tauSlice
                have hsh := congrFun (iterQlp_shn g0 g1 g2 k M (spliceTail N (spliceTail M x x_hi) u)) (i - M)
                unfold shn at hsh; rw [show M + (i - M) = i by omega] at hsh; rw [← hsh]
                apply iterQlp_cone_depend; intro r hr _
                change spliceTail N (spliceTail M x x_hi) u (M + r) = spliceTail (boundLB k d) x_hi u r
                unfold spliceTail
                by_cases hrL : r < boundLB k d
                · simp only [hrL, ↓reduceIte, show M + r < N by omega, show ¬ M + r < M by omega, show M + r - M = r by omega]
                · simp only [hrL, ↓reduceIte, show ¬ M + r < N by omega, show M + r - N = r - boundLB k d by omega]
              rw [h1, hx_hi (i - M) (by omega)]
          have hM_2k : 2 * k ≤ M := by
            have hNA_ge : ∀ d0, 2 * k ≤ boundNA k d0 := by
              intro d0; induction d0 using Nat.strongRecOn with
              | ind d0 ih0 =>
                cases d0 with
                | zero => unfold boundNA; omega
                | succ d1 => cases d1 with | zero => unfold boundNA; omega | succ d2 => unfold boundNA; have := ih0 (d2 + 1) (by omega); omega
            have := hNA_ge d; omega
          let HM (x : Nat → Bool) : Int := (if cocycleB g0 g1 g2 k x then -1 else 1) * GM (tauSlice g0 g1 g2 k M u_in x)
          have hHM_deg : HasIntDegLe d M HM := by
            have h1 := hasIntDegLeFrom_fix_high M (boundLB k d) x_hi d 0 _
              (by rw [show M + boundLB k d = N by omega]; exact hH)
            have heq : HM = fun x => (if cocycleB g0 g1 g2 k (spliceTail M x x_hi) then -1 else 1) * G' (tauSlice g0 g1 g2 k N u (spliceTail M x x_hi)) := by
              funext x; dsimp [HM, GM]
              rw [hdep _ _ (htau_match x)]
              have hcb : cocycleB g0 g1 g2 k (spliceTail M x x_hi) = cocycleB g0 g1 g2 k x := by
                apply cocycleB_depend; intro i hi; unfold spliceTail; simp [show i < M by omega]
              rw [hcb]
            rw [heq]; exact h1
          let H1 (x : Nat → Bool) : Int := (HM x - 1) / 2
          have hH1_deg : HasIntDegLe d M H1 :=
            hasIntDegLeFrom_div2 d 0 M _ (fun x => by dsimp [HM]; have := hGM_odd (tauSlice g0 g1 g2 k M u_in x); cases cocycleB g0 g1 g2 k x <;> simp <;> omega)
              (hasIntDegLeFrom_sub_const 1 d 0 M HM hHM_deg)
          let G1bar (y : Nat → Bool) : Bool := decide (G1 y % 2 ≠ 0)
          have hG1bar_dep : DependsOnlyLt M G1bar := fun x y hxy => by dsimp [G1bar]; rw [hG1_dep x y hxy]
          have hG1bar_deg : HasANFDegLe d M G1bar := hasIntDegLe_mod2 d M G1 hG1_deg
          let αk (r : Nat) : Bool := decide (r = k)
          have hαk_eq : ∀ x, cocycleLin g0 g1 g2 αk k x = cocycleB g0 g1 g2 k x := by
            intro x
            have hzero_lt : ∀ r < k, cocycleLin g0 g1 g2 αk r x = false := by
              intro r; induction r with
              | zero => intro _; rfl
              | succ r ihr => intro hr; unfold cocycleLin αk; rw [ihr (by omega)]; simp [show r + 1 ≠ k by omega]
            have hk_eq : k = (k - 1) + 1 := by omega
            have hstep_k : cocycleLin g0 g1 g2 αk k x = cocycleLin g0 g1 g2 αk ((k - 1) + 1) x := congrArg (fun m => cocycleLin g0 g1 g2 αk m x) hk_eq
            rw [hstep_k]; unfold cocycleLin; rw [← hk_eq, hzero_lt (k - 1) (by omega)]; simp [αk]
          have hcontra_deg : HasANFDegLe d M (fun x => xor (cocycleLin g0 g1 g2 αk k x) (G1bar (tauSlice g0 g1 g2 k M u_in x))) := by
            have h1 := hasIntDegLe_mod2 d M H1 hH1_deg
            have heq : (fun x => xor (cocycleLin g0 g1 g2 αk k x) (G1bar (tauSlice g0 g1 g2 k M u_in x))) =
                fun x => decide (H1 x % 2 ≠ 0) := by
              funext x; rw [hαk_eq x]; dsimp [G1bar, H1, HM, G1]
              have hodd := hGM_odd (tauSlice g0 g1 g2 k M u_in x)
              by_cases hcb : cocycleB g0 g1 g2 k x = true
              · simp only [hcb, ↓reduceIte, Bool.true_xor]
                by_cases hmod : ((GM (tauSlice g0 g1 g2 k M u_in x) - 1) / 2) % 2 ≠ 0 <;> simp [hmod] <;> omega
              · have hcbf : cocycleB g0 g1 g2 k x = false := Bool.eq_false_iff.mpr hcb
                simp only [hcbf, ↓reduceIte, Bool.false_eq_true, Bool.false_xor, Int.one_mul]
            rw [heq]; exact h1
          exact hAB.1 k (Nat.le_refl k) (Nat.le_refl k) M (by omega) αk (by simp [αk]) u_in G1bar hG1bar_dep hG1bar_deg hcontra_deg
  intro w; exact hmain (G w).natAbs G hGdep hGdeg hHdeg w rfl

private def gaussMul (a b : Int × Int) : Int × Int :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def gaussPow (a : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => gaussMul a (gaussPow a n)

/-- All-degree finite-coordinate Walsh polynomial rigidity for every quadratic left-permutive ECA
`qlpRule g0 g1 g2` (including Rule 30 at `(false, true, true)`) and every degree `D ≥ 1`.
First, any integer function `f` depending only on the first `M` coordinates whose distinct-coordinate
multilinear degree `HasIntDegLe` is `≤ D` before and after `iterQlp g0 g1 g2 D` on
`M + boundLB D (D - 1) + boundNA D (D - 1) + 1` coordinates is constant.
Second, any Gaussian-integer (`Int × Int`) function `f` depending only on the first `M` coordinates
whose real and imaginary parts have degree `≤ D` on the same window and satisfy
`f (stepQlp g0 g1 g2 x) = (lam.1 * (f x).1 - lam.2 * (f x).2, lam.1 * (f x).2 + lam.2 * (f x).1)`
for some `lam : Int × Int` is constant (so no nonconstant finite-degree eigenfunction exists). -/
theorem all_degree_walsh_eigenfunction_rigidity (g0 g1 g2 : Bool) :
    (∀ (D M : Nat), 1 ≤ D →
      ∀ (f : (Nat → Bool) → Int),
        DependsOnlyLt M f →
        HasIntDegLe D (M + boundLB D (D - 1) + boundNA D (D - 1) + 1) f →
        HasIntDegLe D (M + boundLB D (D - 1) + boundNA D (D - 1) + 1) (fun x => f (iterQlp g0 g1 g2 D x)) →
        ∀ x y : Nat → Bool, f x = f y) ∧
    (∀ (D M : Nat), 1 ≤ D →
      ∀ (f : (Nat → Bool) → Int × Int) (lam : Int × Int),
        DependsOnlyLt M f →
        HasIntDegLe D (M + boundLB D (D - 1) + boundNA D (D - 1) + 1) (fun x => (f x).1) →
        HasIntDegLe D (M + boundLB D (D - 1) + boundNA D (D - 1) + 1) (fun x => (f x).2) →
        (∀ x, f (stepQlp g0 g1 g2 x) =
          (lam.1 * (f x).1 - lam.2 * (f x).2, lam.1 * (f x).2 + lam.2 * (f x).1)) →
        ∀ x y : Nat → Bool, f x = f y) := by
  have hdeg_rigid : ∀ (D M : Nat), 1 ≤ D →
      ∀ (f : (Nat → Bool) → Int),
        DependsOnlyLt M f →
        HasIntDegLe D (M + boundLB D (D - 1) + boundNA D (D - 1) + 1) f →
        HasIntDegLe D (M + boundLB D (D - 1) + boundNA D (D - 1) + 1) (fun x => f (iterQlp g0 g1 g2 D x)) →
        ∀ x y : Nat → Bool, f x = f y := by
    intro D M hD f hdep hdeg hiter
    let pad := boundLB D (D - 1) + boundNA D (D - 1)
    have hind : ∀ (i : Nat), i ≤ M →
        ∀ (N' : Nat) (g : (Nat → Bool) → Int),
          i + pad + 1 ≤ N' → DependsOnlyLt N' g →
          HasIntDegLe D N' g →
          HasIntDegLe D N' (fun x => g (iterQlp g0 g1 g2 D x)) →
          ∀ j < i, ∀ w, g (flipAt w j) = g w := by
      intro i; induction i with
      | zero => intro _ _ _ _ _ _ _ j hj; omega
      | succ i ihi =>
        intro hi N' g hN' hgdep hgdeg hgiter
        have hzero : ∀ w, g (flipAt w 0) = g w := by
          let G (w' : Nat → Bool) : Int :=
            g (fun r => if r = 0 then false else w' (r - 1)) - g (fun r => if r = 0 then true else w' (r - 1))
          have hGdep : DependsOnlyLt (N' - 1) G := by
            intro x y hxy; dsimp [G]; congr 1
            · apply hgdep; intro r hr; by_cases h0 : r = 0; subst h0; rfl; simp [h0, hxy (r - 1) (by omega)]
            · apply hgdep; intro r hr; by_cases h0 : r = 0; subst h0; rfl; simp [h0, hxy (r - 1) (by omega)]
          have hGdeg : HasIntDegLe (D - 1) (N' - 1) G := by
            have hd0 : HasIntDegLeFrom (D - 1) 1 N' (dInt 0 g) := by
              have hD_eq : D = (D - 1) + 1 := by omega
              have hgdeg' : HasIntDegLeFrom ((D - 1) + 1) 0 N' g := hD_eq ▸ hgdeg
              exact hgdeg' 0 (Nat.le_refl 0) (by omega)
            have h1 := hasIntDegLeFrom_prepend false (D - 1) 0 (N' - 1) (dInt 0 g)
              (by rw [show N' - 1 + 1 = N' by omega]; exact hd0)
            have heq : G = fun w' => (-1 : Int) * dInt 0 g (fun r => if r = 0 then false else w' (r - 1)) + 0 * (fun _ => 0) w' := by
              funext w'; dsimp [G, dInt]
              have hfl : flipAt (fun r => if r = 0 then false else w' (r - 1)) 0 = (fun r => if r = 0 then true else w' (r - 1)) := by
                funext r; unfold flipAt; by_cases h0 : r = 0; subst h0; simp; simp [h0]
              rw [hfl]; omega
            rw [heq]; exact hasIntDegLeFrom_lin (-1) 0 (D - 1) 0 (N' - 1) _ _ h1 (hasIntDegLeFrom_zero_const (D - 1) 0 (N' - 1))
          let u0 : Nat → Bool := fun _ => false
          have hHdeg : HasIntDegLe (D - 1) (N' - 1)
              (fun x' => (if cocycleB g0 g1 g2 D x' then -1 else 1) * G (tauSlice g0 g1 g2 D (N' - 1) u0 x')) := by
            have hfix : HasIntDegLe D N' (fun x => g (iterQlp g0 g1 g2 D (spliceTail N' x u0))) := by
              have hgiter' : HasIntDegLeFrom D 0 (N' + 0) (fun x => g (iterQlp g0 g1 g2 D x)) := by
                rw [Nat.add_zero]; exact hgiter
              exact hasIntDegLeFrom_fix_high N' 0 u0 D 0 (fun x => g (iterQlp g0 g1 g2 D x)) hgiter'
            have hd0 : HasIntDegLeFrom (D - 1) 1 N' (dInt 0 (fun x => g (iterQlp g0 g1 g2 D (spliceTail N' x u0)))) := by
              have hfix' : HasIntDegLeFrom ((D - 1) + 1) 0 N' (fun x => g (iterQlp g0 g1 g2 D (spliceTail N' x u0))) := by
                rwa [show (D - 1) + 1 = D by omega]
              exact hfix' 0 (Nat.le_refl 0) (by omega)
            have hpre := hasIntDegLeFrom_prepend false (D - 1) 0 (N' - 1) _
              (by rw [show N' - 1 + 1 = N' by omega]; exact hd0)
            have hN'1_2D : 2 * D ≤ N' - 1 := by
              have hNA_ge : ∀ d0, 2 * D ≤ boundNA D d0 := by
                intro d0; induction d0 using Nat.strongRecOn with
                | ind d0 ih0 =>
                  cases d0 with
                  | zero => unfold boundNA; omega
                  | succ d1 => cases d1 with | zero => unfold boundNA; omega | succ d2 => unfold boundNA; have := ih0 (d2 + 1) (by omega); omega
              have := hNA_ge (D - 1); dsimp [pad] at hN'; omega
            have heq : (fun x' => (if cocycleB g0 g1 g2 D x' then -1 else 1) * G (tauSlice g0 g1 g2 D (N' - 1) u0 x')) =
                fun x' => (-1 : Int) * dInt 0 (fun x => g (iterQlp g0 g1 g2 D (spliceTail N' x u0))) (fun r => if r = 0 then false else x' (r - 1)) + 0 * (fun _ => 0) x' := by
              funext x'; dsimp [G, dInt]
              have hsh := tauSlice_prepend_shn1 g0 g1 g2 D (N' - 1) u0 x' false
              rw [show N' - 1 + 1 = N' by omega] at hsh
              have hfl0 := tauSlice_flipAt_zero g0 g1 g2 D N' (by omega) u0 (fun r => if r = 0 then false else x' (r - 1))
              unfold tauSlice at hfl0 hsh
              rw [hfl0]
              have hbit0 : iterQlp g0 g1 g2 D (spliceTail N' (fun r => if r = 0 then false else x' (r - 1)) u0) 0 = cocycleB g0 g1 g2 D x' := by
                rw [iterQlp_zero_eq_xor_cocycleB]
                have hs0 : spliceTail N' (fun r => if r = 0 then false else x' (r - 1)) u0 0 = false := by
                  unfold spliceTail; simp [show 0 < N' by omega]
                rw [hs0, Bool.false_xor]
                apply cocycleB_depend; intro r hr; unfold shn spliceTail; simp [show 1 + r < N' by omega]
              have heq_base : iterQlp g0 g1 g2 D (spliceTail N' (fun r => if r = 0 then false else x' (r - 1)) u0) =
                  fun r => if r = 0 then cocycleB g0 g1 g2 D x' else tauSlice g0 g1 g2 D (N' - 1) u0 x' (r - 1) := by
                funext r; by_cases hr : r = 0
                · subst hr; exact hbit0
                · simp only [hr, ↓reduceIte]
                  have := congrFun hsh (r - 1); unfold shn at this; rw [show 1 + (r - 1) = r by omega] at this
                  exact this
              have heq_flip : flipAt (iterQlp g0 g1 g2 D (spliceTail N' (fun r => if r = 0 then false else x' (r - 1)) u0)) 0 =
                  fun r => if r = 0 then !(cocycleB g0 g1 g2 D x') else tauSlice g0 g1 g2 D (N' - 1) u0 x' (r - 1) := by
                funext r; unfold flipAt; rw [heq_base]; by_cases hr : r = 0 <;> simp [hr]
              rw [heq_flip, heq_base]
              cases cocycleB g0 g1 g2 D x' <;> simp <;> omega
            rw [heq]; exact hasIntDegLeFrom_lin (-1) 0 (D - 1) 0 (N' - 1) _ _ hpre (hasIntDegLeFrom_zero_const (D - 1) 0 (N' - 1))
          have hGzero : ∀ w', G w' = 0 := by
            have hD_eq : (D - 1) + 1 = D := by omega
            exact slice_kernel_vanishing_all_degrees g0 g1 g2 (D - 1) (N' - 1)
              (by rw [hD_eq]; dsimp [pad] at hN'; omega) u0 G hGdep hGdeg (by rw [hD_eq]; exact hHdeg)
          intro w
          have hz := hGzero (shn 1 w); dsimp [G] at hz
          have h0 : (fun r => if r = 0 then false else shn 1 w (r - 1)) = if w 0 = false then w else flipAt w 0 := by
            funext r; by_cases hr : r = 0
            · subst hr; cases hw : w 0 <;> simp [flipAt, hw]
            · unfold shn; rw [show 1 + (r - 1) = r by omega]; cases hw : w 0 <;> simp [hr, flipAt]
          have h1 : (fun r => if r = 0 then true else shn 1 w (r - 1)) = if w 0 = false then flipAt w 0 else w := by
            funext r; by_cases hr : r = 0
            · subst hr; cases hw : w 0 <;> simp [flipAt, hw]
            · unfold shn; rw [show 1 + (r - 1) = r by omega]; cases hw : w 0 <;> simp [hr, flipAt]
          rw [h0, h1] at hz; split at hz <;> omega
        intro j hj w
        cases j with
        | zero => exact hzero w
        | succ j' =>
          let g1f (w' : Nat → Bool) : Int := g (fun r => if r = 0 then false else w' (r - 1))
          have hg1_eq : ∀ y, g y = g1f (shn 1 y) := by
            intro y
            have hrew : (fun r => if r = 0 then false else shn 1 y (r - 1)) = if y 0 = false then y else flipAt y 0 := by
              funext r; by_cases hr : r = 0
              · subst hr; cases hy : y 0 <;> simp [flipAt, hy]
              · unfold shn; rw [show 1 + (r - 1) = r by omega]; cases hy : y 0 <;> simp [hr, flipAt]
            dsimp [g1f]; rw [hrew]; split
            · rfl
            · exact (hzero y).symm
          have hg1_dep : DependsOnlyLt (N' - 1) g1f := fun x y hxy => by
            dsimp [g1f]; apply hgdep; intro r hr; by_cases h0 : r = 0; subst h0; rfl; simp [h0, hxy (r - 1) (by omega)]
          have hg1_deg : HasIntDegLe D (N' - 1) g1f :=
            hasIntDegLeFrom_prepend false D 0 (N' - 1) g
              (by rw [show N' - 1 + 1 = N' by omega]; exact hasIntDegLeFrom_mono_lo D 0 1 N' g (by omega) hgdeg)
          have hg1_iter : HasIntDegLe D (N' - 1) (fun x' => g1f (iterQlp g0 g1 g2 D x')) := by
            have hpre := hasIntDegLeFrom_prepend false D 0 (N' - 1) (fun x => g (iterQlp g0 g1 g2 D x))
              (by rw [show N' - 1 + 1 = N' by omega]; exact hasIntDegLeFrom_mono_lo D 0 1 N' _ (by omega) hgiter)
            have heq : (fun x' => g1f (iterQlp g0 g1 g2 D x')) = fun x' => g (iterQlp g0 g1 g2 D (fun r => if r = 0 then false else x' (r - 1))) := by
              funext x'; rw [hg1_eq]
              have hsh1 : shn 1 (fun r => if r = 0 then false else x' (r - 1)) = x' := by
                funext r; unfold shn; simp
              have hsh : shn 1 (iterQlp g0 g1 g2 D (fun r => if r = 0 then false else x' (r - 1))) = iterQlp g0 g1 g2 D x' := by
                rw [← iterQlp_shn, hsh1]
              rw [hsh]
            rw [heq]; exact hpre
          have hres := ihi (by omega) (N' - 1) g1f (by omega) hg1_dep hg1_deg hg1_iter j' (by omega) (shn 1 w)
          rw [hg1_eq (flipAt w (j' + 1)), hg1_eq w]
          have hsh_fl : shn 1 (flipAt w (j' + 1)) = flipAt (shn 1 w) j' := by
            funext r; unfold shn flipAt; by_cases hr : r = j'
            · subst hr; simp [show 1 + r = r + 1 by omega]
            · simp [hr, show 1 + r ≠ j' + 1 by omega]
          rw [hsh_fl]; exact hres
    have hN_eq : M + boundLB D (D - 1) + boundNA D (D - 1) + 1 = M + pad + 1 := by dsimp [pad]; omega
    have hfdep' : DependsOnlyLt (M + pad + 1) f := fun x y hxy => hdep x y (fun i hi => hxy i (by omega))
    have hflips := hind M (Nat.le_refl M) (M + pad + 1) f (by omega) hfdep' (hN_eq ▸ hdeg) (hN_eq ▸ hiter)
    intro x y
    have hstep : ∀ k ≤ M, ∀ a b : Nat → Bool, (∀ i, k ≤ i → i < M → a i = b i) → f a = f b := by
      intro k; induction k with
      | zero => intro _ a b hab; exact hdep a b (fun i hi => hab i (Nat.zero_le i) hi)
      | succ k ihk =>
        intro hk a b hab
        let a' := if a k = b k then a else flipAt a k
        have hfa : f a = f a' := by dsimp [a']; split; rfl; exact (hflips k (by omega) a).symm
        rw [hfa]; apply ihk (by omega)
        intro i hi1 hi2; by_cases hik : i = k
        · subst hik; dsimp [a']; split; assumption; unfold flipAt; simp; cases ha : a i <;> cases hb : b i <;> simp_all
        · dsimp [a']; split; exact hab i (by omega) hi2; unfold flipAt; simp [hik]; exact hab i (by omega) hi2
    exact hstep M (Nat.le_refl M) x y (fun i hi1 hi2 => by omega)
  refine ⟨hdeg_rigid, ?_⟩
  intro D M hD f lam hdep hre him heig
  have hiter_eig : ∀ k x, f (iterQlp g0 g1 g2 k x) = gaussMul (gaussPow lam k) (f x) := by
    intro k; induction k with
    | zero => intro x; unfold iterQlp gaussPow gaussMul; cases f x; simp
    | succ k ihk =>
      intro x; rw [iterQlp_succ_right, heig, ihk]
      change gaussMul lam (gaussMul (gaussPow lam k) (f x)) = gaussMul (gaussMul lam (gaussPow lam k)) (f x)
      unfold gaussMul; exact Prod.ext (by grind) (by grind)
  have hre_iter : HasIntDegLe D (M + boundLB D (D - 1) + boundNA D (D - 1) + 1) (fun x => (f (iterQlp g0 g1 g2 D x)).1) := by
    have heq : (fun x => (f (iterQlp g0 g1 g2 D x)).1) =
        fun x => (gaussPow lam D).1 * (f x).1 + (-(gaussPow lam D).2) * (f x).2 := by
      funext x; rw [hiter_eig D x]; unfold gaussMul; dsimp only; grind
    rw [heq]; exact hasIntDegLeFrom_lin _ _ D 0 _ _ _ hre him
  have him_iter : HasIntDegLe D (M + boundLB D (D - 1) + boundNA D (D - 1) + 1) (fun x => (f (iterQlp g0 g1 g2 D x)).2) := by
    have heq : (fun x => (f (iterQlp g0 g1 g2 D x)).2) =
        fun x => (gaussPow lam D).1 * (f x).2 + (gaussPow lam D).2 * (f x).1 := by
      funext x; rw [hiter_eig D x]; unfold gaussMul; dsimp only
    rw [heq]; exact hasIntDegLeFrom_lin _ _ D 0 _ _ _ him hre
  have hre_c := hdeg_rigid D M hD (fun x => (f x).1) (fun x y hxy => by dsimp only; rw [hdep x y hxy]) hre hre_iter
  have him_c := hdeg_rigid D M hD (fun x => (f x).2) (fun x y hxy => by dsimp only; rw [hdep x y hxy]) him him_iter
  intro x y; exact Prod.ext (hre_c x y) (him_c x y)

end Ruliology.CellularAutomata.Rule30AllDegWalshRigidity
