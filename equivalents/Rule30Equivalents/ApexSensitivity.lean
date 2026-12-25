module

public import Rule30Equivalents.AlgebraicDegree
public import Ruliology.CellularAutomata.Rule30ConeNoiseStability
public import Ruliology.CellularAutomata.Rule30ConeCertificates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Huang's sensitivity theorem and `Ω(√t)` sensitivity and certificate lower bounds for Rule 30

Formalizes Hao Huang's (2019) induced-subgraph theorem on the `d`-dimensional hypercube, the
Gotsman–Linial (1992) parity reduction from full `𝔽₂`-degree to pointwise sensitivity, and their
application to the Rule 30 light-cone apex `coneApex t` via `AlgebraicDegree.coef_center_top`:

* `huang_induced_subgraph`: every subset `U` of `{0, 1}^d` (`d ≥ 1`) with `|U| > 2^(d - 1)`
  contains a vertex `y ∈ U` whose induced degree in `Q_d[U]` satisfies `d ≤ deg_U(y)^2`.
  The proof constructs Huang's signed adjacency matrix `A_d` (`A_d^2 = d • I`) and uses the
  bipartite parity involution `J` (`J A_d = -A_d J`) to obtain `finrank (ker (A_d - √d • I)) = 2^(d - 1)`
  without trace or spectral theory, followed by Grassmann's dimension formula and a maximum-entry bound.
* `exists_sensitivity_sq_ge_of_coef_univ`: for every `d ≥ 1`, every Boolean function
  `g : (Fin d → Bool) → Bool` with top-degree `𝔽₂` monomial `coef g univ = 1` admits a vertex `y`
  with `d ≤ sens(g, y)^2`.
* `exists_coneApex_sensitivity_sq_ge`: for every `t ≥ 1`, there exists an input
  `u : Fin (2 ^ (2 * t + 1))` such that
  `2 * t - 1 ≤ (pointSensitivity (2 * t + 1) (coneApex t) u - 1) ^ 2`
  (improving the constant lower bound `≥ 2` in `Rule30ConeNoiseStability` to `⌈√(2t - 1)⌉ + 1`
  for every `t ≥ 1`), and every subcube certificate `mask` at `u` satisfies
  `2 * t - 1 ≤ (codim (2 * t + 1) mask - 1) ^ 2`.
* `exists_evol_sensitivity_sq_ge`: the corresponding `Ω(√t)` sensitivity lower bound stated directly
  on `Rule30Realization.evol · t 0` over `ℤ → Bool`.

As in `AlgebraicDegree` and `QueryComplexity`, these are worst-case Boolean-function complexity
lower bounds for computing the `t`-step map from an arbitrary initial configuration; they do not
directly decide Prize Problem 3, where the initial row is the fixed single black cell.
-/

@[expose] public section

namespace Rule30Equivalents.ApexSensitivity

set_option autoImplicit false

open Finset Ruliology.CellularAutomata Rule30Jen Rule30Realization
  Rule30ConeNoiseStability Rule30ConeCertificates Rule30Equivalents.AlgebraicDegree

/-! ### 1. Huang's Signed Adjacency Matrix on the `d`-Hypercube -/

/-- Two vertices of the `d`-cube are adjacent if they differ in exactly one coordinate. -/
private def HypercubeAdj {d : ℕ} (x y : Fin d → Bool) : Prop :=
  ∃ j : Fin d, y = Function.update x j (!x j)

/-- Induced degree of `y` in the subgraph of the `d`-cube induced by `U`. -/
def inducedDeg {d : ℕ} (U : Finset (Fin d → Bool)) (y : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin d => Function.update y j (!y j) ∈ U).card

/-- Pointwise Boolean sensitivity of `g : (Fin d → Bool) → Bool` at `y`. -/
def boolSens {d : ℕ} (g : (Fin d → Bool) → Bool) (y : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin d => g (Function.update y j (!y j)) ≠ g y).card

/-- Huang's recursive signed adjacency matrix `A_d` on `{0, 1}^d`:
`A_0 = 0`, `A_{d+1} = [[A_d, I], [I, -A_d]]`. -/
private def huangMatrix : (d : ℕ) → Matrix (Fin d → Bool) (Fin d → Bool) ℝ
  | 0 => 0
  | d + 1 => Matrix.of fun x y =>
      if x 0 = y 0 then
        (if x 0 then (-1 : ℝ) else 1) * huangMatrix d (Fin.tail x) (Fin.tail y)
      else if Fin.tail x = Fin.tail y then 1 else 0

private theorem huangMatrix_abs_le_one : ∀ (d : ℕ) (x y : Fin d → Bool),
    |huangMatrix d x y| ≤ 1
  | 0, _, _ => by simp [huangMatrix]
  | d + 1, x, y => by
    simp only [huangMatrix, Matrix.of_apply]
    by_cases h0 : x 0 = y 0
    · rw [ite_eq_left h0, abs_mul]
      have hsign : |if x 0 = true then (-1 : ℝ) else 1| = 1 := by cases x 0 <;> simp
      rw [hsign, one_mul]
      exact huangMatrix_abs_le_one d (Fin.tail x) (Fin.tail y)
    · rw [ite_eq_right h0]
      by_cases ht : Fin.tail x = Fin.tail y
      · simp [ht]
      · simp [ht]

private theorem huangMatrix_ne_zero_imp_adj : ∀ (d : ℕ) (x y : Fin d → Bool),
    huangMatrix d x y ≠ 0 → HypercubeAdj x y
  | 0, _, _, h => by simp [huangMatrix] at h
  | d + 1, x, y, h => by
    simp only [huangMatrix, Matrix.of_apply] at h
    by_cases h0 : x 0 = y 0
    · rw [ite_eq_left h0] at h
      have htail : huangMatrix d (Fin.tail x) (Fin.tail y) ≠ 0 := by
        intro hz; rw [hz, mul_zero] at h; exact h rfl
      obtain ⟨j, hj⟩ := huangMatrix_ne_zero_imp_adj d (Fin.tail x) (Fin.tail y) htail
      refine ⟨j.succ, funext fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, h0]
      · intro k
        have hk := congrFun hj k
        simpa [Fin.tail, Function.update_apply] using hk
    · rw [ite_eq_right h0] at h
      have htail : Fin.tail x = Fin.tail y := by
        by_contra hne; rw [ite_eq_right hne] at h; exact h rfl
      refine ⟨0, funext fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · simp only [Function.update_self]
        cases hx : x 0 <;> cases hy : y 0 <;> simp_all
      · intro k
        have hk := congrFun htail k
        simpa [Fin.tail, Function.update_apply] using hk.symm

private theorem sum_fin_succ_bool {d : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (d + 1) → Bool) → α) :
    ∑ y : Fin (d + 1) → Bool, f y =
      ∑ y' : Fin d → Bool, (f (Fin.cons false y') + f (Fin.cons true y')) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => Bool))
    (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Fintype.sum_bool, add_comm]

private theorem huangMatrix_mul_self : ∀ (d : ℕ),
    huangMatrix d * huangMatrix d = (d : ℝ) • (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℝ)
  | 0 => by ext x y; simp [huangMatrix]
  | d + 1 => by
    ext x z
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [sum_fin_succ_bool]
    have ih := huangMatrix_mul_self d
    have ih_entry : ∀ a b : Fin d → Bool,
        ∑ y' : Fin d → Bool, huangMatrix d a y' * huangMatrix d y' b =
          if a = b then (d : ℝ) else 0 := by
      intro a b
      have h := congrFun (congrFun ih a) b
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
    have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hz_eq : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    have hxz : (x = z) ↔ (x 0 = z 0 ∧ Fin.tail x = Fin.tail z) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; rw [hx_eq, hz_eq, h1, h2]
    cases hx0 : x 0 <;> cases hz0 : z 0
    · -- x 0 = false, z 0 = false
      simp only [huangMatrix, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons, hx0, hz0,
        Bool.false_eq_true, ↓reduceIte, one_mul, Bool.true_eq_false]
      rw [Finset.sum_add_distrib, ih_entry (Fin.tail x) (Fin.tail z)]
      have hdelta : ∑ y' : Fin d → Bool,
          (if Fin.tail x = y' then (1 : ℝ) else 0) * (if y' = Fin.tail z then 1 else 0) =
          if Fin.tail x = Fin.tail z then 1 else 0 := by
        simp [eq_comm]
      rw [hdelta]
      by_cases ht : Fin.tail x = Fin.tail z
      · have heq : x = z := hxz.mpr ⟨by rw [hx0, hz0], ht⟩
        simp [heq]
      · have hne : x ≠ z := fun h => ht (hxz.mp h).2
        simp [ht, hne]
    · -- x 0 = false, z 0 = true
      simp only [huangMatrix, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons, hx0, hz0,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, mul_neg]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ y' : Fin d → Bool, huangMatrix d (Fin.tail x) y' * (if y' = Fin.tail z then (1 : ℝ) else 0) =
          huangMatrix d (Fin.tail x) (Fin.tail z) := by simp
      have h2 : ∑ y' : Fin d → Bool, -((if Fin.tail x = y' then (1 : ℝ) else 0) * huangMatrix d y' (Fin.tail z)) =
          -huangMatrix d (Fin.tail x) (Fin.tail z) := by simp [eq_comm]
      have hne : x ≠ z := fun h => by have := (hxz.mp h).1; rw [hx0, hz0] at this; exact Bool.false_ne_true this
      rw [h1, h2, add_neg_cancel, ite_eq_right hne, mul_zero]
    · -- x 0 = true, z 0 = false
      simp only [huangMatrix, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons, hx0, hz0,
        Bool.true_eq_false, ↓reduceIte, one_mul, Bool.false_eq_true, neg_mul]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ y' : Fin d → Bool, (if Fin.tail x = y' then (1 : ℝ) else 0) * huangMatrix d y' (Fin.tail z) =
          huangMatrix d (Fin.tail x) (Fin.tail z) := by simp [eq_comm]
      have h2 : ∑ y' : Fin d → Bool, -(huangMatrix d (Fin.tail x) y' * (if y' = Fin.tail z then (1 : ℝ) else 0)) =
          -huangMatrix d (Fin.tail x) (Fin.tail z) := by simp
      have hne : x ≠ z := fun h => by have := (hxz.mp h).1; rw [hx0, hz0] at this; exact Bool.false_ne_true this.symm
      rw [h1, h2, add_neg_cancel, ite_eq_right hne, mul_zero]
    · -- x 0 = true, z 0 = true
      simp only [huangMatrix, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons, hx0, hz0,
        Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, neg_mul, mul_neg, neg_neg, one_mul]
      rw [Finset.sum_add_distrib, ih_entry (Fin.tail x) (Fin.tail z)]
      have hdelta : ∑ y' : Fin d → Bool,
          (if Fin.tail x = y' then (1 : ℝ) else 0) * (if y' = Fin.tail z then 1 else 0) =
          if Fin.tail x = Fin.tail z then 1 else 0 := by
        simp [eq_comm]
      rw [hdelta]
      by_cases ht : Fin.tail x = Fin.tail z
      · have heq : x = z := hxz.mpr ⟨by rw [hx0, hz0], ht⟩
        simp [heq, add_comm]
      · have hne : x ≠ z := fun h => ht (hxz.mp h).2
        simp [ht, hne]

/-! ### 2. Bipartite Parity Involution and Huang's Induced Subgraph Theorem -/

private def paritySign {d : ℕ} (x : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if x j then (-1 : ℝ) else 1

private theorem paritySign_mul_self {d : ℕ} (x : Fin d → Bool) :
    paritySign x * paritySign x = 1 := by
  dsimp only [paritySign]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  cases x j <;> norm_num

private theorem paritySign_update {d : ℕ} (x : Fin d → Bool) (j : Fin d) :
    paritySign (Function.update x j (!x j)) = -paritySign x := by
  dsimp only [paritySign]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j, (if Function.update x j (!x j) i = true then (-1 : ℝ) else 1) =
      ∏ i ∈ Finset.univ.erase j, (if x i = true then (-1 : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  cases x j <;> simp

private def parityInvLin (d : ℕ) : ((Fin d → Bool) → ℝ) →ₗ[ℝ] ((Fin d → Bool) → ℝ) where
  toFun v x := paritySign x * v x
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp; ring

private theorem parityInvLin_invol (d : ℕ) (v : (Fin d → Bool) → ℝ) :
    parityInvLin d (parityInvLin d v) = v := by
  ext x
  simp only [parityInvLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, paritySign_mul_self, one_mul]

private theorem huang_anticomm_parity (d : ℕ) (v : (Fin d → Bool) → ℝ) :
    (huangMatrix d).mulVec (parityInvLin d v) = -parityInvLin d ((huangMatrix d).mulVec v) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, parityInvLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hA : huangMatrix d x y = 0
  · simp [hA]
  · obtain ⟨j, rfl⟩ := huangMatrix_ne_zero_imp_adj d x y hA
    rw [paritySign_update x j]
    ring

/-- **Huang's Induced Subgraph Theorem (2019)**: for every `d ≥ 1` and every subset `U` of the
`d`-dimensional hypercube with `|U| > 2 ^ (d - 1)`, there exists a vertex `y ∈ U` whose induced
degree in `Q_d[U]` satisfies `d ≤ inducedDeg U y ^ 2`. -/
theorem huang_induced_subgraph {d : ℕ} (hd : 1 ≤ d) (U : Finset (Fin d → Bool))
    (hU : 2 ^ (d - 1) < U.card) :
    ∃ y ∈ U, d ≤ inducedDeg U y ^ 2 := by
  let T : ((Fin d → Bool) → ℝ) →ₗ[ℝ] ((Fin d → Bool) → ℝ) := Matrix.mulVecLin (huangMatrix d)
  let lam : ℝ := Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hd_pos
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hlam_sq : lam * lam = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
  have hT_sq : ∀ v : (Fin d → Bool) → ℝ, T (T v) = (d : ℝ) • v := fun v => by
    change (huangMatrix d).mulVec ((huangMatrix d).mulVec v) = (d : ℝ) • v
    rw [Matrix.mulVec_mulVec, huangMatrix_mul_self d, Matrix.smul_mulVec, Matrix.one_mulVec]
  let Vpos : Submodule ℝ ((Fin d → Bool) → ℝ) := LinearMap.ker (T - lam • LinearMap.id)
  let Vneg : Submodule ℝ ((Fin d → Bool) → ℝ) := LinearMap.ker (T + lam • LinearMap.id)
  have hmem_pos : ∀ v : (Fin d → Bool) → ℝ, v ∈ Vpos ↔ T v = lam • v := fun v => by
    simp [Vpos, LinearMap.mem_ker, sub_eq_zero]
  have hmem_neg : ∀ v : (Fin d → Bool) → ℝ, v ∈ Vneg ↔ T v = -(lam • v) := fun v => by
    simp [Vneg, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hinf : Vpos ⊓ Vneg = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hp : T v = lam • v := (hmem_pos v).mp hv.1
    have hn : T v = -(lam • v) := (hmem_neg v).mp hv.2
    have h2 : (2 * lam) • v = 0 := by
      ext x
      have hx1 := congrFun hp x
      have hx2 := congrFun hn x
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply] at hx1 hx2 ⊢
      linarith
    have h2ne : (2 * lam : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hlam_ne
    exact (smul_eq_zero.mp h2).resolve_left h2ne
  have hsup : Vpos ⊔ Vneg = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let v1 : (Fin d → Bool) → ℝ := (2 * lam)⁻¹ • (T v + lam • v)
    let v2 : (Fin d → Bool) → ℝ := (2 * lam)⁻¹ • (lam • v - T v)
    have hv1 : v1 ∈ Vpos := by
      rw [hmem_pos]
      dsimp only [v1]
      rw [map_smul, map_add, hT_sq, map_smul]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hlam_sq]
      ring
    have hv2 : v2 ∈ Vneg := by
      rw [hmem_neg]
      dsimp only [v2]
      rw [map_smul, map_sub, map_smul, hT_sq]
      ext x
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      rw [← hlam_sq]
      ring
    have hsum : v = v1 + v2 := by
      ext x
      simp only [v1, v2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hlam_ne]
      ring
    rw [hsum]
    exact Submodule.add_mem_sup hv1 hv2
  let J := parityInvLin d
  have hJ_pos_neg : ∀ v ∈ Vpos, J v ∈ Vneg := fun v hv => by
    rw [hmem_pos] at hv; rw [hmem_neg]
    change (huangMatrix d).mulVec (J v) = -(lam • J v)
    rw [huang_anticomm_parity]
    change -J (T v) = -(lam • J v)
    rw [hv, map_smul]
  have hJ_neg_pos : ∀ v ∈ Vneg, J v ∈ Vpos := fun v hv => by
    rw [hmem_neg] at hv; rw [hmem_pos]
    change (huangMatrix d).mulVec (J v) = lam • J v
    rw [huang_anticomm_parity]
    change -J (T v) = lam • J v
    rw [hv, map_neg, map_smul, neg_neg]
  let ePN : Vpos ≃ₗ[ℝ] Vneg :=
    { toFun := fun v => ⟨J v.1, hJ_pos_neg v.1 v.2⟩
      map_add' := fun a b => Subtype.ext (map_add J a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul J c a.1)
      invFun := fun v => ⟨J v.1, hJ_neg_pos v.1 v.2⟩
      left_inv := fun v => Subtype.ext (parityInvLin_invol d v.1)
      right_inv := fun v => Subtype.ext (parityInvLin_invol d v.1) }
  have hdim_eq : Module.finrank ℝ Vpos = Module.finrank ℝ Vneg := ePN.finrank_eq
  have hdim_V : Module.finrank ℝ ((Fin d → Bool) → ℝ) = 2 ^ d := by
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_bool, Fintype.card_fin]
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq Vpos Vneg
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hdim_V, ← hdim_eq] at hdim_sum
  have hdim_pos : Module.finrank ℝ Vpos = 2 ^ (d - 1) := by
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv => lhs; rw [this, pow_succ]
      ring
    omega
  -- Support subspace W_U = {v | ∀ x ∉ U, v x = 0}
  let WU : Submodule ℝ ((Fin d → Bool) → ℝ) :=
    { carrier := {v | ∀ x, x ∉ U → v x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb x hx => by simp [Pi.add_apply, ha x hx, hb x hx]
      smul_mem' := fun c _ ha x hx => by simp [Pi.smul_apply, ha x hx] }
  let eWU : WU ≃ₗ[ℝ] ({x // x ∈ U} → ℝ) :=
    { toFun := fun v x => v.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun x => if h : x ∈ U then f ⟨x, h⟩ else 0,
        fun x hx => by simp [hx]⟩
      left_inv := fun v => by
        apply Subtype.ext; ext x
        by_cases hx : x ∈ U
        · simp [hx]
        · simp [hx, v.2 x hx]
      right_inv := fun f => by ext ⟨x, hx⟩; simp [hx] }
  have hdim_WU : Module.finrank ℝ WU = U.card := by
    rw [eWU.finrank_eq, Module.finrank_pi_fintype]
    simp
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Vpos WU
  have hsup_le : Module.finrank ℝ ↥(Vpos ⊔ WU) ≤ 2 ^ d := by
    rw [← hdim_V]; exact Submodule.finrank_le (Vpos ⊔ WU)
  have hpow2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv => lhs; rw [this, pow_succ]
    ring
  have hinf_pos : 0 < Module.finrank ℝ ↥(Vpos ⊓ WU) := by omega
  have hne_bot : Vpos ⊓ WU ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rcases hv_mem with ⟨hv_pos, hv_U⟩
  have hU_ne : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv_ne; ext x; exact hv_U x (by simp [hemp])
  obtain ⟨y, hyU, hy_max⟩ := Finset.exists_max_image U (fun x => |v x|) hU_ne
  have hvy_pos : 0 < |v y| := by
    by_contra hle
    have hvy0 : |v y| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hv_ne; ext x
    by_cases hx : x ∈ U
    · exact abs_eq_zero.mp (le_antisymm (by linarith [hy_max x hx]) (abs_nonneg _))
    · exact hv_U x hx
  have hTvy : (huangMatrix d).mulVec v y = lam * v y := by
    have := congrFun ((hmem_pos v).mp hv_pos) y
    simpa [T, Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul] using this
  have h_abs_eq : lam * |v y| = |∑ z : Fin d → Bool, huangMatrix d y z * v z| := by
    rw [← abs_of_pos hlam_pos, ← abs_mul, ← hTvy]; rfl
  have h_le_sum : |∑ z : Fin d → Bool, huangMatrix d y z * v z| ≤
      ∑ z : Fin d → Bool, |huangMatrix d y z * v z| := Finset.abs_sum_le_sum_abs _ _
  -- Bound the sum by the induced neighbors of y in U
  let N : Finset (Fin d) := Finset.univ.filter fun j : Fin d => Function.update y j (!y j) ∈ U
  have h_sum_le_N : ∑ z : Fin d → Bool, |huangMatrix d y z * v z| ≤
      ∑ j ∈ N, |v (Function.update y j (!y j))| := by
    have hinj : Set.InjOn (fun j : Fin d => Function.update y j (!y j)) (N : Set (Fin d)) := by
      intro a _ b _ hab
      by_contra hne
      have h := congrFun hab a
      simp [hne] at h
    have himg : ∑ z ∈ N.image (fun j : Fin d => Function.update y j (!y j)), |v z| =
        ∑ j ∈ N, |v (Function.update y j (!y j))| := Finset.sum_image (f := fun z => |v z|) hinj
    rw [← himg]
    have hsupp : ∀ z : Fin d → Bool, z ∉ N.image (fun j : Fin d => Function.update y j (!y j)) →
        |huangMatrix d y z * v z| = 0 := by
      intro z hz
      by_cases hA : huangMatrix d y z = 0
      · simp [hA]
      · by_cases hzU : z ∈ U
        · exfalso; apply hz
          obtain ⟨j, rfl⟩ := huangMatrix_ne_zero_imp_adj d y z hA
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzU⟩, rfl⟩
        · simp [hv_U z hzU]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hsupp z hz)]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [abs_mul]
    calc |huangMatrix d y z| * |v z| ≤ 1 * |v z| :=
          mul_le_mul_of_nonneg_right (huangMatrix_abs_le_one d y z) (abs_nonneg _)
      _ = |v z| := one_mul _
  have h_N_le : ∑ j ∈ N, |v (Function.update y j (!y j))| ≤ (N.card : ℝ) * |v y| := by
    calc ∑ j ∈ N, |v (Function.update y j (!y j))|
        ≤ ∑ _j ∈ N, |v y| := Finset.sum_le_sum fun j hj => hy_max _ (Finset.mem_filter.mp hj).2
      _ = (N.card : ℝ) * |v y| := by simp
  have hlam_le : lam ≤ (N.card : ℝ) := by
    have hmul : lam * |v y| ≤ (N.card : ℝ) * |v y| := by linarith
    exact le_of_mul_le_mul_right hmul hvy_pos
  have hsq_real : (d : ℝ) ≤ ((N.card : ℝ)) ^ 2 := by
    have h1 : lam ^ 2 ≤ ((N.card : ℝ)) ^ 2 := by nlinarith
    rw [sq, hlam_sq] at h1
    exact h1
  refine ⟨y, hyU, ?_⟩
  exact_mod_cast hsq_real

/-! ### 3. Gotsman–Linial Parity Reduction (`F_2`-Degree to Sensitivity) -/

private def boolParity {d : ℕ} (y : Fin d → Bool) : Bool :=
  decide ((Finset.univ.filter fun j : Fin d => y j = true).card % 2 = 1)

private theorem boolParity_update {d : ℕ} (y : Fin d → Bool) (j : Fin d) :
    boolParity (Function.update y j (!y j)) = !boolParity y := by
  dsimp only [boolParity]
  cases hyj : y j
  · let S := Finset.univ.filter fun i : Fin d => y i = true
    let S' := Finset.univ.filter fun i : Fin d => Function.update y j (!false) i = true
    have hj_not : j ∉ S := by simp [S, hyj]
    have hS' : S' = insert j S := by
      ext i; simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = j
      · subst hi; simp [hyj]
      · simp [hi]
    have hcard : S'.card = S.card + 1 := by rw [hS', Finset.card_insert_of_notMem hj_not]
    change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
    rw [hcard]
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h
    · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
  · let S := Finset.univ.filter fun i : Fin d => y i = true
    let S' := Finset.univ.filter fun i : Fin d => Function.update y j (!true) i = true
    have hj_mem : j ∈ S := by simp [S, hyj]
    have hS' : S' = S.erase j := by
      ext i; simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = j
      · subst hi; simp [hyj]
      · simp [hi]
    have hcard : S'.card + 1 = S.card := by
      rw [hS', Finset.card_erase_add_one hj_mem]
    change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one S'.card with h | h
    · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl

private theorem coef_boolParity_univ {d : ℕ} (hd : 2 ≤ d) :
    coef (boolParity (d := d)) Finset.univ = 0 := by
  have h0 : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  rw [coef_of_mem h0]
  have hderiv : deriv ⟨0, by omega⟩ (boolParity (d := d)) = fun _ => true := by
    funext y
    dsimp only [deriv]
    have h1 : Function.update y ⟨0, by omega⟩ true =
        Function.update (Function.update y ⟨0, by omega⟩ false) ⟨0, by omega⟩
          (!(Function.update y ⟨0, by omega⟩ false ⟨0, by omega⟩)) := by
      simp [Function.update_idem]
    rw [h1, boolParity_update]
    cases boolParity (Function.update y ⟨0, by omega⟩ false) <;> rfl
  rw [hderiv]
  refine coef_const ?_ true
  rw [← Finset.card_pos, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Gotsman–Linial + Huang sensitivity theorem**: for every `d ≥ 1` and every Boolean function
`g : (Fin d → Bool) → Bool` whose top-degree `𝔽₂` monomial `∏_{j} y_j` is nonzero
(`coef g univ = 1`), there exists `y : Fin d → Bool` with `d ≤ boolSens g y ^ 2`. -/
theorem exists_sensitivity_sq_ge_of_coef_univ {d : ℕ} (hd : 1 ≤ d)
    (g : (Fin d → Bool) → Bool) (hg : coef g Finset.univ = 1) :
    ∃ y : Fin d → Bool, d ≤ boolSens g y ^ 2 := by
  by_cases hd2 : d = 1
  · subst hd2
    let y0 : Fin 1 → Bool := fun _ => false
    have hflip : g (Function.update y0 0 (!y0 0)) ≠ g y0 := by
      have h0 : (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) := Finset.mem_univ 0
      rw [coef_of_mem h0] at hg
      have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
        ext j; simp [Fin.eq_zero j]
      rw [herase, coef, Finset.powerset_empty, Finset.sum_singleton] at hg
      have hind0 : ind (∅ : Finset (Fin 1)) = y0 := by funext j; simp [ind, y0]
      have hupd1 : Function.update y0 0 true = Function.update y0 0 (!y0 0) := rfl
      have hupd0 : Function.update y0 0 false = y0 := by
        funext j; rw [Fin.eq_zero j]; simp [y0]
      simp only [deriv, hind0, hupd1, hupd0] at hg
      intro heq
      simp only [heq, Bool.xor_self, Bool.false_eq_true, ↓reduceIte] at hg
      exact absurd hg (by decide)
    refine ⟨y0, ?_⟩
    have hcard : 1 ≤ boolSens g y0 := by
      dsimp only [boolSens]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hflip⟩⟩
    nlinarith
  have hd_ge2 : 2 ≤ d := by omega
  let h : (Fin d → Bool) → Bool := fun y => xor (g y) (boolParity y)
  have hh_coef : coef h Finset.univ = 1 := by
    dsimp only [h]
    rw [coef_xor, hg, coef_boolParity_univ hd_ge2, add_zero]
  let U1 : Finset (Fin d → Bool) := Finset.univ.filter fun y => h y = true
  let U0 : Finset (Fin d → Bool) := Finset.univ.filter fun y => h y = false
  -- `coef h univ` equals `U1.card` modulo 2 via the bijection `U ↦ ind U`
  have hcard_mod2 : (U1.card : ZMod 2) = 1 := by
    rw [← hh_coef, coef]
    have hbij : ∑ U ∈ (Finset.univ : Finset (Fin d)).powerset, (if h (ind U) = true then (1 : ZMod 2) else 0) =
        ∑ y : Fin d → Bool, (if h y = true then (1 : ZMod 2) else 0) := by
      refine Finset.sum_bij (fun U _ => ind U) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro A _ B _ hAB
        ext j
        have := congrFun hAB j
        simpa [ind] using this
      · intro y _
        refine ⟨Finset.univ.filter fun j => y j = true, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        funext j; simp [ind]
    rw [hbij, Finset.sum_boole]
  have hsum_card : U1.card + U0.card = 2 ^ d := by
    have hdisj : Disjoint U1 U0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 => by simp [h1] at h0
    have hunion : U1 ∪ U0 = Finset.univ := by
      ext y; simp only [U1, U0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases h y <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  have hne_half : U1.card ≠ 2 ^ (d - 1) := by
    intro heq
    rw [heq] at hcard_mod2
    have hzero : ((2 ^ (d - 1) : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_pow, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_pow (by omega)]
    rw [hzero] at hcard_mod2
    exact absurd hcard_mod2 (by decide)
  have hpow2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv => lhs; rw [this, pow_succ]
    ring
  have hex_big : ∃ b : Bool, 2 ^ (d - 1) < (Finset.univ.filter fun y => h y = b).card := by
    by_cases hgt : 2 ^ (d - 1) < U1.card
    · exact ⟨true, hgt⟩
    · refine ⟨false, ?_⟩
      change 2 ^ (d - 1) < U0.card
      omega
  obtain ⟨b, hb⟩ := hex_big
  obtain ⟨y, hyU, hdeg⟩ := huang_induced_subgraph (by omega : 1 ≤ d) _ hb
  have hy_eq : h y = b := (Finset.mem_filter.mp hyU).2
  have hdeg_eq : inducedDeg (Finset.univ.filter fun z => h z = b) y = boolSens g y := by
    dsimp only [inducedDeg, boolSens]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [h] at hy_eq ⊢
    rw [boolParity_update, ← hy_eq]
    cases g (Function.update y j (!y j)) <;> cases g y <;> cases boolParity y <;> simp
  rw [hdeg_eq] at hdeg
  exact ⟨y, hdeg⟩

/-! ### 4. Application to Rule 30 Light-Cone Apex `coneApex t` and Subcube Certificates -/

private theorem headBit_prepend {k : ℕ} (b : Bool) (w : Fin (2 ^ k)) :
    headBit (prependBit b w) = b := by
  dsimp only [headBit, prependBit]; have hw := w.isLt; cases b <;> simp [hw]

private theorem edgeDst_prepend {k : ℕ} (b : Bool) (w : Fin (2 ^ k)) :
    edgeDst (prependBit b w) = w := by
  apply Fin.ext; dsimp only [edgeDst, prependBit]
  have hw := w.isLt
  cases b
  · simp [Nat.mod_eq_of_lt hw]
  · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hw]

private theorem wordBitFin_flipCoord : ∀ {L : ℕ} (j i : Fin L) (u : Fin (2 ^ L)),
    wordBitFin (flipCoord j u) i = if i = j then !(wordBitFin u i) else wordBitFin u i
  | 0, j, _, _ => nomatch j
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩, u => by
    dsimp only [flipCoord, wordBitFin]; rw [headBit_prepend, ite_eq_left rfl]
  | _ + 1, ⟨0, _⟩, ⟨i' + 1, hi⟩, u => by
    dsimp only [flipCoord, wordBitFin]
    rw [edgeDst_prepend, ite_eq_right (fun h => by injection h; omega)]
  | _ + 1, ⟨j' + 1, hj⟩, ⟨0, _⟩, u => by
    dsimp only [flipCoord, wordBitFin]
    rw [headBit_prepend, ite_eq_right (fun h => by injection h; omega)]
  | _ + 1, ⟨j' + 1, hj⟩, ⟨i' + 1, hi⟩, u => by
    dsimp only [flipCoord, wordBitFin]
    rw [edgeDst_prepend, wordBitFin_flipCoord ⟨j', Nat.lt_of_succ_lt_succ hj⟩ ⟨i', Nat.lt_of_succ_lt_succ hi⟩ (edgeDst u)]
    by_cases he : i' = j'
    · subst he; simp
    · rw [ite_eq_right (fun h => he (by injection h)), ite_eq_right (fun h => he (by injection h; omega))]

private theorem wordBitFin_spatialStepWord : ∀ (k : ℕ) (u : Fin (2 ^ (k + 2))) (i : Fin k),
    wordBitFin (spatialStepWord k u) i =
      rule (wordBitFin u ⟨i.val, by omega⟩) (wordBitFin u ⟨i.val + 1, by omega⟩) (wordBitFin u ⟨i.val + 2, by omega⟩)
  | 0, _, i => nomatch i
  | _ + 1, u, ⟨0, _⟩ => by
    dsimp only [spatialStepWord, wordBitFin]; rw [headBit_prepend]
  | k + 1, u, ⟨i' + 1, hi⟩ => by
    dsimp only [spatialStepWord, wordBitFin]; rw [edgeDst_prepend]
    exact wordBitFin_spatialStepWord k (edgeDst u) ⟨i', Nat.lt_of_succ_lt_succ hi⟩

private def ofBits : ∀ {L : ℕ}, (Fin L → Bool) → Fin (2 ^ L)
  | 0, _ => ⟨0, by decide⟩
  | _ + 1, f => prependBit (f ⟨0, Nat.succ_pos _⟩) (ofBits fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private theorem wordBitFin_ofBits : ∀ {L : ℕ} (f : Fin L → Bool) (j : Fin L),
    wordBitFin (ofBits f) j = f j
  | 0, _, j => nomatch j
  | _ + 1, f, ⟨0, _⟩ => by dsimp only [ofBits, wordBitFin]; exact headBit_prepend _ _
  | _ + 1, f, ⟨j + 1, hj⟩ => by
    dsimp only [ofBits, wordBitFin]; rw [edgeDst_prepend]
    exact wordBitFin_ofBits _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem coneApex_eq_evol_gen : ∀ (s : ℕ) (x : ℤ → Bool) (x0 : ℤ) (u : Fin (2 ^ (2 * s + 1))),
    (∀ j : Fin (2 * s + 1), wordBitFin u j = x (x0 + (j.val : ℤ))) →
    coneApex s u = evol x s (x0 + (s : ℤ))
  | 0, x, x0, u, hu => by
    have h0 := hu ⟨0, by decide⟩
    dsimp only [coneApex, wordBitFin, evol] at h0 ⊢
    rw [h0]
  | s + 1, x, x0, u, hu => by
    dsimp only [coneApex]
    have hstep : ∀ i : Fin (2 * s + 1),
        wordBitFin (spatialStepWord (2 * s + 1) u) i = evol x 1 ((x0 + 1) + (i.val : ℤ)) := by
      intro i
      rw [wordBitFin_spatialStepWord (2 * s + 1) u i,
          hu ⟨i.val, by omega⟩, hu ⟨i.val + 1, by omega⟩, hu ⟨i.val + 2, by omega⟩]
      show rule (x (x0 + (i.val : ℤ))) (x (x0 + ((i.val + 1 : ℕ) : ℤ))) (x (x0 + ((i.val + 2 : ℕ) : ℤ))) =
           rule (x (x0 + 1 + (i.val : ℤ) - 1)) (x (x0 + 1 + (i.val : ℤ))) (x (x0 + 1 + (i.val : ℤ) + 1))
      congr 1 <;> congr 1 <;> omega
    have hevol_add : ∀ (a b : ℕ) (y : ℤ → Bool) (p : ℤ), evol (evol y a) b p = evol y (a + b) p := by
      intro a b; induction b with
      | zero => intro y p; rfl
      | succ b ih =>
        intro y p
        show rule (evol (evol y a) b (p - 1)) (evol (evol y a) b p) (evol (evol y a) b (p + 1)) =
             rule (evol y (a + b) (p - 1)) (evol y (a + b) p) (evol y (a + b) (p + 1))
        rw [ih, ih, ih]
    rw [coneApex_eq_evol_gen s (evol x 1) (x0 + 1) (spatialStepWord (2 * s + 1) u) hstep, hevol_add 1 s x]
    rw [show 1 + s = s + 1 by omega]
    congr 1; push_cast; omega

private theorem sumCoordsNat_eq_finset_sum : ∀ (L : ℕ) (g : Fin L → ℕ),
    sumCoordsNat L g = ∑ j : Fin L, g j
  | 0, _ => rfl
  | m + 1, g => by
    dsimp only [sumCoordsNat]
    rw [Fin.sum_univ_succ, sumCoordsNat_eq_finset_sum m]
    rfl

private theorem coneApex_flipWest : ∀ (t : ℕ) (u : Fin (2 ^ (2 * t + 1))),
    coneApex t (flipCoord ⟨0, by omega⟩ u) = !(coneApex t u)
  | 0, u => by dsimp only [coneApex, flipCoord]; rw [headBit_prepend]
  | t + 1, u => by
    have hrule : ∀ a b c : Bool, rule (!a) b c = !(rule a b c) := fun a b c => by
      dsimp only [rule]; cases a <;> cases (b || c) <;> rfl
    have hstep : ∀ (m : ℕ) (v : Fin (2 ^ (m + 3))),
        spatialStepWord (m + 1) (flipCoord ⟨0, by omega⟩ v) = flipCoord ⟨0, by omega⟩ (spatialStepWord (m + 1) v) := by
      intro m v; dsimp only [spatialStepWord, flipCoord]
      rw [headBit_prepend, edgeDst_prepend, headBit_prepend, edgeDst_prepend, hrule]
    dsimp only [coneApex]; rw [hstep (2 * t) u, coneApex_flipWest t]

/-- **Universal `Ω(√t)` pointwise sensitivity and certificate complexity lower bound for Rule 30**:
for every `t ≥ 1`, there exists an input `u : Fin (2 ^ (2 * t + 1))` such that:
1. `2 * t - 1 ≤ (pointSensitivity (2 * t + 1) (coneApex t) u - 1) ^ 2`
   (i.e. `pointSensitivity (2 * t + 1) (coneApex t) u ≥ ⌈√(2t - 1)⌉ + 1`), and
2. every subcube certificate `mask` for `coneApex t` at `u` satisfies
   `2 * t - 1 ≤ (codim (2 * t + 1) mask - 1) ^ 2`. -/
theorem exists_coneApex_sensitivity_sq_ge {t : ℕ} (ht1 : 1 ≤ t) :
    ∃ u : Fin (2 ^ (2 * t + 1)),
      2 * t - 1 ≤ (pointSensitivity (2 * t + 1) (coneApex t) u - 1) ^ 2 ∧
      ∀ mask : Fin (2 * t + 1) → Bool,
        IsCertFor (2 * t + 1) (coneApex t) u mask →
        2 * t - 1 ≤ (codim (2 * t + 1) mask - 1) ^ 2 := by
  by_cases ht : t = 1
  · subst ht
    refine ⟨⟨0, by decide⟩, ?_, fun mask hcert => ?_⟩
    · have hs3 := pointwise_sensitivity_conservation_and_cone_bounds.2.2.2
      rw [hs3]; decide
    · have hs3 := pointwise_sensitivity_conservation_and_cone_bounds.2.2.2
      have hle := (subcube_cardinality_and_sensitivity_certificate_bound 3 (coneApex 1)).2.1
        ⟨0, by decide⟩ mask hcert
      rw [hs3] at hle
      have : 2 ≤ codim 3 mask - 1 := by omega
      nlinarith
  · have ht2 : 2 ≤ t := by omega
    let d := 2 * t - 1
    have hd : 1 ≤ d := by dsimp only [d]; omega
    let embed : (Fin d → Bool) → ℤ → Bool := fun y p =>
      if h : (2 - (t : ℤ)) ≤ p ∧ p ≤ (t : ℤ) then
        y ⟨(p - (2 - (t : ℤ))).toNat, by dsimp only [d]; omega⟩
      else false
    let g : (Fin d → Bool) → Bool := fun y => evol (embed y) t 0
    have hcoef_g : coef g Finset.univ = 1 := by
      have htop := AlgebraicDegree.coef_center_top ht2
      rw [← htop, coef, coef]
      let φ : Finset (Fin d) → Finset ℤ := fun U => U.image fun j => (2 - (t : ℤ)) + (j.val : ℤ)
      refine Finset.sum_bij (fun U _ => φ U) ?_ ?_ ?_ ?_
      · intro U _
        rw [Finset.mem_powerset]
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
        rw [Finset.mem_Icc]
        have := j.isLt; dsimp only [d] at this; omega
      · intro A _ B _ hAB
        ext j
        have hmem : (2 - (t : ℤ)) + (j.val : ℤ) ∈ φ A ↔ (2 - (t : ℤ)) + (j.val : ℤ) ∈ φ B := by
          rw [hAB]
        simp only [φ, Finset.mem_image] at hmem
        constructor
        · intro hj
          rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨k, hk, hkj⟩
          have : k = j := Fin.ext (by omega)
          rwa [← this]
        · intro hj
          rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨k, hk, hkj⟩
          have : k = j := Fin.ext (by omega)
          rwa [← this]
      · intro V hV
        rw [Finset.mem_powerset] at hV
        let U : Finset (Fin d) := Finset.univ.filter fun j => (2 - (t : ℤ)) + (j.val : ℤ) ∈ V
        refine ⟨U, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext p
        simp only [φ, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hp
          have hp_icc := Finset.mem_Icc.mp (hV hp)
          refine ⟨⟨(p - (2 - (t : ℤ))).toNat, by dsimp only [d]; omega⟩, ?_, ?_⟩
          · convert hp using 1; dsimp only; omega
          · dsimp only; omega
      · intro U _
        congr 1; dsimp only [g]
        have hemb : embed (ind U) = ind (φ U) := by
          funext p; dsimp only [embed, ind, φ]
          by_cases h : (2 - (t : ℤ)) ≤ p ∧ p ≤ (t : ℤ)
          · rw [dite_eq_left h]
            simp only [Finset.mem_image, decide_eq_decide]
            constructor
            · intro hj; exact ⟨⟨(p - (2 - (t : ℤ))).toNat, by dsimp only [d]; omega⟩, hj, by dsimp only; omega⟩
            · rintro ⟨j, hj, hjp⟩
              have hfin : (⟨(p - (2 - (t : ℤ))).toNat, by dsimp only [d]; omega⟩ : Fin d) = j :=
                Fin.ext (by dsimp only; omega)
              rwa [hfin]
          · rw [dite_eq_right h]
            symm; rw [decide_eq_false_iff_not, Finset.mem_image]
            rintro ⟨j, _, rfl⟩
            have := j.isLt; dsimp only [d] at this; omega
        rw [hemb]
    obtain ⟨y, hy_sq⟩ := exists_sensitivity_sq_ge_of_coef_univ hd g hcoef_g
    -- Lift `y` to `u : Fin (2 ^ (2 * t + 1))` with bits `0, 1` set to `false`
    let uBits : Fin (2 * t + 1) → Bool := fun i =>
      if h : 2 ≤ i.val then y ⟨i.val - 2, by dsimp only [d]; omega⟩ else false
    let u : Fin (2 ^ (2 * t + 1)) := ofBits uBits
    have hu_apex : coneApex t u = g y := by
      have h := coneApex_eq_evol_gen t (embed y) (-(t : ℤ)) u (fun j => by
        rw [wordBitFin_ofBits]
        dsimp only [uBits, embed]
        by_cases hj : 2 ≤ j.val
        · have hb : (2 - (t : ℤ)) ≤ -(t : ℤ) + (j.val : ℤ) ∧ -(t : ℤ) + (j.val : ℤ) ≤ (t : ℤ) := by omega
          rw [dite_eq_left hj, dite_eq_left hb]
          congr 1; apply Fin.ext; dsimp only; omega
        · have hnb : ¬ ((2 - (t : ℤ)) ≤ -(t : ℤ) + (j.val : ℤ) ∧ -(t : ℤ) + (j.val : ℤ) ≤ (t : ℤ)) := by omega
          rw [dite_eq_right hj, dite_eq_right hnb])
      rwa [show -(t : ℤ) + (t : ℤ) = 0 by omega] at h
    have hu_flip : ∀ j : Fin d,
        coneApex t (flipCoord ⟨j.val + 2, by dsimp only [d] at *; omega⟩ u) = g (Function.update y j (!y j)) := by
      intro j
      have h := coneApex_eq_evol_gen t (embed (Function.update y j (!y j))) (-(t : ℤ))
        (flipCoord ⟨j.val + 2, by dsimp only [d] at *; omega⟩ u) (fun i => by
        rw [wordBitFin_flipCoord, wordBitFin_ofBits]
        dsimp only [uBits, embed]
        by_cases hi : 2 ≤ i.val
        · have hb : (2 - (t : ℤ)) ≤ -(t : ℤ) + (i.val : ℤ) ∧ -(t : ℤ) + (i.val : ℤ) ≤ (t : ℤ) := by omega
          rw [dite_eq_left hi, dite_eq_left hb]
          let i' : Fin d := ⟨i.val - 2, by dsimp only [d]; omega⟩
          have hi'_eq : (⟨(-(t : ℤ) + (i.val : ℤ) - (2 - (t : ℤ))).toNat, by dsimp only [d]; omega⟩ : Fin d) = i' :=
            Fin.ext (by dsimp only [i']; omega)
          rw [hi'_eq]
          by_cases heq : i = ⟨j.val + 2, by dsimp only [d] at *; omega⟩
          · have hji : i' = j := Fin.ext (by dsimp only [i']; have := congrArg Fin.val heq; dsimp only at this; omega)
            rw [ite_eq_left heq, hji, Function.update_self]
            change (!y i') = !y j
            rw [hji]
          · have hji : i' ≠ j := fun h => heq (Fin.ext (by
              have := congrArg Fin.val h; dsimp only [i'] at this; dsimp only; omega))
            rw [ite_eq_right heq, Function.update_of_ne hji]
        · have hne : i ≠ ⟨j.val + 2, by dsimp only [d] at *; omega⟩ := fun h => hi (by
            have := congrArg Fin.val h; dsimp only at this; omega)
          have hnb : ¬ ((2 - (t : ℤ)) ≤ -(t : ℤ) + (i.val : ℤ) ∧ -(t : ℤ) + (i.val : ℤ) ≤ (t : ℤ)) := by omega
          rw [ite_eq_right hne, dite_eq_right hi, dite_eq_right hnb])
      rwa [show -(t : ℤ) + (t : ℤ) = 0 by omega] at h
    -- Relate `pointSensitivity` to `boolSens g y + 1` (extra `+1` from coordinate `0`)
    have hsens_ge : boolSens g y + 1 ≤ pointSensitivity (2 * t + 1) (coneApex t) u := by
      dsimp only [pointSensitivity, boolSens]
      rw [sumCoordsNat_eq_finset_sum]
      let Ssens : Finset (Fin (2 * t + 1)) :=
        Finset.univ.filter fun i => coneApex t (flipCoord i u) ≠ coneApex t u
      have hsum_card : ∑ i : Fin (2 * t + 1),
          (if decide (coneApex t (flipCoord i u) ≠ coneApex t u) = true then 1 else 0) = Ssens.card := by
        simp only [decide_eq_true_eq, Ssens, Finset.sum_boole, Nat.cast_id]
      rw [hsum_card]
      let Simg : Finset (Fin (2 * t + 1)) :=
        (Finset.univ.filter fun j : Fin d => g (Function.update y j (!y j)) ≠ g y).image
          (fun j : Fin d => ⟨j.val + 2, by dsimp only [d] at *; omega⟩)
      have h0_mem : (⟨0, by omega⟩ : Fin (2 * t + 1)) ∈ Ssens := by
        simp only [Ssens, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [coneApex_flipWest]; cases coneApex t u <;> decide
      have h0_not : (⟨0, by omega⟩ : Fin (2 * t + 1)) ∉ Simg := by
        simp only [Simg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        rintro j ⟨_, heq⟩
        have := congrArg Fin.val heq; dsimp only at this; omega
      have hsub : insert ⟨0, by omega⟩ Simg ⊆ Ssens := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | himg
        · exact h0_mem
        · rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩
          simp only [Ssens, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hu_flip j, hu_apex]
          exact (Finset.mem_filter.mp hj).2
      have hcard_img : Simg.card = (Finset.univ.filter fun j : Fin d => g (Function.update y j (!y j)) ≠ g y).card := by
        refine Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
          have := congrArg Fin.val hab; dsimp only at this; omega))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h0_not, hcard_img] at hle
      omega
    have hsq_u : 2 * t - 1 ≤ (pointSensitivity (2 * t + 1) (coneApex t) u - 1) ^ 2 := by
      have h1 : boolSens g y ≤ pointSensitivity (2 * t + 1) (coneApex t) u - 1 := by omega
      exact le_trans hy_sq (Nat.pow_le_pow_left h1 2)
    refine ⟨u, hsq_u, fun mask hcert => ?_⟩
    have hcert_le := (subcube_cardinality_and_sensitivity_certificate_bound (2 * t + 1) (coneApex t)).2.1
      u mask hcert
    have h2 : pointSensitivity (2 * t + 1) (coneApex t) u - 1 ≤ codim (2 * t + 1) mask - 1 := by omega
    exact le_trans hsq_u (Nat.pow_le_pow_left h2 2)

/-- Direct `Rule30Realization.evol` formulation: for every `t ≥ 1`, there exists an initial
configuration `x : ℤ → Bool` whose number of sensitive sites in `[-t, t]` for `evol · t 0`
satisfies `2 * t - 1 ≤ (sens - 1) ^ 2`. -/
theorem exists_evol_sensitivity_sq_ge {t : ℕ} (ht1 : 1 ≤ t) :
    ∃ x : ℤ → Bool,
      2 * t - 1 ≤
        (((Finset.Icc (-(t : ℤ)) t).filter fun i =>
            evol (Function.update x i (!x i)) t 0 ≠ evol x t 0).card - 1) ^ 2 := by
  obtain ⟨u, hsq, _⟩ := exists_coneApex_sensitivity_sq_ge ht1
  let x : ℤ → Bool := fun p =>
    if h : -(t : ℤ) ≤ p ∧ p ≤ (t : ℤ) then
      wordBitFin u ⟨(p + t).toNat, by omega⟩
    else false
  have hx_apex : coneApex t u = evol x t 0 := by
    have h := coneApex_eq_evol_gen t x (-(t : ℤ)) u (fun j => by
      dsimp only [x]
      have hb : -(t : ℤ) ≤ -(t : ℤ) + (j.val : ℤ) ∧ -(t : ℤ) + (j.val : ℤ) ≤ (t : ℤ) := by omega
      rw [dite_eq_left hb]
      congr 1; apply Fin.ext; dsimp only; omega)
    rwa [show -(t : ℤ) + (t : ℤ) = 0 by omega] at h
  have hx_flip : ∀ j : Fin (2 * t + 1),
      coneApex t (flipCoord j u) = evol (Function.update x ((j.val : ℤ) - t) (!x ((j.val : ℤ) - t))) t 0 := by
    intro j
    have h := coneApex_eq_evol_gen t (Function.update x ((j.val : ℤ) - t) (!x ((j.val : ℤ) - t)))
      (-(t : ℤ)) (flipCoord j u) (fun i => by
      rw [wordBitFin_flipCoord]
      have hb : -(t : ℤ) ≤ -(t : ℤ) + (i.val : ℤ) ∧ -(t : ℤ) + (i.val : ℤ) ≤ (t : ℤ) := by omega
      by_cases hij : i = j
      · subst hij
        have heq_p : -(t : ℤ) + (i.val : ℤ) = (i.val : ℤ) - t := by omega
        rw [ite_eq_left rfl, heq_p, Function.update_self]
        dsimp only [x]; rw [dite_eq_left (by omega)]
        congr 2; apply Fin.ext; dsimp only; omega
      · have hne_p : -(t : ℤ) + (i.val : ℤ) ≠ (j.val : ℤ) - t := by
          intro hp; apply hij; apply Fin.ext; omega
        rw [ite_eq_right hij, Function.update_of_ne hne_p]
        dsimp only [x]; rw [dite_eq_left hb]
        congr 1; apply Fin.ext; dsimp only; omega)
    rwa [show -(t : ℤ) + (t : ℤ) = 0 by omega] at h
  have hcard_eq : pointSensitivity (2 * t + 1) (coneApex t) u =
      ((Finset.Icc (-(t : ℤ)) t).filter fun i =>
        evol (Function.update x i (!x i)) t 0 ≠ evol x t 0).card := by
    dsimp only [pointSensitivity]
    rw [sumCoordsNat_eq_finset_sum]
    have hsum : ∑ j : Fin (2 * t + 1),
        (if decide (coneApex t (flipCoord j u) ≠ coneApex t u) = true then 1 else 0) =
        (Finset.univ.filter fun j : Fin (2 * t + 1) => coneApex t (flipCoord j u) ≠ coneApex t u).card := by
      simp only [decide_eq_true_eq, Finset.sum_boole, Nat.cast_id]
    rw [hsum]
    refine Finset.card_bij (fun (j : Fin (2 * t + 1)) _ => (j.val : ℤ) - t) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_Icc.mpr (by omega), ?_⟩
      rw [← hx_flip j, ← hx_apex]
      exact hj.2
    · intro a _ b _ hab
      apply Fin.ext; omega
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      refine ⟨⟨(p + t).toNat, by omega⟩, ?_, by dsimp only; omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hx_flip, hx_apex]
      have hp_eq : ((((p + (t : ℤ)).toNat : ℕ) : ℤ) - (t : ℤ)) = p := by omega
      dsimp only
      rw [hp_eq]
      exact hp.2
  exact ⟨x, hcard_eq ▸ hsq⟩

end Rule30Equivalents.ApexSensitivity
