module

public import Rule30Equivalents.AlgebraicDegree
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
Gotsman–Linial (1992) parity reduction from a nonzero `𝔽₂` algebraic-normal-form coefficient to
pointwise sensitivity, and their application to Rule 30 via `AlgebraicDegree.coef_center_top`:

* `huang_induced_subgraph`: every subset `U` of `{0, 1}^d` (`d ≥ 1`) with `|U| > 2^(d - 1)`
  contains a vertex `y ∈ U` whose induced degree in `Q_d[U]` satisfies `d ≤ inducedDeg U y ^ 2`.
  Huang's theorem is already formalized in Mathlib's archive as `Sensitivity.huang_degree_theorem`
  (`Archive/Sensitivity.lean`, by Barton, Commelin, Han, Hughes, Lewis, and Massot), which is not
  part of the Mathlib library. Both proofs use Huang's signed adjacency matrix `A_d`
  (`A_d^2 = d • I`), Grassmann's dimension formula and a maximum-entry bound. The archive obtains
  a `2^(d - 1)`-dimensional space of eigenvectors as the image of an explicit injective map. The
  proof here obtains `finrank (ker (A_d - √d • I)) = 2^(d - 1)` from the bipartite parity
  involution `J` (`J A_d = -A_d J`), which exchanges the two eigenspaces.
* `exists_sensitivity_sq_ge_of_coef`: for any finite nonempty coordinate set `S` on which
  `AlgebraicDegree.coef f S = 1`, there exists `x : ι → Bool` with
  `S.card ≤ (S.filter fun i => f (Function.update x i (!x i)) ≠ f x).card ^ 2`.
* `exists_evol_sensitivity_sq_ge`: for every `t ≥ 1`, there exists `x : ℤ → Bool` whose number of
  sensitive sites in `[-t, t]` for `Rule30Realization.evol · t 0` satisfies
  `2 * t - 1 ≤ (sens - 1) ^ 2` (from `AlgebraicDegree.coef_center_top` on `[2 - t, t]` and
  `AlgebraicDegree.evol_update_left` at `-t`), and every finite certificate set `S` determining
  `evol · t 0` at `x` satisfies `2 * t - 1 ≤ (S.card - 1) ^ 2`.

As in `AlgebraicDegree` and `QueryComplexity`, these are worst-case Boolean-function complexity
lower bounds for computing the `t`-step map from an arbitrary initial configuration; they do not
directly decide Prize Problem 3, where the initial row is the fixed single black cell.
-/

@[expose] public section

namespace Rule30Equivalents.ApexSensitivity

set_option autoImplicit false

open Finset Ruliology.CellularAutomata Rule30Jen Rule30Realization
  Rule30Equivalents.AlgebraicDegree

/-! ### 1. Huang's Signed Adjacency Matrix on the `d`-Hypercube -/

/-- Two vertices of the `d`-cube are adjacent if they differ in exactly one coordinate. -/
private def HypercubeAdj {d : ℕ} (x y : Fin d → Bool) : Prop :=
  ∃ j : Fin d, y = Function.update x j (!x j)

/-- Induced degree of `y` in the subgraph of the `d`-cube induced by `U`. -/
def inducedDeg {d : ℕ} (U : Finset (Fin d → Bool)) (y : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin d => Function.update y j (!y j) ∈ U).card

/-- Pointwise Boolean sensitivity of `g : (Fin d → Bool) → Bool` at `y`. -/
private def boolSens {d : ℕ} (g : (Fin d → Bool) → Bool) (y : Fin d → Bool) : ℕ :=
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

/-- Huang's Induced Subgraph Theorem (2019): for every `d ≥ 1` and every subset `U` of the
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

/-- Gotsman–Linial + Huang sensitivity theorem on `Fin d`: for every `d ≥ 1` and every Boolean
function `g : (Fin d → Bool) → Bool` with `coef g univ = 1`, there exists `y` with
`d ≤ boolSens g y ^ 2`. -/
private theorem exists_sensitivity_sq_ge_of_coef_univ {d : ℕ} (hd : 1 ≤ d)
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

/-- General Gotsman–Linial + Huang sensitivity theorem in terms of `AlgebraicDegree.coef`:
for any finite nonempty coordinate set `S` on which `coef f S = 1`, there exists `x : ι → Bool`
whose number of sensitive coordinates inside `S` satisfies `S.card ≤ sens^2`. -/
theorem exists_sensitivity_sq_ge_of_coef {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool)
    {S : Finset ι} (hS : S.Nonempty) (hc : coef f S = 1) :
    ∃ x : ι → Bool, S.card ≤ (S.filter fun i => f (Function.update x i (!x i)) ≠ f x).card ^ 2 := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let embed : (Fin S.card → Bool) → (ι → Bool) := fun y i =>
    if h : i ∈ S then y (e.symm ⟨i, h⟩) else false
  let g : (Fin S.card → Bool) → Bool := fun y => f (embed y)
  have hcoef_g : coef g Finset.univ = 1 := by
    rw [← hc, coef, coef]
    let φ : Finset (Fin S.card) → Finset ι := fun U => U.image fun j => (e j).1
    refine Finset.sum_bij (fun U _ => φ U) ?_ ?_ ?_ ?_
    · intro U _
      rw [Finset.mem_powerset]
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact (e j).2
    · intro A _ B _ hAB
      ext j
      have hmem : (e j).1 ∈ φ A ↔ (e j).1 ∈ φ B := by rw [hAB]
      simp only [φ, Finset.mem_image] at hmem
      constructor
      · intro hj
        rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨k, hk, hkj⟩
        have : k = j := e.injective (Subtype.ext hkj)
        rwa [← this]
      · intro hj
        rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨k, hk, hkj⟩
        have : k = j := e.injective (Subtype.ext hkj)
        rwa [← this]
    · intro V hV
      rw [Finset.mem_powerset] at hV
      let U : Finset (Fin S.card) := Finset.univ.filter fun j => (e j).1 ∈ V
      refine ⟨U, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext i
      simp only [φ, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hi
        refine ⟨e.symm ⟨i, hV hi⟩, ?_, ?_⟩
        · simpa using hi
        · simp
    · intro U _
      congr 1; dsimp only [g]
      have hemb : embed (ind U) = ind (φ U) := by
        funext i; dsimp only [embed, ind, φ]
        by_cases hi : i ∈ S
        · rw [dite_eq_left hi]
          simp only [Finset.mem_image, decide_eq_decide]
          constructor
          · intro hj; exact ⟨e.symm ⟨i, hi⟩, hj, by simp⟩
          · rintro ⟨j, hj, hji⟩
            have hjeq : e.symm ⟨i, hi⟩ = j := by
              apply e.injective; apply Subtype.ext; simpa using hji.symm
            rwa [hjeq]
        · rw [dite_eq_right hi]
          symm; rw [decide_eq_false_iff_not, Finset.mem_image]
          rintro ⟨j, _, rfl⟩
          exact hi (e j).2
      rw [hemb]
  obtain ⟨y, hy_sq⟩ := exists_sensitivity_sq_ge_of_coef_univ (Finset.card_pos.mpr hS) g hcoef_g
  refine ⟨embed y, ?_⟩
  have hupd : ∀ j : Fin S.card,
      embed (Function.update y j (!y j)) = Function.update (embed y) (e j).1 (!(embed y (e j).1)) := by
    intro j; funext i
    by_cases hi : i = (e j).1
    · subst hi
      rw [Function.update_self]
      dsimp only [embed]
      rw [dite_eq_left (e j).2, dite_eq_left (e j).2]
      have hsym : e.symm ⟨(e j).1, (e j).2⟩ = j := by simp
      rw [hsym, Function.update_self]
    · rw [Function.update_of_ne hi]
      dsimp only [embed]
      by_cases hiS : i ∈ S
      · rw [dite_eq_left hiS, dite_eq_left hiS]
        have hne : e.symm ⟨i, hiS⟩ ≠ j := fun heq => hi (by
          have := congrArg (fun k => (e k).1) heq
          simpa using this)
        rw [Function.update_of_ne hne]
      · rw [dite_eq_right hiS, dite_eq_right hiS]
  have hcard_eq : boolSens g y =
      (S.filter fun i => f (Function.update (embed y) i (!embed y i)) ≠ f (embed y)).card := by
    dsimp only [boolSens]
    refine Finset.card_bij (fun (j : Fin S.card) _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨(e j).2, ?_⟩
      simpa only [g, hupd j] using hj.2
    · intro a _ b _ hab
      exact e.injective (Subtype.ext hab)
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨e.symm ⟨i, hi.1⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [g]
      rw [hupd]
      simpa using hi.2
  rwa [← hcard_eq]

/-! ### 4. Application to Rule 30 Evolution `evol · t 0` and Certificates -/

/-- Universal `Ω(√t)` pointwise sensitivity and certificate lower bound for Rule 30: for every
`t ≥ 1`, there exists an initial configuration `x : ℤ → Bool` whose number of sensitive sites in
`[-t, t]` for `evol · t 0`, and the size of every finite certificate set `S` determining
`evol · t 0` at `x`, both satisfy `2 * t - 1 ≤ (card - 1) ^ 2`. -/
theorem exists_evol_sensitivity_sq_ge {t : ℕ} (ht : 1 ≤ t) :
    ∃ x : ℤ → Bool,
      2 * t - 1 ≤ (((Finset.Icc (-(t : ℤ)) t).filter fun i =>
          evol (Function.update x i (!x i)) t 0 ≠ evol x t 0).card - 1) ^ 2 ∧
      ∀ S : Finset ℤ,
        (∀ y : ℤ → Bool, (∀ i ∈ S, y i = x i) → evol y t 0 = evol x t 0) →
          2 * t - 1 ≤ (S.card - 1) ^ 2 := by
  suffices hsens : ∃ x : ℤ → Bool,
      2 * t - 1 ≤ (((Finset.Icc (-(t : ℤ)) t).filter fun i =>
          evol (Function.update x i (!x i)) t 0 ≠ evol x t 0).card - 1) ^ 2 by
    obtain ⟨x, hx⟩ := hsens
    refine ⟨x, hx, fun S hS => ?_⟩
    have hsub : ((Finset.Icc (-(t : ℤ)) t).filter fun i =>
        evol (Function.update x i (!x i)) t 0 ≠ evol x t 0) ⊆ S := by
      intro i hi
      by_contra hiS
      have hagree : ∀ j ∈ S, Function.update x i (!x i) j = x j := fun j hj =>
        Function.update_of_ne (fun (hji : j = i) => hiS (hji ▸ hj)) (!x i) x
      exact (Finset.mem_filter.mp hi).2 (hS _ hagree)
    have hcard_le := Finset.card_le_card hsub
    exact le_trans hx (Nat.pow_le_pow_left (by omega) 2)
  by_cases ht1 : t = 1
  · subst ht1
    refine ⟨fun _ => false, ?_⟩
    have hsub : ({(-1 : ℤ), 0, 1} : Finset ℤ) ⊆
        (Finset.Icc (-1 : ℤ) 1).filter fun i =>
          evol (Function.update (fun _ => false) i (!false)) 1 0 ≠ evol (fun _ => false) 1 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;>
        simp [evol, rule, Function.update_apply]
    have hle := Finset.card_le_card hsub
    have hc3 : ({(-1 : ℤ), 0, 1} : Finset ℤ).card = 3 := by decide
    rw [hc3] at hle
    have : 2 ≤ (((Finset.Icc (-1 : ℤ) 1).filter fun i =>
        evol (Function.update (fun _ => false) i (!false)) 1 0 ≠ evol (fun _ => false) 1 0).card - 1) := by omega
    nlinarith
  · have ht2 : 2 ≤ t := by omega
    let S : Finset ℤ := Finset.Icc (2 - (t : ℤ)) t
    have hScard : S.card = 2 * t - 1 := by
      dsimp only [S]; rw [Int.card_Icc]; omega
    have hSne : S.Nonempty := ⟨t, Finset.mem_Icc.mpr (by omega)⟩
    obtain ⟨x, hx⟩ := exists_sensitivity_sq_ge_of_coef (fun x => evol x t 0) hSne
      (AlgebraicDegree.coef_center_top ht2)
    rw [hScard] at hx
    refine ⟨x, ?_⟩
    let A : Finset ℤ := S.filter fun i => evol (Function.update x i (!x i)) t 0 ≠ evol x t 0
    let B : Finset ℤ := (Finset.Icc (-(t : ℤ)) t).filter fun i =>
      evol (Function.update x i (!x i)) t 0 ≠ evol x t 0
    have hleft_sens : evol (Function.update x (-(t : ℤ)) (!x (-(t : ℤ)))) t 0 ≠ evol x t 0 := by
      have hL := AlgebraicDegree.evol_update_left x t 0
      rw [zero_sub] at hL
      cases hxt : x (-(t : ℤ))
      · have hfx : Function.update x (-(t : ℤ)) false = x := by
          funext j; by_cases hj : j = -(t : ℤ)
          · subst hj; simp [hxt]
          · simp [Function.update_of_ne hj]
        rw [hfx] at hL
        simp only [Bool.not_false, hL]
        cases evol x t 0 <;> decide
      · have htx : Function.update x (-(t : ℤ)) true = x := by
          funext j; by_cases hj : j = -(t : ℤ)
          · subst hj; simp [hxt]
          · simp [Function.update_of_ne hj]
        rw [htx] at hL
        simp only [Bool.not_true]
        intro heq
        rw [heq] at hL
        cases evol x t 0 <;> simp at hL
    have hmemB : -(t : ℤ) ∈ B :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hleft_sens⟩
    have hnotA : -(t : ℤ) ∉ A := fun h => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
    have hsub : insert (-(t : ℤ)) A ⊆ B := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiA
      · exact hmemB
      · have ⟨h1, h2⟩ := Finset.mem_filter.mp hiA
        have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), h2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotA] at hle
    have hAB : A.card ≤ B.card - 1 := by omega
    exact le_trans hx (Nat.pow_le_pow_left hAB 2)

end Rule30Equivalents.ApexSensitivity
