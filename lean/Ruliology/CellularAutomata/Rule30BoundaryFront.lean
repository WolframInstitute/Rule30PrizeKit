module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30FrontLaw
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30PeriodDivisibility

/-!
Author: Jamie McGhee

# BoundaryInfra: Exact definitions D1–D3 and infrastructure lemmas S1–S6 for `F_err = F_set`

Model: standard single-seed infinite Rule 30 (`Rule30Diagonals.D`, pinned kit commit
`f7f9ebb41838074dc6fcaf0a13d936ca56c2021b`).
Pure core Lean 4 (no Mathlib). Uses `Rule30FrontLaw.exists_least` in place of `Nat.find`.
Zero `sorry`, zero `admit`, zero `native_decide`.
-/

@[expose] public section

set_option autoImplicit false



namespace Ruliology.CellularAutomata
namespace Rule30BoundaryFront

open Ruliology.CellularAutomata.Rule30Diagonals
open Ruliology.CellularAutomata.Rule30FrontLaw
open Rule30PeriodDivisibility
open Ruliology.CellularAutomata.Rule30LeftUnbounded

/-! ## 0. Core-Lean classical least witness `natMin` (replaces Mathlib's `Nat.find`) -/

noncomputable def natMin {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  Classical.choose (exists_least h)

theorem natMin_spec {P : Nat → Prop} (h : ∃ n, P n) : P (natMin h) :=
  (Classical.choose_spec (exists_least h)).1

theorem natMin_min {P : Nat → Prop} (h : ∃ n, P n) {m : Nat} (hm : m < natMin h) : ¬ P m :=
  (Classical.choose_spec (exists_least h)).2 m hm

theorem natMin_le {P : Nat → Prop} (h : ∃ n, P n) {m : Nat} (hm : P m) : natMin h ≤ m := by
  by_cases hlt : m < natMin h
  · exact False.elim (natMin_min h hlt hm)
  · omega

theorem natMin_eq_iff {P : Nat → Prop} (h : ∃ n, P n) {k : Nat} :
    natMin h = k ↔ P k ∧ ∀ m, m < k → ¬ P m := by
  constructor
  · rintro rfl
    exact ⟨natMin_spec h, fun m hm => natMin_min h hm⟩
  · rintro ⟨hk, hmin⟩
    have hle : natMin h ≤ k := natMin_le h hk
    by_cases hlt : natMin h < k
    · exact False.elim (hmin (natMin h) hlt (natMin_spec h))
    · omega

/-! ## 1. D1: Eventual period & least eventual period `leastEvPeriod j` (S1) -/

def IsEvPeriod (j p : Nat) : Prop :=
  0 < p ∧ ∃ T : Nat, ∀ t : Nat, T ≤ t → D j (t + p) = D j t

/-- S1: every diagonal `D j` has `2 ^ j` as an eventual period. -/
theorem isEvPeriod_two_pow (j : Nat) : IsEvPeriod j (2 ^ j) :=
  ⟨Nat.two_pow_pos j, D_periodic j⟩

theorem exists_isEvPeriod (j : Nat) : ∃ p : Nat, IsEvPeriod j p :=
  ⟨2 ^ j, isEvPeriod_two_pow j⟩

noncomputable def leastEvPeriod (j : Nat) : Nat :=
  natMin (exists_isEvPeriod j)

theorem leastEvPeriod_spec (j : Nat) : IsEvPeriod j (leastEvPeriod j) :=
  natMin_spec (exists_isEvPeriod j)

theorem leastEvPeriod_pos (j : Nat) : 0 < leastEvPeriod j :=
  (leastEvPeriod_spec j).1

theorem leastEvPeriod_least (j : Nat) : LeastEvPeriod (D j) (leastEvPeriod j) := by
  refine ⟨leastEvPeriod_pos j, (leastEvPeriod_spec j).2, ?_⟩
  intro q hq hper
  exact natMin_le (exists_isEvPeriod j) ⟨hq, hper⟩

/-! ## 2. D2: Settling time `settleTime j` (S2, S3, F1) -/

def SettledFrom (j T : Nat) : Prop :=
  ∀ t : Nat, T ≤ t → D j (t + leastEvPeriod j) = D j t

theorem exists_settledFrom (j : Nat) : ∃ T : Nat, SettledFrom j T :=
  (leastEvPeriod_spec j).2

noncomputable def settleTime (j : Nat) : Nat :=
  natMin (exists_settledFrom j)

theorem settleTime_spec (j : Nat) : SettledFrom j (settleTime j) :=
  natMin_spec (exists_settledFrom j)

theorem settleTime_le {j T : Nat} (hT : SettledFrom j T) : settleTime j ≤ T :=
  natMin_le (exists_settledFrom j) hT

/-- S3: `t ≥ settleTime j` iff `D j` is `leastEvPeriod j`-periodic from `t` onward. -/
theorem settleTime_le_iff (j t : Nat) : settleTime j ≤ t ↔ SettledFrom j t := by
  constructor
  · intro hle s hs
    exact settleTime_spec j s (Nat.le_trans hle hs)
  · intro h
    exact settleTime_le h

/-- S2: any positive eventual period `p` holding from `T` is a multiple of `leastEvPeriod j`
    AND forces `settleTime j ≤ T`. -/
theorem leastEvPeriod_dvd_and_settleTime_le (j p T : Nat) (hp : 0 < p)
    (hper : ∀ t, T ≤ t → D j (t + p) = D j t) :
    leastEvPeriod j ∣ p ∧ settleTime j ≤ T := by
  constructor
  · exact leastEvPeriod_dvd (leastEvPeriod_least j) hp ⟨T, hper⟩
  · apply settleTime_le
    intro u hu
    let k := settleTime j
    have hkp : settleTime j ≤ u + p * k := by
      have : k ≤ p * k := Nat.le_mul_of_pos_left k hp
      omega
    have h1 : D j (u + leastEvPeriod j + p * k) = D j (u + leastEvPeriod j) :=
      periodic_add_mul hper k (u + leastEvPeriod j) (by omega)
    have h2 : D j (u + p * k) = D j u :=
      periodic_add_mul hper k u hu
    have h3 : D j ((u + p * k) + leastEvPeriod j) = D j (u + p * k) :=
      settleTime_spec j (u + p * k) hkp
    have hcomm : u + leastEvPeriod j + p * k = (u + p * k) + leastEvPeriod j := by omega
    rw [← h1, hcomm, h3, h2]

/-- Flag F1 corollary: for any eventual period `p` of `D j`, `p` holds from `T` iff `settleTime j ≤ T`. -/
theorem periodic_from_iff_settleTime_le {j p : Nat} (hp : IsEvPeriod j p) (T : Nat) :
    (∀ t, T ≤ t → D j (t + p) = D j t) ↔ settleTime j ≤ T := by
  constructor
  · intro h
    exact (leastEvPeriod_dvd_and_settleTime_le j p T hp.1 h).2
  · intro hle t ht
    obtain ⟨hp0, ⟨T0, hT0⟩⟩ := hp
    obtain ⟨a, ha⟩ := (leastEvPeriod_dvd_and_settleTime_le j p T0 hp0 hT0).1
    rw [ha]
    exact periodic_add_mul (settleTime_spec j) a t (Nat.le_trans hle ht)

/-- Kit connection: `settleTime j ≤ frontBound j`. -/
theorem settleTime_le_frontBound (j : Nat) : settleTime j ≤ frontBound j :=
  (leastEvPeriod_dvd_and_settleTime_le j (2 ^ j) (frontBound j)
    (Nat.two_pow_pos j) (D_periodic_from_frontBound j)).2

/-! ## 3. D3: Backward-extended periodic crystal `crystal j` and defect `defect j` (S4, S5, S6) -/

/-- Admissible forward shift count into the settled tail (Flag F2). -/
noncomputable def crystalShift (j t : Nat) : Nat :=
  (settleTime j - t) / leastEvPeriod j + 1

theorem settleTime_le_add_crystalShift (j t : Nat) :
    settleTime j ≤ t + crystalShift j t * leastEvPeriod j := by
  unfold crystalShift
  have hp : 0 < leastEvPeriod j := leastEvPeriod_pos j
  have hmod := Nat.div_add_mod (settleTime j - t) (leastEvPeriod j)
  have hlt := Nat.mod_lt (settleTime j - t) hp
  have hmul : ((settleTime j - t) / leastEvPeriod j + 1) * leastEvPeriod j =
      leastEvPeriod j * ((settleTime j - t) / leastEvPeriod j) + leastEvPeriod j := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

/-- D3: backward-extended periodic crystal `c_j(t)`. -/
noncomputable def crystal (j t : Nat) : Bool :=
  D j (t + crystalShift j t * leastEvPeriod j)

/-- D3: defect `ε_j(t) = D_j(t) XOR c_j(t)`. -/
noncomputable def defect (j t : Nat) : Bool :=
  xor (D j t) (crystal j t)

theorem defect_eq_false_iff (j t : Nat) : defect j t = false ↔ D j t = crystal j t := by
  unfold defect
  cases D j t <;> cases crystal j t <;> decide

theorem defect_eq_true_iff (j t : Nat) : defect j t = true ↔ D j t ≠ crystal j t := by
  unfold defect
  cases D j t <;> cases crystal j t <;> decide

/-- S4: `crystal j t` is independent of the choice of forward shift `N` landing in the tail. -/
theorem crystal_eq_of_le (j t N : Nat) (hN : settleTime j ≤ t + N * leastEvPeriod j) :
    crystal j t = D j (t + N * leastEvPeriod j) := by
  unfold crystal
  let M := crystalShift j t
  have hM : settleTime j ≤ t + M * leastEvPeriod j := settleTime_le_add_crystalShift j t
  change D j (t + M * leastEvPeriod j) = D j (t + N * leastEvPeriod j)
  rcases Nat.le_total N M with hNM | hMN
  · have hmul : M * leastEvPeriod j = N * leastEvPeriod j + leastEvPeriod j * (M - N) := by
      rw [Nat.mul_comm (leastEvPeriod j), ← Nat.add_mul, Nat.add_sub_of_le hNM]
    have hsum : t + M * leastEvPeriod j = (t + N * leastEvPeriod j) + leastEvPeriod j * (M - N) := by omega
    rw [hsum]
    exact periodic_add_mul (settleTime_spec j) (M - N) (t + N * leastEvPeriod j) hN
  · have hmul : N * leastEvPeriod j = M * leastEvPeriod j + leastEvPeriod j * (N - M) := by
      rw [Nat.mul_comm (leastEvPeriod j), ← Nat.add_mul, Nat.add_sub_of_le hMN]
    have hsum : t + N * leastEvPeriod j = (t + M * leastEvPeriod j) + leastEvPeriod j * (N - M) := by omega
    rw [hsum]
    exact (periodic_add_mul (settleTime_spec j) (N - M) (t + M * leastEvPeriod j) hM).symm

/-- S5: on the settled tail (`settleTime j ≤ t`), `crystal j t = D j t`. -/
theorem crystal_eq_D_of_le (j t : Nat) (ht : settleTime j ≤ t) : crystal j t = D j t := by
  have h := crystal_eq_of_le j t 0 (by simpa using ht)
  simpa using h

theorem defect_eq_false_of_le (j t : Nat) (ht : settleTime j ≤ t) : defect j t = false :=
  (defect_eq_false_iff j t).mpr (crystal_eq_D_of_le j t ht).symm

/-- S6: `crystal j` is `leastEvPeriod j`-periodic on all of `Nat`. -/
theorem crystal_periodic (j t : Nat) : crystal j (t + leastEvPeriod j) = crystal j t := by
  let N := crystalShift j t
  have hN : settleTime j ≤ t + N * leastEvPeriod j := settleTime_le_add_crystalShift j t
  have hN1 : settleTime j ≤ (t + leastEvPeriod j) + N * leastEvPeriod j := by omega
  have hN2 : settleTime j ≤ t + (N + 1) * leastEvPeriod j := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [crystal_eq_of_le j (t + leastEvPeriod j) N hN1, crystal_eq_of_le j t (N + 1) hN2]
  congr 1
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem crystal_periodic_mul (j t k : Nat) :
    crystal j (t + leastEvPeriod j * k) = crystal j t :=
  periodic_add_mul (fun u _ => crystal_periodic j u) k t (Nat.zero_le t)


/-! ## S7: crystal recurrence -/

theorem crystal_periodic_of_dvd {j q : Nat} (h : leastEvPeriod j ∣ q) (t : Nat) :
    crystal j (t + q) = crystal j t := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  exact crystal_periodic_mul j t k

/-- S7: the crystals obey the diagonal recurrence at every time. -/
theorem crystal_step (d s : Nat) (hd : 2 ≤ d) :
    crystal d (s + 1) = xor (crystal (d - 2) s) (crystal (d - 1) s || crystal d s) := by
  let L := leastEvPeriod d * leastEvPeriod (d - 1) * leastEvPeriod (d - 2)
  have hL : 0 < L :=
    Nat.mul_pos (Nat.mul_pos (leastEvPeriod_pos d) (leastEvPeriod_pos (d - 1))) (leastEvPeriod_pos (d - 2))
  have hd0 : leastEvPeriod d ∣ L := ⟨leastEvPeriod (d - 1) * leastEvPeriod (d - 2), by
    simp only [L, Nat.mul_assoc]⟩
  have hd1 : leastEvPeriod (d - 1) ∣ L := ⟨leastEvPeriod d * leastEvPeriod (d - 2), by
    simp only [L]; rw [Nat.mul_comm (leastEvPeriod d) (leastEvPeriod (d - 1)), Nat.mul_assoc]⟩
  have hd2 : leastEvPeriod (d - 2) ∣ L := ⟨leastEvPeriod d * leastEvPeriod (d - 1), by
    simp only [L]; exact Nat.mul_comm _ _⟩
  let S := max (settleTime d) (max (settleTime (d - 1)) (settleTime (d - 2)))
  let m := S + 1
  have hshift : ∀ u, u ≤ s + 1 → S ≤ u + m * L := by
    intro u _
    have : m ≤ m * L := Nat.le_mul_of_pos_right m hL
    omega
  have hper : ∀ j, leastEvPeriod j ∣ L → ∀ u, crystal j (u + m * L) = crystal j u := by
    intro j hj u
    obtain ⟨k, hk⟩ := hj
    rw [show m * L = leastEvPeriod j * (m * k) by rw [hk, ← Nat.mul_assoc, Nat.mul_comm m, Nat.mul_assoc]]
    exact crystal_periodic_mul j u (m * k)
  have hA : crystal d (s + 1) = D d (s + 1 + m * L) := by
    rw [← hper d hd0 (s + 1)]
    exact crystal_eq_D_of_le d _ (by
      have h1 := hshift (s + 1) (Nat.le_refl _)
      have h2 : settleTime d ≤ S := Nat.le_max_left _ _
      omega)
  have hB : crystal d s = D d (s + m * L) := by
    rw [← hper d hd0 s]
    exact crystal_eq_D_of_le d _ (by
      have h1 := hshift s (by omega)
      have h2 : settleTime d ≤ S := Nat.le_max_left _ _
      omega)
  have hC : crystal (d - 1) s = D (d - 1) (s + m * L) := by
    rw [← hper (d - 1) hd1 s]
    exact crystal_eq_D_of_le (d - 1) _ (by
      have h1 := hshift s (by omega)
      have h2 : settleTime (d - 1) ≤ S := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      omega)
  have hE : crystal (d - 2) s = D (d - 2) (s + m * L) := by
    rw [← hper (d - 2) hd2 s]
    exact crystal_eq_D_of_le (d - 2) _ (by
      have h1 := hshift s (by omega)
      have h2 : settleTime (d - 2) ≤ S := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      omega)
  rw [hA, hB, hC, hE]
  have hstep := D_step (d - 2) (s + m * L)
  rw [show d - 2 + 2 = d by omega, show d - 2 + 1 = d - 1 by omega,
    show s + m * L + 1 = s + 1 + m * L by omega] at hstep
  exact hstep

/-! ## S8: defect propagation -/

/-- S8: if `d - 1` and `d - 2` are settled by `t` and `D d` agrees with its crystal at `t`,
    it agrees at every later time. -/
theorem defect_propagate (d t : Nat) (hd : 2 ≤ d)
    (h1 : settleTime (d - 1) ≤ t) (h2 : settleTime (d - 2) ≤ t)
    (hdef : defect d t = false) :
    ∀ s, t ≤ s → defect d s = false := by
  intro s hs
  obtain ⟨n, rfl⟩ : ∃ n, s = t + n := ⟨s - t, by omega⟩
  induction n with
  | zero => simpa using hdef
  | succ n ih =>
    have hcur : D d (t + n) = crystal d (t + n) :=
      (defect_eq_false_iff d (t + n)).mp (ih (by omega))
    have hc1 : D (d - 1) (t + n) = crystal (d - 1) (t + n) :=
      (crystal_eq_D_of_le (d - 1) _ (by omega)).symm
    have hc2 : D (d - 2) (t + n) = crystal (d - 2) (t + n) :=
      (crystal_eq_D_of_le (d - 2) _ (by omega)).symm
    have hstep := D_step (d - 2) (t + n)
    rw [show d - 2 + 2 = d by omega, show d - 2 + 1 = d - 1 by omega] at hstep
    have hcr := crystal_step d (t + n) hd
    apply (defect_eq_false_iff d (t + (n + 1))).mpr
    rw [show t + (n + 1) = t + n + 1 by omega, hstep, hcr, hcur, hc1, hc2]

/-! ## S9: existence of the fronts -/

theorem D_false_of_lt {j s : Nat} (h : 2 * s < j) : D j s = false := by
  unfold D
  exact cell_eq_false_of_gt s _ (by omega)

/-- For every `t` there is `j` with `t < settleTime j` and `defect j t = true`. -/
theorem exists_front_witness (t : Nat) :
    ∃ j, t < settleTime j ∧ defect j t = true := by
  obtain ⟨j, hj, T, hT⟩ := D_infinitely_many_black (2 * t + 1)
  -- least time u with D j u = true
  have hex : ∃ u, D j u = true := ⟨T, hT T (Nat.le_refl T)⟩
  let u := natMin hex
  have hu : D j u = true := natMin_spec hex
  have hu_gt : t < u := by
    by_cases h : t < u
    · exact h
    · exfalso
      have := D_false_of_lt (j := j) (s := u) (by omega)
      rw [this] at hu
      exact Bool.noConfusion hu
  have hu1 : 1 ≤ u := by omega
  have hprev : D j (u - 1) = false := by
    have := natMin_min hex (m := u - 1) (by omega)
    cases hD : D j (u - 1)
    · rfl
    · exact absurd hD this
  -- least eventual period is 1
  have hp1 : leastEvPeriod j = 1 := by
    have hper : IsEvPeriod j 1 := ⟨Nat.le_refl 1, ⟨T, fun s hs => by
      rw [hT (s + 1) (by omega), hT s hs]⟩⟩
    have hle : leastEvPeriod j ≤ 1 := natMin_le (exists_isEvPeriod j) hper
    have := leastEvPeriod_pos j
    omega
  -- settleTime j > t
  have hsettle : t < settleTime j := by
    by_cases h : t < settleTime j
    · exact h
    · exfalso
      have hle : settleTime j ≤ u - 1 := by omega
      have h2 : D j (u - 1 + leastEvPeriod j) = D j (u - 1) := settleTime_spec j (u - 1) hle
      rw [hp1, show u - 1 + 1 = u by omega, hu, hprev] at h2
      exact Bool.noConfusion h2
  -- crystal j ≡ true
  have hcr : crystal j t = true := by
    let N := crystalShift j t
    have hN : settleTime j ≤ t + N * leastEvPeriod j := settleTime_le_add_crystalShift j t
    rw [crystal_eq_of_le j t N hN, hp1, Nat.mul_one]
    have hbig : settleTime j ≤ t + N := by rw [hp1, Nat.mul_one] at hN; exact hN
    -- from settleTime j on, D j is constant (period 1), and it is eventually true
    let v := max (t + N) T
    have hv1 : D j v = true := hT v (Nat.le_max_right _ _)
    have hconst : ∀ w, settleTime j ≤ w → D j w = D j (settleTime j) := by
      intro w hw
      obtain ⟨k, rfl⟩ : ∃ k, w = settleTime j + k := ⟨w - settleTime j, by omega⟩
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := settleTime_spec j (settleTime j + k) (by omega)
        rw [hp1] at hstep
        rw [show settleTime j + (k + 1) = settleTime j + k + 1 by omega, hstep]
        exact ih (by omega)
    rw [hconst _ hbig, ← hconst v (by have := Nat.le_max_left (t + N) T; omega), hv1]
  have hDt : D j t = false := D_false_of_lt (by omega)
  refine ⟨j, hsettle, ?_⟩
  rw [defect, hDt, hcr]
  rfl

theorem exists_unsettled (t : Nat) : ∃ d, t < settleTime d := by
  obtain ⟨j, h, _⟩ := exists_front_witness t
  exact ⟨j, h⟩

theorem exists_defect (t : Nat) : ∃ d, defect d t = true := by
  obtain ⟨j, _, h⟩ := exists_front_witness t
  exact ⟨j, h⟩

/-! ## D4: the fronts -/

/-- D4: settling front `F_set(t) = min { d | t < settleTime d }`. -/
noncomputable def Fset (t : Nat) : Nat := natMin (exists_unsettled t)

/-- D4: error front `F_err(t) = min { d | defect d t = true }`. -/
noncomputable def Ferr (t : Nat) : Nat := natMin (exists_defect t)

/-! ## S10: edges -/

theorem D_one_zero : D 1 0 = false := by
  unfold D
  exact cell_eq_false_of_gt 0 _ (by omega)

theorem leastEvPeriod_zero : leastEvPeriod 0 = 1 := by
  have hper : IsEvPeriod 0 1 := ⟨Nat.le_refl 1, ⟨0, fun s _ => by rw [D_zero, D_zero]⟩⟩
  have hle : leastEvPeriod 0 ≤ 1 := natMin_le (exists_isEvPeriod 0) hper
  have := leastEvPeriod_pos 0
  omega

theorem leastEvPeriod_one : leastEvPeriod 1 = 1 := by
  have hper : IsEvPeriod 1 1 := ⟨Nat.le_refl 1, ⟨1, fun s hs => by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [D_one, D_one]⟩⟩
  have hle : leastEvPeriod 1 ≤ 1 := natMin_le (exists_isEvPeriod 1) hper
  have := leastEvPeriod_pos 1
  omega

/-- S10: `settleTime 0 = 0`. -/
theorem settleTime_zero : settleTime 0 = 0 := by
  have h : SettledFrom 0 0 := fun s _ => by rw [D_zero, D_zero]
  have := settleTime_le h
  omega

/-- S10: `settleTime 1 = 1`. -/
theorem settleTime_one : settleTime 1 = 1 := by
  have h : SettledFrom 1 1 := by
    intro s hs
    rw [leastEvPeriod_one]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [D_one, D_one]
  have hle := settleTime_le h
  have hge : 1 ≤ settleTime 1 := by
    by_cases hc : 1 ≤ settleTime 1
    · exact hc
    · exfalso
      have h0 : settleTime 1 = 0 := by omega
      have := settleTime_spec 1 0 (by omega)
      rw [leastEvPeriod_one, D_one, D_one_zero] at this
      exact Bool.noConfusion this
  omega

/-! ## S11: the case t = 0 -/

theorem Fset_zero : Fset 0 = 1 := by
  unfold Fset
  rw [natMin_eq_iff]
  constructor
  · rw [settleTime_one]; omega
  · intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [settleTime_zero]
    omega

theorem Ferr_zero : Ferr 0 = 1 := by
  unfold Ferr
  rw [natMin_eq_iff]
  constructor
  · have hcr : crystal 1 0 = true := by
      let N := crystalShift 1 0
      have hN : settleTime 1 ≤ 0 + N * leastEvPeriod 1 := settleTime_le_add_crystalShift 1 0
      rw [settleTime_one, leastEvPeriod_one, Nat.mul_one] at hN
      rw [crystal_eq_of_le 1 0 N (by rw [settleTime_one, leastEvPeriod_one, Nat.mul_one]; exact hN)]
      rw [leastEvPeriod_one, Nat.mul_one]
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [hN', Nat.zero_add]
      exact D_one N'
    rw [defect, D_one_zero, hcr]
    rfl
  · intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact fun h => by
      have := defect_eq_false_of_le 0 0 (by rw [settleTime_zero]; omega)
      rw [this] at h
      exact Bool.noConfusion h

/-! ## S12 and S13: the main theorem -/

/-- S12: for every `t ≥ 1`, `Ferr t = Fset t`. -/
theorem Ferr_eq_Fset_of_pos (t : Nat) (ht : 1 ≤ t) : Ferr t = Fset t := by
  let d := Fset t
  have hd_spec : t < settleTime d := natMin_spec (exists_unsettled t)
  have hd_min : ∀ e, e < d → ¬ t < settleTime e := fun e he => natMin_min (exists_unsettled t) he
  have hd2 : 2 ≤ d := by
    by_cases h : 2 ≤ d
    · exact h
    · exfalso
      have : d = 0 ∨ d = 1 := by omega
      rcases this with h0 | h1
      · have : t < settleTime 0 := h0 ▸ hd_spec
        rw [settleTime_zero] at this; omega
      · have : t < settleTime 1 := h1 ▸ hd_spec
        rw [settleTime_one] at this; omega
  have hs1 : settleTime (d - 1) ≤ t := by
    have := hd_min (d - 1) (by omega); omega
  have hs2 : settleTime (d - 2) ≤ t := by
    have := hd_min (d - 2) (by omega); omega
  -- upper bound: defect d t = true
  have hdef : defect d t = true := by
    cases hD : defect d t
    · exfalso
      have hall := defect_propagate d t hd2 hs1 hs2 hD
      have hsettled : SettledFrom d t := by
        intro s hs
        have e1 : D d s = crystal d s := (defect_eq_false_iff d s).mp (hall s hs)
        have e2 : D d (s + leastEvPeriod d) = crystal d (s + leastEvPeriod d) :=
          (defect_eq_false_iff d _).mp (hall _ (by omega))
        rw [e1, e2, crystal_periodic]
      have := (settleTime_le_iff d t).mpr hsettled
      omega
    · rfl
  have hub : Ferr t ≤ d := natMin_le (exists_defect t) hdef
  have hlb : d ≤ Ferr t := by
    by_cases h : d ≤ Ferr t
    · exact h
    · exfalso
      have hlt : Ferr t < d := by omega
      have hns := hd_min (Ferr t) hlt
      have hsettled : settleTime (Ferr t) ≤ t := by omega
      have := defect_eq_false_of_le (Ferr t) t hsettled
      have htrue : defect (Ferr t) t = true := natMin_spec (exists_defect t)
      rw [this] at htrue
      exact Bool.noConfusion htrue
  show Ferr t = d
  omega

/-- S13: for every `t`, `Ferr t = Fset t`. -/
theorem Ferr_eq_Fset (t : Nat) : Ferr t = Fset t := by
  cases t with
  | zero => rw [Ferr_zero, Fset_zero]
  | succ t => exact Ferr_eq_Fset_of_pos (t + 1) (by omega)

end Rule30BoundaryFront
end Ruliology.CellularAutomata
