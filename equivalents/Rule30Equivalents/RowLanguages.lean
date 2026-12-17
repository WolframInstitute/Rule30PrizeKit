module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Rule30Equivalents.ContextFree

/-!
# Every context-free family of Rule 30 singleton rows is finite

Row `t` of rule 30 from a single black cell is black on `[-t, t]`'s two endpoints and white
outside. Read from its right edge it is the word

    rowWord t = R 0 t, R 1 t, …, R (2t) t,      R j t = cell t (t - j),

of length `2t + 1`, and read left to right it is `physRow t = (rowWord t).reverse`.

* `edge_rigidity`: for every `P ≥ 1` and every time `t`, rows `t` and `t + P` differ at some
  right-edge depth `j ≤ 2P`. The first disagreement depth of the two rows does not depend on `t`
  (`disagree_step`), because each right diagonal `R (j + 2)` is updated by XOR with a function
  of the two diagonals before it (`Rule30Diagonals.R_step`); at `t = 0` the rows `0` and `P`
  differ at depth `2P`, the left edge of row `P`.
* `rowWord_contextFree_finite`: **every context-free language all of whose words are right-edge
  singleton rows is finite.** A pumped family `u vⁱ x yⁱ z` with `v y ≠ []` would consist of rows
  `t₀ + iP`, `2P = |v| + |y|`, and consecutive members share a prefix of length at least `i`,
  which contradicts `edge_rigidity` once `i > 2P`.
* `physRow_contextFree_finite`: the same for rows read left to right, through closure of
  context-free languages under reversal.
* `rowWord_regular_finite`: the same for regular languages.

The pumping lemma is `Rule30Equivalents.ContextFree`'s. Nothing here concerns the center column,
and nothing bounds the cost of computing its `n`th cell.
-/

@[expose] public section

namespace Rule30Equivalents.RowLanguages

open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Diagonals

/-- Row `t` of the single-cell pattern read from its right edge: entry `j` is `cell t (t - j)`. -/
def rowWord (t : Nat) : List Bool := (List.range (2 * t + 1)).map (fun j => R j t)

/-- Row `t` read left to right, cells `-t … t`. -/
def physRow (t : Nat) : List Bool := (rowWord t).reverse

theorem rowWord_length (t : Nat) : (rowWord t).length = 2 * t + 1 := by
  simp [rowWord]

theorem rowWord_getElem? {t j : Nat} (h : j < 2 * t + 1) : (rowWord t)[j]? = some (R j t) := by
  simp [rowWord, h]

theorem physRow_getElem? {t j : Nat} (h : j < 2 * t + 1) :
    (physRow t)[j]? = some (Rule30Jen.cell t ((j : Int) - t)) := by
  unfold physRow
  rw [List.getElem?_reverse (by rw [rowWord_length]; omega), rowWord_length,
    rowWord_getElem? (by omega)]
  simp only [R, Option.some.injEq]
  exact Rule30Diagonals.cell_congr (by omega)

/-- At time `0` only the origin is black. -/
theorem R_time_zero {j : Nat} (hj : 0 < j) : R j 0 = false := by
  simp [R, Rule30Jen.cell]
  omega

/-- Right-edge depth `2P` of row `P` is the left edge, which is black. -/
theorem R_two_mul_self (P : Nat) : R (2 * P) P = true := by
  have h := D_zero P
  unfold D at h
  unfold R
  rw [Rule30Diagonals.cell_congr (q := ((0 : Nat) : Int) - (P : Int)) (by push_cast; omega)]
  exact h

/-- The first disagreement depth of two rows is preserved by one step. -/
theorem disagree_step {P t m : Nat}
    (hagree : ∀ i < m, R i t = R i (t + P)) (hne : R m t ≠ R m (t + P)) :
    (∀ i < m, R i (t + 1) = R i (t + 1 + P)) ∧ R m (t + 1) ≠ R m (t + 1 + P) := by
  have e : t + 1 + P = (t + P) + 1 := by omega
  rw [e]
  refine ⟨fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ => rw [R_zero, R_zero]
    | 1, hi => rw [R_one_succ, R_one_succ, hagree 1 hi]
    | j + 2, hi =>
      rw [R_step, R_step, hagree (j + 2) hi, hagree (j + 1) (by omega), hagree j (by omega)]
  · match m, hagree, hne with
    | 0, _, hne => exact absurd (by rw [R_zero, R_zero]) hne
    | 1, _, hne =>
      rw [R_one_succ, R_one_succ]
      intro h
      exact hne (by simpa using h)
    | j + 2, hagree, hne =>
      rw [R_step, R_step, hagree (j + 1) (by omega), hagree j (by omega)]
      intro h
      apply hne
      revert h
      generalize R (j + 2) t = a
      generalize R (j + 2) (t + P) = b
      generalize (R (j + 1) (t + P) || R j (t + P)) = c
      cases a <;> cases b <;> cases c <;> decide

/-- **Right-edge rigidity.** For `P ≥ 1`, rows `t` and `t + P` differ within depth `2P` of the
right edge, at every time `t`. -/
theorem edge_rigidity {P : Nat} (hP : 0 < P) (t : Nat) :
    ∃ j ≤ 2 * P, R j t ≠ R j (t + P) := by
  classical
  have hex : ∃ m, R m 0 ≠ R m (0 + P) :=
    ⟨2 * P, by rw [R_time_zero (by omega), Nat.zero_add, R_two_mul_self]; simp⟩
  have hm : R (Nat.find hex) 0 ≠ R (Nat.find hex) (0 + P) := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, R i 0 = R i (0 + P) := fun i hi => by
    have := Nat.find_min hex hi
    simpa using this
  have hle : Nat.find hex ≤ 2 * P :=
    Nat.find_min' hex (by rw [R_time_zero (by omega), Nat.zero_add, R_two_mul_self]; simp)
  have key : ∀ s, (∀ i < Nat.find hex, R i s = R i (s + P)) ∧
      R (Nat.find hex) s ≠ R (Nat.find hex) (s + P) := by
    intro s
    induction s with
    | zero => exact ⟨hmin, hm⟩
    | succ s ih => exact disagree_step ih.1 ih.2
  exact ⟨Nat.find hex, hle, (key t).2⟩

/-- Two rows whose words share a prefix of length at least `2P + 1` contradict rigidity. -/
theorem not_common_prefix {P s : Nat} (hP : 0 < P) {A B C : List Bool}
    (hA : 2 * P + 1 ≤ A.length) (h1 : rowWord s = A ++ B) (h2 : rowWord (s + P) = A ++ C) :
    False := by
  obtain ⟨j, hj, hne⟩ := edge_rigidity hP s
  have hjA : j < A.length := by omega
  have hs : j < 2 * s + 1 := by
    have := congrArg List.length h1
    rw [rowWord_length, List.length_append] at this
    omega
  have hs' : j < 2 * (s + P) + 1 := by omega
  have e1 := rowWord_getElem? hs
  have e2 := rowWord_getElem? hs'
  rw [h1, List.getElem?_append_left hjA] at e1
  rw [h2, List.getElem?_append_left hjA] at e2
  exact hne (Option.some.inj (e1.symm.trans e2))

theorem flatten_replicate_succ (i : Nat) (v : List Bool) :
    (List.replicate (i + 1) v).flatten = (List.replicate i v).flatten ++ v := by
  rw [List.replicate_succ', List.flatten_append]
  simp

theorem length_flatten_replicate (i : Nat) (v : List Bool) :
    ((List.replicate i v).flatten).length = i * v.length := by
  induction i with
  | zero => simp
  | succ i ih => rw [flatten_replicate_succ, List.length_append, ih, Nat.succ_mul]

/-- **Every context-free language of right-edge singleton rows is finite.** -/
theorem rowWord_contextFree_finite (L : Language Bool) (hL : L.IsContextFree)
    (hrows : ∀ w ∈ L, ∃ t, w = rowWord t) : {w : List Bool | w ∈ L}.Finite := by
  classical
  by_contra hinf
  obtain ⟨p, hp⟩ := hL.pumping
  obtain ⟨w, hwL, hwnot⟩ :=
    Set.Infinite.exists_notMem_finset hinf ((Finset.range p).image rowWord)
  obtain ⟨t, rfl⟩ := hrows w hwL
  have htp : p ≤ t := by
    by_contra h
    exact hwnot (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
  obtain ⟨u, v, x, y, z, hw, hvy, -, hpump⟩ :=
    hp (rowWord t) hwL (by rw [rowWord_length]; omega)
  -- The pumped words and their times.
  let W : Nat → List Bool := fun i =>
    u ++ (List.replicate i v).flatten ++ x ++ (List.replicate i y).flatten ++ z
  have hWL : ∀ i, W i ∈ L := hpump
  have hT : ∀ i, ∃ s, W i = rowWord s := fun i => hrows _ (hWL i)
  choose T hTW using hT
  have hlen : ∀ i, 2 * T i + 1 = u.length + x.length + z.length + i * (v.length + y.length) := by
    intro i
    have := congrArg List.length (hTW i)
    rw [rowWord_length] at this
    simp only [W, List.length_append, length_flatten_replicate] at this
    rw [Nat.mul_add]
    omega
  have hΔ : 0 < v.length + y.length := by
    rcases Nat.eq_zero_or_pos (v.length + y.length) with h0 | h0
    · exfalso
      apply hvy
      rw [List.eq_nil_of_length_eq_zero (by omega : v.length = 0),
        List.eq_nil_of_length_eq_zero (by omega : y.length = 0)]
      rfl
    · exact h0
  have hstep : ∀ i, 2 * T (i + 1) = 2 * T i + (v.length + y.length) := by
    intro i
    have h1 := hlen i
    have h2 := hlen (i + 1)
    rw [Nat.add_mul, Nat.one_mul] at h2
    generalize i * (v.length + y.length) = k at h1 h2
    omega
  obtain ⟨P, hPdef⟩ : ∃ P, v.length + y.length = 2 * P :=
    ⟨(v.length + y.length) / 2, by have := hstep 0; omega⟩
  have hP : 0 < P := by omega
  have hTstep : ∀ i, T (i + 1) = T i + P := by
    intro i
    have := hstep i
    omega
  -- Consecutive pumped words share a prefix of length at least `i`.
  let i := 2 * P + 1
  by_cases hv : v = []
  · have hy : y ≠ [] := by
      intro hy
      exact hvy (by rw [hv, hy]; rfl)
    have hylen : 1 ≤ y.length := by
      cases y with
      | nil => exact absurd rfl hy
      | cons _ _ => simp
    let A := u ++ x ++ (List.replicate i y).flatten
    have hA : 2 * P + 1 ≤ A.length := by
      simp only [A, List.length_append, length_flatten_replicate]
      have : i ≤ i * y.length := Nat.le_mul_of_pos_right i hylen
      omega
    have h1 : rowWord (T i) = A ++ z := by
      rw [← hTW i]
      simp [W, A, hv]
    have h2 : rowWord (T i + P) = A ++ (y ++ z) := by
      rw [← hTstep i, ← hTW (i + 1)]
      simp [W, A, hv, flatten_replicate_succ]
    exact not_common_prefix hP hA h1 h2
  · have hvlen : 1 ≤ v.length := by
      cases v with
      | nil => exact absurd rfl hv
      | cons _ _ => simp
    let A := u ++ (List.replicate i v).flatten
    have hA : 2 * P + 1 ≤ A.length := by
      simp only [A, List.length_append, length_flatten_replicate]
      have : i ≤ i * v.length := Nat.le_mul_of_pos_right i hvlen
      omega
    have h1 : rowWord (T i) = A ++ (x ++ (List.replicate i y).flatten ++ z) := by
      rw [← hTW i]
      simp [W, A]
    have h2 : rowWord (T i + P) =
        A ++ (v ++ x ++ (List.replicate (i + 1) y).flatten ++ z) := by
      rw [← hTstep i, ← hTW (i + 1)]
      simp [W, A, flatten_replicate_succ]
    exact not_common_prefix hP hA h1 h2

/-- **Every context-free language of singleton rows read left to right is finite.** -/
theorem physRow_contextFree_finite (L : Language Bool) (hL : L.IsContextFree)
    (hrows : ∀ w ∈ L, ∃ t, w = physRow t) : {w : List Bool | w ∈ L}.Finite := by
  have hrev : {w : List Bool | w ∈ L.reverse}.Finite := by
    refine rowWord_contextFree_finite L.reverse hL.reverse fun w hw => ?_
    obtain ⟨t, ht⟩ := hrows w.reverse hw
    exact ⟨t, by rw [← List.reverse_reverse w, ht, physRow, List.reverse_reverse]⟩
  have : {w : List Bool | w ∈ L} = List.reverse '' {w : List Bool | w ∈ L.reverse} := by
    ext w
    constructor
    · intro hw
      refine ⟨w.reverse, Language.mem_reverse.mpr ?_, List.reverse_reverse w⟩
      rw [List.reverse_reverse]
      exact hw
    · rintro ⟨u, hu, rfl⟩
      exact Language.mem_reverse.mp hu
  rw [this]
  exact hrev.image _

/-- **Every regular language of right-edge singleton rows is finite.** -/
theorem rowWord_regular_finite (L : Language Bool) (hL : L.IsRegular)
    (hrows : ∀ w ∈ L, ∃ t, w = rowWord t) : {w : List Bool | w ∈ L}.Finite :=
  rowWord_contextFree_finite L (Rule30Equivalents.ContextFree.isContextFree_of_isRegular hL) hrows

end Rule30Equivalents.RowLanguages
