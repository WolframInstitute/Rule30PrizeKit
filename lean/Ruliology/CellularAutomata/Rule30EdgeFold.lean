module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30MaskedAnchors

/-!
# Folding Rule 30 between two columns

Fold the diagram along the line between the columns `i` and `i + 1`, and compare the cells that meet:
`i` with `i + 1`, and `i - 1` with `i + 2`. The sum of a pair is its number of black cells (0, 1 or
2); the XOR of a pair only tells whether the two cells differ. In every configuration with a leftmost
black cell and for every `i`:

* the sum of the near pair and the XOR of the far pair are not both eventually periodic (`sum_xor`);
* the XOR of the near pair and the sum of the far pair are not both eventually periodic (`xor_sum`);
* so the two sums are not both eventually periodic (`folded`; `folded_center` for the line right of
  the center of the single black cell).

Two XORs are not treated: the span of the near pair lies inside the span of the far pair, a case that
`Rule30BondAndMaskAperiodicity.non_nested_f2_mask_jen` leaves out. `Rule30MirrorPairs` folds along the
center column and compares by XOR at the distances 1 to 4.

**Proof.** Compare the four cells at two ticks one common period apart. A `rank` on the pairs of
strips never rises (`Step`). Once it is constant, either the two strips agree, or they are `1010` and
`0101` and the first never changes. In both cases the columns `i` and `i + 1` repeat, against Jen's
theorem.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EdgeFold

open Rule30Jen Rule30Realization Rule30FiniteConfigs
open Rule30StripCertificates (antitone_eventually_const)
open Rule30MaskedAnchors (EventuallyPeriodicOutput)

/-- The cells `i - 1, i, i + 1, i + 2`. -/
abbrev Four := Bool × Bool × Bool × Bool

def tick (l : Bool) (u : Four) (r : Bool) : Four :=
  (rule l u.1 u.2.1, rule u.1 u.2.1 u.2.2.1, rule u.2.1 u.2.2.1 u.2.2.2, rule u.2.2.1 u.2.2.2 r)

/-- The number of black cells in a pair. -/
def sum (a b : Bool) : Nat := a.toNat + b.toNat

/-- Whether the cells of a pair differ. -/
def diff (a b : Bool) : Nat := (xor a b).toNat

/-- Equal readings of both pairs now, and of the near pair at the next tick, which does not depend on
the cells outside. -/
def good (near far : Bool → Bool → Nat) (u v : Four) : Bool :=
  near u.2.1 u.2.2.1 == near v.2.1 v.2.2.1 && far u.1 u.2.2.2 == far v.1 v.2.2.2 &&
    near (tick false u false).2.1 (tick false u false).2.2.1 ==
      near (tick false v false).2.1 (tick false v false).2.2.1

/-- The pairs of strips of rank 0, up to order. -/
def last (u v : Four) : Bool :=
  (u == (false, true, false, true) && v == (true, false, true, false)) ||
  (u == (false, false, false, true) && (v == (true, false, false, false) ||
    v == (false, true, true, true)))

def rank (u v : Four) : Nat :=
  if u = v then 2 else if last u v || last v u then 0
  else if u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 then 1
  else if u.1 && u.2.2.2 && v.1 && v.2.2.2 then 4 else 3

/-- The rank does not rise. If it stays, the two strips are equal, or the first does not change. -/
def Step (near far : Bool → Bool → Nat) : Prop :=
  ∀ a b c d a' b' c' d' l r l' r' : Bool,
    let u : Four := (a, b, c, d)
    let v : Four := (a', b', c', d')
    good near far u v = true → good near far (tick l u r) (tick l' v r') = true →
    rank (tick l u r) (tick l' v r') ≤ rank u v ∧
      (rank (tick l u r) (tick l' v r') = rank u v →
        (rank u v = 2 ∧ u = v) ∨ (rank u v = 0 ∧ (tick l u r).2.1 = u.2.1 ∧
          (tick l u r).2.2.1 = u.2.2.1))

theorem step_sum_xor : Step sum diff := by unfold Step; decide +kernel

theorem step_xor_sum : Step diff sum := by unfold Step; decide +kernel

def cells (x : Int → Bool) (i : Int) (t : Nat) : Four :=
  (evol x t (i - 1), evol x t i, evol x t (i + 1), evol x t (i + 2))

theorem cells_succ (x : Int → Bool) (i : Int) (t : Nat) :
    cells x i (t + 1) = tick (evol x t (i - 2)) (cells x i t) (evol x t (i + 3)) := by
  have s : ∀ p, evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) :=
    fun _ => rfl
  simp only [cells, tick, s]
  rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega,
    show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega,
    show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega]

theorem period_mul {f : Nat → Nat} {T P : Nat} (h : ∀ t, T ≤ t → f (t + P) = f t) (n : Nat) :
    ∀ t, T ≤ t → f (t + n * P) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro t ht
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih t ht]

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

theorem not_both {near far : Bool → Bool → Nat} (ok : Step near far) (i : Int) :
    ¬ (EventuallyPeriodicOutput (fun t => near (evol x t i) (evol x t (i + 1))) ∧
      EventuallyPeriodicOutput fun t => far (evol x t (i - 1)) (evol x t (i + 2))) := by
  rintro ⟨⟨T₁, P₁, h₁, p₁⟩, ⟨T₂, P₂, h₂, p₂⟩⟩
  let T := max T₁ T₂
  let P := P₂ * P₁
  have hP : 0 < P := Nat.mul_pos h₂ h₁
  have n : ∀ t, T ≤ t → near (cells x i (t + P)).2.1 (cells x i (t + P)).2.2.1 =
      near (cells x i t).2.1 (cells x i t).2.2.1 := fun t ht =>
    period_mul (f := fun t => near (evol x t i) (evol x t (i + 1))) p₁ P₂ t (by omega)
  have f : ∀ t, T ≤ t → far (cells x i (t + P)).1 (cells x i (t + P)).2.2.2 =
      far (cells x i t).1 (cells x i t).2.2.2 := fun t ht => by
    have := period_mul (f := fun t => far (evol x t (i - 1)) (evol x t (i + 2))) p₂ P₁ t (by omega)
    rwa [Nat.mul_comm P₁ P₂] at this
  have good : ∀ t, T ≤ t → good near far (cells x i t) (cells x i (t + P)) = true := by
    intro t ht
    have m := n (t + 1) (by omega)
    rw [show t + 1 + P = t + P + 1 by omega, cells_succ, cells_succ] at m
    simp only [Rule30EdgeFold.good, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨(n t ht).symm, (f t ht).symm⟩, m.symm⟩
  have move : ∀ t, T ≤ t →
      rank (cells x i (t + 1)) (cells x i (t + 1 + P)) ≤ rank (cells x i t) (cells x i (t + P)) ∧
      (rank (cells x i (t + 1)) (cells x i (t + 1 + P)) = rank (cells x i t) (cells x i (t + P)) →
        (rank (cells x i t) (cells x i (t + P)) = 2 ∧ cells x i t = cells x i (t + P)) ∨
        (rank (cells x i t) (cells x i (t + P)) = 0 ∧
          (cells x i (t + 1)).2.1 = (cells x i t).2.1 ∧
          (cells x i (t + 1)).2.2.1 = (cells x i t).2.2.1)) := by
    intro t ht
    have g := good (t + 1) (by omega)
    rw [show t + 1 + P = t + P + 1 by omega, cells_succ, cells_succ x i (t + P)] at g ⊢
    exact ok _ _ _ _ _ _ _ _ _ _ _ _ (good t ht) g
  obtain ⟨U, hU, const⟩ := antitone_eventually_const
    (fun t => rank (cells x i t) (cells x i (t + P))) T fun t ht => (move t ht).1
  have kind := fun t (ht : U ≤ t) =>
    (move t (by omega)).2 ((const (t + 1) (by omega)).trans (const t ht).symm)
  by_cases e : rank (cells x i U) (cells x i (U + P)) = 2
  · have same : ∀ t, U ≤ t → cells x i t = cells x i (t + P) := fun t ht =>
      ((kind t ht).resolve_right fun h => by
        have := (const t ht).symm.trans h.1
        omega).2
    exact not_adjacent hlo hzero i
      ⟨U, P, hP, fun t ht => (congrArg (fun u : Four => u.2.1) (same t ht)).symm⟩
      ⟨U, P, hP, fun t ht => (congrArg (fun u : Four => u.2.2.1) (same t ht)).symm⟩
  · have still := fun t (ht : U ≤ t) =>
      ((kind t ht).resolve_left fun h => e ((const t ht).symm.trans h.1)).2
    exact not_adjacent hlo hzero i ⟨U, 1, by decide, fun t ht => (still t ht).1⟩
      ⟨U, 1, by decide, fun t ht => (still t ht).2⟩

/-- **Sum and XOR.** In a configuration with a leftmost black cell, for every `i`, the number of
black cells among `i`, `i + 1` and the XOR of the cells at `i - 1`, `i + 2` are not both eventually
periodic. -/
theorem sum_xor (i : Int) :
    ¬ (EventuallyPeriodicOutput (fun t => (evol x t i).toNat + (evol x t (i + 1)).toNat) ∧
      EventuallyPeriodicOutput fun t => xor (evol x t (i - 1)) (evol x t (i + 2))) := by
  rintro ⟨h, T, P, hP, p⟩
  exact not_both hlo hzero step_sum_xor i ⟨h, T, P, hP, fun t ht => congrArg Bool.toNat (p t ht)⟩

/-- **XOR and sum.** The same with the XOR of the near pair and the sum of the far pair. -/
theorem xor_sum (i : Int) :
    ¬ (EventuallyPeriodicOutput (fun t => xor (evol x t i) (evol x t (i + 1))) ∧
      EventuallyPeriodicOutput fun t => (evol x t (i - 1)).toNat + (evol x t (i + 2)).toNat) := by
  rintro ⟨⟨T, P, hP, p⟩, h⟩
  exact not_both hlo hzero step_xor_sum i ⟨⟨T, P, hP, fun t ht => congrArg Bool.toNat (p t ht)⟩, h⟩

/-- **Two sums.** The sums of the two nearest pairs are not both eventually periodic. -/
theorem folded (i : Int) :
    ¬ (EventuallyPeriodicOutput (fun t => (evol x t i).toNat + (evol x t (i + 1)).toNat) ∧
      EventuallyPeriodicOutput fun t => (evol x t (i - 1)).toNat + (evol x t (i + 2)).toNat) := by
  rintro ⟨h, T, P, hP, p⟩
  have parity : ∀ a b c d : Bool, a.toNat + b.toNat = c.toNat + d.toNat → xor a b = xor c d := by
    decide
  exact sum_xor hlo hzero i ⟨h, T, P, hP, fun t ht => parity _ _ _ _ (p t ht)⟩

end

/-- The single black cell, folded along the line right of its center column. -/
theorem folded_center :
    ¬ (EventuallyPeriodicOutput (fun t => (cell t 0).toNat + (cell t 1).toNat) ∧
      EventuallyPeriodicOutput fun t => (cell t (-1)).toNat + (cell t 2).toNat) := by
  simpa only [evol_seed, Int.zero_add, Int.zero_sub] using
    folded (x := seed) (lo := 0) (by decide) (fun p hp => by simp [seed]; omega) 0

end Rule30EdgeFold
end Ruliology.CellularAutomata
