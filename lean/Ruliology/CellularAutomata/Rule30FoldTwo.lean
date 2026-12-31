module

public import Ruliology.CellularAutomata.Rule30EvenRunsFold
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30MaskedAnchors

/-!
# The two cells at distance two from a repeating column

Take a first row with a leftmost black cell, and let column `i` be eventually periodic. The right side
is arbitrary.

* `sum_two`: if the word `1010` does not occur in the column from some tick on, the number of black
  cells among `i - 2` and `i + 2` is not eventually periodic. A column without black runs of length 1,
  or without white runs of length 1, has no `1010`.
* `xor_two`: if none of the words `0000`, `0010`, `01000`, `01010` occurs in the column from some tick on,
  the XOR of the cells `i - 2` and `i + 2` is not eventually periodic. In terms of runs: every white
  run has at most 3 ticks, a black run of length 1 has a white run of length 1 before it and of length
  at most 2 after it, and no two black runs with one white tick between them have length 1. A column
  with black runs of at least 2 ticks and white runs of at most 3 is a case, and so is `01011`
  repeated.

**Proof.** Compare the rows at `t` and `t + d`, for a common period `d` of the column and the fold. Cell
`i - 2` is a function of three cells of the column and of the cells `i + 1`, `i + 2` (`two`). Say that the
rows agree at `t` if they have the same cells `i + 1`, `i + 2`.

* For the sum, rows that do not agree at the second of three ticks do not agree at the third
  (`sum_apart`). For the XOR, rows that agree at the third of five ticks agree at the fourth
  (`xor_agree`). So in both cases the rows finally agree at every tick, or at none.
* If they agree, cell `i + 1` has the period `d`. If they never agree, then at a white tick `t` cell
  `i + 1` of the two rows differs, unless the column is white at `t + 1` and black at `t + 2`; then it
  agrees (`sum_differ`, `xor_differ`; no condition on the column is needed here). The rows at `t + d` and
  `t + 2 d` differ at the same ticks, so cell `i + 1` has the period `2 d` at the white ticks. Both
  contradict masked Jen (`no_period`).

**In the kit already.** `Rule30EvenRunsFold.xor_two` has the XOR for columns with even black runs and any
white runs; neither of the two conditions contains the other. A column with even black runs has no
`1010`, so `sum_two` covers its sum.

**Limits.** No column is excluded. The conditions are sufficient; without them `sum_apart` and `xor_agree`
fail, and this does not say that the theorems fail there.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30FoldTwo

open Rule30Jen Rule30Realization
open Rule30BlackRuns (stepRow)
open Rule30FiniteBlackRuns (rowAt stepRow_rowAt)
open Rule30MaskedAnchors (EventuallyPeriodicOutput common_output_period)

set_option autoImplicit false

/-- Cell `i - 2`, from three successive cells `a b c` of the column and the cells right of it. -/
def two (a b c : Bool) : List Bool → Bool
  | p :: q :: _ => xor (xor c (b || rule a p q)) (xor b (a || p) || a)
  | _ => false

/-- The number of black cells among `i - 2` and `i + 2`. -/
def sum (a b c : Bool) (l : List Bool) : Nat := (two a b c l).toNat + (l.getD 1 false).toNat

/-- The XOR of the cells `i - 2` and `i + 2`. -/
def odd (a b c : Bool) (l : List Bool) : Bool := xor (two a b c l) (l.getD 1 false)

/-- The word `1010` does not occur in `c` from tick `T` on. -/
def NoWord (c : Nat → Bool) (T : Nat) : Prop :=
  ∀ t, T ≤ t → ¬ (c t = true ∧ c (t + 1) = false ∧ c (t + 1 + 1) = true ∧ c (t + 1 + 1 + 1) = false)

/-- None of the words `0000`, `0010`, `01000` and `01010` occurs at the start of `a b c d e`. -/
abbrev Ok (a b c d e : Bool) : Prop :=
  ¬ (a = false ∧ b = false ∧ d = false) ∧ ¬ (a = false ∧ b = true ∧ c = false ∧ d = false ∧ e = false) ∧
    ¬ (a = false ∧ b = true ∧ c = false ∧ d = true ∧ e = false)

/-- The words `0000`, `0010`, `01000` and `01010` do not occur in `c` from tick `T` on. -/
def NoWords (c : Nat → Bool) (T : Nat) : Prop :=
  ∀ t, T ≤ t → Ok (c t) (c (t + 1)) (c (t + 1 + 1)) (c (t + 1 + 1 + 1)) (c (t + 1 + 1 + 1 + 1))

/-! ### The case checks

`a b c d …` are successive cells of the column, up to seven; `p q r …` and `p' q' r' …` are the cells
`i + 1`, `i + 2`, … of the two rows. -/

/-- Four cells of a column with `NoWord`. -/
abbrev Free (a b c d : Bool) : Prop := ¬ (a = true ∧ b = false ∧ c = true ∧ d = false)

section
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

theorem sum_apart : ∀ a b c p q p' q' : Bool, sum a b c [p, q] = sum a b c [p', q'] →
    ∀ d, Free a b c d → ∀ r r', sum b c d (stepRow a [p, q, r]) = sum b c d (stepRow a [p', q', r']) →
    stepRow a [p, q, r] ≠ stepRow a [p', q', r'] →
    ∀ e, Free b c d e → ∀ s s',
    sum c d e (stepRow b (stepRow a [p, q, r, s])) =
      sum c d e (stepRow b (stepRow a [p', q', r', s'])) →
    stepRow b (stepRow a [p, q, r, s]) ≠ stepRow b (stepRow a [p', q', r', s']) := by
  decide +kernel

theorem sum_differ : ∀ a c p q p' q' : Bool, [p, q] ≠ [p', q'] →
    sum a false c [p, q] = sum a false c [p', q'] →
    ∀ d r r', stepRow a [p, q, r] ≠ stepRow a [p', q', r'] →
    sum false c d (stepRow a [p, q, r]) = sum false c d (stepRow a [p', q', r']) →
    ∀ e s s',
    stepRow false (stepRow a [p, q, r, s]) ≠ stepRow false (stepRow a [p', q', r', s']) →
    sum c d e (stepRow false (stepRow a [p, q, r, s])) =
      sum c d e (stepRow false (stepRow a [p', q', r', s'])) →
    ∀ f u u',
    stepRow c (stepRow false (stepRow a [p, q, r, s, u])) ≠
      stepRow c (stepRow false (stepRow a [p', q', r', s', u'])) →
    sum d e f (stepRow c (stepRow false (stepRow a [p, q, r, s, u]))) =
      sum d e f (stepRow c (stepRow false (stepRow a [p', q', r', s', u']))) →
    stepRow a [p', q'] = (stepRow a [p, q]).map (xor (c || !d)) := by
  decide +kernel

theorem xor_agree : ∀ a b c p q p' q' : Bool, odd a b c [p, q] = odd a b c [p', q'] →
    ∀ d r r', odd b c d (stepRow a [p, q, r]) = odd b c d (stepRow a [p', q', r']) →
    ∀ e, Ok a b c d e → ∀ s s',
    stepRow b (stepRow a [p, q, r, s]) = stepRow b (stepRow a [p', q', r', s']) →
    odd c d e (stepRow b (stepRow a [p, q, r, s])) =
      odd c d e (stepRow b (stepRow a [p', q', r', s'])) →
    ∀ f, Ok b c d e f → ∀ u u',
    odd d e f (stepRow c (stepRow b (stepRow a [p, q, r, s, u]))) =
      odd d e f (stepRow c (stepRow b (stepRow a [p', q', r', s', u']))) →
    ∀ g, Ok c d e f g → ∀ v v',
    odd e f g (stepRow d (stepRow c (stepRow b (stepRow a [p, q, r, s, u, v])))) =
      odd e f g (stepRow d (stepRow c (stepRow b (stepRow a [p', q', r', s', u', v'])))) →
    stepRow c (stepRow b (stepRow a [p, q, r, s, u])) =
      stepRow c (stepRow b (stepRow a [p', q', r', s', u'])) := by
  decide +kernel

theorem xor_differ : ∀ a b p q p' q' : Bool, [p, q] ≠ [p', q'] →
    odd a b false [p, q] = odd a b false [p', q'] →
    ∀ d r r', stepRow a [p, q, r] ≠ stepRow a [p', q', r'] →
    odd b false d (stepRow a [p, q, r]) = odd b false d (stepRow a [p', q', r']) →
    ∀ e s s',
    stepRow b (stepRow a [p, q, r, s]) ≠ stepRow b (stepRow a [p', q', r', s']) →
    odd false d e (stepRow b (stepRow a [p, q, r, s])) =
      odd false d e (stepRow b (stepRow a [p', q', r', s'])) →
    ∀ f u u',
    stepRow false (stepRow b (stepRow a [p, q, r, s, u])) ≠
      stepRow false (stepRow b (stepRow a [p', q', r', s', u'])) →
    odd d e f (stepRow false (stepRow b (stepRow a [p, q, r, s, u]))) =
      odd d e f (stepRow false (stepRow b (stepRow a [p', q', r', s', u']))) →
    ∀ g v v',
    stepRow d (stepRow false (stepRow b (stepRow a [p, q, r, s, u, v]))) ≠
      stepRow d (stepRow false (stepRow b (stepRow a [p', q', r', s', u', v']))) →
    odd e f g (stepRow d (stepRow false (stepRow b (stepRow a [p, q, r, s, u, v])))) =
      odd e f g (stepRow d (stepRow false (stepRow b (stepRow a [p', q', r', s', u', v'])))) →
    stepRow b (stepRow a [p', q', r']) = (stepRow b (stepRow a [p, q, r])).map (xor (d || !e)) := by
  decide +kernel

end

/-! ### The two rows -/

variable {x : Int → Bool} {i : Int}

theorem step_row (t n : Nat) :
    stepRow (evol x t i) (rowAt x t (i + 1) (n + 1)) = rowAt x (t + 1) (i + 1) n := by
  have h := stepRow_rowAt x t n (i + 1)
  rwa [show i + 1 - 1 = i by omega] at h

theorem two_eq (t : Nat) : two (evol x t i) (evol x (t + 1) i) (evol x (t + 1 + 1) i)
    (rowAt x t (i + 1) 2) = evol x t (i - 2) := by
  rw [Rule30EvenRunsFold.left_two, Rule30RunBit.left x i t, Rule30RunBit.left x i (t + 1),
    Rule30RunBit.right x i t, show i + 2 = i + 1 + 1 by omega]
  rfl

theorem second_eq (t : Nat) : (rowAt x t (i + 1) 2).getD 1 false = evol x t (i + 2) := by
  rw [show i + 2 = i + 1 + 1 by omega]; rfl

section
variable {T d : Nat} (hc : ∀ t, T ≤ t → evol x (t + d) i = evol x t i)
include hc

/-- One tick of the later row, with the column of the earlier one. -/
theorem step_later {t : Nat} (ht : T ≤ t) (n : Nat) :
    stepRow (evol x t i) (rowAt x (t + d) (i + 1) (n + 1)) = rowAt x (t + 1 + d) (i + 1) n := by
  rw [← hc t ht, step_row, show t + d + 1 = t + 1 + d by omega]

theorem two_later {t : Nat} (ht : T ≤ t) :
    two (evol x t i) (evol x (t + 1) i) (evol x (t + 1 + 1) i) (rowAt x (t + d) (i + 1) 2) =
      evol x (t + d) (i - 2) := by
  rw [← two_eq, hc t ht, show t + d + 1 = t + 1 + d by omega, hc (t + 1) (by omega),
    show t + 1 + d + 1 = t + 1 + 1 + d by omega, hc (t + 1 + 1) (by omega)]

/-- **The common end of both proofs.** The rows one period apart cannot finally agree on cells `i + 1`,
`i + 2` at every tick, and they cannot differ in cell `i + 1` as in `sum_differ` and `xor_differ`. -/
theorem no_period {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (hd : 0 < d)
    (h : (∀ t, T ≤ t → rowAt x t (i + 1) 2 = rowAt x (t + d) (i + 1) 2) ∨
      ∀ t, T ≤ t → evol x t i = false → rowAt x (t + d) (i + 1) 1 =
        (rowAt x t (i + 1) 1).map (xor (evol x (t + 1) i || !evol x (t + 1 + 1) i))) : False := by
  rcases h with h | h
  · exact Rule30FiniteMaskedJen.masked_jen hlo hzero i hd hc fun t ht _ =>
      (List.cons.inj (h t ht)).1.symm
  · refine Rule30FiniteMaskedJen.masked_jen hlo hzero i (T := T) (P := d + d) (by omega)
      (fun t ht => by rw [← Nat.add_assoc, hc _ (by omega), hc _ ht]) fun t ht w => ?_
    have h0 := (List.cons.inj (h t ht w)).1
    have h1 := (List.cons.inj (h (t + d) (by omega) ((hc t ht).trans w))).1
    rw [← Nat.add_assoc, h1, h0, show t + d + 1 = t + 1 + d by omega, hc (t + 1) (by omega),
      show t + 1 + d + 1 = t + 1 + 1 + d by omega, hc (t + 1 + 1) (by omega), ← Bool.xor_assoc,
      Bool.xor_self, Bool.false_xor]

end

/-- A property that carries over from each tick to the next holds always or never, from some tick on. -/
theorem always_or_never {P : Nat → Prop} {S : Nat} (h : ∀ t, S ≤ t → P t → P (t + 1)) :
    (∃ u, S ≤ u ∧ ∀ t, u ≤ t → P t) ∨ ∀ t, S ≤ t → ¬ P t := by
  by_cases e : ∃ u, S ≤ u ∧ P u
  · obtain ⟨u, hu, p⟩ := e
    refine .inl ⟨u, hu, fun t ht => ?_⟩
    induction ht with
    | refl => exact p
    | @step t ht ih => exact h t (Nat.le_trans hu ht) ih
  · exact .inr fun t ht p => e ⟨t, ht, p⟩

section
variable {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **The sum at distance two.** If a column is eventually periodic and `1010` does not occur in it from
some tick on, the number of black cells among the two cells at distance two is not eventually
periodic. -/
theorem sum_two (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (T : Nat)
    (hw : NoWord (fun t => evol x t i) T) :
    ¬ EventuallyPeriodicOutput fun t => (evol x t (i - 2)).toNat + (evol x t (i + 2)).toNat := by
  intro hf
  obtain ⟨S₀, d, hd, c₀, f₀⟩ := common_output_period (f := fun t => evol x t i) hc hf
  obtain ⟨S, hS⟩ : ∃ S, S = max S₀ T := ⟨_, rfl⟩
  have c : ∀ t, S ≤ t → evol x (t + d) i = evol x t i := fun t ht => c₀ t (by omega)
  have w : ∀ t, S ≤ t → Free (evol x t i) (evol x (t + 1) i) (evol x (t + 1 + 1) i)
      (evol x (t + 1 + 1 + 1) i) := fun t ht => hw t (by omega)
  have f : ∀ t, S ≤ t → sum (evol x t i) (evol x (t + 1) i) (evol x (t + 1 + 1) i)
      (rowAt x t (i + 1) 2) = sum (evol x t i) (evol x (t + 1) i) (evol x (t + 1 + 1) i)
        (rowAt x (t + d) (i + 1) 2) := fun t ht => by
    rw [sum, sum, two_eq, two_later c ht, second_eq, second_eq]
    exact (f₀ t (by omega)).symm
  have apart : ∀ t, S + 1 ≤ t → rowAt x t (i + 1) 2 ≠ rowAt x (t + d) (i + 1) 2 →
      rowAt x (t + 1) (i + 1) 2 ≠ rowAt x (t + 1 + d) (i + 1) 2 := by
    intro t ht h
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have f1 := f (t + 1) (by omega)
    have f2 := f (t + 1 + 1) (by omega)
    simp only [← step_later c (t := t) (by omega), ← step_later c (t := t + 1) (by omega),
      ← step_row] at h f1 f2 ⊢
    exact sum_apart _ _ _ _ _ _ _ (f t (by omega)) _ (w t (by omega)) _ _ f1 h _
      (w (t + 1) (by omega)) _ _ f2
  rcases always_or_never apart with ⟨u, hu, h⟩ | h
  · refine no_period (T := u + 1) (fun t ht => c t (by omega)) hlo hzero hd (.inr fun t ht b => ?_)
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have n1 := h (t + 1) (by omega)
    have n2 := h (t + 1 + 1) (by omega)
    have n3 := h (t + 1 + 1 + 1) (by omega)
    have f0 := f t (by omega)
    have f1 := f (t + 1) (by omega)
    have f2 := f (t + 1 + 1) (by omega)
    have f3 := f (t + 1 + 1 + 1) (by omega)
    simp only [← step_later c (t := t) (by omega), ← step_later c (t := t + 1) (by omega),
      ← step_later c (t := t + 1 + 1) (by omega), ← step_row] at n1 n2 n3 f1 f2 f3 ⊢
    simp only [b] at f0 f1 f2 f3 n2 n3
    exact sum_differ _ _ _ _ _ _ (h t (by omega)) f0 _ _ _ n1 f1 _ _ _ n2 f2 _ _ _ n3 f3
  · exact no_period (T := S + 1) (fun t ht => c t (by omega)) hlo hzero hd
      (.inl fun t ht => Classical.not_not.1 (h t ht))

/-- **The XOR at distance two.** If a column is eventually periodic and the words `0000`, `0010`, `01000`
and `01010` do not occur in it from some tick on, the XOR of the two cells at distance two is not
eventually periodic. -/
theorem xor_two (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (T : Nat)
    (hw : NoWords (fun t => evol x t i) T) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - 2)) (evol x t (i + 2)) := by
  intro hf
  obtain ⟨S₀, d, hd, c₀, f₀⟩ := common_period hc hf
  obtain ⟨S, hS⟩ : ∃ S, S = max S₀ T := ⟨_, rfl⟩
  have c : ∀ t, S ≤ t → evol x (t + d) i = evol x t i := fun t ht => c₀ t (by omega)
  have w : ∀ t, S ≤ t → Ok (evol x t i) (evol x (t + 1) i) (evol x (t + 1 + 1) i)
      (evol x (t + 1 + 1 + 1) i) (evol x (t + 1 + 1 + 1 + 1) i) := fun t ht => hw t (by omega)
  have f : ∀ t, S ≤ t → odd (evol x t i) (evol x (t + 1) i) (evol x (t + 1 + 1) i)
      (rowAt x t (i + 1) 2) = odd (evol x t i) (evol x (t + 1) i) (evol x (t + 1 + 1) i)
        (rowAt x (t + d) (i + 1) 2) := fun t ht => by
    rw [odd, odd, two_eq, two_later c ht, second_eq, second_eq]
    exact (f₀ t (by omega)).symm
  have agree : ∀ t, S + 2 ≤ t → rowAt x t (i + 1) 2 = rowAt x (t + d) (i + 1) 2 →
      rowAt x (t + 1) (i + 1) 2 = rowAt x (t + 1 + d) (i + 1) 2 := by
    intro t ht h
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 + 1 := ⟨t - 2, by omega⟩
    have f1 := f (t + 1) (by omega)
    have f2 := f (t + 1 + 1) (by omega)
    have f3 := f (t + 1 + 1 + 1) (by omega)
    have f4 := f (t + 1 + 1 + 1 + 1) (by omega)
    simp only [← step_later c (t := t) (by omega), ← step_later c (t := t + 1) (by omega),
      ← step_later c (t := t + 1 + 1) (by omega), ← step_later c (t := t + 1 + 1 + 1) (by omega),
      ← step_row] at h f1 f2 f3 f4 ⊢
    exact xor_agree _ _ _ _ _ _ _ (f t (by omega)) _ _ _ f1 _ (w t (by omega)) _ _ h f2 _
      (w (t + 1) (by omega)) _ _ f3 _ (w (t + 1 + 1) (by omega)) _ _ f4
  rcases always_or_never agree with ⟨u, hu, h⟩ | h
  · exact no_period (T := u) (fun t ht => c t (by omega)) hlo hzero hd (.inl h)
  · refine no_period (T := S + 4) (fun t ht => c t (by omega)) hlo hzero hd (.inr fun t ht b => ?_)
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 + 1 := ⟨t - 2, by omega⟩
    have n1 := h (t + 1) (by omega)
    have n2 := h (t + 1 + 1) (by omega)
    have n3 := h (t + 1 + 1 + 1) (by omega)
    have n4 := h (t + 1 + 1 + 1 + 1) (by omega)
    have f0 := f t (by omega)
    have f1 := f (t + 1) (by omega)
    have f2 := f (t + 1 + 1) (by omega)
    have f3 := f (t + 1 + 1 + 1) (by omega)
    have f4 := f (t + 1 + 1 + 1 + 1) (by omega)
    simp only [← step_later c (t := t) (by omega), ← step_later c (t := t + 1) (by omega),
      ← step_later c (t := t + 1 + 1) (by omega), ← step_later c (t := t + 1 + 1 + 1) (by omega),
      ← step_row] at n1 n2 n3 n4 f1 f2 f3 f4 ⊢
    simp only [b] at f0 f1 f2 f3 f4 n3 n4
    exact xor_differ _ _ _ _ _ _ (h t (by omega)) f0 _ _ _ n1 f1 _ _ _ n2 f2 _ _ _ n3 f3 _ _ _
      n4 f4

end

end Rule30FoldTwo
end Ruliology.CellularAutomata
