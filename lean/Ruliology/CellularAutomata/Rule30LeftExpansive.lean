module

public import Ruliology.CellularAutomata.Rule30TailRigidity

/-!
# Rule 30 is not left expansive at width 1: a negative result ruling out a proof method

Rule 30 fails width-1 left expansivity (`not_widthOneDetermines`) at every delay `h` and lookahead
`d`; this is a negative result ruling out a proof method and makes no progress on Problem 1.

Kopra's width-1 aperiodicity proof for the fractional multiplication automata `x ↦ (p/q) x`
(J. Kopra, arXiv:2005.05112, Propositions 2.7 and 2.8; arXiv:2202.13809, Definition 3.1 and
Lemma 3.2) runs on a local step that Rule 30 does not have: the width-1 trace of column `0`
determines column `-1`, unconditionally in the far left and in the right half. For Rule 30
that step is false, not merely unavailable.

* `WidthOneDetermines E h d`: the kit's rendering of the width-1 case of Kopra's left
  expansivity (not a verbatim transcription of his Definition 3.1), asking that two rows whose
  column `0` agrees from tick `h` on have column `-1` equal from tick `h + d` on.
* `not_widthOneDetermines`: **Rule 30 fails `WidthOneDetermines` at every delay `h` and
  lookahead `d`.** Two rows built with `Rule30Realization.conf` can share an all-white column
  `0` for every tick while a single black cell at `h + d + 1` on one right half reaches cell `1`
  at tick `h + d` and flips column `-1` there.
* `selfRigid_of_widthOneDetermines`: for any additive-time evolution `E`,
  `WidthOneDetermines E 0 0` implies `Rule30TailRigidity.SelfRigid E` with the far-left
  agreement hypothesis of `SelfRigid` unused, showing why Kopra's step would be strictly
  stronger than what Problem 1 needs.
* `problem1_of_widthOneDetermines`: for Rule 30, `WidthOneDetermines evol 0 0` would imply
  `Rule30Prize.Problem1`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LeftExpansive

open Rule30Jen (rule)
open Rule30Realization (evol rh ycol lc conf evol_conf realize)

/-- `E` determines column `-1` from the width-1 trace of column `0`, with delay `h` and
lookahead `d`: two rows whose column `0` agrees from tick `h` on have column `-1` equal from
tick `h + d` on. `h` is Kopra's preperiod growth per column, `d` his lookahead, the width is
`1`. This is the kit's rendering of the width-1 case of his left expansivity, not a verbatim
transcription of it. -/
def WidthOneDetermines (E : (Int → Bool) → Nat → Int → Bool) (h d : Nat) : Prop :=
  ∀ x y : Int → Bool, (∀ t, h ≤ t → E x t 0 = E y t 0) →
    ∀ t, h + d ≤ t → E x t (-1) = E y t (-1)

private theorem rh_false_zero :
    ∀ t p, rh (fun _ : Int => false) (fun _ : Nat => false) t p = false
  | 0, _ => rfl
  | t + 1, p => by
    show rule (if p = 1 then false else rh _ _ t (p - 1)) (rh _ _ t p) (rh _ _ t (p + 1)) = false
    rw [rh_false_zero t (p - 1), rh_false_zero t p, rh_false_zero t (p + 1)]
    split <;> rfl

private theorem rh_single_lt (N : Nat) :
    ∀ (t : Nat) (p : Int), p < (N : Int) - (t : Int) →
      rh (fun p : Int => decide (p = (N : Int))) (fun _ : Nat => false) t p = false
  | 0, p, hp => by
    show decide (p = (N : Int)) = false
    exact decide_eq_false (by omega)
  | t + 1, p, hp => by
    show rule (if p = 1 then false else rh _ _ t (p - 1)) (rh _ _ t p) (rh _ _ t (p + 1)) = false
    rw [rh_single_lt N t p (by omega), rh_single_lt N t (p + 1) (by omega)]
    by_cases h1 : p = 1
    · simp [h1, rule]
    · simp [h1, rh_single_lt N t (p - 1) (by omega), rule]

private theorem rh_single_edge (N : Nat) :
    ∀ t : Nat, t < N →
      rh (fun p : Int => decide (p = (N : Int))) (fun _ : Nat => false) t ((N : Int) - (t : Int)) = true
  | 0, _ => by simp [rh]
  | t + 1, ht => by
    show rule
      (if (N : Int) - ((t + 1 : Nat) : Int) = 1 then false
        else rh _ _ t ((N : Int) - ((t + 1 : Nat) : Int) - 1))
      (rh _ _ t ((N : Int) - ((t + 1 : Nat) : Int)))
      (rh _ _ t ((N : Int) - ((t + 1 : Nat) : Int) + 1)) = true
    rw [rh_single_lt N t ((N : Int) - ((t + 1 : Nat) : Int)) (by omega)]
    have hr := rh_single_edge N t (by omega)
    rw [show (N : Int) - ((t + 1 : Nat) : Int) + 1 = (N : Int) - (t : Int) by omega, hr]
    split
    · rfl
    · rw [rh_single_lt N t ((N : Int) - ((t + 1 : Nat) : Int) - 1) (by omega)]; rfl

private theorem evol_conf_neg_one (R : Int → Bool) (t : Nat) :
    evol (conf R (fun _ : Nat => false)) t (-1) = rh R (fun _ : Nat => false) t 1 := by
  rw [evol_conf R (fun _ : Nat => false) t (-1), ite_eq_right (by omega)]
  show lc R (fun _ : Nat => false) 1 t = rh R (fun _ : Nat => false) t 1
  unfold lc ycol
  cases rh R (fun _ : Nat => false) t 1 <;> rfl

/-- **Rule 30 is not left expansive at width 1, at any delay and lookahead.** Two rows can
share column `0` for every tick and still differ at column `-1`, arbitrarily late: drive the
right half from a single black cell far to the right, and it reaches position `1` at the tick
that cell's left edge arrives. -/
theorem not_widthOneDetermines (h d : Nat) : ¬ WidthOneDetermines evol h d := by
  intro hdet
  let c : Nat → Bool := fun _ => false
  let R₀ : Int → Bool := fun _ => false
  let N : Nat := h + d + 1
  let R₁ : Int → Bool := fun p => decide (p = (N : Int))
  have h0 : ∀ t, h ≤ t → evol (conf R₀ c) t 0 = evol (conf R₁ c) t 0 := fun t _ => by
    rw [(realize R₀ c).2 t, (realize R₁ c).2 t]
  have hm1 := hdet (conf R₀ c) (conf R₁ c) h0 (h + d) (Nat.le_refl _)
  rw [evol_conf_neg_one R₀ (h + d), evol_conf_neg_one R₁ (h + d),
    rh_false_zero (h + d) 1] at hm1
  have hedge := rh_single_edge N (h + d) (by omega)
  rw [show (N : Int) - ((h + d : Nat) : Int) = 1 by omega] at hedge
  rw [hedge] at hm1
  exact absurd hm1 (by decide)

/-- **Width-1 determination gives `SelfRigid`**, with the far-left agreement hypothesis of
`SelfRigid` unused: take the two rows `x` and `E x P`. -/
theorem selfRigid_of_widthOneDetermines {E : (Int → Bool) → Nat → Int → Bool}
    (add : ∀ x a t i, E (E x a) t i = E x (a + t) i) (h : WidthOneDetermines E 0 0) :
    Rule30TailRigidity.SelfRigid E := by
  intro x P hP per _
  refine ⟨0, P, hP, fun t _ => ?_⟩
  have hcol : ∀ s, 0 ≤ s → E x s 0 = E (E x P) s 0 := fun s _ => by
    rw [add, Nat.add_comm, per s]
  have hm1 := h x (E x P) hcol t (Nat.zero_le _)
  rw [add, Nat.add_comm] at hm1
  exact hm1.symm

private theorem evol_add (x : Int → Bool) (a t : Nat) (i : Int) :
    evol (evol x a) t i = evol x (a + t) i :=
  congrFun (Rule30FiniteRoots.evol_add x a t) i

/-- **Width-1 determination gives Problem 1.** -/
theorem problem1_of_widthOneDetermines (h : WidthOneDetermines evol 0 0) :
    Rule30Prize.Problem1 :=
  Rule30TailRigidity.problem1_of_selfRigid (selfRigid_of_widthOneDetermines evol_add h)

end Ruliology.CellularAutomata.Rule30LeftExpansive
