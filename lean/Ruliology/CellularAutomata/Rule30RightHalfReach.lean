module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30FiniteRoots

/-!
# Which repeating columns can the right half alone exclude?

Many exclusions of a repeating word have one mechanism. The column `c` drives the cells to its right until what the column
sees of them (`seen`, the right neighbor at the white ticks) repeats. Masked Jen forbids that in a row with a leftmost
black cell. This module treats the mechanism for all columns at once.

* `reach`, `fake_row`: for a repeating column `c` exactly one of two things holds. Every right half makes what `c` sees of it
  repeat, and then no column of a row with a leftmost black cell ends in `c` (`excluded`). Or there is a row of Rule 30 on
  the whole line whose column `0` is `c` and in which no other column ever repeats.
* `jen_alone`: so "Rule 30 on the whole line", "column `0` is `c`" and "no two columns repeat" contradict each other exactly in
  the first case. In the second case an exclusion of `c` has to use more, for example the left edge or a finite right side.
* `settled_iff`: a *trap* is a beginning `1, …, n` of the right half that forces one period from one tick on, whatever lies
  beyond. A beginning is *settled* if it is in the least family with this rule: one tick and one period do for all right
  halves that have this beginning and no beginning in the family. A beginning is settled exactly if what the column sees
  repeats for every right half with this beginning.
* `dichotomy`, `traps_dense`: either every beginning can be continued to a trap, or beyond some beginning every longer one
  can be continued to a right half beside which the column sees something that never repeats. The first case does not make
  the mechanism work for every causal observation (`dense_traps_not_enough`; the example is not Rule 30).
* `never_of_heard`, `fake_row_of_heard`: if beyond some beginning the column can always still tell two continuations apart,
  then beyond it there is a right half for which what it sees never repeats.
* `ninety_never`: under Rule 90 the second case holds for every column with white ticks arbitrarily late. So the mechanism
  needs the OR.

**Method.** A diagonal construction over the finite beginnings (`never_of_family`), and `Rule30Realization.realize`, which puts
a left half beside any right half and any column. The part before "Rule 30 beside a column" holds for every rule whose
right half is driven cell by cell.

**What this does not show.** It does not say for which words the first case holds, and it excludes no new word. A word of the
second case need not occur in a row with a leftmost black cell. The row in `fake_row` may have infinitely many black
cells on both sides, so arguments that use a finite start are not covered.

**Related work.** Masked Jen is `Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic`. Certificates for single words are in
`Rule30DecidedNeighbor`, `Rule30PrefixTraps` and `Rule30RankedWords`. `Rule30TemporalPairs.aperiodic_control` is a diagonal
construction for rows in which no column repeats.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightHalfReach

open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30FiniteMaskedJen

/-! ## Beginnings of a right half -/

/-- `S` has the same cells `1, …, n` as `R`. -/
def Agree (n : Nat) (R S : Int → Bool) : Prop := ∀ p : Int, 1 ≤ p → p ≤ n → S p = R p

theorem Agree.refl (n : Nat) (R : Int → Bool) : Agree n R R := fun _ _ _ => rfl

theorem Agree.symm {n : Nat} {R S : Int → Bool} (h : Agree n R S) : Agree n S R := fun p h1 hn => (h p h1 hn).symm

theorem Agree.trans {n m : Nat} {R S Q : Int → Bool} (h : Agree n R S) (nm : n ≤ m) (g : Agree m S Q) : Agree n R Q :=
  fun p h1 hn => (g p h1 (by omega)).trans (h p h1 hn)

/-- A sequence of colors made from a right half; its first `n` colors depend on the first `n` cells. -/
def Causal (f : (Int → Bool) → Nat → Bool) : Prop := ∀ n R S, Agree n R S → ∀ t, t < n → f S t = f R t

/-- Period `P` from tick `T` on. -/
def Beats (f : (Int → Bool) → Nat → Bool) (T P : Nat) (S : Int → Bool) : Prop := ∀ t, T ≤ t → f S (t + P) = f S t

/-- **A trap**: the beginning `R 1, …, R n` forces one period from one tick on, whatever lies beyond. -/
def Trap (f : (Int → Bool) → Nat → Bool) (R : Int → Bool) (n : Nat) : Prop :=
  ∃ T P, 0 < P ∧ ∀ S, Agree n R S → Beats f T P S

/-- **Settled beginnings**: the least family with this rule. A beginning belongs to it if one tick and one period do for all right
halves that have this beginning and no beginning in the family. So traps are settled, then the beginnings that are traps
apart from the right halves in a trap, and so on (possibly through infinitely many levels). -/
def Settled (f : (Int → Bool) → Nat → Bool) (R : Int → Bool) (n : Nat) : Prop :=
  ∀ C : (Int → Bool) → Nat → Prop,
    (∀ R n T P, 0 < P → (∀ S, Agree n R S → (∃ m, C S m) ∨ Beats f T P S) → C R n) → C R n

section
variable {f : (Int → Bool) → Nat → Bool} {R S : Int → Bool} {n m : Nat}

theorem settled_rule {T P : Nat} (hP : 0 < P) (h : ∀ S, Agree n R S → (∃ m, Settled f S m) ∨ Beats f T P S) : Settled f R n :=
  fun C hC => hC R n T P hP fun S hS => (h S hS).imp (fun ⟨m, hm⟩ => ⟨m, hm C hC⟩) id

theorem settled_of_trap (h : Trap f R n) : Settled f R n :=
  let ⟨_, _, hP, h⟩ := h
  settled_rule hP fun S hS => Or.inr (h S hS)

/-- Every settled beginning comes from the rule. -/
theorem Settled.inv (h : Settled f R n) : ∃ T P, 0 < P ∧ ∀ S, Agree n R S → (∃ m, Settled f S m) ∨ Beats f T P S :=
  h (fun R n => ∃ T P, 0 < P ∧ ∀ S, Agree n R S → (∃ m, Settled f S m) ∨ Beats f T P S) fun _ _ T P hP h =>
    ⟨T, P, hP, fun S hS => (h S hS).imp (fun ⟨m, _, _, hQ, g⟩ => ⟨m, settled_rule hQ g⟩) id⟩

theorem Settled.longer (h : Settled f R n) (nm : n ≤ m) (e : Agree n R S) : Settled f S m :=
  let ⟨_, _, hP, h⟩ := h.inv
  settled_rule hP fun Q hQ => h Q (e.trans nm hQ)

/-- Beside a settled beginning the colors repeat. -/
theorem Settled.repeats (h : Settled f R n) : ∀ S, Agree n R S → EventuallyPeriodic (f S) :=
  h (fun R n => ∀ S, Agree n R S → EventuallyPeriodic (f S)) fun _ _ T P hP h S hS =>
    (h S hS).elim (fun ⟨m, hm⟩ => hm S (.refl m S)) fun b => ⟨T, P, hP, b⟩

/-! ## The diagonal -/

/-- A common multiple of `1, …, k`. -/
def mult : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * mult k

theorem mult_pos : ∀ k, 0 < mult k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (mult_pos k)

theorem dvd_mult {P : Nat} (hP : 0 < P) : ∀ k, P ≤ k → P ∣ mult k
  | 0, h => by omega
  | k + 1, h => by
    by_cases e : P = k + 1
    · subst e; exact Nat.dvd_mul_right ..
    · exact Nat.dvd_trans (dvd_mult hP k (by omega)) (Nat.dvd_mul_left ..)

theorem beats_mul {g : Nat → Bool} {T P : Nat} (h : ∀ t, T ≤ t → g (t + P) = g t) : ∀ m t, T ≤ t → g (t + P * m) = g t
  | 0, _, _ => rfl
  | m + 1, t, ht => by rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), beats_mul h m t ht]

/-- **The diagonal construction.** Let `B` be a family of beginnings such that beside each of them no tick and period do: some right
half with this beginning breaks the period later, and all its longer beginnings are in `B`. Then every beginning in `B` has a right
half whose colors never repeat. -/
theorem never_of_family (hf : Causal f) {B : (Int → Bool) → Nat → Prop}
    (go : ∀ R n, B R n → ∀ T P, 0 < P → ∃ S, Agree n R S ∧ (∃ t, T ≤ t ∧ f S (t + P) ≠ f S t) ∧ ∀ m, n ≤ m → B S m)
    (h : B R n) : ∃ S, Agree n R S ∧ ¬ EventuallyPeriodic (f S) ∧ ∀ k, ∃ m Q, k ≤ m ∧ Agree m Q S ∧ B Q m := by
  let St := { q : (Int → Bool) × Nat // B q.1 q.2 }
  have step : ∀ (k : Nat) (a : St), ∃ b : St, Agree a.1.2 a.1.1 b.1.1 ∧ a.1.2 < b.1.2 ∧
      ∃ t, k ≤ t ∧ t + mult k < b.1.2 ∧ f b.1.1 (t + mult k) ≠ f b.1.1 t := by
    rintro k ⟨⟨Q, m⟩, hQ⟩
    obtain ⟨S, hS, ⟨t, ht, ne⟩, long⟩ := go Q m hQ k (mult k) (mult_pos k)
    exact ⟨⟨(S, m + (t + mult k) + 1), long _ (by omega)⟩, hS, by simp only; omega, t, ht, by simp only; omega, ne⟩
  let s : Nat → St := fun k => Nat.rec ⟨(R, n), h⟩ (fun k a => Classical.choose (step k a)) k
  have hs : ∀ k, Agree (s k).1.2 (s k).1.1 (s (k + 1)).1.1 ∧ (s k).1.2 < (s (k + 1)).1.2 ∧
      ∃ t, k ≤ t ∧ t + mult k < (s (k + 1)).1.2 ∧ f (s (k + 1)).1.1 (t + mult k) ≠ f (s (k + 1)).1.1 t :=
    fun k => Classical.choose_spec (step k (s k))
  have up : ∀ d k, (s k).1.2 + d ≤ (s (k + d)).1.2 ∧ Agree (s k).1.2 (s k).1.1 (s (k + d)).1.1 := by
    intro d
    induction d with
    | zero => intro k; exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
    | succ d ih =>
      intro k
      have a := ih k
      have b := hs (k + d)
      exact ⟨by rw [← Nat.add_assoc k d 1]; omega, a.2.trans (by omega) b.1⟩
  let S : Int → Bool := fun p => (s p.toNat).1.1 p
  have lim : ∀ k, Agree (s k).1.2 (s k).1.1 S := by
    intro k p h1 hp
    have size := (up p.toNat 0).1
    rw [Nat.zero_add] at size
    rcases Nat.le_total k p.toNat with l | l
    · obtain ⟨d, hd⟩ := Nat.le.dest l
      show (s p.toNat).1.1 p = _
      rw [← hd]; exact (up d k).2 p h1 hp
    · obtain ⟨d, hd⟩ := Nat.le.dest l
      have := (up d p.toNat).2 p h1 (by omega)
      rw [hd] at this; exact this.symm
  refine ⟨S, lim 0, ?_, fun k => ⟨_, _, ?_, lim k, (s k).2⟩⟩
  · rintro ⟨T, P, hP, per⟩
    obtain ⟨-, -, t, ht, small, ne⟩ := hs (T + P)
    obtain ⟨d, hd⟩ := dvd_mult hP (T + P) (by omega)
    have same := hf _ _ _ (lim (T + P + 1))
    apply ne
    rw [← same _ small, ← same t (by omega), hd]
    exact beats_mul per d t (by omega)
  · have := (up k 0).1
    rw [Nat.zero_add] at this; omega

/-! ## The certificate is complete, and the dichotomy -/

/-- **Above a beginning that is not settled there is a right half whose colors never repeat**, and none of its beginnings is settled. -/
theorem never_of_not_settled (hf : Causal f) (h : ¬ Settled f R n) :
    ∃ S, Agree n R S ∧ ¬ EventuallyPeriodic (f S) ∧ ∀ m, ¬ Settled f S m := by
  obtain ⟨S, a, b, c⟩ := never_of_family hf (B := fun R n => ¬ Settled f R n) (fun R n h T P hP => by
    apply Classical.byContradiction
    intro no
    refine h (settled_rule (T := T) hP fun S hS => ?_)
    apply Classical.byContradiction
    intro both
    refine no ⟨S, hS, ?_, fun m _ hm => both (.inl ⟨m, hm⟩)⟩
    apply Classical.byContradiction
    intro none
    exact both (.inr fun t ht => Classical.byContradiction fun ne => none ⟨t, ht, ne⟩)) h
  exact ⟨S, a, b, fun m hm => let ⟨k, Q, le, e, hQ⟩ := c m
    hQ (hm.longer le (Agree.trans (.refl m S) le e.symm))⟩

/-- **The certificate is complete.** A beginning is settled exactly if the colors repeat for all right halves with this beginning. -/
theorem settled_iff (hf : Causal f) : Settled f R n ↔ ∀ S, Agree n R S → EventuallyPeriodic (f S) :=
  ⟨Settled.repeats, fun h => Classical.byContradiction fun no =>
    let ⟨S, e, ne, _⟩ := never_of_not_settled hf no
    ne (h S e)⟩

/-- **The dichotomy.** Either every beginning can be continued to a trap, or there is a beginning beyond which every longer beginning
can be continued to a right half whose colors never repeat. -/
theorem dichotomy (hf : Causal f) : (∀ R n, ∃ S m, n ≤ m ∧ Agree n R S ∧ Trap f S m) ∨
    ∃ R n, ∀ S m, n ≤ m → Agree n R S → ∃ Q, Agree m S Q ∧ ¬ EventuallyPeriodic (f Q) := by
  by_cases h : ∃ R n, ∀ S m, n ≤ m → Agree n R S → ¬ Trap f S m
  · obtain ⟨R, n, h⟩ := h
    refine .inr ⟨R, n, fun S m nm e => ?_⟩
    obtain ⟨Q, a, b, -⟩ := never_of_family hf (B := fun S m => n ≤ m ∧ Agree n R S) (fun S m hS T P hP => by
      apply Classical.byContradiction
      intro no
      refine h S m hS.1 hS.2 ⟨T, P, hP, fun Q hQ t ht => Classical.byContradiction fun ne => ?_⟩
      exact no ⟨Q, hQ, ⟨t, ht, ne⟩, fun k hk => ⟨by omega, hS.2.trans hS.1 hQ⟩⟩) ⟨nm, e⟩
    exact ⟨Q, a, b⟩
  · refine .inl fun R n => Classical.byContradiction fun no => h ⟨R, n, fun S m nm e t => no ⟨S, m, nm, e, t⟩⟩

/-- The two cases exclude each other. -/
theorem dichotomy_exclusive (h : ∀ R n, ∃ S m, n ≤ m ∧ Agree n R S ∧ Trap f S m) :
    ¬ ∃ R n, ∀ S m, n ≤ m → Agree n R S → ∃ Q, Agree m S Q ∧ ¬ EventuallyPeriodic (f Q) := by
  rintro ⟨R, n, g⟩
  obtain ⟨S, m, nm, e, T, P, hP, t⟩ := h R n
  obtain ⟨Q, hQ, ne⟩ := g S m nm e
  exact ne ⟨T, P, hP, t Q hQ⟩

/-- **If the colors always repeat, then somewhere one period holds whatever lies beyond**, and such a trap continues every beginning. -/
theorem traps_dense (hf : Causal f) (h : ∀ R, EventuallyPeriodic (f R)) (R : Int → Bool) (n : Nat) :
    ∃ S m, n ≤ m ∧ Agree n R S ∧ Trap f S m :=
  (dichotomy hf).elim (fun g => g R n) fun ⟨R, n, g⟩ =>
    let ⟨Q, _, ne⟩ := g R n (Nat.le_refl n) (.refl n R)
    absurd (h Q) ne

/-- **Hearing.** If beyond some beginning every longer beginning still has two continuations that the column can tell apart at some tick,
then beyond it there are right halves whose colors never repeat. No period is mentioned in the hypothesis. -/
theorem never_of_heard (hf : Causal f)
    (hear : ∀ S m, n ≤ m → Agree n R S → ∃ Q Q', Agree m S Q ∧ Agree m S Q' ∧ ∃ t, f Q t ≠ f Q' t) :
    ∃ Q, Agree n R Q ∧ ¬ EventuallyPeriodic (f Q) := by
  obtain ⟨Q, a, b, -⟩ := never_of_family hf (B := fun S m => n ≤ m ∧ Agree n R S) (fun S m hS T P hP => by
    apply Classical.byContradiction
    intro no
    have all : ∀ Q, Agree m S Q → Beats f T P Q := fun Q hQ t ht => Classical.byContradiction fun ne =>
      no ⟨Q, hQ, ⟨t, ht, ne⟩, fun k hk => ⟨by omega, hS.2.trans hS.1 hQ⟩⟩
    obtain ⟨Q, Q', hQ, hQ', t, ne⟩ := hear S (m + T + P + 1) (by omega) hS.2
    have low : ∀ Q, Agree (m + T + P + 1) S Q → Agree m S Q := fun Q h p h1 hp => h p h1 (by omega)
    apply ne
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t < m + T + P + 1
      · rw [hf _ _ _ hQ t small, hf _ _ _ hQ' t small]
      · have a := all Q (low Q hQ) (t - P) (by omega)
        have b := all Q' (low Q' hQ') (t - P) (by omega)
        rw [show t - P + P = t by omega] at a b
        rw [a, b]
        exact Classical.byContradiction fun ne' => ne' (ih (t - P) (by omega) ne'))
    ⟨Nat.le_refl n, .refl n R⟩
  exact ⟨Q, a, b⟩

end

/-! ## Dense traps are not enough -/

theorem squares_never (g : Nat → Bool) (h : ∀ t, g t = true ↔ ∃ k, k * k = t) : ¬ EventuallyPeriodic g := by
  rintro ⟨T, P, hP, per⟩
  have big : T ≤ (T + P) * (T + P) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (T + P) (by omega))
  obtain ⟨k, hk⟩ := (h _).1 ((per _ big).trans ((h _).2 ⟨T + P, rfl⟩))
  rcases Nat.lt_or_ge (T + P) k with l | l
  · have := Nat.mul_le_mul l l
    rw [hk, Nat.succ_mul_succ] at this; omega
  · have := Nat.mul_le_mul l l
    omega

/-- **Traps beyond every beginning do not make everything repeat.** For this causal observation every beginning can be continued to a trap,
yet beside the white right half the colors never repeat. So the first case of `dichotomy` is weaker than `Settled` at the empty beginning. -/
theorem dense_traps_not_enough : ∃ f : (Int → Bool) → Nat → Bool, Causal f ∧
    (∀ R n, ∃ S m, n ≤ m ∧ Agree n R S ∧ Trap f S m) ∧ ∃ R, ¬ EventuallyPeriodic (f R) := by
  classical
  refine ⟨fun S t => decide ((∀ p : Int, 1 ≤ p → p ≤ t + 1 → S p = false) ∧ ∃ k, k * k = t), ?_, ?_, fun _ => false, ?_⟩
  · intro n R S h t ht
    have : (∀ p : Int, 1 ≤ p → p ≤ t + 1 → S p = false) ↔ ∀ p : Int, 1 ≤ p → p ≤ t + 1 → R p = false :=
      ⟨fun a p h1 hp => (h p h1 (by omega)).symm.trans (a p h1 hp), fun a p h1 hp => (h p h1 (by omega)).trans (a p h1 hp)⟩
    simp only [this]
  · intro R n
    refine ⟨fun p => if p = n + 1 then true else R p, n + 1, by omega, fun p _ hp => ite_eq_right (by omega), n + 1, 1, by decide, ?_⟩
    intro S hS t ht
    have black : S (n + 1) = true := (hS (n + 1) (by omega) (by omega)).trans (by simp)
    have no : ∀ u : Nat, n ≤ u → ¬ ∀ p : Int, 1 ≤ p → p ≤ u + 1 → S p = false := fun u hu a => by
      have := a (n + 1) (by omega) (by omega)
      rw [black] at this; cases this
    simp only [no t (by omega), no (t + 1) (by omega), false_and, decide_false]
  · exact squares_never _ fun t => by simp

/-! ## Rule 30 beside a column -/

/-- What the column `c` sees of the right half `R` driven by it: the right neighbor at the white ticks, `true` at the black ones. -/
def seen (c : Nat → Bool) (R : Int → Bool) (t : Nat) : Bool := c t || rh R c t 1

theorem rh_agree {R S : Int → Bool} (c : Nat → Bool) : ∀ (t : Nat) (p : Int), 1 ≤ p → (∀ q, 1 ≤ q → q ≤ p + t → S q = R q) →
    rh S c t p = rh R c t p
  | 0, p, h1, h => h p h1 (by omega)
  | t + 1, p, h1, h => by
    have b := rh_agree c t p h1 fun q a b => h q a (by omega)
    have r := rh_agree c t (p + 1) (by omega) fun q a b => h q a (by omega)
    show rule (if p = 1 then c t else rh S c t (p - 1)) (rh S c t p) (rh S c t (p + 1)) =
      rule (if p = 1 then c t else rh R c t (p - 1)) (rh R c t p) (rh R c t (p + 1))
    rw [b, r]
    by_cases e : p = 1
    · simp [e]
    · have l := rh_agree c t (p - 1) (by omega) fun q a b => h q a (by omega)
      simp [e, l]

theorem causal_seen (c : Nat → Bool) : Causal (seen c) := fun n R S h t ht => by
  unfold seen
  rw [rh_agree c t 1 (by omega) fun q a b => h q a (by omega)]

/-- In a row whose column `0` is `c`, the right half is the one driven by `c`. -/
theorem seen_eq {x : Int → Bool} {c : Nat → Bool} (h : ∀ t, evol x t 0 = c t) (t : Nat) : orCol x 0 t = seen c x t := by
  have e : x = conf x c := unique (fun p hp => ((realize x c).1 p hp).symm) fun t => (h t).trans ((realize x c).2 t).symm
  have one : evol x t 1 = rh x c t 1 := by
    conv => lhs; rw [e]
    rw [evol_conf]; rfl
  show (evol x t 0 || evol x t (0 + 1)) = _
  rw [h t, show (0 : Int) + 1 = 1 from rfl, one]; rfl

/-- If column `0` repeats and what it sees does not, then **no other column repeats**, on either side. -/
theorem only_column {x : Int → Bool} (h0 : EventuallyPeriodic fun t => evol x t 0) (h : ¬ EventuallyPeriodic (orCol x 0)) :
    ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j := by
  have right : ¬ EventuallyPeriodic fun t => evol x t (0 + 1) := fun h1 => by
    obtain ⟨T, P, hP, a, b⟩ := common_period h0 h1
    exact h ⟨T, P, hP, fun t ht => by show (_ || _) = (_ || _); rw [a t ht, b t ht]⟩
  have left : ¬ EventuallyPeriodic fun t => evol x t (0 - 1) := fun h1 => by
    obtain ⟨T, P, hP, a, b⟩ := common_period h0 h1
    refine h ⟨T, P, hP, fun t ht => ?_⟩
    have key : ∀ t, orCol x 0 t = xor (evol x (t + 1) 0) (evol x t (0 - 1)) := fun t => by
      rw [evol_left' x t 0]; cases evol x (t + 1) 0 <;> cases orCol x 0 t <;> rfl
    rw [key, key, show t + P + 1 = t + 1 + P by omega, a (t + 1) (by omega), b t ht]
  have west : ∀ m : Nat, ¬ EventuallyPeriodic fun t => evol x t (0 - 1 - (m : Int)) := by
    intro m
    induction m with
    | zero => simpa using left
    | succ m ih =>
      intro hm
      have := between_periodic (by omega) hm h0
      rw [show (0 : Int) - 1 - ((m + 1 : Nat) : Int) + 1 = 0 - 1 - (m : Int) by omega] at this
      exact ih this
  intro j hj hp
  rcases Int.lt_or_gt_of_ne hj with l | l
  · have := west (-j - 1).toNat
    rw [show (0 : Int) - 1 - (((-j - 1).toNat : Nat) : Int) = j by omega] at this
    exact this hp
  · by_cases e : j = 0 + 1
    · rw [e] at hp; exact right hp
    · exact right (between_periodic (by omega) h0 hp)

/-! ## The reach of the mechanism -/

/-- The mechanism works for the column `c`: whatever the right half, what `c` sees of it repeats. -/
def RightHalfForces (c : Nat → Bool) : Prop := ∀ R, EventuallyPeriodic (seen c R)

/-- **The mechanism works exactly if the empty beginning is settled.** -/
theorem forces_iff_settled (c : Nat → Bool) (R : Int → Bool) : RightHalfForces c ↔ Settled (seen c) R 0 := by
  rw [settled_iff (causal_seen c)]
  exact ⟨fun h S _ => h S, fun h S => h S fun p _ _ => by omega⟩

theorem evol_move (x : Int → Bool) (T : Nat) (i : Int) (t : Nat) (p : Int) :
    evol (shiftConfig (evol x T) i) t p = evol x (T + t) (p + i) := by
  rw [evol_shiftConfig, Rule30FiniteRoots.evol_add]

/-- **What the mechanism gives**: then no column of a row with a leftmost black cell is equal to `c` from some tick on. -/
theorem excluded {c : Nat → Bool} (hc : EventuallyPeriodic c) (h : RightHalfForces c) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T : Nat) : ¬ ∀ t, evol x (T + t) i = c t := by
  intro e
  let y : Int → Bool := shiftConfig (evol x T) i
  have hy : ∀ t, evol y t 0 = c t := fun t => by rw [evol_move, Int.zero_add, e]
  have back : ∀ g : Nat → Bool, (EventuallyPeriodic fun t => g (T + t)) → EventuallyPeriodic g := by
    rintro g ⟨U, P, hP, per⟩
    refine ⟨T + U, P, hP, fun t ht => ?_⟩
    have := per (t - T) (by omega)
    simpa only [show T + (t - T + P) = t + P by omega, show T + (t - T) = t by omega] using this
  refine orCol_not_eventuallyPeriodic hlo hzero i (back _ (by simpa only [e] using hc)) (back _ ?_)
  have := h y
  have same : ∀ t, seen c y t = orCol x i (T + t) := fun t => by
    rw [← seen_eq hy]
    show (evol y t 0 || evol y t (0 + 1)) = (evol x (T + t) i || evol x (T + t) (i + 1))
    rw [evol_move, evol_move, Int.zero_add, show (0 : Int) + 1 + i = i + 1 by omega]
  obtain ⟨U, P, hP, per⟩ := this
  exact ⟨U, P, hP, fun t ht => by show orCol x i (T + (t + P)) = orCol x i (T + t); rw [← same, ← same]; exact per t ht⟩

/-- **The fake world.** If the beginning `R 1, …, R n` beside the repeating column `c` is not settled, there is a row of Rule 30 with this
beginning whose column `0` is `c` from the first tick, while **no other column ever repeats**. -/
theorem fake_row {c : Nat → Bool} (hc : EventuallyPeriodic c) {R : Int → Bool} {n : Nat} (h : ¬ Settled (seen c) R n) :
    ∃ x : Int → Bool, Agree n R x ∧ (∀ t, evol x t 0 = c t) ∧ ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j := by
  obtain ⟨S, e, ne, -⟩ := never_of_not_settled (causal_seen c) h
  have real := realize S c
  refine ⟨conf S c, fun p h1 hp => (real.1 p h1).trans (e p h1 hp), real.2, only_column (by simpa only [real.2] using hc) fun per => ne ?_⟩
  obtain ⟨T, P, hP, per⟩ := per
  refine ⟨T, P, hP, fun t ht => ?_⟩
  have same : ∀ t, seen c S t = orCol (conf S c) 0 t := fun t => by
    rw [seen_eq real.2]
    unfold seen
    rw [rh_agree c t 1 (by omega) fun q a _ => real.1 q a]
  rw [same, same]; exact per t ht

/-- **The reach of the mechanism.** For a repeating column `c` exactly one of two things holds: what `c` sees of its right half always
repeats, or some row of Rule 30 has column `0` equal to `c` and no other column that ever repeats. -/
theorem reach {c : Nat → Bool} (hc : EventuallyPeriodic c) : ¬ RightHalfForces c ↔
    ∃ x : Int → Bool, (∀ t, evol x t 0 = c t) ∧ ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j := by
  constructor
  · intro h
    rw [forces_iff_settled c fun _ => false] at h
    obtain ⟨x, -, a, b⟩ := fake_row hc h
    exact ⟨x, a, b⟩
  · rintro ⟨x, h0, h⟩ all
    obtain ⟨T, P, hP, per⟩ := all x
    obtain ⟨U, Q, hQ, a, b⟩ := common_period hc ⟨T, P, hP, per⟩
    refine h (0 - 1) (by decide) ⟨U, Q, hQ, fun t ht => ?_⟩
    show evol x (t + Q) (0 - 1) = evol x t (0 - 1)
    rw [evol_left' x _ 0, evol_left' x _ 0, h0, h0, seen_eq h0, seen_eq h0, show t + Q + 1 = t + 1 + Q by omega, a (t + 1) (by omega),
      b t ht]

/-- **What would be enough for one word.** If beyond one beginning every longer beginning has two continuations that the column `c` can tell
apart at some tick, then `c` stands in a row of Rule 30 beside which no other column ever repeats. -/
theorem fake_row_of_heard {c : Nat → Bool} (hc : EventuallyPeriodic c) {R : Int → Bool} {n : Nat}
    (hear : ∀ S m, n ≤ m → Agree n R S → ∃ Q Q', Agree m S Q ∧ Agree m S Q' ∧ ∃ t, seen c Q t ≠ seen c Q' t) :
    ∃ x : Int → Bool, Agree n R x ∧ (∀ t, evol x t 0 = c t) ∧ ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j :=
  let ⟨Q, e, ne⟩ := never_of_heard (causal_seen c) hear
  fake_row hc fun h => ne (h.repeats Q e)

/-- **Jen's theorem as a black box.** Take as the only facts: the row obeys Rule 30 on the whole line, its column `0` is `c`, and no two of its
columns repeat. They contradict each other exactly if the right half alone forces what `c` sees to repeat. For every other repeating column
all three hold in one row, so an exclusion must use more, for example the left edge or a finite right side. -/
theorem jen_alone {c : Nat → Bool} (hc : EventuallyPeriodic c) : RightHalfForces c ↔
    ¬ ∃ x : Int → Bool, (∀ t, evol x t 0 = c t) ∧
      ∀ j k, j ≠ k → ¬ ((EventuallyPeriodic fun t => evol x t j) ∧ EventuallyPeriodic fun t => evol x t k) := by
  constructor
  · rintro all ⟨x, h0, h⟩
    refine (reach hc).2 ⟨x, h0, fun j hj hp => h j 0 hj ⟨hp, by simpa only [h0] using hc⟩⟩ all
  · intro no
    apply Classical.byContradiction
    intro h
    obtain ⟨x, h0, h⟩ := (reach hc).1 h
    refine no ⟨x, h0, fun j k ne hp => ?_⟩
    by_cases e : j = 0
    · exact h k (by omega) hp.2
    · exact h j e hp.1

/-! ## Rule 90: the column always hears -/

/-- The right half driven by the column `c` under Rule 90 (`x' i = x (i - 1) + x (i + 1)`), which has the same exclusive-or on its left side. -/
def rh90 (R : Int → Bool) (c : Nat → Bool) : Nat → Int → Bool
  | 0, p => R p
  | t + 1, p => xor (if p = 1 then c t else rh90 R c t (p - 1)) (rh90 R c t (p + 1))

theorem rh90_agree {R S : Int → Bool} (c : Nat → Bool) : ∀ (t : Nat) (p : Int), 1 ≤ p → (∀ q, 1 ≤ q → q ≤ p + t → S q = R q) →
    rh90 S c t p = rh90 R c t p
  | 0, p, h1, h => h p h1 (by omega)
  | t + 1, p, h1, h => by
    have r := rh90_agree c t (p + 1) (by omega) fun q a b => h q a (by omega)
    show xor (if p = 1 then c t else rh90 S c t (p - 1)) (rh90 S c t (p + 1)) =
      xor (if p = 1 then c t else rh90 R c t (p - 1)) (rh90 R c t (p + 1))
    rw [r]
    by_cases e : p = 1
    · simp [e]
    · have l := rh90_agree c t (p - 1) (by omega) fun q a b => h q a (by omega)
      simp [e, l]

/-- Under Rule 90 the farthest cell of the cone is always heard. -/
theorem rh90_flip {R S : Int → Bool} (c : Nat → Bool) : ∀ (t : Nat) (p : Int), 1 ≤ p → (∀ q, 1 ≤ q → q < p + t → S q = R q) →
    S (p + t) ≠ R (p + t) → rh90 S c t p ≠ rh90 R c t p
  | 0, p, _, _, ne => by simpa [rh90] using ne
  | t + 1, p, h1, h, ne => by
    have r := rh90_flip c t (p + 1) (by omega) (fun q a b => h q a (by omega))
      (by rw [show p + 1 + (t : Int) = p + ((t + 1 : Nat) : Int) by omega]; exact ne)
    have l : (if p = 1 then c t else rh90 S c t (p - 1)) = (if p = 1 then c t else rh90 R c t (p - 1)) := by
      by_cases e : p = 1
      · simp [e]
      · have := rh90_agree c t (p - 1) (by omega) fun q a b => h q a (by omega)
        simp [e, this]
    show xor (if p = 1 then c t else rh90 S c t (p - 1)) (rh90 S c t (p + 1)) ≠
      xor (if p = 1 then c t else rh90 R c t (p - 1)) (rh90 R c t (p + 1))
    rw [l]
    exact fun e => r (Bool.xor_right_inj.1 e)

/-- **Under Rule 90 the mechanism works for no column** with white ticks arbitrarily late: beyond every beginning some neighbor, read at the
white ticks, never repeats. So the exclusions by the right half must use the `or` of Rule 30; the exclusive-or on the left is not enough. -/
theorem ninety_never {c : Nat → Bool} (white : ∀ T, ∃ t, T ≤ t ∧ c t = false) (R : Int → Bool) (n : Nat) :
    ∃ Q, Agree n R Q ∧ ¬ EventuallyPeriodic fun t => c t || rh90 Q c t 1 := by
  refine never_of_heard (f := fun Q t => c t || rh90 Q c t 1) (fun m R S h t ht => ?_) fun S m _ _ => ?_
  · show (c t || rh90 S c t 1) = (c t || rh90 R c t 1)
    rw [rh90_agree c t 1 (by omega) fun q a b => h q a (by omega)]
  · obtain ⟨t, ht, ct⟩ := white m
    refine ⟨S, fun p => if p = t + 1 then !S p else S p, .refl m S, fun p _ hp => ite_eq_right (by omega), t, ?_⟩
    simp only [ct, Bool.false_or]
    refine (rh90_flip c t 1 (by omega) (fun q _ hq => ite_eq_right (by omega)) ?_).symm
    simp [Int.add_comm 1 (t : Int)]

end Ruliology.CellularAutomata.Rule30RightHalfReach
