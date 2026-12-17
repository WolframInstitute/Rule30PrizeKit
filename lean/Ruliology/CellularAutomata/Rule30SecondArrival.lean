module

public import Ruliology.CellularAutomata.Rule30CoincidentForks

/-!
# Second arrival of an eastern difference

The branch analysis of *Monotone Branch Rigidity in Conditional Cellular Automata*
(https://doi.org/10.5281/zenodo.22747654) is applied to
the Boolean difference of two Rule 30 histories. In contrast with
Rule30CoincidentForks.east_earliest_arrival_diff_iff, the state carries both
the leading discrepancy and the one cell behind it. The final theorem gives
a test on two rows of the singleton orbit for a one-tick-delayed center
difference after the leading signal has died.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SecondArrival
open Rule30Jen Rule30CoincidentForks

/-- Boolean difference at one space-time site. -/
def err (u v : Nat → Int → Bool) (t : Nat) (x : Int) : Bool := u t x ^^ v t x

/-- Leading discrepancy, at the westernmost possible propagation position. -/
def alpha (u v : Nat → Int → Bool) (d t : Nat) : Bool := err u v t ((d : Int) - t)

/-- Discrepancy one site behind the leading position. -/
def beta (u v : Nat → Int → Bool) (d t : Nat) : Bool := err u v t ((d : Int) - t + 1)

/-- Two Rule 30 histories initially agreeing on an interval agree inside its
shrinking cone. -/
theorem agree_shrinking_interval {u v : Nat → Int → Bool} (hu : IsR30 u) (hv : IsR30 v)
    (lo hi : Int) (rows : ∀ x, lo ≤ x → x < hi → u 0 x = v 0 x) :
    ∀ (t : Nat) (x : Int), lo + t ≤ x → x < hi - t → u t x = v t x := by
  intro t
  induction t with
  | zero => intro x xl xh; exact rows x (by omega) (by omega)
  | succ t ih =>
    intro x xl xh
    rw [hu t x, hv t x, ih (x-1) (by omega) (by omega),
      ih x (by omega) (by omega), ih (x+1) (by omega) (by omega)]

/-- An initially agreeing collar on the left allows only the leading and first
    slower discrepancies from the right to affect the first two arrivals. -/
theorem two_arrival_recurrences {u v : Nat → Int → Bool} (hu : IsR30 u) (hv : IsR30 v)
    (d : Nat)
    (rows : ∀ x : Int, -(d : Int)-1 ≤ x → x < d → u 0 x = v 0 x) :
    (∀ t < d, alpha u v d (t+1) =
      (alpha u v d t && !u t ((d : Int)-t-1))) ∧
    (∀ t ≤ d, beta u v d (t+1) =
      ((alpha u v d t && !u t ((d : Int)-t+1)) ^^
       (beta u v d t && !u t ((d : Int)-t)) ^^
       (alpha u v d t && beta u v d t))) := by
  have agree := agree_shrinking_interval hu hv (-(d : Int)-1) d rows
  constructor
  · intro t ht
    let x : Int := (d : Int)-t-1
    have X : (d : Int) - (↑(t+1) : Int) = x := by dsimp [x]; omega
    have Y : (d : Int)-t = x+1 := by dsimp [x]; omega
    have e₁ := agree t (x-1) (by dsimp [x]; omega) (by dsimp [x]; omega)
    have e₂ := agree t x (by dsimp [x]; omega) (by dsimp [x]; omega)
    simp only [alpha, err, X, Y, show x + 1 - 1 = x by omega, hu t x, hv t x, ← e₁, ← e₂]
    cases u t (x-1) <;> cases u t x <;> cases u t (x+1) <;>
      cases v t (x+1) <;> rfl
  · intro t ht
    let x : Int := (d : Int)-t
    have X : (d : Int) - (↑(t+1) : Int)+1 = x := by dsimp [x]; omega
    have e := agree t (x-1) (by dsimp [x]; omega) (by dsimp [x]; omega)
    simp only [alpha, beta, err, X, ← show x = (d : Int)-t by rfl,
      hu t x, hv t x, ← e]
    cases u t (x-1) <;> cases u t x <;> cases v t x <;>
      cases u t (x+1) <;> cases v t (x+1) <;> rfl

/-- The leading site reaches the center at tick d. -/
theorem earliest_at_center (u v : Nat → Int → Bool) (d : Nat) :
    alpha u v d d = (u d 0 ^^ v d 0) := by
  simp [alpha, err]

/-- The second site reaches the center at tick d+1. -/
theorem second_at_center (u v : Nat → Int → Bool) (d : Nat) :
    beta u v d (d+1) = (u (d+1) 0 ^^ v (d+1) 0) := by
  simp only [beta, err, show (d : Int) - (↑(d+1):Int)+1 = 0 by omega]

/-- Once the leader is stopped, the second signal reaches the center exactly
    when it was already present and all remaining gates are white. -/
theorem late_gate_of_dead_leader {u v : Nat → Int → Bool} (hu : IsR30 u) (hv : IsR30 v)
    (d s : Nat) (hs : s ≤ d+1)
    (rows : ∀ x : Int, -(d : Int)-1 ≤ x → x < d → u 0 x = v 0 x)
    (dead : alpha u v d s = false) :
    beta u v d (d+1) = true ↔
      beta u v d s = true ∧ ∀ t, s ≤ t → t ≤ d → u t ((d : Int)-t) = false := by
  obtain ⟨stepA, stepB⟩ := two_arrival_recurrences hu hv d rows
  have van (n : Nat) (hn : s + n ≤ d) : alpha u v d (s+n) = false := by
    induction n with
    | zero => simpa using dead
    | succ n ih =>
      rw [show s + (n+1) = (s+n)+1 by omega, stepA _ (by omega), ih (by omega)]
      rfl
  have obs (n : Nat) (hn : s + n ≤ d+1) :
      beta u v d (s+n) = true ↔
        beta u v d s = true ∧ ∀ t, s ≤ t → t < s+n → u t ((d : Int)-t) = false := by
    induction n with
    | zero =>
      simp only [Nat.add_zero, iff_self_and]
      intro _ t h₁ h₂
      omega
    | succ n ih =>
      rw [show s + (n+1) = (s+n)+1 by omega, stepB _ (by omega), van _ (by omega)]
      simp only [Bool.false_and, Bool.false_xor, Bool.xor_false, Bool.and_eq_true,
        Bool.not_eq_true', ih (by omega)]
      constructor
      · rintro ⟨⟨base, prev⟩, last⟩
        refine ⟨base, fun t ht ht' => ?_⟩
        by_cases H : t < s+n
        · exact prev t ht H
        · have e : t = s+n := by omega
          subst t
          exact last
      · rintro ⟨base, all⟩
        exact ⟨⟨base, fun t ht ht' => all t ht (by omega)⟩, all _ (by omega) (by omega)⟩
  have e : s + (d+1-s) = d+1 := by omega
  have h := obs (d+1-s) (by omega)
  rw [e] at h
  constructor
  · intro h'
    exact ⟨(h.mp h').1, fun t ht hd => (h.mp h').2 t ht (by omega)⟩
  · rintro ⟨h', g⟩
    exact h.mpr ⟨h', fun t ht hd => g t ht (by omega)⟩

/-- Exact test for a one-tick-delayed center difference between singleton rows
    once the leading discrepancy has died. -/
theorem singleton_delayed_arrival (a b d s : Nat) (hs : s ≤ d+1)
    (rows : ∀ x : Int, -(d : Int)-1 ≤ x → x < d → cell a x = cell b x)
    (dead : cell (a+s) ((d:Int)-s) = cell (b+s) ((d:Int)-s)) :
    cell (a+(d+1)) 0 ≠ cell (b+(d+1)) 0 ↔
      cell (a+s) ((d:Int)-s+1) ≠ cell (b+s) ((d:Int)-s+1) ∧
        ∀ t, s ≤ t → t ≤ d → cell (a+t) ((d:Int)-t) = false := by
  let u := fun t x => cell (a+t) x
  let v := fun t x => cell (b+t) x
  have h := late_gate_of_dead_leader (singleton_shift_isR30 a) (singleton_shift_isR30 b)
    d s hs (by simpa [u,v] using rows) (by simp [alpha, err, dead])
  rw [second_at_center] at h
  have xorTrue (x y : Bool) : (x ^^ y) = true ↔ x ≠ y := by cases x <;> cases y <;> decide
  simpa only [beta, err, xorTrue] using h

end Ruliology.CellularAutomata.Rule30SecondArrival
