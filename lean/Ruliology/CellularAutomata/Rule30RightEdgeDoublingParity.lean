module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Right-edge doubling parity criterion and third-doubling veto in Rule 30

Consider any three binary sequences `v, u, w : Nat → Bool` coupled by the Rule 30 right-edge
recurrence `w (t + 1) = w t ^^ (u t || v t)`. When `v` is `H`-periodic and `u` is `H`-anti-periodic
(`u (t + H) = !u t`), the XOR parity of `u || v` over a full `2 * H` block reduces identically to
the zero-count parity of `v` over `H` ticks (`forcing_parity`), so shifting `w` by `2 * H` flips
`w` if and only if `v` has an odd number of white cells per `H`-block (`next_shift`,
`doubles_iff_odd`).

If `v` is itself `H`-anti-periodic with `H` even and `u` is `(2 * H)`-anti-periodic, then `v`
has even zero-count parity over `2 * H`, forcing `w` to be `(4 * H)`-periodic (`no_third_doubling`):
two consecutive period doublings starting from an even half-period cannot be followed by a third.

Specializing to the single-seed Rule 30 right-edge rays `ray j t = evol seed t (t - j)`
(`ray_step`) yields the exact right-edge doubling criterion (`genuine_doubles_iff_odd`) and
third-doubling veto (`genuine_no_third`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightEdgeDoublingParity

open Ruliology.CellularAutomata.Rule30Realization (evol seed)
open Ruliology.CellularAutomata.Rule30Jen (rule)

/-- `f` is periodic with period `H`. -/
def Period (H : Nat) (f : Nat → Bool) : Prop := ∀ t, f (t + H) = f t

/-- `f` is anti-periodic with half-period `H`. -/
def AntiPeriod (H : Nat) (f : Nat → Bool) : Prop := ∀ t, f (t + H) = !f t

/-- Cumulative XOR parity of `f 0, …, f (n - 1)`. -/
def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => parity f n ^^ f n

private theorem parity_congr (f g : Nat → Bool) (n : Nat) (eq : ∀ t < n, f t = g t) :
    parity f n = parity g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity, parity, ih (fun t fit => eq t (by omega)), eq n (by omega)]

private theorem parity_add (f : Nat → Bool) (a b : Nat) :
    parity f (a + b) = (parity f a ^^ parity (fun t => f (a + t)) b) := by
  induction b with
  | zero => simp [parity]
  | succ b ih =>
    change (parity f (a + b) ^^ f (a + b)) =
      (parity f a ^^ (parity (fun t => f (a + t)) b ^^ f (a + b)))
    rw [ih, Bool.xor_assoc]

private theorem parity_merge (f g : Nat → Bool) (n : Nat) :
    (parity f n ^^ parity g n) = parity (fun t => f t ^^ g t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity, ← ih]
    cases parity f n <;> cases parity g n <;> cases f n <;> cases g n <;> rfl

private theorem parity_true (n : Nat) : parity (fun _ => true) n = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity, ih]
    by_cases odd : n % 2 = 1
    · simp [odd, show (n + 1) % 2 ≠ 1 by omega]
    · simp [odd, show (n + 1) % 2 = 1 by omega]

private theorem period_of_anti {f : Nat → Bool} {H : Nat} (h : AntiPeriod H f) :
    Period (2 * H) f := by
  intro t
  rw [show t + 2 * H = t + H + H by omega, h, h, Bool.not_not]

private theorem step_sum (x g : Nat → Bool) (step : ∀ t, x (t + 1) = (x t ^^ g t))
    (t m : Nat) : x (t + m) = (x t ^^ parity (fun s => g (t + s)) m) := by
  induction m with
  | zero => simp [parity]
  | succ m ih =>
    rw [show t + (m + 1) = (t + m) + 1 by omega, step, ih, parity, Bool.xor_assoc]

private theorem shift_parity {g : Nat → Bool} {P : Nat} (periodic : Period P g) (t : Nat) :
    parity (fun s => g (t + s)) P = parity g P := by
  have same := parity_congr (fun s => g (P + s)) g t (by
    intro s _
    rw [Nat.add_comm, periodic])
  have left := parity_add g t P
  have right := parity_add g P t
  rw [same, Nat.add_comm P t, left] at right
  cases a : parity g t <;> cases b : parity g P <;> simp_all

/-- Paired-half OR-forcing parity identity: when `u` is `H`-anti-periodic and `v` is `H`-periodic,
the XOR parity of `u || v` over `2 * H` ticks equals the zero-count parity of `v` over `H` ticks. -/
theorem forcing_parity {u v : Nat → Bool} {H : Nat}
    (anti : AntiPeriod H u) (periodic : Period H v) :
    parity (fun t => u t || v t) (2 * H) = parity (fun t => !v t) H := by
  rw [show 2 * H = H + H by omega, parity_add, parity_merge]
  apply parity_congr
  intro t _
  rw [show H + t = t + H by omega, anti t, periodic t]
  cases u t <;> cases v t <;> rfl

/-- After a doubling, the parity of the zeros in the earlier column determines whether the next
column repeats or flips after `2 * H` ticks. -/
theorem next_shift {u v w : Nat → Bool} {H : Nat}
    (anti : AntiPeriod H u) (periodic : Period H v)
    (step : ∀ t, w (t + 1) = (w t ^^ (u t || v t))) :
    ∀ t, w (t + 2 * H) = (w t ^^ parity (fun s => !v s) H) := by
  intro t
  have vu : Period (2 * H) v := by
    intro s
    rw [show s + 2 * H = s + H + H by omega, periodic, periodic]
  have g : Period (2 * H) (fun s => u s || v s) := by
    intro s
    simp only [period_of_anti anti s, vu s]
  rw [step_sum w (fun s => u s || v s) step, shift_parity g, forcing_parity anti periodic]

/-- Exact doubling parity criterion: `w` is `(2 * H)`-anti-periodic if and only if the earlier
`H`-periodic column `v` has an odd number of zeros per `H`-block. -/
theorem doubles_iff_odd {u v w : Nat → Bool} {H : Nat}
    (anti : AntiPeriod H u) (periodic : Period H v)
    (step : ∀ t, w (t + 1) = (w t ^^ (u t || v t))) :
    AntiPeriod (2 * H) w ↔ parity (fun s => !v s) H = true := by
  have shift := next_shift anti periodic step
  constructor
  · intro h
    have test := (shift 0).symm.trans (h 0)
    cases bit : w 0 <;> simpa [bit] using test
  · intro h t
    rw [shift, h]
    cases w t <;> rfl

private theorem anti_zero_parity {v : Nat → Bool} {H : Nat} (anti : AntiPeriod H v) :
    parity (fun s => !v s) (2 * H) = decide (H % 2 = 1) := by
  rw [show 2 * H = H + H by omega, parity_add, parity_merge, ← parity_true]
  apply parity_congr
  intro t _
  rw [show H + t = t + H by omega, anti t]
  cases v t <;> rfl

/-- Third-doubling veto: if the preceding two columns are anti-periodic at `H` and `2 * H` with
`H` even, the next column is periodic at `4 * H`. -/
theorem no_third_doubling {u v w : Nat → Bool} {H : Nat} (even : H % 2 = 0)
    (first : AntiPeriod H v) (second : AntiPeriod (2 * H) u)
    (step : ∀ t, w (t + 1) = (w t ^^ (u t || v t))) : Period (4 * H) w := by
  intro t
  have exactShift := next_shift second (period_of_anti first) step t
  rw [anti_zero_parity first, even] at exactShift
  simpa only [show 2 * (2 * H) = 4 * H by omega, show decide ((0 : Nat) = 1) = false by decide,
    Bool.xor_false] using exactShift

/-- Single-seed right-edge ray at offset `j`: `ray j t = evol seed t (t - j)`. -/
def ray (j : Int) (t : Nat) : Bool := evol seed t ((t : Int) - j)

/-- Exact Rule 30 recurrence along right-edge rays. -/
theorem ray_step (j : Int) (t : Nat) :
    ray j (t + 1) = (ray j t ^^ (ray (j - 1) t || ray (j - 2) t)) := by
  unfold ray
  rw [evol, rule]
  rw [show (↑(t + 1) : Int) - j - 1 = (t : Int) - j by omega,
    show (↑(t + 1) : Int) - j + 1 = (t : Int) - (j - 2) by omega,
    show (↑(t + 1) : Int) - j = (t : Int) - (j - 1) by omega]

/-- Exact doubling parity criterion on single-seed Rule 30 right-edge rays. -/
theorem genuine_doubles_iff_odd (j : Int) {H : Nat}
    (anti : AntiPeriod H (ray j)) (periodic : Period H (ray (j - 1))) :
    AntiPeriod (2 * H) (ray (j + 1)) ↔ parity (fun t => !ray (j - 1) t) H = true := by
  apply doubles_iff_odd anti periodic
  intro t
  simpa only [show j + 1 - 1 = j by omega, show j + 1 - 2 = j - 1 by omega] using ray_step (j + 1) t

/-- Third-doubling veto on single-seed Rule 30 right-edge rays: if `H` is even and rays `j - 1`
and `j` are anti-periodic at `H` and `2 * H`, then ray `j + 1` is `(4 * H)`-periodic. -/
theorem genuine_no_third (j : Int) {H : Nat} (even : H % 2 = 0)
    (first : AntiPeriod H (ray (j - 1))) (second : AntiPeriod (2 * H) (ray j)) :
    Period (4 * H) (ray (j + 1)) := by
  apply no_third_doubling even first second
  intro t
  simpa only [show j + 1 - 1 = j by omega, show j + 1 - 2 = j - 1 by omega] using ray_step (j + 1) t

end Ruliology.CellularAutomata.Rule30RightEdgeDoublingParity
