module

public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Certificates.NegabinaryNine
public import Ruliology.CellularAutomata.Rule30Certificates.NegabinaryDecoder

/-!
# Rule 30 in base −2 is tripling corrected at isolated white cells

Start Rule 30 from one black cell. `Signed.X t` reads the row at tick `t` from its right edge, the cell at depth
`j` with weight `(−2)^j`; `Signed.B t` is the same reading of the left ends of the row's horizontal `101` words.

* `negabinary_tick`: `X (t+1) = 3 * X t - 2 * B t` at every tick. In this base one step of Rule 30 is
  multiplication by three, corrected only at isolated white cells: the coefficient `2 + z` of the adjacent black
  pairs in the general place-value identity vanishes at `z = −2`. The proof gives each shared edge of the row a
  small term (`Signed.local_balance`); the two copies of each edge cancel and white padding removes the ends.
* `negabinary_jump`: `X (t+h) = 3^h * X t - 2 * Signed.corrections t h`, the later `B` weighted by powers of three.
* `negabinary_first_miss`: for `h = (2q+1) * 2^(r+3)` the difference `X (t+h) - 3^h * X t` is `2^(r+5)` times an
  odd integer, at every starting tick: pure tripling first fails at digit `v₂(h) + 2`, the units digit being
  digit zero. The first `r+6` places of the row return with period `2^(r+3)` by `Rule30RightPeriods`, and
  `3^h - 1` has exactly `v₂(h) + 2` factors of two.
* `hole_every_nine`: every nine consecutive sites hold the centre of a horizontal `101` arbitrarily late. On an
  eleven-cell strip with arbitrary exterior, a step that avoids `101` on both rows lowers an integer rank or keeps
  it and lets the first ten cells force their next values (`Nine.verified`, a kernel check over the 8192 inputs).
  Permanent avoidance would make two adjacent columns periodic, against `Rule30Jen`.
* `aperiodic_101_in_thirteen`: among any thirteen consecutive columns, the `101` indicator of at least one is not
  eventually periodic in time. Six consecutive `101` records of the thirteen interior sites of a fifteen-cell
  window, with its next terminal state (the first fourteen cells and the OR of the last two), determine the
  terminal state one tick earlier (`Pulse.decoder`). Four bit-sliced checks prove `Pulse.base`.
  Each cell of all 32,768 terminal rows sits in one integer, and lemmas read one bit of it back as the statement
  for one row. If all thirteen streams were eventually periodic, a repeated sampled state and the decoder would
  give two adjacent periodic columns, against `Rule30Jen`.

Neither band result singles out a particular column, the centre included.
-/

@[expose] public section

/-! Signed weights for a whole row, right edge first. No infinite sums.
The final theorem identifies the exact first discrepant digit at any
starting time for a jump divisible by eight. -/
namespace Ruliology.CellularAutomata.Rule30NegabinaryTripling.Signed
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods

def bit (a : Bool) : Int := if a then 1 else 0
def hole (a b c : Bool) := a && !b && c
def flux (a b : Bool) := bit a - bit b + bit a * bit b

theorem local_balance (a b c : Bool) :
    bit (rule a b c) = 3 * bit a - 2 * bit (hole a b c)
      + (-2) * flux a b - flux b c := by
  cases a <;> cases b <;> cases c <;> decide

def prev (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | j+1 => a j
def child (a : Nat → Bool) (j : Nat) := rule (a j) (prev a j) (prev (prev a) j)
def mark (a : Nat → Bool) (j : Nat) := hole (a j) (prev a j) (prev (prev a) j)
def read (a : Nat → Bool) : Nat → Int
  | 0 => 0
  | j+1 => read a j + (-2)^j * bit (a j)

theorem partial_sum (a : Nat → Bool) (n : Nat) :
    read (child a) n = 3 * read a n - 2 * read (mark a) n +
      (-2)^n * flux (prev a n) (prev (prev a) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [read, read, read, ih, child, local_balance, mark, Int.pow_succ,
        prev, prev]
    grind

theorem finite_tick (a : Nat → Bool) (n : Nat) (h : a n = false) (g : a (n+1) = false) :
    read (child a) (n+2) = 3 * read a (n+2) - 2 * read (mark a) (n+2) := by
  rw [partial_sum]
  simp [prev, h, g, flux, bit]

def row (t j : Nat) := R j t
def X (t : Nat) := read (row t) (2*t+1)
def B (t : Nat) := read (mark (row t)) (2*t+1)

theorem next (t : Nat) : row (t+1) = child (row t) := by
  funext j
  match j with
  | 0 => simp [row, child, prev, R_zero, rule]
  | 1 => simp [row, child, prev, R_zero, rule, R_one_succ]
  | j+2 => exact R_step j t

theorem pad (a : Nat → Bool) (m n : Nat) (h : m ≤ n) (g : ∀ i, m ≤ i → a i = false) :
    read a n = read a m := by
  induction n with
  | zero => rw [show m = 0 by omega]
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]
    · rw [read, g n (by omega), ih (by omega)]
      simp [bit]

theorem tick (t : Nat) : X (t+1) = 3 * X t - 2 * B t := by
  have h (i : Nat) (hi : 2*t+1 ≤ i) : row t i = false := R_lt (by omega)
  have g (i : Nat) (hi : 2*t+1 ≤ i) : mark (row t) i = false := by
    simp [mark, hole, h i hi]
  unfold X B
  rw [next, show 2*(t+1)+1 = 2*t+1+2 by omega,
      finite_tick _ _ (h _ (by omega)) (h _ (by omega)),
      pad _ _ _ (by omega) h, pad _ _ _ (by omega) g]

def corrections (t : Nat) : Nat → Int
  | 0 => 0
  | h+1 => 3 * corrections t h + B (t+h)

theorem jump (t h : Nat) : X (t+h) = 3^h * X t - 2 * corrections t h := by
  induction h with
  | zero => simp [corrections]
  | succ h ih =>
    rw [← Nat.add_assoc, tick, ih, corrections, Int.pow_succ]
    grind


/-- Higher digits contribute a multiple of 2^m. -/
theorem suffix (a : Nat → Bool) (m n : Nat) (lo : m ≤ n) :
    ∃ z : Int, read a n = read a m + 2^m * z := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [show m = 0 by omega]; simp
  | succ n ih =>
    by_cases e : m = n+1
    · exact ⟨0, by simp [e]⟩
    obtain ⟨z,h⟩ := ih (by omega)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    refine ⟨z + (-1)^n * 2^k * bit (a n), ?_⟩
    have he : (-2:Int)^n = (-1)^n * (2^m * 2^k) := by
      rw [← Int.pow_add, ← hk, ← Int.mul_pow]; rfl
    rw [read, h, he]
    grind

theorem prefix_whole (t n : Nat) : ∃ z : Int, X t = read (row t) n + 2^n * z := by
  by_cases h : n ≤ 2*t+1
  · exact suffix _ _ _ h
  exact ⟨0, by rw [pad (row t) (2*t+1) n (by omega)
                 (fun _ hi => R_lt (by omega))]; simp [X]⟩

theorem odd_row (t : Nat) : ∃ z : Int, X t = 1 + 2 * z := by
  obtain ⟨z,h⟩ := prefix_whole t 1
  exact ⟨z, by simpa [read, row, R_zero, bit] using h⟩

theorem base_period : Per 5 (2^3) := by
  rw [per_iff_gap]
  intro i hi hi'
  rw [R_eq_row i (2 ^ 3) 8 (by decide) (by omega)]
  have hall : (List.range 5).all (fun i => !(Rule30Window.row 8 8).testBit (16 - (i + 1)))
      = true := by decide +kernel
  rw [List.all_eq_true] at hall
  have e := hall (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at e
  simpa using e

theorem returns (r : Nat) : Per (r+5) (2^(r+3)) := by
  induction r with
  | zero => exact base_period
  | succ r ih =>
    rw [show r+1+5 = r+5+1 by omega, show r+1+3 = r+3+1 by omega]
    exact per_step ih

theorem prefix_agree (t h j : Nat) (hp : Per j h) :
    read (row (t+h)) (j+1) = read (row t) (j+1) := by
  induction j with
  | zero => simp [read, row, R_zero]
  | succ j ih =>
    rw [read, ih (per_mono hp), show row (t+h) (j+1) = row t (j+1) from hp t]
    rfl

theorem row_difference (t r q : Nat) :
    ∃ z : Int, X (t + q*2^(r+3)) = X t + 2^(r+6) * z := by
  obtain ⟨z,h⟩ := prefix_whole t (r+6)
  obtain ⟨w,g⟩ := prefix_whole (t + q*2^(r+3)) (r+6)
  rw [prefix_agree t _ _ ((returns r).mul q)] at g
  exact ⟨w-z, by grind⟩

theorem odd_eight (q : Nat) :
    ∃ u : Int, 3^((2*q+1)*2^3) = 1 + 2^5 * (2*u+1) := by
  induction q with
  | zero => exact ⟨102, by decide⟩
  | succ q ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨43046721*u+21523360+672605, ?_⟩
    rw [show (2*(q+1)+1)*2^3 = (2*q+1)*2^3 + 16 by omega,
        Int.pow_add, h, show (3:Int)^16 = 43046721 by decide]
    omega

theorem lifts (r q : Nat) :
    ∃ u : Int, 3^((2*q+1)*2^(r+3)) = 1 + 2^(r+5) * (2*u+1) := by
  induction r with
  | zero => exact odd_eight q
  | succ r ih =>
    obtain ⟨u,h⟩ := ih
    have p : (2:Int)^(r+5) = 4 * 2^(r+3) := by
      rw [show r+5 = r+3+2 by omega, Int.pow_add]; grind
    refine ⟨u + 2^(r+3) * (2*u+1)^2, ?_⟩
    rw [show r+1+3 = (r+3)+1 by omega, Nat.pow_succ, ← Nat.mul_assoc,
        Int.pow_mul, h, show r+1+5 = (r+5)+1 by omega, Int.pow_succ _ (r+5), p]
    grind

theorem first_miss (t r q : Nat) :
    let h := (2*q+1)*2^(r+3)
    ∃ z : Int, X (t+h) - 3^h * X t = 2^(r+5) * (2*z+1) := by
  dsimp only
  obtain ⟨a,ha⟩ := row_difference t r (2*q+1)
  obtain ⟨b,hb⟩ := lifts r q
  obtain ⟨c,hc⟩ := odd_row t
  refine ⟨a - b - c - 2*b*c - 1, ?_⟩
  rw [ha, hb, hc, Int.pow_succ _ (r+5)]
  grind

end Ruliology.CellularAutomata.Rule30NegabinaryTripling.Signed

namespace Ruliology.CellularAutomata.Rule30NegabinaryTripling
open Ruliology.CellularAutomata.Rule30Jen

/-- Rule 30 read in base −2 from its right edge: one tick triples the row and subtracts twice the
signed weight of its horizontal 101 words. -/
theorem negabinary_tick (t : Nat) : Signed.X (t+1) = 3 * Signed.X t - 2 * Signed.B t :=
  Signed.tick t

/-- The exact jump over h ticks. -/
theorem negabinary_jump (t h : Nat) :
    Signed.X (t+h) = 3^h * Signed.X t - 2 * Signed.corrections t h :=
  Signed.jump t h

/-- For a jump h = (2q+1)·2^(r+3), pure tripling first misses at digit v₂(h) + 2 = r + 5. -/
theorem negabinary_first_miss (t r q : Nat) :
    ∃ z : Int, Signed.X (t + (2*q+1)*2^(r+3)) - 3^((2*q+1)*2^(r+3)) * Signed.X t =
      2^(r+5) * (2*z+1) :=
  Signed.first_miss t r q

/-- Every nine consecutive sites hold the centre of a horizontal 101 arbitrarily late. -/
theorem hole_every_nine (start : Int) (N : Nat) :
    ∃ t : Nat, N ≤ t ∧ ∃ i : Int, start ≤ i ∧ i ≤ start+8 ∧
      cell t (i-1) = true ∧ cell t i = false ∧ cell t (i+1) = true :=
  Nine.nine start N

/-- Among any thirteen consecutive columns, the 101 indicator of at least one is not eventually
periodic in time. -/
theorem aperiodic_101_in_thirteen (x : Int) :
    ∃ i : Int, x+1 ≤ i ∧ i ≤ x+13 ∧
      ¬EventuallyPeriodic (fun t => cell t (i-1) && !cell t i && cell t (i+1)) :=
  Pulse.thirteen_streams x

end Ruliology.CellularAutomata.Rule30NegabinaryTripling
