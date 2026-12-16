module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
Jimmy Söderman, "To Commit Is to Forget", https://doi.org/10.5281/zenodo.25199385,
Lemmas (the tower is the light line), (clock doubling), and (the books).
In a frame following the first odd departure from the alternating third,
the below-front pair alternates between 00 and 11. The upper prefix
has the uniform return time 2^k in double rows for k cells. A decision after
seeing k lower bits sees its final bit unchanged or complemented at a
return of the lower prefix, with complementary read decisions in the latter case.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DepartureClock
open Rule30ZeroBoundary.IntegerForm (F)

abbrev Row := Nat → Bool
def prefixEq (x y : Row) (k : Nat) : Prop := ∀ j < k, x j = y j

/-- Each new bit is the old bit XOR a function of earlier bits. The two
cells just below the tower have the same externally supplied phase. -/
def toggle (b : Bool) (x : Row) : Nat → Bool
  | 0 => b
  | 1 => x 0 || b
  | j+2 => x (j+1) || x j

def tick (b : Bool) (x : Row) (j : Nat) : Bool := x j ^^ toggle b x j
def round (x : Row) : Row := tick true (tick false x)

def run (x : Row) : Nat → Row
  | 0 => x
  | n+1 => round (run x n)

theorem toggle_prefix (b : Bool) (x y : Row) (j : Nat) (h : prefixEq x y j) :
    toggle b x j = toggle b y j := by
  match j with
  | 0 => rfl
  | 1 => simp [toggle, h 0 (by omega)]
  | j+2 =>
    simp [toggle, h j (by omega), h (j+1) (by omega)]

theorem tick_prefix (b : Bool) {x y : Row} {k : Nat} (h : prefixEq x y k) :
    prefixEq (tick b x) (tick b y) k := by
  intro j hj
  rw [tick,tick,h j hj,toggle_prefix b x y j (fun i hi => h i (by omega))]

theorem tick_xor (b : Bool) {x y : Row} {j : Nat} (h : prefixEq x y j) :
    (tick b x j ^^ tick b y j) = (x j ^^ y j) := by
  rw [tick,tick,toggle_prefix b x y j h]
  cases x j <;> cases y j <;> cases toggle b y j <;> rfl

theorem run_prefix (n : Nat) {x y : Row} {k : Nat} (h : prefixEq x y k) :
    prefixEq (run x n) (run y n) k := by
  induction n with
  | zero => exact h
  | succ n ih => exact tick_prefix true (tick_prefix false ih)

theorem run_xor (n : Nat) {x y : Row} {j : Nat} (h : prefixEq x y j) :
    (run x n j ^^ run y n j) = (x j ^^ y j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tick true (tick false (run x n)) j ^^ tick true (tick false (run y n)) j) = _
    have hr := run_prefix n h
    rw [tick_xor true (tick_prefix false hr), tick_xor false hr, ih]

theorem run_add (x : Row) (n m : Nat) : run (run x n) m = run x (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => change round (run (run x n) m) = round (run x (n+m)); rw [ih]

theorem doubled_return (x : Row) (P k : Nat) (h : prefixEq x (run x P) k) :
    prefixEq x (run x (P+P)) (k+1) := by
  intro j hj
  by_cases hh : j < k
  · have e := run_prefix P h j hh
    rw [run_add] at e
    exact (h j hh).trans e
  · have je : j=k := by omega
    subst j
    have e := run_xor P h
    rw [run_add] at e
    cases hx : x k <;> cases hy : run x P k <;> cases hz : run x (P+P) k <;>
      simp [hx,hy,hz] at e ⊢

/-- The clock bound holds for every initial tower and every prefix depth. -/
theorem dyadic_clock (x : Row) (k : Nat) : prefixEq x (run x (2^k)) k := by
  induction k with
  | zero => intro j h; omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    exact doubled_return x (2^k) k ih

/-- A return of the lower prefix gives a fixed XOR discrepancy in the read bit.
This is the input needed for Nersissian's half-period Newton-support tests. -/
theorem read_shift (x : Row) (P k m : Nat) (h : prefixEq x (run x P) k) :
    (run x m k ^^ run x (P+m) k) = (x k ^^ run x P k) := by
  have e := run_xor m h
  rwa [run_add] at e

/-- If the read-bit mask has an antiperiod at a lower-prefix return, exactly
one lift of each distance can meet any prescribed bit determined by that prefix. -/
theorem read_antiperiod_selects (x : Row) (P k m : Nat) (h : prefixEq x (run x P) k)
    (flip : (x k ^^ run x P k) = true) (target : Bool) :
    run x m k = target ↔ run x (P+m) k ≠ target := by
  have e := read_shift x P k m h
  rw [flip] at e
  cases h₀ : run x m k <;> cases h₁ : run x (P+m) k <;> cases target <;> simp_all

/-- Actual Rule 30 in the frame that moves one cell toward the wall. This
formula is valid above the wall, so the tower is not a freely chosen update. -/
theorem moving_frame (X i : Nat) (hi : 1 ≤ i) :
    (F X).testBit i = (X.testBit (i+1) ^^ (X.testBit i || X.testBit (i-1))) := by
  rw [show F X = (X >>> 1) ^^^ (X ||| (X <<< 1)) from rfl]
  simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.add_comm, hi]

/-- With both boundary cells in phase b, the converted window of an
actual Rule 30 row advances by one clock tick. -/
theorem tick_is_actual (X low : Nat) (hl : 2 ≤ low) (b : Bool)
    (h₁ : X.testBit (low-1) = b) (h₂ : X.testBit (low-2) = b) (j : Nat) :
    (F X).testBit (low+j-1) = tick b (fun r => X.testBit (low+r)) j := by
  rw [moving_frame _ _ (by omega)]
  unfold tick
  match j with
  | 0 =>
    simp [toggle, show low-1+1=low by omega, show low-1-1=low-2 by omega, h₁,h₂]
  | 1 => simp [toggle,h₁]
  | j+2 =>
    simp [toggle, show low+(j+2)-1=low+(j+1) by omega,
      show low+(j+1)+1=low+(j+2) by omega]

/-- Two actual rows with the alternating below-front pair realize one
clock round, as long as both frame updates are above the wall. -/
theorem round_is_actual (X low : Nat) (hl : 3 ≤ low)
    (h₁ : X.testBit (low-1) = false) (h₂ : X.testBit (low-2) = false)
    (h₃ : (F X).testBit (low-2) = true) (h₄ : (F X).testBit (low-3) = true)
    (j : Nat) :
    (F (F X)).testBit (low+j-2) = round (fun r => X.testBit (low+r)) j := by
  have one : (fun r => (F X).testBit (low-1+r)) =
      tick false (fun r => X.testBit (low+r)) := by
    funext r
    rw [show low-1+r=low+r-1 by omega]
    exact tick_is_actual X low (by omega) false h₁ h₂ r
  have two := tick_is_actual (F X) (low-1) (by omega) true
    (by simpa [show low-1-1=low-2 by omega] using h₃)
    (by simpa [show low-1-2=low-3 by omega] using h₄) j
  rw [one, show low-1+j-1=low+j-2 by omega] at two
  exact two

end Ruliology.CellularAutomata.Rule30DepartureClock
