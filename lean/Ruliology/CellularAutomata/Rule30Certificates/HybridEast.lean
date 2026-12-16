module

public import Init

/-! The single-cell Rule 30 / Rule 90 hybrid. On the eastern half, a jump of
    power-of-two length reads just its two endpoints. This gives the quiet
    windows for every putatively periodic centre, with their exact endpoints. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HybridNinety

def H : Nat → Int → Bool
  | 0, i => decide (i = 0)
  | t+1, i =>
    if i ≤ 0 then xor (H t (i-1)) (H t i || H t (i+1))
    else xor (H t (i-1)) (H t (i+1))

theorem H_zero (i : Int) : H 0 i = decide (i = 0) := rfl

theorem H_west (t : Nat) (i : Int) (hi : i ≤ 0) :
    H (t+1) i = xor (H t (i-1)) (H t i || H t (i+1)) := by
  simp [H, hi]

theorem H_east (t : Nat) (i : Int) (hi : 0 < i) :
    H (t+1) i = xor (H t (i-1)) (H t (i+1)) := by
  simp [H, Int.not_le.mpr hi]

abbrev east (t i : Nat) : Bool := H t (i : Int)

private theorem step (t i : Nat) :
    east (t+1) (i+1) = xor (east t i) (east t (i+2)) := by
  unfold east
  rw [H_east _ _ (by omega)]
  congr 2 <;> omega

private theorem cancel (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Squaring the rule cancels the two middle paths. The west endpoint
    may be the driven centre itself. -/
theorem east_jump (k t i : Nat) :
    east (t+2^k) (i+2^k) = xor (east t i) (east t (i+2*2^k)) := by
  induction k generalizing t i with
  | zero => simpa using step t i
  | succ k ih =>
    rw [Nat.pow_succ]
    let r := 2^k
    change east (t+r*2) (i+r*2) = xor (east t i) (east t (i+2*(r*2)))
    rw [show t+r*2 = t+r+r by omega, show i+r*2 = i+r+r by omega, ih (t+r) (i+r)]
    rw [ih t i, show i+r+2*2^k = (i+2*r)+r by dsimp [r]; omega, ih t (i+2*r)]
    rw [show i+2*r+2*2^k = i+2*(r*2) by dsimp [r]; omega, cancel]

theorem east_outside (t i : Nat) (h : t < i) : east t i = false := by
  induction t generalizing i with
  | zero => simp [east, H, show i ≠ 0 by omega]
  | succ t ih =>
    obtain ⟨i, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    rw [step, ih i (by omega), ih (i+2) (by omega)]
    rfl

/-- XOR of the centre at the first j delays 1, 3, 7, 15, … . Only
    queried when the oldest delay has arrived. -/
def echoPrefix : Nat → Nat → Bool
  | 0, _ => false
  | j+1, t => xor (echoPrefix j t) (H (t+1-2^(j+1)) 0)

/-- After j echoes, the remainder is one cell at distance 2^j. -/
theorem east_remainder (j t : Nat) (lo : 2^j ≤ t+1) :
    east t 1 = xor (echoPrefix j t) (east (t+1-2^j) (2^j)) := by
  induction j with
  | zero => simp [echoPrefix]
  | succ j ih =>
    have positive : 0 < 2^j := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at lo
    rw [ih (by omega)]
    let r := 2^j
    let u := t+1-2^(j+1)
    have stepAt := east_jump j u 0
    have shift : t+1-2^j = u+r := by dsimp [u,r]; rw [Nat.pow_succ]; omega
    rw [shift]
    have jump : east (u+r) r = xor (H u 0) (east u (2^(j+1))) := by
      simpa [r,east,Nat.pow_succ,Nat.mul_comm] using stepAt
    change xor (echoPrefix j t) (east (u+r) r) = _
    rw [jump, echoPrefix, Bool.xor_assoc]

/-- Exactly the delays 2^i-1, 1 ≤ i ≤ j, contribute between successive
    echo arrivals. The proof uses the finite initial light cone. -/
theorem east_echo {j t : Nat} (lo : 2^j ≤ t+1) (hi : t+1 < 2^(j+1)) :
    east t 1 = echoPrefix j t := by
  rw [east_remainder j t lo, east_outside]
  · simp
  · rw [Nat.pow_succ] at hi
    omega

private theorem echo_periodic {T p : Nat}
    (hc : ∀ s, T ≤ s → H (s+p) 0 = H s 0) (j t : Nat) (lo : 2^j+T ≤ t+1) :
    echoPrefix j (t+p) = echoPrefix j t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have low : 2^j+T ≤ t+1 := by rw [Nat.pow_succ] at lo; omega
    simp only [echoPrefix, ih low]
    rw [show t+p+1-2^(j+1) = (t+1-2^(j+1))+p by omega, hc _ (by omega)]
/-- On the window [2^j-1+T, 2^(j+1)-1), site +1 shares the period p. -/
theorem east_window {T p j t : Nat}
    (hc : ∀ s, T ≤ s → H (s+p) 0 = H s 0)
    (lo : 2^j+T ≤ t+1) (hi : t+p+1 < 2^(j+1)) :
    H (t+p) 1 = H t 1 := by
  change east (t+p) 1 = east t 1
  rw [east_echo (j := j) (by omega) hi, east_echo (j := j) (by omega) (by omega)]
  exact echo_periodic hc j t lo

end Ruliology.CellularAutomata.Rule30HybridNinety
