module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# A period-eight Rule 30 boundary after a white run

Restart a physical Rule 30 orbit at an arbitrary age `A`. Suppose its center
reads `0^b110` from that age, with `b ≥ 1`, and site `+1` is black at age
`A`. At relative time `t` and westward depth `m`, the indices `t + m = b`,
`b + 1`, and `b + 2` describe the three arrival diagonals. The eastern
neighbor remains black throughout the white prefix, and the inverse update
determines these diagonals from the center and its first western neighbor.

The theorem `diagonal_formulas` gives the black depths on the three diagonals
respectively as the even depths, residues 0 and 3 modulo 4, and residues
1, 4, 6, and 7 modulo 8. Each formula includes the point where the diagonal
meets the restart row. The last residue function has least period 8
(`second_exact_period`). For `b ≥ 2`, `restart_band` fixes the five cells
at relative time 0 and depths `b - 2` through `b + 2` in terms of
`b` modulo 8.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteRunPeriodEight

open Ruliology.CellularAutomata Rule30Realization

abbrev History := Nat → Nat → Bool

/-- Columns are numbered by westward depth from the center. -/
private def Valid (r : History) : Prop := ∀ t j,
  r (t+1) (j+1) = (r t (j+2) ^^ (r t (j+1) || r t j))

def physical (x : Int → Bool) (age : Nat) : History := fun t j => evol x (age+t) (-(j:Int))

private theorem physical_valid (x : Int → Bool) (age : Nat) : Valid (physical x age) := by
  intro t j
  simp only [physical, Nat.add_succ, evol]
  rw [show -(↑(j+1):Int)-1 = -(↑(j+2):Int) by omega,
    show -(↑(j+1):Int)+1 = -(j:Int) by omega]
  rfl

private theorem undo (a b : Bool) : a = ((a ^^ b) ^^ b) := by cases a <;> cases b <;> rfl

private theorem inverse {r : History} (valid : Valid r) (t j : Nat) :
    r t (j+2) = (r (t+1) (j+1) ^^ (r t (j+1) || r t j)) := by
  rw [valid t j]
  exact undo _ _

private def west (x : Int → Bool) (t : Nat) (d : Int) : Bool := evol x t (-d)

private theorem inverseCell (x : Int → Bool) (t : Nat) (d : Int) :
    west x t (d+1) = (west x (t+1) d ^^ (west x t d || west x t (d-1))) := by
  have h (a b : Bool) : a = ((a ^^ b) ^^ b) := by cases a <;> cases b <;> rfl
  unfold west
  rw [show -(d+1) = -d-1 by omega, show -(d-1) = -d+1 by omega]
  exact h _ _

def odd (n : Nat) : Bool := decide (n % 2 = 1)

def carrier (n : Nat) : Bool := !odd n
def first (n : Nat) : Bool := decide (n % 4 = 0 ∨ n % 4 = 3)
def second (n : Nat) : Bool := decide (n % 8 = 1 ∨ n % 8 = 4 ∨ n % 8 = 6 ∨ n % 8 = 7)

def Pulse (r : History) (b : Nat) : Prop :=
  (∀ t, t < b → r t 0 = false) ∧ r b 0 = true ∧ r (b + 1) 0 = true ∧ r (b + 2) 0 = false

private theorem odd_flip (m : Nat) : odd (m + 1) = !odd m := by
  unfold odd
  by_cases ev : m % 2 = 0
  · simp [ev, show (m+1)%2=1 by omega]
  · simp [show m%2=1 by omega, show (m+1)%2=0 by omega]

private theorem odd_or (m : Nat) : (odd (m+1) || odd m) = true := by
  rw [odd_flip]
  cases odd m <;> rfl

private theorem carrier_step (m : Nat) : (carrier (m+1) ^^ true) = carrier (m+2) := by
  unfold carrier
  rw [odd_flip (m+1)]
  cases odd (m+1) <;> rfl

private theorem first_step (m : Nat) : (first (m+1) ^^ (carrier (m+1) || odd m)) = first (m+2) := by
  unfold first carrier odd
  have even (i : Nat) : (m+i)%2=(m%4+i)%2 := by omega
  have four (i : Nat) : (m+i)%4=(m%4+i)%4 := by omega
  rw [four 1, four 2, even 1, show m%2=m%4%2 by omega]
  exact (show ∀ k : Fin 4,
    (decide ((k.val+1)%4=0 ∨ (k.val+1)%4=3) ^^
        (!decide ((k.val+1)%2=1) || decide (k.val%2=1))) =
      decide ((k.val+2)%4=0 ∨ (k.val+2)%4=3) by decide +kernel) ⟨m%4,by omega⟩

private theorem second_step (m : Nat) : (second (m+1) ^^ (first (m+1) || carrier m)) = second (m+2) := by
  unfold first second carrier odd
  have eight (i : Nat) : (m+i)%8=(m%8+i)%8 := by omega
  rw [eight 1, eight 2, show (m+1)%4=(m%8+1)%4 by omega, show m%2=m%8%2 by omega]
  exact (show ∀ k : Fin 8,
    (decide ((k.val+1)%8=1 ∨ (k.val+1)%8=4 ∨ (k.val+1)%8=6 ∨ (k.val+1)%8=7) ^^
        (decide ((k.val+1)%4=0 ∨ (k.val+1)%4=3) || !decide (k.val%2=1))) =
      decide ((k.val+2)%8=1 ∨ (k.val+2)%8=4 ∨ (k.val+2)%8=6 ∨ (k.val+2)%8=7)
        by decide +kernel) ⟨m%8,by omega⟩

private theorem boundary (x : Int → Bool) (A b : Nat) (pulse : Pulse (physical x A) b)
    (black : evol x A 1 = true) :
    ∀ t, t ≤ b+1 → physical x A t 1 = !physical x A (t+1) 0 := by
  have stays (t : Nat) (before : t ≤ b) : evol x (A+t) 1 = true := by
    induction t with
    | zero => simpa using black
    | succ t ih =>
      change (evol x (A+t) 0 ^^ (evol x (A+t) 1 || evol x (A+t) 2)) = true
      have white : evol x (A+t) 0 = false := pulse.1 t (by omega)
      rw [white, ih (by omega)]
      rfl
  intro t fit
  have inverseAt := inverseCell x (A+t) 0
  change evol x (A+t) (-1) =
    (evol x (A+t+1) 0 ^^ (evol x (A+t) 0 || evol x (A+t) 1)) at inverseAt
  change evol x (A+t) (-1) = !evol x (A+(t+1)) 0
  have on : (evol x (A+t) 0 || evol x (A+t) 1) = true := by
    by_cases before : t ≤ b
    · rw [stays t before]; cases evol x (A+t) 0 <;> rfl
    · have time : t=b+1 := by omega
      have live : evol x (A+t) 0 = true := by rw [time]; exact pulse.2.2.1
      rw [live]; rfl
  rw [inverseAt, on, show A+t+1=A+(t+1) by omega]
  cases evol x (A+(t+1)) 0 <;> rfl

private theorem before_pulse (r : History) (v : Valid r) (b : Nat) (pulse : Pulse r b)
    (head : ∀ t, t ≤ b+1 → r t 1 = !r (t+1) 0)
    (m t : Nat) (before : m+t<b) : r t m = odd m := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    cases m with
    | zero => exact pulse.1 t (by omega)
    | succ m =>
      cases m with
      | zero => rw [head t (by omega), pulse.1 (t+1) (by omega)]; rfl
      | succ m =>
        rw [inverse v t m, ih (m+1) (by omega) (t+1) (by omega),
          ih (m+1) (by omega) t (by omega), ih m (by omega) t (by omega), odd_or]
        rw [odd_flip (m+1)]
        cases odd (m+1) <;> rfl

/-- Exact arrival-diagonal values in the physical west during `0^b110`.
The immediately preceding diagonal is the alternating prefront. -/
theorem diagonal_formulas (x : Int → Bool) (A b : Nat) (bPos : 1 ≤ b)
    (pulse : Pulse (physical x A) b) (eastBlack : evol x A 1 = true) :
    (∀ m, m ≤ b → physical x A (b-m) m = carrier m) ∧
    (∀ m, m ≤ b+1 → physical x A (b+1-m) m = first m) ∧
    (∀ m, m ≤ b+2 → physical x A (b+2-m) m = second m) := by
  let r := physical x A
  have v : Valid r := physical_valid x A
  have head (t : Nat) (fit : t ≤ b+1) : r t 1 = !r (t+1) 0 :=
    boundary x A b pulse eastBlack t fit
  have h0 : r b 0 = true := pulse.2.1
  have h1 : r (b+1) 0 = true := pulse.2.2.1
  have h2 : r (b+2) 0 = false := pulse.2.2.2
  have pre := before_pulse r v b pulse head
  have at0 (m : Nat) (fit : m ≤ b) : r (b-m) m = carrier m := by
    induction m with
    | zero => exact h0
    | succ m ih =>
      cases m with
      | zero =>
        rw [head (b-1) (by omega), show b-1+1=b by omega, h0]
        rfl
      | succ m =>
        rw [inverse v (b-(m+1+1)) m, show b-(m+1+1)+1=b-(m+1) by omega, ih (by omega)]
        rw [pre (m+1) _ (by omega), pre m _ (by omega), odd_or]
        exact carrier_step m
  have at1 (m : Nat) (fit : m ≤ b+1) : r (b+1-m) m = first m := by
    induction m with
    | zero => exact h1
    | succ m ih =>
      cases m with
      | zero =>
        rw [head (b+1-1) (by omega), show b+1-1+1=b+1 by omega, h1]
        rfl
      | succ m =>
        rw [inverse v (b+1-(m+1+1)) m, show b+1-(m+1+1)+1=b+1-(m+1) by omega, ih (by omega),
          show b+1-(m+1+1)=b-(m+1) by omega, at0 (m+1) (by omega),
          pre m _ (by omega)]
        exact first_step m
  have at2 (m : Nat) (fit : m ≤ b+2) : r (b+2-m) m = second m := by
    induction m with
    | zero => exact h2
    | succ m ih =>
      cases m with
      | zero =>
        rw [head (b+2-1) (by omega), show b+2-1+1=b+2 by omega, h2]
        rfl
      | succ m =>
        rw [inverse v (b+2-(m+1+1)) m, show b+2-(m+1+1)+1=b+2-(m+1) by omega, ih (by omega),
          show b+2-(m+1+1)=b+1-(m+1) by omega, at1 (m+1) (by omega),
          show b+1-(m+1)=b-m by omega, at0 m (by omega)]
        exact second_step m
  exact ⟨at0, at1, at2⟩

/-- Exact five-cell restart band from the diagonal formulas. -/
theorem restart_band (x : Int → Bool) (A b : Nat) (wide : 2 ≤ b)
    (pulse : Pulse (physical x A) b) (eastBlack : evol x A 1 = true) :
    let r := physical x A
    r 0 (b-2) = odd (b-2) ∧ r 0 (b-1) = odd (b-1) ∧ r 0 b = carrier b ∧
    r 0 (b+1) = first (b+1) ∧ r 0 (b+2) = second (b+2) := by
  obtain ⟨a, c, d⟩ := diagonal_formulas x A b (by omega) pulse eastBlack
  exact ⟨before_pulse _ (physical_valid x A) b pulse (boundary x A b pulse eastBlack) _ _ (by omega),
    before_pulse _ (physical_valid x A) b pulse (boundary x A b pulse eastBlack) _ _ (by omega),
    by simpa using a b (by omega), by simpa using c (b+1) (by omega), by simpa using d (b+2) (by omega)⟩

theorem second_exact_period :
    (∀ n, second (n+8) = second n) ∧
    (∀ p : Fin 8, 0 < p.val → ∃ n : Fin 8, second (n.val+p.val) ≠ second n.val) := by
  constructor
  · intro n
    simp only [second, show (n+8)%8=n%8 by omega]
  · decide +kernel

end Ruliology.CellularAutomata.Rule30WhiteRunPeriodEight
