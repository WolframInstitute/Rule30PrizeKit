module

public import Ruliology.CellularAutomata.Rule30DrivenStateSeparation

/-!
# Spatial streaming for a block of inverse diagonals

Compute each forced initial digit in a block of head observations by
scanning the old pair of diagonals by depth. The scan needs only the
preceding two depth columns. It computes a whole block, including
marked return words beside an 011 column, using finitely many spatial
registers for any fixed block length.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalCarryTransducer

open Rule30DrivenStateSeparation Rule30DrivenLeftComplexity

/-- Sideways reconstruction in the physical OR formulation. -/
def inverseColumn (trace : Nat → Bool) : Nat → Nat → Bool
  | 0, t => drive t
  | 1, t => trace t
  | d+2, t => xor (inverseColumn trace (d+1) (t+1))
      (inverseColumn trace (d+1) t || inverseColumn trace d t)

def view (a : Nat) : Nat → Nat → Bool
  | 0, t => drive t
  | d+1, t => (row a t).testBit d

private theorem view_sideways (a d t : Nat)
    (white : drive t=true → parity a t=false) :
    view a (d+2) t = xor (view a (d+1) (t+1)) (view a (d+1) t || view a d t) := by
  cases d with
  | zero =>
    simp only [view, row, testBit_drivenL_succ_zero]
    change _ = xor (xor (xor ((drivenL a drive t).testBit 1) (parity a t)) (drive t))
      (parity a t || drive t)
    cases hd : drive t
    · cases hp : parity a t <;> cases (drivenL a drive t).testBit 1 <;> rfl
    · rw [white hd]
      cases (drivenL a drive t).testBit 1 <;> rfl
  | succ d =>
    simp only [view, row, testBit_drivenL_succ_succ]
    cases (drivenL a drive t).testBit (d+2) <;>
      cases ((drivenL a drive t).testBit (d+1) || (drivenL a drive t).testBit d) <;> rfl

private theorem inverse_sound {a : Nat} {trace : Nat → Bool} {n : Nat}
    (fit : Matches a trace n) (safe : ∀ t, drive t=true → trace t=false) :
    ∀ d t, t+d ≤ n → inverseColumn trace d t = view a d t
  | 0, _, _ => rfl
  | 1, t, h => (fit t (by omega)).symm
  | d+2, t, h => by
    rw [inverseColumn, inverse_sound fit safe (d+1) (t+1) (by omega),
      inverse_sound fit safe (d+1) t (by omega), inverse_sound fit safe d t (by omega),
      view_sideways a d t (fun h0 => (fit t (by omega)).trans (safe t h0))]

def diagonal (trace : Nat → Bool) (n d : Nat) : Bool :=
  inverseColumn trace d (n-d)

/-- The running diagonal loop consists of a prefix XOR whose inputs come
from the two preceding diagonals. Index n counts a full inverse horizon. -/
theorem diagonal_step (trace : Nat → Bool) {n d : Nat} (h : d+2 ≤ n) :
    diagonal trace n (d+2) =
      xor (diagonal trace n (d+1))
        (diagonal trace (n-1) (d+1) || diagonal trace (n-2) d) := by
  simp only [diagonal, inverseColumn]
  rw [show n-(d+2)+1=n-(d+1) by omega,
    show n-1-(d+1)=n-(d+2) by omega, show n-2-d=n-(d+2) by omega]

/-- The diagonal end is a forced initial bit of every preimage, rather
than an artifact of zero-extending the least representative. -/
theorem diagonal_forces_bit {a n : Nat} {trace : Nat → Bool}
    (fit : Matches a trace n) (safe : ∀ t, drive t=true → trace t=false)
    {j : Nat} (hj : j < n) :
    diagonal trace (j+1) (j+1) = a.testBit j := by
  simpa only [diagonal, Nat.sub_self, view, row, drivenL] using
    inverse_sound fit safe (j+1) 0 (by omega)

/-- At depth d the zeroth and first lanes are the old diagonal pair.
The other lanes use only the immediately preceding two depth columns. -/
def lane (older newer wall head : Nat → Bool) : Nat → Nat → Bool
  | d, 0 => older d
  | d, 1 => newer d
  | 0, t+2 => wall t
  | 1, t+2 => head t
  | d+2, t+2 =>
    xor (lane older newer wall head (d+1) (t+2))
      (lane older newer wall head (d+1) (t+1) || lane older newer wall head d t)
termination_by d _ => d

def compile (trace : Nat → Bool) (n : Nat) : Nat → Nat → Bool :=
  lane (diagonal trace (n-1)) (diagonal trace n)
    (fun t => drive (n+t+1)) (fun t => trace (n+t))

/-- A lane has exact diagonal semantics throughout its observed cone.
Values beyond that cone never enter a future valid output. -/
theorem compiled_lane (trace : Nat → Bool) {n : Nat} (positive : 0<n) :
    ∀ d t, d≤n-1+t → compile trace n d t = diagonal trace (n-1+t) d
  | d, 0, _ => by simp [compile, lane]
  | d, 1, _ => by
    simp only [compile, lane, show n-1+1=n by omega]
  | 0, t+2, _ => by
    simp only [compile, lane, diagonal, inverseColumn, Nat.sub_zero]
    rw [show n-1+(t+2)=n+t+1 by omega]
  | 1, t+2, _ => by
    simp only [compile, lane, diagonal, inverseColumn]
    rw [show n-1+(t+2)-1=n+t by omega]
  | d+2, t+2, cover => by
    have here := diagonal_step trace cover
    have a := compiled_lane trace positive (d+1) (t+2) (by omega)
    have b := compiled_lane trace positive (d+1) (t+1) (by omega)
    have c := compiled_lane trace positive d t (by omega)
    rw [show n-1+(t+2)-1=n-1+(t+1) by omega,
        show n-1+(t+2)-2=n-1+t by omega] at here
    simpa only [compile, lane, ← a, ← b, ← c] using here.symm
termination_by d _ => d

/-- Padding the base lanes beyond their actual depths is harmless.
This justifies a stream with a finite pair followed by zero input. -/
theorem compiled_lane_padding (trace : Nat → Bool) {n : Nat} (positive : 0<n)
    (older newer : Nat → Bool)
    (old_ok : ∀ d≤n-1, older d=diagonal trace (n-1) d)
    (new_ok : ∀ d≤n, newer d=diagonal trace n d) :
    ∀ d t, d≤n-1+t →
      lane older newer (fun j => drive (n+j+1)) (fun j => trace (n+j)) d t =
        compile trace n d t
  | d, 0, h => by
    simp only [lane, compile]
    exact old_ok d (by omega)
  | d, 1, h => by
    simp only [lane, compile]
    exact new_ok d (by omega)
  | 0, t+2, _ => by simp only [lane, compile]
  | 1, t+2, _ => by simp only [lane, compile]
  | d+2, t+2, h => by
    have a := compiled_lane_padding trace positive older newer old_ok new_ok (d+1) (t+2) (by omega)
    have b := compiled_lane_padding trace positive older newer old_ok new_ok (d+1) (t+1) (by omega)
    have c := compiled_lane_padding trace positive older newer old_ok new_ok d t (by omega)
    rw [lane, a, b, c]
    simp only [compile, lane]
termination_by d _ => d

/-- The emitted digit agrees with the corresponding bit of every
compatible initial row. To test whether a block needs any new bits
beyond the old horizon, test whether every emitted digit is white. -/
theorem compiled_initial_bit {a n L j : Nat} {trace : Nat → Bool}
    (pos : 0<n) (fit : Matches a trace (n+L))
    (safe : ∀ t, drive t = true → trace t = false) (inside : j<L) :
    compile trace n (n+j+1) (j+2) = a.testBit (n+j) := by
  have e := compiled_lane trace pos (n+j+1) (j+2) (by omega)
  rw [e, show n-1+(j+2)=n+j+1 by omega]
  exact diagonal_forces_bit fit safe (by omega)

end Ruliology.CellularAutomata.Rule30DiagonalCarryTransducer
