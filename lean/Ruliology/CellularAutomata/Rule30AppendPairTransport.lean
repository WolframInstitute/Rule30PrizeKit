module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30LiftedSaturation

/-!
Pair observations along Trevor Cappallo's right-edge append construction
(WolframInstitute/Rule30PrizeKit#649, #651), using the adjacent black-pair
observation from Tigran Nersissian, Graded Layers and Pair Sources in Rule 30
(https://doi.org/10.5281/zenodo.22747649).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30AppendPairTransport
open Rule30LiftedSaturation

abbrev Stream := Nat → Bool

def appendEdge (x : Stream) : Stream
  | 0 => true
  | 1 => !(x 1)
  | j+2 => x (j+1)

def pairField (x : Stream) (j : Nat) := x j && x (j+1)

def pairCodec (p : Stream) : Stream
  | 0 => !(p 0)
  | 1 => false
  | j+2 => p (j+1)

theorem append_pair (x : Stream) (edge : x 0 = true) :
    pairField (appendEdge x) = pairCodec (pairField x) := by
  funext j
  cases j with
  | zero => simp [appendEdge, pairField, pairCodec, edge]
  | succ j =>
    cases j with
    | zero =>
      change (!(x 1) && x 1) = false
      cases x 1 <;> rfl
    | succ j => rfl

theorem pair_codec_reflects (p q : Stream) :
    pairCodec p = pairCodec q ↔ p = q := by
  constructor
  · intro h
    funext j
    cases j with
    | zero =>
      have e := congrFun h 0
      simpa [pairCodec] using e
    | succ j =>
      have e := congrFun h (j+2)
      exact e
  · intro h
    rw [h]


/-- The append acts by the same edge transformation on the actual orbit at every age. -/
theorem append_orbit_bits {z y : Nat} (h : Appends z y) (t : Nat) :
    (orbit z t).testBit = appendEdge (orbit y t).testBit := by
  funext j
  match j with
  | 0 =>
    change (orbit z t).testBit 0 = true
    rcases h with ⟨hy, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩
    · rw [orbit_append_white hy hc t, testBit_two_mul_add_one_zero]
    · rw [orbit_append_black hy hc t, testBit_two_mul_add_one_zero]
  | 1 =>
    change (orbit z t).testBit 1 = !(orbit y t).testBit 1
    rcases h with ⟨hy, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩
    · rw [orbit_append_white hy hc t, testBit_two_mul_add_one_succ, Nat.testBit_xor,
        testBit_zero_of_odd (orbit_odd hy t), orbit_testBit_one hy t, hc, Nat.testBit_zero]
      simp
    · rw [orbit_append_black hy hc t, testBit_two_mul_add_one_succ, Nat.testBit_xor,
        testBit_zero_of_odd (orbit_odd hy t), orbit_testBit_one hy t, hc, Nat.testBit_zero]
      have hp : (t + 1) % 2 = 1 ↔ ¬ (t % 2 = 1) := by omega
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [hp, h]
  | i+2 => exact testBit_orbit_of_appends h t i

/-- At every age, the new edge pair is complemented, the next pair is zero,
and the rest is transported one place deeper. -/
theorem orbit_pair_transport {z y : Nat} (h : Appends z y) (t : Nat) :
    pairField (orbit z t).testBit = pairCodec (pairField (orbit y t).testBit) := by
  rw [append_orbit_bits h t]
  exact append_pair _ (testBit_zero_of_odd (orbit_odd h.1 t))

end Ruliology.CellularAutomata.Rule30AppendPairTransport
