module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30LiftedSaturation

/-!
Exact all-age pair counts along chains of Trevor Cappallo's right-edge append construction
(`Rule30LiftedSaturation.Appends`, used in `Rule30LiftedShortSeeds`), using the adjacent
black-pair observation from Tigran Nersissian, *Graded Layers and Pair Sources in Rule 30*
(https://doi.org/10.5281/zenodo.22747649). After `n` appends, the interior black pairs of a
matched window are those of the original window, at every age (`append_chain_count`); the
inserted strip has none (`appended_strip_blank`); the edge pair flips with the parity of `n`
(`append_chain_edge`, `append_chain_total`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30AppendPairDensity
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


/-- Number of black-black pairs at pair indices 1 through w (edge excluded). -/
def innerCount (p : Stream) : Nat → Nat
  | 0 => 0
  | w+1 => innerCount p w + (p (w+1)).toNat

theorem innerCount_le (p : Stream) (w : Nat) : innerCount p w ≤ w := by
  induction w with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    rw [innerCount]
    cases p (w+1) <;> simp_all <;> omega

theorem count_insert (p : Stream) (w : Nat) :
    innerCount (pairCodec p) (w+1) = innerCount p w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [innerCount, ih, innerCount]
    rfl

inductive Chain : Nat → Nat → Nat → Prop
  | nil (y : Nat) : Chain 0 y y
  | next {n y z u : Nat} : Chain n y z → Appends u z → Chain (n+1) y u

/-- Exact counts at every age, for every append chain and every matched
interior prefix. The enlarged window has exactly the original numerator. -/
theorem append_chain_count {n y z : Nat} (h : Chain n y z) (t w : Nat) :
    innerCount (pairField (orbit z t).testBit) (w+n) =
      innerCount (pairField (orbit y t).testBit) w := by
  induction h with
  | nil _ => rfl
  | @next n y z u hh hu ih =>
    rw [show w+(n+1)=(w+n)+1 by omega, orbit_pair_transport hu, count_insert,ih]

/-- At every age, any prefix of the inserted interior strip contains zero
black pairs. -/
theorem appended_strip_blank {n y z : Nat} (h : Chain n y z)
    (t j : Nat) (hj : 0 < j) (hn : j ≤ n) :
    pairField (orbit z t).testBit j = false := by
  induction h generalizing j with
  | nil _ => omega
  | @next n y z u hh hu ih =>
    rw [orbit_pair_transport hu]
    match j with
    | 0 => omega
    | 1 => rfl
    | j+2 =>
      change pairField (orbit z t).testBit (j+1) = false
      exact ih (j+1) (by omega) (by omega)

/-- Cross-multiplied uniform density bound: by appending at least w*K times,
the density in the matched nonempty interior prefix is at most 1/K. -/
theorem append_chain_density {n y z : Nat} (h : Chain n y z) (t w K : Nat)
    (hn : K*w ≤ n) :
    K * innerCount (pairField (orbit z t).testBit) (w+n) ≤ w+n := by
  rw [append_chain_count h]
  exact Nat.le_trans (Nat.mul_le_mul_left K (innerCount_le _ w)) (by omega)


theorem append_chain_edge {n y z : Nat} (h : Chain n y z) (t : Nat) :
    pairField (orbit z t).testBit 0 =
      (pairField (orbit y t).testBit 0 ^^ decide (n%2=1)) := by
  induction h with
  | nil _ => simp
  | @next n y z u hh hu ih =>
    rw [orbit_pair_transport hu, pairCodec, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · rw [h0, show (n+1)%2=1 by omega]
      cases pairField (orbit y t).testBit 0 <;> rfl
    · rw [h1, show (n+1)%2=0 by omega]
      cases pairField (orbit y t).testBit 0 <;> rfl

/-- Exact edge-inclusive count on an enlarged prefix. The only possible change
in the numerator is the parity-controlled edge pair. -/
theorem append_chain_total {n y z : Nat} (h : Chain n y z) (t w : Nat) :
    innerCount (pairField (orbit z t).testBit) (w+n) +
      (pairField (orbit z t).testBit 0).toNat =
    innerCount (pairField (orbit y t).testBit) w +
      (pairField (orbit y t).testBit 0 ^^ decide (n%2=1)).toNat := by
  rw [append_chain_count h, append_chain_edge h]

end Ruliology.CellularAutomata.Rule30AppendPairDensity
