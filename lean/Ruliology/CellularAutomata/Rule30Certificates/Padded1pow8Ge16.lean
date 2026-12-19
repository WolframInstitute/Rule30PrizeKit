module

public import Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

/-!
# Stratified semigroup bitmask certificate for `0^q 1^8` (`q ≥ 16`)

Per-family certificate data and exclusion theorem for `0^q 1^8` (`∀ q ≥ 16`) across every column
of every left-finite Rule 30 configuration.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.Padded1pow8Ge16

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs Rule30StratifiedSemigroupLadders

set_option maxHeartbeats 4000000

private def cert_1pow8_ge16_u : List Bool := [true, true, true, true, true, true, true, true]

private def cert_1pow8_ge16_steps : List LadderStep := [
  { isSink := true, g := 1, mask := [true, true, true, true, true, true, true, true, false],
    R := 0xfff7ffdffff7ffdffff7ffdffff7fffffff7ffdffff7ffdffff7ffdffff7fffffff7ffdffff7ffdffff7ffdffff7fffffff7ffdffff7ffdffff7ffdffff7ffff,
    Z := 0x60204008802420122820514840202220602040088024201280244018512220a8602040088024201228205148402022202820514880242012802440084024202a },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_1pow8_ge16_ok :
    bitmaskLadderOk 9 cert_1pow8_ge16_u 16 cert_1pow8_ge16_steps = true := by
  decide +kernel

/-- **`0^q 11111111` is unconditionally excluded for all `q ≥ 16`** at every column of every
left-finite Rule 30 configuration (`K = 9`, `2` stratified semigroup bitmask steps;
q >= 16 (kit: 17 -> 16)). -/
theorem not_eventually_0q_1pow8_ge16 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 16 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, true, true, true, true, true]) :=
  bitmaskLadder_sound hlo hzero j 9 cert_1pow8_ge16_u 16 cert_1pow8_ge16_steps cert_1pow8_ge16_ok q hq

/-- Single-seed center-column corollary: `0^q 11111111` is excluded for all `q ≥ 16` (q >= 16 (kit: 17 -> 16)). -/
theorem not_eventually_0q_1pow8_ge16_center (q : Nat) (hq : 16 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, true, true, true, true, true]) :=
  bitmaskLadder_sound_center 9 cert_1pow8_ge16_u 16 cert_1pow8_ge16_steps cert_1pow8_ge16_ok q hq

end Ruliology.CellularAutomata.Rule30Certificates.Padded1pow8Ge16
