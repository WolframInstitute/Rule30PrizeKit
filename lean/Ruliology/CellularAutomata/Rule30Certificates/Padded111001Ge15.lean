module

public import Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

/-!
# Stratified semigroup bitmask certificate for `0^q 111001` (`q ≥ 15`)

Per-family certificate data and exclusion theorem for `0^q 111001` (`∀ q ≥ 15`) across every column
of every left-finite Rule 30 configuration.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.Padded111001Ge15

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs Rule30StratifiedSemigroupLadders

set_option maxHeartbeats 4000000

private def cert_111001_ge15_u : List Bool := [true, true, true, false, false, true]

private def cert_111001_ge15_steps : List LadderStep := [
  { isSink := true, g := 0, mask := [true, true, true, false, false, true],
    R := 0x20202008202020082020200820202028202020082020200820202008202020282020200820202008202020082020202820202008202020082020200820202028,
    Z := 0x20200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028 },
  { isSink := false, g := 0, mask := [],
    R := 0xfcfebfdbf6f7a6fe7cfefffdffa6ff7ffcfebfdbf6f7a6fef6f7ff49ffaffffffcfebfdbf6f7a6fe7cfefffdffa6ff7f7cfefffdf6f7a6fef6f7ff49bff7ffef,
    Z := 0x60200008802420022820716840202220602000088024200280244008712a20a8602000088024200228207168402022202820716880242002802440080024202a },
  { isSink := true, g := 1, mask := [true, true, true, false, false, true, false],
    R := 0xfcfebffbf6ffa6fe7cfefffdffaeff7ffcfebffbf6ffa6fef6ffff69ffaffffffcfebffbf6ffa6fe7cfefffdffaeff7f7cfefffdf6ffa6fef6ffff69bfffffef,
    Z := 0xe068203ae07c202a686c7178e02c722ae068203ae07c202ae07ce028712a62bae068203ae07c202a686c7178e02c722a686c7178e07c222ae07c6028207c602a },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_111001_ge15_ok :
    bitmaskLadderOk 9 cert_111001_ge15_u 15 cert_111001_ge15_steps = true := by
  decide +kernel

/-- **`0^q 111001` is unconditionally excluded for all `q ≥ 15`** at every column of every
left-finite Rule 30 configuration (`K = 9`, `4` stratified semigroup bitmask steps;
q >= 15 (kit: 16 -> 15)). -/
theorem not_eventually_0q_111001_ge15 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 15 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, false, false, true]) :=
  bitmaskLadder_sound hlo hzero j 9 cert_111001_ge15_u 15 cert_111001_ge15_steps cert_111001_ge15_ok q hq

/-- Single-seed center-column corollary: `0^q 111001` is excluded for all `q ≥ 15` (q >= 15 (kit: 16 -> 15)). -/
theorem not_eventually_0q_111001_ge15_center (q : Nat) (hq : 15 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, false, false, true]) :=
  bitmaskLadder_sound_center 9 cert_111001_ge15_u 15 cert_111001_ge15_steps cert_111001_ge15_ok q hq

end Ruliology.CellularAutomata.Rule30Certificates.Padded111001Ge15
