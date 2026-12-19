module

public import Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

/-!
# Stratified semigroup bitmask certificate for `0^q 100011` (`q ≥ 13`)

Per-family certificate data and exclusion theorem for `0^q 100011` (`∀ q ≥ 13`) across every column
of every left-finite Rule 30 configuration.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.Padded100011Ge13

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs Rule30StratifiedSemigroupLadders

set_option maxHeartbeats 4000000

private def cert_100011_ge13_u : List Bool := [true, false, false, false, true, true]

private def cert_100011_ge13_steps : List LadderStep := [
  { isSink := true, g := 0, mask := [true, false, false, true, true, true],
    R := 0x20200008202020002020000820202028202000082020200020202008002020282020000820202000202000082020202820200008202020082020000800202028,
    Z := 0x20200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028 },
  { isSink := false, g := 0, mask := [],
    R := 0x7de6de9bbff5a7d6edeedfffffa7fbed7de6de9bbff5a7d6bff5ff49dfefeefb7de6de9bbff5a7d6edeedfffffa7fbededeedfffbff5a7debff5df49def5efef,
    Z := 0x60204008802420122820516840202220602040088024201280244008512a20a8602040088024201228205168402022202820516880242012802440084024202a },
  { isSink := true, g := 1, mask := [true, false, false, true, true, true, false],
    R := 0x7de6debbbffda7d6edeedfffffaffbed7de6debbbffda7d6bffdff69dfefeefb7de6debbbffda7d6edeedfffffaffbededeedfffbffda7debffddf69defdefef,
    Z := 0x60204008802420122860516840282220602040088024201280244028512a60a8602040088024201228605168402822202860516880242012802440284024202a },
  { isSink := false, g := 0, mask := [],
    R := 0x7df6defbffffa7d6edfedfffffafffff7df6defbffffa7d6ffffff69dffffeff7df6defbffffa7d6edfedfffffafffffedfedfffffffa7deffffdf69deffffef,
    Z := 0x60204008802420122860516840282220602040088024201280244028513a60a8602040088024201228605168402822202860516880242012802440284024202a },
  { isSink := true, g := 0, mask := [true, false, false, true, true, true],
    R := 0x7df6fefbffffa7deedfeffffffafffff7df6fefbffffa7deffffff69fffffeff7df6fefbffffa7deedfeffffffafffffedfeffffffffa7deffffff69feffffef,
    Z := 0x60206008802420122860716840282220602060088024201280244028713a60a8602060088024201228607168402822202860716880242012802440286024202a },
  { isSink := false, g := 0, mask := [],
    R := 0x7ff7ffffffffefdfefffffffffefffff7ff7ffffffffefdfffffffffffffffff7ff7ffffffffefdfefffffffffefffffefffffffffffefdfffffffffffffffef,
    Z := 0x60206008802420122860716840282220602060088024201280244038713a60a8602060088024201228607168402822202860716880242012802440286024202a },
  { isSink := true, g := 1, mask := [true, false, false, true, true, true, false],
    R := 0x7fffffffffffefffefffffffffefffff7fffffffffffefffffffffffffffffff7fffffffffffefffefffffffffefffffefffffffffffefffffffffffffffffef,
    Z := 0x7d7efebaf27ce4faedffff7fefeb7b3e7d7efebaf27ce4faf27cef7afffffefa7d7efebaf27ce4faedffff7fefeb7b3eedffff7ff27ce5fef27cef7afe7c7fee },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_100011_ge13_ok :
    bitmaskLadderOk 9 cert_100011_ge13_u 13 cert_100011_ge13_steps = true := by
  decide +kernel

/-- **`0^q 100011` is unconditionally excluded for all `q ≥ 13`** at every column of every
left-finite Rule 30 configuration (`K = 9`, `8` stratified semigroup bitmask steps;
q >= 13 (kit: 14 -> 13)). -/
theorem not_eventually_0q_100011_ge13 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 13 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, false, false, false, true, true]) :=
  bitmaskLadder_sound hlo hzero j 9 cert_100011_ge13_u 13 cert_100011_ge13_steps cert_100011_ge13_ok q hq

/-- Single-seed center-column corollary: `0^q 100011` is excluded for all `q ≥ 13` (q >= 13 (kit: 14 -> 13)). -/
theorem not_eventually_0q_100011_ge13_center (q : Nat) (hq : 13 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, false, false, false, true, true]) :=
  bitmaskLadder_sound_center 9 cert_100011_ge13_u 13 cert_100011_ge13_steps cert_100011_ge13_ok q hq

end Ruliology.CellularAutomata.Rule30Certificates.Padded100011Ge13
