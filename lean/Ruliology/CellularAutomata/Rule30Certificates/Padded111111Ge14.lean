module

public import Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

/-!
# Stratified semigroup bitmask certificate for `0^q 111111` (`q ≥ 14`)

Per-family certificate data and exclusion theorem for `0^q 111111` (`∀ q ≥ 14`) across every column
of every left-finite Rule 30 configuration.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.Padded111111Ge14

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs Rule30StratifiedSemigroupLadders

set_option maxHeartbeats 4000000

private def cert_111111_ge14_u : List Bool := [true, true, true, true, true, true]

private def cert_111111_ge14_steps : List LadderStep := [
  { isSink := true, g := 1, mask := [true, true, true, true, true, true, false],
    R := 0x2573854ae3f3f758e133a75fe4f6f53e2573854ae3f3f758e3f3e44ba7f7353e2573854ae3f3f758e133a75fe4f6f53ee133a75fe3f3f75ae3f3a44b85f3747d,
    Z := 0x20200008002020002020000840202020202000080020200000204008002020282020000800202000202000084020202020200008002020020020000800202028 },
  { isSink := false, g := 0, mask := [],
    R := 0x2d7b9deaebfbfff8e93bbfffecfefdbe2d7b9deaebfbfff8ebfbecebbfff3dbe2d7b9deaebfbfff8e93bbfffecfefdbee93bbfffebfbfffaebfbaceb9dfb7cfd,
    Z := 0x20200008002020002020202840282020202000080020200000204028202820282020000800202000202020284028202020202028002020020020002800202028 },
  { isSink := false, g := 0, mask := [],
    R := 0x2d7b9deaebfbfff8f93bbffffcfefdbe2d7b9deaebfbfff8ebfbfcebbfff3dbe2d7b9deaebfbfff8f93bbffffcfefdbef93bbfffebfbfffaebfbbceb9dfb7cfd,
    Z := 0x20200008002020002020202840282020202000080020200000204028202820282020000800202000202020284028202020202028002020020020002800202028 },
  { isSink := true, g := 1, mask := [true, true, true, true, true, true, false],
    R := 0xefffffffefffffffffffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffffffffffffffffffffffffffefffffffefffffffffffffff,
    Z := 0xefffffffeffffefffffffffffffffeffefffffffeffffeffefffffffffffffffefffffffeffffefffffffffffffffeffffffffffeffffeffefffffffffffffff },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_111111_ge14_ok :
    bitmaskLadderOk 9 cert_111111_ge14_u 14 cert_111111_ge14_steps = true := by
  decide +kernel

/-- **`0^q 111111` is unconditionally excluded for all `q ≥ 14`** at every column of every
left-finite Rule 30 configuration (`K = 9`, `5` stratified semigroup bitmask steps;
q >= 14 (kit: 15 -> 14)). -/
theorem not_eventually_0q_111111_ge14 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 14 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, true, true, true]) :=
  bitmaskLadder_sound hlo hzero j 9 cert_111111_ge14_u 14 cert_111111_ge14_steps cert_111111_ge14_ok q hq

/-- Single-seed center-column corollary: `0^q 111111` is excluded for all `q ≥ 14` (q >= 14 (kit: 15 -> 14)). -/
theorem not_eventually_0q_111111_ge14_center (q : Nat) (hq : 14 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, true, true, true]) :=
  bitmaskLadder_sound_center 9 cert_111111_ge14_u 14 cert_111111_ge14_steps cert_111111_ge14_ok q hq

end Ruliology.CellularAutomata.Rule30Certificates.Padded111111Ge14
