module

public import Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

/-!
# Stratified semigroup bitmask certificate for `0^q 11101` (`q ≥ 8`)

Per-family certificate data and exclusion theorem for `0^q 11101` (`∀ q ≥ 8`) across every column
of every left-finite Rule 30 configuration.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.Padded11101Ge8

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs Rule30StratifiedSemigroupLadders

set_option maxHeartbeats 4000000

private def cert_11101_ge8_u : List Bool := [true, true, true, false, true]

private def cert_11101_ge8_steps : List LadderStep := [
  { isSink := true, g := 0, mask := [true, true, true, false, true],
    R := 0x2028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028,
    Z := 0x2028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028 },
  { isSink := false, g := 0, mask := [],
    R := 0x2efbbcff6efafff9fe2fbcffb4fefdaef6ebbffffffafe7debfaf4ffbcfe2ffe2efbbcff6efafff9fe2fbcffb4fefdaefe2fbcffebfafe7ffffab7ffbfffec7f2efbbcff6efafff9fe2fbcffb4fefdaef6ebbffffffafe7debfaf4ffbcfe2ffef6ebbffffffafe7dfe2fbcfff4fefdaefe2fbcffebfafe7d6efabcffbcfaf4fd,
    Z := 0x2078a03a607a6a28e22ca0baa078f0aae068a27e69fa722868f8e02aa06c223e2078a03a607a6a28e22ca0baa078f0aae22ca0ba68f8702a69fab23aa27a602a2078a03a607a6a28e22ca0baa078f0aae068a27e69fa722868f8e02aa06c223ee068a27e69fa7228e22ca0bae078f0aae22ca0ba68f87028607aa0baa0f87038 },
  { isSink := false, g := 0, mask := [],
    R := 0x3effbfff7efafff9ffafbfffbffefdaffeefbffffffafffdfbfaffffbffeaffe3effbfff7efafff9ffafbfffbffefdafffafbffffbfafefffffabfffbfffefff3effbfff7efafff9ffafbfffbffefdaffeefbffffffafffdfbfaffffbffeaffefeefbffffffafffdffafbffffffefdafffafbffffbfafefd7efabfffbffafffd,
    Z := 0x3c7eaeba727aeae8e7aeaebeaefaf9aefe6ebefe7ffaffec7af8ee6aaeecae7e3c7eaeba727aeae8e7aeaebeaefaf9aee7aeaebe7af8f4ee7ffabffabe7a6eea3c7eaeba727aeae8e7aeaebeaefaf9aefe6ebefe7ffaffec7af8ee6aaeecae7efe6ebefe7ffaffece7aeaebeeefaf9aee7aeaebe7af8f4ec727aaebeaef87efc },
  { isSink := false, g := 0, mask := [],
    R := 0xfeffbfff7efefffdffefbfffbffeffeffeefbffffffefffdfffeffffbffeeffffeffbfff7efefffdffefbfffbffeffefffefbffffffefefffffebfffbfffeffffeffbfff7efefffdffefbfffbffeffeffeefbffffffefffdfffeffffbffeeffffeefbffffffefffdffefbffffffeffefffefbffffffefefd7efebfffbffeffff,
    Z := 0xfcfeaefe7afafbecf7eeaebebefefdeefe6ebffe7ffaffec7ffafe7eaefcef7efcfeaefe7afafbecf7eeaebebefefdeef7eeaebe7ffaf6ee7ffabffabffb6efafcfeaefe7afafbecf7eeaebebefefdeefe6ebffe7ffaffec7ffafe7eaefcef7efe6ebffe7ffaffecf7eeaebefefefdeef7eeaebe7ffaf6ec7afaaebeaefafefe },
  { isSink := true, g := 6, mask := [true, true, true, false, true, false, false, false, false, false, false],
    R := 0xfeffbffffefefffdffefbffffffeffeffeeffffffffefffffffeffffbfffeffffeffbffffefefffdffefbffffffeffefffefbffffffefefffffeffffffffeffffeffbffffefefffdffefbffffffeffeffeeffffffffefffffffeffffbfffeffffeeffffffffeffffffefbffffffeffefffefbffffffefefffefebfffbffeffff,
    Z := 0xfeffbffefefaffedffefbffffffeffeefeeffffefffefffe7ffeffffbfffeffefeffbffefefaffedffefbffffffeffeeffefbfff7ffefeeefffefffffffbeffefeffbffefefaffedffefbffffffeffeefeeffffefffefffe7ffeffffbfffeffefeeffffefffefffeffefbffffffeffefffefbfff7ffefeeefefabfffbffefffe },
  { isSink := false, g := 0, mask := [],
    R := 0xffffbffffffffffdffffbffffffeffffffffffffffffffffffffffffbfffffffffffbffffffffffdffffbffffffeffffffffbfffffffffffffffffffffffffffffffbffffffffffdffffbffffffeffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffbfffbfffffff,
    Z := 0xffffbffffffbffedffffbffffffeffffffffffffffffffff7fffffffbfffffffffffbffffffbffedffffbffffffeffffffffbfff7fffffeffffffffffffbffffffffbffffffbffedffffbffffffeffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffbfffffffffffffffbfff7fffffeffffbbfffbfffffff },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_11101_ge8_ok :
    bitmaskLadderOk 10 cert_11101_ge8_u 8 cert_11101_ge8_steps = true := by
  decide +kernel

/-- **`0^q 11101` is unconditionally excluded for all `q ≥ 8`** at every column of every
left-finite Rule 30 configuration (`K = 10`, `7` stratified semigroup bitmask steps;
q >= 8 (kit: 10 -> 8)). -/
theorem not_eventually_0q_11101_ge8 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, false, true]) :=
  bitmaskLadder_sound hlo hzero j 10 cert_11101_ge8_u 8 cert_11101_ge8_steps cert_11101_ge8_ok q hq

/-- Single-seed center-column corollary: `0^q 11101` is excluded for all `q ≥ 8` (q >= 8 (kit: 10 -> 8)). -/
theorem not_eventually_0q_11101_ge8_center (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, false, true]) :=
  bitmaskLadder_sound_center 10 cert_11101_ge8_u 8 cert_11101_ge8_steps cert_11101_ge8_ok q hq

end Ruliology.CellularAutomata.Rule30Certificates.Padded11101Ge8
