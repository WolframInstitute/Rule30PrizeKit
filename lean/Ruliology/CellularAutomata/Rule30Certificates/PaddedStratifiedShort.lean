module

public import Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

/-!
# Stratified semigroup bitmask certificates for `0^q 1111` (`q ≥ 7`), `0^q 11101`, `0^q 11111`
(`q ≥ 8`) and `0^q 1^8` (`q ≥ 16`)

Certificate data and exclusion theorems for these padded words, across every column of every
left-finite Rule 30 configuration, with single-seed centre-column corollaries.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PaddedStratifiedShort

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs Rule30StratifiedSemigroupLadders

set_option maxHeartbeats 4000000

private def cert_1111_ge7_u : List Bool := [true, true, true, true]

private def cert_1111_ge7_steps : List LadderStep := [
  { isSink := true, g := 0, mask := [true, true, true, true],
    R := 0x282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8282828a8,
    Z := 0x20282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028 },
  { isSink := false, g := 0, mask := [],
    R := 0x7dfffefafefbfefbfdbffefffefffcffbffffffbfefbfffafafbfefbfeffbefebffffefbfffbfefbfdbffefffefffcbffdbffefffafbfffefefbfeeffffbfefd7dfffefafefbfefbfdbffefffefffcffbffffffbfefbfffafafbfefbfeffbefebffffffbfefbfffafdbffefffefffcbffdbffefffafbfffefffbfefffefbfefd7dfffefafefbfefbfdbffefffefffcffbffffffbfefbfffafafbfefbfeffbefebffffefbfffbfefbfdbffefffefffcbffdbffefffafbfffefefbfeeffffbfefdbffffefbfffbfefbfdbffefffefffcbfbffffffbfefbfffafafbfefbfeffbefebffffffbfefbfffafdbffefffefffcbffdbffefffefbfffafefbfefffefbfeff,
    Z := 0x7d7eeebaf27ae2fae5beee3efefffcfebf7efefafefafffafaf8ee6aeeedbe7e3dfefefaf37ae2fae5beee3efefbf8bef5beee3efaf8f5fefefafeeafe7a7ee87d7eeebaf27ae2fae5beee3efefffcfebf7efefafefafffafaf8ee6aeeedbe7ebf7efefafefafffaf5beee3eeefbf8bee5beee3efaf9f5fef37aee3efefafefc7d7eeebaf27ae2fae5beee3efefffcfebf7efefafefafffafaf8ee6aeeedbe7e3dfefefaf37ae2fae5beee3efefbf8bef5beee3efaf8f5fefefafeeafe7a7ee83dfefefaf37ae2fae5beee3efefbf8bebf7efefafefafffafaf8ee7aeeedbe7ebf7efefafefafffae5beee3eeefbf8bee5beee3efefafffaf27aee3eeef87efe },
  { isSink := false, g := 0, mask := [],
    R := 0xfffffefffffffffbfffffefffefffefffffffffffffffffffafbfefffefffeffbffffefffffffffbfffffefffefffdfffffffefffafffffffffffefffffffefffffffefffffffffbfffffefffefffefffffffffffffffffffafbfefffefffefffffffffffffffffffffffefffefffebffffffefffffbfffffffffefffefffefdfffffefffffffffbfffffefffefffefffffffffffffffffffafbfefffefffeffbffffefffffffffbfffffefffefffdfffffffefffafffffffffffefffffffeffbffffefffffffffbfffffefffefffdfffffffffffffffffffafffefffefffefffffffffffffffffffffffefffefffcbffffffefffffffffffffffefffefbfeff,
    Z := 0x7d7eeebafb7ffafae7feeebefefffeffff7efefffffffffffaf9ee6aeefdfe7ebdfefefff3fefffaf7feeebefefff9fefffeeebefafff5fefffffefafe7e7efa7d7eeebafb7ffafae7feeebefefffeffff7efefffffffffffaf9ee6aeefdfe7eff7efefffffffffffffeeebeeefbfebef7feeebefff9f7fff3feeefefefffefc7d7eeebafb7ffafae7feeebefefffeffff7efefffffffffffaf9ee6aeefdfe7ebdfefefff3fefffaf7feeebefefff9fefffeeebefafff5fefffffefafe7e7efabdfefefff3fefffaf7feeebefefff9feff7efefffffffffffaffee7aeefdfeffff7efefffffffffff7feeebeeefbf8bee7feeebefffffffffb7feebeeef97efe },
  { isSink := true, g := 1, mask := [true, true, true, true, false],
    R := 0xfffffefffffffffffffffefffefffefffffffffffffffffffefffefffefffefffffffefffffffffffffffefffefffffffffffefffefffffffffffefffffffefffffffefffffffffffffffefffefffefffffffffffffffffffefffefffefffefffffffffffffffffffffffefffefffefffffffefffffffffffffffefffefffefffffffefffffffffffffffefffefffefffffffffffffffffffefffefffefffefffffffefffffffffffffffefffefffffffffffefffefffffffffffefffffffefffffffefffffffffffffffefffefffffffffffffffffffffffefffefffefffefffffffffffffffffffffffefffefffefffffffefffffffffffffffefffefffeff,
    Z := 0xfffefefefffffffefffefefefefffefffffefffffffffffffefffefefefffefefffffefffffefffefffefefefefffffefffefefefefffffefffffefefffefefefffefefefffffffefffefefefefffefffffefffffffffffffefffefefefffefefffefffffffffffffffefefefefffefefffefefefffffffffffefefefefffefefffefefefffffffefffefefefefffefffffefffffffffffffefffefefefffefefffffefffffefffefffefefefefffffefffefefefefffffefffffefefffefefefffffefffffefffefffefefefefffffefffefffffffffffffefffefefefffefffffefffffffffffffffefefefefffefefffefefefffffffffffffefefefffefe },
  { isSink := false, g := 0, mask := [],
    R := 0xfffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xfffffffffffffffefffffffefefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffefffffffefefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffffffefffffefffffffffffffffffefffffffefefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffefffffffeffffffffffffffffffffffff },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_1111_ge7_ok :
    bitmaskLadderOk 11 cert_1111_ge7_u 7 cert_1111_ge7_steps = true := by
  decide +kernel

/-- **`0^q 1111` is unconditionally excluded for all `q ≥ 7`** at every column of every
left-finite Rule 30 configuration (`K = 11`, `6` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_1111_ge7 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 7 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, true]) :=
  bitmaskLadder_sound hlo hzero j 11 cert_1111_ge7_u 7 cert_1111_ge7_steps cert_1111_ge7_ok q hq

/-- Single-seed center-column corollary: `0^q 1111` is excluded for all `q ≥ 7`. -/
theorem not_eventually_0q_1111_ge7_center (q : Nat) (hq : 7 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, true]) :=
  bitmaskLadder_sound_center 11 cert_1111_ge7_u 7 cert_1111_ge7_steps cert_1111_ge7_ok q hq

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
left-finite Rule 30 configuration (`K = 10`, `7` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_11101_ge8 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, false, true]) :=
  bitmaskLadder_sound hlo hzero j 10 cert_11101_ge8_u 8 cert_11101_ge8_steps cert_11101_ge8_ok q hq

/-- Single-seed center-column corollary: `0^q 11101` is excluded for all `q ≥ 8`. -/
theorem not_eventually_0q_11101_ge8_center (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, false, true]) :=
  bitmaskLadder_sound_center 10 cert_11101_ge8_u 8 cert_11101_ge8_steps cert_11101_ge8_ok q hq

private def cert_11111_ge8_u : List Bool := [true, true, true, true, true]

private def cert_11111_ge8_steps : List LadderStep := [
  { isSink := true, g := 1, mask := [true, true, true, true, true, false],
    R := 0x20a5021802a0f001a0a5021a22f0a22120a5021802a4f00802a0220a02f0a22820a5021802a0f401a2a5421aa2f0a021a0a5021a02a0e00802a4220a02a0a23820a5021802a0f001a0a5021a22f0a22120a5021802a4f00802a0220a02f0a22820a5021802a4f008a0a5021a22e0a021a2a5421a02a0f00802a0025a02a4a23820a5021802a0f001a0a5021a22f0a22120a5021802a4f00802a0220a02f0a22820a5021802a0f401a2a5421aa2f0a021a0a5021a02a0e00802a4220a02a0a23820a5021802a0f401a2a5421aa2f0a02120a5021802a4f00802a0220a02f0a22920a5021802a4f008a0a5021a22e0a021a0a5021a02a4f00802a0021a02a0a228,
    Z := 0x20200008002020002020000800202020202000080020200000200008002020282020000800202000202040080020202020200008002020000020000800202028202000080020200020200008002020202020000800202000002000080020202820200008002020002020000800202020202040080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028202000080020200020204008002020202020000800202000002000080020202820200008002020002020400800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028 },
  { isSink := false, g := 0, mask := [],
    R := 0x30ad033812a8f821a0a503ba23f8a2a120ad03381aacf02812a8232a03f0a32830ad033812a8fc21a2a543baa3f8a8a1a0ad039a12a8e0281aac232a03a8a33830ad033812a8f821a0a503ba23f8a2a120ad03381aacf02812a8232a03f0a32820ad03381aacf028a0ad039a23e8a021a2a543ba1aa8f02812a803fa03aca33830ad033812a8f821a0a503ba23f8a2a120ad03381aacf02812a8232a03f0a32830ad033812a8fc21a2a543baa3f8a8a1a0ad039a12a8e0281aac232a03a8a33830ad033812a8fc21a2a543baa3f8a8a120ad03381aacf02812a8232a03f0a32920ad03381aacf028a0a5039a23e8a021a0a503ba1aacf02812a8039a03a8a328,
    Z := 0x20200008002020002020002800282020202000080020200000200028002020282020000800202000202040280028202020200008002020000020002800202028202000080020200020200028002820202020000800202000002000280020202820200008002020002020000800282020202040280020200000200028002020282020000800202000202000280028202020200008002020000020002800202028202000080020200020204028002820202020000800202000002000280020202820200008002020002020402800282020202000080020200000200028002020282020000800202000202000080028202020200028002020000020000800202028 },
  { isSink := false, g := 0, mask := [],
    R := 0x30ad033812acf821a0a503ba23f8a2a120ad03381aacf02c12a8232a03f0a32930ad033812acfc21a2e543baa3f8a8a1a0ad039a12a8e0281aac232a03aca33830ad033812acf821a0a503ba23f8a2a120ad03381aacf02c12a8232a03f0a32920ad03381aacf02ca0ad039a23e8a021a2e543ba1aa8f02812ac03fa03aca33830ad033812acf821a0a503ba23f8a2a120ad03381aacf02c12a8232a03f0a32930ad033812acfc21a2e543baa3f8a8a1a0ad039a12a8e0281aac232a03aca33830ad033812acfc21a2e543baa3f8a8a120ad03381aacf02c12a8232a03f0a32920ad03381aacf02ca0a5039a23e8a021a0a503ba1aacf02c12ac039a03a8a328,
    Z := 0x20200008002020002020002800282020202000080020200000200028002020282020000800202000206040280028202020200008002020000020002800202028202000080020200020200028002820202020000800202000002000280020202820200008002020002020000800282020206040280020200000200028002020282020000800202000202000280028202020200008002020000020002800202028202000080020200020604028002820202020000800202000002000280020202820200008002020002060402800282020202000080020200000200028002020282020000800202000202000080028202020200028002020000020000800202028 },
  { isSink := true, g := 2, mask := [true, true, true, true, true, false, false],
    R := 0x30ad033812acf821a0ad03ba23f8a2a120ad03381aacf02c12a8232a03f8a32930ad033812acfc21a2ed43baa3f8a8a1a0ad03ba12a8e0281aac232a03aca33830ad033812acf821a0ad03ba23f8a2a120ad03381aacf02c12a8232a03f8a32920ad03381aacf02ca0ad03ba23e8a021a2ed43ba1aa8f02812ac03fa03aca33830ad033812acf821a0ad03ba23f8a2a120ad03381aacf02c12a8232a03f8a32930ad033812acfc21a2ed43baa3f8a8a1a0ad03ba12a8e0281aac232a03aca33830ad033812acfc21a2ed43baa3f8a8a120ad03381aacf02c12a8232a03f8a32920ad03381aacf02ca0ad03ba23e8a021a0ad03ba1aacf02c12ac03ba03a8a328,
    Z := 0x20200008002020002020002800282020202000080020200000200028002820282020000800202000206040280028202020200028002020000020002800202028202000080020200020200028002820202020000800202000002000280028202820200008002020002020002800282020206040280020200000200028002020282020000800202000202000280028202020200008002020000020002800282028202000080020200020604028002820202020002800202000002000280020202820200008002020002060402800282020202000080020200000200028002820282020000800202000202000280028202020200028002020000020002800202028 },
  { isSink := false, g := 0, mask := [],
    R := 0x30ad033812acf821a0ad03ba23f8a2a130ad03381aacf82c12a8232a03f8a32930ad03381aacfc21a2ed43baa3f8a8a1a0ad03ba12a8e8281aac23aa03aca33830ad033812acf821a0ad03ba23f8a2a130ad03381aacf82c12a8232a03f8a32930ad03381aacf82ca0ad03ba23e8a021a2ed43ba1aa8f0281aac03fa03aca33830ad033812acf821a0ad03ba23f8a2a130ad03381aacf82c12a8232a03f8a32930ad03381aacfc21a2ed43baa3f8a8a1a0ad03ba12a8e8281aac23aa03aca33830ad03381aacfc21a2ed43baa3f8a8a130ad03381aacf82c12a823aa03f8a32930ad03381aacf82ca0ad03ba23e8a021a0ad03ba1aacf82c12ac03ba03a8a328,
    Z := 0x20200008002020002020002800282020202000080020200000200028002820282020000800202000206040280028202020200028002020000020002800202028202000080020200020200028002820202020000800202000002000280028202820200008002020002020002800282020206040280020200000200028002020282020000800202000202000280028202020200008002020000020002800282028202000080020200020604028002820202020002800202000002000280020202820200008002020002060402800282020202000080020200000200028002820282020000800202000202000280028202020200028002020000020002800202028 },
  { isSink := true, g := 1, mask := [true, true, true, true, true, false],
    R := 0xf6ffe77ff6fffe7fe6ffe7ffe7fff6fff6ffe77ffefffe7ff6ffe77fe7fff77ff6ffe77ffefffe7fe6ffe7ffe7fffeffe6ffe7fff6fffe7ffeffe7ffe7fff77ff6ffe77ff6fffe7fe6ffe7ffe7fff6fff6ffe77ffefffe7ff6ffe77fe7fff77ff6ffe77ffefffe7fe6ffe7ffe7fff67fe6ffe7fffefff67ffeffe7ffe7fff77ff6ffe77ff6fffe7fe6ffe7ffe7fff6fff6ffe77ffefffe7ff6ffe77fe7fff77ff6ffe77ffefffe7fe6ffe7ffe7fffeffe6ffe7fff6fffe7ffeffe7ffe7fff77ff6ffe77ffefffe7fe6ffe7ffe7fffefff6ffe77ffefffe7ff6ffe7ffe7fff77ff6ffe77ffefffe7fe6ffe7ffe7fff67fe6ffe7fffefffe7ff6ffe7ffe7fff77f,
    Z := 0xe07ce23ae0fe723ae07ce23ae27cf6bae07ce23ae8fe723ae07ce23ae27c723ee07ce27ee87c7a3ae07ce23ae27c76fae27ce23ae0fc723ae8fee23ae27c723ae07ce23ae0fe723ae07ce23ae27cf6bae07ce23ae8fe723ae07ce23ae27c723ee07ce23ae8fe723ae27ce23ae27cf23ae07ce23aec7e723ae87ce2bae2fe723ae07ce23ae0fe723ae07ce23ae27cf6bae07ce23ae8fe723ae07ce23ae27c723ee07ce27ee87c7a3ae07ce23ae27c76fae27ce23ae0fc723ae8fee23ae27c723ae07ce27ee87c7a3ae07ce23ae27c76fae07ce23ae8fe723ae0fce23ae27c723ee07ce23ae8fe723ae07ce23ae27c723ae07ce23ae8fe723ae0fee23ae27c723a },
  { isSink := false, g := 0, mask := [],
    R := 0xf7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7fffffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f,
    Z := 0xf7fdff7fedfffffefb7ffffefafffeffebffe7ffeffffebffffffbbffffff7bfeffdf7fffdfffffffbfffffffb7ff7fffffefffbffff7bfbeffffaffe7ffffbff7fdff7fedfffffefb7ffffefafffeffebffe7ffeffffebffffffbbffffff7bfebffe7ffeffffebffffefffbff7df6fefbffffffffff7ebffdfffffef7fffafff7fdff7fedfffffefb7ffffefafffeffebffe7ffeffffebffffffbbffffff7bfeffdf7fffdfffffffbfffffffb7ff7fffffefffbffff7bfbeffffaffe7ffffbfeffdf7fffdfffffffbfffffffb7ff7ffebffe7ffeffffebfffffffbffffff7ffebffe7ffeffffebffbfefffbfb7df6fefb7ffffeeffffebfedfffffbfffffb7b },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_11111_ge8_ok :
    bitmaskLadderOk 11 cert_11111_ge8_u 8 cert_11111_ge8_steps = true := by
  decide +kernel

/-- **`0^q 11111` is unconditionally excluded for all `q ≥ 8`** at every column of every
left-finite Rule 30 configuration (`K = 11`, `8` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_11111_ge8 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, true, true]) :=
  bitmaskLadder_sound hlo hzero j 11 cert_11111_ge8_u 8 cert_11111_ge8_steps cert_11111_ge8_ok q hq

/-- Single-seed center-column corollary: `0^q 11111` is excluded for all `q ≥ 8`. -/
theorem not_eventually_0q_11111_ge8_center (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, true, true]) :=
  bitmaskLadder_sound_center 11 cert_11111_ge8_u 8 cert_11111_ge8_steps cert_11111_ge8_ok q hq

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
left-finite Rule 30 configuration (`K = 9`, `2` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_1pow8_ge16 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 16 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, true, true, true, true, true]) :=
  bitmaskLadder_sound hlo hzero j 9 cert_1pow8_ge16_u 16 cert_1pow8_ge16_steps cert_1pow8_ge16_ok q hq

/-- Single-seed center-column corollary: `0^q 11111111` is excluded for all `q ≥ 16`. -/
theorem not_eventually_0q_1pow8_ge16_center (q : Nat) (hq : 16 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, true, true, true, true, true]) :=
  bitmaskLadder_sound_center 9 cert_1pow8_ge16_u 16 cert_1pow8_ge16_steps cert_1pow8_ge16_ok q hq

end Ruliology.CellularAutomata.Rule30Certificates.PaddedStratifiedShort
