module

public import Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

/-!
# Stratified semigroup bitmask certificates for `0^q 101011` (`q ≥ 8`), `0^q 100011` (`q ≥ 13`),
`0^q 111111` (`q ≥ 14`), and `0^q 101101` and `0^q 111001` (`q ≥ 15`)

Certificate data and exclusion theorems for these padded words, across every column of every
left-finite Rule 30 configuration, with single-seed centre-column corollaries.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PaddedStratifiedSix

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs Rule30StratifiedSemigroupLadders

set_option maxHeartbeats 4000000

private def cert_101011_ge8_u : List Bool := [true, false, true, false, true, true]

private def cert_101011_ge8_steps : List LadderStep := [
  { isSink := true, g := 0, mask := [true, false, true, false, true, true],
    R := 0x20282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028,
    Z := 0x20282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028202820282028 },
  { isSink := false, g := 0, mask := [],
    R := 0xffbffefcf7bfffffffbffefbffffbf7fbdfffffdf7bffffbffbffefffeffbffffdfffffdffbfffffffbffefffefffffffffffeffffbffffff7bffffbffbffefdffbffefcf7bfffffffbffefbffffbf7fbdfffffdf7bffffbffbffefffeffbfffbdfffffdf7bffffbfffffefffeffbfffffbffeffffffffffffbffefbffbfffffffbffefcf7bfffffffbffefbffffbf7fbdfffffdf7bffffbffbffefffeffbffffdfffffdffbfffffffbffefffefffffffffffeffffbffffff7bffffbffbffefdfdfffffdffbfffffffbffefffeffffffbdfffffdf7bffffbffbffefffeffffffbdfffffdf7bffffbffbffefffeffbfffffbffefbf7bffffbf7bffefffebfbeff,
    Z := 0xe82efeb8f32d66faecb8fe7a77fd2b3ab5fef878f32df37af82c667afe6e38ea7deee9b9fa2e76faeeb8fefe66fbefbeec79fe7ef82de6fef32d772af82efe6ce82efeb8f32d66faecb8fe7a77fd2b3ab5fef878f32df37af82c667afe6e38eab5fef878f32df37aec79fe7e6eee2bbeeeb8fefef9eef57ffa2efe7be92de7fae82efeb8f32d66faecb8fe7a77fd2b3ab5fef878f32df37af82c667afe6e38ea7deee9b9fa2e76faeeb8fefe66fbefbeec79fe7ef82de6fef32d772af82efe6c7deee9b9fa2e76faeeb8fefe66fbefbeb5fef878f32df37af82d6e7afe6e79eab5fef878f32df37aec38fe7e66ea2bbeecb8fe7af32df37af32dfe7efe2c26ae },
  { isSink := false, g := 0, mask := [],
    R := 0xffbffffcf7bfffffffbffffbffffbf7ffdfffffdf7bffffbffbffeffffffbffffffffffdffbfffffffbffffffeffffffffffffffffbffffff7bfffffffbfffffffbffffcf7bfffffffbffffbffffbf7ffdfffffdf7bffffbffbffeffffffbffffdfffffdf7bffffbffffffffffffbfffffbfffffffffffffffbffffbffbfffffffbffffcf7bfffffffbffffbffffbf7ffdfffffdf7bffffbffbffeffffffbffffffffffdffbfffffffbffffffeffffffffffffffffbffffff7bfffffffbffffffffffffdffbfffffffbffffffefffffffdfffffdf7bffffbffbffffffffffffffdfffffdf7bffffbffbffffffeffbfffffbffffbf7bffffbf7bfffffffbfbeff,
    Z := 0xe82fffb8f32d66faecb8ff7a77fd2b3af5fff878f32df37af82c667aff6e38eaffeee9b9fa2e76faeeb8fffe66ffefbeec79ff7ef82de6fef32d773ff82eff6ee82fffb8f32d66faecb8ff7a77fd2b3af5fff878f32df37af82c667aff6e38eaf5fff878f32df37aec79ff7e6fee2bbeeeb8fffef9eeff7ffa2eff7be92de7fae82fffb8f32d66faecb8ff7a77fd2b3af5fff878f32df37af82c667aff6e38eaffeee9b9fa2e76faeeb8fffe66ffefbeec79ff7ef82de6fef32d773ff82eff6effeee9b9fa2e76faeeb8fffe66ffefbef5fff878f32df37af82d6f7bff6e79eaf5fff878f32df37aec38ff7e66ee2bbeecb8ff7af32df37af32dff7eff2c26ae },
  { isSink := true, g := 1, mask := [true, false, true, false, true, true, false],
    R := 0xfffffffef7ffffffffffffffffffff7ffffffffff7fffffbfffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffff7fffffffffffffffffffffef7ffffffffffffffffffff7ffffffffff7fffffbfffffefffffffffffffffffff7fffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffffffff7ffffffffff7fffffbfffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffbfffffffffffffffffffffffff7fffffbfffffffffefffffffffffffff7fffffbf7fffffffffffeff,
    Z := 0xfd7fffbaf77df6faedfeff7effff7b7ffffffefbf77dfffbfb7dee7afffffefafffeffbbfb7ff7faeffefffeeeffffbefdffff7efb7df7fef77dfffffe7ffffefd7fffbaf77df6faedfeff7effff7b7ffffffefbf77dfffbfb7dee7afffffefafffffefbf77dfffbfdffff7eefff7bbeeffefffefbfffffffb7fff7fff7dfffefd7fffbaf77df6faedfeff7effff7b7ffffffefbf77dfffbfb7dee7afffffefafffeffbbfb7ff7faeffefffeeeffffbefdffff7efb7df7fef77dfffffe7ffffefffeffbbfb7ff7faeffefffeeeffffbefffffefbf77dfffbfb7def7bfffffffbfffffefbf77dfffbedfeff7eeeff7bbeedfeff7ef77dfffbf77dff7eff7d7efe },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_101011_ge8_ok :
    bitmaskLadderOk 11 cert_101011_ge8_u 8 cert_101011_ge8_steps = true := by
  decide +kernel

/-- **`0^q 101011` is unconditionally excluded for all `q ≥ 8`** at every column of every
left-finite Rule 30 configuration (`K = 11`, `5` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_101011_ge8 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, false, true, false, true, true]) :=
  bitmaskLadder_sound hlo hzero j 11 cert_101011_ge8_u 8 cert_101011_ge8_steps cert_101011_ge8_ok q hq

/-- Single-seed center-column corollary: `0^q 101011` is excluded for all `q ≥ 8`. -/
theorem not_eventually_0q_101011_ge8_center (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, false, true, false, true, true]) :=
  bitmaskLadder_sound_center 11 cert_101011_ge8_u 8 cert_101011_ge8_steps cert_101011_ge8_ok q hq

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
left-finite Rule 30 configuration (`K = 9`, `8` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_100011_ge13 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 13 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, false, false, false, true, true]) :=
  bitmaskLadder_sound hlo hzero j 9 cert_100011_ge13_u 13 cert_100011_ge13_steps cert_100011_ge13_ok q hq

/-- Single-seed center-column corollary: `0^q 100011` is excluded for all `q ≥ 13`. -/
theorem not_eventually_0q_100011_ge13_center (q : Nat) (hq : 13 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, false, false, false, true, true]) :=
  bitmaskLadder_sound_center 9 cert_100011_ge13_u 13 cert_100011_ge13_steps cert_100011_ge13_ok q hq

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
left-finite Rule 30 configuration (`K = 9`, `5` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_111111_ge14 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 14 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, true, true, true]) :=
  bitmaskLadder_sound hlo hzero j 9 cert_111111_ge14_u 14 cert_111111_ge14_steps cert_111111_ge14_ok q hq

/-- Single-seed center-column corollary: `0^q 111111` is excluded for all `q ≥ 14`. -/
theorem not_eventually_0q_111111_ge14_center (q : Nat) (hq : 14 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, true, true, true]) :=
  bitmaskLadder_sound_center 9 cert_111111_ge14_u 14 cert_111111_ge14_steps cert_111111_ge14_ok q hq

private def cert_101101_ge15_u : List Bool := [true, false, true, true, false, true]

private def cert_101101_ge15_steps : List LadderStep := [
  { isSink := true, g := 2, mask := [true, false, true, true, false, true, false, false],
    R := 0x20208008002020002020800880202028202080082020200000208008802020282020800800202000202080088020202020208008202020002020800880202028202080080020200020208008802020282020800820202000002080088020202820208008202020002020800880202028202080080020200000208008802020282020800800202000202080088020202820208008202020000020800880202028202080080020200020208008802020202020800820202000202080088020202820208008002020002020800880202020202080082020200020208008802020282020800820202000202080088020202020208008202020000020800880202028,
    Z := 0x20200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028202000080020200020200008002020202020000800202000002000080020202820200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028202000080020200020200008002020202020000800202000002000080020202820200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028 },
  { isSink := false, g := 0, mask := [],
    R := 0x3af4ebffdaffbf9fbef9ebedf9edfffafef5e9efffffeabfdefecbbeebbff9fdfbf8e9ffdafabe9fbefbeffdcf79fff3eef9ebfcfefff897fffff9bee9fafbff3af4ebffdaffbf9fbef9ebedf9edfffafef5e9efffffeabfdefecbbeebbff9fdfef5e9efffffeabfeef9ebfccbf9fffbbefbeffddefe79f7dafaebede9fff9ab3af4ebffdaffbf9fbef9ebedf9edfffafef5e9efffffeabfdefecbbeebbff9fdfbf8e9ffdafabe9fbefbeffdcf79fff3eef9ebfcfefff897fffff9bee9fafbfffbf8e9ffdafabe9fbefbeffdcf79fff3fef5e9efffffeabffeffcbbeebbff9fffef5e9efffffeabfaef9ebfccb79fff3bef9ebedffffeabfdaffebfcebfefbb8,
    Z := 0x202060088024361aa86060684028722860e06008a07c2032c0244028603e60a8e228602a8022341aaa7060e8c068a22268606068c8242012a07c403c6020e03e202060088024361aa86060684028722860e06008a07c2032c0244028603e60a860e06008a07c203268606068402822a2aa7060e8c0a4683280226068607c202a202060088024361aa86060684028722860e06008a07c2032c0244028603e60a8e228602a8022341aaa7060e8c068a22268606068c8242012a07c403c6020e03ee228602a8022341aaa7060e8c068a22260e06008a07c2032c8244028603e60ba60e06008a07c20322860606840282222a8606068a07c20328024606860242028 },
  { isSink := false, g := 0, mask := [],
    R := 0x7ff6ffffffffbfdfffffffedffeffffffff7efffffffefffffffdfffffbffffffffeefffffffbfdffffffffddfffffffeffffffdffffffd7ffffffffefffffff7ff6ffffffffbfdfffffffedffeffffffff7efffffffefffffffdfffffbffffffff7efffffffefffeffffffddffffffffffffffdfffffff7ffffffedefffffef7ff6ffffffffbfdfffffffedffeffffffff7efffffffefffffffdfffffbffffffffeefffffffbfdffffffffddfffffffeffffffdffffffd7ffffffffeffffffffffeefffffffbfdffffffffddffffffffff7efffffffefffffffdfffffbffffffff7efffffffefffeffffffddfffffffffffffedffffeffffffffffdffffffff,
    Z := 0x60207108a024361aa86071684028722860e16018a07c2032c1244038713e60a8e228602a8067341aab7471e8c06cb22269607168c92c2012a07c403d6025e13e60207108a024361aa86071684028722860e16018a07c2032c1244038713e60a860e16018a07c203269607168412822a2ab7471e8c1b46a3280677168607c202a60207108a024361aa86071684028722860e16018a07c2032c1244038713e60a8e228602a8067341aab7471e8c06cb22269607168c92c2012a07c403d6025e13ee228602a8067341aab7471e8c06cb22260e16018a07c2032c92c4138713e60ba60e16018a07c20322960716840282222a8607168a07c2032a02471687124202a },
  { isSink := true, g := 3, mask := [true, false, true, true, false, true, false, false, false],
    R := 0xfffeffffffffbfffffffffedffefffffffffefffffffefffffffffffffbffffffffeefffffffbffffffffffdffffffffeffffffdffffffffffffffffeffffffffffeffffffffbfffffffffedffefffffffffefffffffefffffffffffffbfffffffffefffffffefffeffffffdfffffffffffffffdffffffffffffffedefffffeffffeffffffffbfffffffffedffefffffffffefffffffefffffffffffffbffffffffeefffffffbffffffffffdffffffffeffffffdffffffffffffffffeffffffffffeefffffffbffffffffffdffffffffffffefffffffefffffffffffffbfffffffffefffffffefffeffffffdffffffffffffffedffffeffffffffffdffffffff,
    Z := 0xe3f8717ee8fe3f3efb7c71e8fa6ff6beede9e37ee8fe66baedfef0be713f7fbef2fcef7eedffbe3efb7e71f8fe7cf6eaebfe71f8edfe7a3ae8fefa7fe3ffe1fee3f8717ee8fe3f3efb7c71e8fa6ff6beede9e37ee8fe66baedfef0be713f7fbeede9e37ee8fe66baebfe71f8f17df6eafb7e71f8efff7bfaedff71eceffefa2ee3f8717ee8fe3f3efb7c71e8fa6ff6beede9e37ee8fe66baedfef0be713f7fbef2fcef7eedffbe3efb7e71f8fe7cf6eaebfe71f8edfe7a3ae8fefa7fe3ffe1fef2fcef7eedffbe3efb7e71f8fe7cf6eaede9e37ee8fe66baedfef1be713fffbeede9e37ee8fe66baeb7e71f8f07cf6eafb7c71e8e8fe66bae8fe71f871fef03a },
  { isSink := false, g := 0, mask := [],
    R := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    Z := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff }
]

private theorem cert_101101_ge15_ok :
    bitmaskLadderOk 11 cert_101101_ge15_u 15 cert_101101_ge15_steps = true := by
  decide +kernel

/-- **`0^q 101101` is unconditionally excluded for all `q ≥ 15`** at every column of every
left-finite Rule 30 configuration (`K = 11`, `5` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_101101_ge15 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 15 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, false, true, true, false, true]) :=
  bitmaskLadder_sound hlo hzero j 11 cert_101101_ge15_u 15 cert_101101_ge15_steps cert_101101_ge15_ok q hq

/-- Single-seed center-column corollary: `0^q 101101` is excluded for all `q ≥ 15`. -/
theorem not_eventually_0q_101101_ge15_center (q : Nat) (hq : 15 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, false, true, true, false, true]) :=
  bitmaskLadder_sound_center 11 cert_101101_ge15_u 15 cert_101101_ge15_steps cert_101101_ge15_ok q hq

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
left-finite Rule 30 configuration (`K = 9`, `4` stratified semigroup bitmask steps). -/
theorem not_eventually_0q_111001_ge15 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 15 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, false, false, true]) :=
  bitmaskLadder_sound hlo hzero j 9 cert_111001_ge15_u 15 cert_111001_ge15_steps cert_111001_ge15_ok q hq

/-- Single-seed center-column corollary: `0^q 111001` is excluded for all `q ≥ 15`. -/
theorem not_eventually_0q_111001_ge15_center (q : Nat) (hq : 15 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, false, false, true]) :=
  bitmaskLadder_sound_center 9 cert_111001_ge15_u 15 cert_111001_ge15_steps cert_111001_ge15_ok q hq

end Ruliology.CellularAutomata.Rule30Certificates.PaddedStratifiedSix
