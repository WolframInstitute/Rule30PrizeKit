module

public import Ruliology.CellularAutomata.Rule30LayeredSemigroupLadders

/-!
# Multi-layer stratified semigroup certificate for `0^q 111011` (`q ≥ 15`)

Per-family certificate data and exclusion theorem for `0^q 111011` (`∀ q ≥ 15`) across every column
of every left-finite Rule 30 configuration.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.Padded111011Ge15

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs Rule30LayeredSemigroupLadders

set_option maxHeartbeats 80000000
set_option maxRecDepth 100000

private def cert_111011_ge15_u : List Bool := [true, true, true, false, true, true]

private def cert_111011_ge15_steps : List MLStep := [
  { isSink := true, g := 2, mask := [true, true, true, false, true, true, false, false],
    D := { base := 0x20200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028202000080020200020200008002020202020000800202000002000080020202820200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028202000080020200020200008002020202020000800202000002000080020202820200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028, hi := [.empty, .empty] },
    R := { base := 0x20200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028202000080020200020200008002020202020000800202000002000080020202820200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028202000080020200020200008002020202020000800202000002000080020202820200008002020002020000800202020202000080020200000200008002020282020000800202000202000080020202020200008002020000020000800202028, hi := [.empty, .empty] },
    Z := { base := 0x20200000002020002020000000202020202000000020000000200000002020000020000000202000000000000020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020002000200000002020002000000000200020202000000020000000200000002020202000000000200000002000000020202020000000002000000020000000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020, hi := [.empty, .empty] } },
  { isSink := false, g := 0, mask := [],
    D := { base := 0xd7dffff7ffdfdfffdfdfffd7fedfdfdfdfdffff7ffdfdfffffdffff7ffd7d7d7dfdffff7ffdfdfffdfdfffd7ffdfdfdfdfdfffd7ffdfdff7ffdffef7d7dfdfd7d7dffff7ffdfdfffdfdffff7ffdfdfdfdfdfdff7ffdfdfffffdfdff7ffd7d7d7dfdfd7f7ffdfdfffdfdfffd7dfdfdfdfdfdfffd7ffdfdfffffdffff7ffdfded7d7dffff7ffdfdfffdfdfffd7fedfdfdfdfdffff7ffdfdfffffdfdff7ffd7d7d7dfdffff7ffdfdfffdfdfffd7ffdfdfdfdfdfffd7ffdfdff7ffdffef7d7dfdfd7dfdffff7ffdfdfffdfdfffd7ffdfdfdfdfdfd7f7ffdfdfffffdfdff7ffd7d7d7dfdfdff7ffdfdfffdfdfffd7dfdfdfdfdfdfffd7ffdfdfffffdfffd7ffdfdf57, hi := [(.node 3437 (.node 1389 (.node 933 (.node 365 (.node 237 .empty .empty) .empty) (.node 1261 .empty .empty)) (.node 2413 (.node 2285 (.node 1957 .empty .empty) .empty) (.node 2981 .empty .empty))) (.node 6381 (.node 5357 (.node 5029 (.node 4333 .empty .empty) .empty) (.node 5485 .empty .empty)) (.node 7077 (.node 6509 .empty .empty) (.node 7533 .empty .empty)))), (.node 19693 (.node 12325 (.node 4133 (.node 3309 .empty .empty) .empty) (.node 18597 (.node 14501 .empty .empty) .empty)) (.node 28709 (.node 22693 (.node 20517 .empty .empty) .empty) (.node 30885 .empty .empty)))] },
    R := { base := 0xf7ffffffffffffffffffffdffefffffffffffffffffffffffffffffffff7f7ffffffffffffffffffffffffdfffffffffffffffdffffffff7fffffeffd7fffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7f7ffffffd7ffffffffffffffffdfdfffffffffffffdffffffffffffffffffffffefff7fffffffffffffffffffffffeffffffffffffffffffffffffffdffffff7f7ffffffffffffffffffffffffdfffffffffffffffdffffffff7fffffeffd7ffffffffffffffffffffffffffffdfffffffffffffd7ffffffffffffffdffffff7f7ffffffffffffffffffffffffdfdfffffffffffffdfffffffffffffffdfffffff7f, hi := [(.node 2413 (.node 1261 (.node 365 .empty .empty) (.node 1957 .empty .empty)) (.node 5357 (.node 4133 .empty .empty) (.node 6509 .empty .empty))), (.node 19693 (.node 14501 (.node 3309 .empty .empty) (.node 18597 .empty .empty)) (.node 30885 (.node 22693 .empty .empty) .empty))] },
    Z := { base := 0x20200000002000000000000000002000200000000020000000200020002020000020000000200000000000000020000000000000002000000020000000202020200000000020000000200000002020000000200000200000000000200000002000200000002000000000000000200000000000000020000000200000002020202000000000200000000000000000200020000000002000000020002000202000002000000000000000000000002000000000000000200000000000200020002020000000002000000020000000200000000000000020000000000020000000200000000000200000000000000000000000000000002000000020000000202020, hi := [(.node 2885 (.node 1861 (.node 837 (.node 365 .empty .empty) .empty) (.node 2413 .empty .empty)) (.node 6981 (.node 6509 (.node 4933 .empty .empty) .empty) (.node 8005 .empty .empty))), .empty] } },
  { isSink := false, g := 0, mask := [],
    D := { base := 0x0, hi := [.empty, (.node 18469 (.node 10405 (.node 6309 (.node 4461 (.node 1701 .empty .empty) .empty) (.node 8357 (.node 7405 .empty .empty) .empty)) (.node 15597 (.node 12653 (.node 11501 .empty .empty) .empty) (.node 18085 .empty .empty))) (.node 26789 (.node 23789 (.node 23717 (.node 20845 .empty .empty) .empty) (.node 24741 .empty .empty)) (.node 31981 (.node 29037 (.node 27885 .empty .empty) .empty) (.node 32421 .empty .empty))))] },
    R := { base := 0xf7ffffffffffffffffffffdffefffffffffffffffffffffffffffffffff7f7ffffffffffffffffffffffffdfffffffffffffffdffffffff7fffffeffd7fffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7f7fffffff7ffffffffffffffffdfdfffffffffffffdffffffffffffffffffffffefff7fffffffffffffffffffffffeffffffffffffffffffffffffffdffffff7f7ffffffffffffffffffffffffdfffffffffffffffdffffffff7fffffeffd7ffffffffffffffffffffffffffffdffffffffffffff7ffffffffffffffdffffff7f7ffffffffffffffffffffffffdfdfffffffffffffdfffffffffffffffdfffffff7f, hi := [(.node 4133 (.node 1957 .empty .empty) (.node 6309 .empty .empty)), (.node 18597 (.node 10405 (.node 8357 (.node 1701 .empty .empty) .empty) (.node 18469 (.node 18085 .empty .empty) .empty)) (.node 26789 (.node 24741 (.node 23717 .empty .empty) .empty) (.node 32421 .empty .empty)))] },
    Z := { base := 0x200000002000000020000000200020002000000020002000200020002020000020000000202000000000000020000000200000002000000020000000202020202000000020000000200000002000200020000000200000000000000020000000200000002020002000000000200000000000000020000000200000002000200000000000200000002000200020000000000000002000000020002000202000002000000000200000000000002000000020000000200000000000000020002020200000002000000020000000200020002020000020000000000000002000000020000000202000200000000020000000000000002000000020000000200000, hi := [(.node 6765 (.node 4549 .empty .empty) .empty), .empty] } },
  { isSink := false, g := 0, mask := [],
    D := { base := 0x0, hi := [.empty, (.node 20645 .empty .empty)] },
    R := { base := 0xf7ffffffffffffffffffffdffefffffffffffffffffffffffffffffffff7f7ffffffffffffffffffffffffdfffffffffffffffdffffffff7fffffeffd7fffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7f7fffffff7ffffffffffffffffdfdfffffffffffffdffffffffffffffffffffffefff7fffffffffffffffffffffffeffffffffffffffffffffffffffdffffff7f7ffffffffffffffffffffffffdfffffffffffffffdffffffff7fffffeffd7ffffffffffffffffffffffffffffdffffffffffffff7ffffffffffffffdffffff7f7ffffffffffffffffffffffffdfdfffffffffffffdfffffffffffffffdfffffff7f, hi := [(.node 4133 (.node 1957 .empty .empty) (.node 6309 .empty .empty)), (.node 18597 (.node 10405 (.node 8357 (.node 1701 .empty .empty) .empty) (.node 18469 (.node 18085 .empty .empty) .empty)) (.node 24741 (.node 23717 (.node 20645 .empty .empty) .empty) (.node 32421 (.node 26789 .empty .empty) .empty)))] },
    Z := { base := 0x0, hi := [.empty, .empty] } },
  { isSink := true, g := 3, mask := [true, true, true, false, true, true, false, false, false],
    D := { base := 0x800000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000002000000000000000000000000000000000000000000000002000000000000000000000000000000000000800000000000000000000000000000000000000000020000000000000000000000000, hi := [(.node 4773 (.node 1189 (.node 677 .empty .empty) (.node 2725 .empty .empty)) (.node 6821 (.node 5285 .empty .empty) .empty)), (.node 15525 (.node 7845 (.node 4005 (.node 2213 (.node 165 (.node 37 .empty .empty) (.node 2085 .empty .empty)) (.node 3749 (.node 3237 .empty .empty) .empty)) (.node 6053 (.node 5797 (.node 4261 .empty .empty) .empty) (.node 7333 (.node 6181 .empty .empty) .empty))) (.node 11941 (.node 9893 (.node 8229 (.node 8101 .empty .empty) .empty) (.node 11429 (.node 10277 .empty .empty) .empty)) (.node 13989 (.node 12453 (.node 12197 .empty .empty) .empty) (.node 14373 (.node 14245 .empty .empty) .empty)))) (.node 24613 (.node 20389 (.node 16549 (.node 16293 (.node 16037 .empty .empty) (.node 16421 .empty .empty)) (.node 20133 (.node 19621 .empty .empty) .empty)) (.node 22565 (.node 22437 (.node 22181 .empty .empty) .empty) (.node 24485 (.node 24229 .empty .empty) .empty))) (.node 28837 (.node 27813 (.node 26661 (.node 26277 .empty .empty) .empty) (.node 28581 (.node 28325 .empty .empty) .empty)) (.node 30757 (.node 30629 (.node 30373 .empty .empty) .empty) (.node 32677 (.node 31909 .empty .empty) .empty)))))] },
    R := { base := 0xf7fffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffd7fffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffefff7fffffffffffffffffffffffeffffffffffffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffd7fffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffff7ffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7f, hi := [.empty, .empty] },
    Z := { base := 0x20200000002020202020002000202020202000000020002000200020002020000020200000202000000000200020002020202000002000200020000000202020202000000020202020200000002020200020200000200000000000200020002000202000002020002000002000200020202020000020002000200020002020202000200000200020002000200020202020000000002000200020002000202000002000000000200020000000002000200020200000200000000000200020002020200000002020202020000000200020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020, hi := [.empty, .empty] } },
  { isSink := false, g := 0, mask := [],
    D := { base := 0x8000000000000000000000001000000000000000000000000000000000008000000000000000000000000000000000000000000000000080000010028000000080000000000000000000000000000000000000000000000000020000000080000000800000000000000000020000000000000000000000000000000000001000800000000000000000000000100000000000000000000000000200000000800000000000000000000000000000000000000000000000008000001002800000000000000000000000000000000000000000008000000000000002000000008000000000000000000000000002000000000000000000000000000000000000080, hi := [.empty, .empty] },
    R := { base := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, hi := [.empty, .empty] },
    Z := { base := 0x0, hi := [.empty, .empty] } }
]

private theorem cert_111011_ge15_ok :
    mlLadderOk 11 2 cert_111011_ge15_u 15 cert_111011_ge15_steps = true := by
  decide +kernel

/-- **`0^q 111011` is unconditionally excluded for all `q ≥ 15`** at every column of every
left-finite Rule 30 configuration (`widths = [11, 13, 15]`, `6` multi-layer stratified
semigroup steps; q >= 15 (kit: 18 -> 15)). -/
theorem not_eventually_0q_111011_ge15 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 15 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ [true, true, true, false, true, true]) :=
  mlLadder_sound hlo hzero j 11 2 cert_111011_ge15_u 15 cert_111011_ge15_steps cert_111011_ge15_ok q hq

/-- Single-seed center-column corollary: `0^q 111011` is excluded for all `q ≥ 15` (q >= 15 (kit: 18 -> 15)). -/
theorem not_eventually_0q_111011_ge15_center (q : Nat) (hq : 15 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ [true, true, true, false, true, true]) :=
  mlLadder_sound_center 11 2 cert_111011_ge15_u 15 cert_111011_ge15_steps cert_111011_ge15_ok q hq

end Ruliology.CellularAutomata.Rule30Certificates.Padded111011Ge15
