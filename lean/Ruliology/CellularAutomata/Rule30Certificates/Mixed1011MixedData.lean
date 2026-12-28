module
public import Ruliology.CellularAutomata.Rule30Mixed1011Schemes
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Mixed1011
def catalog : List Scheme := [
  ⟨[], [], [false, false, false, false, false, false, false], [], [true, false, true, true], false,
    [(0xffffffffffffffff, 0xa869b26ba968322b), (0xe7c6e5c66684e5c6, 0xa828a02aa820202a), (0x6746654666006546, 0xa828a02888202028), (0x6646644666006446, 0xa028a02880202028), (0x4444444444004444, 0xa028a02880202028)]⟩,
  ⟨[], [], [false, false, false, false, false, false, false, false, false], [false], [true, false, true, true], true,
    [(0xffffffffffffffff, 0xa869b06ba168322b), (0xe7c6e5c66684e5c6, 0xa028a02aa020202a), (0x6746654666006546, 0xa028a02aa020202a), (0x6646644666006446, 0x2028202820202028), (0x4444444444004444, 0x2028202820202028)]⟩,
  ⟨[true, true], [], [false, false, false, false, false, false, false], [], [true, false, true, true], true,
    [(0xe7d7e5d76695e5d7, 0xa869b06ba968322b), (0xe6d6a4566694a456, 0xa028a028a0202028), (0xc4d4845444948454, 0xa028a028a0202028), (0xc4c4844444848444, 0xa028a028a0202028), (0x4440044444040444, 0xa028a02880202028)]⟩,
  ⟨[true, true], [], [false, false, false, false, false, false, false, false, false], [false], [true, false, true, true], true,
    [(0xe7d7e5d76695e5d7, 0xa869b06ba168322b), (0xe6d6a4566694a456, 0x2028202820202028), (0xc4d4845444948454, 0x2028202820202028), (0xc4c4844444848444, 0x2028202820202028), (0x4440044444040444, 0x2028202820202028)]⟩,
  ⟨[true, true, true, true, true, true], [true], [false, false, false, false, false, false, false], [], [true, false, true, true], true,
    [(0xc6c7c4474685c447, 0xa869b06ba168322b), (0x4646444646044446, 0xa028a02880202028), (0x4444444444044444, 0xa028a02880202028), (0x4444044444040444, 0xa028a02880202028), (0x4440044444040444, 0xa028a02880202028)]⟩,
  ⟨[true, true, true, true, true, true], [true], [false, false, false, false, false, false, false, false, false], [false], [true, false, true, true], true,
    [(0xc6c7c4474685c447, 0xa869306ba168322b), (0x4646444646044446, 0x2028202820202028), (0x4444444444044444, 0x2028202820202028), (0x4444044444040444, 0x2028202820202028), (0x4440044444040444, 0x2028202820202028)]⟩,
  ⟨[false, false, false, false, false, false, false, false, false, false, false], [false], [true, true, false, false, false, false, false, false], [], [true, false, true, true], true,
    [(0xa869306ba168322b, 0xa028a22aa020222a), (0x2028202820202028, 0xa028a02880202028), (0x2028202820202028, 0xa028a02880202028), (0x2020202000202020, 0xa028a02880202028), (0x2020202000202020, 0xa028a02880202028)]⟩,
  ⟨[false, false, false, false, false, false, false, false, false], [false], [true, true, false, false, false, false, false, false, false, false], [], [true, false, true, true], true,
    [(0xa869b06ba168322b, 0x2028202a2020202a), (0xa028a02aa020202a, 0x2028202a0020202a), (0xa028a02aa020202a, 0x2028202a0020202a), (0x2028202820202028, 0x2028202800202028), (0x2028202820202028, 0x2028202800202028)]⟩,
  ⟨[false, false, false, false, false, false, false, false, false], [false], [true, true, false, false, false, false, false, false, false, false, false], [false], [true, false, true, true], true,
    [(0xa869b06ba168322b, 0x2028202820202028), (0xa028a02aa020202a, 0x2028202820202028), (0xa028a02aa020202a, 0x2028202820202028), (0x2028202820202028, 0x2020202020202020), (0x2028202820202028, 0x2020202020202020)]⟩]

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem catalog_valid : catalog.all valid = true := by decide +kernel

theorem catalog_strong : catalog.tail.all (fun b => b.strong) = true := by decide +kernel
end Ruliology.CellularAutomata.Rule30Mixed1011
