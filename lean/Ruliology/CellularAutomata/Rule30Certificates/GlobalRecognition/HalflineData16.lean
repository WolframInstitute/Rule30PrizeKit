module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 140, rule 41, onset 4. -/
def cert140 : Cert := { r := 41, L := 3, R := 6, M := 2, onset := 4, word := [some false, some true, some false, some true, some false, some true, some false, some true], sets := [
  [[[0, 0, 0]], [], [], [[0, 0, 0]], [[0, 0, 0], [0, 0, 1]], [], [], [[0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]], [], [], [[0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]], [[0, 0, 0], [0, 1, 0]]],
  [[[3, 3, 3]], [], [], [[3, 3, 2], [3, 3, 3]], [[3, 2, 2], [3, 3, 3]], [], [], [[2, 2, 2], [2, 2, 3], [3, 3, 2], [3, 3, 3]], [[2, 2, 3], [2, 3, 2], [3, 2, 2], [3, 3, 3]], [], [], [[2, 2, 2], [2, 2, 3], [2, 3, 2], [2, 3, 3], [3, 2, 2], [3, 2, 3], [3, 3, 2], [3, 3, 3]], [[2, 2, 3], [2, 3, 2], [3, 2, 2], [3, 3, 3]], [[2, 2, 2], [2, 2, 3], [2, 3, 2], [2, 3, 3], [3, 2, 2], [3, 2, 3], [3, 3, 2], [3, 3, 3]]],
  [[[0, 0, 0]], [], [], [[0, 0, 0]], [[0, 0, 0], [0, 0, 1]], [], [], [[0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]], [], [], [[0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]], [[0, 0, 0], [0, 1, 0]]],
  [[[3, 3, 3]], [], [], [[3, 3, 2], [3, 3, 3]], [[3, 2, 2], [3, 3, 3]], [], [], [[2, 2, 2], [2, 2, 3], [3, 3, 2], [3, 3, 3]], [[2, 2, 3], [2, 3, 2], [3, 2, 2], [3, 3, 3]], [], [], [[2, 2, 2], [2, 2, 3], [2, 3, 2], [2, 3, 3], [3, 2, 2], [3, 2, 3], [3, 3, 2], [3, 3, 3]], [[2, 2, 3], [2, 3, 2], [3, 2, 2], [3, 3, 3]], [[2, 2, 2], [2, 2, 3], [2, 3, 2], [2, 3, 3], [3, 2, 2], [3, 2, 3], [3, 3, 2], [3, 3, 3]]],
  [[[0, 0, 0]], [], [], [[0, 0, 0]], [[0, 0, 0], [0, 0, 1]], [], [], [[0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]], [], [], [[0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]], [[0, 0, 0], [0, 1, 0]]],
  [[[3, 3, 3]], [], [], [[3, 3, 2], [3, 3, 3]], [[3, 2, 2], [3, 3, 3]], [], [], [[2, 2, 2], [2, 2, 3], [3, 3, 2], [3, 3, 3]], [[2, 2, 3], [2, 3, 2], [3, 2, 2], [3, 3, 3]], [], [], [[2, 2, 2], [2, 2, 3], [2, 3, 2], [2, 3, 3], [3, 2, 2], [3, 2, 3], [3, 3, 2], [3, 3, 3]], [[2, 2, 3], [2, 3, 2], [3, 2, 2], [3, 3, 3]], [[2, 2, 2], [2, 2, 3], [2, 3, 2], [2, 3, 3], [3, 2, 2], [3, 2, 3], [3, 3, 2], [3, 3, 3]]],
  [[[0, 0, 0]], [], [], [[0, 0, 0]], [[0, 0, 0], [0, 0, 1]], [], [], [[0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]], [], [], [[0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]], [[0, 0, 0], [0, 1, 0]]],
  [[[3, 3, 3]], [], [], [[3, 3, 2], [3, 3, 3]], [[3, 2, 2], [3, 3, 3]], [], [], [[2, 2, 2], [2, 2, 3], [3, 3, 2], [3, 3, 3]], [[2, 2, 3], [2, 3, 2], [3, 2, 2], [3, 3, 3]], [], [], [[2, 2, 2], [2, 2, 3], [2, 3, 2], [2, 3, 3], [3, 2, 2], [3, 2, 3], [3, 3, 2], [3, 3, 3]], [[2, 2, 3], [2, 3, 2], [3, 2, 2], [3, 3, 3]], [[2, 2, 2], [2, 2, 3], [2, 3, 2], [2, 3, 3], [3, 2, 2], [3, 2, 3], [3, 3, 2], [3, 3, 3]]]
] }

theorem cert140_checked : check cert140 = true := by
  decide +kernel
theorem cert140_valid : CertificateValid cert140 := check_sound cert140 cert140_checked

/-- Input certificate 141, rule 59, onset 3. -/
def cert141 : Cert := { r := 59, L := 1, R := 1, M := 1, onset := 3, word := [some true, some false], sets := [
  [[[3]], [[2], [3]]],
  [[[0]], [[0], [1]]]
] }

theorem cert141_checked : check cert141 = true := by
  decide +kernel
theorem cert141_valid : CertificateValid cert141 := check_sound cert141 cert141_checked

/-- Input certificate 142, rule 9, onset 5. -/
def cert142 : Cert := { r := 9, L := 1, R := 2, M := 1, onset := 5, word := [some true, some false], sets := [
  [[[3]], [[0], [2], [3]], [[2], [3]]],
  [[[0]], [[0]], [[0], [1]]]
] }

theorem cert142_checked : check cert142 = true := by
  decide +kernel
theorem cert142_valid : CertificateValid cert142 := check_sound cert142 cert142_checked

/-- Input certificate 143, rule 91, onset 3. -/
def cert143 : Cert := { r := 91, L := 1, R := 4, M := 1, onset := 3, word := [some false, some true], sets := [
  [[[0]], [[0]], [[3]], [[3]], [[3]]],
  [[[3]], [[3]], [[3]], [[0]], [[0]]]
] }

theorem cert143_checked : check cert143 = true := by
  decide +kernel
theorem cert143_valid : CertificateValid cert143 := check_sound cert143 cert143_checked

def block16 : List Cert := [cert140, cert141, cert142, cert143]
theorem block16_check : block16.all check = true := by
  simp [block16, cert140_checked, cert141_checked, cert142_checked, cert143_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
