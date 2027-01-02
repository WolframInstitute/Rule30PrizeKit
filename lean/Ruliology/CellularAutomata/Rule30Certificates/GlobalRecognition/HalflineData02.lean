module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 32, rule 40, onset 1. -/
def cert032 : Cert := { r := 40, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert032_checked : check cert032 = true := by
  decide +kernel
theorem cert032_valid : CertificateValid cert032 := check_sound cert032 cert032_checked

/-- Input certificate 33, rule 42, onset 1. -/
def cert033 : Cert := { r := 42, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert033_checked : check cert033 = true := by
  decide +kernel
theorem cert033_valid : CertificateValid cert033 := check_sound cert033 cert033_checked

/-- Input certificate 34, rule 43, onset 2. -/
def cert034 : Cert := { r := 43, L := 1, R := 1, M := 1, onset := 2, word := [some false, some true], sets := [
  [[[0]], [[0], [1]]],
  [[[3]], [[2], [3]]]
] }

theorem cert034_checked : check cert034 = true := by
  decide +kernel
theorem cert034_valid : CertificateValid cert034 := check_sound cert034 cert034_checked

/-- Input certificate 35, rule 44, onset 0. -/
def cert035 : Cert := { r := 44, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert035_checked : check cert035 = true := by
  decide +kernel
theorem cert035_valid : CertificateValid cert035 := check_sound cert035 cert035_checked

/-- Input certificate 36, rule 46, onset 2. -/
def cert036 : Cert := { r := 46, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert036_checked : check cert036 = true := by
  decide +kernel
theorem cert036_valid : CertificateValid cert036 := check_sound cert036 cert036_checked

/-- Input certificate 37, rule 47, onset 1. -/
def cert037 : Cert := { r := 47, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[2], [3]]],
  [[[0]], [[0], [1]]]
] }

theorem cert037_checked : check cert037 = true := by
  decide +kernel
theorem cert037_valid : CertificateValid cert037 := check_sound cert037 cert037_checked

/-- Input certificate 38, rule 50, onset 0. -/
def cert038 : Cert := { r := 50, L := 1, R := 2, M := 1, onset := 0, word := [some true, some false], sets := [
  [[[3]], [[0]], [[0], [3]]],
  [[[0]], [[3]], [[0], [3]]]
] }

theorem cert038_checked : check cert038 = true := by
  decide +kernel
theorem cert038_valid : CertificateValid cert038 := check_sound cert038 cert038_checked

/-- Input certificate 39, rule 51, onset 0. -/
def cert039 : Cert := { r := 51, L := 1, R := 1, M := 1, onset := 0, word := [some true, some false], sets := [
  [[[3]], [[0]]],
  [[[0]], [[3]]]
] }

theorem cert039_checked : check cert039 = true := by
  decide +kernel
theorem cert039_valid : CertificateValid cert039 := check_sound cert039 cert039_checked

/-- Input certificate 40, rule 55, onset 1. -/
def cert040 : Cert := { r := 55, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[3]]],
  [[[0]], [[0]]]
] }

theorem cert040_checked : check cert040 = true := by
  decide +kernel
theorem cert040_valid : CertificateValid cert040 := check_sound cert040 cert040_checked

/-- Input certificate 41, rule 56, onset 1. -/
def cert041 : Cert := { r := 56, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [1]]]
] }

theorem cert041_checked : check cert041 = true := by
  decide +kernel
theorem cert041_valid : CertificateValid cert041 := check_sound cert041 cert041_checked

/-- Input certificate 42, rule 57, onset 0. -/
def cert042 : Cert := { r := 57, L := 3, R := 6, M := 2, onset := 0, word := [some true, some false, some false, some true, some false, some false, some true, some false, some false, some true, some false, some false], sets := [
  [[[3, 0, 0], [3, 0, 1]], [], [], [[0, 0, 0], [0, 1, 3]], [[0, 0, 0], [1, 3, 0]], [], [], [[0, 0, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3]], [], [], [[0, 0, 0], [1, 3, 0]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 1]]],
  [[[0, 1, 3]], [], [], [[1, 3, 0], [1, 3, 3]], [[3, 0, 1], [3, 3, 3]], [], [], [[0, 1, 3], [3, 3, 3]], [[1, 3, 0], [3, 3, 3]], [], [], [[3, 0, 1], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [3, 0, 1], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [1, 3, 3], [3, 0, 1], [3, 3, 3]]],
  [[[0, 3, 0]], [], [], [[3, 0, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3]], [], [], [[0, 0, 0], [1, 3, 0]], [[0, 0, 0], [3, 0, 1]], [], [], [[0, 0, 0], [0, 1, 3]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 0], [3, 0, 1]]],
  [[[3, 0, 1]], [], [], [[0, 1, 3]], [[1, 3, 0], [1, 3, 3]], [], [], [[3, 0, 1], [3, 3, 3]], [[0, 1, 3], [3, 3, 3]], [], [], [[1, 3, 0], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [1, 3, 3], [3, 0, 1], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [3, 0, 1], [3, 3, 3]]],
  [[[0, 1, 3]], [], [], [[1, 3, 0]], [[3, 0, 0], [3, 0, 1]], [], [], [[0, 0, 0], [0, 1, 3]], [[0, 0, 0], [1, 3, 0]], [], [], [[0, 0, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 1]]],
  [[[0, 3, 0]], [], [], [[3, 0, 1]], [[0, 1, 3]], [], [], [[1, 3, 0], [1, 3, 3]], [[3, 0, 1], [3, 3, 3]], [], [], [[0, 1, 3], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [3, 0, 1], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [1, 3, 3], [3, 0, 1], [3, 3, 3]]],
  [[[3, 0, 1]], [], [], [[0, 1, 3]], [[1, 3, 0]], [], [], [[3, 0, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3]], [], [], [[0, 0, 0], [1, 3, 0]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 0], [3, 0, 1]]],
  [[[0, 1, 3]], [], [], [[1, 3, 0]], [[3, 0, 1]], [], [], [[0, 1, 3]], [[1, 3, 0], [1, 3, 3]], [], [], [[3, 0, 1], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [1, 3, 3], [3, 0, 1], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [3, 0, 1], [3, 3, 3]]],
  [[[0, 3, 0]], [], [], [[3, 0, 1]], [[0, 1, 3]], [], [], [[1, 3, 0]], [[3, 0, 0], [3, 0, 1]], [], [], [[0, 0, 0], [0, 1, 3]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 1]]],
  [[[3, 0, 1]], [], [], [[0, 1, 3]], [[1, 3, 0]], [], [], [[3, 0, 1]], [[0, 1, 3]], [], [], [[1, 3, 0], [1, 3, 3]], [[0, 1, 3], [1, 3, 0], [3, 0, 1], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [1, 3, 3], [3, 0, 1], [3, 3, 3]]],
  [[[0, 1, 3]], [], [], [[1, 3, 0]], [[3, 0, 1]], [], [], [[0, 1, 3]], [[1, 3, 0]], [], [], [[3, 0, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 1]], [[0, 0, 0], [0, 1, 3], [1, 3, 0], [3, 0, 0], [3, 0, 1]]],
  [[[0, 3, 0]], [], [], [[3, 0, 1]], [[0, 1, 3]], [], [], [[1, 3, 0]], [[3, 0, 1]], [], [], [[0, 1, 3]], [[0, 1, 3], [1, 3, 0], [1, 3, 3], [3, 0, 1], [3, 3, 3]], [[0, 1, 3], [1, 3, 0], [3, 0, 1], [3, 3, 3]]]
] }

theorem cert042_checked : check cert042 = true := by
  decide +kernel
theorem cert042_valid : CertificateValid cert042 := check_sound cert042 cert042_checked

def block02 : List Cert := [cert032, cert033, cert034, cert035, cert036, cert037, cert038, cert039, cert040, cert041, cert042]
theorem block02_check : block02.all check = true := by
  simp [block02, cert032_checked, cert033_checked, cert034_checked, cert035_checked, cert036_checked, cert037_checked, cert038_checked, cert039_checked, cert040_checked, cert041_checked, cert042_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
