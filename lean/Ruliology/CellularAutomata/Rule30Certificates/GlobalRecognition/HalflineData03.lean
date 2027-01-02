module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 43, rule 58, onset 0. -/
def cert043 : Cert := { r := 58, L := 1, R := 4, M := 2, onset := 0, word := [some true, some false, some true, some false, some true, some false, some true, some false], sets := [
  [[[3]], [], [], [[0]], [[0], [3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[0], [3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]]
] }

theorem cert043_checked : check cert043 = true := by
  decide +kernel
theorem cert043_valid : CertificateValid cert043 := check_sound cert043 cert043_checked

/-- Input certificate 44, rule 60, onset 0. -/
def cert044 : Cert := { r := 60, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [1]]]
] }

theorem cert044_checked : check cert044 = true := by
  decide +kernel
theorem cert044_valid : CertificateValid cert044 := check_sound cert044 cert044_checked

/-- Input certificate 45, rule 63, onset 1. -/
def cert045 : Cert := { r := 63, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[3]]],
  [[[0]], [[0]]]
] }

theorem cert045_checked : check cert045 = true := by
  decide +kernel
theorem cert045_valid : CertificateValid cert045 := check_sound cert045 cert045_checked

/-- Input certificate 46, rule 72, onset 1. -/
def cert046 : Cert := { r := 72, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert046_checked : check cert046 = true := by
  decide +kernel
theorem cert046_valid : CertificateValid cert046 := check_sound cert046 cert046_checked

/-- Input certificate 47, rule 73, onset 0. -/
def cert047 : Cert := { r := 73, L := 2, R := 4, M := 2, onset := 0, word := [some true, some false, some true, some false, some true, some false, some true, some false], sets := [
  [[[3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [[0, 0], [0, 3], [3, 3]]],
  [[[0, 0]], [], [], [[0, 0], [0, 3]], [[0, 0], [3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [[0, 0], [0, 3], [3, 3]]],
  [[[3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [[0, 0], [0, 3], [3, 3]]],
  [[[0, 0]], [], [], [[0, 0], [0, 3]], [[0, 0], [3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [[0, 0], [0, 3], [3, 3]]],
  [[[3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [[0, 0], [0, 3], [3, 3]]],
  [[[0, 0]], [], [], [[0, 0], [0, 3]], [[0, 0], [3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [[0, 0], [0, 3], [3, 3]]],
  [[[3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [[0, 0], [0, 3], [3, 3]]],
  [[[0, 0]], [], [], [[0, 0], [0, 3]], [[0, 0], [3, 0], [3, 3]], [], [], [[0, 0], [0, 3], [3, 3]], [[0, 0], [3, 0], [3, 3]], [[0, 0], [0, 3], [3, 3]]]
] }

theorem cert047_checked : check cert047 = true := by
  decide +kernel
theorem cert047_valid : CertificateValid cert047 := check_sound cert047 cert047_checked

/-- Input certificate 48, rule 74, onset 1. -/
def cert048 : Cert := { r := 74, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert048_checked : check cert048 = true := by
  decide +kernel
theorem cert048_valid : CertificateValid cert048 := check_sound cert048 cert048_checked

/-- Input certificate 49, rule 76, onset 0. -/
def cert049 : Cert := { r := 76, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert049_checked : check cert049 = true := by
  decide +kernel
theorem cert049_valid : CertificateValid cert049 := check_sound cert049 cert049_checked

/-- Input certificate 50, rule 77, onset 0. -/
def cert050 : Cert := { r := 77, L := 1, R := 2, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]], [[0], [3]]]
] }

theorem cert050_checked : check cert050 = true := by
  decide +kernel
theorem cert050_valid : CertificateValid cert050 := check_sound cert050 cert050_checked

/-- Input certificate 51, rule 78, onset 0. -/
def cert051 : Cert := { r := 78, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [2]]]
] }

theorem cert051_checked : check cert051 = true := by
  decide +kernel
theorem cert051_valid : CertificateValid cert051 := check_sound cert051 cert051_checked

/-- Input certificate 52, rule 79, onset 0. -/
def cert052 : Cert := { r := 79, L := 1, R := 2, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [2]], [[0], [1], [2], [3]]]
] }

theorem cert052_checked : check cert052 = true := by
  decide +kernel
theorem cert052_valid : CertificateValid cert052 := check_sound cert052 cert052_checked

/-- Input certificate 53, rule 90, onset 1. -/
def cert053 : Cert := { r := 90, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [3]]]
] }

theorem cert053_checked : check cert053 = true := by
  decide +kernel
theorem cert053_valid : CertificateValid cert053 := check_sound cert053 cert053_checked

/-- Input certificate 54, rule 94, onset 2. -/
def cert054 : Cert := { r := 94, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [3]]]
] }

theorem cert054_checked : check cert054 = true := by
  decide +kernel
theorem cert054_valid : CertificateValid cert054 := check_sound cert054 cert054_checked

/-- Input certificate 55, rule 95, onset 1. -/
def cert055 : Cert := { r := 95, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[3]]],
  [[[0]], [[0]]]
] }

theorem cert055_checked : check cert055 = true := by
  decide +kernel
theorem cert055_valid : CertificateValid cert055 := check_sound cert055 cert055_checked

/-- Input certificate 56, rule 104, onset 1. -/
def cert056 : Cert := { r := 104, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert056_checked : check cert056 = true := by
  decide +kernel
theorem cert056_valid : CertificateValid cert056 := check_sound cert056 cert056_checked

/-- Input certificate 57, rule 105, onset 0. -/
def cert057 : Cert := { r := 105, L := 1, R := 1, M := 1, onset := 0, word := [some true, some false], sets := [
  [[[3]], [[0], [3]]],
  [[[0]], [[0], [3]]]
] }

theorem cert057_checked : check cert057 = true := by
  decide +kernel
theorem cert057_valid : CertificateValid cert057 := check_sound cert057 cert057_checked

/-- Input certificate 58, rule 106, onset 1. -/
def cert058 : Cert := { r := 106, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert058_checked : check cert058 = true := by
  decide +kernel
theorem cert058_valid : CertificateValid cert058 := check_sound cert058 cert058_checked

def block03 : List Cert := [cert043, cert044, cert045, cert046, cert047, cert048, cert049, cert050, cert051, cert052, cert053, cert054, cert055, cert056, cert057, cert058]
theorem block03_check : block03.all check = true := by
  simp [block03, cert043_checked, cert044_checked, cert045_checked, cert046_checked, cert047_checked, cert048_checked, cert049_checked, cert050_checked, cert051_checked, cert052_checked, cert053_checked, cert054_checked, cert055_checked, cert056_checked, cert057_checked, cert058_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
