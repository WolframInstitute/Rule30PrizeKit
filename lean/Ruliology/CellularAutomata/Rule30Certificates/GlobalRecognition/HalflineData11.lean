module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 112, rule 201, onset 0. -/
def cert112 : Cert := { r := 201, L := 2, R := 4, M := 2, onset := 0, word := [some true, some false, some true, some false, some true, some false, some true, some false], sets := [
  [[[3, 0]], [], [], [[0, 0], [0, 3]], [[0, 0], [3, 3]], [], [], [[0, 0], [3, 3]], [[0, 0], [3, 3]], [[0, 0], [3, 3]]],
  [[[0, 0]], [], [], [[0, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]],
  [[[3, 0]], [], [], [[0, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]],
  [[[0, 0]], [], [], [[0, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]],
  [[[3, 0]], [], [], [[0, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]],
  [[[0, 0]], [], [], [[0, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]],
  [[[3, 0]], [], [], [[0, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]],
  [[[0, 0]], [], [], [[0, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]]
] }

theorem cert112_checked : check cert112 = true := by
  decide +kernel
theorem cert112_valid : CertificateValid cert112 := check_sound cert112 cert112_checked

/-- Input certificate 113, rule 202, onset 1. -/
def cert113 : Cert := { r := 202, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert113_checked : check cert113 = true := by
  decide +kernel
theorem cert113_valid : CertificateValid cert113 := check_sound cert113 cert113_checked

/-- Input certificate 114, rule 203, onset 1. -/
def cert114 : Cert := { r := 203, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[2], [3]]]
] }

theorem cert114_checked : check cert114 = true := by
  decide +kernel
theorem cert114_valid : CertificateValid cert114 := check_sound cert114 cert114_checked

/-- Input certificate 115, rule 204, onset 0. -/
def cert115 : Cert := { r := 204, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert115_checked : check cert115 = true := by
  decide +kernel
theorem cert115_valid : CertificateValid cert115 := check_sound cert115 cert115_checked

/-- Input certificate 116, rule 205, onset 0. -/
def cert116 : Cert := { r := 205, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert116_checked : check cert116 = true := by
  decide +kernel
theorem cert116_valid : CertificateValid cert116 := check_sound cert116 cert116_checked

/-- Input certificate 117, rule 206, onset 0. -/
def cert117 : Cert := { r := 206, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [2]]]
] }

theorem cert117_checked : check cert117 = true := by
  decide +kernel
theorem cert117_valid : CertificateValid cert117 := check_sound cert117 cert117_checked

/-- Input certificate 118, rule 207, onset 0. -/
def cert118 : Cert := { r := 207, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [1], [2], [3]]]
] }

theorem cert118_checked : check cert118 = true := by
  decide +kernel
theorem cert118_valid : CertificateValid cert118 := check_sound cert118 cert118_checked

/-- Input certificate 119, rule 218, onset 1. -/
def cert119 : Cert := { r := 218, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [3]]]
] }

theorem cert119_checked : check cert119 = true := by
  decide +kernel
theorem cert119_valid : CertificateValid cert119 := check_sound cert119 cert119_checked

/-- Input certificate 120, rule 219, onset 1. -/
def cert120 : Cert := { r := 219, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[3]]]
] }

theorem cert120_checked : check cert120 = true := by
  decide +kernel
theorem cert120_valid : CertificateValid cert120 := check_sound cert120 cert120_checked

/-- Input certificate 121, rule 222, onset 0. -/
def cert121 : Cert := { r := 222, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert121_checked : check cert121 = true := by
  decide +kernel
theorem cert121_valid : CertificateValid cert121 := check_sound cert121 cert121_checked

/-- Input certificate 122, rule 223, onset 0. -/
def cert122 : Cert := { r := 223, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert122_checked : check cert122 = true := by
  decide +kernel
theorem cert122_valid : CertificateValid cert122 := check_sound cert122 cert122_checked

/-- Input certificate 123, rule 232, onset 1. -/
def cert123 : Cert := { r := 232, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert123_checked : check cert123 = true := by
  decide +kernel
theorem cert123_valid : CertificateValid cert123 := check_sound cert123 cert123_checked

/-- Input certificate 124, rule 234, onset 1. -/
def cert124 : Cert := { r := 234, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert124_checked : check cert124 = true := by
  decide +kernel
theorem cert124_valid : CertificateValid cert124 := check_sound cert124 cert124_checked

/-- Input certificate 125, rule 235, onset 3. -/
def cert125 : Cert := { r := 235, L := 1, R := 1, M := 1, onset := 3, word := [some true], sets := [
  [[[3]], [[3]]]
] }

theorem cert125_checked : check cert125 = true := by
  decide +kernel
theorem cert125_valid : CertificateValid cert125 := check_sound cert125 cert125_checked

/-- Input certificate 126, rule 236, onset 0. -/
def cert126 : Cert := { r := 236, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert126_checked : check cert126 = true := by
  decide +kernel
theorem cert126_valid : CertificateValid cert126 := check_sound cert126 cert126_checked

/-- Input certificate 127, rule 237, onset 0. -/
def cert127 : Cert := { r := 237, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert127_checked : check cert127 = true := by
  decide +kernel
theorem cert127_valid : CertificateValid cert127 := check_sound cert127 cert127_checked

def block11 : List Cert := [cert112, cert113, cert114, cert115, cert116, cert117, cert118, cert119, cert120, cert121, cert122, cert123, cert124, cert125, cert126, cert127]
theorem block11_check : block11.all check = true := by
  simp [block11, cert112_checked, cert113_checked, cert114_checked, cert115_checked, cert116_checked, cert117_checked, cert118_checked, cert119_checked, cert120_checked, cert121_checked, cert122_checked, cert123_checked, cert124_checked, cert125_checked, cert126_checked, cert127_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
