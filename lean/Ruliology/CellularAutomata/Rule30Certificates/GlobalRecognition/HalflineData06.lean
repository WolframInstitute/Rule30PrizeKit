module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 67, rule 132, onset 0. -/
def cert067 : Cert := { r := 132, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert067_checked : check cert067 = true := by
  decide +kernel
theorem cert067_valid : CertificateValid cert067 := check_sound cert067 cert067_checked

/-- Input certificate 68, rule 133, onset 0. -/
def cert068 : Cert := { r := 133, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert068_checked : check cert068 = true := by
  decide +kernel
theorem cert068_valid : CertificateValid cert068 := check_sound cert068 cert068_checked

/-- Input certificate 69, rule 134, onset 2. -/
def cert069 : Cert := { r := 134, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert069_checked : check cert069 = true := by
  decide +kernel
theorem cert069_valid : CertificateValid cert069 := check_sound cert069 cert069_checked

/-- Input certificate 70, rule 136, onset 1. -/
def cert070 : Cert := { r := 136, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert070_checked : check cert070 = true := by
  decide +kernel
theorem cert070_valid : CertificateValid cert070 := check_sound cert070 cert070_checked

/-- Input certificate 71, rule 138, onset 1. -/
def cert071 : Cert := { r := 138, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert071_checked : check cert071 = true := by
  decide +kernel
theorem cert071_valid : CertificateValid cert071 := check_sound cert071 cert071_checked

/-- Input certificate 72, rule 139, onset 3. -/
def cert072 : Cert := { r := 139, L := 1, R := 1, M := 1, onset := 3, word := [some true], sets := [
  [[[3]], [[1], [3]]]
] }

theorem cert072_checked : check cert072 = true := by
  decide +kernel
theorem cert072_valid : CertificateValid cert072 := check_sound cert072 cert072_checked

/-- Input certificate 73, rule 140, onset 0. -/
def cert073 : Cert := { r := 140, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert073_checked : check cert073 = true := by
  decide +kernel
theorem cert073_valid : CertificateValid cert073 := check_sound cert073 cert073_checked

/-- Input certificate 74, rule 141, onset 0. -/
def cert074 : Cert := { r := 141, L := 1, R := 2, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]], [[0], [1], [2], [3]]]
] }

theorem cert074_checked : check cert074 = true := by
  decide +kernel
theorem cert074_valid : CertificateValid cert074 := check_sound cert074 cert074_checked

/-- Input certificate 75, rule 142, onset 2. -/
def cert075 : Cert := { r := 142, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert075_checked : check cert075 = true := by
  decide +kernel
theorem cert075_valid : CertificateValid cert075 := check_sound cert075 cert075_checked

/-- Input certificate 76, rule 146, onset 1. -/
def cert076 : Cert := { r := 146, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [3]]]
] }

theorem cert076_checked : check cert076 = true := by
  decide +kernel
theorem cert076_valid : CertificateValid cert076 := check_sound cert076 cert076_checked

/-- Input certificate 77, rule 150, onset 0. -/
def cert077 : Cert := { r := 150, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert077_checked : check cert077 = true := by
  decide +kernel
theorem cert077_valid : CertificateValid cert077 := check_sound cert077 cert077_checked

/-- Input certificate 78, rule 151, onset 0. -/
def cert078 : Cert := { r := 151, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert078_checked : check cert078 = true := by
  decide +kernel
theorem cert078_valid : CertificateValid cert078 := check_sound cert078 cert078_checked

/-- Input certificate 79, rule 152, onset 1. -/
def cert079 : Cert := { r := 152, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [1]]]
] }

theorem cert079_checked : check cert079 = true := by
  decide +kernel
theorem cert079_valid : CertificateValid cert079 := check_sound cert079 cert079_checked

/-- Input certificate 80, rule 153, onset 1. -/
def cert080 : Cert := { r := 153, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[1], [3]]]
] }

theorem cert080_checked : check cert080 = true := by
  decide +kernel
theorem cert080_valid : CertificateValid cert080 := check_sound cert080 cert080_checked

/-- Input certificate 81, rule 154, onset 1. -/
def cert081 : Cert := { r := 154, L := 1, R := 4, M := 2, onset := 1, word := [some false, some false, some false, some false], sets := [
  [[[0]], [], [], [[0], [3]], [[0]], [], [], [[0], [3]], [[0]], [[0], [3]]],
  [[[0]], [], [], [[0]], [[0], [3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[0], [3]], [[0]], [], [], [[0], [3]], [[0]], [[0], [3]]],
  [[[0]], [], [], [[0]], [[0], [3]], [], [], [[0]], [[0], [3]], [[0]]]
] }

theorem cert081_checked : check cert081 = true := by
  decide +kernel
theorem cert081_valid : CertificateValid cert081 := check_sound cert081 cert081_checked

/-- Input certificate 82, rule 155, onset 3. -/
def cert082 : Cert := { r := 155, L := 1, R := 1, M := 1, onset := 3, word := [some true], sets := [
  [[[3]], [[1], [3]]]
] }

theorem cert082_checked : check cert082 = true := by
  decide +kernel
theorem cert082_valid : CertificateValid cert082 := check_sound cert082 cert082_checked

def block06 : List Cert := [cert067, cert068, cert069, cert070, cert071, cert072, cert073, cert074, cert075, cert076, cert077, cert078, cert079, cert080, cert081, cert082]
theorem block06_check : block06.all check = true := by
  simp [block06, cert067_checked, cert068_checked, cert069_checked, cert070_checked, cert071_checked, cert072_checked, cert073_checked, cert074_checked, cert075_checked, cert076_checked, cert077_checked, cert078_checked, cert079_checked, cert080_checked, cert081_checked, cert082_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
