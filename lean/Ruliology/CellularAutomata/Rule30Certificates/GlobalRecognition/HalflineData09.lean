module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 102, rule 183, onset 0. -/
def cert102 : Cert := { r := 183, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert102_checked : check cert102 = true := by
  decide +kernel
theorem cert102_valid : CertificateValid cert102 := check_sound cert102 cert102_checked

/-- Input certificate 103, rule 184, onset 1. -/
def cert103 : Cert := { r := 184, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [1]]]
] }

theorem cert103_checked : check cert103 = true := by
  decide +kernel
theorem cert103_valid : CertificateValid cert103 := check_sound cert103 cert103_checked

/-- Input certificate 104, rule 185, onset 3. -/
def cert104 : Cert := { r := 185, L := 1, R := 1, M := 1, onset := 3, word := [some true], sets := [
  [[[3]], [[1], [3]]]
] }

theorem cert104_checked : check cert104 = true := by
  decide +kernel
theorem cert104_valid : CertificateValid cert104 := check_sound cert104 cert104_checked

/-- Input certificate 105, rule 186, onset 0. -/
def cert105 : Cert := { r := 186, L := 1, R := 4, M := 2, onset := 0, word := [some true, some false, some true, some false, some true, some false, some true, some false], sets := [
  [[[3]], [], [], [[0]], [[0], [3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[0], [3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]]
] }

theorem cert105_checked : check cert105 = true := by
  decide +kernel
theorem cert105_valid : CertificateValid cert105 := check_sound cert105 cert105_checked

/-- Input certificate 106, rule 187, onset 2. -/
def cert106 : Cert := { r := 187, L := 1, R := 1, M := 1, onset := 2, word := [some true], sets := [
  [[[3]], [[1], [3]]]
] }

theorem cert106_checked : check cert106 = true := by
  decide +kernel
theorem cert106_valid : CertificateValid cert106 := check_sound cert106 cert106_checked

/-- Input certificate 107, rule 188, onset 0. -/
def cert107 : Cert := { r := 188, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [1]]]
] }

theorem cert107_checked : check cert107 = true := by
  decide +kernel
theorem cert107_valid : CertificateValid cert107 := check_sound cert107 cert107_checked

/-- Input certificate 108, rule 189, onset 0. -/
def cert108 : Cert := { r := 189, L := 2, R := 4, M := 2, onset := 0, word := [some true, some true, some true, some true], sets := [
  [[[3, 0], [3, 3]], [], [], [[0, 0], [3, 3]], [[0, 0], [3, 3]], [], [], [[0, 0], [3, 1], [3, 3]], [[0, 0], [1, 3], [3, 3]], [[0, 0], [3, 1], [3, 3]]],
  [[[3, 1], [3, 3]], [], [], [[1, 3], [3, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 1], [3, 3]], [[1, 3], [3, 3]]],
  [[[3, 3]], [], [], [[3, 1], [3, 3]], [[1, 3], [3, 3]], [], [], [[3, 3]], [[1, 3], [3, 3]], [[3, 1], [3, 3]]],
  [[[3, 3]], [], [], [[3, 3]], [[3, 1], [3, 3]], [], [], [[1, 3], [3, 3]], [[3, 1], [3, 3]], [[1, 3], [3, 3]]]
] }

theorem cert108_checked : check cert108 = true := by
  decide +kernel
theorem cert108_valid : CertificateValid cert108 := check_sound cert108 cert108_checked

def block09 : List Cert := [cert102, cert103, cert104, cert105, cert106, cert107, cert108]
theorem block09_check : block09.all check = true := by
  simp [block09, cert102_checked, cert103_checked, cert104_checked, cert105_checked, cert106_checked, cert107_checked, cert108_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
