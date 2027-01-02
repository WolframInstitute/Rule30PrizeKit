module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 128, rule 238, onset 0. -/
def cert128 : Cert := { r := 238, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [2]]]
] }

theorem cert128_checked : check cert128 = true := by
  decide +kernel
theorem cert128_valid : CertificateValid cert128 := check_sound cert128 cert128_checked

/-- Input certificate 129, rule 239, onset 0. -/
def cert129 : Cert := { r := 239, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [1], [2], [3]]]
] }

theorem cert129_checked : check cert129 = true := by
  decide +kernel
theorem cert129_valid : CertificateValid cert129 := check_sound cert129 cert129_checked

/-- Input certificate 130, rule 250, onset 0. -/
def cert130 : Cert := { r := 250, L := 1, R := 4, M := 2, onset := 0, word := [some true, some false, some true, some false, some true, some false, some true, some false], sets := [
  [[[3]], [], [], [[0]], [[0], [3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[0], [3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]]
] }

theorem cert130_checked : check cert130 = true := by
  decide +kernel
theorem cert130_valid : CertificateValid cert130 := check_sound cert130 cert130_checked

/-- Input certificate 131, rule 251, onset 2. -/
def cert131 : Cert := { r := 251, L := 1, R := 1, M := 1, onset := 2, word := [some true], sets := [
  [[[3]], [[3]]]
] }

theorem cert131_checked : check cert131 = true := by
  decide +kernel
theorem cert131_valid : CertificateValid cert131 := check_sound cert131 cert131_checked

/-- Input certificate 132, rule 254, onset 0. -/
def cert132 : Cert := { r := 254, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert132_checked : check cert132 = true := by
  decide +kernel
theorem cert132_valid : CertificateValid cert132 := check_sound cert132 cert132_checked

/-- Input certificate 133, rule 255, onset 0. -/
def cert133 : Cert := { r := 255, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert133_checked : check cert133 = true := by
  decide +kernel
theorem cert133_valid : CertificateValid cert133 := check_sound cert133 cert133_checked

def block12 : List Cert := [cert128, cert129, cert130, cert131, cert132, cert133]
theorem block12_check : block12.all check = true := by
  simp [block12, cert128_checked, cert129_checked, cert130_checked, cert131_checked, cert132_checked, cert133_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
