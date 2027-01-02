module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 59, rule 108, onset 0. -/
def cert059 : Cert := { r := 108, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert059_checked : check cert059 = true := by
  decide +kernel
theorem cert059_valid : CertificateValid cert059 := check_sound cert059 cert059_checked

/-- Input certificate 60, rule 110, onset 0. -/
def cert060 : Cert := { r := 110, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [2]]]
] }

theorem cert060_checked : check cert060 = true := by
  decide +kernel
theorem cert060_valid : CertificateValid cert060 := check_sound cert060 cert060_checked

/-- Input certificate 61, rule 122, onset 0. -/
def cert061 : Cert := { r := 122, L := 1, R := 4, M := 2, onset := 0, word := [some true, some false, some true, some false, some true, some false, some true, some false], sets := [
  [[[3]], [], [], [[0]], [[0], [3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[0], [3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]],
  [[[3]], [], [], [[0]], [[3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[3]], [[0]], [], [], [[3]], [[0]], [[0], [3]]]
] }

theorem cert061_checked : check cert061 = true := by
  decide +kernel
theorem cert061_valid : CertificateValid cert061 := check_sound cert061 cert061_checked

/-- Input certificate 62, rule 123, onset 0. -/
def cert062 : Cert := { r := 123, L := 1, R := 1, M := 1, onset := 0, word := [some true, some false], sets := [
  [[[3]], [[0], [3]]],
  [[[0]], [[0], [3]]]
] }

theorem cert062_checked : check cert062 = true := by
  decide +kernel
theorem cert062_valid : CertificateValid cert062 := check_sound cert062 cert062_checked

/-- Input certificate 63, rule 127, onset 1. -/
def cert063 : Cert := { r := 127, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[3]]],
  [[[0]], [[0]]]
] }

theorem cert063_checked : check cert063 = true := by
  decide +kernel
theorem cert063_valid : CertificateValid cert063 := check_sound cert063 cert063_checked

/-- Input certificate 64, rule 128, onset 1. -/
def cert064 : Cert := { r := 128, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert064_checked : check cert064 = true := by
  decide +kernel
theorem cert064_valid : CertificateValid cert064 := check_sound cert064 cert064_checked

/-- Input certificate 65, rule 130, onset 1. -/
def cert065 : Cert := { r := 130, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert065_checked : check cert065 = true := by
  decide +kernel
theorem cert065_valid : CertificateValid cert065 := check_sound cert065 cert065_checked

def block04 : List Cert := [cert059, cert060, cert061, cert062, cert063, cert064, cert065]
theorem block04_check : block04.all check = true := by
  simp [block04, cert059_checked, cert060_checked, cert061_checked, cert062_checked, cert063_checked, cert064_checked, cert065_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
