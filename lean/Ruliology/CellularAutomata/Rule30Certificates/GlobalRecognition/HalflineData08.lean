module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 86, rule 159, onset 0. -/
def cert086 : Cert := { r := 159, L := 2, R := 4, M := 2, onset := 0, word := [some true, some true, some true, some true], sets := [
  [[[3, 0], [3, 3]], [], [], [[0, 0], [3, 3]], [[0, 0], [3, 3]], [], [], [[0, 0], [3, 3]], [[0, 0], [3, 3]], [[0, 0], [3, 3]]],
  [[[3, 3]], [], [], [[3, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]],
  [[[3, 3]], [], [], [[3, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]],
  [[[3, 3]], [], [], [[3, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 3]], [[3, 3]]]
] }

theorem cert086_checked : check cert086 = true := by
  decide +kernel
theorem cert086_valid : CertificateValid cert086 := check_sound cert086 cert086_checked

/-- Input certificate 87, rule 160, onset 1. -/
def cert087 : Cert := { r := 160, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert087_checked : check cert087 = true := by
  decide +kernel
theorem cert087_valid : CertificateValid cert087 := check_sound cert087 cert087_checked

/-- Input certificate 88, rule 162, onset 1. -/
def cert088 : Cert := { r := 162, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert088_checked : check cert088 = true := by
  decide +kernel
theorem cert088_valid : CertificateValid cert088 := check_sound cert088 cert088_checked

/-- Input certificate 89, rule 163, onset 2. -/
def cert089 : Cert := { r := 163, L := 1, R := 4, M := 2, onset := 2, word := [some false, some true, some false, some true, some false, some true, some false, some true], sets := [
  [[[0]], [], [], [[1], [3]], [[0], [2]], [], [], [[1], [3]], [[0], [2], [3]], [[1], [3]]],
  [[[3]], [], [], [[0], [2]], [[1], [3]], [], [], [[0], [2]], [[1], [3]], [[0], [2], [3]]],
  [[[0]], [], [], [[1], [3]], [[0], [2]], [], [], [[1], [3]], [[0], [2], [3]], [[1], [3]]],
  [[[3]], [], [], [[0], [2]], [[1], [3]], [], [], [[0], [2]], [[1], [3]], [[0], [2], [3]]],
  [[[0]], [], [], [[1], [3]], [[0], [2]], [], [], [[1], [3]], [[0], [2], [3]], [[1], [3]]],
  [[[3]], [], [], [[0], [2]], [[1], [3]], [], [], [[0], [2]], [[1], [3]], [[0], [2], [3]]],
  [[[0]], [], [], [[1], [3]], [[0], [2]], [], [], [[1], [3]], [[0], [2], [3]], [[1], [3]]],
  [[[3]], [], [], [[0], [2]], [[1], [3]], [], [], [[0], [2]], [[1], [3]], [[0], [2], [3]]]
] }

theorem cert089_checked : check cert089 = true := by
  decide +kernel
theorem cert089_valid : CertificateValid cert089 := check_sound cert089 cert089_checked

/-- Input certificate 90, rule 164, onset 0. -/
def cert090 : Cert := { r := 164, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert090_checked : check cert090 = true := by
  decide +kernel
theorem cert090_valid : CertificateValid cert090 := check_sound cert090 cert090_checked

/-- Input certificate 91, rule 165, onset 0. -/
def cert091 : Cert := { r := 165, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert091_checked : check cert091 = true := by
  decide +kernel
theorem cert091_valid : CertificateValid cert091 := check_sound cert091 cert091_checked

/-- Input certificate 92, rule 166, onset 2. -/
def cert092 : Cert := { r := 166, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert092_checked : check cert092 = true := by
  decide +kernel
theorem cert092_valid : CertificateValid cert092 := check_sound cert092 cert092_checked

/-- Input certificate 93, rule 168, onset 1. -/
def cert093 : Cert := { r := 168, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert093_checked : check cert093 = true := by
  decide +kernel
theorem cert093_valid : CertificateValid cert093 := check_sound cert093 cert093_checked

/-- Input certificate 94, rule 170, onset 1. -/
def cert094 : Cert := { r := 170, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert094_checked : check cert094 = true := by
  decide +kernel
theorem cert094_valid : CertificateValid cert094 := check_sound cert094 cert094_checked

/-- Input certificate 95, rule 171, onset 3. -/
def cert095 : Cert := { r := 171, L := 1, R := 1, M := 1, onset := 3, word := [some true], sets := [
  [[[3]], [[1], [3]]]
] }

theorem cert095_checked : check cert095 = true := by
  decide +kernel
theorem cert095_valid : CertificateValid cert095 := check_sound cert095 cert095_checked

/-- Input certificate 96, rule 172, onset 0. -/
def cert096 : Cert := { r := 172, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert096_checked : check cert096 = true := by
  decide +kernel
theorem cert096_valid : CertificateValid cert096 := check_sound cert096 cert096_checked

/-- Input certificate 97, rule 173, onset 0. -/
def cert097 : Cert := { r := 173, L := 2, R := 4, M := 2, onset := 0, word := [some true, some true, some true, some true], sets := [
  [[[3, 0], [3, 3]], [], [], [[0, 0], [3, 3]], [[0, 0], [3, 3]], [], [], [[0, 0], [3, 1], [3, 3]], [[0, 0], [1, 3], [3, 3]], [[0, 0], [3, 1], [3, 3]]],
  [[[3, 0], [3, 3]], [], [], [[0, 3], [3, 3]], [[3, 3]], [], [], [[3, 3]], [[3, 1], [3, 3]], [[1, 3], [3, 3]]],
  [[[3, 3]], [], [], [[3, 1], [3, 3]], [[1, 3], [3, 3]], [], [], [[3, 3]], [[1, 3], [3, 3]], [[3, 1], [3, 3]]],
  [[[3, 3]], [], [], [[3, 3]], [[3, 1], [3, 3]], [], [], [[1, 3], [3, 3]], [[3, 1], [3, 3]], [[1, 3], [3, 3]]]
] }

theorem cert097_checked : check cert097 = true := by
  decide +kernel
theorem cert097_valid : CertificateValid cert097 := check_sound cert097 cert097_checked

/-- Input certificate 98, rule 174, onset 2. -/
def cert098 : Cert := { r := 174, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert098_checked : check cert098 = true := by
  decide +kernel
theorem cert098_valid : CertificateValid cert098 := check_sound cert098 cert098_checked

/-- Input certificate 99, rule 178, onset 0. -/
def cert099 : Cert := { r := 178, L := 1, R := 2, M := 1, onset := 0, word := [some true, some false], sets := [
  [[[3]], [[0]], [[0], [3]]],
  [[[0]], [[3]], [[0], [3]]]
] }

theorem cert099_checked : check cert099 = true := by
  decide +kernel
theorem cert099_valid : CertificateValid cert099 := check_sound cert099 cert099_checked

/-- Input certificate 100, rule 179, onset 0. -/
def cert100 : Cert := { r := 179, L := 1, R := 2, M := 1, onset := 0, word := [some true, some false], sets := [
  [[[3]], [[0]], [[0], [3]]],
  [[[0]], [[3]], [[0], [3]]]
] }

theorem cert100_checked : check cert100 = true := by
  decide +kernel
theorem cert100_valid : CertificateValid cert100 := check_sound cert100 cert100_checked

/-- Input certificate 101, rule 182, onset 0. -/
def cert101 : Cert := { r := 182, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [3]]]
] }

theorem cert101_checked : check cert101 = true := by
  decide +kernel
theorem cert101_valid : CertificateValid cert101 := check_sound cert101 cert101_checked

def block08 : List Cert := [cert086, cert087, cert088, cert089, cert090, cert091, cert092, cert093, cert094, cert095, cert096, cert097, cert098, cert099, cert100, cert101]
theorem block08_check : block08.all check = true := by
  simp [block08, cert086_checked, cert087_checked, cert088_checked, cert089_checked, cert090_checked, cert091_checked, cert092_checked, cert093_checked, cert094_checked, cert095_checked, cert096_checked, cert097_checked, cert098_checked, cert099_checked, cert100_checked, cert101_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
