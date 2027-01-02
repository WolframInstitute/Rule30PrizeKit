module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 16, rule 19, onset 2. -/
def cert016 : Cert := { r := 19, L := 1, R := 1, M := 1, onset := 2, word := [some false, some true], sets := [
  [[[0]], [[0]]],
  [[[3]], [[3]]]
] }

theorem cert016_checked : check cert016 = true := by
  decide +kernel
theorem cert016_valid : CertificateValid cert016 := check_sound cert016 cert016_checked

/-- Input certificate 17, rule 22, onset 2. -/
def cert017 : Cert := { r := 22, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [3]]]
] }

theorem cert017_checked : check cert017 = true := by
  decide +kernel
theorem cert017_valid : CertificateValid cert017 := check_sound cert017 cert017_checked

/-- Input certificate 18, rule 23, onset 1. -/
def cert018 : Cert := { r := 23, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[3]]],
  [[[0]], [[0]]]
] }

theorem cert018_checked : check cert018 = true := by
  decide +kernel
theorem cert018_valid : CertificateValid cert018 := check_sound cert018 cert018_checked

/-- Input certificate 19, rule 24, onset 1. -/
def cert019 : Cert := { r := 24, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [1]]]
] }

theorem cert019_checked : check cert019 = true := by
  decide +kernel
theorem cert019_valid : CertificateValid cert019 := check_sound cert019 cert019_checked

/-- Input certificate 20, rule 26, onset 1. -/
def cert020 : Cert := { r := 26, L := 1, R := 4, M := 2, onset := 1, word := [some false, some false, some false, some false], sets := [
  [[[0]], [], [], [[0], [3]], [[0]], [], [], [[0], [3]], [[0]], [[0], [3]]],
  [[[0]], [], [], [[0]], [[0], [3]], [], [], [[0]], [[0], [3]], [[0]]],
  [[[0]], [], [], [[0], [3]], [[0]], [], [], [[0], [3]], [[0]], [[0], [3]]],
  [[[0]], [], [], [[0]], [[0], [3]], [], [], [[0]], [[0], [3]], [[0]]]
] }

theorem cert020_checked : check cert020 = true := by
  decide +kernel
theorem cert020_valid : CertificateValid cert020 := check_sound cert020 cert020_checked

/-- Input certificate 21, rule 27, onset 2. -/
def cert021 : Cert := { r := 27, L := 1, R := 1, M := 1, onset := 2, word := [some false, some true], sets := [
  [[[0]], [[0], [1]]],
  [[[3]], [[2], [3]]]
] }

theorem cert021_checked : check cert021 = true := by
  decide +kernel
theorem cert021_valid : CertificateValid cert021 := check_sound cert021 cert021_checked

/-- Input certificate 22, rule 28, onset 0. -/
def cert022 : Cert := { r := 28, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [1]]]
] }

theorem cert022_checked : check cert022 = true := by
  decide +kernel
theorem cert022_valid : CertificateValid cert022 := check_sound cert022 cert022_checked

/-- Input certificate 23, rule 29, onset 0. -/
def cert023 : Cert := { r := 29, L := 1, R := 2, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0], [1]], [[0], [1], [2], [3]]]
] }

theorem cert023_checked : check cert023 = true := by
  decide +kernel
theorem cert023_valid : CertificateValid cert023 := check_sound cert023 cert023_checked

/-- Input certificate 24, rule 31, onset 1. -/
def cert024 : Cert := { r := 31, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[3]]],
  [[[0]], [[0]]]
] }

theorem cert024_checked : check cert024 = true := by
  decide +kernel
theorem cert024_valid : CertificateValid cert024 := check_sound cert024 cert024_checked

/-- Input certificate 25, rule 32, onset 1. -/
def cert025 : Cert := { r := 32, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert025_checked : check cert025 = true := by
  decide +kernel
theorem cert025_valid : CertificateValid cert025 := check_sound cert025 cert025_checked

/-- Input certificate 26, rule 33, onset 0. -/
def cert026 : Cert := { r := 33, L := 1, R := 1, M := 1, onset := 0, word := [some true, some false], sets := [
  [[[3]], [[0], [3]]],
  [[[0]], [[0], [3]]]
] }

theorem cert026_checked : check cert026 = true := by
  decide +kernel
theorem cert026_valid : CertificateValid cert026 := check_sound cert026 cert026_checked

/-- Input certificate 27, rule 34, onset 1. -/
def cert027 : Cert := { r := 34, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert027_checked : check cert027 = true := by
  decide +kernel
theorem cert027_valid : CertificateValid cert027 := check_sound cert027 cert027_checked

/-- Input certificate 28, rule 35, onset 2. -/
def cert028 : Cert := { r := 35, L := 1, R := 1, M := 1, onset := 2, word := [some false, some true], sets := [
  [[[0]], [[0], [1]]],
  [[[3]], [[2], [3]]]
] }

theorem cert028_checked : check cert028 = true := by
  decide +kernel
theorem cert028_valid : CertificateValid cert028 := check_sound cert028 cert028_checked

/-- Input certificate 29, rule 36, onset 0. -/
def cert029 : Cert := { r := 36, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert029_checked : check cert029 = true := by
  decide +kernel
theorem cert029_valid : CertificateValid cert029 := check_sound cert029 cert029_checked

/-- Input certificate 30, rule 38, onset 2. -/
def cert030 : Cert := { r := 38, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert030_checked : check cert030 = true := by
  decide +kernel
theorem cert030_valid : CertificateValid cert030 := check_sound cert030 cert030_checked

/-- Input certificate 31, rule 39, onset 1. -/
def cert031 : Cert := { r := 39, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[2], [3]]],
  [[[0]], [[0], [1]]]
] }

theorem cert031_checked : check cert031 = true := by
  decide +kernel
theorem cert031_valid : CertificateValid cert031 := check_sound cert031 cert031_checked

def block01 : List Cert := [cert016, cert017, cert018, cert019, cert020, cert021, cert022, cert023, cert024, cert025, cert026, cert027, cert028, cert029, cert030, cert031]
theorem block01_check : block01.all check = true := by
  simp [block01, cert016_checked, cert017_checked, cert018_checked, cert019_checked, cert020_checked, cert021_checked, cert022_checked, cert023_checked, cert024_checked, cert025_checked, cert026_checked, cert027_checked, cert028_checked, cert029_checked, cert030_checked, cert031_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
