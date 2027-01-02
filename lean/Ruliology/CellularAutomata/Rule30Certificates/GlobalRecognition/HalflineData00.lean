module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Input certificate 0, rule 0, onset 1. -/
def cert000 : Cert := { r := 0, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert000_checked : check cert000 = true := by
  decide +kernel
theorem cert000_valid : CertificateValid cert000 := check_sound cert000 cert000_checked

/-- Input certificate 1, rule 1, onset 0. -/
def cert001 : Cert := { r := 1, L := 1, R := 2, M := 1, onset := 0, word := [some true, some false], sets := [
  [[[3]], [[0]], [[0]]],
  [[[0]], [[0]], [[3]]]
] }

theorem cert001_checked : check cert001 = true := by
  decide +kernel
theorem cert001_valid : CertificateValid cert001 := check_sound cert001 cert001_checked

/-- Input certificate 2, rule 2, onset 1. -/
def cert002 : Cert := { r := 2, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert002_checked : check cert002 = true := by
  decide +kernel
theorem cert002_valid : CertificateValid cert002 := check_sound cert002 cert002_checked

/-- Input certificate 3, rule 3, onset 2. -/
def cert003 : Cert := { r := 3, L := 1, R := 1, M := 1, onset := 2, word := [some false, some true], sets := [
  [[[0]], [[0], [1]]],
  [[[3]], [[2], [3]]]
] }

theorem cert003_checked : check cert003 = true := by
  decide +kernel
theorem cert003_valid : CertificateValid cert003 := check_sound cert003 cert003_checked

/-- Input certificate 4, rule 4, onset 0. -/
def cert004 : Cert := { r := 4, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert004_checked : check cert004 = true := by
  decide +kernel
theorem cert004_valid : CertificateValid cert004 := check_sound cert004 cert004_checked

/-- Input certificate 5, rule 5, onset 0. -/
def cert005 : Cert := { r := 5, L := 1, R := 2, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]], [[0], [3]]]
] }

theorem cert005_checked : check cert005 = true := by
  decide +kernel
theorem cert005_valid : CertificateValid cert005 := check_sound cert005 cert005_checked

/-- Input certificate 6, rule 6, onset 2. -/
def cert006 : Cert := { r := 6, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert006_checked : check cert006 = true := by
  decide +kernel
theorem cert006_valid : CertificateValid cert006 := check_sound cert006 cert006_checked

/-- Input certificate 7, rule 7, onset 1. -/
def cert007 : Cert := { r := 7, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[2], [3]]],
  [[[0]], [[0], [1]]]
] }

theorem cert007_checked : check cert007 = true := by
  decide +kernel
theorem cert007_valid : CertificateValid cert007 := check_sound cert007 cert007_checked

/-- Input certificate 8, rule 8, onset 1. -/
def cert008 : Cert := { r := 8, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0]]]
] }

theorem cert008_checked : check cert008 = true := by
  decide +kernel
theorem cert008_valid : CertificateValid cert008 := check_sound cert008 cert008_checked

/-- Input certificate 9, rule 10, onset 1. -/
def cert009 : Cert := { r := 10, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert009_checked : check cert009 = true := by
  decide +kernel
theorem cert009_valid : CertificateValid cert009 := check_sound cert009 cert009_checked

/-- Input certificate 10, rule 11, onset 2. -/
def cert010 : Cert := { r := 11, L := 1, R := 1, M := 1, onset := 2, word := [some false, some true], sets := [
  [[[0]], [[0], [1]]],
  [[[3]], [[2], [3]]]
] }

theorem cert010_checked : check cert010 = true := by
  decide +kernel
theorem cert010_valid : CertificateValid cert010 := check_sound cert010 cert010_checked

/-- Input certificate 11, rule 12, onset 0. -/
def cert011 : Cert := { r := 12, L := 1, R := 1, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]]]
] }

theorem cert011_checked : check cert011 = true := by
  decide +kernel
theorem cert011_valid : CertificateValid cert011 := check_sound cert011 cert011_checked

/-- Input certificate 12, rule 13, onset 0. -/
def cert012 : Cert := { r := 13, L := 1, R := 2, M := 1, onset := 0, word := [some true], sets := [
  [[[3]], [[0]], [[0], [1], [2], [3]]]
] }

theorem cert012_checked : check cert012 = true := by
  decide +kernel
theorem cert012_valid : CertificateValid cert012 := check_sound cert012 cert012_checked

/-- Input certificate 13, rule 14, onset 2. -/
def cert013 : Cert := { r := 14, L := 1, R := 1, M := 1, onset := 2, word := [some false], sets := [
  [[[0]], [[0], [2]]]
] }

theorem cert013_checked : check cert013 = true := by
  decide +kernel
theorem cert013_valid : CertificateValid cert013 := check_sound cert013 cert013_checked

/-- Input certificate 14, rule 15, onset 1. -/
def cert014 : Cert := { r := 15, L := 1, R := 1, M := 1, onset := 1, word := [some true, some false], sets := [
  [[[3]], [[2], [3]]],
  [[[0]], [[0], [1]]]
] }

theorem cert014_checked : check cert014 = true := by
  decide +kernel
theorem cert014_valid : CertificateValid cert014 := check_sound cert014 cert014_checked

/-- Input certificate 15, rule 18, onset 1. -/
def cert015 : Cert := { r := 18, L := 1, R := 1, M := 1, onset := 1, word := [some false], sets := [
  [[[0]], [[0], [3]]]
] }

theorem cert015_checked : check cert015 = true := by
  decide +kernel
theorem cert015_valid : CertificateValid cert015 := check_sound cert015 cert015_checked

def block00 : List Cert := [cert000, cert001, cert002, cert003, cert004, cert005, cert006, cert007, cert008, cert009, cert010, cert011, cert012, cert013, cert014, cert015]
theorem block00_check : block00.all check = true := by
  simp [block00, cert000_checked, cert001_checked, cert002_checked, cert003_checked, cert004_checked, cert005_checked, cert006_checked, cert007_checked, cert008_checked, cert009_checked, cert010_checked, cert011_checked, cert012_checked, cert013_checked, cert014_checked, cert015_checked]
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
