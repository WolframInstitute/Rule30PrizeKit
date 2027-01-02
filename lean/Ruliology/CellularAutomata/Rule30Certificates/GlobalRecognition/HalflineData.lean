module

public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData00
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData01
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData02
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData03
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData04
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData05
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData06
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData07
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData08
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData09
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData10
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData11
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData12
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData13
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData14
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData15
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData16

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
open HalflineCheck
namespace HalflineData
def certs : List Cert := block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16
theorem certs_count : certs.length = 144 := by decide +kernel
theorem certs_checked : certs.all check = true := by
  simp [certs, List.all_append, block00_check, block01_check, block02_check, block03_check, block04_check, block05_check, block06_check, block07_check, block08_check, block09_check, block10_check, block11_check, block12_check, block13_check, block14_check, block15_check, block16_check]
theorem certs_valid (c : Cert) (h : c ∈ certs) : CertificateValid c :=
  check_sound c (List.all_eq_true.mp certs_checked c h)
#print axioms certs_valid
end HalflineData

end Ruliology.CellularAutomata.Rule30GlobalRecognition
