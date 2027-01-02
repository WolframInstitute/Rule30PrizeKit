module

public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData
public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineSound
public import Ruliology.CellularAutomata.Rule30GlobalRecognition.CenterBridge
public import Ruliology.CellularAutomata.Rule30GlobalRecognition.PeriodicAgreement

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

/-! The 35 finite trace signatures give the quotient of the **entire** infinite
    center traces. Learned half-line certificates are the verified evidence. -/
namespace GlobalQuotient
open GlobalRecognition
open HalflineCheck HalflineData
open DecisionQuotient (signature table quotientWords)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def canonicalWords : List (Nat × Nat) := [(1,0), (89478485,1), (44739241,3), (134217727,4), (3,6), (44739243,7), (44739253,9), (44737361,25), (97100603,30), (89478487,37), (44739237,41), (106805863,45), (53687091,54), (19173961,57), (44739245,59), (44740183,61), (57521883,62), (14443825,75), (89478481,91), (44739577,107), (115043767,109), (44739327,111), (32907,126), (134184821,129), (32318131,135), (44386965,137), (134217721,139), (134217715,143), (26843545,147), (125269879,158), (134151915,167), (134217701,169), (134217723,175), (134217725,187), (134217717,233)]
def canonical (r : Nat) : Nat := ((canonicalWords.find? (fun p => p.1 == table[r]!)).map Prod.snd).getD 0
private theorem rep000 (t : Nat) : evolve 0 t 0 = evolve (canonical 0) t 0 := by
  change evolve 0 t 0 = evolve 0 t 0
  rfl
private theorem rep001 (t : Nat) : evolve 1 t 0 = evolve (canonical 1) t 0 := by
  change evolve 1 t 0 = evolve 1 t 0
  rfl
private theorem rep002 (t : Nat) : evolve 2 t 0 = evolve (canonical 2) t 0 := by
  change evolve 2 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert002.onset, evolve 2 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert002 cert000 cert002_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep003 (t : Nat) : evolve 3 t 0 = evolve (canonical 3) t 0 := by
  change evolve 3 t 0 = evolve 3 t 0
  rfl
private theorem rep004 (t : Nat) : evolve 4 t 0 = evolve (canonical 4) t 0 := by
  change evolve 4 t 0 = evolve 4 t 0
  rfl
private theorem rep005 (t : Nat) : evolve 5 t 0 = evolve (canonical 5) t 0 := by
  change evolve 5 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert005.onset, evolve 5 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert005 cert004 cert005_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep006 (t : Nat) : evolve 6 t 0 = evolve (canonical 6) t 0 := by
  change evolve 6 t 0 = evolve 6 t 0
  rfl
private theorem rep007 (t : Nat) : evolve 7 t 0 = evolve (canonical 7) t 0 := by
  change evolve 7 t 0 = evolve 7 t 0
  rfl
private theorem rep008 (t : Nat) : evolve 8 t 0 = evolve (canonical 8) t 0 := by
  change evolve 8 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert008.onset, evolve 8 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert008 cert000 cert008_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep009 (t : Nat) : evolve 9 t 0 = evolve (canonical 9) t 0 := by
  change evolve 9 t 0 = evolve 9 t 0
  rfl
private theorem rep010 (t : Nat) : evolve 10 t 0 = evolve (canonical 10) t 0 := by
  change evolve 10 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert009.onset, evolve 10 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert009 cert000 cert009_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep011 (t : Nat) : evolve 11 t 0 = evolve (canonical 11) t 0 := by
  change evolve 11 t 0 = evolve 3 t 0
  have hp : ∀ u : Fin cert010.onset, evolve 11 u.val 0 = evolve 3 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert010 cert003 cert010_valid cert003_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep012 (t : Nat) : evolve 12 t 0 = evolve (canonical 12) t 0 := by
  change evolve 12 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert011.onset, evolve 12 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert011 cert004 cert011_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep013 (t : Nat) : evolve 13 t 0 = evolve (canonical 13) t 0 := by
  change evolve 13 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert012.onset, evolve 13 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert012 cert004 cert012_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep014 (t : Nat) : evolve 14 t 0 = evolve (canonical 14) t 0 := by
  change evolve 14 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert013.onset, evolve 14 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert013 cert006 cert013_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep015 (t : Nat) : evolve 15 t 0 = evolve (canonical 15) t 0 := by
  change evolve 15 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert014.onset, evolve 15 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert014 cert007 cert014_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep016 (t : Nat) : evolve 16 t 0 = evolve (canonical 16) t 0 := by
  change evolve 16 t 0 = evolve 0 t 0
  calc
    evolve 16 t 0 = evolve 2 t 0 := CenterBridge.reflected_center 16 2 (by decide +kernel) t
    _ = evolve 0 t 0 := rep002 t
private theorem rep017 (t : Nat) : evolve 17 t 0 = evolve (canonical 17) t 0 := by
  change evolve 17 t 0 = evolve 3 t 0
  calc
    evolve 17 t 0 = evolve 3 t 0 := CenterBridge.reflected_center 17 3 (by decide +kernel) t
    _ = evolve 3 t 0 := rep003 t
private theorem rep018 (t : Nat) : evolve 18 t 0 = evolve (canonical 18) t 0 := by
  change evolve 18 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert015.onset, evolve 18 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert015 cert000 cert015_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep019 (t : Nat) : evolve 19 t 0 = evolve (canonical 19) t 0 := by
  change evolve 19 t 0 = evolve 3 t 0
  have hp : ∀ u : Fin cert016.onset, evolve 19 u.val 0 = evolve 3 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert016 cert003 cert016_valid cert003_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep020 (t : Nat) : evolve 20 t 0 = evolve (canonical 20) t 0 := by
  change evolve 20 t 0 = evolve 6 t 0
  calc
    evolve 20 t 0 = evolve 6 t 0 := CenterBridge.reflected_center 20 6 (by decide +kernel) t
    _ = evolve 6 t 0 := rep006 t
private theorem rep021 (t : Nat) : evolve 21 t 0 = evolve (canonical 21) t 0 := by
  change evolve 21 t 0 = evolve 7 t 0
  calc
    evolve 21 t 0 = evolve 7 t 0 := CenterBridge.reflected_center 21 7 (by decide +kernel) t
    _ = evolve 7 t 0 := rep007 t
private theorem rep022 (t : Nat) : evolve 22 t 0 = evolve (canonical 22) t 0 := by
  change evolve 22 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert017.onset, evolve 22 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert017 cert006 cert017_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep023 (t : Nat) : evolve 23 t 0 = evolve (canonical 23) t 0 := by
  change evolve 23 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert018.onset, evolve 23 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert018 cert007 cert018_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep024 (t : Nat) : evolve 24 t 0 = evolve (canonical 24) t 0 := by
  change evolve 24 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert019.onset, evolve 24 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert019 cert000 cert019_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep025 (t : Nat) : evolve 25 t 0 = evolve (canonical 25) t 0 := by
  change evolve 25 t 0 = evolve 25 t 0
  rfl
private theorem rep026 (t : Nat) : evolve 26 t 0 = evolve (canonical 26) t 0 := by
  change evolve 26 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert020.onset, evolve 26 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert020 cert000 cert020_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep027 (t : Nat) : evolve 27 t 0 = evolve (canonical 27) t 0 := by
  change evolve 27 t 0 = evolve 3 t 0
  have hp : ∀ u : Fin cert021.onset, evolve 27 u.val 0 = evolve 3 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert021 cert003 cert021_valid cert003_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep028 (t : Nat) : evolve 28 t 0 = evolve (canonical 28) t 0 := by
  change evolve 28 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert022.onset, evolve 28 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert022 cert004 cert022_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep029 (t : Nat) : evolve 29 t 0 = evolve (canonical 29) t 0 := by
  change evolve 29 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert023.onset, evolve 29 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert023 cert004 cert023_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep030 (t : Nat) : evolve 30 t 0 = evolve (canonical 30) t 0 := by
  change evolve 30 t 0 = evolve 30 t 0
  rfl
private theorem rep031 (t : Nat) : evolve 31 t 0 = evolve (canonical 31) t 0 := by
  change evolve 31 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert024.onset, evolve 31 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert024 cert007 cert024_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep032 (t : Nat) : evolve 32 t 0 = evolve (canonical 32) t 0 := by
  change evolve 32 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert025.onset, evolve 32 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert025 cert000 cert025_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep033 (t : Nat) : evolve 33 t 0 = evolve (canonical 33) t 0 := by
  change evolve 33 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert026.onset, evolve 33 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert026 cert001 cert026_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep034 (t : Nat) : evolve 34 t 0 = evolve (canonical 34) t 0 := by
  change evolve 34 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert027.onset, evolve 34 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert027 cert000 cert027_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep035 (t : Nat) : evolve 35 t 0 = evolve (canonical 35) t 0 := by
  change evolve 35 t 0 = evolve 3 t 0
  have hp : ∀ u : Fin cert028.onset, evolve 35 u.val 0 = evolve 3 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert028 cert003 cert028_valid cert003_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep036 (t : Nat) : evolve 36 t 0 = evolve (canonical 36) t 0 := by
  change evolve 36 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert029.onset, evolve 36 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert029 cert004 cert029_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep037 (t : Nat) : evolve 37 t 0 = evolve (canonical 37) t 0 := by
  change evolve 37 t 0 = evolve 37 t 0
  rfl
private theorem rep038 (t : Nat) : evolve 38 t 0 = evolve (canonical 38) t 0 := by
  change evolve 38 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert030.onset, evolve 38 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert030 cert006 cert030_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep039 (t : Nat) : evolve 39 t 0 = evolve (canonical 39) t 0 := by
  change evolve 39 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert031.onset, evolve 39 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert031 cert007 cert031_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep040 (t : Nat) : evolve 40 t 0 = evolve (canonical 40) t 0 := by
  change evolve 40 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert032.onset, evolve 40 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert032 cert000 cert032_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep041 (t : Nat) : evolve 41 t 0 = evolve (canonical 41) t 0 := by
  change evolve 41 t 0 = evolve 41 t 0
  rfl
private theorem rep042 (t : Nat) : evolve 42 t 0 = evolve (canonical 42) t 0 := by
  change evolve 42 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert033.onset, evolve 42 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert033 cert000 cert033_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep043 (t : Nat) : evolve 43 t 0 = evolve (canonical 43) t 0 := by
  change evolve 43 t 0 = evolve 3 t 0
  have hp : ∀ u : Fin cert034.onset, evolve 43 u.val 0 = evolve 3 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert034 cert003 cert034_valid cert003_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep044 (t : Nat) : evolve 44 t 0 = evolve (canonical 44) t 0 := by
  change evolve 44 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert035.onset, evolve 44 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert035 cert004 cert035_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep045 (t : Nat) : evolve 45 t 0 = evolve (canonical 45) t 0 := by
  change evolve 45 t 0 = evolve 45 t 0
  rfl
private theorem rep046 (t : Nat) : evolve 46 t 0 = evolve (canonical 46) t 0 := by
  change evolve 46 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert036.onset, evolve 46 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert036 cert006 cert036_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep047 (t : Nat) : evolve 47 t 0 = evolve (canonical 47) t 0 := by
  change evolve 47 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert037.onset, evolve 47 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert037 cert007 cert037_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep048 (t : Nat) : evolve 48 t 0 = evolve (canonical 48) t 0 := by
  change evolve 48 t 0 = evolve 0 t 0
  calc
    evolve 48 t 0 = evolve 34 t 0 := CenterBridge.reflected_center 48 34 (by decide +kernel) t
    _ = evolve 0 t 0 := rep034 t
private theorem rep049 (t : Nat) : evolve 49 t 0 = evolve (canonical 49) t 0 := by
  change evolve 49 t 0 = evolve 3 t 0
  calc
    evolve 49 t 0 = evolve 35 t 0 := CenterBridge.reflected_center 49 35 (by decide +kernel) t
    _ = evolve 3 t 0 := rep035 t
private theorem rep050 (t : Nat) : evolve 50 t 0 = evolve (canonical 50) t 0 := by
  change evolve 50 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert038.onset, evolve 50 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert038 cert001 cert038_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep051 (t : Nat) : evolve 51 t 0 = evolve (canonical 51) t 0 := by
  change evolve 51 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert039.onset, evolve 51 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert039 cert001 cert039_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep052 (t : Nat) : evolve 52 t 0 = evolve (canonical 52) t 0 := by
  change evolve 52 t 0 = evolve 6 t 0
  calc
    evolve 52 t 0 = evolve 38 t 0 := CenterBridge.reflected_center 52 38 (by decide +kernel) t
    _ = evolve 6 t 0 := rep038 t
private theorem rep053 (t : Nat) : evolve 53 t 0 = evolve (canonical 53) t 0 := by
  change evolve 53 t 0 = evolve 7 t 0
  calc
    evolve 53 t 0 = evolve 39 t 0 := CenterBridge.reflected_center 53 39 (by decide +kernel) t
    _ = evolve 7 t 0 := rep039 t
private theorem rep054 (t : Nat) : evolve 54 t 0 = evolve (canonical 54) t 0 := by
  change evolve 54 t 0 = evolve 54 t 0
  rfl
private theorem rep055 (t : Nat) : evolve 55 t 0 = evolve (canonical 55) t 0 := by
  change evolve 55 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert040.onset, evolve 55 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert040 cert007 cert040_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep056 (t : Nat) : evolve 56 t 0 = evolve (canonical 56) t 0 := by
  change evolve 56 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert041.onset, evolve 56 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert041 cert000 cert041_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep057 (t : Nat) : evolve 57 t 0 = evolve (canonical 57) t 0 := by
  change evolve 57 t 0 = evolve 57 t 0
  rfl
private theorem rep058 (t : Nat) : evolve 58 t 0 = evolve (canonical 58) t 0 := by
  change evolve 58 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert043.onset, evolve 58 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert043 cert001 cert043_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep059 (t : Nat) : evolve 59 t 0 = evolve (canonical 59) t 0 := by
  change evolve 59 t 0 = evolve 59 t 0
  rfl
private theorem rep060 (t : Nat) : evolve 60 t 0 = evolve (canonical 60) t 0 := by
  change evolve 60 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert044.onset, evolve 60 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert044 cert004 cert044_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep061 (t : Nat) : evolve 61 t 0 = evolve (canonical 61) t 0 := by
  change evolve 61 t 0 = evolve 61 t 0
  rfl
private theorem rep062 (t : Nat) : evolve 62 t 0 = evolve (canonical 62) t 0 := by
  change evolve 62 t 0 = evolve 62 t 0
  rfl
private theorem rep063 (t : Nat) : evolve 63 t 0 = evolve (canonical 63) t 0 := by
  change evolve 63 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert045.onset, evolve 63 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert045 cert007 cert045_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep064 (t : Nat) : evolve 64 t 0 = evolve (canonical 64) t 0 := by
  change evolve 64 t 0 = evolve 0 t 0
  calc
    evolve 64 t 0 = evolve 8 t 0 := CenterBridge.reflected_center 64 8 (by decide +kernel) t
    _ = evolve 0 t 0 := rep008 t
private theorem rep065 (t : Nat) : evolve 65 t 0 = evolve (canonical 65) t 0 := by
  change evolve 65 t 0 = evolve 9 t 0
  calc
    evolve 65 t 0 = evolve 9 t 0 := CenterBridge.reflected_center 65 9 (by decide +kernel) t
    _ = evolve 9 t 0 := rep009 t
private theorem rep066 (t : Nat) : evolve 66 t 0 = evolve (canonical 66) t 0 := by
  change evolve 66 t 0 = evolve 0 t 0
  calc
    evolve 66 t 0 = evolve 24 t 0 := CenterBridge.reflected_center 66 24 (by decide +kernel) t
    _ = evolve 0 t 0 := rep024 t
private theorem rep067 (t : Nat) : evolve 67 t 0 = evolve (canonical 67) t 0 := by
  change evolve 67 t 0 = evolve 25 t 0
  calc
    evolve 67 t 0 = evolve 25 t 0 := CenterBridge.reflected_center 67 25 (by decide +kernel) t
    _ = evolve 25 t 0 := rep025 t
private theorem rep068 (t : Nat) : evolve 68 t 0 = evolve (canonical 68) t 0 := by
  change evolve 68 t 0 = evolve 4 t 0
  calc
    evolve 68 t 0 = evolve 12 t 0 := CenterBridge.reflected_center 68 12 (by decide +kernel) t
    _ = evolve 4 t 0 := rep012 t
private theorem rep069 (t : Nat) : evolve 69 t 0 = evolve (canonical 69) t 0 := by
  change evolve 69 t 0 = evolve 4 t 0
  calc
    evolve 69 t 0 = evolve 13 t 0 := CenterBridge.reflected_center 69 13 (by decide +kernel) t
    _ = evolve 4 t 0 := rep013 t
private theorem rep070 (t : Nat) : evolve 70 t 0 = evolve (canonical 70) t 0 := by
  change evolve 70 t 0 = evolve 4 t 0
  calc
    evolve 70 t 0 = evolve 28 t 0 := CenterBridge.reflected_center 70 28 (by decide +kernel) t
    _ = evolve 4 t 0 := rep028 t
private theorem rep071 (t : Nat) : evolve 71 t 0 = evolve (canonical 71) t 0 := by
  change evolve 71 t 0 = evolve 4 t 0
  calc
    evolve 71 t 0 = evolve 29 t 0 := CenterBridge.reflected_center 71 29 (by decide +kernel) t
    _ = evolve 4 t 0 := rep029 t
private theorem rep072 (t : Nat) : evolve 72 t 0 = evolve (canonical 72) t 0 := by
  change evolve 72 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert046.onset, evolve 72 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert046 cert000 cert046_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep073 (t : Nat) : evolve 73 t 0 = evolve (canonical 73) t 0 := by
  change evolve 73 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert047.onset, evolve 73 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert047 cert001 cert047_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep074 (t : Nat) : evolve 74 t 0 = evolve (canonical 74) t 0 := by
  change evolve 74 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert048.onset, evolve 74 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert048 cert000 cert048_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep075 (t : Nat) : evolve 75 t 0 = evolve (canonical 75) t 0 := by
  change evolve 75 t 0 = evolve 75 t 0
  rfl
private theorem rep076 (t : Nat) : evolve 76 t 0 = evolve (canonical 76) t 0 := by
  change evolve 76 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert049.onset, evolve 76 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert049 cert004 cert049_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep077 (t : Nat) : evolve 77 t 0 = evolve (canonical 77) t 0 := by
  change evolve 77 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert050.onset, evolve 77 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert050 cert004 cert050_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep078 (t : Nat) : evolve 78 t 0 = evolve (canonical 78) t 0 := by
  change evolve 78 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert051.onset, evolve 78 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert051 cert004 cert051_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep079 (t : Nat) : evolve 79 t 0 = evolve (canonical 79) t 0 := by
  change evolve 79 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert052.onset, evolve 79 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert052 cert004 cert052_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep080 (t : Nat) : evolve 80 t 0 = evolve (canonical 80) t 0 := by
  change evolve 80 t 0 = evolve 0 t 0
  calc
    evolve 80 t 0 = evolve 10 t 0 := CenterBridge.reflected_center 80 10 (by decide +kernel) t
    _ = evolve 0 t 0 := rep010 t
private theorem rep081 (t : Nat) : evolve 81 t 0 = evolve (canonical 81) t 0 := by
  change evolve 81 t 0 = evolve 3 t 0
  calc
    evolve 81 t 0 = evolve 11 t 0 := CenterBridge.reflected_center 81 11 (by decide +kernel) t
    _ = evolve 3 t 0 := rep011 t
private theorem rep082 (t : Nat) : evolve 82 t 0 = evolve (canonical 82) t 0 := by
  change evolve 82 t 0 = evolve 0 t 0
  calc
    evolve 82 t 0 = evolve 26 t 0 := CenterBridge.reflected_center 82 26 (by decide +kernel) t
    _ = evolve 0 t 0 := rep026 t
private theorem rep083 (t : Nat) : evolve 83 t 0 = evolve (canonical 83) t 0 := by
  change evolve 83 t 0 = evolve 3 t 0
  calc
    evolve 83 t 0 = evolve 27 t 0 := CenterBridge.reflected_center 83 27 (by decide +kernel) t
    _ = evolve 3 t 0 := rep027 t
private theorem rep084 (t : Nat) : evolve 84 t 0 = evolve (canonical 84) t 0 := by
  change evolve 84 t 0 = evolve 6 t 0
  calc
    evolve 84 t 0 = evolve 14 t 0 := CenterBridge.reflected_center 84 14 (by decide +kernel) t
    _ = evolve 6 t 0 := rep014 t
private theorem rep085 (t : Nat) : evolve 85 t 0 = evolve (canonical 85) t 0 := by
  change evolve 85 t 0 = evolve 7 t 0
  calc
    evolve 85 t 0 = evolve 15 t 0 := CenterBridge.reflected_center 85 15 (by decide +kernel) t
    _ = evolve 7 t 0 := rep015 t
private theorem rep086 (t : Nat) : evolve 86 t 0 = evolve (canonical 86) t 0 := by
  change evolve 86 t 0 = evolve 30 t 0
  calc
    evolve 86 t 0 = evolve 30 t 0 := CenterBridge.reflected_center 86 30 (by decide +kernel) t
    _ = evolve 30 t 0 := rep030 t
private theorem rep087 (t : Nat) : evolve 87 t 0 = evolve (canonical 87) t 0 := by
  change evolve 87 t 0 = evolve 7 t 0
  calc
    evolve 87 t 0 = evolve 31 t 0 := CenterBridge.reflected_center 87 31 (by decide +kernel) t
    _ = evolve 7 t 0 := rep031 t
private theorem rep088 (t : Nat) : evolve 88 t 0 = evolve (canonical 88) t 0 := by
  change evolve 88 t 0 = evolve 0 t 0
  calc
    evolve 88 t 0 = evolve 74 t 0 := CenterBridge.reflected_center 88 74 (by decide +kernel) t
    _ = evolve 0 t 0 := rep074 t
private theorem rep089 (t : Nat) : evolve 89 t 0 = evolve (canonical 89) t 0 := by
  change evolve 89 t 0 = evolve 75 t 0
  calc
    evolve 89 t 0 = evolve 75 t 0 := CenterBridge.reflected_center 89 75 (by decide +kernel) t
    _ = evolve 75 t 0 := rep075 t
private theorem rep090 (t : Nat) : evolve 90 t 0 = evolve (canonical 90) t 0 := by
  change evolve 90 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert053.onset, evolve 90 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert053 cert000 cert053_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep091 (t : Nat) : evolve 91 t 0 = evolve (canonical 91) t 0 := by
  change evolve 91 t 0 = evolve 91 t 0
  rfl
private theorem rep092 (t : Nat) : evolve 92 t 0 = evolve (canonical 92) t 0 := by
  change evolve 92 t 0 = evolve 4 t 0
  calc
    evolve 92 t 0 = evolve 78 t 0 := CenterBridge.reflected_center 92 78 (by decide +kernel) t
    _ = evolve 4 t 0 := rep078 t
private theorem rep093 (t : Nat) : evolve 93 t 0 = evolve (canonical 93) t 0 := by
  change evolve 93 t 0 = evolve 4 t 0
  calc
    evolve 93 t 0 = evolve 79 t 0 := CenterBridge.reflected_center 93 79 (by decide +kernel) t
    _ = evolve 4 t 0 := rep079 t
private theorem rep094 (t : Nat) : evolve 94 t 0 = evolve (canonical 94) t 0 := by
  change evolve 94 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert054.onset, evolve 94 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert054 cert006 cert054_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep095 (t : Nat) : evolve 95 t 0 = evolve (canonical 95) t 0 := by
  change evolve 95 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert055.onset, evolve 95 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert055 cert007 cert055_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep096 (t : Nat) : evolve 96 t 0 = evolve (canonical 96) t 0 := by
  change evolve 96 t 0 = evolve 0 t 0
  calc
    evolve 96 t 0 = evolve 40 t 0 := CenterBridge.reflected_center 96 40 (by decide +kernel) t
    _ = evolve 0 t 0 := rep040 t
private theorem rep097 (t : Nat) : evolve 97 t 0 = evolve (canonical 97) t 0 := by
  change evolve 97 t 0 = evolve 41 t 0
  calc
    evolve 97 t 0 = evolve 41 t 0 := CenterBridge.reflected_center 97 41 (by decide +kernel) t
    _ = evolve 41 t 0 := rep041 t
private theorem rep098 (t : Nat) : evolve 98 t 0 = evolve (canonical 98) t 0 := by
  change evolve 98 t 0 = evolve 0 t 0
  calc
    evolve 98 t 0 = evolve 56 t 0 := CenterBridge.reflected_center 98 56 (by decide +kernel) t
    _ = evolve 0 t 0 := rep056 t
private theorem rep099 (t : Nat) : evolve 99 t 0 = evolve (canonical 99) t 0 := by
  change evolve 99 t 0 = evolve 57 t 0
  calc
    evolve 99 t 0 = evolve 57 t 0 := CenterBridge.reflected_center 99 57 (by decide +kernel) t
    _ = evolve 57 t 0 := rep057 t
private theorem rep100 (t : Nat) : evolve 100 t 0 = evolve (canonical 100) t 0 := by
  change evolve 100 t 0 = evolve 4 t 0
  calc
    evolve 100 t 0 = evolve 44 t 0 := CenterBridge.reflected_center 100 44 (by decide +kernel) t
    _ = evolve 4 t 0 := rep044 t
private theorem rep101 (t : Nat) : evolve 101 t 0 = evolve (canonical 101) t 0 := by
  change evolve 101 t 0 = evolve 45 t 0
  calc
    evolve 101 t 0 = evolve 45 t 0 := CenterBridge.reflected_center 101 45 (by decide +kernel) t
    _ = evolve 45 t 0 := rep045 t
private theorem rep102 (t : Nat) : evolve 102 t 0 = evolve (canonical 102) t 0 := by
  change evolve 102 t 0 = evolve 4 t 0
  calc
    evolve 102 t 0 = evolve 60 t 0 := CenterBridge.reflected_center 102 60 (by decide +kernel) t
    _ = evolve 4 t 0 := rep060 t
private theorem rep103 (t : Nat) : evolve 103 t 0 = evolve (canonical 103) t 0 := by
  change evolve 103 t 0 = evolve 61 t 0
  calc
    evolve 103 t 0 = evolve 61 t 0 := CenterBridge.reflected_center 103 61 (by decide +kernel) t
    _ = evolve 61 t 0 := rep061 t
private theorem rep104 (t : Nat) : evolve 104 t 0 = evolve (canonical 104) t 0 := by
  change evolve 104 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert056.onset, evolve 104 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert056 cert000 cert056_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep105 (t : Nat) : evolve 105 t 0 = evolve (canonical 105) t 0 := by
  change evolve 105 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert057.onset, evolve 105 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert057 cert001 cert057_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep106 (t : Nat) : evolve 106 t 0 = evolve (canonical 106) t 0 := by
  change evolve 106 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert058.onset, evolve 106 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert058 cert000 cert058_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep107 (t : Nat) : evolve 107 t 0 = evolve (canonical 107) t 0 := by
  change evolve 107 t 0 = evolve 107 t 0
  rfl
private theorem rep108 (t : Nat) : evolve 108 t 0 = evolve (canonical 108) t 0 := by
  change evolve 108 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert059.onset, evolve 108 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert059 cert004 cert059_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep109 (t : Nat) : evolve 109 t 0 = evolve (canonical 109) t 0 := by
  change evolve 109 t 0 = evolve 109 t 0
  rfl
private theorem rep110 (t : Nat) : evolve 110 t 0 = evolve (canonical 110) t 0 := by
  change evolve 110 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert060.onset, evolve 110 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert060 cert004 cert060_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep111 (t : Nat) : evolve 111 t 0 = evolve (canonical 111) t 0 := by
  change evolve 111 t 0 = evolve 111 t 0
  rfl
private theorem rep112 (t : Nat) : evolve 112 t 0 = evolve (canonical 112) t 0 := by
  change evolve 112 t 0 = evolve 0 t 0
  calc
    evolve 112 t 0 = evolve 42 t 0 := CenterBridge.reflected_center 112 42 (by decide +kernel) t
    _ = evolve 0 t 0 := rep042 t
private theorem rep113 (t : Nat) : evolve 113 t 0 = evolve (canonical 113) t 0 := by
  change evolve 113 t 0 = evolve 3 t 0
  calc
    evolve 113 t 0 = evolve 43 t 0 := CenterBridge.reflected_center 113 43 (by decide +kernel) t
    _ = evolve 3 t 0 := rep043 t
private theorem rep114 (t : Nat) : evolve 114 t 0 = evolve (canonical 114) t 0 := by
  change evolve 114 t 0 = evolve 1 t 0
  calc
    evolve 114 t 0 = evolve 58 t 0 := CenterBridge.reflected_center 114 58 (by decide +kernel) t
    _ = evolve 1 t 0 := rep058 t
private theorem rep115 (t : Nat) : evolve 115 t 0 = evolve (canonical 115) t 0 := by
  change evolve 115 t 0 = evolve 59 t 0
  calc
    evolve 115 t 0 = evolve 59 t 0 := CenterBridge.reflected_center 115 59 (by decide +kernel) t
    _ = evolve 59 t 0 := rep059 t
private theorem rep116 (t : Nat) : evolve 116 t 0 = evolve (canonical 116) t 0 := by
  change evolve 116 t 0 = evolve 6 t 0
  calc
    evolve 116 t 0 = evolve 46 t 0 := CenterBridge.reflected_center 116 46 (by decide +kernel) t
    _ = evolve 6 t 0 := rep046 t
private theorem rep117 (t : Nat) : evolve 117 t 0 = evolve (canonical 117) t 0 := by
  change evolve 117 t 0 = evolve 7 t 0
  calc
    evolve 117 t 0 = evolve 47 t 0 := CenterBridge.reflected_center 117 47 (by decide +kernel) t
    _ = evolve 7 t 0 := rep047 t
private theorem rep118 (t : Nat) : evolve 118 t 0 = evolve (canonical 118) t 0 := by
  change evolve 118 t 0 = evolve 62 t 0
  calc
    evolve 118 t 0 = evolve 62 t 0 := CenterBridge.reflected_center 118 62 (by decide +kernel) t
    _ = evolve 62 t 0 := rep062 t
private theorem rep119 (t : Nat) : evolve 119 t 0 = evolve (canonical 119) t 0 := by
  change evolve 119 t 0 = evolve 7 t 0
  calc
    evolve 119 t 0 = evolve 63 t 0 := CenterBridge.reflected_center 119 63 (by decide +kernel) t
    _ = evolve 7 t 0 := rep063 t
private theorem rep120 (t : Nat) : evolve 120 t 0 = evolve (canonical 120) t 0 := by
  change evolve 120 t 0 = evolve 0 t 0
  calc
    evolve 120 t 0 = evolve 106 t 0 := CenterBridge.reflected_center 120 106 (by decide +kernel) t
    _ = evolve 0 t 0 := rep106 t
private theorem rep121 (t : Nat) : evolve 121 t 0 = evolve (canonical 121) t 0 := by
  change evolve 121 t 0 = evolve 107 t 0
  calc
    evolve 121 t 0 = evolve 107 t 0 := CenterBridge.reflected_center 121 107 (by decide +kernel) t
    _ = evolve 107 t 0 := rep107 t
private theorem rep122 (t : Nat) : evolve 122 t 0 = evolve (canonical 122) t 0 := by
  change evolve 122 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert061.onset, evolve 122 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert061 cert001 cert061_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep123 (t : Nat) : evolve 123 t 0 = evolve (canonical 123) t 0 := by
  change evolve 123 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert062.onset, evolve 123 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert062 cert001 cert062_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep124 (t : Nat) : evolve 124 t 0 = evolve (canonical 124) t 0 := by
  change evolve 124 t 0 = evolve 4 t 0
  calc
    evolve 124 t 0 = evolve 110 t 0 := CenterBridge.reflected_center 124 110 (by decide +kernel) t
    _ = evolve 4 t 0 := rep110 t
private theorem rep125 (t : Nat) : evolve 125 t 0 = evolve (canonical 125) t 0 := by
  change evolve 125 t 0 = evolve 111 t 0
  calc
    evolve 125 t 0 = evolve 111 t 0 := CenterBridge.reflected_center 125 111 (by decide +kernel) t
    _ = evolve 111 t 0 := rep111 t
private theorem rep126 (t : Nat) : evolve 126 t 0 = evolve (canonical 126) t 0 := by
  change evolve 126 t 0 = evolve 126 t 0
  rfl
private theorem rep127 (t : Nat) : evolve 127 t 0 = evolve (canonical 127) t 0 := by
  change evolve 127 t 0 = evolve 7 t 0
  have hp : ∀ u : Fin cert063.onset, evolve 127 u.val 0 = evolve 7 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert063 cert007 cert063_valid cert007_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep128 (t : Nat) : evolve 128 t 0 = evolve (canonical 128) t 0 := by
  change evolve 128 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert064.onset, evolve 128 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert064 cert000 cert064_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep129 (t : Nat) : evolve 129 t 0 = evolve (canonical 129) t 0 := by
  change evolve 129 t 0 = evolve 129 t 0
  rfl
private theorem rep130 (t : Nat) : evolve 130 t 0 = evolve (canonical 130) t 0 := by
  change evolve 130 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert065.onset, evolve 130 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert065 cert000 cert065_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep131 (t : Nat) : evolve 131 t 0 = evolve (canonical 131) t 0 := by
  change evolve 131 t 0 = evolve 57 t 0
  have hp : ∀ u : Fin cert066.onset, evolve 131 u.val 0 = evolve 57 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert066 cert042 cert066_valid cert042_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep132 (t : Nat) : evolve 132 t 0 = evolve (canonical 132) t 0 := by
  change evolve 132 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert067.onset, evolve 132 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert067 cert004 cert067_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep133 (t : Nat) : evolve 133 t 0 = evolve (canonical 133) t 0 := by
  change evolve 133 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert068.onset, evolve 133 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert068 cert004 cert068_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep134 (t : Nat) : evolve 134 t 0 = evolve (canonical 134) t 0 := by
  change evolve 134 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert069.onset, evolve 134 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert069 cert006 cert069_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep135 (t : Nat) : evolve 135 t 0 = evolve (canonical 135) t 0 := by
  change evolve 135 t 0 = evolve 135 t 0
  rfl
private theorem rep136 (t : Nat) : evolve 136 t 0 = evolve (canonical 136) t 0 := by
  change evolve 136 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert070.onset, evolve 136 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert070 cert000 cert070_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep137 (t : Nat) : evolve 137 t 0 = evolve (canonical 137) t 0 := by
  change evolve 137 t 0 = evolve 137 t 0
  rfl
private theorem rep138 (t : Nat) : evolve 138 t 0 = evolve (canonical 138) t 0 := by
  change evolve 138 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert071.onset, evolve 138 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert071 cert000 cert071_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep139 (t : Nat) : evolve 139 t 0 = evolve (canonical 139) t 0 := by
  change evolve 139 t 0 = evolve 139 t 0
  rfl
private theorem rep140 (t : Nat) : evolve 140 t 0 = evolve (canonical 140) t 0 := by
  change evolve 140 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert073.onset, evolve 140 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert073 cert004 cert073_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep141 (t : Nat) : evolve 141 t 0 = evolve (canonical 141) t 0 := by
  change evolve 141 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert074.onset, evolve 141 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert074 cert004 cert074_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep142 (t : Nat) : evolve 142 t 0 = evolve (canonical 142) t 0 := by
  change evolve 142 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert075.onset, evolve 142 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert075 cert006 cert075_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep143 (t : Nat) : evolve 143 t 0 = evolve (canonical 143) t 0 := by
  change evolve 143 t 0 = evolve 143 t 0
  rfl
private theorem rep144 (t : Nat) : evolve 144 t 0 = evolve (canonical 144) t 0 := by
  change evolve 144 t 0 = evolve 0 t 0
  calc
    evolve 144 t 0 = evolve 130 t 0 := CenterBridge.reflected_center 144 130 (by decide +kernel) t
    _ = evolve 0 t 0 := rep130 t
private theorem rep145 (t : Nat) : evolve 145 t 0 = evolve (canonical 145) t 0 := by
  change evolve 145 t 0 = evolve 57 t 0
  calc
    evolve 145 t 0 = evolve 131 t 0 := CenterBridge.reflected_center 145 131 (by decide +kernel) t
    _ = evolve 57 t 0 := rep131 t
private theorem rep146 (t : Nat) : evolve 146 t 0 = evolve (canonical 146) t 0 := by
  change evolve 146 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert076.onset, evolve 146 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert076 cert000 cert076_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep147 (t : Nat) : evolve 147 t 0 = evolve (canonical 147) t 0 := by
  change evolve 147 t 0 = evolve 147 t 0
  rfl
private theorem rep148 (t : Nat) : evolve 148 t 0 = evolve (canonical 148) t 0 := by
  change evolve 148 t 0 = evolve 6 t 0
  calc
    evolve 148 t 0 = evolve 134 t 0 := CenterBridge.reflected_center 148 134 (by decide +kernel) t
    _ = evolve 6 t 0 := rep134 t
private theorem rep149 (t : Nat) : evolve 149 t 0 = evolve (canonical 149) t 0 := by
  change evolve 149 t 0 = evolve 135 t 0
  calc
    evolve 149 t 0 = evolve 135 t 0 := CenterBridge.reflected_center 149 135 (by decide +kernel) t
    _ = evolve 135 t 0 := rep135 t
private theorem rep150 (t : Nat) : evolve 150 t 0 = evolve (canonical 150) t 0 := by
  change evolve 150 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert077.onset, evolve 150 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert077 cert004 cert077_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep151 (t : Nat) : evolve 151 t 0 = evolve (canonical 151) t 0 := by
  change evolve 151 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert078.onset, evolve 151 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert078 cert004 cert078_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep152 (t : Nat) : evolve 152 t 0 = evolve (canonical 152) t 0 := by
  change evolve 152 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert079.onset, evolve 152 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert079 cert000 cert079_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep153 (t : Nat) : evolve 153 t 0 = evolve (canonical 153) t 0 := by
  change evolve 153 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert080.onset, evolve 153 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert080 cert000 cert080_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep154 (t : Nat) : evolve 154 t 0 = evolve (canonical 154) t 0 := by
  change evolve 154 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert081.onset, evolve 154 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert081 cert000 cert081_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep155 (t : Nat) : evolve 155 t 0 = evolve (canonical 155) t 0 := by
  change evolve 155 t 0 = evolve 139 t 0
  have hp : ∀ u : Fin cert082.onset, evolve 155 u.val 0 = evolve 139 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert082 cert072 cert082_valid cert072_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep156 (t : Nat) : evolve 156 t 0 = evolve (canonical 156) t 0 := by
  change evolve 156 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert083.onset, evolve 156 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert083 cert004 cert083_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep157 (t : Nat) : evolve 157 t 0 = evolve (canonical 157) t 0 := by
  change evolve 157 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert084.onset, evolve 157 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert084 cert004 cert084_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep158 (t : Nat) : evolve 158 t 0 = evolve (canonical 158) t 0 := by
  change evolve 158 t 0 = evolve 158 t 0
  rfl
private theorem rep159 (t : Nat) : evolve 159 t 0 = evolve (canonical 159) t 0 := by
  change evolve 159 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert086.onset, evolve 159 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert086 cert004 cert086_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep160 (t : Nat) : evolve 160 t 0 = evolve (canonical 160) t 0 := by
  change evolve 160 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert087.onset, evolve 160 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert087 cert000 cert087_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep161 (t : Nat) : evolve 161 t 0 = evolve (canonical 161) t 0 := by
  change evolve 161 t 0 = evolve 129 t 0
  exact congrFun (rule129_161_all_cells t).symm 0
private theorem rep162 (t : Nat) : evolve 162 t 0 = evolve (canonical 162) t 0 := by
  change evolve 162 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert088.onset, evolve 162 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert088 cert000 cert088_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep163 (t : Nat) : evolve 163 t 0 = evolve (canonical 163) t 0 := by
  change evolve 163 t 0 = evolve 3 t 0
  have hp : ∀ u : Fin cert089.onset, evolve 163 u.val 0 = evolve 3 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert089 cert003 cert089_valid cert003_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep164 (t : Nat) : evolve 164 t 0 = evolve (canonical 164) t 0 := by
  change evolve 164 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert090.onset, evolve 164 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert090 cert004 cert090_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep165 (t : Nat) : evolve 165 t 0 = evolve (canonical 165) t 0 := by
  change evolve 165 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert091.onset, evolve 165 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert091 cert004 cert091_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep166 (t : Nat) : evolve 166 t 0 = evolve (canonical 166) t 0 := by
  change evolve 166 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert092.onset, evolve 166 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert092 cert006 cert092_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep167 (t : Nat) : evolve 167 t 0 = evolve (canonical 167) t 0 := by
  change evolve 167 t 0 = evolve 167 t 0
  rfl
private theorem rep168 (t : Nat) : evolve 168 t 0 = evolve (canonical 168) t 0 := by
  change evolve 168 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert093.onset, evolve 168 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert093 cert000 cert093_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep169 (t : Nat) : evolve 169 t 0 = evolve (canonical 169) t 0 := by
  change evolve 169 t 0 = evolve 169 t 0
  rfl
private theorem rep170 (t : Nat) : evolve 170 t 0 = evolve (canonical 170) t 0 := by
  change evolve 170 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert094.onset, evolve 170 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert094 cert000 cert094_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep171 (t : Nat) : evolve 171 t 0 = evolve (canonical 171) t 0 := by
  change evolve 171 t 0 = evolve 139 t 0
  have hp : ∀ u : Fin cert095.onset, evolve 171 u.val 0 = evolve 139 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert095 cert072 cert095_valid cert072_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep172 (t : Nat) : evolve 172 t 0 = evolve (canonical 172) t 0 := by
  change evolve 172 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert096.onset, evolve 172 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert096 cert004 cert096_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep173 (t : Nat) : evolve 173 t 0 = evolve (canonical 173) t 0 := by
  change evolve 173 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert097.onset, evolve 173 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert097 cert004 cert097_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep174 (t : Nat) : evolve 174 t 0 = evolve (canonical 174) t 0 := by
  change evolve 174 t 0 = evolve 6 t 0
  have hp : ∀ u : Fin cert098.onset, evolve 174 u.val 0 = evolve 6 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert098 cert006 cert098_valid cert006_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep175 (t : Nat) : evolve 175 t 0 = evolve (canonical 175) t 0 := by
  change evolve 175 t 0 = evolve 175 t 0
  rfl
private theorem rep176 (t : Nat) : evolve 176 t 0 = evolve (canonical 176) t 0 := by
  change evolve 176 t 0 = evolve 0 t 0
  calc
    evolve 176 t 0 = evolve 162 t 0 := CenterBridge.reflected_center 176 162 (by decide +kernel) t
    _ = evolve 0 t 0 := rep162 t
private theorem rep177 (t : Nat) : evolve 177 t 0 = evolve (canonical 177) t 0 := by
  change evolve 177 t 0 = evolve 3 t 0
  calc
    evolve 177 t 0 = evolve 163 t 0 := CenterBridge.reflected_center 177 163 (by decide +kernel) t
    _ = evolve 3 t 0 := rep163 t
private theorem rep178 (t : Nat) : evolve 178 t 0 = evolve (canonical 178) t 0 := by
  change evolve 178 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert099.onset, evolve 178 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert099 cert001 cert099_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep179 (t : Nat) : evolve 179 t 0 = evolve (canonical 179) t 0 := by
  change evolve 179 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert100.onset, evolve 179 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert100 cert001 cert100_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep180 (t : Nat) : evolve 180 t 0 = evolve (canonical 180) t 0 := by
  change evolve 180 t 0 = evolve 6 t 0
  calc
    evolve 180 t 0 = evolve 166 t 0 := CenterBridge.reflected_center 180 166 (by decide +kernel) t
    _ = evolve 6 t 0 := rep166 t
private theorem rep181 (t : Nat) : evolve 181 t 0 = evolve (canonical 181) t 0 := by
  change evolve 181 t 0 = evolve 167 t 0
  calc
    evolve 181 t 0 = evolve 167 t 0 := CenterBridge.reflected_center 181 167 (by decide +kernel) t
    _ = evolve 167 t 0 := rep167 t
private theorem rep182 (t : Nat) : evolve 182 t 0 = evolve (canonical 182) t 0 := by
  change evolve 182 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert101.onset, evolve 182 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert101 cert004 cert101_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep183 (t : Nat) : evolve 183 t 0 = evolve (canonical 183) t 0 := by
  change evolve 183 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert102.onset, evolve 183 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert102 cert004 cert102_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep184 (t : Nat) : evolve 184 t 0 = evolve (canonical 184) t 0 := by
  change evolve 184 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert103.onset, evolve 184 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert103 cert000 cert103_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep185 (t : Nat) : evolve 185 t 0 = evolve (canonical 185) t 0 := by
  change evolve 185 t 0 = evolve 139 t 0
  have hp : ∀ u : Fin cert104.onset, evolve 185 u.val 0 = evolve 139 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert104 cert072 cert104_valid cert072_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep186 (t : Nat) : evolve 186 t 0 = evolve (canonical 186) t 0 := by
  change evolve 186 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert105.onset, evolve 186 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert105 cert001 cert105_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep187 (t : Nat) : evolve 187 t 0 = evolve (canonical 187) t 0 := by
  change evolve 187 t 0 = evolve 187 t 0
  rfl
private theorem rep188 (t : Nat) : evolve 188 t 0 = evolve (canonical 188) t 0 := by
  change evolve 188 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert107.onset, evolve 188 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert107 cert004 cert107_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep189 (t : Nat) : evolve 189 t 0 = evolve (canonical 189) t 0 := by
  change evolve 189 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert108.onset, evolve 189 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert108 cert004 cert108_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep190 (t : Nat) : evolve 190 t 0 = evolve (canonical 190) t 0 := by
  change evolve 190 t 0 = evolve 158 t 0
  have hp : ∀ u : Fin cert109.onset, evolve 190 u.val 0 = evolve 158 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert109 cert085 cert109_valid cert085_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep191 (t : Nat) : evolve 191 t 0 = evolve (canonical 191) t 0 := by
  change evolve 191 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert110.onset, evolve 191 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert110 cert004 cert110_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep192 (t : Nat) : evolve 192 t 0 = evolve (canonical 192) t 0 := by
  change evolve 192 t 0 = evolve 0 t 0
  calc
    evolve 192 t 0 = evolve 136 t 0 := CenterBridge.reflected_center 192 136 (by decide +kernel) t
    _ = evolve 0 t 0 := rep136 t
private theorem rep193 (t : Nat) : evolve 193 t 0 = evolve (canonical 193) t 0 := by
  change evolve 193 t 0 = evolve 137 t 0
  calc
    evolve 193 t 0 = evolve 137 t 0 := CenterBridge.reflected_center 193 137 (by decide +kernel) t
    _ = evolve 137 t 0 := rep137 t
private theorem rep194 (t : Nat) : evolve 194 t 0 = evolve (canonical 194) t 0 := by
  change evolve 194 t 0 = evolve 0 t 0
  calc
    evolve 194 t 0 = evolve 152 t 0 := CenterBridge.reflected_center 194 152 (by decide +kernel) t
    _ = evolve 0 t 0 := rep152 t
private theorem rep195 (t : Nat) : evolve 195 t 0 = evolve (canonical 195) t 0 := by
  change evolve 195 t 0 = evolve 0 t 0
  calc
    evolve 195 t 0 = evolve 153 t 0 := CenterBridge.reflected_center 195 153 (by decide +kernel) t
    _ = evolve 0 t 0 := rep153 t
private theorem rep196 (t : Nat) : evolve 196 t 0 = evolve (canonical 196) t 0 := by
  change evolve 196 t 0 = evolve 4 t 0
  calc
    evolve 196 t 0 = evolve 140 t 0 := CenterBridge.reflected_center 196 140 (by decide +kernel) t
    _ = evolve 4 t 0 := rep140 t
private theorem rep197 (t : Nat) : evolve 197 t 0 = evolve (canonical 197) t 0 := by
  change evolve 197 t 0 = evolve 4 t 0
  calc
    evolve 197 t 0 = evolve 141 t 0 := CenterBridge.reflected_center 197 141 (by decide +kernel) t
    _ = evolve 4 t 0 := rep141 t
private theorem rep198 (t : Nat) : evolve 198 t 0 = evolve (canonical 198) t 0 := by
  change evolve 198 t 0 = evolve 4 t 0
  calc
    evolve 198 t 0 = evolve 156 t 0 := CenterBridge.reflected_center 198 156 (by decide +kernel) t
    _ = evolve 4 t 0 := rep156 t
private theorem rep199 (t : Nat) : evolve 199 t 0 = evolve (canonical 199) t 0 := by
  change evolve 199 t 0 = evolve 4 t 0
  calc
    evolve 199 t 0 = evolve 157 t 0 := CenterBridge.reflected_center 199 157 (by decide +kernel) t
    _ = evolve 4 t 0 := rep157 t
private theorem rep200 (t : Nat) : evolve 200 t 0 = evolve (canonical 200) t 0 := by
  change evolve 200 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert111.onset, evolve 200 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert111 cert000 cert111_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep201 (t : Nat) : evolve 201 t 0 = evolve (canonical 201) t 0 := by
  change evolve 201 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert112.onset, evolve 201 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert112 cert001 cert112_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep202 (t : Nat) : evolve 202 t 0 = evolve (canonical 202) t 0 := by
  change evolve 202 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert113.onset, evolve 202 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert113 cert000 cert113_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep203 (t : Nat) : evolve 203 t 0 = evolve (canonical 203) t 0 := by
  change evolve 203 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert114.onset, evolve 203 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert114 cert000 cert114_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep204 (t : Nat) : evolve 204 t 0 = evolve (canonical 204) t 0 := by
  change evolve 204 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert115.onset, evolve 204 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert115 cert004 cert115_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep205 (t : Nat) : evolve 205 t 0 = evolve (canonical 205) t 0 := by
  change evolve 205 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert116.onset, evolve 205 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert116 cert004 cert116_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep206 (t : Nat) : evolve 206 t 0 = evolve (canonical 206) t 0 := by
  change evolve 206 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert117.onset, evolve 206 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert117 cert004 cert117_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep207 (t : Nat) : evolve 207 t 0 = evolve (canonical 207) t 0 := by
  change evolve 207 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert118.onset, evolve 207 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert118 cert004 cert118_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep208 (t : Nat) : evolve 208 t 0 = evolve (canonical 208) t 0 := by
  change evolve 208 t 0 = evolve 0 t 0
  calc
    evolve 208 t 0 = evolve 138 t 0 := CenterBridge.reflected_center 208 138 (by decide +kernel) t
    _ = evolve 0 t 0 := rep138 t
private theorem rep209 (t : Nat) : evolve 209 t 0 = evolve (canonical 209) t 0 := by
  change evolve 209 t 0 = evolve 139 t 0
  calc
    evolve 209 t 0 = evolve 139 t 0 := CenterBridge.reflected_center 209 139 (by decide +kernel) t
    _ = evolve 139 t 0 := rep139 t
private theorem rep210 (t : Nat) : evolve 210 t 0 = evolve (canonical 210) t 0 := by
  change evolve 210 t 0 = evolve 0 t 0
  calc
    evolve 210 t 0 = evolve 154 t 0 := CenterBridge.reflected_center 210 154 (by decide +kernel) t
    _ = evolve 0 t 0 := rep154 t
private theorem rep211 (t : Nat) : evolve 211 t 0 = evolve (canonical 211) t 0 := by
  change evolve 211 t 0 = evolve 139 t 0
  calc
    evolve 211 t 0 = evolve 155 t 0 := CenterBridge.reflected_center 211 155 (by decide +kernel) t
    _ = evolve 139 t 0 := rep155 t
private theorem rep212 (t : Nat) : evolve 212 t 0 = evolve (canonical 212) t 0 := by
  change evolve 212 t 0 = evolve 6 t 0
  calc
    evolve 212 t 0 = evolve 142 t 0 := CenterBridge.reflected_center 212 142 (by decide +kernel) t
    _ = evolve 6 t 0 := rep142 t
private theorem rep213 (t : Nat) : evolve 213 t 0 = evolve (canonical 213) t 0 := by
  change evolve 213 t 0 = evolve 143 t 0
  calc
    evolve 213 t 0 = evolve 143 t 0 := CenterBridge.reflected_center 213 143 (by decide +kernel) t
    _ = evolve 143 t 0 := rep143 t
private theorem rep214 (t : Nat) : evolve 214 t 0 = evolve (canonical 214) t 0 := by
  change evolve 214 t 0 = evolve 158 t 0
  calc
    evolve 214 t 0 = evolve 158 t 0 := CenterBridge.reflected_center 214 158 (by decide +kernel) t
    _ = evolve 158 t 0 := rep158 t
private theorem rep215 (t : Nat) : evolve 215 t 0 = evolve (canonical 215) t 0 := by
  change evolve 215 t 0 = evolve 4 t 0
  calc
    evolve 215 t 0 = evolve 159 t 0 := CenterBridge.reflected_center 215 159 (by decide +kernel) t
    _ = evolve 4 t 0 := rep159 t
private theorem rep216 (t : Nat) : evolve 216 t 0 = evolve (canonical 216) t 0 := by
  change evolve 216 t 0 = evolve 0 t 0
  calc
    evolve 216 t 0 = evolve 202 t 0 := CenterBridge.reflected_center 216 202 (by decide +kernel) t
    _ = evolve 0 t 0 := rep202 t
private theorem rep217 (t : Nat) : evolve 217 t 0 = evolve (canonical 217) t 0 := by
  change evolve 217 t 0 = evolve 0 t 0
  calc
    evolve 217 t 0 = evolve 203 t 0 := CenterBridge.reflected_center 217 203 (by decide +kernel) t
    _ = evolve 0 t 0 := rep203 t
private theorem rep218 (t : Nat) : evolve 218 t 0 = evolve (canonical 218) t 0 := by
  change evolve 218 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert119.onset, evolve 218 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert119 cert000 cert119_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep219 (t : Nat) : evolve 219 t 0 = evolve (canonical 219) t 0 := by
  change evolve 219 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert120.onset, evolve 219 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert120 cert000 cert120_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep220 (t : Nat) : evolve 220 t 0 = evolve (canonical 220) t 0 := by
  change evolve 220 t 0 = evolve 4 t 0
  calc
    evolve 220 t 0 = evolve 206 t 0 := CenterBridge.reflected_center 220 206 (by decide +kernel) t
    _ = evolve 4 t 0 := rep206 t
private theorem rep221 (t : Nat) : evolve 221 t 0 = evolve (canonical 221) t 0 := by
  change evolve 221 t 0 = evolve 4 t 0
  calc
    evolve 221 t 0 = evolve 207 t 0 := CenterBridge.reflected_center 221 207 (by decide +kernel) t
    _ = evolve 4 t 0 := rep207 t
private theorem rep222 (t : Nat) : evolve 222 t 0 = evolve (canonical 222) t 0 := by
  change evolve 222 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert121.onset, evolve 222 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert121 cert004 cert121_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep223 (t : Nat) : evolve 223 t 0 = evolve (canonical 223) t 0 := by
  change evolve 223 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert122.onset, evolve 223 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert122 cert004 cert122_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep224 (t : Nat) : evolve 224 t 0 = evolve (canonical 224) t 0 := by
  change evolve 224 t 0 = evolve 0 t 0
  calc
    evolve 224 t 0 = evolve 168 t 0 := CenterBridge.reflected_center 224 168 (by decide +kernel) t
    _ = evolve 0 t 0 := rep168 t
private theorem rep225 (t : Nat) : evolve 225 t 0 = evolve (canonical 225) t 0 := by
  change evolve 225 t 0 = evolve 169 t 0
  calc
    evolve 225 t 0 = evolve 169 t 0 := CenterBridge.reflected_center 225 169 (by decide +kernel) t
    _ = evolve 169 t 0 := rep169 t
private theorem rep226 (t : Nat) : evolve 226 t 0 = evolve (canonical 226) t 0 := by
  change evolve 226 t 0 = evolve 0 t 0
  calc
    evolve 226 t 0 = evolve 184 t 0 := CenterBridge.reflected_center 226 184 (by decide +kernel) t
    _ = evolve 0 t 0 := rep184 t
private theorem rep227 (t : Nat) : evolve 227 t 0 = evolve (canonical 227) t 0 := by
  change evolve 227 t 0 = evolve 139 t 0
  calc
    evolve 227 t 0 = evolve 185 t 0 := CenterBridge.reflected_center 227 185 (by decide +kernel) t
    _ = evolve 139 t 0 := rep185 t
private theorem rep228 (t : Nat) : evolve 228 t 0 = evolve (canonical 228) t 0 := by
  change evolve 228 t 0 = evolve 4 t 0
  calc
    evolve 228 t 0 = evolve 172 t 0 := CenterBridge.reflected_center 228 172 (by decide +kernel) t
    _ = evolve 4 t 0 := rep172 t
private theorem rep229 (t : Nat) : evolve 229 t 0 = evolve (canonical 229) t 0 := by
  change evolve 229 t 0 = evolve 4 t 0
  calc
    evolve 229 t 0 = evolve 173 t 0 := CenterBridge.reflected_center 229 173 (by decide +kernel) t
    _ = evolve 4 t 0 := rep173 t
private theorem rep230 (t : Nat) : evolve 230 t 0 = evolve (canonical 230) t 0 := by
  change evolve 230 t 0 = evolve 4 t 0
  calc
    evolve 230 t 0 = evolve 188 t 0 := CenterBridge.reflected_center 230 188 (by decide +kernel) t
    _ = evolve 4 t 0 := rep188 t
private theorem rep231 (t : Nat) : evolve 231 t 0 = evolve (canonical 231) t 0 := by
  change evolve 231 t 0 = evolve 4 t 0
  calc
    evolve 231 t 0 = evolve 189 t 0 := CenterBridge.reflected_center 231 189 (by decide +kernel) t
    _ = evolve 4 t 0 := rep189 t
private theorem rep232 (t : Nat) : evolve 232 t 0 = evolve (canonical 232) t 0 := by
  change evolve 232 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert123.onset, evolve 232 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert123 cert000 cert123_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep233 (t : Nat) : evolve 233 t 0 = evolve (canonical 233) t 0 := by
  change evolve 233 t 0 = evolve 233 t 0
  rfl
private theorem rep234 (t : Nat) : evolve 234 t 0 = evolve (canonical 234) t 0 := by
  change evolve 234 t 0 = evolve 0 t 0
  have hp : ∀ u : Fin cert124.onset, evolve 234 u.val 0 = evolve 0 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert124 cert000 cert124_valid cert000_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep235 (t : Nat) : evolve 235 t 0 = evolve (canonical 235) t 0 := by
  change evolve 235 t 0 = evolve 139 t 0
  have hp : ∀ u : Fin cert125.onset, evolve 235 u.val 0 = evolve 139 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert125 cert072 cert125_valid cert072_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep236 (t : Nat) : evolve 236 t 0 = evolve (canonical 236) t 0 := by
  change evolve 236 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert126.onset, evolve 236 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert126 cert004 cert126_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep237 (t : Nat) : evolve 237 t 0 = evolve (canonical 237) t 0 := by
  change evolve 237 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert127.onset, evolve 237 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert127 cert004 cert127_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep238 (t : Nat) : evolve 238 t 0 = evolve (canonical 238) t 0 := by
  change evolve 238 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert128.onset, evolve 238 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert128 cert004 cert128_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep239 (t : Nat) : evolve 239 t 0 = evolve (canonical 239) t 0 := by
  change evolve 239 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert129.onset, evolve 239 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert129 cert004 cert129_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep240 (t : Nat) : evolve 240 t 0 = evolve (canonical 240) t 0 := by
  change evolve 240 t 0 = evolve 0 t 0
  calc
    evolve 240 t 0 = evolve 170 t 0 := CenterBridge.reflected_center 240 170 (by decide +kernel) t
    _ = evolve 0 t 0 := rep170 t
private theorem rep241 (t : Nat) : evolve 241 t 0 = evolve (canonical 241) t 0 := by
  change evolve 241 t 0 = evolve 139 t 0
  calc
    evolve 241 t 0 = evolve 171 t 0 := CenterBridge.reflected_center 241 171 (by decide +kernel) t
    _ = evolve 139 t 0 := rep171 t
private theorem rep242 (t : Nat) : evolve 242 t 0 = evolve (canonical 242) t 0 := by
  change evolve 242 t 0 = evolve 1 t 0
  calc
    evolve 242 t 0 = evolve 186 t 0 := CenterBridge.reflected_center 242 186 (by decide +kernel) t
    _ = evolve 1 t 0 := rep186 t
private theorem rep243 (t : Nat) : evolve 243 t 0 = evolve (canonical 243) t 0 := by
  change evolve 243 t 0 = evolve 187 t 0
  calc
    evolve 243 t 0 = evolve 187 t 0 := CenterBridge.reflected_center 243 187 (by decide +kernel) t
    _ = evolve 187 t 0 := rep187 t
private theorem rep244 (t : Nat) : evolve 244 t 0 = evolve (canonical 244) t 0 := by
  change evolve 244 t 0 = evolve 6 t 0
  calc
    evolve 244 t 0 = evolve 174 t 0 := CenterBridge.reflected_center 244 174 (by decide +kernel) t
    _ = evolve 6 t 0 := rep174 t
private theorem rep245 (t : Nat) : evolve 245 t 0 = evolve (canonical 245) t 0 := by
  change evolve 245 t 0 = evolve 175 t 0
  calc
    evolve 245 t 0 = evolve 175 t 0 := CenterBridge.reflected_center 245 175 (by decide +kernel) t
    _ = evolve 175 t 0 := rep175 t
private theorem rep246 (t : Nat) : evolve 246 t 0 = evolve (canonical 246) t 0 := by
  change evolve 246 t 0 = evolve 158 t 0
  calc
    evolve 246 t 0 = evolve 190 t 0 := CenterBridge.reflected_center 246 190 (by decide +kernel) t
    _ = evolve 158 t 0 := rep190 t
private theorem rep247 (t : Nat) : evolve 247 t 0 = evolve (canonical 247) t 0 := by
  change evolve 247 t 0 = evolve 4 t 0
  calc
    evolve 247 t 0 = evolve 191 t 0 := CenterBridge.reflected_center 247 191 (by decide +kernel) t
    _ = evolve 4 t 0 := rep191 t
private theorem rep248 (t : Nat) : evolve 248 t 0 = evolve (canonical 248) t 0 := by
  change evolve 248 t 0 = evolve 0 t 0
  calc
    evolve 248 t 0 = evolve 234 t 0 := CenterBridge.reflected_center 248 234 (by decide +kernel) t
    _ = evolve 0 t 0 := rep234 t
private theorem rep249 (t : Nat) : evolve 249 t 0 = evolve (canonical 249) t 0 := by
  change evolve 249 t 0 = evolve 139 t 0
  calc
    evolve 249 t 0 = evolve 235 t 0 := CenterBridge.reflected_center 249 235 (by decide +kernel) t
    _ = evolve 139 t 0 := rep235 t
private theorem rep250 (t : Nat) : evolve 250 t 0 = evolve (canonical 250) t 0 := by
  change evolve 250 t 0 = evolve 1 t 0
  have hp : ∀ u : Fin cert130.onset, evolve 250 u.val 0 = evolve 1 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert130 cert001 cert130_valid cert001_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep251 (t : Nat) : evolve 251 t 0 = evolve (canonical 251) t 0 := by
  change evolve 251 t 0 = evolve 187 t 0
  have hp : ∀ u : Fin cert131.onset, evolve 251 u.val 0 = evolve 187 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert131 cert106 cert131_valid cert106_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep252 (t : Nat) : evolve 252 t 0 = evolve (canonical 252) t 0 := by
  change evolve 252 t 0 = evolve 4 t 0
  calc
    evolve 252 t 0 = evolve 238 t 0 := CenterBridge.reflected_center 252 238 (by decide +kernel) t
    _ = evolve 4 t 0 := rep238 t
private theorem rep253 (t : Nat) : evolve 253 t 0 = evolve (canonical 253) t 0 := by
  change evolve 253 t 0 = evolve 4 t 0
  calc
    evolve 253 t 0 = evolve 239 t 0 := CenterBridge.reflected_center 253 239 (by decide +kernel) t
    _ = evolve 4 t 0 := rep239 t
private theorem rep254 (t : Nat) : evolve 254 t 0 = evolve (canonical 254) t 0 := by
  change evolve 254 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert132.onset, evolve 254 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert132 cert004 cert132_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t
private theorem rep255 (t : Nat) : evolve 255 t 0 = evolve (canonical 255) t 0 := by
  change evolve 255 t 0 = evolve 4 t 0
  have hp : ∀ u : Fin cert133.onset, evolve 255 u.val 0 = evolve 4 u.val 0 := by decide +kernel
  exact PeriodicAgreement.cert_pair_agrees cert133 cert004 cert133_valid cert004_valid (by decide +kernel) (fun u hu => hp ⟨u,hu⟩) (by decide +kernel) t

def Covers (P : Nat → Prop) : Nat → Prop
  | 0 => True
  | n+1 => P n ∧ Covers P n
private theorem covers_get (P : Nat → Prop) (n : Nat) (h : Covers P n) (r : Nat) (hr : r<n) : P r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : r=n
    · subst r; exact h.1
    · exact ih h.2 (by omega)
private theorem all_reps : Covers (fun r => ∀ t, evolve r t 0 = evolve (canonical r) t 0) 256 := by
  exact ⟨rep255, rep254, rep253, rep252, rep251, rep250, rep249, rep248, rep247, rep246, rep245, rep244, rep243, rep242, rep241, rep240, rep239, rep238, rep237, rep236, rep235, rep234, rep233, rep232, rep231, rep230, rep229, rep228, rep227, rep226, rep225, rep224, rep223, rep222, rep221, rep220, rep219, rep218, rep217, rep216, rep215, rep214, rep213, rep212, rep211, rep210, rep209, rep208, rep207, rep206, rep205, rep204, rep203, rep202, rep201, rep200, rep199, rep198, rep197, rep196, rep195, rep194, rep193, rep192, rep191, rep190, rep189, rep188, rep187, rep186, rep185, rep184, rep183, rep182, rep181, rep180, rep179, rep178, rep177, rep176, rep175, rep174, rep173, rep172, rep171, rep170, rep169, rep168, rep167, rep166, rep165, rep164, rep163, rep162, rep161, rep160, rep159, rep158, rep157, rep156, rep155, rep154, rep153, rep152, rep151, rep150, rep149, rep148, rep147, rep146, rep145, rep144, rep143, rep142, rep141, rep140, rep139, rep138, rep137, rep136, rep135, rep134, rep133, rep132, rep131, rep130, rep129, rep128, rep127, rep126, rep125, rep124, rep123, rep122, rep121, rep120, rep119, rep118, rep117, rep116, rep115, rep114, rep113, rep112, rep111, rep110, rep109, rep108, rep107, rep106, rep105, rep104, rep103, rep102, rep101, rep100, rep099, rep098, rep097, rep096, rep095, rep094, rep093, rep092, rep091, rep090, rep089, rep088, rep087, rep086, rep085, rep084, rep083, rep082, rep081, rep080, rep079, rep078, rep077, rep076, rep075, rep074, rep073, rep072, rep071, rep070, rep069, rep068, rep067, rep066, rep065, rep064, rep063, rep062, rep061, rep060, rep059, rep058, rep057, rep056, rep055, rep054, rep053, rep052, rep051, rep050, rep049, rep048, rep047, rep046, rep045, rep044, rep043, rep042, rep041, rep040, rep039, rep038, rep037, rep036, rep035, rep034, rep033, rep032, rep031, rep030, rep029, rep028, rep027, rep026, rep025, rep024, rep023, rep022, rep021, rep020, rep019, rep018, rep017, rep016, rep015, rep014, rep013, rep012, rep011, rep010, rep009, rep008, rep007, rep006, rep005, rep004, rep003, rep002, rep001, rep000, True.intro⟩

theorem rep_correct (r : Nat) (hr : r<256) (t : Nat) : evolve r t 0 = evolve (canonical r) t 0 :=
  covers_get _ 256 all_reps r hr t

theorem signature_all_time_iff (r s : Nat) (hr : r<256) (hs : s<256) :
    signature r = signature s ↔ ∀ t, evolve r t 0 = evolve s t 0 := by
  constructor
  · intro h t
    have hrt : signature r = table[r]! := DecisionQuotient.table_check ⟨r,hr⟩
    have hst : signature s = table[s]! := DecisionQuotient.table_check ⟨s,hs⟩
    have hc : canonical r=canonical s := by unfold canonical; rw [←hrt,←hst,h]
    rw [rep_correct r hr t,rep_correct s hs t,hc]
  · intro h
    apply (DecisionQuotient.signature_eq_iff r s).mpr
    intro t ht
    rw [CenterBridge.center_eq,CenterBridge.center_eq,h t]

/-- The 35 words are a complete set of distinct, realized all-time trace classes. -/
theorem global_classes : quotientWords.length=35 ∧ quotientWords.Nodup ∧
    (∀ r, r<256 → signature r∈quotientWords) ∧
    (∀ a, a∈quotientWords → ∃ r, r<256 ∧ signature r=a) ∧
    (∀ r s, r<256 → s<256 → (signature r=signature s ↔ ∀ t, evolve r t 0=evolve s t 0)) := by
  exact ⟨DecisionQuotient.quotient_count,DecisionQuotient.quotient_nodup,DecisionQuotient.signature_mem,
    fun a ha => DecisionQuotient.quotient_realized ha,signature_all_time_iff⟩

def GlobalFixedRecognition (q : List Nat) : Prop :=
  ∀ r s, r<256 → s<256 → (∀ t, t∈q → evolve r t 0=evolve s t 0) →
    ∀ t, evolve r t 0=evolve s t 0

theorem fixed_upper : GlobalFixedRecognition DecisionQuotient.fixed := by
  intro r s hr hs agree
  apply (signature_all_time_iff r s hr hs).mp
  apply (DecisionQuotient.signature_eq_iff r s).mpr
  apply DecisionQuotient.fixed_actual_recognition r s hr hs
  intro t ht
  rw [CenterBridge.center_eq,CenterBridge.center_eq,agree t ht]

private theorem center_eval_leaf (tr : DecisionQuotient.QueryTree) (r : Nat) : tr.evaluateCenter r∈tr.leaves := by
  induction tr with
  | leaf a => simp [DecisionQuotient.QueryTree.evaluateCenter,DecisionQuotient.QueryTree.leaves]
  | ask t l r' ihl ihr =>
    cases h : DecisionQuotient.center r t <;> simp [DecisionQuotient.QueryTree.evaluateCenter,DecisionQuotient.QueryTree.leaves,h,ihl,ihr]

/-- The lower bound does not assume a query horizon. -/
theorem adaptive_global_lower (tr : DecisionQuotient.QueryTree) (h : DecisionQuotient.TreeActualRecognition tr) : 6≤tr.depth := by
  have hsub : quotientWords ⊆ tr.leaves := by
    intro a ha
    obtain ⟨r,hr,eq⟩ := DecisionQuotient.quotient_realized ha
    rw [←eq,←h r hr]
    exact center_eval_leaf tr r
  have hlen := DecisionQuotient.quotient_nodup.length_le_of_subset hsub
  have hb := tr.leaves_bound
  have hn := DecisionQuotient.quotient_count
  by_cases ht : 6≤tr.depth
  · exact ht
  · have h5 : tr.depth≤5 := by omega
    have hp := Nat.pow_le_pow_right (n:=2) (by decide) h5
    change 2^tr.depth≤32 at hp
    omega

theorem adaptive_global_optimal : DecisionQuotient.TreeActualRecognition DecisionQuotient.decisionTree ∧
    DecisionQuotient.decisionTree.depth=6 ∧
    ∀ tr, DecisionQuotient.TreeActualRecognition tr → 6≤tr.depth :=
  ⟨DecisionQuotient.decisionTree_actual,DecisionQuotient.decisionTree_depth,adaptive_global_lower⟩

end GlobalQuotient

end Ruliology.CellularAutomata.Rule30GlobalRecognition
