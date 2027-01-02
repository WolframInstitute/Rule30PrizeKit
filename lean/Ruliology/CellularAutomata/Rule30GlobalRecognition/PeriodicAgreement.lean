module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineSound

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

namespace PeriodicAgreement

open HalflineCheck GlobalRecognition

/-- Read a certified word at an absolute time no earlier than onset. -/
theorem cert_value (c : Cert) (h : CertificateValid c) (t : Nat) (ht : c.onset ≤ t)
    (b : Bool) (hb : c.word[(t-c.onset)%c.word.length]! = some b) :
    evolve c.r t 0 = b := by
  have h' := HalflineSound.certified_center c h (t-c.onset) b hb
  rw [Nat.add_sub_of_le ht] at h'
  exact h'

/-- Choose the representative N + ((t-N) mod P); any divisor of P sees the
same modulus after an arbitrary common reference offset. -/
theorem shifted_mod (t N onset P m : Nat) (ho : onset ≤ N) (ht : N ≤ t)
    (hd : m ∣ P) :
    (t-onset)%m = (N+(t-N)%P-onset)%m := by
  have h1 : t-onset = (t-N)+(N-onset) := by omega
  have h2 : N+(t-N)%P-onset = (t-N)%P+(N-onset) := by omega
  rw [h1,h2]
  calc
    ((t-N)+(N-onset))%m = ((t-N)%m+(N-onset))%m := (Nat.mod_add_mod _ _ _).symm
    _ = (((t-N)%P)%m+(N-onset))%m := by rw [Nat.mod_mod_of_dvd _ hd]
    _ = ((t-N)%P+(N-onset))%m := Nat.mod_add_mod _ _ _

/-- Compare two certified tail words with possibly different onset times.
Checking a complete shared-period window beginning at N suffices. -/
theorem cert_pair_after (c d : Cert) (hc : CertificateValid c) (hd : CertificateValid d)
    (N P : Nat) (hNc : c.onset ≤ N) (hNd : d.onset ≤ N) (hP : 0 < P)
    (hPc : c.word.length ∣ P) (hPd : d.word.length ∣ P)
    (hword : ∀ i : Fin P, ∃ b : Bool,
      c.word[(N+i.val-c.onset)%c.word.length]! = some b ∧
      d.word[(N+i.val-d.onset)%d.word.length]! = some b) :
    ∀ t, N ≤ t → evolve c.r t 0 = evolve d.r t 0 := by
  intro t ht
  let i : Fin P := ⟨(t-N)%P, Nat.mod_lt _ hP⟩
  obtain ⟨b,hcword,hdword⟩ := hword i
  change c.word[(N+(t-N)%P-c.onset)%c.word.length]! = some b at hcword
  change d.word[(N+(t-N)%P-d.onset)%d.word.length]! = some b at hdword
  rw [← shifted_mod t N c.onset P c.word.length hNc ht hPc] at hcword
  rw [← shifted_mod t N d.onset P d.word.length hNd ht hPd] at hdword
  exact (cert_value c hc t (by omega) b hcword).trans (cert_value d hd t (by omega) b hdword).symm

/-- Tail agreement off a selected modular residue; useful with partial words.
The representative period P is any positive common multiple of both word
periods and the guard modulus M. -/
theorem cert_pair_after_mod (c d : Cert) (hc : CertificateValid c) (hd : CertificateValid d)
    (N P M bad : Nat) (hNc : c.onset ≤ N) (hNd : d.onset ≤ N) (hP : 0 < P)
    (hPc : c.word.length ∣ P) (hPd : d.word.length ∣ P) (hPM : M ∣ P)
    (hword : ∀ i : Fin P, (N+i.val)%M ≠ bad → ∃ b : Bool,
      c.word[(N+i.val-c.onset)%c.word.length]! = some b ∧
      d.word[(N+i.val-d.onset)%d.word.length]! = some b) :
    ∀ t, N ≤ t → t%M ≠ bad → evolve c.r t 0 = evolve d.r t 0 := by
  intro t ht hbad
  let i : Fin P := ⟨(t-N)%P, Nat.mod_lt _ hP⟩
  have hM : t%M = (N+i.val)%M := by
    simpa [i] using shifted_mod t N 0 P M (Nat.zero_le N) ht hPM
  obtain ⟨b,hcword,hdword⟩ := hword i (hM ▸ hbad)
  change c.word[(N+(t-N)%P-c.onset)%c.word.length]! = some b at hcword
  change d.word[(N+(t-N)%P-d.onset)%d.word.length]! = some b at hdword
  rw [← shifted_mod t N c.onset P c.word.length hNc ht hPc] at hcword
  rw [← shifted_mod t N d.onset P d.word.length hNd ht hPd] at hdword
  exact (cert_value c hc t (by omega) b hcword).trans (cert_value d hd t (by omega) b hdword).symm

/-- Same-onset version; checking a finite common-period word and prefix
establishes all-time equality of the two actual center traces. -/
theorem cert_pair_agrees (c d : Cert) (hc : CertificateValid c) (hd : CertificateValid d)
    (hOnset : c.onset = d.onset)
    (hprefix : ∀ t, t < c.onset → evolve c.r t 0 = evolve d.r t 0)
    (hword : ∀ i : Fin (Nat.lcm c.word.length d.word.length), ∃ b : Bool,
      c.word[i.val % c.word.length]! = some b ∧ d.word[i.val % d.word.length]! = some b) :
    ∀ t, evolve c.r t 0 = evolve d.r t 0 := by
  intro t
  by_cases h : t < c.onset
  · exact hprefix t h
  · have htail := cert_pair_after c d hc hd c.onset (Nat.lcm c.word.length d.word.length)
      (Nat.le_refl _) (by omega) (Nat.lcm_pos hc.wellformed.word_pos hd.wellformed.word_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) (by
        intro i
        obtain ⟨b,hcword,hdword⟩ := hword i
        refine ⟨b,?_,?_⟩
        · simpa using hcword
        · simpa [hOnset] using hdword)
    exact htail t (by omega)

#print axioms cert_pair_agrees
#print axioms cert_pair_after_mod
end PeriodicAgreement

end Ruliology.CellularAutomata.Rule30GlobalRecognition
