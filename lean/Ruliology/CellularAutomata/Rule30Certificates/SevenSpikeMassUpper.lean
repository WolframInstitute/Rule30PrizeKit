module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeWindows
import all Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeWindows

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenSpacedSpike


namespace SevenSpikeMassUpper

open Ruliology.CellularAutomata
open Rule30MassCounterexamples Rule30PeriodTwoMass SevenSpikeWindows SevenSpacedCutoffs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The bit at the failure tick is outside a valid prefix of exactly that
    length: GWord checks all times strictly below H. -/
theorem horizon_le {Y H t : Nat} (accepted : GWord (tr Y) H) (failed : gstep (tr Y) t=false) :
    H≤t := by
  by_cases ht : t<H
  · have pass := accepted t ht
    rw [failed] at pass
    contradiction
  · omega

private theorem count_spike (k w : Nat) :
    cnt (2^k : Nat).testBit w = if k<w then 1 else 0 := by
  induction w with
  | zero => simp [cnt]
  | succ w ih =>
    rw [cnt,ih,Nat.testBit_two_pow]
    by_cases small : k<w
    · simp [small,show k<w+1 by omega, show k≠w by omega]
    · by_cases eq : k=w
      · simp [eq]
      · simp [small,eq,show ¬k<w+1 by omega]

theorem weight_of_fits (n k H : Nat) (hn : 0<n) (fits : Suffix.row n (2^k)<2^H) :
    wt H (Suffix.row n (2^k))=n+3 := by
  have late : cut n+k<H := by
    by_cases early : H≤cut n+k
    · have lim := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide : 0<2) early)
      have impossible := (Suffix.suffix_fits n (2^k) k hn).1 lim
      omega
    · omega
  let w := H-cut n
  have eq : H=cut n+w := by dsimp [w]; omega
  have above : k<w := by dsimp [w]; omega
  rw [eq,Suffix.suffix_weight _ _ _ hn,count_spike,ite_eq_left above]

/-- The remaining input for the all-placement upper bound is exactly the
    computed failure certificate, with the submitted fit convention. -/
theorem mass_upper_of_deadline (n k H : Nat) (hn : 0<n) (fits : Suffix.row n (2^k)<2^H)
    (accepted : GWord (tr (Suffix.row n (2^k))) H)
    (deadline : ∃ i, i<44 ∧ gstep (tr (Suffix.row n (2^k))) (cut n+i)=false) :
    H≤7*wt H (Suffix.row n (2^k))+23 := by
  obtain ⟨i,hi,bad⟩ := deadline
  have bound := horizon_le accepted bad
  rw [weight_of_fits _ _ _ hn fits]
  unfold cut at bound
  omega

/-- A nonempty suffix starting with eighteen white bits has its first black
    cell outside every accepted horizon. The suffix may contain any later bits. -/
theorem no_fit_eighteen_white (n q H : Nat) (hn : 0<n) (positive : 0<q) (white : q%2^18=0)
    (accepted : GWord (tr (Suffix.row n q)) H) : ¬ Suffix.row n q<2^H := by
  intro fits
  obtain ⟨i,hi,bad⟩ := eighteen_white n q hn white
  have bound := horizon_le accepted bad
  have smaller : Suffix.row n q<2^(cut n+18) :=
    Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega))
  have tail := (Suffix.suffix_fits n q 18 hn).1 smaller
  rw [Nat.mod_eq_of_lt tail] at white
  omega

/-- The other short cylinder has the same obstruction: its bit at offset 1
    arrives no earlier than the last tick of a valid G prefix. -/
theorem no_fit_second_bit (n q H : Nat) (hn : 0<n) (tail : q%4=2)
    (accepted : GWord (tr (Suffix.row n q)) H) : ¬ Suffix.row n q<2^H := by
  intro fits
  obtain ⟨i,hi,bad⟩ := second_bit n q hn tail
  have bound := horizon_le accepted bad
  have smaller : Suffix.row n q<2^(cut n+1) :=
    Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega))
  have short := (Suffix.suffix_fits n q 1 hn).1 smaller
  omega

private def settings (j : Fin 8) : Nat × Nat :=
  #[(2,8), (12,128), (12,64), (17,256), (6,32), (8,64), (8,64), (11,64)][j.val]!

private theorem near_checks : ∀ j : Fin 8,
    let k := j.val+1
    let q := 2^k
    let w := (settings j).1
    let m := (settings j).2
    0<m ∧ (7*m)%28=0 ∧ (7*m)%8=0 ∧ strip q w (7*m)=strip q w 0 ∧
    SevenSpikeWindows.check false q w m=true ∧
    (∀ r : Fin 2, ∃ i : Fin w,
      physical false (Suffix.row (r.val+1) q) (cut (r.val+1)+i.val)=false) ∧ w≤44 := by
  decide +kernel

/-- The sharp full G deadline for each placement 1 through 8, relaxed
    here to the common 43 for direct use in the mass upper bound. -/
theorem first_eight (n k : Nat) (hn : 0<n) (hk : 1≤k) (up : k≤8) :
    ∃ i, i<44 ∧ gstep (tr (Suffix.row n (2^k))) (cut n+i)=false := by
  let j : Fin 8 := ⟨k-1,by omega⟩
  have matchK : j.val+1=k := by dsimp [j]; omega
  obtain ⟨mpos,drive,phase,ret,checks,small,width⟩ := near_checks j
  rw [matchK] at checks ret small
  obtain ⟨i,hi,bad⟩ := SevenSpikeWindows.all_positive false (2^k) (settings j).1 (settings j).2
    mpos drive phase ret checks small n (2^k) hn rfl
  exact ⟨i,by omega,bad⟩

theorem next_ordinary (n : Nat) (hn : 0<n) :
    ∃ i, i<25 ∧ gstep (tr (Suffix.row n (2^0))) (cut n+i)=false := by
  have next : Suffix.row n (2^0)=Suffix.row (n+1) 0 := by
    simp only [Suffix.row,seed,spikes,cut,Nat.pow_zero,Nat.zero_shiftLeft,Nat.or_zero,
      Nat.one_shiftLeft]
    ac_rfl
  obtain ⟨i,hi,bad⟩ := eighteen_white (n+1) 0 (by omega) (by decide)
  refine ⟨7+i,by omega,?_⟩
  rw [next,show cut n+(7+i)=cut (n+1)+i by unfold cut; omega]
  exact bad

/-- All placements except the middle range 9 through 17 have a
    kernel-certified slope-seven intercept at most 23. -/
theorem upper_outside_middle (n k H : Nat) (hn : 0<n) (placement : k≤8 ∨ 18≤k)
    (fits : Suffix.row n (2^k)<2^H) (accepted : GWord (tr (Suffix.row n (2^k))) H) :
    H≤7*wt H (Suffix.row n (2^k))+23 := by
  rcases placement with near|far
  · apply mass_upper_of_deadline n k H hn fits accepted
    by_cases z : k=0
    · subst k
      obtain ⟨i,hi,bad⟩ := next_ordinary n hn
      exact ⟨i,by omega,bad⟩
    · exact first_eight n k hn (by omega) near
  · exact False.elim (no_fit_eighteen_white n (2^k) H hn (Nat.two_pow_pos _)
      (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 far)) accepted fits)

/-- Sparse replacement for enumerating a complete large period. Check a
    strip return and one bad representative at its own lag, then lift just
    this leaf of the residue tree. -/
theorem residue_G (r q w m d : Nat) (start : 3≤r) (hd : d<w)
    (ht : (7*m)%28=0) (hr : (7*m)%8=0) (ret : strip q w (7*m)=strip q w 0)
    (bad : localG r (window r q w) d=false) (j : Nat) :
    gstep (tr (Suffix.row (r+j*m) q)) (cut (r+j*m)+d)=false := by
  rw [localG_sound _ _ _ _ (by omega) hd]
  induction j with
  | zero => simpa using bad
  | succ j ih =>
    have e : r+(j+1)*m=r+j*m+m := by rw [Nat.succ_mul]; omega
    rw [e,(local_period (r+j*m) q w m (by omega) ht hr ret).2]
    exact ih

end SevenSpikeMassUpper

end Ruliology.CellularAutomata.Rule30SevenSpacedSpike
