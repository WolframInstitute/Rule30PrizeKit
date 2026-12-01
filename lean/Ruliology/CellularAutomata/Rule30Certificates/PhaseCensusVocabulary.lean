module

public import Ruliology.CellularAutomata.Rule30Certificates.PhaseCensusForks

/-! Every temporal word has a small horizontal fibre in the named singleton.
The finite transfer uses the five-cell decoder of Galindo and the census
budget. Cover words may be chosen without any periodicity assumption. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PhaseCensus

open Rule30Jen Rule30Realization Rule30MaskedJen Rule30TerminalCensus
open Rule30HorizontalDiversity Rule30Certificates.HorizontalDiversity

def clock (t n : Nat) := segment (fun k => cell k 0) t n
private def observation (t n : Nat) := segment (orCol 0) t n

private theorem seg_len (f : Nat → Bool) (t n : Nat) : (segment f t n).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [segment,ih]

private theorem seg_take (f : Nat → Bool) (t n : Nat) :
    (segment f t (n+1)).take n = segment f t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [segment,List.take_succ_cons,←ih (t+1)]

private theorem point {f : Nat → Bool} {a b n : Nat} (h : segment f a n=segment f b n)
    (j : Nat) (hj : j<n) : f (a+j)=f (b+j) := by
  induction n generalizing a b j with
  | zero => omega
  | succ n ih =>
    have hh := List.cons.inj h
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      simpa only [show a+(j+1)=a+1+j by omega,show b+(j+1)=b+1+j by omega] using
        ih hh.2 j (by omega)

private noncomputable def decode (w : Nat) (c m : List Bool) :=
  row w (Classical.epsilon (fun t => clock t (w+1)=c ∧ observation t w=m))

private theorem decode_row (w t : Nat) :
    decode w (clock t (w+1)) (observation t w) = row w t := by
  let u := Classical.epsilon (fun b => clock b (w+1)=clock t (w+1) ∧ observation b w=observation t w)
  have witness : ∃ b, clock b (w+1)=clock t (w+1) ∧ observation b w=observation t w :=
    ⟨t,rfl,rfl⟩
  have equal : clock u (w+1)=clock t (w+1) ∧ observation u w=observation t w :=
    Classical.epsilon_spec witness
  apply List.map_congr_left
  intro k hk
  have h := (determine (i:=0) w (fun i hi => point equal.1 i (by omega))
    (fun i hi => point equal.2 i hi) k 0 (by have := List.mem_range.mp hk; omega)).1
  simpa [u,decode] using h

private noncomputable def fibre (w : Nat) (c : List Bool) :=
  (Rule30Certificates.HorizontalDiversityFive.words (c.take w) 0).map (decode w c)

private theorem fibre_mem (t w : Nat) : row w t ∈ fibre w (clock t (w+1)) := by
  have obs := Rule30Certificates.HorizontalDiversityFive.observations_mem seed t w
  simp only [evol_seed] at obs
  have oo : orCol 0 = (fun k => cell k 0 || cell k 1) := rfl
  apply List.mem_map.mpr
  exact ⟨observation t w,by simpa [clock,observation,oo,seg_take] using obs,decode_row w t⟩

private theorem fibre_size (c : List Bool) {w : Nat} (hw : w≤c.length) :
    (fibre w c).length ≤ 9*39^w/32^w := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<32))).mpr
  have e : (c.take w).length = w := by simp [Nat.min_eq_left hw]
  simpa only [fibre,List.length_map,e] using Rule30Certificates.HorizontalDiversityFive.masked_word_count (c.take w)

private theorem cover_size (words : List (List Bool)) (w : Nat)
    (size : ∀ c∈words, w ≤ c.length) :
    (words.flatMap (fibre w)).length ≤ words.length*(9*39^w/32^w) := by
  induction words with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (fibre_size c (size c (by simp)))
      (ih (fun z hz => size z (by simp [hz])))) (Nat.le_of_eq (Nat.add_comm ..))

/-- A bound on horizontal vocabulary in terms of any cover of the actually
observed temporal words of the centre, including in an aperiodic orbit. -/
theorem horizontal_from_clocks (w : Nat) (words : List (List Bool))
    (size : ∀ c∈words, c.length=w+1) (cover : ∀ t, clock t (w+1)∈words) :
    H w ≤ words.length*(9*39^w/32^w) := by
  apply Nat.le_trans (count_le_cover (L:=words.flatMap (fibre w)) _)
  · exact cover_size words w (fun c hc => by have := size c hc; omega)
  · intro t
    exact List.mem_flatMap.mpr ⟨_,cover t,fibre_mem t w⟩

/-- The pairs of `Rule30TerminalHearing` give a finite lower bound on the observed centre
vocabulary. The number of observed clock words itself appears on the right. -/
theorem temporal_budget {s N : Nat} (c : Census s N) (words : List (List Bool))
    (size : ∀ v∈words, v.length=s+1) (cover : ∀ t, clock t (s+1)∈words) :
    4^(pairSum c.pairs s)*(32^s)^N ≤ (words.length*(9*39^s))^N := by
  have cap := horizontal_from_clocks s words size cover
  have bound := Nat.le_trans (Nat.mul_le_mul_right (32^s) cap)
    (show words.length*(9*39^s/32^s)*32^s ≤ _ by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  have hb := Nat.mul_le_mul_right ((32^s)^N) (vocabulary_budget c)
  rw [← Nat.mul_pow] at hb
  exact Nat.le_trans hb (Nat.pow_le_pow_left bound N)

/-- The age horizon in an abundant census grows at least exponentially. -/
theorem sample_size_budget {s N : Nat} (c : Census s N) : 4^(pairSum c.pairs s) ≤ N^N := by
  have h := single_width_budget c (List.range N) (by
    intro t ht; exact ⟨t,List.mem_range.mpr ht,fun _ _ => rfl⟩)
  simpa using h

/-- At arbitrarily large lengths the submitted one-in-seven assumption
forces exponential diversity of temporal words of this very centre. The
gap after taking logarithms is 2/7 - log₂(39/32) bits per tick. -/
theorem one_in_seven_forces_temporal_growth (ab : Rule30TerminalHearing.PairDensity 1 7)
    (L : Nat) : ∃ s ≥ L, ∀ words : List (List Bool),
      (∀ c ∈ words, c.length = s+1) → (∀ t, clock t (s+1) ∈ words) →
      (4*32^7)^s ≤ (9*words.length)^7 * (39^7)^s := by
  obtain ⟨s,hs,N,hN,c,hm⟩ := ab L
  refine ⟨s,hs,?_⟩
  intro words size cover
  have gain : 4^s ≤ (H s)^7 := by
    have hh : (4^s)^N ≤ ((H s)^7)^N := calc
      _ = 4^(s*N) := (Nat.pow_mul ..).symm
      _ ≤ 4^(7*pairSum c.pairs s) := Nat.pow_le_pow_right (by decide) (by simpa using hm)
      _ = (4^pairSum c.pairs s)^7 := by rw [← Nat.pow_mul,Nat.mul_comm]
      _ ≤ ((H s)^N)^7 := Nat.pow_le_pow_left (vocabulary_budget c) 7
      _ = _ := Nat.pow_right_comm ..
    exact Nat.le_of_not_lt (fun h => (Nat.not_lt_of_ge hh) (Nat.pow_lt_pow_left h (by omega)))
  have h := Nat.le_trans (Nat.mul_le_mul_right (32^s) (horizontal_from_clocks s words size cover))
    (show words.length*(9*39^s/32^s)*32^s ≤ (9*words.length)*39^s by
      rw [Nat.mul_assoc,Nat.mul_comm 9 words.length,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  calc
    _ = 4^s*(32^s)^7 := by rw [Nat.mul_pow,Nat.pow_right_comm]
    _ ≤ (H s)^7*(32^s)^7 := Nat.mul_le_mul_right _ gain
    _ = (H s*32^s)^7 := (Nat.mul_pow ..).symm
    _ ≤ ((9*words.length)*39^s)^7 := Nat.pow_le_pow_left h _
    _ = _ := by rw [Nat.mul_pow,Nat.pow_right_comm 39]

/-- An exact rational lower bound on the entropy margin. -/
theorem dyadic_gap : 39^3500 < (2:Nat)^999 * 32^3500 := by decide +kernel

end Ruliology.CellularAutomata.Rule30PhaseCensus
