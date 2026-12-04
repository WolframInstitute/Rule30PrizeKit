module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsRepeats
public import Ruliology.CellularAutomata.Rule30PeriodTwo
public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-! Local control for a spatial recurrence of all four temporal pairs.
If the singleton centre alternates, sites −3, −2 and +1 still exhibit all
four pairs arbitrarily late. A pulse at +1 gives the stronger word 00110. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace AlternatingFlanks

open Rule30Jen Rule30PeriodTwo Rule30Realization
open RepeatBand

/-- Time zero of the proposed periodic tail is chosen black. -/
def Clock (T : Nat) : Prop :=
  ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false

private theorem free_bits_cofinal {T : Nat} (clock : Clock T) (b : Bool) (K : Nat) :
    ∃ k, K≤k ∧ cell (T+2*k+1) (-1)=b := by
  apply Classical.byContradiction
  intro missing
  have opposite (k : Nat) (hk : K≤k) : (!(cell (T+2*k+1) (-1)))=b := by
    have other : ∀ u v : Bool, u ≠ v → (!u)=v := by decide
    exact other _ _ (fun e => missing ⟨k,hk,e⟩)
  have nc : ¬∃ S z, ∀ t, S≤t → cell t (-2)=z := by
    simpa only [evol_seed] using
      (Rule30FiniteConfigs.no_column_eventually_constant (x:=seed) (lo:=0)
        rfl (fun p hp => by simp [seed]; omega) (-2))
  apply nc
  refine ⟨T+2*K,b,fun t late => ?_⟩
  let k := (t-T)/2
  have hk : K≤k := by dsimp [k]; omega
  have phases : t=T+2*k ∨ t=T+2*k+1 := by dsimp [k]; omega
  rcases phases with e|e
  · rw [e,m2_even clock]; exact opposite k hk
  · rw [e,m2_odd clock]; exact opposite k hk

/-- A right pulse on the second white tick of this five-tick window forces
two whites followed by two blacks and then white at site +1. -/
theorem pulse_window {t : Nat}
    (w : cell t 0=false) (b : cell (t+1) 0=true)
    (w' : cell (t+2) 0=false) (b' : cell (t+3) 0=true)
    (pulse : cell (t+2) 1=true) :
    cell t 1=false ∧ cell (t+1) 1=false ∧ cell (t+2) 1=true ∧
      cell (t+3) 1=true ∧ cell (t+4) 1=false := by
  have step (n : Nat) := step' (t+n) 1 0 1 2 rfl rfl rfl
  have word : ∀ p q r s z a c d e : Bool,
      q=rule false p a → r=rule true q c → s=rule false r d → z=rule true s e →
      r=true → p=false ∧ q=false ∧ r=true ∧ s=true ∧ z=false := by decide
  exact word _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.add_zero,w] using step 0)
    (by simpa only [b] using step 1)
    (by simpa only [w'] using step 2)
    (by simpa only [b'] using step 3) pulse

theorem cofinal_east_00110 {T : Nat} (clock : Clock T) (B : Nat) :
    ∃ t, B≤t ∧ cell t 1=false ∧ cell (t+1) 1=false ∧ cell (t+2) 1=true ∧
      cell (t+3) 1=true ∧ cell (t+4) 1=false := by
  obtain ⟨n,hn,p⟩ := free_bits_cofinal clock false (B+1)
  cases n with
  | zero => omega
  | succ k =>
    let t := T+2*k+1
    have at2 : t+2=T+2*(k+1)+1 := by dsimp [t]; omega
    have pulse : cell (t+2) 1=true := by rw [at2,p1_odd clock,p]; rfl
    refine ⟨t,by dsimp [t]; omega,pulse_window (clock k).2 ?_ ?_ ?_ pulse⟩
    · rw [show t+1=T+2*(k+1) by dsimp [t]; omega]; exact (clock (k+1)).1
    · rw [at2]; exact (clock (k+1)).2
    · rw [show t+3=T+2*(k+2) by dsimp [t]; omega]; exact (clock (k+2)).1

/-- Sites −2 and −3 exhibit doubled free bits on opposite alignments, while
site +1 exhibits the consecutive doubles in 00110. -/
theorem all_pairs_on_flanks {T : Nat} (clock : Clock T) :
    (∀ a b, CofinalPair cell (-3) a b) ∧ (∀ a b, CofinalPair cell (-2) a b) ∧
      (∀ a b, CofinalPair cell 1 a b) := by
  refine ⟨all_pairs_of_doubles ?_,all_pairs_of_doubles ?_,all_pairs_of_doubles ?_⟩
  · intro b B
    obtain ⟨n,hn,p⟩ := free_bits_cofinal clock b (B+1)
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨T+2*k+1,by omega,?_,?_⟩
      · rw [m3_odd clock,show T+2*k+3=T+2*(k+1)+1 by omega]; exact p
      · rw [show T+2*k+1+1=T+2*(k+1) by omega,m3_even clock]; exact p
  · intro b B
    obtain ⟨k,hk,p⟩ := free_bits_cofinal clock (!b) B
    exact ⟨T+2*k,by omega,by rw [m2_even clock,p,Bool.not_not],
      by rw [m2_odd clock,p,Bool.not_not]⟩
  · intro b B
    obtain ⟨t,ht,w,w',b1,b2,_⟩ := cofinal_east_00110 clock B
    cases b with
    | false => exact ⟨t,ht,w,w'⟩
    | true => exact ⟨t+2,by omega,b1,b2⟩

/-- At a black eastern neighbour the next eastern bit reads the complement
of the current centre. This permits a test that observes site +1 alone. -/
theorem east_black_reads_centre {t : Nat} (on : cell t 1=true) :
    cell (t+1) 1 = !cell t 0 := by
  rw [step' t 1 0 1 2 rfl rfl rfl,on]
  cases cell t 0 <;> rfl

/-- If 10 and 11 both start arbitrarily late at +1 on the SAME absolute
parity, the two readings force opposite centre colours on that parity. -/
theorem no_period_two_of_east_split (p : Fin 2)
    (split : ∀ b : Bool, ∀ B, ∃ t, B≤t ∧ t%2=p.val ∧ cell t 1=true ∧ cell (t+1) 1=b) :
    ¬∃ T, ∀ t, T≤t → cell (t+2) 0=cell t 0 := by
  rintro ⟨T,per⟩
  obtain ⟨s,hs,ps,onS,afterS⟩ := split false T
  obtain ⟨u,hu,pu,onU,afterU⟩ := split true s
  have same (k : Nat) : cell (s+2*k) 0=cell s 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [show s+2*(k+1)=s+2*k+2 by omega,per _ (by omega),ih]
  have cu : cell u 0=cell s 0 := by
    simpa only [show s+2*((u-s)/2)=u by omega] using same ((u-s)/2)
  rw [east_black_reads_centre onS] at afterS
  rw [east_black_reads_centre onU,cu,afterS] at afterU
  contradiction

end AlternatingFlanks

end Ruliology.CellularAutomata.Rule30TemporalPairs
