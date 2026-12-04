module

public import Ruliology.CellularAutomata.Rule30CenterRuns

/-! Every column of a leftmost-black start sees both colours within an
explicit window. Two subsequent repeats then supply both three-tick run
onsets at one site, with no bracketing window at the far end. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace RunStarts

open Rule30Jen Rule30Realization Rule30CenterRuns

/-- Throughout a white run the eastern neighbour can switch only from white
to black. The end of the window is also a valid cut when it stays white. -/
private theorem east_cut {x : Int → Bool} {i : Int} {a L : Nat}
    (run : ∀ t, a≤t → t<a+L → evol x t i=false) :
    ∃ c, ∀ t, a≤t → t<a+L → evol x t (i+1)=decide (c≤t) := by
  classical
  let seen (t : Nat) := a≤t ∧ t<a+L ∧ evol x t (i+1)=true
  by_cases any : ∃ t, seen t
  · obtain ⟨u,hu⟩ := any
    have least (n : Nat) (hn : seen n) : ∃ c, seen c ∧ ∀ t, t<c → ¬seen t := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases smaller : ∃ t, t<n ∧ seen t
        · obtain ⟨t,h,yes⟩ := smaller
          exact ih t h yes
        · exact ⟨n,hn,fun t h yes => smaller ⟨t,h,yes⟩⟩
    obtain ⟨c,hc,first⟩ := least u hu
    refine ⟨c,fun t lo hi => ?_⟩
    by_cases h : c≤t
    · rw [decide_eq_true h]
      have stays (k : Nat) (bound : c+k<a+L) : evol x (c+k) (i+1)=true := by
        induction k with
        | zero => exact hc.2.2
        | succ k ih =>
          change rule (evol x (c+k) (i+1-1)) (evol x (c+k) (i+1)) _=true
          rw [show i+1-1=i by omega,run _ (by have := hc.1; omega) (by omega),ih (by omega)]
          rfl
      simpa [Nat.add_sub_of_le h] using stays (t-c) (by omega)
    · rw [decide_eq_false h]
      cases eq : evol x t (i+1) with
      | false => rfl
      | true => exact (first t (by omega) ⟨lo,hi,eq⟩).elim
  · refine ⟨a+L,fun t lo hi => ?_⟩
    rw [decide_eq_false (by omega : ¬a+L≤t)]
    cases h : evol x t (i+1)
    · rfl
    · exact (any ⟨t,lo,hi,h⟩).elim

/-- The white-run triangle of Perez Morales and Claude, at a translated
column of an arbitrary initial row. -/
private theorem triangle {x : Int → Bool} {i : Int} {a L c : Nat}
    (run : ∀ t, a≤t → t<a+L → evol x t i=false)
    (east : ∀ t, a≤t → t<a+L → evol x t (i+1)=decide (c≤t)) :
    ∀ k t, a≤t → t+k<a+L → evol x t (i-k) = preRow k (c-t)
  | 0,t,lo,hi => by simpa [preRow] using run t lo (by omega)
  | k+1,t,lo,hi => by
    have eq := Rule30FiniteConfigs.evol_left x t (i-k)
    rw [show i-(k: Int)-1=i-(k+1:Nat) by omega] at eq
    rw [eq,triangle run east k (t+1) (by omega) (by omega),
      triangle run east k t lo (by omega),show c-(t+1)=c-t-1 by omega]
    cases k with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero,east t lo (by omega)]
      by_cases h : c≤t <;> simp [preRow,h] <;> omega
    | succ k =>
      rw [show i-(k+1:Nat)+1=i-k by omega, triangle run east k t lo (by omega)]
      exact (preRow_step k (c-t)).symm

/-- A white run has length at most the distance to the moving left edge
plus two, including time zero and arbitrary eastern tails. -/
theorem white_run_le_evol {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (a L : Nat)
    (inside : lo-(a:Int)≤i) (run : ∀ t, a≤t → t<a+L → evol x t i=false) :
    L ≤ (i-lo+(a:Int)).toNat+2 := by
  let d := (i-lo+(a:Int)).toNat
  have pos : i-(d:Int)=lo-a := by dsimp [d]; omega
  apply Classical.byContradiction
  intro over
  obtain ⟨c,east⟩ := east_cut run
  have mid := triangle run east d a (by omega) (by dsimp [d]; omega)
  rw [pos,Rule30FiniteConfigs.evol_left_edge edge white] at mid
  have outside (k : Nat) (hk : d<k) (top : k≤d+2) : preRow k (c-a)=false := by
    rw [← triangle run east k a (by omega) (by dsimp [d] at *; omega)]
    exact Rule30FiniteConfigs.evol_eq_false_of_lt white _ _ (by omega)
  have one := outside (d+1) (by omega) (by omega)
  have two := outside (d+2) (by omega) (by omega)
  simp only [preRow, Bool.true_eq, decide_eq_true_eq, decide_eq_false_iff_not] at mid one two
  omega

/-- The additive two is attained at time zero. Black seeds at 0 and 2
keep column 1 white at times 0, 1 and 2, and it turns black at time 3. -/
theorem white_run_attained :
    let x := fun i : Int => decide (i=0 ∨ i=2)
    x 0=true ∧ (∀ i, i<0 → x i=false) ∧
    (∀ t : Fin 3, evol x t.val 1=false) ∧ evol x 3 1=true := by
  refine ⟨rfl,fun i hi => decide_eq_false (by omega),?_⟩
  decide

def bothBy (d : Int) (T : Nat) :=
  let a := max (max T 1) (1-d).toNat
  2*a+(d+4).toNat+2

theorem both_colours {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (j : Fin 5) (T : Nat) (b : Bool) :
    ∃ s, T≤s ∧ s≤bothBy (i-lo) T ∧ evol x s (i+j.val)=b := by
  let a := max (max T 1) (1-(i-lo)).toNat
  let L := a+(i-lo+4).toNat+3
  have small := j.isLt
  apply Classical.byContradiction
  intro missing
  have run (s : Nat) (l : a≤s) (h : s<a+L) : evol x s (i+j.val)=(!b) := by
    have ne : evol x s (i+j.val)≠b := fun eq => missing ⟨s,by dsimp [a] at l; omega,
      by dsimp [a,L,bothBy] at *; omega,eq⟩
    cases e : evol x s (i+j.val) <;> cases b <;> simp_all
  cases b with
  | false =>
    have cap := Rule30CenterRuns.black_run_le_evol edge white (i+j.val) a L
      (by dsimp [a]; omega) (by dsimp [a]; omega)
      (fun k hk => run (a+k) (by omega) (by omega))
    dsimp [L] at cap; omega
  | true =>
    have cap := white_run_le_evol edge white (i+j.val) a L (by dsimp [a]; omega) run
    dsimp [L] at cap; omega

/-- A late doublet, preceded by the other colour, has a run onset wholly
inside the observation window. The right endpoint here is a reading tick. -/
theorem onset_before {g : Nat → Bool} {b : Bool} {s u : Nat}
    (order : s≤u) (opp : g s=(!b)) (first : g u=b) (second : g (u+1)=b) :
    ∃ t, s≤t ∧ t+2≤u+1 ∧ g t=(!b) ∧ g (t+1)=b ∧ g (t+2)=b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  induction k with
  | zero =>
    change g s=b at first
    rw [first] at opp
    cases b <;> contradiction
  | succ k ih =>
    by_cases h : g (s+k)=b
    · obtain ⟨t,l,hi,word⟩ := ih (by omega) h first
      exact ⟨t,l,by omega,word⟩
    · have inv : ∀ x y : Bool, x≠y → x=(!y) := by decide
      exact ⟨s+k,by omega,by omega,inv _ _ h,first,second⟩

end RunStarts

end Ruliology.CellularAutomata.Rule30TemporalPairs
