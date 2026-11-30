module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsTightDeadline
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsCore
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsWhiteRuns

/-! Common finite windows for both run onsets and all two-letter words
in a five-site band, for every initial row with a leftmost black cell. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace FiveColumnRunWindows

open Rule30Jen Rule30Realization
open RepeatBand RunStarts

def repeatEnd (d : Int) (T : Nat) :=
  max (PairCore.lastStart d T + 1) (DoubletBand.tightDeadline d T)

theorem mask_hit {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) (m : Fin 32) :
    ∃ (t : Nat) (j : Fin 5), T≤t ∧ t<repeatEnd (i-lo) T ∧
      evol x t (i+j.val)=m.val.testBit j.val ∧
      evol x (t+1) (i+j.val)=m.val.testBit j.val := by
  let J := (i-lo).natAbs+2
  have absBounds : -((i-lo).natAbs:Int)≤i-lo ∧ i-lo≤((i-lo).natAbs:Int) := by
    generalize i-lo=d
    cases d <;> simp_all [Int.natAbs] <;> omega
  by_cases same : m.val=18
  · obtain ⟨t,j,low,high,a,b⟩ :=
      PairCore.exceptional_hit black white i T
    exact ⟨t,j,low,Nat.lt_of_lt_of_le (Nat.lt_succ_of_le high) (Nat.le_max_left ..),by simpa only [same] using a,
      by simpa only [same] using b⟩
  · obtain ⟨k,h,room,bits⟩ := DoubletBand.covers_five m same
    have wide := (DoubletBand.table_bounds h).1
    have offset : k.val≤2 := by omega
    obtain ⟨t,j,low,high,a,b⟩ := DoubletBand.template_hit_evol black white h T J (i+k.val)
      (by dsimp [J]; have := absBounds.1; omega)
      (by dsimp [J]; have := absBounds.2; omega)
    let site : Fin 5 := ⟨k.val+j.val,by have := j.isLt; omega⟩
    have pos : i+k.val+j.val=i+site.val := by dsimp [site]; omega
    have colour : m.val.testBit site.val=(DoubletTables.cert h).mask.testBit j.val := bits j
    refine ⟨t,site,low,?_,?_,?_⟩
    · apply Nat.lt_of_lt_of_le high
      apply Nat.le_trans _ (Nat.le_max_right ..)
      unfold DoubletBand.tightDeadline
      dsimp [J]
      omega
    · simpa only [pos,colour] using a
    · simpa only [pos,colour] using b

theorem both_repeats_of_check {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ∃ j : Fin 5, ∀ b : Bool, ∃ t, T≤t ∧ t<repeatEnd (i-lo) T ∧
      evol x t (i+j.val)=b ∧ evol x (t+1) (i+j.val)=b := by
  classical
  apply Classical.byContradiction
  intro none
  have misses (j : Fin 5) : ∃ b : Bool, ¬∃ t, T≤t ∧ t<repeatEnd (i-lo) T ∧
      evol x t (i+j.val)=b ∧ evol x (t+1) (i+j.val)=b :=
    Classical.not_forall.mp (fun atJ => none ⟨j,atJ⟩)
  obtain ⟨m,bits⟩ := DoubletBand.mask_for (fun j => Classical.choose (misses j))
  obtain ⟨t,j,low,high,a,b⟩ := mask_hit black white i T m
  rw [bits j] at a b
  exact (Classical.choose_spec (misses j)) ⟨t,low,high,a,b⟩

theorem recurrence_of_check {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) :
    ∃ j : Fin 5, ∀ a b, CofinalPair (evol x) (i+j.val) a b := by
  apply all_four_of_exclusions
  intro m hm T banned
  obtain ⟨t,j,low,_,pair⟩ := mask_hit black white i T ⟨m,hm⟩
  exact banned j t low pair

def deadline (d : Int) (T : Nat) := repeatEnd d (bothBy d T)

/-- The same column starts both a white run and a black run of length at
least two, with all three readings inside the stated interval. -/
theorem run_onsets_by {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ∃ j : Fin 5, ∀ b : Bool, ∃ t, T≤t ∧ t+2≤deadline (i-lo) T ∧
      evol x t (i+j.val)=(!b) ∧ evol x (t+1) (i+j.val)=b ∧ evol x (t+2) (i+j.val)=b := by
  obtain ⟨j,doubles⟩ := both_repeats_of_check edge white i (bothBy (i-lo) T)
  refine ⟨j,fun b => ?_⟩
  obtain ⟨s,ls,hs,opp⟩ := both_colours edge white i j T (!b)
  obtain ⟨u,lu,hu,one,two⟩ := doubles b
  obtain ⟨t,lt,ht,word⟩ := onset_before (g:=fun s => evol x s (i+j.val)) (by omega) opp one two
  exact ⟨t,by omega,by unfold deadline; omega,word⟩

theorem all_four_by {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ∃ j : Fin 5, ∀ a b : Bool, ∃ t, T≤t ∧ t+1≤deadline (i-lo) T ∧
      evol x t (i+j.val)=a ∧ evol x (t+1) (i+j.val)=b := by
  obtain ⟨j,both⟩ := run_onsets_by edge white i T
  refine ⟨j,fun a b => ?_⟩
  obtain ⟨t,lt,ht,opp,one,two⟩ := both b
  by_cases same : a=b
  · exact ⟨t+1,by omega,by omega,one.trans same.symm,two⟩
  · have inv : ∀ a b : Bool, a≠b → (!b)=a := by decide
    exact ⟨t,lt,by omega,opp.trans (inv a b same),one⟩

theorem repeats_at_left_edge {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (T : Nat) :
    ∃ j : Fin 5, ∀ b : Bool, ∃ t, T≤t ∧ t≤2*T+113 ∧
      evol x t (lo+j.val)=b ∧ evol x (t+1) (lo+j.val)=b := by
  simpa [repeatEnd,PairCore.lastStart,DoubletBand.tightDeadline,Nat.lt_succ_iff,
    Nat.mul_add,Nat.add_assoc,Nat.max_def] using both_repeats_of_check edge white lo T

private theorem deadline_zero (T : Nat) (h : 1≤T) : deadline 0 T=4*T+126 := by
  simp [deadline,repeatEnd,PairCore.lastStart,DoubletBand.tightDeadline,bothBy]
  omega

theorem onsets_at_left_edge {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (T : Nat) (h : 1≤T) :
    ∃ j : Fin 5, ∀ b : Bool, ∃ t, T≤t ∧ t+2≤4*T+126 ∧
      evol x t (lo+j.val)=(!b) ∧ evol x (t+1) (lo+j.val)=b ∧ evol x (t+2) (lo+j.val)=b := by
  simpa only [Int.sub_self,deadline_zero T h] using run_onsets_by edge white lo T

/-- A doublet followed by the opposite colour also has a run exit inside
the interval, including its last reading tick. -/
private theorem exit_before {g : Nat → Bool} {b : Bool} {s u : Nat}
    (order : s+1≤u) (one : g s=b) (two : g (s+1)=b) (opp : g u=(!b)) :
    ∃ t, s≤t ∧ t+2≤u ∧ g t=b ∧ g (t+1)=b ∧ g (t+2)=(!b) := by
  apply Classical.byContradiction
  intro miss
  have stays (k : Nat) (bound : s+k+1≤u) : g (s+k)=b ∧ g (s+k+1)=b := by
    induction k with
    | zero => exact ⟨one,two⟩
    | succ k ih =>
      have prev := ih (by omega)
      refine ⟨prev.2,?_⟩
      cases eq : g (s+k+1+1) <;> cases b <;> first | rfl | exact
        (miss ⟨s+k,by omega,by omega,prev.1,prev.2,eq⟩).elim
  have e := (stays (u-(s+1)) (by omega)).2
  rw [show s+(u-(s+1))+1=u by omega,opp] at e
  cases b <;> contradiction

/-- All four boundary triples of the two run colours in one window at the
same site. A triple is counted through its final reading. -/
theorem four_triples_by {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ∃ j : Fin 5, ∀ b : Bool, ∀ entering : Bool,
      ∃ t, T≤t ∧ t+2≤bothBy (i-lo) (deadline (i-lo) T) ∧
        evol x t (i+j.val)=(if entering then !b else b) ∧ evol x (t+1) (i+j.val)=b ∧
        evol x (t+2) (i+j.val)=(if entering then b else !b) := by
  obtain ⟨j,starts⟩ := run_onsets_by edge white i T
  refine ⟨j,fun b entering => ?_⟩
  obtain ⟨s,ls,hs,initial,one,two⟩ := starts b
  obtain ⟨u,lu,hu,opp⟩ := both_colours edge white i j (deadline (i-lo) T) (!b)
  cases entering with
  | true => exact ⟨s,ls,by omega,initial,one,two⟩
  | false =>
    obtain ⟨t,lt,ht,word⟩ := exit_before (g:=fun n => evol x n (i+j.val))
      (s:=s+1) (by omega) one two opp
    exact ⟨t,by omega,by omega,word⟩

theorem four_triples_at_left_edge {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (T : Nat) (h : 1≤T) :
    ∃ j : Fin 5, ∀ b : Bool, ∀ entering : Bool,
      ∃ t, T≤t ∧ t+2≤8*T+258 ∧
        evol x t (lo+j.val)=(if entering then !b else b) ∧ evol x (t+1) (lo+j.val)=b ∧
        evol x (t+2) (lo+j.val)=(if entering then b else !b) := by
  have bound : bothBy 0 (deadline 0 T)=8*T+258 := by rw [deadline_zero T h]; simp [bothBy]; omega
  simpa only [Int.sub_self,bound] using four_triples_by edge white lo T

/-- Four length-three words and all four pairs recur at one fixed site. -/
theorem pairs_and_run_ends {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) :
    ∃ j : Fin 5, (∀ a b, CofinalPair (evol x) (i+j.val) a b) ∧
      ∀ b, CofinalTriple (evol x) (i+j.val) (!b) b b ∧
        CofinalTriple (evol x) (i+j.val) b b (!b) := by
  obtain ⟨j,all⟩ := recurrence_of_check edge white i
  exact ⟨j,all,run_ends_of_doubles (fun b => all b b)⟩

end FiveColumnRunWindows

end Ruliology.CellularAutomata.Rule30TemporalPairs
