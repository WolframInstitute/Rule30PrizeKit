module

public import Ruliology.CellularAutomata.Rule30Jen

/-! A finite strip has a site with all four temporal two-bit words cofinally
exactly when each assignment of a forbidden repeat colour eventually fails. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace RepeatBand

def CofinalPair (f : Nat → Int → Bool) (i : Int) (a b : Bool) : Prop :=
  ∀ T, ∃ t, T≤t ∧ f t i=a ∧ f (t+1) i=b

def CofinalTriple (f : Nat → Int → Bool) (i : Int) (a b c : Bool) : Prop :=
  ∀ T, ∃ t, T≤t ∧ f t i=a ∧ f (t+1) i=b ∧ f (t+2) i=c

private theorem onset {g : Nat → Bool} {s : Nat} {b : Bool} (starts : g s=(!b)) :
    ∀ n, g (s+n)=b → g (s+n+1)=b →
      ∃ t, s≤t ∧ g t=(!b) ∧ g (t+1)=b ∧ g (t+2)=b := by
  intro n
  induction n with
  | zero =>
    intro now _
    change g s=b at now
    rw [now] at starts
    cases b <;> contradiction
  | succ n ih =>
    intro now next
    by_cases earlier : g (s+n)=b
    · exact ih earlier now
    · have neg : ∀ a z : Bool, a≠z → a=(!z) := by decide
      exact ⟨s+n,by omega,neg _ _ earlier,now,next⟩

/-- Both ends of a length-at-least-two run of either colour occur
cofinally. For white this gives the exact depth-two black restart `100`. -/
theorem run_ends_of_doubles {f : Nat → Int → Bool} {i : Int}
    (both : ∀ b, CofinalPair f i b b) (b : Bool) :
    CofinalTriple f i (!b) b b ∧ CofinalTriple f i b b (!b) := by
  constructor
  · intro T
    obtain ⟨s,hs,opposite,_⟩ := both (!b) T
    obtain ⟨u,hu,now,next⟩ := both b s
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t,ht,p,q,r⟩ := onset (g:=fun t => f t i) opposite n now next
    exact ⟨t,by omega,p,q,r⟩
  · intro T
    obtain ⟨s,hs,first,second⟩ := both b T
    obtain ⟨u,hu,last,_⟩ := both (!b) s
    apply Classical.byContradiction
    intro no
    have stays (k : Nat) : f (s+k) i=b ∧ f (s+k+1) i=b := by
      induction k with
      | zero => exact ⟨first,second⟩
      | succ k ih =>
        refine ⟨ih.2,?_⟩
        apply Classical.byContradiction
        intro stop
        have neg : ∀ a z : Bool, a≠z → a=(!z) := by decide
        exact no ⟨s+k,by omega,ih.1,ih.2,neg _ _ stop⟩
    have yes : f u i=b := by simpa [Nat.add_sub_of_le hu] using (stays (u-s)).1
    rw [yes] at last
    cases b <;> contradiction

/-- Bit zero designates the western site. A zero bit bans a white repeat,
a one bit a black repeat. Each ban holds from the same absolute time. -/
def AvoidsMask (f : Nat → Int → Bool) (w : Nat) (i : Int) (mask T : Nat) : Prop :=
  ∀ j : Fin w, ∀ t, T≤t →
    ¬(f t (i+j.val)=mask.testBit j.val ∧ f (t+1) (i+j.val)=mask.testBit j.val)

theorem all_pairs_of_doubles {f : Nat → Int → Bool} {i : Int}
    (both : ∀ b, CofinalPair f i b b) (a b : Bool) : CofinalPair f i a b := by
  by_cases eq : a=b
  · subst b; exact both a
  intro T
  obtain ⟨s,hs,starts,_⟩ := both a T
  obtain ⟨u,hu,ends,_⟩ := both b s
  apply Classical.byContradiction
  intro none
  have stays (k : Nat) : f (s+k) i=a := by
    induction k with
    | zero => exact starts
    | succ k ih =>
      apply Classical.byContradiction
      intro stop
      change f (s+k+1) i≠a at stop
      have other : ∀ u v z : Bool, u≠v → z≠u → z=v := by decide
      have flip : f (s+k+1) i=b := other a b _ eq stop
      exact none ⟨_,by omega,ih,flip⟩
  have h : f u i=a := by simpa [Nat.add_sub_of_le hu] using stays (u-s)
  exact eq (h.symm.trans ends)

private theorem combine_masks (f : Nat → Int → Bool) (i : Int) (w : Nat)
    (limits : ∀ j : Nat, j<w → ∃ b T, ∀ t, T≤t →
      ¬(f t (i+j)=b ∧ f (t+1) (i+j)=b)) :
    ∃ mask, mask<2^w ∧ ∃ T, AvoidsMask f w i mask T := by
  induction w with
  | zero => exact ⟨0,by decide,0,fun j => Fin.elim0 j⟩
  | succ w ih =>
    obtain ⟨m,hm,T,small⟩ := ih (fun j hj => limits j (by omega))
    obtain ⟨b,B,top⟩ := limits w (by omega)
    let mask := m ||| (if b then 2^w else 0)
    have bits (j : Nat) : mask.testBit j = (m.testBit j || (b && decide (w=j))) := by
      cases b <;> simp [mask,Nat.testBit_or,Nat.testBit_two_pow]
    refine ⟨mask,Nat.lt_pow_two_of_testBit _ (fun j hj => ?_),T+B,fun j t ht => ?_⟩
    · rw [bits,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right
          (by decide : 0<2) (by omega : w≤j)))]
      simp [show w≠j by omega]
    · by_cases interior : j.val<w
      · have smaller := small ⟨j.val,interior⟩ t (by omega)
        simpa [bits,show w≠j.val by omega] using smaller
      · have cap := j.isLt
        have equal : j.val=w := by omega
        simpa [bits,equal,Nat.testBit_lt_two_pow hm] using top t (by omega)

/-- An obstruction for every signed mask of width `w` locates one fixed
site that reads each two-tick word at arbitrarily late times. -/
theorem all_four_of_exclusions (f : Nat → Int → Bool) (w : Nat) (i : Int)
    (exclude : ∀ mask, mask<2^w → ∀ T, ¬AvoidsMask f w i mask T) :
    ∃ j : Fin w, ∀ a b, CofinalPair f (i+j.val) a b := by
  classical
  apply Classical.byContradiction
  intro none
  have limits (j : Nat) (hj : j<w) : ∃ b T, ∀ t, T≤t →
      ¬(f t (i+j)=b ∧ f (t+1) (i+j)=b) := by
    have noBoth : ¬∀ b, CofinalPair f (i+j) b b :=
      fun h => none ⟨⟨j,hj⟩,all_pairs_of_doubles h⟩
    obtain ⟨b,missing⟩ := Classical.not_forall.mp noBoth
    obtain ⟨T,hT⟩ := Classical.not_forall.mp missing
    exact ⟨b,T,fun t ht p => hT ⟨t,ht,p⟩⟩
  obtain ⟨m,hm,T,valid⟩ := combine_masks f i w limits
  exact exclude m hm T valid

theorem all_four_iff_exclusions (f : Nat → Int → Bool) (w : Nat) (i : Int) :
    (∃ j : Fin w, ∀ a b, CofinalPair f (i+j.val) a b) ↔
    ∀ mask, mask<2^w → ∀ T, ¬AvoidsMask f w i mask T := by
  refine ⟨?_,all_four_of_exclusions f w i⟩
  rintro ⟨j,pairs⟩ mask _ T banned
  obtain ⟨t,ht,a,b⟩ := pairs (mask.testBit j.val) (mask.testBit j.val) T
  exact banned j t ht ⟨a,b⟩

end RepeatBand

end Ruliology.CellularAutomata.Rule30TemporalPairs
