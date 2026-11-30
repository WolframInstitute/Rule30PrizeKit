module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsForks
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsSixDeadline

/-! A four-column missing-repeat assignment can survive in a whole-line
evolution with every column temporally aperiodic. The right initial tail
is arbitrary. This separates width four from five for the use of Jen's
obstruction, with the moving left edge still an open additional constraint. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace FourColumnBoundary

open Rule30Jen Rule30Realization
open RepeatBand

-- A countable coding of finite descriptions, using the unique odd part.
private def pack (a b : Nat) := 2^a*(2*b+1)

private theorem pack_inj {a b c d : Nat} (h : pack a b=pack c d) : a=c ∧ b=d := by
  unfold pack at h
  induction a generalizing c with
  | zero =>
    cases c with
    | zero => simp at h; omega
    | succ c => rw [Nat.pow_succ,Nat.mul_comm (2^c) 2,Nat.mul_assoc] at h; simp at h; omega
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^a) 2,Nat.mul_assoc] at h
    cases c with
    | zero => simp at h; omega
    | succ c =>
      rw [Nat.pow_succ,Nat.mul_comm (2^c) 2,Nat.mul_assoc] at h
      have h' : 2^a*(2*b+1)=2^c*(2*d+1) := by omega
      have eq := ih h'
      omega

private noncomputable def unpair (n : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ p : Nat × Nat, pack p.1 p.2=n then Classical.choose h else (0,0)

private theorem unpair_pack (a b : Nat) : unpair (pack a b)=(a,b) := by
  classical
  have yes : ∃ p : Nat × Nat, pack p.1 p.2=pack a b := ⟨(a,b),rfl⟩
  simp only [unpair,dite_eq_left yes]
  have eq := pack_inj (Classical.choose_spec yes)
  exact Prod.ext eq.1 eq.2

-- For any site i with an eventual clock, five natural numbers determine
-- the whole initial configuration once the row from position 5 is fixed.
-- They record the site, onset, positive period, finite clock word, and
-- the unknown finite part of the initial right half as seen from i.
private def shift (x : Int → Bool) (i : Int) := fun p => x (p+i)

private theorem translated (x : Int → Bool) (i : Int) (t : Nat) (p : Int) :
    evol (shift x i) t p=evol x t (p+i) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    change rule _ _ _ = rule _ _ _
    rw [ih (p-1),ih p,ih (p+1),show p-1+i=p+i-1 by omega,show p+1+i=p+i+1 by omega]

private def position (n : Nat) : Int :=
  if n%2=0 then (n/2:Nat) else -((n/2:Nat):Int)-1

private theorem position_onto (i : Int) : ∃ n, position n=i := by
  cases i with
  | ofNat i => exact ⟨2*i,by simp [position]⟩
  | negSucc i => exact ⟨2*i+1,by simp [position]; omega⟩

private def timeIndex (a p t : Nat) := if t<a then t else a+(t-a)%p

private theorem clock_index {g : Nat → Bool} {a p : Nat} (pos : 0<p)
    (rep : ∀ t, a≤t → g (t+p)=g t) (t : Nat) : g t=g (timeIndex a p t) := by
  by_cases early : t<a
  · simp [timeIndex,early]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
    simp only [timeIndex,early,ite_false,Nat.add_sub_cancel_left]
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases small : k<p
      · rw [Nat.mod_eq_of_lt small]
      · have e : a+k=a+(k-p)+p := by omega
        calc
          g (a+k) = g (a+(k-p)) := e ▸ rep _ (by omega)
          _ = g (a+(k-p)%p) := ih (k-p) (by omega) (by omega)
          _ = g (a+k%p) := by rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small)]

private def candidate (R : Int → Bool) (i : Int) (a p v b : Nat) : Int → Bool :=
  let right := fun q : Int => if 5≤i+q then R (i+q) else b.testBit q.toNat
  let col := fun t => v.testBit (timeIndex a p t)
  fun q => conf right col (q-i)

private theorem described {x R : Int → Bool} (tail : ∀ j, 5≤j → x j=R j)
    (i : Int) (a p : Nat) (pos : 0<p) (rep : ∀ t, a≤t → evol x (t+p) i=evol x t i) :
    ∃ v b, x=candidate R i a p v b := by
  obtain ⟨v,bits⟩ := DoubletBand.mask_for (w:=a+p) (fun j => evol x j.val i)
  obtain ⟨b,rightBits⟩ := DoubletBand.mask_for (w:=(5-i).toNat) (fun j => x (i+j.val))
  let right := fun q : Int => if 5≤i+q then R (i+q) else b.val.testBit q.toNat
  let col := fun t => v.val.testBit (timeIndex a p t)
  have hR (q : Int) (hq : 1≤q) : shift x i q=right q := by
    dsimp [shift,right]
    rw [Int.add_comm q i]
    split
    · exact tail _ (by omega)
    · have small : q.toNat < (5-i).toNat := by omega
      simpa [Int.toNat_of_nonneg (by omega : 0≤q)] using (rightBits ⟨q.toNat,small⟩).symm
  have hc (t : Nat) : evol (shift x i) t 0 = col t := by
    rw [translated,Int.zero_add]
    have small : timeIndex a p t < a+p := by
      unfold timeIndex
      split <;> have := Nat.mod_lt (t-a) pos <;> omega
    exact (clock_index (g:=fun t => evol x t i) (a:=a) pos rep t).trans (bits ⟨_,small⟩).symm
  have ident : shift x i=conf right col :=
    unique (fun q h => (hR q h).trans ((realize right col).1 q h).symm)
      (fun t => (hc t).trans ((realize right col).2 t).symm)
  refine ⟨v.val,b.val,?_⟩
  funext q
  have e := congrFun ident (q-i)
  simpa [shift,candidate,right,col] using e

private noncomputable def enumerated (R : Int → Bool) (n : Nat) :=
  let (s,m) := unpair n
  let (a,k) := unpair m
  let (p,j) := unpair k
  let (v,b) := unpair j
  candidate R (position s) a p v b

private noncomputable def boundedRow (R : Int → Bool) (n : Nat) (q : Int) : Bool :=
  let (m,b) := unpair n
  if 5≤q then R q else if (4-q).toNat<m then b.testBit (4-q).toNat else false

private theorem described_bounded {x R : Int → Bool} (tail : ∀ j, 5≤j → x j=R j)
    (L : Int) (white : ∀ q, q<L → x q=false) : ∃ n, x=boundedRow R n := by
  let m := (5-L).toNat
  obtain ⟨b,bits⟩ := DoubletBand.mask_for (w:=m) (fun j => x (4-(j.val:Int)))
  refine ⟨pack m b.val,?_⟩
  funext q
  simp only [boundedRow,unpair_pack]
  split
  · exact tail _ (by omega)
  · split
    · rename_i small
      have h := bits ⟨(4-q).toNat,small⟩
      rw [show (4-(((4-q).toNat:Int)))=q by omega] at h
      exact h.symm
    · exact white _ (by dsimp [m] at *; omega)

/-- Every prescribed eastern tail extends to a row with black cells
arbitrarily far west, no eventually periodic column, and a permanent
missing repeat at each of sites zero through three. -/
theorem aperiodic_control (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ j, 5≤j → x j=R j) ∧ AvoidsMask (evol x) 4 0 9 0 ∧
      (∀ i : Int, ¬∃ a p : Nat, 0<p ∧ ∀ t, a≤t → evol x (t+p) i=evol x t i) ∧
      ∀ L : Int, ∃ j, j<L ∧ x j=true := by
  let guesses := fun n : Nat => if n%2=0 then enumerated R (n/2) else boundedRow R (n/2)
  obtain ⟨x,tail,mask,escape⟩ := FourColumnForks.escape_list R
    (fun n t => evol (guesses n) t 0)
  have outside (n : Nat) : x≠guesses n := by
    intro same
    obtain ⟨t,_,_,ne⟩ := escape n
    exact ne (congrArg (fun u => evol u t 0) same)
  refine ⟨x,tail,mask,?_,?_⟩
  · rintro i ⟨a,p,pos,rep⟩
    obtain ⟨v,b,eq⟩ := described tail i a p pos rep
    obtain ⟨s,hs⟩ := position_onto i
    let n := pack s (pack a (pack p (pack v b)))
    apply outside (2*n)
    simpa [guesses,enumerated,n,unpair_pack,hs] using eq
  · intro L
    apply Classical.byContradiction
    intro no
    have white (q : Int) (hq : q<L) : x q=false := by
      cases e : x q
      · rfl
      · exact (no ⟨q,hq,e⟩).elim
    obtain ⟨n,eq⟩ := described_bounded tail L white
    apply outside (2*n+1)
    simpa [guesses,show (2*n+1)/2=n by omega] using eq

end FourColumnBoundary

end Ruliology.CellularAutomata.Rule30TemporalPairs
