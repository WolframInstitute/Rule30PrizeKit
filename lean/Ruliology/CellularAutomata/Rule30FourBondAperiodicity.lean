module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Four adjacent horizontal-`11` bond streams

For every stationary site in the genuine singleton, at least one of the next four horizontal
`11` bond streams is aperiodic. The bond is the temporal fall indicator of its right endpoint.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FourBondAperiodicity
open Ruliology.CellularAutomata Rule30Jen Rule30ZeroBoundary

def pack (bits : Nat → Bool) : Fin 32 :=
  let n := IntegerForm.natOfRow (fun j=>bits (j-1)) 5
  ⟨n,by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n:=5) (x:=n) (by omega)
    simp [n,IntegerForm.testBit_natOfRow,show ¬i<5 by omega] at hb⟩

theorem pack_bit (bits : Nat → Bool) (i : Nat) (within : i<5) :
    (pack bits).val.testBit i=bits i := by
  simp [pack,IntegerForm.testBit_natOfRow,within]

def shift (a : Fin 32) (l r : Bool) : Fin 32 :=
  ⟨((2*a.val+l.toNat) ^^^ (a.val ||| (a.val >>> 1) ||| (16*r.toNat)))%32,Nat.mod_lt _ (by decide)⟩

def obs (a : Fin 32) : Nat := a.val &&& (a.val >>> 1)
def agreesOnPair (a b : Fin 32) : Bool :=
  (a.val.testBit 1 == b.val.testBit 1) && (a.val.testBit 2 == b.val.testBit 2)

def rankData : Nat := 0x68000000000000000000000000000000000000000000000000000000000000000068000000000000000000000000000000000000000000000000000000000000000068010000000000000000000000000000000000000000000000000000000000000168000000000000000000000000000000000000000000000000000000000000000068000000000000000000000000000000000000000000000000000000000000000068010100000000000000000000000000000000000000000000000000000000000168010000000000000000000000000000000000000000000000000000000000010168000000000000000000000000000000000000000000000000000000000000000068000000000000000000000000000000050000000000000000000000000000000068000000000000000000000000000000030000000000000000000000000000000068010001010100000000000201010000010100016d740000000000000000000001680001010100000000000101010000010100690101000000000000000000000000680000000000000001000000000000000100000000000000000000000000010100680101000000000001690100000169000101010000000000000000000001010001680300000000006901010000010100010101000000000000000000000101000103680000000000030101000001010001010100000000000000000000000000000000680000000000000000000000000000000000000000000000000000000000000000680000000000000000000000000000000000000000000000000000000000000000680100000000000000000000000000000000000000000000000000000000000001680000000000000000000000000000000000000000000000000100000000000000680000000000000071000000000000000000000000000201000169030000000000680101000001010001737600000000000000000000010100690101000000000001680100000169000101010000000000000000000001010001010100000000000101680000690100010101000000000000000005000000000000000000000000000000680000000000000000000000000000000003000000000000000000000000000000680000000000000000000000000000000001010001010100000000000101690000680100010101000000000000000000000101006901010000000000016901000001680001010100000000000000000000000001000000000000007100000000000000680000000000000000000000000001690001010100000000000101010000010100680101000000000000000000006d0100010101000000000073010100000101000168090000000000000000000074010001010100000000007601010000010100010968

def rank (a b : Fin 32) : Nat := (rankData >>> (8*(a.val+32*b.val)))%256

def localOK (a b c d : Fin 32) : Bool :=
  (rank c d ≤ rank a b) &&
    (!(rank c d == rank a b) ||
      ((agreesOnPair a b == agreesOnPair c d) &&
        (agreesOnPair a b || ((a.val.testBit 1 == c.val.testBit 1) && (a.val.testBit 2 == c.val.testBit 2)))))

def controls : List (Bool×Bool) := [(false,false),(false,true),(true,false),(true,true)]

def check (a b : Fin 32) : Bool :=
  !(obs a == obs b) || controls.all fun lr =>
    controls.all fun LR =>
      let c := shift a lr.1 lr.2
      let d := shift b LR.1 LR.2
      !(obs c == obs d) || localOK a b c d

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem table : ∀ a b : Fin 32, check a b=true := by decide +kernel

theorem local_sound (a b : Fin 32) (l r L R : Bool)
    (h : obs a=obs b) (h' : obs (shift a l r)=obs (shift b L R)) :
    localOK a b (shift a l r) (shift b L R)=true := by
  have checkAB := table a b
  have all : controls.all (fun lr=>controls.all (fun LR=>
      !(obs (shift a lr.1 lr.2) == obs (shift b LR.1 LR.2)) ||
        localOK a b (shift a lr.1 lr.2) (shift b LR.1 LR.2)))=true := by
    simpa [check,h] using checkAB
  have hmem (a b : Bool) : (a,b) ∈ controls := by cases a <;> cases b <;> decide
  have raw := List.all_eq_true.mp (List.all_eq_true.mp all (l,r) (hmem l r)) (L,R) (hmem L R)
  simpa [h'] using raw

def row (x : Int) (t : Nat) : Fin 32 := pack fun i=>cell t (x+i)

theorem row_bit (x : Int) (t i : Nat) (small : i<5) :
    (row x t).val.testBit i=cell t (x+i) := pack_bit _ _ small

theorem row_shift (x : Int) (t : Nat) :
    row x (t+1)=shift (row x t) (cell t (x-1)) (cell t (x+5)) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  change (row x (t+1)).val.testBit i=
    (((2*(row x t).val+(cell t (x-1)).toNat) ^^^
    ((row x t).val ||| ((row x t).val >>> 1) ||| (16*(cell t (x+5)).toNat)))%2^5).testBit i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i<5
  · rw [row_bit _ _ _ hi]
    simp only [hi,decide_true,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    have edge : cell (t+1) (x+i)=rule (cell t (x+(i:Int)-1)) (cell t (x+i)) (cell t (x+(i:Int)+1)) := rfl
    rw [edge,row_bit _ _ _ hi]
    have high : 16*(cell t (x+5)).toNat=(cell t (x+5)).toNat<<<4 := by
      simp [Nat.shiftLeft_eq,Nat.mul_comm]
    rw [high,Nat.testBit_shiftLeft,show 1+i=i+1 by omega]
    have valid (b : Bool) : b.toNat<2 := by cases b <;> decide
    cases i with
    | zero =>
      rw [IntegerForm.testBit_two_mul_add_zero _ _ (valid _),row_bit _ _ 1 (by decide)]
      cases b : cell t (x-1) <;> simp [rule,b]
    | succ j =>
      rw [IntegerForm.testBit_two_mul_add_succ _ _ _ (valid _),row_bit _ _ j (by omega)]
      by_cases atEnd : j=3
      · subst j
        have off : ((row x t).val).testBit 5=false := Nat.testBit_lt_two_pow (row x t).isLt
        rw [show 3+1+1=5 by decide,off]
        cases b : cell t (x+5) <;> simp [rule,b,show x+4-1=x+3 by omega,show x+4+1=x+5 by omega]
      · have inner : j+1+1<5 := by omega
        rw [row_bit _ _ _ inner]
        simp [show ¬4≤j+1 by omega,rule,show x+((j:Int)+1)-1=x+j by omega,
          show x+((j:Int)+1)+1=x+j+2 by omega,show x+((j:Int)+1+1)=x+j+2 by omega]
  · have off : (row x (t+1)).val.testBit i=false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (row x (t+1)).isLt (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 5≤i))
    simp [hi,off]

def bond (x : Int) (t : Nat) : Bool := cell t x && cell t (x+1)

theorem temporal_fall (x : Int) (t : Nat) :
    bond x t=(cell t (x+1) && !cell (t+1) (x+1)) := by
  have h : cell (t+1) (x+1)=rule (cell t x) (cell t (x+1)) (cell t (x+2)) := by
    change rule (cell t (x+1-1)) (cell t (x+1)) (cell t (x+1+1))=_
    rw [show x+1-1=x by omega,show x+1+1=x+2 by omega]
  rw [bond,h]
  cases cell t x <;> cases cell t (x+1) <;> cases cell t (x+2) <;> decide

theorem obs_agree (x : Int) (t u : Nat)
    (agrees : ∀ j : Nat,j<4 → bond (x+j) t=bond (x+j) u) :
    obs (row x t)=obs (row x u) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [obs,Nat.testBit_and,Nat.testBit_shiftRight,show 1+j=j+1 by omega]
  by_cases small : j<4
  · rw [row_bit _ _ _ (by omega),row_bit _ _ _ (by omega),
      row_bit _ _ _ (by omega),row_bit _ _ _ (by omega)]
    simpa [bond,Int.add_assoc] using agrees j small
  · have off (v : Nat) : (row x v).val.testBit (j+1)=false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (row x v).isLt (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 5≤j+1))
    simp [off]

theorem common_four (f : Nat→Nat→Bool) (periodic : ∀ j,j<4→EventuallyPeriodic (f j)) :
    ∃ T P,0<P ∧ ∀ j,j<4 → ∀ t,T≤t → f j (t+P)=f j t := by
  have H : ∀ n,n≤4 → ∃ T P,0<P ∧ ∀ j,j<n → ∀ t,T≤t → f j (t+P)=f j t := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0,1,by decide,by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨T,P,pp,old⟩ := ih (by omega)
      obtain ⟨U,Q,pq,one⟩ := periodic n (by omega)
      refine ⟨max T U,Q*P,Nat.mul_pos pq pp,?_⟩
      intro j hj t late
      by_cases final : j=n
      · subst j
        rw [Nat.mul_comm Q]
        exact periodic_mul one P t (by omega)
      · exact periodic_mul (old j (by omega)) Q t (by omega)
  exact H 4 (by decide)

theorem tail_induct {p : Nat→Prop} {T : Nat} (first : p T)
    (hop : ∀ t,T≤t → p t → p (t+1)) : ∀ t,T≤t → p t := by
  have go : ∀ k,p (T+k) := by
    intro k
    induction k with
    | zero => exact first
    | succ n ih => exact hop (T+n) (by omega) ih
  intro t ht
  simpa only [show T+(t-T)=t by omega] using go (t-T)

theorem some_bond_aperiodic (x : Int) :
    ∃ j : Nat,j<4 ∧ ¬EventuallyPeriodic (bond (x+j)) := by
  apply Classical.byContradiction
  intro no
  have all : ∀ j : Nat,j<4 → EventuallyPeriodic (bond (x+j)) := by
    intro j hj
    apply Classical.byContradiction
    intro notP
    exact no ⟨j,hj,notP⟩
  obtain ⟨T,P,hP,period⟩ := common_four (fun j=>bond (x+j)) all
  let r (t : Nat) := rank (row x t) (row x (t+P))
  let m (t : Nat) := agreesOnPair (row x t) (row x (t+P))
  have ok (t : Nat) (late : T≤t) :
      localOK (row x t) (row x (t+P)) (row x (t+1)) (row x (t+1+P))=true := by
    have equal k (hk : T≤k) : obs (row x k)=obs (row x (k+P)) :=
      obs_agree x k (k+P) (fun j hj=>(period j hj k hk).symm)
    rw [show t+1+P=t+P+1 by omega,row_shift x t,row_shift x (t+P)]
    apply local_sound
    · exact equal t late
    · rw [←row_shift,←row_shift,show t+P+1=t+1+P by omega]
      exact equal (t+1) (by omega)
  have desc (t : Nat) (late : T≤t) : r (t+1)≤r t := by
    have h := ok t late
    simp only [localOK,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  obtain ⟨v,⟨S,hS,eS⟩,least⟩ := Rule30DrivenLeft.exists_least_nat
    (P:=fun v=>∃ t,T≤t ∧ r t=v) ⟨r T,T,Nat.le_refl _,rfl⟩
  have stable : ∀ t,S≤t → r t=v := by
    apply tail_induct (p:=fun t=>r t=v) (T:=S) eS
    intro t late equal
    have upper := desc t (by omega)
    by_cases e : r (t+1)=v
    · exact e
    · exact False.elim (least (r (t+1)) (by omega) ⟨t+1,by omega,rfl⟩)
  have retained (t : Nat) (late : S≤t) :
      m t=m (t+1) ∧ (m t=false →
        cell t (x+1)=cell (t+1) (x+1) ∧ cell t (x+2)=cell (t+1) (x+2)) := by
    have h := ok t (by omega)
    have e : r (t+1)=r t := (stable _ (by omega)).trans (stable _ late).symm
    unfold localOK at h
    change (decide (r (t+1)≤r t) &&
      (!(r (t+1)==r t) || ((m t==m (t+1)) && (m t ||
        (((row x t).val.testBit 1==(row x (t+1)).val.testBit 1) &&
         ((row x t).val.testBit 2==(row x (t+1)).val.testBit 2))))))=true at h
    simp only [e,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨h.2.1,fun off=>?_⟩
    have hb := h.2.2
    simp only [off,Bool.false_or,Bool.and_eq_true,beq_iff_eq,row_bit _ _ 1 (by decide),row_bit _ _ 2 (by decide)] at hb
    exact hb
  have tailMatch : ∀ t,S≤t → m t=m S := by
    apply tail_induct (p:=fun t=>m t=m S) (T:=S) rfl
    intro t late h
    exact (retained t late).1.symm.trans h
  apply not_adjacent (x+1)
  · cases h : m S
    · refine ⟨S,1,by decide,fun t late=>?_⟩
      exact ((retained t late).2 ((tailMatch t late).trans h)).1.symm
    · refine ⟨S,P,hP,fun t late=>?_⟩
      have ht := (tailMatch t late).trans h
      simp only [m,agreesOnPair,Bool.and_eq_true,beq_iff_eq,row_bit _ _ 1 (by decide),row_bit _ _ 2 (by decide)] at ht
      exact ht.1.symm
  · rw [show x+1+1=x+2 by omega]
    cases h : m S
    · refine ⟨S,1,by decide,fun t late=>?_⟩
      exact ((retained t late).2 ((tailMatch t late).trans h)).2.symm
    · refine ⟨S,P,hP,fun t late=>?_⟩
      have ht := (tailMatch t late).trans h
      simp only [m,agreesOnPair,Bool.and_eq_true,beq_iff_eq,row_bit _ _ 1 (by decide),row_bit _ _ 2 (by decide)] at ht
      exact ht.2.symm

end Ruliology.CellularAutomata.Rule30FourBondAperiodicity
