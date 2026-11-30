module

public import Ruliology.CellularAutomata.Rule30Certificates.FallParityBandsTails
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30Realization

/-! Event-aware rank certificates (`EventCert`). On an infinite path each component of the graph fixes a periodic
adjacent pair, loses an adjacent black pair, or loses one falling parity at the designated column, and on the
single seed each is impossible (`EventCert.excludes`). Adjacent black cells recur at every column (`late_black_pair`). -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FallParities

open Rule30FallResidues Rule30StripCertificates Rule30Jen

/-- Recurrent adjacent black cells, inherited from the falls of the eastern cell. -/
theorem late_black_pair (i : Int) (T : Nat) :
    ∃ t, T≤t ∧ cell t i=true ∧ cell t (i+1)=true := by
  have nonconstant : ¬ ∃ S b, ∀ t, S≤t → cell t (i+1)=b := by
    simpa only [Rule30Realization.evol_seed] using
      Rule30FiniteConfigs.no_column_eventually_constant (x:=Rule30Realization.seed) (lo:=0)
        rfl (fun p hp => by simp [Rule30Realization.seed]; omega) (i+1)
  have lateBlack : ∃ t, T≤t ∧ cell t (i+1)=true := by
    apply Classical.byContradiction
    intro no
    exact nonconstant ⟨T,false,fun t ht => by
      cases c : cell t (i+1)
      · rfl
      · exact (no ⟨t,ht,c⟩).elim⟩
  obtain ⟨t,ht,black⟩ := lateBlack
  apply Classical.byContradiction
  intro no
  have stays (n : Nat) : cell (t+n) (i+1)=true := by
    induction n with
    | zero => exact black
    | succ n ih =>
      have west : cell (t+n) i=false := by
        cases h : cell (t+n) i
        · rfl
        · exact (no ⟨_,by omega,h,ih⟩).elim
      rw [←Nat.add_assoc,cell]
      simp [rule,show i+1-1=i by omega,west,ih]
  exact nonconstant ⟨t,true,fun u hu => by simpa [Nat.add_sub_of_le hu] using stays (u-t)⟩

/-- The rank records use classes with a fixed periodic pair, a missing black pair,
or a missing falling parity at the designated site. -/
structure EventCert extends LagCert where
  middle : Nat
  reasons : Nat

def EventCert.tag (c : EventCert) (r : Nat) : Nat :=
  field c.reasons 7 (clOf c.rb c.cb r)

def EventCert.node (c : EventCert) (r s : Nat) : Bool :=
  let h := c.tag r
  if h=0 then nodeCond c.labels.length c.rb c.cb c.classes r s
  else if h≤32 then
    Nat.blt h c.labels.length && !(Nat.testBit s (h-1) && Nat.testBit s h)
  else Nat.blt c.middle c.labels.length && Nat.ble h 34

def EventCert.edge (c : EventCert) (p r s r' d : Nat) : Bool :=
  edgeCond c.rb c.cb c.classes r r' &&
    (!(Nat.beq (rkOf c.rb r') (rkOf c.rb r)) ||
      !(Nat.beq (c.tag r) (Nat.add p 33) && Nat.testBit s c.middle && !(Nat.testBit d c.middle)))

noncomputable def EventCert.check (c : EventCert) : Bool :=
  let w := c.labels.length
  let N := Nat.pow 2 w
  allBelow 2 fun p =>
    let a := field c.perms w p
    Nat.beq a (wordMask c.labels p) &&
      allBelow N fun s =>
        let r := recOf c.toLagCert (Nat.add (Nat.mul p N) s)
        c.node r s &&
          four w N s (fun d =>
            !(fitsRaw a s d) || c.edge p r s
              (recOf c.toLagCert (Nat.add (Nat.mul (Nat.mod (Nat.add p 1) 2) N) d)) d)

private theorem stable_record_class {rb cb classes N0 : Nat} {ρ : Nat → Nat}
    (edge : ∀ t, N0≤t → edgeCond rb cb classes (ρ t) (ρ (t+1)) = true) :
    ∃ N, N0≤N ∧ (∀ t, N≤t → clOf rb cb (ρ t)=clOf rb cb (ρ N)) ∧
      ∀ t, N≤t → rkOf rb (ρ (t+1))=rkOf rb (ρ t) := by
  have mono (t : Nat) (ht : N0≤t) : rkOf rb (ρ (t+1)) ≤ rkOf rb (ρ t) :=
    Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (edge t ht)).1
  obtain ⟨N,hN,same⟩ := antitone_eventually_const (fun t => rkOf rb (ρ t)) N0 mono
  have ranks (t : Nat) (ht : N≤t) :=
    (same (t+1) (by omega)).trans (same t ht).symm
  have one (t : Nat) (ht : N≤t) : clOf rb cb (ρ (t+1))=clOf rb cb (ρ t) := by
    have h := edge t (by omega)
    simp [edgeCond,ranks t ht,Bool.and_eq_true] at h
    exact h.1.2
  have all (k : Nat) : clOf rb cb (ρ (N+k))=clOf rb cb (ρ N) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [←Nat.add_assoc,one (N+k) (by omega),ih]
  exact ⟨N,hN,fun t ht => by simpa [Nat.add_sub_of_le ht] using all (t-N),ranks⟩

private theorem no_event_records {c : EventCert} {s : Nat} {i : Int} {ρ : Nat → Nat}
    (node : ∀ t, c.node (ρ t) (rowW c.labels.length (s+t) i)=true)
    (edge : ∀ t, c.edge (t%2) (ρ t) (rowW c.labels.length (s+t) i)
      (ρ (t+1)) (rowW c.labels.length (s+(t+1)) i)=true)
    (both : BothFalls (i+c.middle)) : False := by
  have oldEdge (t : Nat) :=
    (Bool.and_eq_true_iff.mp (edge t)).1
  obtain ⟨N,_,cls,ranks⟩ := stable_record_class (N0:=0) (fun t _ => oldEdge t)
  let h := c.tag (ρ N)
  have tag (t : Nat) (ht : N≤t) : c.tag (ρ t)=h := by unfold h EventCert.tag; rw [cls t ht]
  by_cases zero : h=0
  · apply no_physical_pair _ s i
    apply pairAny_of_records (N0:=N) (ρ:=ρ)
    · intro t ht
      simpa only [EventCert.node,tag t ht,zero,ite_true] using node t
    · exact fun t _ => oldEdge t
  by_cases small : h≤32
  · have forbid (t : Nat) (ht : N≤t) :
        h<c.labels.length ∧
        ((rowW c.labels.length (s+t) i).testBit (h-1) = false ∨
          (rowW c.labels.length (s+t) i).testBit h = false) := by
      simpa [EventCert.node,tag t ht,zero,small,Nat.blt_eq,Bool.and_eq_true] using node t
    have width := (forbid N (by omega)).1
    obtain ⟨u,hu,b1,b2⟩ := late_black_pair (i+(h-1 : Nat)) (s+N)
    have rel : i+↑(h-1) + 1 = i+↑h := by omega
    have e := (forbid (u-s) (by omega)).2
    rw [rowW_bit _ _ _ _ (by omega),rowW_bit _ _ _ _ width,
      Nat.add_sub_of_le (by omega : s≤u),b1,←rel,b2] at e
    simp at e
  have range : c.middle<c.labels.length ∧ h≤34 := by
    simpa [EventCert.node,tag N (by omega),zero,small,Nat.blt_eq,Nat.ble_eq,Bool.and_eq_true] using node N
  let absolute : Fin 2 := ⟨(s+(h-33))%2,by omega⟩
  have visit : Cofinal (i+c.middle) absolute := by
    have a := absolute.isLt
    rcases (show absolute.val=0 ∨ absolute.val=1 by omega) with k|k
    · have : absolute=(0 : Fin 2) := Fin.eq_of_val_eq k
      exact this ▸ both.1
    · have : absolute=(1 : Fin 2) := Fin.eq_of_val_eq k
      exact this ▸ both.2
  obtain ⟨u,hu,phase,hit⟩ := visit (s+N)
  let t := u-s
  have ht : N≤t := by dsimp [t]; omega
  have eq : s+t=u := by dsimp [t]; omega
  have eq1 : s+(t+1)=u+1 := by omega
  have parity : t%2+33=h := by
    change u%2=(s+(h-33))%2 at phase
    omega
  have z := (Bool.and_eq_true_iff.mp (edge t)).2
  have r1 := rowW_bit c.labels.length (s+t) i c.middle range.1
  have r2 := rowW_bit c.labels.length (s+(t+1)) i c.middle range.1
  rw [eq] at r1
  rw [eq1] at r2
  simp [ranks t ht,tag t ht,parity,eq,eq1,r1,r2,hit.1,hit.2] at z

/-- Translate an eventual absolute-time calendar to any sufficiently late
relative origin of the prescribed parity. -/
theorem word_edges {w : List Nat} {i : Int} {s : Nat}
    (late : ∀ j, j<w.length → ∀ t, Fall (i+j) (s+t) →
      w.getD j 0=2 ∨ w.getD j 0=t%2) (t : Nat) :
    Edge w.length (wordMask w (t%2)) (rowW w.length (s+t) i) (rowW w.length (s+(t+1)) i) := by
  refine ⟨physical_successor ..,(fits_iff _ _ _).mpr ?_⟩
  intro j on off
  by_cases hj : j<w.length
  · rw [rowW_bit _ _ _ _ hj] at on off
    rw [wordMask_bit,decide_eq_true_eq]
    exact ⟨hj,((late j hj t ⟨on,by simpa [Nat.add_assoc] using off⟩).symm)⟩
  · have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowW_lt w.length (s+t) i)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w.length≤j)))
    simp [z] at on

theorem align_tail {w : List Nat} (p : Fin 2) {i : Int}
    (labels : ∀ j, j<w.length → w.getD j 0≤2) (h : Tail i (spinWord p w)) :
    ∃ s, ∀ j, j<w.length → ∀ t, Fall (i+j) (s+t) →
      w.getD j 0=2 ∨ w.getD j 0=t%2 := by
  obtain ⟨T,ht⟩ := h
  let s := 2*T+p.val
  refine ⟨s,fun j hj t hit => ?_⟩
  have get : (spinWord p w).getD j 0 =
      if w.getD j 0=2 then 2 else (w.getD j 0+p.val)%2 := by
    simp [spinWord,spinNat,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
  have a := ht j (by simpa [spinWord,spinNat]) (s+t) (by dsimp [s]; omega) hit
  rw [get] at a
  by_cases free : w.getD j 0=2
  · exact Or.inl free
  · have small := labels j hj
    simp only [ite_eq_right free] at a
    right
    dsimp [s] at a
    omega

theorem EventCert.excludes {c : EventCert} (ok : c.check=true) (s : Nat) (i : Int)
    (late : ∀ j, j<c.labels.length → ∀ t, Fall (i+j) (s+t) →
      c.labels.getD j 0=2 ∨ c.labels.getD j 0=t%2)
    (both : BothFalls (i+c.middle)) : False := by
  unfold EventCert.check at ok
  let w := c.labels.length
  let x (t : Nat) := rowW w (s+t) i
  let ρ (t : Nat) := recOf c.toLagCert ((t%2)*2^w+x t)
  have conditions (t : Nat) : c.node (ρ t) (x t)=true ∧
      c.edge (t%2) (ρ t) (x t) (ρ (t+1)) (x (t+1))=true := by
    have step := word_edges late t
    have atp := allBelow_spec ok (Nat.mod_lt t (by decide : 0<2))
    rw [Bool.and_eq_true] at atp
    have atx := allBelow_spec atp.2 (rowW_lt w (s+t) i)
    rw [Bool.and_eq_true] at atx
    have next := four_spec atx.2 step.1
    try dsimp only at next
    rw [Nat.eq_of_beq_eq_true atp.1,fitsRaw_eq,step.2] at next
    have phase : (t%2+1)%2=(t+1)%2 := by omega
    exact ⟨atx.1,by simpa only [raw_add,raw_mul,raw_pow,raw_mod,phase,Bool.not_true,Bool.false_or] using next⟩
  exact no_event_records (fun t => (conditions t).1) (fun t => (conditions t).2) both

end Ruliology.CellularAutomata.Rule30FallParities
