module

public import Ruliology.CellularAutomata.Rule30Orbit.Annulus
public import Ruliology.CellularAutomata.Rule30Orbit.Cones
public import Ruliology.CellularAutomata.Rule30Orbit.Pairs
public import Ruliology.CellularAutomata.Rule30Orbit.Reserves
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Rule 30 orbit comparisons — Seams

Reconstruct adjacent data along a seam. Compare the resulting gaps and
cyclic roots with realizable ray patterns.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.GapWave
open Rule30Jen Rule30Prize Rule30CoincidentForks DoubleGate
set_option maxHeartbeats 3000000

def P (i : Int) := (12956286:Nat).testBit (i%28).toNat
def wave (t : Nat) (j : Int) := P (j-6*t)
private theorem cong {i j : Int} (h : i%28=j%28) : P i=P j := by unfold P;rw [h]

theorem evolution : IsR30 wave := by
  have test : ∀ i : Fin 28, P ((i.val:Int)-6)=rule (P (i.val-1 : Int))
      (P (i.val:Int)) (P (i.val+1:Int)) := by decide +kernel
  intro t p
  let i : Fin 28 := ⟨((p-6*t)%28).toNat,by omega⟩
  have e : (i.val:Int)=(p-6*t)%28 := by unfold i;simp;omega
  unfold wave
  rw [cong (i:=p-6*↑(t+1:Nat)) (j:=i.val-6) (by omega),test i]
  congr 1 <;> apply cong <;> omega

theorem period (t : Nat) (p : Int) : wave (t+14) p=wave t p := by
  apply cong;omega

theorem change : wave 0 0=false ∧ wave 1 0=true := by decide

theorem infinite (n : Nat) : wave 0 (-(28*(n:Int))-27)=true := by
  rw [wave,cong (j:=1) (by omega)];rfl

theorem zero (n : Nat) : Z wave (7*n) := by
  intro t _
  let i : Int := ↑(7*n:Nat)-t-6*t
  have w : i%28=0 ∨ i%28=7 ∨ i%28=14 ∨ i%28=21 := by unfold i;omega
  change P i=false
  unfold P
  rcases w with a|a|a|a <;> rw [a] <;> rfl

theorem sharp (n : Nat) : Z wave (7*n) ∧ Z wave (7*n+7) := by
  exact ⟨zero n,by simpa [Nat.mul_succ] using zero (n+1)⟩
end Ruliology.CellularAutomata.Rule30Orbit.GapWave

namespace Ruliology.CellularAutomata.Rule30Orbit.RayGap
open Rule30Jen Rule30Prize Rule30CoincidentForks DoubleGate
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 65536

abbrev Hist := Nat → Int → Bool
def D (u : Hist) (n t : Nat) (j : Int) := u t (n+j-t)
private theorem step {u : Hist} (h : IsR30 u) (n t : Nat) (j : Int) :
    D u n (t+1) j = rule (D u n t (j-2)) (D u n t (j-1)) (D u n t j) := by
  unfold D
  rw [h]
  congr 2 <;> omega

private theorem finite : ∀ a b c d e f s : Bool,
    let A := rule s false a
    let B := rule false a b
    let C := rule a b c
    let F := rule b c d
    let G := rule c d e
    let H := rule d e f
    let BB := rule false A B
    let CC := rule A B C
    let FF := rule B C F
    let GG := rule C F G
    let HH := rule F G H
    let FFF := rule BB CC FF
    let GGG := rule CC FF GG
    let HHH := rule FF GG HH
    b=BB →
      (d=false → F=false → FF=false → FFF=false → s=false) ∧
      (e=false → G=false → GG=false → GGG=false → s=b) ∧
      (f=false → H=false → HH=false → HHH=false → s=false) := by decide +kernel

private theorem drive {u : Hist} (h : IsR30 u) {n m t : Nat}
    (w : Z u n) (z : Z u m) (gap : n+4≤m ∧ m≤n+6) (l : t+3≤n)
    (same : D u n t 2=D u n (t+2) 2) :
    D u n t (-1) = if m=n+5 then D u n t 2 else false := by
  have q (i : Nat) (hi : i≤2) : D u n (t+i) 0 = false := by
    simpa [D] using w (t+i) (by omega)
  have far (i : Nat) (hi : i≤3) (j : Int) (hj : (m:Int)=n+j) :
      D u n (t+i) j=false := by unfold D;rw [←hj];exact z _ (by omega)
  have p := finite (D u n t 1) (D u n t 2) (D u n t 3) (D u n t 4)
    (D u n t 5) (D u n t 6) (D u n t (-1))
  have aux (j : Int) (hj : (m:Int)=n+j) :=
    And.intro (far 0 (by decide) j hj) (And.intro (far 1 (by decide) j hj)
      (And.intro (far 2 (by decide) j hj) (far 3 (by decide) j hj)))
  have eq := q 0 (by decide)
  change D u n t 0=false at eq
  have eq' := q 1 (by decide)
  rw [step h, show (2:Int)-2=0 by decide,eq',step h n t,step h n t, show (2:Int)-2=0 by decide, show (2:Int)-1-1=0 by decide,eq] at same
  by_cases g : m=n+5
  · rw [ite_eq_left g]
    obtain ⟨a,b,c,d⟩:=aux 5 (by omega)
    simp [step h,eq] at b c d
    exact (p same).2.1 a b c d
  rw [ite_eq_right g]
  by_cases f : m=n+4
  · obtain ⟨a,b,c,d⟩:=aux 4 (by omega)
    simp [step h,eq] at b c d
    simp [step h,eq] at eq'
    rw [eq'] at d
    exact (p same).1 a b c d
  obtain ⟨a,b,c,d⟩:=aux 6 (by omega)
  simp [step h,eq] at b c d
  exact (p same).2.2 a b c d

private theorem coast {u : Hist} (h : IsR30 u) {n m t : Nat}
    (w : Z u n) (z : Z u m) (gap : n+4≤m ∧ m≤n+6) (l : t+4≤n)
    (same : ∀ j, t≤j → j≤t+3 → D u n j 2=D u n t 2) :
    D u n t (-3)=false ∧ D u n t (-4)=false := by
  have e : D u n t (-1) = D u n (t+1) (-1) := by
    rw [drive h w z gap (by omega) (same _ (by omega) (by omega)).symm,
      drive h w z gap (by omega) ((same _ (by omega) (by omega)).trans
        (same _ (by omega) (by omega)).symm),same (t+1) (by omega) (by omega)]
  have eq (i : Nat) (hi : i≤2) : D u n (t+i) 0 = false := by
    simpa [D] using w (t+i) (by omega)
  have v (i : Nat) (hi : i≤1) : D u n (t+i) (-2)=D u n (t+i) (-1) := by
    have p := eq (i+1) (by omega)
    rw [←Nat.add_assoc,step h,eq i (by omega)] at p
    exact (by decide : ∀ a b, rule a b false=false → a=b) _ _ p
  have r := v 1 (by decide)
  rw [←e,step h] at r
  rw [step h] at e
  have v0 : D u n t (-2)=D u n t (-1) := v 0 (by decide)
  simp [v0] at r e
  exact (by decide : ∀ a b c, a=rule b a a → rule c b a=a → b=false ∧ c=false) _ _ _ e r

private theorem white {u : Hist} (h : IsR30 u) {n a b : Nat}
    (both : ∀ t, a≤t → t≤b → D u n t (-3)=false ∧ D u n t (-4)=false) :
    ∀ k t : Nat, a≤t → 2*t+k≤2*b+1 → D u n t (-3-(k:Int))=false := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k prev =>
    intro t lo hi
    by_cases e : k=0
    · subst k;exact (both t lo (by omega)).1
    by_cases f : k=1
    · subst k;exact (both t lo (by omega)).2
    have p:=prev (k-2) (by omega) (t+1) (by omega) (by omega)
    rw [step h,show (-3:Int)-↑(k-2:Nat)-2= -3-k by omega,
      show (-3:Int)-↑(k-2:Nat)-1= -3-↑(k-1:Nat) by omega,
      prev (k-1) (by omega) t lo (by omega),prev (k-2) (by omega) t lo (by omega)] at p
    simpa [rule] using p

theorem band {u : Hist} (h : IsR30 u) {n m p : Nat}
    (w : Z u n) (z : Z u m) (gap : n+4≤m ∧ m≤n+6) (big : 3*p+16≤n) :
    ∃ a, ∀ t, a≤t → t<a+p → u t 0=false := by
  have mono {i j : Nat} (ij : i≤j) (jn : j≤n) (e : D u n i 2=true) : D u n j 2=true := by
    induction ij with
    | refl => exact e
    | @step j _ ih =>
      have p : D u n j 0=false := by simpa [D] using w j (by omega)
      rw [step h,ih (by omega),show (2:Int)-2=0 by decide,p]
      exact (by decide : ∀ a,rule false a true=true) _
  let r := n-p-4
  have interval : ∃ a b, b+4≤n ∧ a+p+2≤n ∧ a+p+n≤2*b+4 ∧
      ∀ i j, a≤i → i≤j → j≤b+3 → D u n j 2=D u n i 2 := by
    cases q : D u n r 2 with
    | false =>
      refine ⟨0,r-3,by unfold r;omega,by omega,by unfold r;omega,?_⟩
      intro i j _ ij jl
      have h₀ (v : Nat) (vl : v≤j) : D u n v 2=false := by
        cases a:D u n v 2 with
        | false => rfl
        | true => have x:=mono (show v≤r by omega) (by unfold r;omega) a;rw [q] at x;contradiction
      rw [h₀ i ij,h₀ j (by omega)]
    | true =>
      refine ⟨r,n-4,by omega,by unfold r;omega,by unfold r;omega,?_⟩
      intro i j lo ij hi
      rw [mono lo (by omega) q,mono (show r≤j by omega) (by omega) q]
  obtain ⟨a,b,hi,hn,ab,v⟩:=interval
  refine ⟨a,?_⟩
  intro t lo up
  have q:=white h (n:=n) (a:=a) (b:=b) (fun j l r => coast h w z gap (by omega)
    (fun i il ir => v j i l il (by omega))) (n-t-3) t lo (by omega)
  unfold D at q
  rwa [show (n:Int)+(-3-↑(n-t-3:Nat))-t=0 by omega] at q

theorem spacing7 {T p x y z n m : Nat} (hp : 0 < p)
    (per : ∀ t, T ≤ t → center (t+p)=center t) (old : T ≤ x)
    (a : Fork (row x) (row y) n) (b : Fork (row x) (row z) m)
    (wide : 3*p+16 ≤ n) (lt : n<m) : n+7 ≤ m := by
  apply Classical.byContradiction
  intro small
  have hx : IsR30 (row x) := singleton_shift_isR30 x
  have low := spacing hp per old a b (by omega) lt
  obtain ⟨k,w⟩:=band hx (gate hx (singleton_shift_isR30 y) a)
    (gate hx (singleton_shift_isR30 z) b) ⟨low,by omega⟩ wide
  apply center_not_eventually_constant
  refine ⟨x+k,false,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i prev =>
    intro hi
    by_cases e : i<x+k+p
    · have q := w (i-x) (by omega) (by omega)
      unfold row at q
      rw [show x+(i-x)=i by omega] at q
      exact q
    have q := per (i-p) (by omega)
    rw [show i-p+p=i by omega] at q
    exact q.trans (prev (i-p) (by omega) (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.RayGap

namespace Ruliology.CellularAutomata.Rule30Orbit.RayRealize
open Rule30Jen Rule30Prize Rule30CoincidentForks DoubleGate Rule30Realization
set_option maxHeartbeats 2000000

theorem converse {u v : Nat → Int → Bool} (hu : IsR30 u) (hv : IsR30 v) (n : Nat)
    (ec : eastFirstDiff u v 0 n) (same : ∀ i, u i 0=v i 0) (w : Z u n) : Fork u v n := by
  have agree (j : Nat) (jl : 1≤j) (jh : j≤n) : u 0 (-(j:Int)) = v 0 (-(j:Int)) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      apply Classical.byContradiction
      intro diff
      have first : westFirstDiff u v 0 (j-1) := by
        refine ⟨fun i il ih' => ih i (by omega) il (by omega),?_⟩
        rwa [Nat.sub_add_cancel jl]
      exact west_before_east_impossible u v hu hv _ first
        (fun i il ih' => ec.1 i il (by omega)) (fun i _ => same i) (same _)
  refine ⟨⟨agree,?_⟩,ec,fun i _ => same i⟩
  intro eq0
  have ag (t j : Nat) (hj : j+t≤n+1) :
      u t (-(j:Int)) = v t (-(j:Int)) := by
    induction t generalizing j with
    | zero =>
      by_cases z : j=0
      · subst j;simpa using same 0
      by_cases one : j=n+1
      · subst j;exact eq0
      exact agree j (by omega) (by omega)
    | succ t ih =>
      by_cases z : j=0
      · subst j;simpa using same (t+1)
      rw [hu,hv,show -(j:Int)-1= -↑(j+1:Nat) by omega,
        show -(j:Int)+1= -↑(j-1:Nat) by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  have east : u n 1 ≠ v n 1 := by
    have f := (east_earliest_arrival_diff_iff u v hu hv n n (by omega) ec
      (fun i _ => same i)).mpr (fun i hi => by
        rw [Int.natCast_sub (by omega : i≤n)];exact w i (by omega))
    simpa using f
  have west : u n (-1)=v n (-1) := ag n 1 (by omega)
  have z : u n 0=false := by simpa using w n (by omega)
  have out := same (n+1)
  rw [hu,hv,show (0:Int)-1= -1 by omega,show (0:Int)+1=1 by omega,
    west,←same n,z] at out
  exact east ((by decide : ∀ a b c,rule a false b=rule a false c → b=c) _ _ _ out)

theorem iff {u : Nat → Int → Bool} (hu : IsR30 u) (n : Nat) :
    Z u n ↔ ∃ v, IsR30 v ∧ Fork u v n ∧ ∀ i, u i 0=v i 0 := by
  constructor
  · intro w
    let R (p : Int) := if p=↑(n+1:Nat) then !(u 0 p) else u 0 p
    let c (i : Nat) := u i 0
    let v := evol (conf R c)
    have hv : IsR30 v := fun _ _ => rfl
    have ec : eastFirstDiff u v 0 n := by
      constructor
      · intro j jl jh
        change _ = conf R c _
        rw [(realize R c).1 _ (by omega)]
        simp [R];omega
      · change _ ≠ conf R c _
        rw [(realize R c).1 _ (by omega)]
        simp [R]
    have same : ∀ i, u i 0=v i 0 := fun i => ((realize R c).2 i).symm
    exact ⟨v,hv,converse hu hv n ec same w,same⟩
  · rintro ⟨v,hv,f,_⟩;exact gate hu hv f


theorem sharp (k : Nat) :
    ∃ v w, IsR30 v ∧ IsR30 w ∧ Fork GapWave.wave v (7*k) ∧
      Fork GapWave.wave w (7*k+7) ∧
      ∀ t, GapWave.wave t 0 = v t 0 ∧ GapWave.wave t 0 = w t 0 := by
  obtain ⟨v,hv,fv,cv⟩ := (iff GapWave.evolution _).mp (GapWave.sharp k).1
  obtain ⟨w,hw,fw,cw⟩ := (iff GapWave.evolution _).mp (GapWave.sharp k).2
  exact ⟨v,w,hv,hw,fv,fw,fun t => ⟨cv t,cw t⟩⟩

end Ruliology.CellularAutomata.Rule30Orbit.RayRealize

namespace Ruliology.CellularAutomata.Rule30Orbit.CarrySeam
open Rule30Jen Rule30Prize EastCode Stock WestTree Coupling Grow
set_option maxHeartbeats 2000000

/-- A pair of rows has a strong disagreement at j if each of the three
positions is missing at least one black, and at least two bits differ. -/
def Scar (x y j : Nat) :=
  (∀ i, j≤i → i≤j+2 → ¬(actual x i=true ∧ actual y i=true)) ∧
  (∀ i l, j≤i → i<l → l≤j+2 → actual x i≠actual y i ∨ actual x l≠actual y l)

private theorem span {x y a b : Nat} (ne : actual x a≠actual y a)
    (eq : ∀ i, a≤i → i<b → actual (x+1) (i+1)=actual (y+1) (i+1)) :
    ∀ j, a≤j → j+2≤b → Scar x y j := by
  have step (i : Nat) (lo : a≤i) (hi : i<b) :
      rule (actual x i) (actual x (i+1)) (actual x (i+2)) =
      rule (actual y i) (actual y (i+1)) (actual y (i+2)) := by
    rw [←actual_law,←actual_law];exact eq i lo hi
  have path (i : Nat) (lo : a≤i) (hi : i≤b) :
      ¬(actual x i=true ∧ actual y i=true) ∧
      (actual x i≠actual y i ∨ actual x (i+1)≠actual y (i+1)) := by
    induction i with
    | zero =>
      have := show a=0 by omega
      subst a
      exact ⟨fun z => ne (z.1.trans z.2.symm),.inl ne⟩
    | succ i ih =>
      by_cases z : a=i+1
      · subst a
        exact ⟨fun z => ne (z.1.trans z.2.symm),.inl ne⟩
      have t := (ih (by omega) (by omega)).2
      exact (by decide : ∀ a b c d e f : Bool,
        rule a b c=rule d e f → (a≠d ∨ b≠e) →
        ¬(b=true ∧ e=true) ∧ (b≠e ∨ c≠f)) _ _ _ _ _ _ (step i (by omega) (by omega)) t
  intro j lo hi
  refine ⟨fun i l h => (path i (by omega) (by omega)).1,?_⟩
  intro i l h m u
  by_cases e : l=i+1
  · subst l
    exact (path i (by omega) (by omega)).2
  rw [show l=i+2 by omega]
  exact (by decide : ∀ a b c d e f g h : Bool,
    rule a b c=rule e f g → rule b c d=rule f g h →
    (a≠e ∨ b≠f) → (a≠e ∨ c≠g)) _ _ _ _ _ _ _ _ (step i (by omega) (by omega))
      (step (i+1) (by omega) (by omega)) (path i (by omega) (by omega)).2

/-- Matching at the end of a finite strip with mismatched omitted pair.
Offsets and widths throughout the backward walk are fixed in advance. -/
def Match (h w x y k : Nat) :=
  ∀ i, k<i+h → i≤4+k*w → actual (x+k) i=actual (y+k) i

/-- Failure of a one-step pullback creates a whole strip of scars. -/
theorem strip {x y h w k : Nat} (yes : Match h w x y (k+1)) (no : ¬Match h w x y k) :
    ∀ j, 4+k*w≤j → j+2≤4+(k+1)*w → Scar (x+k) (y+k) j := by
  unfold Match at no
  obtain ⟨a,z⟩ := Classical.not_forall.mp no
  have l : k<a+h := Classical.byContradiction (fun q => z (fun v => (q v).elim))
  have u : a≤4+k*w := Classical.byContradiction (fun q => z (fun _ v => (q v).elim))
  have d : actual (x+k) a≠actual (y+k) a := fun e => z (fun _ _ => e)
  intro j b e
  apply span (b:=4+(k+1)*w) d _ _ (by omega) e
  intro i m v
  rw [Nat.add_assoc x k,Nat.add_assoc y k]
  exact yes _ (by omega) (by omega)

theorem restore {T h w x y : Nat} (p : 0<h) (q : Regular h T)
    (lx : T≤x) (ly : T≤y) (good : ∀ k, k≤h → Match h w x y k) :
    Read (x+(h+2)) (y+(h+2)) 2 := by
  have clock (n : Nat) : center (x+n)=center (y+n) := by
    have cp (t : Nat) (l : T≤t) : center (t+n)=center (t+n%h) :=
      aligned q (x:=t+n) (y:=t+n%h) (by omega) (by omega)
        (Nat.add_mod_mod t n h).symm rfl 0
    have g := good (n%h) (Nat.le_of_lt (Nat.mod_lt n p)) 0
      (by have := Nat.mod_lt n p;omega) (by omega)
    exact (cp x lx).trans (g.trans (cp y ly).symm)
  have prev (i : Nat) (m : i≤4) : actual (x+h) i=actual (y+h) i := by
    cases i with
    | zero => exact clock h
    | succ i => exact good _ (Nat.le_refl h) _ (by omega) (by omega)
  have next (i : Nat) (m : i≤3) : actual (x+(h+1)) i=actual (y+(h+1)) i := by
    cases i with
    | zero => exact clock (h+1)
    | succ i =>
      rw [←Nat.add_assoc x h,←Nat.add_assoc y h,actual_law,actual_law,
        prev _ (by omega),prev _ (by omega),prev _ (by omega)]
  intro i l
  change actual (x+(h+1+1)) (i+1)=actual (y+(h+1+1)) (i+1)
  rw [←Nat.add_assoc x (h+1),←Nat.add_assoc y (h+1),actual_law,actual_law,
    next _ (by omega),next _ (by omega),next _ (by omega)]

/-- A hypothetical period implies a sparse-coincidence obstruction
somewhere in the preceding h+2 rows whenever the omitted pair differs. -/
theorem obstruction {T h w x y : Nat} (p : 0<h) (q : Regular h T)
    (lx : T≤x) (ly : T≤y)
    (s : Annulus.Rim (x+(h+2)) (y+(h+2)) 2 (4+(h+2)*w))
    (d : ¬Read (x+(h+2)) (y+(h+2)) 2) :
    ∃ k, k<h+2 ∧ ∀ j, 4+k*w≤j → j+2≤4+(k+1)*w → Scar (x+k) (y+k) j := by
  apply Classical.byContradiction
  intro no
  have walk (n : Nat) : ∀ k, n+k=h+2 → Match h w x y k := by
    induction n with
    | zero =>
      intro k e
      rw [show k=h+2 by omega]
      exact fun i l m => s i (by omega) m
    | succ n ih =>
      intro k e
      exact Classical.byContradiction (fun z => no ⟨k,by omega,strip (ih (k+1) (by omega)) z⟩)
  exact d (restore (w:=w) p q lx ly (fun k m => walk (h+2-k) k (by omega)))

end Ruliology.CellularAutomata.Rule30Orbit.CarrySeam

namespace Ruliology.CellularAutomata.Rule30Orbit.CyclicRoots
open Rule30Jen Rule30Prize EastCode WestTree LocalEvent Grow Basin Coupling ForkSuffix
open PreimageTree ConePin
set_option maxHeartbeats 4000000

-- Window encoding and wrap lemmas adapted from PreimageTree with aligned sampling.
private def encode (u : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * encode u n + (u n).toNat

private theorem below (u : Nat → Bool) (n : Nat) : encode u n<2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,Nat.pow_succ]
    cases u n <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem recover {u v : Nat → Bool} {n : Nat} (e : encode u n=encode v n) :
    ∀ i, i<n → u i=v i := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    rw [encode,encode] at e
    have q : encode u n=encode v n ∧ u n=v n := by
      cases a : u n <;> cases b : v n <;>
        simp only [a,b,Bool.toNat_false,Bool.toNat_true] at e <;>
        constructor <;> first | rfl | omega
    intro i hi
    by_cases z : i=n
    · rw [z,q.2]
    exact ih q.1 i (by omega)

private theorem duplicate (f : Nat → Nat) (h N L : Nat) (p : 0<h) :
    ∃ a b, a<b ∧ b≤cap h N ∧ Dup f h N (a*L) (b*L) := by
  let bits := fun k z : Nat => actual (f (z/(2*h)+1)) (k*L+z%(2*h)+1)
  let code := fun k => encode (bits k) ((2*h)*(2*N-1))
  have hp : 0<2*h := by omega
  have coll : ∃ a b, a<b ∧ b≤cap h N ∧ code a=code b := by
    apply Classical.byContradiction
    intro no
    have u := Rule30LeftUnbounded.pigeonhole (cap h N) (cap h N+1) code
      (fun i _ => below (bits i) _) (by
        intro i j li lj e
        rcases Nat.lt_trichotomy i j with a|a|a
        · exact False.elim (no ⟨i,j,a,by omega,e⟩)
        · exact a
        exact False.elim (no ⟨j,i,a,by omega,e.symm⟩))
    omega
  obtain ⟨a,b,lt,l,e⟩ := coll
  refine ⟨a,b,lt,l,?_⟩
  intro i pi hi j hj
  have v := Nat.mul_le_mul_left (2*h) (show i-1+1≤2*N-1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at v
  have r := recover (u:=bits a) (v:=bits b) (n:=(2*h)*(2*N-1)) e
    (2*h*(i-1)+j) (by omega)
  unfold bits at r
  rwa [Nat.mul_add_div hp,Nat.mul_add_mod,Nat.div_eq_of_lt hj,
       Nat.mod_eq_of_lt hj,Nat.add_zero,Nat.sub_add_cancel pi] at r

private theorem wraps {f : Nat → Nat} {h N a P : Nat} (p : 0<P)
    (d : Dup f h N a (a+P)) {i : Nat} (pi : 0<i) (hi : i<2*N)
    (j : Nat) (l : j<P+2*h) : cyclic (f i) a P j=actual (f i) (a+j+1) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases z : j<P
    · unfold cyclic;rw [Nat.mod_eq_of_lt z]
    have eq : cyclic (f i) a P j=cyclic (f i) a P (j-P) := by
      unfold cyclic
      rw [show j%P=(j-P)%P by
        exact (congrArg (fun z => z%P) (show j=j-P+P by omega)).trans (Nat.add_mod_right _ _)]
    rw [eq,ih (j-P) (by omega) (by omega),d i pi hi (j-P) (by omega),
        show a+P+(j-P)+1=a+j+1 by omega]

private theorem cone {f : Nat → Nat} {h N a P : Nat} (p : 0<P)
    (d : Dup f h N a (a+P)) {i : Nat} (pi : 0<i) (hi : i<2*N)
    (t j : Nat) (l : j+2*t<P+2*h) :
    tick (cyclic (f i) a P) t j = actual (f i+t) (a+j+t+1) := by
  induction t generalizing j with
  | zero => exact wraps p d pi hi j l
  | succ t ih =>
    rw [tick,Nat.add_succ (f i),actual_law,ih j (by omega),ih (j+1) (by omega),
      ih (j+2) (by omega),show a+(j+1)+t+1=a+j+(t+1)+1 by omega,
      show a+(j+2)+t+1=a+j+(t+1)+2 by omega,show a+j+t+1=a+j+(t+1) by omega]

private theorem reduce (x a P t j : Nat) :
    tick (cyclic x a P) t (j%P)=tick (cyclic x a P) t j := by
  induction t generalizing j with
  | zero => simp only [tick,cyclic,Nat.mod_mod]
  | succ t ih =>
    have e (k : Nat) : tick (cyclic x a P) t (j%P+k)=tick (cyclic x a P) t (j+k) := by
      rw [←ih (j%P+k),Nat.mod_add_mod,ih (j+k)]
    rw [tick,tick,ih j,e 1,e 2]

private theorem edge {f : Nat → Nat} {h N a P K : Nat} (p : 0<P)
    (lim : a+P≤K) (d : Dup f h N a (a+P)) {i m : Nat}
    (pi : 0<i) (hi : i<2*N) (pm : 0<m) (hm : m<2*N)
    (e : East (f i) (f m+h) (K+h)) :
    Link h (cyclic (f m) a P) (cyclic (f i) a P) := by
  intro j
  have small := Nat.mod_lt j p
  have eq : cyclic (f i) a P (j+h)=cyclic (f i) a P (j%P+h) := by
    unfold cyclic;rw [Nat.mod_add_mod]
  rw [eq,←reduce (f m) a P h j,cone p d pm hm h (j%P) (by omega),
    wraps p d pi hi (j%P+h) (by omega),←Nat.add_assoc]
  exact (e (a+j%P+h) (by omega)).symm

private theorem close {h N L a P : Nat} (p : 0<P) (s : 0<L)
    {f : Nat → Nat} (r : Film h (cap h N * L) N f)
    (m : a+P≤cap h N) (u : Dup f h N (a*L) ((a+P)*L)) :
    Tree h N (P*L) (fun i => cyclic (f i) (a*L) (P*L)) := by
  have pp := Nat.mul_pos p s
  rw [Nat.add_mul] at u
  have lim := Nat.mul_le_mul_right L m
  rw [Nat.add_mul] at lim
  refine ⟨fun i k => ?_,?_⟩
  · simp only [cyclic,Nat.add_mod_right]
  intro i pi hi
  obtain ⟨e,g,_,w⟩ := r.2.2 i pi hi
  refine ⟨edge pp lim u pi (by omega) (by omega) (by omega) e,
    edge pp lim u pi (by omega) (by omega) (by omega) g,?_⟩
  intro k bad
  have small := Nat.mod_lt k pp
  apply w (a*L+k%(P*L)) (by omega)
  intro z lz hz
  let j := z-(a*L+k%(P*L))
  have lj : j<2*h := by unfold j;omega
  have q := bad j lj
  have eq (t : Nat) : cyclic t (a*L) (P*L) (k+j)=cyclic t (a*L) (P*L) (k%(P*L)+j) := by
    unfold cyclic;rw [Nat.mod_add_mod]
  change cyclic (f (2*i)) (a*L) (P*L) (k+j)=cyclic (f (2*i+1)) (a*L) (P*L) (k+j) at q
  rwa [eq,eq,wraps pp u (by omega : 0<2*i) (by omega) _ (by omega),
    wraps pp u (by omega : 0<2*i+1) (by omega) _ (by omega),
    show a*L+(k%(P*L)+j)=z by unfold j;omega] at q

/-- Choose one acceptable block among any sufficiently many different words. -/
def Large (L B : Nat) (Accept : Bits → Prop) :=
  ∀ w : Nat → Bits, (∀ i j, i<B → j<B → (∀ k, k<L → w i k=w j k) → i=j) →
    ∃ i, i<B ∧ Accept (w i)

def Local (L : Nat) (Accept : Bits → Prop) :=
  ∀ w v, (∀ i, i<L → w i=v i) → Accept w → Accept v

private theorem pack {L B : Nat} {Accept : Bits → Prop}
    (rich : Loads L B) (valid : Large L B Accept) (loc : Local L Accept)
    (M n : Nat) :
    ∃ x, Often (fun t => Outer t x n (M*L)) ∧
      ∀ i, i<M → Accept (block x (n+i*L)) := by
  induction M generalizing n with
  | zero => exact ⟨0,fun A => ⟨A,by omega,fun j u v => by omega⟩,by intros;omega⟩
  | succ M ih =>
    obtain ⟨x,a,c⟩ := ih (n+L)
    obtain ⟨g,v,d⟩ := displaced rich a
    obtain ⟨i,b,h⟩ := valid (fun j => block (g j) n) (by
      intro i j hi hj e
      apply d _ _ hi hj
      intro k l z
      have := e (k-n) (by omega)
      unfold block at this
      rwa [show n+(k-n)=k by omega] at this)
    obtain ⟨y,_,e,f⟩ := v i b 0
    refine ⟨y,?_,?_⟩
    · intro A
      obtain ⟨t,l,p,q⟩ := v i b A
      refine ⟨t,l,?_⟩
      rw [Nat.succ_mul]
      intro k kl ku
      by_cases r : k<n+L
      · exact (q k kl r).trans (f k kl r).symm
      exact (p k (by omega) (by omega)).trans (e k (by omega) (by omega)).symm
    intro j z
    cases j with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact loc _ _ (fun j l => (f (n+j) (by omega) (by omega)).symm) h
    | succ j =>
      rw [Nat.succ_mul,show n+(j*L+L)=n+L+j*L by omega]
      have r := Nat.mul_le_mul_right L (show j+1≤M by omega)
      rw [Nat.succ_mul] at r
      exact loc _ _ (fun k l => (e (n+L+j*L+k) (by omega) (by omega)).symm) (c j (by omega))

/-- Periodicity with no full-future pin forces cyclic inverse trees with
arbitrary prescribed large sets of blocks on the root. Every aligned
block on the ring satisfies the test, at a common finite period. -/
theorem abundant {T h d N : Nat} (p : 0<h) (q : Regular h T) (u : Unpinned)
    (hd : 0<d) (n : 0<N) {Accept : Bits → Prop}
    (valid : Large (d*h) (2^d) Accept) (loc : Local (d*h) Accept) :
    ∃ P g, 0<P ∧ P≤cap h N ∧ Tree h N (P*(d*h)) g ∧
      ∀ j, j<P → Accept (fun k => g 1 (j*(d*h)+k)) := by
  let L := d*h
  let M := cap h N
  have pl : 0<L := Nat.mul_pos hd p
  have rich : Loads L (2^d) := fun x s o => growth p q u d s x o
  obtain ⟨x,e,v⟩ := pack rich valid loc M 0
  obtain ⟨y,a,b⟩ := refine_box e (M*L+h)
  have r : Rec y (M*L+h) := by
    intro A
    obtain ⟨w,l,_,f,_⟩ := b A
    exact ⟨w,l,f⟩
  obtain ⟨f,m,z⟩ := returns (K:=M*L) p q u r N n
  obtain ⟨i,j,ij,l,t⟩ := duplicate f h N L p
  let P := j-i
  have ep : i+P=j := by unfold P;omega
  rw [←ep] at t
  have hp : 0<P := by omega
  refine ⟨P,_,hp,by omega,close hp pl z (by omega) t,?_⟩
  intro s hs
  have il := Nat.mul_le_mul_right L (show s+1≤P by omega)
  rw [Nat.succ_mul] at il
  have jl := Nat.mul_le_mul_right L (show i+s+1≤M by unfold M;omega)
  rw [Nat.succ_mul,Nat.add_mul] at jl
  apply loc _ _ _ (v (i+s) (by unfold M;omega))
  intro k hk
  change actual x (0+(i+s)*L+k+1)=cyclic (f 1) (i*L) (P*L) (s*L+k)
  rw [cyclic,m,Nat.mod_eq_of_lt (by omega : s*L+k<P*L),
    Nat.zero_add,Nat.add_mul,Nat.add_assoc (i*L) (s*L) k]
  exact (a (i*L+(s*L+k)) (by omega) (by omega)).symm

def InRoot (h N L : Nat) (w : Bits) :=
  ∃ P g, 0<P ∧ P≤cap h N ∧ Tree h N (P*L) g ∧ ∀ i, i<L → w i=g 1 i

/-- A spatial word count on bounded-period inverse-tree roots, not on
ordinary finite widths of single-seed rows. The ring may vary by word. -/
theorem count {T h d N : Nat} (p : 0<h) (q : Regular h T) (u : Unpinned)
    (hd : 0<d) (n : 0<N) :
    ∃ w : Nat → Bits,
      (∀ i j, i<2^d → j<2^d → (∀ k, k<d*h → w i k=w j k) → i=j) ∧
      ∀ i, i<2^d → InRoot h N (d*h) (w i) := by
  apply Classical.byContradiction
  intro no
  have valid : Large (d*h) (2^d) (fun w => ¬InRoot h N (d*h) w) := by
    intro w e
    apply Classical.byContradiction
    intro z
    exact no ⟨w,e,fun i hi => Classical.byContradiction (fun v => z ⟨i,hi,v⟩)⟩
  have loc : Local (d*h) (fun w => ¬InRoot h N (d*h) w) := by
    rintro w v e f ⟨P,g,r,s,t,a⟩
    exact f ⟨P,g,r,s,t,fun i l => (e i l).trans (a i l)⟩
  obtain ⟨P,g,r,s,t,a⟩ := abundant p q u hd n valid loc
  exact a 0 r ⟨P,g,r,s,t,fun i _ => by simp⟩

/-- To force a recurrent prefix determining all center futures, it
suffices that the cyclic trees exist but have too few possible roots. -/
theorem pin_of_few {T h d N : Nat} (p : 0<h) (q : Regular h T)
    (hd : 0<d) (n : 0<N)
    (few : Large (d*h) (2^d) (fun w => ¬InRoot h N (d*h) w)) :
    ∃ x k A, Rec x k ∧ ∀ a b, A≤a → A≤b → East x a k → East x b k → Same a b := by
  apply Classical.byContradiction
  intro no
  have u : Unpinned := by
    intro x k r L
    apply Classical.byContradiction
    intro z
    exact no ⟨x,k,L,r,fun a b l m j e => Classical.byContradiction
      (fun v => z ⟨a,b,l,m,j,e,v⟩)⟩
  obtain ⟨w,b,f⟩ := count p q u hd n
  obtain ⟨i,v,e⟩ := few w b
  exact e (f i v)

end Ruliology.CellularAutomata.Rule30Orbit.CyclicRoots

namespace Ruliology.CellularAutomata.Rule30Orbit.CarrySeam
open Rule30Jen Rule30Prize EastCode Stock WestTree Coupling Grow
set_option maxHeartbeats 2000000

private def ok (h x y k b : Nat) :=
  ∀ i, k<i+h → i≤4+b+k → actual (x+k) i=actual (y+k) i

private theorem max_bad (P : Nat → Prop) (n : Nat) (a : ∃ i, i<n ∧ P i) :
    ∃ k, k<n ∧ P k ∧ ∀ i, i<n → P i → i≤k := by
  induction n with
  | zero => obtain ⟨i,l,_⟩ := a; omega
  | succ n ih =>
    by_cases u : P n
    · exact ⟨n,by omega,u,fun i l _ => by omega⟩
    obtain ⟨i,l,z⟩ := a
    obtain ⟨k,b,d,g⟩ := ih ⟨i,by have : i≠n := fun e => u (e ▸ z);omega,z⟩
    exact ⟨k,by omega,d,fun t h v => g t (by have : t≠n := fun e => u (e ▸ v);omega) v⟩

private theorem absent {x y h k b c : Nat}
    (yes : ok h x y (k+1) c) (no : ¬ok h x y k b)
    (a m : Nat) (l : 4+b≤a) (u : a+3*m+3≤4+c) :
    ¬Mark (x+(k+1)) (a+(k+1)) m := by
  intro mark
  have z (i : Nat) (g : a+k+1<i) (v : i≤4+c+(k+1)) :
      actual (x+(k+1)) i=actual (y+(k+1)) i := yes _ (by omega) v
  have mark' : Mark (y+(k+1)) (a+(k+1)) m :=
    ⟨(z _ (by omega) (by omega)).symm.trans mark.1,fun j q =>
      (z _ (by omega) (by omega)).symm.trans (mark.2.1 j q),
      (z _ (by omega) (by omega)).symm.trans mark.2.2⟩
  rw [←Nat.add_assoc x k] at mark
  rw [←Nat.add_assoc y k] at mark'
  apply no
  intro i r p
  have walk (d : Nat) : ∀ j, k<j+h → j+d=a+(k+1) →
      actual (x+k) j=actual (y+k) j := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j lo e
      by_cases c : j=a+(k+1)
      · rw [c,Stock.black mark,Stock.black mark']
      have t := yes (j+1) (by omega) (by omega)
      rw [←Nat.add_assoc x k,←Nat.add_assoc y k,actual_law,actual_law,
        ih (d-1) (by omega) (j+1) (by omega) (by omega)] at t
      by_cases last : j+1=a+(k+1)
      · rw [last,Stock.black mark'] at t
        exact (by decide : ∀ a b c d : Bool, rule a true b=rule c true d → a=c) _ _ _ _ t
      rw [ih (d-2) (by omega) (j+2) (by omega) (by omega)] at t
      exact (by decide : ∀ a b c d : Bool, rule a b c=rule d b c → a=d) _ _ _ _ t
  exact walk (a+(k+1)-i) i r (by omega)

/-- The phase f i is the last row where the two visits differ inside
radius 4+i*w+f i to the right of the protected diagonal. The chosen
terminal block begins at site 5+i*w+f i+1 and reads a left-permutive
function of initial sites starting at exactly 5+i*w. -/
theorem pathShift {T h N w x y : Nat} (p : 0<h) (q : Regular h T)
    (lx : T≤x) (ly : T≤y)
    (s : Annulus.Rim (x+(h+2)) (y+(h+2)) 2 (4+N*w+(h+2)))
    (d : ¬Read (x+(h+2)) (y+(h+2)) 2) :
    ∃ f : Nat → Nat, (∀ i, i≤N → f i<h+2) ∧
      (∀ i j, i≤j → j≤N → f i≤f j) ∧
      ∀ i, i<N → f i=f (i+1) → ∀ a m, 4+i*w≤a → a+3*m+3≤4+(i+1)*w →
        ¬Mark (x+(f i+1)) (a+(f i+1)) m := by
  have base (i : Nat) : ∃ k, k<h+2 ∧ ¬ok h x y k (i*w) := by
    apply Classical.byContradiction
    intro no
    apply d
    apply restore (w:=0) p q lx ly
    intro k v j l u
    rw [Nat.mul_zero] at u
    have t : ok h x y k (i*w) :=
      Classical.byContradiction (fun bad => no ⟨k,by omega,bad⟩)
    exact t j l (by omega)
  let e (i : Nat) := max_bad (fun k => ¬ok h x y k (i*w)) (h+2) (base i)
  let f (i : Nat) := Classical.choose (e i)
  have hit (i : Nat) : f i<h+2 ∧ ¬ok h x y (f i) (i*w) ∧
      ∀ k, k<h+2 → ¬ok h x y k (i*w) → k≤f i := Classical.choose_spec (e i)
  refine ⟨f,fun i _ => (hit i).1,?_,?_⟩
  · intro i j l _
    apply (hit j).2.2 _ (hit i).1
    intro v
    have z := Nat.mul_le_mul_right w l
    exact (hit i).2.1 (fun a b c => v a b (by omega))
  intro i u eq
  apply absent _ (hit i).2.1
  have ht := (hit i).1
  by_cases last : f i+1=h+2
  · rw [last]
    have z : (i+1)*w ≤ N*w := Nat.mul_le_mul_right w u
    exact fun j l e => s _ (by omega) (by omega)
  exact Classical.byContradiction (fun bad => by
    have z := (hit (i+1)).2.2 (f i+1) (by omega) bad
    omega)

end Ruliology.CellularAutomata.Rule30Orbit.CarrySeam
