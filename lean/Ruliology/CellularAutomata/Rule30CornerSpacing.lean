module

public import Ruliology.CellularAutomata.Rule30NineTenthsRing

/-! Finite-window rigidity and spatial separation at the upper density corner.
Uses the nonnegative losses of `Rule30SourceDensityRegion` and the period-155 film of
`Rule30NineTenthsRing`. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CornerSpacing

open Rule30Jen Rule30SourceDensityRegion
open Rule30DensityEscape Rule30NineTenthsRing

def cost (u : History) (j : Int) (t : Nat) :=
  loss true (band u j t) (band u j (t+1))

def deficit (u : History) (j : Int) (n : Nat) : Int :=
  6*(n:Int) + 3*ends u j 0 n - 8*black u j 0 n

/-- `Rule30NineTenthsRing`'s four two-sided pruning rounds, now used on a finite interval. -/
private def alive (n : Nat) (x : W) : Bool :=
  (#[18446744073709551615,9946906258802117130,9946906224442376706,
    9946906224408822272,723534187554046464].getD n 0).testBit x.val

private def clock (x : W) : Nat := match x.val with
  | 39 => 0 | 57 => 1 | 15 => 2 | 17 | 49 => 3 | 27 | 59 => 4
  | 9 | 41 => 5 | 31 | 47 => 6 | 33 => 7 | 51 => 8 | _ => 9

private theorem trimmed (path : Nat → W) (n : Nat)
    (edges : ∀ t, t<n → path (t+1) ∈ Rule30DensityEscape.next true (path t)) (k : Nat)
    (hk : k≤4) (t : Nat) (hl : k≤t) (hr : t+k≤n) : alive k (path t)=true := by
  have prune : ∀ i : Fin 4, ∀ x : W, alive i x=true →
      (∃ p : W, alive i p=true ∧ x ∈ Rule30DensityEscape.next true p) →
      (∃ q : W, alive i q=true ∧ q ∈ Rule30DensityEscape.next true x) →
      alive (i.val+1) x=true := by decide +kernel
  induction k generalizing t with
  | zero =>
    have base : ∀ x : W, alive 0 x=true := by decide +kernel
    exact base _
  | succ k ih =>
    obtain ⟨a,rfl⟩ : ∃ a, t=a+1 := ⟨t-1,by omega⟩
    exact prune ⟨k,by omega⟩ _ (ih (by omega) _ (by omega) (by omega))
      ⟨path a,ih (by omega) _ (by omega) (by omega),edges a (by omega)⟩
      ⟨path (a+1+1),ih (by omega) _ (by omega) (by omega),edges (a+1) (by omega)⟩

private theorem film_step_west (d t : Nat) :
    column (d+1) t = xor (column d (t+1)) (column d t || right d t) ∧
    right (d+1) t = column d t := by
  have tab : ∀ i : Fin 155, ∀ s : Fin 10,
      column (i.val+1) s = xor (column i (s.val+1)) (column i s || right i s) ∧
      right (i.val+1) s=column i s := by decide +kernel
  simpa only [column,right,show d%155%155=d%155 by omega,show (d%155+1)%155=(d+1)%155 by omega,
    show t%10%10=t%10 by omega,show (t%10+1)%10=(t+1)%10 by omega] using tab ⟨d%155,by omega⟩ ⟨t%10,by omega⟩

/-- Every zero-loss interval forces one phase of the film throughout the
western spacetime triangle four ticks inside each end. -/
theorem finite_film {u : History} (hu : Evolution u) (j : Int) (s n : Nat)
    (flat : ∀ t, t<n → cost u j (s+t)=0) :
    ∃ p : Nat, p<10 ∧ ∀ k d : Nat, k+d+8≤n →
      u (s+4+k) (j-(d:Int))=column d (p+k) ∧
      u (s+4+k) (j-(d:Int)+1)=right d (p+k) := by
  let path t := band u j (s+t)
  have edges (t : Nat) (h : t<n) : path (t+1) ∈ Rule30DensityEscape.next true (path t) :=
    (band_edge hu true j (s+t)).2 (flat t h)
  have adv : ∀ x y : W, alive 4 x=true → alive 4 y=true → y ∈ Rule30DensityEscape.next true x →
      clock y=(clock x+1)%10 := by decide +kernel
  have small : ∀ x : W, clock x<10 := by decide +kernel
  have labels : ∀ a b c d e f : Bool, let x := pack a b c d e f
      alive 4 x=true → a=column 0 (clock x) ∧ b=right 0 (clock x) := by decide +kernel
  let p := clock (path 4)
  have clk (k : Nat) (le : k+8≤n) : clock (path (4+k))=(p+k)%10 := by
    induction k with
    | zero => simp [p,Nat.mod_eq_of_lt (small _)]
    | succ k ih =>
      rw [show 4+(k+1)=4+k+1 by omega,adv _ _ (trimmed _ _ edges 4 (by decide) _ (by omega) (by omega))
        (trimmed _ _ edges 4 (by decide) _ (by omega) (by omega)) (edges _ (by omega)),ih (by omega)]
      omega
  refine ⟨p,small _,fun k d hd => ?_⟩
  induction d generalizing k with
  | zero =>
    let t := s+4+k
    have v := labels (u t j) (u t (j+1)) (u t (j+2)) (u t (j+3)) (u t (j+4)) (u t (j+5))
    have eq : t=s+(4+k) := by dsimp [t];omega
    have live := trimmed path _ edges 4 (by decide) (4+k) (by omega) (by omega)
    change alive 4 (band u j (s+(4+k)))=true at live
    rw [←eq] at live
    have bits := v live
    change u t j=column 0 (clock (band u j t)) ∧ u t (j+1)=right 0 (clock (band u j t)) at bits
    rw [eq] at bits
    change u (s+(4+k)) j=column 0 (clock (path (4+k))) ∧
      u (s+(4+k)) (j+1)=right 0 (clock (path (4+k))) at bits
    rw [clk k (by omega)] at bits
    simpa [column,right,Nat.add_assoc] using bits
  | succ d ih =>
    have now := ih k (by omega)
    have later := ih (k+1) (by omega)
    have step := hu (s+4+k) (j-(d:Int))
    have inv : u (s+4+k) (j-(d:Int)-1)=
        xor (u (s+4+(k+1)) (j-(d:Int))) (u (s+4+k) (j-(d:Int)) || u (s+4+k) (j-(d:Int)+1)) := by
      rw [show s+4+(k+1)=s+4+k+1 by omega,step]
      cases u (s+4+k) (j-(d:Int)-1) <;> cases u (s+4+k) (j-(d:Int)) <;>
        cases u (s+4+k) (j-(d:Int)+1) <;> rfl
    rw [later.1,now.1,now.2,show p+(k+1)=p+k+1 by omega] at inv
    rw [show j-((d+1:Nat):Int)=j-(d:Int)-1 by omega,show j-(d:Int)-1+1=j-(d:Int) by omega]
    exact ⟨inv.trans (film_step_west d (p+k)).1.symm,now.1.trans (film_step_west d (p+k)).2.symm⟩

/-- A return of the observed pair with arbitrary relative phase requires a
multiple of 31 spatial steps. -/
private theorem phase_return (d p q : Nat) (eq : ∀ k : Fin 10,
    column d (p+k)=column 0 (q+k) ∧ right d (p+k)=right 0 (q+k)) : 31 ∣ d := by
  have tab : ∀ i : Fin 155, ∀ a : Fin 10,
      (∀ k : Fin 10, column i k=column 0 (a.val+k) ∧ right i k=right 0 (a.val+k)) →
      31 ∣ i.val := by decide +kernel
  let a := (q+10-p%10)%10
  have res := tab ⟨d%155,by omega⟩ ⟨a,by dsimp [a];omega⟩ (fun k => by
    let h := (k.val+10-p%10)%10
    have r := eq ⟨h,by dsimp [h];omega⟩
    change column d (p+h)=column 0 (q+h) ∧ right d (p+h)=right 0 (q+h) at r
    simpa only [column,right,show (p+h)%10=k.val%10 by dsimp [h];omega,
      show (q+h)%10=(a+k.val)%10 by dsimp [a,h];omega,show d%155%155=d%155 by omega] using r)
  change 31 ∣ d%155 at res
  omega

/-- The allowed residue really occurs on the physical film of `Rule30NineTenthsRing`, with its exact
relative phase. In particular two upper-corner bonds can be 31 sites apart. -/
theorem compatible_glide (d : Nat) (hd : 31∣d) (t : Nat) :
    column d t=column 0 (2*(d%155/31)+t) ∧
    right d t=right 0 (2*(d%155/31)+t) := by
  have tab : ∀ i : Fin 155, 31∣i.val → ∀ k : Fin 10,
      column i k=column 0 (2*(i.val/31)+k.val) ∧
      right i k=right 0 (2*(i.val/31)+k.val) := by decide +kernel
  have equal := tab ⟨d%155,by omega⟩ (by change 31∣d%155;omega) ⟨t%10,by omega⟩
  simpa only [column,right,show d%155%155=d%155 by omega,show t%10%10=t%10 by omega,
    show (2*(d%155/31)+t%10)%10=(2*(d%155/31)+t)%10 by omega] using equal

/-- At incompatible displacements, every d+17-tick interval incurs a positive
loss on one of the two bonds. This includes every single-seed history. -/
theorem incompatible_loss {u : History} (hu : Evolution u) (j : Int) (d s : Nat) (hd : ¬31∣d) :
    ∃ i, i<d+17 ∧ (0<cost u j (s+i) ∨ 0<cost u (j-(d:Int)) (s+i)) := by
  classical
  apply Classical.byContradiction
  intro no
  have flat (i : Nat) (hi : i<d+17) : cost u j (s+i)=0 ∧ cost u (j-(d:Int)) (s+i)=0 := by
    have g := (band_edge hu true j (s+i)).1
    have h := (band_edge hu true (j-(d:Int)) (s+i)).1
    change 0≤cost u j (s+i) at g
    change 0≤cost u (j-(d:Int)) (s+i) at h
    constructor
    · apply Int.le_antisymm _ g
      exact Int.le_of_not_gt (fun z => no ⟨i,hi,Or.inl z⟩)
    · apply Int.le_antisymm _ h
      exact Int.le_of_not_gt (fun z => no ⟨i,hi,Or.inr z⟩)
  obtain ⟨p,_,hp⟩ := finite_film hu j s (d+17) (fun i hi => (flat i hi).1)
  obtain ⟨q,_,hq⟩ := finite_film hu (j-(d:Int)) s (d+17) (fun i hi => (flat i hi).2)
  apply hd
  apply phase_return d p q
  intro k
  have a := hp k d (by omega)
  have b := hq k 0 (by omega)
  simp only [Int.natCast_zero,Int.sub_zero] at b
  exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩

private theorem monotone_acc {u : History} (hu : Evolution u) (j : Int) {a b : Nat} (le : a≤b) :
    accumulated true u j a ≤ accumulated true u j b := by
  induction b with
  | zero => have : a=0 := by omega
            subst a; exact Int.le_refl _
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq];exact Int.le_refl _
    · have old := ih (by omega)
      rw [accumulated_step]
      have pos := (band_edge hu true j b).1
      omega

private theorem cost_step (u : History) (j : Int) (t : Nat) :
    accumulated true u j (t+1)=accumulated true u j t + cost u j t :=
  accumulated_step true u j t

private theorem acc_le (u : History) (j : Int) (n : Nat) :
    accumulated true u j n ≤ deficit u j n+6 := by
  have a := (range_potential true (band u j 0)).2
  have b := (range_potential true (band u j n)).1
  simp only [accumulated,base,weight,slope,ite_true,deficit] at *
  omega

/-- The combined exposing deficit of any two incompatible bonds grows
linearly, regardless of the initial configuration. -/
theorem two_bond_margin {u : History} (hu : Evolution u) (j : Int) (d n : Nat) (hd : ¬31∣d) :
    ((n/(d+17):Nat):Int) ≤ deficit u j n + deficit u (j-(d:Int)) n + 12 := by
  let a := accumulated true u j
  let b := accumulated true u (j-(d:Int))
  have step (s : Nat) : a s+b s+1 ≤ a (s+(d+17))+b (s+(d+17)) := by
    obtain ⟨i,hi,h⟩ := incompatible_loss hu j d s hd
    have a₀ := monotone_acc hu j (a:=s) (b:=s+i) (by omega)
    have b₀ := monotone_acc hu (j-(d:Int)) (a:=s) (b:=s+i) (by omega)
    have a₁ := monotone_acc hu j (a:=s+i+1) (b:=s+(d+17)) (by omega)
    have b₁ := monotone_acc hu (j-(d:Int)) (a:=s+i+1) (b:=s+(d+17)) (by omega)
    rw [cost_step] at a₁ b₁
    have a₂ : 0≤cost u j (s+i) := (band_edge hu true j (s+i)).1
    have b₂ : 0≤cost u (j-(d:Int)) (s+i) := (band_edge hu true _ (s+i)).1
    dsimp only [a,b]; rcases h with h|h <;> omega
  have blocks (k : Nat) : (k:Int) ≤ a (k*(d+17))+b (k*(d+17)) := by
    induction k with
    | zero => simp [a,b,accumulated,black,ends,Rule30SourceObservables.count]
    | succ k ih =>
      rw [Nat.succ_mul,Int.natCast_succ]
      have inc := step (k*(d+17))
      omega
  have covered := Nat.div_mul_le_self n (d+17)
  have h := blocks (n/(d+17))
  dsimp only [a,b] at h
  have x := monotone_acc hu j covered
  have y := monotone_acc hu (j-(d:Int)) covered
  have z := acc_le u j n
  have w := acc_le u (j-(d:Int)) n
  omega

/-- Count the windows that fail to match any single phase of the reference
film simultaneously on every bond within depth and every observed frame. -/
def mismatch (u : History) (j : Int) (depth frames t : Nat) : Bool :=
  !decide (∃ p : Fin 10, ∀ k : Fin frames, ∀ i : Fin (depth+1),
    u (t+k) (j-(i.val:Int))=column i (p.val+k) ∧
    u (t+k) (j-(i.val:Int)+1)=right i (p.val+k))

private def reserve (A : Nat → Int) (s : Nat) : Nat → Int
  | 0 => 0
  | l+1 => reserve A s l + A (s+l)

private theorem reserve_step (A : Nat→Int) (s l : Nat) :
    reserve A (s+1) l - reserve A s l = A (s+l)-A s := by
  induction l with
  | zero => simp [reserve]
  | succ l ih =>
    simp only [reserve,show s+1+l=s+(l+1) by omega]
    omega

private theorem reserve_bound (A : Nat→Int) (mono : ∀ {a b}, a≤b → A a≤A b)
    (s n l L : Nat) (le : l≤L) :
    reserve A (s+n) l - reserve A s l ≤ (l:Int)*(A (s+n+L)-A s) := by
  induction l with
  | zero => simp [reserve]
  | succ l ih =>
    have prev := ih (by omega)
    have left := mono (a:=s) (b:=s+l) (by omega)
    have right := mono (a:=s+n+l) (b:=s+n+L) (by omega)
    simp only [reserve,Int.natCast_succ,Int.add_mul,Int.one_mul];omega

/-- Local stability on every western spacetime rectangle. If D(n)=o(n),
the fraction of windows missing the reference film tends to zero for
every fixed depth and number of frames. -/
theorem mismatch_budget {u : History} (hu : Evolution u) (j : Int) (depth frames n : Nat) :
    Rule30SourceObservables.count (fun t => mismatch u j depth frames (4+t)) n ≤
      ((depth+frames+8:Nat):Int)*(deficit u j (n+(depth+frames+8))+6) := by
  let A := accumulated true u j
  let L := depth+frames+8
  have mono {a b : Nat} (h : a≤b) : A a≤A b := monotone_acc hu j h
  have localBound (s : Nat) : Rule30SourceObservables.bit (mismatch u j depth frames (4+s)) ≤ A (s+L)-A s := by
    by_cases eq : A (s+L)=A s
    · have flat (i : Nat) (hi : i<L) : cost u j (s+i)=0 := by
        have l := mono (a:=s) (b:=s+i) (by omega)
        have r := mono (a:=s+i+1) (b:=s+L) (by omega)
        have step := cost_step u j (s+i)
        have pos : 0≤cost u j (s+i) := (band_edge hu true j (s+i)).1
        change A (s+i+1)=A (s+i)+cost u j (s+i) at step
        omega
      obtain ⟨p,hp,yes⟩ := finite_film hu j s L flat
      have matchFilm : ∃ a : Fin 10, ∀ k : Fin frames, ∀ i : Fin (depth+1),
          u (4+s+k) (j-(i.val:Int))=column i (a.val+k) ∧
          u (4+s+k) (j-(i.val:Int)+1)=right i (a.val+k) := by
        refine ⟨⟨p,hp⟩,fun k i => ?_⟩
        rw [show 4+s+k.val=s+4+k.val by omega]
        exact yes k i (by dsimp [L];omega)
      simp [mismatch,matchFilm,Rule30SourceObservables.bit,eq]
    · have diff := mono (a:=s) (b:=s+L) (by omega)
      have bit := (Rule30SourceObservables.bit_bounds (mismatch u j depth frames (4+s))).2
      omega
  have counted (k : Nat) : Rule30SourceObservables.count (fun t => mismatch u j depth frames (4+t)) k ≤
      reserve A k L - reserve A 0 L := by
    induction k with
    | zero => simp [Rule30SourceObservables.count]
    | succ k ih =>
      rw [Rule30SourceObservables.count]
      have delta := reserve_step A k L
      have one := localBound k
      omega
  have total := reserve_bound A (fun h => mono h) 0 n L L (by omega)
  simp only [Nat.zero_add] at total
  have zero : A 0=0 := by simp [A,accumulated,black,ends,Rule30SourceObservables.count]
  rw [zero,Int.sub_zero] at total
  have last := Int.mul_le_mul_of_nonneg_left (acc_le u j (n+L)) (Int.natCast_nonneg L)
  exact Int.le_trans (counted n) (Int.le_trans total last)

open Rule30SourceObservables (count bit)

def referenceCount (g : Bool→Bool→Bool) (d : Nat) : Int :=
  count (fun t => g (column d t) (right d t)) 10

private theorem count_range (f : Nat→Bool) (n : Nat) : 0≤count f n ∧ count f n≤(n:Int) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have b := Rule30SourceObservables.bit_bounds (f n)
    rw [count,Int.natCast_succ];omega

private theorem same_count (f g : Nat→Bool) (n : Nat) (h : ∀ k, k<n → f k=g k) : count f n=count g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,ih (fun k hk => h k (by omega)),h n (by omega)]

private theorem cycle_count (g : Bool→Bool→Bool) (d p : Nat) :
    count (fun t => g (column d (p+t)) (right d (p+t))) 10=referenceCount g d := by
  let f t := g (column d t) (right d t)
  have per : (fun t => f (10+t))=f := by
    funext t
    simp only [f,column,right,show (10+t)%10=t%10 by omega]
  have a := Rule30SourceObservables.count_add f p 10
  have b := Rule30SourceObservables.count_add f 10 p
  rw [per,Nat.add_comm 10 p] at b
  change count (fun t => f (p+t)) 10 = count f 10
  omega

private theorem reserve_counts (f : Nat→Bool) (n l : Nat) (hl : l≤10) :
    let err := reserve (count f) (4+n) l - reserve (count f) 4 l -(l:Int)*count f n;
    -(13*(l:Int))≤err ∧ err≤13*(l:Int) := by
  dsimp only
  induction l with
  | zero => simp [reserve]
  | succ l ih =>
    have old := ih (by omega)
    have extra := Rule30SourceObservables.count_add f n (4+l)
    rw [show n+(4+l)=4+n+l by omega] at extra
    have e := count_range (fun t => f (n+t)) (4+l)
    have z := count_range f (4+l)
    simp only [reserve,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one]
    omega

/-- Quantitative transport of every two-cell observable to any depth west,
using the raw deficit observed at the original site. -/
theorem frequency_transport {u : History} (hu : Evolution u) (j : Int) (d n : Nat)
    (g : Bool→Bool→Bool) :
    let f t := g (u t (j-(d:Int))) (u t (j-(d:Int)+1))
    let err := 10 * count f n - (n:Int) * referenceCount g d
    let B := 10*((d+10+8:Nat):Int)*(deficit u j (n+(d+10+8))+6)+130;
    -B≤err ∧ err≤B := by
  let f t := g (u t (j-(d:Int))) (u t (j-(d:Int)+1))
  let mis t := mismatch u j d 10 (4+t)
  let z := referenceCount g d
  have localBound (t : Nat) :
      let e := count f (4+t+10)-count f (4+t)-z;
      -(10*bit (mis t))≤e ∧ e≤10*bit (mis t) := by
    dsimp only
    rw [Rule30SourceObservables.count_add]
    cases flag : mis t with
    | false =>
      have yes : ∃ p : Fin 10, ∀ k : Fin 10, ∀ i : Fin (d+1),
          u (4+t+k) (j-(i.val:Int))=column i (p.val+k) ∧
          u (4+t+k) (j-(i.val:Int)+1)=right i (p.val+k) := by
        simpa [mis,mismatch] using flag
      obtain ⟨p,ok⟩ := yes
      have eq := same_count (fun k => f (4+t+k)) (fun k => g (column d (p.val+k)) (right d (p.val+k)))
          10 (fun k hk => by
            have a := ok ⟨k,hk⟩ ⟨d,by omega⟩
            change g (u (4+t+k) (j-(d:Int))) (u (4+t+k) (j-(d:Int)+1))=_
            rw [a.1,a.2])
      rw [cycle_count] at eq
      change _ = z at eq
      simp [bit,eq];omega
    | true =>
      have a := count_range (fun k => f (4+t+k)) 10
      have b := count_range (fun k => g (column d k) (right d k)) 10
      change 0≤z ∧ z≤10 at b
      simp only [bit,ite_true];omega
  have sum (k : Nat) : let e := reserve (count f) (4+k) 10 - reserve (count f) 4 10 -(k:Int)*z;
      -(10*count mis k)≤e ∧ e≤10*count mis k := by
    dsimp only
    induction k with
    | zero => simp [count]
    | succ k ih =>
      have a := localBound k
      have b := reserve_step (count f) (4+k) 10
      simp only [show 4+(k+1)=4+k+1 by omega,Int.natCast_succ,Int.add_mul,Int.one_mul,count,Int.mul_add]
      omega
  have a := sum n
  have b := reserve_counts f n 10 (by decide)
  have c := mismatch_budget hu j d 10 n
  change count mis n≤_ at c
  have e := Int.mul_le_mul_of_nonneg_left c (by decide : (0:Int)≤10)
  rw [← Int.mul_assoc] at e
  let bound := 10*((d+10+8:Nat):Int)*(deficit u j (n+(d+10+8))+6)
  change 10*count mis n≤bound at e
  change -(bound+130)≤10*count f n-(n:Int)*z ∧ 10*count f n-(n:Int)*z≤bound+130
  omega

/-- Which offsets can give a half-black centre when this corner is
approached at site +d? The five residues are independent of time phase. -/
theorem half_residues (d : Nat) :
    referenceCount (fun c _ => c) d = 5 ↔
      d%31=14 ∨ d%31=15 ∨ d%31=18 ∨ d%31=27 ∨ d%31=30 := by
  have tab : ∀ i : Fin 155, referenceCount (fun c _ => c) i=5 ↔
      i.val%31=14 ∨ i.val%31=15 ∨ i.val%31=18 ∨ i.val%31=27 ∨ i.val%31=30 := by decide +kernel
  simpa only [referenceCount,column,show d%155%155=d%155 by omega,
    show d%155%31=d%31 by omega] using tab ⟨d%155,by omega⟩

end Ruliology.CellularAutomata.Rule30CornerSpacing
