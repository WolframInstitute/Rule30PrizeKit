module

public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Same-age western Lucas carry

For `H = 2^k` and `0 < r < H`, the center bit at age `H+r`
is the XOR of the western cell at site `-r` in the singleton row
of age `H` and a submask sum of nonzero high-band coefficients.
The submask transform is involutive. In the range `2*v < d`
and `v+1 < H`, the next high-band coefficient is determined by
two preceding bands using XOR and bitwise-union convolution.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SameAgeLucasCarry

open Ruliology.CellularAutomata Rule30Diagonals Rule30Jen Rule30Prize

def shift (a : Nat) (f : Nat→Bool) (i : Nat) : Bool := f (a+i)

theorem shift_xor (a : Nat) (f g : Nat→Bool) :
    shift a (fun i=>xor (f i) (g i))=(fun i=>xor (shift a f i) (shift a g i)) := rfl

/-- XOR over the bitwise submasks of `v`, represented in `k` bits. -/
def submaskXor : Nat → (Nat→Bool) → Nat → Bool
  | 0,f,_ => f 0
  | k+1,f,v =>
    if v<2^k then submaskXor k f v
    else xor (submaskXor k f (v-2^k)) (submaskXor k (shift (2^k) f) (v-2^k))

theorem low (k : Nat) (f : Nat→Bool) {u : Nat} (fit : u<2^k) :
    submaskXor (k+1) f u=submaskXor k f u := by simp [submaskXor,fit]

theorem high (k : Nat) (f : Nat→Bool) (u : Nat) :
    submaskXor (k+1) f (2^k+u)=
      xor (submaskXor k f u) (submaskXor k (shift (2^k) f) u) := by
  simp [submaskXor,show ¬2^k+u<2^k by omega]

theorem submaskXor_congr (k : Nat) (f g : Nat→Bool) {v : Nat}
    (same : ∀ i,i≤v → f i=g i) : submaskXor k f v=submaskXor k g v := by
  induction k generalizing f g v with
  | zero => exact same 0 (by omega)
  | succ k ih =>
    by_cases fit : v<2^k
    · rw [low _ _ fit,low _ _ fit,ih f g same]
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      rw [high,high,ih f g (fun i h => same i (Nat.le_trans h (Nat.le_add_left u (2^k))))]
      rw [ih (shift (2^k) f) (shift (2^k) g) (fun i h => same (2^k+i) (by omega))]

theorem submaskXor_zero (k : Nat) (f : Nat→Bool) : submaskXor k f 0=f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [low _ _ (Nat.two_pow_pos _),ih]

theorem submaskXor_false (k v : Nat) : submaskXor k (fun _=>false) v=false := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    by_cases fit : v<2^k
    · rw [low _ _ fit,ih]
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      rw [high,ih]
      change xor false (submaskXor k (fun _=>false) u)=false
      rw [ih]
      rfl

theorem submaskXor_xor (k v : Nat) (f g : Nat→Bool) :
    submaskXor k (fun i=>xor (f i) (g i)) v=
      xor (submaskXor k f v) (submaskXor k g v) := by
  induction k generalizing f g v with
  | zero => rfl
  | succ k ih =>
    by_cases fit : v<2^k
    · rw [low _ _ fit,low _ _ fit,low _ _ fit,ih]
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      simp only [high,shift_xor,ih]
      generalize submaskXor k f u=x, submaskXor k g u=y
      generalize submaskXor k (shift (2^k) f) u=z, submaskXor k (shift (2^k) g) u=w
      cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem submaskXor_at_origin (k v : Nat) (a : Bool) :
    submaskXor k (fun i=>if i=0 then a else false) v=a := by
  induction k generalizing v with
  | zero => simp [submaskXor]
  | succ k ih =>
    by_cases fit : v<2^k
    · rw [low _ _ fit,ih]
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      rw [high,ih]
      have eq : shift (2^k) (fun i=>if i=0 then a else false)=(fun _=>false) := by
        funext i
        simp [shift]
      rw [eq,submaskXor_false,Bool.xor_false]

theorem submaskXor_split_origin (k v : Nat) (f : Nat→Bool) :
    submaskXor k f v=xor (f 0) (submaskXor k (fun i=>if i=0 then false else f i) v) := by
  have eq : f=(fun i=>xor (if i=0 then f 0 else false) (if i=0 then false else f i)) := by
    funext i
    by_cases z : i=0 <;> simp [z]
  calc
    submaskXor k f v =
      submaskXor k (fun i=>xor (if i=0 then f 0 else false) (if i=0 then false else f i)) v :=
      congrArg (fun g => submaskXor k g v) eq
    _ = _ := by rw [submaskXor_xor,submaskXor_at_origin]

/-- Over F₂ the submask transform is its own inverse. -/
theorem submaskXor_involutive (k : Nat) (f : Nat→Bool) {v : Nat} (fit : v<2^k) :
    submaskXor k (submaskXor k f) v=f v := by
  induction k generalizing f v with
  | zero =>
    have : v=0 := by simpa using fit
    subst v
    rfl
  | succ k ih =>
    by_cases inside : v<2^k
    · rw [low _ _ inside]
      exact (submaskXor_congr k _ _ (fun i le=>low k f (by omega))).trans (ih f inside)
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      have small : u<2^k := by rw [Nat.pow_succ] at fit; omega
      rw [high]
      rw [submaskXor_congr k _ (submaskXor k f) (fun i le=>low k f (by omega)),ih f small]
      rw [submaskXor_congr k (shift (2^k) (submaskXor (k+1) f))
        (fun i=>xor (submaskXor k f i) (submaskXor k (shift (2^k) f) i)) (fun i _=>high k f i)]
      rw [submaskXor_xor,ih f small,ih (shift (2^k) f) small]
      unfold shift
      cases f u <;> cases f (2^k+u) <;> rfl

def diff (f : Nat→Bool) (i : Nat) : Bool := xor (f (i+1)) (f i)

theorem shift_diff (a : Nat) (f : Nat→Bool) : shift a (diff f)=diff (shift a f) := by
  funext i
  simp [shift,diff,Nat.add_assoc]

theorem diff_full (k : Nat) (f : Nat→Bool) :
    submaskXor k (diff f) (2^k-1)=xor (f (2^k)) (f 0) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have eq : 2^(k+1)-1=2^k+(2^k-1) := by
      have pos := Nat.two_pow_pos k
      rw [Nat.pow_succ]; omega
    rw [eq,high,shift_diff,ih,ih]
    simp only [shift,Nat.add_zero,Nat.pow_succ,Nat.mul_two]
    generalize f (2^k)=x, f (2^k+2^k)=y, f 0=z
    cases x <;> cases y <;> cases z <;> rfl

theorem submaskXor_diff (k : Nat) (f : Nat→Bool) {v : Nat} (fit : v+1<2^k) :
    submaskXor k f (v+1)=submaskXor k (diff f) v := by
  induction k generalizing f v with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_trichotomy (v+1) (2^k) with before|on|after
    · rw [low _ _ before,low _ _ (by omega : v<2^k),ih f before]
    · have eq : v=2^k-1 := by omega
      rw [on,←Nat.add_zero (2^k),high,submaskXor_zero,submaskXor_zero,eq,
        low _ _ (by omega : 2^k-1<2^k),diff_full]
      exact Bool.xor_comm _ _
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      have small : u+1<2^k := by rw [Nat.pow_succ] at fit; omega
      rw [show 2^k+u+1=2^k+(u+1) by omega,high,high,shift_diff,ih f small,ih _ small]

/-- XOR over pairs of submasks whose bitwise union is `v`. -/
def unionConvolution : Nat → (Nat→Bool) → (Nat→Bool) → Nat → Bool
  | 0,f,g,_ => f 0 && g 0
  | k+1,f,g,v =>
    if v<2^k then unionConvolution k f g v
    else
      let u := v-2^k
      xor (unionConvolution k f (shift (2^k) g) u)
        (xor (unionConvolution k (shift (2^k) f) g u)
          (unionConvolution k (shift (2^k) f) (shift (2^k) g) u))

theorem conv_low (k : Nat) (f g : Nat→Bool) {v : Nat} (fit : v<2^k) :
    unionConvolution (k+1) f g v=unionConvolution k f g v := by simp [unionConvolution,fit]

theorem conv_high (k : Nat) (f g : Nat→Bool) (u : Nat) :
    unionConvolution (k+1) f g (2^k+u)=
      xor (unionConvolution k f (shift (2^k) g) u)
        (xor (unionConvolution k (shift (2^k) f) g u)
          (unionConvolution k (shift (2^k) f) (shift (2^k) g) u)) := by
  simp [unionConvolution,show ¬2^k+u<2^k by omega]

theorem conv_congr (k : Nat) {f g f' g' : Nat→Bool} {v : Nat}
    (lf : ∀ i,i≤v → f i=f' i) (rg : ∀ i,i≤v → g i=g' i) :
    unionConvolution k f g v=unionConvolution k f' g' v := by
  induction k generalizing f f' g g' v with
  | zero => simp [unionConvolution,lf 0 (by omega),rg 0 (by omega)]
  | succ k ih =>
    by_cases fit : v<2^k
    · rw [conv_low _ _ _ fit,conv_low _ _ _ fit,ih lf rg]
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      rw [conv_high,conv_high,
        ih (f:=f) (g:=shift (2^k) g) (v:=u)
          (fun i h=>lf i (Nat.le_trans h (Nat.le_add_left u (2^k)))) (fun i h=>rg (2^k+i) (by omega)),
        ih (f:=shift (2^k) f) (g:=g) (v:=u)
          (fun i h=>lf (2^k+i) (by omega)) (fun i h=>rg i (Nat.le_trans h (Nat.le_add_left u (2^k)))),
        ih (f:=shift (2^k) f) (g:=shift (2^k) g) (v:=u)
          (fun i h=>lf (2^k+i) (by omega)) (fun i h=>rg (2^k+i) (by omega))]
      rfl

theorem conv_comm (k v : Nat) (f g : Nat→Bool) :
    unionConvolution k f g v=unionConvolution k g f v := by
  induction k generalizing f g v with
  | zero => exact Bool.and_comm ..
  | succ k ih =>
    by_cases fit : v<2^k
    · rw [conv_low _ _ _ fit,conv_low _ _ _ fit,ih]
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      rw [conv_high,conv_high,ih u g (shift (2^k) f),ih u (shift (2^k) g) f,
        ih u (shift (2^k) g) (shift (2^k) f)]
      generalize unionConvolution k f (shift (2^k) g) u=x
      generalize unionConvolution k (shift (2^k) f) g u=y
      generalize unionConvolution k (shift (2^k) f) (shift (2^k) g) u=z
      cases x <;> cases y <;> cases z <;> rfl

theorem conv_xor_left (k v : Nat) (f g q : Nat→Bool) :
    unionConvolution k (fun i=>xor (f i) (g i)) q v=
      xor (unionConvolution k f q v) (unionConvolution k g q v) := by
  induction k generalizing f g q v with
  | zero =>
    change (xor (f 0) (g 0) && q 0)=xor (f 0 && q 0) (g 0 && q 0)
    cases f 0 <;> cases g 0 <;> cases q 0 <;> rfl
  | succ k ih =>
    by_cases fit : v<2^k
    · rw [conv_low _ _ _ fit,conv_low _ _ _ fit,conv_low _ _ _ fit,ih]
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      simp only [conv_high,shift_xor,ih]
      generalize unionConvolution k f (shift (2^k) q) u=a
      generalize unionConvolution k g (shift (2^k) q) u=b
      generalize unionConvolution k (shift (2^k) f) q u=c
      generalize unionConvolution k (shift (2^k) g) q u=d
      generalize unionConvolution k (shift (2^k) f) (shift (2^k) q) u=e
      generalize unionConvolution k (shift (2^k) g) (shift (2^k) q) u=p
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases p <;> rfl

theorem conv_xor_right (k v : Nat) (f g q : Nat→Bool) :
    unionConvolution k f (fun i=>xor (g i) (q i)) v=
      xor (unionConvolution k f g v) (unionConvolution k f q v) := by
  rw [conv_comm k v f,conv_xor_left,conv_comm k v g f,conv_comm k v q f]

theorem submaskXor_and (k : Nat) (f g : Nat→Bool) {v : Nat} (fit : v<2^k) :
    submaskXor k (fun i=>f i && g i) v=
      unionConvolution k (submaskXor k f) (submaskXor k g) v := by
  induction k generalizing f g v with
  | zero => rfl
  | succ k ih =>
    by_cases inside : v<2^k
    · rw [low _ _ inside,conv_low _ _ _ inside,ih _ _ inside]
      exact (conv_congr k (fun i le=>low k f (by omega)) (fun i le=>low k g (by omega))).symm
    · obtain ⟨u,rfl⟩ : ∃ u,v=2^k+u := ⟨v-2^k,by omega⟩
      have small : u<2^k := by rw [Nat.pow_succ] at fit; omega
      rw [high,conv_high]
      change xor (submaskXor k (fun i=>f i && g i) u)
        (submaskXor k (fun i=>shift (2^k) f i && shift (2^k) g i) u)=_
      rw [ih _ _ small,ih _ _ small]
      have lo (p : Nat→Bool) (i : Nat) (le : i≤u) :=
        low k p (by omega : i<2^k)
      have hi (p : Nat→Bool) (i : Nat) (_ : i≤u) :
          shift (2^k) (submaskXor (k+1) p) i=
            xor (submaskXor k p i) (submaskXor k (shift (2^k) p) i) := high k p i
      rw [conv_congr k (lo f) (hi g),conv_congr k (hi f) (lo g),conv_congr k (hi f) (hi g)]
      simp only [conv_xor_left,conv_xor_right]
      generalize unionConvolution k (submaskXor k f) (submaskXor k g) u=x
      generalize unionConvolution k (submaskXor k f) (submaskXor k (shift (2^k) g)) u=y
      generalize unionConvolution k (submaskXor k (shift (2^k) f)) (submaskXor k g) u=z
      generalize unionConvolution k (submaskXor k (shift (2^k) f)) (submaskXor k (shift (2^k) g)) u=w
      cases x <;> cases y <;> cases z <;> cases w <;> rfl

def band (k d v : Nat) : Bool := submaskXor (k+1) (R d) (2^k+v)

def shiftedBand (k d : Nat) : Nat→Bool := submaskXor k (shift (2^k) (R d))

theorem band_eq_shifted (k d v : Nat) (vacuum : 2*v<d) :
    band k d v=shiftedBand k d v := by
  rw [band,high,submaskXor_congr k (R d) (fun _=>false)
    (fun i le=>Rule30RightPeriods.R_lt (by omega)),submaskXor_false]
  rw [Bool.false_xor,shiftedBand]

theorem band_origin (k d : Nat) (pos : 0<d) : band k d 0=R d (2^k) := by
  rw [band_eq_shifted k d 0 (by omega),shiftedBand,submaskXor_zero]
  simp [shift]

/-- All nonzero offsets use only the two prior high bands. Offset zero is the
genuine initial cell at age `2^k` on that diagonal. -/
theorem band_step (k d v : Nat) (fit : v+1<2^k) (vacuum : 2*v<d) :
    band k (d+2) (v+1)=
      xor (xor (band k (d+1) v) (band k d v))
        (unionConvolution k (band k (d+1)) (band k d) v) := by
  rw [band_eq_shifted k (d+2) (v+1) (by omega),shiftedBand,submaskXor_diff k _ fit]
  have delta : diff (shift (2^k) (R (d+2)))=
      (fun i=>shift (2^k) (R (d+1)) i || shift (2^k) (R d) i) := by
    funext i
    simp only [diff,shift,←Nat.add_assoc,R_step]
    cases R (d+2) (2^k+i) <;> cases (R (d+1) (2^k+i) || R d (2^k+i)) <;> rfl
  rw [delta]
  have boolean (a b : Bool) : (a||b)=xor (xor a b) (a&&b) := by cases a <;> cases b <;> decide
  simp only [boolean,submaskXor_xor,submaskXor_and k _ _ (by omega : v<2^k)]
  change xor (xor (shiftedBand k (d+1) v) (shiftedBand k d v))
      (unionConvolution k (shiftedBand k (d+1)) (shiftedBand k d) v)=_
  rw [←band_eq_shifted k (d+1) v (by omega),←band_eq_shifted k d v vacuum]
  rw [conv_congr k (fun i le=>(band_eq_shifted k (d+1) i (by omega)).symm)
    (fun i le=>(band_eq_shifted k d i (by omega)).symm)]

/-- Every origin term in the dyadic block is a western cell of the same
genuine age-`2^k` row. The band uses absolute right-diagonal indices. -/
theorem center_same_age (k r : Nat) (pos : 0<r) (fit : r<2^k) :
    center (2^k+r)=xor (cell (2^k) (-(r:Int)))
      (submaskXor k (fun v=>if v=0 then false else band k (2^k+r) v) r) := by
  have physical : shift (2^k) (R (2^k+r)) r=center (2^k+r) := by
    simp [shift,R,center]
  rw [←physical,←submaskXor_involutive k (shift (2^k) (R (2^k+r))) fit]
  change submaskXor k (shiftedBand k (2^k+r)) r=_
  rw [submaskXor_congr k _ (band k (2^k+r))
    (fun i le=>(band_eq_shifted k (2^k+r) i (by omega)).symm)]
  rw [submaskXor_split_origin,band_origin k (2^k+r) (by omega)]
  rw [R,show ((2^k:Nat):Int)-((2^k+r:Nat):Int)= -(r:Int) by omega]

end Ruliology.CellularAutomata.Rule30SameAgeLucasCarry
