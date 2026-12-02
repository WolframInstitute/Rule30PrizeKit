module

public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30LightCone

/-!
# Periodic right preimages

If a one-step image has spatial period `p` on sites `q≥b`, its preimage has period `6p` on
`q≥b−1`, strengthened to `2p` if the image has a white bit there. For positive `p`, two bits
at `b−1,b` distinguish all right preimages of the same target. An all-black image at depth
`d≥1` gives period `3·2^(d−1)` on `q≥b−d`.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30PeriodicRightPreimage

open Ruliology.CellularAutomata Rule30Realization Rule30Jen

abbrev Pair := Bool × Bool

def choose (a b c d : Pair) (s : Pair) : Pair :=
  if s.1 then (if s.2 then d else c) else (if s.2 then b else a)

def run (f : Pair→Pair) : Nat → Pair → Pair
  | 0, s => s
  | n+1, s => f (run f n s)

theorem finite_plateau :
    ∀ (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ s₀ s₁ : Bool),
      run (choose (a₀,a₁) (b₀,b₁) (c₀,c₁) (d₀,d₁)) 16 (s₀,s₁) =
      run (choose (a₀,a₁) (b₀,b₁) (c₀,c₁) (d₀,d₁)) 4 (s₀,s₁) := by
  decide +kernel

theorem plateau (f : Pair→Pair) (s : Pair) : run f 16 s=run f 4 s := by
  let a := f (false,false)
  let b := f (false,true)
  let c := f (true,false)
  let d := f (true,true)
  have tab : choose a b c d=f := by
    funext q
    obtain ⟨q₀,q₁⟩ := q
    cases q₀ <;> cases q₁ <;> rfl
  rcases s with ⟨s₀,s₁⟩
  rw [←tab]
  exact finite_plateau a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 s₀ s₁

theorem collision_plateau :
    ∀ (a₀ a₁ b₀ b₁ c₀ c₁ s₀ s₁ : Bool),
      run (choose (a₀,a₁) (b₀,b₁) (c₀,c₁) (c₀,c₁)) 10 (s₀,s₁) =
      run (choose (a₀,a₁) (b₀,b₁) (c₀,c₁) (c₀,c₁)) 4 (s₀,s₁) := by
  decide +kernel

theorem plateau_of_collision (f : Pair→Pair)
    (same : f (true,false)=f (true,true)) (s : Pair) : run f 10 s=run f 4 s := by
  let a := f (false,false)
  let b := f (false,true)
  let c := f (true,false)
  have tab : choose a b c c=f := by
    funext q
    obtain ⟨q₀,q₁⟩ := q
    cases q₀ <;> cases q₁ <;> try rfl
    exact same
  rcases s with ⟨s₀,s₁⟩
  rw [←tab]
  exact collision_plateau a.1 a.2 b.1 b.2 c.1 c.2 s₀ s₁

theorem backward_chain (f : Pair→Pair) (s : Nat→Pair)
    (h : ∀ n,f (s (n+1))=s n) (n l : Nat) :
    run f l (s (n+l))=s n := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    change f (run f l (s (n+(l+1))))=s n
    rw [show n+(l+1)=n+1+l by omega,ih (n+1),h]

theorem backward_period (f : Pair→Pair) (s : Nat→Pair) (k : Nat)
    (settled : ∀ q,run f (k+4) q=run f 4 q)
    (h : ∀ n,f (s (n+1))=s n) (n : Nat) : s (n+k)=s n := by
  have deep := backward_chain f s h n (k+4)
  have shallow := backward_chain f s h (n+k) 4
  rw [settled] at deep
  rw [Nat.add_assoc] at shallow
  exact shallow.symm.trans deep

def pairAt (x : Int→Bool) (p : Int) : Pair := (x p,x (p+1))

def pull (y : Int→Bool) (p : Int) : Nat → Pair → Pair
  | 0, s => s
  | n+1, s =>
      let q := pull y (p+1) n s
      (Bool.xor (y (p+1)) (q.1 || q.2),q.1)

theorem pull_collision (y : Int→Bool) (q : Int) (n : Nat) :
    pull y q (n+1) (true,false)=pull y q (n+1) (true,true) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun s : Pair=>(Bool.xor (y (q+1)) (s.1||s.2),s.1)) (ih (q+1))

theorem invert (a b c : Bool) : Bool.xor (rule a b c) (b||c)=a := by
  cases a <;> cases b <;> cases c <;> decide

theorem pull_actual (x : Int→Bool) (p : Int) (n : Nat) :
    pull (evol x 1) p n (pairAt x (p+n))=pairAt x p := by
  induction n generalizing p with
  | zero => simp [pull]
  | succ n ih =>
    rw [pull,show p+((n+1:Nat):Int)=p+1+n by omega,ih (p+1)]
    change (Bool.xor (rule (x (p+1-1)) (x (p+1)) (x (p+1+1)))
      (x (p+1)||x (p+1+1)),x (p+1))=(x p,x (p+1))
    rw [invert,show p+1-1=p by omega]

theorem pull_shift (y : Int→Bool) (p delta : Int) (n : Nat) (s : Pair)
    (per : ∀ q,p+1≤q → y (q+delta)=y q) :
    pull y (p+delta) n s=pull y p n s := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [pull]
    rw [show p+delta+1=p+1+delta by omega,per (p+1) (by omega),
      ih (p+1) (fun q h=>per q (by omega))]

theorem repeat_image_period {y : Int→Bool} {b : Int} {p : Nat}
    (per : ∀ q,b≤q → y (q+p)=y q) (n : Nat) :
    ∀ q,b≤q → y (q+(n*p:Nat))=y q := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro q fit
    rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
    exact (per (q+(n*p:Nat)) (by omega)).trans (ih q fit)

theorem pair_from_plateau {x : Int→Bool} {b : Int} {p : Nat} (k : Nat)
    (per : ∀ q,b≤q → evol x 1 (q+p)=evol x 1 q)
    (q : Int) (hq : b-1≤q)
    (finite : ∀ s,run (pull (evol x 1) q p) (k+4) s=run (pull (evol x 1) q p) 4 s) :
    pairAt x (q+(k*p:Nat))=pairAt x q := by
  let y := evol x 1
  let f := pull y q p
  let states := fun n : Nat => pairAt x (q+(n*p:Nat))
  have chain (n : Nat) : f (states (n+1))=states n := by
    change pull y q p (pairAt x (q+((n+1)*p:Nat)))=pairAt x (q+(n*p:Nat))
    have same := pull_shift y q (n*p:Nat) p (pairAt x (q+((n+1)*p:Nat)))
      (fun r hr=>repeat_image_period per n r (by omega))
    rw [←same,show q+((n+1)*p:Nat)=q+(n*p:Nat)+p by
      rw [Nat.succ_mul,Int.natCast_add,Int.add_assoc]]
    exact pull_actual x (q+(n*p:Nat)) p
  simpa [states] using backward_period f states k finite chain 0

/-- A right-infinite image of period p forces a period dividing 12p
throughout its preimage one cell left of the image boundary. -/
theorem preimage_period {x : Int→Bool} {b : Int} {p : Nat}
    (per : ∀ q,b≤q → evol x 1 (q+p)=evol x 1 q) :
    ∀ q,b-1≤q → x (q+(12*p:Nat))=x q := by
  intro q hq
  exact congrArg Prod.fst (pair_from_plateau 12 per q hq (plateau _))

/-- Rule 30's retreat merges two black-first pairs, so six copies of the
image period already suffice, even at the initial right-side cut. -/
theorem preimage_period_six {x : Int→Bool} {b : Int} {p : Nat}
    (per : ∀ q,b≤q → evol x 1 (q+p)=evol x 1 q) :
    ∀ q,b-1≤q → x (q+(6*p:Nat))=x q := by
  cases p with
  | zero => simp
  | succ p =>
    intro q hq
    exact congrArg Prod.fst (pair_from_plateau 6 per q hq
      (plateau_of_collision _ (pull_collision (evol x 1) q p)))

theorem no01_plateau :
    ∀ (a₀ a₁ b₀ b₁ c₀ c₁ s₀ s₁ : Bool),
      (a₀,a₁) ≠ (false,true) → (b₀,b₁) ≠ (false,true) → (c₀,c₁) ≠ (false,true) →
      run (choose (a₀,a₁) (b₀,b₁) (c₀,c₁) (c₀,c₁)) 6 (s₀,s₁) =
      run (choose (a₀,a₁) (b₀,b₁) (c₀,c₁) (c₀,c₁)) 4 (s₀,s₁) := by
  decide +kernel

theorem plateau_of_white (f : Pair→Pair) (same : f (true,false)=f (true,true))
    (excludes : ∀ s,f s≠(false,true)) (s : Pair) : run f 6 s=run f 4 s := by
  let a := f (false,false)
  let b := f (false,true)
  let c := f (true,false)
  have tab : choose a b c c=f := by
    funext q
    obtain ⟨q₀,q₁⟩ := q
    cases q₀ <;> cases q₁ <;> try rfl
    exact same
  rcases s with ⟨s₀,s₁⟩
  rw [←tab]
  exact no01_plateau a.1 a.2 b.1 b.2 c.1 c.2 s₀ s₁ (excludes _) (excludes _) (excludes _)

theorem pull_white_range {y : Int→Bool} {a : Int} (white : y (a+1)=false)
    (n : Nat) (s : Pair) : pull y a (n+1) s≠(false,true) := by
  rw [pull,white]
  obtain ⟨l,r⟩ := pull y (a+1) n s
  cases l <;> cases r <;> decide

/-- A white bit in the periodic image eliminates the three-cycles.
The entire right ancestor has period 2p, including the expanded boundary. -/
theorem preimage_period_double {x : Int→Bool} {b : Int} {p : Nat}
    (per : ∀ q,b≤q → evol x 1 (q+p)=evol x 1 q)
    (white : ∃ r,b≤r ∧ evol x 1 r=false) :
    ∀ q,b-1≤q → x (q+(2*p:Nat))=x q := by
  cases p with
  | zero => simp
  | succ p =>
    intro q fit
    obtain ⟨r,rfit,wr⟩ := white
    let n := (q-(r-1)).toNat
    let a : Int := r-1+(n*(p+1):Nat)
    have ahead : q≤a := by
      have size := Nat.le_mul_of_pos_right n (show 0<p+1 by omega)
      have cast : ((n*(p+1):Nat):Int)=(n:Int)*((p:Int)+1) := by simp
      have exactSize : (n:Int)≤(n:Int)*((p:Int)+1) := by
        rw [←cast]
        exact Int.ofNat_le.mpr size
      dsimp [a,n] at exactSize ⊢
      omega
    have zero : evol x 1 (a+1)=false := by
      rw [show a+1=r+(n*(p+1):Nat) by dsimp [a]; omega,
        repeat_image_period per n r rfit,wr]
    have pair := pair_from_plateau 2 per a (by omega)
      (plateau_of_white _ (pull_collision (evol x 1) a p) (pull_white_range zero p))
    let d := (a-q).toNat
    let δ : Nat := 2*(p+1)
    have reach : q+d=a := by dsimp [d]; omega
    have lhs := pull_actual x (q+δ) d
    rw [show q+(δ:Int)+d=a+δ by omega,pair,
      pull_shift (evol x 1) q δ d (pairAt x a)
        (fun u hu=>repeat_image_period per 2 u (by omega)),
      ←reach,pull_actual x q d] at lhs
    exact (congrArg Prod.fst lhs).symm

theorem pull_congr {y z : Int→Bool} (p : Int) (n : Nat) (s : Pair)
    (eq : ∀ q,p+1≤q → y q=z q) : pull y p n s=pull z p n s := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [pull]
    rw [eq (p+1) (by omega),ih (p+1) (fun q h=>eq q (by omega))]

/-- For one fixed periodic right image, the two bits at its expanded cut
determine the entire right preimage. There are at most four candidates. -/
theorem preimage_anchors_unique {x z : Int→Bool} {b : Int} {p : Nat} (pos : 0<p)
    (per : ∀ q,b≤q → evol x 1 (q+p)=evol x 1 q)
    (common : ∀ q,b≤q → evol x 1 q=evol z 1 q)
    (left : x (b-1)=z (b-1)) (right : x b=z b) :
    ∀ q,b-1≤q → x q=z q := by
  have perZ (q : Int) (fit : b≤q) : evol z 1 (q+p)=evol z 1 q := by
    rw [←common (q+p) (by omega),←common q fit,per q fit]
  let P := 12*p
  have multiples (w : Int→Bool)
      (h : ∀ r,b-1≤r → w (r+P)=w r) (n : Nat) (r : Int) (fit : b-1≤r) :
      w (r+(n*P:Nat))=w r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc,h _ (by omega),ih]
  intro q fit
  let n := (q-(b-1)).toNat
  let endPos : Int := b-1+(n*P:Nat)
  have past : q≤endPos := by
    have cap := Nat.le_mul_of_pos_right n (show 0<P by dsimp [P]; omega)
    dsimp [endPos,n] at *
    omega
  have sx : pairAt x endPos=pairAt x (b-1) := by
    unfold pairAt
    rw [show endPos+1=b+(n*P:Nat) by dsimp [endPos]; omega]
    rw [show endPos=b-1+(n*P:Nat) from rfl,
      multiples x (preimage_period per) n _ (by omega),
      multiples x (preimage_period per) n _ (by omega)]
    simp only [show b-1+1=b by omega]
  have sz : pairAt z endPos=pairAt z (b-1) := by
    unfold pairAt
    rw [show endPos+1=b+(n*P:Nat) by dsimp [endPos]; omega]
    rw [show endPos=b-1+(n*P:Nat) from rfl,
      multiples z (preimage_period perZ) n _ (by omega),
      multiples z (preimage_period perZ) n _ (by omega)]
    simp only [show b-1+1=b by omega]
  have same : pairAt x endPos=pairAt z endPos := by
    rw [sx,sz]
    simp only [pairAt,left,show b-1+1=b by omega,right]
  let d := (endPos-q).toNat
  have place : q+d=endPos := by dsimp [d]; omega
  have compare := pull_congr (y:=evol x 1) (z:=evol z 1) q d (pairAt x endPos)
    (fun r h=>common r (by omega))
  rw [same,←place,pull_actual z q d] at compare
  rw [place,←same,←place,pull_actual x q d] at compare
  exact congrArg Prod.fst compare

theorem ancestor_of_preimage (k : Nat)
    (one : ∀ {x : Int→Bool} {b : Int} {p : Nat},
      (∀ q,b≤q → evol x 1 (q+p)=evol x 1 q) →
      ∀ q,b-1≤q → x (q+(k*p:Nat))=x q)
    {x : Int→Bool} (d : Nat) (b : Int) (p : Nat)
    (per : ∀ q,b≤q → evol x d (q+p)=evol x d q) :
    ∀ q,b-d≤q → x (q+(k^d*p:Nat))=x q := by
  induction d generalizing x b p with
  | zero => simpa [evol] using per
  | succ d ih =>
    have tail := ih b p (x:=evol x 1) (fun q h=>by
      rw [Rule30ZeroBoundaryBarriers.evol_restart,Rule30ZeroBoundaryBarriers.evol_restart]
      simpa [Nat.add_comm] using per q h)
    intro q edge
    have hs := one tail q (by omega)
    simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hs

theorem ancestral_period {x : Int→Bool} (d : Nat) (b : Int) (p : Nat)
    (per : ∀ q,b≤q → evol x d (q+p)=evol x d q) :
    ∀ q,b-d≤q → x (q+(12^d*p:Nat))=x q :=
  ancestor_of_preimage 12 preimage_period d b p per

/-- An image periodic on a half-line at depth d has its original row
periodic with period 6^d p at the explicitly expanded boundary. -/
theorem ancestral_period_six {x : Int→Bool} (d : Nat) (b : Int) (p : Nat)
    (per : ∀ q,b≤q → evol x d (q+p)=evol x d q) :
    ∀ q,b-d≤q → x (q+(6^d*p:Nat))=x q :=
  ancestor_of_preimage 6 preimage_period_six d b p per

def blackRetreat (s : Pair) : Pair := (Bool.xor true (s.1||s.2),s.1)

theorem black_plateau : ∀ a b : Bool,
    run blackRetreat 7 (a,b)=run blackRetreat 4 (a,b) := by decide +kernel

theorem black_image_period_three {x : Int→Bool} {b : Int}
    (black : ∀ q,b≤q → evol x 1 q=true) :
    ∀ q,b-1≤q → x (q+3)=x q := by
  intro q fit
  have per (r : Int) (h : b≤r) : evol x 1 (r+(1:Nat))=evol x 1 r := by
    rw [black _ (by omega),black r h]
  have map : pull (evol x 1) q 1=blackRetreat := by
    funext s
    simp only [pull,blackRetreat,black (q+1) (by omega)]
  have pair := pair_from_plateau 3 per q fit (fun s=>by
    rw [map]
    exact black_plateau s.1 s.2)
  exact congrArg Prod.fst pair

theorem black_to_white : ∀ d q,evol (fun _ : Int=>true) (d+1) q=false
  | 0, _ => rfl
  | d+1, q => by
    change rule (evol (fun _=>true) (d+1) (q-1))
      (evol (fun _=>true) (d+1) q) (evol (fun _=>true) (d+1) (q+1))=false
    rw [black_to_white d (q-1),black_to_white d q,black_to_white d (q+1)]
    rfl

/-- At positive depth d+1, a completely black right half-line has a
preimage of spatial period dividing 3·2^d on the expanded right half-line. -/
theorem black_image_ancestry {x : Int→Bool} (d : Nat) (b : Int)
    (black : ∀ q,b≤q → evol x (d+1) q=true) :
    ∀ q,b-(d+1:Nat)≤q → x (q+(3*2^d:Nat))=x q := by
  induction d generalizing x b with
  | zero =>
    intro q hq
    exact black_image_period_three black q hq
  | succ d ih =>
    have last (q : Int) (fit : b≤q) : evol (evol x 1) (d+1) q=true := by
      rw [Rule30ZeroBoundaryBarriers.evol_restart,
        show 1+(d+1)=d+1+1 by omega]
      exact black q fit
    have periodic := ih (x:=evol x 1) b last
    have white : ∃ r,b-(d+1:Nat)≤r ∧ evol x 1 r=false := by
      apply Classical.byContradiction
      intro none
      have allBlack (q : Int) (edge : b-(d+1:Nat)≤q) : evol x 1 q=true := by
        cases h : evol x 1 q
        · exact (none ⟨q,edge,h⟩).elim
        · rfl
      let r : Int := b+(d+1:Nat)
      have identical := Rule30LightCone.evol_window (x:=fun _=>true) (x':=evol x 1)
        (t:=d+1) (p:=r) (fun q near _=>allBlack q (by dsimp [r] at near; omega))
      rw [last r (by dsimp [r]; omega),black_to_white] at identical
      contradiction
    intro q fit
    have doubled := preimage_period_double periodic white q (by omega)
    simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using doubled

end Ruliology.CellularAutomata.Rule30PeriodicRightPreimage
