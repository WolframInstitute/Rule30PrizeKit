module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Quadratic left-permutive elementary rules: ANF classification and weight-1 collapse

Complete algebraic normal form (ANF) classification of all eight quadratic
left-permutive elementary cellular automata
`qlpRule γ α β l c r = l ⊕ γ ⊕ α c ⊕ β r ⊕ c r`, together with exact
single-seed center collapse for all four weight-1 rules.

1. **Weight dichotomy and complement conjugacy:**
   The nonlinear part `γ ⊕ α c ⊕ β r ⊕ c r` has truth-table weight `1` or `3`
   (`weight_is_one_or_three`), partitioning the eight rules into weight `1`
   (`{120, 180, 210, 225}`) and weight `3` (`{30, 45, 75, 135}`)
   (`parameter_code_table`, `weight_code_table`). Color-complement conjugation
   obeys the exact parameter law `conjugate (qlpRule γ α β) = qlpRule (γ ⊕ α ⊕ β ⊕ 1) (!α) (!β)`
   (`qlp_complement_parameter_law`), pairing `120 ↔ 225`, `180 ↔ 210`, `30 ↔ 135`,
   and `45 ↔ 75` (`exact_complement_pairings`).

2. **Exact single-seed collapse across all four weight-1 rules:**
   Starting from the single black cell `singleSeed x = decide (x = 0)`:
   - Rule 120 has support `{t}` (`rule120_exact_single_seed`), so its center is
     `false` for all `t ≥ 1` (`rule120_center_zero`).
   - Rule 180 follows the exact two-tick glider `row180Even`/`row180Odd`
     (`rule180_even_odd_exact`), leaving `x ≤ 0` white for all `t ≥ 2`
     (`rule180_center_zero`).
   - Rule 210 vanishes on the odd checkerboard `t + x ≡ 1 (mod 2)`
     (`rule210_checkerboard`), agrees with Rule 90 on every step
     (`rule210_is_rule90_step`), is spatially symmetric
     (`rule210_spatially_symmetric`), and has center `false` for all `t ≥ 1`
     (`rule210_center_zero`).
   - Rule 225 is complement-conjugate to Rule 120 (`rule225_complement_evolution`),
     forcing its single-seed center to be `true` for all `t ≥ 5`
     (`rule225_center_one_from_five`).

This is a structural classification separating the weight-1 quadratic left-permutive
family from the weight-3 family containing Rule 30; Problem 1 remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive

def bxor (a b : Bool) : Bool := Bool.xor a b

/-- All eight quadratic left-permutive elementary rules, in ANF coordinates. -/
def qlpRule (gamma alpha beta l c r : Bool) : Bool :=
  bxor l (bxor gamma (bxor (alpha && c) (bxor (beta && r) (c && r))))

def nonlinear (gamma alpha beta c r : Bool) : Bool :=
  bxor gamma (bxor (alpha && c) (bxor (beta && r) (c && r)))

def bval (b : Bool) : Nat := if b then 1 else 0

def nonlinearWeight (gamma alpha beta : Bool) : Nat :=
  bval (nonlinear gamma alpha beta false false) +
  bval (nonlinear gamma alpha beta false true) +
  bval (nonlinear gamma alpha beta true false) +
  bval (nonlinear gamma alpha beta true true)

def wolframCode (f : Bool → Bool → Bool → Bool) : Nat :=
  bval (f false false false) + 2*bval (f false false true) +
  4*bval (f false true false) + 8*bval (f false true true) +
  16*bval (f true false false) + 32*bval (f true false true) +
  64*bval (f true true false) + 128*bval (f true true true)

def qlpCode (gamma alpha beta : Bool) : Nat :=
  wolframCode (qlpRule gamma alpha beta)

theorem weight_is_one_or_three (gamma alpha beta : Bool) :
    nonlinearWeight gamma alpha beta = 1 ∨ nonlinearWeight gamma alpha beta = 3 := by
  cases gamma <;> cases alpha <;> cases beta <;> decide

theorem parameter_code_table :
    qlpCode false false false = 120 ∧
    qlpCode false false true = 210 ∧
    qlpCode false true false = 180 ∧
    qlpCode false true true = 30 ∧
    qlpCode true false false = 135 ∧
    qlpCode true false true = 45 ∧
    qlpCode true true false = 75 ∧
    qlpCode true true true = 225 := by decide

theorem weight_code_table :
    (∀ γ α β, nonlinearWeight γ α β = 1 →
      qlpCode γ α β = 120 ∨ qlpCode γ α β = 180 ∨
      qlpCode γ α β = 210 ∨ qlpCode γ α β = 225) ∧
    (∀ γ α β, nonlinearWeight γ α β = 3 →
      qlpCode γ α β = 30 ∨ qlpCode γ α β = 45 ∨
      qlpCode γ α β = 75 ∨ qlpCode γ α β = 135) := by
  constructor <;> intro γ α β <;> cases γ <;> cases α <;> cases β <;> decide

def conjugate (f : Bool → Bool → Bool → Bool) (l c r : Bool) : Bool :=
  !(f (!l) (!c) (!r))

theorem qlp_complement_parameter_law (γ α β l c r : Bool) :
    conjugate (qlpRule γ α β) l c r =
      qlpRule (γ ^^ α ^^ β ^^ true) (!α) (!β) l c r := by
  cases γ <;> cases α <;> cases β <;> cases l <;> cases c <;> cases r <;> decide

theorem exact_complement_pairings :
    conjugate (qlpRule false false false) = qlpRule true true true ∧
    conjugate (qlpRule false true false) = qlpRule false false true ∧
    conjugate (qlpRule false true true) = qlpRule true false false ∧
    conjugate (qlpRule true false true) = qlpRule true true false := by
  constructor
  · funext l c r
    simpa using qlp_complement_parameter_law false false false l c r
  constructor
  · funext l c r
    simpa using qlp_complement_parameter_law false true false l c r
  constructor
  · funext l c r
    simpa using qlp_complement_parameter_law false true true l c r
  · funext l c r
    simpa using qlp_complement_parameter_law true false true l c r

def singleSeed (x : Int) : Bool := decide (x = 0)

def evolve (rule : Bool → Bool → Bool → Bool) (initial : Int → Bool) : Nat → Int → Bool
  | 0, x => initial x
  | t+1, x => rule (evolve rule initial t (x-1)) (evolve rule initial t x)
      (evolve rule initial t (x+1))

theorem evolve_next (rule : Bool → Bool → Bool → Bool) (initial : Int → Bool)
    (t : Nat) (x : Int) :
    evolve rule initial (t+1) x =
      rule (evolve rule initial t (x-1)) (evolve rule initial t x)
        (evolve rule initial t (x+1)) := rfl

def rule120 (l c r : Bool) : Bool := bxor l (c && r)
def rule180 (l c r : Bool) : Bool := bxor l (c && !r)
def rule210 (l c r : Bool) : Bool := bxor l (!c && r)
def rule225 (l c r : Bool) : Bool := bxor l (!c && !r)

theorem named_rule_codes :
    wolframCode rule120 = 120 ∧ wolframCode rule180 = 180 ∧
    wolframCode rule210 = 210 ∧ wolframCode rule225 = 225 := by decide

theorem named_rules_are_wt_one :
    (∃ γ α β, qlpCode γ α β=120 ∧ nonlinearWeight γ α β=1) ∧
    (∃ γ α β, qlpCode γ α β=180 ∧ nonlinearWeight γ α β=1) ∧
    (∃ γ α β, qlpCode γ α β=210 ∧ nonlinearWeight γ α β=1) ∧
    (∃ γ α β, qlpCode γ α β=225 ∧ nonlinearWeight γ α β=1) := by
  exact ⟨⟨false,false,false,rfl,rfl⟩,
         ⟨false,true,false,rfl,rfl⟩,
         ⟨false,false,true,rfl,rfl⟩,
         ⟨true,true,true,rfl,rfl⟩⟩

theorem rule120_exact_single_seed (t : Nat) :
    ∀ x, evolve rule120 singleSeed t x = decide (x=(t:Int)) := by
  induction t with
  | zero => intro x; simp [evolve,singleSeed]
  | succ t ih =>
    intro x
    by_cases hx : x=(t+1:Int)
    · subst x
      simp [evolve,rule120,bxor,ih] <;> omega
    · have hleft : x-1 ≠ (t:Int) := by omega
      have hboth : ¬ (x=(t:Int) ∧ x+1=(t:Int)) := by omega
      simp [evolve,rule120,bxor,ih,hx,hleft] <;> omega

theorem rule120_center_zero (t : Nat) (late : 1≤t) :
    evolve rule120 singleSeed t 0=false := by
  have hn : (0:Int) ≠ (t:Int) := by omega
  simpa [hn] using rule120_exact_single_seed t 0

def row180Even (k : Nat) : Int → Bool := fun x => decide (x=(2*k:Int))
def row180Odd (k : Nat) : Int → Bool := fun x =>
  decide (x=(2*k:Int) ∨ x=(2*k+1:Int))

private theorem decide_disjunction (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

private theorem decisions_disjoint (x u v : Int) (h : u ≠ v) :
    (decide (x=u) && decide (x=v)) = false := by
  by_cases a : x=u
  · have b : x≠v := fun eq => h (a.symm.trans eq)
    rw [decide_eq_true a,decide_eq_false b]
    rfl
  · rw [decide_eq_false a]
    rfl

private theorem rule180_step_even_at (q x : Int) :
    rule180 (decide (x-1=q)) (decide (x=q)) (decide (x+1=q)) =
      decide (x=q ∨ x=q+1) := by
  simp only [show x-1=q ↔ x=q+1 by omega,show x+1=q ↔ x=q-1 by omega,decide_disjunction]
  exact (by decide : ∀ a b c : Bool,
    (b && a)=false → (b && c)=false → rule180 c b a = (b||c))
    _ _ _ (decisions_disjoint x q (q-1) (by omega))
    (decisions_disjoint x q (q+1) (by omega))

private theorem rule180_step_odd_at (q x : Int) :
    rule180 (decide (x-1=q ∨ x-1=q+1)) (decide (x=q ∨ x=q+1))
      (decide (x+1=q ∨ x+1=q+1)) = decide (x=q+2) := by
  simp only [show x-1=q ↔ x=q+1 by omega,show x-1=q+1 ↔ x=q+2 by omega,
    show x+1=q ↔ x=q-1 by omega,show x+1=q+1 ↔ x=q by omega]
  simp only [decide_disjunction]
  exact (by decide : ∀ a b c d : Bool, (a && c)=false → (a && d)=false →
    (b && c)=false → (b && d)=false → (c && d)=false →
    rule180 (c||d) (b||c) (a||b) = d)
    _ _ _ _
    (decisions_disjoint x (q-1) (q+1) (by omega))
    (decisions_disjoint x (q-1) (q+2) (by omega))
    (decisions_disjoint x q (q+1) (by omega))
    (decisions_disjoint x q (q+2) (by omega))
    (decisions_disjoint x (q+1) (q+2) (by omega))

theorem rule180_even_odd_exact (k : Nat) :
    (∀ x, evolve rule180 singleSeed (2*k) x = row180Even k x) ∧
    (∀ x, evolve rule180 singleSeed (2*k+1) x = row180Odd k x) := by
  induction k with
  | zero =>
      constructor
      · intro x; simp [evolve,row180Even,singleSeed]
      · intro x
        rw [show 2*0+1=1 by rfl,evolve_next]
        simp only [evolve,singleSeed]
        exact rule180_step_even_at 0 x
  | succ k ih =>
      have evenNow : ∀ x, evolve rule180 singleSeed (2*(k+1)) x=row180Even (k+1) x := by
        intro x
        rw [show 2*(k+1)=(2*k+1)+1 by omega,evolve_next]
        rw [ih.2 (x-1),ih.2 x,ih.2 (x+1)]
        exact rule180_step_odd_at (2*k:Int) x
      constructor
      · exact evenNow
      · intro x
        rw [evolve_next,evenNow (x-1),evenNow x,evenNow (x+1)]
        exact rule180_step_even_at (2*(k+1):Int) x


/-- Locality: after `t` Rule 30-type updates, a cell depends only on its
radius-`t` initial interval. -/
theorem evolve_locality (r : Bool → Bool → Bool → Bool) (f g : Int → Bool)
    (t : Nat) (x : Int)
    (agree : ∀ y, x-(t:Int)≤y → y≤x+(t:Int) → f y=g y) :
    evolve r f t x=evolve r g t x := by
  induction t generalizing x with
  | zero => simpa [evolve] using agree x (by omega) (by omega)
  | succ t ih =>
      simp only [evolve]
      rw [ih (x-1) (by intro y lo hi; apply agree y <;> omega),
          ih x (by intro y lo hi; apply agree y <;> omega),
          ih (x+1) (by intro y lo hi; apply agree y <;> omega)]

def zeroConfig : Int → Bool := fun _ => false
def oneConfig : Int → Bool := fun _ => true

theorem rule180_left_vacuum_at_two : ∀ x≤0, evolve rule180 singleSeed 2 x=false := by
  intro x hx
  by_cases hfar : x≤ -3
  · have locality := evolve_locality rule180 singleSeed zeroConfig 2 x
      (by intro y lo hi; simp [zeroConfig,singleSeed]; omega)
    rw [locality]
    simp [evolve,zeroConfig,rule180,bxor]
  · have bounds : -2≤x ∧ x≤0 := by omega
    have cases : x = -2 ∨ x = -1 ∨ x = 0 := by omega
    rcases cases with h|h|h <;> subst x <;> decide

theorem rule180_left_vacuum_forever (t : Nat) :
    (∀ x≤0, evolve rule180 singleSeed (t+2) x=false) := by
  induction t with
  | zero => exact rule180_left_vacuum_at_two
  | succ t ih =>
      intro x hx
      rw [show (t+1)+2=(t+2)+1 by omega,evolve_next]
      have l := ih (x-1) (by omega)
      have c := ih x hx
      simp [rule180,bxor,l,c]

theorem rule180_center_zero (t : Nat) (late : 2≤t) :
    evolve rule180 singleSeed t 0=false := by
  obtain ⟨k,eqt⟩ := Nat.exists_eq_add_of_le late
  have h := rule180_left_vacuum_forever k 0 (by omega)
  have eq' : t=k+2 := by omega
  rw [eq']
  simpa using h

private theorem emod_two_bounds (z : Int) :
    0≤Int.emod z 2 ∧ Int.emod z 2<2 := by
  constructor
  · exact Int.emod_nonneg z (by decide)
  · exact Int.emod_lt_of_pos z (by decide)

private theorem emod_two_add_one_eq_one (z : Int)
    (h : Int.emod (z+1) 2=1) : Int.emod z 2=0 := by
  have b := emod_two_bounds z
  have h' : Int.emod (Int.emod z 2 + 1) 2=1 := by
    calc
      Int.emod (Int.emod z 2 + 1) 2 = Int.emod (z+1) 2 := Int.emod_add_emod z 2 1
      _ = 1 := h
  have choices : Int.emod z 2=0 ∨ Int.emod z 2=1 := by omega
  rcases choices with hz|hz
  · exact hz
  · rw [hz] at h'
    have h22 : Int.emod (2:Int) 2=0 := by decide
    rw [show (1:Int)+1=2 by decide,h22] at h'
    contradiction

private theorem emod_two_sub_one_of_zero (z : Int)
    (h : Int.emod z 2=0) : Int.emod (z-1) 2=1 := by
  have heq : z-1=z+(-1) := by omega
  rw [heq]
  calc
    Int.emod (z+(-1)) 2 = Int.emod (Int.emod z 2 + (-1)) 2 := (Int.emod_add_emod z 2 (-1)).symm
    _ = 1 := by rw [h]; decide

private theorem emod_two_add_one_of_zero (z : Int)
    (h : Int.emod z 2=0) : Int.emod (z+1) 2=1 := by
  calc
    Int.emod (z+1) 2 = Int.emod (Int.emod z 2 + 1) 2 := (Int.emod_add_emod z 2 1).symm
    _ = 1 := by rw [h]; decide

/-- Rule 210 has a checkerboard of zeros: the cells with `t+x` odd vanish. -/
theorem rule210_checkerboard (t : Nat) :
    ∀ x, Int.emod ((t:Int)+x) 2=1 → evolve rule210 singleSeed t x=false := by
  induction t with
  | zero =>
      intro x hx
      have hn : x≠0 := by
        intro h
        subst x
        have hzero : Int.emod (0:Int) 2=0 := Int.zero_emod 2
        change Int.emod (0:Int) 2=1 at hx
        rw [hzero] at hx
        contradiction
      simp [evolve,singleSeed,hn]
  | succ t ih =>
      intro x hx
      have hz : Int.emod ((t:Int)+x) 2=0 := by
        have hcast : ((↑(t+1):Int)) = (↑t:Int)+1 := by
          rw [Int.natCast_add]
          simp
        rw [hcast] at hx
        have hsum : (t:Int)+1+x=((t:Int)+x)+1 := by omega
        rw [hsum] at hx
        exact emod_two_add_one_eq_one _ hx
      have hl : Int.emod ((t:Int)+(x-1)) 2=1 := by
        have heq : (t:Int)+(x-1)=((t:Int)+x)-1 := by omega
        rw [heq]
        exact emod_two_sub_one_of_zero _ hz
      have hr : Int.emod ((t:Int)+(x+1)) 2=1 := by
        have heq : (t:Int)+(x+1)=((t:Int)+x)+1 := by omega
        rw [heq]
        exact emod_two_add_one_of_zero _ hz
      have leftZero := ih (x-1) hl
      have rightZero := ih (x+1) hr
      rw [evolve_next]
      simp [rule210,bxor,leftZero,rightZero]

theorem rule210_is_rule90_step (t : Nat) (x : Int) :
    evolve rule210 singleSeed (t+1) x =
      bxor (evolve rule210 singleSeed t (x-1)) (evolve rule210 singleSeed t (x+1)) := by
  have b0 := emod_two_bounds ((t:Int)+x)
  have hparity : Int.emod ((t:Int)+x) 2=0 ∨ Int.emod ((t:Int)+x) 2=1 := by omega
  rcases hparity with he|ho
  · have rz : evolve rule210 singleSeed t (x+1)=false := by
      apply rule210_checkerboard
      have heq : (t:Int)+(x+1)=((t:Int)+x)+1 := by omega
      rw [heq]
      exact emod_two_add_one_of_zero _ he
    rw [evolve_next,rz]
    simp [rule210,bxor]
  · have cz : evolve rule210 singleSeed t x=false := by
      apply rule210_checkerboard
      exact ho
    rw [evolve_next,cz]
    simp [rule210,bxor]

theorem rule210_spatially_symmetric (t : Nat) :
    ∀ x, evolve rule210 singleSeed t (-x)=evolve rule210 singleSeed t x := by
  induction t with
  | zero => intro x; simp [evolve,singleSeed]
  | succ t ih =>
      intro x
      rw [rule210_is_rule90_step,rule210_is_rule90_step]
      have hp := ih (x+1)
      have hm := ih (x-1)
      have hp' : evolve rule210 singleSeed t (-x-1)=evolve rule210 singleSeed t (x+1) := by
        have heq : -(x+1)=-x-1 := by omega
        rw [← heq]
        exact hp
      have hm' : evolve rule210 singleSeed t (-x+1)=evolve rule210 singleSeed t (x-1) := by
        have heq : -(x-1)=-x+1 := by omega
        rw [← heq]
        exact hm
      rw [hp',hm']
      exact Bool.xor_comm _ _

theorem rule210_center_zero (t : Nat) (late : 1≤t) :
    evolve rule210 singleSeed t 0=false := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  rw [rule210_is_rule90_step]
  have sym := rule210_spatially_symmetric n 1
  change bxor (evolve rule210 singleSeed n (-1)) (evolve rule210 singleSeed n 1)=false
  rw [sym]
  simp [bxor]

/-- Complementing a Rule 120 row conjugates its evolution to Rule 225. -/
theorem rule225_local_conjugacy (l c r : Bool) :
    rule225 l c r = !(rule120 (!l) (!c) (!r)) := by
  cases l <;> cases c <;> cases r <;> decide

theorem rule225_complement_evolution (t : Nat) :
    ∀ x, evolve rule225 singleSeed t x =
      !(evolve rule120 (fun y => !singleSeed y) t x) := by
  induction t with
  | zero => intro x; simp [evolve]
  | succ t ih =>
      intro x
      rw [evolve_next,evolve_next,ih (x-1),ih x,ih (x+1)]
      cases (evolve rule120 (fun y => !singleSeed y) t (x-1)) <;>
      cases (evolve rule120 (fun y => !singleSeed y) t x) <;>
      cases (evolve rule120 (fun y => !singleSeed y) t (x+1)) <;>
      decide

theorem rule120_complement_left_zero_at_five :
    ∀ x≤0, evolve rule120 (fun y => !singleSeed y) 5 x=false := by
  intro x hx
  by_cases hfar : x≤ -6
  · have locality := evolve_locality rule120 (fun y => !singleSeed y) oneConfig 5 x
      (by intro y lo hi; simp [oneConfig,singleSeed]; omega)
    rw [locality]
    simp [evolve,oneConfig,rule120,bxor]
  · have bounds : -5≤x ∧ x≤0 := by omega
    have cases : x=-5 ∨ x=-4 ∨ x=-3 ∨ x=-2 ∨ x=-1 ∨ x=0 := by omega
    rcases cases with h|h|h|h|h|h <;> subst x <;> decide

theorem rule120_complement_left_zero_forever (t : Nat) :
    ∀ x≤0, evolve rule120 (fun y => !singleSeed y) (t+5) x=false := by
  induction t with
  | zero => exact rule120_complement_left_zero_at_five
  | succ t ih =>
      intro x hx
      rw [show (t+1)+5=(t+5)+1 by omega,evolve_next]
      have l := ih (x-1) (by omega)
      have c := ih x hx
      simp [rule120,bxor,l,c]

theorem rule225_center_one_from_five (t : Nat) (late : 5≤t) :
    evolve rule225 singleSeed t 0=true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le late
  have h := rule120_complement_left_zero_forever k 0 (by omega)
  rw [show 5+k=k+5 by omega]
  rw [rule225_complement_evolution (k+5) 0]
  simpa using h

end Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive
