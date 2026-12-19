module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Exact min-plus compression for the two-column eastern repair relaxation

In this relaxation of physical Rule 30, the first eastern column update is
mandatory, the second may be repaired at cost 1, and the third eastern bit is
free (`one_step_exact`).

- `block_two_period`, `block_reduce`, `initial_tables`: the min-plus transfer
  matrix over runs of `n` consecutive black ticks stabilizes to period 2 at
  `n = 4`.
- `three_state_normalization` and `three_cost_states_distinguished`: after every
  feasible block the residual cost vector normalizes to exactly three
  distinguishable states.
- `parity_obstruction` and `endpoint_deletions`: the nonlocal family
  `1220(20)^k0` costs exactly 1 repair for even `k` and 0 for odd `k`, while
  deleting either endpoint block drops the cost to 0 at every length.
- `exact_repair_budget`: the matrix computes the exact optimum over all
  coherent control histories (`LegalBlock`) for arbitrarily long black runs.

Partial structural result; no prize problem is claimed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TwoColumnRepair

set_option autoImplicit false

abbrev Cost := Option Nat
abbrev State := Fin 4
abbrev Matrix := State → State → Cost

def plus : Cost → Cost → Cost
  | some a, some b => some (a+b)
  | _, _ => none

def best : Cost → Cost → Cost
  | some a, some b => some (min a b)
  | none, b => b
  | a, none => a

def e (s : State) : Bool := decide (2 ≤ s.val)
def f (s : State) : Bool := decide (s.val % 2 = 1)
def pack (east second : Bool) : State :=
  ⟨2*east.toNat+second.toNat, by cases east <;> cases second <;> decide⟩

def repair (s t : State) (third : Bool) : Nat :=
  (decide (f t ≠ (e s ^^ (f s || third))) : Bool).toNat

def edge (center : Bool) (s t : State) : Cost :=
  if e t = (center ^^ (e s || f s)) then
    some ((f s && decide (f t = e s)).toNat)
  else none

/-- This is the least one-step repair among both choices of the third bit. -/
theorem one_step_exact : ∀ (c : Bool) (s t : State),
    edge c s t =
      if e t = (c ^^ (e s || f s)) then
        some (min (repair s t false) (repair s t true))
      else none := by decide

def mul (a b : Matrix) (s t : State) : Cost :=
  best (best (plus (a s 0) (b 0 t)) (plus (a s 1) (b 1 t)))
       (best (plus (a s 2) (b 2 t)) (plus (a s 3) (b 3 t)))

def block (black : Nat) : Matrix :=
  List.foldl (fun m c => mul m (edge c)) (edge false) (List.replicate black true)

private theorem replicate_snoc {α : Type} (x : α) (n : Nat) :
    List.replicate (n+1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change x :: List.replicate (n+1) x = (x::List.replicate n x) ++ [x]
    rw [ih]
    rfl

private theorem block_succ (n : Nat) : block (n+1) = mul (block n) (edge true) := by
  unfold block
  rw [replicate_snoc, List.foldl_append]
  rfl

private theorem periods_at_four : ∀ s t : State, block 6 s t = block 4 s t := by decide

/-- The entire matrix repeats every two black ticks once there are four. -/
theorem block_two_period (n : Nat) (hn : 4 ≤ n) : block (n+2) = block n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 4≤n
    · rw [show n+1+2=(n+2)+1 by omega, block_succ, ih h, ←block_succ]
    · have eq : n+1=4 := by omega
      rw [eq]
      exact funext fun s => funext (periods_at_four s)

theorem block_reduce (n : Nat) : block n = block (if n < 4 then n else 4+n%2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<6
    · have small : (if n < 4 then n else 4+n%2) = n := by
        by_cases short : n<4 <;> simp [short] <;> omega
      rw [small]
    · have prev := block_two_period (n-2) (by omega)
      rw [show n-2+2=n by omega] at prev
      rw [prev, ih (n-2) (by omega)]
      simp only [show ¬ n < 4 by omega, show ¬ (n-2) < 4 by omega, ite_false]
      congr 2
      omega

def listed (rows : List (List Cost)) (s t : State) : Cost :=
  (rows[s.val]?.getD [])[t.val]?.getD none

/-- The six actual tables, in the order (east, second east) =
00, 01, 10, 11. An absent value means the first eastern update is impossible. -/
theorem initial_tables : ∀ s t : State,
    block 0 s t = listed [[some 0,some 0,none,none],
      [none,none,some 1,some 0],[none,none,some 0,some 0],[none,none,some 0,some 1]] s t ∧
    block 1 s t = listed [[some 1,some 0,some 0,some 0],
      [some 0,some 1,none,none],[some 0,some 0,none,none],[some 0,some 0,none,none]] s t ∧
    block 2 s t = listed [[some 0,some 0,some 1,some 1],
      [some 2,some 1,some 0,some 0],[some 1,some 0,some 0,some 0],[some 1,some 0,some 0,some 0]] s t ∧
    block 3 s t = listed [[some 1,some 0,some 0,some 0],
      [some 0,some 0,some 2,some 2],[some 0,some 0,some 1,some 1],[some 0,some 0,some 1,some 1]] s t ∧
    block 4 s t = listed [[some 0,some 0,some 1,some 1],
      [some 1,some 0,some 0,some 0],[some 1,some 0,some 0,some 0],[some 1,some 0,some 0,some 0]] s t ∧
    block 5 s t = listed [[some 1,some 0,some 0,some 0],
      [some 0,some 0,some 1,some 1],[some 0,some 0,some 1,some 1],[some 0,some 0,some 1,some 1]] s t := by
  decide

abbrev PairCosts := Cost × Cost

def update (k : Nat) (a b : Bool) (d : PairCosts) : PairCosts :=
  let step := fun f' => best (plus d.1 (block k (pack a false) (pack b f')))
                              (plus d.2 (block k (pack a true) (pack b f')))
  (step false, step true)

def shift (bump : Nat) (d : PairCosts) : PairCosts :=
  (d.1.map (bump+·), d.2.map (bump+·))

def normalize (d : PairCosts) : Option (Nat × PairCosts) :=
  match best d.1 d.2 with
  | none => none
  | some a => some (a, (d.1.map (·-a), d.2.map (·-a)))

def Free : PairCosts := (some 0, some 0)
def Anchor (b : Bool) : PairCosts := if b then (none, some 0) else (some 0, none)
def Normal (d : PairCosts) : Prop :=
  d = Free ∨ d = (some 0,some 1) ∨ d = (some 1,some 0)
instance (d : PairCosts) : Decidable (Normal d) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def CheckUpdate (d : PairCosts) (limit : Nat) (k : Fin 6) (a b : Bool) : Prop :=
  match normalize (update k.val a b d) with
  | none => update k.val a b d = (none,none)
  | some (cost, residual) => cost ≤ limit ∧ Normal residual ∧
      shift cost residual = update k.val a b d
instance (d : PairCosts) (limit : Nat) (k : Fin 6) (a b : Bool) :
    Decidable (CheckUpdate d limit k a b) := by unfold CheckUpdate; split <;> infer_instance

private theorem table_normal : ∀ (k : Fin 6) (a b : Bool),
    CheckUpdate Free 1 k a b ∧ CheckUpdate (some 0,some 1) 1 k a b ∧
    CheckUpdate (some 1,some 0) 1 k a b ∧
    CheckUpdate (Anchor false) 2 k a b ∧ CheckUpdate (Anchor true) 2 k a b := by decide

/-- Exact normalization after every feasible block, including the first
block with a pinned second eastern bit. The residual has three states. -/
theorem three_state_normalization (n : Nat) (a b : Bool) (d : PairCosts) :
    (Normal d ∨ ∃ f, d = Anchor f) →
    match normalize (update n a b d) with
    | none => update n a b d = (none,none)
    | some (cost, residual) =>
        cost ≤ (if d.1.isNone || d.2.isNone then 2 else 1) ∧ Normal residual ∧
          shift cost residual = update n a b d := by
  intro hd
  let k := if n < 4 then n else 4+n%2
  have fit : k < 6 := by dsimp [k]; split <;> omega
  have tbl := table_normal ⟨k,fit⟩ a b
  have answer : update n a b d = update k a b d := by
    unfold update
    rw [block_reduce n]
  rw [answer]
  rcases hd with norm | ⟨pin,rfl⟩
  · rcases norm with rfl | rfl | rfl
    · exact tbl.1
    · exact tbl.2.1
    · exact tbl.2.2.1
  · cases pin
    · exact tbl.2.2.2.1
    · exact tbl.2.2.2.2

def toggles (n : Nat) (d : PairCosts) : PairCosts :=
  (List.replicate n ()).foldl (fun d _ => update 1 false false d) d

private theorem toggles_succ (n : Nat) (d : PairCosts) :
    toggles (n+1) d = update 1 false false (toggles n d) := by
  unfold toggles
  rw [replicate_snoc, List.foldl_append]
  rfl

private theorem parity_toggles (n : Nat) :
    toggles n (some 1,some 0) =
      if n%2=0 then (some 1,some 0) else (some 0,some 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [toggles_succ, ih]
    by_cases h : n%2=0
    · rw [ite_eq_left h, ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_right h, ite_eq_left (by omega)]
      rfl

/-- The nonlocal family `1220(20)^k0` costs exactly one repair for even
`k` and zero for odd `k`, with the endpoint second bits free. -/
theorem parity_obstruction (k : Nat) :
    let d := update 0 false false (toggles k (update 2 true false Free))
    best d.1 d.2 = some (decide (k%2=0) : Bool).toNat := by
  change (let d := update 0 false false (toggles k (some 1,some 0))
          best d.1 d.2) = _
  rw [parity_toggles]
  by_cases h : k%2=0 <;> simp [h] <;> rfl

/-- Deleting either endpoint block removes the obstruction, at every
length. For the left deletion the new first second bit is unrestricted. -/
theorem endpoint_deletions (k : Nat) :
    let first := update 0 false false (toggles k Free)
    let last := toggles k (update 2 true false Free)
    best first.1 first.2 = some 0 ∧ best last.1 last.2 = some 0 := by
  have free : toggles k Free = Free := by
    induction k with
    | zero => rfl
    | succ k ih => rw [toggles_succ, ih]; rfl
  change (let first := update 0 false false (toggles k Free)
          let last := toggles k (some 1,some 0)
          best first.1 first.2 = some 0 ∧ best last.1 last.2 = some 0)
  rw [free, parity_toggles]
  split <;> exact ⟨rfl,rfl⟩

def Within : Cost → Nat → Prop
  | none, _ => False
  | some cost, budget => cost ≤ budget

private theorem within_best (a b : Cost) (n : Nat) :
    Within (best a b) n ↔ Within a n ∨ Within b n := by
  cases a <;> cases b <;> simp [Within,best,Nat.min_def]
  split <;> omega

private theorem within_plus (a b : Cost) (n : Nat) :
    Within (plus a b) n ↔
      ∃ i j : Nat, i+j≤n ∧ Within a i ∧ Within b j := by
  cases a <;> cases b <;> simp [Within,plus]
  constructor
  · intro h
    exact ⟨_,_,h,Nat.le_refl _,Nat.le_refl _⟩
  · rintro ⟨i,j,h,hi,hj⟩
    omega

private theorem state_cases : ∀ s : State, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide

private theorem within_mul (a b : Matrix) (s t : State) (n : Nat) :
    Within (mul a b s t) n ↔
      ∃ mid i j, i+j≤n ∧ Within (a s mid) i ∧ Within (b mid t) j := by
  simp only [mul, within_best, within_plus]
  constructor
  · rintro ((⟨i,j,h,ha,hb⟩ | ⟨i,j,h,ha,hb⟩) | (⟨i,j,h,ha,hb⟩ | ⟨i,j,h,ha,hb⟩))
    · exact ⟨0,i,j,h,ha,hb⟩
    · exact ⟨1,i,j,h,ha,hb⟩
    · exact ⟨2,i,j,h,ha,hb⟩
    · exact ⟨3,i,j,h,ha,hb⟩
  · rintro ⟨mid,i,j,h,ha,hb⟩
    rcases state_cases mid with eq | eq | eq | eq <;> subst mid
    · exact Or.inl (Or.inl ⟨i,j,h,ha,hb⟩)
    · exact Or.inl (Or.inr ⟨i,j,h,ha,hb⟩)
    · exact Or.inr (Or.inl ⟨i,j,h,ha,hb⟩)
    · exact Or.inr (Or.inr ⟨i,j,h,ha,hb⟩)

private theorem within_edge (c : Bool) (s t : State) (budget : Nat) :
    Within (edge c s t) budget ↔
      e t = (c ^^ (e s || f s)) ∧ ∃ g, repair s t g ≤ budget := by
  rw [one_step_exact]
  by_cases h : e t = (c ^^ (e s || f s))
  · rw [ite_eq_left h]
    have eq : some (min (repair s t false) (repair s t true)) =
        best (some (repair s t false)) (some (repair s t true)) := rfl
    rw [eq, within_best]
    simp only [h, true_and, Within]
    constructor
    · intro hr
      rcases hr with a | b
      · exact ⟨false,a⟩
      · exact ⟨true,b⟩
    · rintro ⟨g,hg⟩
      cases g
      · exact Or.inl hg
      · exact Or.inr hg
  · simp [h, Within]

/-- Actual coherent control histories in the relaxed model. Adding one
black input retains the very same intermediate two-cell state. -/
def LegalBlock (s : State) : Nat → State → Nat → Prop
  | 0, t, budget =>
      e t = (false ^^ (e s || f s)) ∧ ∃ g, repair s t g ≤ budget
  | n+1, t, budget =>
      ∃ mid i j, i+j≤budget ∧ LegalBlock s n mid i ∧
        e t = (true ^^ (e mid || f mid)) ∧ ∃ g, repair mid t g ≤ j

/-- The finite matrix computes the exact optimum over all coherent control
histories, even for an arbitrarily long black run. -/
theorem exact_repair_budget (n : Nat) (s t : State) (budget : Nat) :
    Within (block n s t) budget ↔ LegalBlock s n t budget := by
  induction n generalizing t budget with
  | zero => exact within_edge false s t budget
  | succ n ih =>
    rw [block_succ, within_mul]
    simp only [LegalBlock, ih, within_edge]

/-- The three normalized costs are distinguishable when the current white
head is zero. The two continuations are a direct white and an isolated
black followed by two whites. -/
theorem three_cost_states_distinguished :
    let response := fun d : PairCosts =>
      let a := update 0 false false d
      let b := update 0 false false (update 1 false false d)
      (best a.1 a.2, best b.1 b.2)
    response Free = (some 0,some 0) ∧
      response (some 1,some 0) = (some 1,some 0) ∧
      response (some 0,some 1) = (some 0,some 1) := by decide

end Ruliology.CellularAutomata.Rule30TwoColumnRepair
