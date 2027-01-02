module

public import Std.Tactic

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

namespace GlobalRecognition

/-- A packing lower bound allows infinite difference sets (predicates), but the
    observation list must be finite. -/
def DisjointSet {A : Type} (a b : A → Prop) : Prop := ∀ x, a x → b x → False

def Hits {A : Type} (sets : List (A → Prop)) (q : List A) : Prop :=
  ∀ d, d ∈ sets → ∃ x, d x ∧ x ∈ q

theorem packing_bound {A : Type} [DecidableEq A]
    (sets : List (A → Prop)) (q : List A)
    (hd : sets.Pairwise DisjointSet) (hh : Hits sets q) : sets.length ≤ q.length := by
  induction sets generalizing q with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hdis, hrest⟩ := List.pairwise_cons.mp hd
    obtain ⟨x, hxa, hxq⟩ := hh a (by simp)
    have herase : Hits rest (q.erase x) := by
      intro d hdmem
      obtain ⟨y, hyd, hyq⟩ := hh d (by simp [hdmem])
      have hne : y ≠ x := by
        intro he
        subst y
        exact hdis d hdmem x hxa hyd
      exact ⟨y, hyd, (List.mem_erase_of_ne hne).mpr hyq⟩
    have hbound := ih (q.erase x) hrest herase
    have hlen := List.length_erase_of_mem hxq
    have hpos : 0 < q.length := List.length_pos_iff.mpr (by intro h; simp [h] at hxq)
    simp only [List.length_cons]
    omega

/-- Elementary cellular automaton in the Wolfram bit convention. -/
def ruleBit (r : Nat) (l c b : Bool) : Bool := r.testBit (4*l.toNat + 2*c.toNat + b.toNat)
def next (r : Nat) (s : Int → Bool) (x : Int) := ruleBit r (s (x-1)) (s x) (s (x+1))
def seed (x : Int) : Bool := decide (x=0)
def evolve (r : Nat) : Nat → Int → Bool
  | 0 => seed
  | t+1 => next r (evolve r t)
def No101 (s : Int → Bool) : Prop := ∀ x, ¬(s (x-1)=true ∧ s x=false ∧ s (x+1)=true)

private theorem seed_no101 : No101 seed := by
  intro x h
  simp only [seed, decide_eq_true_eq] at h
  omega

private theorem no101_five (a b c d e : Bool) :
    ¬(ruleBit 129 a b c=true ∧ ruleBit 129 b c d=false ∧ ruleBit 129 c d e=true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem no101_next (s : Int → Bool) : No101 (next 129 s) := by
  intro x h
  have h' := no101_five (s (x-2)) (s (x-1)) (s x) (s (x+1)) (s (x+2))
  apply h'
  simp only [next] at h
  rw [show x-1-1=x-2 by omega, show x-1+1=x by omega, show x+1-1=x by omega, show x+1+1=x+2 by omega] at h
  exact h

private theorem rules_match (a b c : Bool) (h : ¬(a=true ∧ b=false ∧ c=true)) :
    ruleBit 129 a b c=ruleBit 161 a b c := by
  cases a <;> cases b <;> cases c <;> simp_all [ruleBit] <;> decide

theorem rule129_161_all_cells (t : Nat) : evolve 129 t = evolve 161 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    simp only [evolve, ← ih]
    apply rules_match
    have h : No101 (evolve 129 t) := by
      cases t with
      | zero => exact seed_no101
      | succ k => exact no101_next _
    exact h x

end GlobalRecognition

end Ruliology.CellularAutomata.Rule30GlobalRecognition
