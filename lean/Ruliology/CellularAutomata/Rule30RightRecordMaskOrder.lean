module

public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Exact Newton orders of nonlinear right-record masks

An application of the Boolean support calculus in *The Support-Set
Calculus and the Algebra of Dyadic Blocks*
(https://doi.org/10.5281/zenodo.22747739).
Use the actual singleton right diagonals at strict period doublings.
Taking a difference at the highest selected half-period removes exactly
one factor of a conjunction. Repeating the operation gives its exact
Newton order, and XOR combinations inherit a unique highest weighted
monomial. This uses the kit's `Rule30RightPeriods.antiperiod` and
`Rule30DifferenceOrder` identities rather than rebuilding the transforms.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightRecordMaskOrder
open Rule30Diagonals Rule30RightPeriods Rule30DifferenceOrder

/-- Predecessor of a right diagonal at the first increase beyond 2^e.
Existence is the kit's Rule30RightPeriods.exists_last. -/
noncomputable def predecessor (e : Nat) : Nat := Classical.choose (exists_last e)

/-- The right diagonal that acquires period 2^(e+1). -/
noncomputable def ray (e : Nat) : Nat → Bool := R (predecessor e + 1)

private theorem predecessor_spec (e : Nat) :
    Per (predecessor e) (2^e) ∧ ¬ Per (predecessor e+1) (2^e) := by
  obtain ⟨a,b,_⟩ := Classical.choose_spec (exists_last e)
  exact ⟨a,b⟩

/-- Every sample on a record ray flips under its half-period. -/
theorem ray_flip (e t : Nat) : ray e (t+2^e) = !ray e t :=
  antiperiod (predecessor_spec e).1 (predecessor_spec e).2 t

/-- A higher half-period is a period of a lower record ray. -/
theorem ray_fixed (e E t : Nat) (he : e < E) : ray e (t+2^E) = ray e t :=
  (Per.pow_mono (per_step (predecessor_spec e).1) (show e+1≤E by omega)) t

/-- The mask that ANDs the selected right record rays. -/
noncomputable def monomial : List Nat → Nat → Bool
  | [], _ => true
  | e::es, t => ray e t && monomial es t

/-- The sum of the half-periods of the selected rays. -/
def weight : List Nat → Nat
  | [] => 0
  | e::es => 2^e + weight es

private theorem fixed_product (es : List Nat) (E : Nat)
    (low : ∀ e ∈ es, e < E) (t : Nat) :
    monomial es (t+2^E) = monomial es t := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [monomial,ray_fixed e E t (low e (by simp))]
    rw [ih (fun q hq => low q (by simp [hq]))]

/-- At the greatest selected half-period the Boolean difference deletes
precisely its own ray from the conjunction. -/
theorem remove_top_ray (e : Nat) (es : List Nat)
    (low : ∀ q ∈ es, q < e) :
    difs (2^e) (monomial (e::es)) = monomial es := by
  rw [difs_two_pow]
  funext t
  change xor (ray e (t+2^e) && monomial es (t+2^e))
    (ray e t && monomial es t) = monomial es t
  rw [ray_flip, fixed_product es e low]
  cases ray e t <;> cases monomial es t <;> rfl

/-- The highest Newton index is exactly the binary mask of the selected
record exponents: the indicated difference is 1 at every age, and the
next difference vanishes. -/
theorem exact_monomial_order (es : List Nat) (ord : es.Pairwise (· > ·)) :
    difs (weight es) (monomial es) = (fun _ => true) ∧
    Vanish (weight es + 1) (monomial es) := by
  have eq : difs (weight es) (monomial es) = (fun _ => true) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.pairwise_cons] at ord
      rw [weight,Nat.add_comm,difs_add,remove_top_ray _ _ ord.1,ih ord.2]
  refine ⟨eq,?_⟩
  intro t
  simp [difs,dif,eq]

/-- Interpret an algebraic normal form as an XOR of its AND masks. -/
noncomputable def evaluate : List (List Nat) → Nat → Bool
  | [], _ => false
  | es::ms,t => xor (monomial es t) (evaluate ms t)

private theorem lower_masks_vanish (ms : List (List Nat)) (w : Nat)
    (ord : ∀ es ∈ ms, es.Pairwise (· > ·))
    (small : ∀ es ∈ ms, weight es < w) :
    Vanish w (evaluate ms) := by
  induction ms with
  | nil =>
    intro t
    cases w with
    | zero => rfl
    | succ w => simp [evaluate,difs_const]
  | cons es ms ih =>
    intro t
    have ze : Vanish w (monomial es) :=
      (exact_monomial_order es (ord es (by simp))).2.mono
        (by have := small es (by simp); omega)
    have zs := ih (fun s hs => ord s (by simp [hs])) (fun s hs => small s (by simp [hs]))
    change difs w (fun t => xor (monomial es t) (evaluate ms t)) t = false
    rw [difs_xor]
    simp [ze t,zs t]

/-- For an ANF with a unique highest weighted monomial, substituting
right record rays preserves that highest degree as its exact Newton
index. This allows arbitrary mask sizes, exponents, and observation ages. -/
theorem exact_anf_order (top : List Nat) (rest : List (List Nat))
    (ord : top.Pairwise (· > ·))
    (ordRest : ∀ es ∈ rest, es.Pairwise (· > ·))
    (smaller : ∀ es ∈ rest, weight es < weight top) :
    difs (weight top) (evaluate (top::rest)) = (fun _ => true) ∧
    Vanish (weight top + 1) (evaluate (top::rest)) := by
  have eq : difs (weight top) (evaluate (top::rest)) = (fun _ => true) := by
    change difs (weight top) (fun t => xor (monomial top t) (evaluate rest t)) = _
    rw [difs_xor, (exact_monomial_order top ord).1]
    funext t
    simp [lower_masks_vanish rest _ ordRest smaller t]
  refine ⟨eq,?_⟩
  intro t
  simp [difs,dif,eq]

private theorem term_weight_le (es : List Nat) (e : Nat) (mem : e ∈ es) :
    2^e ≤ weight es := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    rcases List.mem_cons.mp mem with eq | hm
    · subst a
      exact Nat.le_add_right _ _
    · have h := ih hm
      exact Nat.le_trans h (Nat.le_add_left _ _)

/-- Each natural number is the weight of a strictly decreasing list of
record exponents, by peeling its top binary digit. -/
theorem exists_weight (n : Nat) : ∃ es, es.Pairwise (· > ·) ∧ weight es = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n
      exact ⟨[],by simp [weight]⟩
    · let E := Nat.log2 n
      let z := n - 2^E
      have p := Nat.two_pow_pos E
      have lo : 2^E ≤ n := Nat.log2_self_le zero
      have hi : n < 2^E * 2 := by
        simpa [E,Nat.pow_succ] using (Nat.lt_log2_self (n := n))
      obtain ⟨es,ord,w⟩ := ih z (by dsimp [z]; omega)
      refine ⟨E::es, List.pairwise_cons.mpr ⟨?_,ord⟩,?_⟩
      · intro e hm
        have h := term_weight_le es e hm
        rw [w] at h
        apply Nat.lt_of_not_ge
        intro ng
        have pp := Nat.pow_le_pow_right (by decide : 0 < 2) (show E ≤ e by omega)
        dsimp [z] at h
        omega
      · simp only [weight,w,z]
        omega

/-- Every natural number occurs as the exact Newton index of the
conjunction of a finite collection of actual Rule 30 right record rays. -/
theorem every_index_realized (n : Nat) :
    ∃ es, es.Pairwise (· > ·) ∧ weight es = n ∧
      difs n (monomial es) = (fun _ => true) ∧ Vanish (n+1) (monomial es) := by
  obtain ⟨es,ord,w⟩ := exists_weight n
  exact ⟨es,ord,w,w ▸ exact_monomial_order es ord⟩

end Ruliology.CellularAutomata.Rule30RightRecordMaskOrder
