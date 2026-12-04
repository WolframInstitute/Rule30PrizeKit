module

public import Ruliology.CellularAutomata.Rule30FiniteDiagonals
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Mahler-Lucas right-diagonal algebra and right-edge vacuum-ether equivalence

Algebraic laws for the eastern half-line and right-edge diagonals of Rule 30.

1. **Mahler-Lucas polynomial algebra (`binom2`, `eval`, `U`):**
   Evaluating binomial coefficients modulo 2 via bitwise submask testing
   `binom2 t a = decide (t &&& a = a)` satisfies the exact bitwise-OR
   multiplication law `binom2 t a && binom2 t b = binom2 t (a ||| b)`
   (`or_multiplication`), Pascal's recurrence (`pascal`), and the hockey-stick
   sum (`hockey_stick`). Representing polynomials over `GF(2)` as duplicate-free
   degree lists gives `eval (orMul xs ys) t = (eval xs t && eval ys t)`
   (`eval_or_mul`). For every right-bounded initial row `x` (`∀ p > M, x p = false`),
   every right-edge diagonal `Rd x M k t` equals `eval (U x M k) t`
   (`diagonal_recurrence`). For finite-support rows of width `W`, every degree
   `a ∈ U x M k` obeys the light-cone lower bound `k ≤ W + 2 * a` (`support_lower`).

2. **Single-seed dyadic readout, period divergence, and uniform doubling:**
   At every dyadic time `2 ^ n`, the single-seed center bit equals the single
   Mahler coefficient `decide (2 ^ n ∈ U seed 0 (2 ^ n))` (`singleton_dyadic_center`).
   The exact minimum degree of `U seed 0 (2 * t)` is `t` (`singleton_exact_minimum`),
   forcing every period `P` of `Rd seed 0 (2 * t)` to satisfy `t < P`
   (`singleton_period_divergence`). For every `m`, the first hitting diagonals of
   degrees `2 ^ 0, …, 2 ^ (m - 1)` form a triangular system (`triangular_bijection`)
   whose `m`-bit readings over `t ∈ [0, 2 ^ m)` realize every Boolean word of length
   `m` exactly once (`singleton_uniform_doubling`).

3. **Exact right-edge vacuum-ether equivalence (`east`, `attachTail`):**
   On the East half-line driven by an arbitrary center stream `c`, for any row `A`
   with rightmost black cell at `W ≥ 1`, vacuum beyond `W`, and white left guard
   `(if W = 1 then c 0 else A (W - 1)) = false`, attaching a single extra black at
   `W + 1` (`tau1`), a single extra black at `W + 2` (`tau2`), or the infinite
   alternating tail `0101…` (`ether`) preserves `east c A t x` identically for all
   `t ≥ 0` and all `1 ≤ x ≤ W + t - t % 2` (`whole_time_agreement`,
   `right_edge_vacuum_ether_equivalence`). The `W = 1` guard `c 0 = false` is sharp
   (`w1_guard_counterexample`).

These are partial structural results; Rule 30 Prize Problem 1 remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

open Rule30FiniteDiagonals (Rd)

def binom2 (t a : Nat) : Bool := decide (t &&& a = a)

private theorem bool_eq {a b : Bool} (h : (a=true) ↔ (b=true)) : a=b := by
  cases a <;> cases b <;> simp_all

theorem subset_bits (t a : Nat) :
    binom2 t a = true ↔ ∀ j, a.testBit j = true → t.testBit j = true := by
  constructor
  · intro h j bit
    have e := congrArg (fun n : Nat => n.testBit j) (of_decide_eq_true h)
    rw [Nat.testBit_and,bit] at e
    simpa using e
  · intro h
    apply decide_eq_true
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases b : a.testBit j
    · simp
    · simp [h j b]

theorem or_multiplication (t a b : Nat) :
    (binom2 t a && binom2 t b) = binom2 t (a ||| b) := by
  apply bool_eq
  simp only [Bool.and_eq_true,subset_bits,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun ⟨ha,hb⟩ j h => h.elim (ha j) (hb j),
    fun h => ⟨fun j x => h j (Or.inl x),fun j x => h j (Or.inr x)⟩⟩

private theorem halvings (t a : Nat) :
    binom2 t a = (decide (a%2=0 ∨ t%2=1) && binom2 (t/2) (a/2)) := by
  apply bool_eq
  simp only [Bool.and_eq_true,decide_eq_true_eq,subset_bits]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · by_cases x : a%2=0
      · exact Or.inl x
      · exact Or.inr (Nat.mod_two_eq_one_iff_testBit_zero.mpr
          (h 0 (Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega))))
    · intro j aBit
      rw [Nat.testBit_div_two]
      exact h (j+1) (by simpa only [Nat.testBit_div_two] using aBit)
  · rintro ⟨low,high⟩ j aBit
    cases j with
    | zero =>
      rcases low with even | odd
      · have := Nat.mod_two_eq_zero_iff_testBit_zero.mp even
        rw [this] at aBit
        cases aBit
      · exact Nat.mod_two_eq_one_iff_testBit_zero.mp odd
    | succ j =>
      simpa only [Nat.testBit_div_two] using high j (by simpa only [Nat.testBit_div_two] using aBit)

theorem pascal (t a : Nat) :
    binom2 (t+1) (a+1) = xor (binom2 t (a+1)) (binom2 t a) := by
  induction t using Nat.strongRecOn generalizing a with
  | ind t ih =>
    by_cases ht : t%2=0 <;> by_cases ha : a%2=0
    · rw [halvings (t+1) (a+1),halvings t (a+1),halvings t a]
      simp only [show (a+1)%2=1 by omega, show (t+1)%2=1 by omega, ht,
        show (t+1)/2=t/2 by omega, show (a+1)/2=a/2 by omega]
      simp [ha]
    · rw [halvings (t+1) (a+1),halvings t (a+1),halvings t a]
      simp only [show a%2=1 by omega, show (a+1)%2=0 by omega, ht,
        show (t+1)/2=t/2 by omega]
      simp
    · rw [halvings (t+1) (a+1),halvings t (a+1),halvings t a]
      simp only [show (a+1)%2=1 by omega, show (t+1)%2=0 by omega, ha,
        show t%2=1 by omega, show (a+1)/2=a/2 by omega]
      simp
    · rw [halvings (t+1) (a+1),halvings t (a+1),halvings t a]
      simp only [show (a+1)%2=0 by omega, show a%2=1 by omega,show t%2=1 by omega,
        show (t+1)/2=t/2+1 by omega,show (a+1)/2=a/2+1 by omega]
      simpa using ih (t/2) (by omega) (a/2)

theorem degree_le_age {t a : Nat} (h : binom2 t a=true) : a≤t :=
  Nat.le_of_testBit ((subset_bits t a).mp h)

theorem degree_outside {t a : Nat} (h : t<a) : binom2 t a=false := by
  cases hb : binom2 t a
  · rfl
  · have := degree_le_age hb
    omega

theorem diagonal_unit (a : Nat) : binom2 a a = true := by
  exact (subset_bits a a).mpr (fun _ h=>h)

private theorem degree_zero (t : Nat) : binom2 t 0 = true := by
  unfold binom2
  simp

def xorSum (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | t+1 => xor (xorSum f t) (f t)

theorem hockey_stick (t a : Nat) : xorSum (fun x => binom2 x a) t = binom2 t (a+1) := by
  induction t with
  | zero => exact (degree_outside (by omega)).symm
  | succ t ih => rw [xorSum,ih,pascal]

def eval : List Nat → Nat → Bool
  | [], _ => false
  | a::as, t => xor (binom2 t a) (eval as t)

def toggle (a : Nat) (xs : List Nat) : List Nat :=
  if a ∈ xs then xs.erase a else a::xs

def sym : List Nat → List Nat → List Nat
  | [], ys => ys
  | x::xs, ys => toggle x (sym xs ys)

def orMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a::as, bs => sym (bs.map (fun b => a ||| b)) (orMul as bs)

private theorem toggle_nodup (a : Nat) {xs : List Nat} (h : xs.Nodup) : (toggle a xs).Nodup := by
  unfold toggle
  split
  · exact h.erase a
  · exact List.nodup_cons.mpr ⟨by assumption,h⟩

private theorem sym_nodup (xs : List Nat) {ys : List Nat} (h : ys.Nodup) : (sym xs ys).Nodup := by
  induction xs with
  | nil => exact h
  | cons a as ih => exact toggle_nodup a ih

private theorem mul_nodup (xs ys : List Nat) : (orMul xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih => exact sym_nodup _ ih

private theorem erase_eval (a : Nat) {xs : List Nat} (h : xs.Nodup)
    (hits : a ∈ xs) (t : Nat) :
    eval (xs.erase a) t = xor (binom2 t a) (eval xs t) := by
  induction xs with
  | nil => simp at hits
  | cons b xs ih =>
    by_cases same : b=a
    · subst b
      simp only [List.erase_cons_head,eval]
      cases binom2 t a <;> cases eval xs t <;> rfl
    · have tail : a∈xs := by simpa [List.mem_cons,Ne.symm same] using hits
      rw [List.erase_cons_tail (by simpa using same),eval,eval,ih (List.nodup_cons.mp h).2 tail]
      cases binom2 t a <;> cases binom2 t b <;> cases eval xs t <;> rfl

private theorem toggle_eval (a : Nat) {xs : List Nat} (h : xs.Nodup) (t : Nat) :
    eval (toggle a xs) t = xor (binom2 t a) (eval xs t) := by
  unfold toggle
  split
  · exact erase_eval a h (by assumption) t
  · rfl

theorem eval_sym (xs : List Nat) {ys : List Nat} (h : ys.Nodup) (t : Nat) :
    eval (sym xs ys) t = xor (eval xs t) (eval ys t) := by
  induction xs with
  | nil => simp [sym,eval]
  | cons a as ih =>
    rw [sym,toggle_eval _ (sym_nodup _ h),ih,eval]
    cases binom2 t a <;> cases eval as t <;> cases eval ys t <;> rfl

private theorem eval_or_monomial (a : Nat) (ys : List Nat) (t : Nat) :
    eval (ys.map (fun b => a ||| b)) t = (binom2 t a && eval ys t) := by
  induction ys with
  | nil => cases binom2 t a <;> rfl
  | cons b bs ih =>
    simp only [List.map_cons,eval,ih,← or_multiplication]
    cases binom2 t a <;> cases binom2 t b <;> cases eval bs t <;> rfl

theorem eval_or_mul (xs ys : List Nat) (t : Nat) :
    eval (orMul xs ys) t = (eval xs t && eval ys t) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [orMul,eval_sym _ (mul_nodup _ _),ih,eval_or_monomial,eval]
    cases binom2 t a <;> cases eval as t <;> cases eval ys t <;> rfl

private theorem toggle_mem {a x : Nat} {ys : List Nat} (h : x ∈ toggle a ys) :
    x=a ∨ x∈ys := by
  unfold toggle at h
  split at h
  · exact Or.inr (List.mem_of_mem_erase h)
  · exact List.mem_cons.mp h

private theorem sym_mem {p q : List Nat} {a : Nat} (h : a ∈ sym p q) : a∈p ∨ a∈q := by
  induction p with
  | nil => exact Or.inr h
  | cons x xs ih =>
    rcases toggle_mem h with e | rest
    · exact Or.inl (List.mem_cons.mpr (Or.inl e))
    · exact (ih rest).imp (List.mem_cons_of_mem _) id

private theorem mul_mem {p q : List Nat} {a : Nat} (h : a ∈ orMul p q) :
    ∃ x∈p, ∃ y∈q, a=x|||y := by
  induction p with
  | nil => simp [orMul] at h
  | cons x xs ih =>
    rcases sym_mem h with branch | branch
    · obtain ⟨y,hy,e⟩ := List.mem_map.mp branch
      exact ⟨x,List.mem_cons_self,y,hy,e.symm⟩
    · obtain ⟨b,hb,c,hc,e⟩ := ih branch
      exact ⟨b,List.mem_cons_of_mem _ hb,c,hc,e⟩

private theorem eval_delayed (xs : List Nat) (t : Nat) :
    eval (xs.map (·+1)) (t+1) = xor (eval (xs.map (·+1)) t) (eval xs t) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,eval,pascal,ih]
    cases binom2 t (a+1) <;> cases binom2 t a <;>
      cases eval (List.map (·+1) as) t <;> cases eval as t <;> rfl

private theorem small_eval (xs : List Nat) {t : Nat} (h : ∀ a∈xs, t<a) : eval xs t=false := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [eval,degree_outside (h a List.mem_cons_self),ih (fun j hj=>h j (List.mem_cons_of_mem a hj))]
    rfl

def constant (b : Bool) : List Nat := if b then [0] else []

private theorem const_eval (b : Bool) (t : Nat) : eval (constant b) t=b := by
  cases b <;> simp [constant,eval,degree_zero]

private theorem constant_nodup (b : Bool) : (constant b).Nodup := by cases b <;> decide

def combined (p q : List Nat) : List Nat := sym (sym p q) (orMul p q)

private theorem combined_eval {p q : List Nat} (hq : q.Nodup) (t : Nat) :
    eval (combined p q) t = (eval p t || eval q t) := by
  rw [combined,eval_sym _ (mul_nodup _ _),eval_sym _ hq,eval_or_mul]
  cases eval p t <;> cases eval q t <;> rfl

private theorem shifted_nodup {xs : List Nat} (h : xs.Nodup) : (xs.map (·+1)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp h).2⟩
    intro conflict
    obtain ⟨b,hb,e⟩ := List.mem_map.mp conflict
    change b+1=a+1 at e
    exact (List.nodup_cons.mp h).1 (show a∈as by rwa [show a=b by omega])

def U (x : Int → Bool) (M : Int) : Nat → List Nat
  | 0 => constant (x M)
  | 1 => sym (constant (x (M-1))) ((U x M 0).map (·+1))
  | k+2 => sym (constant (x (M-(↑(k+2) : Int))))
      ((combined (U x M (k+1)) (U x M k)).map (·+1))

private theorem U_nodup (x : Int → Bool) (M : Int) (k : Nat) : (U x M k).Nodup := by
  cases k with
  | zero => exact constant_nodup _
  | succ k =>
    cases k with
    | zero =>
      exact sym_nodup _ (shifted_nodup (constant_nodup _))
    | succ k =>
      exact sym_nodup _ (shifted_nodup (sym_nodup _ (mul_nodup _ _)))

private theorem integrate_zero (b : Bool) {p : List Nat} (h : p.Nodup) :
    eval (sym (constant b) (p.map (·+1))) 0=b := by
  rw [eval_sym _ (shifted_nodup h),const_eval,small_eval (p.map (·+1))]
  · cases b <;> rfl
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    omega

private theorem integrate_step (b : Bool) {p : List Nat} (h : p.Nodup) (t : Nat) :
    eval (sym (constant b) (p.map (·+1))) (t+1) =
      xor (eval (sym (constant b) (p.map (·+1))) t) (eval p t) := by
  rw [eval_sym _ (shifted_nodup h),eval_sym _ (shifted_nodup h),
    const_eval,const_eval,eval_delayed]
  cases b <;> cases eval (p.map (·+1)) t <;> cases eval p t <;> rfl

theorem diagonal_recurrence (x : Int → Bool) (M : Int) (outside : ∀ p>M, x p=false) :
    ∀ t k, eval (U x M k) t = Rd x M k t := by
  intro t
  induction t with
  | zero =>
    intro k
    cases k with
    | zero => simpa [U,Rd,Rule30Realization.evol] using const_eval (x M) 0
    | succ k =>
      cases k with
      | zero => simpa [U,Rd,Rule30Realization.evol] using integrate_zero (x (M-1)) (U_nodup x M 0)
      | succ k =>
        simpa only [U,Rd,Rule30Realization.evol,Int.natCast_zero,Int.add_zero,combined, show k+1+1=k+2 by omega] using
          integrate_zero (x (M-(↑(k+2) : Int))) (sym_nodup _ (mul_nodup _ _))
  | succ t ih =>
    intro k
    cases k with
    | zero => rw [Rule30FiniteDiagonals.Rd_zero_succ outside, ← ih 0]; simp only [U,const_eval]
    | succ k =>
      cases k with
      | zero =>
        rw [Rule30FiniteDiagonals.Rd_one_succ outside, ← ih 1, ← ih 0]
        exact integrate_step (x (M-1)) (U_nodup x M 0) t
      | succ k =>
        rw [show k+1+1=k+2 by omega,Rule30FiniteDiagonals.Rd_step, ← ih (k+2), ← ih (k+1), ← ih k]
        have e := integrate_step (x (M-(↑(k+2) : Int)))
          (p := combined (U x M (k+1)) (U x M k)) (sym_nodup _ (mul_nodup _ _)) t
        rwa [combined_eval (U_nodup x M k)] at e


private theorem constant_mem {b : Bool} {a : Nat} (h : a∈constant b) : a=0 := by
  cases b <;> simp [constant] at h ⊢ <;> exact h

private theorem from_combined {p q : List Nat} {a : Nat} (ha : a∈combined p q) :
    a∈p ∨ a∈q ∨ (∃ r∈p, ∃ s∈q, a=r|||s) := by
  unfold combined at ha
  rcases sym_mem ha with h | h
  · exact (sym_mem h).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr (mul_mem h))

private theorem or_ge_left (a b : Nat) : a ≤ a|||b := by
  exact Nat.le_of_testBit (fun j h => by simp [Nat.testBit_or,h])

/-- The earliest nonzero degree lies inside the left light cone. -/
theorem support_lower (x : Int → Bool) (M : Int) (W : Nat)
    (leftVacuum : ∀ p<M-(W:Int), x p=false) :
    ∀ k a, a∈U x M k → k≤W+2*a := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha
    by_cases inside : k≤W
    · omega
    · cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          simp only [U, leftVacuum (M-1) (by omega), constant] at ha
          obtain ⟨j,_hj,e⟩ := List.mem_map.mp ha
          omega
        | succ k =>
          change a∈sym (constant (x (M-(↑(k+2) : Int))))
            ((combined (U x M (k+1)) (U x M k)).map (·+1)) at ha
          rw [leftVacuum _ (by omega), constant] at ha
          obtain ⟨j,hj,e⟩ := List.mem_map.mp ha
          change j+1=a at e
          rcases from_combined hj with p | q | ⟨u,hu,v,hv,eq⟩
          · have := ih (k+1) (by omega) j p
            omega
          · have := ih k (by omega) j q
            omega
          · have low := ih (k+1) (by omega) u hu
            have grows := or_ge_left u v
            rw [← eq] at grows
            omega

theorem finite_support_degree (x : Int → Bool) (M : Int) (W : Nat)
    (leftVacuum : ∀ p<M-(W:Int), x p=false) {k a : Nat} (h : a∈U x M k) :
    (k-W+1)/2 ≤ a := by
  have := support_lower x M W leftVacuum k a h
  omega

private theorem bits_of_top (t n : Nat) : binom2 t (2^n) = t.testBit n := by
  apply bool_eq
  rw [subset_bits]
  constructor
  · intro h
    exact h n Nat.testBit_two_pow_self
  · intro h j hj
    have eq : n=j := of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using hj)
    rwa [← eq]

theorem power_two_support (n a : Nat) : binom2 (2^n) a=true ↔ a=0 ∨ a=2^n := by
  constructor
  · intro hit
    by_cases zero : a=0
    · exact Or.inl zero
    · right
      obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero zero
      have h := (subset_bits _ _).mp hit j hj
      have eq : n=j := of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using h)
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases qi : i=n
      · subst i
        rw [Nat.testBit_two_pow_self,eq]
        exact hj
      · rw [Nat.testBit_two_pow_of_ne (Ne.symm qi)]
        cases b : a.testBit i
        · rfl
        · have impossible := (subset_bits _ _).mp hit i b
          rw [Nat.testBit_two_pow_of_ne (Ne.symm qi)] at impossible
          cases impossible
  · intro h
    rcases h with rfl | rfl
    · exact degree_zero _
    · exact diagonal_unit _

private theorem eval_all_false (xs : List Nat) (t : Nat)
    (h : ∀ a∈xs, binom2 t a=false) : eval xs t=false := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [eval,h a List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem a hj))]
    rfl

private theorem eval_one_term {xs : List Nat} (h : xs.Nodup) {a t : Nat}
    (has : a∈xs) (unique : ∀ b∈xs, b≠a → binom2 t b=false) :
    eval xs t=binom2 t a := by
  induction xs with
  | nil => simp at has
  | cons b bs ih =>
    by_cases eq : b=a
    · subst b
      rw [eval,eval_all_false bs t (fun j hj =>
        unique j (List.mem_cons_of_mem a hj) (fun e => (List.nodup_cons.mp h).1 (e ▸ hj)))]
      cases binom2 t a <;> rfl
    · have hb : a∈bs := by simpa [List.mem_cons,Ne.symm eq] using has
      rw [eval,unique b List.mem_cons_self eq,
        ih (List.nodup_cons.mp h).2 hb (fun j h => unique j (List.mem_cons_of_mem b h))]
      cases binom2 t a <;> rfl

theorem dyadic_readout (x : Int → Bool) (M : Int) (W n : Nat)
    (rightVacuum : ∀ p>M, x p=false) (leftVacuum : ∀ p<M-(W:Int), x p=false)
    (origin : 0≤M) (past : W<M.toNat+2^n) :
    Rule30Realization.evol x (2^n) 0 = decide (2^n ∈ U x M (M.toNat+2^n)) := by
  let k := M.toNat+2^n
  have no0 : ¬0 ∈ U x M k := by
    intro h
    have := support_lower x M W leftVacuum k 0 h
    omega
  have point := diagonal_recurrence x M rightVacuum (2^n) k
  change eval (U x M k) (2^n) = Rule30Realization.evol x (2^n) (M+↑(2^n : Nat)-↑k) at point
  rw [show M+↑(2^n : Nat)-↑k=0 by dsimp [k]; omega] at point
  rw [← point]
  change eval (U x M k) (2^n) = decide (2^n ∈ U x M k)
  by_cases has : 2^n∈U x M k
  · have e : eval (U x M k) (2^n) = binom2 (2^n) (2^n) := eval_one_term (U_nodup x M k) has ?_
    · rw [e,diagonal_unit]; simp [has]
    · intro b hb different
      cases color : binom2 (2^n) b
      · rfl
      · rcases (power_two_support n b).mp color with e | e
        · exact False.elim (no0 (e ▸ hb))
        · exact False.elim (different e)
  · simp only [has,decide_false]
    apply eval_all_false
    intro b hb
    cases color : binom2 (2^n) b
    · rfl
    · rcases (power_two_support n b).mp color with e | e
      · exact False.elim (no0 (e ▸ hb))
      · exact False.elim (has (e ▸ hb))

theorem basis_period (r t a : Nat) (bound : a<2^r) : binom2 (t+2^r) a = binom2 t a := by
  apply bool_eq
  simp only [subset_bits]
  have unchanged (j : Nat) (bj : a.testBit j=true) : (t+2^r).testBit j=t.testBit j := by
    have cap := Nat.ge_two_pow_of_testBit bj
    have jlt : j<r := by
      apply Classical.byContradiction
      intro no
      exact (Nat.not_le_of_gt bound) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) cap)
    simpa [Nat.add_comm] using Nat.testBit_two_pow_add_gt jlt t
  exact ⟨fun h j hj => by rw [← unchanged j hj]; exact h j hj,
    fun h j hj => by rw [unchanged j hj]; exact h j hj⟩

theorem eval_period (xs : List Nat) (r t : Nat) (bound : ∀ a∈xs, a<2^r) :
    eval xs (t+2^r)=eval xs t := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [eval,eval,basis_period r t a (bound a List.mem_cons_self),
      ih (fun j hj => bound j (List.mem_cons_of_mem a hj))]

private theorem singleton_right (p : Int) (h : 0<p) : Rule30Realization.seed p=false := by
  simp [Rule30Realization.seed,show p≠0 by omega]

private theorem singleton_left (p : Int) (h : p<0-(0:Nat)) : Rule30Realization.seed p=false := by
  simp [Rule30Realization.seed,show p≠0 by omega]

theorem singleton_dyadic_center (n : Nat) :
    Rule30Jen.cell (2^n) 0 = decide (2^n∈U Rule30Realization.seed 0 (2^n)) := by
  have e := dyadic_readout Rule30Realization.seed 0 0 n singleton_right singleton_left (by omega)
    (by simpa using Nat.two_pow_pos n)
  simpa only [Int.toNat_zero,Nat.zero_add,Rule30Realization.evol_seed] using e

theorem singleton_diagonal_black (t : Nat) : eval (U Rule30Realization.seed 0 (2*t)) t=true := by
  rw [diagonal_recurrence _ _ singleton_right, Rd, Rule30Realization.evol_seed,
    show (0:Int)+↑t-↑(2*t) = -(t:Int) by omega]
  exact Rule30Jen.cell_left_edge t

theorem singleton_exact_minimum (t : Nat) :
    t∈U Rule30Realization.seed 0 (2*t) ∧
    ∀ a∈U Rule30Realization.seed 0 (2*t), t≤a := by
  have lower (a : Nat) (h : a∈U Rule30Realization.seed 0 (2*t)) : t≤a := by
    have := support_lower Rule30Realization.seed 0 0 singleton_left (2*t) a h
    omega
  refine ⟨?_,lower⟩
  apply Classical.byContradiction
  intro missing
  have white := small_eval (U Rule30Realization.seed 0 (2*t)) (t := t)
    (fun a ha => by have := lower a ha; have ne : a≠t := fun e=>missing (e ▸ ha); omega)
  rw [singleton_diagonal_black] at white
  cases white

theorem degree_minimum_value {xs : List Nat} (nodup : xs.Nodup) {d : Nat}
    (atD : d∈xs) (lower : ∀ a∈xs, d≤a) :
    eval xs d=true ∧ ∀ t<d, eval xs t=false := by
  refine ⟨?_,fun t ht=>small_eval xs (fun a ha=>Nat.lt_of_lt_of_le ht (lower a ha))⟩
  rw [eval_one_term nodup atD (fun a ha ne=>degree_outside
    (Nat.lt_of_le_of_ne (lower a ha) (Ne.symm ne))),diagonal_unit]

theorem degree_minimum_period_bound {xs : List Nat} (nodup : xs.Nodup) {d P : Nat}
    (atD : d∈xs) (lower : ∀ a∈xs, d≤a) (pos : 0<P)
    (period : ∀ t, eval xs (t+P)=eval xs t) :
    d<P := by
  have reads := degree_minimum_value nodup atD lower
  by_cases lt : d<P
  · exact lt
  · have loop (t k : Nat) : eval xs (t+k*P)=eval xs t := by
      induction k with
      | zero => simp
      | succ k ih => rw [show t+(k+1)*P=(t+k*P)+P by rw [Nat.succ_mul]; omega,period,ih]
    have e := loop (d%P) (d/P)
    rw [Nat.mul_comm (d/P),Nat.mod_add_div,reads.1,reads.2 _ (by
      have := Nat.mod_lt d pos
      omega)] at e
    cases e

theorem singleton_period_divergence (t P : Nat) (pos : 0<P)
    (period : ∀ s, Rd Rule30Realization.seed 0 (2*t) (s+P)=Rd Rule30Realization.seed 0 (2*t) s) :
    t<P := by
  obtain ⟨has,lower⟩ := singleton_exact_minimum t
  apply degree_minimum_period_bound (U_nodup _ _ _) has lower pos
  intro s
  simpa only [diagonal_recurrence _ _ singleton_right] using period s
private theorem from_combined_bound {p q : List Nat} {r : Nat}
    (hp : ∀ a∈p, a<2^r) (hq : ∀ a∈q, a<2^r) {a : Nat} (ha : a∈combined p q) :
    a<2^r := by
  rcases from_combined ha with e | e | ⟨u,hu,v,hv,rfl⟩
  · exact hp a e
  · exact hq a e
  · exact Nat.or_lt_two_pow (hp u hu) (hq v hv)

theorem first_hitting_degree (x : Int → Bool) (M : Int) (r k : Nat)
    (earlier : ∀ j<k, ∀ a∈U x M j, a<2^r)
    (hit : ∃ a∈U x M k, 2^r≤a) :
    2^r∈U x M k ∧ ∀ a∈U x M k, a≤2^r := by
  have top_pos : 0 < 2^r := Nat.two_pow_pos r
  have limit (a : Nat) (ha : a∈U x M k) : a≤2^r := by
    cases k with
    | zero =>
      have := constant_mem ha
      omega
    | succ k =>
      cases k with
      | zero =>
        rcases sym_mem ha with fixed | raised
        · have := constant_mem fixed
          omega
        · obtain ⟨b,hb,e⟩ := List.mem_map.mp raised
          change b+1=a at e
          have := earlier 0 (by omega) b hb
          omega
      | succ k =>
        rcases sym_mem ha with fixed | raised
        · have := constant_mem fixed
          omega
        · obtain ⟨b,hb,e⟩ := List.mem_map.mp raised
          change b+1=a at e
          have := from_combined_bound (earlier (k+1) (by omega)) (earlier k (by omega)) hb
          omega
  obtain ⟨a,ha,e⟩ := hit
  have eq := Nat.le_antisymm (limit a ha) e
  exact ⟨eq ▸ ha,limit⟩

private theorem eval_flip_top (xs : List Nat) (r t : Nat) (nodup : xs.Nodup)
    (top : 2^r∈xs) (bound : ∀ a∈xs, a≤2^r) :
    eval xs (t+2^r) = !eval xs t := by
  induction xs with
  | nil => simp at top
  | cons a as ih =>
    by_cases h : a=2^r
    · subst a
      have lt (j : Nat) (hj : j∈as) : j<2^r := by
        have le := bound j (List.mem_cons_of_mem _ hj)
        have ne : j≠2^r := fun e => (List.nodup_cons.mp nodup).1 (e ▸ hj)
        omega
      rw [eval,eval,bits_of_top,bits_of_top,show t+2^r=2^r+t by omega,
        Nat.testBit_two_pow_add_eq, show 2^r+t=t+2^r by omega,eval_period _ _ _ lt]
      cases t.testBit r <;> cases eval as t <;> rfl
    · have aLt : a<2^r := by have := bound a List.mem_cons_self; omega
      have ht : 2^r∈as := by simpa [List.mem_cons,Ne.symm h] using top
      rw [eval,eval,basis_period _ _ _ aLt,
        ih (List.nodup_cons.mp nodup).2 ht (fun j hj=>bound j (List.mem_cons_of_mem _ hj))]
      cases binom2 t a <;> cases eval as t <;> rfl

def Triangular {m : Nat} (D : Fin m → List Nat) : Prop :=
  ∀ j, (D j).Nodup ∧ 2^j.val∈D j ∧ ∀ a∈D j, a≤2^j.val

def reading {m : Nat} (D : Fin m → List Nat) (t : Fin (2^m)) (j : Fin m) : Bool :=
  eval (D j) t.val

private theorem halves {t q : Nat} (cap : t<2*q) (_pos : 0<q) :
    t=t%q ∨ t=t%q+q := by
  by_cases h : t<q
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · have rem : t-q<q := by omega
    rw [Nat.mod_eq_sub_mod (show q≤t by omega),Nat.mod_eq_of_lt rem]
    omega

/-- The values at the first m doubling degrees realize every Boolean
word of length m exactly once in a full dyadic window. -/
theorem triangular_bijection (m : Nat) :
    ∀ D : Fin m → List Nat, Triangular D →
      (∀ s t : Fin (2^m), reading D s=reading D t → s=t) ∧
      (∀ v : Fin m → Bool, ∃ t : Fin (2^m), reading D t=v) := by
  induction m with
  | zero =>
    intro D _
    constructor
    · intro s t _
      apply Fin.ext
      have p := s.isLt
      have q := t.isLt
      simp at p q
      omega
    · intro v
      exact ⟨⟨0,by decide⟩,by funext j; exact Fin.elim0 j⟩
  | succ m ih =>
    intro D valid
    let Q := 2^m
    let below : Fin m → List Nat := fun i => D i.castSucc
    obtain ⟨inj,surj⟩ := ih below (fun j => valid j.castSucc)
    have power : 2^(m+1)=2*Q := by unfold Q; rw [Nat.pow_succ]; omega
    have pos : 0<Q := Nat.two_pow_pos _
    have low_bound (j : Fin m) : ∀ a∈D j.castSucc, a<Q := by
      intro a ha
      exact Nat.lt_of_le_of_lt ((valid j.castSucc).2.2 a ha)
        (Nat.pow_lt_pow_right (by decide) j.isLt)
    have flip (n : Nat) :
        eval (D (Fin.last m)) (n+Q) = !eval (D (Fin.last m)) n :=
      eval_flip_top _ m n (valid (Fin.last m)).1 (valid (Fin.last m)).2.1
        (valid (Fin.last m)).2.2
    let trunc : Fin (2^(m+1)) → Fin (2^m) :=
      fun n => ⟨n.val%Q,Nat.mod_lt _ pos⟩
    have reduce (n : Fin (2^(m+1))) (j : Fin m) :
        reading D n j.castSucc = reading below (trunc n) j := by
      have cap : n.val<2*Q := by rw [← power]; exact n.isLt
      change eval (D j.castSucc) n.val = eval (D j.castSucc) (n.val%Q)
      rcases halves cap pos with e | e
      · exact congrArg (eval (D j.castSucc)) e
      · calc
          eval (D j.castSucc) n.val = eval (D j.castSucc) (n.val%Q+Q) :=
            congrArg (eval (D j.castSucc)) e
          _ = eval (D j.castSucc) (n.val%Q) := eval_period _ m _ (low_bound j)
    constructor
    · intro s t eq
      have lowSame : reading below (trunc s) = reading below (trunc t) := by
        funext j
        rw [← reduce s j,← reduce t j,congrFun eq j.castSucc]
      have same : s.val%Q=t.val%Q := congrArg Fin.val (inj _ _ lowSame)
      have sc : s.val<2*Q := by rw [← power]; exact s.isLt
      have tc : t.val<2*Q := by rw [← power]; exact t.isLt
      have final := congrFun eq (Fin.last m)
      change eval (D (Fin.last m)) s.val = eval (D (Fin.last m)) t.val at final
      apply Fin.ext
      rcases halves sc pos with hs | hs <;> rcases halves tc pos with ht | ht
      · omega
      · have e := (congrArg (eval (D (Fin.last m))) hs).symm.trans
          (final.trans (congrArg (eval (D (Fin.last m))) ht))
        rw [flip, ← same] at e
        cases eval (D (Fin.last m)) (s.val%Q) <;> simp at e
      · have e := (congrArg (eval (D (Fin.last m))) hs).symm.trans
          (final.trans (congrArg (eval (D (Fin.last m))) ht))
        rw [flip, same] at e
        cases eval (D (Fin.last m)) (t.val%Q) <;> simp at e
      · omega
    · intro v
      obtain ⟨l,prefixOk⟩ := surj (fun j => v j.castSucc)
      have inside : l.val<Q := l.isLt
      let chosen := if eval (D (Fin.last m)) l.val = v (Fin.last m) then l.val else l.val+Q
      have fits : chosen<2^(m+1) := by rw [power]; dsimp [chosen]; split <;> omega
      refine ⟨⟨chosen,fits⟩,?_⟩
      funext j
      by_cases lower : j.val<m
      · let i : Fin m := ⟨j.val,lower⟩
        have e : j=i.castSucc := Fin.ext rfl
        rw [e]
        have known := congrFun prefixOk i
        change eval (D i.castSucc) l.val = v i.castSucc at known
        change eval (D i.castSucc) chosen = v i.castSucc
        dsimp [chosen]
        split
        · exact known
        · rw [eval_period _ m _ (low_bound i)]
          exact known
      · have e : j=Fin.last m := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
        subst j
        change eval (D (Fin.last m)) chosen = v (Fin.last m)
        dsimp [chosen]
        split
        · assumption
        · rename_i unequal
          rw [flip]
          cases a : eval (D (Fin.last m)) l.val <;> cases b : v (Fin.last m) <;>
            simp_all

private theorem singleton_first_hit (r : Nat) :
    ∃ k, 2^r∈U Rule30Realization.seed 0 k ∧
      (∀ a∈U Rule30Realization.seed 0 k, a≤2^r) ∧
      ∀ j<k, ∀ a∈U Rule30Realization.seed 0 j, a<2^r := by
  let big (k : Nat) := ∃ a∈U Rule30Realization.seed 0 k, 2^r≤a
  have existsBig : ∃ k, big k :=
    ⟨2*2^r,2^r,(singleton_exact_minimum (2^r)).1,Nat.le_refl _⟩
  obtain ⟨n,hn⟩ := existsBig
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases soon : ∃ j<n, big j
    · obtain ⟨j,hj,hit⟩ := soon
      exact ih j hj hit
    · have earlier (j : Nat) (hj : j<n) (a : Nat) (ha : a∈U Rule30Realization.seed 0 j) :
          a<2^r := by
        apply Classical.byContradiction
        intro no
        exact soon ⟨j,hj,a,ha,by omega⟩
      exact ⟨n,(first_hitting_degree Rule30Realization.seed 0 r n earlier hn).1,
        (first_hitting_degree Rule30Realization.seed 0 r n earlier hn).2,earlier⟩

def sampled (k : Fin m → Nat) (t : Fin (2^m)) (j : Fin m) : Bool :=
  Rd Rule30Realization.seed 0 (k j) t.val

theorem singleton_uniform_doubling (m : Nat) :
    ∃ k : Fin m → Nat, (∀ i j, i.val<j.val → k i<k j) ∧
      (∀ s t : Fin (2^m), sampled k s=sampled k t → s=t) ∧
      (∀ v : Fin m → Bool, ∃ t : Fin (2^m), sampled k t=v) := by
  classical
  let k : Fin m → Nat := fun j => Classical.choose (singleton_first_hit j.val)
  have reached (j : Fin m) := Classical.choose_spec (singleton_first_hit j.val)
  let D : Fin m → List Nat := fun j => U Rule30Realization.seed 0 (k j)
  have valid : Triangular D := fun j => ⟨U_nodup _ _ _,(reached j).1,(reached j).2.1⟩
  have sample (t : Fin (2^m)) : reading D t=sampled k t := by
    funext j
    exact diagonal_recurrence _ _ singleton_right t.val (k j)
  have bij := triangular_bijection m D valid
  refine ⟨k,?_,?_⟩
  · intro i j ij
    have strict : 2^i.val < 2^j.val := Nat.pow_lt_pow_right (by decide) ij
    rcases Nat.lt_trichotomy (k i) (k j) with h | h | h
    · exact h
    · have hit := (reached j).1
      change 2^j.val ∈ U Rule30Realization.seed 0 (k j) at hit
      rw [← h] at hit
      have tooHigh := (reached i).2.1 _ hit
      omega
    · have hit := (reached j).1
      have tooEarly := (reached i).2.2 (k j) h _ hit
      omega
  · exact ⟨fun s t h => bij.1 s t ((sample s).trans (h.trans (sample t).symm)),
      fun v => by obtain ⟨t,ht⟩ := bij.2 v; exact ⟨t,(sample t).symm.trans ht⟩⟩

def r30 (l c r : Bool) : Bool := xor l (c || r)

theorem decide_true_eq_self (b : Bool) : decide (b = true) = b := by
  cases b <;> rfl

inductive TailKind where
  | vacuum | one | two | ether
  deriving DecidableEq

def tail (kind : TailKind) (d : Nat) : Bool :=
  match kind with
  | .vacuum => false
  | .one => decide (d = 1)
  | .two => decide (d = 2)
  | .ether => decide (d % 2 = 0)

def tailAt (R : Nat → Bool) (w : Nat) (kind : TailKind) : Prop :=
  ∀ d, 0 < d → R (w + d) = tail kind d

def step (nextCenter oldCenter : Bool) (R : Nat → Bool) (x : Nat) : Bool :=
  if x = 0 then nextCenter else
    r30 (if x = 1 then oldCenter else R (x - 1)) (R x) (R (x + 1))

/-- The East half-line, with index zero supplied by the center stream. -/
def east (c : Nat → Bool) (R : Nat → Bool) : Nat → Nat → Bool
  | 0, 0 => c 0
  | 0, x + 1 => R (x + 1)
  | t + 1, x => step (c (t + 1)) (c t) (east c R t) x

def stepTwo (c0 c1 c2 : Bool) (R : Nat → Bool) (x : Nat) : Bool :=
  step c2 c1 (step c1 c0 R) x

theorem east_two_eq (c : Nat → Bool) (R : Nat → Bool) (t x : Nat) :
    east c R (t + 2) x = stepTwo (c t) (c (t + 1)) (c (t + 2)) (east c R t) x := by
  change step (c (t + 2)) (c (t + 1)) (east c R (t + 1)) x = _
  change step (c (t + 2)) (c (t + 1))
    (step (c (t + 1)) (c t) (east c R t)) x = _
  rfl

def spike (x : Nat) : Bool := decide (x = 1)
def tau1Seed (x : Nat) : Bool := decide (x = 1 ∨ x = 2)

theorem r30_true_center (l r : Bool) : r30 l true r = !l := by
  cases l <;> cases r <;> decide

theorem r30_true_left (c r : Bool) : r30 true c r = !(c || r) := by
  cases c <;> cases r <;> decide

theorem stepTwo_formula {R : Nat → Bool} {c0 c1 c2 : Bool} {x : Nat} (hx : 3 ≤ x) :
    stepTwo c0 c1 c2 R x =
      r30 (r30 (R (x - 2)) (R (x - 1)) (R x))
          (r30 (R (x - 1)) (R x) (R (x + 1)))
          (r30 (R x) (R (x + 1)) (R (x + 2))) := by
  have h1 : x - 1 ≠ 1 := by omega
  have h2 : x ≠ 1 := by omega
  have h3 : x + 1 ≠ 1 := by omega
  simp [stepTwo, step, h1, h2, show x ≠ 0 by omega,
    show x - 1 ≠ 0 by omega,
    show x - 1 - 1 = x - 2 by omega, show x - 1 + 1 = x by omega,
    show x + 1 + 1 = x + 2 by omega]

/-- A row with the listed tail has the common four-bit boundary transition.
The four tail types are vacuum, a single extra black, a black two places out,
and the alternating ether. -/
theorem tail_boundary (R : Nat → Bool) (w : Nat) (kind : TailKind)
    (c0 c1 : Bool) (hw : 1 ≤ w) (hedge : R w = true)
    (hleft : (if w = 1 then c0 else R (w - 1)) = false)
    (htail : tailAt R w kind) :
    step c1 c0 R w = true ∧
    step c1 c0 R (w + 1) = xor true (tail kind 1 || tail kind 2) := by
  have hw1 : R (w + 1) = tail kind 1 := htail 1 (by omega)
  have hw2 : R (w + 2) = tail kind 2 := htail 2 (by omega)
  constructor
  · by_cases h : w = 1
    · subst w
      have hc0 : c0 = false := by simpa using hleft
      simp [step, hedge, r30, hc0]
    · have hn : w ≠ 0 := by omega
      have hp : (w + 1) ≠ 0 := by omega
      have hleft' : R (w - 1) = false := by simpa [h] using hleft
      simp [step, hn, h, hedge, hleft', r30]
  · have hn : w + 1 ≠ 0 := by omega
    have hp : w + 1 ≠ 1 := by omega
    have hw0 : w ≠ 0 := by omega
    simp [step, hw0, hedge, hw1, hw2, tail, r30]

theorem two_tick_boundary_bits (R : Nat → Bool) (w : Nat) (kind : TailKind)
    (c0 c1 c2 : Bool) (hw : 1 ≤ w) (hedge : R w = true)
    (hleft : (if w = 1 then c0 else R (w - 1)) = false)
    (htail : tailAt R w kind) :
    (step c1 c0 R (w + 1) || step c1 c0 R (w + 2)) = true ∧
    xor (step c1 c0 R (w + 1)) (step c1 c0 R (w + 2) || step c1 c0 R (w + 3)) = true ∧
    step c2 c1 (step c1 c0 R) (w + 1) = false ∧
    step c2 c1 (step c1 c0 R) (w + 2) = true := by
  have edge := tail_boundary R w kind c0 c1 hw hedge hleft htail
  have h1 : R (w + 1) = tail kind 1 := htail 1 (by omega)
  have h2 : R (w + 2) = tail kind 2 := htail 2 (by omega)
  have h3 : R (w + 3) = tail kind 3 := htail 3 (by omega)
  have p1 : step c1 c0 R (w + 1) = xor true (tail kind 1 || tail kind 2) := by
    have hn : w + 1 ≠ 0 := by omega
    have hp : w + 1 ≠ 1 := by omega
    have hw0 : w ≠ 0 := by omega
    simp [step, hw0, hedge, h1, h2, r30]
  have p2 : step c1 c0 R (w + 2) = xor (tail kind 1) (tail kind 2 || tail kind 3) := by
    have hn : w + 2 ≠ 0 := by omega
    have hp : w + 2 ≠ 1 := by omega
    simp [step, hp, h1, h2, h3, r30]
  have p3 : step c1 c0 R (w + 3) = xor (tail kind 2) (tail kind 3 || tail kind 4) := by
    have hn : w + 3 ≠ 0 := by omega
    have hp : w + 3 ≠ 1 := by omega
    have h4 := htail 4 (by omega)
    simp [step, hp, h2, h3, h4, r30]
  have hfront : step c1 c0 R w = true := edge.1
  have hpair : (step c1 c0 R (w + 1) || step c1 c0 R (w + 2)) = true := by
    rw [p1, p2]
    cases kind <;> decide
  have htip : xor (step c1 c0 R (w + 1))
      (step c1 c0 R (w + 2) || step c1 c0 R (w + 3)) = true := by
    rw [p1, p2, p3]
    cases kind <;> decide
  have hstep_w1 : step c2 c1 (step c1 c0 R) (w + 1) = false := by
    by_cases h : w = 1
    · subst w
      have hc0 : c0 = false := by simpa using hleft
      cases kind <;> simp [step, r30, hc0, hedge, h1, h2, h3, tail]
    · have hformula := stepTwo_formula (R := R) (c0 := c0) (c1 := c1) (c2 := c2)
        (x := w + 1) (by omega)
      have hleft' : R (w - 1) = false := by simpa [h] using hleft
      change stepTwo c0 c1 c2 R (w + 1) = false
      rw [hformula]
      cases kind <;> simp [hleft', hedge, h1, h2, h3, tail, r30, xor,
        show w + 1 - 2 = w - 1 by omega, show w + 1 - 1 = w by omega]
  have hstep_w2 : step c2 c1 (step c1 c0 R) (w + 2) = true := by
    have hformula := stepTwo_formula (R := R) (c0 := c0) (c1 := c1) (c2 := c2)
        (x := w + 2) (by omega)
    have h4 := htail 4 (by omega)
    change stepTwo c0 c1 c2 R (w + 2) = true
    rw [hformula]
    cases kind <;> simp [hedge, h1, h2, h3, h4, tail, r30, xor,
      show w + 2 - 2 = w by omega, show w + 2 - 1 = w + 1 by omega]
  exact ⟨hpair, htip, hstep_w1, hstep_w2⟩

theorem step_agrees_prefix {A B : Nat → Bool} {w : Nat}
    (hAB : ∀ x, 1 ≤ x → x ≤ w → A x = B x)
    (next old : Bool) {x : Nat} (hx : 1 ≤ x) (hbound : x < w) :
    step next old A x = step next old B x := by
  by_cases h1 : x = 1
  · subst x
    have hA1 := hAB 1 (by omega) (by omega)
    have hA2 := hAB 2 (by omega) (by omega)
    simp [step, hA1, hA2]
  · have hn : x ≠ 0 := by omega
    have hp : x ≠ 1 := h1
    have hleft := hAB (x - 1) (by omega) (by omega)
    have hmid := hAB x hx (by omega)
    have hright := hAB (x + 1) (by omega) (by omega)
    simp [step, hn, hp, hleft, hmid, hright]

theorem step_black_center (next old : Bool) (R : Nat → Bool) {x : Nat}
    (hx : 1 ≤ x) (hcenter : R x = true) :
    step next old R x = !(if x = 1 then old else R (x - 1)) := by
  by_cases h : x = 1
  · subst x; simp [step, hcenter, r30]
  · have hn : x ≠ 0 := by omega
    simp [step, hn, h, hcenter, r30]

theorem step_left_black (next old : Bool) (R : Nat → Bool) {x : Nat}
    (hx : 2 ≤ x) (hleft : R (x - 1) = true) :
    step next old R x = !(R x || R (x + 1)) := by
  have hn : x ≠ 0 := by omega
  have hp : x ≠ 1 := by omega
  simp [step, hn, hp, hleft, r30]

theorem two_tick_pair_agrees {A B : Nat → Bool} {w : Nat}
    (c0 c1 c2 : Bool) (ka kb : TailKind)
    (hw : 1 ≤ w) (hA : A w = true) (hB : B w = true)
    (hLA : (if w = 1 then c0 else A (w - 1)) = false)
    (hLB : (if w = 1 then c0 else B (w - 1)) = false)
    (tA : tailAt A w ka) (tB : tailAt B w kb)
    (hAB : ∀ x, 1 ≤ x → x ≤ w → A x = B x) :
    ∀ x, 1 ≤ x → x ≤ w + 2 →
      step c2 c1 (step c1 c0 A) x = step c2 c1 (step c1 c0 B) x := by
  have aEdge := tail_boundary A w ka c0 c1 hw hA hLA tA
  have bEdge := tail_boundary B w kb c0 c1 hw hB hLB tB
  have aTwo := two_tick_boundary_bits A w ka c0 c1 c2 hw hA hLA tA
  have bTwo := two_tick_boundary_bits B w kb c0 c1 c2 hw hB hLB tB
  have hAB1 : ∀ y, 1 ≤ y → y ≤ w → step c1 c0 A y = step c1 c0 B y := by
    intro y hy hyw
    by_cases h : y < w
    · exact step_agrees_prefix hAB c1 c0 hy h
    · have : y = w := by omega
      subst y
      rw [aEdge.1, bEdge.1]
  intro x hx hbound
  by_cases hlow : x < w
  · exact step_agrees_prefix hAB1 c2 c1 hx hlow
  · by_cases heq : x = w
    · subst x
      have hprev : (if w = 1 then c1 else step c1 c0 A (w - 1)) =
          (if w = 1 then c1 else step c1 c0 B (w - 1)) := by
        by_cases hw1 : w = 1
        · subst w
          rfl
        · have hlt : w - 1 < w := by omega
          have heqprev := hAB1 (w - 1) (by omega) (by omega)
          simpa [hw1] using heqprev
      have shA := step_black_center c2 c1 (step c1 c0 A) (x := w) (by omega) aEdge.1
      have shB := step_black_center c2 c1 (step c1 c0 B) (x := w) (by omega) bEdge.1
      rw [shA, shB, hprev]
    · by_cases hnext : x = w + 1
      · subst x
        rw [aTwo.2.2.1, bTwo.2.2.1]
      · have hlast : x = w + 2 := by omega
        subst x
        rw [aTwo.2.2.2, bTwo.2.2.2]

theorem tail_two_tick (R : Nat → Bool) (w : Nat) (kind : TailKind)
    (c0 c1 c2 : Bool) (hw : 1 ≤ w) (htail : tailAt R w kind) :
    tailAt (stepTwo c0 c1 c2 R) (w + 2) kind := by
  intro d hd
  have hform := stepTwo_formula (R := R) (c0 := c0) (c1 := c1) (c2 := c2)
    (x := w + 2 + d) (by omega)
  change stepTwo c0 c1 c2 R (w + 2 + d) = tail kind d
  rw [hform]
  have h0 : R (w + d) = tail kind d := htail d hd
  have h1 : R (w + d + 1) = tail kind (d + 1) := htail (d + 1) (by omega)
  have h2 : R (w + d + 2) = tail kind (d + 2) := htail (d + 2) (by omega)
  have h3 : R (w + d + 3) = tail kind (d + 3) := htail (d + 3) (by omega)
  have h4 : R (w + d + 4) = tail kind (d + 4) := htail (d + 4) (by omega)
  rw [show w + 2 + d = w + d + 2 by omega]
  rw [show w + d + 2 - 2 = w + d by omega,
    show w + d + 2 - 1 = w + d + 1 by omega,
    show w + d + 2 + 1 = w + d + 3 by omega,
    show w + d + 2 + 2 = w + d + 4 by omega]
  rw [h0, h1, h2, h3, h4]
  cases kind
  · simp [tail, r30]
  · by_cases hd1 : d = 1
    · subst d; simp [tail, r30]
    · by_cases hd2 : d = 2
      · subst d; simp [tail, r30]
      · have hd3 : 3 ≤ d := by omega
        simp [tail, r30, show d ≠ 1 by omega,
          show d + 2 ≠ 1 by omega, show d + 3 ≠ 1 by omega,
          show d + 4 ≠ 1 by omega]
  · by_cases hd1 : d = 1
    · subst d; simp [tail, r30]
    · by_cases hd2 : d = 2
      · subst d; simp [tail, r30]
      · have hd3 : 3 ≤ d := by omega
        simp [tail, r30, show d ≠ 2 by omega, show d + 1 ≠ 2 by omega,
          show d + 3 ≠ 2 by omega,
          show d + 4 ≠ 2 by omega]
  · by_cases heven : d % 2 = 0
    · have p1 : (d + 1) % 2 = 1 := by omega
      have p2 : (d + 2) % 2 = 0 := by omega
      have p3 : (d + 3) % 2 = 1 := by omega
      have p4 : (d + 4) % 2 = 0 := by omega
      simp [tail, r30, heven, p1, p2, p3, p4]
    · have hodd : d % 2 = 1 := by omega
      have p1 : (d + 1) % 2 = 0 := by omega
      have p2 : (d + 2) % 2 = 1 := by omega
      have p3 : (d + 3) % 2 = 0 := by omega
      have p4 : (d + 4) % 2 = 1 := by omega
      simp [tail, r30, hodd, p1, p2, p3, p4]

theorem w1_guard_counterexample (c : Nat → Bool) (hc : c 0 = true) :
    east c spike 2 1 ≠ east c tau1Seed 2 1 := by
  cases h1 : c 1 <;> simp [east, step, spike, tau1Seed, r30, hc, h1]


def attachTail (kind : TailKind) (row : Nat → Bool) (w x : Nat) : Bool :=
  if x≤w then row x else tail kind (x-w)

private theorem initial_positive (c A : Nat → Bool) {x : Nat} (positive : 0<x) :
    east c A 0 x = A x := by
  cases x with
  | zero => omega
  | succ x => rfl

private theorem next_two (c A : Nat → Bool) (t : Nat) :
    east c A (t+2) = stepTwo (c t) (c (t+1)) (c (t+2)) (east c A t) := by
  funext x
  rfl

structure EvenState (A B : Nat → Bool) (w : Nat) (boundary : Bool) (kind : TailKind) : Prop where
  leftTip : A w=true
  rightTip : B w=true
  leftGuard : (if w=1 then boundary else A (w-1))=false
  rightGuard : (if w=1 then boundary else B (w-1))=false
  leftTail : tailAt A w .vacuum
  rightTail : tailAt B w kind
  equalPrefix : ∀ x, 1≤x → x≤w → A x=B x

private theorem even_step {A B : Nat → Bool} {w : Nat} {c0 c1 c2 : Bool} {kind : TailKind}
    (wpos : 1≤w) (s : EvenState A B w c0 kind) :
    EvenState (stepTwo c0 c1 c2 A) (stepTwo c0 c1 c2 B) (w+2) c2 kind := by
  have a := two_tick_boundary_bits A w .vacuum c0 c1 c2 wpos s.leftTip s.leftGuard s.leftTail
  have b := two_tick_boundary_bits B w kind c0 c1 c2 wpos s.rightTip s.rightGuard s.rightTail
  refine ⟨a.2.2.2,b.2.2.2,?_,?_,tail_two_tick A w .vacuum c0 c1 c2 wpos s.leftTail,
    tail_two_tick B w kind c0 c1 c2 wpos s.rightTail,
    two_tick_pair_agrees c0 c1 c2 .vacuum kind wpos s.leftTip s.rightTip
      s.leftGuard s.rightGuard s.leftTail s.rightTail s.equalPrefix⟩
  · simpa [show w+2≠1 by omega, show w+2-1=w+1 by omega, stepTwo] using a.2.2.1
  · simpa [show w+2≠1 by omega, show w+2-1=w+1 by omega, stepTwo] using b.2.2.1

private theorem initial_state (c A : Nat → Bool) (w : Nat) (kind : TailKind)
    (pos : 1≤w) (tip : A w=true) (vac : ∀ x>w, A x=false)
    (guard : (if w=1 then c 0 else A (w-1))=false) :
    EvenState (east c A 0) (east c (attachTail kind A w) 0) w (c 0) kind := by
  have eq (x : Nat) (xp : 1≤x) (xb : x≤w) :
      east c A 0 x = east c (attachTail kind A w) 0 x := by
    rw [initial_positive _ _ (by omega),initial_positive _ _ (by omega)]
    simp [attachTail,xb]
  have a : east c A 0 w = true := by rwa [initial_positive _ _ (by omega)]
  refine ⟨a,(eq w pos (by omega)).symm.trans a,?_,?_,?_,?_,eq⟩
  · by_cases h : w=1
    · simpa [h] using guard
    · rw [ite_eq_right h,initial_positive _ _ (by omega)]
      simpa [h] using guard
  · by_cases h : w=1
    · simpa [h] using guard
    · rw [ite_eq_right h, ← eq (w-1) (by omega) (by omega),initial_positive _ _ (by omega)]
      simpa [h] using guard
  · intro d hd
    rw [initial_positive _ _ (by omega),vac _ (by omega)]
    rfl
  · intro d hd
    rw [initial_positive _ _ (by omega)]
    simp [attachTail,show ¬w+d≤w by omega]

theorem whole_time_agreement (c A : Nat → Bool) (W : Nat) (kind : TailKind)
    (pos : 1≤W) (tip : A W=true) (vac : ∀ x>W, A x=false)
    (guard : (if W=1 then c 0 else A (W-1))=false) :
    ∀ t x, 1≤x → x≤W+t-t%2 →
      east c A t x = east c (attachTail kind A W) t x := by
  have even (k : Nat) :
      EvenState (east c A (2*k)) (east c (attachTail kind A W) (2*k))
        (W+2*k) (c (2*k)) kind := by
    induction k with
    | zero => exact initial_state c A W kind pos tip vac guard
    | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega,show W+(2*k+2)=W+2*k+2 by omega,
        next_two c A, next_two c (attachTail kind A W)]
      exact even_step (by omega) ih
  intro t x low high
  let k := t/2
  have bound : x≤W+2*k := by dsimp [k]; omega
  have s := even k
  by_cases e : t%2=0
  · rw [show t=2*k by dsimp [k]; omega]
    exact s.equalPrefix x low bound
  · rw [show t=2*k+1 by dsimp [k]; omega]
    change step (c (2*k+1)) (c (2*k)) (east c A (2*k)) x =
      step (c (2*k+1)) (c (2*k)) (east c (attachTail kind A W) (2*k)) x
    by_cases h : x<W+2*k
    · exact step_agrees_prefix s.equalPrefix _ _ low h
    · have eq : x=W+2*k := by omega
      rw [eq]
      rw [(tail_boundary _ _ .vacuum _ _ (by omega) s.leftTip s.leftGuard s.leftTail).1,
        (tail_boundary _ _ kind _ _ (by omega) s.rightTip s.rightGuard s.rightTail).1]

/-- The three explicit right-tail perturbations of A. -/
def tau1 (A : Nat → Bool) (W : Nat) : Nat → Bool := attachTail .one A W
def tau2 (A : Nat → Bool) (W : Nat) : Nat → Bool := attachTail .two A W
def ether (A : Nat → Bool) (W : Nat) : Nat → Bool := attachTail .ether A W

/-- Exact right-edge vacuum/ether equivalence. For even ages the profiles
agree through W+t; for odd ages they agree through W+t-1. The W=1 case is
covered by the boundary guard c(0)=0. -/
theorem right_edge_vacuum_ether_equivalence (c A : Nat → Bool) (W : Nat)
    (pos : 1 ≤ W) (tip : A W = true) (vac : ∀ x > W, A x = false)
    (guard : (if W = 1 then c 0 else A (W - 1)) = false) :
    ∀ t x, 1 ≤ x → x ≤ W + t - t % 2 →
      east c A t x = east c (tau1 A W) t x ∧
      east c A t x = east c (tau2 A W) t x ∧
      east c A t x = east c (ether A W) t x := by
  intro t x hx hbound
  exact ⟨whole_time_agreement c A W .one pos tip vac guard t x hx hbound,
    whole_time_agreement c A W .two pos tip vac guard t x hx hbound,
    whole_time_agreement c A W .ether pos tip vac guard t x hx hbound⟩

end Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra
