module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30AffineFactors
public import Ruliology.CellularAutomata.Rule30OverlappingFactors
public import Ruliology.CellularAutomata.Rule30SharpFibers
public import Ruliology.CellularAutomata.Rule30FactorBalanceAndSurjectivity

/-!
# Canonical factor span width and exact one-step preimage fibers for Rule 30

Structural properties of one-step preimage fibers and canonical Rule 30 factor composites
`H ∘ evol · m` on bi-infinite binary configurations `Int → Bool`, built directly on
`Rule30Realization.evol`, `Rule30LightCone.evol_window`, `Rule30AffineFactors`
(`MinimalSpan`, `flipSite`, `flip_right_edge`, `flip_left_diagonal`, `solveConstraints`,
`solveConstraints_sound`, `right_diagonal_steering`), `Rule30SharpFibers.binary_strict`, and
`Rule30FactorBalanceAndSurjectivity.local_factor_global_surjective`:

1. `evol_one_step_fiber_sizes`: every bi-infinite row `y : Int → Bool` has 1, 2, or 3 one-step
   Rule 30 preimages (at least 1 by `local_factor_global_surjective`, at most 3 by
   `binary_strict`), and each cardinality occurs: `alt01` has unique preimage `alt01` (1), `0^∞`
   has exact preimages `0^∞` and `1^∞` (2), and `1^∞` has exact preimages `per3 0`, `per3 1`, and
   `per3 2` (3). This contrasts with the uniform `4 ^ m`-to-`1` finite-word preimage bijection of
   `Rule30EntropicBorders.uniform_four_pow_lightcone_preimages`.
2. `canonical_factor_exact_span_width`: for every `w_h ≥ 1`, arbitrary alphabet `α`, minimal-span
   block map `H : (Fin w_h → Bool) → α` (`Rule30AffineFactors.MinimalSpan`), and iterate `m : Nat`,
   the composite `fun x => H (fun j => evol x m j.val)` depends only on `[-m, w_h - 1 + m]` and
   depends essentially on both endpoints (`flipSite (-m)` and `flipSite (w_h - 1 + m)`), giving
   exact minimal span width `w_h + 2 * m`.

These results concern arbitrary bi-infinite Rule 30 configurations and make no claim about
Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CanonicalFactors
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30AffineFactors
  (zeroCfg MinimalSpan flipSite flip_right_edge flip_left_diagonal
   solveConstraints solveConstraints_sound right_diagonal_steering)
open Ruliology.CellularAutomata.Rule30OverlappingFactors
  (Row strip Same jump Exact Nonconstant)
open Ruliology.CellularAutomata.Rule30ElementaryFactors (observe)
open Ruliology.CellularAutomata.Rule30SharpFibers (Maximal binary_strict)
open Ruliology.CellularAutomata.Rule30FactorBalanceAndSurjectivity
  (local_factor_global_surjective)

/-! ## Section 1: Exact one-step bi-infinite preimage fiber sizes -/

/-- Alternating bi-infinite configuration `(01)^∞`: `false` at even sites, `true` at odd sites. -/
def alt01 (x : Int) : Bool := x % 2 != 0

/-- Period-3 translate of `(001)^∞`: `true` at sites congruent to `r` modulo `3`, `false` elsewhere. -/
def per3 (r : Int) (x : Int) : Bool := (x - r) % 3 == 0

private def ruleP (u : List Bool) : Bool :=
  match u with
  | [a, b, c] => rule a b c
  | _ => false

private theorem observe_ruleP (x : Row) (i : Int) :
    observe 1 3 ruleP x i = evol x 1 (i + 1) := by
  simp only [observe, strip, ruleP, Int.natCast_one, Int.mul_one]
  change rule (x i) (x (i + 1)) (x (i + 1 + 1)) = rule (x (i + 1 - 1)) (x (i + 1)) (x (i + 1 + 1))
  rw [show i + 1 - 1 = i by omega]

private theorem same_ruleP_iff (x y : Row) :
    Same 1 3 ruleP x y ↔ evol x 1 = evol y 1 := by
  constructor
  · intro h
    funext i
    have hi := h (i - 1)
    have h1 : observe 1 3 ruleP x (i - 1) = observe 1 3 ruleP y (i - 1) := hi
    rw [observe_ruleP, observe_ruleP, show i - 1 + 1 = i by omega] at h1
    exact h1
  · intro h k
    change observe 1 3 ruleP x k = observe 1 3 ruleP y k
    rw [observe_ruleP, observe_ruleP, h]

private theorem ruleP_nonconstant : Nonconstant 3 ruleP :=
  ⟨[false, false, false], [true, false, false], rfl, rfl, by decide⟩

private theorem ruleP_exact : Exact 1 3 1 0 ruleP := by
  intro x y hSame
  have hev : evol x 1 = evol y 1 := (same_ruleP_iff x y).mp hSame
  have hj : jump 1 0 x = jump 1 0 y := by
    funext i
    simp only [jump, Int.add_zero]
    exact congrFun hev i
  intro k
  rw [hj]

private theorem evol1_surjective (y : Int → Bool) : ∃ x : Int → Bool, evol x 1 = y := by
  obtain ⟨x, hx⟩ :=
    local_factor_global_surjective 3 1 0 ruleP (by omega) (by omega)
      ruleP_nonconstant ruleP_exact (fun i => y (i + 1))
  refine ⟨x, ?_⟩
  funext i
  have hi := hx (i - 1)
  rw [observe_ruleP, show i - 1 + 1 = i by omega] at hi
  exact hi

private theorem evol1_at_most_three (y x1 x2 x3 x4 : Int → Bool)
    (h1 : evol x1 1 = y) (h2 : evol x2 1 = y) (h3 : evol x3 1 = y) (h4 : evol x4 1 = y) :
    x1 = x2 ∨ x1 = x3 ∨ x1 = x4 ∨ x2 = x3 ∨ x2 = x4 ∨ x3 = x4 := by
  apply Classical.byContradiction
  intro hneg
  have h12 : x1 ≠ x2 := fun h => hneg (Or.inl h)
  have h13 : x1 ≠ x3 := fun h => hneg (Or.inr (Or.inl h))
  have h14 : x1 ≠ x4 := fun h => hneg (Or.inr (Or.inr (Or.inl h)))
  have h23 : x2 ≠ x3 := fun h => hneg (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h24 : x2 ≠ x4 := fun h => hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have h34 : x3 ≠ x4 := fun h => hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  let X : Nat → Row
    | 0 => x1
    | 1 => x2
    | 2 => x3
    | _ => x4
  have hmx : Maximal ruleP 2 x1 := by
    refine ⟨X, ?_, ?_⟩
    · intro n
      rw [same_ruleP_iff]
      match n with
      | 0 => rfl
      | 1 => exact h1.trans h2.symm
      | 2 => exact h1.trans h3.symm
      | _ + 3 => exact h1.trans h4.symm
    · intro i j hij hj
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
        first | exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 | omega
  exact binary_strict (r := 2) (t := 1) (d := 0) (B := ruleP)
    (by omega) (by omega) ruleP_exact ruleP_nonconstant x1 hmx

private theorem evol1_alt01 : evol alt01 1 = alt01 := by
  funext x
  change rule (alt01 (x - 1)) (alt01 x) (alt01 (x + 1)) = alt01 x
  unfold rule alt01
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h
  · have h1 : (x - 1) % 2 = 1 := by omega
    have h2 : (x + 1) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h1 : (x - 1) % 2 = 0 := by omega
    have h2 : (x + 1) % 2 = 0 := by omega
    simp [h, h1, h2]

private theorem evol1_alt01_unique (x : Int → Bool) (hx : evol x 1 = alt01) : x = alt01 := by
  funext i
  have heven : ∀ k : Int, k % 2 = 0 → x k = false ∧ x (k + 1) = true := by
    intro k hk
    have h0 := congrFun hx k
    have h1 := congrFun hx (k + 1)
    have h2 := congrFun hx (k + 2)
    have h3 := congrFun hx (k + 3)
    have h4 := congrFun hx (k + 4)
    have ha0 : alt01 k = false := by unfold alt01; simp [hk]
    have ha1 : alt01 (k + 1) = true := by unfold alt01; simp [show (k + 1) % 2 = 1 by omega]
    have ha2 : alt01 (k + 2) = false := by unfold alt01; simp [show (k + 2) % 2 = 0 by omega]
    have ha3 : alt01 (k + 3) = true := by unfold alt01; simp [show (k + 3) % 2 = 1 by omega]
    have ha4 : alt01 (k + 4) = false := by unfold alt01; simp [show (k + 4) % 2 = 0 by omega]
    rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4
    change rule (x (k - 1)) (x k) (x (k + 1)) = false at h0
    change rule (x (k + 1 - 1)) (x (k + 1)) (x (k + 1 + 1)) = true at h1
    change rule (x (k + 2 - 1)) (x (k + 2)) (x (k + 2 + 1)) = false at h2
    change rule (x (k + 3 - 1)) (x (k + 3)) (x (k + 3 + 1)) = true at h3
    change rule (x (k + 4 - 1)) (x (k + 4)) (x (k + 4 + 1)) = false at h4
    unfold rule at h0 h1 h2 h3 h4
    rw [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega] at h1
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 + 1 = k + 3 by omega] at h2
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 + 1 = k + 4 by omega] at h3
    rw [show k + 4 - 1 = k + 3 by omega, show k + 4 + 1 = k + 5 by omega] at h4
    cases hx0 : x k <;> cases hx1 : x (k + 1) <;> cases hx2 : x (k + 2) <;>
      cases hx3 : x (k + 3) <;> cases hx4 : x (k + 4) <;> cases hx5 : x (k + 5) <;>
      simp_all
  have hm : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hm with hm | hm
  · rw [(heven i hm).1]; unfold alt01; simp [hm]
  · have h := (heven (i - 1) (by omega)).2
    rw [show i - 1 + 1 = i by omega] at h
    rw [h]; unfold alt01; simp [hm]

private theorem zero_step_const (a b c d e : Bool)
    (h0 : rule a b c = false) (h1 : rule b c d = false) (h2 : rule c d e = false) :
    b = c := by
  revert a b c d e
  decide +kernel

private theorem evol1_zero_exact (x : Int → Bool) :
    evol x 1 = (fun _ => false) ↔ x = (fun _ => false) ∨ x = (fun _ => true) := by
  constructor
  · intro hx
    have hstep : ∀ i : Int, x i = x (i + 1) := by
      intro i
      have h0 : rule (x (i - 1)) (x i) (x (i + 1)) = false := congrFun hx i
      have h1 : rule (x i) (x (i + 1)) (x (i + 2)) = false := by
        have h := congrFun hx (i + 1)
        change rule (x (i + 1 - 1)) (x (i + 1)) (x (i + 1 + 1)) = false at h
        simpa only [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] using h
      have h2 : rule (x (i + 1)) (x (i + 2)) (x (i + 3)) = false := by
        have h := congrFun hx (i + 2)
        change rule (x (i + 2 - 1)) (x (i + 2)) (x (i + 2 + 1)) = false at h
        simpa only [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega] using h
      exact zero_step_const (x (i - 1)) (x i) (x (i + 1)) (x (i + 2)) (x (i + 3)) h0 h1 h2
    have hpos : ∀ n : Nat, x (n : Int) = x 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [← ih]; exact (hstep (n : Int)).symm
    have hneg : ∀ n : Nat, x (-(n : Int)) = x 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        have hs := hstep (-((n + 1 : Nat) : Int))
        rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega] at hs
        exact hs.trans ih
    have hall : ∀ i : Int, x i = x 0 := by
      intro i
      by_cases hi : 0 ≤ i
      · have h := hpos i.toNat
        rwa [show (i.toNat : Int) = i by omega] at h
      · have h := hneg (-i).toNat
        rwa [show -((-i).toNat : Int) = i by omega] at h
    cases h0 : x 0 with
    | false => exact Or.inl (funext fun i => (hall i).trans h0)
    | true => exact Or.inr (funext fun i => (hall i).trans h0)
  · intro h
    rcases h with rfl | rfl <;> (funext _; rfl)

private theorem one_step_per3 (a b c d e : Bool)
    (h0 : rule a b c = true) (h1 : rule b c d = true) (h2 : rule c d e = true) :
    d = a ∧ ((a = false ∧ b = false ∧ c = true) ∨
             (a = false ∧ b = true ∧ c = false) ∨
             (a = true ∧ b = false ∧ c = false)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [rule] at h0 h1 h2 ⊢

private theorem evol1_per3 (r : Int) : evol (per3 r) 1 = (fun _ => true) := by
  funext i
  change rule (per3 r (i - 1)) (per3 r i) (per3 r (i + 1)) = true
  unfold rule per3
  have hm : (i - r) % 3 = 0 ∨ (i - r) % 3 = 1 ∨ (i - r) % 3 = 2 := by omega
  rcases hm with h | h | h
  · rw [show (i - 1 - r) % 3 = 2 by omega, h, show (i + 1 - r) % 3 = 1 by omega]; rfl
  · rw [show (i - 1 - r) % 3 = 0 by omega, h, show (i + 1 - r) % 3 = 2 by omega]; rfl
  · rw [show (i - 1 - r) % 3 = 1 by omega, h, show (i + 1 - r) % 3 = 0 by omega]; rfl

private theorem evol1_one_exact (x : Int → Bool) :
    evol x 1 = (fun _ => true) ↔ x = per3 0 ∨ x = per3 1 ∨ x = per3 2 := by
  constructor
  · intro hx
    have hlocal : ∀ i : Int, x (i + 3) = x i ∧
        ((x i = false ∧ x (i + 1) = false ∧ x (i + 2) = true) ∨
         (x i = false ∧ x (i + 1) = true ∧ x (i + 2) = false) ∨
         (x i = true ∧ x (i + 1) = false ∧ x (i + 2) = false)) := by
      intro i
      have h0 : rule (x i) (x (i + 1)) (x (i + 2)) = true := by
        have h := congrFun hx (i + 1)
        change rule (x (i + 1 - 1)) (x (i + 1)) (x (i + 1 + 1)) = true at h
        simpa only [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] using h
      have h1 : rule (x (i + 1)) (x (i + 2)) (x (i + 3)) = true := by
        have h := congrFun hx (i + 2)
        change rule (x (i + 2 - 1)) (x (i + 2)) (x (i + 2 + 1)) = true at h
        simpa only [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega] using h
      have h2 : rule (x (i + 2)) (x (i + 3)) (x (i + 4)) = true := by
        have h := congrFun hx (i + 3)
        change rule (x (i + 3 - 1)) (x (i + 3)) (x (i + 3 + 1)) = true at h
        simpa only [show i + 3 - 1 = i + 2 by omega, show i + 3 + 1 = i + 4 by omega] using h
      exact one_step_per3 (x i) (x (i + 1)) (x (i + 2)) (x (i + 3)) (x (i + 4)) h0 h1 h2
    have hper : ∀ i : Int, x (i + 3) = x i := fun i => (hlocal i).1
    have hpos : ∀ (n : Nat) (r : Int), x (r + 3 * (n : Int)) = x r := by
      intro n r; induction n with
      | zero => simp
      | succ n ih =>
        rw [show r + 3 * ((n + 1 : Nat) : Int) = (r + 3 * (n : Int)) + 3 by omega, hper, ih]
    have hneg : ∀ (n : Nat) (r : Int), x (r - 3 * (n : Int)) = x r := by
      intro n r; induction n with
      | zero => simp
      | succ n ih =>
        have hs := hper (r - 3 * ((n + 1 : Nat) : Int))
        rw [show r - 3 * ((n + 1 : Nat) : Int) + 3 = r - 3 * (n : Int) by omega] at hs
        exact hs.symm.trans ih
    have hmod : ∀ i : Int, x i = x (i % 3) := by
      intro i
      let q := i / 3
      let r := i % 3
      have hqr : i = r + 3 * q := by omega
      by_cases hq : 0 ≤ q
      · have h := hpos q.toNat r
        rwa [show r + 3 * (q.toNat : Int) = i by omega] at h
      · have h := hneg (-q).toNat r
        rwa [show r - 3 * ((-q).toNat : Int) = i by omega] at h
    rcases (hlocal 0).2 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · simp only [Int.zero_add] at h1 h2
      right; right
      funext i; rw [hmod i]
      have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · simp [per3, hm, h0, show (i - 2) % 3 = 1 by omega]
      · simp [per3, hm, h1, show (i - 2) % 3 = 2 by omega]
      · simp [per3, hm, h2, show (i - 2) % 3 = 0 by omega]
    · simp only [Int.zero_add] at h1 h2
      right; left
      funext i; rw [hmod i]
      have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · simp [per3, hm, h0, show (i - 1) % 3 = 2 by omega]
      · simp [per3, hm, h1, show (i - 1) % 3 = 0 by omega]
      · simp [per3, hm, h2, show (i - 1) % 3 = 1 by omega]
    · simp only [Int.zero_add] at h1 h2
      left
      funext i; rw [hmod i]
      have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · simp [per3, hm, h0]
      · simp [per3, hm, h1]
      · simp [per3, hm, h2]
  · intro h
    rcases h with rfl | rfl | rfl
    · exact evol1_per3 0
    · exact evol1_per3 1
    · exact evol1_per3 2

/-- Every bi-infinite row `y : Int → Bool` has 1, 2, or 3 one-step Rule 30 preimages (at least 1 by
`Rule30FactorBalanceAndSurjectivity.local_factor_global_surjective`, at most 3 by
`Rule30SharpFibers.binary_strict`), and each cardinality occurs: `alt01` has unique preimage
`alt01` (1), `0^∞` has exact preimages `0^∞` and `1^∞` (2), and `1^∞` has exact preimages
`per3 0`, `per3 1`, and `per3 2` (3). -/
theorem evol_one_step_fiber_sizes :
    (∀ y : Int → Bool, ∃ x : Int → Bool, evol x 1 = y) ∧
    (∀ y x1 x2 x3 x4 : Int → Bool,
      evol x1 1 = y → evol x2 1 = y → evol x3 1 = y → evol x4 1 = y →
      x1 = x2 ∨ x1 = x3 ∨ x1 = x4 ∨ x2 = x3 ∨ x2 = x4 ∨ x3 = x4) ∧
    (∀ x : Int → Bool, evol x 1 = alt01 ↔ x = alt01) ∧
    ((fun _ : Int => false) ≠ (fun _ : Int => true) ∧
      ∀ x : Int → Bool, evol x 1 = (fun _ => false) ↔
        x = (fun _ => false) ∨ x = (fun _ => true)) ∧
    (per3 0 ≠ per3 1 ∧ per3 0 ≠ per3 2 ∧ per3 1 ≠ per3 2 ∧
      ∀ x : Int → Bool, evol x 1 = (fun _ => true) ↔
        x = per3 0 ∨ x = per3 1 ∨ x = per3 2) := by
  refine ⟨evol1_surjective, evol1_at_most_three, ?_, ?_, ?_⟩
  · intro x; exact ⟨evol1_alt01_unique x, fun h => h ▸ evol1_alt01⟩
  · refine ⟨?_, evol1_zero_exact⟩
    intro h; have := congrFun h 0; cases this
  · refine ⟨?_, ?_, ?_, evol1_one_exact⟩
    · intro h; have := congrFun h 0; simp [per3] at this
    · intro h; have := congrFun h 0; simp [per3] at this
    · intro h; have := congrFun h 1; simp [per3] at this

/-! ## Section 2: Exact minimal span width `w_h + 2 * m` for `H ∘ evol · m` -/

/-- For every `w_h ≥ 1`, arbitrary alphabet `α`, minimal-span block map `H : (Fin w_h → Bool) → α`
(`Rule30AffineFactors.MinimalSpan`), and iterate `m : Nat`, the composite
`fun x => H (fun j => evol x m j.val)` depends only on `[-m, w_h - 1 + m]` and depends
essentially on both `-m` and `w_h - 1 + m` (exact minimal span `w_h + 2 * m`). -/
theorem canonical_factor_exact_span_width {α : Type}
    (w_h : Nat) (hw : 1 ≤ w_h) (H : (Fin w_h → Bool) → α)
    (hMS : MinimalSpan hw H) (m : Nat) :
    let comp : (Int → Bool) → α := fun x => H (fun j => evol x m (j.val : Int))
    (∀ x y : Int → Bool, (∀ p : Int, -(m : Int) ≤ p → p ≤ ((w_h - 1 + m : Nat) : Int) → x p = y p) →
      comp x = comp y) ∧
    (∃ x : Int → Bool, comp (flipSite (-(m : Int)) x) ≠ comp x) ∧
    (∃ x : Int → Bool, comp (flipSite ((w_h - 1 + m : Nat) : Int) x) ≠ comp x) := by
  intro comp
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    dsimp only [comp]
    congr 1; funext j
    exact Rule30LightCone.evol_window (fun p hp1 hp2 => hxy p (by omega) (by omega))
  · obtain ⟨u1, u2, hagree, hne⟩ := hMS.1
    have hu0 : u1 ⟨0, by omega⟩ ≠ u2 ⟨0, by omega⟩ := by
      intro h0; apply hne; congr 1; funext j
      by_cases hj : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj; rw [this, h0]
      · exact hagree j hj
    let cs : List (Nat × Int × Bool) :=
      (List.finRange w_h).map (fun j => (m, (j.val : Int), u1 j))
    have hstrict : ∀ i j, i < j → (hi : i < cs.length) → (hj : j < cs.length) →
        cs[i].2.1 - (cs[i].1 : Int) < cs[j].2.1 - (cs[j].1 : Int) := by
      intro i j hij hi hj
      simp only [cs, List.length_map, List.length_finRange] at hi hj
      simp only [cs, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      omega
    obtain ⟨hsat, _⟩ := solveConstraints_sound zeroCfg cs hstrict
    let x := solveConstraints zeroCfg cs
    have hcs : ∀ j : Fin w_h, evol x m (j.val : Int) = u1 j := by
      intro j
      have h := hsat j.val (by simp [cs])
      simpa [cs] using h
    have hfe := flip_right_edge m (-(m : Int)) x
    refine ⟨x, ?_⟩
    dsimp only [comp]
    have hflip : (fun j : Fin w_h => evol (flipSite (-(m : Int)) x) m (j.val : Int)) = u2 := by
      funext j
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0]
        have hf := hfe.2
        have hcs0 : evol x m 0 = u1 ⟨0, by omega⟩ := hcs ⟨0, by omega⟩
        rw [show -(m : Int) + (m : Int) = 0 by omega, hcs0] at hf
        rw [show ((⟨0, by omega⟩ : Fin w_h).val : Int) = 0 by rfl, hf]
        cases ha : u1 ⟨0, by omega⟩ <;> cases hb : u2 ⟨0, by omega⟩ <;> rw [ha, hb] at hu0 <;> simp_all
      · have hgt : -(m : Int) + (m : Int) < (j.val : Int) := by omega
        rw [hfe.1 (j.val : Int) hgt, hcs j, hagree j hj]
    have horig : (fun j : Fin w_h => evol x m (j.val : Int)) = u1 := funext hcs
    rw [hflip, horig]
    exact fun heq => hne heq.symm
  · obtain ⟨v1, v2, hagree, hne⟩ := hMS.2
    let a : Fin (w_h - 1) → Bool := fun j => v1 ⟨j.val, by omega⟩
    obtain ⟨x, hdiag, hrow⟩ := right_diagonal_steering w_h m hw a
    let q : Int := ((w_h - 1 + m : Nat) : Int)
    have hfl := flip_left_diagonal m q x
    have hne_end : evol (flipSite q x) m (q - (m : Int)) ≠ evol x m (q - (m : Int)) :=
      hfl.2.mpr (fun r hr => by
        have h := hdiag r hr
        rw [show ((w_h - 1 : Int) + (m : Int)) - 1 - (r : Int) = q - 1 - (r : Int) by omega] at h
        exact h)
    have hqm : q - (m : Int) = ((w_h - 1 : Nat) : Int) := by dsimp [q]; omega
    rw [hqm] at hne_end
    have hleft : ∀ j : Fin w_h, j.val ≠ w_h - 1 →
        evol (flipSite q x) m (j.val : Int) = evol x m (j.val : Int) := fun j hj =>
      hfl.1 (j.val : Int) (by omega)
    have hpair : (∀ j : Fin w_h, j.val ≠ w_h - 1 → evol x m (j.val : Int) = v1 j) ∧
        (∀ j : Fin w_h, j.val ≠ w_h - 1 → evol (flipSite q x) m (j.val : Int) = v1 j) := by
      constructor
      · intro j hj; exact hrow j.val (by omega)
      · intro j hj; rw [hleft j hj]; exact hrow j.val (by omega)
    have hv_last : v1 ⟨w_h - 1, by omega⟩ ≠ v2 ⟨w_h - 1, by omega⟩ := by
      intro hlast; apply hne; congr 1; funext j
      by_cases hj : j.val = w_h - 1
      · have : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj; rw [this, hlast]
      · exact hagree j hj
    refine ⟨x, ?_⟩
    dsimp only [comp]
    cases hbx : evol x m ((w_h - 1 : Nat) : Int) <;> cases hbv1 : v1 ⟨w_h - 1, by omega⟩
    · have hx_eq : (fun j : Fin w_h => evol x m (j.val : Int)) = v1 := by
        funext j; by_cases hj : j.val = w_h - 1
        · rw [hj, hbx]; have : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj; rw [this, hbv1]
        · exact hpair.1 j hj
      have hfx_eq : (fun j : Fin w_h => evol (flipSite q x) m (j.val : Int)) = v2 := by
        funext j; by_cases hj : j.val = w_h - 1
        · have hj' : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj
          rw [hj, hj']
          cases hbf : evol (flipSite q x) m ((w_h - 1 : Nat) : Int) <;>
            cases hbv2 : v2 ⟨w_h - 1, by omega⟩ <;> simp_all
        · rw [hpair.2 j hj, hagree j hj]
      rw [hfx_eq, hx_eq]; exact fun h => hne h.symm
    · have hx_eq : (fun j : Fin w_h => evol x m (j.val : Int)) = v2 := by
        funext j; by_cases hj : j.val = w_h - 1
        · have hj' : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj
          rw [hj, hj', hbx]
          cases hbv2 : v2 ⟨w_h - 1, by omega⟩ <;> simp_all
        · rw [hpair.1 j hj, hagree j hj]
      have hfx_eq : (fun j : Fin w_h => evol (flipSite q x) m (j.val : Int)) = v1 := by
        funext j; by_cases hj : j.val = w_h - 1
        · have hj' : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj
          rw [hj, hj', hbv1]
          cases hbf : evol (flipSite q x) m ((w_h - 1 : Nat) : Int) <;> simp_all
        · exact hpair.2 j hj
      rw [hfx_eq, hx_eq]; exact hne
    · have hx_eq : (fun j : Fin w_h => evol x m (j.val : Int)) = v2 := by
        funext j; by_cases hj : j.val = w_h - 1
        · have hj' : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj
          rw [hj, hj', hbx]
          cases hbv2 : v2 ⟨w_h - 1, by omega⟩ <;> simp_all
        · rw [hpair.1 j hj, hagree j hj]
      have hfx_eq : (fun j : Fin w_h => evol (flipSite q x) m (j.val : Int)) = v1 := by
        funext j; by_cases hj : j.val = w_h - 1
        · have hj' : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj
          rw [hj, hj', hbv1]
          cases hbf : evol (flipSite q x) m ((w_h - 1 : Nat) : Int) <;> simp_all
        · exact hpair.2 j hj
      rw [hfx_eq, hx_eq]; exact hne
    · have hx_eq : (fun j : Fin w_h => evol x m (j.val : Int)) = v1 := by
        funext j; by_cases hj : j.val = w_h - 1
        · rw [hj, hbx]; have : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj; rw [this, hbv1]
        · exact hpair.1 j hj
      have hfx_eq : (fun j : Fin w_h => evol (flipSite q x) m (j.val : Int)) = v2 := by
        funext j; by_cases hj : j.val = w_h - 1
        · have hj' : j = ⟨w_h - 1, by omega⟩ := Fin.ext hj
          rw [hj, hj']
          cases hbf : evol (flipSite q x) m ((w_h - 1 : Nat) : Int) <;>
            cases hbv2 : v2 ⟨w_h - 1, by omega⟩ <;> simp_all
        · rw [hpair.2 j hj, hagree j hj]
      rw [hfx_eq, hx_eq]; exact fun h => hne h.symm

end Ruliology.CellularAutomata.Rule30CanonicalFactors
