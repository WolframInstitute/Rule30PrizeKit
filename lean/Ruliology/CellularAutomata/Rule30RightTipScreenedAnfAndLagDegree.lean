module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30TopCoefficient
public import Ruliology.CellularAutomata.Rule30AlgebraicDegree
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# Right-tip-screened ANF degree, odd-weight signed bias, and lag-`p` collision-mask degree

Reusing `Rule30Realization.evol`, `Rule30TopCoefficient.cons`, the unscreened ANF degree
classification `Rule30AlgebraicDegree.rule30_exact_anf_degree_all_n` (compare also
`Rule30EveryConeCell`), and the eastern right-corner independence theorem
`Rule30EvasivenessCertificate.right_corner_indep` (from `Rule30ConeNoiseStability`), this
module establishes five structural theorems on the algebraic normal form (ANF) and truth-table
bias of Rule 30 light-cone functions `F30 k r = evol (embedRow k r) k 0`:

1. `right_tip_screened_anf_deg_and_unique_top`: under `x_{-k} = x_k = 1`, `F30_LR k` is independent
   of `x_{k-1}` for every `k ≥ 1`. On this slice the `2k - 1` interior variables `x_{-k+1}, ..., x_{k-1}` have exact ANF
   degree `2k - 3` and unique symmetric top monomial `∏_{j=-(k-2)}^{k-2} x_j` (`symTopLR k`)
   for every `k ≥ 4`.
2. `left_crystal_screened_anf_deg_and_unique_top`: under `x_{-k} = x_{-k+1} = x_k = 1`
   (`F30_LC k`), the `2k - 2` interior variables `x_{-k+2}, ..., x_{k-1}` have exact ANF
   degree `2k - 3` and unique symmetric top monomial `∏_{j=-(k-2)}^{k-2} x_j` (`symTopLC k`)
   for every `k ≥ 2`.
3. `odd_weight_signed_bias_mod4`: for every `k ≥ 2` on the zero-left slice `(0, 0, u)`
   (`2k - 1` variables) and for every `k ≥ 3` and all boundary bits `a0, a1, b : Bool` on the
   right-tip-screened slice `(a0, a1, u, b, 1)` (`2k - 3` variables), the truth table has odd
   Hamming weight (`weightSum % 2 = 1`) and signed bias `|signedBias| % 4 = 2 ≠ 0`.
4. `screened_lag_odd_weight_signed_bias_mod4`: for every `k ≥ 3`, every lag `1 ≤ p ≤ k`, and all
   boundary bits `a0, a1, b : Bool`, the lag-`p` center difference
   `xor (evol (embedRow k r) k 0) (evol (embedRow k r) (k - p) 0)` on the right-tip-screened slice
   `r = cons a0 (cons a1 (withRight2 (2 * k - 3) b u))` (`2k - 3` variables) also has odd Hamming
   weight (`weightSum % 2 = 1`) and signed bias `|signedBias| % 4 = 2 ≠ 0`.
5. `lag_collision_mask_anf_deg_and_unique_top`: for every `k : Nat` and `p ≥ 1` with
   `k + p ≥ 3`, the lag-`p` collision mask
   `lagMask k p r = xor (evol (embedRow (k + p) r) (k + p) 0) (evol (embedRow (k + p) r) k 0)`
   has exact ANF degree `2(k + p) - 1` and unique top monomial
   `∏_{j=-(k+p-2)}^{k+p} x_j` (`topMonomial`).

These are structural ANF and bias theorems on finite light-cone functions and do not settle
Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightTipScreenedAnfAndLagDegree

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30TopCoefficient (cons psum_first)
open Ruliology.CellularAutomata.Rule30WedgeParity
  (Dep dep_coord dep_mono dep_xor upd psum psum_xor psum_const)
open Ruliology.CellularAutomata.Rule30LinearComplexity (DistinctList setCell subcubeXorSum)
open Ruliology.CellularAutomata.Rule30AlgebraicDegree (coneVarsDesc rule30_exact_anf_degree_all_n psum_congr_low)
open Ruliology.CellularAutomata.Rule30EvasivenessCertificate (evol_cone evol_succ_first right_corner_indep)

/-! ### Section 1: Light-cone observables on `Rule30Realization.evol` and ANF / bias primitives -/

/-- Embed a left-aligned cone row `r : Nat → Bool` into `Int → Bool` at horizon `k`,
placing `r i` at site `i - k` (so `r 0 .. r (2 * k)` occupy `-k .. k`). -/
def embedRow (k : Nat) (r : Nat → Bool) (p : Int) : Bool :=
  if 0 ≤ p + (k : Int) then r (p + (k : Int)).toNat else false

/-- The `k`-step Rule 30 cone apex `F_30^k` as a Boolean function of `r 0 .. r (2 * k)`,
defined directly via `Rule30Realization.evol`. -/
def F30 (k : Nat) (r : Nat → Bool) : Bool :=
  evol (embedRow k r) k 0

/-- Fix index `n` of a bit-stream to `true` (right-edge boundary `x_k = 1`). -/
def withRight1 (n : Nat) (r : Nat → Bool) : Nat → Bool :=
  upd r n true

/-- Fix index `n` to `b` and index `n + 1` to `true` (right-tip boundary `x_{k-1} = b, x_k = 1`). -/
def withRight2 (n : Nat) (b : Bool) (r : Nat → Bool) : Nat → Bool :=
  upd (upd r (n + 1) true) n b

/-- Right-tip-screened `F_30^k` under `x_{-k} = 1, x_k = 1`, as a function of the `2 * k - 1`
interior variables `x_{-k+1}, ..., x_{k-1}`. -/
def F30_LR (k : Nat) (r : Nat → Bool) : Bool :=
  F30 k (withRight1 (2 * k) (cons true r))

/-- Right-tip-screened `F_30^k` under `x_{-k} = x_{-k+1} = x_k = 1`, as a function of the
`2 * k - 2` interior variables `x_{-k+2}, ..., x_{k-1}`. -/
def F30_LC (k : Nat) (r : Nat → Bool) : Bool :=
  F30 k (withRight1 (2 * k) (cons true (cons true r)))

/-- Lag-`p` collision mask `evol x (k + p) 0 ^^ evol x k 0` on aligned cone coordinates
`x = embedRow (k + p) r` over the `2 * (k + p) + 1` variables `x_{-(k+p)}, ..., x_{k+p}`. -/
def lagMask (k p : Nat) (r : Nat → Bool) : Bool :=
  xor (evol (embedRow (k + p) r) (k + p) 0) (evol (embedRow (k + p) r) k 0)

/-- Hamming weight `∑_{x ∈ {0,1}^n} [f(x) = true]` over the first `n` variables. -/
def weightSum : Nat → ((Nat → Bool) → Bool) → Nat
  | 0, f => if f (fun _ => false) then 1 else 0
  | n + 1, f => weightSum n (fun r => f (cons false r)) + weightSum n (fun r => f (cons true r))

/-- Exact signed bias `∑_{x ∈ {0,1}^n} (-1)^{f(x)} = 2^n - 2 * weightSum n f` over `Int`. -/
def signedBias (n : Nat) (f : (Nat → Bool) → Bool) : Int :=
  ((2 ^ n : Nat) : Int) - 2 * (weightSum n f : Int)

/-- ANF (Möbius) coefficient of monomial `∏_{i < n, S i = true} x_i` in `f`. -/
def anfCoeff : Nat → ((Nat → Bool) → Bool) → (Nat → Bool) → Bool
  | 0, f, _ => f (fun _ => false)
  | n + 1, f, S =>
    if S 0 then
      xor (anfCoeff n (fun r => f (cons false r)) (fun i => S (i + 1)))
          (anfCoeff n (fun r => f (cons true r)) (fun i => S (i + 1)))
    else
      anfCoeff n (fun r => f (cons false r)) (fun i => S (i + 1))

/-- Cardinality (degree) of a monomial subset `S` on `{0, ..., n - 1}`. -/
def subsetCard : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => (if S 0 then 1 else 0) + subsetCard n (fun i => S (i + 1))

/-- Symmetric top monomial `∏_{j=-(k-2)}^{k-2} x_j` inside the `2 * k - 1` interior variables
`x_{-k+1}, ..., x_{k-1}` of `F30_LR k` (indices `1 .. 2 * k - 3`). -/
def symTopLR (k : Nat) : Nat → Bool := fun i => decide (1 ≤ i ∧ i < 2 * k - 2)

/-- Symmetric top monomial `∏_{j=-(k-2)}^{k-2} x_j` inside the `2 * k - 2` interior variables
`x_{-k+2}, ..., x_{k-1}` of `F30_LC k` (indices `0 .. 2 * k - 4`). -/
def symTopLC (k : Nat) : Nat → Bool := fun i => decide (i < 2 * k - 3)

/-- Top monomial `∏_{j=-(m-2)}^m x_j` in `0 .. 2 * m` (indices `2 .. 2 * m`). -/
def topMonomial : Nat → Bool := fun i => decide (2 ≤ i)

/-! ### Section 2: Private window dynamics, parity sums, and bridge to `Rule30AlgebraicDegree` -/

private def stepWindow (r : Nat → Bool) (i : Nat) : Bool :=
  rule (r i) (r (i + 1)) (r (i + 2))

private theorem withRight1_eq {n i : Nat} {r : Nat → Bool} (h : i = n) :
    withRight1 n r i = true := ite_eq_left h

private theorem withRight1_ne {n i : Nat} {r : Nat → Bool} (h : i ≠ n) :
    withRight1 n r i = r i := ite_eq_right h

private theorem withRight2_eq0 {n i : Nat} {b : Bool} {r : Nat → Bool} (h : i = n) :
    withRight2 n b r i = b := ite_eq_left h

private theorem withRight2_eq1 {n i : Nat} {b : Bool} {r : Nat → Bool} (h : i = n + 1) :
    withRight2 n b r i = true := by
  unfold withRight2 upd; rw [ite_eq_right (by omega), ite_eq_left h]

private theorem withRight2_ne {n i : Nat} {b : Bool} {r : Nat → Bool} (h0 : i ≠ n) (h1 : i ≠ n + 1) :
    withRight2 n b r i = r i := by
  unfold withRight2 upd; rw [ite_eq_right h0, ite_eq_right h1]

private theorem cons_false_zero : cons false (fun _ => false) = (fun _ => false) := by
  funext i; cases i <;> rfl

private theorem stepWindow_cons (b : Bool) (r : Nat → Bool) :
    stepWindow (cons b r) = cons (xor b (r 0 || r 1)) (stepWindow r) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem withRight2_cons (m : Nat) (a b : Bool) (w : Nat → Bool) :
    withRight2 (m + 1) b (cons a w) = cons a (withRight2 m b w) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [withRight2, upd, cons]

private theorem F30_zero (r : Nat → Bool) : F30 0 r = r 0 := by
  simp [F30, evol, embedRow]

private theorem F30_succ (k : Nat) (r : Nat → Bool) :
    F30 (k + 1) r = F30 k (stepWindow r) := by
  unfold F30
  rw [evol_succ_first]
  apply evol_cone k _ _ 0
  intro q h1 h2
  simp only [evol, embedRow, stepWindow]
  have h0 : 0 ≤ q + (k : Int) := by omega
  have hm : 0 ≤ q - 1 + ((k + 1 : Nat) : Int) := by omega
  have hc : 0 ≤ q + ((k + 1 : Nat) : Int) := by omega
  have hp : 0 ≤ q + 1 + ((k + 1 : Nat) : Int) := by omega
  rw [ite_eq_left h0, ite_eq_left hm, ite_eq_left hc, ite_eq_left hp]
  have e1 : (q - 1 + ((k + 1 : Nat) : Int)).toNat = (q + (k : Int)).toNat := by omega
  have e2 : (q + ((k + 1 : Nat) : Int)).toNat = (q + (k : Int)).toNat + 1 := by omega
  have e3 : (q + 1 + ((k + 1 : Nat) : Int)).toNat = (q + (k : Int)).toNat + 2 := by omega
  rw [e1, e2, e3]

private theorem F30_dependsOn (k : Nat) : Dep 0 (2 * k + 1) (F30 k) := by
  intro r₁ r₂ h
  unfold F30
  apply evol_cone k _ _ 0
  intro q h1 h2
  simp only [embedRow]
  have hpos : 0 ≤ q + (k : Int) := by omega
  rw [ite_eq_left hpos, ite_eq_left hpos]
  exact h (q + (k : Int)).toNat (Nat.zero_le _) (by omega)

private theorem lagMask_eq_xor_shift (k p : Nat) (r : Nat → Bool) :
    lagMask k p r = xor (F30 (k + p) r) (F30 k (fun i => r (i + p))) := by
  unfold lagMask F30
  congr 1
  apply evol_cone k _ _ 0
  intro q h1 h2
  simp only [embedRow]
  have ha : 0 ≤ q + ((k + p : Nat) : Int) := by omega
  have hb : 0 ≤ q + (k : Int) := by omega
  rw [ite_eq_left ha, ite_eq_left hb]
  have heq : (q + ((k + p : Nat) : Int)).toNat = (q + (k : Int)).toNat + p := by omega
  rw [heq]

private theorem dep_cons_fix {n : Nat} {f : (Nat → Bool) → Bool} (b : Bool)
    (hf : Dep 0 n f) : Dep 0 (n - 1) (fun r => f (cons b r)) := by
  intro r₁ r₂ h
  apply hf
  intro i _ hi
  cases i with
  | zero => rfl
  | succ i => exact h i (Nat.zero_le _) (by omega)

private theorem anfCoeff_succ (n : Nat) (f : (Nat → Bool) → Bool) (S : Nat → Bool) :
    anfCoeff (n + 1) f S =
      if S 0 then
        xor (anfCoeff n (fun r => f (cons false r)) (fun i => S (i + 1)))
            (anfCoeff n (fun r => f (cons true r)) (fun i => S (i + 1)))
      else
        anfCoeff n (fun r => f (cons false r)) (fun i => S (i + 1)) := rfl

private theorem subsetCard_succ (n : Nat) (S : Nat → Bool) :
    subsetCard (n + 1) S = (if S 0 then 1 else 0) + subsetCard n (fun i => S (i + 1)) := rfl

private theorem weightSum_add_eq (k : Nat) (f1 f2 g1 g2 : (Nat → Bool) → Bool)
    (hp : ∀ v, (if f1 v then 1 else 0) + (if f2 v then 1 else 0) =
               (if g1 v then 1 else 0) + (if g2 v then 1 else 0)) :
    weightSum k f1 + weightSum k f2 = weightSum k g1 + weightSum k g2 := by
  induction k generalizing f1 f2 g1 g2 with
  | zero =>
    simp only [weightSum]
    exact hp (fun _ => false)
  | succ k ih =>
    simp only [weightSum]
    have hF := ih (fun r => f1 (cons false r)) (fun r => f2 (cons false r))
                  (fun r => g1 (cons false r)) (fun r => g2 (cons false r))
                  (fun r => hp (cons false r))
    have hT := ih (fun r => f1 (cons true r)) (fun r => f2 (cons true r))
                  (fun r => g1 (cons true r)) (fun r => g2 (cons true r))
                  (fun r => hp (cons true r))
    omega

private theorem xorSum_eq_weightSum_mod2 (n : Nat) (f : (Nat → Bool) → Bool) :
    psum 0 n f = (weightSum n f % 2 == 1) := by
  induction n generalizing f with
  | zero =>
    simp only [psum, weightSum]
    cases f (fun _ => false) <;> rfl
  | succ n ih =>
    simp only [psum_first, weightSum]
    rw [ih (fun r => f (cons false r)), ih (fun r => f (cons true r))]
    cases Nat.mod_two_eq_zero_or_one (weightSum n (fun r => f (cons false r))) with
    | inl h1 =>
      cases Nat.mod_two_eq_zero_or_one (weightSum n (fun r => f (cons true r))) with
      | inl h2 => simp [Nat.add_mod, h1, h2]
      | inr h2 => simp [Nat.add_mod, h1, h2]
    | inr h1 =>
      cases Nat.mod_two_eq_zero_or_one (weightSum n (fun r => f (cons true r))) with
      | inl h2 => simp [Nat.add_mod, h1, h2]
      | inr h2 => simp [Nat.add_mod, h1, h2]

private theorem xorSum_const (n : Nat) (hn : 1 ≤ n) (c : Bool) :
    psum 0 n (fun _ => c) = false := by
  cases n with
  | zero => omega
  | succ n =>
    exact psum_const 0 n c

private theorem xorSum_false (n : Nat) : psum 0 n (fun _ => false) = false := by
  cases n with
  | zero => rfl
  | succ n => exact xorSum_const (n + 1) (by omega) false

private theorem xorSum_eq_false_of_dependsOn_lt {m n : Nat} (hmn : m < n) (f : (Nat → Bool) → Bool)
    (hf : Dep 0 m f) : psum 0 n f = false := by
  induction m generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have hc : ∀ r, f r = f (fun _ => false) := fun r => hf r (fun _ => false) (fun _ _ h => by omega)
      rw [psum_congr_low (n + 1) f (fun _ => f (fun _ => false)) (fun r _ => hc r)]
      exact xorSum_const (n + 1) (by omega) _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [psum_first]
      rw [ih (by omega) (fun r => f (cons false r)) (dep_cons_fix false hf),
          ih (by omega) (fun r => f (cons true r)) (dep_cons_fix true hf)]
      rfl

private theorem anfCoeff_full_eq_xorSum (n : Nat) (f : (Nat → Bool) → Bool) :
    anfCoeff n f (fun _ => true) = psum 0 n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [anfCoeff_succ]
    simp only [psum_first, ↓reduceIte]
    rw [ih, ih]

private theorem anfCoeff_congr_set (n : Nat) (f : (Nat → Bool) → Bool) (S₁ S₂ : Nat → Bool)
    (h : ∀ i, i < n → S₁ i = S₂ i) :
    anfCoeff n f S₁ = anfCoeff n f S₂ := by
  induction n generalizing f S₁ S₂ with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [anfCoeff_succ]
    conv => rhs; rw [anfCoeff_succ]
    rw [h 0 (by omega)]
    cases S₂ 0
    · exact ih _ (fun i => S₁ (i + 1)) (fun i => S₂ (i + 1)) (fun i hi => h (i + 1) (by omega))
    · simp only [↓reduceIte]
      rw [ih _ (fun i => S₁ (i + 1)) (fun i => S₂ (i + 1)) (fun i hi => h (i + 1) (by omega)),
          ih _ (fun i => S₁ (i + 1)) (fun i => S₂ (i + 1)) (fun i hi => h (i + 1) (by omega))]

private theorem anfCoeff_drop_last (m : Nat) (g : (Nat → Bool) → Bool) (T : Nat → Bool)
    (hTm : T m = false) : anfCoeff (m + 1) g T = anfCoeff m g T := by
  induction m generalizing g T with
  | zero =>
    rw [anfCoeff_succ, hTm]
    simp only [Bool.false_eq_true, ↓reduceIte, anfCoeff, cons_false_zero]
  | succ m ih =>
    conv => lhs; rw [anfCoeff_succ]
    conv => rhs; rw [anfCoeff_succ]
    cases T 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun r => g (cons false r)) (fun i => T (i + 1)) hTm
    · simp only [↓reduceIte]
      rw [ih (fun r => g (cons false r)) (fun i => T (i + 1)) hTm,
          ih (fun r => g (cons true r)) (fun i => T (i + 1)) hTm]

private theorem subsetCard_drop_last (m : Nat) (T : Nat → Bool) (hTm : T m = false) :
    subsetCard (m + 1) T = subsetCard m T := by
  induction m generalizing T with
  | zero =>
    rw [subsetCard_succ, hTm]
    rfl
  | succ m ih =>
    conv => lhs; rw [subsetCard_succ]
    conv => rhs; rw [subsetCard_succ]
    rw [ih (fun i => T (i + 1)) hTm]

private theorem anfCoeff_xor (n : Nat) (f g : (Nat → Bool) → Bool) (S : Nat → Bool) :
    anfCoeff n (fun r => xor (f r) (g r)) S = xor (anfCoeff n f S) (anfCoeff n g S) := by
  induction n generalizing f g S with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [anfCoeff_succ]
    conv => rhs; rw [anfCoeff_succ, anfCoeff_succ]
    cases S 0
    · exact ih _ _ _
    · simp only [↓reduceIte]
      rw [ih, ih]
      cases anfCoeff n (fun r => f (cons false r)) (fun i => S (i + 1)) <;>
        cases anfCoeff n (fun r => g (cons false r)) (fun i => S (i + 1)) <;>
        cases anfCoeff n (fun r => f (cons true r)) (fun i => S (i + 1)) <;>
        cases anfCoeff n (fun r => g (cons true r)) (fun i => S (i + 1)) <;> rfl

private theorem anfCoeff_eq_false_of_indep (n j : Nat) (hj : j < n) (f : (Nat → Bool) → Bool)
    (S : Nat → Bool) (hSj : S j = true)
    (hind : ∀ r : Nat → Bool, f (fun i => if i = j then false else r i) =
                              f (fun i => if i = j then true else r i)) :
    anfCoeff n f S = false := by
  induction j generalizing n f S with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [anfCoeff_succ, hSj]
      simp only [↓reduceIte]
      have heq : (fun r => f (cons false r)) = (fun r => f (cons true r)) := by
        funext r
        have h0 := hind (cons false r)
        have hL : (fun i => if i = 0 then false else cons false r i) = cons false r := by
          funext i; cases i <;> rfl
        have hR : (fun i => if i = 0 then true else cons false r i) = cons true r := by
          funext i; cases i <;> rfl
        rw [hL, hR] at h0
        exact h0
      rw [heq, Bool.xor_self]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hind_b : ∀ b : Bool, ∀ r : Nat → Bool,
          f (cons b (fun i => if i = j then false else r i)) =
          f (cons b (fun i => if i = j then true else r i)) := by
        intro b r
        have h0 := hind (cons b r)
        have hL : (fun i => if i = j + 1 then false else cons b r i) =
            cons b (fun i => if i = j then false else r i) := by
          funext i
          cases i with
          | zero => rfl
          | succ i => simp [cons]
        have hR : (fun i => if i = j + 1 then true else cons b r i) =
            cons b (fun i => if i = j then true else r i) := by
          funext i
          cases i with
          | zero => rfl
          | succ i => simp [cons]
        rw [hL, hR] at h0
        exact h0
      rw [anfCoeff_succ]
      cases S 0
      · exact ih n (by omega) (fun r => f (cons false r)) (fun i => S (i + 1)) hSj (hind_b false)
      · simp only [↓reduceIte]
        rw [ih n (by omega) (fun r => f (cons false r)) (fun i => S (i + 1)) hSj (hind_b false),
            ih n (by omega) (fun r => f (cons true r)) (fun i => S (i + 1)) hSj (hind_b true)]
        rfl

private theorem subsetCard_le (n : Nat) (S : Nat → Bool) : subsetCard n S ≤ n := by
  induction n generalizing S with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [subsetCard_succ]
    have := ih (fun i => S (i + 1))
    cases S 0 <;> simp <;> omega

private theorem subsetCard_pos_exists {n : Nat} {S : Nat → Bool} (h : 1 ≤ subsetCard n S) :
    ∃ j, j < n ∧ S j = true := by
  induction n generalizing S with
  | zero => simp [subsetCard] at h
  | succ n ih =>
    rw [subsetCard_succ] at h
    cases h0 : S 0
    · rw [h0] at h; simp at h
      obtain ⟨j, hj, hSj⟩ := ih h
      exact ⟨j + 1, by omega, hSj⟩
    · exact ⟨0, by omega, h0⟩

private theorem subsetCard_all_true : ∀ n : Nat, ∀ T : Nat → Bool, (∀ i, i < n → T i = true) → subsetCard n T = n := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ihn =>
    intro T hT
    rw [subsetCard_succ, hT 0 (by omega)]
    simp only [↓reduceIte]
    rw [ihn (fun i => T (i + 1)) (fun i hi => hT (i + 1) (by omega))]
    omega

private theorem subsetCard_eq_n_forall {n : Nat} {S : Nat → Bool} (h : subsetCard n S = n) :
    ∀ i, i < n → S i = true := by
  induction n generalizing S with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [subsetCard_succ] at h
    have hle := subsetCard_le n (fun i => S (i + 1))
    cases h0 : S 0
    · rw [h0] at h; simp at h; omega
    · rw [h0] at h; simp at h
      intro i hi
      cases i with
      | zero => exact h0
      | succ i => exact ih (S := fun j => S (j + 1)) (by omega) i (by omega)

private theorem subsetCard_gt_exists_above {m n : Nat} {S : Nat → Bool} (hmn : m ≤ n)
    (h : m < subsetCard n S) : ∃ j, m ≤ j ∧ j < n ∧ S j = true := by
  induction m generalizing n S with
  | zero =>
    obtain ⟨j, hj, hSj⟩ := subsetCard_pos_exists h
    exact ⟨j, Nat.zero_le j, hj, hSj⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [subsetCard_succ] at h
      have h' : m < subsetCard n (fun i => S (i + 1)) := by
        cases h0 : S 0
        · rw [h0] at h; simp at h; omega
        · rw [h0] at h; simp at h; omega
      obtain ⟨j, hmj, hjn, hSj⟩ := ih (by omega) h'
      exact ⟨j + 1, by omega, by omega, hSj⟩

private theorem anfCoeff_const_eq_false (n : Nat) (c : Bool) (S : Nat → Bool)
    (hS : 1 ≤ subsetCard n S) :
    anfCoeff n (fun _ => c) S = false := by
  obtain ⟨j, hj, hSj⟩ := subsetCard_pos_exists hS
  exact anfCoeff_eq_false_of_indep n j hj (fun _ => c) S hSj (fun _ => rfl)

private theorem anfCoeff_eq_false_of_dependsOn {m n : Nat} (hmn : m ≤ n) (f : (Nat → Bool) → Bool)
    (hf : Dep 0 m f) (S : Nat → Bool) (hS : m < subsetCard n S) :
    anfCoeff n f S = false := by
  obtain ⟨j, hmj, hjn, hSj⟩ := subsetCard_gt_exists_above hmn hS
  refine anfCoeff_eq_false_of_indep n j hjn f S hSj (fun r => ?_)
  apply hf
  intro i _ hi
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem odd_weight_signedBias_mod4_aux (n : Nat) (hn : 2 ≤ n) (f : (Nat → Bool) → Bool)
    (hodd : psum 0 n f = true) :
    weightSum n f % 2 = 1 ∧ (signedBias n f).natAbs % 4 = 2 ∧ signedBias n f ≠ 0 := by
  have hw : weightSum n f % 2 = 1 := by
    rw [xorSum_eq_weightSum_mod2] at hodd
    simp only [beq_iff_eq] at hodd
    exact hodd
  have h4 : 4 ∣ 2 ^ n := by
    have : n = (n - 2) + 2 := by omega
    rw [this, Nat.pow_add]
    exact ⟨2 ^ (n - 2), by omega⟩
  obtain ⟨q, hq⟩ := h4
  have hbias : signedBias n f = (4 * q : Int) - 2 * (weightSum n f : Int) := by
    simp only [signedBias]
    rw [hq]
    omega
  refine ⟨hw, ?_, ?_⟩ <;> omega

/-! ### Section 3: Direct bridge from `anfCoeff` to `Rule30AlgebraicDegree` -/

private def selectedVars (off : Int) : Nat → (Nat → Bool) → List Int
  | 0, _ => []
  | n + 1, S =>
      if S 0 then off :: selectedVars (off + 1) n (fun i => S (i + 1))
      else selectedVars (off + 1) n (fun i => S (i + 1))

private theorem selectedVars_length (off : Int) :
    ∀ (n : Nat) (S : Nat → Bool), (selectedVars off n S).length = subsetCard n S
  | 0, _ => rfl
  | n + 1, S => by
    simp only [selectedVars, subsetCard_succ]
    cases S 0
    · simp [selectedVars_length (off + 1) n (fun i => S (i + 1))]
    · simp [selectedVars_length (off + 1) n (fun i => S (i + 1))]; omega

private theorem mem_selectedVars_ge (off : Int) :
    ∀ (n : Nat) (S : Nat → Bool) (q : Int), q ∈ selectedVars off n S → off ≤ q
  | 0, _, _, h => nomatch h
  | n + 1, S, q, h => by
    simp only [selectedVars] at h
    cases h0 : S 0
    · rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have := mem_selectedVars_ge (off + 1) n (fun i => S (i + 1)) q h
      omega
    · rw [h0] at h; simp only [↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hrest
      · omega
      · have := mem_selectedVars_ge (off + 1) n (fun i => S (i + 1)) q hrest
        omega

private theorem distinct_selectedVars (off : Int) :
    ∀ (n : Nat) (S : Nat → Bool), DistinctList (selectedVars off n S)
  | 0, _ => .nil
  | n + 1, S => by
    simp only [selectedVars]
    cases S 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact distinct_selectedVars (off + 1) n (fun i => S (i + 1))
    · simp only [↓reduceIte]
      refine .cons ?_ (distinct_selectedVars (off + 1) n (fun i => S (i + 1)))
      intro hmem
      have := mem_selectedVars_ge (off + 1) n (fun i => S (i + 1)) off hmem
      omega

private theorem selectedVars_all_true (off : Int) :
    ∀ m : Nat, selectedVars off m (fun _ => true) = coneVarsDesc (off + (m : Int) - 1) m
  | 0 => rfl
  | m + 1 => by
    simp only [selectedVars, ↓reduceIte]
    rw [selectedVars_all_true (off + 1) m]
    show off :: coneVarsDesc (off + 1 + (m : Int) - 1) m =
      ((off + ((m + 1 : Nat) : Int) - 1) - (m : Int)) :: coneVarsDesc (off + ((m + 1 : Nat) : Int) - 1) m
    have h1 : off = (off + ((m + 1 : Nat) : Int) - 1) - (m : Int) := by omega
    have h2 : off + 1 + (m : Int) - 1 = off + ((m + 1 : Nat) : Int) - 1 := by omega
    rw [← h1, h2]

private theorem anfCoeff_eq_subcubeXorSum :
    ∀ (n : Nat) (off : Int) (F : (Int → Bool) → Bool) (base : Int → Bool) (S : Nat → Bool),
      (∀ p : Int, off ≤ p → base p = false) →
      anfCoeff n (fun r => F (fun p => if off ≤ p then r (p - off).toNat else base p)) S =
        subcubeXorSum base (selectedVars off n S) F
  | 0, off, F, base, _, hbase => by
    simp only [anfCoeff, selectedVars, subcubeXorSum]
    congr 1
    funext p
    by_cases hp : off ≤ p
    · rw [ite_eq_left hp, hbase p hp]
    · rw [ite_eq_right hp]
  | n + 1, off, F, base, S, hbase => by
    have hcons : ∀ (b : Bool) (r : Nat → Bool),
        (fun p : Int => if off ≤ p then cons b r (p - off).toNat else base p) =
        (fun p : Int => if off + 1 ≤ p then r (p - (off + 1)).toNat else setCell base off b p) := by
      intro b r
      funext p
      by_cases h1 : off + 1 ≤ p
      · have h0 : off ≤ p := by omega
        rw [ite_eq_left h0, ite_eq_left h1]
        have hsucc : (p - off).toNat = (p - (off + 1)).toNat + 1 := by omega
        rw [hsucc]; rfl
      · by_cases h2 : p = off
        · subst h2
          rw [ite_eq_left (Int.le_refl _), ite_eq_right (by omega)]
          simp [cons, setCell]
        · rw [ite_eq_right (by omega), ite_eq_right h1]
          simp [setCell, h2]
    have hbase_b : ∀ (b : Bool) (p : Int), off + 1 ≤ p → setCell base off b p = false := by
      intro b p hp
      simp [setCell, show p ≠ off by omega, hbase p (by omega)]
    have hbase_false : setCell base off false = base := by
      funext p
      by_cases hp : p = off
      · subst hp; simp [setCell, hbase p (Int.le_refl _)]
      · simp [setCell, hp]
    rw [anfCoeff_succ]
    simp only [selectedVars]
    cases hS0 : S 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrew : (fun r => F (fun p => if off ≤ p then cons false r (p - off).toNat else base p)) =
          (fun r => F (fun p => if off + 1 ≤ p then r (p - (off + 1)).toNat else base p)) := by
        funext r; rw [hcons false r, hbase_false]
      rw [hrew]
      exact anfCoeff_eq_subcubeXorSum n (off + 1) F base (fun i => S (i + 1))
        (fun p hp => hbase p (by omega))
    · simp only [↓reduceIte, subcubeXorSum]
      have hrewF : (fun r => F (fun p => if off ≤ p then cons false r (p - off).toNat else base p)) =
          (fun r => F (fun p => if off + 1 ≤ p then r (p - (off + 1)).toNat else setCell base off false p)) := by
        funext r; rw [hcons false r]
      have hrewT : (fun r => F (fun p => if off ≤ p then cons true r (p - off).toNat else base p)) =
          (fun r => F (fun p => if off + 1 ≤ p then r (p - (off + 1)).toNat else setCell base off true p)) := by
        funext r; rw [hcons true r]
      rw [hrewF, hrewT,
          anfCoeff_eq_subcubeXorSum n (off + 1) F (setCell base off false) (fun i => S (i + 1)) (hbase_b false),
          anfCoeff_eq_subcubeXorSum n (off + 1) F (setCell base off true) (fun i => S (i + 1)) (hbase_b true)]

private theorem anfCoeff_F30_eq_subcubeXorSum (k : Nat) (S : Nat → Bool) :
    anfCoeff (2 * k + 1) (F30 k) S =
      subcubeXorSum (fun _ => false) (selectedVars (-(k : Int)) (2 * k + 1) S) (fun x => evol x k 0) := by
  have heq : F30 k = fun r => evol (fun p => if -(k : Int) ≤ p then r (p - -(k : Int)).toNat else false) k 0 := by
    funext r
    unfold F30 embedRow
    congr 1; funext p
    by_cases hp : 0 ≤ p + (k : Int)
    · have hp' : -(k : Int) ≤ p := by omega
      have hto : (p + (k : Int)).toNat = (p - -(k : Int)).toNat := by omega
      rw [ite_eq_left hp, ite_eq_left hp', hto]
    · have hp' : ¬ -(k : Int) ≤ p := by omega
      rw [ite_eq_right hp, ite_eq_right hp']
  rw [heq]
  exact anfCoeff_eq_subcubeXorSum (2 * k + 1) (-(k : Int)) (fun x => evol x k 0) (fun _ => false) S
    (fun _ _ => rfl)

private def topCoeff (k : Nat) : Bool :=
  psum 0 (2 * k - 1) (fun u => F30 k (cons false (cons false u)))

private theorem anfCoeff_F30_topMonomial_eq_topCoeff (k : Nat) (hk : 1 ≤ k) :
    anfCoeff (2 * k + 1) (F30 k) topMonomial = topCoeff k := by
  have h2k : 2 * k + 1 = (2 * k - 1) + 2 := by omega
  rw [h2k, anfCoeff_succ, anfCoeff_succ]
  have h0 : topMonomial 0 = false := rfl
  have h1 : topMonomial 1 = false := rfl
  rw [h0, h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hT : (fun i => topMonomial (i + 1 + 1)) = (fun _ => true) := by
    funext i; simp [topMonomial]
  rw [hT, anfCoeff_full_eq_xorSum]
  rfl

private theorem topCoeff_eq_true (k : Nat) (hk : 1 ≤ k) : topCoeff k = true := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  · have hk2 : 2 ≤ k := by omega
    rw [← anfCoeff_F30_topMonomial_eq_topCoeff k hk, anfCoeff_F30_eq_subcubeXorSum k topMonomial]
    have hvars : selectedVars (-(k : Int)) (2 * k + 1) topMonomial = coneVarsDesc (k : Int) (2 * k - 1) := by
      have h2k : 2 * k + 1 = (2 * k - 1) + 2 := by omega
      rw [h2k]
      simp only [selectedVars, topMonomial, show decide (2 ≤ 0) = false from rfl,
        show decide (2 ≤ 0 + 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hT : (fun i => decide (2 ≤ i + 1 + 1)) = (fun _ => true) := by funext i; simp
      rw [hT, selectedVars_all_true]
      congr 1; omega
    rw [hvars]
    exact (rule30_exact_anf_degree_all_n.2.2 k hk2).2.2.1

private theorem F30_anf_deg_le (k : Nat) (hk : 2 ≤ k) :
    ∀ S : Nat → Bool, 2 * k - 1 < subsetCard (2 * k + 1) S →
      anfCoeff (2 * k + 1) (F30 k) S = false := by
  intro S hS
  rw [anfCoeff_F30_eq_subcubeXorSum k S]
  refine (rule30_exact_anf_degree_all_n.2.2 k hk).2.2.2 (fun _ => false) _
    (distinct_selectedVars _ _ _) ?_
  rw [selectedVars_length]
  omega

/-! ### Section 4: Left-edge derivatives, right-tip independence, and 1-to-1 bijection -/

private theorem F30_cons (k : Nat) (b : Bool) (r : Nat → Bool) :
    F30 k (cons b r) = xor b (F30 k (cons false r)) := by
  induction k generalizing b r with
  | zero =>
    simp [F30_zero, cons]
  | succ k ih =>
    rw [F30_succ, F30_succ, stepWindow_cons, stepWindow_cons,
        ih (xor b (r 0 || r 1)) (stepWindow r),
        ih (xor false (r 0 || r 1)) (stepWindow r)]
    cases b <;> cases (r 0 || r 1) <;> cases F30 k (cons false (stepWindow r)) <;> rfl

private def leftDeriv (k : Nat) (u : Nat → Bool) : Bool :=
  xor (F30 k (cons false (cons false u))) (F30 k (cons false (cons true u)))

private theorem F30_cons_cons (k : Nat) (b0 b1 : Bool) (u : Nat → Bool) :
    F30 k (cons b0 (cons b1 u)) =
      xor b0 (xor (b1 && leftDeriv k u) (F30 k (cons false (cons false u)))) := by
  rw [F30_cons]
  cases b1
  · simp
  · simp only [Bool.true_and, leftDeriv]
    cases b0 <;> cases F30 k (cons false (cons false u)) <;>
      cases F30 k (cons false (cons true u)) <;> rfl

private theorem leftDeriv_succ (k : Nat) (u : Nat → Bool) :
    leftDeriv (k + 1) u = xor (!(u 0)) (leftDeriv k (stepWindow u)) := by
  unfold leftDeriv
  rw [F30_succ, F30_succ, stepWindow_cons, stepWindow_cons, stepWindow_cons, stepWindow_cons]
  simp only [cons, Bool.false_xor, Bool.false_or, Bool.true_or]
  rw [F30_cons k (u 0), F30_cons k true]
  cases (u 0 || u 1)
  · simp only [Bool.true_xor, Bool.not_false]
    cases u 0 <;> cases F30 k (cons false (cons false (stepWindow u))) <;>
      cases F30 k (cons false (cons true (stepWindow u))) <;> rfl
  · simp only [Bool.true_xor, Bool.not_true]
    cases u 0 <;> cases F30 k (cons false (cons false (stepWindow u))) <;>
      cases F30 k (cons false (cons true (stepWindow u))) <;> rfl

private def xorDiag : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, u => xor (F30 0 u) (xorDiag k (stepWindow u))

private theorem xorDiag_eq_fold (k : Nat) (u : Nat → Bool) :
    xorDiag (k + 1) u = xor (xorDiag k u) (F30 k u) := by
  induction k generalizing u with
  | zero =>
    simp [xorDiag]
  | succ k ih =>
    change xor (F30 0 u) (xorDiag (k + 1) (stepWindow u)) =
           xor (xor (F30 0 u) (xorDiag k (stepWindow u))) (F30 (k + 1) u)
    rw [ih (stepWindow u), ← F30_succ, Bool.xor_assoc]

private theorem leftDeriv_eq_xorDiag (k : Nat) (u : Nat → Bool) :
    leftDeriv k u = xor (k % 2 == 1) (xorDiag k u) := by
  induction k generalizing u with
  | zero =>
    simp [leftDeriv, xorDiag, F30_zero, cons]
  | succ k ih =>
    rw [leftDeriv_succ, ih (stepWindow u)]
    simp only [xorDiag, F30_zero]
    have hpar : ((k + 1) % 2 == 1) = !(k % 2 == 1) := by
      cases Nat.mod_two_eq_zero_or_one k with
      | inl h => simp [Nat.add_mod, h]
      | inr h => simp [Nat.add_mod, h]
    rw [hpar]
    cases u 0 <;> cases (k % 2 == 1) <;> cases xorDiag k (stepWindow u) <;> rfl

private theorem leftDeriv_dependsOn (k : Nat) (hk : 1 ≤ k) : Dep 0 (2 * k - 1) (leftDeriv k) := by
  have h1 : Dep 0 (2 * k + 1) (F30 k) := F30_dependsOn k
  have h2 : Dep 0 (2 * k - 1) (fun u => F30 k (cons false (cons false u))) :=
    dep_mono (dep_cons_fix false (dep_cons_fix false h1)) (Nat.le_refl _) (by omega)
  have h3 : Dep 0 (2 * k - 1) (fun u => F30 k (cons false (cons true u))) :=
    dep_mono (dep_cons_fix true (dep_cons_fix false h1)) (Nat.le_refl _) (by omega)
  exact dep_xor h2 h3

private theorem anfCoeff_F30_S0_true (k : Nat) (S : Nat → Bool) (hS0 : S 0 = true)
    (hcard : 2 ≤ subsetCard (2 * k + 1) S) :
    anfCoeff (2 * k + 1) (F30 k) S = false := by
  rw [anfCoeff_succ, hS0]
  simp only [↓reduceIte]
  rw [← anfCoeff_xor]
  have hfn : (fun r => xor (F30 k (cons false r)) (F30 k (cons true r))) = (fun _ => true) := by
    funext r
    rw [F30_cons k true r]
    cases F30 k (cons false r) <;> rfl
  rw [hfn]
  apply anfCoeff_const_eq_false (2 * k) true (fun i => S (i + 1))
  rw [subsetCard_succ, hS0] at hcard
  simp only [↓reduceIte] at hcard
  omega

private theorem anfCoeff_xorDiag_eq_false (k : Nat) (hk : 2 ≤ k)
    (hIH : ∀ S, 2 * (k - 1) - 1 < subsetCard (2 * (k - 1) + 1) S →
                anfCoeff (2 * (k - 1) + 1) (F30 (k - 1)) S = false)
    (T : Nat → Bool) (hT : 2 * k - 3 < subsetCard (2 * k - 1) T) :
    anfCoeff (2 * k - 1) (xorDiag k) T = false := by
  have haux : ∀ s : Nat, s ≤ k →
      anfCoeff (2 * k - 1) (xorDiag s) T = false := by
    intro s hs
    induction s with
    | zero =>
      exact anfCoeff_const_eq_false (2 * k - 1) false T (by omega)
    | succ s ih =>
      rw [show xorDiag (s + 1) = (fun u => xor (xorDiag s u) (F30 s u)) from by
        funext u; exact xorDiag_eq_fold s u]
      rw [anfCoeff_xor, ih (by omega), Bool.false_xor]
      by_cases hsk : s = k - 1
      · subst hsk
        have heq : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
        rw [← heq]
        exact hIH T (by rw [heq]; omega)
      · apply anfCoeff_eq_false_of_dependsOn (m := 2 * s + 1) (n := 2 * k - 1) (by omega)
          (F30 s) (F30_dependsOn s) T (by omega)
  exact haux k (Nat.le_refl k)

private theorem F30_anf_deg_and_unique_top_aux (k : Nat) (hk : 3 ≤ k) :
    subsetCard (2 * k + 1) topMonomial = 2 * k - 1 ∧
    anfCoeff (2 * k + 1) (F30 k) topMonomial = true ∧
    (∀ S : Nat → Bool, 2 * k - 1 ≤ subsetCard (2 * k + 1) S →
      anfCoeff (2 * k + 1) (F30 k) S = true →
      ∀ i, i < 2 * k + 1 → S i = topMonomial i) := by
  have hcard : subsetCard (2 * k + 1) topMonomial = 2 * k - 1 := by
    have h2k : 2 * k + 1 = (2 * k - 1) + 2 := by omega
    rw [h2k, subsetCard_succ, subsetCard_succ]
    have h0 : topMonomial 0 = false := rfl
    have h1 : topMonomial 1 = false := rfl
    rw [h0, h1]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hT : (fun i => topMonomial (i + 1 + 1)) = (fun _ => true) := by
      funext i; simp [topMonomial]
    rw [hT, subsetCard_all_true _ _ (fun _ _ => rfl)]
  refine ⟨hcard, by rw [anfCoeff_F30_topMonomial_eq_topCoeff k (by omega), topCoeff_eq_true k (by omega)],
    fun S hS hcoef => ?_⟩
  cases h0 : S 0
  · cases h1 : S 1
    · have h2k : 2 * k + 1 = (2 * k - 1) + 2 := by omega
      rw [h2k, subsetCard_succ, h0] at hS
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
      rw [subsetCard_succ, h1] at hS
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
      have hle := subsetCard_le (2 * k - 1) (fun i => S (i + 1 + 1))
      have heq : subsetCard (2 * k - 1) (fun i => S (i + 1 + 1)) = 2 * k - 1 := by omega
      have hall := subsetCard_eq_n_forall heq
      intro i hi
      cases i with
      | zero => exact h0
      | succ i =>
        cases i with
        | zero => exact h1
        | succ i =>
          have hi' : i < 2 * k - 1 := by omega
          have := hall i hi'
          rw [this]
          simp [topMonomial]
    · have h2k : 2 * k + 1 = (2 * k - 1) + 2 := by omega
      rw [h2k] at hcoef hS
      rw [anfCoeff_succ, h0] at hcoef
      simp only [Bool.false_eq_true, ↓reduceIte] at hcoef
      rw [anfCoeff_succ, h1] at hcoef
      simp only [↓reduceIte] at hcoef
      rw [← anfCoeff_xor] at hcoef
      have hD : (fun r => xor (F30 k (cons false (cons false r)))
                              (F30 k (cons false (cons true r)))) =
          (fun r => xor (k % 2 == 1) (xorDiag k r)) := by
        funext r; exact leftDeriv_eq_xorDiag k r
      rw [hD, anfCoeff_xor] at hcoef
      rw [subsetCard_succ, h0] at hS
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
      rw [subsetCard_succ, h1] at hS
      simp only [↓reduceIte] at hS
      have hT : 2 * k - 3 < subsetCard (2 * k - 1) (fun i => S (i + 1 + 1)) := by omega
      have hc := anfCoeff_const_eq_false (2 * k - 1) (k % 2 == 1) (fun i => S (i + 1 + 1)) (by omega)
      have hd := anfCoeff_xorDiag_eq_false k (by omega) (F30_anf_deg_le (k - 1) (by omega))
        (fun i => S (i + 1 + 1)) hT
      rw [hc, hd] at hcoef
      exact absurd hcoef (by decide)
  · have hf := anfCoeff_F30_S0_true k S h0 (by omega)
    rw [hf] at hcoef
    exact absurd hcoef (by decide)

private theorem F30_right_tip_indep (k : Nat) (hk : 1 ≤ k) (r : Nat → Bool) :
    F30 k (withRight2 (2 * k - 1) false r) = F30 k (withRight2 (2 * k - 1) true r) := by
  unfold F30
  apply right_corner_indep k _ _ 0
  · simp only [Int.zero_add, embedRow]
    have hpos : 0 ≤ (k : Int) + (k : Int) := by omega
    have hto : ((k : Int) + (k : Int)).toNat = (2 * k - 1) + 1 := by omega
    rw [ite_eq_left hpos, hto, withRight2_eq1 rfl]
  · intro q h1 h2 hne
    simp only [embedRow]
    have hpos : 0 ≤ q + (k : Int) := by omega
    rw [ite_eq_left hpos, ite_eq_left hpos]
    have hne0 : (q + (k : Int)).toNat ≠ 2 * k - 1 := by omega
    by_cases h1' : (q + (k : Int)).toNat = (2 * k - 1) + 1
    · rw [withRight2_eq1 h1', withRight2_eq1 h1']
    · rw [withRight2_ne hne0 h1', withRight2_ne hne0 h1']

private def stepRight (m : Nat) (b : Bool) (u : Nat → Bool) : Nat → Bool :=
  stepWindow (withRight2 m b u)

private theorem weightSum_stepRight (m : Nat) (b : Bool) (g : (Nat → Bool) → Bool) (hg : Dep 0 m g) :
    weightSum m (fun u => g (stepRight m b u)) = weightSum m g := by
  induction m generalizing g with
  | zero =>
    have hc : g (stepRight 0 b (fun _ => false)) = g (fun _ => false) :=
      hg (stepRight 0 b (fun _ => false)) (fun _ => false) (fun _ _ h => by omega)
    simp only [weightSum, hc]
  | succ m ih =>
    simp only [weightSum]
    have hpt : ∀ w : Nat → Bool,
        (if g (stepRight (m + 1) b (cons false w)) then 1 else 0) +
        (if g (stepRight (m + 1) b (cons true w)) then 1 else 0) =
        (if g (cons false (stepRight m b w)) then 1 else 0) +
        (if g (cons true (stepRight m b w)) then 1 else 0) := by
      intro w
      simp only [stepRight, withRight2_cons, stepWindow_cons]
      cases (withRight2 m b w 0 || withRight2 m b w 1)
      · rfl
      · exact Nat.add_comm _ _
    have hEq := weightSum_add_eq m
      (fun w => g (stepRight (m + 1) b (cons false w)))
      (fun w => g (stepRight (m + 1) b (cons true w)))
      (fun w => g (cons false (stepRight m b w)))
      (fun w => g (cons true (stepRight m b w))) hpt
    rw [hEq, ih (fun t => g (cons false t)) (dep_cons_fix false hg),
        ih (fun t => g (cons true t)) (dep_cons_fix true hg)]

private theorem xorSum_stepRight (m : Nat) (b : Bool) (g : (Nat → Bool) → Bool) (hg : Dep 0 m g) :
    psum 0 m (fun u => g (stepRight m b u)) = psum 0 m g := by
  rw [xorSum_eq_weightSum_mod2, xorSum_eq_weightSum_mod2, weightSum_stepRight m b g hg]

private theorem xorSum_F30_eq_false (k : Nat) (hk : 1 ≤ k) :
    psum 0 (2 * k + 1) (F30 k) = false := by
  simp only [psum_first]
  rw [← psum_xor 0]
  have hfn : (fun r => xor (F30 k (cons false r)) (F30 k (cons true r))) = (fun _ => true) := by
    funext r
    rw [F30_cons k true r]
    cases F30 k (cons false r) <;> rfl
  rw [hfn]
  exact xorSum_const (2 * k) (by omega) true

private theorem xorSum_leftDeriv_eq_false (k : Nat) (hk : 2 ≤ k) :
    psum 0 (2 * k - 1) (leftDeriv k) = false := by
  have hfn : leftDeriv k = (fun u => xor (k % 2 == 1) (xorDiag k u)) := by
    funext u; exact leftDeriv_eq_xorDiag k u
  rw [hfn, psum_xor 0, xorSum_const (2 * k - 1) (by omega), Bool.false_xor]
  have haux : ∀ s : Nat, s ≤ k → psum 0 (2 * k - 1) (xorDiag s) = false := by
    intro s hs
    induction s with
    | zero => exact xorSum_const (2 * k - 1) (by omega) false
    | succ s ih =>
      rw [show xorDiag (s + 1) = (fun u => xor (xorDiag s u) (F30 s u)) from by
        funext u; exact xorDiag_eq_fold s u]
      rw [psum_xor 0, ih (by omega), Bool.false_xor]
      by_cases hsk : s = k - 1
      · subst hsk
        have heq : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
        rw [← heq]
        exact xorSum_F30_eq_false (k - 1) (by omega)
      · exact xorSum_eq_false_of_dependsOn_lt (m := 2 * s + 1) (by omega) (F30 s) (F30_dependsOn s)
  exact haux k (Nat.le_refl k)

private def topCoeffLR (k : Nat) (b : Bool) : Bool :=
  psum 0 (2 * k - 3) (fun u => F30 k (cons false (cons false (withRight2 (2 * k - 3) b u))))

private theorem xorSum_xorDiag_stepRight_00 (k : Nat) (hk : 2 ≤ k) (b : Bool) :
    psum 0 (2 * k - 3) (fun w => xorDiag k (stepWindow (cons false (cons false (withRight2 (2 * k - 3) b w))))) =
    xor (topCoeff (k - 1)) (topCoeffLR k b) := by
  have haux : ∀ s : Nat, s ≤ k →
      psum 0 (2 * k - 3) (fun w => xorDiag s (stepWindow (cons false (cons false (withRight2 (2 * k - 3) b w))))) =
      if s = k then xor (topCoeff (k - 1)) (topCoeffLR k b)
      else if s = k - 1 then topCoeff (k - 1)
      else false := by
    intro s hs
    induction s with
    | zero =>
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact xorSum_const (2 * k - 3) (by omega) false
    | succ s ih =>
      rw [show (fun w => xorDiag (s + 1) (stepWindow (cons false (cons false (withRight2 (2 * k - 3) b w))))) =
          (fun w => xor (xorDiag s (stepWindow (cons false (cons false (withRight2 (2 * k - 3) b w)))))
                        (F30 (s + 1) (cons false (cons false (withRight2 (2 * k - 3) b w))))) from by
        funext w; rw [xorDiag_eq_fold s, ← F30_succ]]
      rw [psum_xor 0, ih (by omega)]
      by_cases hsk : s + 1 = k
      · rw [ite_eq_left hsk, ite_eq_right (by omega), ite_eq_left (by omega)]
        subst hsk
        rfl
      · by_cases hsk1 : s + 1 = k - 1
        · rw [ite_eq_right hsk, ite_eq_left hsk1, ite_eq_right (by omega), ite_eq_right (by omega), Bool.false_xor]
          have heq : (fun w => F30 (s + 1) (cons false (cons false (withRight2 (2 * k - 3) b w)))) =
              (fun w => F30 (s + 1) (cons false (cons false w))) := by
            funext w
            apply F30_dependsOn (s + 1)
            intro i _ hi
            cases i with
            | zero => rfl
            | succ i =>
              cases i with
              | zero => rfl
              | succ i =>
                simp only [cons]
                rw [withRight2_ne (by omega) (by omega)]
          rw [heq, hsk1]
          have hlen : 2 * k - 3 = 2 * (k - 1) - 1 := by omega
          simp only [topCoeff, hlen]
        · rw [ite_eq_right hsk, ite_eq_right hsk1, ite_eq_right (by omega), ite_eq_right (by omega), Bool.false_xor]
          apply xorSum_eq_false_of_dependsOn_lt (m := 2 * (s + 1) - 1) (by omega)
          intro r₁ r₂ hr
          apply F30_dependsOn (s + 1)
          intro i _ hi
          cases i with
          | zero => rfl
          | succ i =>
            cases i with
            | zero => rfl
            | succ i =>
              simp only [cons]
              rw [withRight2_ne (by omega) (by omega), withRight2_ne (by omega) (by omega)]
              exact hr i (Nat.zero_le _) (by omega)
  have hmain := haux k (Nat.le_refl k)
  rw [ite_eq_left rfl] at hmain
  exact hmain

private theorem topCoeffLR_base_eq_true (k : Nat) (hk : 2 ≤ k) (b : Bool) : topCoeffLR k b = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        cases b <;> decide
      | succ k =>
        have hk2 : 2 ≤ k + 2 := by omega
        have hstep : topCoeffLR (k + 3) b = topCoeffLR (k + 2) b := by
          conv => lhs; unfold topCoeffLR
          have hlen : 2 * (k + 3) - 3 = 2 * (k + 2) - 1 := by omega
          rw [hlen]
          have hfn : (fun u => F30 (k + 3) (cons false (cons false (withRight2 (2 * (k + 2) - 1) b u)))) =
              (fun u => xor (u 0)
                (xor ((u 0 || u 1) && leftDeriv (k + 2) (stepRight (2 * (k + 2) - 1) b u))
                     (F30 (k + 2) (cons false (cons false (stepRight (2 * (k + 2) - 1) b u)))))) := by
            funext u
            rw [F30_succ, stepWindow_cons, stepWindow_cons, F30_cons_cons]
            have h0 : withRight2 (2 * (k + 2) - 1) b u 0 = u 0 :=
              withRight2_ne (by omega) (by omega)
            have h1 : withRight2 (2 * (k + 2) - 1) b u 1 = u 1 :=
              withRight2_ne (by omega) (by omega)
            simp [cons, h0, h1, stepRight]
          rw [hfn, psum_xor 0, psum_xor 0]
          have hT1 : psum 0 (2 * (k + 2) - 1) (fun u => u 0) = false := by
            apply xorSum_eq_false_of_dependsOn_lt (m := 1) (by omega)
            exact dep_coord 0 1 0 (by omega) (by omega)
          have hT3 : psum 0 (2 * (k + 2) - 1)
              (fun u => F30 (k + 2) (cons false (cons false (stepRight (2 * (k + 2) - 1) b u)))) =
              topCoeff (k + 2) := by
            apply xorSum_stepRight (2 * (k + 2) - 1) b
              (fun t => F30 (k + 2) (cons false (cons false t)))
            have hdep : Dep 0 (2 * (k + 2) + 1) (F30 (k + 2)) := F30_dependsOn (k + 2)
            exact dep_mono (dep_cons_fix false (dep_cons_fix false hdep)) (Nat.le_refl _) (by omega)
          rw [hT1, hT3, Bool.false_xor]
          have hT2_rw : (fun u => (u 0 || u 1) && leftDeriv (k + 2) (stepRight (2 * (k + 2) - 1) b u)) =
              (fun u => xor (leftDeriv (k + 2) (stepRight (2 * (k + 2) - 1) b u))
                            ((!u 0 && !u 1) && leftDeriv (k + 2) (stepRight (2 * (k + 2) - 1) b u))) := by
            funext u
            cases u 0 <;> cases u 1 <;> cases leftDeriv (k + 2) (stepRight (2 * (k + 2) - 1) b u) <;> rfl
          rw [hT2_rw, psum_xor 0]
          have hT2a : psum 0 (2 * (k + 2) - 1)
              (fun u => leftDeriv (k + 2) (stepRight (2 * (k + 2) - 1) b u)) = false := by
            rw [xorSum_stepRight (2 * (k + 2) - 1) b (leftDeriv (k + 2))
                  (leftDeriv_dependsOn (k + 2) (by omega))]
            exact xorSum_leftDeriv_eq_false (k + 2) hk2
          rw [hT2a, Bool.false_xor]
          have hlen2 : 2 * (k + 2) - 1 = (2 * (k + 2) - 3) + 2 := by omega
          rw [hlen2]
          simp only [psum_first, cons, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and]
          simp only [xorSum_false, Bool.xor_false]
          have hsr : (fun w => leftDeriv (k + 2) (stepRight ((2 * (k + 2) - 3) + 2) b (cons false (cons false w)))) =
              (fun w => xor ((k + 2) % 2 == 1)
                (xorDiag (k + 2) (stepWindow (cons false (cons false (withRight2 (2 * (k + 2) - 3) b w)))))) := by
            funext w
            rw [leftDeriv_eq_xorDiag]
            congr 2
            simp only [stepRight]
            rw [withRight2_cons, withRight2_cons]
          rw [hsr, psum_xor 0, xorSum_const (2 * (k + 2) - 3) (by omega), Bool.false_xor]
          rw [xorSum_xorDiag_stepRight_00 (k + 2) hk2 b]
          rw [topCoeff_eq_true (k + 2 - 1) (by omega), topCoeff_eq_true (k + 2) (by omega)]
          cases topCoeffLR (k + 2) b <;> rfl
        rw [hstep, ih hk2]

private theorem xorSum_leftDeriv_withRight2_gen (k m : Nat) (hm : 2 ≤ m) (b : Bool) :
    psum 0 m (fun u => leftDeriv k (withRight2 m b u)) = false := by
  have hD : (fun u => leftDeriv k (withRight2 m b u)) =
      (fun u => xor (k % 2 == 1) (xorDiag k (withRight2 m b u))) := by
    funext u; exact leftDeriv_eq_xorDiag k _
  rw [hD, psum_xor 0, xorSum_const m (by omega), Bool.false_xor]
  have haux : ∀ s : Nat,
      psum 0 m (fun u => xorDiag s (withRight2 m b u)) = false := by
    intro s
    induction s with
    | zero => exact xorSum_const m (by omega) false
    | succ s ih =>
      rw [show (fun u => xorDiag (s + 1) (withRight2 m b u)) =
          (fun u => xor (xorDiag s (withRight2 m b u))
                        (F30 s (withRight2 m b u))) from by
        funext u; exact xorDiag_eq_fold s _]
      rw [psum_xor 0, ih, Bool.false_xor]
      cases s with
      | zero =>
        apply xorSum_eq_false_of_dependsOn_lt (m := 1) (by omega)
        intro r₁ r₂ h
        simp only [F30_zero]
        rw [withRight2_ne (by omega) (by omega), withRight2_ne (by omega) (by omega)]
        exact h 0 (Nat.zero_le _) (by omega)
      | succ s =>
        have hlen : m = (m - 1) + 1 := by omega
        rw [hlen]
        simp only [psum_first]
        rw [← psum_xor 0]
        have hlin : (fun r => xor (F30 (s + 1) (withRight2 ((m - 1) + 1) b (cons false r)))
                                  (F30 (s + 1) (withRight2 ((m - 1) + 1) b (cons true r)))) =
            (fun _ => true) := by
          funext r
          rw [withRight2_cons, withRight2_cons, F30_cons (s + 1) true]
          cases F30 (s + 1) (cons false (withRight2 (m - 1) b r)) <;> rfl
        rw [hlin]
        exact xorSum_const (m - 1) (by omega) true
  exact haux k

private theorem xorSum_leftDeriv_withRight2_eq_false (k : Nat) (hk : 2 ≤ k) (b : Bool) :
    psum 0 (2 * k - 3) (fun u => leftDeriv k (withRight2 (2 * k - 3) b u)) = false := by
  by_cases hk2 : k = 2
  · subst hk2; cases b <;> decide
  · exact xorSum_leftDeriv_withRight2_gen k (2 * k - 3) (by omega) b

private theorem topCoeffLR_all_eq_true (k : Nat) (hk : 2 ≤ k) (a0 a1 b : Bool) :
    psum 0 (2 * k - 3) (fun u => F30 k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) = true := by
  have hfn : (fun u => F30 k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) =
      (fun u => xor a0 (xor (a1 && leftDeriv k (withRight2 (2 * k - 3) b u))
                            (F30 k (cons false (cons false (withRight2 (2 * k - 3) b u)))))) := by
    funext u; exact F30_cons_cons k a0 a1 _
  rw [hfn, psum_xor 0, psum_xor 0, xorSum_const (2 * k - 3) (by omega) a0, Bool.false_xor]
  have h1 : psum 0 (2 * k - 3) (fun u => a1 && leftDeriv k (withRight2 (2 * k - 3) b u)) = false := by
    cases a1
    · exact xorSum_const (2 * k - 3) (by omega) false
    · simpa using xorSum_leftDeriv_withRight2_eq_false k hk b
  rw [h1, Bool.false_xor]
  exact topCoeffLR_base_eq_true k hk b

private theorem F30_LR_indep_last (k : Nat) (hk : 1 ≤ k) (r : Nat → Bool) :
    F30_LR k (fun i => if i = 2 * k - 2 then false else r i) =
    F30_LR k (fun i => if i = 2 * k - 2 then true else r i) := by
  have hL : withRight1 (2 * k) (cons true (fun i => if i = 2 * k - 2 then false else r i)) =
      withRight2 (2 * k - 1) false (cons true r) := by
    funext i
    cases i with
    | zero =>
      rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]; rfl
    | succ i =>
      by_cases h1 : i = 2 * k - 2
      · subst h1
        rw [withRight1_ne (by omega), withRight2_eq0 (by omega)]
        simp [cons]
      · by_cases h2 : i = 2 * k - 1
        · subst h2
          rw [withRight1_eq (by omega), withRight2_eq1 (by omega)]
        · rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]
          simp only [cons]; rw [ite_eq_right h1]
  have hR : withRight1 (2 * k) (cons true (fun i => if i = 2 * k - 2 then true else r i)) =
      withRight2 (2 * k - 1) true (cons true r) := by
    funext i
    cases i with
    | zero =>
      rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]; rfl
    | succ i =>
      by_cases h1 : i = 2 * k - 2
      · subst h1
        rw [withRight1_ne (by omega), withRight2_eq0 (by omega)]
        simp [cons]
      · by_cases h2 : i = 2 * k - 1
        · subst h2
          rw [withRight1_eq (by omega), withRight2_eq1 (by omega)]
        · rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]
          simp only [cons]; rw [ite_eq_right h1]
  simp only [F30_LR]
  rw [hL, hR]
  exact F30_right_tip_indep k hk (cons true r)

private theorem anfCoeff_F30_LR_last_true (k : Nat) (hk : 1 ≤ k) (S : Nat → Bool)
    (hlast : S (2 * k - 2) = true) :
    anfCoeff (2 * k - 1) (F30_LR k) S = false :=
  anfCoeff_eq_false_of_indep (2 * k - 1) (2 * k - 2) (by omega) (F30_LR k) S hlast
    (F30_LR_indep_last k hk)

private theorem anfCoeff_F30_right1_deg_le (k : Nat) (hk : 3 ≤ k) :
    ∀ S : Nat → Bool, 2 * k - 3 < subsetCard (2 * k) S →
      anfCoeff (2 * k) (fun r => F30 k (withRight1 (2 * k) r)) S = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          intro S hS
          cases h5 : S 5
          · cases h0 : S 0
            · have h1234 : ∀ i, i < 4 → S (i + 1) = true := by
                have hS' : 3 < subsetCard 6 S := hS
                rw [subsetCard_drop_last 5 S h5, subsetCard_succ, h0] at hS'
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS'
                have hle := subsetCard_le 4 (fun i => S (i + 1))
                exact subsetCard_eq_n_forall (by omega)
              change anfCoeff 6 (fun r => F30 3 (withRight1 6 r)) S = false
              rw [anfCoeff_drop_last 5 _ S h5, anfCoeff_succ, h0]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [anfCoeff_succ, h1234 0 (by omega)]
              simp only [↓reduceIte]
              rw [← anfCoeff_xor]
              have hT3 : ∀ i, i < 3 → S (i + 1 + 1) = true := fun i hi => h1234 (i + 1) (by omega)
              rw [anfCoeff_congr_set 3 _ (fun i => S (i + 1 + 1)) (fun _ => true) hT3,
                  anfCoeff_full_eq_xorSum]
              have hfn : ∀ u : Nat → Bool, (∀ i, 3 ≤ i → u i = false) →
                  xor (F30 3 (withRight1 6 (cons false (cons false u))))
                      (F30 3 (withRight1 6 (cons false (cons true u)))) =
                  leftDeriv 3 (withRight2 3 false u) := by
                intro u hu
                have hwr : ∀ b : Bool, withRight1 6 (cons false (cons b u)) =
                    cons false (cons b (withRight2 3 false u)) := by
                  intro b; funext i
                  cases i with
                  | zero => rw [withRight1_ne (by omega)]; rfl
                  | succ i =>
                    cases i with
                    | zero => rw [withRight1_ne (by omega)]; rfl
                    | succ i =>
                      by_cases h3 : i = 3
                      · subst h3
                        rw [withRight1_ne (by omega)]
                        simp only [cons]
                        rw [withRight2_eq0 rfl, hu 3 (Nat.le_refl 3)]
                      · by_cases h4 : i = 4
                        · subst h4
                          rw [withRight1_eq (by omega)]
                          simp only [cons]
                          rw [withRight2_eq1 rfl]
                        · rw [withRight1_ne (by omega)]
                          simp only [cons]
                          rw [withRight2_ne h3 (by omega)]
                rw [hwr false, hwr true]; rfl
              rw [psum_congr_low 3 _ _ hfn]
              exact xorSum_leftDeriv_withRight2_eq_false 3 (by omega) false
            · change anfCoeff 6 (fun r => F30 3 (withRight1 6 r)) S = false
              rw [anfCoeff_succ, h0]
              simp only [↓reduceIte]
              rw [← anfCoeff_xor]
              have hlin : (fun r => xor (F30 3 (withRight1 6 (cons false r)))
                                        (F30 3 (withRight1 6 (cons true r)))) = (fun _ => true) := by
                funext r
                have hF : withRight1 6 (cons false r) = cons false (withRight1 5 r) := by
                  funext i; cases i <;> simp [withRight1, upd, cons]
                have hT : withRight1 6 (cons true r) = cons true (withRight1 5 r) := by
                  funext i; cases i <;> simp [withRight1, upd, cons]
                rw [hF, hT, F30_cons 3 true]
                cases F30 3 (cons false (withRight1 5 r)) <;> rfl
              rw [hlin]
              apply anfCoeff_const_eq_false 5 true (fun i => S (i + 1))
              have hS' : 3 < subsetCard 6 S := hS
              rw [subsetCard_succ, h0] at hS'
              simp only [↓reduceIte] at hS'
              omega
          · refine anfCoeff_eq_false_of_indep 6 5 (by omega) _ S h5 (fun r => ?_)
            have hL : withRight1 6 (fun i => if i = 5 then false else r i) = withRight2 5 false r := by
              funext i
              by_cases hi5 : i = 5
              · subst hi5; rw [withRight1_ne (by omega), ite_eq_left rfl, withRight2_eq0 rfl]
              · by_cases hi6 : i = 6
                · subst hi6; rw [withRight1_eq rfl, withRight2_eq1 rfl]
                · rw [withRight1_ne hi6, ite_eq_right hi5, withRight2_ne hi5 hi6]
            have hR : withRight1 6 (fun i => if i = 5 then true else r i) = withRight2 5 true r := by
              funext i
              by_cases hi5 : i = 5
              · subst hi5; rw [withRight1_ne (by omega), ite_eq_left rfl, withRight2_eq0 rfl]
              · by_cases hi6 : i = 6
                · subst hi6; rw [withRight1_eq rfl, withRight2_eq1 rfl]
                · rw [withRight1_ne hi6, ite_eq_right hi5, withRight2_ne hi5 hi6]
            rw [hL, hR]
            exact F30_right_tip_indep 3 (by omega) r
        | succ k =>
          intro S hS
          have hS' : 2 * (k + 4) - 3 < subsetCard (2 * (k + 4)) S := hS
          cases hlast : S (2 * (k + 4) - 1)
          · cases h0 : S 0
            · cases h1 : S 1
              · have hcard_le : subsetCard (2 * (k + 4)) S ≤ 2 * (k + 4) - 3 := by
                  have h2k : 2 * (k + 4) = (2 * (k + 4) - 1) + 1 := by omega
                  rw [h2k, subsetCard_drop_last (2 * (k + 4) - 1) S hlast]
                  have h2k' : 2 * (k + 4) - 1 = (2 * (k + 4) - 3) + 2 := by omega
                  rw [h2k', subsetCard_succ, h0]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                  rw [subsetCard_succ, h1]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                  exact subsetCard_le (2 * (k + 4) - 3) (fun i => S (i + 1 + 1))
                omega
              · have h2k : 2 * (k + 4) = (2 * (k + 3)) + 2 := by omega
                rw [h2k] at hS ⊢
                rw [anfCoeff_succ, h0]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [anfCoeff_succ, h1]
                simp only [↓reduceIte]
                rw [← anfCoeff_xor]
                have hD : (fun r => xor (F30 (k + 4) (withRight1 (2 * (k + 3) + 2) (cons false (cons false r))))
                                        (F30 (k + 4) (withRight1 (2 * (k + 3) + 2) (cons false (cons true r))))) =
                    (fun r => xor ((k + 4) % 2 == 1) (xorDiag (k + 4) (withRight1 (2 * (k + 3)) r))) := by
                  funext r
                  have hwr : ∀ b : Bool, withRight1 (2 * (k + 3) + 2) (cons false (cons b r)) =
                      cons false (cons b (withRight1 (2 * (k + 3)) r)) := by
                    intro b; funext i
                    cases i with
                    | zero => rw [withRight1_ne (by omega)]; rfl
                    | succ i =>
                      cases i with
                      | zero => rw [withRight1_ne (by omega)]; rfl
                      | succ i => simp [withRight1, upd, cons]
                  rw [hwr false, hwr true]
                  exact leftDeriv_eq_xorDiag (k + 4) (withRight1 (2 * (k + 3)) r)
                rw [hD, anfCoeff_xor]
                rw [subsetCard_succ, h0] at hS
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
                rw [subsetCard_succ, h1] at hS
                simp only [↓reduceIte] at hS
                have hT : 2 * (k + 3) - 3 < subsetCard (2 * (k + 3)) (fun i => S (i + 1 + 1)) := by omega
                rw [anfCoeff_const_eq_false (2 * (k + 3)) _ (fun i => S (i + 1 + 1)) (by omega), Bool.false_xor]
                have haux : ∀ s : Nat, s ≤ k + 4 →
                    anfCoeff (2 * (k + 3)) (fun r => xorDiag s (withRight1 (2 * (k + 3)) r))
                      (fun i => S (i + 1 + 1)) = false := by
                  intro s hs
                  induction s with
                  | zero => exact anfCoeff_const_eq_false (2 * (k + 3)) false (fun i => S (i + 1 + 1)) (by omega)
                  | succ s ihs =>
                    rw [show (fun r => xorDiag (s + 1) (withRight1 (2 * (k + 3)) r)) =
                        (fun r => xor (xorDiag s (withRight1 (2 * (k + 3)) r))
                                      (F30 s (withRight1 (2 * (k + 3)) r))) from by
                      funext r; exact xorDiag_eq_fold s _]
                    rw [anfCoeff_xor, ihs (by omega), Bool.false_xor]
                    by_cases hsk : s = k + 3
                    · subst hsk
                      exact ih (by omega) (fun i => S (i + 1 + 1)) hT
                    · by_cases hsk2 : s = k + 2
                      · subst hsk2
                        have hdrop : (fun r => F30 (k + 2) (withRight1 (2 * (k + 3)) r)) = F30 (k + 2) := by
                          funext r
                          apply F30_dependsOn (k + 2)
                          intro i _ hi
                          rw [withRight1_ne (by omega)]
                        rw [hdrop]
                        cases htl : S (2 * (k + 2) + 1 + 1 + 1)
                        · have hlen : 2 * (k + 3) = (2 * (k + 2) + 1) + 1 := by omega
                          rw [hlen, anfCoeff_drop_last (2 * (k + 2) + 1) (F30 (k + 2)) (fun i => S (i + 1 + 1)) htl]
                          rw [hlen, subsetCard_drop_last (2 * (k + 2) + 1) (fun i => S (i + 1 + 1)) htl] at hT
                          exact F30_anf_deg_le (k + 2) (by omega) (fun i => S (i + 1 + 1)) (by omega)
                        · refine anfCoeff_eq_false_of_indep (2 * (k + 3)) (2 * (k + 2) + 1)
                            (by omega) (F30 (k + 2)) (fun i => S (i + 1 + 1)) htl (fun r => ?_)
                          apply F30_dependsOn (k + 2)
                          intro i _ hi
                          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                      · apply anfCoeff_eq_false_of_dependsOn (m := 2 * s + 1) (n := 2 * (k + 3)) (by omega)
                          _ _ (fun i => S (i + 1 + 1)) (by omega)
                        intro r₁ r₂ hr
                        apply F30_dependsOn s
                        intro i _ hi
                        rw [withRight1_ne (by omega), withRight1_ne (by omega)]
                        exact hr i (Nat.zero_le _) (by omega)
                exact haux (k + 4) (Nat.le_refl _)
            · have h2k : 2 * (k + 4) = (2 * (k + 4) - 1) + 1 := by omega
              rw [h2k] at hS ⊢
              rw [anfCoeff_succ, h0]
              simp only [↓reduceIte]
              rw [← anfCoeff_xor]
              have hlin : (fun r => xor (F30 (k + 4) (withRight1 ((2 * (k + 4) - 1) + 1) (cons false r)))
                                        (F30 (k + 4) (withRight1 ((2 * (k + 4) - 1) + 1) (cons true r)))) =
                  (fun _ => true) := by
                funext r
                have hwr : ∀ b : Bool, withRight1 ((2 * (k + 4) - 1) + 1) (cons b r) =
                    cons b (withRight1 (2 * (k + 4) - 1) r) := by
                  intro b; funext i
                  cases i with
                  | zero => rw [withRight1_ne (by omega)]; rfl
                  | succ i => simp [withRight1, upd, cons]
                rw [hwr false, hwr true, F30_cons (k + 4) true]
                cases F30 (k + 4) (cons false (withRight1 (2 * (k + 4) - 1) r)) <;> rfl
              rw [hlin]
              apply anfCoeff_const_eq_false (2 * (k + 4) - 1) true (fun i => S (i + 1))
              rw [subsetCard_succ, h0] at hS
              simp only [↓reduceIte] at hS
              omega
          · refine anfCoeff_eq_false_of_indep (2 * (k + 4)) (2 * (k + 4) - 1) (by omega) _ S hlast (fun r => ?_)
            have hL : withRight1 (2 * (k + 4)) (fun i => if i = 2 * (k + 4) - 1 then false else r i) =
                withRight2 (2 * (k + 4) - 1) false r := by
              funext i
              by_cases h1 : i = 2 * (k + 4) - 1
              · subst h1; rw [withRight1_ne (by omega), ite_eq_left rfl, withRight2_eq0 rfl]
              · by_cases h2 : i = 2 * (k + 4)
                · subst h2; rw [withRight1_eq rfl, withRight2_eq1 (by omega)]
                · rw [withRight1_ne h2, ite_eq_right h1, withRight2_ne h1 (by omega)]
            have hR : withRight1 (2 * (k + 4)) (fun i => if i = 2 * (k + 4) - 1 then true else r i) =
                withRight2 (2 * (k + 4) - 1) true r := by
              funext i
              by_cases h1 : i = 2 * (k + 4) - 1
              · subst h1; rw [withRight1_ne (by omega), ite_eq_left rfl, withRight2_eq0 rfl]
              · by_cases h2 : i = 2 * (k + 4)
                · subst h2; rw [withRight1_eq rfl, withRight2_eq1 (by omega)]
                · rw [withRight1_ne h2, ite_eq_right h1, withRight2_ne h1 (by omega)]
            rw [hL, hR]
            exact F30_right_tip_indep (k + 4) (by omega) r

private theorem anfCoeff_F30_LR_symTop (k : Nat) (hk : 2 ≤ k) :
    anfCoeff (2 * k - 1) (F30_LR k) (symTopLR k) = true := by
  have h2k : 2 * k - 1 = (2 * k - 2) + 1 := by omega
  rw [h2k, anfCoeff_drop_last (2 * k - 2) (F30_LR k) (symTopLR k) (by simp [symTopLR])]
  have h2k2 : 2 * k - 2 = (2 * k - 3) + 1 := by omega
  rw [h2k2, anfCoeff_succ]
  have h0 : symTopLR k 0 = false := by
    simp only [symTopLR]; exact decide_eq_false (by omega)
  rw [h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hT : ∀ i, i < 2 * k - 3 → symTopLR k (i + 1) = true := by
    intro i hi; simp only [symTopLR]; exact decide_eq_true (by omega)
  rw [anfCoeff_congr_set (2 * k - 3) _ _ (fun _ => true) hT, anfCoeff_full_eq_xorSum]
  have hfn : ∀ u : Nat → Bool, (∀ i, 2 * k - 3 ≤ i → u i = false) →
      F30_LR k (cons false u) = F30 k (cons true (cons false (withRight2 (2 * k - 3) false u))) := by
    intro u hu
    simp only [F30_LR]
    congr 1
    funext i
    cases i with
    | zero => rw [withRight1_ne (by omega)]; rfl
    | succ i =>
      cases i with
      | zero => rw [withRight1_ne (by omega)]; rfl
      | succ i =>
        by_cases h1 : i = 2 * k - 3
        · subst h1
          rw [withRight1_ne (by omega)]
          simp only [cons]
          rw [withRight2_eq0 rfl, hu (2 * k - 3) (Nat.le_refl _)]
        · by_cases h2 : i = 2 * k - 2
          · subst h2
            rw [withRight1_eq (by omega)]
            simp only [cons]
            rw [withRight2_eq1 (by omega)]
          · rw [withRight1_ne (by omega)]
            simp only [cons]
            rw [withRight2_ne h1 (by omega)]
  rw [psum_congr_low (2 * k - 3) _ _ hfn]
  exact topCoeffLR_all_eq_true k hk true false false

private theorem anfCoeff_F30_shift_eq_false (k p : Nat) (hp : 1 ≤ p) (hkp : 3 ≤ k + p)
    (S : Nat → Bool) (hS : 2 * (k + p) - 1 ≤ subsetCard (2 * (k + p) + 1) S) :
    anfCoeff (2 * (k + p) + 1) (fun r => F30 k (fun i => r (i + p))) S = false := by
  cases h0 : S 0
  · cases hlast : S (2 * (k + p))
    · have hS' := hS
      rw [subsetCard_drop_last (2 * (k + p)) S hlast] at hS'
      have h2kp : 2 * (k + p) = (2 * (k + p) - 1) + 1 := by omega
      rw [h2kp, subsetCard_succ, h0] at hS'
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS'
      have hle := subsetCard_le (2 * (k + p) - 1) (fun i => S (i + 1))
      have hall := subsetCard_eq_n_forall (by omega : subsetCard (2 * (k + p) - 1) (fun i => S (i + 1)) = 2 * (k + p) - 1)
      by_cases hp1 : p = 1
      · subst hp1
        rw [anfCoeff_drop_last (2 * (k + 1)) _ S hlast]
        have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hlen, anfCoeff_succ, h0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have htailT : ∀ i, i < 2 * k + 1 → S (i + 1) = true := fun i hi => hall i (by omega)
        rw [anfCoeff_congr_set (2 * k + 1) _ (fun i => S (i + 1)) (fun _ => true) htailT,
            anfCoeff_full_eq_xorSum]
        have hfn : (fun r => F30 k (fun i => cons false r (i + 1))) = F30 k := rfl
        rw [hfn]
        exact xorSum_F30_eq_false k (by omega)
      · have hS1 : S 1 = true := hall 0 (by omega)
        refine anfCoeff_eq_false_of_indep (2 * (k + p) + 1) 1 (by omega) _ S hS1 (fun r => ?_)
        congr 1; funext i; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · refine anfCoeff_eq_false_of_indep (2 * (k + p) + 1) (2 * (k + p)) (by omega) _ S hlast (fun r => ?_)
      apply F30_dependsOn k
      intro i _ hi; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine anfCoeff_eq_false_of_indep (2 * (k + p) + 1) 0 (by omega) _ S h0 (fun r => ?_)
    congr 1; funext i; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### Section 5: Public headline theorems -/

/-- Under the bilateral edge boundary `x_{-k} = 1, x_k = 1`, `F30_LR k` is independent of
`x_{k-1}` for every `k ≥ 1`, and for every `k ≥ 4` its ANF on the `2 * k - 1` interior
variables `x_{-k+1}, ..., x_{k-1}` has exact degree `2 * k - 3` and unique symmetric top
monomial `∏_{j=-(k-2)}^{k-2} x_j` (`symTopLR k`). -/
theorem right_tip_screened_anf_deg_and_unique_top :
    (∀ k : Nat, 1 ≤ k → ∀ r : Nat → Bool,
      F30_LR k (fun i => if i = 2 * k - 2 then false else r i) =
      F30_LR k (fun i => if i = 2 * k - 2 then true else r i)) ∧
    (∀ k : Nat, 4 ≤ k →
      subsetCard (2 * k - 1) (symTopLR k) = 2 * k - 3 ∧
      anfCoeff (2 * k - 1) (F30_LR k) (symTopLR k) = true ∧
      (∀ S : Nat → Bool, 2 * k - 3 ≤ subsetCard (2 * k - 1) S →
        anfCoeff (2 * k - 1) (F30_LR k) S = true →
        ∀ i, i < 2 * k - 1 → S i = symTopLR k i)) := by
  refine ⟨fun k hk r => F30_LR_indep_last k hk r, fun k hk => ?_⟩
  have hcard : subsetCard (2 * k - 1) (symTopLR k) = 2 * k - 3 := by
    have h2k : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [h2k, subsetCard_drop_last (2 * k - 2) (symTopLR k) (by simp [symTopLR])]
    have h2k2 : 2 * k - 2 = (2 * k - 3) + 1 := by omega
    rw [h2k2, subsetCard_succ]
    have h0 : symTopLR k 0 = false := by
      simp only [symTopLR]; exact decide_eq_false (by omega)
    rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact subsetCard_all_true (2 * k - 3) _ (fun i hi => by simp only [symTopLR]; exact decide_eq_true (by omega))
  refine ⟨hcard, anfCoeff_F30_LR_symTop k (by omega), fun S hS hcoef => ?_⟩
  cases hlast : S (2 * k - 2)
  · cases h0 : S 0
    · have h2k : 2 * k - 1 = (2 * k - 2) + 1 := by omega
      rw [h2k, subsetCard_drop_last (2 * k - 2) S hlast] at hS
      have h2k2 : 2 * k - 2 = (2 * k - 3) + 1 := by omega
      rw [h2k2, subsetCard_succ, h0] at hS
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
      have hle := subsetCard_le (2 * k - 3) (fun i => S (i + 1))
      have hall := subsetCard_eq_n_forall (by omega : subsetCard (2 * k - 3) (fun i => S (i + 1)) = 2 * k - 3)
      intro i hi
      cases i with
      | zero => simp [h0, symTopLR]
      | succ i =>
        by_cases hil : i = 2 * k - 3
        · subst hil
          have : 2 * k - 3 + 1 = 2 * k - 2 := by omega
          rw [this, hlast]
          simp [symTopLR]
        · have hi' : i < 2 * k - 3 := by omega
          have := hall i hi'
          rw [this]
          simp only [symTopLR]
          exact (decide_eq_true (by omega)).symm
    · have h2k : 2 * k - 1 = (2 * k - 2) + 1 := by omega
      rw [h2k] at hcoef hS
      rw [anfCoeff_succ, h0] at hcoef
      simp only [↓reduceIte] at hcoef
      rw [← anfCoeff_xor] at hcoef
      have hD : (fun r => xor (F30_LR k (cons false r)) (F30_LR k (cons true r))) =
          (fun r => xor (k % 2 == 1) (xorDiag k (withRight1 (2 * k - 2) r))) := by
        funext r
        simp only [F30_LR]
        have hwr : ∀ b : Bool, withRight1 (2 * k) (cons true (cons b r)) =
            cons true (cons b (withRight1 (2 * k - 2) r)) := by
          intro b; funext i
          cases i with
          | zero => rw [withRight1_ne (by omega)]; rfl
          | succ i =>
            cases i with
            | zero => rw [withRight1_ne (by omega)]; rfl
            | succ i =>
              by_cases hi : i = 2 * k - 2
              · subst hi; rw [withRight1_eq (by omega)]; simp only [cons]; rw [withRight1_eq rfl]
              · rw [withRight1_ne (by omega)]; simp only [cons]; rw [withRight1_ne hi]
        rw [hwr false, hwr true, F30_cons k true, F30_cons k true]
        have hxor : ∀ a b : Bool, xor (xor true a) (xor true b) = xor a b := by
          intro a b; cases a <;> cases b <;> rfl
        rw [hxor]
        exact leftDeriv_eq_xorDiag k (withRight1 (2 * k - 2) r)
      rw [hD, anfCoeff_xor] at hcoef
      rw [subsetCard_succ, h0] at hS
      simp only [↓reduceIte] at hS
      have hT : 2 * (k - 1) - 3 < subsetCard (2 * (k - 1)) (fun i => S (i + 1)) := by
        have : 2 * (k - 1) = 2 * k - 2 := by omega
        rw [this]; omega
      have hlen : 2 * k - 2 = 2 * (k - 1) := by omega
      rw [hlen] at hcoef
      rw [anfCoeff_const_eq_false (2 * (k - 1)) _ (fun i => S (i + 1)) (by omega), Bool.false_xor] at hcoef
      have haux : ∀ s : Nat, s ≤ k →
          anfCoeff (2 * (k - 1)) (fun r => xorDiag s (withRight1 (2 * (k - 1)) r)) (fun i => S (i + 1)) = false := by
        intro s hs
        induction s with
        | zero => exact anfCoeff_const_eq_false (2 * (k - 1)) false (fun i => S (i + 1)) (by omega)
        | succ s ihs =>
          rw [show (fun r => xorDiag (s + 1) (withRight1 (2 * (k - 1)) r)) =
              (fun r => xor (xorDiag s (withRight1 (2 * (k - 1)) r))
                            (F30 s (withRight1 (2 * (k - 1)) r))) from by
            funext r; exact xorDiag_eq_fold s _]
          rw [anfCoeff_xor, ihs (by omega), Bool.false_xor]
          by_cases hsk : s = k - 1
          · subst hsk
            exact anfCoeff_F30_right1_deg_le (k - 1) (by omega) (fun i => S (i + 1)) hT
          · by_cases hsk2 : s = k - 2
            · subst hsk2
              have hdrop : (fun r => F30 (k - 2) (withRight1 (2 * (k - 1)) r)) = F30 (k - 2) := by
                funext r
                apply F30_dependsOn (k - 2)
                intro i _ hi
                rw [withRight1_ne (by omega)]
              rw [hdrop]
              cases htl : S (2 * (k - 2) + 1 + 1)
              · have hlen2 : 2 * (k - 1) = (2 * (k - 2) + 1) + 1 := by omega
                rw [hlen2, anfCoeff_drop_last (2 * (k - 2) + 1) (F30 (k - 2)) (fun i => S (i + 1)) htl]
                rw [hlen2, subsetCard_drop_last (2 * (k - 2) + 1) (fun i => S (i + 1)) htl] at hT
                exact F30_anf_deg_le (k - 2) (by omega) (fun i => S (i + 1)) (by omega)
              · refine anfCoeff_eq_false_of_indep (2 * (k - 1)) (2 * (k - 2) + 1) (by omega)
                  (F30 (k - 2)) (fun i => S (i + 1)) htl (fun r => ?_)
                apply F30_dependsOn (k - 2)
                intro i _ hi
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            · apply anfCoeff_eq_false_of_dependsOn (m := 2 * s + 1) (n := 2 * (k - 1)) (by omega)
                _ _ (fun i => S (i + 1)) (by omega)
              intro r₁ r₂ hr
              apply F30_dependsOn s
              intro i _ hi
              rw [withRight1_ne (by omega), withRight1_ne (by omega)]
              exact hr i (Nat.zero_le _) (by omega)
      have hzero := haux k (Nat.le_refl k)
      rw [hzero] at hcoef
      exact absurd hcoef (by decide)
  · have hf := anfCoeff_F30_LR_last_true k (by omega) S hlast
    rw [hf] at hcoef
    exact absurd hcoef (by decide)

/-- Under the boundary `x_{-k} = x_{-k+1} = x_k = 1`, for every `k ≥ 2`, `F30_LC k` on the
`2 * k - 2` interior variables `x_{-k+2}, ..., x_{k-1}` has exact ANF degree `2 * k - 3`
and unique symmetric top monomial `∏_{j=-(k-2)}^{k-2} x_j` (`symTopLC k`). -/
theorem left_crystal_screened_anf_deg_and_unique_top (k : Nat) (hk : 2 ≤ k) :
    subsetCard (2 * k - 2) (symTopLC k) = 2 * k - 3 ∧
    anfCoeff (2 * k - 2) (F30_LC k) (symTopLC k) = true ∧
    (∀ S : Nat → Bool, 2 * k - 3 ≤ subsetCard (2 * k - 2) S →
      anfCoeff (2 * k - 2) (F30_LC k) S = true →
      ∀ i, i < 2 * k - 2 → S i = symTopLC k i) := by
  have hind_last : ∀ r : Nat → Bool,
      F30_LC k (fun i => if i = 2 * k - 3 then false else r i) =
      F30_LC k (fun i => if i = 2 * k - 3 then true else r i) := by
    intro r
    have hL : withRight1 (2 * k) (cons true (cons true (fun i => if i = 2 * k - 3 then false else r i))) =
        withRight2 (2 * k - 1) false (cons true (cons true r)) := by
      funext i
      cases i with
      | zero => rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]; rfl
      | succ i =>
        cases i with
        | zero => rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]; rfl
        | succ i =>
          by_cases h1 : i = 2 * k - 3
          · subst h1
            rw [withRight1_ne (by omega), withRight2_eq0 (by omega)]
            simp [cons]
          · by_cases h2 : i = 2 * k - 2
            · subst h2
              rw [withRight1_eq (by omega), withRight2_eq1 (by omega)]
            · rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]
              simp only [cons]; rw [ite_eq_right h1]
    have hR : withRight1 (2 * k) (cons true (cons true (fun i => if i = 2 * k - 3 then true else r i))) =
        withRight2 (2 * k - 1) true (cons true (cons true r)) := by
      funext i
      cases i with
      | zero => rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]; rfl
      | succ i =>
        cases i with
        | zero => rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]; rfl
        | succ i =>
          by_cases h1 : i = 2 * k - 3
          · subst h1
            rw [withRight1_ne (by omega), withRight2_eq0 (by omega)]
            simp [cons]
          · by_cases h2 : i = 2 * k - 2
            · subst h2
              rw [withRight1_eq (by omega), withRight2_eq1 (by omega)]
            · rw [withRight1_ne (by omega), withRight2_ne (by omega) (by omega)]
              simp only [cons]; rw [ite_eq_right h1]
    simp only [F30_LC]
    rw [hL, hR]
    exact F30_right_tip_indep k (by omega) (cons true (cons true r))
  have hcard : subsetCard (2 * k - 2) (symTopLC k) = 2 * k - 3 := by
    have h2k : 2 * k - 2 = (2 * k - 3) + 1 := by omega
    rw [h2k, subsetCard_drop_last (2 * k - 3) (symTopLC k) (by simp [symTopLC])]
    exact subsetCard_all_true (2 * k - 3) _ (fun i hi => by simp only [symTopLC]; exact decide_eq_true hi)
  have htop : anfCoeff (2 * k - 2) (F30_LC k) (symTopLC k) = true := by
    have h2k : 2 * k - 2 = (2 * k - 3) + 1 := by omega
    rw [h2k, anfCoeff_drop_last (2 * k - 3) (F30_LC k) (symTopLC k) (by simp [symTopLC])]
    rw [anfCoeff_congr_set (2 * k - 3) _ _ (fun _ => true)
          (fun i hi => by simp only [symTopLC]; exact decide_eq_true hi),
        anfCoeff_full_eq_xorSum]
    have hfn : ∀ u : Nat → Bool, (∀ i, 2 * k - 3 ≤ i → u i = false) →
        F30_LC k u = F30 k (cons true (cons true (withRight2 (2 * k - 3) false u))) := by
      intro u hu
      simp only [F30_LC]
      congr 1
      funext i
      cases i with
      | zero => rw [withRight1_ne (by omega)]; rfl
      | succ i =>
        cases i with
        | zero => rw [withRight1_ne (by omega)]; rfl
        | succ i =>
          by_cases h1 : i = 2 * k - 3
          · subst h1
            rw [withRight1_ne (by omega)]
            simp only [cons]
            rw [withRight2_eq0 rfl, hu (2 * k - 3) (Nat.le_refl _)]
          · by_cases h2 : i = 2 * k - 2
            · subst h2
              rw [withRight1_eq (by omega)]
              simp only [cons]
              rw [withRight2_eq1 (by omega)]
            · rw [withRight1_ne (by omega)]
              simp only [cons]
              rw [withRight2_ne h1 (by omega)]
    rw [psum_congr_low (2 * k - 3) _ _ hfn]
    exact topCoeffLR_all_eq_true k hk true true false
  refine ⟨hcard, htop, fun S hS hcoef => ?_⟩
  cases hlast : S (2 * k - 3)
  · have h2k : 2 * k - 2 = (2 * k - 3) + 1 := by omega
    rw [h2k, subsetCard_drop_last (2 * k - 3) S hlast] at hS
    have hle := subsetCard_le (2 * k - 3) S
    have hall := subsetCard_eq_n_forall (by omega : subsetCard (2 * k - 3) S = 2 * k - 3)
    intro i hi
    by_cases hil : i = 2 * k - 3
    · subst hil; simp [hlast, symTopLC]
    · rw [hall i (by omega)]
      simp only [symTopLC]
      exact (decide_eq_true (by omega)).symm
  · have hf := anfCoeff_eq_false_of_indep (2 * k - 2) (2 * k - 3) (by omega)
      (F30_LC k) S hlast hind_last
    rw [hf] at hcoef
    exact absurd hcoef (by decide)

/-- Every zero-left slice `(0, 0, u)` for `k ≥ 2` (`2 * k - 1` variables) and every
right-tip-screened slice `(a0, a1, u, b, 1)` for `k ≥ 3` and all boundary bits
`a0, a1, b : Bool` (`2 * k - 3` variables) has odd Hamming weight (`weightSum % 2 = 1`)
and non-vanishing signed bias satisfying `|signedBias| % 4 = 2`. -/
theorem odd_weight_signed_bias_mod4 :
    (∀ k : Nat, 2 ≤ k →
      weightSum (2 * k - 1) (fun u => F30 k (cons false (cons false u))) % 2 = 1 ∧
      (signedBias (2 * k - 1) (fun u => F30 k (cons false (cons false u)))).natAbs % 4 = 2 ∧
      signedBias (2 * k - 1) (fun u => F30 k (cons false (cons false u))) ≠ 0) ∧
    (∀ k : Nat, 3 ≤ k → ∀ a0 a1 b : Bool,
      weightSum (2 * k - 3) (fun u => F30 k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) % 2 = 1 ∧
      (signedBias (2 * k - 3) (fun u => F30 k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u))))).natAbs % 4 = 2 ∧
      signedBias (2 * k - 3) (fun u => F30 k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) ≠ 0) :=
  ⟨fun k hk => odd_weight_signedBias_mod4_aux (2 * k - 1) (by omega) _ (topCoeff_eq_true k (by omega)),
   fun k hk a0 a1 b => odd_weight_signedBias_mod4_aux (2 * k - 3) (by omega) _
     (topCoeffLR_all_eq_true k (by omega) a0 a1 b)⟩

private theorem psum_screened_earlier_eq_false (k p : Nat) (hk : 3 ≤ k) (hp1 : 1 ≤ p) (hpk : p ≤ k)
    (a0 a1 b : Bool) :
    psum 0 (2 * k - 3) (fun u =>
      evol (embedRow k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) (k - p) 0) = false := by
  have heq : ∀ u : Nat → Bool,
      evol (embedRow k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) (k - p) 0 =
        F30 (k - p) (fun i => cons a0 (cons a1 (withRight2 (2 * k - 3) b u)) (i + p)) := by
    intro u
    have hshift := lagMask_eq_xor_shift (k - p) p (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))
    have hkp : k - p + p = k := by omega
    rw [hkp] at hshift
    have hlag : lagMask (k - p) p (cons a0 (cons a1 (withRight2 (2 * k - 3) b u))) =
        xor (F30 k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u))))
            (evol (embedRow k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) (k - p) 0) := by
      unfold lagMask F30
      rw [hkp]
    rw [hlag] at hshift
    have hxor := congrArg (xor (F30 k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u))))) hshift
    simpa [Bool.xor_left_comm, Bool.xor_self, Bool.false_xor] using hxor
  rw [show (fun u => evol (embedRow k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) (k - p) 0) =
      (fun u => F30 (k - p) (fun i => cons a0 (cons a1 (withRight2 (2 * k - 3) b u)) (i + p))) from
    funext heq]
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    have hshift1 : ∀ u : Nat → Bool,
        F30 (k - 1) (fun i => cons a0 (cons a1 (withRight2 (2 * k - 3) b u)) (i + 1)) =
        F30 (k - 1) (cons a1 (withRight2 (2 * k - 3) b u)) := fun _ => rfl
    rw [show (fun u => F30 (k - 1) (fun i => cons a0 (cons a1 (withRight2 (2 * k - 3) b u)) (i + 1))) =
        (fun u => F30 (k - 1) (cons a1 (withRight2 (2 * k - 3) b u))) from funext hshift1]
    have hlen : 2 * k - 3 = (2 * k - 4) + 1 := by omega
    rw [hlen]
    simp only [psum_first]
    rw [← psum_xor 0]
    have hdiff : (fun w =>
        xor (F30 (k - 1) (cons a1 (withRight2 ((2 * k - 4) + 1) b (cons false w))))
            (F30 (k - 1) (cons a1 (withRight2 ((2 * k - 4) + 1) b (cons true w))))) =
        (fun w => leftDeriv (k - 1) (withRight2 (2 * k - 4) b w)) := by
      funext w
      rw [withRight2_cons, withRight2_cons,
          F30_cons_cons (k - 1) a1 false, F30_cons_cons (k - 1) a1 true]
      cases a1 <;> cases leftDeriv (k - 1) (withRight2 (2 * k - 4) b w) <;>
        cases F30 (k - 1) (cons false (cons false (withRight2 (2 * k - 4) b w))) <;> rfl
    rw [hdiff]
    exact xorSum_leftDeriv_withRight2_gen (k - 1) (2 * k - 4) (by omega) b
  · by_cases hp_eq2 : p = 2
    · subst hp_eq2
      have hshift2 : ∀ u : Nat → Bool,
          F30 (k - 2) (fun i => cons a0 (cons a1 (withRight2 (2 * k - 3) b u)) (i + 2)) =
          F30 (k - 2) (withRight2 (2 * k - 3) b u) := fun _ => rfl
      rw [show (fun u => F30 (k - 2) (fun i => cons a0 (cons a1 (withRight2 (2 * k - 3) b u)) (i + 2))) =
          (fun u => F30 (k - 2) (withRight2 (2 * k - 3) b u)) from funext hshift2]
      have hlen : 2 * k - 3 = (2 * k - 4) + 1 := by omega
      rw [hlen]
      simp only [psum_first]
      rw [← psum_xor 0]
      have hlin : (fun w =>
          xor (F30 (k - 2) (withRight2 ((2 * k - 4) + 1) b (cons false w)))
              (F30 (k - 2) (withRight2 ((2 * k - 4) + 1) b (cons true w)))) =
          (fun _ => true) := by
        funext w
        rw [withRight2_cons, withRight2_cons, F30_cons (k - 2) true]
        cases F30 (k - 2) (cons false (withRight2 (2 * k - 4) b w)) <;> rfl
      rw [hlin]
      exact xorSum_const (2 * k - 4) (by omega) true
    · have hlen : 2 * k - 3 = (2 * k - 4) + 1 := by omega
      rw [hlen]
      simp only [psum_first]
      rw [← psum_xor 0]
      have hsame : (fun w =>
          xor (F30 (k - p) (fun i => cons a0 (cons a1 (withRight2 ((2 * k - 4) + 1) b (cons false w))) (i + p)))
              (F30 (k - p) (fun i => cons a0 (cons a1 (withRight2 ((2 * k - 4) + 1) b (cons true w))) (i + p)))) =
          (fun _ => false) := by
        funext w
        have harg : (fun i => cons a0 (cons a1 (withRight2 ((2 * k - 4) + 1) b (cons false w))) (i + p)) =
            (fun i => cons a0 (cons a1 (withRight2 ((2 * k - 4) + 1) b (cons true w))) (i + p)) := by
          funext i
          obtain ⟨q, hq⟩ : ∃ q, i + p = q + 3 := ⟨i + p - 3, by omega⟩
          rw [hq, withRight2_cons, withRight2_cons]
          rfl
        rw [harg, Bool.xor_self]
      rw [hsame]
      exact xorSum_const (2 * k - 4) (by omega) false

/-- For every `k ≥ 3`, every lag `1 ≤ p ≤ k`, and all boundary bits `a0, a1, b : Bool`, the
lag-`p` center difference `xor (evol (embedRow k r) k 0) (evol (embedRow k r) (k - p) 0)` on the
right-tip-screened slice `r = cons a0 (cons a1 (withRight2 (2 * k - 3) b u))` (`2 * k - 3` free
variables) has odd Hamming weight (`weightSum % 2 = 1`) and non-vanishing signed bias satisfying
`|signedBias| % 4 = 2`. -/
theorem screened_lag_odd_weight_signed_bias_mod4 (k p : Nat) (hk : 3 ≤ k) (hp1 : 1 ≤ p)
    (hpk : p ≤ k) (a0 a1 b : Bool) :
    let f : (Nat → Bool) → Bool := fun u =>
      let r := cons a0 (cons a1 (withRight2 (2 * k - 3) b u))
      xor (evol (embedRow k r) k 0) (evol (embedRow k r) (k - p) 0)
    weightSum (2 * k - 3) f % 2 = 1 ∧
    (signedBias (2 * k - 3) f).natAbs % 4 = 2 ∧
    signedBias (2 * k - 3) f ≠ 0 := by
  apply odd_weight_signedBias_mod4_aux (2 * k - 3) (by omega)
  rw [psum_xor 0]
  have h1 : psum 0 (2 * k - 3)
      (fun u => evol (embedRow k (cons a0 (cons a1 (withRight2 (2 * k - 3) b u)))) k 0) = true :=
    topCoeffLR_all_eq_true k (by omega) a0 a1 b
  rw [h1, psum_screened_earlier_eq_false k p hk hp1 hpk a0 a1 b]
  rfl

/-- For every `k : Nat` and `p ≥ 1` with `k + p ≥ 3`, the lag-`p` collision mask
`lagMask k p r = xor (evol (embedRow (k + p) r) (k + p) 0) (evol (embedRow (k + p) r) k 0)`
has exact ANF degree `2 * (k + p) - 1` and unique top-degree monomial
`∏_{j=-(k+p-2)}^{k+p} x_j` (`topMonomial`). -/
theorem lag_collision_mask_anf_deg_and_unique_top (k p : Nat) (hp : 1 ≤ p) (hkp : 3 ≤ k + p) :
    subsetCard (2 * (k + p) + 1) topMonomial = 2 * (k + p) - 1 ∧
    anfCoeff (2 * (k + p) + 1) (lagMask k p) topMonomial = true ∧
    (∀ S : Nat → Bool, 2 * (k + p) - 1 ≤ subsetCard (2 * (k + p) + 1) S →
      anfCoeff (2 * (k + p) + 1) (lagMask k p) S = true →
      ∀ i, i < 2 * (k + p) + 1 → S i = topMonomial i) := by
  obtain ⟨hcard, htop, huniq⟩ := F30_anf_deg_and_unique_top_aux (k + p) hkp
  have hlag : lagMask k p = fun r => xor (F30 (k + p) r) (F30 k (fun i => r (i + p))) :=
    funext (lagMask_eq_xor_shift k p)
  refine ⟨hcard, ?_, fun S hS hcoef => ?_⟩
  · rw [hlag, anfCoeff_xor, htop, anfCoeff_F30_shift_eq_false k p hp hkp topMonomial (by omega)]
    rfl
  · rw [hlag, anfCoeff_xor, anfCoeff_F30_shift_eq_false k p hp hkp S hS, Bool.xor_false] at hcoef
    exact huniq S hS hcoef

end Ruliology.CellularAutomata.Rule30RightTipScreenedAnfAndLagDegree
