module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30TwoKernelCartier

/-!
# Christol's theorem in Core Lean and conditional transcendence of the Rule 30 center

Core Lean 4.35.0 (without Mathlib) proof of the algebraic-to-automatic direction of Christol's
characteristic-2 theorem (Christol 1979) over `F_2[[y]]` directly on `Rule30TwoKernelCartier`
(`cartierBit`, `fpsMul`, `fpsScaleSq`, `HasFiniteCartierClosure`, `IsLSBAutomatic`,
`cobham_lsb_automatic_iff_finite_two_kernel`, and
`problem3_hierarchy_forces_infinite_two_kernel_and_problem1`), together with conditional
transcendence implications for `Rule30Prize.center`:

1. `isAlgebraicOverF2_implies_two_automatic`: every formal power series `f : Nat → Bool`
   algebraic of arbitrary degree `r ≥ 1` over `F_2(y)` (`IsAlgebraicOverF2 f`) has finite
   2-Cartier closure (`HasFiniteCartierClosure f`) and is 2-automatic (`IsLSBAutomatic f`),
   proved via fraction-free elimination to a 2-Frobenius Ore equation and an explicit finite
   Cartier automaton on pole-bounded Laurent-series tuple encodings.
2. `problem3_center_transcendence`: `Rule30Problem3.Problem3` implies
   `Rule30Problem3.Problem3Robust` (via `Rule30Problem3.problem3Robust_of_problem3`), either
   implies `¬ IsAlgebraicOverF2 center`, and `¬ IsAlgebraicOverF2 center` implies
   `Rule30Prize.Problem1`.

Relation to existing catalog and Mathlib modules: the separate Mathlib project
`equivalents/Rule30Equivalents/Christol.lean` proves Christol's equivalence in both directions
for every prime `p` (with center consequences alongside `equivalents/Rule30Equivalents/ProblemThree.lean`
and `equivalents/Rule30Equivalents/Transcendence.lean`). This Core Lean module provides the
characteristic-2 algebraic-to-automatic proof directly on the kit's binary Cartier interface
without Mathlib, extending `Rule30TwoKernelCartier` from 2-automaticity to all-degree
algebraicity (compare the degree-2 relation results of `Rule30QuadraticTails`).

Unconditional transcendence of `center` and Rule 30 Prize Problems 1 and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ChristolTranscendence
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen (EventuallyPeriodic)
open Ruliology.CellularAutomata.Rule30Prize (Problem1 center)
open Ruliology.CellularAutomata.Rule30Problem3 (Problem3 Problem3Robust)
open Ruliology.CellularAutomata.Rule30TwoKernelCartier
  (cartier0 cartier1 cartierBit cartierBit_eval fpsAdd fpsScaleSq xorSumBool xorSumBool_congr
   xorSumBool_even_only fpsMul HasFiniteCartierClosure IsLSBAutomatic
   cartier_frobenius_power_series_algebra cobham_lsb_automatic_iff_finite_two_kernel
   problem3_hierarchy_forces_infinite_two_kernel_and_problem1)

private def fpsZero : Nat → Bool := fun _ => false

/-- Multiplicative identity `1` in `F_2[[y]]`: `true` at `n = 0`, `false` elsewhere. -/
def fpsOne : Nat → Bool := fun n => decide (n = 0)

/-- Finite XOR sum of `g : Fin m → Bool`. -/
def xorSumFin {m : Nat} (g : Fin m → Bool) : Bool :=
  xorSumBool m (fun i => if h : i < m then g ⟨i, h⟩ else false)

/-- Power `f ^ k` in `F_2[[y]]` under `Rule30TwoKernelCartier.fpsMul`. -/
def fpsPow (f : Nat → Bool) : Nat → (Nat → Bool)
  | 0 => fpsOne
  | k + 1 => fpsMul f (fpsPow f k)

private def fpsPow2 (f : Nat → Bool) : Nat → (Nat → Bool)
  | 0 => f
  | i + 1 => fpsMul (fpsPow2 f i) (fpsPow2 f i)

/-- `P : Nat → Bool` is a polynomial in `F_2[y]` of degree at most `d`. -/
def IsPolyDeg (P : Nat → Bool) (d : Nat) : Prop :=
  ∀ n, d < n → P n = false

private def SatisfiesOreEquationF2 (f : Nat → Bool) : Prop :=
  ∃ (m : Nat) (P : Fin (m + 1) → Nat → Bool) (d : Nat),
    1 ≤ m ∧
    (∀ i, IsPolyDeg (P i) d) ∧
    (∃ i, ∃ n, P i n = true) ∧
    (∀ n, xorSumFin (fun i => fpsMul (P i) (fpsPow2 f i.val) n) = false)

/-- `f : Nat → Bool` is algebraic over `F_2(y)`: there exist `r ≥ 1` and polynomials
`A_0, ..., A_r ∈ F_2[y]` of degree at most `d` with `A_r ≠ 0` such that
`∑_{k=0}^r A_k(y) f(y)^k = 0`. -/
def IsAlgebraicOverF2 (f : Nat → Bool) : Prop :=
  ∃ (r : Nat) (A : Fin (r + 1) → Nat → Bool) (d : Nat),
    1 ≤ r ∧
    (∀ k, IsPolyDeg (A k) d) ∧
    (∃ n, A ⟨r, by omega⟩ n = true) ∧
    (∀ n, xorSumFin (fun k => fpsMul (A k) (fpsPow f k.val) n) = false)

private abbrev LaurentF2 := Int → Bool

private def HasPoleBound (F : LaurentF2) (ν : Nat) : Prop :=
  ∀ n : Int, n < -(ν : Int) → F n = false

private def lZero : LaurentF2 := fun _ => false
private def lAdd (F G : LaurentF2) : LaurentF2 := fun n => xor (F n) (G n)
private def lScaleSq (F : LaurentF2) : LaurentF2 := fun n => if n % 2 = 0 then F (n / 2) else false
private def cartierBitZ (b : Bool) (F : LaurentF2) : LaurentF2 := fun n => F (2 * n + if b then 1 else 0)
private def embedFPS (f : Nat → Bool) : LaurentF2 := fun n => if 0 ≤ n then f n.toNat else false
private def restrictFPS (F : LaurentF2) : Nat → Bool := fun n => F (n : Int)

private def lPow2 (H : LaurentF2) : Nat → LaurentF2
  | 0 => H
  | j + 1 => lScaleSq (lPow2 H j)

private def polyAct (D : Nat) (Q : Nat → Bool) (F : LaurentF2) (n : Int) : Bool :=
  xorSumBool (D + 1) (fun j => Q j && F (n - (j : Int)))

private theorem nat_find_least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n0, P n0 ∧ ∀ m < n0, ¬ P m := by
  have hstrong : ∀ N, (∃ n ≤ N, P n) → ∃ n0, P n0 ∧ ∀ m < n0, ¬ P m := by
    intro N; induction N with
    | zero =>
      rintro ⟨n, hn, hp⟩
      have hn0 : n = 0 := by omega
      subst hn0; exact ⟨0, hp, fun m hm => by omega⟩
    | succ N ih =>
      rintro ⟨n, hn, hp⟩
      by_cases hprev : ∃ k ≤ N, P k
      · exact ih hprev
      · have hnN : n = N + 1 := by
          apply Classical.byContradiction; intro hne
          exact hprev ⟨n, by omega, hp⟩
        subst hnN
        exact ⟨N + 1, hp, fun m hm hpm => hprev ⟨m, by omega, hpm⟩⟩
  rcases h with ⟨n, hp⟩
  exact hstrong n ⟨n, Nat.le_refl n, hp⟩

private theorem xorSumBool_even_zero (m : Nat) (h : Nat → Bool)
    (hodd : ∀ k, k < 2 * m + 1 → k % 2 = 1 → h k = false) :
    xorSumBool (2 * m + 1) h = xorSumBool (m + 1) (fun u => h (2 * u)) := by
  rw [xorSumBool_congr (2 * m + 1) (h2 := fun j => if j % 2 = 0 then h (2 * (j / 2)) else false) (fun j hj => by
    by_cases he : j % 2 = 0
    · rw [ite_eq_left he]; congr 1; omega
    · rw [ite_eq_right he]; exact hodd j hj (by omega))]
  exact xorSumBool_even_only m (fun u => h (2 * u))

private theorem xorSumBool_congr_len {a b : Nat} (h : a = b) (f : Nat → Bool) :
    xorSumBool a f = xorSumBool b f := by
  subst h; rfl


private theorem xorSumBool_false (len : Nat) : xorSumBool len (fun _ => false) = false := by
  induction len with
  | zero => rfl
  | succ m ih => simp [xorSumBool, ih]

private theorem xorSumBool_xor (len : Nat) (h1 h2 : Nat → Bool) :
    xorSumBool len (fun j => xor (h1 j) (h2 j)) = xor (xorSumBool len h1) (xorSumBool len h2) := by
  induction len with
  | zero => rfl
  | succ m ih =>
    simp only [xorSumBool, ih]
    cases xorSumBool m h1 <;> cases xorSumBool m h2 <;> cases h1 m <;> cases h2 m <;> rfl

private theorem xorSumBool_and_left (len : Nat) (c : Bool) (h : Nat → Bool) :
    xorSumBool len (fun j => c && h j) = (c && xorSumBool len h) := by
  cases c
  · simp [xorSumBool_false]
  · simp

private theorem xorSumBool_and_right (len : Nat) (h : Nat → Bool) (c : Bool) :
    xorSumBool len (fun j => h j && c) = (xorSumBool len h && c) := by
  cases c
  · simp [xorSumBool_false]
  · simp

private theorem xorSumBool_add (a b : Nat) (h : Nat → Bool) :
    xorSumBool (a + b) h = xor (xorSumBool a h) (xorSumBool b (fun j => h (a + j))) := by
  induction b with
  | zero => simp [xorSumBool]
  | succ b ih =>
    rw [Nat.add_succ, xorSumBool, xorSumBool, ih, Bool.xor_assoc]

private theorem xorSumBool_succ_left (k : Nat) (g : Nat → Bool) :
    xorSumBool (k + 1) g = xor (g 0) (xorSumBool k (fun j => g (j + 1))) := by
  rw [show k + 1 = 1 + k by omega, xorSumBool_add]
  simpa [xorSumBool] using (congrArg (xor (g 0)) (xorSumBool_congr k (fun j _ => by congr 1; omega)))

private theorem xorSumBool_swap (a b : Nat) (h : Nat → Nat → Bool) :
    xorSumBool a (fun i => xorSumBool b (fun j => h i j)) =
    xorSumBool b (fun j => xorSumBool a (fun i => h i j)) := by
  induction a with
  | zero => simp [xorSumBool, xorSumBool_false]
  | succ a ih =>
    simp only [xorSumBool, ih, xorSumBool_xor]

private theorem xorSumBool_single (len idx : Nat) (h : Nat → Bool)
    (hlt : idx < len) (hother : ∀ j < len, j ≠ idx → h j = false) :
    xorSumBool len h = h idx := by
  induction len with
  | zero => omega
  | succ m ih =>
    simp only [xorSumBool]
    by_cases hm : idx = m
    · subst hm
      rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j hj => hother j (by omega) (by omega)),
          xorSumBool_false, Bool.false_xor]
    · rw [hother m (by omega) (by omega), Bool.xor_false]
      exact ih (by omega) (fun j hj hne => hother j (by omega) hne)

private theorem xorSumBool_rev (len : Nat) (h : Nat → Bool) :
    xorSumBool len h = xorSumBool len (fun j => h (len - 1 - j)) := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.add_sub_cancel]
    rw [xorSumBool, xorSumBool_succ_left n (fun j => h (n - j)), Bool.xor_comm, ih]
    simp only [Nat.sub_zero]
    congr 1
    apply xorSumBool_congr; intro j hj
    congr 1; omega

private theorem xorSumBool_extend (len1 len2 : Nat) (h : Nat → Bool) (hle : len1 ≤ len2)
    (hzero : ∀ j, len1 ≤ j → j < len2 → h j = false) :
    xorSumBool len1 h = xorSumBool len2 h := by
  have hsub : len2 = len1 + (len2 - len1) := by omega
  rw [hsub, xorSumBool_add]
  have hz : xorSumBool (len2 - len1) (fun j => h (len1 + j)) = false := by
    rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j hj => hzero (len1 + j) (by omega) (by omega)),
        xorSumBool_false]
  rw [hz, Bool.xor_false]


private theorem xorSumBool_odd_only (m : Nat) (h : Nat → Bool)
    (heven : ∀ k < 2 * m + 2, k % 2 = 0 → h k = false) :
    xorSumBool (2 * m + 2) h = xorSumBool (m + 1) (fun u => h (2 * u + 1)) := by
  induction m with
  | zero =>
    simp only [xorSumBool, Bool.false_xor]
    rw [heven 0 (by omega) (by omega), Bool.false_xor]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, xorSumBool, xorSumBool,
        ih (fun k hk he => heven k (by omega) he),
        heven (2 * m + 2) (by omega) (by omega), Bool.xor_false]
    conv => rhs; rw [xorSumBool]
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]

-- `fpsMul` ring laws & integral domain property

private theorem fpsMul_congr {f1 f2 g1 g2 : Nat → Bool}
    (hf : ∀ n, f1 n = f2 n) (hg : ∀ n, g1 n = g2 n) (n : Nat) :
    fpsMul f1 g1 n = fpsMul f2 g2 n := by
  unfold fpsMul; apply xorSumBool_congr; intro j _; rw [hf, hg]

private theorem fpsMul_zero_left (g : Nat → Bool) (n : Nat) : fpsMul fpsZero g n = false := by
  unfold fpsMul fpsZero; simp [xorSumBool_false]

private theorem fpsMul_zero_right (f : Nat → Bool) (n : Nat) : fpsMul f fpsZero n = false := by
  unfold fpsMul fpsZero; simp [xorSumBool_false]

private theorem fpsMul_one_left (g : Nat → Bool) (n : Nat) : fpsMul fpsOne g n = g n := by
  unfold fpsMul fpsOne
  rw [xorSumBool_single (n + 1) 0 _ (by omega) (fun j _ hne => by simp [hne])]
  simp

private theorem fpsMul_comm (f g : Nat → Bool) (n : Nat) : fpsMul f g n = fpsMul g f n := by
  unfold fpsMul
  rw [xorSumBool_rev (n + 1)]
  apply xorSumBool_congr; intro j hj
  have h1 : n + 1 - 1 - j = n - j := by omega
  have h2 : n - (n - j) = j := by omega
  rw [h1, h2, Bool.and_comm]

private theorem fpsMul_one_right (f : Nat → Bool) (n : Nat) : fpsMul f fpsOne n = f n := by
  rw [fpsMul_comm, fpsMul_one_left]

private theorem fpsMul_add_left (f1 f2 g : Nat → Bool) (n : Nat) :
    fpsMul (fpsAdd f1 f2) g n = xor (fpsMul f1 g n) (fpsMul f2 g n) := by
  unfold fpsMul fpsAdd
  rw [← xorSumBool_xor]
  apply xorSumBool_congr; intro j _
  cases f1 j <;> cases f2 j <;> cases g (n - j) <;> rfl

private theorem fpsMul_add_right (f g1 g2 : Nat → Bool) (n : Nat) :
    fpsMul f (fpsAdd g1 g2) n = xor (fpsMul f g1 n) (fpsMul f g2 n) := by
  rw [fpsMul_comm, fpsMul_add_left, fpsMul_comm g1, fpsMul_comm g2]

private theorem fpsMul_assoc (f g h : Nat → Bool) (n : Nat) :
    fpsMul (fpsMul f g) h n = fpsMul f (fpsMul g h) n := by
  unfold fpsMul
  have hL : xorSumBool (n + 1) (fun j => xorSumBool (j + 1) (fun i => f i && g (j - i)) && h (n - j)) =
      xorSumBool (n + 1) (fun j => xorSumBool (n + 1) (fun i => if i ≤ j then (f i && g (j - i)) && h (n - j) else false)) := by
    apply xorSumBool_congr; intro j hj
    rw [← xorSumBool_and_right]
    rw [xorSumBool_congr (len := j + 1) (h2 := fun i => if i ≤ j then (f i && g (j - i)) && h (n - j) else false)
      (fun i hi => by simp [show i ≤ j by omega])]
    exact xorSumBool_extend (j + 1) (n + 1) _ (by omega) (fun i hi _ => by simp [show ¬ i ≤ j by omega])
  have hR : xorSumBool (n + 1) (fun i => f i && xorSumBool (n - i + 1) (fun k => g k && h (n - i - k))) =
      xorSumBool (n + 1) (fun i => xorSumBool (n + 1) (fun j => if i ≤ j then (f i && g (j - i)) && h (n - j) else false)) := by
    apply xorSumBool_congr; intro i hi
    rw [← xorSumBool_and_left]
    have hsplit : xorSumBool (n + 1) (fun j => if i ≤ j then (f i && g (j - i)) && h (n - j) else false) =
        xorSumBool (i + (n - i + 1)) (fun j => if i ≤ j then (f i && g (j - i)) && h (n - j) else false) := by
      congr 1; omega
    conv => rhs; rw [hsplit, xorSumBool_add]
    have hz : xorSumBool i (fun j => if i ≤ j then (f i && g (j - i)) && h (n - j) else false) = false := by
      rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j hj => by simp [show ¬ i ≤ j by omega]), xorSumBool_false]
    rw [hz, Bool.false_xor]
    apply xorSumBool_congr; intro k hk
    have hle : i ≤ i + k := by omega
    have hsub1 : i + k - i = k := by omega
    have hsub2 : n - (i + k) = n - i - k := by omega
    simp only [hle, ↓reduceIte, hsub1, hsub2, Bool.and_assoc]
  rw [hL, hR, xorSumBool_swap]


private theorem cartierBit_fpsAdd (b : Bool) (f g : Nat → Bool) (n : Nat) :
    cartierBit b (fpsAdd f g) n = xor (cartierBit b f n) (cartierBit b g n) := by
  cases b <;> rfl

private theorem cartierBit_zero_iff (f : Nat → Bool) :
    ((∀ n, cartierBit false f n = false) ∧ (∀ n, cartierBit true f n = false)) ↔ (∀ n, f n = false) := by
  constructor
  · rintro ⟨h0, h1⟩ n
    by_cases he : n % 2 = 0
    · have h := h0 (n / 2); rw [cartierBit_eval] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      rwa [show 2 * (n / 2) = n by omega] at h
    · have h := h1 (n / 2); rw [cartierBit_eval] at h
      simp only [↓reduceIte] at h
      rwa [show 2 * (n / 2) + 1 = n by omega] at h
  · intro hf; exact ⟨fun n => hf _, fun n => hf _⟩


private theorem isPolyDeg_mono {P : Nat → Bool} {d1 d2 : Nat} (hP : IsPolyDeg P d1) (hle : d1 ≤ d2) :
    IsPolyDeg P d2 := fun n hn => hP n (by omega)

private theorem isPolyDeg_zero (d : Nat) : IsPolyDeg fpsZero d := fun _ _ => rfl
private theorem isPolyDeg_one (d : Nat) : IsPolyDeg fpsOne d := fun n hn => by simp [fpsOne]; omega

private theorem isPolyDeg_add {P Q : Nat → Bool} {d : Nat} (hP : IsPolyDeg P d) (hQ : IsPolyDeg Q d) :
    IsPolyDeg (fpsAdd P Q) d := fun n hn => by unfold fpsAdd; rw [hP n hn, hQ n hn]; rfl

private theorem isPolyDeg_mul {P Q : Nat → Bool} {dP dQ : Nat} (hP : IsPolyDeg P dP) (hQ : IsPolyDeg Q dQ) :
    IsPolyDeg (fpsMul P Q) (dP + dQ) := by
  intro n hn
  unfold fpsMul
  rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j hj => by
    by_cases h1 : dP < j
    · rw [hP j h1]; rfl
    · rw [hQ (n - j) (by omega)]; simp), xorSumBool_false]

private theorem isPolyDeg_pow {P : Nat → Bool} {d : Nat} (hP : IsPolyDeg P d) :
    ∀ k : Nat, IsPolyDeg (fpsPow P k) (k * d)
  | 0 => by rw [Nat.zero_mul]; exact isPolyDeg_one 0
  | k + 1 => by
    have h := isPolyDeg_mul hP (isPolyDeg_pow hP k)
    exact isPolyDeg_mono h (by rw [Nat.succ_mul]; omega)

private theorem isPolyDeg_cartierBit {P : Nat → Bool} {d : Nat} (hP : IsPolyDeg P d) (b : Bool) :
    IsPolyDeg (cartierBit b P) (d / 2) := by
  intro n hn
  rw [cartierBit_eval]
  apply hP; cases b <;> simp <;> omega


private theorem fpsMul_ne_zero {f g : Nat → Bool} (hf : ∃ n, f n = true) (hg : ∃ n, g n = true) :
    ∃ n, fpsMul f g n = true := by
  obtain ⟨a, ha, ha_min⟩ := nat_find_least (fun n => f n = true) hf
  obtain ⟨b, hb, hb_min⟩ := nat_find_least (fun n => g n = true) hg
  refine ⟨a + b, ?_⟩
  unfold fpsMul
  rw [xorSumBool_single (a + b + 1) a _ (by omega) (fun j hj hne => by
    by_cases hlt : j < a
    · have hfj : f j = false := by
        cases h : f j
        · rfl
        · exact absurd h (ha_min j hlt)
      rw [hfj]; rfl
    · have hgb : g (a + b - j) = false := by
        cases h : g (a + b - j)
        · rfl
        · exact absurd h (hb_min (a + b - j) (by omega))
      rw [hgb]; simp)]
  have hsub : a + b - a = b := by omega
  rw [hsub, ha, hb]; rfl

private theorem fpsPow_ne_zero {f : Nat → Bool} (hf : ∃ n, f n = true) :
    ∀ k : Nat, ∃ n, fpsPow f k n = true
  | 0 => ⟨0, rfl⟩
  | k + 1 => fpsMul_ne_zero hf (fpsPow_ne_zero hf k)

-- Explicit recursive unit inverse in `𝔽_2[[y]]` (zero Newton iteration needed!)

private def fpsInvUnit (U : Nat → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => xorSumBool (m + 1) (fun j => if h : j < m + 1 then U (m + 1 - j) && fpsInvUnit U j else false)
termination_by n => n
decreasing_by omega

private theorem fpsMul_invUnit (U : Nat → Bool) (hU0 : U 0 = true) (n : Nat) :
    fpsMul U (fpsInvUnit U) n = fpsOne n := by
  rw [fpsMul_comm]
  cases n with
  | zero =>
    unfold fpsMul fpsOne
    simp [xorSumBool, fpsInvUnit, hU0]
  | succ m =>
    unfold fpsMul fpsOne
    simp only [Nat.succ_ne_zero, decide_false]
    rw [xorSumBool]
    have hlast : (fpsInvUnit U (m + 1) && U (m + 1 - (m + 1))) = fpsInvUnit U (m + 1) := by
      rw [Nat.sub_self, hU0, Bool.and_true]
    rw [hlast]
    have hdef : fpsInvUnit U (m + 1) = xorSumBool (m + 1) (fun j => fpsInvUnit U j && U (m + 1 - j)) := by
      conv => lhs; rw [fpsInvUnit]
      apply xorSumBool_congr; intro j hj
      simp only [hj, ↓reduceDIte, Bool.and_comm]
    rw [← hdef, Bool.xor_self]

-- `polyAct` algebra on `LaurentF2`

private theorem polyAct_congr {D : Nat} {Q1 Q2 : Nat → Bool} {F1 F2 : LaurentF2}
    (hQ : ∀ j ≤ D, Q1 j = Q2 j) (hF : ∀ z, F1 z = F2 z) (n : Int) :
    polyAct D Q1 F1 n = polyAct D Q2 F2 n := by
  unfold polyAct; apply xorSumBool_congr; intro j hj; rw [hQ j (by omega), hF]

private theorem polyAct_eq_of_deg {D1 D2 : Nat} {Q : Nat → Bool} (hQ : IsPolyDeg Q D1) (hle : D1 ≤ D2)
    (F : LaurentF2) (n : Int) :
    polyAct D1 Q F n = polyAct D2 Q F n := by
  unfold polyAct
  exact xorSumBool_extend (D1 + 1) (D2 + 1) _ (by omega) (fun j hj _ => by rw [hQ j (by omega)]; rfl)

private theorem polyAct_add_left (D : Nat) (Q1 Q2 : Nat → Bool) (F : LaurentF2) (n : Int) :
    polyAct D (fpsAdd Q1 Q2) F n = xor (polyAct D Q1 F n) (polyAct D Q2 F n) := by
  unfold polyAct fpsAdd
  rw [← xorSumBool_xor]
  apply xorSumBool_congr; intro j _
  cases Q1 j <;> cases Q2 j <;> cases F (n - (j : Int)) <;> rfl

private theorem polyAct_add_right (D : Nat) (Q : Nat → Bool) (F1 F2 : LaurentF2) (n : Int) :
    polyAct D Q (lAdd F1 F2) n = xor (polyAct D Q F1 n) (polyAct D Q F2 n) := by
  unfold polyAct lAdd
  rw [← xorSumBool_xor]
  apply xorSumBool_congr; intro j _
  cases Q j <;> cases F1 (n - (j : Int)) <;> cases F2 (n - (j : Int)) <;> rfl

private theorem polyAct_zero_right (D : Nat) (Q : Nat → Bool) (n : Int) :
    polyAct D Q lZero n = false := by
  unfold polyAct lZero; simp [xorSumBool_false]

private theorem polyAct_xorSumBool_right (D m : Nat) (Q : Nat → Bool) (G : Nat → LaurentF2) (n : Int) :
    polyAct D Q (fun z => xorSumBool m (fun i => G i z)) n =
    xorSumBool m (fun i => polyAct D Q (G i) n) := by
  induction m with
  | zero => exact polyAct_zero_right D Q n
  | succ m ih =>
    simp only [xorSumBool]
    rw [← ih]
    exact polyAct_add_right D Q (fun z => xorSumBool m (fun i => G i z)) (G m) n

private theorem polyAct_assoc {dP dQ : Nat} {P Q : Nat → Bool}
    (hP : IsPolyDeg P dP) (hQ : IsPolyDeg Q dQ) (F : LaurentF2) (n : Int) :
    polyAct dP P (polyAct dQ Q F) n = polyAct (dP + dQ) (fpsMul P Q) F n := by
  unfold polyAct fpsMul
  have hL : xorSumBool (dP + 1) (fun i => P i && xorSumBool (dQ + 1) (fun j => Q j && F (n - (i : Int) - (j : Int)))) =
      xorSumBool (dP + 1) (fun i => xorSumBool (dP + dQ + 1) (fun k =>
        if i ≤ k then (P i && Q (k - i)) && F (n - (k : Int)) else false)) := by
    apply xorSumBool_congr; intro i hi
    rw [← xorSumBool_and_left]
    have hsplit : dP + dQ + 1 = i + ((dP + dQ + 1) - i) := by omega
    conv => rhs; rw [hsplit, xorSumBool_add]
    have hz : xorSumBool i (fun k => if i ≤ k then (P i && Q (k - i)) && F (n - (k : Int)) else false) = false := by
      rw [xorSumBool_congr _ (h2 := fun _ => false) (fun k hk => by simp [show ¬ i ≤ k by omega]), xorSumBool_false]
    rw [hz, Bool.false_xor]
    have h1 : xorSumBool (dQ + 1) (fun j => P i && (Q j && F (n - (i : Int) - (j : Int)))) =
        xorSumBool (dQ + 1) (fun j => if i ≤ i + j then (P i && Q (i + j - i)) && F (n - ((i + j : Nat) : Int)) else false) := by
      apply xorSumBool_congr; intro j hj
      have hle : i ≤ i + j := by omega
      have hsub1 : i + j - i = j := by omega
      have hsub2 : n - ((i + j : Nat) : Int) = n - (i : Int) - (j : Int) := by omega
      simp only [hle, ↓reduceIte, hsub1, hsub2, Bool.and_assoc]
    rw [h1]
    exact xorSumBool_extend (dQ + 1) (dP + dQ + 1 - i) _ (by omega) (fun j hj _ => by
      have hle : i ≤ i + j := by omega
      have hsub : i + j - i = j := by omega
      simp only [hle, ↓reduceIte, hsub, hQ j (by omega), Bool.and_false, Bool.false_and])
  have hR : xorSumBool (dP + dQ + 1) (fun k => xorSumBool (k + 1) (fun i => P i && Q (k - i)) && F (n - (k : Int))) =
      xorSumBool (dP + dQ + 1) (fun k => xorSumBool (dP + 1) (fun i =>
        if i ≤ k then (P i && Q (k - i)) && F (n - (k : Int)) else false)) := by
    apply xorSumBool_congr; intro k hk
    rw [← xorSumBool_and_right]
    by_cases hkd : k ≤ dP
    · rw [xorSumBool_congr (len := k + 1) (h2 := fun i => if i ≤ k then (P i && Q (k - i)) && F (n - (k : Int)) else false)
        (fun i hi => by simp [show i ≤ k by omega])]
      exact xorSumBool_extend (k + 1) (dP + 1) _ (by omega) (fun i hi _ => by simp [show ¬ i ≤ k by omega])
    · symm
      rw [xorSumBool_congr (len := dP + 1) (h2 := fun i => (P i && Q (k - i)) && F (n - (k : Int)))
        (fun i hi => by simp [show i ≤ k by omega])]
      exact xorSumBool_extend (dP + 1) (k + 1) _ (by omega) (fun i hi _ => by rw [hP i (by omega)]; rfl)
  rw [hL, hR, xorSumBool_swap]

private theorem polyAct_embedFPS {d : Nat} {P : Nat → Bool} (hP : IsPolyDeg P d) (f : Nat → Bool) (n : Int) :
    polyAct d P (embedFPS f) n = embedFPS (fpsMul P f) n := by
  unfold polyAct embedFPS fpsMul
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]
    let m : Nat := n.toNat
    have hnm : n = (m : Int) := by omega
    rw [hnm]
    simp only [Int.toNat_natCast]
    by_cases hdm : d ≤ m
    · rw [xorSumBool_congr (len := d + 1) (h2 := fun j => P j && f (m - j))
        (fun j hj => by
          have h0 : 0 ≤ (m : Int) - (j : Int) := by omega
          have hto : ((m : Int) - (j : Int)).toNat = m - j := by omega
          simp only [h0, ↓reduceIte, hto])]
      exact xorSumBool_extend (d + 1) (m + 1) _ (by omega) (fun j hj _ => by rw [hP j (by omega)]; rfl)
    · symm
      rw [xorSumBool_congr (len := m + 1) (h2 := fun j => P j && if 0 ≤ (m : Int) - (j : Int) then f ((m : Int) - (j : Int)).toNat else false)
        (fun j hj => by
          have h0 : 0 ≤ (m : Int) - (j : Int) := by omega
          have hto : ((m : Int) - (j : Int)).toNat = m - j := by omega
          simp only [h0, ↓reduceIte, hto])]
      exact xorSumBool_extend (m + 1) (d + 1) _ (by omega) (fun j hj _ => by
        have hneg : ¬ 0 ≤ (m : Int) - (j : Int) := by omega
        simp only [hneg, ↓reduceIte, Bool.and_false])
  · simp only [hn, ↓reduceIte]
    rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j _ => by
      have hneg : ¬ 0 ≤ n - (j : Int) := by omega
      simp only [hneg, ↓reduceIte, Bool.and_false]), xorSumBool_false]

private theorem lScaleSq_polyAct (D : Nat) (Q : Nat → Bool) (F : LaurentF2) (n : Int) :
    lScaleSq (polyAct D Q F) n = polyAct (2 * D) (fpsScaleSq Q) (lScaleSq F) n := by
  unfold lScaleSq polyAct fpsScaleSq
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte]
    rw [xorSumBool_even_zero D _ (fun k _ ho => by simp [ho])]
    apply xorSumBool_congr; intro u _
    have h1 : 2 * u % 2 = 0 := by omega
    have h2 : 2 * u / 2 = u := by omega
    have h3 : (n - ((2 * u : Nat) : Int)) % 2 = 0 := by omega
    have h4 : (n - ((2 * u : Nat) : Int)) / 2 = n / 2 - (u : Int) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    symm
    rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j _ => by
      by_cases hj : j % 2 = 0
      · have hodd : ¬ (n - (j : Int)) % 2 = 0 := by omega
        simp [hj, hodd]
      · simp [hj]), xorSumBool_false]

private theorem lScaleSq_embedFPS (f : Nat → Bool) (n : Int) :
    lScaleSq (embedFPS f) n = embedFPS (fpsScaleSq f) n := by
  unfold lScaleSq embedFPS fpsScaleSq
  by_cases hn : 0 ≤ n
  · by_cases he : n % 2 = 0
    · have h1 : n.toNat % 2 = 0 := by omega
      have h2 : 0 ≤ n / 2 := by omega
      have h3 : (n / 2).toNat = n.toNat / 2 := by omega
      simp [hn, he, h1, h2, h3]
    · have h1 : ¬ n.toNat % 2 = 0 := by omega
      simp [hn, he, h1]
  · by_cases he : n % 2 = 0
    · have h2 : ¬ 0 ≤ n / 2 := by omega
      simp [hn, he, h2]
    · simp [hn, he]

private theorem lPow2_embedFPS (f : Nat → Bool) :
    ∀ j : Nat, ∀ n : Int, lPow2 (embedFPS f) j n = embedFPS (fpsPow2 f j) n
  | 0, _ => rfl
  | j + 1, n => by
    dsimp only [lPow2, fpsPow2]
    rw [show lScaleSq (lPow2 (embedFPS f) j) n = lScaleSq (embedFPS (fpsPow2 f j)) n by
      unfold lScaleSq; split
      · exact lPow2_embedFPS f j (n / 2)
      · rfl]
    rw [lScaleSq_embedFPS]
    unfold embedFPS; split
    · exact (cartier_frobenius_power_series_algebra.2.1 (fpsPow2 f j) n.toNat).symm
    · rfl

private theorem lPow2_hasPoleBound {H : LaurentF2} {ν : Nat} (hH : HasPoleBound H ν) :
    ∀ j : Nat, HasPoleBound (lPow2 H j) (2 ^ j * ν)
  | 0 => fun n hn => hH n (by simpa using hn)
  | j + 1 => by
    intro n hn
    unfold lPow2 lScaleSq
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte]
      apply lPow2_hasPoleBound hH j
      have hpow : 2 ^ (j + 1) * ν = 2 * (2 ^ j * ν) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      omega
    · simp [he]

private theorem polyAct_hasPoleBound {D ν : Nat} (Q : Nat → Bool) {F : LaurentF2} (hF : HasPoleBound F ν) :
    HasPoleBound (polyAct D Q F) ν := by
  intro n hn
  unfold polyAct
  rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j _ => by
    rw [hF (n - (j : Int)) (by omega)]; simp), xorSumBool_false]


private theorem cartierBitZ_polyAct_scaleSq' (b : Bool) (D : Nat) (Q : Nat → Bool) (F : LaurentF2) (n : Int) :
    cartierBitZ b (polyAct (2 * D + 1) Q (lScaleSq F)) n = polyAct D (cartierBit b Q) F n := by
  unfold cartierBitZ polyAct lScaleSq
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
    rw [xorSumBool]
    have hodd_last : ¬ (2 * n - ((2 * D + 1 : Nat) : Int)) % 2 = 0 := by omega
    simp only [hodd_last, ↓reduceIte, Bool.and_false, Bool.xor_false]
    rw [xorSumBool_even_zero D _ (fun k _ ho => by
      have hodd : ¬ (2 * n - (k : Int)) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte, Bool.and_false])]
    apply xorSumBool_congr; intro u _
    have h1 : (2 * n - ((2 * u : Nat) : Int)) % 2 = 0 := by omega
    have h2 : (2 * n - ((2 * u : Nat) : Int)) / 2 = n - (u : Int) := by omega
    simp only [h1, h2, ↓reduceIte, cartierBit, Bool.false_eq_true, cartier0]
  · simp only [↓reduceIte]
    rw [xorSumBool_odd_only D _ (fun k _ he => by
      have hodd : ¬ (2 * n + 1 - (k : Int)) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte, Bool.and_false])]
    apply xorSumBool_congr; intro u _
    have h1 : (2 * n + 1 - ((2 * u + 1 : Nat) : Int)) % 2 = 0 := by omega
    have h2 : (2 * n + 1 - ((2 * u + 1 : Nat) : Int)) / 2 = n - (u : Int) := by omega
    simp only [h1, h2, ↓reduceIte, cartierBit, cartier1]


private theorem polyAct_cancel_nonzero {d ν : Nat} {Q : Nat → Bool} (hQdeg : IsPolyDeg Q d)
    (hQnz : ∃ j, Q j = true) {F : LaurentF2} (hF : HasPoleBound F ν)
    (hzero : ∀ n : Int, polyAct d Q F n = false) :
    ∀ n : Int, F n = false := by
  obtain ⟨a, ha, ha_min⟩ := nat_find_least (fun j => Q j = true) hQnz
  have ha_le : a ≤ d := by
    refine Classical.byContradiction fun hgt => ?_
    have := hQdeg a (by omega); rw [this] at ha; nomatch ha
  intro n
  refine Classical.byContradiction fun hFn => ?_
  have hFn_true : F n = true := by
    cases h : F n
    · exact absurd h hFn
    · rfl
  have hge : -(ν : Int) ≤ n := by
    refine Classical.byContradiction fun hlt => ?_
    have := hF n (by omega); rw [this] at hFn_true; nomatch hFn_true
  -- Shift by `ν` to get a least index `k0 : Nat` with `F (k0 - ν) = true`:
  obtain ⟨k0, hk0, hk0_min⟩ := nat_find_least (fun k => F ((k : Int) - (ν : Int)) = true)
    ⟨(n + (ν : Int)).toNat, by
      have hidx : (((n + (ν : Int)).toNat : Nat) : Int) - (ν : Int) = n := by omega
      rw [hidx]; exact hFn_true⟩
  have hval := hzero ((a : Int) + ((k0 : Int) - (ν : Int)))
  unfold polyAct at hval
  rw [xorSumBool_single (d + 1) a _ (by omega) (fun j hj hne => by
    by_cases hlt : j < a
    · have hQj : Q j = false := by
        cases h : Q j
        · rfl
        · exact absurd h (ha_min j hlt)
      rw [hQj]; rfl
    · have hFj : F ((a : Int) + ((k0 : Int) - (ν : Int)) - (j : Int)) = false := by
        by_cases hbelow : (a : Int) + ((k0 : Int) - (ν : Int)) - (j : Int) < -(ν : Int)
        · exact hF _ hbelow
        · let k' : Nat := ((a : Int) + ((k0 : Int) - (ν : Int)) - (j : Int) + (ν : Int)).toNat
          have hk'lt : k' < k0 := by dsimp only [k']; omega
          have hk'eq : ((k' : Int) - (ν : Int)) = (a : Int) + ((k0 : Int) - (ν : Int)) - (j : Int) := by
            dsimp only [k']; omega
          cases h : F ((a : Int) + ((k0 : Int) - (ν : Int)) - (j : Int))
          · rfl
          · rw [← hk'eq] at h; exact absurd h (hk0_min k' hk'lt)
      rw [hFj]; simp)] at hval
  have hidx : (a : Int) + ((k0 : Int) - (ν : Int)) - (a : Int) = (k0 : Int) - (ν : Int) := by omega
  rw [hidx, ha, hk0] at hval
  nomatch hval

-- ============================================================================
-- Section 2: Ore normalization to nonzero leading term
-- ============================================================================


private theorem ore_nonzero_leading_zero_term (f : Nat → Bool) :
    SatisfiesOreEquationF2 f →
    ∃ (m : Nat) (P : Fin (m + 1) → Nat → Bool) (d : Nat),
      1 ≤ m ∧
      (∀ i, IsPolyDeg (P i) d) ∧
      (∃ n, P ⟨0, by omega⟩ n = true) ∧
      (∀ n, xorSumFin (fun i => fpsMul (P i) (fpsPow2 f i.val) n) = false) := by
  rintro ⟨m0, P0, d0, hm0, hdeg0, ⟨i_wit, n_wit, hP_wit⟩, hore0⟩
  -- Strong induction on the least nonzero index `i0`!
  have hstrong : ∀ (i0 : Nat),
      ∀ (m : Nat) (P : Fin (m + 1) → Nat → Bool) (d : Nat),
        1 ≤ m →
        (∀ i, IsPolyDeg (P i) d) →
        (∃ hi : i0 < m + 1, (∃ n, P ⟨i0, hi⟩ n = true) ∧ ∀ j : Fin (m + 1), j.val < i0 → ∀ n, P j n = false) →
        (∀ n, xorSumFin (fun i => fpsMul (P i) (fpsPow2 f i.val) n) = false) →
        ∃ (m' : Nat) (P' : Fin (m' + 1) → Nat → Bool) (d' : Nat),
          1 ≤ m' ∧
          (∀ i, IsPolyDeg (P' i) d') ∧
          (∃ n, P' ⟨0, by omega⟩ n = true) ∧
          (∀ n, xorSumFin (fun i => fpsMul (P' i) (fpsPow2 f i.val) n) = false) := by
    intro i0
    induction i0 with
    | zero =>
      rintro m P d hm hdeg ⟨_, hnz, _⟩ hore
      exact ⟨m, P, d, hm, hdeg, hnz, hore⟩
    | succ i0 ih =>
      rintro m P d hm hdeg ⟨hi0, hnz, hlow⟩ hore
      by_cases hm1 : m = 1
      · -- Edge case `m = 1, i0 + 1 = 1`: `P 0 = 0`, so `P 1 * f^2 = 0` in the integral domain `𝔽_2[[y]]` ⇒ `f = 0`!
        subst hm1
        have hi0_zero : i0 = 0 := by omega
        subst hi0_zero
        have hP0 : ∀ n, P ⟨0, by omega⟩ n = false := hlow ⟨0, by omega⟩ (by simp)
        have hf_zero : ∀ n, f n = false := by
          refine Classical.byContradiction fun hne => ?_
          have hfnz : ∃ n, f n = true := Classical.byContradiction fun hall =>
            hne (fun n => by
              cases h : f n
              · rfl
              · exact absurd ⟨n, h⟩ hall)
          have hf2nz : ∃ n, fpsPow2 f 1 n = true := fpsMul_ne_zero hfnz hfnz
          obtain ⟨k, hk⟩ := fpsMul_ne_zero hnz hf2nz
          have hk0 := hore k
          unfold xorSumFin at hk0
          simp only [xorSumBool, Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceDIte, Bool.false_xor] at hk0
          rw [fpsMul_congr (f2 := fpsZero) hP0 (fun _ => rfl), fpsMul_zero_left, Bool.false_xor] at hk0
          rw [hk] at hk0; nomatch hk0
        -- `f = 0` trivially satisfies `1 · f + 1 · f^2 = 0`!
        refine ⟨1, fun _ => fpsOne, 0, Nat.le_refl 1, fun _ => isPolyDeg_one 0, ⟨0, rfl⟩, fun n => ?_⟩
        unfold xorSumFin
        simp only [xorSumBool, Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceDIte, Bool.false_xor]
        rw [fpsMul_one_left, fpsMul_one_left]
        dsimp only [fpsPow2]
        rw [hf_zero n, fpsMul_congr (f2 := fpsZero) (g2 := fpsZero) hf_zero hf_zero, fpsMul_zero_left]; rfl
      · -- `m ≥ 2`: pick `b : Bool` such that `cartierBit b (P (i0 + 1)) ≠ 0`, and apply `cartierBit b`!
        have hm2 : 2 ≤ m := by omega
        have hb_ex : ∃ b : Bool, ∃ n, cartierBit b (P ⟨i0 + 1, hi0⟩) n = true := by
          refine Classical.byContradiction fun hno => ?_
          have h0 : ∀ n, cartierBit false (P ⟨i0 + 1, hi0⟩) n = false := fun n => by
            cases h : cartierBit false (P ⟨i0 + 1, hi0⟩) n
            · rfl
            · exact absurd ⟨false, n, h⟩ hno
          have h1 : ∀ n, cartierBit true (P ⟨i0 + 1, hi0⟩) n = false := fun n => by
            cases h : cartierBit true (P ⟨i0 + 1, hi0⟩) n
            · rfl
            · exact absurd ⟨true, n, h⟩ hno
          have hall := (cartierBit_zero_iff (P ⟨i0 + 1, hi0⟩)).mp ⟨h0, h1⟩
          obtain ⟨n, hn⟩ := hnz; rw [hall n] at hn; nomatch hn
        obtain ⟨b, hbnz⟩ := hb_ex
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        let P' : Fin (m' + 1) → Nat → Bool := fun j => cartierBit b (P ⟨j.val + 1, by omega⟩)
        apply ih m' P' d (by omega)
        · intro j; exact isPolyDeg_mono (isPolyDeg_cartierBit (hdeg _) b) (by omega)
        · refine ⟨by omega, hbnz, fun j hj n => ?_⟩
          dsimp only [P']; rw [cartierBit_eval]; exact hlow ⟨j.val + 1, by omega⟩ (by dsimp; omega) _
        · intro n
          have hc := hore (2 * n + if b then 1 else 0)
          unfold xorSumFin at hc ⊢
          -- Peel index `0` (`P 0 = 0`) from `xorSumBool (m' + 2)`:
          rw [xorSumBool_succ_left (m' + 1)] at hc
          have h0_zero : (if h : 0 < m' + 1 + 1 then fpsMul (P ⟨0, h⟩) (fpsPow2 f 0) (2 * n + if b then 1 else 0) else false) = false := by
            simp only [Nat.zero_lt_succ, ↓reduceDIte]
            rw [fpsMul_congr (f2 := fpsZero) (hlow ⟨0, by omega⟩ (by dsimp; omega)) (fun _ => rfl), fpsMul_zero_left]
          rw [h0_zero, Bool.false_xor] at hc
          rw [← hc]
          apply xorSumBool_congr; intro j hj
          have hj1 : j + 1 < m' + 1 + 1 := by omega
          simp only [hj, hj1, ↓reduceDIte]
          dsimp only [P', fpsPow2]
          rw [← cartierBit_eval b (fpsMul (P ⟨j + 1, hj1⟩) (fpsMul (fpsPow2 f j) (fpsPow2 f j))) n]
          have hcomm_fn : ∀ k, fpsMul (P ⟨j + 1, hj1⟩) (fpsMul (fpsPow2 f j) (fpsPow2 f j)) k =
              fpsMul (fpsMul (fpsPow2 f j) (fpsPow2 f j)) (P ⟨j + 1, hj1⟩) k := fun k => fpsMul_comm _ _ k
          rw [fpsMul_comm (cartierBit b (P ⟨j + 1, hj1⟩)), ← cartier_frobenius_power_series_algebra.2.2.2 b (fpsPow2 f j) (P ⟨j + 1, hj1⟩) n]
          rw [cartierBit_eval, cartierBit_eval]
          exact (hcomm_fn _).symm
  obtain ⟨i0, hi0_ex, hi0_min⟩ := nat_find_least (fun k => ∃ h : k < m0 + 1, ∃ n, P0 ⟨k, h⟩ n = true)
    ⟨i_wit.val, i_wit.isLt, n_wit, hP_wit⟩
  obtain ⟨hi0_lt, hnz0⟩ := hi0_ex
  exact hstrong i0 m0 P0 d0 hm0 hdeg0
    ⟨hi0_lt, hnz0, fun j hj n => by
      cases h : P0 j n
      · rfl
      · exact absurd ⟨j.isLt, n, h⟩ (hi0_min j.val hj)⟩
    hore0

-- ============================================================================
-- Section 3: Finite Cartier closure from a 2-Frobenius Ore equation
-- ============================================================================

-- Finite bijection between `Fin m → Fin (2 ^ B)` and `Fin (2 ^ (m * B))`

private def encodeTuple (B : Nat) : (m : Nat) → (Fin m → Fin (2 ^ B)) → Fin (2 ^ (m * B))
  | 0, _ => ⟨0, by simp⟩
  | m + 1, v =>
    let rest := encodeTuple B m (fun i => v ⟨i.val + 1, by omega⟩)
    let head := v ⟨0, by omega⟩
    ⟨head.val + 2 ^ B * rest.val, by
      have h1 := head.isLt
      have h2 := rest.isLt
      have hpow : 2 ^ ((m + 1) * B) = 2 ^ B * 2 ^ (m * B) := by
        rw [Nat.succ_mul, Nat.add_comm, Nat.pow_add]
      rw [hpow]
      have hmul : 2 ^ B * (rest.val + 1) ≤ 2 ^ B * 2 ^ (m * B) := Nat.mul_le_mul_left (2 ^ B) h2
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega⟩

private def decodeTuple (B : Nat) : (m : Nat) → Fin (2 ^ (m * B)) → Fin m → Fin (2 ^ B)
  | 0, _, i => nomatch i
  | m + 1, code, i =>
    if h : i.val = 0 then
      ⟨code.val % 2 ^ B, Nat.mod_lt _ (Nat.two_pow_pos B)⟩
    else
      decodeTuple B m ⟨code.val / 2 ^ B, by
        have hlt := code.isLt
        have hpow : 2 ^ ((m + 1) * B) = 2 ^ B * 2 ^ (m * B) := by
          rw [Nat.succ_mul, Nat.add_comm, Nat.pow_add]
        have hlt' : code.val < 2 ^ B * 2 ^ (m * B) := by omega
        exact Nat.div_lt_of_lt_mul hlt'⟩ ⟨i.val - 1, by omega⟩

private theorem decode_encodeTuple (B : Nat) :
    ∀ (m : Nat) (v : Fin m → Fin (2 ^ B)) (i : Fin m),
      decodeTuple B m (encodeTuple B m v) i = v i
  | 0, _, i => nomatch i
  | m + 1, v, i => by
    unfold decodeTuple encodeTuple
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      apply Fin.ext
      have hlt := (v ⟨0, by omega⟩).isLt
      have hmod : ((v ⟨0, by omega⟩).val + 2 ^ B * (encodeTuple B m (fun j => v ⟨j.val + 1, by omega⟩)).val) % 2 ^ B =
          (v ⟨0, by omega⟩).val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have h0eq : (⟨0, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
      dsimp only
      rw [hmod]
      exact congrArg (fun idx => (v idx).val) h0eq
    · simp only [h0, ↓reduceDIte]
      have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
      have hlt := (v ⟨0, by omega⟩).isLt
      have hdiv : ((v ⟨0, by omega⟩).val + 2 ^ B * (encodeTuple B m (fun j => v ⟨j.val + 1, by omega⟩)).val) / 2 ^ B =
          (encodeTuple B m (fun j => v ⟨j.val + 1, by omega⟩)).val := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have heq : (⟨((v ⟨0, by omega⟩).val + 2 ^ B * (encodeTuple B m (fun j => v ⟨j.val + 1, by omega⟩)).val) / 2 ^ B, by
          have hc := (encodeTuple B (m + 1) v).isLt
          have hpow : 2 ^ ((m + 1) * B) = 2 ^ B * 2 ^ (m * B) := by rw [Nat.succ_mul, Nat.add_comm, Nat.pow_add]
          have hc' : (encodeTuple B (m + 1) v).val < 2 ^ B * 2 ^ (m * B) := by omega
          exact Nat.div_lt_of_lt_mul hc'⟩ : Fin (2 ^ (m * B))) =
          encodeTuple B m (fun j => v ⟨j.val + 1, by omega⟩) := Fin.ext hdiv
      rw [heq, decode_encodeTuple B m]
      have hieq : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
      exact congrArg v hieq

-- Encode a degree-`≤ D` polynomial as `Fin (2 ^ (D + 1))`

private def encodePoly (D : Nat) (Q : Nat → Bool) : Fin (2 ^ (D + 1)) :=
  let rec go : (k : Nat) → Fin (2 ^ k)
    | 0 => ⟨0, by decide⟩
    | k + 1 =>
      let prev := go k
      ⟨prev.val + if Q k then 2 ^ k else 0, by
        have hp := prev.isLt
        rw [Nat.pow_succ]; cases Q k <;> simp <;> omega⟩
  go (D + 1)

private def decodePoly (D : Nat) (c : Fin (2 ^ (D + 1))) (n : Nat) : Bool :=
  if n ≤ D then c.val.testBit n else false

private theorem encodePoly_go_testBit (Q : Nat → Bool) :
    ∀ (k n : Nat), (encodePoly.go Q k).val.testBit n = if n < k then Q n else false
  | 0, n => by simp [encodePoly.go]
  | k + 1, n => by
    unfold encodePoly.go
    have hlt := (encodePoly.go Q k).isLt
    have hor : (encodePoly.go Q k).val + (if Q k then 2 ^ k else 0) =
        (encodePoly.go Q k).val ||| (if Q k then 2 ^ k else 0) := by
      cases Q k
      · simp
      · simp only [↓reduceIte]
        have h1 : (encodePoly.go Q k).val + 2 ^ k = (encodePoly.go Q k).val + 1 * 2 ^ k := by omega
        -- Use `Nat.testBit` extensionality via `Nat.bitwise`? Even simpler: `Nat.add_two_pow_eq_or` by `Nat.eq_of_testBit_eq`!
        have hsum : ∀ (a k : Nat), a < 2 ^ k → a + 2 ^ k = a ||| 2 ^ k := by
          intro a k; induction k generalizing a with
          | zero =>
            intro ha
            have ha0 : a = 0 := by omega
            subst ha0; rfl
          | succ k ih =>
            intro ha
            have ha' : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
            have h1 := ih (a / 2) ha'
            have hbit : ∀ b, (a + 2 ^ (k + 1)).testBit b = (a ||| 2 ^ (k + 1)).testBit b := by
              intro b
              cases b with
              | zero =>
                rw [Nat.testBit_zero, Nat.testBit_or, Nat.testBit_zero, Nat.testBit_two_pow]
                have h2 : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
                have h3 : (a + 2 ^ (k + 1)) % 2 = a % 2 := by omega
                simp [h3]
              | succ b' =>
                rw [Nat.testBit_succ, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_two_pow]
                have hdiv : (a + 2 ^ (k + 1)) / 2 = a / 2 + 2 ^ k := by
                  rw [Nat.pow_succ]; omega
                rw [hdiv, h1, Nat.testBit_or, Nat.testBit_two_pow]
                simp
            exact Nat.eq_of_testBit_eq hbit
        exact hsum _ k hlt
    show ((encodePoly.go Q k).val + if Q k then 2 ^ k else 0).testBit n = _
    rw [hor, Nat.testBit_or, encodePoly_go_testBit Q k n]
    cases hQk : Q k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.or_false]
      by_cases h1 : n < k
      · simp [h1, show n < k + 1 by omega]
      · by_cases h2 : n = k
        · subst h2; simp [hQk]
        · simp [h1, show ¬ n < k + 1 by omega]
    · simp only [↓reduceIte, Nat.testBit_two_pow]
      by_cases h1 : n < k
      · have hne : k ≠ n := by omega
        simp [h1, show n < k + 1 by omega, hne]
      · by_cases h2 : n = k
        · subst h2; simp [hQk]
        · have hne : k ≠ n := by omega
          simp [h1, show ¬ n < k + 1 by omega, hne]

private theorem decode_encodePoly {D : Nat} {Q : Nat → Bool} (hQ : IsPolyDeg Q D) (n : Nat) :
    decodePoly D (encodePoly D Q) n = Q n := by
  unfold decodePoly encodePoly
  rw [encodePoly_go_testBit]
  by_cases h : n ≤ D
  · simp [h, show n < D + 1 by omega]
  · simp [h, hQ n (by omega)]

private theorem isPolyDeg_decodePoly (D : Nat) (c : Fin (2 ^ (D + 1))) :
    IsPolyDeg (decodePoly D c) D := by
  intro n hn; unfold decodePoly; simp [show ¬ n ≤ D by omega]


private theorem christol_ore_implies_finite_cartier_closure (f : Nat → Bool) :
    SatisfiesOreEquationF2 f → HasFiniteCartierClosure f := by
  intro hore_in
  obtain ⟨m, P, d, hm, hPdeg, hP0nz, hore⟩ := ore_nonzero_leading_zero_term f hore_in
  -- Step 1: Factor `P 0 = y^ν * U(y)` with `U 0 = true` and define `H : LaurentF2` with `HasPoleBound H ν`
  obtain ⟨ν, hν, hν_min⟩ := nat_find_least (fun n => P ⟨0, by omega⟩ n = true) hP0nz
  let U : Nat → Bool := fun k => P ⟨0, by omega⟩ (k + ν)
  have hU0 : U 0 = true := by simpa [U] using hν
  let g : Nat → Bool := fpsMul (fpsInvUnit U) f
  let H : LaurentF2 := fun n => if 0 ≤ n + (ν : Int) then g (n + (ν : Int)).toNat else false
  have hH_pole : HasPoleBound H ν := fun n hn => by dsimp only [H]; simp [show ¬ 0 ≤ n + (ν : Int) by omega]
  -- Step 2: Prove `polyAct d (P 0) H = embedFPS f` identically on `ℤ`!
  have hP0H : ∀ n : Int, polyAct d (P ⟨0, by omega⟩) H n = embedFPS f n := by
    intro n
    have hν_le : ν ≤ d := by
      refine Classical.byContradiction fun hgt => ?_
      have := hPdeg ⟨0, by omega⟩ ν (by omega); rw [this] at hν; nomatch hν
    unfold polyAct
    have hsplit : d + 1 = ν + (d + 1 - ν) := by omega
    rw [hsplit, xorSumBool_add]
    have hz : xorSumBool ν (fun j => P ⟨0, by omega⟩ j && H (n - (j : Int))) = false := by
      rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j hj => by
        have hPj : P ⟨0, by omega⟩ j = false := by
          cases h : P ⟨0, by omega⟩ j
          · rfl
          · exact absurd h (hν_min j hj)
        rw [hPj]; rfl), xorSumBool_false]
    rw [hz, Bool.false_xor]
    have hUdeg : IsPolyDeg U (d - ν) := fun k hk => hPdeg ⟨0, by omega⟩ (k + ν) (by omega)
    have hshift : xorSumBool (d + 1 - ν) (fun k => P ⟨0, by omega⟩ (ν + k) && H (n - ((ν + k : Nat) : Int))) =
        polyAct (d - ν) U (embedFPS g) n := by
      unfold polyAct embedFPS
      have hlen : d + 1 - ν = d - ν + 1 := by omega
      rw [hlen]
      apply xorSumBool_congr; intro k _
      have h1 : ν + k = k + ν := by omega
      have h2 : n - ((k + ν : Nat) : Int) + (ν : Int) = n - (k : Int) := by omega
      dsimp only [U, H]; rw [h1, h2]
    rw [hshift, polyAct_embedFPS hUdeg g n]
    unfold embedFPS; split
    · dsimp only [g]; rw [← fpsMul_assoc, fpsMul_congr (fpsMul_invUnit U hU0) (fun _ => rfl), fpsMul_one_left]
    · rfl
  -- Step 3: Prove `polyAct (2^j * d) (fpsPow (P 0) (2^j)) (lPow2 H j) = embedFPS (fpsPow2 f j)` for all `j`!
  have hpow_bridge : ∀ j : Nat, ∀ n : Int,
      polyAct (2 ^ j * d) (fpsPow (P ⟨0, by omega⟩) (2 ^ j)) (lPow2 H j) n =
      embedFPS (fpsPow2 f j) n := by
    intro j; induction j with
    | zero =>
      intro n
      have h1 : ∀ k, fpsPow (P ⟨0, by omega⟩) 1 k = P ⟨0, by omega⟩ k := fun k => fpsMul_one_right _ k
      dsimp only [lPow2, fpsPow2]
      rw [Nat.pow_zero, Nat.one_mul]
      exact (polyAct_congr (fun k _ => h1 k) (fun _ => rfl) n).trans (hP0H n)
    | succ j ih =>
      intro n
      have hpow_sq : ∀ k, fpsPow (P ⟨0, by omega⟩) (2 ^ (j + 1)) k =
          fpsScaleSq (fpsPow (P ⟨0, by omega⟩) (2 ^ j)) k := by
        intro k
        have hadd : ∀ (a b : Nat) (q : Nat → Bool) (x : Nat),
            fpsPow q (a + b) x = fpsMul (fpsPow q a) (fpsPow q b) x := by
          intro a; induction a with
          | zero => intro b q x; simp [fpsPow, fpsMul_one_left]
          | succ a iha =>
            intro b q x
            rw [Nat.succ_add, fpsPow, fpsPow, fpsMul_congr (fun _ => rfl) (iha b q), ← fpsMul_assoc]
        have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
        rw [h2, hadd, cartier_frobenius_power_series_algebra.2.1]
      have hdeg_eq : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      dsimp only [lPow2, fpsPow2]
      rw [hdeg_eq, polyAct_congr (fun k _ => hpow_sq k) (fun _ => rfl)]
      rw [← lScaleSq_polyAct (2 ^ j * d) (fpsPow (P ⟨0, by omega⟩) (2 ^ j)) (lPow2 H j) n]
      have hlsq : lScaleSq (polyAct (2 ^ j * d) (fpsPow (P ⟨0, by omega⟩) (2 ^ j)) (lPow2 H j)) n =
          lScaleSq (embedFPS (fpsPow2 f j)) n := by
        unfold lScaleSq; split
        · exact ih (n / 2)
        · rfl
      rw [hlsq, lScaleSq_embedFPS]
      unfold embedFPS; split
      · exact (cartier_frobenius_power_series_algebra.2.1 (fpsPow2 f j) n.toNat).symm
      · rfl
  -- Step 4: Define `B j := P_0^{2^j - 2} * P_j` for `1 ≤ j ≤ m`, and degree bound `D := 2^m * d`
  let B : (j : Fin m) → Nat → Bool := fun j =>
    fpsMul (fpsPow (P ⟨0, by omega⟩) (2 ^ (j.val + 1) - 2)) (P ⟨j.val + 1, by omega⟩)
  let D : Nat := 2 ^ m * d
  have hP0_D : IsPolyDeg (P ⟨0, by omega⟩) D :=
    isPolyDeg_mono (hPdeg ⟨0, by omega⟩) (by
      have h1 : 1 ≤ 2 ^ m := Nat.two_pow_pos m
      calc d = 1 * d := (Nat.one_mul d).symm
        _ ≤ 2 ^ m * d := Nat.mul_le_mul_right d h1)
  have hB_deg : ∀ j : Fin m, IsPolyDeg (B j) D := by
    intro j
    have h1 := isPolyDeg_mul (isPolyDeg_pow (hPdeg ⟨0, by omega⟩) (2 ^ (j.val + 1) - 2)) (hPdeg ⟨j.val + 1, by omega⟩)
    apply isPolyDeg_mono h1
    have hpow_le : 2 ^ (j.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hge2 : 2 ≤ 2 ^ (j.val + 1) := by
      have : 1 ≤ 2 ^ j.val := Nat.two_pow_pos j.val
      rw [Nat.pow_succ]; omega
    calc (2 ^ (j.val + 1) - 2) * d + d = (2 ^ (j.val + 1) - 1) * d := by
          rw [show (2 ^ (j.val + 1) - 1) = (2 ^ (j.val + 1) - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ m * d := Nat.mul_le_mul_right d (by omega)
  -- Step 5: Prove `H = ∑_{j=0}^{m-1} B_j · H^{2^{j+1}}` identically on `ℤ` by cancelling `P_0^2 ≠ 0`!
  let rhsH : LaurentF2 := fun n => xorSumBool m (fun j =>
    if h : j < m then polyAct D (B ⟨j, h⟩) (lPow2 H (j + 1)) n else false)
  have hH_eq : ∀ n : Int, H n = rhsH n := by
    have hdiff_zero : ∀ n : Int, lAdd H rhsH n = false := by
      apply polyAct_cancel_nonzero (d := 2 * d) (ν := 2 ^ m * ν)
        (Q := fpsMul (P ⟨0, by omega⟩) (P ⟨0, by omega⟩))
        (isPolyDeg_mono (isPolyDeg_mul (hPdeg ⟨0, by omega⟩) (hPdeg ⟨0, by omega⟩)) (by omega))
        (fpsMul_ne_zero hP0nz hP0nz)
      · -- Pole bound for `lAdd H rhsH`: `2^m * ν`
        intro n hn
        unfold lAdd
        have h1 : H n = false := hH_pole n (by
          have : 1 ≤ 2 ^ m := Nat.two_pow_pos m
          have : ν ≤ 2 ^ m * ν := by calc ν = 1 * ν := (Nat.one_mul ν).symm
            _ ≤ 2 ^ m * ν := Nat.mul_le_mul_right ν this
          omega)
        have h2 : rhsH n = false := by
          dsimp only [rhsH]
          rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j hj => by
            simp only [hj, ↓reduceDIte]
            apply polyAct_hasPoleBound (B ⟨j, hj⟩) (lPow2_hasPoleBound hH_pole (j + 1))
            have hple : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            have : 2 ^ (j + 1) * ν ≤ 2 ^ m * ν := Nat.mul_le_mul_right ν hple
            omega), xorSumBool_false]
        rw [h1, h2]; rfl
      · -- `polyAct (2*d) (P_0 * P_0) (lAdd H rhsH) = 0` follows directly from the Ore equation `hore`!
        intro n
        rw [polyAct_add_right]
        have hL : polyAct (2 * d) (fpsMul (P ⟨0, by omega⟩) (P ⟨0, by omega⟩)) H n =
            embedFPS (fpsMul (P ⟨0, by omega⟩) (fpsPow2 f 0)) n := by
          rw [show 2 * d = d + d by omega, ← polyAct_assoc (hPdeg ⟨0, by omega⟩) (hPdeg ⟨0, by omega⟩)]
          rw [polyAct_congr (fun _ _ => rfl) hP0H, polyAct_embedFPS (hPdeg ⟨0, by omega⟩) f]; rfl
        have hR : polyAct (2 * d) (fpsMul (P ⟨0, by omega⟩) (P ⟨0, by omega⟩)) rhsH n =
            xorSumBool m (fun j => if h : j < m then
              embedFPS (fpsMul (P ⟨j + 1, by omega⟩) (fpsPow2 f (j + 1))) n else false) := by
          dsimp only [rhsH]
          rw [polyAct_xorSumBool_right]
          apply xorSumBool_congr; intro j hj
          simp only [hj, ↓reduceDIte]
          have hP0sq : IsPolyDeg (fpsMul (P ⟨0, by omega⟩) (P ⟨0, by omega⟩)) (2 * d) :=
            isPolyDeg_mono (isPolyDeg_mul (hPdeg ⟨0, by omega⟩) (hPdeg ⟨0, by omega⟩)) (by omega)
          rw [polyAct_assoc hP0sq (hB_deg ⟨j, hj⟩)]
          have hmul_eq : ∀ k, fpsMul (fpsMul (P ⟨0, by omega⟩) (P ⟨0, by omega⟩)) (B ⟨j, hj⟩) k =
              fpsMul (P ⟨j + 1, by omega⟩) (fpsPow (P ⟨0, by omega⟩) (2 ^ (j + 1))) k := by
            intro k
            dsimp only [B]
            have hpow2 : ∀ (q : Nat → Bool) (a : Nat) (x : Nat),
                fpsMul (fpsMul q q) (fpsPow q a) x = fpsPow q (a + 2) x := fun q a x => by
              rw [fpsMul_assoc]; rfl
            have hge2 : 2 ≤ 2 ^ (j + 1) := by
              have := Nat.two_pow_pos j; rw [Nat.pow_succ]; omega
            rw [fpsMul_congr (fun _ => rfl) (fpsMul_comm (fpsPow (P ⟨0, by omega⟩) (2 ^ (j + 1) - 2)) (P ⟨j + 1, by omega⟩)),
                fpsMul_comm (fpsMul (P ⟨0, by omega⟩) (P ⟨0, by omega⟩)),
                fpsMul_assoc,
                fpsMul_congr (fun _ => rfl) (fun x => by
                  rw [fpsMul_comm (fpsPow _ _), hpow2, show 2 ^ (j + 1) - 2 + 2 = 2 ^ (j + 1) by omega])]
          rw [polyAct_congr (fun k _ => hmul_eq k) (fun _ => rfl)]
          have hdeg_rhs : d + 2 ^ (j + 1) * d ≤ 2 * d + D := by
            have : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            have : 2 ^ (j + 1) * d ≤ 2 ^ m * d := Nat.mul_le_mul_right d this
            dsimp only [D]; omega
          rw [← polyAct_eq_of_deg (isPolyDeg_mul (hPdeg ⟨j + 1, by omega⟩) (isPolyDeg_pow (hPdeg ⟨0, by omega⟩) (2 ^ (j + 1)))) hdeg_rhs,
              ← polyAct_assoc (hPdeg ⟨j + 1, by omega⟩) (isPolyDeg_pow (hPdeg ⟨0, by omega⟩) (2 ^ (j + 1))),
              polyAct_congr (fun _ _ => rfl) (hpow_bridge (j + 1)),
              polyAct_embedFPS (hPdeg ⟨j + 1, by omega⟩)]
        rw [hL, hR]
        by_cases hn : 0 ≤ n
        · have hor := hore n.toNat
          unfold xorSumFin at hor
          rw [xorSumBool_succ_left m] at hor
          simp only [Nat.zero_lt_succ, ↓reduceDIte] at hor
          rw [← hor]
          unfold embedFPS; simp only [hn, ↓reduceIte]
          congr 1
          apply xorSumBool_congr; intro j hj
          have hj1 : j + 1 < m + 1 := by omega
          simp only [hj, hj1, ↓reduceDIte]
        · unfold embedFPS; simp only [hn, ↓reduceIte, Bool.false_xor]
          rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j hj => by simp [hj]), xorSumBool_false]
    intro n
    have hd := hdiff_zero n
    unfold lAdd at hd
    cases h1 : H n <;> cases h2 : rhsH n <;> simp [h1, h2] at hd ⊢
  -- Step 6: Build the finite Cartier automaton on `2^(m * (D + 1))` tuple encodings (representing at most `2^(m * (D + 1))` series).
  have hsize_pos : 0 < 2 ^ (m * (D + 1)) := Nat.two_pow_pos _
  let q : Nat := 2 ^ (m * (D + 1)) - 1
  have hq : q + 1 = 2 ^ (m * (D + 1)) := by omega
  let decodeState (s : Fin (q + 1)) (i : Fin m) : Nat → Bool :=
    decodePoly D (decodeTuple (D + 1) m ⟨s.val, by omega⟩ i)
  let evalW (Q : Fin m → Nat → Bool) : LaurentF2 :=
    fun n => xorSumBool m (fun i => if h : i < m then polyAct D (Q ⟨i, h⟩) (lPow2 H i) n else false)
  let stepW (b : Bool) (Q : Fin m → Nat → Bool) (i : Fin m) : Nat → Bool :=
    if h : i.val + 1 < m then
      cartierBit b (fpsAdd (Q ⟨i.val + 1, h⟩) (fpsMul (Q ⟨0, by omega⟩) (B i)))
    else
      cartierBit b (fpsMul (Q ⟨0, by omega⟩) (B i))
  have hstep_deg : ∀ b Q, (∀ i, IsPolyDeg (Q i) D) → ∀ i, IsPolyDeg (stepW b Q i) D := by
    intro b Q hQ i
    dsimp only [stepW]
    split
    · exact isPolyDeg_mono (isPolyDeg_cartierBit (d := 2 * D)
        (isPolyDeg_add (isPolyDeg_mono (hQ _) (by omega))
          (isPolyDeg_mono (isPolyDeg_mul (hQ _) (hB_deg i)) (by omega))) b) (by omega)
    · exact isPolyDeg_mono (isPolyDeg_cartierBit (d := 2 * D)
        (isPolyDeg_mono (isPolyDeg_mul (hQ _) (hB_deg i)) (by omega)) b) (by omega)
  -- Core Laurent Cartier transition identity: `cartierBitZ b (evalW Q) = evalW (stepW b Q)`!
  have hstep_eq : ∀ b Q, (∀ i, IsPolyDeg (Q i) D) → ∀ n : Int,
      cartierBitZ b (evalW Q) n = evalW (stepW b Q) n := by
    intro b Q hQ n
    dsimp only [evalW, cartierBitZ]
    have hm1 : m = (m - 1) + 1 := by omega
    conv => lhs; rw [xorSumBool_congr_len hm1, xorSumBool_succ_left (m - 1)]
    simp only [show 0 < m by omega, ↓reduceDIte]
    -- Rewrite `polyAct D (Q 0) H` using `H = rhsH`!
    have h0_rew : polyAct D (Q ⟨0, by omega⟩) (lPow2 H 0) (2 * n + if b then 1 else 0) =
        xorSumBool m (fun j => if hj : j < m then
          polyAct D (cartierBit b (fpsMul (Q ⟨0, by omega⟩) (B ⟨j, hj⟩))) (lPow2 H j) n else false) := by
      dsimp only [lPow2]
      rw [polyAct_congr (fun _ _ => rfl) hH_eq]
      dsimp only [rhsH]
      rw [polyAct_xorSumBool_right]
      apply xorSumBool_congr; intro j hj
      simp only [hj, ↓reduceDIte]
      rw [polyAct_assoc (hQ ⟨0, by omega⟩) (hB_deg ⟨j, hj⟩)]
      rw [polyAct_eq_of_deg (isPolyDeg_mul (hQ ⟨0, by omega⟩) (hB_deg ⟨j, hj⟩)) (show D + D ≤ 2 * D + 1 by omega)]
      exact cartierBitZ_polyAct_scaleSq' b D (fpsMul (Q ⟨0, by omega⟩) (B ⟨j, hj⟩)) (lPow2 H j) n
    rw [h0_rew]
    -- Rewrite the `j + 1` tail using `cartierBitZ_polyAct_scaleSq'`!
    have htail_rew : xorSumBool (m - 1) (fun j => if h : j + 1 < m then
        polyAct D (Q ⟨j + 1, h⟩) (lPow2 H (j + 1)) (2 * n + if b then 1 else 0) else false) =
        xorSumBool m (fun j => if h : j + 1 < m then
          polyAct D (cartierBit b (Q ⟨j + 1, h⟩)) (lPow2 H j) n else false) := by
      rw [xorSumBool_congr_len hm1, xorSumBool]
      simp only [show ¬ ((m - 1) + 1 < m) by omega, ↓reduceDIte, Bool.xor_false]
      apply xorSumBool_congr; intro j hj
      have hj1 : j + 1 < m := by omega
      simp only [hj1, ↓reduceDIte]
      rw [polyAct_eq_of_deg (hQ ⟨j + 1, hj1⟩) (show D ≤ 2 * D + 1 by omega)]
      exact cartierBitZ_polyAct_scaleSq' b D (Q ⟨j + 1, hj1⟩) (lPow2 H j) n
    rw [htail_rew, ← xorSumBool_xor]
    apply xorSumBool_congr; intro j hj
    simp only [hj, ↓reduceDIte]
    dsimp only [stepW]
    by_cases hlt : j + 1 < m
    · simp only [hlt, ↓reduceDIte]
      rw [polyAct_congr (Q2 := fpsAdd (cartierBit b (Q ⟨j + 1, hlt⟩)) (cartierBit b (fpsMul (Q ⟨0, by omega⟩) (B ⟨j, hj⟩))))
          (fun k _ => cartierBit_fpsAdd b _ _ k) (fun _ => rfl),
          polyAct_add_left, Bool.xor_comm]
    · simp only [hlt, ↓reduceDIte, Bool.xor_false]
  -- Assemble `HasFiniteCartierClosure f`:
  let initTuple : Fin m → Fin (2 ^ (D + 1)) := fun i =>
    if i.val = 0 then encodePoly D (P ⟨0, by omega⟩) else encodePoly D fpsZero
  let initState : Fin (q + 1) := ⟨(encodeTuple (D + 1) m initTuple).val, by
    have := (encodeTuple (D + 1) m initTuple).isLt; omega⟩
  let G : Fin (q + 1) → (Nat → Bool) := fun s => restrictFPS (evalW (decodeState s))
  let tr : Fin (q + 1) → Bool → Fin (q + 1) := fun s b =>
    let nextQ := stepW b (decodeState s)
    let nextCode := encodeTuple (D + 1) m (fun i => encodePoly D (nextQ i))
    ⟨nextCode.val, by have := nextCode.isLt; omega⟩
  refine ⟨q, initState, G, tr, ?_, ?_⟩
  · intro n
    dsimp only [G, restrictFPS, evalW]
    rw [xorSumBool_single m 0 _ (by omega) (fun j hj hne => by
      simp only [hj, ↓reduceDIte]
      have hdec : ∀ k, decodeState initState ⟨j, hj⟩ k = false := fun k => by
        dsimp only [decodeState, initState]
        rw [decode_encodeTuple (D + 1) m initTuple ⟨j, hj⟩]
        dsimp only [initTuple]; simp only [hne, ↓reduceIte]
        exact decode_encodePoly (isPolyDeg_zero D) k
      rw [polyAct_congr (fun k _ => hdec k) (fun _ => rfl)]
      unfold polyAct; simp [xorSumBool_false])]
    simp only [show 0 < m by omega, ↓reduceDIte, lPow2]
    have hdec0 : ∀ k, decodeState initState ⟨0, by omega⟩ k = P ⟨0, by omega⟩ k := fun k => by
      dsimp only [decodeState, initState]
      rw [decode_encodeTuple (D + 1) m initTuple ⟨0, by omega⟩]
      dsimp only [initTuple]; simp only [↓reduceIte]
      exact decode_encodePoly hP0_D k
    rw [polyAct_congr (fun k _ => hdec0 k) (fun _ => rfl)]
    rw [← polyAct_eq_of_deg (hPdeg ⟨0, by omega⟩) (by
      have h1 : 1 ≤ 2 ^ m := Nat.two_pow_pos m
      calc d = 1 * d := (Nat.one_mul d).symm
        _ ≤ 2 ^ m * d := Nat.mul_le_mul_right d h1)]
    rw [hP0H (n : Int)]
    unfold embedFPS; simp
  · intro s b n
    -- `cartierBit b (restrictFPS F) n = cartierBitZ b F (n : Int)` is exact!
    have hcomm : cartierBit b (G s) n = cartierBitZ b (evalW (decodeState s)) (n : Int) := by
      unfold G restrictFPS cartierBit cartierBitZ cartier0 cartier1
      cases b <;> simp
    rw [hcomm, hstep_eq b (decodeState s) (fun i => isPolyDeg_decodePoly D _) (n : Int)]
    dsimp only [G, restrictFPS, evalW]
    apply xorSumBool_congr; intro i hi
    simp only [hi, ↓reduceDIte]
    apply polyAct_congr (fun k _ => ?_) (fun _ => rfl)
    symm
    dsimp only [decodeState, tr]
    rw [decode_encodeTuple (D + 1) m _ ⟨i, hi⟩]
    exact decode_encodePoly (hstep_deg b (decodeState s) (fun j => isPolyDeg_decodePoly D _) ⟨i, hi⟩) k

-- ============================================================================
-- Section 4: Fraction-free elimination from algebraic to Ore relations
-- ============================================================================


private theorem exists_nontrivial_poly_dep :
    ∀ (r : Nat) (v : Fin (r + 1) → Fin r → (Nat → Bool)) (B : Nat),
      (∀ i j, IsPolyDeg (v i j) B) →
      ∃ (c : Fin (r + 1) → (Nat → Bool)) (Dc : Nat),
        (∀ i, IsPolyDeg (c i) Dc) ∧
        (∃ i n, c i n = true) ∧
        (∀ j : Fin r, ∀ n, xorSumFin (fun i => fpsMul (c i) (v i j) n) = false) := by
  intro r; induction r with
  | zero =>
    intro v _ _
    refine ⟨fun _ => fpsOne, 0, fun _ => isPolyDeg_one 0, ⟨⟨0, by decide⟩, 0, rfl⟩, fun j => nomatch j⟩
  | succ r ih =>
    intro v B hdeg
    let last : Fin (r + 1) := ⟨r, by omega⟩
    by_cases hall_zero : ∀ i : Fin (r + 2), ∀ n, v i last n = false
    · -- All last coordinates vanish: apply IH to the first `r + 1` vectors on the first `r` coordinates!
      let v' : Fin (r + 1) → Fin r → (Nat → Bool) := fun i j => v ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      obtain ⟨c', Dc, hcdeg, ⟨i1, n1, hcnz⟩, hcrel⟩ := ih v' B (fun i j => hdeg _ _)
      let c : Fin (r + 2) → (Nat → Bool) := fun i =>
        if h : i.val < r + 1 then c' ⟨i.val, h⟩ else fpsZero
      refine ⟨c, Dc, fun i => ?_, ⟨⟨i1.val, by omega⟩, n1, by dsimp only [c]; simp [i1.isLt, hcnz]⟩, fun j n => ?_⟩
      · dsimp only [c]
        split
        · exact hcdeg _
        · exact isPolyDeg_zero Dc
      · by_cases hj : j.val < r
        · have h := hcrel ⟨j.val, hj⟩ n
          unfold xorSumFin at h ⊢
          rw [xorSumBool]
          have hlast : (if h' : r + 1 < r + 2 then fpsMul (c ⟨r + 1, h'⟩) (v ⟨r + 1, h'⟩ j) n else false) = false := by
            simp only [Nat.lt_succ_self, ↓reduceDIte]; dsimp only [c]; simp [fpsMul_zero_left]
          rw [hlast, Bool.xor_false, ← h]
          apply xorSumBool_congr; intro i hi
          have hi2 : i < r + 2 := by omega
          simp only [hi, hi2, ↓reduceDIte]
          dsimp only [c, v']; simp only [hi, ↓reduceDIte]
        · have hjeq : j = last := Fin.ext (by dsimp only [last]; omega)
          subst hjeq
          unfold xorSumFin
          rw [xorSumBool_congr _ (h2 := fun _ => false) (fun i hi => by
            simp only [hi, ↓reduceDIte]
            rw [fpsMul_congr (g2 := fpsZero) (fun _ => rfl) (hall_zero ⟨i, hi⟩), fpsMul_zero_right]), xorSumBool_false]
    · -- Some `i0 : Fin (r + 2)` has `p := v i0 last ≠ 0`: fraction-free Gaussian elimination!
      have hex_p : ∃ i0 : Fin (r + 2), ∃ n, v i0 last n = true :=
        Classical.byContradiction fun hno => hall_zero (fun i n => by
          cases h : v i last n
          · rfl
          · exact absurd ⟨i, n, h⟩ hno)
      obtain ⟨i0, hpnz⟩ := hex_p
      let p : Nat → Bool := v i0 last
      -- Index the `r + 1` vectors `i ≠ i0` via `skipIdx`:
      let skipIdx (k : Fin (r + 1)) : Fin (r + 2) :=
        if k.val < i0.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
      let w : Fin (r + 1) → Fin r → (Nat → Bool) := fun k j =>
        fpsAdd (fpsMul p (v (skipIdx k) ⟨j.val, by omega⟩))
               (fpsMul (v (skipIdx k) last) (v i0 ⟨j.val, by omega⟩))
      have hw_deg : ∀ k j, IsPolyDeg (w k j) (2 * B) := fun k j =>
        isPolyDeg_add (isPolyDeg_mono (isPolyDeg_mul (hdeg i0 last) (hdeg _ _)) (by omega))
                      (isPolyDeg_mono (isPolyDeg_mul (hdeg _ last) (hdeg _ _)) (by omega))
      obtain ⟨dvec, Dd, hddeg, ⟨k1, n1, hdnz⟩, hdrel⟩ := ih w (2 * B) hw_deg
      -- Define `c`: `c (skipIdx k) = p * d_k`, `c i0 = ∑_k d_k * v (skipIdx k) last`!
      let c0 : Nat → Bool := fun n => xorSumFin (fun k : Fin (r + 1) => fpsMul (dvec k) (v (skipIdx k) last) n)
      have hc0_deg : IsPolyDeg c0 (Dd + B) := fun n hn => by
        dsimp only [c0]; unfold xorSumFin
        rw [xorSumBool_congr _ (h2 := fun _ => false) (fun k hk => by
          simp only [hk, ↓reduceDIte]
          exact isPolyDeg_mul (hddeg _) (hdeg _ _) n hn), xorSumBool_false]
      let c : Fin (r + 2) → (Nat → Bool) := fun i =>
        if hlt : i.val < i0.val then fpsMul p (dvec ⟨i.val, by omega⟩)
        else if hgt : i0.val < i.val then fpsMul p (dvec ⟨i.val - 1, by omega⟩)
        else c0
      have hc_skip : ∀ k : Fin (r + 1), ∀ n, c (skipIdx k) n = fpsMul p (dvec k) n := by
        intro k n; dsimp only [c, skipIdx]
        by_cases hlt : k.val < i0.val
        · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        · simp only [hlt, ↓reduceIte]
          have hgt : i0.val < k.val + 1 := by omega
          have hnot : ¬ k.val + 1 < i0.val := by omega
          simp only [hnot, hgt, ↓reduceDIte, Nat.add_sub_cancel]
      have hc_i0 : ∀ n, c i0 n = c0 n := by
        intro n; dsimp only [c]
        simp only [show ¬ i0.val < i0.val by omega, ↓reduceDIte]
      -- Sum splitting lemma: `∑_{i : Fin (r+2)} g i = g i0 ⊕ ∑_{k : Fin (r+1)} g (skipIdx k)`!
      have hsum_split : ∀ (g : Fin (r + 2) → Bool),
          xorSumFin g = xor (g i0) (xorSumFin (fun k : Fin (r + 1) => g (skipIdx k))) := by
        intro g
        unfold xorSumFin
        have hlen1 : r + 2 = i0.val + (1 + (r + 1 - i0.val)) := by omega
        have hlen2 : r + 1 = i0.val + (r + 1 - i0.val) := by omega
        conv => lhs; rw [xorSumBool_congr_len hlen1, xorSumBool_add, xorSumBool_add]
        conv => rhs; rw [xorSumBool_congr_len hlen2, xorSumBool_add]
        have hmid : xorSumBool 1 (fun j => if h : i0.val + j < r + 2 then g ⟨i0.val + j, h⟩ else false) = g i0 := by
          simp only [xorSumBool, Nat.add_zero, i0.isLt, ↓reduceDIte, Bool.false_xor]
        have hleft : xorSumBool i0.val (fun i => if h : i < r + 2 then g ⟨i, h⟩ else false) =
            xorSumBool i0.val (fun k => if h : k < r + 1 then g (skipIdx ⟨k, h⟩) else false) := by
          apply xorSumBool_congr; intro k hk
          have hk1 : k < r + 1 := by omega
          have hk2 : k < r + 2 := by omega
          simp only [hk1, hk2, ↓reduceDIte]; dsimp only [skipIdx]; simp [hk]
        have hright : xorSumBool (r + 1 - i0.val) (fun j => if h : i0.val + (1 + j) < r + 2 then g ⟨i0.val + (1 + j), h⟩ else false) =
            xorSumBool (r + 1 - i0.val) (fun j => if h : i0.val + j < r + 1 then g (skipIdx ⟨i0.val + j, h⟩) else false) := by
          apply xorSumBool_congr; intro j hj
          have h1 : i0.val + (1 + j) < r + 2 := by omega
          have h2 : i0.val + j < r + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]; dsimp only [skipIdx]
          simp only [show ¬ i0.val + j < i0.val by omega, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp; omega
        rw [hmid, hleft, hright]
        cases g i0 <;>
          cases xorSumBool i0.val (fun k => if h : k < r + 1 then g (skipIdx ⟨k, h⟩) else false) <;>
          cases xorSumBool (r + 1 - i0.val) (fun j => if h : i0.val + j < r + 1 then g (skipIdx ⟨i0.val + j, h⟩) else false) <;> rfl
      -- Helper: `fpsMul (fun z => xorSumFin (fun k => f k z)) q n = xorSumFin (fun k => fpsMul (f k) q n)`
      have hmul_xorsum : ∀ (m : Nat) (F : Fin m → Nat → Bool) (q : Nat → Bool) (n : Nat),
          fpsMul (fun z => xorSumFin (fun k => F k z)) q n =
          xorSumFin (fun k => fpsMul (F k) q n) := by
        intro m F q n
        unfold xorSumFin fpsMul
        rw [xorSumBool_congr (len := n + 1) (h2 := fun j => xorSumBool m (fun k => if hk : k < m then F ⟨k, hk⟩ j && q (n - j) else false))
          (fun j _ => by
            rw [← xorSumBool_and_right]
            apply xorSumBool_congr; intro k hk; simp [hk])]
        rw [xorSumBool_swap]
        apply xorSumBool_congr; intro k hk; simp [hk]
      refine ⟨c, Dd + B, fun i => ?_, ?_, fun j n => ?_⟩
      · dsimp only [c]
        split
        · exact isPolyDeg_mono (isPolyDeg_mul (hdeg i0 last) (hddeg _)) (by omega)
        · split
          · exact isPolyDeg_mono (isPolyDeg_mul (hdeg i0 last) (hddeg _)) (by omega)
          · exact hc0_deg
      · obtain ⟨n0, hn0⟩ := fpsMul_ne_zero hpnz ⟨n1, hdnz⟩
        exact ⟨skipIdx k1, n0, by rw [hc_skip k1 n0]; exact hn0⟩
      · rw [hsum_split]
        rw [fpsMul_congr hc_i0 (fun _ => rfl)]
        dsimp only [c0]
        rw [hmul_xorsum]
        have hskip_sum : xorSumFin (fun k : Fin (r + 1) => fpsMul (c (skipIdx k)) (v (skipIdx k) j) n) =
            xorSumFin (fun k : Fin (r + 1) => fpsMul (dvec k) (fpsMul p (v (skipIdx k) j)) n) := by
          unfold xorSumFin; apply xorSumBool_congr; intro k hk
          simp only [hk, ↓reduceDIte]
          rw [fpsMul_congr (hc_skip ⟨k, hk⟩) (fun _ => rfl),
              fpsMul_congr (fpsMul_comm p (dvec ⟨k, hk⟩)) (fun _ => rfl), fpsMul_assoc]
        rw [hskip_sum]
        by_cases hj : j.val < r
        · have hrel := hdrel ⟨j.val, hj⟩ n
          rw [← hrel]
          unfold xorSumFin
          rw [← xorSumBool_xor]
          apply xorSumBool_congr; intro k hk
          simp only [hk, ↓reduceDIte]
          dsimp only [w]
          rw [fpsMul_add_right, fpsMul_assoc, Bool.xor_comm]
        · have hjeq : j = last := Fin.ext (by dsimp only [last]; omega)
          subst hjeq
          unfold xorSumFin
          rw [← xorSumBool_xor]
          rw [xorSumBool_congr _ (h2 := fun _ => false) (fun k hk => by
            simp only [hk, ↓reduceDIte]
            rw [fpsMul_assoc, fpsMul_congr (fun _ => rfl) (fpsMul_comm (v (skipIdx ⟨k, hk⟩) last) p), Bool.xor_self]), xorSumBool_false]


private theorem algebraic_poly_implies_ore_equation (f : Nat → Bool) :
    IsAlgebraicOverF2 f → SatisfiesOreEquationF2 f := by
  rintro ⟨r, A, d, hr, hAdeg, hAr_nz, halg⟩
  let Ar : Nat → Bool := A ⟨r, by omega⟩
  -- Step 1: Extract `Ar * f^r = ∑_{k=0}^{r-1} A_k * f^k` from `halg`
  have hAr_fr : ∀ n, fpsMul Ar (fpsPow f r) n =
      xorSumFin (fun k : Fin r => fpsMul (A ⟨k.val, by omega⟩) (fpsPow f k.val) n) := by
    intro n
    have h := halg n
    unfold xorSumFin at h ⊢
    rw [xorSumBool] at h
    simp only [Nat.lt_succ_self, ↓reduceDIte] at h
    have heq : xorSumBool r (fun i => if hi : i < r + 1 then fpsMul (A ⟨i, hi⟩) (fpsPow f i) n else false) =
        xorSumBool r (fun i => if hi : i < r then fpsMul (A ⟨i, by omega⟩) (fpsPow f i) n else false) := by
      apply xorSumBool_congr; intro i hi; simp [hi, show i < r + 1 by omega]
    rw [heq] at h
    cases h1 : fpsMul Ar (fpsPow f r) n <;>
      cases h2 : xorSumBool r (fun i => if hi : i < r then fpsMul (A ⟨i, by omega⟩) (fpsPow f i) n else false) <;>
      simp [Ar, h1, h2] at h ⊢
  -- Step 2: By induction on `t`, reduce `Ar^t * f^t` to a degree-`< r` polynomial in `f`!
  have hred : ∀ t : Nat, ∃ (v : Fin r → (Nat → Bool)),
      (∀ j, IsPolyDeg (v j) (t * d)) ∧
      (∀ n, fpsMul (fpsPow Ar t) (fpsPow f t) n = xorSumFin (fun j : Fin r => fpsMul (v j) (fpsPow f j.val) n)) := by
    intro t; induction t with
    | zero =>
      refine ⟨fun j => if j.val = 0 then fpsOne else fpsZero, fun j => ?_, fun n => ?_⟩
      · rw [Nat.zero_mul]
        by_cases h0 : j.val = 0
        · simp only [h0, ↓reduceIte]; exact isPolyDeg_one 0
        · simp only [h0, ↓reduceIte]; exact isPolyDeg_zero 0
      · unfold xorSumFin
        rw [xorSumBool_single r 0 _ (by omega) (fun j hj hne => by
          simp only [hj, ↓reduceDIte, hne, ↓reduceIte, fpsMul_zero_left])]
        simp only [show 0 < r by omega, ↓reduceDIte, ↓reduceIte, fpsPow, fpsMul_one_left]
    | succ t ih =>
      obtain ⟨v, hvdeg, hvrel⟩ := ih
      let vLast : Nat → Bool := v ⟨r - 1, by omega⟩
      let v' : Fin r → (Nat → Bool) := fun j =>
        if h0 : j.val = 0 then fpsMul vLast (A ⟨0, by omega⟩)
        else fpsAdd (fpsMul Ar (v ⟨j.val - 1, by omega⟩)) (fpsMul vLast (A ⟨j.val, by omega⟩))
      refine ⟨v', fun j => ?_, fun n => ?_⟩
      · dsimp only [v']
        have hmul_d : t * d + d = (t + 1) * d := by rw [Nat.succ_mul]
        split
        · exact isPolyDeg_mono (isPolyDeg_mul (hvdeg _) (hAdeg _)) (by omega)
        · exact isPolyDeg_add
            (isPolyDeg_mono (isPolyDeg_mul (hAdeg _) (hvdeg _)) (by omega))
            (isPolyDeg_mono (isPolyDeg_mul (hvdeg _) (hAdeg _)) (by omega))
      · -- Multiply `Ar^t * f^t = ∑_{j=0}^{r-1} v_j f^j` by `Ar * f`:
        have hstep : fpsMul (fpsPow Ar (t + 1)) (fpsPow f (t + 1)) n =
            fpsMul (fpsMul Ar f) (fpsMul (fpsPow Ar t) (fpsPow f t)) n := by
          dsimp only [fpsPow]
          rw [fpsMul_assoc, fpsMul_assoc]
          apply fpsMul_congr (fun _ => rfl); intro x
          rw [fpsMul_comm (fpsPow Ar t), fpsMul_assoc]
          apply fpsMul_congr (fun _ => rfl); intro y
          exact fpsMul_comm (fpsPow f t) (fpsPow Ar t) y
        rw [hstep, fpsMul_congr (fun _ => rfl) hvrel]
        have hmul_xorsum_r : ∀ (m : Nat) (q : Nat → Bool) (G : Fin m → Nat → Bool) (z : Nat),
            fpsMul q (fun x => xorSumFin (fun j => G j x)) z =
            xorSumFin (fun j => fpsMul q (G j) z) := by
          intro m q G z; rw [fpsMul_comm]
          unfold xorSumFin fpsMul
          rw [xorSumBool_congr (len := z + 1) (h2 := fun j => xorSumBool m (fun k => if hk : k < m then G ⟨k, hk⟩ j && q (z - j) else false))
            (fun j _ => by
              rw [← xorSumBool_and_right]
              apply xorSumBool_congr; intro k hk; simp [hk])]
          rw [xorSumBool_swap]
          apply xorSumBool_congr; intro k hk
          simp only [hk, ↓reduceDIte]
          exact fpsMul_comm (G ⟨k, hk⟩) q z
        rw [hmul_xorsum_r]
        -- Peel `j = r - 1` from `∑_{j=0}^{r-1}`:
        unfold xorSumFin
        have hr1 : r = (r - 1) + 1 := by omega
        conv => lhs; rw [xorSumBool_congr_len hr1, xorSumBool]
        simp only [show r - 1 < r by omega, ↓reduceDIte]
        -- Simplify the `r - 1` term: `(Ar * f) * (vLast * f^{r-1}) = vLast * (Ar * f^r) = ∑_{k=0}^{r-1} (vLast * A_k) * f^k`
        have htop : fpsMul (fpsMul Ar f) (fpsMul (v ⟨r - 1, by omega⟩) (fpsPow f (r - 1))) n =
            xorSumBool r (fun k => if hk : k < r then fpsMul (fpsMul vLast (A ⟨k, by omega⟩)) (fpsPow f k) n else false) := by
          have hrearr : fpsMul (fpsMul Ar f) (fpsMul vLast (fpsPow f (r - 1))) n =
              fpsMul vLast (fpsMul Ar (fpsPow f r)) n := by
            have hfr : ∀ y, fpsMul f (fpsPow f (r - 1)) y = fpsPow f r y := fun y => by
              conv => rhs; rw [hr1]
              rfl
            rw [fpsMul_comm (fpsMul Ar f), fpsMul_assoc]
            apply fpsMul_congr (fun _ => rfl); intro x
            rw [fpsMul_comm (fpsPow f (r - 1)), fpsMul_assoc]
            exact fpsMul_congr (fun _ => rfl) hfr x
          rw [hrearr, fpsMul_congr (fun _ => rfl) hAr_fr, hmul_xorsum_r]
          unfold xorSumFin; apply xorSumBool_congr; intro k hk
          simp only [hk, ↓reduceDIte, fpsMul_assoc]
        rw [htop]
        -- Simplify the `0..r-2` terms and shift index `j ↦ j + 1`:
        have hlow_shift : xorSumBool (r - 1) (fun j => if hj : j < r then
            fpsMul (fpsMul Ar f) (fpsMul (v ⟨j, hj⟩) (fpsPow f j)) n else false) =
            xorSumBool r (fun k => if hk : k < r then
              if h0 : k = 0 then false else fpsMul (fpsMul Ar (v ⟨k - 1, by omega⟩)) (fpsPow f k) n else false) := by
          conv => rhs; rw [xorSumBool_congr_len hr1, xorSumBool_succ_left (r - 1)]
          simp only [show 0 < r by omega, ↓reduceDIte, Bool.false_xor]
          apply xorSumBool_congr; intro j hj
          have hj1 : j < r := by omega
          have hj2 : j + 1 < r := by omega
          simp only [hj1, hj2, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          rw [fpsMul_assoc]
          have hcomm : ∀ x, fpsMul f (fpsMul (v ⟨j, hj1⟩) (fpsPow f j)) x = fpsMul (v ⟨j, hj1⟩) (fpsPow f (j + 1)) x := fun x => by
            rw [fpsMul_comm f, fpsMul_assoc]
            apply fpsMul_congr (fun _ => rfl); intro y
            rw [fpsMul_comm (fpsPow f j) f]; rfl
          rw [fpsMul_congr (fun _ => rfl) hcomm, ← fpsMul_assoc]
        rw [hlow_shift, ← xorSumBool_xor]
        apply xorSumBool_congr; intro k hk
        simp only [hk, ↓reduceDIte]
        dsimp only [v']
        by_cases h0 : k = 0
        · simp [h0]
        · simp only [h0, ↓reduceDIte, fpsMul_add_left]
  -- Step 3: For each `i : Fin (r + 1)`, scale `Ar^{2^i} f^{2^i}` by `Ar^{2^r - 2^i}` to get `Ar^{2^r} f^{2^i} = ∑_j u_{i,j} f^j`!
  have hpow_add : ∀ (a b : Nat) (q : Nat → Bool) (x : Nat),
      fpsPow q (a + b) x = fpsMul (fpsPow q a) (fpsPow q b) x := by
    intro a; induction a with
    | zero => intro b q x; simp [fpsPow, fpsMul_one_left]
    | succ a iha =>
      intro b q x
      rw [Nat.succ_add, fpsPow, fpsPow, fpsMul_congr (fun _ => rfl) (iha b q), ← fpsMul_assoc]
  have hpow2_eq : ∀ i : Nat, ∀ n, fpsPow2 f i n = fpsPow f (2 ^ i) n := by
    intro i; induction i with
    | zero => intro n; simp [fpsPow2, fpsPow, fpsMul_one_right]
    | succ i ih =>
      intro n
      dsimp only [fpsPow2]
      rw [fpsMul_congr ih ih, show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by rw [Nat.pow_succ]; omega, hpow_add]
  let redVec (i : Fin (r + 1)) : Fin r → (Nat → Bool) := Classical.choose (hred (2 ^ i.val))
  have hred_spec (i : Fin (r + 1)) := Classical.choose_spec (hred (2 ^ i.val))
  let u : Fin (r + 1) → Fin r → (Nat → Bool) := fun i j =>
    fpsMul (fpsPow Ar (2 ^ r - 2 ^ i.val)) (redVec i j)
  have hu_deg : ∀ i j, IsPolyDeg (u i j) (2 ^ r * d) := fun i j => by
    have hle : 2 ^ i.val ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 := isPolyDeg_mul (isPolyDeg_pow (hAdeg ⟨r, by omega⟩) (2 ^ r - 2 ^ i.val)) ((hred_spec i).1 j)
    apply isPolyDeg_mono h1
    rw [← Nat.add_mul, show 2 ^ r - 2 ^ i.val + 2 ^ i.val = 2 ^ r by omega]
    exact Nat.le_refl _
  have hu_rel : ∀ (i : Fin (r + 1)) (n : Nat),
      fpsMul (fpsPow Ar (2 ^ r)) (fpsPow2 f i.val) n =
      xorSumFin (fun j : Fin r => fpsMul (u i j) (fpsPow f j.val) n) := by
    intro i n
    have hle : 2 ^ i.val ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : fpsMul (fpsPow Ar (2 ^ r)) (fpsPow2 f i.val) n =
        fpsMul (fpsPow Ar (2 ^ r - 2 ^ i.val)) (fpsMul (fpsPow Ar (2 ^ i.val)) (fpsPow f (2 ^ i.val))) n := by
      rw [← fpsMul_assoc]
      apply fpsMul_congr (fun x => by
        rw [← hpow_add, show 2 ^ r - 2 ^ i.val + 2 ^ i.val = 2 ^ r by omega])
        (hpow2_eq i.val)
    rw [h1, fpsMul_congr (fun _ => rfl) (hred_spec i).2]
    rw [fpsMul_comm]
    unfold xorSumFin fpsMul
    rw [xorSumBool_congr (len := n + 1) (h2 := fun k => xorSumBool r (fun j => if hj : j < r then
        fpsMul (redVec i ⟨j, hj⟩) (fpsPow f j) k && fpsPow Ar (2 ^ r - 2 ^ i.val) (n - k) else false))
      (fun k _ => by
        dsimp only
        rw [← xorSumBool_and_right]
        apply xorSumBool_congr; intro j hj; simp only [hj, ↓reduceDIte]; rfl)]
    rw [xorSumBool_swap]
    apply xorSumBool_congr; intro j hj
    simp only [hj, ↓reduceDIte]
    change fpsMul (fpsMul (redVec i ⟨j, hj⟩) (fpsPow f j)) (fpsPow Ar (2 ^ r - 2 ^ i.val)) n = _
    dsimp only [u]
    rw [fpsMul_comm, ← fpsMul_assoc]; rfl
  -- Step 4: Apply `exists_nontrivial_poly_dep` to `u : Fin (r + 1) → Fin r → Poly`!
  obtain ⟨c, Dc, hcdeg, ⟨i1, n1, hcnz⟩, hcrel⟩ := exists_nontrivial_poly_dep r u (2 ^ r * d) hu_deg
  let P : Fin (r + 1) → (Nat → Bool) := fun i => fpsMul (c i) (fpsPow Ar (2 ^ r))
  refine ⟨r, P, Dc + 2 ^ r * d, hr,
    fun i => isPolyDeg_mul (hcdeg i) (isPolyDeg_pow (hAdeg ⟨r, by omega⟩) (2 ^ r)),
    ⟨i1, fpsMul_ne_zero ⟨n1, hcnz⟩ (fpsPow_ne_zero hAr_nz (2 ^ r))⟩,
    fun n => ?_⟩
  have hrew : xorSumFin (fun i : Fin (r + 1) => fpsMul (P i) (fpsPow2 f i.val) n) =
      xorSumFin (fun j : Fin r => fpsMul (fun z => xorSumFin (fun i : Fin (r + 1) => fpsMul (c i) (u i j) z)) (fpsPow f j.val) n) := by
    have hL : xorSumFin (fun i : Fin (r + 1) => fpsMul (P i) (fpsPow2 f i.val) n) =
        xorSumFin (fun i : Fin (r + 1) => xorSumFin (fun j : Fin r => fpsMul (fpsMul (c i) (u i j)) (fpsPow f j.val) n)) := by
      unfold xorSumFin; apply xorSumBool_congr; intro i hi
      simp only [hi, ↓reduceDIte]
      dsimp only [P]
      rw [fpsMul_assoc, fpsMul_congr (fun _ => rfl) (hu_rel ⟨i, hi⟩)]
      rw [fpsMul_comm]
      unfold fpsMul
      rw [xorSumBool_congr (len := n + 1) (h2 := fun k => xorSumBool r (fun j => if hj : j < r then
          fpsMul (u ⟨i, hi⟩ ⟨j, hj⟩) (fpsPow f j) k && c ⟨i, hi⟩ (n - k) else false))
        (fun k _ => by
          change ((xorSumBool r fun j => if hj : j < r then fpsMul (u ⟨i, hi⟩ ⟨j, hj⟩) (fpsPow f j) k else false) && c ⟨i, hi⟩ (n - k)) = _
          rw [← xorSumBool_and_right]
          apply xorSumBool_congr; intro j hj; simp only [hj, ↓reduceDIte])]
      rw [xorSumBool_swap]
      apply xorSumBool_congr; intro j hj; simp only [hj, ↓reduceDIte]
      change fpsMul (fpsMul (u ⟨i, hi⟩ ⟨j, hj⟩) (fpsPow f j)) (c ⟨i, hi⟩) n = _
      rw [fpsMul_comm, ← fpsMul_assoc]; rfl
    rw [hL]
    unfold xorSumFin
    rw [xorSumBool_congr (len := r + 1) (h2 := fun i => xorSumBool r (fun j =>
      if hi : i < r + 1 then if hj : j < r then fpsMul (fpsMul (c ⟨i, hi⟩) (u ⟨i, hi⟩ ⟨j, hj⟩)) (fpsPow f j) n else false else false))
      (fun i hi => by simp only [hi, ↓reduceDIte])]
    rw [xorSumBool_swap]
    apply xorSumBool_congr; intro j hj
    simp only [hj, ↓reduceDIte]
    unfold fpsMul
    rw [xorSumBool_congr (len := n + 1) (h2 := fun k => xorSumBool (r + 1) (fun i => if hi : i < r + 1 then
        fpsMul (c ⟨i, hi⟩) (u ⟨i, hi⟩ ⟨j, hj⟩) k && fpsPow f j (n - k) else false))
      (fun k _ => by
        change ((xorSumBool (r + 1) fun i => if hi : i < r + 1 then fpsMul (c ⟨i, hi⟩) (u ⟨i, hi⟩ ⟨j, hj⟩) k else false) && fpsPow f j (n - k)) = _
        rw [← xorSumBool_and_right]
        apply xorSumBool_congr; intro i hi; simp only [hi, ↓reduceDIte])]
    rw [xorSumBool_swap]
    apply xorSumBool_congr; intro i hi; simp only [hi, ↓reduceDIte]; rfl
  rw [hrew]
  unfold xorSumFin
  rw [xorSumBool_congr _ (h2 := fun _ => false) (fun j hj => by
    simp only [hj, ↓reduceDIte]
    have h0 : ∀ z, (xorSumBool (r + 1) fun i => if h : i < r + 1 then fpsMul (c ⟨i, h⟩) (u ⟨i, h⟩ ⟨j, hj⟩) z else false) = false :=
      hcrel ⟨j, hj⟩
    rw [fpsMul_congr (f2 := fpsZero) h0 (fun _ => rfl), fpsMul_zero_left]), xorSumBool_false]

-- ============================================================================
-- Section 5: Christol theorem and Rule 30 center transcendence
-- ============================================================================



/-- Christol's characteristic-2 algebraic-to-automatic theorem: every formal power series
`f : Nat → Bool` algebraic of arbitrary degree `r ≥ 1` over `F_2(y)` has finite 2-Cartier
closure (`Rule30TwoKernelCartier.HasFiniteCartierClosure f`) and is 2-automatic
(`Rule30TwoKernelCartier.IsLSBAutomatic f`). -/
theorem isAlgebraicOverF2_implies_two_automatic (f : Nat → Bool)
    (halg : IsAlgebraicOverF2 f) :
    HasFiniteCartierClosure f ∧ IsLSBAutomatic f := by
  have hcl : HasFiniteCartierClosure f :=
    christol_ore_implies_finite_cartier_closure f (algebraic_poly_implies_ore_equation f halg)
  exact ⟨hcl, (cobham_lsb_automatic_iff_finite_two_kernel f).1.mpr hcl⟩

private theorem eventuallyPeriodic_implies_algebraicOverF2 (f : Nat → Bool)
    (hper : EventuallyPeriodic f) : IsAlgebraicOverF2 f := by
  rcases hper with ⟨T0, P, hP, hstep⟩
  let A1 : Nat → Bool := fun n => xor (decide (n = 0)) (decide (n = P))
  have hA1_deg : IsPolyDeg A1 P := by
    intro n hn
    dsimp only [A1]
    simp [show n ≠ 0 by omega, show n ≠ P by omega]
  have hA1_mul : ∀ n : Nat, fpsMul A1 f n =
      if n < P then f n else xor (f n) (f (n - P)) := by
    intro n
    dsimp only [fpsMul, A1]
    by_cases hlt : n < P
    · rw [ite_eq_left hlt]
      rw [xorSumBool_single (n + 1) 0 _ (by omega) (fun j hj hne => by
        simp [hne, show j ≠ P by omega])]
      simp [show 0 ≠ P by omega]
    · rw [ite_eq_right hlt]
      rw [xorSumBool_succ_left n]
      have h0 : (xor (decide (0 = 0)) (decide (0 = P)) && f (n - 0)) = f n := by
        simp [show 0 ≠ P by omega]
      have hrest : xorSumBool n (fun j => xor (decide (j + 1 = 0)) (decide (j + 1 = P)) && f (n - (j + 1))) = f (n - P) := by
        rw [xorSumBool_single n (P - 1) _ (by omega) (fun j hj hne => by
          simp [show j + 1 ≠ P by omega])]
        simp [show P - 1 + 1 = P by omega, show P ≠ 0 by omega]
      rw [h0, hrest]
  let d : Nat := T0 + P
  let A0 : Nat → Bool := fun n => if n < d then fpsMul A1 f n else false
  refine ⟨1, fun k => if k.val = 0 then A0 else A1, d, Nat.le_refl 1, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    by_cases hk : k.val = 0
    · rw [ite_eq_left hk]; intro n hn; dsimp only [A0]; rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hk]; exact isPolyDeg_mono hA1_deg (by dsimp only [d]; omega)
  · refine ⟨P, ?_⟩
    dsimp only
    rw [ite_eq_right (show (1 : Nat) ≠ 0 by omega)]
    dsimp only [A1]
    simp [show P ≠ 0 by omega]
  · intro n
    dsimp only [xorSumFin, xorSumBool]
    simp only [show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceDIte, Bool.false_xor]
    change xor (fpsMul (if (0 : Nat) = 0 then A0 else A1) fpsOne n)
      (fpsMul (if (1 : Nat) = 0 then A0 else A1) (fpsMul f fpsOne) n) = false
    rw [ite_eq_left rfl, ite_eq_right (show (1 : Nat) ≠ 0 by omega),
      fpsMul_one_right, fpsMul_congr (fun _ => rfl) (fpsMul_one_right f)]
    dsimp only [A0]
    by_cases hnd : n < d
    · rw [ite_eq_left hnd, Bool.xor_self]
    · rw [ite_eq_right hnd, Bool.false_xor, hA1_mul n, ite_eq_right (by dsimp only [d] at hnd; omega)]
      have heq : f n = f (n - P) := by
        have h := hstep (n - P) (by dsimp only [d] at hnd; omega)
        rwa [show n - P + P = n by dsimp only [d] at hnd; omega] at h
      rw [heq, Bool.xor_self]

/-- Conditional transcendence implications for `Rule30Prize.center`: `Rule30Problem3.Problem3`
implies `Rule30Problem3.Problem3Robust` (by `Rule30Problem3.problem3Robust_of_problem3`), either
implies `¬ IsAlgebraicOverF2 center`, and `¬ IsAlgebraicOverF2 center` implies
`Rule30Prize.Problem1`. -/
theorem problem3_center_transcendence :
    (¬ IsAlgebraicOverF2 center → Problem1) ∧
    (Problem3Robust → ¬ IsAlgebraicOverF2 center) ∧
    (Problem3 → ¬ IsAlgebraicOverF2 center) := by
  refine ⟨fun hnt hper => hnt (eventuallyPeriodic_implies_algebraicOverF2 center hper),
    fun hP3R halg =>
      (problem3_hierarchy_forces_infinite_two_kernel_and_problem1.2.1 hP3R).2
        (isAlgebraicOverF2_implies_two_automatic center halg).1,
    fun hP3 halg =>
      (problem3_hierarchy_forces_infinite_two_kernel_and_problem1.2.2.2 hP3).1
        (isAlgebraicOverF2_implies_two_automatic center halg).1⟩

end Ruliology.CellularAutomata.Rule30ChristolTranscendence
