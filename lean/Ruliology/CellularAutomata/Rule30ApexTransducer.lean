module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra
public import Ruliology.CellularAutomata.Rule30ConeNoiseStability
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# Rule 30 light-cone apex: anti-diagonal transducer and zero-diagonal solitons

Structural results on the Rule 30 light-cone apex `evol x N 0` (`Rule30Realization.evol`),
reusing `Rule30LinearComplexity.setCell`, `Rule30MahlerLucasEastAlgebra.xorSum`,
`Rule30ConeNoiseStability`, and `Rule30EvasivenessCertificate.evol_east_or_collapse`:

1. Four-state anti-diagonal transducer and eastern corner second difference
   (`antidiag_transducer_dichotomy`, `antidiag_transducer_eq_evol`,
   `rightCornerSecondDiff_eq_east_flip`, `right_corner_second_diff_iff`,
   `nonconst_prefix_count_of_east_influence`).
   Along an anti-diagonal, the 4-state transducer `M_ad` computes
   `(evol x t p, evol x t (p + 1))` from `(x (p + t), x (p + t + 1))`:
   `isNonZeroPair (M_ad P y)` is non-constant in `y` iff every pair in `P` lies in
   `{(false, false), (true, true)}`, in which case it equals `xor (isNonZeroPair y) (parity11 P)`.
   Via `Rule30EvasivenessCertificate.evol_east_or_collapse` (the `evol` form of
   `Rule30ConeNoiseStability.coneApex_east_or`), the mixed second XOR derivative
   `rightCornerSecondDiff N x` at `(N - 1, N)` equals the rightmost-cell sensitivity with site
   `N - 1` set white, and equals `true` iff every pair `(evol x s (N - 3 - s), evol x s (N - 2 - s))`
   (`s < N - 1`) has equal coordinates. Translating
   `Rule30ConeNoiseStability.eastern_or_collapse_and_penultimate_influence_law` (`2 ^ (t + 2)`) onto
   `rightCornerSecondDiff (t + 1)` gives the exact count `2 ^ (t + 1)` (`2^{-t}` fraction) of
   non-constant anti-diagonal prefixes (`nonconst_prefix_count_of_east_influence`).
2. Zero-diagonal (`G_0`) uniqueness, closed-form solitons, and odd-prefix non-injectivity
   (`g0_solution_unique`, `g0_closed_form_solitons`, `g0_odd_projection_not_injective`).
   For configurations `x` vanishing on `p ≥ N` whose penultimate anti-diagonal `evol x t (N - 1 - t)`
   (`t < N`) is all white (`IsG0Solution N e x`), the even input bits `e` on `[-N, N)` uniquely
   determine `x` on all `p ≥ 1 - N`. Three explicit weight-1 even inputs (`r = 1` diagonal soliton,
   `r = 3` height-4 horizontal extinction strip, `r = 4` forward single-seed cone) have closed-form
   solutions for `N ≥ 2`, `N ≥ 4`, and `N ≥ 5` respectively, showing that for every `N ≥ 5` and
   `m ≤ 2 * N - 8`, three distinct even inputs share one odd-site prefix on `2k + 1 < m`.

## Relation to existing modules

- `Rule30ChiralConeCircuits.chiral_closing_border_and_odd_seed_shielding` proves the pointwise
  eastern-flip closing-border law characterizing rightmost-cell sensitivity by an all-white
  penultimate anti-diagonal (`IsG0Solution` imposes that condition directly on `evol`).
- `Rule30ConeNoiseStability` (`coneApex_east_or`, `eastern_or_collapse_and_penultimate_influence_law`)
  and `Rule30EvasivenessCertificate` (`evol_east_or_collapse`) already establish the eastern
  OR-collapse and the `2 ^ (t + 2)` rightmost/penultimate influence count; `right_corner_second_diff_iff`
  and `nonconst_prefix_count_of_east_influence` connect those kit results to the 4-state
  anti-diagonal transducer rather than claiming the `2^{-t}` density as new.
- New here: the 4-state anti-diagonal transducer dichotomy and its match to `evol`, and the
  `IsG0Solution` uniqueness, closed-form solitons (`r = 1, 3, 4`), and odd-prefix non-injectivity.

## What is not claimed

No solution to or direct bearing on Rule 30 Prize Problems 1, 2, or 3 is claimed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ApexTransducer
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell)
open Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra (xorSum)

/-! ## Section 0: Internal co-moving proof coordinates and bridges to `evol` -/

/-- Private co-moving Rule 30 evolution `coneZ z t j = (F^t z)_{j + t}` used for Nat-indexed proofs. -/
private def coneZ (z : Nat → Bool) : Nat → Nat → Bool
  | 0, j => z j
  | t + 1, j => rule (coneZ z t j) (coneZ z t (j + 1)) (coneZ z t (j + 2))

private theorem coneZ_eq_evol (c : Int → Bool) (offset : Int) (t j : Nat) :
    coneZ (fun k => c ((k : Int) + offset)) t j = evol c t ((j : Int) + (t : Int) + offset) := by
  induction t generalizing j with
  | zero =>
    unfold coneZ evol
    rw [show (j : Int) + ((0 : Nat) : Int) + offset = (j : Int) + offset by omega]
  | succ t ih =>
    unfold coneZ evol
    rw [ih j, ih (j + 1), ih (j + 2)]
    congr 1
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega

private theorem coneZ_eq_evol_centered (c : Int → Bool) (N t j : Nat) :
    coneZ (fun k => c ((k : Int) - (N : Int))) t j = evol c t ((j : Int) + (t : Int) - (N : Int)) := by
  have h := coneZ_eq_evol c (-(N : Int)) t j
  have hfn : (fun k : Nat => c ((k : Int) + -(N : Int))) = (fun k : Nat => c ((k : Int) - (N : Int))) := by
    funext k; rw [show (k : Int) + -(N : Int) = (k : Int) - (N : Int) by omega]
  rw [hfn] at h
  rw [h, show (j : Int) + (t : Int) + -(N : Int) = (j : Int) + (t : Int) - (N : Int) by omega]

private theorem evol_add_step (x : Int → Bool) (s : Nat) :
    ∀ (t : Nat) (p : Int), evol (evol x s) t p = evol x (s + t) p
  | 0, _ => by rw [Nat.add_zero]; rfl
  | t + 1, p => by
    rw [show s + (t + 1) = (s + t) + 1 by omega]
    dsimp only [evol]
    rw [evol_add_step x s t (p - 1), evol_add_step x s t p, evol_add_step x s t (p + 1)]

private theorem coneZ_cone_agree (t : Nat) (z1 z2 : Nat → Bool) (j : Nat)
    (h : ∀ k, j ≤ k → k ≤ j + 2 * t → z1 k = z2 k) :
    coneZ z1 t j = coneZ z2 t j := by
  induction t generalizing j with
  | zero => exact h j (Nat.le_refl _) (by omega)
  | succ t ih =>
    unfold coneZ
    rw [ih j (fun k hk1 hk2 => h k hk1 (by omega)),
        ih (j + 1) (fun k hk1 hk2 => h k (by omega) (by omega)),
        ih (j + 2) (fun k hk1 hk2 => h k (by omega) (by omega))]

private theorem coneZ_cone_agree_off (z1 z2 : Nat → Bool) (t j : Nat)
    (h : ∀ r, r ≤ 2 * t → z1 (j + r) = z2 (j + r)) :
    coneZ z1 t j = coneZ z2 t j :=
  coneZ_cone_agree t z1 z2 j (fun k hk1 hk2 => by
    have hk : k = j + (k - j) := by omega
    rw [hk]; exact h (k - j) (by omega))

private theorem coneZ_add (z : Nat → Bool) (t₁ t₂ j : Nat) :
    coneZ z (t₁ + t₂) j = coneZ (coneZ z t₁) t₂ j := by
  induction t₂ generalizing j with
  | zero => rfl
  | succ t₂ ih =>
    rw [show t₁ + (t₂ + 1) = (t₁ + t₂) + 1 by omega]
    unfold coneZ
    rw [ih j, ih (j + 1), ih (j + 2)]

private theorem coneZ_shift (z : Nat → Bool) (d t j : Nat) :
    coneZ (fun k => z (k + d)) t j = coneZ z t (j + d) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    unfold coneZ
    rw [ih j, ih (j + 1), ih (j + 2),
        show j + 1 + d = j + d + 1 by omega, show j + 2 + d = j + d + 2 by omega]

private theorem coneZ_all_false (t j : Nat) : coneZ (fun _ => false) t j = false := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => unfold coneZ; rw [ih j, ih (j + 1), ih (j + 2)]; rfl

private theorem xorSum_congr (f g : Nat → Bool) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    xorSum f n = xorSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorSum
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem coneZ_eq_xorSum (t : Nat) (z : Nat → Bool) (j : Nat) :
    coneZ z t j = xor (z j) (xorSum (fun s => coneZ z s (j + 1) || coneZ z s (j + 2)) t) := by
  induction t with
  | zero => simp [coneZ, xorSum]
  | succ t ih =>
    change xor (coneZ z t j) (coneZ z t (j + 1) || coneZ z t (j + 2)) =
      xor (z j) (xor (xorSum (fun s => coneZ z s (j + 1) || coneZ z s (j + 2)) t)
        (coneZ z t (j + 1) || coneZ z t (j + 2)))
    rw [ih, Bool.xor_assoc]

private theorem evol_eq_xorSum_left (x : Int → Bool) (t : Nat) (p : Int) :
    evol x t (p + (t : Int)) =
      xor (x p) (xorSum (fun s => evol x s (p + (s : Int) + 1) || evol x s (p + (s : Int) + 2)) t) := by
  have h := coneZ_eq_xorSum t (fun k => x ((k : Int) + p)) 0
  rw [coneZ_eq_evol x p t 0,
      show ((0 : Nat) : Int) + (t : Int) + p = p + (t : Int) by omega,
      show ((0 : Nat) : Int) + p = p by omega] at h
  rw [h]; congr 1
  apply xorSum_congr; intro s _
  rw [coneZ_eq_evol x p s 1, coneZ_eq_evol x p s 2]
  rw [show ((1 : Nat) : Int) + (s : Int) + p = p + (s : Int) + 1 by omega,
      show ((2 : Nat) : Int) + (s : Int) + p = p + (s : Int) + 2 by omega]

/-! ## Section 1: Right-corner sensitivity and the 4-state anti-diagonal transducer -/

/-- 4-state anti-diagonal transition `T_ad (pA, pB) (a, b) = (pA ⊕ (pB ∨ a), pB ⊕ (a ∨ b))`. -/
def T_ad (p y : Bool × Bool) : Bool × Bool :=
  (xor p.1 (p.2 || y.1), xor p.2 (y.1 || y.2))

/-- Indicator that a pair of bits is not `(false, false)`. -/
def isNonZeroPair (y : Bool × Bool) : Bool := y.1 || y.2

/-- Compose anti-diagonal transitions along a list of bit-pairs. -/
def M_ad : List (Bool × Bool) → (Bool × Bool) → (Bool × Bool)
  | [], y => y
  | p :: rest, y => M_ad rest (T_ad p y)

/-- Parity of `(true, true)` pairs in a word. -/
def parity11 : List (Bool × Bool) → Bool
  | [] => false
  | p :: rest => xor (p == (true, true)) (parity11 rest)

/-- The map `y ↦ isNonZeroPair (M_ad P y)` is non-constant iff every pair in `P` lies in
`{(false, false), (true, true)}`, in which case it equals `xor (isNonZeroPair y) (parity11 P)`;
otherwise it is constant in `y`. -/
theorem antidiag_transducer_dichotomy (P : List (Bool × Bool)) :
    ((∀ p ∈ P, p = (false, false) ∨ p = (true, true)) →
      ∀ y : Bool × Bool, isNonZeroPair (M_ad P y) = xor (isNonZeroPair y) (parity11 P)) ∧
    ((¬ ∀ p ∈ P, p = (false, false) ∨ p = (true, true)) →
      ∀ y₁ y₂ : Bool × Bool, isNonZeroPair (M_ad P y₁) = isNonZeroPair (M_ad P y₂)) := by
  constructor
  · induction P with
    | nil => intro _ y; simp [M_ad, parity11]
    | cons p rest ih =>
      intro hall y
      have hp := hall p (List.Mem.head _)
      have hrest := ih (fun q hq => hall q (List.Mem.tail _ hq))
      unfold M_ad parity11
      rw [hrest (T_ad p y)]
      rcases hp with rfl | rfl
      · cases y with | mk a b => cases a <;> cases b <;> cases parity11 rest <;> rfl
      · cases y with | mk a b => cases a <;> cases b <;> cases parity11 rest <;> rfl
  · have hinv : ∀ (Q : List (Bool × Bool)) (y₁ y₂ : Bool × Bool),
        (y₁ = y₂ ∨ (isNonZeroPair y₁ = true ∧ isNonZeroPair y₂ = true)) →
        isNonZeroPair (M_ad Q y₁) = isNonZeroPair (M_ad Q y₂) := by
      intro Q; induction Q with
      | nil =>
        intro y₁ y₂ h; rcases h with rfl | ⟨h1, h2⟩
        · rfl
        · simp [M_ad, h1, h2]
      | cons q rest ih =>
        intro y₁ y₂ h; unfold M_ad; apply ih
        rcases h with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · rcases q with ⟨qa, qb⟩; rcases y₁ with ⟨xa, xb⟩; rcases y₂ with ⟨ya, yb⟩
          cases qa <;> cases qb <;> cases xa <;> cases xb <;> cases ya <;> cases yb <;>
          simp [isNonZeroPair, T_ad] at h1 h2 ⊢
    induction P with
    | nil => intro h; exfalso; exact h (fun _ hm => by cases hm)
    | cons p rest ih =>
      intro hnot y₁ y₂
      by_cases hp : p = (false, false) ∨ p = (true, true)
      · have hnot_rest : ¬ ∀ q ∈ rest, q = (false, false) ∨ q = (true, true) := fun h =>
          hnot (fun q hq => by cases hq with | head => exact hp | tail _ ht => exact h q ht)
        exact ih hnot_rest (T_ad p y₁) (T_ad p y₂)
      · unfold M_ad; apply hinv rest (T_ad p y₁) (T_ad p y₂); right
        rcases p with ⟨pa, pb⟩; rcases y₁ with ⟨xa, xb⟩; rcases y₂ with ⟨ya, yb⟩
        cases pa <;> cases pb <;> cases xa <;> cases xb <;> cases ya <;> cases yb <;>
        simp [isNonZeroPair, T_ad] at hp ⊢

/-- Anti-diagonal pair word of length `t` feeding into `(evol x t p, evol x t (p + 1))`:
`s ↦ (evol x s (p + t - 2 - s), evol x s (p + t - 1 - s))` for `s < t`. -/
def adWord (x : Int → Bool) (t : Nat) (p : Int) : List (Bool × Bool) :=
  (List.range t).map (fun s =>
    (evol x s (p + (t : Int) - 2 - (s : Int)), evol x s (p + (t : Int) - 1 - (s : Int))))

/-- For every `t : Nat`, `p : Int`, and configuration `x : Int → Bool`,
`M_ad (adWord x t p) (x (p + t), x (p + t + 1)) = (evol x t p, evol x t (p + 1))`. -/
theorem antidiag_transducer_eq_evol (x : Int → Bool) (t : Nat) (p : Int) :
    M_ad (adWord x t p) (x (p + (t : Int)), x (p + (t : Int) + 1)) = (evol x t p, evol x t (p + 1)) := by
  have hgen : ∀ s, s ≤ t →
      M_ad ((List.range s).map (fun r =>
        (evol x r (p + (t : Int) - 2 - (r : Int)), evol x r (p + (t : Int) - 1 - (r : Int)))))
        (x (p + (t : Int)), x (p + (t : Int) + 1)) =
      (evol x s (p + (t : Int) - (s : Int)), evol x s (p + (t : Int) + 1 - (s : Int))) := by
    intro s; induction s with
    | zero =>
      intro _; simp [M_ad, evol]
    | succ s ih =>
      intro hs
      have hMapp : ∀ L1 L2 y, M_ad (L1 ++ L2) y = M_ad L2 (M_ad L1 y) := by
        intro L1; induction L1 with
        | nil => intro _ _; rfl
        | cons a tl ihl => intro L2 y; exact ihl L2 (T_ad a y)
      rw [List.range_succ, List.map_append, hMapp, ih (by omega)]
      simp only [List.map_cons, List.map_nil, M_ad, T_ad]
      apply Prod.ext
      · show xor (evol x s (p + (t : Int) - 2 - (s : Int)))
              (evol x s (p + (t : Int) - 1 - (s : Int)) || evol x s (p + (t : Int) - (s : Int))) =
            evol x (s + 1) (p + (t : Int) - ((s + 1 : Nat) : Int))
        dsimp only [evol, rule]
        rw [show p + (t : Int) - ((s + 1 : Nat) : Int) - 1 = p + (t : Int) - 2 - (s : Int) by omega,
            show p + (t : Int) - ((s + 1 : Nat) : Int) = p + (t : Int) - 1 - (s : Int) by omega,
            show p + (t : Int) - 1 - (s : Int) + 1 = p + (t : Int) - (s : Int) by omega]
      · show xor (evol x s (p + (t : Int) - 1 - (s : Int)))
              (evol x s (p + (t : Int) - (s : Int)) || evol x s (p + (t : Int) + 1 - (s : Int))) =
            evol x (s + 1) (p + (t : Int) + 1 - ((s + 1 : Nat) : Int))
        dsimp only [evol, rule]
        rw [show p + (t : Int) + 1 - ((s + 1 : Nat) : Int) - 1 = p + (t : Int) - 1 - (s : Int) by omega,
            show p + (t : Int) + 1 - ((s + 1 : Nat) : Int) = p + (t : Int) - (s : Int) by omega,
            show p + (t : Int) - (s : Int) + 1 = p + (t : Int) + 1 - (s : Int) by omega]
  have h := hgen t (Nat.le_refl t)
  unfold adWord
  rw [h, show p + (t : Int) - (t : Int) = p by omega, show p + (t : Int) + 1 - (t : Int) = p + 1 by omega]

/-- Mixed second XOR derivative of `evol · N 0` at the two eastern corner sites `(N - 1, N)`,
using `Rule30LinearComplexity.setCell`. -/
def rightCornerSecondDiff (N : Nat) (x : Int → Bool) : Bool :=
  let f (a b : Bool) := evol (setCell (setCell x ((N : Int) - 1) a) (N : Int) b) N 0
  xor (xor (f false false) (f false true)) (xor (f true false) (f true true))

private theorem setCell_self (x : Int → Bool) (p : Int) (b : Bool) : setCell x p b p = b := by
  simp [setCell]

private theorem setCell_ne (x : Int → Bool) {p q : Int} (b : Bool) (h : q ≠ p) :
    setCell x p b q = x q := by
  simp [setCell, h]

/-- Via `Rule30EvasivenessCertificate.evol_east_or_collapse` (and
`Rule30ConeNoiseStability.coneApex_east_or`), for every `N ≥ 1`, eastern OR-collapse forces the
mixed second derivative `rightCornerSecondDiff N x` to equal the rightmost-cell sensitivity with
site `N - 1` set white. -/
theorem rightCornerSecondDiff_eq_east_flip (N : Nat) (hN : 1 ≤ N) (x : Int → Bool) :
    rightCornerSecondDiff N x =
      xor (evol (setCell (setCell x ((N : Int) - 1) false) (N : Int) false) N 0)
          (evol (setCell (setCell x ((N : Int) - 1) false) (N : Int) true) N 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hcol : ∀ a b : Bool,
      evol (setCell (setCell x (((m + 1 : Nat) : Int) - 1) a) ((m + 1 : Nat) : Int) b) (m + 1) 0 =
      evol (setCell (setCell x (((m + 1 : Nat) : Int) - 1) false) ((m + 1 : Nat) : Int) (a || b)) (m + 1) 0 := by
    intro a b
    let y := setCell (setCell x (((m + 1 : Nat) : Int) - 1) a) ((m + 1 : Nat) : Int) b
    have h := Rule30EvasivenessCertificate.evol_east_or_collapse m y 0
    have hy1 : y (0 + (m : Int)) = a := by
      dsimp only [y]
      rw [setCell_ne _ _ (by omega), show (0 : Int) + (m : Int) = ((m + 1 : Nat) : Int) - 1 by omega, setCell_self]
    have hy2 : y (0 + (m : Int) + 1) = b := by
      dsimp only [y]
      rw [show (0 : Int) + (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, setCell_self]
    rw [hy1, hy2] at h
    have hcfg : setCell (setCell y (0 + (m : Int)) false) (0 + (m : Int) + 1) (a || b) =
        setCell (setCell x (((m + 1 : Nat) : Int) - 1) false) ((m + 1 : Nat) : Int) (a || b) := by
      funext q
      dsimp only [y, setCell]
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
          show (0 : Int) + (m : Int) = (m : Int) by omega,
          show (m : Int) + 1 - 1 = (m : Int) by omega]
      by_cases h1 : q = (m : Int) + 1
      · subst h1; simp
      · by_cases h2 : q = (m : Int)
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [hcfg] at h; exact h
  unfold rightCornerSecondDiff; dsimp only
  rw [hcol false false, hcol false true, hcol true false, hcol true true]
  simp only [Bool.false_or, Bool.true_or, Bool.xor_self, Bool.xor_false]

/-- For all `N ≥ 2`, `rightCornerSecondDiff N x = true` (equivalently, by
`rightCornerSecondDiff_eq_east_flip`, the rightmost-cell sensitivity with site `N - 1` white) iff
every pair along the anti-diagonal `adWord x (N - 1) 0` has equal coordinates
(`evol x s (N - 3 - s) = evol x s (N - 2 - s)` for all `s < N - 1`). -/
theorem right_corner_second_diff_iff (N : Nat) (hN : 2 ≤ N) (x : Int → Bool) :
    rightCornerSecondDiff N x = true ↔
      ∀ s, s < N - 1 → evol x s ((N : Int) - 3 - (s : Int)) = evol x s ((N : Int) - 2 - (s : Int)) := by
  let eval2 (a b : Bool) := setCell (setCell x ((N : Int) - 1) a) (N : Int) b
  have hprefix : ∀ a b : Bool,
      xor (eval2 a b (-(N : Int)))
          (xorSum (fun s => evol (eval2 a b) s (-(N : Int) + (s : Int) + 1) ||
                            evol (eval2 a b) s (-(N : Int) + (s : Int) + 2)) (N - 1)) =
      xor (x (-(N : Int)))
          (xorSum (fun s => evol x s (-(N : Int) + (s : Int) + 1) ||
                            evol x s (-(N : Int) + (s : Int) + 2)) (N - 1)) := by
    intro a b; dsimp only [eval2]
    rw [setCell_ne _ _ (by omega), setCell_ne _ _ (by omega)]
    congr 1; apply xorSum_congr; intro s hs
    have h1 : evol (setCell (setCell x ((N : Int) - 1) a) (N : Int) b) s (-(N : Int) + (s : Int) + 1) =
              evol x s (-(N : Int) + (s : Int) + 1) :=
      Rule30EvasivenessCertificate.evol_cone s _ x _ (fun q _ hq2 => by
        rw [setCell_ne _ _ (by omega), setCell_ne _ _ (by omega)])
    have h2 : evol (setCell (setCell x ((N : Int) - 1) a) (N : Int) b) s (-(N : Int) + (s : Int) + 2) =
              evol x s (-(N : Int) + (s : Int) + 2) :=
      Rule30EvasivenessCertificate.evol_cone s _ x _ (fun q _ hq2 => by
        rw [setCell_ne _ _ (by omega), setCell_ne _ _ (by omega)])
    rw [h1, h2]
  have hapex : ∀ a b : Bool,
      evol (eval2 a b) N 0 =
        xor (xor (x (-(N : Int)))
                 (xorSum (fun s => evol x s (-(N : Int) + (s : Int) + 1) ||
                                   evol x s (-(N : Int) + (s : Int) + 2)) (N - 1)))
            (evol (eval2 a b) (N - 1) 0 || evol (eval2 a b) (N - 1) 1) := by
    intro a b
    have hx := evol_eq_xorSum_left (eval2 a b) N (-(N : Int))
    rw [show -(N : Int) + (N : Int) = 0 by omega] at hx
    rw [hx]
    have hxr : xorSum (fun s => evol (eval2 a b) s (-(N : Int) + (s : Int) + 1) ||
                                evol (eval2 a b) s (-(N : Int) + (s : Int) + 2)) N =
        xor (xorSum (fun s => evol (eval2 a b) s (-(N : Int) + (s : Int) + 1) ||
                              evol (eval2 a b) s (-(N : Int) + (s : Int) + 2)) (N - 1))
            (evol (eval2 a b) (N - 1) 0 || evol (eval2 a b) (N - 1) 1) := by
      let f : Nat → Bool := fun s => evol (eval2 a b) s (-(N : Int) + (s : Int) + 1) ||
                                     evol (eval2 a b) s (-(N : Int) + (s : Int) + 2)
      change xorSum f N = xor (xorSum f (N - 1)) (evol (eval2 a b) (N - 1) 0 || evol (eval2 a b) (N - 1) 1)
      have hN1 : N = (N - 1) + 1 := by omega
      conv => lhs; rw [hN1, xorSum]
      dsimp only [f]
      rw [show -(N : Int) + ((N - 1 : Nat) : Int) + 1 = 0 by omega,
          show -(N : Int) + ((N - 1 : Nat) : Int) + 2 = 1 by omega]
    rw [hxr, ← Bool.xor_assoc, hprefix a b]
  have hcancel : ∀ p d00 d01 d10 d11 : Bool,
      xor (xor (xor p d00) (xor p d01)) (xor (xor p d10) (xor p d11)) =
      xor (xor d00 d01) (xor d10 d11) := by
    intro p d00 d01 d10 d11
    cases p <;> cases d00 <;> cases d01 <;> cases d10 <;> cases d11 <;> rfl
  have hP_indep : ∀ a b : Bool, adWord (eval2 a b) (N - 1) 0 = adWord x (N - 1) 0 := by
    intro a b; unfold adWord; apply List.map_congr_left; intro s hs
    rw [List.mem_range] at hs; dsimp only [eval2]
    have h1 : evol (setCell (setCell x ((N : Int) - 1) a) (N : Int) b) s (0 + ((N - 1 : Nat) : Int) - 2 - (s : Int)) =
              evol x s (0 + ((N - 1 : Nat) : Int) - 2 - (s : Int)) :=
      Rule30EvasivenessCertificate.evol_cone s _ x _ (fun q _ hq2 => by
        rw [setCell_ne _ _ (by omega), setCell_ne _ _ (by omega)])
    have h2 : evol (setCell (setCell x ((N : Int) - 1) a) (N : Int) b) s (0 + ((N - 1 : Nat) : Int) - 1 - (s : Int)) =
              evol x s (0 + ((N - 1 : Nat) : Int) - 1 - (s : Int)) :=
      Rule30EvasivenessCertificate.evol_cone s _ x _ (fun q _ hq2 => by
        rw [setCell_ne _ _ (by omega), setCell_ne _ _ (by omega)])
    rw [h1, h2]
  have hd_eq : ∀ a b : Bool,
      (evol (eval2 a b) (N - 1) 0 || evol (eval2 a b) (N - 1) 1) =
        isNonZeroPair (M_ad (adWord x (N - 1) 0) (a, b)) := by
    intro a b; unfold isNonZeroPair
    have hM := antidiag_transducer_eq_evol (eval2 a b) (N - 1) 0
    rw [hP_indep a b] at hM
    have he1 : eval2 a b (0 + ((N - 1 : Nat) : Int)) = a := by
      dsimp only [eval2]
      rw [show (0 : Int) + ((N - 1 : Nat) : Int) = (N : Int) - 1 by omega,
          setCell_ne _ _ (by omega), setCell_self]
    have he2 : eval2 a b (0 + ((N - 1 : Nat) : Int) + 1) = b := by
      dsimp only [eval2]
      rw [show (0 : Int) + ((N - 1 : Nat) : Int) + 1 = (N : Int) by omega, setCell_self]
    rw [he1, he2] at hM
    rw [hM]; rfl
  unfold rightCornerSecondDiff; dsimp only
  change xor (xor (evol (eval2 false false) N 0) (evol (eval2 false true) N 0))
             (xor (evol (eval2 true false) N 0) (evol (eval2 true true) N 0)) = true ↔ _
  rw [hapex false false, hapex false true, hapex true false, hapex true true, hcancel,
      hd_eq false false, hd_eq false true, hd_eq true false, hd_eq true true]
  have hiff := antidiag_transducer_dichotomy (adWord x (N - 1) 0)
  have hall_iff : (∀ p ∈ adWord x (N - 1) 0, p = (false, false) ∨ p = (true, true)) ↔
      (∀ s, s < N - 1 → evol x s ((N : Int) - 3 - (s : Int)) = evol x s ((N : Int) - 2 - (s : Int))) := by
    unfold adWord
    constructor
    · intro h s hs
      have hm := h (evol x s (0 + ((N - 1 : Nat) : Int) - 2 - (s : Int)),
                    evol x s (0 + ((N - 1 : Nat) : Int) - 1 - (s : Int)))
        (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
      rw [show (0 : Int) + ((N - 1 : Nat) : Int) - 2 - (s : Int) = (N : Int) - 3 - (s : Int) by omega,
          show (0 : Int) + ((N - 1 : Nat) : Int) - 1 - (s : Int) = (N : Int) - 2 - (s : Int) by omega] at hm
      rcases hm with h1 | h1 <;> (injection h1 with ha hb; rw [ha, hb])
    · intro h p hp
      rw [List.mem_map] at hp; obtain ⟨s, hs, rfl⟩ := hp; rw [List.mem_range] at hs
      have heq := h s hs
      rw [show (0 : Int) + ((N - 1 : Nat) : Int) - 2 - (s : Int) = (N : Int) - 3 - (s : Int) by omega,
          show (0 : Int) + ((N - 1 : Nat) : Int) - 1 - (s : Int) = (N : Int) - 2 - (s : Int) by omega, heq]
      cases evol x s ((N : Int) - 2 - (s : Int)) <;> simp
  rw [← hall_iff]
  by_cases hP : ∀ p ∈ adWord x (N - 1) 0, p = (false, false) ∨ p = (true, true)
  · constructor
    · intro _; exact hP
    · intro _
      rw [hiff.1 hP (false, false), hiff.1 hP (false, true),
          hiff.1 hP (true, false), hiff.1 hP (true, true)]
      unfold isNonZeroPair; cases parity11 (adWord x (N - 1) 0) <;> rfl
  · constructor
    · intro htrue
      rw [hiff.2 hP (false, false) (false, true), hiff.2 hP (true, false) (true, true)] at htrue
      cases ha : isNonZeroPair (M_ad (adWord x (N - 1) 0) (false, true)) <;>
      cases hb : isNonZeroPair (M_ad (adWord x (N - 1) 0) (true, true)) <;>
      rw [ha, hb] at htrue <;> cases htrue
    · intro h; exact absurd h hP

/-- Embed a `(2 * t + 1)`-bit prefix `w` into `Int → Bool` on `[-(t + 1), t)` (for cone horizon `t + 1`). -/
def prefixRow (t : Nat) (w : Fin (2 ^ (2 * t + 1))) (p : Int) : Bool :=
  if h : -(((t + 1 : Nat) : Int)) ≤ p ∧ p < (t : Int) then
    Rule30ConeNoiseStability.wordBitFin w ⟨(p + ((t + 1 : Nat) : Int)).toNat, by omega⟩
  else false

private theorem headBit_prepend' {m : Nat} (b : Bool) (w : Fin (2 ^ m)) :
    Rule30ConeNoiseStability.headBit (Rule30ConeNoiseStability.prependBit b w) = b := by
  dsimp only [Rule30ConeNoiseStability.headBit, Rule30ConeNoiseStability.prependBit]
  have hw := w.isLt; cases b <;> simp <;> omega

private theorem edgeDst_prepend' {m : Nat} (b : Bool) (w : Fin (2 ^ m)) :
    Rule30ConeNoiseStability.edgeDst (Rule30ConeNoiseStability.prependBit b w) = w := by
  apply Fin.ext
  dsimp only [Rule30ConeNoiseStability.edgeDst, Rule30ConeNoiseStability.prependBit]
  have hw := w.isLt
  cases b
  · simp [Nat.mod_eq_of_lt hw]
  · simp only [↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hw]

private theorem prepend_append_comm' {m : Nat} (a : Bool) (w : Fin (2 ^ m)) (d : Bool) :
    Rule30ConeNoiseStability.prependBit a (Rule30ConeNoiseStability.appendBit w d) =
      Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit a w) d := by
  apply Fin.ext
  dsimp only [Rule30ConeNoiseStability.prependBit, Rule30ConeNoiseStability.appendBit]
  rw [Nat.pow_succ]; cases a <;> cases d <;> simp <;> omega

private theorem countPow2_congr' : ∀ (L : Nat) (p q : Fin (2 ^ L) → Bool),
    (∀ u, p u = q u) → Rule30ConeNoiseStability.countPow2 L p = Rule30ConeNoiseStability.countPow2 L q
  | 0, _, _, h => by dsimp only [Rule30ConeNoiseStability.countPow2]; rw [h]
  | L + 1, _, _, h => by
    dsimp only [Rule30ConeNoiseStability.countPow2]
    rw [countPow2_congr' L _ _ (fun u => h _), countPow2_congr' L _ _ (fun u => h _)]

private theorem countPow2_zero' : ∀ (L : Nat),
    Rule30ConeNoiseStability.countPow2 L (fun _ => false) = 0
  | 0 => rfl
  | L + 1 => by dsimp only [Rule30ConeNoiseStability.countPow2]; rw [countPow2_zero' L]

private theorem countPow2_append' : ∀ (L : Nat) (p : Fin (2 ^ (L + 1)) → Bool),
    Rule30ConeNoiseStability.countPow2 (L + 1) p =
      Rule30ConeNoiseStability.countPow2 L (fun w => p (Rule30ConeNoiseStability.appendBit w false)) +
      Rule30ConeNoiseStability.countPow2 L (fun w => p (Rule30ConeNoiseStability.appendBit w true))
  | 0, _ => rfl
  | L + 1, p => by
    change Rule30ConeNoiseStability.countPow2 (L + 1) (fun u => p (Rule30ConeNoiseStability.prependBit false u)) +
           Rule30ConeNoiseStability.countPow2 (L + 1) (fun u => p (Rule30ConeNoiseStability.prependBit true u)) =
      (Rule30ConeNoiseStability.countPow2 L (fun u => p (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit false u) false)) +
       Rule30ConeNoiseStability.countPow2 L (fun u => p (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit true u) false))) +
      (Rule30ConeNoiseStability.countPow2 L (fun u => p (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit false u) true)) +
       Rule30ConeNoiseStability.countPow2 L (fun u => p (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit true u) true)))
    rw [countPow2_append' L (fun u => p (Rule30ConeNoiseStability.prependBit false u)),
        countPow2_append' L (fun u => p (Rule30ConeNoiseStability.prependBit true u))]
    have h00 : (fun w => p (Rule30ConeNoiseStability.prependBit false (Rule30ConeNoiseStability.appendBit w false))) =
        (fun u => p (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit false u) false)) := by
      funext u; rw [prepend_append_comm']
    have h01 : (fun w => p (Rule30ConeNoiseStability.prependBit false (Rule30ConeNoiseStability.appendBit w true))) =
        (fun u => p (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit false u) true)) := by
      funext u; rw [prepend_append_comm']
    have h10 : (fun w => p (Rule30ConeNoiseStability.prependBit true (Rule30ConeNoiseStability.appendBit w false))) =
        (fun u => p (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit true u) false)) := by
      funext u; rw [prepend_append_comm']
    have h11 : (fun w => p (Rule30ConeNoiseStability.prependBit true (Rule30ConeNoiseStability.appendBit w true))) =
        (fun u => p (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.prependBit true u) true)) := by
      funext u; rw [prepend_append_comm']
    rw [h00, h01, h10, h11]; omega

private theorem prepend_head_edgeDst' {L : Nat} (w : Fin (2 ^ (L + 1))) :
    w = Rule30ConeNoiseStability.prependBit
      (Rule30ConeNoiseStability.headBit w) (Rule30ConeNoiseStability.edgeDst w) := by
  apply Fin.ext
  dsimp only [Rule30ConeNoiseStability.prependBit, Rule30ConeNoiseStability.headBit, Rule30ConeNoiseStability.edgeDst]
  have hlt : w.val < 2 ^ L * 2 := by
    have h0 := w.isLt
    have hp : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
    omega
  by_cases h : 2 ^ L ≤ w.val
  · simp only [decide_eq_true h, ↓reduceIte]
    have hq : w.val / 2 ^ L = 1 := by
      have hm := Nat.mod_add_div w.val (2 ^ L)
      have hmod := Nat.mod_lt w.val (Nat.two_pow_pos L)
      rcases hqv : w.val / 2 ^ L with _ | _ | d
      · rw [hqv] at hm; omega
      · rfl
      · rw [hqv] at hm; have := Nat.mul_le_mul_left (2 ^ L) (by omega : 2 ≤ d + 1 + 1); omega
    have hm := Nat.mod_add_div w.val (2 ^ L); rw [hq] at hm; omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem flipCoord_last' : ∀ (L : Nat) (w : Fin (2 ^ L)) (b : Bool),
    Rule30ConeNoiseStability.flipCoord ⟨L, Nat.lt_succ_self L⟩ (Rule30ConeNoiseStability.appendBit w b) =
      Rule30ConeNoiseStability.appendBit w (!b)
  | 0, w, b => by
    have hw0 : w = ⟨0, by decide⟩ := Fin.ext (by have := w.isLt; omega)
    subst hw0; cases b <;> rfl
  | L + 1, w, b => by
    have hw_eq := prepend_head_edgeDst' w
    conv => lhs; rw [hw_eq, ← prepend_append_comm']
    dsimp only [Rule30ConeNoiseStability.flipCoord]
    rw [headBit_prepend', edgeDst_prepend', flipCoord_last' L (Rule30ConeNoiseStability.edgeDst w) b,
        prepend_append_comm', ← hw_eq]

private theorem wordBitFin_appendBit : ∀ (L : Nat) (w : Fin (2 ^ L)) (d : Bool) (i : Fin (L + 1)),
    Rule30ConeNoiseStability.wordBitFin (Rule30ConeNoiseStability.appendBit w d) i =
      if h : i.val < L then Rule30ConeNoiseStability.wordBitFin w ⟨i.val, h⟩ else d
  | 0, w, d, ⟨0, _⟩ => by
    have hw0 : w = ⟨0, by decide⟩ := Fin.ext (by have := w.isLt; omega)
    subst hw0; cases d <;> rfl
  | L + 1, w, d, ⟨iv, hiv⟩ => by
    have hw_eq := prepend_head_edgeDst' w
    conv => lhs; rw [hw_eq, ← prepend_append_comm']
    cases iv with
    | zero =>
      dsimp only [Rule30ConeNoiseStability.wordBitFin]
      rw [headBit_prepend']; simp
    | succ j =>
      dsimp only [Rule30ConeNoiseStability.wordBitFin]
      rw [edgeDst_prepend', wordBitFin_appendBit L (Rule30ConeNoiseStability.edgeDst w) d ⟨j, by omega⟩]
      by_cases hj : j < L
      · simp [hj, show j + 1 < L + 1 by omega]
      · simp [hj, show ¬ (j + 1 < L + 1) by omega]

private theorem spatialStepWord_bit : ∀ (k : Nat) (u : Fin (2 ^ (k + 2))) (x : Int → Bool) (lo : Int),
    (∀ i : Fin (k + 2), Rule30ConeNoiseStability.wordBitFin u i = x (lo + (i.val : Int))) →
    ∀ i : Fin k, Rule30ConeNoiseStability.wordBitFin (Rule30ConeNoiseStability.spatialStepWord k u) i =
      evol x 1 (lo + 1 + (i.val : Int))
  | 0, _, _, _, _, i => nomatch i
  | k + 1, u, x, lo, hu, ⟨iv, hiv⟩ => by
    dsimp only [Rule30ConeNoiseStability.spatialStepWord]
    cases iv with
    | zero =>
      dsimp only [Rule30ConeNoiseStability.wordBitFin]
      rw [headBit_prepend']
      have h0 : Rule30ConeNoiseStability.headBit u = x lo := by
        simpa [Rule30ConeNoiseStability.wordBitFin] using hu ⟨0, by omega⟩
      have h1 : Rule30ConeNoiseStability.headBit (Rule30ConeNoiseStability.edgeDst u) = x (lo + 1) := by
        simpa [Rule30ConeNoiseStability.wordBitFin] using hu ⟨1, by omega⟩
      have h2 : Rule30ConeNoiseStability.headBit (Rule30ConeNoiseStability.edgeDst (Rule30ConeNoiseStability.edgeDst u)) = x (lo + 2) := by
        simpa [Rule30ConeNoiseStability.wordBitFin] using hu ⟨2, by omega⟩
      rw [h0, h1, h2]
      dsimp only [evol]
      rw [show lo + 1 + ((0 : Nat) : Int) - 1 = lo by omega,
          show lo + 1 + ((0 : Nat) : Int) = lo + 1 by omega,
          show lo + 1 + 1 = lo + 2 by omega]
    | succ j =>
      dsimp only [Rule30ConeNoiseStability.wordBitFin]
      rw [edgeDst_prepend']
      have hsub : ∀ i : Fin (k + 2),
          Rule30ConeNoiseStability.wordBitFin (Rule30ConeNoiseStability.edgeDst u) i = x ((lo + 1) + (i.val : Int)) := by
        intro i
        have hi := hu ⟨i.val + 1, by omega⟩
        dsimp only [Rule30ConeNoiseStability.wordBitFin] at hi
        rw [hi]; congr 1; omega
      rw [spatialStepWord_bit k (Rule30ConeNoiseStability.edgeDst u) x (lo + 1) hsub ⟨j, by omega⟩]
      rw [show lo + 1 + 1 + (j : Int) = lo + 1 + ((j + 1 : Nat) : Int) by omega]

private theorem coneApex_eq_evol : ∀ (m : Nat) (u : Fin (2 ^ (2 * m + 1))) (x : Int → Bool) (c : Int),
    (∀ i : Fin (2 * m + 1), Rule30ConeNoiseStability.wordBitFin u i = x (c - (m : Int) + (i.val : Int))) →
    Rule30ConeNoiseStability.coneApex m u = evol x m c
  | 0, u, x, c, hu => by
    dsimp only [Rule30ConeNoiseStability.coneApex, evol]
    have h0 := hu ⟨0, by omega⟩
    dsimp only [Rule30ConeNoiseStability.wordBitFin] at h0
    rw [h0]; congr 1; omega
  | m + 1, u, x, c, hu => by
    dsimp only [Rule30ConeNoiseStability.coneApex]
    have hstep := spatialStepWord_bit (2 * m + 1) u x (c - ((m + 1 : Nat) : Int)) hu
    have hsub : ∀ i : Fin (2 * m + 1),
        Rule30ConeNoiseStability.wordBitFin (Rule30ConeNoiseStability.spatialStepWord (2 * m + 1) u) i =
          evol x 1 (c - (m : Int) + (i.val : Int)) := by
      intro i; rw [hstep i]; congr 1; omega
    rw [coneApex_eq_evol m (Rule30ConeNoiseStability.spatialStepWord (2 * m + 1) u) (evol x 1) c hsub,
        evol_add_step x 1 m c, show 1 + m = m + 1 by omega]

/-- Translating `Rule30ConeNoiseStability.eastern_or_collapse_and_penultimate_influence_law`
through `coneApex_east_or` shows that for every `t : Nat`, exactly `2 ^ (t + 1)` of the
`2 ^ (2 * t + 1)` prefixes `w` satisfy `rightCornerSecondDiff (t + 1) (prefixRow t w) = true`. -/
theorem nonconst_prefix_count_of_east_influence (t : Nat) :
    Rule30ConeNoiseStability.countPow2 (2 * t + 1)
      (fun w => rightCornerSecondDiff (t + 1) (prefixRow t w)) = 2 ^ (t + 1) := by
  have hlaw := (Rule30ConeNoiseStability.eastern_or_collapse_and_penultimate_influence_law t).2.1
  have hbridge : ∀ (w : Fin (2 ^ (2 * t + 1))) (a b : Bool),
      Rule30ConeNoiseStability.coneApex (t + 1)
        (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w a) b) =
      evol (setCell (setCell (prefixRow t w) (((t + 1 : Nat) : Int) - 1) a) ((t + 1 : Nat) : Int) b) (t + 1) 0 := by
    intro w a b
    apply coneApex_eq_evol (t + 1) _ _ 0
    intro i
    rw [wordBitFin_appendBit (2 * t + 2) (Rule30ConeNoiseStability.appendBit w a) b i]
    by_cases h1 : i.val < 2 * t + 2
    · simp only [h1, ↓reduceDIte]
      rw [wordBitFin_appendBit (2 * t + 1) w a ⟨i.val, h1⟩]
      by_cases h2 : i.val < 2 * t + 1
      · simp only [h2, ↓reduceDIte]
        rw [setCell_ne _ _ (by omega), setCell_ne _ _ (by omega)]
        unfold prefixRow
        have hin : -(((t + 1 : Nat) : Int)) ≤ (0 : Int) - ((t + 1 : Nat) : Int) + (i.val : Int) ∧
            (0 : Int) - ((t + 1 : Nat) : Int) + (i.val : Int) < (t : Int) := by omega
        simp only [hin]
        congr 1; apply Fin.ext; dsimp only; omega
      · have hieq : i.val = 2 * t + 1 := by omega
        simp only [h2, ↓reduceDIte]
        rw [setCell_ne _ _ (by omega),
            show (0 : Int) - ((t + 1 : Nat) : Int) + (i.val : Int) = ((t + 1 : Nat) : Int) - 1 by omega,
            setCell_self]
    · have hieq : i.val = 2 * t + 2 := by omega
      simp only [h1, ↓reduceDIte]
      rw [show (0 : Int) - ((t + 1 : Nat) : Int) + (i.val : Int) = ((t + 1 : Nat) : Int) by omega,
          setCell_self]
  have hfc : ∀ (u : Fin (2 ^ (2 * t + 2))) (b : Bool),
      Rule30ConeNoiseStability.flipCoord ⟨2 * t + 2, by omega⟩ (Rule30ConeNoiseStability.appendBit u b) =
        Rule30ConeNoiseStability.appendBit u (!b) :=
    fun u b => flipCoord_last' (2 * t + 2) u b
  unfold Rule30ConeNoiseStability.coordInfluence at hlaw
  rw [countPow2_append' (2 * t + 2), countPow2_append' (2 * t + 1), countPow2_append' (2 * t + 1)] at hlaw
  have h10 : Rule30ConeNoiseStability.countPow2 (2 * t + 1)
      (fun w => decide (Rule30ConeNoiseStability.coneApex (t + 1)
          (Rule30ConeNoiseStability.flipCoord ⟨2 * t + 2, by omega⟩
            (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w true) false)) ≠
        Rule30ConeNoiseStability.coneApex (t + 1)
          (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w true) false))) = 0 := by
    rw [← countPow2_zero' (2 * t + 1)]
    apply countPow2_congr'; intro w
    rw [hfc]; simp only [Bool.not_false]
    rw [Rule30ConeNoiseStability.coneApex_east_or t w true true,
        Rule30ConeNoiseStability.coneApex_east_or t w true false]; simp
  have h11 : Rule30ConeNoiseStability.countPow2 (2 * t + 1)
      (fun w => decide (Rule30ConeNoiseStability.coneApex (t + 1)
          (Rule30ConeNoiseStability.flipCoord ⟨2 * t + 2, by omega⟩
            (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w true) true)) ≠
        Rule30ConeNoiseStability.coneApex (t + 1)
          (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w true) true))) = 0 := by
    rw [← countPow2_zero' (2 * t + 1)]
    apply countPow2_congr'; intro w
    rw [hfc]; simp only [Bool.not_true]
    rw [Rule30ConeNoiseStability.coneApex_east_or t w true false,
        Rule30ConeNoiseStability.coneApex_east_or t w true true]; simp
  have h00 : Rule30ConeNoiseStability.countPow2 (2 * t + 1)
      (fun w => decide (Rule30ConeNoiseStability.coneApex (t + 1)
          (Rule30ConeNoiseStability.flipCoord ⟨2 * t + 2, by omega⟩
            (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w false) false)) ≠
        Rule30ConeNoiseStability.coneApex (t + 1)
          (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w false) false))) =
      Rule30ConeNoiseStability.countPow2 (2 * t + 1) (fun w => rightCornerSecondDiff (t + 1) (prefixRow t w)) := by
    apply countPow2_congr'; intro w
    rw [hfc]; simp only [Bool.not_false]
    rw [hbridge w false true, hbridge w false false,
        rightCornerSecondDiff_eq_east_flip (t + 1) (by omega) (prefixRow t w)]
    cases evol (setCell (setCell (prefixRow t w) (((t + 1 : Nat) : Int) - 1) false) ((t + 1 : Nat) : Int) false) (t + 1) 0 <;>
    cases evol (setCell (setCell (prefixRow t w) (((t + 1 : Nat) : Int) - 1) false) ((t + 1 : Nat) : Int) true) (t + 1) 0 <;>
    decide
  have h01 : Rule30ConeNoiseStability.countPow2 (2 * t + 1)
      (fun w => decide (Rule30ConeNoiseStability.coneApex (t + 1)
          (Rule30ConeNoiseStability.flipCoord ⟨2 * t + 2, by omega⟩
            (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w false) true)) ≠
        Rule30ConeNoiseStability.coneApex (t + 1)
          (Rule30ConeNoiseStability.appendBit (Rule30ConeNoiseStability.appendBit w false) true))) =
      Rule30ConeNoiseStability.countPow2 (2 * t + 1) (fun w => rightCornerSecondDiff (t + 1) (prefixRow t w)) := by
    apply countPow2_congr'; intro w
    rw [hfc]; simp only [Bool.not_true]
    rw [hbridge w false false, hbridge w false true,
        rightCornerSecondDiff_eq_east_flip (t + 1) (by omega) (prefixRow t w)]
    cases evol (setCell (setCell (prefixRow t w) (((t + 1 : Nat) : Int) - 1) false) ((t + 1 : Nat) : Int) false) (t + 1) 0 <;>
    cases evol (setCell (setCell (prefixRow t w) (((t + 1 : Nat) : Int) - 1) false) ((t + 1 : Nat) : Int) true) (t + 1) 0 <;>
    decide
  have hpow : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h00, h01, h10, h11, hpow] at hlaw
  omega

private def leftDiag9 : Nat → Nat → Bool
  | 0, r => r == 0
  | t + 1, r =>
    let a := if 2 ≤ r then leftDiag9 t (r - 2) else false
    let b := if 1 ≤ r then leftDiag9 t (r - 1) else false
    let c := leftDiag9 t r
    rule a b c

private theorem leftDiag9_per4 (t : Nat) (ht : 2 ≤ t) (r : Nat) (hr : r ≤ 8) :
    leftDiag9 (t + 4) r = leftDiag9 t r := by
  have hbase : ∀ r, r ≤ 8 → leftDiag9 6 r = leftDiag9 2 r := by
    intro r hr
    have hchk : (List.range 9).all (fun r => leftDiag9 6 r == leftDiag9 2 r) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega)))
  obtain ⟨k, rfl⟩ : ∃ k, t = 2 + k := ⟨t - 2, by omega⟩
  induction k generalizing r with
  | zero => exact hbase r hr
  | succ k ih =>
    rw [show 2 + (k + 1) + 4 = (2 + k + 4) + 1 by omega, show 2 + (k + 1) = (2 + k) + 1 by omega]
    conv => lhs; rw [leftDiag9]
    conv => rhs; rw [leftDiag9]
    rw [ih r hr (by omega)]
    by_cases h1 : 1 ≤ r
    · simp only [h1, ↓reduceIte]
      rw [ih (r - 1) (by omega) (by omega)]
      by_cases h2 : 2 ≤ r
      · simp only [h2, ↓reduceIte]
        rw [ih (r - 2) (by omega) (by omega)]
      · simp only [h2, ↓reduceIte]
    · simp only [h1, show ¬ (2 ≤ r) by omega, ↓reduceIte]

private theorem leftDiag9_mod4 (t : Nat) (ht : 2 ≤ t) (r : Nat) (hr : r ≤ 8) :
    leftDiag9 t r = leftDiag9 (2 + (t - 2) % 4) r := by
  have hmul : ∀ q s, 2 ≤ s → leftDiag9 (s + 4 * q) r = leftDiag9 s r := by
    intro q; induction q with
    | zero => intro s _; simp
    | succ q ih =>
      intro s hs
      rw [show s + 4 * (q + 1) = (s + 4 * q) + 4 by omega, leftDiag9_per4 _ (by omega) r hr, ih s hs]
  have hdiv : t = (2 + (t - 2) % 4) + 4 * ((t - 2) / 4) := by
    have := Nat.div_add_mod (t - 2) 4; omega
  conv => lhs; rw [hdiv]
  exact hmul ((t - 2) / 4) (2 + (t - 2) % 4) (by omega)

private theorem coneZ_single_seed_leftDiag9 (cfg : Nat → Bool) (b t : Nat)
    (hcfg : ∀ j, b - 2 * t ≤ j → cfg j = (j == b))
    (hb : 2 * t ≤ b) (r : Nat) (hr : r ≤ 8) :
    coneZ cfg t (b - 2 * t + r) = leftDiag9 t r := by
  induction t generalizing r with
  | zero =>
    simp only [Nat.mul_zero, Nat.sub_zero, coneZ, leftDiag9]
    rw [hcfg (b + r) (by omega)]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [beq_false_of_ne (show b + r ≠ b by omega), beq_false_of_ne hr0]
  | succ t ih =>
    simp only [coneZ, leftDiag9]
    have hsub : ∀ j, b - 2 * t ≤ j → cfg j = (j == b) := fun j hj => hcfg j (by omega)
    have h0 : coneZ cfg t (b - 2 * (t + 1) + r) = if 2 ≤ r then leftDiag9 t (r - 2) else false := by
      by_cases h2 : 2 ≤ r
      · simp only [h2, ↓reduceIte]
        rw [show b - 2 * (t + 1) + r = b - 2 * t + (r - 2) by omega]
        exact ih hsub (by omega) (r - 2) (by omega)
      · simp only [h2, ↓reduceIte]
        rw [coneZ_cone_agree_off cfg (fun _ => false) t _ (fun s hs => by
          rw [hcfg _ (by omega)]; simp [show b - 2 * (t + 1) + r + s ≠ b by omega]), coneZ_all_false]
    have h1 : coneZ cfg t (b - 2 * (t + 1) + r + 1) = if 1 ≤ r then leftDiag9 t (r - 1) else false := by
      by_cases h1r : 1 ≤ r
      · simp only [h1r, ↓reduceIte]
        rw [show b - 2 * (t + 1) + r + 1 = b - 2 * t + (r - 1) by omega]
        exact ih hsub (by omega) (r - 1) (by omega)
      · simp only [h1r, ↓reduceIte]
        rw [coneZ_cone_agree_off cfg (fun _ => false) t _ (fun s hs => by
          rw [hcfg _ (by omega)]; simp [show b - 2 * (t + 1) + r + 1 + s ≠ b by omega]), coneZ_all_false]
    have h2 : coneZ cfg t (b - 2 * (t + 1) + r + 2) = leftDiag9 t r := by
      rw [show b - 2 * (t + 1) + r + 2 = b - 2 * t + r by omega]
      exact ih hsub (by omega) r hr
    rw [h0, h1, h2]

/-! ## Section 2: Zero-diagonal (`G_0`) uniqueness, closed-form solitons, and non-injectivity -/

/-- Zero-diagonal (`G_0`) solution predicate on `Rule30Realization.evol` for even input bits
`e : Nat → Bool`: `x (2 * k - N) = e k` for `k < N`, `x p = false` for `p ≥ N`, and the
penultimate anti-diagonal `evol x t (N - 1 - t)` vanishes for all `t < N` (the eastern-flip
closing-border condition of `Rule30ChiralConeCircuits.chiral_closing_border_and_odd_seed_shielding`). -/
def IsG0Solution (N : Nat) (e : Nat → Bool) (x : Int → Bool) : Prop :=
  (∀ k, k < N → x (2 * (k : Int) - (N : Int)) = e k) ∧
  (∀ p : Int, (N : Int) ≤ p → x p = false) ∧
  (∀ t, t < N → evol x t ((N : Int) - 1 - (t : Int)) = false)

/-- Any two solutions of `IsG0Solution N e` agree at every site `p ≥ 1 - N`. -/
theorem g0_solution_unique (N : Nat) (e : Nat → Bool) (x₁ x₂ : Int → Bool)
    (h1 : IsG0Solution N e x₁) (h2 : IsG0Solution N e x₂) :
    ∀ p : Int, 1 - (N : Int) ≤ p → x₁ p = x₂ p := by
  let cfg₁ : Nat → Bool := fun k => x₁ ((k : Int) - (N : Int))
  let cfg₂ : Nat → Bool := fun k => x₂ ((k : Int) - (N : Int))
  have hrl : ∀ d, ∀ j, 1 ≤ j → 2 * N ≤ j + d → cfg₁ j = cfg₂ j := by
    intro d; induction d with
    | zero =>
      intro j _ hge
      dsimp only [cfg₁, cfg₂]
      rw [h1.2.1 _ (by omega), h2.2.1 _ (by omega)]
    | succ d ih =>
      intro j hj hle
      by_cases hge : 2 * N ≤ j
      · dsimp only [cfg₁, cfg₂]; rw [h1.2.1 _ (by omega), h2.2.1 _ (by omega)]
      · by_cases hev : j % 2 = 0
        · dsimp only [cfg₁, cfg₂]
          have hjeq : (j : Int) - (N : Int) = 2 * ((j / 2 : Nat) : Int) - (N : Int) := by omega
          rw [hjeq, h1.1 (j / 2) (by omega), h2.1 (j / 2) (by omega)]
        · let t := (2 * N - 1 - j) / 2
          have hj_eq : j = 2 * N - 1 - 2 * t := by omega
          have htN : t < N := by omega
          have hz1 : coneZ cfg₁ t j = false := by
            rw [coneZ_eq_evol_centered x₁ N t j,
                show (j : Int) + (t : Int) - (N : Int) = (N : Int) - 1 - (t : Int) by omega]
            exact h1.2.2 t htN
          have hz2 : coneZ cfg₂ t j = false := by
            rw [coneZ_eq_evol_centered x₂ N t j,
                show (j : Int) + (t : Int) - (N : Int) = (N : Int) - 1 - (t : Int) by omega]
            exact h2.2.2 t htN
          rw [coneZ_eq_xorSum] at hz1 hz2
          have hsum : xorSum (fun s => coneZ cfg₁ s (j + 1) || coneZ cfg₁ s (j + 2)) t =
              xorSum (fun s => coneZ cfg₂ s (j + 1) || coneZ cfg₂ s (j + 2)) t := by
            apply xorSum_congr; intro s _
            rw [coneZ_cone_agree_off cfg₁ cfg₂ s (j + 1) (fun r _ => ih (j + 1 + r) (by omega) (by omega)),
                coneZ_cone_agree_off cfg₁ cfg₂ s (j + 2) (fun r _ => ih (j + 2 + r) (by omega) (by omega))]
          rw [hsum] at hz1
          cases hA : cfg₁ j <;> cases hB : cfg₂ j <;> rw [hA] at hz1 <;> rw [hB] at hz2 <;>
            cases hS : xorSum (fun s => coneZ cfg₂ s (j + 1) || coneZ cfg₂ s (j + 2)) t <;>
            rw [hS] at hz1 hz2 <;>
            first | exact absurd hz1 (by decide) | exact absurd hz2 (by decide)
  intro p hp
  have hj : 1 ≤ (p + (N : Int)).toNat := by omega
  have hpeq : (((p + (N : Int)).toNat : Int) - (N : Int)) = p := by omega
  have h := hrl (2 * N) (p + (N : Int)).toNat hj (by omega)
  dsimp only [cfg₁, cfg₂] at h
  rwa [hpeq] at h

/-- Weight-1 even input `e^{(r)}`: single `1` at `k = N - r` (site `N - 2 * r`). -/
def evenE (N r : Nat) (k : Nat) : Bool := (k == N - r)

/-- Closed-form `r = 1` diagonal soliton (`N ≥ 2`): black at `N - 2` and `N - 3`. -/
def solR1 (N : Nat) (p : Int) : Bool := (p == (N : Int) - 2) || (p == (N : Int) - 3)

/-- Closed-form `r = 3` height-4 extinction strip (`N ≥ 4`). -/
def solR3 (N : Nat) (p : Int) : Bool :=
  if -(N : Int) ≤ p ∧ p < (N : Int) then
    let k := ((N : Int) - p).toNat
    if k == 6 then true
    else if 7 ≤ k then (k % 6 == 1) || (k % 6 == 5)
    else false
  else false

/-- Closed-form `r = 4` forward single-seed cone (`N ≥ 5`): single `1` at `N - 8`. -/
def solR4 (N : Nat) (p : Int) : Bool := (p == (N : Int) - 8)

private def solR1Nat (N j : Nat) : Bool := (j == 2 * N - 2) || (j == 2 * N - 3)

private def solR3Nat (N j : Nat) : Bool :=
  if j < 2 * N then
    let k := 2 * N - j
    if k == 6 then true
    else if 7 ≤ k then (k % 6 == 1) || (k % 6 == 5)
    else false
  else false

private def solR4Nat (N j : Nat) : Bool := (j == 2 * N - 8)

private theorem solR1_shift (N : Nat) (hN : 2 ≤ N) :
    (fun k : Nat => solR1 N ((k : Int) - (N : Int))) = solR1Nat N := by
  funext k; unfold solR1 solR1Nat
  have h1 : ((k : Int) - (N : Int) == (N : Int) - 2) = (k == 2 * N - 2) := by
    by_cases h : k = 2 * N - 2
    · subst h; rw [show ((2 * N - 2 : Nat) : Int) - (N : Int) = (N : Int) - 2 by omega]; simp
    · rw [beq_false_of_ne h, beq_false_of_ne (show (k : Int) - (N : Int) ≠ (N : Int) - 2 by omega)]
  have h2 : ((k : Int) - (N : Int) == (N : Int) - 3) = (k == 2 * N - 3) := by
    by_cases h : k = 2 * N - 3
    · subst h; rw [show ((2 * N - 3 : Nat) : Int) - (N : Int) = (N : Int) - 3 by omega]; simp
    · rw [beq_false_of_ne h, beq_false_of_ne (show (k : Int) - (N : Int) ≠ (N : Int) - 3 by omega)]
  rw [h1, h2]

private theorem solR3_shift (N : Nat) :
    (fun k : Nat => solR3 N ((k : Int) - (N : Int))) = solR3Nat N := by
  funext k; unfold solR3 solR3Nat
  have h1 : -(N : Int) ≤ (k : Int) - (N : Int) := by omega
  by_cases hk : k < 2 * N
  · have h2 : (k : Int) - (N : Int) < (N : Int) := by omega
    simp only [h1, h2, and_self, hk, ↓reduceIte]
    have hto : ((N : Int) - ((k : Int) - (N : Int))).toNat = 2 * N - k := by omega
    rw [hto]
  · have h2 : ¬ ((k : Int) - (N : Int) < (N : Int)) := by omega
    simp [h1, h2, hk]

private theorem solR4_shift (N : Nat) (hN : 5 ≤ N) :
    (fun k : Nat => solR4 N ((k : Int) - (N : Int))) = solR4Nat N := by
  funext k; unfold solR4 solR4Nat
  by_cases h : k = 2 * N - 8
  · subst h; rw [show ((2 * N - 8 : Nat) : Int) - (N : Int) = (N : Int) - 8 by omega]; simp
  · rw [beq_false_of_ne h, beq_false_of_ne (show (k : Int) - (N : Int) ≠ (N : Int) - 8 by omega)]

private theorem solR1_isG0 (N : Nat) (hN : 2 ≤ N) : IsG0Solution N (evenE N 1) (solR1 N) := by
  have hZ : ∀ t j, j + 2 * t ≤ 2 * N - 1 →
      coneZ (solR1Nat N) t j = ((j + 2 * t == 2 * N - 2) || (j + 2 * t == 2 * N - 3)) := by
    intro t; induction t with
    | zero => intro j _; simp [coneZ, solR1Nat]
    | succ t ih =>
      intro j hj
      simp only [coneZ, rule, ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega)]
      have hb0 : ∀ x y : Nat, x ≠ y → (x == y) = false := fun x y h => by simp [h]
      have hb1 : ∀ x y : Nat, x = y → (x == y) = true := fun x y h => by simp [h]
      have h1 : j + 2 * t ≠ 2 * N - 2 := by omega
      by_cases h2 : j + 2 * t = 2 * N - 3
      · rw [hb0 _ _ h1, hb1 _ _ h2, hb1 _ _ (show j + 1 + 2 * t = 2 * N - 2 by omega),
            hb0 _ _ (show j + 2 * (t + 1) ≠ 2 * N - 2 by omega),
            hb0 _ _ (show j + 2 * (t + 1) ≠ 2 * N - 3 by omega)]; rfl
      · by_cases h3 : j + 2 * t = 2 * N - 4
        · rw [hb0 _ _ h1, hb0 _ _ h2, hb1 _ _ (show j + 1 + 2 * t = 2 * N - 3 by omega),
              hb1 _ _ (show j + 2 * (t + 1) = 2 * N - 2 by omega)]; simp
        · by_cases h4 : j + 2 * t = 2 * N - 5
          · rw [hb0 _ _ h1, hb0 _ _ h2, hb1 _ _ (show j + 2 + 2 * t = 2 * N - 3 by omega),
                hb0 _ _ (show j + 2 * (t + 1) ≠ 2 * N - 2 by omega),
                hb1 _ _ (show j + 2 * (t + 1) = 2 * N - 3 by omega)]; simp
          · rw [hb0 _ _ h1, hb0 _ _ h2,
                hb0 _ _ (show j + 1 + 2 * t ≠ 2 * N - 2 by omega),
                hb0 _ _ (show j + 1 + 2 * t ≠ 2 * N - 3 by omega),
                hb0 _ _ (show j + 2 + 2 * t ≠ 2 * N - 2 by omega),
                hb0 _ _ (show j + 2 + 2 * t ≠ 2 * N - 3 by omega),
                hb0 _ _ (show j + 2 * (t + 1) ≠ 2 * N - 2 by omega),
                hb0 _ _ (show j + 2 * (t + 1) ≠ 2 * N - 3 by omega)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; unfold solR1 evenE
    by_cases hkeq : k = N - 1
    · subst hkeq; rw [show 2 * ((N - 1 : Nat) : Int) - (N : Int) = (N : Int) - 2 by omega]; simp
    · rw [beq_false_of_ne hkeq,
          beq_false_of_ne (show 2 * (k : Int) - (N : Int) ≠ (N : Int) - 2 by omega),
          beq_false_of_ne (show 2 * (k : Int) - (N : Int) ≠ (N : Int) - 3 by omega)]; rfl
  · intro p hp; unfold solR1; simp [show p ≠ (N : Int) - 2 by omega, show p ≠ (N : Int) - 3 by omega]
  · intro t ht
    have h := coneZ_eq_evol_centered (solR1 N) N t (2 * N - 1 - 2 * t)
    rw [solR1_shift N hN,
        show ((2 * N - 1 - 2 * t : Nat) : Int) + (t : Int) - (N : Int) = (N : Int) - 1 - (t : Int) by omega] at h
    rw [← h, hZ t _ (by omega)]
    simp [show 2 * N - 1 - 2 * t + 2 * t ≠ 2 * N - 2 by omega,
          show 2 * N - 1 - 2 * t + 2 * t ≠ 2 * N - 3 by omega]

private theorem solR3_isG0_and_extinct (N : Nat) (hN : 4 ≤ N) :
    IsG0Solution N (evenE N 3) (solR3 N) ∧
    (∀ p : Int, 4 - (N : Int) ≤ p → p ≤ (N : Int) - 5 → evol (solR3 N) 3 p = true) ∧
    (∀ t : Nat, ∀ p : Int, 4 ≤ t → (t : Int) + 1 - (N : Int) ≤ p → p ≤ (N : Int) - (t : Int) →
      evol (solR3 N) t p = false) := by
  have hrow1 : ∀ j, j + 2 ≤ 2 * N →
      coneZ (solR3Nat N) 1 j =
        let k := 2 * N - j
        if k < 6 then false
        else if k == 6 then true
        else if k == 7 then false
        else (k % 3 != 1) := by
    intro j hj
    simp only [coneZ, rule, solR3Nat]
    let k := 2 * N - j
    have hk2 : 2 ≤ k := by omega
    have h0 : j < 2 * N := by omega
    have h1 : j + 1 < 2 * N := by omega
    by_cases h2 : j + 2 < 2 * N
    · simp only [h0, h1, h2, ↓reduceIte, show 2 * N - (j + 1) = k - 1 by omega,
        show 2 * N - (j + 2) = k - 2 by omega]
      change xor (if k == 6 then true else if 7 ≤ k then (k % 6 == 1) || (k % 6 == 5) else false)
                 ((if k - 1 == 6 then true else if 7 ≤ k - 1 then ((k - 1) % 6 == 1) || ((k - 1) % 6 == 5) else false) ||
                  (if k - 2 == 6 then true else if 7 ≤ k - 2 then ((k - 2) % 6 == 1) || ((k - 2) % 6 == 5) else false)) =
             (if k < 6 then false else if k == 6 then true else if k == 7 then false else (k % 3 != 1))
      by_cases hk8 : k < 14
      · have hchk : ∀ k' : Nat, 2 ≤ k' → k' < 14 →
            xor (if k' == 6 then true else if 7 ≤ k' then (k' % 6 == 1) || (k' % 6 == 5) else false)
                ((if k' - 1 == 6 then true else if 7 ≤ k' - 1 then ((k' - 1) % 6 == 1) || ((k' - 1) % 6 == 5) else false) ||
                 (if k' - 2 == 6 then true else if 7 ≤ k' - 2 then ((k' - 2) % 6 == 1) || ((k' - 2) % 6 == 5) else false)) =
            (if k' < 6 then false else if k' == 6 then true else if k' == 7 then false else (k' % 3 != 1)) := by
          intro k' hlo hhi
          have hd : (List.range 14).all (fun m =>
            if m < 2 then true else
            (xor (if m == 6 then true else if 7 ≤ m then (m % 6 == 1) || (m % 6 == 5) else false)
                 ((if m - 1 == 6 then true else if 7 ≤ m - 1 then ((m - 1) % 6 == 1) || ((m - 1) % 6 == 5) else false) ||
                  (if m - 2 == 6 then true else if 7 ≤ m - 2 then ((m - 2) % 6 == 1) || ((m - 2) % 6 == 5) else false)) ==
             (if m < 6 then false else if m == 6 then true else if m == 7 then false else (m % 3 != 1)))) = true := by
            decide
          have hm := List.all_eq_true.mp hd k' (List.mem_range.mpr hhi)
          simp only [show ¬ (k' < 2) by omega, ↓reduceIte] at hm
          exact beq_iff_eq.mp hm
        exact hchk k hk2 hk8
      · have hn6 : (k == 6) = false := by simp [show k ≠ 6 by omega]
        have hn6_1 : (k - 1 == 6) = false := by simp [show k - 1 ≠ 6 by omega]
        have hn6_2 : (k - 2 == 6) = false := by simp [show k - 2 ≠ 6 by omega]
        have hn7 : (k == 7) = false := by simp [show k ≠ 7 by omega]
        simp only [hn6, hn6_1, hn6_2, hn7, Bool.false_eq_true, show 7 ≤ k by omega,
          show 7 ≤ k - 1 by omega, show 7 ≤ k - 2 by omega, show ¬ (k < 6) by omega, ↓reduceIte]
        have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
        rcases hmod with hm | hm | hm | hm | hm | hm <;>
          simp [hm, show (k - 1) % 6 = (k % 6 + 5) % 6 by omega,
                show (k - 2) % 6 = (k % 6 + 4) % 6 by omega,
                show k % 3 = (k % 6) % 3 by omega]
    · have hk2eq : 2 * N - j = 2 := by omega
      simp [h0, h1, h2, hk2eq, show 2 * N - (j + 1) = 1 by omega]
  have hrow2 : ∀ j, j + 4 ≤ 2 * N →
      coneZ (solR3Nat N) 2 j =
        let k := 2 * N - j
        if k < 6 then false
        else if k == 6 then true
        else if k == 7 then true
        else (k % 3 == 1) := by
    intro j hj
    rw [coneZ, rule, hrow1 j (by omega), hrow1 (j + 1) (by omega), hrow1 (j + 2) (by omega)]
    dsimp only; let k := 2 * N - j
    simp only [show 2 * N - (j + 1) = k - 1 by omega, show 2 * N - (j + 2) = k - 2 by omega]
    change xor (if k < 6 then false else if k == 6 then true else if k == 7 then false else (k % 3 != 1))
               ((if k - 1 < 6 then false else if k - 1 == 6 then true else if k - 1 == 7 then false else ((k - 1) % 3 != 1)) ||
                (if k - 2 < 6 then false else if k - 2 == 6 then true else if k - 2 == 7 then false else ((k - 2) % 3 != 1))) =
           (if k < 6 then false else if k == 6 then true else if k == 7 then true else (k % 3 == 1))
    by_cases hk12 : k < 12
    · have hd : (List.range 12).all (fun m =>
        if m < 4 then true else
        (xor (if m < 6 then false else if m == 6 then true else if m == 7 then false else (m % 3 != 1))
             ((if m - 1 < 6 then false else if m - 1 == 6 then true else if m - 1 == 7 then false else ((m - 1) % 3 != 1)) ||
              (if m - 2 < 6 then false else if m - 2 == 6 then true else if m - 2 == 7 then false else ((m - 2) % 3 != 1))) ==
         (if m < 6 then false else if m == 6 then true else if m == 7 then true else (m % 3 == 1)))) = true := by
        decide
      have hm := List.all_eq_true.mp hd k (List.mem_range.mpr hk12)
      simp only [show ¬ (k < 4) by omega, ↓reduceIte] at hm
      exact beq_iff_eq.mp hm
    · simp only [show ¬ (k < 6) by omega, show (k == 6) = false by simp [show k ≠ 6 by omega],
        show (k == 7) = false by simp [show k ≠ 7 by omega],
        show ¬ (k - 1 < 6) by omega, show (k - 1 == 6) = false by simp [show k - 1 ≠ 6 by omega],
        show (k - 1 == 7) = false by simp [show k - 1 ≠ 7 by omega],
        show ¬ (k - 2 < 6) by omega, show (k - 2 == 6) = false by simp [show k - 2 ≠ 6 by omega],
        show (k - 2 == 7) = false by simp [show k - 2 ≠ 7 by omega], Bool.false_eq_true, ↓reduceIte]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;>
        simp [hm, show (k - 1) % 3 = (k % 3 + 2) % 3 by omega,
              show (k - 2) % 3 = (k % 3 + 1) % 3 by omega]
  have hrow3 : ∀ j, j + 6 ≤ 2 * N →
      coneZ (solR3Nat N) 3 j =
        let k := 2 * N - j
        if k == 7 then false else true := by
    intro j hj
    rw [coneZ, rule, hrow2 j (by omega), hrow2 (j + 1) (by omega), hrow2 (j + 2) (by omega)]
    dsimp only; let k := 2 * N - j
    simp only [show 2 * N - (j + 1) = k - 1 by omega, show 2 * N - (j + 2) = k - 2 by omega]
    change xor (if k < 6 then false else if k == 6 then true else if k == 7 then true else (k % 3 == 1))
               ((if k - 1 < 6 then false else if k - 1 == 6 then true else if k - 1 == 7 then true else ((k - 1) % 3 == 1)) ||
                (if k - 2 < 6 then false else if k - 2 == 6 then true else if k - 2 == 7 then true else ((k - 2) % 3 == 1))) =
           (if k == 7 then false else true)
    by_cases hk12 : k < 12
    · have hd : (List.range 12).all (fun m =>
        if m < 6 then true else
        (xor (if m < 6 then false else if m == 6 then true else if m == 7 then true else (m % 3 == 1))
             ((if m - 1 < 6 then false else if m - 1 == 6 then true else if m - 1 == 7 then true else ((m - 1) % 3 == 1)) ||
              (if m - 2 < 6 then false else if m - 2 == 6 then true else if m - 2 == 7 then true else ((m - 2) % 3 == 1))) ==
         (if m == 7 then false else true))) = true := by
        decide
      have hm := List.all_eq_true.mp hd k (List.mem_range.mpr hk12)
      simp only [show ¬ (k < 6) by omega, ↓reduceIte] at hm ⊢
      exact beq_iff_eq.mp hm
    · simp only [show ¬ (k < 6) by omega, show (k == 6) = false by simp [show k ≠ 6 by omega],
        show (k == 7) = false by simp [show k ≠ 7 by omega],
        show ¬ (k - 1 < 6) by omega, show (k - 1 == 6) = false by simp [show k - 1 ≠ 6 by omega],
        show (k - 1 == 7) = false by simp [show k - 1 ≠ 7 by omega],
        show ¬ (k - 2 < 6) by omega, show (k - 2 == 6) = false by simp [show k - 2 ≠ 6 by omega],
        show (k - 2 == 7) = false by simp [show k - 2 ≠ 7 by omega], Bool.false_eq_true, ↓reduceIte]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;>
        simp [hm, show (k - 1) % 3 = (k % 3 + 2) % 3 by omega,
              show (k - 2) % 3 = (k % 3 + 1) % 3 by omega]
  have hrow4 : ∀ j, j + 8 ≤ 2 * N → coneZ (solR3Nat N) 4 j = false := by
    intro j hj
    rw [coneZ, rule, hrow3 j (by omega), hrow3 (j + 1) (by omega), hrow3 (j + 2) (by omega)]
    dsimp only; let k := 2 * N - j
    simp only [show 2 * N - (j + 1) = k - 1 by omega, show 2 * N - (j + 2) = k - 2 by omega]
    change xor (if k == 7 then false else true)
               ((if k - 1 == 7 then false else true) || (if k - 2 == 7 then false else true)) = false
    by_cases hk8 : k = 8
    · simp [hk8]
    · by_cases hk9 : k = 9
      · simp [hk9]
      · simp [show k ≠ 7 by omega, show k - 1 ≠ 7 by omega, show k - 2 ≠ 7 by omega]
  have hext : ∀ t j, 4 ≤ t → j + 2 * t ≤ 2 * N → coneZ (solR3Nat N) t j = false := by
    intro t j ht hj
    obtain ⟨d, rfl⟩ : ∃ d, t = 4 + d := ⟨t - 4, by omega⟩
    rw [coneZ_add]
    rw [coneZ_cone_agree_off _ (fun _ => false) d j (fun r hr => hrow4 (j + r) (by omega)), coneZ_all_false]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk; unfold solR3 evenE
    have hin : -(N : Int) ≤ 2 * (k : Int) - (N : Int) ∧ 2 * (k : Int) - (N : Int) < (N : Int) := by omega
    simp only [hin]
    have hto : ((N : Int) - (2 * (k : Int) - (N : Int))).toNat = 2 * N - 2 * k := by omega
    rw [hto]
    by_cases hkeq : k = N - 3
    · subst hkeq; simp [show 2 * N - 2 * (N - 3) = 6 by omega]
    · simp only [show (k == N - 3) = false by simp [hkeq],
        show (2 * N - 2 * k == 6) = false by simp [show 2 * N - 2 * k ≠ 6 by omega],
        Bool.false_eq_true, ↓reduceIte]
      by_cases h7 : 7 ≤ 2 * N - 2 * k
      · simp only [h7, ↓reduceIte]
        have hev : (2 * N - 2 * k) % 2 = 0 := by omega
        simp [show (2 * N - 2 * k) % 6 ≠ 1 by omega, show (2 * N - 2 * k) % 6 ≠ 5 by omega]
      · simp [h7]
  · intro p hp; unfold solR3; simp [show ¬ (p < (N : Int)) by omega]
  · intro t ht
    have h := coneZ_eq_evol_centered (solR3 N) N t (2 * N - 1 - 2 * t)
    rw [solR3_shift N,
        show ((2 * N - 1 - 2 * t : Nat) : Int) + (t : Int) - (N : Int) = (N : Int) - 1 - (t : Int) by omega] at h
    rw [← h]
    by_cases ht0 : t = 0
    · subst ht0; simp [coneZ, solR3Nat, show 2 * N - 1 < 2 * N by omega, show 2 * N - (2 * N - 1) = 1 by omega]
    · by_cases ht1 : t = 1
      · subst ht1; rw [hrow1 _ (by omega)]; simp [show 2 * N - (2 * N - 1 - 2 * 1) = 3 by omega]
      · by_cases ht2 : t = 2
        · subst ht2; rw [hrow2 _ (by omega)]; simp [show 2 * N - (2 * N - 1 - 2 * 2) = 5 by omega]
        · by_cases ht3 : t = 3
          · subst ht3; rw [hrow3 _ (by omega)]; simp [show 2 * N - (2 * N - 1 - 2 * 3) = 7 by omega]
          · exact hext t _ (by omega) (by omega)
  · intro p hp1 hp2
    let j := (p + (N : Int) - 3).toNat
    have hj : (j : Int) + ((3 : Nat) : Int) - (N : Int) = p := by dsimp only [j]; omega
    have h := coneZ_eq_evol_centered (solR3 N) N 3 j
    rw [solR3_shift N, hj] at h
    rw [← h, hrow3 j (by dsimp only [j]; omega)]
    simp [show 2 * N - j ≠ 7 by dsimp only [j]; omega]
  · intro t p ht hp1 hp2
    let j := (p + (N : Int) - (t : Int)).toNat
    have hj : (j : Int) + (t : Int) - (N : Int) = p := by dsimp only [j]; omega
    have h := coneZ_eq_evol_centered (solR3 N) N t j
    rw [solR3_shift N, hj] at h
    rw [← h]; exact hext t j ht (by dsimp only [j]; omega)

private theorem leftDiag9_col7_false (t : Nat) : leftDiag9 t 7 = false := by
  by_cases ht : t < 6
  · have hd : (List.range 6).all (fun s => !(leftDiag9 s 7)) = true := by decide
    have hs := List.all_eq_true.mp hd t (List.mem_range.mpr ht)
    cases h : leftDiag9 t 7 <;> simp [h] at hs ⊢
  · rw [leftDiag9_mod4 t (by omega) 7 (by omega)]
    have hlt : 2 + (t - 2) % 4 < 6 := by omega
    have hd : (List.range 6).all (fun s => !(leftDiag9 s 7)) = true := by decide
    have hs := List.all_eq_true.mp hd (2 + (t - 2) % 4) (List.mem_range.mpr hlt)
    cases h : leftDiag9 (2 + (t - 2) % 4) 7 <;> simp [h] at hs ⊢

private theorem solR4_isG0 (N : Nat) (hN : 5 ≤ N) : IsG0Solution N (evenE N 4) (solR4 N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; unfold solR4 evenE
    by_cases hkeq : k = N - 4
    · subst hkeq; rw [show 2 * ((N - 4 : Nat) : Int) - (N : Int) = (N : Int) - 8 by omega]; simp
    · rw [beq_false_of_ne hkeq, beq_false_of_ne (show 2 * (k : Int) - (N : Int) ≠ (N : Int) - 8 by omega)]
  · intro p hp; unfold solR4; simp [show p ≠ (N : Int) - 8 by omega]
  · intro t ht
    have h := coneZ_eq_evol_centered (solR4 N) N t (2 * N - 1 - 2 * t)
    rw [solR4_shift N hN,
        show ((2 * N - 1 - 2 * t : Nat) : Int) + (t : Int) - (N : Int) = (N : Int) - 1 - (t : Int) by omega] at h
    rw [← h]
    by_cases ht4 : t ≤ N - 4
    · have hrew : 2 * N - 1 - 2 * t = (2 * N - 8) - 2 * t + 7 := by omega
      rw [hrew, coneZ_single_seed_leftDiag9 (solR4Nat N) (2 * N - 8) t (fun _ _ => rfl) (by omega) 7 (by omega)]
      exact leftDiag9_col7_false t
    · have hshift : coneZ (solR4Nat N) t (2 * N - 1 - 2 * t) =
          coneZ (fun j => j == 2 * N) t (2 * N - 1 - 2 * t + 8) := by
        rw [← coneZ_shift (fun j => j == 2 * N) 8 t]
        apply coneZ_cone_agree_off; intro r _; unfold solR4Nat
        by_cases h1 : 2 * N - 1 - 2 * t + r = 2 * N - 8
        · have h8 : 2 * N - 1 - 2 * t + r + 8 = 2 * N := by omega
          rw [h8, h1]; simp
        · rw [beq_false_of_ne h1, beq_false_of_ne (show 2 * N - 1 - 2 * t + r + 8 ≠ 2 * N by omega)]
      rw [hshift, show 2 * N - 1 - 2 * t + 8 = 2 * N - 2 * t + 7 by omega,
          coneZ_single_seed_leftDiag9 (fun j => j == 2 * N) (2 * N) t (fun _ _ => rfl) (by omega) 7 (by omega)]
      exact leftDiag9_col7_false t

/-- Three closed-form all-`N` zero-diagonal solitons:
1. `solR1 N` solves `IsG0Solution N (evenE N 1)` for all `N ≥ 2`.
2. `solR3 N` solves `IsG0Solution N (evenE N 3)` for all `N ≥ 4`, fills row `t = 3` with `1`s on
   `[4 - N, N - 5]`, and vanishes identically for all `t ≥ 4` inside `[t + 1 - N, N - t]`.
3. `solR4 N` solves `IsG0Solution N (evenE N 4)` for all `N ≥ 5`. -/
theorem g0_closed_form_solitons :
    (∀ N, 2 ≤ N → IsG0Solution N (evenE N 1) (solR1 N)) ∧
    (∀ N, 4 ≤ N →
      IsG0Solution N (evenE N 3) (solR3 N) ∧
      (∀ p : Int, 4 - (N : Int) ≤ p → p ≤ (N : Int) - 5 → evol (solR3 N) 3 p = true) ∧
      (∀ t : Nat, ∀ p : Int, 4 ≤ t → (t : Int) + 1 - (N : Int) ≤ p → p ≤ (N : Int) - (t : Int) →
        evol (solR3 N) t p = false)) ∧
    (∀ N, 5 ≤ N → IsG0Solution N (evenE N 4) (solR4 N)) :=
  ⟨solR1_isG0, solR3_isG0_and_extinct, solR4_isG0⟩

/-- For every `N ≥ 5` and `m ≤ 2 * N - 8`, there exist three pairwise-distinct even input functions
`e₀, e₁, e₂` on `{k | k < N}` whose `IsG0Solution N` solutions (unique on `p ≥ 1 - N`) all agree
on every odd site `2 * k + 1 - N` with `2 * k + 1 < m`. -/
theorem g0_odd_projection_not_injective (N m : Nat) (hN : 5 ≤ N) (hm : m ≤ 2 * N - 8) :
    ∃ (e₀ e₁ e₂ : Nat → Bool) (x₀ x₁ x₂ : Int → Bool),
      (∃ k, k < N ∧ e₀ k ≠ e₁ k) ∧
      (∃ k, k < N ∧ e₀ k ≠ e₂ k) ∧
      (∃ k, k < N ∧ e₁ k ≠ e₂ k) ∧
      IsG0Solution N e₀ x₀ ∧ IsG0Solution N e₁ x₁ ∧ IsG0Solution N e₂ x₂ ∧
      ∀ k : Nat, 2 * k + 1 < m →
        x₀ (2 * (k : Int) + 1 - (N : Int)) = x₁ (2 * (k : Int) + 1 - (N : Int)) ∧
        x₁ (2 * (k : Int) + 1 - (N : Int)) = x₂ (2 * (k : Int) + 1 - (N : Int)) := by
  refine ⟨fun _ => false, evenE N 1, evenE N 4, fun _ => false, solR1 N, solR4 N,
    ⟨N - 1, by omega, by simp [evenE]⟩,
    ⟨N - 4, by omega, by simp [evenE]⟩,
    ⟨N - 1, by omega, by simp [evenE, show N - 1 ≠ N - 4 by omega]⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun t _ => by
      have h := coneZ_eq_evol_centered (fun _ => false) N t (2 * N - 1 - 2 * t)
      rw [show ((2 * N - 1 - 2 * t : Nat) : Int) + (t : Int) - (N : Int) = (N : Int) - 1 - (t : Int) by omega] at h
      rw [← h]; exact coneZ_all_false t _⟩,
    solR1_isG0 N (by omega), solR4_isG0 N hN, ?_⟩
  intro k hk
  unfold solR1 solR4
  rw [beq_false_of_ne (show 2 * (k : Int) + 1 - (N : Int) ≠ (N : Int) - 2 by omega),
      beq_false_of_ne (show 2 * (k : Int) + 1 - (N : Int) ≠ (N : Int) - 3 by omega),
      beq_false_of_ne (show 2 * (k : Int) + 1 - (N : Int) ≠ (N : Int) - 8 by omega)]
  exact ⟨rfl, rfl⟩

end Ruliology.CellularAutomata.Rule30ApexTransducer
