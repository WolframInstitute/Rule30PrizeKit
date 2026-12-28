module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30WalshSpectralMixing
public import Ruliology.CellularAutomata.Rule30BiasContraction

/-!
# Finite-window dynamical Gowers cube identities and biased Bernoulli contraction for Rule 30

Exact finite-window integer identities and inequalities for dynamical Gowers cubes along
bi-infinite Rule 30 spacetime maps `spacetimeMap m j x = shiftCfg j (evol x m)` imported from
`Rule30WalshSpectralMixing`. Built on `Rule30Realization.evol`,
`Rule30ZeroBoundaryBarriers.{evol_shift_all, evol_restart}`,
`Rule30LightCone.{evol_window, evol_flip_leftmost}`, `Rule30CurtisHedlundShift.{shiftCfg, flipSite}`,
`Rule30LinearComplexity.setCell`, `Rule30WalshSpectralMixing`, and the Layer-1 peeling and
Lucas-valuation Bernoulli contraction of `Rule30BiasContraction` (using
`Rule30MahlerLucasEastAlgebra`), complementing the finite-cone Walsh-Hadamard analysis in
`Rule30WalshFourier` and the preimage counting in `Rule30EntropicBorders`.

Throughout, write `I = [lo, lo + len)` (or `[lo, lo + L)` for Bernoulli weights), `T = sumFinNat d h`,
`p = if j < m then a + T * (j - m) else a`, and `C(t) = [t * (j - m), t * (j + m)]` (inclusive, of
length `2 * (m * t) + 1`).

1. Uniform finite-window Gowers cubes (`walsh_character_gowers_cube_exact`,
   `cylinder_gowers_cube_factorization_and_vanishing`):
   - `walsh_character_gowers_cube_exact`: for `d ≥ 1`, `j ≠ m`, nonempty strictly increasing site
     list `a :: rest`, arbitrary fixed exterior `base`, and `p ∈ I`, the `2 ^ len`-term window sum
     `sumBoolWin base lo len (gowersCubeProd m j d h (walshChar (a :: rest)))` equals `0` whenever
     `∀ i, 1 ≤ h i` (derived from `Rule30WalshSpectralMixing.all_order_walsh_correlation_vanishes`)
     and `2 ^ len` otherwise. For `H ≥ 1` and one common window `I` covering `p` for every
     `h ∈ [0, H) ^ d`, the `[0, H) ^ d` box sum equals `(H ^ d - (H - 1) ^ d) * 2 ^ len` with
     `H ^ d - (H - 1) ^ d ≤ d * H ^ (d - 1)`.
   - `cylinder_gowers_cube_factorization_and_vanishing`: for `d ≥ 1`, `j ≠ m`, any integer cylinder
     `f` supported on `[a, a + W]` with `sumBoolWin base a (W + 1) f = 0` and `(f x).natAbs ≤ M`,
     and arbitrary fixed exterior `base`, setting `H0 := W / (j - m).natAbs + 1`, the window sum
     vanishes whenever `∀ i, H0 ≤ h i` and `[p, p + W] ⊆ I`. For every `H` and window `I` covering
     `[p, p + W]` for all qualifying tuples (`∀ i, h i < H` and `∀ i, H0 ≤ h i`), the absolute
     `[0, H) ^ d` box sum is bounded by `d * H0 * H ^ (d - 1) * (2 ^ len * M ^ (2 ^ d))`.

2. Biased Bernoulli(`P / D`) dynamical Gowers cube contraction
   (`bernoulli_gowers_cube_layer1_contraction`, `bernoulli_gowers_cube_double_contraction`,
   `bernoulli_gowers_averaged_contraction`):
   All three inequalities evaluate `cubeBernNum` for the origin spin `x ↦ if x 0 then -1 else 1`
   over `[lo, lo + L)` with all-false exterior, `0 < P < D`, and `q := min P (D - P)`.
   - `bernoulli_gowers_cube_layer1_contraction`: for `m ≥ 1`, `d ≥ 1`, `j < m`, `∀ i, 1 ≤ h i`, and
     `C(T) ⊆ I`, bounds `D ^ (2 ^ val2 (m * T) + 1) * |(cubeBernNum m j d h P D lo L)|` by
     `|D - 2 * P| * (D ^ (2 ^ val2 (m * T) + 1) - 2 * q ^ (2 ^ val2 (m * T) + 1)) * D ^ (L - 1)`.
   - `bernoulli_gowers_cube_double_contraction`: for `m ≥ 1`, `d ≥ 1`, `m < j ∨ j < -m`,
     `∀ i, 1 ≤ h i`, `0 ∈ I`, and `C(tStar) ⊆ I` (with `tStar := leastOddPosCorner d h` if `m < j`
     and `tStar := T` if `j < -m`), factors the independent origin spin to square the bias factor to
     `|D - 2 * P| ^ 2` (scaled by `D ^ (2 ^ val2 (m * tStar) + 2)`).
   - `bernoulli_gowers_averaged_contraction`: for odd `m ≥ 1`, `j < m`, `d ≥ 1`, `H ≥ 2`, `L ≥ 1`,
     and one common window `I` covering `C(T)` for every `h ∈ [1, H) ^ d`, bounds `D ^ 2` times the
     `[0, H) ^ d` sum of `|(cubeBernNum m j d h P D lo L)|` (including zero-coordinate tuples) by
     `d * H ^ (d - 1) * D ^ (L + 2) + |D - 2 * P| * ((D ^ 2 - q ^ 2) * H ^ d + q ^ 2) * D ^ (L - 1)`.

Rule 30 Prize Problems 1 and 2 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DynamicalGowersCubes
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers (evol_shift_all)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (shiftCfg flipSite)
open Ruliology.CellularAutomata.Rule30WalshSpectralMixing
  (spacetimeMap iterSpacetimeMap IsSortedStrict walshParity walshChar sumBoolWin prodFinInt
   iterSpacetimeMap_eq_spacetimeMap evol_flip_left_cone sumBoolWin_const
   all_order_walsh_correlation_vanishes)
open Ruliology.CellularAutomata.Rule30BiasContraction
  (shiftedCone zeroBelow updateCoord shiftedCone_eq_evol shiftedCone_congr shiftedCone_peel_col
   col2ZeroParity layer1_peeling_identity val2 val2_odd markovInitWt markovTransWt markovWtFrom
   markovWtFrom_nonneg markovWtFrom_congr sumCone sumCone_congr sumCone_add sumCone_mul_left
   sumCone_le sumCone_abs_le sumCone_updateCoord_comm sumCone_markov_total
   bern_peeled_contraction sumFin sumFin_congr sumFin_mul_left sumFin_le sumFin_const)

-- ============================================================================
-- Section 1: Box Sums and Dynamical Gowers Cube Products
-- ============================================================================
/-- Sum of `h i` over `i : Fin d`. -/
def sumFinNat : (d : Nat) → (Fin d → Nat) → Nat
  | 0, _ => 0
  | d + 1, h => sumFinNat d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + h ⟨d, Nat.lt_succ_self d⟩

/-- Exact box sum of `f` over all tuples in `[0, H) ^ d`. -/
def sumBoxAux : (d : Nat) → (H : Nat) → ((Fin d → Nat) → Int) → Int
  | 0, _, f => f Fin.elim0
  | d + 1, H, f =>
    sumFin H (fun k => sumBoxAux d H (fun g => f (fun i =>
      if h : i.val < d then g ⟨i.val, h⟩ else k)))

/-- Recursive dynamical Gowers cube product over `{0, 1} ^ d` along `iterSpacetimeMap m j`. -/
def gowersCubeProd (m : Nat) (j : Int) :
    (d : Nat) → (Fin d → Nat) → ((Int → Bool) → Int) → (Int → Bool) → Int
  | 0, _, f, x => f x
  | d + 1, h, f, x =>
    gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f x *
    gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun y => f (Rule30WalshSpectralMixing.iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) x

private theorem sumFin_abs_le (n : Nat) (f : Nat → Int) :
    ((sumFin n f).natAbs : Int) ≤ sumFin n (fun k => ((f k).natAbs : Int)) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    omega

private theorem sumBoxAux_congr {d H : Nat} {f g : (Fin d → Nat) → Int}
    (h : ∀ v : Fin d → Nat, (∀ i, v i < H) → f v = g v) :
    sumBoxAux d H f = sumBoxAux d H g := by
  induction d with
  | zero =>
    simp only [sumBoxAux]
    exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ d ih =>
    simp only [sumBoxAux]
    apply sumFin_congr
    intro k hk
    apply ih
    intro v hv
    apply h
    intro i
    by_cases hi : i.val < d
    · simp [hi, hv ⟨i.val, hi⟩]
    · simp [hi, hk]

private theorem sumBoxAux_const (d H : Nat) (c : Int) :
    sumBoxAux d H (fun _ => c) = ((H ^ d : Nat) : Int) * c := by
  induction d with
  | zero => simp [sumBoxAux]
  | succ d ih =>
    simp only [sumBoxAux, ih, sumFin_const, Nat.pow_succ]
    rw [Int.natCast_mul]
    grind

private theorem sumBoxAux_le {d H : Nat} {f g : (Fin d → Nat) → Int}
    (h : ∀ v : Fin d → Nat, (∀ i, v i < H) → f v ≤ g v) :
    sumBoxAux d H f ≤ sumBoxAux d H g := by
  induction d with
  | zero =>
    simp only [sumBoxAux]
    exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ d ih =>
    simp only [sumBoxAux]
    apply sumFin_le
    intro k hk
    apply ih
    intro v hv
    apply h
    intro i
    by_cases hi : i.val < d
    · simp [hi, hv ⟨i.val, hi⟩]
    · simp [hi, hk]

private theorem sumBoxAux_abs_le (d H : Nat) (f : (Fin d → Nat) → Int) :
    ((sumBoxAux d H f).natAbs : Int) ≤ sumBoxAux d H (fun v => ((f v).natAbs : Int)) := by
  induction d with
  | zero => simp [sumBoxAux]
  | succ d ih =>
    simp only [sumBoxAux]
    have h1 := sumFin_abs_le H (fun k => sumBoxAux d H (fun g => f (fun i =>
      if h : i.val < d then g ⟨i.val, h⟩ else k)))
    have h2 : sumFin H (fun k => ((sumBoxAux d H (fun g => f (fun i =>
        if h : i.val < d then g ⟨i.val, h⟩ else k))).natAbs : Int)) ≤
      sumFin H (fun k => sumBoxAux d H (fun g => ((f (fun i =>
        if h : i.val < d then g ⟨i.val, h⟩ else k)).natAbs : Int))) :=
      sumFin_le H _ _ (fun k _ => ih _)
    exact Int.le_trans h1 h2

private theorem sumBoxAux_indicator_ge (d H H0 : Nat) (hH0 : H0 ≤ H) :
    sumBoxAux d H (fun v => if (∀ i : Fin d, H0 ≤ v i) then (1 : Int) else 0) =
    (((H - H0) ^ d : Nat) : Int) := by
  induction d with
  | zero =>
    simp only [sumBoxAux, Nat.pow_zero]
    have ht : (∀ i : Fin 0, H0 ≤ Fin.elim0 i) := fun i => Fin.elim0 i
    simp [ht]
  | succ d ih =>
    simp only [sumBoxAux, Nat.pow_succ, Int.natCast_mul]
    have hsplit : ∀ k, k < H →
        sumBoxAux d H (fun g => if (∀ i : Fin (d + 1), H0 ≤ if h : i.val < d then g ⟨i.val, h⟩ else k) then (1 : Int) else 0) =
        if H0 ≤ k then (((H - H0) ^ d : Nat) : Int) else 0 := by
      intro k _
      by_cases hk : H0 ≤ k
      · simp only [hk, ↓reduceIte]
        rw [← ih]
        apply sumBoxAux_congr
        intro v _
        have hiff : (∀ i : Fin (d + 1), H0 ≤ if h : i.val < d then v ⟨i.val, h⟩ else k) ↔ (∀ i : Fin d, H0 ≤ v i) := by
          constructor
          · intro hall i
            have := hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            simpa [i.isLt] using this
          · intro hall i
            by_cases hi : i.val < d
            · simpa [hi] using hall ⟨i.val, hi⟩
            · simpa [hi] using hk
        by_cases hp : ∀ i : Fin d, H0 ≤ v i
        · simp [hiff.mpr hp, hp]
        · simp [show ¬(∀ i : Fin (d + 1), H0 ≤ if h : i.val < d then v ⟨i.val, h⟩ else k) from fun h => hp (hiff.mp h), hp]
      · simp only [hk, ↓reduceIte]
        have hz : sumBoxAux d H (fun _ => (0 : Int)) = 0 := by rw [sumBoxAux_const]; simp
        apply Eq.trans _ hz
        apply sumBoxAux_congr
        intro v _
        have hnot : ¬(∀ i : Fin (d + 1), H0 ≤ if h : i.val < d then v ⟨i.val, h⟩ else k) := by
          intro hall
          have := hall ⟨d, Nat.lt_succ_self d⟩
          simp at this
          exact hk this
        simp [hnot]
    rw [sumFin_congr hsplit]
    have hsum_ge : ∀ n : Nat, H0 ≤ n →
        sumFin n (fun k => if H0 ≤ k then (((H - H0) ^ d : Nat) : Int) else 0) =
        (((n - H0 : Nat) : Int) * (((H - H0) ^ d : Nat) : Int)) := by
      intro n hn
      induction n with
      | zero =>
        have : H0 = 0 := by omega
        subst this; simp [sumFin]
      | succ n ihn =>
        by_cases hle : H0 ≤ n
        · simp only [sumFin, ihn hle, hle, ↓reduceIte]
          have hsub : ((n + 1 - H0 : Nat) : Int) = ((n - H0 : Nat) : Int) + 1 := by omega
          rw [hsub]; grind
        · have heq : H0 = n + 1 := by omega
          subst heq
          have hz : sumFin (n + 1) (fun k => if n + 1 ≤ k then (((H - (n + 1)) ^ d : Nat) : Int) else 0) = 0 := by
            have h0 : sumFin (n + 1) (fun _ => (0 : Int)) = 0 := by rw [sumFin_const]; simp
            exact Eq.trans (sumFin_congr (g := fun _ => (0 : Int)) (fun k hk => by simp [show ¬(n + 1 ≤ k) by omega])) h0
          rw [hz]
          have hsub : n + 1 - (n + 1) = 0 := by omega
          rw [hsub]; simp
    rw [hsum_ge H hH0, Int.mul_comm]

private theorem nat_pow_sub_le_mul (d H H0 : Nat) (hd : 1 ≤ d) (hH0 : H0 ≤ H) :
    H ^ d - (H - H0) ^ d ≤ d * H0 * H ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      omega
    | succ d' =>
      have h1 : (H - H0) ^ (d' + 1) ≤ H ^ (d' + 1) := Nat.pow_le_pow_left (by omega) _
      have hih := ih (by omega)
      have hsub_step : H ^ (d' + 2) - (H - H0) ^ (d' + 2) =
          H0 * (H - H0) ^ (d' + 1) + H * (H ^ (d' + 1) - (H - H0) ^ (d' + 1)) := by
        rw [Nat.pow_succ H (d' + 1), Nat.pow_succ (H - H0) (d' + 1)]
        have hdecomp : (H - H0) ^ (d' + 1) * H =
            (H - H0) ^ (d' + 1) * (H - H0) + (H - H0) ^ (d' + 1) * H0 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hH0]
        have hle1 : (H - H0) ^ (d' + 1) * (H - H0) ≤ (H - H0) ^ (d' + 1) * H :=
          Nat.mul_le_mul_left _ (by omega)
        have hle2 : (H - H0) ^ (d' + 1) * H ≤ H ^ (d' + 1) * H :=
          Nat.mul_le_mul_right H h1
        have hmul_sub : H * (H ^ (d' + 1) - (H - H0) ^ (d' + 1)) =
            H ^ (d' + 1) * H - (H - H0) ^ (d' + 1) * H := by
          rw [Nat.mul_comm H _, Nat.mul_sub_right_distrib]
        rw [hmul_sub, Nat.mul_comm H0 _]
        omega
      rw [hsub_step]
      have hterm1 : H0 * (H - H0) ^ (d' + 1) ≤ H0 * H ^ (d' + 1) := Nat.mul_le_mul_left H0 h1
      have hterm2 : H * (H ^ (d' + 1) - (H - H0) ^ (d' + 1)) ≤ H * ((d' + 1) * H0 * H ^ d') :=
        Nat.mul_le_mul_left H hih
      have hcomb : H0 * H ^ (d' + 1) + H * ((d' + 1) * H0 * H ^ d') =
          (d' + 2) * H0 * H ^ (d' + 1) := by
        have hpow : H * H ^ d' = H ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hstep : H * ((d' + 1) * H0 * H ^ d') = (d' + 1) * H0 * H ^ (d' + 1) := by
          rw [← hpow]; grind
        rw [hstep]; grind
      have hsub_exp : d' + 1 + 1 - 1 = d' + 1 := by omega
      have hsub2 : d' + 1 + 1 = d' + 2 := by omega
      rw [hsub_exp, hsub2]
      omega

private theorem sumBoxAux_one_sub_mul (d H : Nat) (g : (Fin d → Nat) → Int) (c : Int) :
    sumBoxAux d H (fun v => (1 - g v) * c) = (((H ^ d : Nat) : Int) - sumBoxAux d H g) * c := by
  induction d with
  | zero => simp [sumBoxAux]
  | succ d ih =>
    simp only [sumBoxAux]
    have hstep : ∀ k, k < H →
        sumBoxAux d H (fun v => (1 - g (fun i => if h : i.val < d then v ⟨i.val, h⟩ else k)) * c) =
        (((H ^ d : Nat) : Int) - sumBoxAux d H (fun v => g (fun i => if h : i.val < d then v ⟨i.val, h⟩ else k))) * c :=
      fun k _ => ih _
    rw [sumFin_congr hstep]
    have hsub_fin : ∀ n : Nat, ∀ a b : Nat → Int,
        sumFin n (fun k => (a k - b k) * c) = (sumFin n a - sumFin n b) * c := by
      intro n a b
      induction n with
      | zero => simp [sumFin]
      | succ n ihn => simp only [sumFin, ihn]; grind
    rw [hsub_fin, sumFin_const, Nat.pow_succ, Int.natCast_mul]
    grind

-- ============================================================================
-- Section 2: Uniform Finite-Window Gowers Cubes for Walsh Characters
-- ============================================================================

private theorem iterSpacetimeMap_add (m : Nat) (j : Int) (a b : Nat) (x : Int → Bool) :
    iterSpacetimeMap m j a (iterSpacetimeMap m j b x) = iterSpacetimeMap m j (a + b) x := by
  induction a with
  | zero => simp [iterSpacetimeMap]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterSpacetimeMap, ih]

private theorem sumBoolWin_congr (base : Int → Bool) {lo : Int} {len : Nat}
    {f g : (Int → Bool) → Int} (h : ∀ x, f x = g x) :
    sumBoolWin base lo len f = sumBoolWin base lo len g := by
  induction len generalizing f g with
  | zero => exact h base
  | succ n ih =>
    simp only [sumBoolWin]
    rw [ih (fun x => h _), ih (fun x => h _)]

private theorem sumBoolWin_abs_le_const (base : Int → Bool) (lo : Int) (len : Nat) (B : Int)
    (f : (Int → Bool) → Int) (hf : ∀ x, ((f x).natAbs : Int) ≤ B) :
    ((sumBoolWin base lo len f).natAbs : Int) ≤ (2 : Int) ^ len * B := by
  induction len generalizing f with
  | zero =>
    simp only [sumBoolWin, Int.pow_zero, Int.one_mul]
    exact hf base
  | succ n ih =>
    simp only [sumBoolWin, Int.pow_succ]
    have h1 := ih (fun x => f (setCell x (lo + (n : Int)) false)) (fun x => hf _)
    have h2 := ih (fun x => f (setCell x (lo + (n : Int)) true)) (fun x => hf _)
    have htri : ((sumBoolWin base lo n (fun x => f (setCell x (lo + (n : Int)) false)) +
                  sumBoolWin base lo n (fun x => f (setCell x (lo + (n : Int)) true))).natAbs : Int) ≤
                ((sumBoolWin base lo n (fun x => f (setCell x (lo + (n : Int)) false))).natAbs : Int) +
                ((sumBoolWin base lo n (fun x => f (setCell x (lo + (n : Int)) true))).natAbs : Int) := by omega
    grind

private theorem walshChar_sq (S : List Int) (x : Int → Bool) :
    walshChar S x * walshChar S x = 1 := by
  unfold walshChar; cases walshParity S x <;> rfl

private theorem gowersCubeProd_sq_of_pm1 (m : Nat) (j : Int) (d : Nat) (h : Fin d → Nat)
    (f : (Int → Bool) → Int) (hf : ∀ x, f x * f x = 1) (x : Int → Bool) :
    gowersCubeProd m j d h f x * gowersCubeProd m j d h f x = 1 := by
  induction d generalizing f with
  | zero => exact hf x
  | succ d ih =>
    simp only [gowersCubeProd]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f hf
    have h2 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) (fun y => hf _)
    calc (gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f x *
          gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) x) *
         (gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f x *
          gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) x)
        = (gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f x *
           gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f x) *
          (gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) x *
           gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) x) := by grind
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := by decide

private theorem gowersCubeProd_eq_one_of_zero_shift (m : Nat) (j : Int) (d : Nat) (h : Fin d → Nat)
    (f : (Int → Bool) → Int) (hf : ∀ x, f x * f x = 1)
    (i0 : Fin d) (hi0 : h i0 = 0) (x : Int → Bool) :
    gowersCubeProd m j d h f x = 1 := by
  induction d generalizing f with
  | zero => exact Fin.elim0 i0
  | succ d ih =>
    simp only [gowersCubeProd]
    by_cases hlast : i0.val = d
    · have hhd : h ⟨d, Nat.lt_succ_self d⟩ = 0 := by
        have : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = i0 := Fin.ext hlast.symm
        rw [this]; exact hi0
      rw [hhd]
      have h0 : (fun y => f (iterSpacetimeMap m j 0 y)) = f := by funext y; rfl
      rw [h0]
      exact gowersCubeProd_sq_of_pm1 m j d _ f hf x
    · have hlt : i0.val < d := by omega
      have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f hf ⟨i0.val, hlt⟩ hi0
      have h2 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) (fun y => hf _) ⟨i0.val, hlt⟩ hi0
      rw [h1, h2]; decide

private theorem prodFinInt_add (n k : Nat) (f : Fin (n + k) → Int) :
    prodFinInt (n + k) f =
      prodFinInt k (fun i => f ⟨n + i.val, by omega⟩) *
      prodFinInt n (fun i => f ⟨i.val, by omega⟩) := by
  induction k with
  | zero =>
    simp only [prodFinInt, Int.one_mul]
    rfl
  | succ k ih =>
    have hstep : prodFinInt (n + (k + 1)) f =
        f ⟨n + k, by omega⟩ * prodFinInt (n + k) (fun i => f ⟨i.val, by omega⟩) := rfl
    rw [hstep, ih (fun i => f ⟨i.val, by omega⟩)]
    simp only [prodFinInt, Int.mul_assoc]

private def cornerTime : (d : Nat) → (Fin d → Nat) → Nat → Nat
  | 0, _, _ => 0
  | d + 1, h, idx =>
    if idx < 2 ^ d then
      cornerTime d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) idx
    else
      cornerTime d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (idx - 2 ^ d) +
        h ⟨d, Nat.lt_succ_self d⟩

private theorem cornerTime_zero (d : Nat) (h : Fin d → Nat) :
    cornerTime d h 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [cornerTime]
    have hpos : 0 < 2 ^ d := Nat.one_le_pow d 2 (by omega)
    simp [hpos, ih]

private theorem cornerTime_le_sum (d : Nat) (h : Fin d → Nat) (idx : Nat) :
    cornerTime d h idx ≤ sumFinNat d h := by
  induction d generalizing idx with
  | zero => simp [cornerTime, sumFinNat]
  | succ d ih =>
    simp only [cornerTime, sumFinNat]
    split
    · have := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) idx
      omega
    · have := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (idx - 2 ^ d)
      omega

private theorem cornerTime_pos_of_ne_zero (d : Nat) (h : Fin d → Nat)
    (hpos : ∀ i : Fin d, 1 ≤ h i) (idx : Nat) (h0 : 0 < idx) (hlt : idx < 2 ^ d) :
    0 < cornerTime d h idx := by
  induction d generalizing idx with
  | zero => simp at hlt; omega
  | succ d ih =>
    simp only [cornerTime]
    by_cases hlt2 : idx < 2 ^ d
    · simp only [hlt2, ↓reduceIte]
      exact ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hpos _) idx h0 hlt2
    · simp only [hlt2, ↓reduceIte]
      have hlast := hpos ⟨d, Nat.lt_succ_self d⟩
      omega

private theorem cornerTime_max (d : Nat) (h : Fin d → Nat) :
    cornerTime d h (2 ^ d - 1) = sumFinNat d h := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [cornerTime, sumFinNat]
    have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have hnotlt : ¬(2 ^ (d + 1) - 1 < 2 ^ d) := by
      rw [Nat.pow_succ]; omega
    have hsub : 2 ^ (d + 1) - 1 - 2 ^ d = 2 ^ d - 1 := by
      rw [Nat.pow_succ]; omega
    simp only [hnotlt, ↓reduceIte, hsub, ih]

private theorem cornerTime_lt_max (d : Nat) (h : Fin d → Nat)
    (hpos : ∀ i : Fin d, 1 ≤ h i) (idx : Nat) (hlt : idx < 2 ^ d - 1) :
    cornerTime d h idx < sumFinNat d h := by
  induction d generalizing idx with
  | zero => simp at hlt
  | succ d ih =>
    simp only [cornerTime, sumFinNat]
    have hlast := hpos ⟨d, Nat.lt_succ_self d⟩
    by_cases hlt2 : idx < 2 ^ d
    · simp only [hlt2, ↓reduceIte]
      have hle := cornerTime_le_sum d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) idx
      omega
    · simp only [hlt2, ↓reduceIte]
      have hsub : idx - 2 ^ d < 2 ^ d - 1 := by
        rw [Nat.pow_succ] at hlt; omega
      have hih := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hpos _) (idx - 2 ^ d) hsub
      omega

private theorem gowersCubeProd_eq_prodFinInt (m : Nat) (j : Int)
    (d : Nat) (h : Fin d → Nat) (f : (Int → Bool) → Int) (t0 : Nat) (x : Int → Bool) :
    gowersCubeProd m j d h (fun y => f (iterSpacetimeMap m j t0 y)) x =
      prodFinInt (2 ^ d) (fun s => f (iterSpacetimeMap m j (t0 + cornerTime d h s.val) x)) := by
  induction d generalizing t0 with
  | zero =>
    simp [gowersCubeProd, prodFinInt, cornerTime]
  | succ d ih =>
    let h' : Fin d → Nat := fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hshift : (fun y => f (iterSpacetimeMap m j t0 (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y))) =
        (fun y => f (iterSpacetimeMap m j (t0 + h ⟨d, Nat.lt_succ_self d⟩) y)) := by
      funext y; rw [iterSpacetimeMap_add]
    simp only [gowersCubeProd]
    rw [hshift, ih h' t0, ih h' (t0 + h ⟨d, Nat.lt_succ_self d⟩)]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    have hsplit : prodFinInt (2 ^ (d + 1)) (fun s => f (iterSpacetimeMap m j (t0 + cornerTime (d + 1) h s.val) x)) =
        prodFinInt (2 ^ d + 2 ^ d) (fun s => f (iterSpacetimeMap m j (t0 + cornerTime (d + 1) h s.val) x)) := by
      rw [hpow]
    rw [hsplit, prodFinInt_add (2 ^ d) (2 ^ d), Int.mul_comm]
    congr 1
    · congr 1; funext s
      have hge : ¬(2 ^ d + s.val < 2 ^ d) := by omega
      have hsub : 2 ^ d + s.val - 2 ^ d = s.val := by omega
      have hadd : t0 + h ⟨d, Nat.lt_succ_self d⟩ + cornerTime d h' s.val =
          t0 + (cornerTime d h' s.val + h ⟨d, Nat.lt_succ_self d⟩) := by omega
      dsimp only [cornerTime]
      rw [ite_eq_right hge, hsub, hadd]
    · congr 1; funext s
      dsimp only [cornerTime]
      rw [ite_eq_left s.isLt]

/-- Exact finite-window dynamical Gowers cube sum for Walsh characters under
Rule 30 spacetime maps `spacetimeMap m j` (`j ≠ m`). For every nonempty strictly increasing
`a :: rest`, order `d ≥ 1`, and arbitrary exterior configuration `base`:
1. On every window `[lo, lo + len)` containing the extreme left-cone bit
   `p := if j < m then a + sumFinNat d h * (j - m) else a`,
   `sumBoolWin base lo len (gowersCubeProd m j d h (walshChar (a :: rest)))` equals `0`
   when `∀ i, 1 ≤ h i` (derived from `Rule30WalshSpectralMixing.all_order_walsh_correlation_vanishes`)
   and `2 ^ len` otherwise.
2. For every `H ≥ 1` and one common window `[lo, lo + len)` covering `p` for all `h` in `[0, H) ^ d`,
   the `[0, H) ^ d` box sum equals `(H ^ d - (H - 1) ^ d) * 2 ^ len`, with
   `H ^ d - (H - 1) ^ d ≤ d * H ^ (d - 1)`. -/
theorem walsh_character_gowers_cube_exact (m : Nat) (j : Int) (hjm : j ≠ (m : Int))
    (a : Int) (rest : List Int) (hS : IsSortedStrict (a :: rest))
    (d : Nat) (hd : 1 ≤ d) (base : Int → Bool) :
    (∀ (h : Fin d → Nat) (lo : Int) (len : Nat),
      lo ≤ (if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a) →
      (if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a) < lo + (len : Int) →
      sumBoolWin base lo len (gowersCubeProd m j d h (walshChar (a :: rest))) =
        if (∀ i : Fin d, 1 ≤ h i) then 0 else (2 : Int) ^ len) ∧
    (∀ (H : Nat), 1 ≤ H → ∀ (lo : Int) (len : Nat),
      (∀ h : Fin d → Nat, (∀ i, h i < H) →
        lo ≤ (if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a) ∧
        (if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a) < lo + (len : Int)) →
      sumBoxAux d H (fun h => sumBoolWin base lo len (gowersCubeProd m j d h (walshChar (a :: rest)))) =
        (((H ^ d - (H - 1) ^ d : Nat) : Int)) * (2 : Int) ^ len ∧
      H ^ d - (H - 1) ^ d ≤ d * H ^ (d - 1)) := by
  have hpoint : ∀ (h : Fin d → Nat) (lo : Int) (len : Nat),
      lo ≤ (if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a) →
      (if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a) < lo + (len : Int) →
      sumBoolWin base lo len (gowersCubeProd m j d h (walshChar (a :: rest))) =
        if (∀ i : Fin d, 1 ≤ h i) then 0 else (2 : Int) ^ len := by
    intro h lo len hlo hhi
    by_cases hpos : ∀ i : Fin d, 1 ≤ h i
    · rw [ite_eq_left hpos]
      have hprod_eq : gowersCubeProd m j d h (walshChar (a :: rest)) =
          fun x => prodFinInt (2 ^ d) (fun s =>
            walshChar (a :: rest) (iterSpacetimeMap m j (cornerTime d h s.val) x)) := by
        funext x
        have h0 : (fun y => walshChar (a :: rest) (iterSpacetimeMap m j 0 y)) = walshChar (a :: rest) := rfl
        have hgp := gowersCubeProd_eq_prodFinInt m j d h (walshChar (a :: rest)) 0 x
        rw [h0] at hgp
        simpa only [Nat.zero_add] using hgp
      rw [hprod_eq]
      have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      rcases Int.lt_or_gt_of_ne hjm with hlt | hgt
      · simp only [hlt, ↓reduceIte] at hlo hhi
        let sStar : Fin (2 ^ d) := ⟨2 ^ d - 1, by omega⟩
        refine all_order_walsh_correlation_vanishes m j (2 ^ d)
          (fun _ => a) (fun _ => rest) (fun _ => hS)
          (fun s => cornerTime d h s.val) sStar ?_ base lo len ?_ ?_
        · intro s hs
          have hlt_idx : s.val < 2 ^ d - 1 := by
            have hne : s.val ≠ 2 ^ d - 1 := fun heq => hs (Fin.ext heq)
            omega
          have hct_lt := cornerTime_lt_max d h hpos s.val hlt_idx
          have hct_max := cornerTime_max d h
          dsimp only [sStar]
          rw [hct_max]
          have hneg : ((sumFinNat d h : Int) - (cornerTime d h s.val : Int)) * (j - (m : Int)) < 0 :=
            Int.mul_neg_of_pos_of_neg (by omega) (by omega)
          grind
        · dsimp only [sStar]; rwa [cornerTime_max d h]
        · dsimp only [sStar]; rwa [cornerTime_max d h]
      · have hnotlt : ¬(j < (m : Int)) := by omega
        simp only [hnotlt, ↓reduceIte] at hlo hhi
        let sStar : Fin (2 ^ d) := ⟨0, by omega⟩
        refine all_order_walsh_correlation_vanishes m j (2 ^ d)
          (fun _ => a) (fun _ => rest) (fun _ => hS)
          (fun s => cornerTime d h s.val) sStar ?_ base lo len ?_ ?_
        · intro s hs
          have h0 : 0 < s.val := by
            have hne : s.val ≠ 0 := fun heq => hs (Fin.ext heq)
            omega
          have hct_pos := cornerTime_pos_of_ne_zero d h hpos s.val h0 s.isLt
          dsimp only [sStar]
          rw [cornerTime_zero d h]
          have hpos_prod : 0 < (cornerTime d h s.val : Int) * (j - (m : Int)) :=
            Int.mul_pos (by omega) (by omega)
          grind
        · dsimp only [sStar]; rw [cornerTime_zero d h]; simpa using hlo
        · dsimp only [sStar]; rw [cornerTime_zero d h]; simpa using hhi
    · rw [ite_eq_right hpos]
      have hex : ∃ i : Fin d, h i = 0 := by
        apply Classical.byContradiction
        intro hno
        apply hpos
        intro i
        have : h i ≠ 0 := fun hz => hno ⟨i, hz⟩
        omega
      rcases hex with ⟨i0, hi0⟩
      have h1 : gowersCubeProd m j d h (walshChar (a :: rest)) = fun _ => 1 := by
        funext x
        exact gowersCubeProd_eq_one_of_zero_shift m j d h (walshChar (a :: rest)) (walshChar_sq _) i0 hi0 x
      rw [h1, sumBoolWin_const, Int.mul_one]
  refine ⟨hpoint, fun H hH lo len hwin => ?_⟩
  constructor
  · have hrew : sumBoxAux d H (fun h => sumBoolWin base lo len (gowersCubeProd m j d h (walshChar (a :: rest)))) =
        sumBoxAux d H (fun h => (1 - (if (∀ i : Fin d, 1 ≤ h i) then (1 : Int) else 0)) * (2 : Int) ^ len) := by
      apply sumBoxAux_congr
      intro h hh
      have ⟨hlo, hhi⟩ := hwin h hh
      rw [hpoint h lo len hlo hhi]
      by_cases hp : ∀ i : Fin d, 1 ≤ h i
      · simp [hp]
      · simp [hp]
    rw [hrew, sumBoxAux_one_sub_mul, sumBoxAux_indicator_ge d H 1 hH]
    have hle : (H - 1) ^ d ≤ H ^ d := Nat.pow_le_pow_left (by omega) d
    have hsub_cast : (((H ^ d - (H - 1) ^ d : Nat) : Int)) = ((H ^ d : Nat) : Int) - (((H - 1) ^ d : Nat) : Int) := by
      omega
    rw [hsub_cast]
  · have hb := nat_pow_sub_le_mul d H 1 hd hH
    simpa using hb

-- ============================================================================
-- Section 3: Zero-Mean Cylinder Factorization and Vanishing
-- ============================================================================

private def sumBoolWinL (base : Int → Bool) (lo : Int) : Nat → ((Int → Bool) → Int) → Int
  | 0, f => f base
  | n + 1, f =>
    sumBoolWinL base (lo + 1) n (fun x => f (setCell x lo false)) +
    sumBoolWinL base (lo + 1) n (fun x => f (setCell x lo true))

private theorem sumBoolWin_eq_sumBoolWinL (base : Int → Bool) (lo : Int) (len : Nat)
    (f : (Int → Bool) → Int) :
    sumBoolWin base lo len f = sumBoolWinL base lo len f := by
  induction len generalizing lo f with
  | zero => rfl
  | succ n ih =>
    have hpeel : ∀ (k : Nat) (g : (Int → Bool) → Int),
        sumBoolWin base lo (k + 1) g =
        sumBoolWin base (lo + 1) k (fun x => g (setCell x lo false)) +
        sumBoolWin base (lo + 1) k (fun x => g (setCell x lo true)) := by
      intro k
      induction k with
      | zero =>
        intro g
        simp only [sumBoolWin]
        have h0 : lo + ((0 : Nat) : Int) = lo := by omega
        rw [h0]
      | succ k ihk =>
        intro g
        conv => lhs; unfold sumBoolWin
        rw [ihk (fun x => g (setCell x (lo + ((k + 1 : Nat) : Int)) false)),
            ihk (fun x => g (setCell x (lo + ((k + 1 : Nat) : Int)) true))]
        conv => rhs; arg 1; unfold sumBoolWin
        conv => rhs; arg 2; unfold sumBoolWin
        have hcomm : ∀ (b1 b2 : Bool) (x : Int → Bool),
            setCell (setCell x lo b2) (lo + ((k + 1 : Nat) : Int)) b1 =
            setCell (setCell x (lo + 1 + (k : Int)) b1) lo b2 := by
          intro b1 b2 x
          funext i; unfold setCell
          have hidx : lo + ((k + 1 : Nat) : Int) = lo + 1 + (k : Int) := by omega
          rw [hidx]
          by_cases h1 : i = lo
          · rw [h1]; simp [show lo ≠ lo + 1 + (k : Int) by omega]
          · by_cases h2 : i = lo + 1 + (k : Int)
            · rw [h2]; simp [show lo + 1 + (k : Int) ≠ lo by omega]
            · simp [h1, h2]
        simp only [hcomm]
        omega
    rw [hpeel n f, ih (lo + 1), ih (lo + 1)]
    rfl

private theorem sumBoolWin_split (base : Int → Bool) (lo : Int) (n1 n2 : Nat)
    (f : (Int → Bool) → Int) :
    sumBoolWin base lo (n1 + n2) f =
    sumBoolWin base (lo + (n1 : Int)) n2 (fun y => sumBoolWin y lo n1 f) := by
  induction n2 generalizing f with
  | zero =>
    simp only [Nat.add_zero, sumBoolWin]
  | succ n2 ih =>
    have hadd : n1 + (n2 + 1) = (n1 + n2) + 1 := by omega
    rw [hadd]
    simp only [sumBoolWin]
    rw [ih (fun x => f (setCell x (lo + ((n1 + n2 : Nat) : Int)) false)),
        ih (fun x => f (setCell x (lo + ((n1 + n2 : Nat) : Int)) true))]
    have hcomm_win : ∀ (k : Nat) (y : Int → Bool) (p : Int) (b : Bool) (g : (Int → Bool) → Int),
        lo + (k : Int) ≤ p →
        sumBoolWin y lo k (fun x => g (setCell x p b)) = sumBoolWin (setCell y p b) lo k g := by
      intro k
      induction k with
      | zero => intro y p b g _; rfl
      | succ k ihk =>
        intro y p b g hp
        simp only [sumBoolWin]
        have hc : ∀ (b0 : Bool) (x : Int → Bool),
            setCell (setCell x (lo + (k : Int)) b0) p b =
            setCell (setCell x p b) (lo + (k : Int)) b0 := by
          intro b0 x; funext i; unfold setCell
          by_cases h1 : i = p
          · rw [h1]; simp [show p ≠ lo + (k : Int) by omega]
          · by_cases h2 : i = lo + (k : Int)
            · rw [h2]; simp [show lo + (k : Int) ≠ p by omega]
            · simp [h1, h2]
        simp only [hc]
        rw [ihk y p b (fun x => g (setCell x (lo + (k : Int)) false)) (by omega),
            ihk y p b (fun x => g (setCell x (lo + (k : Int)) true)) (by omega)]
    have hrew : ∀ b : Bool,
        (fun y => sumBoolWin y lo n1 (fun x => f (setCell x (lo + ((n1 + n2 : Nat) : Int)) b))) =
        (fun y => sumBoolWin (setCell y (lo + (n1 : Int) + (n2 : Int)) b) lo n1 f) := by
      intro b; funext y
      have hidx : lo + ((n1 + n2 : Nat) : Int) = lo + (n1 : Int) + (n2 : Int) := by omega
      rw [hidx]
      exact hcomm_win n1 y (lo + (n1 : Int) + (n2 : Int)) b f (by omega)
    rw [hrew false, hrew true]

private theorem sumBoolWin_subwindow_zero (base : Int → Bool) (lo : Int) (len : Nat) (p : Int) (w : Nat)
    (hp_lo : lo ≤ p) (hp_hi : p + (w : Int) ≤ lo + (len : Int))
    (f : (Int → Bool) → Int)
    (hsub : ∀ y : Int → Bool, sumBoolWin y p w f = 0) :
    sumBoolWin base lo len f = 0 := by
  let n1 : Nat := (p - lo).toNat
  let n3 : Nat := (lo + (len : Int) - (p + (w : Int))).toNat
  have hlen_eq : len = (n1 + w) + n3 := by omega
  have hp_eq : lo + (n1 : Int) = p := by omega
  rw [hlen_eq, sumBoolWin_split base lo (n1 + w) n3 f]
  have hzero : ∀ y : Int → Bool, sumBoolWin y lo (n1 + w) f = 0 := by
    intro y
    rw [sumBoolWin_split y lo n1 w f, hp_eq]
    have hcomm_out : ∀ (k : Nat) (z : Int → Bool) (g : (Int → Bool) → Int),
        sumBoolWin z p k (fun u => sumBoolWin u lo n1 g) =
        sumBoolWin z lo n1 (fun x => sumBoolWin x p k g) := by
      intro k
      induction k with
      | zero => intro z g; rfl
      | succ k ihk =>
        intro z g
        simp only [sumBoolWin]
        have hadd : ∀ (m : Nat) (z0 : Int → Bool) (g1 g2 : (Int → Bool) → Int),
            sumBoolWin z0 lo m g1 + sumBoolWin z0 lo m g2 = sumBoolWin z0 lo m (fun x => g1 x + g2 x) := by
          intro m
          induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm => intro z0 g1 g2; simp only [sumBoolWin, ← ihm]; omega
        have hpush : ∀ (m : Nat) (z0 : Int → Bool) (q : Int) (b : Bool) (h0 : (Int → Bool) → Int),
            lo + (m : Int) ≤ q →
            sumBoolWin (setCell z0 q b) lo m h0 = sumBoolWin z0 lo m (fun x => h0 (setCell x q b)) := by
          intro m
          induction m with
          | zero => intro _ _ _ _ _; rfl
          | succ m ihm =>
            intro z0 q b h0 hq
            simp only [sumBoolWin]
            have hc : ∀ (b0 : Bool) (x : Int → Bool),
                setCell (setCell x (lo + (m : Int)) b0) q b =
                setCell (setCell x q b) (lo + (m : Int)) b0 := by
              intro b0 x; funext i; unfold setCell
              by_cases h1 : i = q
              · rw [h1]; simp [show q ≠ lo + (m : Int) by omega]
              · by_cases h2 : i = lo + (m : Int)
                · rw [h2]; simp [show lo + (m : Int) ≠ q by omega]
                · simp [h1, h2]
            rw [ihm z0 q b (fun x => h0 (setCell x (lo + (m : Int)) false)) (by omega),
                ihm z0 q b (fun x => h0 (setCell x (lo + (m : Int)) true)) (by omega)]
            simp only [hc]
        have hp_ge : lo + (n1 : Int) ≤ p + (k : Int) := by omega
        have hstep : ∀ b : Bool,
            sumBoolWin z p k (fun u => sumBoolWin (setCell u (p + (k : Int)) b) lo n1 g) =
            sumBoolWin z lo n1 (fun x => sumBoolWin x p k (fun u => g (setCell u (p + (k : Int)) b))) := by
          intro b
          have h1 : (fun u => sumBoolWin (setCell u (p + (k : Int)) b) lo n1 g) =
              (fun u => sumBoolWin u lo n1 (fun x => g (setCell x (p + (k : Int)) b))) := by
            funext u; exact hpush n1 u (p + (k : Int)) b g hp_ge
          rw [h1]
          exact ihk z (fun x => g (setCell x (p + (k : Int)) b))
        rw [hstep false, hstep true, hadd]
    rw [hcomm_out w y f]
    rw [sumBoolWin_congr y (fun x => hsub x), sumBoolWin_const]
    simp
  rw [sumBoolWin_congr base hzero, sumBoolWin_const]
  simp

private theorem sumBoolWin_upper_tri_bijection (base1 base2 : Int → Bool) (a p : Int) (n : Nat)
    (T : (Int → Bool) → (Int → Bool))
    (hflip_diag : ∀ x (k : Nat), k < n →
      T (flipSite (p + (k : Int)) x) (a + (k : Int)) = !(T x (a + (k : Int))))
    (hflip_gt : ∀ x (k r : Nat), k < r → r < n →
      T (flipSite (p + (k : Int)) x) (a + (r : Int)) = T x (a + (r : Int)))
    (f : (Int → Bool) → Int)
    (hf : ∀ u v, (∀ k : Nat, k < n → u (a + (k : Int)) = v (a + (k : Int))) → f u = f v) :
    sumBoolWin base1 p n (fun x => f (T x)) = sumBoolWin base2 a n f := by
  rw [sumBoolWin_eq_sumBoolWinL, sumBoolWin_eq_sumBoolWinL]
  induction n generalizing a p T f with
  | zero =>
    simp only [sumBoolWinL]
    exact hf _ _ (fun k hk => by omega)
  | succ n ih =>
    simp only [sumBoolWinL]
    have hstep : ∀ x : Int → Bool,
        f (T (setCell x p false)) + f (T (setCell x p true)) =
        f (setCell (T (setCell x p false)) a false) + f (setCell (T (setCell x p false)) a true) := by
      intro x
      have hfl : setCell x p true = flipSite p (setCell x p false) := by
        funext i; unfold setCell flipSite
        by_cases h : i = p
        · subst h; simp
        · simp [h]
      rw [hfl]
      have hdiag := hflip_diag (setCell x p false) 0 (by omega)
      have hp0 : p + ((0 : Nat) : Int) = p := by omega
      have ha0 : a + ((0 : Nat) : Int) = a := by omega
      rw [hp0, ha0] at hdiag
      have hrest : ∀ k : Nat, k < n →
          T (flipSite p (setCell x p false)) (a + ((k + 1 : Nat) : Int)) =
          T (setCell x p false) (a + ((k + 1 : Nat) : Int)) := by
        intro k hk
        have hg := hflip_gt (setCell x p false) 0 (k + 1) (by omega) (by omega)
        rwa [hp0] at hg
      let b0 := T (setCell x p false) a
      have heq0 : f (T (setCell x p false)) = f (setCell (T (setCell x p false)) a b0) := by
        apply hf; intro k hk
        cases k with
        | zero => simp [setCell, b0]
        | succ k =>
          have hne : a + ((k + 1 : Nat) : Int) ≠ a := by omega
          simp only [setCell, hne, ↓reduceIte]
      have heq1 : f (T (flipSite p (setCell x p false))) = f (setCell (T (setCell x p false)) a (!b0)) := by
        apply hf; intro k hk
        cases k with
        | zero => simp [setCell, b0, hdiag]
        | succ k =>
          have hne : a + ((k + 1 : Nat) : Int) ≠ a := by omega
          simp only [setCell, hne, ↓reduceIte]
          exact hrest k (by omega)
      rw [heq0, heq1]
      cases b0 <;> simp <;> omega
    have hadd_L : ∀ (b0 : Int → Bool) (lo' : Int) (k : Nat) (g1 g2 : (Int → Bool) → Int),
        sumBoolWinL b0 lo' k g1 + sumBoolWinL b0 lo' k g2 = sumBoolWinL b0 lo' k (fun x => g1 x + g2 x) := by
      intro b0 lo' k
      induction k generalizing lo' with
      | zero => intro g1 g2; rfl
      | succ k ihk => intro g1 g2; simp only [sumBoolWinL, ← ihk]; omega
    have hcongr_L : ∀ (b0 : Int → Bool) (lo' : Int) (k : Nat) (g1 g2 : (Int → Bool) → Int),
        (∀ x, g1 x = g2 x) → sumBoolWinL b0 lo' k g1 = sumBoolWinL b0 lo' k g2 := by
      intro b0 lo' k
      induction k generalizing lo' with
      | zero => intro g1 g2 h; exact h _
      | succ k ihk =>
        intro g1 g2 h
        simp only [sumBoolWinL]
        rw [ihk (lo' + 1) _ _ (fun x => h _), ihk (lo' + 1) _ _ (fun x => h _)]
    rw [hadd_L, hcongr_L base1 (p + 1) n _ _ hstep, ← hadd_L]
    let T' : (Int → Bool) → (Int → Bool) := fun x => T (setCell x p false)
    have hflip_diag' : ∀ x (k : Nat), k < n →
        T' (flipSite ((p + 1) + (k : Int)) x) ((a + 1) + (k : Int)) = !(T' x ((a + 1) + (k : Int))) := by
      intro x k hk
      dsimp only [T']
      have hcomm : setCell (flipSite (p + 1 + (k : Int)) x) p false =
          flipSite (p + ((k + 1 : Nat) : Int)) (setCell x p false) := by
        funext i; unfold setCell flipSite
        have hidx : p + 1 + (k : Int) = p + ((k + 1 : Nat) : Int) := by omega
        rw [hidx]
        by_cases h1 : i = p
        · rw [h1]; simp only [ite_true]; rw [ite_eq_right (by omega : p ≠ p + ((k + 1 : Nat) : Int))]
        · simp only [h1, ↓reduceIte]
      rw [hcomm, show a + 1 + (k : Int) = a + ((k + 1 : Nat) : Int) by omega]
      exact hflip_diag (setCell x p false) (k + 1) (by omega)
    have hflip_gt' : ∀ x (k r : Nat), k < r → r < n →
        T' (flipSite ((p + 1) + (k : Int)) x) ((a + 1) + (r : Int)) = T' x ((a + 1) + (r : Int)) := by
      intro x k r hkr hr
      dsimp only [T']
      have hcomm : setCell (flipSite (p + 1 + (k : Int)) x) p false =
          flipSite (p + ((k + 1 : Nat) : Int)) (setCell x p false) := by
        funext i; unfold setCell flipSite
        have hidx : p + 1 + (k : Int) = p + ((k + 1 : Nat) : Int) := by omega
        rw [hidx]
        by_cases h1 : i = p
        · rw [h1]; simp only [ite_true]; rw [ite_eq_right (by omega : p ≠ p + ((k + 1 : Nat) : Int))]
        · simp only [h1, ↓reduceIte]
      rw [hcomm, show a + 1 + (r : Int) = a + ((r + 1 : Nat) : Int) by omega]
      exact hflip_gt (setCell x p false) (k + 1) (r + 1) (by omega) (by omega)
    have hfb : ∀ b : Bool,
        sumBoolWinL base1 (p + 1) n (fun x => f (setCell (T' x) a b)) =
        sumBoolWinL base2 (a + 1) n (fun x => f (setCell x a b)) := by
      intro b
      exact ih (a + 1) (p + 1) T' hflip_diag' hflip_gt' (fun x => f (setCell x a b)) (fun u v huv => by
        apply hf; intro k hk
        cases k with
        | zero => simp [setCell]
        | succ k =>
          simp only [setCell, show a + ((k + 1 : Nat) : Int) ≠ a by omega, ↓reduceIte]
          rw [show a + ((k + 1 : Nat) : Int) = a + 1 + (k : Int) by omega]
          exact huv k (by omega))
    rw [hfb false, hfb true]

private theorem iterSpacetimeMap_support_left (m : Nat) (j : Int) (t : Nat) (a : Int) (W : Nat)
    (f : (Int → Bool) → Int)
    (hf : ∀ u v, (∀ k : Nat, k < W + 1 → u (a + (k : Int)) = v (a + (k : Int))) → f u = f v)
    (x y : Int → Bool) (hxy : ∀ i : Int, a + (t : Int) * (j - (m : Int)) ≤ i → x i = y i) :
    f (iterSpacetimeMap m j t x) = f (iterSpacetimeMap m j t y) := by
  apply hf
  intro k _
  rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
  unfold spacetimeMap shiftCfg
  apply evol_window
  intro q h1 _
  apply hxy
  rw [Int.natCast_mul] at h1
  grind

private theorem gowersCubeProd_split_lt (m : Nat) (j : Int) (hjm : j < (m : Int))
    (a : Int) (W : Nat) (f : (Int → Bool) → Int)
    (hf : ∀ u v, (∀ k : Nat, k < W + 1 → u (a + (k : Int)) = v (a + (k : Int))) → f u = f v)
    (d : Nat) (h : Fin d → Nat) (H0 : Nat)
    (hH0 : (W : Int) < (H0 : Int) * ((m : Int) - j))
    (hge : ∀ i : Fin d, H0 ≤ h i) (t0 : Nat) :
    ∃ rest : (Int → Bool) → Int,
      (∀ x, gowersCubeProd m j d h (fun y => f (iterSpacetimeMap m j t0 y)) x =
        f (iterSpacetimeMap m j (t0 + sumFinNat d h) x) * rest x) ∧
      (∀ x y, (∀ i, a + ((t0 + sumFinNat d h : Nat) : Int) * (j - (m : Int)) + (W : Int) < i → x i = y i) →
        rest x = rest y) := by
  induction d generalizing t0 with
  | zero =>
    refine ⟨fun _ => 1, fun x => by simp [gowersCubeProd, sumFinNat], fun _ _ _ => rfl⟩
  | succ d ih =>
    let h' : Fin d → Nat := fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hge' : ∀ i : Fin d, H0 ≤ h' i := fun i => hge ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hlast : H0 ≤ h ⟨d, Nat.lt_succ_self d⟩ := hge ⟨d, Nat.lt_succ_self d⟩
    rcases ih h' hge' (t0 + h ⟨d, Nat.lt_succ_self d⟩) with ⟨rest2, hprod2, hind2⟩
    let factor1 : (Int → Bool) → Int := gowersCubeProd m j d h' (fun y => f (iterSpacetimeMap m j t0 y))
    have hsum_eq : t0 + h ⟨d, Nat.lt_succ_self d⟩ + sumFinNat d h' =
        t0 + (sumFinNat d h' + h ⟨d, Nat.lt_succ_self d⟩) := by omega
    have hfac1_ind : ∀ (d1 : Nat) (h1 : Fin d1 → Nat) (t1 : Nat) (x y : Int → Bool),
        (∀ i, a + ((t1 + sumFinNat d1 h1 : Nat) : Int) * (j - (m : Int)) ≤ i → x i = y i) →
        gowersCubeProd m j d1 h1 (fun z => f (iterSpacetimeMap m j t1 z)) x =
        gowersCubeProd m j d1 h1 (fun z => f (iterSpacetimeMap m j t1 z)) y := by
      intro d1
      induction d1 with
      | zero =>
        intro h1 t1 x y hxy
        simp only [gowersCubeProd, sumFinNat, Nat.add_zero] at *
        exact iterSpacetimeMap_support_left m j t1 a W f hf x y hxy
      | succ d1 ih1 =>
        intro h1 t1 x y hxy
        simp only [gowersCubeProd, sumFinNat] at *
        have hshift : (fun z => f (iterSpacetimeMap m j t1 (iterSpacetimeMap m j (h1 ⟨d1, Nat.lt_succ_self d1⟩) z))) =
            (fun z => f (iterSpacetimeMap m j (t1 + h1 ⟨d1, Nat.lt_succ_self d1⟩) z)) := by
          funext z; rw [iterSpacetimeMap_add]
        rw [hshift]
        have hle_left : a + ((t1 + (sumFinNat d1 (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + h1 ⟨d1, Nat.lt_succ_self d1⟩) : Nat) : Int) * (j - (m : Int)) ≤
            a + ((t1 + sumFinNat d1 (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) : Nat) : Int) * (j - (m : Int)) := by
          have hnonpos : (h1 ⟨d1, Nat.lt_succ_self d1⟩ : Int) * (j - (m : Int)) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          grind
        have e1 := ih1 (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) t1 x y (fun i hi => hxy i (Int.le_trans hle_left hi))
        have e2 := ih1 (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (t1 + h1 ⟨d1, Nat.lt_succ_self d1⟩) x y
          (fun i hi => hxy i (by
            have hcast : ((t1 + h1 ⟨d1, Nat.lt_succ_self d1⟩ + sumFinNat d1 (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) : Nat) : Int) =
                ((t1 + (sumFinNat d1 (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + h1 ⟨d1, Nat.lt_succ_self d1⟩) : Nat) : Int) := by omega
            rwa [← hcast]))
        rw [e1, e2]
    refine ⟨fun x => factor1 x * rest2 x, ?_, ?_⟩
    · intro x
      simp only [gowersCubeProd, sumFinNat]
      have hshift : (fun y => f (iterSpacetimeMap m j t0 (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y))) =
          (fun y => f (iterSpacetimeMap m j (t0 + h ⟨d, Nat.lt_succ_self d⟩) y)) := by
        funext y; rw [iterSpacetimeMap_add]
      rw [hshift, hprod2 x, hsum_eq]
      dsimp only [factor1]; grind
    · intro x y hxy
      have hgap : a + ((t0 + (sumFinNat d h' + h ⟨d, Nat.lt_succ_self d⟩) : Nat) : Int) * (j - (m : Int)) + (W : Int) <
          a + ((t0 + sumFinNat d h' : Nat) : Int) * (j - (m : Int)) := by
        have hmul_le : (H0 : Int) * ((m : Int) - j) ≤ (h ⟨d, Nat.lt_succ_self d⟩ : Int) * ((m : Int) - j) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        grind
      have e1 : factor1 x = factor1 y := hfac1_ind d h' t0 x y (fun i hi => hxy i (Int.lt_of_lt_of_le hgap hi))
      have e2 : rest2 x = rest2 y := hind2 x y (fun i hi => hxy i (by
        have hcast : ((t0 + h ⟨d, Nat.lt_succ_self d⟩ + sumFinNat d h' : Nat) : Int) =
            ((t0 + (sumFinNat d h' + h ⟨d, Nat.lt_succ_self d⟩) : Nat) : Int) := by omega
        rwa [hcast] at hi))
      dsimp only [factor1] at e1 ⊢
      rw [e1, e2]

private theorem gowersCubeProd_split_gt (m : Nat) (j : Int) (hjm : (m : Int) < j)
    (a : Int) (W : Nat) (f : (Int → Bool) → Int)
    (hf : ∀ u v, (∀ k : Nat, k < W + 1 → u (a + (k : Int)) = v (a + (k : Int))) → f u = f v)
    (d : Nat) (h : Fin d → Nat) (H0 : Nat)
    (hH0 : (W : Int) < (H0 : Int) * (j - (m : Int)))
    (hge : ∀ i : Fin d, H0 ≤ h i) (t0 : Nat) :
    ∃ rest : (Int → Bool) → Int,
      (∀ x, gowersCubeProd m j d h (fun y => f (iterSpacetimeMap m j t0 y)) x =
        f (iterSpacetimeMap m j t0 x) * rest x) ∧
      (∀ x y, (∀ i, a + (t0 : Int) * (j - (m : Int)) + (W : Int) < i → x i = y i) →
        rest x = rest y) := by
  induction d generalizing t0 with
  | zero =>
    refine ⟨fun _ => 1, fun x => by simp [gowersCubeProd], fun _ _ _ => rfl⟩
  | succ d ih =>
    let h' : Fin d → Nat := fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hge' : ∀ i : Fin d, H0 ≤ h' i := fun i => hge ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hlast : H0 ≤ h ⟨d, Nat.lt_succ_self d⟩ := hge ⟨d, Nat.lt_succ_self d⟩
    rcases ih h' hge' t0 with ⟨rest1, hprod1, hind1⟩
    let factor2 : (Int → Bool) → Int :=
      gowersCubeProd m j d h' (fun y => f (iterSpacetimeMap m j (t0 + h ⟨d, Nat.lt_succ_self d⟩) y))
    have hfac2_ind : ∀ (d1 : Nat) (h1 : Fin d1 → Nat) (t1 : Nat) (x y : Int → Bool),
        (∀ i, a + (t1 : Int) * (j - (m : Int)) ≤ i → x i = y i) →
        gowersCubeProd m j d1 h1 (fun z => f (iterSpacetimeMap m j t1 z)) x =
        gowersCubeProd m j d1 h1 (fun z => f (iterSpacetimeMap m j t1 z)) y := by
      intro d1
      induction d1 with
      | zero =>
        intro h1 t1 x y hxy
        exact iterSpacetimeMap_support_left m j t1 a W f hf x y hxy
      | succ d1 ih1 =>
        intro h1 t1 x y hxy
        simp only [gowersCubeProd]
        have hshift : (fun z => f (iterSpacetimeMap m j t1 (iterSpacetimeMap m j (h1 ⟨d1, Nat.lt_succ_self d1⟩) z))) =
            (fun z => f (iterSpacetimeMap m j (t1 + h1 ⟨d1, Nat.lt_succ_self d1⟩) z)) := by
          funext z; rw [iterSpacetimeMap_add]
        rw [hshift]
        have hle_right : a + (t1 : Int) * (j - (m : Int)) ≤
            a + ((t1 + h1 ⟨d1, Nat.lt_succ_self d1⟩ : Nat) : Int) * (j - (m : Int)) := by
          have hnn : 0 ≤ (h1 ⟨d1, Nat.lt_succ_self d1⟩ : Int) * (j - (m : Int)) :=
            Int.mul_nonneg (by omega) (by omega)
          grind
        rw [ih1 _ t1 x y hxy, ih1 _ (t1 + h1 ⟨d1, Nat.lt_succ_self d1⟩) x y
          (fun i hi => hxy i (Int.le_trans hle_right hi))]
    refine ⟨fun x => rest1 x * factor2 x, ?_, ?_⟩
    · intro x
      simp only [gowersCubeProd]
      have hshift : (fun y => f (iterSpacetimeMap m j t0 (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y))) =
          (fun y => f (iterSpacetimeMap m j (t0 + h ⟨d, Nat.lt_succ_self d⟩) y)) := by
        funext y; rw [iterSpacetimeMap_add]
      rw [hshift, hprod1 x]
      dsimp only [factor2]; grind
    · intro x y hxy
      have hgap : a + (t0 : Int) * (j - (m : Int)) + (W : Int) <
          a + ((t0 + h ⟨d, Nat.lt_succ_self d⟩ : Nat) : Int) * (j - (m : Int)) := by
        have hmul_le : (H0 : Int) * (j - (m : Int)) ≤ (h ⟨d, Nat.lt_succ_self d⟩ : Int) * (j - (m : Int)) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        grind
      dsimp only [factor2]
      rw [hind1 x y hxy, hfac2_ind d h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) x y
        (fun i hi => hxy i (Int.lt_of_lt_of_le hgap hi))]

private theorem gowersCubeProd_abs_le (m : Nat) (j : Int) (d : Nat) (h : Fin d → Nat)
    (f : (Int → Bool) → Int) (M : Int) (hM : 0 ≤ M) (hf : ∀ x, ((f x).natAbs : Int) ≤ M) (x : Int → Bool) :
    ((gowersCubeProd m j d h f x).natAbs : Int) ≤ M ^ (2 ^ d) := by
  induction d generalizing f with
  | zero =>
    simp only [gowersCubeProd, Nat.pow_zero, Int.pow_one]
    exact hf x
  | succ d ih =>
    simp only [gowersCubeProd]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f hf
    have h2 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) (fun y => hf _)
    have hmul : ((gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f x *
                  gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) x).natAbs : Int) =
                ((gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) f x).natAbs : Int) *
                ((gowersCubeProd m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun y => f (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y)) x).natAbs : Int) := by
      rw [Int.natAbs_mul, Int.natCast_mul]
    rw [hmul]
    have hpow : M ^ (2 ^ (d + 1)) = M ^ (2 ^ d) * M ^ (2 ^ d) := by
      rw [Nat.pow_succ, Nat.mul_two, Int.pow_add]
    rw [hpow]
    exact Int.mul_le_mul h1 h2 (Int.natCast_nonneg _) (Int.pow_nonneg hM)

/-- Finite-window dynamical Gowers cube vanishing and box-sum bound for zero-mean cylinders.
For any spacetime map `spacetimeMap m j` (`j ≠ m`), cylinder `f` supported on
`[a, a + W]` with `sumBoolWin base a (W + 1) f = 0` and `∀ x, (f x).natAbs ≤ M`, order `d ≥ 1`,
and exterior `base`, setting `gap := (j - m).natAbs` and `H0 := W / gap + 1`:
1. For every `h` with `∀ i, H0 ≤ h i` and every window `[lo, lo + len)` containing
   `[p, p + W + 1)` (where `p = a + sumFinNat d h * (j - m)` if `j < m` and `p = a` if `m < j`),
   `sumBoolWin base lo len (gowersCubeProd m j d h f) = 0`.
2. For every `H : Nat` and window `[lo, lo + len)` covering `[p, p + W + 1)` whenever `∀ i, H0 ≤ h i`
   and `∀ i, h i < H`,
   `|(sumBoxAux d H (fun h => sumBoolWin base lo len (gowersCubeProd m j d h f)))| ≤
    d * H0 * H ^ (d - 1) * (2 ^ len * M ^ (2 ^ d))`. -/
theorem cylinder_gowers_cube_factorization_and_vanishing
    (m : Nat) (j : Int) (hjm : j ≠ (m : Int))
    (a : Int) (W : Nat) (f : (Int → Bool) → Int) (base : Int → Bool)
    (hf_supp : ∀ u v, (∀ k : Nat, k < W + 1 → u (a + (k : Int)) = v (a + (k : Int))) → f u = f v)
    (hf_zero : sumBoolWin base a (W + 1) f = 0)
    (M : Int) (hf_bd : ∀ x, ((f x).natAbs : Int) ≤ M)
    (d : Nat) (hd : 1 ≤ d) :
    let gap : Nat := (j - (m : Int)).natAbs
    let H0 : Nat := W / gap + 1
    (∀ (h : Fin d → Nat) (lo : Int) (len : Nat),
      (∀ i : Fin d, H0 ≤ h i) →
      let p := if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a
      lo ≤ p → p + ((W + 1 : Nat) : Int) ≤ lo + (len : Int) →
      sumBoolWin base lo len (gowersCubeProd m j d h f) = 0) ∧
    (∀ (H : Nat) (lo : Int) (len : Nat),
      (∀ h : Fin d → Nat, (∀ i, h i < H) → (∀ i, H0 ≤ h i) →
        let p := if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a
        lo ≤ p ∧ p + ((W + 1 : Nat) : Int) ≤ lo + (len : Int)) →
      ((sumBoxAux d H (fun h => sumBoolWin base lo len (gowersCubeProd m j d h f))).natAbs : Int) ≤
        ((d * H0 * H ^ (d - 1) : Nat) : Int) * ((2 : Int) ^ len * M ^ (2 ^ d))) := by
  intro gap H0
  have hM : 0 ≤ M := Int.le_trans (Int.natCast_nonneg _) (hf_bd base)
  have hgap_pos : 1 ≤ gap := by
    dsimp only [gap]
    have : j - (m : Int) ≠ 0 := by omega
    omega
  have hW_lt : W < H0 * gap := by
    dsimp only [H0]
    have hdiv := Nat.div_add_mod W gap
    have hmod := Nat.mod_lt W hgap_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (W / gap) gap]
    omega
  have hvanish : ∀ (h : Fin d → Nat) (lo : Int) (len : Nat),
      (∀ i : Fin d, H0 ≤ h i) →
      let p := if j < (m : Int) then a + (sumFinNat d h : Int) * (j - (m : Int)) else a
      lo ≤ p → p + ((W + 1 : Nat) : Int) ≤ lo + (len : Int) →
      sumBoolWin base lo len (gowersCubeProd m j d h f) = 0 := by
    intro h lo len hge p hlo hhi
    apply sumBoolWin_subwindow_zero base lo len p (W + 1) hlo hhi
    intro y
    rcases Int.lt_or_gt_of_ne hjm with hlt | hgt
    · have hp_eq : p = a + (sumFinNat d h : Int) * (j - (m : Int)) := by simp [p, hlt]
      have hH0_int : (W : Int) < (H0 : Int) * ((m : Int) - j) := by
        have hge_gap : (gap : Int) = (m : Int) - j := by dsimp only [gap]; omega
        rw [← hge_gap]; exact_mod_cast hW_lt
      rcases gowersCubeProd_split_lt m j hlt a W f hf_supp d h H0 hH0_int hge 0 with ⟨rest, hprod, hind⟩
      have h0 : (fun z => f (iterSpacetimeMap m j 0 z)) = f := rfl
      rw [h0, Nat.zero_add] at hprod
      rw [Nat.zero_add] at hind
      have hrest_win : ∀ (k : Nat) (z : Int → Bool), k ≤ W + 1 →
          sumBoolWin z p k (gowersCubeProd m j d h f) =
          rest z * sumBoolWin z p k (fun x => f (iterSpacetimeMap m j (sumFinNat d h) x)) := by
        intro k
        induction k with
        | zero =>
          intro z _
          simp only [sumBoolWin, hprod z, Int.mul_comm]
        | succ k ihk =>
          intro z hk
          simp only [sumBoolWin]
          have hrz : ∀ b : Bool, rest (setCell z (p + (k : Int)) b) = rest z := by
            intro b
            apply hind
            intro i hi
            unfold setCell
            simp [show i ≠ p + (k : Int) by rw [hp_eq]; omega]
          have hrec_f := ihk (setCell z (p + (k : Int)) false) (by omega)
          have hrec_t := ihk (setCell z (p + (k : Int)) true) (by omega)
          have hpush : ∀ (m0 : Nat) (z0 : Int → Bool) (q : Int) (b : Bool) (g : (Int → Bool) → Int),
              p + (m0 : Int) ≤ q →
              sumBoolWin (setCell z0 q b) p m0 g = sumBoolWin z0 p m0 (fun x => g (setCell x q b)) := by
            intro m0
            induction m0 with
            | zero => intro _ _ _ _ _; rfl
            | succ m0 ihm0 =>
              intro z0 q b g hq
              simp only [sumBoolWin]
              have hc : ∀ (b0 : Bool) (x : Int → Bool),
                  setCell (setCell x (p + (m0 : Int)) b0) q b =
                  setCell (setCell x q b) (p + (m0 : Int)) b0 := by
                intro b0 x; funext i; unfold setCell
                by_cases h1 : i = q
                · rw [h1]; simp [show q ≠ p + (m0 : Int) by omega]
                · by_cases h2 : i = p + (m0 : Int)
                  · rw [h2]; simp [show p + (m0 : Int) ≠ q by omega]
                  · simp [h1, h2]
              rw [ihm0 z0 q b (fun x => g (setCell x (p + (m0 : Int)) false)) (by omega),
                  ihm0 z0 q b (fun x => g (setCell x (p + (m0 : Int)) true)) (by omega)]
              simp only [hc]
          have hpf := hpush k z (p + (k : Int)) false (fun x => f (iterSpacetimeMap m j (sumFinNat d h) x)) (Int.le_refl _)
          have hpt := hpush k z (p + (k : Int)) true (fun x => f (iterSpacetimeMap m j (sumFinNat d h) x)) (Int.le_refl _)
          rw [← hpush k z (p + (k : Int)) false (gowersCubeProd m j d h f) (Int.le_refl _),
              ← hpush k z (p + (k : Int)) true (gowersCubeProd m j d h f) (Int.le_refl _),
              ← hpf, ← hpt, hrec_f, hrec_t, hrz false, hrz true, Int.mul_add]
      rw [hrest_win (W + 1) y (Nat.le_refl _)]
      have hbij : sumBoolWin y p (W + 1) (fun x => f (iterSpacetimeMap m j (sumFinNat d h) x)) =
          sumBoolWin base a (W + 1) f := by
        apply sumBoolWin_upper_tri_bijection y base a p (W + 1) (iterSpacetimeMap m j (sumFinNat d h))
        · intro x k hk
          rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
          unfold spacetimeMap shiftCfg
          have hidx : p + (k : Int) = (a + (k : Int) + (sumFinNat d h : Int) * j) - ((sumFinNat d h * m : Nat) : Int) := by
            rw [hp_eq, Int.natCast_mul]; grind
          rw [hidx]
          exact (evol_flip_left_cone (sumFinNat d h * m)).2 x _
        · intro x k r hkr hr
          rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
          unfold spacetimeMap shiftCfg
          have hlt' : p + (k : Int) < (a + (r : Int) + (sumFinNat d h : Int) * j) - ((sumFinNat d h * m : Nat) : Int) := by
            rw [hp_eq, Int.natCast_mul]; grind
          exact (evol_flip_left_cone (sumFinNat d h * m)).1 x _ _ hlt'
        · exact hf_supp
      rw [hbij, hf_zero, Int.mul_zero]
    · have hnotlt : ¬(j < (m : Int)) := by omega
      have hp_eq : p = a := by simp [p, hnotlt]
      have hH0_int : (W : Int) < (H0 : Int) * (j - (m : Int)) := by
        have hge_gap : (gap : Int) = j - (m : Int) := by dsimp only [gap]; omega
        rw [← hge_gap]; exact_mod_cast hW_lt
      rcases gowersCubeProd_split_gt m j hgt a W f hf_supp d h H0 hH0_int hge 0 with ⟨rest, hprod, hind⟩
      have h0 : (fun z => f (iterSpacetimeMap m j 0 z)) = f := rfl
      rw [h0] at hprod
      have hrest_win : ∀ (k : Nat) (z : Int → Bool), k ≤ W + 1 →
          sumBoolWin z p k (gowersCubeProd m j d h f) = rest z * sumBoolWin z p k f := by
        intro k
        induction k with
        | zero =>
          intro z _
          simp only [sumBoolWin, hprod z, iterSpacetimeMap, Int.mul_comm]
        | succ k ihk =>
          intro z hk
          simp only [sumBoolWin]
          have hrz : ∀ b : Bool, rest (setCell z (p + (k : Int)) b) = rest z := by
            intro b
            apply hind
            intro i hi
            unfold setCell
            simp [show i ≠ p + (k : Int) by rw [hp_eq]; omega]
          have hpush : ∀ (m0 : Nat) (z0 : Int → Bool) (q : Int) (b : Bool) (g : (Int → Bool) → Int),
              p + (m0 : Int) ≤ q →
              sumBoolWin (setCell z0 q b) p m0 g = sumBoolWin z0 p m0 (fun x => g (setCell x q b)) := by
            intro m0
            induction m0 with
            | zero => intro _ _ _ _ _; rfl
            | succ m0 ihm0 =>
              intro z0 q b g hq
              simp only [sumBoolWin]
              have hc : ∀ (b0 : Bool) (x : Int → Bool),
                  setCell (setCell x (p + (m0 : Int)) b0) q b =
                  setCell (setCell x q b) (p + (m0 : Int)) b0 := by
                intro b0 x; funext i; unfold setCell
                by_cases h1 : i = q
                · rw [h1]; simp [show q ≠ p + (m0 : Int) by omega]
                · by_cases h2 : i = p + (m0 : Int)
                  · rw [h2]; simp [show p + (m0 : Int) ≠ q by omega]
                  · simp [h1, h2]
              rw [ihm0 z0 q b (fun x => g (setCell x (p + (m0 : Int)) false)) (by omega),
                  ihm0 z0 q b (fun x => g (setCell x (p + (m0 : Int)) true)) (by omega)]
              simp only [hc]
          rw [← hpush k z (p + (k : Int)) false _ (Int.le_refl _),
              ← hpush k z (p + (k : Int)) true _ (Int.le_refl _),
              ← hpush k z (p + (k : Int)) false _ (Int.le_refl _),
              ← hpush k z (p + (k : Int)) true _ (Int.le_refl _)]
          rw [ihk _ (by omega), ihk _ (by omega), hrz false, hrz true, Int.mul_add]
      rw [hrest_win (W + 1) y (Nat.le_refl _), hp_eq]
      have hbase_indep : sumBoolWin y a (W + 1) f = sumBoolWin base a (W + 1) f :=
        sumBoolWin_upper_tri_bijection y base a a (W + 1) id
          (fun x k _ => by simp [flipSite])
          (fun x k r hkr _ => by simp [flipSite, show a + (r : Int) ≠ a + (k : Int) by omega])
          f hf_supp
      rw [hbase_indep, hf_zero, Int.mul_zero]
  refine ⟨hvanish, fun H lo len hwin => ?_⟩
  have hB_nn : 0 ≤ (2 : Int) ^ len * M ^ (2 ^ d) :=
    Int.mul_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg hM)
  have h1 := sumBoxAux_abs_le d H (fun h => sumBoolWin base lo len (gowersCubeProd m j d h f))
  have hpoint_bd : ∀ h : Fin d → Nat, (∀ i, h i < H) →
      ((sumBoolWin base lo len (gowersCubeProd m j d h f)).natAbs : Int) ≤
      (if (∀ i : Fin d, H0 ≤ h i) then (0 : Int) else 1) * ((2 : Int) ^ len * M ^ (2 ^ d)) := by
    intro h hh
    by_cases hge : ∀ i : Fin d, H0 ≤ h i
    · have ⟨hlo, hhi⟩ := hwin h hh hge
      rw [hvanish h lo len hge hlo hhi]
      simp [hge]
    · rw [ite_eq_right (fun hp => absurd hp hge), Int.one_mul]
      exact sumBoolWin_abs_le_const base lo len (M ^ (2 ^ d)) _
        (gowersCubeProd_abs_le m j d h f M hM hf_bd)
  have h2 := Int.le_trans h1 (sumBoxAux_le hpoint_bd)
  by_cases hle : H0 ≤ H
  · have hrew : sumBoxAux d H (fun h => (if (∀ i : Fin d, H0 ≤ h i) then (0 : Int) else 1) * ((2 : Int) ^ len * M ^ (2 ^ d))) =
        sumBoxAux d H (fun h => (1 - (if (∀ i : Fin d, H0 ≤ h i) then (1 : Int) else 0)) * ((2 : Int) ^ len * M ^ (2 ^ d))) := by
      apply sumBoxAux_congr; intro h _; by_cases hp : ∀ i : Fin d, H0 ≤ h i <;> simp [hp]
    rw [hrew, sumBoxAux_one_sub_mul, sumBoxAux_indicator_ge d H H0 hle] at h2
    have hpow_le : (H - H0) ^ d ≤ H ^ d := Nat.pow_le_pow_left (Nat.sub_le H H0) d
    have hbd_nat := nat_pow_sub_le_mul d H H0 hd hle
    have hbd_int : ((H ^ d : Nat) : Int) - (((H - H0) ^ d : Nat) : Int) ≤ ((d * H0 * H ^ (d - 1) : Nat) : Int) := by
      omega
    exact Int.le_trans h2 (Int.mul_le_mul_of_nonneg_right hbd_int hB_nn)
  · have htriv : sumBoxAux d H (fun h => (if (∀ i : Fin d, H0 ≤ h i) then (0 : Int) else 1) * ((2 : Int) ^ len * M ^ (2 ^ d))) ≤
        ((H ^ d : Nat) : Int) * ((2 : Int) ^ len * M ^ (2 ^ d)) := by
      rw [← sumBoxAux_const d H ((2 : Int) ^ len * M ^ (2 ^ d))]
      apply sumBoxAux_le
      intro h _
      by_cases hp : ∀ i : Fin d, H0 ≤ h i
      · simp [hp, hB_nn]
      · simp [hp]
    have hHd_le : H ^ d ≤ d * H0 * H ^ (d - 1) := by
      have h1 : H ^ d = H * H ^ (d - 1) := by
        cases d with
        | zero => omega
        | succ d' => simp [Nat.pow_succ, Nat.mul_comm]
      rw [h1]
      have h2 : H ≤ d * H0 := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left H0 (by omega))
      exact Nat.mul_le_mul_right _ h2
    exact Int.le_trans (Int.le_trans h2 htriv)
      (Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hHd_le) hB_nn)

-- ============================================================================
-- Section 4: Biased Bernoulli(P / D) Dynamical Gowers Cube Contraction
-- ============================================================================

/-- Unnormalized Bernoulli(`P / D`) expectation numerator of `gowersCubeProd m j d h` for the
single-site spin `x ↦ if x 0 then -1 else 1` over the `L`-bit window `[lo, lo + L)`, weighted
by `Rule30BiasContraction.markovWtFrom P (D - P) D 0 L`. -/
def cubeBernNum (m : Nat) (j : Int) (d : Nat) (h : Fin d → Nat)
    (P D : Int) (lo : Int) (L : Nat) : Int :=
  sumCone 0 L (fun _ => false) (fun w =>
    markovWtFrom P (D - P) D 0 L w *
      gowersCubeProd m j d h (fun x => if x 0 then -1 else 1)
        (fun i => if lo ≤ i then w (i - lo).toNat else false))

/-- Multiplicity parity (mod 2) of time `target` among cube corners `t0 + ω · h`. -/
def cornerParity : (d : Nat) → (Fin d → Nat) → Nat → Nat → Bool
  | 0, _, t0, target => t0 == target
  | d + 1, h, t0, target =>
    cornerParity d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) t0 target ^^
    cornerParity d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (t0 + h ⟨d, Nat.lt_succ_self d⟩) target

/-- Least positive time `tStar ≥ 1` with `cornerParity d h 0 tStar = true`. -/
def leastOddPosCorner (d : Nat) (h : Fin d → Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, cur => cur
    | fuel + 1, cur => if cornerParity d h 0 cur then cur else go fuel (cur + 1)
  go (sumFinNat d h) 1

private def gowersCubeParity (m : Nat) (j : Int) :
    (d : Nat) → (Fin d → Nat) → Nat → (Int → Bool) → Bool
  | 0, _, t0, x => iterSpacetimeMap m j t0 x 0
  | d + 1, h, t0, x =>
    gowersCubeParity m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) t0 x ^^
    gowersCubeParity m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (t0 + h ⟨d, Nat.lt_succ_self d⟩) x

private def posCubeParity (m : Nat) (j : Int) : (d : Nat) → (Fin d → Nat) → (Int → Bool) → Bool
  | 0, _, _ => false
  | d + 1, h, x =>
    posCubeParity m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x ^^
    gowersCubeParity m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (h ⟨d, Nat.lt_succ_self d⟩) x

private def xorCornerRange (m : Nat) (j : Int) (d : Nat) (h : Fin d → Nat) (t0 : Nat) :
    Nat → (Int → Bool) → Bool
  | 0, _ => false
  | B + 1, x => xorCornerRange m j d h t0 B x ^^
      (if cornerParity d h t0 B then iterSpacetimeMap m j B x 0 else false)

private theorem evol_eq_shiftedCone (x : Int → Bool) (t : Nat) (pos : Int) :
    evol x t pos = shiftedCone (fun k => x (pos - (t : Int) + (k : Int))) t 0 := by
  have h := shiftedCone_eq_evol (shiftCfg pos x) t t 0
  have h0 : ((0 : Nat) : Int) - (t : Int) + (t : Int) = 0 := by omega
  rw [h0] at h
  have hl : (fun k : Nat => shiftCfg pos x ((k : Int) - (t : Int))) =
      (fun k : Nat => x (pos - (t : Int) + (k : Int))) := by
    funext k; dsimp only [shiftCfg]; congr 1; omega
  rw [hl] at h
  have hsh := evol_shift_all (x := shiftCfg pos x) (x' := x) (d := pos) (fun _ => rfl) t 0
  rw [Int.zero_add] at hsh
  exact hsh.trans h.symm

private theorem gowersCubeProd_s0_eq_parity (m : Nat) (j : Int) (d : Nat) (h : Fin d → Nat)
    (t0 : Nat) (x : Int → Bool) :
    gowersCubeProd m j d h (fun y => if iterSpacetimeMap m j t0 y 0 then -1 else 1) x =
    if gowersCubeParity m j d h t0 x then -1 else 1 := by
  induction d generalizing t0 with
  | zero => rfl
  | succ d ih =>
    simp only [gowersCubeProd, gowersCubeParity]
    have hshift : (fun y => if iterSpacetimeMap m j t0 (iterSpacetimeMap m j (h ⟨d, Nat.lt_succ_self d⟩) y) 0 then (-1 : Int) else 1) =
        (fun y => if iterSpacetimeMap m j (t0 + h ⟨d, Nat.lt_succ_self d⟩) y 0 then -1 else 1) := by
      funext y; rw [iterSpacetimeMap_add]
    rw [hshift, ih _ t0, ih _ (t0 + h ⟨d, Nat.lt_succ_self d⟩)]
    have hpm : ∀ a b : Bool, (if a then (-1 : Int) else 1) * (if b then -1 else 1) = (if a ^^ b then -1 else 1) := by
      intro a b; cases a <;> cases b <;> rfl
    exact hpm _ _

private theorem markovWtFrom_bern_split (P D : Int) (k L : Nat) (w : Nat → Bool) :
    markovWtFrom P (D - P) D k L w =
    (if w k then P else D - P) *
      (if _h : k + 1 < L then markovWtFrom P (D - P) D (k + 1) L w else 1) := by
  conv => lhs; unfold markovWtFrom
  by_cases h1 : k + 1 < L
  · simp only [h1, dite_true]
    cases w (k + 1) <;> cases w k <;> simp [markovTransWt] <;> grind
  · simp only [h1, dite_false, Int.mul_one]
    cases w k <;> simp [markovInitWt]

private theorem single_corner_peel_at (m : Nat) (j : Int) (t : Nat) (pStar : Int)
    (heq : (t : Int) * (j - (m : Int)) = pStar) (w : Nat → Bool) :
    iterSpacetimeMap m j t (fun i => if pStar ≤ i then w (i - pStar).toNat else false) 0 =
      (w 0 ^^ (col2ZeroParity w (m * t) && w 1) ^^ shiftedCone (zeroBelow 2 w) (m * t) 0) := by
  rw [iterSpacetimeMap_eq_spacetimeMap]
  unfold spacetimeMap shiftCfg
  rw [Int.zero_add, evol_eq_shiftedCone]
  have hshift : (fun k : Nat => (if pStar ≤ (t : Int) * j - ((t * m : Nat) : Int) + (k : Int)
      then w ((t : Int) * j - ((t * m : Nat) : Int) + (k : Int) - pStar).toNat else false)) = w := by
    funext k
    have hidx : (t : Int) * j - ((t * m : Nat) : Int) = pStar := by
      rw [Int.natCast_mul]; grind
    rw [hidx]
    simp only [show pStar ≤ pStar + (k : Int) by omega, ↓reduceIte]
    congr 1; omega
  rw [hshift, Nat.mul_comm t m]
  exact (layer1_peeling_identity w (m * t)).1

private theorem single_corner_indep_ge1 (m : Nat) (j : Int) (t : Nat) (pStar : Int)
    (hlt : pStar < (t : Int) * (j - (m : Int))) :
    ∃ (c1 : Bool) (H : (Nat → Bool) → Bool),
      (∀ w : Nat → Bool,
        iterSpacetimeMap m j t (fun i => if pStar ≤ i then w (i - pStar).toNat else false) 0 =
          ((c1 && w 1) ^^ H w)) ∧
      (∀ w1 w2, (∀ i, 2 ≤ i → w1 i = w2 i) → H w1 = H w2) := by
  by_cases heq1 : (t : Int) * (j - (m : Int)) = pStar + 1
  · refine ⟨true, fun w => shiftedCone (zeroBelow 1 (fun k => w (k + 1))) (m * t) 0, ?_, ?_⟩
    · intro w
      rw [iterSpacetimeMap_eq_spacetimeMap]
      unfold spacetimeMap shiftCfg
      rw [Int.zero_add, evol_eq_shiftedCone]
      have hshift : (fun k : Nat => (if pStar ≤ (t : Int) * j - ((t * m : Nat) : Int) + (k : Int)
          then w ((t : Int) * j - ((t * m : Nat) : Int) + (k : Int) - pStar).toNat else false)) =
          (fun k => w (k + 1)) := by
        funext k
        have hidx : (t : Int) * j - ((t * m : Nat) : Int) = pStar + 1 := by
          rw [Int.natCast_mul]; grind
        rw [hidx]
        simp only [show pStar ≤ pStar + 1 + (k : Int) by omega, ↓reduceIte]
        congr 1; omega
      rw [hshift, Nat.mul_comm t m, Bool.true_and]
      exact shiftedCone_peel_col (fun k => w (k + 1)) (m * t) 0
    · intro w1 w2 h12
      apply shiftedCone_congr
      intro k _ _
      simp only [zeroBelow]
      by_cases hk : k < 1
      · simp [hk]
      · simp [hk, h12 (k + 1) (by omega)]
  · let off : Nat := ((t : Int) * (j - (m : Int)) - pStar).toNat
    have hoff : 2 ≤ off := by dsimp only [off]; omega
    refine ⟨false, fun w => shiftedCone (fun k => w (k + off)) (m * t) 0, ?_, ?_⟩
    · intro w
      rw [iterSpacetimeMap_eq_spacetimeMap]
      unfold spacetimeMap shiftCfg
      rw [Int.zero_add, evol_eq_shiftedCone, Bool.false_and, Bool.false_xor]
      have hshift : (fun k : Nat => (if pStar ≤ (t : Int) * j - ((t * m : Nat) : Int) + (k : Int)
          then w ((t : Int) * j - ((t * m : Nat) : Int) + (k : Int) - pStar).toNat else false)) =
          (fun k => w (k + off)) := by
        funext k
        have hidx : (t : Int) * j - ((t * m : Nat) : Int) = pStar + (off : Int) := by
          dsimp only [off]; rw [Int.natCast_mul]; grind
        rw [hidx]
        simp only [show pStar ≤ pStar + (off : Int) + (k : Int) by omega, ↓reduceIte]
        congr 1; omega
      rw [hshift, Nat.mul_comm t m]
    · intro w1 w2 h12
      apply shiftedCone_congr
      intro k _ _
      exact h12 (k + off) (by omega)

private theorem sumCone_bern_drop_prefix (P D : Int) (k0 L : Nat) (hk0 : k0 < L)
    (f : (Nat → Bool) → Int) :
    sumCone 0 L (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 L w * f (fun i => w (i + k0))) =
    D ^ k0 * sumCone 0 (L - k0) (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 (L - k0) w * f w) := by
  induction k0 generalizing L f with
  | zero =>
    simp only [Int.pow_zero, Int.one_mul, Nat.sub_zero, Nat.add_zero]
  | succ k0 ih =>
    have hL1 : 1 < L := by omega
    have hstep0 : sumCone 0 L (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 L w * f (fun i => w (i + (k0 + 1)))) =
        sumCone 1 L (updateCoord (fun _ => false) 0 false) (fun w => markovWtFrom P (D - P) D 0 L w * f (fun i => w (i + (k0 + 1)))) +
        sumCone 1 L (updateCoord (fun _ => false) 0 true) (fun w => markovWtFrom P (D - P) D 0 L w * f (fun i => w (i + (k0 + 1)))) := by
      conv => lhs; unfold sumCone; simp [show 0 < L by omega]
    rw [hstep0]
    have hreindex : ∀ (b : Bool),
        sumCone 1 L (updateCoord (fun _ => false) 0 b) (fun w => markovWtFrom P (D - P) D 0 L w * f (fun i => w (i + (k0 + 1)))) =
        (if b then P else D - P) *
          sumCone 0 (L - 1) (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 (L - 1) w * f (fun i => w (i + k0))) := by
      intro b
      have hgen : ∀ (n : Nat) (k : Nat) (z : Nat → Bool), (L - 1) - k = n → k ≤ L - 1 →
          sumCone (k + 1) L (fun i => if i = 0 then b else z (i - 1))
            (fun w => markovWtFrom P (D - P) D 0 L w * f (fun i => w (i + (k0 + 1)))) =
          (if b then P else D - P) *
            sumCone k (L - 1) z (fun w => markovWtFrom P (D - P) D 0 (L - 1) w * f (fun i => w (i + k0))) := by
        intro n
        induction n with
        | zero =>
          intro k z hn hk
          have hkeq : k = L - 1 := by omega
          subst hkeq
          have hnot1 : ¬(L - 1 + 1 < L) := by omega
          have hnot2 : ¬(L - 1 < L - 1) := by omega
          unfold sumCone
          simp only [hnot1, hnot2, dite_false]
          have hbw : markovWtFrom P (D - P) D 0 L (fun i => if i = 0 then b else z (i - 1)) =
              (if b then P else D - P) * markovWtFrom P (D - P) D 0 (L - 1) z := by
            rw [markovWtFrom_bern_split P D 0 L]
            simp only [show 0 + 1 < L by omega, dite_true, ↓reduceIte]
            congr 1
            have hshift_m : ∀ (r : Nat) (j : Nat), (L - 1) - j = r → j < L - 1 →
                markovWtFrom P (D - P) D (j + 1) L (fun i => if i = 0 then b else z (i - 1)) =
                markovWtFrom P (D - P) D j (L - 1) z := by
              intro r
              induction r with
              | zero => intro j hr hj; omega
              | succ r ihr =>
                intro j hr hj
                rw [markovWtFrom_bern_split P D (j + 1) L, markovWtFrom_bern_split P D j (L - 1)]
                have hne : j + 1 ≠ 0 := by omega
                have hsub : j + 1 - 1 = j := by omega
                simp only [hne, ↓reduceIte, hsub]
                by_cases hlt : j + 1 < L - 1
                · simp only [hlt, show j + 1 + 1 < L by omega, dite_true, ihr (j + 1) (by omega) hlt]
                · simp [hlt, show ¬(j + 1 + 1 < L) by omega]
            exact hshift_m (L - 1) 0 (by omega) (by omega)
          have hf_eq : (fun i => if i + (k0 + 1) = 0 then b else z (i + (k0 + 1) - 1)) =
              (fun i => z (i + k0)) := by
            funext i
            have hsub : i + (k0 + 1) - 1 = i + k0 := by omega
            simp [hsub]
          rw [hbw, hf_eq, Int.mul_assoc]
        | succ n ihn =>
          intro k z hn hk
          have hlt1 : k + 1 < L := by omega
          have hlt2 : k < L - 1 := by omega
          conv => lhs; unfold sumCone; simp only [hlt1, dite_true]
          conv => rhs; arg 2; unfold sumCone; simp only [hlt2, dite_true]
          have hsc : ∀ v : Bool,
              updateCoord (fun i => if i = 0 then b else z (i - 1)) (k + 1) v =
              (fun i => if i = 0 then b else updateCoord z k v (i - 1)) := by
            intro v; funext i; unfold updateCoord
            by_cases h0 : i = 0
            · subst h0; simp
            · by_cases hk1 : i = k + 1
              · subst hk1; simp
              · simp [h0, beq_false_of_ne hk1, beq_false_of_ne (by omega : i - 1 ≠ k)]
          rw [hsc false, hsc true,
              ihn (k + 1) (updateCoord z k false) (by omega) (by omega),
              ihn (k + 1) (updateCoord z k true) (by omega) (by omega),
              Int.mul_add]
      have hinit : updateCoord (fun _ => false) 0 b = (fun i => if i = 0 then b else false) := by
        funext i; unfold updateCoord
        by_cases h0 : i = 0
        · subst h0; simp
        · simp [beq_false_of_ne h0, h0]
      rw [hinit]
      exact hgen (L - 1) 0 (fun _ => false) (by omega) (Nat.zero_le _)
    rw [hreindex false, hreindex true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcomb : (D - P) * sumCone 0 (L - 1) (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 (L - 1) w * f (fun i => w (i + k0))) +
        P * sumCone 0 (L - 1) (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 (L - 1) w * f (fun i => w (i + k0))) =
        D * sumCone 0 (L - 1) (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 (L - 1) w * f (fun i => w (i + k0))) := by
      grind
    rw [hcomb, ih (L - 1) (by omega) f]
    have hsub : L - 1 - k0 = L - (k0 + 1) := by omega
    rw [hsub, Int.pow_succ]; grind

private theorem sumCone_bern_factor_independent_bit (P D : Int) (L idx : Nat) (hidx : idx < L)
    (f : (Nat → Bool) → Bool) (hf : ∀ w v, f (updateCoord w idx v) = f w) :
    D * sumCone 0 L (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 L w * (if w idx ^^ f w then -1 else 1)) =
    (D - 2 * P) * sumCone 0 L (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 L w * (if f w then -1 else 1)) := by
  have hgen : ∀ (n : Nat) (k : Nat) (z : Nat → Bool), L - k = n → k ≤ idx →
      D * sumCone k L z (fun w => markovWtFrom P (D - P) D 0 L w * (if w idx ^^ f w then -1 else 1)) =
      (D - 2 * P) * sumCone k L z (fun w => markovWtFrom P (D - P) D 0 L w * (if f w then -1 else 1)) := by
    intro n
    induction n with
    | zero => intro k z hn hk; omega
    | succ n ihn =>
      intro k z hn hk
      have hlt : k < L := by omega
      by_cases hkeq : k = idx
      · subst hkeq
        conv => lhs; arg 2; unfold sumCone; simp only [hlt, dite_true]
        conv => rhs; arg 2; unfold sumCone; simp only [hlt, dite_true]
        rw [sumCone_updateCoord_comm (k + 1) L k (Nat.lt_succ_self k) false z,
            sumCone_updateCoord_comm (k + 1) L k (Nat.lt_succ_self k) true z,
            sumCone_updateCoord_comm (k + 1) L k (Nat.lt_succ_self k) false z,
            sumCone_updateCoord_comm (k + 1) L k (Nat.lt_succ_self k) true z,
            ← sumCone_add, ← sumCone_add, ← sumCone_mul_left, ← sumCone_mul_left]
        apply sumCone_congr
        intro w _
        have hbw_ratio : ∀ (u : Nat → Bool),
            ∃ R : Int,
              markovWtFrom P (D - P) D 0 L (updateCoord u k false) = (D - P) * R ∧
              markovWtFrom P (D - P) D 0 L (updateCoord u k true) = P * R := by
          intro u
          have hprod : ∀ (r : Nat) (j : Nat), L - j = r → j ≤ k →
              ∃ R : Int,
                markovWtFrom P (D - P) D j L (updateCoord u k false) = (D - P) * R ∧
                markovWtFrom P (D - P) D j L (updateCoord u k true) = P * R := by
            intro r
            induction r with
            | zero => intro j hr hj; omega
            | succ r ihr =>
              intro j hr hj
              by_cases hjk : j = k
              · subst hjk
                rw [markovWtFrom_bern_split P D j L, markovWtFrom_bern_split P D j L]
                have h0 : updateCoord u j false j = false := by simp [updateCoord]
                have h1 : updateCoord u j true j = true := by simp [updateCoord]
                rw [h0, h1]
                by_cases hlt1 : j + 1 < L
                · simp only [hlt1, dite_true]
                  have heq_tail : markovWtFrom P (D - P) D (j + 1) L (updateCoord u j false) =
                      markovWtFrom P (D - P) D (j + 1) L (updateCoord u j true) :=
                    markovWtFrom_congr P (D - P) D (j + 1) L hlt1 _ _ (fun i hi _ => by
                      simp [updateCoord, beq_false_of_ne (by omega : i ≠ j)])
                  refine ⟨markovWtFrom P (D - P) D (j + 1) L (updateCoord u j false), by simp, ?_⟩
                  rw [heq_tail]; simp
                · simp only [hlt1, dite_false, Int.mul_one]
                  exact ⟨1, by simp, by simp⟩
              · have hltj : j + 1 < L := by omega
                rcases ihr (j + 1) (by omega) (by omega) with ⟨R, hR0, hR1⟩
                rw [markovWtFrom_bern_split P D j L, markovWtFrom_bern_split P D j L]
                simp only [hltj, dite_true]
                have hcj0 : updateCoord u k false j = u j := by simp [updateCoord, beq_false_of_ne hjk]
                have hcj1 : updateCoord u k true j = u j := by simp [updateCoord, beq_false_of_ne hjk]
                rw [hcj0, hcj1, hR0, hR1]
                exact ⟨(if u j then P else D - P) * R, by grind, by grind⟩
          exact hprod L 0 (by omega) (Nat.zero_le k)
        rcases hbw_ratio w with ⟨R, hR0, hR1⟩
        rw [hR0, hR1, hf w false, hf w true]
        have hc0 : updateCoord w k false k = false := by simp [updateCoord]
        have hc1 : updateCoord w k true k = true := by simp [updateCoord]
        rw [hc0, hc1]
        cases f w <;> simp <;> grind
      · conv => lhs; arg 2; unfold sumCone; simp only [hlt, dite_true]
        conv => rhs; arg 2; unfold sumCone; simp only [hlt, dite_true]
        rw [Int.mul_add, Int.mul_add,
            ihn (k + 1) (updateCoord z k false) (by omega) (by omega),
            ihn (k + 1) (updateCoord z k true) (by omega) (by omega)]
  exact hgen L 0 (fun _ => false) (by omega) (Nat.zero_le idx)

private theorem gowersCubeParity_peel_lt (m : Nat) (j : Int) (hjm : j < (m : Int))
    (d : Nat) (h : Fin d → Nat) (hpos : ∀ i : Fin d, 1 ≤ h i) (t0 : Nat) :
    let Tmax := t0 + sumFinNat d h
    let pStar := (Tmax : Int) * (j - (m : Int))
    ∃ (flip1 : Bool) (H : (Nat → Bool) → Bool),
      (∀ w : Nat → Bool,
        gowersCubeParity m j d h t0 (fun i => if pStar ≤ i then w (i - pStar).toNat else false) =
          (w 0 ^^ ((col2ZeroParity w (m * Tmax) ^^ flip1) && w 1) ^^ H w)) ∧
      (∀ w1 w2, (∀ i, 2 ≤ i → w1 i = w2 i) → H w1 = H w2) := by
  induction d generalizing t0 with
  | zero =>
    intro Tmax pStar
    have hT : Tmax = t0 := by dsimp only [Tmax, sumFinNat]; omega
    refine ⟨false, fun w => shiftedCone (zeroBelow 2 w) (m * Tmax) 0, ?_, ?_⟩
    · intro w
      simp only [gowersCubeParity, Bool.xor_false]
      rw [← hT]
      exact single_corner_peel_at m j Tmax pStar rfl w
    · intro w1 w2 h12
      apply shiftedCone_congr; intro k _ _
      simp only [zeroBelow]
      by_cases hk : k < 2
      · simp [hk]
      · simp [hk, h12 k (by omega)]
  | succ d ih =>
    intro Tmax pStar
    let h' : Fin d → Nat := fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hpos' : ∀ i : Fin d, 1 ≤ h' i := fun i => hpos ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hlast_pos : 1 ≤ h ⟨d, Nat.lt_succ_self d⟩ := hpos ⟨d, Nat.lt_succ_self d⟩
    have hsub_indep : ∀ (d1 : Nat) (h1 : Fin d1 → Nat) (t1 : Nat),
        t1 + sumFinNat d1 h1 < Tmax →
        ∃ (c1 : Bool) (H1 : (Nat → Bool) → Bool),
          (∀ w : Nat → Bool,
            gowersCubeParity m j d1 h1 t1 (fun i => if pStar ≤ i then w (i - pStar).toNat else false) =
              ((c1 && w 1) ^^ H1 w)) ∧
          (∀ w1 w2, (∀ i, 2 ≤ i → w1 i = w2 i) → H1 w1 = H1 w2) := by
      intro d1
      induction d1 with
      | zero =>
        intro h1 t1 hlt
        simp only [sumFinNat, Nat.add_zero] at hlt
        have hp_lt : pStar < (t1 : Int) * (j - (m : Int)) := by
          dsimp only [pStar]
          have hneg : ((Tmax : Int) - (t1 : Int)) * (j - (m : Int)) < 0 :=
            Int.mul_neg_of_pos_of_neg (by omega) (by omega)
          grind
        exact single_corner_indep_ge1 m j t1 pStar hp_lt
      | succ d1 ih1 =>
        intro h1 t1 hlt
        simp only [sumFinNat] at hlt
        let h1' : Fin d1 → Nat := fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        rcases ih1 h1' t1 (by dsimp only [h1']; omega) with ⟨cA, HA, heqA, hHA⟩
        rcases ih1 h1' (t1 + h1 ⟨d1, Nat.lt_succ_self d1⟩) (by dsimp only [h1']; omega) with ⟨cB, HB, heqB, hHB⟩
        refine ⟨cA ^^ cB, fun w => HA w ^^ HB w, ?_, ?_⟩
        · intro w
          simp only [gowersCubeParity]
          dsimp only [h1'] at heqA heqB
          rw [heqA w, heqB w]
          cases cA <;> cases cB <;> cases w 1 <;> cases HA w <;> cases HB w <;> rfl
        · intro w1 w2 h12; dsimp only; rw [hHA w1 w2 h12, hHB w1 w2 h12]
    rcases hsub_indep d h' t0 (by dsimp only [Tmax, sumFinNat, h']; omega) with ⟨c1, H1, heq1, hH1⟩
    rcases ih h' hpos' (t0 + h ⟨d, Nat.lt_succ_self d⟩) with ⟨flip2, H2, heq2, hH2⟩
    have hT_eq : t0 + h ⟨d, Nat.lt_succ_self d⟩ + sumFinNat d h' = Tmax := by
      dsimp only [Tmax, sumFinNat, h']; omega
    rw [hT_eq] at heq2
    refine ⟨flip2 ^^ c1, fun w => H1 w ^^ H2 w, ?_, ?_⟩
    · intro w
      simp only [gowersCubeParity]
      dsimp only [h', pStar] at heq1 heq2 ⊢
      rw [heq1 w, heq2 w]
      cases w 0 <;> cases col2ZeroParity w (m * Tmax) <;> cases flip2 <;> cases c1 <;>
        cases w 1 <;> cases H1 w <;> cases H2 w <;> rfl
    · intro w1 w2 h12; dsimp only; rw [hH1 w1 w2 h12, hH2 w1 w2 h12]

private theorem bernoulli_cube_layer1_aux
    (m : Nat) (hm : 1 ≤ m) (j : Int) (hjm : j < (m : Int))
    (d : Nat) (hd : 1 ≤ d) (h : Fin d → Nat) (hpos : ∀ i : Fin d, 1 ≤ h i)
    {P D : Int} (hP0 : 0 < P) (hPD : P < D)
    (lo : Int) (L : Nat)
    (hlo : lo ≤ (sumFinNat d h : Int) * (j - (m : Int)))
    (hhi : (sumFinNat d h : Int) * (j - (m : Int)) + ((2 * (m * sumFinNat d h) + 1 : Nat) : Int) ≤ lo + (L : Int)) :
    let q := min P (D - P)
    let Tmax := sumFinNat d h
    D ^ (2 ^ val2 (m * Tmax) + 1) * ((cubeBernNum m j d h P D lo L).natAbs : Int) ≤
      ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * Tmax) + 1) - 2 * q ^ (2 ^ val2 (m * Tmax) + 1)) * D ^ (L - 1) := by
  intro q Tmax
  have hq0 : 0 ≤ q := by dsimp only [q]; omega
  have hq1 : q ≤ P := Int.min_le_left P (D - P)
  have hq2 : q ≤ D - P := Int.min_le_right P (D - P)
  have hq_eq : ((D - 2 * P).natAbs : Int) = D - 2 * q := by dsimp only [q]; omega
  have hT_pos : 1 ≤ Tmax := by
    cases d with
    | zero => omega
    | succ d' =>
      dsimp only [Tmax, sumFinNat]
      have := hpos ⟨d', Nat.lt_succ_self d'⟩
      omega
  have hmT_pos : 0 < m * Tmax := Nat.mul_pos (by omega) (by omega)
  let pStar : Int := (Tmax : Int) * (j - (m : Int))
  let k0 : Nat := (pStar - lo).toNat
  have hk0_lt : k0 < L := by dsimp only [k0, pStar, Tmax]; omega
  have hL_rem : 2 * (m * Tmax) + 1 ≤ L - k0 := by dsimp only [k0, pStar, Tmax]; omega
  rcases gowersCubeParity_peel_lt m j hjm d h hpos 0 with ⟨flip1, H, hpeel, hH⟩
  rw [Nat.zero_add] at hpeel
  have hshift_eval : ∀ w : Nat → Bool,
      gowersCubeProd m j d h (fun x => if x 0 then -1 else 1)
        (fun i => if lo ≤ i then w (i - lo).toNat else false) =
      if (w (0 + k0) ^^ ((col2ZeroParity (fun i => w (i + k0)) (m * Tmax) ^^ flip1) && w (1 + k0)) ^^
          H (fun i => w (i + k0))) then -1 else 1 := by
    intro w
    have h0 : (fun x : Int → Bool => if x 0 then (-1 : Int) else 1) =
        (fun x => if iterSpacetimeMap m j 0 x 0 then -1 else 1) := rfl
    rw [h0, gowersCubeProd_s0_eq_parity]
    have hagree : gowersCubeParity m j d h 0 (fun i => if lo ≤ i then w (i - lo).toNat else false) =
        gowersCubeParity m j d h 0 (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) := by
      have hind : ∀ (d1 : Nat) (h1 : Fin d1 → Nat) (t1 : Nat) (x y : Int → Bool),
          t1 + sumFinNat d1 h1 ≤ Tmax →
          (∀ i, pStar ≤ i → x i = y i) →
          gowersCubeParity m j d1 h1 t1 x = gowersCubeParity m j d1 h1 t1 y := by
        intro d1
        induction d1 with
        | zero =>
          intro h1 t1 x y hle hxy
          simp only [gowersCubeParity]
          simp only [sumFinNat, Nat.add_zero] at hle
          rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
          unfold spacetimeMap shiftCfg
          rw [Int.zero_add, evol_eq_shiftedCone, evol_eq_shiftedCone]
          apply shiftedCone_congr; intro k _ _
          apply hxy
          dsimp only [pStar]
          have hle_neg : (Tmax : Int) * (j - (m : Int)) ≤ (t1 : Int) * (j - (m : Int)) := by
            have hnn : 0 ≤ ((Tmax : Int) - (t1 : Int)) * ((m : Int) - j) :=
              Int.mul_nonneg (by omega) (by omega)
            grind
          rw [Int.natCast_mul]; grind
        | succ d1 ih1 =>
          intro h1 t1 x y hle hxy
          simp only [gowersCubeParity, sumFinNat] at *
          rw [ih1 _ t1 x y (by omega) hxy, ih1 _ (t1 + h1 ⟨d1, Nat.lt_succ_self d1⟩) x y (by omega) hxy]
      apply hind d h 0 _ _ (by omega)
      intro i hi
      have hlo_i : lo ≤ i := Int.le_trans hlo hi
      simp only [hlo_i, hi, ↓reduceIte]
      congr 1; dsimp only [k0, pStar, Tmax] at *; omega
    rw [hagree, hpeel (fun i => w (i + k0))]
  have hdrop : cubeBernNum m j d h P D lo L =
      D ^ k0 * sumCone 0 (L - k0) (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 0 (L - k0) w *
          (if w 0 ^^ ((col2ZeroParity w (m * Tmax) ^^ flip1) && w 1) ^^ H w then -1 else 1)) := by
    dsimp only [cubeBernNum]
    have hrew : sumCone 0 L (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 L w * gowersCubeProd m j d h (fun x => if x 0 then -1 else 1)
            (fun i => if lo ≤ i then w (i - lo).toNat else false)) =
        sumCone 0 L (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 L w *
            (if (w (0 + k0) ^^ ((col2ZeroParity (fun i => w (i + k0)) (m * Tmax) ^^ flip1) && w (1 + k0)) ^^
                H (fun i => w (i + k0))) then -1 else 1)) := by
      apply sumCone_congr; intro w _; rw [hshift_eval w]
    rw [hrew]
    exact sumCone_bern_drop_prefix P D k0 L hk0_lt (fun w =>
      if w 0 ^^ ((col2ZeroParity w (m * Tmax) ^^ flip1) && w 1) ^^ H w then -1 else 1)
  rw [hdrop, Int.natAbs_mul, Int.natCast_mul]
  have hDk0_nn : 0 ≤ D ^ k0 := Int.pow_nonneg (by omega)
  have hDk0_abs : ((D ^ k0).natAbs : Int) = D ^ k0 := by omega
  rw [hDk0_abs]
  have hH_win : ∀ w1 w2 : Nat → Bool,
      (∀ i, 2 ≤ i → i < L - k0 → w1 i = w2 i) →
      H (fun i => if i < L - k0 then w1 i else false) = H (fun i => if i < L - k0 then w2 i else false) := by
    intro w1 w2 h12
    apply hH; intro i hi
    by_cases hlt : i < L - k0
    · simp [hlt, h12 i hi hlt]
    · simp [hlt]
  have hcore := bern_peeled_contraction hP0 hPD hq0 hq1 hq2 hq_eq (m * Tmax) hmT_pos (L - k0) hL_rem
    flip1 (fun w => H (fun i => if i < L - k0 then w i else false)) hH_win
  have hsum_eq : sumCone 0 (L - k0) (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 0 (L - k0) w *
          (if w 0 ^^ ((col2ZeroParity w (m * Tmax) ^^ flip1) && w 1) ^^ H w then -1 else 1)) =
      sumCone 0 (L - k0) (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 0 (L - k0) w *
          (if w 0 ^^ ((col2ZeroParity w (m * Tmax) ^^ flip1) && w 1) ^^
            H (fun i => if i < L - k0 then w i else false) then -1 else 1)) := by
    apply sumCone_congr
    intro w hw
    have hw_eq : (fun i => if i < L - k0 then w i else false) = w := by
      funext i
      by_cases hi : i < L - k0
      · simp [hi]
      · simp [hi, hw i (Or.inr (by omega))]
    rw [hw_eq]
  rw [hsum_eq]
  have hmul := Int.mul_le_mul_of_nonneg_left hcore hDk0_nn
  have hpow_comb : D ^ k0 * D ^ (L - k0 - 1) = D ^ (L - 1) := by
    rw [← Int.pow_add]
    have hexp : k0 + (L - k0 - 1) = L - 1 := by omega
    rw [hexp]
  calc D ^ (2 ^ val2 (m * Tmax) + 1) * (D ^ k0 * ((sumCone 0 (L - k0) (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 (L - k0) w *
            (if w 0 ^^ ((col2ZeroParity w (m * Tmax) ^^ flip1) && w 1) ^^
              H (fun i => if i < L - k0 then w i else false) then -1 else 1))).natAbs : Int))
      = D ^ k0 * (D ^ (2 ^ val2 (m * Tmax) + 1) * ((sumCone 0 (L - k0) (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 (L - k0) w *
            (if w 0 ^^ ((col2ZeroParity w (m * Tmax) ^^ flip1) && w 1) ^^
              H (fun i => if i < L - k0 then w i else false) then -1 else 1))).natAbs : Int)) := by grind
    _ ≤ D ^ k0 * (((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * Tmax) + 1) - 2 * q ^ (2 ^ val2 (m * Tmax) + 1)) * D ^ (L - k0 - 1)) := hmul
    _ = ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * Tmax) + 1) - 2 * q ^ (2 ^ val2 (m * Tmax) + 1)) * (D ^ k0 * D ^ (L - k0 - 1)) := by grind
    _ = ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * Tmax) + 1) - 2 * q ^ (2 ^ val2 (m * Tmax) + 1)) * D ^ (L - 1) := by rw [hpow_comb]

/-- Biased Bernoulli(`P / D`) Layer-1 contraction for dynamical Gowers cubes when `j < m`.
For every `m ≥ 1`, `j < m`, `d ≥ 1`, shift tuple `h` with `∀ i, 1 ≤ h i`, `0 < P < D`, and
origin spin with all-false exterior on any window `[lo, lo + L)` containing the extreme corner light cone `[Tmax * (j - m), Tmax * (j + m)]`
(where `Tmax := sumFinNat d h` and `pStar := Tmax * (j - m)`), setting `q := min P (D - P)`:
`D ^ (2 ^ val2 (m * Tmax) + 1) * |(cubeBernNum m j d h P D lo L)| ≤
 |D - 2 * P| * (D ^ (2 ^ val2 (m * Tmax) + 1) - 2 * q ^ (2 ^ val2 (m * Tmax) + 1)) * D ^ (L - 1)`. -/
theorem bernoulli_gowers_cube_layer1_contraction
    (m : Nat) (hm : 1 ≤ m) (j : Int) (hjm : j < (m : Int))
    (d : Nat) (hd : 1 ≤ d) (h : Fin d → Nat) (hpos : ∀ i : Fin d, 1 ≤ h i)
    {P D : Int} (hP0 : 0 < P) (hPD : P < D)
    (lo : Int) (L : Nat)
    (hlo : lo ≤ (sumFinNat d h : Int) * (j - (m : Int)))
    (hhi : (sumFinNat d h : Int) * (j - (m : Int)) + ((2 * (m * sumFinNat d h) + 1 : Nat) : Int) ≤ lo + (L : Int)) :
    let q := min P (D - P)
    let Tmax := sumFinNat d h
    D ^ (2 ^ val2 (m * Tmax) + 1) * ((cubeBernNum m j d h P D lo L).natAbs : Int) ≤
      ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * Tmax) + 1) - 2 * q ^ (2 ^ val2 (m * Tmax) + 1)) * D ^ (L - 1) := by
  exact bernoulli_cube_layer1_aux m hm j hjm d hd h hpos hP0 hPD lo L hlo hhi

private theorem gowersCubeParity_eq_xor_pos (m : Nat) (j : Int) (d : Nat) (h : Fin d → Nat) (x : Int → Bool) :
    gowersCubeParity m j d h 0 x = (x 0 ^^ posCubeParity m j d h x) := by
  induction d with
  | zero =>
    simp [gowersCubeParity, posCubeParity, iterSpacetimeMap]
  | succ d ih =>
    simp only [gowersCubeParity, posCubeParity, ih, Nat.zero_add]
    cases x 0 <;> cases posCubeParity m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x <;>
      cases gowersCubeParity m j d (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (h ⟨d, Nat.lt_succ_self d⟩) x <;> rfl

private theorem cornerParity_gt_false (d : Nat) (h : Fin d → Nat) (t0 target : Nat)
    (hgt : t0 + sumFinNat d h < target) : cornerParity d h t0 target = false := by
  induction d generalizing t0 with
  | zero =>
    simp only [sumFinNat, Nat.add_zero] at hgt
    simp [cornerParity, beq_false_of_ne (by omega : t0 ≠ target)]
  | succ d ih =>
    simp only [sumFinNat] at hgt
    simp only [cornerParity,
      ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) t0 (by omega),
      ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (t0 + h ⟨d, Nat.lt_succ_self d⟩) (by omega)]
    rfl

private theorem cornerParity_lt_false (d : Nat) (h : Fin d → Nat) (t0 target : Nat)
    (hlt : target < t0) : cornerParity d h t0 target = false := by
  induction d generalizing t0 with
  | zero =>
    simp [cornerParity, beq_false_of_ne (by omega : t0 ≠ target)]
  | succ d ih =>
    simp only [cornerParity, ih _ t0 hlt, ih _ (t0 + h ⟨d, Nat.lt_succ_self d⟩) (by omega)]
    rfl

private theorem cornerParity_max_true (d : Nat) (h : Fin d → Nat) (hpos : ∀ i : Fin d, 1 ≤ h i) (t0 : Nat) :
    cornerParity d h t0 (t0 + sumFinNat d h) = true := by
  induction d generalizing t0 with
  | zero => simp [cornerParity, sumFinNat]
  | succ d ih =>
    simp only [cornerParity, sumFinNat]
    let h' : Fin d → Nat := fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hpos' : ∀ i : Fin d, 1 ≤ h' i := fun i => hpos ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hlast : 1 ≤ h ⟨d, Nat.lt_succ_self d⟩ := hpos ⟨d, Nat.lt_succ_self d⟩
    rw [cornerParity_gt_false d h' t0 (t0 + (sumFinNat d h' + h ⟨d, Nat.lt_succ_self d⟩)) (by omega)]
    have heq : t0 + (sumFinNat d h' + h ⟨d, Nat.lt_succ_self d⟩) =
        (t0 + h ⟨d, Nat.lt_succ_self d⟩) + sumFinNat d h' := by omega
    rw [heq, ih h' hpos' (t0 + h ⟨d, Nat.lt_succ_self d⟩)]
    rfl

private theorem gowersCubeParity_eq_xorCornerRange (m : Nat) (j : Int)
    (d : Nat) (h : Fin d → Nat) (t0 B : Nat) (hB : t0 + sumFinNat d h < B) (x : Int → Bool) :
    gowersCubeParity m j d h t0 x = xorCornerRange m j d h t0 B x := by
  induction d generalizing t0 with
  | zero =>
    simp only [sumFinNat, Nat.add_zero] at hB
    simp only [gowersCubeParity]
    have hsingle : ∀ (n : Nat), t0 < n →
        xorCornerRange m j 0 h t0 n x = iterSpacetimeMap m j t0 x 0 := by
      intro n
      induction n with
      | zero => intro hlt; omega
      | succ n ihn =>
        intro hlt
        simp only [xorCornerRange, cornerParity]
        by_cases heq : t0 = n
        · subst heq
          have hz : ∀ (k : Nat), k ≤ t0 → xorCornerRange m j 0 h t0 k x = false := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k ihk =>
              intro hk
              simp only [xorCornerRange, cornerParity, ihk (by omega), beq_false_of_ne (by omega : t0 ≠ k)]
              rfl
          rw [hz t0 (Nat.le_refl t0)]
          simp
        · rw [ihn (by omega)]
          simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    exact (hsingle B hB).symm
  | succ d ih =>
    simp only [sumFinNat] at hB
    let h' : Fin d → Nat := fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp only [gowersCubeParity]
    rw [ih h' t0 (by dsimp only [h']; omega), ih h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) (by dsimp only [h']; omega)]
    have hxor : ∀ (n : Nat),
        (xorCornerRange m j d h' t0 n x ^^ xorCornerRange m j d h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) n x) =
        xorCornerRange m j (d + 1) h t0 n x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        have hL : xorCornerRange m j d h' t0 (n + 1) x =
            (xorCornerRange m j d h' t0 n x ^^ (if cornerParity d h' t0 n then iterSpacetimeMap m j n x 0 else false)) := rfl
        have hR : xorCornerRange m j d h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) (n + 1) x =
            (xorCornerRange m j d h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) n x ^^
              (if cornerParity d h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) n then iterSpacetimeMap m j n x 0 else false)) := rfl
        have hT : xorCornerRange m j (d + 1) h t0 (n + 1) x =
            (xorCornerRange m j (d + 1) h t0 n x ^^
              (if cornerParity d h' t0 n ^^ cornerParity d h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) n then iterSpacetimeMap m j n x 0 else false)) := rfl
        rw [hL, hR, hT, ← ihn]
        cases xorCornerRange m j d h' t0 n x <;>
          cases xorCornerRange m j d h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) n x <;>
          cases cornerParity d h' t0 n <;>
          cases cornerParity d h' (t0 + h ⟨d, Nat.lt_succ_self d⟩) n <;>
          cases iterSpacetimeMap m j n x 0 <;> rfl
    exact hxor B

private theorem leastOddPosCorner_spec (d : Nat) (hd : 1 ≤ d) (h : Fin d → Nat)
    (hpos : ∀ i : Fin d, 1 ≤ h i) :
    let tStar := leastOddPosCorner d h
    1 ≤ tStar ∧ tStar ≤ sumFinNat d h ∧
    cornerParity d h 0 tStar = true ∧
    (∀ t : Nat, 1 ≤ t → t < tStar → cornerParity d h 0 t = false) := by
  have hT_pos : 1 ≤ sumFinNat d h := by
    cases d with
    | zero => omega
    | succ d' =>
      simp only [sumFinNat]
      have := hpos ⟨d', Nat.lt_succ_self d'⟩
      omega
  have hmax : cornerParity d h 0 (sumFinNat d h) = true := by
    have := cornerParity_max_true d h hpos 0
    simpa using this
  have hgo : ∀ (fuel cur : Nat), 1 ≤ cur → cur + fuel = sumFinNat d h + 1 →
      (∀ t, 1 ≤ t → t < cur → cornerParity d h 0 t = false) →
      let r := leastOddPosCorner.go d h fuel cur
      1 ≤ r ∧ r ≤ sumFinNat d h ∧ cornerParity d h 0 r = true ∧
      (∀ t, 1 ≤ t → t < r → cornerParity d h 0 t = false) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur hcur hsum hprev
      have : cur = sumFinNat d h + 1 := by omega
      have hT_lt : sumFinNat d h < cur := by omega
      have hfalse := hprev (sumFinNat d h) hT_pos hT_lt
      rw [hmax] at hfalse; cases hfalse
    | succ fuel ih =>
      intro cur hcur hsum hprev
      simp only [leastOddPosCorner.go]
      by_cases hc : cornerParity d h 0 cur = true
      · simp only [hc, ↓reduceIte]
        exact ⟨hcur, Classical.byContradiction (fun hgt => by
          have hgt' : 0 + sumFinNat d h < cur := by omega
          have hf := cornerParity_gt_false d h 0 cur hgt'
          rw [hc] at hf; cases hf), by simp, hprev⟩
      · simp only [hc]
        have hcf : cornerParity d h 0 cur = false := by cases h' : cornerParity d h 0 cur <;> simp_all
        exact ih (cur + 1) (by omega) (by omega) (fun t ht1 ht2 => by
          by_cases htc : t = cur
          · subst htc; exact hcf
          · exact hprev t ht1 (by omega))
  exact hgo (sumFinNat d h) 1 (Nat.le_refl 1) (by omega) (fun t ht1 ht2 => by omega)

private theorem posCubeParity_peel_gt (m : Nat) (j : Int) (hjm : (m : Int) < j)
    (d : Nat) (hd : 1 ≤ d) (h : Fin d → Nat) (hpos : ∀ i : Fin d, 1 ≤ h i) :
    let tStar := leastOddPosCorner d h
    let pStar := (tStar : Int) * (j - (m : Int))
    ∃ (flip1 : Bool) (H : (Nat → Bool) → Bool),
      (∀ w : Nat → Bool,
        posCubeParity m j d h (fun i => if pStar ≤ i then w (i - pStar).toNat else false) =
          (w 0 ^^ ((col2ZeroParity w (m * tStar) ^^ flip1) && w 1) ^^ H w)) ∧
      (∀ w1 w2, (∀ i, 2 ≤ i → w1 i = w2 i) → H w1 = H w2) := by
  intro tStar pStar
  have ⟨ht1, ht_le, ht_true, ht_min⟩ := leastOddPosCorner_spec d hd h hpos
  let B := sumFinNat d h + 1
  have hpos_eq : ∀ x : Int → Bool,
      posCubeParity m j d h x =
      (iterSpacetimeMap m j tStar x 0 ^^
        (xorCornerRange m j d h 0 B x ^^ (if cornerParity d h 0 0 then iterSpacetimeMap m j 0 x 0 else false) ^^
          iterSpacetimeMap m j tStar x 0)) := by
    intro x
    have h0_true : cornerParity d h 0 0 = true := by
      have hcp : ∀ (d' : Nat) (h' : Fin d' → Nat), (∀ i, 1 ≤ h' i) → cornerParity d' h' 0 0 = true := by
        intro d'
        induction d' with
        | zero => intro _ _; rfl
        | succ d' ih' =>
          intro h' hp'
          simp only [cornerParity, Nat.zero_add]
          rw [ih' (fun i => h' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hp' _)]
          rw [cornerParity_lt_false d' _ (h' ⟨d', Nat.lt_succ_self d'⟩) 0 (by have := hp' ⟨d', Nat.lt_succ_self d'⟩; omega)]
          rfl
      exact hcp d h hpos
    have hcube := gowersCubeParity_eq_xorCornerRange m j d h 0 B (by dsimp only [B]; omega) x
    have hxp := gowersCubeParity_eq_xor_pos m j d h x
    simp only [h0_true, ↓reduceIte]
    have hx0 : iterSpacetimeMap m j 0 x 0 = x 0 := rfl
    rw [hx0, ← hcube, hxp]
    cases x 0 <;> cases posCubeParity m j d h x <;> cases iterSpacetimeMap m j tStar x 0 <;> rfl
  have htail : ∀ (n : Nat),
      ∃ (c1 : Bool) (H_tail : (Nat → Bool) → Bool),
        (∀ w : Nat → Bool,
          (let x := fun i => if pStar ≤ i then w (i - pStar).toNat else false
           (xorCornerRange m j d h 0 n x ^^ (if 0 < n ∧ cornerParity d h 0 0 then x 0 else false) ^^
            (if tStar < n then iterSpacetimeMap m j tStar x 0 else false))) =
          ((c1 && w 1) ^^ H_tail w)) ∧
        (∀ w1 w2, (∀ i, 2 ≤ i → w1 i = w2 i) → H_tail w1 = H_tail w2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨false, fun _ => false, fun w => by simp [xorCornerRange], fun _ _ _ => rfl⟩
    | succ n ihn =>
      rcases ihn with ⟨c1, H_tail, heq, hHt⟩
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨false, fun _ => false, fun w => ?_, fun _ _ _ => rfl⟩
        simp [xorCornerRange, show ¬(tStar < 1) by omega]
        cases cornerParity d h 0 0 <;> simp [iterSpacetimeMap]
      · by_cases hnt : n = tStar
        · rw [hnt]
          refine ⟨c1, H_tail, fun w => ?_, hHt⟩
          have heqw := heq w
          rw [hnt] at heqw
          have h0lt1 : 0 < tStar := by dsimp only [tStar]; omega
          have h0lt2 : 0 < tStar + 1 := by dsimp only [tStar]; omega
          have hnot1 : ¬(tStar < tStar) := by omega
          have hlt2 : tStar < tStar + 1 := by omega
          have ht_t : cornerParity d h 0 tStar = true := ht_true
          simp only [xorCornerRange, ht_t, h0lt1, h0lt2, hnot1, hlt2, true_and, ↓reduceIte, Bool.xor_false] at heqw ⊢
          rw [← heqw]
          cases xorCornerRange m j d h 0 tStar (fun i => if pStar ≤ i then w (i - pStar).toNat else false) <;>
            cases cornerParity d h 0 0 <;> cases (if pStar ≤ 0 then w (0 - pStar).toNat else false) <;>
            cases iterSpacetimeMap m j tStar (fun i => if pStar ≤ i then w (i - pStar).toNat else false) 0 <;> rfl
        · by_cases hlt : n < tStar
          · have hcf : cornerParity d h 0 n = false := ht_min n (by omega) hlt
            refine ⟨c1, H_tail, fun w => ?_, hHt⟩
            have heqw := heq w
            have h0lt1 : 0 < n := by omega
            have h0lt2 : 0 < n + 1 := by omega
            have hnot1 : ¬(tStar < n) := by omega
            have hnot2 : ¬(tStar < n + 1) := by omega
            simp only [xorCornerRange, hcf, h0lt1, h0lt2, hnot1, hnot2, true_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at heqw ⊢
            exact heqw
          · by_cases hcn : cornerParity d h 0 n = true
            · have hp_lt : pStar < (n : Int) * (j - (m : Int)) := by
                dsimp only [pStar]
                have hpos_prod : 0 < ((n : Int) - (tStar : Int)) * (j - (m : Int)) :=
                  Int.mul_pos (by omega) (by omega)
                grind
              rcases single_corner_indep_ge1 m j n pStar hp_lt with ⟨cn, Hn, hneq, hHn⟩
              refine ⟨c1 ^^ cn, fun w => H_tail w ^^ Hn w, fun w => ?_, fun w1 w2 h12 => by dsimp only; rw [hHt w1 w2 h12, hHn w1 w2 h12]⟩
              have heqw := heq w
              have h0lt1 : 0 < n := by omega
              have h0lt2 : 0 < n + 1 := by omega
              have hlt1 : tStar < n := by omega
              have hlt2 : tStar < n + 1 := by omega
              simp only [xorCornerRange, hcn, h0lt1, h0lt2, hlt1, hlt2, true_and, ↓reduceIte] at heqw ⊢
              rw [hneq w]
              have hrearr : ∀ a b c d1 : Bool, ((a ^^ d1) ^^ b ^^ c) = ((a ^^ b ^^ c) ^^ d1) := by
                intro a b c d1; cases a <;> cases b <;> cases c <;> cases d1 <;> rfl
              rw [hrearr, heqw]
              cases c1 <;> cases cn <;> cases w 1 <;> cases H_tail w <;> cases Hn w <;> rfl
            · have hcf : cornerParity d h 0 n = false := by cases h' : cornerParity d h 0 n <;> simp_all
              refine ⟨c1, H_tail, fun w => ?_, hHt⟩
              have heqw := heq w
              have h0lt1 : 0 < n := by omega
              have h0lt2 : 0 < n + 1 := by omega
              have hlt1 : tStar < n := by omega
              have hlt2 : tStar < n + 1 := by omega
              simp only [xorCornerRange, hcf, h0lt1, h0lt2, hlt1, hlt2, true_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at heqw ⊢
              exact heqw
  rcases htail B with ⟨c1, H_tail, heq_tail, hHt⟩
  refine ⟨c1, fun w => shiftedCone (zeroBelow 2 w) (m * tStar) 0 ^^ H_tail w, ?_, ?_⟩
  · intro w
    rw [hpos_eq]
    have hpeel := single_corner_peel_at m j tStar pStar rfl w
    have hB0 : 0 < B := by dsimp only [B]; omega
    have hBt : tStar < B := by dsimp only [B, tStar]; omega
    have ht_w := heq_tail w
    simp only [hB0, hBt, true_and, ↓reduceIte] at ht_w
    have hx0_eq : (if cornerParity d h 0 0 then iterSpacetimeMap m j 0 (fun i => if pStar ≤ i then w (i - pStar).toNat else false) 0 else false) =
        (if cornerParity d h 0 0 then (if pStar ≤ 0 then w (0 - pStar).toNat else false) else false) := by
      cases cornerParity d h 0 0 <;> rfl
    rw [hx0_eq, ht_w, hpeel]
    dsimp only
    cases w 0 <;> cases col2ZeroParity w (m * tStar) <;> cases c1 <;> cases w 1 <;>
      cases shiftedCone (zeroBelow 2 w) (m * tStar) 0 <;> cases H_tail w <;> rfl
  · intro w1 w2 h12
    dsimp only
    rw [hHt w1 w2 h12]
    congr 1
    apply shiftedCone_congr; intro k _ _
    simp only [zeroBelow]
    by_cases hk : k < 2
    · simp [hk]
    · simp [hk, h12 k (by omega)]

/-- Biased Bernoulli(`P / D`) double contraction for superluminal dynamical Gowers cubes
(`m < j ∨ j < -m`). For every `m ≥ 1`, `d ≥ 1`, positive shift tuple `h` (`∀ i, 1 ≤ h i`),
`0 < P < D`, setting `q := min P (D - P)` and
`tStar := if m < j then leastOddPosCorner d h else sumFinNat d h`, for the origin spin with
all-false exterior on any window `[lo, lo + L)` containing both `0` (`lo ≤ 0 < lo + L`) and the
light cone `[tStar * (j - m), tStar * (j + m)]`:
`D ^ (2 ^ val2 (m * tStar) + 2) * |(cubeBernNum m j d h P D lo L)| ≤
 |D - 2 * P| ^ 2 * (D ^ (2 ^ val2 (m * tStar) + 1) - 2 * q ^ (2 ^ val2 (m * tStar) + 1)) * D ^ (L - 1)`. -/
theorem bernoulli_gowers_cube_double_contraction
    (m : Nat) (hm : 1 ≤ m) (j : Int) (hjm_abs : (m : Int) < j ∨ j < -(m : Int))
    (d : Nat) (hd : 1 ≤ d) (h : Fin d → Nat) (hpos : ∀ i : Fin d, 1 ≤ h i)
    {P D : Int} (hP0 : 0 < P) (hPD : P < D)
    (lo : Int) (L : Nat)
    (hlo0 : lo ≤ 0) (hhi0 : 0 < lo + (L : Int))
    (hlo_p : lo ≤ (if (m : Int) < j then (leastOddPosCorner d h : Int) else (sumFinNat d h : Int)) * (j - (m : Int)))
    (hhi_p : (if (m : Int) < j then (leastOddPosCorner d h : Int) else (sumFinNat d h : Int)) * (j - (m : Int)) +
             ((2 * (m * (if (m : Int) < j then leastOddPosCorner d h else sumFinNat d h)) + 1 : Nat) : Int) ≤ lo + (L : Int)) :
    let q := min P (D - P)
    let tStar := if (m : Int) < j then leastOddPosCorner d h else sumFinNat d h
    D ^ (2 ^ val2 (m * tStar) + 2) * ((cubeBernNum m j d h P D lo L).natAbs : Int) ≤
      ((D - 2 * P).natAbs : Int) ^ 2 *
      (D ^ (2 ^ val2 (m * tStar) + 1) - 2 * q ^ (2 ^ val2 (m * tStar) + 1)) * D ^ (L - 1) := by
  intro q tStar
  have hq0 : 0 ≤ q := by dsimp only [q]; omega
  have hq1 : q ≤ P := Int.min_le_left P (D - P)
  have hq2 : q ≤ D - P := Int.min_le_right P (D - P)
  have hq_eq : ((D - 2 * P).natAbs : Int) = D - 2 * q := by dsimp only [q]; omega
  let idx0 : Nat := (0 - lo).toNat
  have hidx0_lt : idx0 < L := by dsimp only [idx0]; omega
  have hpos_indep0 : ∀ w v,
      posCubeParity m j d h (fun i => if lo ≤ i then updateCoord w idx0 v (i - lo).toNat else false) =
      posCubeParity m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false) := by
    intro w v
    have hcorner_indep0 : ∀ (t : Nat), 1 ≤ t →
        iterSpacetimeMap m j t (fun i => if lo ≤ i then updateCoord w idx0 v (i - lo).toNat else false) 0 =
        iterSpacetimeMap m j t (fun i => if lo ≤ i then w (i - lo).toNat else false) 0 := by
      intro t ht
      rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
      unfold spacetimeMap shiftCfg
      rw [Int.zero_add, evol_eq_shiftedCone, evol_eq_shiftedCone]
      apply shiftedCone_congr; intro k _ hk2
      have hne0 : (t : Int) * j - ((t * m : Nat) : Int) + (k : Int) ≠ 0 := by
        rw [Int.natCast_mul]
        rcases hjm_abs with hgt | hlt
        · have hpos_p : 0 < (t : Int) * (j - (m : Int)) := Int.mul_pos (by omega) (by omega)
          grind
        · have hneg_p : (t : Int) * (j + (m : Int)) < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
          grind
      by_cases hlo_i : lo ≤ (t : Int) * j - ((t * m : Nat) : Int) + (k : Int)
      · simp only [hlo_i, ↓reduceIte, updateCoord]
        have hne_idx : ((t : Int) * j - ((t * m : Nat) : Int) + (k : Int) - lo).toNat ≠ idx0 := by
          dsimp only [idx0]; omega
        simp only [beq_false_of_ne hne_idx, Bool.false_eq_true, ↓reduceIte]
      · simp only [hlo_i, ↓reduceIte]
    have hrec_pos : ∀ (d1 : Nat) (h1 : Fin d1 → Nat), (∀ i, 1 ≤ h1 i) →
        posCubeParity m j d1 h1 (fun i => if lo ≤ i then updateCoord w idx0 v (i - lo).toNat else false) =
        posCubeParity m j d1 h1 (fun i => if lo ≤ i then w (i - lo).toNat else false) := by
      intro d1
      induction d1 with
      | zero => intro _ _; rfl
      | succ d1 ih1 =>
        intro h1 hp1
        simp only [posCubeParity]
        rw [ih1 _ (fun i => hp1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
        congr 1
        have hgc : ∀ (d2 : Nat) (h2 : Fin d2 → Nat) (t2 : Nat), 1 ≤ t2 →
            gowersCubeParity m j d2 h2 t2 (fun i => if lo ≤ i then updateCoord w idx0 v (i - lo).toNat else false) =
            gowersCubeParity m j d2 h2 t2 (fun i => if lo ≤ i then w (i - lo).toNat else false) := by
          intro d2
          induction d2 with
          | zero => intro _ t2 ht2; exact hcorner_indep0 t2 ht2
          | succ d2 ih2 =>
            intro h2 t2 ht2
            simp only [gowersCubeParity]
            rw [ih2 _ t2 ht2, ih2 _ (t2 + h2 ⟨d2, Nat.lt_succ_self d2⟩) (by omega)]
        exact hgc d1 _ (h1 ⟨d1, Nat.lt_succ_self d1⟩) (hp1 ⟨d1, Nat.lt_succ_self d1⟩)
    exact hrec_pos d h hpos
  have hfactor0 :
      D * cubeBernNum m j d h P D lo L =
      (D - 2 * P) * sumCone 0 L (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 0 L w *
          (if posCubeParity m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false) then -1 else 1)) := by
    have hrew : cubeBernNum m j d h P D lo L =
        sumCone 0 L (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 L w *
            (if w idx0 ^^ posCubeParity m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false) then -1 else 1)) := by
      dsimp only [cubeBernNum]
      apply sumCone_congr; intro w _
      have h0 : (fun x : Int → Bool => if x 0 then (-1 : Int) else 1) =
          (fun x => if iterSpacetimeMap m j 0 x 0 then -1 else 1) := rfl
      rw [h0, gowersCubeProd_s0_eq_parity, gowersCubeParity_eq_xor_pos]
      simp [hlo0, idx0]
    rw [hrew]
    exact sumCone_bern_factor_independent_bit P D L idx0 hidx0_lt _ hpos_indep0
  let pStar : Int := (tStar : Int) * (j - (m : Int))
  let k0 : Nat := (pStar - lo).toNat
  have htStar_pos : 1 ≤ tStar := by
    dsimp only [tStar]
    split
    · exact (leastOddPosCorner_spec d hd h hpos).1
    · cases d with
      | zero => omega
      | succ d' => simp only [sumFinNat]; have := hpos ⟨d', Nat.lt_succ_self d'⟩; omega
  have hmT_pos : 0 < m * tStar := Nat.mul_pos (by omega) (by omega)
  have hk0_lt : k0 < L := by
    dsimp only [k0, pStar, tStar]
    by_cases hgt : (m : Int) < j <;> simp only [hgt, ↓reduceIte] at hlo_p hhi_p ⊢ <;> omega
  have hL_rem : 2 * (m * tStar) + 1 ≤ L - k0 := by
    dsimp only [k0, pStar, tStar]
    by_cases hgt : (m : Int) < j <;> simp only [hgt, ↓reduceIte] at hlo_p hhi_p ⊢ <;> omega
  have hpeel_pos : ∃ (flip1 : Bool) (H : (Nat → Bool) → Bool),
      (∀ w : Nat → Bool,
        posCubeParity m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false) =
          (w (0 + k0) ^^ ((col2ZeroParity (fun i => w (i + k0)) (m * tStar) ^^ flip1) && w (1 + k0)) ^^
            H (fun i => w (i + k0)))) ∧
      (∀ w1 w2, (∀ i, 2 ≤ i → w1 i = w2 i) → H w1 = H w2) := by
    rcases hjm_abs with hgt | hlt
    · have ht_eq : tStar = leastOddPosCorner d h := by simp [tStar, hgt]
      have hp_eq : pStar = (leastOddPosCorner d h : Int) * (j - (m : Int)) := by simp [pStar, ht_eq]
      rcases posCubeParity_peel_gt m j hgt d hd h hpos with ⟨flip1, H, hpeel, hH⟩
      refine ⟨flip1, H, fun w => ?_, hH⟩
      have hagree : posCubeParity m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false) =
          posCubeParity m j d h (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) := by
        let B := sumFinNat d h + 1
        have hx1 := gowersCubeParity_eq_xor_pos m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false)
        have hx2 := gowersCubeParity_eq_xor_pos m j d h (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false)
        have hc1 := gowersCubeParity_eq_xorCornerRange m j d h 0 B (by dsimp only [B]; omega)
          (fun i => if lo ≤ i then w (i - lo).toNat else false)
        have hc2 := gowersCubeParity_eq_xorCornerRange m j d h 0 B (by dsimp only [B]; omega)
          (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false)
        have h0_true : cornerParity d h 0 0 = true := by
          have hcp : ∀ (d' : Nat) (h' : Fin d' → Nat), (∀ i, 1 ≤ h' i) → cornerParity d' h' 0 0 = true := by
            intro d'
            induction d' with
            | zero => intro _ _; rfl
            | succ d' ih' =>
              intro h' hp'
              simp only [cornerParity, Nat.zero_add, ih' _ (fun i => hp' _),
                cornerParity_lt_false d' _ (h' ⟨d', Nat.lt_succ_self d'⟩) 0 (by have := hp' ⟨d', Nat.lt_succ_self d'⟩; omega)]
              rfl
          exact hcp d h hpos
        have hmin := (leastOddPosCorner_spec d hd h hpos).2.2.2
        have hxr : ∀ (n : Nat),
            (xorCornerRange m j d h 0 n (fun i => if lo ≤ i then w (i - lo).toNat else false) ^^
              (if 0 < n then (if lo ≤ 0 then w (0 - lo).toNat else false) else false)) =
            (xorCornerRange m j d h 0 n (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) ^^
              (if 0 < n then (if pStar ≤ 0 then w ((0 - pStar).toNat + k0) else false) else false)) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            by_cases hn0 : n = 0
            · subst hn0
              simp only [xorCornerRange, h0_true, ↓reduceIte, show 0 < 1 by omega]
              have hi0 : ∀ y : Int → Bool, iterSpacetimeMap m j 0 y 0 = y 0 := fun _ => rfl
              rw [hi0, hi0]
              cases (if lo ≤ 0 then w (0 - lo).toNat else false) <;>
                cases (if pStar ≤ 0 then w ((0 - pStar).toNat + k0) else false) <;> rfl
            · have h0lt1 : 0 < n := by omega
              have h0lt2 : 0 < n + 1 := by omega
              simp only [xorCornerRange, h0lt1, h0lt2, ↓reduceIte] at ihn ⊢
              by_cases hcn : cornerParity d h 0 n = true
              · simp only [hcn, ↓reduceIte]
                have hn_ge : tStar ≤ n := by
                  rw [ht_eq]
                  exact Classical.byContradiction (fun hlt_n => by
                    have hf := hmin n (by omega) (by omega)
                    rw [hcn] at hf; cases hf)
                have heq_t : iterSpacetimeMap m j n (fun i => if lo ≤ i then w (i - lo).toNat else false) 0 =
                    iterSpacetimeMap m j n (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) 0 := by
                  rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
                  unfold spacetimeMap shiftCfg
                  rw [Int.zero_add, evol_eq_shiftedCone, evol_eq_shiftedCone]
                  apply shiftedCone_congr; intro k _ _
                  have hi_ge : pStar ≤ (n : Int) * j - ((n * m : Nat) : Int) + (k : Int) := by
                    dsimp only [pStar]
                    rw [Int.natCast_mul]
                    have hnn : 0 ≤ ((n : Int) - (tStar : Int)) * (j - (m : Int)) :=
                      Int.mul_nonneg (by omega) (by omega)
                    grind
                  have hi_lo : lo ≤ (n : Int) * j - ((n * m : Nat) : Int) + (k : Int) := by
                    have hlo_p' : lo ≤ pStar := by dsimp only [pStar, tStar]; simpa [hgt] using hlo_p
                    exact Int.le_trans hlo_p' hi_ge
                  simp only [hi_lo, hi_ge, ↓reduceIte]
                  congr 1
                  have hlo_p' : lo ≤ pStar := by dsimp only [pStar, tStar]; simpa [hgt] using hlo_p
                  dsimp only [k0]; omega
                rw [heq_t]
                have hsw : ∀ a b c : Bool, ((a ^^ c) ^^ b) = ((a ^^ b) ^^ c) := by
                  intro a b c; cases a <;> cases b <;> cases c <;> rfl
                rw [hsw, ihn, ← hsw]
              · have hcf : cornerParity d h 0 n = false := by cases h' : cornerParity d h 0 n <;> simp_all
                simp only [hcf, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
                exact ihn
        have hB0 : 0 < B := by dsimp only [B]; omega
        have hxrB := hxr B
        simp only [hB0, ↓reduceIte, ← hc1, ← hc2, hx1, hx2] at hxrB
        have hcancel : ∀ a b : Bool, ((a ^^ b) ^^ a) = b := by intro a b; cases a <;> cases b <;> rfl
        rwa [hcancel, hcancel] at hxrB
      rw [hagree]
      have hp := hpeel (fun i => w (i + k0))
      rw [← hp_eq, ← ht_eq] at hp
      exact hp
    · have hnotgt : ¬((m : Int) < j) := by omega
      have hjm_lt : j < (m : Int) := by omega
      have ht_eq : tStar = sumFinNat d h := by simp [tStar, hnotgt]
      have hp_eq : pStar = (sumFinNat d h : Int) * (j - (m : Int)) := by simp [pStar, ht_eq]
      rcases gowersCubeParity_peel_lt m j hjm_lt d h hpos 0 with ⟨flip1, H, hpeel, hH⟩
      rw [Nat.zero_add] at hpeel
      refine ⟨flip1, fun w => H w ^^ (if pStar ≤ 0 then w (0 - pStar).toNat else false), ?_, ?_⟩
      · intro w
        have hagree : posCubeParity m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false) =
            posCubeParity m j d h (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) := by
          have hrec_pos : ∀ (d1 : Nat) (h1 : Fin d1 → Nat), sumFinNat d1 h1 ≤ sumFinNat d h →
              posCubeParity m j d1 h1 (fun i => if lo ≤ i then w (i - lo).toNat else false) =
              posCubeParity m j d1 h1 (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) := by
            intro d1
            induction d1 with
            | zero => intro _ _; rfl
            | succ d1 ih1 =>
              intro h1 hle
              simp only [posCubeParity, sumFinNat] at *
              rw [ih1 _ (by omega)]
              congr 1
              have hgc : ∀ (d2 : Nat) (h2 : Fin d2 → Nat) (t2 : Nat), t2 + sumFinNat d2 h2 ≤ sumFinNat d h →
                  gowersCubeParity m j d2 h2 t2 (fun i => if lo ≤ i then w (i - lo).toNat else false) =
                  gowersCubeParity m j d2 h2 t2 (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) := by
                intro d2
                induction d2 with
                | zero =>
                  intro _ t2 ht2
                  simp only [sumFinNat, Nat.add_zero] at ht2
                  simp only [gowersCubeParity]
                  rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
                  unfold spacetimeMap shiftCfg
                  rw [Int.zero_add, evol_eq_shiftedCone, evol_eq_shiftedCone]
                  apply shiftedCone_congr; intro k _ _
                  have hi_ge : pStar ≤ (t2 : Int) * j - ((t2 * m : Nat) : Int) + (k : Int) := by
                    rw [hp_eq, Int.natCast_mul]
                    have hnn : 0 ≤ ((sumFinNat d h : Int) - (t2 : Int)) * ((m : Int) - j) :=
                      Int.mul_nonneg (by omega) (by omega)
                    grind
                  have hi_lo : lo ≤ (t2 : Int) * j - ((t2 * m : Nat) : Int) + (k : Int) := by
                    have hlo_p' : lo ≤ pStar := by dsimp only [pStar, tStar]; simpa [hnotgt] using hlo_p
                    exact Int.le_trans hlo_p' hi_ge
                  simp only [hi_lo, hi_ge, ↓reduceIte]
                  congr 1
                  have hlo_p' : lo ≤ pStar := by dsimp only [pStar, tStar]; simpa [hnotgt] using hlo_p
                  dsimp only [k0]; omega
                | succ d2 ih2 =>
                  intro h2 t2 ht2
                  simp only [gowersCubeParity, sumFinNat] at *
                  rw [ih2 _ t2 (by omega), ih2 _ (t2 + h2 ⟨d2, Nat.lt_succ_self d2⟩) (by omega)]
              exact hgc d1 _ (h1 ⟨d1, Nat.lt_succ_self d1⟩) (by omega)
          exact hrec_pos d h (Nat.le_refl _)
        rw [hagree]
        have hxp := gowersCubeParity_eq_xor_pos m j d h (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false)
        have hpe := hpeel (fun i => w (i + k0))
        rw [← hp_eq] at hpe
        rw [← ht_eq] at hpe
        have hpos_from_cube : posCubeParity m j d h (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) =
            (gowersCubeParity m j d h 0 (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) ^^
              (if pStar ≤ 0 then w ((0 - pStar).toNat + k0) else false)) := by
          rw [hxp]; cases (if pStar ≤ 0 then w ((0 - pStar).toNat + k0) else false) <;>
            cases posCubeParity m j d h (fun i => if pStar ≤ i then w ((i - pStar).toNat + k0) else false) <;> rfl
        rw [hpos_from_cube, hpe]
        dsimp only
        cases (w (0 + k0)) <;> cases ((col2ZeroParity (fun i => w (i + k0)) (m * tStar) ^^ flip1) && w (1 + k0)) <;>
          cases H (fun i => w (i + k0)) <;> cases (if pStar ≤ 0 then w ((0 - pStar).toNat + k0) else false) <;> rfl
      · intro w1 w2 h12
        dsimp only
        rw [hH w1 w2 h12]
        congr 1
        by_cases hp0 : pStar ≤ 0
        · simp only [hp0, ↓reduceIte]
          have hge2 : 2 ≤ (0 - pStar).toNat := by
            rw [hp_eq]
            have hT1 : 1 ≤ sumFinNat d h := by rw [← ht_eq]; exact htStar_pos
            have hneg : (sumFinNat d h : Int) * (j - (m : Int)) ≤ -2 := by
              have h1 : (sumFinNat d h : Int) * ((m : Int) - j) ≥ 1 * 2 :=
                Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
              grind
            omega
          exact h12 _ hge2
        · simp [hp0]
  rcases hpeel_pos with ⟨flip1, H, hpeel_eq, hH⟩
  let posNum := sumCone 0 L (fun _ => false) (fun w =>
    markovWtFrom P (D - P) D 0 L w *
      (if posCubeParity m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false) then -1 else 1))
  have hpos_drop : posNum =
      D ^ k0 * sumCone 0 (L - k0) (fun _ => false) (fun w =>
        markovWtFrom P (D - P) D 0 (L - k0) w *
          (if w 0 ^^ ((col2ZeroParity w (m * tStar) ^^ flip1) && w 1) ^^ H w then -1 else 1)) := by
    dsimp only [posNum]
    have hrew : sumCone 0 L (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 L w * (if posCubeParity m j d h (fun i => if lo ≤ i then w (i - lo).toNat else false) then -1 else 1)) =
        sumCone 0 L (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 L w *
            (if (w (0 + k0) ^^ ((col2ZeroParity (fun i => w (i + k0)) (m * tStar) ^^ flip1) && w (1 + k0)) ^^
                H (fun i => w (i + k0))) then -1 else 1)) := by
      apply sumCone_congr; intro w _; rw [hpeel_eq w]
    rw [hrew]
    exact sumCone_bern_drop_prefix P D k0 L hk0_lt (fun w =>
      if w 0 ^^ ((col2ZeroParity w (m * tStar) ^^ flip1) && w 1) ^^ H w then -1 else 1)
  have hH_win : ∀ w1 w2 : Nat → Bool,
      (∀ i, 2 ≤ i → i < L - k0 → w1 i = w2 i) →
      H (fun i => if i < L - k0 then w1 i else false) = H (fun i => if i < L - k0 then w2 i else false) := by
    intro w1 w2 h12
    apply hH; intro i hi
    by_cases hlt : i < L - k0
    · simp [hlt, h12 i hi hlt]
    · simp [hlt]
  have hcore := bern_peeled_contraction hP0 hPD hq0 hq1 hq2 hq_eq (m * tStar) hmT_pos (L - k0) hL_rem
    flip1 (fun w => H (fun i => if i < L - k0 then w i else false)) hH_win
  have hpos_bd :
      D ^ (2 ^ val2 (m * tStar) + 1) * (posNum.natAbs : Int) ≤
      ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * tStar) + 1) - 2 * q ^ (2 ^ val2 (m * tStar) + 1)) * D ^ (L - 1) := by
    have hsum_eq : sumCone 0 (L - k0) (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 (L - k0) w *
            (if w 0 ^^ ((col2ZeroParity w (m * tStar) ^^ flip1) && w 1) ^^ H w then -1 else 1)) =
        sumCone 0 (L - k0) (fun _ => false) (fun w =>
          markovWtFrom P (D - P) D 0 (L - k0) w *
            (if w 0 ^^ ((col2ZeroParity w (m * tStar) ^^ flip1) && w 1) ^^
              H (fun i => if i < L - k0 then w i else false) then -1 else 1)) := by
      apply sumCone_congr; intro w hw
      have hw_eq : (fun i => if i < L - k0 then w i else false) = w := by
        funext i; by_cases hi : i < L - k0
        · simp [hi]
        · simp [hi, hw i (Or.inr (by omega))]
      rw [hw_eq]
    rw [hpos_drop, hsum_eq, Int.natAbs_mul, Int.natCast_mul]
    have hDk0_nn : 0 ≤ D ^ k0 := Int.pow_nonneg (by omega)
    have hDk0_abs : ((D ^ k0).natAbs : Int) = D ^ k0 := by omega
    rw [hDk0_abs]
    have hmul := Int.mul_le_mul_of_nonneg_left hcore hDk0_nn
    have hpow_comb : D ^ k0 * D ^ (L - k0 - 1) = D ^ (L - 1) := by
      rw [← Int.pow_add]
      have hk0' : k0 < L := hk0_lt
      have hexp : k0 + (L - k0 - 1) = L - 1 := by omega
      rw [hexp]
    calc D ^ (2 ^ val2 (m * tStar) + 1) * (D ^ k0 * ((sumCone 0 (L - k0) (fun _ => false) (fun w =>
            markovWtFrom P (D - P) D 0 (L - k0) w *
              (if w 0 ^^ ((col2ZeroParity w (m * tStar) ^^ flip1) && w 1) ^^
                H (fun i => if i < L - k0 then w i else false) then -1 else 1))).natAbs : Int))
        = D ^ k0 * (D ^ (2 ^ val2 (m * tStar) + 1) * ((sumCone 0 (L - k0) (fun _ => false) (fun w =>
            markovWtFrom P (D - P) D 0 (L - k0) w *
              (if w 0 ^^ ((col2ZeroParity w (m * tStar) ^^ flip1) && w 1) ^^
                H (fun i => if i < L - k0 then w i else false) then -1 else 1))).natAbs : Int)) := by grind
      _ ≤ D ^ k0 * (((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * tStar) + 1) - 2 * q ^ (2 ^ val2 (m * tStar) + 1)) * D ^ (L - k0 - 1)) := hmul
      _ = ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * tStar) + 1) - 2 * q ^ (2 ^ val2 (m * tStar) + 1)) * (D ^ k0 * D ^ (L - k0 - 1)) := by grind
      _ = ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * tStar) + 1) - 2 * q ^ (2 ^ val2 (m * tStar) + 1)) * D ^ (L - 1) := by rw [hpow_comb]
  have habs_fac : D * ((cubeBernNum m j d h P D lo L).natAbs : Int) =
      ((D - 2 * P).natAbs : Int) * (posNum.natAbs : Int) := by
    have h1 := congrArg (fun z : Int => (z.natAbs : Int)) hfactor0
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natCast_mul, Int.natCast_mul] at h1
    have hD_abs : (D.natAbs : Int) = D := by omega
    rw [hD_abs] at h1
    exact h1
  have hmul_b := Int.mul_le_mul_of_nonneg_left hpos_bd (Int.natCast_nonneg (D - 2 * P).natAbs)
  have hpow_succ : D ^ (2 ^ val2 (m * tStar) + 2) = D ^ (2 ^ val2 (m * tStar) + 1) * D := by
    rw [Int.pow_succ]
  calc D ^ (2 ^ val2 (m * tStar) + 2) * ((cubeBernNum m j d h P D lo L).natAbs : Int)
      = D ^ (2 ^ val2 (m * tStar) + 1) * (D * ((cubeBernNum m j d h P D lo L).natAbs : Int)) := by
          rw [hpow_succ]; grind
    _ = ((D - 2 * P).natAbs : Int) * (D ^ (2 ^ val2 (m * tStar) + 1) * (posNum.natAbs : Int)) := by
          rw [habs_fac]; grind
    _ ≤ ((D - 2 * P).natAbs : Int) * (((D - 2 * P).natAbs : Int) *
          (D ^ (2 ^ val2 (m * tStar) + 1) - 2 * q ^ (2 ^ val2 (m * tStar) + 1)) * D ^ (L - 1)) := hmul_b
    _ = ((D - 2 * P).natAbs : Int) ^ 2 *
          (D ^ (2 ^ val2 (m * tStar) + 1) - 2 * q ^ (2 ^ val2 (m * tStar) + 1)) * D ^ (L - 1) := by
          rw [Int.pow_succ ((D - 2 * P).natAbs : Int) 1, Int.pow_one]; grind

private theorem sumBoxAux_odd_sum_lower_bound (d H : Nat) (hH : 1 ≤ H) :
    (((H - 1) ^ d : Nat) : Int) - 1 ≤
      2 * sumBoxAux d H (fun h => if (∀ i : Fin d, 1 ≤ h i) ∧ sumFinNat d h % 2 = 1 then (1 : Int) else 0) := by
  have hdiff_bd : ∀ (d' : Nat),
      let Nodd := sumBoxAux d' H (fun h => if (∀ i : Fin d', 1 ≤ h i) ∧ sumFinNat d' h % 2 = 1 then (1 : Int) else 0)
      let Neven := sumBoxAux d' H (fun h => if (∀ i : Fin d', 1 ≤ h i) ∧ sumFinNat d' h % 2 = 0 then (1 : Int) else 0)
      Nodd + Neven = (((H - 1) ^ d' : Nat) : Int) ∧
      -1 ≤ Nodd - Neven ∧ Nodd - Neven ≤ 1 := by
    intro d'
    induction d' with
    | zero =>
      simp only [sumBoxAux, sumFinNat, Nat.pow_zero]
      have ht : ∀ i : Fin 0, 1 ≤ Fin.elim0 i := fun i => Fin.elim0 i
      simp [ht]
    | succ d' ih =>
      rcases ih with ⟨hsum, hlo, hhi⟩
      simp only [sumBoxAux]
      let Nodd' := sumBoxAux d' H (fun h => if (∀ i : Fin d', 1 ≤ h i) ∧ sumFinNat d' h % 2 = 1 then (1 : Int) else 0)
      let Neven' := sumBoxAux d' H (fun h => if (∀ i : Fin d', 1 ≤ h i) ∧ sumFinNat d' h % 2 = 0 then (1 : Int) else 0)
      have hrow_odd : ∀ k, k < H →
          sumBoxAux d' H (fun g => if (∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ∧
              sumFinNat (d' + 1) (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k) % 2 = 1 then (1 : Int) else 0) =
          if 1 ≤ k then (if k % 2 = 0 then Nodd' else Neven') else 0 := by
        intro k _
        by_cases hk : 1 ≤ k
        · simp only [hk, ↓reduceIte]
          by_cases hpar : k % 2 = 0
          · simp only [hpar, ↓reduceIte]
            dsimp only [Nodd']
            apply sumBoxAux_congr; intro g _
            have hsum_g : sumFinNat (d' + 1) (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k) =
                sumFinNat d' g + k := by
              simp only [sumFinNat]
              simp [show ¬(d' < d') by omega]
            have hall : (∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ↔ (∀ i : Fin d', 1 ≤ g i) := by
              constructor
              · intro hall i; simpa [i.isLt] using hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              · intro hall i; by_cases hi : i.val < d' <;> simp [hi, hall, hk]
            rw [hsum_g]
            by_cases hp : (∀ i : Fin d', 1 ≤ g i) ∧ sumFinNat d' g % 2 = 1
            · simp [hall.mpr hp.1, hp, show (sumFinNat d' g + k) % 2 = 1 by omega]
            · have hnot : ¬((∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ∧ (sumFinNat d' g + k) % 2 = 1) := by
                intro h'; exact hp ⟨hall.mp h'.1, by omega⟩
              simp [hp, hnot]
          · simp only [hpar, ↓reduceIte]
            dsimp only [Neven']
            apply sumBoxAux_congr; intro g _
            have hsum_g : sumFinNat (d' + 1) (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k) =
                sumFinNat d' g + k := by
              simp only [sumFinNat]
              simp [show ¬(d' < d') by omega]
            have hall : (∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ↔ (∀ i : Fin d', 1 ≤ g i) := by
              constructor
              · intro hall i; simpa [i.isLt] using hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              · intro hall i; by_cases hi : i.val < d' <;> simp [hi, hall, hk]
            rw [hsum_g]
            by_cases hp : (∀ i : Fin d', 1 ≤ g i) ∧ sumFinNat d' g % 2 = 0
            · simp [hall.mpr hp.1, hp, show (sumFinNat d' g + k) % 2 = 1 by omega]
            · have hnot : ¬((∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ∧ (sumFinNat d' g + k) % 2 = 1) := by
                intro h'; exact hp ⟨hall.mp h'.1, by omega⟩
              simp [hp, hnot]
        · simp only [hk, ↓reduceIte]
          have hz : sumBoxAux d' H (fun _ => (0 : Int)) = 0 := by rw [sumBoxAux_const]; simp
          apply Eq.trans _ hz
          apply sumBoxAux_congr; intro g _
          have hnot : ¬(∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) := by
            intro hall; have := hall ⟨d', Nat.lt_succ_self d'⟩; simp at this; omega
          simp [hnot]
      have hrow_even : ∀ k, k < H →
          sumBoxAux d' H (fun g => if (∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ∧
              sumFinNat (d' + 1) (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k) % 2 = 0 then (1 : Int) else 0) =
          if 1 ≤ k then (if k % 2 = 0 then Neven' else Nodd') else 0 := by
        intro k _
        by_cases hk : 1 ≤ k
        · simp only [hk, ↓reduceIte]
          by_cases hpar : k % 2 = 0
          · simp only [hpar, ↓reduceIte]
            dsimp only [Neven']
            apply sumBoxAux_congr; intro g _
            have hsum_g : sumFinNat (d' + 1) (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k) =
                sumFinNat d' g + k := by
              simp only [sumFinNat]
              simp [show ¬(d' < d') by omega]
            have hall : (∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ↔ (∀ i : Fin d', 1 ≤ g i) := by
              constructor
              · intro hall i; simpa [i.isLt] using hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              · intro hall i; by_cases hi : i.val < d' <;> simp [hi, hall, hk]
            rw [hsum_g]
            by_cases hp : (∀ i : Fin d', 1 ≤ g i) ∧ sumFinNat d' g % 2 = 0
            · simp [hall.mpr hp.1, hp, show (sumFinNat d' g + k) % 2 = 0 by omega]
            · have hnot : ¬((∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ∧ (sumFinNat d' g + k) % 2 = 0) := by
                intro h'; exact hp ⟨hall.mp h'.1, by omega⟩
              simp [hp, hnot]
          · simp only [hpar, ↓reduceIte]
            dsimp only [Nodd']
            apply sumBoxAux_congr; intro g _
            have hsum_g : sumFinNat (d' + 1) (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k) =
                sumFinNat d' g + k := by
              simp only [sumFinNat]
              simp [show ¬(d' < d') by omega]
            have hall : (∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ↔ (∀ i : Fin d', 1 ≤ g i) := by
              constructor
              · intro hall i; simpa [i.isLt] using hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              · intro hall i; by_cases hi : i.val < d' <;> simp [hi, hall, hk]
            rw [hsum_g]
            by_cases hp : (∀ i : Fin d', 1 ≤ g i) ∧ sumFinNat d' g % 2 = 1
            · simp [hall.mpr hp.1, hp, show (sumFinNat d' g + k) % 2 = 0 by omega]
            · have hnot : ¬((∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) ∧ (sumFinNat d' g + k) % 2 = 0) := by
                intro h'; exact hp ⟨hall.mp h'.1, by omega⟩
              simp [hp, hnot]
        · simp only [hk, ↓reduceIte]
          have hz : sumBoxAux d' H (fun _ => (0 : Int)) = 0 := by rw [sumBoxAux_const]; simp
          apply Eq.trans _ hz
          apply sumBoxAux_congr; intro g _
          have hnot : ¬(∀ i : Fin (d' + 1), 1 ≤ if h : i.val < d' then g ⟨i.val, h⟩ else k) := by
            intro hall; have := hall ⟨d', Nat.lt_succ_self d'⟩; simp at this; omega
          simp [hnot]
      rw [sumFin_congr hrow_odd, sumFin_congr hrow_even]
      have halt : ∀ (n : Nat), 1 ≤ n →
          sumFin n (fun k => if 1 ≤ k then (if k % 2 = 0 then Nodd' else Neven') else 0) +
          sumFin n (fun k => if 1 ≤ k then (if k % 2 = 0 then Neven' else Nodd') else 0) =
            ((n - 1 : Nat) : Int) * (Nodd' + Neven') ∧
          sumFin n (fun k => if 1 ≤ k then (if k % 2 = 0 then Nodd' else Neven') else 0) -
          sumFin n (fun k => if 1 ≤ k then (if k % 2 = 0 then Neven' else Nodd') else 0) =
            if n % 2 = 0 then -(Nodd' - Neven') else 0 := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ihn =>
          cases n with
          | zero => simp [sumFin]
          | succ n' =>
            rcases ihn (by omega) with ⟨hs, hd'⟩
            have hstep1 : sumFin (n' + 2) (fun k => if 1 ≤ k then (if k % 2 = 0 then Nodd' else Neven') else 0) =
                sumFin (n' + 1) (fun k => if 1 ≤ k then (if k % 2 = 0 then Nodd' else Neven') else 0) +
                (if (n' + 1) % 2 = 0 then Nodd' else Neven') := by
              rw [sumFin]; simp only [show 1 ≤ n' + 1 by omega, ↓reduceIte]
            have hstep2 : sumFin (n' + 2) (fun k => if 1 ≤ k then (if k % 2 = 0 then Neven' else Nodd') else 0) =
                sumFin (n' + 1) (fun k => if 1 ≤ k then (if k % 2 = 0 then Neven' else Nodd') else 0) +
                (if (n' + 1) % 2 = 0 then Neven' else Nodd') := by
              rw [sumFin]; simp only [show 1 ≤ n' + 1 by omega, ↓reduceIte]
            rw [hstep1, hstep2]
            have hsub : ((n' + 1 + 1 - 1 : Nat) : Int) = ((n' + 1 - 1 : Nat) : Int) + 1 := by omega
            rw [hsub]
            by_cases hp : (n' + 1) % 2 = 0
            · have hp2 : (n' + 1 + 1) % 2 ≠ 0 := by omega
              simp only [hp, hp2, ↓reduceIte] at hd' ⊢
              constructor
              · rw [Int.add_mul, Int.one_mul]; omega
              · omega
            · have hp2 : (n' + 1 + 1) % 2 = 0 := by omega
              simp only [hp, hp2, ↓reduceIte] at hd' ⊢
              constructor
              · rw [Int.add_mul, Int.one_mul]; omega
              · omega
      rcases halt H hH with ⟨hs, hd'⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hs, hsum, Nat.pow_succ, Int.natCast_mul]; grind
      · rw [hd']; by_cases hp : H % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> omega
      · rw [hd']; by_cases hp : H % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> omega
  rcases hdiff_bd d with ⟨hsum, hlo, _⟩
  omega

private theorem cubeBernNum_abs_le (m : Nat) (j : Int) (d : Nat) (h : Fin d → Nat)
    {P D : Int} (hP0 : 0 < P) (hPD : P < D) (lo : Int) (L : Nat) (hL : 1 ≤ L) :
    ((cubeBernNum m j d h P D lo L).natAbs : Int) ≤ D ^ L := by
  dsimp only [cubeBernNum]
  have htot : sumCone 0 L (fun _ => false) (fun w => markovWtFrom P (D - P) D 0 L w) = D ^ L := by
    have h1 := sumCone_markov_total P (D - P) D 0 L (by omega) (fun _ => false)
    rw [h1]
    have hPD_add : P + (D - P) = D := by omega
    have hexp : L = (L - 1 - 0) + 1 := by omega
    rw [hPD_add]
    conv => rhs; rw [hexp, Int.pow_succ]
    grind
  apply Int.le_trans (sumCone_abs_le 0 L (fun _ => false) _)
  rw [← htot]
  apply sumCone_le 0 L (fun _ => false)
  intro w
  rw [Int.natAbs_mul, Int.natCast_mul]
  have hsq := gowersCubeProd_sq_of_pm1 m j d h (fun x => if x 0 then (-1 : Int) else 1)
    (fun x => by cases x 0 <;> rfl) (fun i => if lo ≤ i then w (i - lo).toNat else false)
  have hpm1 : ((gowersCubeProd m j d h (fun x => if x 0 then (-1 : Int) else 1)
      (fun i => if lo ≤ i then w (i - lo).toNat else false)).natAbs : Int) = 1 := by
    have hcases : gowersCubeProd m j d h (fun x => if x 0 then (-1 : Int) else 1)
        (fun i => if lo ≤ i then w (i - lo).toNat else false) = 1 ∨
        gowersCubeProd m j d h (fun x => if x 0 then (-1 : Int) else 1)
        (fun i => if lo ≤ i then w (i - lo).toNat else false) = -1 := by
      have : (gowersCubeProd m j d h (fun x => if x 0 then (-1 : Int) else 1)
          (fun i => if lo ≤ i then w (i - lo).toNat else false) - 1) *
          (gowersCubeProd m j d h (fun x => if x 0 then (-1 : Int) else 1)
          (fun i => if lo ≤ i then w (i - lo).toNat else false) + 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp this with h1 | h2
      · left; omega
      · right; omega
    rcases hcases with h1 | h1 <;> rw [h1] <;> rfl
  rw [hpm1, Int.mul_one]
  have hbw := markovWtFrom_nonneg (by omega : 0 ≤ P) (by omega : P ≤ D)
    (by omega : 0 ≤ D - P) (by omega : D - P ≤ D) 0 L w
  omega

/-- Finite-box averaged biased Bernoulli(`P / D`) Gowers cube contraction for odd `m ≥ 1`,
`j < m`, `d ≥ 1`, and `H ≥ 2`. For `0 < P < D`, origin spin with all-false exterior, and one common window `[lo, lo + L)` (`1 ≤ L`)
containing `[T * (j - m), T * (j + m)]` (`T = sumFinNat d h`) for every positive shift tuple in `[1, H) ^ d`,
setting `q := min P (D - P)` (with the `[0, H) ^ d` box sum including zero-coordinate tuples):
`D ^ 2 * sumBoxAux d H (fun h => |(cubeBernNum m j d h P D lo L)|) ≤
 d * H ^ (d - 1) * D ^ (L + 2) + |D - 2 * P| * ((D ^ 2 - q ^ 2) * H ^ d + q ^ 2) * D ^ (L - 1)`. -/
theorem bernoulli_gowers_averaged_contraction
    (m : Nat) (hm : 1 ≤ m) (hmodd : m % 2 = 1) (j : Int) (hjm : j < (m : Int))
    (d : Nat) (hd : 1 ≤ d) (H : Nat) (hH : 2 ≤ H)
    {P D : Int} (hP0 : 0 < P) (hPD : P < D)
    (lo : Int) (L : Nat) (hL : 1 ≤ L)
    (hwin : ∀ h : Fin d → Nat, (∀ i, h i < H) → (∀ i, 1 ≤ h i) →
      lo ≤ (sumFinNat d h : Int) * (j - (m : Int)) ∧
      (sumFinNat d h : Int) * (j - (m : Int)) + ((2 * (m * sumFinNat d h) + 1 : Nat) : Int) ≤ lo + (L : Int)) :
    let q := min P (D - P)
    D ^ 2 * sumBoxAux d H (fun h => ((cubeBernNum m j d h P D lo L).natAbs : Int)) ≤
      ((d * H ^ (d - 1) : Nat) : Int) * D ^ (L + 2) +
      ((D - 2 * P).natAbs : Int) * ((D ^ 2 - q ^ 2) * ((H ^ d : Nat) : Int) + q ^ 2) * D ^ (L - 1) := by
  intro q
  have hq0 : 0 ≤ q := by dsimp only [q]; omega
  have hmul_box : ∀ (d' : Nat) (c : Int) (g : (Fin d' → Nat) → Int),
      c * sumBoxAux d' H g = sumBoxAux d' H (fun v => c * g v) := by
    intro d'
    induction d' with
    | zero => intro c g; rfl
    | succ d' ih' =>
      intro c g; simp only [sumBoxAux, ← sumFin_mul_left]
      apply sumFin_congr; intro k _; exact ih' c _
  rw [hmul_box]
  let betaA : Int := ((D - 2 * P).natAbs : Int)
  have hpt : ∀ h : Fin d → Nat, (∀ i, h i < H) →
      D ^ 2 * ((cubeBernNum m j d h P D lo L).natAbs : Int) ≤
      (if (∀ i : Fin d, 1 ≤ h i) then
        (if sumFinNat d h % 2 = 1 then betaA * (D ^ 2 - 2 * q ^ 2) * D ^ (L - 1)
         else betaA * D ^ 2 * D ^ (L - 1))
       else D ^ (L + 2)) := by
    intro h hh
    by_cases hpos : ∀ i : Fin d, 1 ≤ h i
    · simp [hpos]
      have ⟨hlo, hhi⟩ := hwin h hh hpos
      have hlay := bernoulli_cube_layer1_aux m hm j hjm d hd h hpos hP0 hPD lo L hlo hhi
      by_cases hodd : sumFinNat d h % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hv0 : val2 (m * sumFinNat d h) = 0 :=
          val2_odd (by rw [Nat.mul_mod, hmodd, hodd])
        dsimp only at hlay
        rw [hv0, Nat.pow_zero] at hlay
        exact hlay
      · simp only [hodd, ↓reduceIte]
        have hqpow_nn : 0 ≤ q ^ (2 ^ val2 (m * sumFinNat d h) + 1) := Int.pow_nonneg hq0
        have hdrop_q : D ^ (2 ^ val2 (m * sumFinNat d h) + 1) * ((cubeBernNum m j d h P D lo L).natAbs : Int) ≤
            betaA * D ^ (2 ^ val2 (m * sumFinNat d h) + 1) * D ^ (L - 1) := by
          have h1 : D ^ (2 ^ val2 (m * sumFinNat d h) + 1) - 2 * q ^ (2 ^ val2 (m * sumFinNat d h) + 1) ≤
              D ^ (2 ^ val2 (m * sumFinNat d h) + 1) := by omega
          have hnn : 0 ≤ betaA * D ^ (L - 1) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega))
          have h2 := Int.mul_le_mul_of_nonneg_right h1 hnn
          dsimp only at hlay
          grind
        have hp2_ge1 : 1 ≤ 2 ^ val2 (m * sumFinNat d h) := Nat.one_le_pow _ _ (by omega)
        have hsplit : D ^ (2 ^ val2 (m * sumFinNat d h) + 1) = D ^ (2 ^ val2 (m * sumFinNat d h) - 1) * D ^ 2 := by
          rw [← Int.pow_add]; congr 1; omega
        rw [hsplit] at hdrop_q
        have hDpos : 0 < D ^ (2 ^ val2 (m * sumFinNat d h) - 1) := Int.pow_pos (by omega)
        exact Int.le_of_mul_le_mul_left (by grind : D ^ (2 ^ val2 (m * sumFinNat d h) - 1) *
          (D ^ 2 * ((cubeBernNum m j d h P D lo L).natAbs : Int)) ≤
          D ^ (2 ^ val2 (m * sumFinNat d h) - 1) * (betaA * D ^ 2 * D ^ (L - 1))) hDpos
    · simp [hpos]
      have htr := cubeBernNum_abs_le m j d h hP0 hPD lo L hL
      have hmul := Int.mul_le_mul_of_nonneg_left htr (Int.pow_nonneg (by omega : 0 ≤ D) : 0 ≤ D ^ 2)
      have hpow : D ^ 2 * D ^ L = D ^ (L + 2) := by rw [← Int.pow_add, Nat.add_comm]
      rwa [hpow] at hmul
  have h1 := sumBoxAux_le hpt
  have hlin3 : ∀ (d' : Nat) (f1 f2 f3 : (Fin d' → Nat) → Int),
      sumBoxAux d' H (fun v => f1 v + f2 v - f3 v) =
      sumBoxAux d' H f1 + sumBoxAux d' H f2 - sumBoxAux d' H f3 := by
    intro d'
    induction d' with
    | zero => intro f1 f2 f3; rfl
    | succ d' ih' =>
      intro f1 f2 f3; simp only [sumBoxAux]
      have hsub : ∀ (n : Nat) (a b c : Nat → Int),
          sumFin n (fun k => a k + b k - c k) = sumFin n a + sumFin n b - sumFin n c := by
        intro n a b c
        induction n with
        | zero => simp [sumFin]
        | succ n ihn => simp only [sumFin, ihn]; omega
      have hst : ∀ k, k < H →
          sumBoxAux d' H (fun g =>
            f1 (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k) +
            f2 (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k) -
            f3 (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k)) =
          sumBoxAux d' H (fun g => f1 (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k)) +
          sumBoxAux d' H (fun g => f2 (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k)) -
          sumBoxAux d' H (fun g => f3 (fun i => if h : i.val < d' then g ⟨i.val, h⟩ else k)) :=
        fun k _ => ih' _ _ _
      rw [sumFin_congr hst, hsub]
  have hrew : sumBoxAux d H (fun h =>
        if (∀ i : Fin d, 1 ≤ h i) then
          (if sumFinNat d h % 2 = 1 then betaA * (D ^ 2 - 2 * q ^ 2) * D ^ (L - 1)
           else betaA * D ^ 2 * D ^ (L - 1))
        else D ^ (L + 2)) =
      sumBoxAux d H (fun h =>
        (if (∀ i : Fin d, 1 ≤ h i) then (0 : Int) else D ^ (L + 2)) +
        (if (∀ i : Fin d, 1 ≤ h i) then betaA * D ^ 2 * D ^ (L - 1) else 0) -
        (if (∀ i : Fin d, 1 ≤ h i) ∧ sumFinNat d h % 2 = 1 then betaA * (2 * q ^ 2) * D ^ (L - 1) else 0)) := by
    apply sumBoxAux_congr; intro h _
    by_cases hp : ∀ i : Fin d, 1 ≤ h i
    · by_cases ho : sumFinNat d h % 2 = 1 <;> simp [hp, ho] <;> grind
    · simp [hp]
  rw [hrew, hlin3] at h1
  let Nodd := sumBoxAux d H (fun h => if (∀ i : Fin d, 1 ≤ h i) ∧ sumFinNat d h % 2 = 1 then (1 : Int) else 0)
  have hs1 : sumBoxAux d H (fun h => if (∀ i : Fin d, 1 ≤ h i) then (0 : Int) else D ^ (L + 2)) =
      (((H ^ d - (H - 1) ^ d : Nat) : Int)) * D ^ (L + 2) := by
    have hr : sumBoxAux d H (fun h => if (∀ i : Fin d, 1 ≤ h i) then (0 : Int) else D ^ (L + 2)) =
        sumBoxAux d H (fun h => D ^ (L + 2) + 0 - D ^ (L + 2) * (if (∀ i : Fin d, 1 ≤ h i) then (1 : Int) else 0)) := by
      apply sumBoxAux_congr; intro h _; by_cases hp : ∀ i : Fin d, 1 ≤ h i <;> simp [hp]
    rw [hr, hlin3, sumBoxAux_const, sumBoxAux_const, ← hmul_box, sumBoxAux_indicator_ge d H 1 (by omega)]
    have hle : (H - 1) ^ d ≤ H ^ d := Nat.pow_le_pow_left (by omega) d
    have hsub : (((H ^ d - (H - 1) ^ d : Nat) : Int)) = ((H ^ d : Nat) : Int) - (((H - 1) ^ d : Nat) : Int) := by omega
    rw [hsub]; grind
  have hs2 : sumBoxAux d H (fun h => if (∀ i : Fin d, 1 ≤ h i) then betaA * D ^ 2 * D ^ (L - 1) else 0) =
      (((H - 1) ^ d : Nat) : Int) * (betaA * D ^ 2 * D ^ (L - 1)) := by
    have hr : sumBoxAux d H (fun h => if (∀ i : Fin d, 1 ≤ h i) then betaA * D ^ 2 * D ^ (L - 1) else 0) =
        sumBoxAux d H (fun h => (betaA * D ^ 2 * D ^ (L - 1)) * (if (∀ i : Fin d, 1 ≤ h i) then (1 : Int) else 0)) := by
      apply sumBoxAux_congr; intro h _; by_cases hp : ∀ i : Fin d, 1 ≤ h i <;> simp [hp]
    rw [hr, ← hmul_box, sumBoxAux_indicator_ge d H 1 (by omega), Int.mul_comm]
  have hs3 : sumBoxAux d H (fun h => if (∀ i : Fin d, 1 ≤ h i) ∧ sumFinNat d h % 2 = 1 then betaA * (2 * q ^ 2) * D ^ (L - 1) else 0) =
      (betaA * (2 * q ^ 2) * D ^ (L - 1)) * Nodd := by
    have hr : sumBoxAux d H (fun h => if (∀ i : Fin d, 1 ≤ h i) ∧ sumFinNat d h % 2 = 1 then betaA * (2 * q ^ 2) * D ^ (L - 1) else 0) =
        sumBoxAux d H (fun h => (betaA * (2 * q ^ 2) * D ^ (L - 1)) *
          (if (∀ i : Fin d, 1 ≤ h i) ∧ sumFinNat d h % 2 = 1 then (1 : Int) else 0)) := by
      apply sumBoxAux_congr; intro h _; by_cases hp : (∀ i : Fin d, 1 ≤ h i) ∧ sumFinNat d h % 2 = 1 <;> simp [hp]
    rw [hr, ← hmul_box]
  rw [hs1, hs2, hs3] at h1
  have hodd_lb := sumBoxAux_odd_sum_lower_bound d H (by omega)
  have hnat_bd := nat_pow_sub_le_mul d H 1 hd (by omega)
  simp only [Nat.mul_one] at hnat_bd
  have hcoef_nn : 0 ≤ betaA * q ^ 2 * D ^ (L - 1) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg hq0)) (Int.pow_nonneg (by omega))
  have hodd_mul := Int.mul_le_mul_of_nonneg_left hodd_lb hcoef_nn
  have hD2_q2_nn : 0 ≤ betaA * (D ^ 2 - q ^ 2) * D ^ (L - 1) := by
    have hq_le_D : q ≤ D := by dsimp only [q]; omega
    have hq2_le : q ^ 2 ≤ D ^ 2 := by
      rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
      exact Int.mul_le_mul hq_le_D hq_le_D hq0 (by omega)
    exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (by omega)) (Int.pow_nonneg (by omega))
  have hpow_le : (((H - 1) ^ d : Nat) : Int) ≤ ((H ^ d : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : H - 1 ≤ H) d
  have hterm1 : (((H ^ d - (H - 1) ^ d : Nat) : Int)) * D ^ (L + 2) ≤
      ((d * H ^ (d - 1) : Nat) : Int) * D ^ (L + 2) :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hnat_bd) (Int.pow_nonneg (by omega))
  have hterm2 : (((H - 1) ^ d : Nat) : Int) * (betaA * (D ^ 2 - q ^ 2) * D ^ (L - 1)) ≤
      ((H ^ d : Nat) : Int) * (betaA * (D ^ 2 - q ^ 2) * D ^ (L - 1)) :=
    Int.mul_le_mul_of_nonneg_right hpow_le hD2_q2_nn
  calc sumBoxAux d H (fun h => D ^ 2 * ((cubeBernNum m j d h P D lo L).natAbs : Int))
      ≤ (((H ^ d - (H - 1) ^ d : Nat) : Int)) * D ^ (L + 2) +
        (((H - 1) ^ d : Nat) : Int) * (betaA * D ^ 2 * D ^ (L - 1)) -
        (betaA * (2 * q ^ 2) * D ^ (L - 1)) * Nodd := h1
    _ ≤ (((H ^ d - (H - 1) ^ d : Nat) : Int)) * D ^ (L + 2) +
        (((H - 1) ^ d : Nat) : Int) * (betaA * D ^ 2 * D ^ (L - 1)) -
        (betaA * q ^ 2 * D ^ (L - 1)) * ((((H - 1) ^ d : Nat) : Int) - 1) := by grind
    _ = (((H ^ d - (H - 1) ^ d : Nat) : Int)) * D ^ (L + 2) +
        (((H - 1) ^ d : Nat) : Int) * (betaA * (D ^ 2 - q ^ 2) * D ^ (L - 1)) +
        betaA * q ^ 2 * D ^ (L - 1) := by grind
    _ ≤ ((d * H ^ (d - 1) : Nat) : Int) * D ^ (L + 2) +
        ((H ^ d : Nat) : Int) * (betaA * (D ^ 2 - q ^ 2) * D ^ (L - 1)) +
        betaA * q ^ 2 * D ^ (L - 1) := by omega
    _ = ((d * H ^ (d - 1) : Nat) : Int) * D ^ (L + 2) +
        betaA * ((D ^ 2 - q ^ 2) * ((H ^ d : Nat) : Int) + q ^ 2) * D ^ (L - 1) := by grind

-- ============================================================================
-- Section 5: Finite Calibration Checks
-- ============================================================================

private example :
    sumBoolWin (fun _ => false) (-1) 3 (gowersCubeProd 1 0 1 (fun _ => 1) (walshChar [0])) = 0 ∧
    sumBoolWin (fun _ => false) (-1) 3 (gowersCubeProd 1 0 1 (fun _ => 0) (walshChar [0])) = 8 := by
  decide

private example :
    cubeBernNum 1 0 1 (fun _ => 1) 1 3 (-1) 3 = 5 ∧
    cubeBernNum 1 2 1 (fun _ => 1) 1 3 0 4 = -1 := by
  have hstep : ∀ L k z f, k < L → sumCone k L z f =
      sumCone (k + 1) L (updateCoord z k false) f + sumCone (k + 1) L (updateCoord z k true) f := by
    intro L k z f hk; conv => lhs; unfold sumCone; simp [hk]
  have hbase : ∀ L z f, sumCone L L z f = f z := by
    intro L z f; unfold sumCone; simp
  have hmw : ∀ L k w, markovWtFrom 1 (3 - 1) 3 k L w =
      (if w k then (1 : Int) else 2) * (if k + 1 < L then markovWtFrom 1 (3 - 1) 3 (k + 1) L w else 1) := by
    intro L k w; exact markovWtFrom_bern_split 1 3 k L w
  constructor
  · unfold cubeBernNum
    rw [hstep 3 0 _ _ (by decide), hstep 3 1 _ _ (by decide), hstep 3 1 _ _ (by decide),
        hstep 3 2 _ _ (by decide), hstep 3 2 _ _ (by decide), hstep 3 2 _ _ (by decide), hstep 3 2 _ _ (by decide),
        hbase, hbase, hbase, hbase, hbase, hbase, hbase, hbase]
    simp only [hmw 3 0, hmw 3 1, hmw 3 2]
    decide
  · unfold cubeBernNum
    rw [hstep 4 0 _ _ (by decide),
        hstep 4 1 _ _ (by decide), hstep 4 1 _ _ (by decide),
        hstep 4 2 _ _ (by decide), hstep 4 2 _ _ (by decide), hstep 4 2 _ _ (by decide), hstep 4 2 _ _ (by decide),
        hstep 4 3 _ _ (by decide), hstep 4 3 _ _ (by decide), hstep 4 3 _ _ (by decide), hstep 4 3 _ _ (by decide),
        hstep 4 3 _ _ (by decide), hstep 4 3 _ _ (by decide), hstep 4 3 _ _ (by decide), hstep 4 3 _ _ (by decide),
        hbase, hbase, hbase, hbase, hbase, hbase, hbase, hbase,
        hbase, hbase, hbase, hbase, hbase, hbase, hbase, hbase]
    simp only [hmw 4 0, hmw 4 1, hmw 4 2, hmw 4 3]
    decide

end Ruliology.CellularAutomata.Rule30DynamicalGowersCubes
