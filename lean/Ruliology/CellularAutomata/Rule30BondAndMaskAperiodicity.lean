module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Non-nested `F_2`-mask Jen theorems, chiral horizontal bond windows, and driven-strip sharpness in Rule 30

Establishes unconditional all-period, all-transient nonperiodicity theorems for non-nested `F_2`
parity masks and horizontal `OR` / `00` / `01` / `10` bond windows in single-seed Rule 30, together
with driven width-4 strip constructions showing where local strip-rank arguments stop (built purely
over `Rule30Prize`):

## Headlines

1. `non_nested_f2_mask_jen`: any two endpoint-active `F_2`-linear spatial parity observables
   `spanParityDf a1 b1 tap1` and `spanParityDf a2 b2 tap2` spanning non-nested intervals
   `[a1, b1]` and `[a2, b2]` (`a1 <= b1`, `a2 <= b2`, `a1 < a2`, `b1 < b2`) are never both
   eventually periodic in single-seed Rule 30.
2. `convolutional_translates_and_joint_xorBond_uniqueness`: every shift-invariant endpoint-active
   `F_2` spatial filter has at most one eventually periodic spatial translate in `Z`; no two
   distinct horizontal XOR bonds `xorBondDf j` and `xorBondDf k` (`j != k`) are both eventually
   periodic; and no vertical column `cell . j` and horizontal `xorBondDf k` anywhere in `Z x Z`
   are both eventually periodic.
3. `three_or_and_void_bonds_aperiodic`: at every spatial site `x : Int`, at least one of the three
   adjacent horizontal `OR` bonds (`cell t (x + j) || cell t (x + j + 1)`, `j < 3`) and at least
   one of the three adjacent `00`-void bonds (`!cell t (x + j) && !cell t (x + j + 1)`, `j < 3`)
   is not eventually periodic.
4. `three_rising_sink_bonds_aperiodic`: at every spatial site `x : Int`, at least one of the three
   adjacent oriented `01` rising-edge bonds (`!cell t (x + j) && cell t (x + j + 1)`, `j < 3`) is
   not eventually periodic.
5. `four_falling_source_bonds_aperiodic_and_threshold_sharpness`: at every spatial site `x : Int`,
   at least one of the four adjacent oriented `10` falling-edge bonds
   (`cell t (x + j) && !cell t (x + j + 1)`, `j < 4`) is not eventually periodic; conversely, on
   **driven width-4 Rule 30 strips** (with free boundary inputs), three adjacent `10` bonds can
   remain strictly 5-periodic while all four columns are aperiodic, and the strictly nested `F_2`
   masks `{0, 3}` and `{1, 2}` can remain identically constant (`false`) while all four columns
   are aperiodic.

## How the proofs work

- **How two non-nested masks pin down the strip `[a1, b2]`.** When `a1 <= b1 < b2` and
  `a1 < a2 <= b2`, every tap of `spanParityDf a1 b1 tap1` other than `a1` lies strictly inside the
  open interval `(a1, b2)`, so the interior columns `(a1, b2)` together with the first parity
  stream recover the left boundary cell `cell t a1` by XOR cancellation; symmetrically, every tap
  of `spanParityDf a2 b2 tap2` other than `b2` lies in `(a1, b2)`, recovering `cell t b2`. Under
  eventually periodic mask traces, `(a1, b2)` therefore evolves deterministically, finite-state
  pigeonhole (`Rule30Jen.pigeonhole`) makes columns `a1` and `a1 + 1` eventually periodic, and
  `Rule30Jen.not_adjacent` yields a contradiction.
- **What the width-4 and width-5 pair-rank tables certify.** Comparing the width-`w` (`4` or `5`)
  strip `A t` at site `x` against its `P`-step translate `A (t + P)` under matching bond readings
  traces a walk in the `(2^w) x (2^w)` product graph. The kernel-checked rank tables assign each
  pair a rank in `0..255` that never increases (`r2 <= r1`). Once the rank reaches its minimum at
  some time `S >= T`, every equal-rank step preserves `pair01EqDf` (agreement of columns `x` and
  `x + 1` between `t` and `t + P`) and, when `pair01EqDf = false`, freezes both columns in time—
  making `cell . x` and `cell . (x + 1)` both periodic (period `P` or `1`) and contradicting
  `Rule30Jen.not_adjacent`.
- **Why `10` bonds require one more bond than `01` bonds on local strips.** Rule 30
  (`left xor (center || right)`) is not left-right symmetric: `left` enters linearly via `xor`,
  whereas `center = true` saturates `center || right = true` and masks `right`. When an oriented
  `01` bond (`!u && v`) is `true`, it pins `u = false` (`false || v = v`, unmasked), allowing a
  4-column strip rank table (`3` bonds) to lock columns `x, x + 1`; when a `10` bond (`u && !v`)
  is `true`, `u = true` shields eastern cells through `OR`, leaving a 5-step branching switcher
  (`0 -> 1 -> 2 -> 7 -> 0` vs `0 -> 1 -> 3 -> 4 -> 15 -> 0`) on driven width-4 strips that closes
  at width `5` (`4` bonds).

## Relation to the kit and scope

- Generalizes `Rule30Jen` (the two-singleton case `a1 = b1`, `a2 = b2`, reusing `pigeonhole`,
  `common_period`, and `not_adjacent`).
- Complements `Rule30MaskedJen.orCol_not_eventuallyPeriodic` (which proves a single `OR` bond is
  aperiodic under the hypothesis that its left column is eventually periodic) by dropping the
  column-periodicity hypothesis across a window of three `OR` (or `00`) bonds.
- Generalizes the rank-table method of `Rule30FourBondAperiodicity` (`R30-20261203-cf8462`, which
  proved four-bond aperiodicity for `11` bonds; `checkCertDf`, `localOKDf`, and `pair01EqDf`
  parameterize its `check`, `localOK`, and pair-agreement test over width `w` and observation `obs`)
  to `OR`, `00`, `01` (width 4, three bonds) and `10` (width 5, four bonds).
- The sharpness constructions in Headline 5 apply to **driven width-4 Rule 30 strips** with free
  boundary inputs (showing that purely 4-column strip arguments cannot reduce four `10` bonds to
  three or drop non-nestedness); in the single-seed pattern itself, both `Problem1` and whether
  three `10` bonds can all be eventually periodic remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BondAndMaskAperiodicity
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-! ### 1. Universal Non-Nested `F_2`-Linear Spatial Mask Jen Theorem (Headlines 1 & 2) -/

def interiorXorDf (a : Int) (tap : Int -> Bool) : Nat -> Nat -> Bool
  | 0, _ => false
  | n + 1, t =>
    let p := a + 1 + (n : Int)
    xor (interiorXorDf a tap n t) (if tap p then cell t p else false)

def spanParityDf (a b : Int) (tap : Int -> Bool) (t : Nat) : Bool :=
  if a = b then cell t a
  else xor (cell t a) (xor (interiorXorDf a tap (b - a - 1).toNat t) (cell t b))

def xorBondDf (j : Int) (t : Nat) : Bool := xor (cell t j) (cell t (j + 1))

theorem spanParityDf_singleton (a : Int) (tap : Int -> Bool) (t : Nat) :
    spanParityDf a a tap t = cell t a := by
  unfold spanParityDf; exact ite_eq_left rfl

theorem spanParityDf_xorBond (j : Int) (tap : Int -> Bool) (t : Nat) :
    spanParityDf j (j + 1) tap t = xorBondDf j t := by
  unfold spanParityDf xorBondDf
  have hne : j ≠ j + 1 := by omega
  rw [ite_eq_right hne, show (j + 1 - j - 1).toNat = 0 by omega]
  dsimp only [interiorXorDf]
  cases cell t j <;> cases cell t (j + 1) <;> rfl

private theorem interiorXorDf_congr (a : Int) (tap : Int -> Bool) :
    forall (n t1 t2 : Nat),
      (forall p : Int, a < p -> p ≤ a + (n : Int) -> cell t1 p = cell t2 p) ->
      interiorXorDf a tap n t1 = interiorXorDf a tap n t2
  | 0, _, _, _ => rfl
  | n + 1, t1, t2, h => by
    dsimp only [interiorXorDf]
    have ih := interiorXorDf_congr a tap n t1 t2 (fun p hp1 hp2 => h p hp1 (by omega))
    have hp := h (a + 1 + (n : Int)) (by omega) (by omega)
    rw [ih, hp]

private theorem xor_cancel_left_bool_df (x y : Bool) : xor x (xor x y) = y := by
  cases x <;> cases y <;> rfl

private theorem xor_cancel_right_bool_df (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

private theorem recover_left_endpoint_df {a b : Int} (_hab : a ≤ b) (tap : Int -> Bool) (t : Nat) :
    cell t a = (if a = b then spanParityDf a b tap t
      else xor (spanParityDf a b tap t) (xor (interiorXorDf a tap (b - a - 1).toNat t) (cell t b))) := by
  by_cases heq : a = b
  · rw [ite_eq_left heq]; subst heq; exact (spanParityDf_singleton a tap t).symm
  · rw [ite_eq_right heq]; unfold spanParityDf; rw [ite_eq_right heq]
    generalize cell t a = ca; generalize xor (interiorXorDf a tap (b - a - 1).toNat t) (cell t b) = rest
    cases ca <;> cases rest <;> rfl

private theorem recover_right_endpoint_df {a b : Int} (_hab : a ≤ b) (tap : Int -> Bool) (t : Nat) :
    cell t b = (if a = b then spanParityDf a b tap t
      else xor (xor (cell t a) (interiorXorDf a tap (b - a - 1).toNat t)) (spanParityDf a b tap t)) := by
  by_cases heq : a = b
  · rw [ite_eq_left heq]; subst heq; exact (spanParityDf_singleton a tap t).symm
  · rw [ite_eq_right heq]; unfold spanParityDf; rw [ite_eq_right heq]
    generalize cell t a = ca; generalize interiorXorDf a tap (b - a - 1).toNat t = mid; generalize cell t b = cb
    cases ca <;> cases mid <;> cases cb <;> rfl

private def openStripDf (a b : Int) (t : Nat) : List Bool :=
  (List.range (b - a - 1).toNat).map (fun (d : Nat) => cell t (a + 1 + (d : Int)))

private theorem openStripDf_length (a b : Int) (t : Nat) :
    (openStripDf a b t).length = (b - a - 1).toNat := by
  unfold openStripDf; rw [List.length_map, List.length_range]

private theorem cell_eq_of_openStripDf_eq {a b : Int} {t1 t2 : Nat}
    (hs : openStripDf a b t1 = openStripDf a b t2) :
    forall p : Int, a < p -> p < b -> cell t1 p = cell t2 p := by
  intro p hp1 hp2
  let d : Nat := (p - a - 1).toNat
  have hd_lt : d < (b - a - 1).toNat := by dsimp only [d]; omega
  have hp_eq : a + 1 + (d : Int) = p := by dsimp only [d]; omega
  have hget : ((List.range (b - a - 1).toNat).map (fun (k : Nat) => cell t1 (a + 1 + (k : Int))))[d]? =
      ((List.range (b - a - 1).toNat).map (fun (k : Nat) => cell t2 (a + 1 + (k : Int))))[d]? := by
    change (openStripDf a b t1)[d]? = (openStripDf a b t2)[d]?; rw [hs]
  have hmap_get : forall (f : Nat -> Bool) (n i : Nat), i < n -> ((List.range n).map f)[i]? = some (f i) := by
    intro f n; induction n with
    | zero => intro i hi; omega
    | succ n' ih =>
      intro i hi
      rw [List.range_succ, List.map_append]
      by_cases hlt : i < n'
      · rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hlt)]
        exact ih i hlt
      · have hieq : i = n' := by omega
        subst hieq
        rw [List.getElem?_append_right (by rw [List.length_map, List.length_range]; exact Nat.le_refl _)]
        rw [List.length_map, List.length_range, Nat.sub_self]; rfl
  rw [hmap_get _ _ d hd_lt, hmap_get _ _ d hd_lt, hp_eq] at hget
  injection hget

private theorem non_nested_strip_evolution_agree_df
    {a1 b1 a2 b2 : Int} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (ha : a1 < a2) (hb : b1 < b2)
    (tap1 tap2 : Int -> Bool) {t1 t2 : Nat}
    (hinit : openStripDf a1 b2 t1 = openStripDf a1 b2 t2)
    (hm1 : forall r : Nat, spanParityDf a1 b1 tap1 (t1 + r) = spanParityDf a1 b1 tap1 (t2 + r))
    (hm2 : forall r : Nat, spanParityDf a2 b2 tap2 (t1 + r) = spanParityDf a2 b2 tap2 (t2 + r)) :
    forall (r : Nat) (p : Int), a1 ≤ p -> p ≤ b2 -> cell (t1 + r) p = cell (t2 + r) p := by
  have hinter_all : forall r : Nat, forall p : Int, a1 < p -> p < b2 -> cell (t1 + r) p = cell (t2 + r) p := by
    intro r; induction r with
    | zero =>
      intro p hp1 hp2; simp only [Nat.add_zero]
      exact cell_eq_of_openStripDf_eq hinit p hp1 hp2
    | succ r' ih =>
      have ha1_eq : cell (t1 + r') a1 = cell (t2 + r') a1 := by
        rw [recover_left_endpoint_df h1 tap1 (t1 + r'), recover_left_endpoint_df h1 tap1 (t2 + r')]
        by_cases he1 : a1 = b1
        · rw [ite_eq_left he1, ite_eq_left he1, hm1 r']
        · rw [ite_eq_right he1, ite_eq_right he1, hm1 r']
          have hmid1 : interiorXorDf a1 tap1 (b1 - a1 - 1).toNat (t1 + r') =
              interiorXorDf a1 tap1 (b1 - a1 - 1).toNat (t2 + r') := by
            apply interiorXorDf_congr; intro q hq1 hq2; exact ih q hq1 (by omega)
          have hb1_eq : cell (t1 + r') b1 = cell (t2 + r') b1 := ih b1 (by omega) hb
          rw [hmid1, hb1_eq]
      have hb2_eq : cell (t1 + r') b2 = cell (t2 + r') b2 := by
        rw [recover_right_endpoint_df h2 tap2 (t1 + r'), recover_right_endpoint_df h2 tap2 (t2 + r')]
        by_cases he2 : a2 = b2
        · rw [ite_eq_left he2, ite_eq_left he2, hm2 r']
        · rw [ite_eq_right he2, ite_eq_right he2, hm2 r']
          have ha2_eq : cell (t1 + r') a2 = cell (t2 + r') a2 := ih a2 ha (by omega)
          have hmid2 : interiorXorDf a2 tap2 (b2 - a2 - 1).toNat (t1 + r') =
              interiorXorDf a2 tap2 (b2 - a2 - 1).toNat (t2 + r') := by
            apply interiorXorDf_congr; intro q hq1 hq2; exact ih q (by omega) (by omega)
          rw [ha2_eq, hmid2]
      have hfull_r : forall q : Int, a1 ≤ q -> q ≤ b2 -> cell (t1 + r') q = cell (t2 + r') q := by
        intro q hq1 hq2
        by_cases hqa : q = a1; · subst hqa; exact ha1_eq
        · by_cases hqb : q = b2; · subst hqb; exact hb2_eq
          · exact ih q (by omega) (by omega)
      intro p hp1 hp2
      rw [show t1 + (r' + 1) = (t1 + r') + 1 by omega, show t2 + (r' + 1) = (t2 + r') + 1 by omega]
      dsimp only [cell]
      rw [hfull_r (p - 1) (by omega) (by omega), hfull_r p (by omega) (by omega), hfull_r (p + 1) (by omega) (by omega)]
  intro r p hp1 hp2
  by_cases hpa : p = a1
  · subst hpa
    rw [recover_left_endpoint_df h1 tap1 (t1 + r), recover_left_endpoint_df h1 tap1 (t2 + r)]
    by_cases he1 : p = b1
    · rw [ite_eq_left he1, ite_eq_left he1, hm1 r]
    · rw [ite_eq_right he1, ite_eq_right he1, hm1 r]
      have hmid1 : interiorXorDf p tap1 (b1 - p - 1).toNat (t1 + r) =
          interiorXorDf p tap1 (b1 - p - 1).toNat (t2 + r) := by
        apply interiorXorDf_congr; intro q hq1 hq2; exact hinter_all r q hq1 (by omega)
      rw [hmid1, hinter_all r b1 (by omega) hb]
  · by_cases hpb : p = b2
    · subst hpb
      rw [recover_right_endpoint_df h2 tap2 (t1 + r), recover_right_endpoint_df h2 tap2 (t2 + r)]
      by_cases he2 : a2 = p
      · rw [ite_eq_left he2, ite_eq_left he2, hm2 r]
      · rw [ite_eq_right he2, ite_eq_right he2, hm2 r]
        have hmid2 : interiorXorDf a2 tap2 (p - a2 - 1).toNat (t1 + r) =
            interiorXorDf a2 tap2 (p - a2 - 1).toNat (t2 + r) := by
          apply interiorXorDf_congr; intro q hq1 hq2; exact hinter_all r q (by omega) (by omega)
        rw [hinter_all r a2 ha (by omega), hmid2]
    · exact hinter_all r p (by omega) (by omega)

/-- Universal non-nested `F_2`-linear spatial mask Jen theorem: any two endpoint-active `F_2`
parity masks spanning non-nested intervals `[a1, b1]` and `[a2, b2]` (`a1 <= b1`, `a2 <= b2`,
`a1 < a2`, `b1 < b2`) are never both eventually periodic in single-seed Rule 30
(`non_nested_f2_mask_jen`). -/
theorem non_nested_f2_mask_jen
    {a1 b1 a2 b2 : Int} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (ha : a1 < a2) (hb : b1 < b2)
    (tap1 tap2 : Int -> Bool) :
    ¬ (EventuallyPeriodic (spanParityDf a1 b1 tap1) ∧ EventuallyPeriodic (spanParityDf a2 b2 tap2)) := by
  rintro ⟨hep1, hep2⟩
  by_cases hadj : b2 = a1 + 1
  · have he1 : a1 = b1 := by omega
    have he2 : a2 = b2 := by omega
    subst he1 he2
    have hcol1 : EventuallyPeriodic (fun t => cell t a1) := by
      have hfun : (fun t => cell t a1) = spanParityDf a1 a1 tap1 := funext (fun t => (spanParityDf_singleton a1 tap1 t).symm)
      rwa [hfun]
    have hcol2 : EventuallyPeriodic (fun t => cell t (a1 + 1)) := by
      rw [← hadj]
      have hfun : (fun t => cell t a2) = spanParityDf a2 a2 tap2 := funext (fun t => (spanParityDf_singleton a2 tap2 t).symm)
      rwa [hfun]
    exact not_adjacent a1 hcol1 hcol2
  · obtain ⟨T, P, hP, hp1, hp2⟩ := common_period hep1 hep2
    let w : Nat := (b2 - a1 - 1).toNat
    obtain ⟨m, n, hmn, _, hstrip⟩ := pigeonhole w (fun m => openStripDf a1 b2 (T + m * P))
      (fun m => openStripDf_length a1 b2 (T + m * P))
    have hm1_shift : forall r : Nat, spanParityDf a1 b1 tap1 (T + m * P + r) = spanParityDf a1 b1 tap1 (T + n * P + r) := by
      intro r
      have hmul := periodic_mul (f := spanParityDf a1 b1 tap1) hp1 (n - m) (T + m * P + r) (by omega)
      have hidx : T + m * P + r + (n - m) * P = T + n * P + r := by
        rw [Nat.sub_mul]; have : m * P ≤ n * P := Nat.mul_le_mul_right P (by omega); omega
      rw [hidx] at hmul; exact hmul.symm
    have hm2_shift : forall r : Nat, spanParityDf a2 b2 tap2 (T + m * P + r) = spanParityDf a2 b2 tap2 (T + n * P + r) := by
      intro r
      have hmul := periodic_mul (f := spanParityDf a2 b2 tap2) hp2 (n - m) (T + m * P + r) (by omega)
      have hidx : T + m * P + r + (n - m) * P = T + n * P + r := by
        rw [Nat.sub_mul]; have : m * P ≤ n * P := Nat.mul_le_mul_right P (by omega); omega
      rw [hidx] at hmul; exact hmul.symm
    have hall := non_nested_strip_evolution_agree_df h1 h2 ha hb tap1 tap2 hstrip hm1_shift hm2_shift
    let Q : Nat := (n - m) * P
    have hQ : 0 < Q := Nat.mul_pos (by omega) hP
    have hper_col : forall p : Int, a1 ≤ p -> p ≤ b2 -> EventuallyPeriodic (fun t => cell t p) := by
      intro p hpL hpR
      refine ⟨T + m * P, Q, hQ, fun t ht => ?_⟩
      have keq := hall (t - (T + m * P)) p hpL hpR
      have ht1 : T + m * P + (t - (T + m * P)) = t := by omega
      have ht2 : T + n * P + (t - (T + m * P)) = t + Q := by
        dsimp only [Q]; rw [Nat.sub_mul]; have : m * P ≤ n * P := Nat.mul_le_mul_right P (by omega); omega
      rw [ht1, ht2] at keq; exact keq.symm
    exact not_adjacent a1 (hper_col a1 (Int.le_refl _) (by omega)) (hper_col (a1 + 1) (by omega) (by omega))

/-- Universal convolutional translates & joint column + horizontal `xorBond` uniqueness across
all of `Z`: at most one spatial translate of any finite endpoint-active `F_2` filter is
eventually periodic, no two distinct horizontal `xorBond` streams are both eventually periodic,
and no vertical column `cell . j` and horizontal `xorBond k` anywhere in `Z x Z` are both
eventually periodic (`convolutional_translates_and_joint_xorBond_uniqueness`). -/
theorem convolutional_translates_and_joint_xorBond_uniqueness :
    (forall (w : Nat) (tap : Int -> Bool) (j k : Int), j ≠ k ->
      ¬ (EventuallyPeriodic (spanParityDf j (j + (w : Int)) (fun p => tap (p - j))) ∧
         EventuallyPeriodic (spanParityDf k (k + (w : Int)) (fun p => tap (p - k))))) ∧
    (forall j k : Int, j ≠ k -> ¬ (EventuallyPeriodic (xorBondDf j) ∧ EventuallyPeriodic (xorBondDf k))) ∧
    (forall j k : Int, ¬ (EventuallyPeriodic (fun t => cell t j) ∧ EventuallyPeriodic (xorBondDf k))) := by
  have hconv : forall (w : Nat) (tap : Int -> Bool) (j k : Int), j ≠ k ->
      ¬ (EventuallyPeriodic (spanParityDf j (j + (w : Int)) (fun p => tap (p - j))) ∧
         EventuallyPeriodic (spanParityDf k (k + (w : Int)) (fun p => tap (p - k)))) := by
    intro w tap j k hjk ⟨hj, hk⟩
    by_cases hlt : j < k
    · exact non_nested_f2_mask_jen (by omega) (by omega) hlt (by omega) _ _ ⟨hj, hk⟩
    · have hgt : k < j := by omega
      exact non_nested_f2_mask_jen (by omega) (by omega) hgt (by omega) _ _ ⟨hk, hj⟩
  have hxor_ne : forall j k : Int, j ≠ k -> ¬ (EventuallyPeriodic (xorBondDf j) ∧ EventuallyPeriodic (xorBondDf k)) := by
    intro j k hjk ⟨hj, hk⟩
    have heq : forall x : Int, xorBondDf x = spanParityDf x (x + ((1 : Nat) : Int)) (fun _ => false) := by
      intro x; funext t; exact (spanParityDf_xorBond x (fun _ => false) t).symm
    rw [heq j] at hj; rw [heq k] at hk
    exact hconv 1 (fun _ => false) j k hjk ⟨hj, hk⟩
  refine ⟨hconv, hxor_ne, fun j k ⟨hcol, hxb⟩ => ?_⟩
  by_cases hj_le_km1 : j < k
  · have h1 : (fun t => cell t j) = spanParityDf j j (fun _ => false) := funext (fun t => (spanParityDf_singleton j _ t).symm)
    have h2 : xorBondDf k = spanParityDf k (k + 1) (fun _ => false) := funext (fun t => (spanParityDf_xorBond k _ t).symm)
    rw [h1] at hcol; rw [h2] at hxb
    exact non_nested_f2_mask_jen (Int.le_refl j) (by omega) hj_le_km1 (by omega) _ _ ⟨hcol, hxb⟩
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨T, P, hP, hp0, hpB⟩ := common_period hcol hxb
      have hp1 : EventuallyPeriodic (fun t => cell t (j + 1)) := by
        refine ⟨T, P, hP, fun t ht => ?_⟩
        have h1 : cell (t + P) (j + 1) = xor (cell (t + P) j) (xorBondDf j (t + P)) := by
          unfold xorBondDf; exact (xor_cancel_left_bool_df _ _).symm
        have h2 : cell t (j + 1) = xor (cell t j) (xorBondDf j t) := by
          unfold xorBondDf; exact (xor_cancel_left_bool_df _ _).symm
        dsimp only; rw [h1, h2, hp0 t ht, hpB t ht]
      exact not_adjacent j hcol hp1
    · by_cases hj_eq_kp1 : j = k + 1
      · subst hj_eq_kp1
        obtain ⟨T, P, hP, hp1, hpB⟩ := common_period hcol hxb
        have hp0 : EventuallyPeriodic (fun t => cell t k) := by
          refine ⟨T, P, hP, fun t ht => ?_⟩
          have h1 : cell (t + P) k = xor (xorBondDf k (t + P)) (cell (t + P) (k + 1)) := by
            unfold xorBondDf; exact (xor_cancel_right_bool_df _ _).symm
          have h2 : cell t k = xor (xorBondDf k t) (cell t (k + 1)) := by
            unfold xorBondDf; exact (xor_cancel_right_bool_df _ _).symm
          dsimp only; rw [h1, h2, hp1 t ht, hpB t ht]
        exact not_adjacent k hp0 hcol
      · have hgt : k + 1 < j := by omega
        have h1 : xorBondDf k = spanParityDf k (k + 1) (fun _ => false) := funext (fun t => (spanParityDf_xorBond k _ t).symm)
        have h2 : (fun t => cell t j) = spanParityDf j j (fun _ => false) := funext (fun t => (spanParityDf_singleton j _ t).symm)
        rw [h1] at hxb; rw [h2] at hcol
        exact non_nested_f2_mask_jen (by omega) (Int.le_refl j) (by omega) hgt _ _ ⟨hxb, hcol⟩

/-! ### 2. Generic Product-Automaton Rank-Descent Engine & Chiral Horizontal Bond Thresholds (Headlines 3, 4, & 5) -/

def orBondDf (x : Int) (t : Nat) : Bool := cell t x || cell t (x + 1)
def voidBondDf (x : Int) (t : Nat) : Bool := !cell t x && !cell t (x + 1)
def sinkBondDf (x : Int) (t : Nat) : Bool := !cell t x && cell t (x + 1)
def sourceBondDf (x : Int) (t : Nat) : Bool := cell t x && !cell t (x + 1)

def shiftWDf (w a : Nat) (l r : Bool) : Nat :=
  let full := (if l then 1 else 0) + 2 * a + (if r then 1 <<< (w + 1) else 0)
  (List.range w).foldl (fun acc i =>
    let bl := full.testBit i
    let bc := full.testBit (i + 1)
    let br := full.testBit (i + 2)
    if xor bl (bc || br) then acc ||| (1 <<< i) else acc) 0

def obsOr3Df (a : Nat) : Nat := (a ||| (a >>> 1)) % 8
def obsSink3Df (a : Nat) : Nat := ((15 - a) &&& (a >>> 1)) % 8
def obsSource4Df (a : Nat) : Nat := (a &&& (31 - (a >>> 1))) % 16

def rkOr3DataDf : Nat := 4308421506550395038545209558181560866069206285735742744974170424762671288008761804599305322837703010409665164309460976267107555347454426241923397520325992392852605431092034832570952580262547847590342607584156123844263293278516357384190108453740805112242013747739111548877111115845169960621399383286490359630984491172677196433743927347261930488489407222725364802026612274481652164811221496423092829670395721712192577313772774237987454219593902190860339433641605740108162749551809632600619362064897558027433151251501603430749851349986782041952744919652777360096003801129472682428188863207386259917785782641403870838818
def rkSink3DataDf : Nat := 2524766099321172445505217585838856120675259925125062342808266227936837655073076790742549028171471392624087092829763710568143583877853262713018553341748425242417313197035911466816583053257953791799053408673388783117199077398675936269451154885747244277960194511822988523269163328208779916936781970387645807341550651274456958568865008976025354813083642879631687010131066456206630511279068866960849464172052948935863285526220926854380143774077480197128713116446432289065402397289031105919303585853263416772516194196534582515183225218694639942657054806500080952474754769022187101255318226411525305794842422230167408610068
def rkSource4DataDf : Nat := 444048477791905455905436231688360040513876991624520521595886107185813773352876246388982322089426182666959664522985114771752336361755839791889489428602815662848552289775933770426304050372070053535873753255372898290694032146348074638069058154084380347365147852494356539401708996512469874929585703617407349242925285814194734248571401851468279619698584079936232177069284174835067976505363621360257030913486263193262899932739234976816884686600874797890500043199359762978522764821043135769713817591296725125660342715662321604561200104006738598104313271633294011842532266544913230175782870650975383064688415039360478017529494795497399438089952399385906866486129782676364770464539746722511275315537654598060012554188425158383589538868661810578835146326231915504397660295195193137400059860798183793199235388717724146839396427716150009256753322512111310768166997704007711887950895340760361819195178631090984347968805014691540481977950453230672445779460750926876923239707222662260998691292033921698486566847237824795885290237305706760893859000575604288196301000339370048565953336586583691350691974480026840164678049999325149720668083684707406311259769101478313186850883573938537085173906556194779413272167325639941420182325531341348141835656462858621690287766792568774744897623350262434506316192282712549496588843359659909876734054420609244728646114834254974682391700683261064753429470506902315546809523781685481403881178607516925766920910004478437141310657700746498817990639285088984028678521371898299651696181060580956021487745678901023758048542356878648860254585887429821848246448436409678303574813501358452635588721980208895034670121910354154239753943109792477018921876165989242047200612874366304135737721677611389205378881086949464556783942876545415345506644608915912954962333478758662738287340243527019038227270870867060518199151549970663606330960953373876198831878716599480344136996608658512187133265846180991167085164188566753163689365571280007137484465019813006989882018606919863149970391881225843671679517720010855898336724110729116434840079180443421621499653019903052354452749294608371277541562234205015813066732334063492163371264459419974688288612731431791779036197802616943059288358346467846651095882097646498281950322259453114546642588860385368148273431538835920908789523619108260959155402737452901735306026970726529566666333846956011947529162666372668960124226196561856182667218974386491806203857376495260032066473848239992371459275738132879522361716685469122664

def getRkDf (dat N a b : Nat) : Nat := (dat >>> (8 * (a + N * b))) % 256
def pair01EqDf (a b : Nat) : Bool := (a.testBit 0 == b.testBit 0) && (a.testBit 1 == b.testBit 1)

def localOKDf (dat N a b c d : Nat) : Bool :=
  let r1 := getRkDf dat N a b
  let r2 := getRkDf dat N c d
  decide (r2 ≤ r1) &&
    (!(r2 == r1) ||
      ((pair01EqDf a b == pair01EqDf c d) &&
        (pair01EqDf a b || ((a.testBit 0 == c.testBit 0) && (a.testBit 1 == c.testBit 1)))))

def ctrlsDf : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

def checkCertDf (w : Nat) (obs : Nat -> Nat) (dat : Nat) : Bool :=
  let N := 2 ^ w
  (List.range N).all fun a => (List.range N).all fun b =>
    !(obs a == obs b) || ctrlsDf.all fun lr => ctrlsDf.all fun LR =>
      let c := shiftWDf w a lr.1 lr.2
      let d := shiftWDf w b LR.1 LR.2
      !(obs c == obs d) || localOKDf dat N a b c d

theorem cert_or3_ok_df : checkCertDf 4 obsOr3Df rkOr3DataDf = true := by decide +kernel
theorem cert_sink3_ok_df : checkCertDf 4 obsSink3Df rkSink3DataDf = true := by decide +kernel
theorem cert_source4_ok_df : checkCertDf 5 obsSource4Df rkSource4DataDf = true := by decide +kernel

private theorem stabilize_of_nonincreasing_df :
    forall (B : Nat) (r : Nat -> Nat) (T : Nat),
      r T ≤ B -> (forall t : Nat, T ≤ t -> r (t + 1) ≤ r t) ->
      exists S : Nat, T ≤ S ∧ forall t : Nat, S ≤ t -> r t = r S
  | 0, r, T, hB, hmono => by
    have hall : forall d : Nat, r (T + d) = 0 := by
      intro d; induction d with
      | zero => rw [Nat.add_zero]; omega
      | succ d' ih =>
        have hm := hmono (T + d') (by omega)
        rw [show T + (d' + 1) = (T + d') + 1 by omega]; omega
    refine ⟨T, Nat.le_refl T, fun t ht => ?_⟩
    have h1 := hall (t - T); rw [show T + (t - T) = t by omega] at h1
    have h0 := hall 0; rw [Nat.add_zero] at h0; omega
  | B' + 1, r, T, _hB, hmono => by
    by_cases hdrop : exists T1 : Nat, T ≤ T1 ∧ r T1 ≤ B'
    · obtain ⟨T1, hTT1, hle⟩ := hdrop
      obtain ⟨S, hT1S, hstab⟩ := stabilize_of_nonincreasing_df B' r T1 hle (fun t ht => hmono t (by omega))
      exact ⟨S, by omega, hstab⟩
    · refine ⟨T, Nat.le_refl T, fun t ht => ?_⟩
      have hle_all : forall d : Nat, r (T + d) ≤ r T := by
        intro d; induction d with
        | zero => rw [Nat.add_zero]; exact Nat.le_refl _
        | succ d' ih =>
          have hm := hmono (T + d') (by omega)
          rw [show T + (d' + 1) = (T + d') + 1 by omega]; omega
      have hlt_t := hle_all (t - T); rw [show T + (t - T) = t by omega] at hlt_t
      have hgt_t : ¬ (r t ≤ B') := fun h => hdrop ⟨t, ht, h⟩
      have hgt_T : ¬ (r T ≤ B') := fun h => hdrop ⟨T, Nat.le_refl T, h⟩
      omega

private theorem localOK_of_checkCert_df {w : Nat} {obs : Nat -> Nat} {dat : Nat}
    (hcert : checkCertDf w obs dat = true) {a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (l r L R : Bool) (h1 : obs a = obs b) (h2 : obs (shiftWDf w a l r) = obs (shiftWDf w b L R)) :
    localOKDf dat (2 ^ w) a b (shiftWDf w a l r) (shiftWDf w b L R) = true := by
  have hA := List.all_eq_true.1 hcert a (List.mem_range.2 ha)
  have hB := List.all_eq_true.1 hA b (List.mem_range.2 hb)
  dsimp only at hB
  have hnot1 : (!(obs a == obs b)) = false := by rw [h1, beq_self_eq_true]; rfl
  rw [hnot1, Bool.false_or] at hB
  have hmem : forall u v : Bool, (u, v) ∈ ctrlsDf := by intro u v; cases u <;> cases v <;> decide
  have hlr := List.all_eq_true.1 hB (l, r) (hmem l r)
  have hLR := List.all_eq_true.1 hlr (L, R) (hmem L R)
  dsimp only at hLR
  have hnot2 : (!(obs (shiftWDf w a l r) == obs (shiftWDf w b L R))) = false := by rw [h2, beq_self_eq_true]; rfl
  rw [hnot2, Bool.false_or] at hLR; exact hLR

private theorem rank_descent_forces_pair01_periodic_df {w : Nat} {obs : Nat -> Nat} {dat : Nat}
    (hcert : checkCertDf w obs dat = true) {A : Nat -> Nat} {T P : Nat} (_hP : 0 < P)
    (hAlt : forall t : Nat, A t < 2 ^ w)
    (hstep : forall t : Nat, exists l r : Bool, A (t + 1) = shiftWDf w (A t) l r)
    (hobs : forall t : Nat, T ≤ t -> obs (A t) = obs (A (t + P))) :
    exists S : Nat, T ≤ S ∧
      ((forall t : Nat, S ≤ t -> (A (t + P)).testBit 0 = (A t).testBit 0 ∧ (A (t + P)).testBit 1 = (A t).testBit 1) ∨
       (forall t : Nat, S ≤ t -> (A (t + 1)).testBit 0 = (A t).testBit 0 ∧ (A (t + 1)).testBit 1 = (A t).testBit 1)) := by
  let rk : Nat -> Nat := fun t => getRkDf dat (2 ^ w) (A t) (A (t + P))
  have hok_step : forall t : Nat, T ≤ t -> localOKDf dat (2 ^ w) (A t) (A (t + P)) (A (t + 1)) (A (t + P + 1)) = true := by
    intro t ht
    obtain ⟨l, r, h1⟩ := hstep t
    obtain ⟨L, R, h2⟩ := hstep (t + P)
    have hobs2 : obs (shiftWDf w (A t) l r) = obs (shiftWDf w (A (t + P)) L R) := by
      rw [← h1, ← h2, show t + P + 1 = (t + 1) + P by omega]; exact hobs (t + 1) (by omega)
    have hloc := localOK_of_checkCert_df hcert (hAlt t) (hAlt (t + P)) l r L R (hobs t ht) hobs2
    rwa [← h1, ← h2] at hloc
  have hmono : forall t : Nat, T ≤ t -> rk (t + 1) ≤ rk t := by
    intro t ht
    have hloc := hok_step t ht
    unfold localOKDf at hloc; simp only [Bool.and_eq_true] at hloc
    have hdec := of_decide_eq_true hloc.1
    dsimp only [rk]; rwa [show (t + 1) + P = t + P + 1 by omega]
  obtain ⟨S, hTS, hstab⟩ := stabilize_of_nonincreasing_df (rk T) rk T (Nat.le_refl _) hmono
  let m : Nat -> Bool := fun t => pair01EqDf (A t) (A (t + P))
  have hret : forall t : Nat, S ≤ t -> m t = m (t + 1) ∧
      (m t = false -> (A t).testBit 0 = (A (t + 1)).testBit 0 ∧ (A t).testBit 1 = (A (t + 1)).testBit 1) := by
    intro t ht
    have hloc := hok_step t (by omega)
    have hrk_eq : getRkDf dat (2 ^ w) (A (t + 1)) (A (t + P + 1)) = getRkDf dat (2 ^ w) (A t) (A (t + P)) := by
      rw [show t + P + 1 = (t + 1) + P by omega]
      exact (hstab (t + 1) (by omega)).trans (hstab t ht).symm
    unfold localOKDf at hloc; dsimp only at hloc
    rw [hrk_eq, beq_self_eq_true] at hloc
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hloc
    have hm_eq : m t = m (t + 1) := by dsimp only [m]; rw [show (t + 1) + P = t + P + 1 by omega]; exact hloc.2.1
    refine ⟨hm_eq, fun hmf => ?_⟩
    have h22 := hloc.2.2; change (m t || _) = true at h22
    rw [hmf, Bool.false_or] at h22
    simp only [Bool.and_eq_true, beq_iff_eq] at h22; exact h22
  have hm_const : forall d : Nat, m (S + d) = m S := by
    intro d; induction d with
    | zero => rw [Nat.add_zero]
    | succ d' ih => rw [show S + (d' + 1) = (S + d') + 1 by omega, ← (hret (S + d') (by omega)).1, ih]
  refine ⟨S, hTS, ?_⟩
  cases hmS : m S with
  | true =>
    apply Or.inl; intro t ht
    have hmt : m t = true := by
      have hc := hm_const (t - S); rw [show S + (t - S) = t by omega, hmS] at hc; exact hc
    dsimp only [m, pair01EqDf] at hmt; simp only [Bool.and_eq_true, beq_iff_eq] at hmt
    exact ⟨hmt.1.symm, hmt.2.symm⟩
  | false =>
    apply Or.inr; intro t ht
    have hmt : m t = false := by
      have hc := hm_const (t - S); rw [show S + (t - S) = t by omega, hmS] at hc; exact hc
    have hr := (hret t ht).2 hmt
    exact ⟨hr.1.symm, hr.2.symm⟩

private def packRow4Df (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

private def row4Df (x : Int) (t : Nat) : Nat :=
  packRow4Df (cell t x) (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3))

private theorem row4Df_props (x : Int) (t : Nat) :
    row4Df x t < 16 ∧ (row4Df x t).testBit 0 = cell t x ∧ (row4Df x t).testBit 1 = cell t (x + 1) ∧
    row4Df x (t + 1) = shiftWDf 4 (row4Df x t) (cell t (x - 1)) (cell t (x + 4)) := by
  have hlt : row4Df x t < 16 :=
    (by decide : forall b0 b1 b2 b3 : Bool, packRow4Df b0 b1 b2 b3 < 16) _ _ _ _
  have hb0 : (row4Df x t).testBit 0 = cell t x :=
    (by decide : forall b0 b1 b2 b3 : Bool, (packRow4Df b0 b1 b2 b3).testBit 0 = b0) _ _ _ _
  have hb1 : (row4Df x t).testBit 1 = cell t (x + 1) :=
    (by decide : forall b0 b1 b2 b3 : Bool, (packRow4Df b0 b1 b2 b3).testBit 1 = b1) _ _ _ _
  refine ⟨hlt, hb0, hb1, ?_⟩
  unfold row4Df
  have c0 : cell (t + 1) x = rule (cell t (x - 1)) (cell t x) (cell t (x + 1)) := rfl
  have c1 : cell (t + 1) (x + 1) = rule (cell t x) (cell t (x + 1)) (cell t (x + 2)) := by
    change rule (cell t (x + 1 - 1)) (cell t (x + 1)) (cell t (x + 1 + 1)) = _
    rw [show x + 1 - 1 = x by omega, show x + 1 + 1 = x + 2 by omega]
  have c2 : cell (t + 1) (x + 2) = rule (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) := by
    change rule (cell t (x + 2 - 1)) (cell t (x + 2)) (cell t (x + 2 + 1)) = _
    rw [show x + 2 - 1 = x + 1 by omega, show x + 2 + 1 = x + 3 by omega]
  have c3 : cell (t + 1) (x + 3) = rule (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4)) := by
    change rule (cell t (x + 3 - 1)) (cell t (x + 3)) (cell t (x + 3 + 1)) = _
    rw [show x + 3 - 1 = x + 2 by omega, show x + 3 + 1 = x + 4 by omega]
  rw [c0, c1, c2, c3]
  exact (by decide : forall bm1 b0 b1 b2 b3 b4 : Bool,
    packRow4Df (rule bm1 b0 b1) (rule b0 b1 b2) (rule b1 b2 b3) (rule b2 b3 b4) =
    shiftWDf 4 (packRow4Df b0 b1 b2 b3) bm1 b4) _ _ _ _ _ _

private def packRow5Df (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)

private def row5Df (x : Int) (t : Nat) : Nat :=
  packRow5Df (cell t x) (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4))

private theorem row5Df_props (x : Int) (t : Nat) :
    row5Df x t < 32 ∧ (row5Df x t).testBit 0 = cell t x ∧ (row5Df x t).testBit 1 = cell t (x + 1) ∧
    row5Df x (t + 1) = shiftWDf 5 (row5Df x t) (cell t (x - 1)) (cell t (x + 5)) := by
  have hlt : row5Df x t < 32 :=
    (by decide : forall b0 b1 b2 b3 b4 : Bool, packRow5Df b0 b1 b2 b3 b4 < 32) _ _ _ _ _
  have hb0 : (row5Df x t).testBit 0 = cell t x :=
    (by decide : forall b0 b1 b2 b3 b4 : Bool, (packRow5Df b0 b1 b2 b3 b4).testBit 0 = b0) _ _ _ _ _
  have hb1 : (row5Df x t).testBit 1 = cell t (x + 1) :=
    (by decide : forall b0 b1 b2 b3 b4 : Bool, (packRow5Df b0 b1 b2 b3 b4).testBit 1 = b1) _ _ _ _ _
  refine ⟨hlt, hb0, hb1, ?_⟩
  unfold row5Df
  have c0 : cell (t + 1) x = rule (cell t (x - 1)) (cell t x) (cell t (x + 1)) := rfl
  have c1 : cell (t + 1) (x + 1) = rule (cell t x) (cell t (x + 1)) (cell t (x + 2)) := by
    change rule (cell t (x + 1 - 1)) (cell t (x + 1)) (cell t (x + 1 + 1)) = _
    rw [show x + 1 - 1 = x by omega, show x + 1 + 1 = x + 2 by omega]
  have c2 : cell (t + 1) (x + 2) = rule (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) := by
    change rule (cell t (x + 2 - 1)) (cell t (x + 2)) (cell t (x + 2 + 1)) = _
    rw [show x + 2 - 1 = x + 1 by omega, show x + 2 + 1 = x + 3 by omega]
  have c3 : cell (t + 1) (x + 3) = rule (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4)) := by
    change rule (cell t (x + 3 - 1)) (cell t (x + 3)) (cell t (x + 3 + 1)) = _
    rw [show x + 3 - 1 = x + 2 by omega, show x + 3 + 1 = x + 4 by omega]
  have c4 : cell (t + 1) (x + 4) = rule (cell t (x + 3)) (cell t (x + 4)) (cell t (x + 5)) := by
    change rule (cell t (x + 4 - 1)) (cell t (x + 4)) (cell t (x + 4 + 1)) = _
    rw [show x + 4 - 1 = x + 3 by omega, show x + 4 + 1 = x + 5 by omega]
  rw [c0, c1, c2, c3, c4]
  exact (by decide : forall bm1 b0 b1 b2 b3 b4 b5 : Bool,
    packRow5Df (rule bm1 b0 b1) (rule b0 b1 b2) (rule b1 b2 b3) (rule b2 b3 b4) (rule b3 b4 b5) =
    shiftWDf 5 (packRow5Df b0 b1 b2 b3 b4) bm1 b5) _ _ _ _ _ _ _

private theorem common_period3_df {f0 f1 f2 : Nat -> Bool}
    (h0 : EventuallyPeriodic f0) (h1 : EventuallyPeriodic f1) (h2 : EventuallyPeriodic f2) :
    exists T P : Nat, 0 < P ∧
      (forall t : Nat, T ≤ t -> f0 (t + P) = f0 t) ∧
      (forall t : Nat, T ≤ t -> f1 (t + P) = f1 t) ∧
      (forall t : Nat, T ≤ t -> f2 (t + P) = f2 t) := by
  obtain ⟨Ta, Pa, hPa, hp0, hp1⟩ := common_period h0 h1
  obtain ⟨Tb, Pb, hPb, _, hp2⟩ := common_period h0 h2
  refine ⟨max Ta Tb, Pa * Pb, Nat.mul_pos hPa hPb, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Nat.mul_comm Pa Pb]; exact periodic_mul hp0 Pb t (by omega)
  · rw [Nat.mul_comm Pa Pb]; exact periodic_mul hp1 Pb t (by omega)
  · exact periodic_mul hp2 Pa t (by omega)

private theorem common_period4_df {f0 f1 f2 f3 : Nat -> Bool}
    (h0 : EventuallyPeriodic f0) (h1 : EventuallyPeriodic f1) (h2 : EventuallyPeriodic f2) (h3 : EventuallyPeriodic f3) :
    exists T P : Nat, 0 < P ∧
      (forall t : Nat, T ≤ t -> f0 (t + P) = f0 t) ∧
      (forall t : Nat, T ≤ t -> f1 (t + P) = f1 t) ∧
      (forall t : Nat, T ≤ t -> f2 (t + P) = f2 t) ∧
      (forall t : Nat, T ≤ t -> f3 (t + P) = f3 t) := by
  obtain ⟨Ta, Pa, hPa, hp0, hp1, hp2⟩ := common_period3_df h0 h1 h2
  obtain ⟨Tb, Pb, hPb, _, hp3⟩ := common_period h0 h3
  refine ⟨max Ta Tb, Pa * Pb, Nat.mul_pos hPa hPb, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Nat.mul_comm Pa Pb]; exact periodic_mul hp0 Pb t (by omega)
  · rw [Nat.mul_comm Pa Pb]; exact periodic_mul hp1 Pb t (by omega)
  · rw [Nat.mul_comm Pa Pb]; exact periodic_mul hp2 Pb t (by omega)
  · exact periodic_mul hp3 Pa t (by omega)

/-- Unconditional `3`-bond horizontal aperiodicity for `OR` gates and `00`-void bonds: at every
spatial site `x : Int` in single-seed Rule 30, at least one of the three adjacent `OR`-gate
streams `orBondDf x .. orBondDf (x + 2)` and at least one of the three adjacent `00`-void bond
streams `voidBondDf x .. voidBondDf (x + 2)` is not eventually periodic
(`three_or_and_void_bonds_aperiodic`). -/
theorem three_or_and_void_bonds_aperiodic (x : Int) :
    (exists j : Nat, j < 3 ∧ ¬ EventuallyPeriodic (orBondDf (x + (j : Int)))) ∧
    (exists j : Nat, j < 3 ∧ ¬ EventuallyPeriodic (voidBondDf (x + (j : Int)))) := by
  have hor3 : exists j : Nat, j < 3 ∧ ¬ EventuallyPeriodic (orBondDf (x + (j : Int))) := by
    apply Classical.byContradiction; intro hnone
    have hall : forall j : Nat, j < 3 -> EventuallyPeriodic (orBondDf (x + (j : Int))) := by
      intro j hj; apply Classical.byContradiction; intro hnp; exact hnone ⟨j, hj, hnp⟩
    have h0 := hall 0 (by decide); rw [show x + ((0 : Nat) : Int) = x by omega] at h0
    have h1 := hall 1 (by decide); rw [show x + ((1 : Nat) : Int) = x + 1 by omega] at h1
    have h2 := hall 2 (by decide); rw [show x + ((2 : Nat) : Int) = x + 2 by omega] at h2
    obtain ⟨T, P, hP, hp0, hp1, hp2⟩ := common_period3_df h0 h1 h2
    have hobs_eq : forall t : Nat, obsOr3Df (row4Df x t) =
        (if orBondDf x t then 1 else 0) + (if orBondDf (x + 1) t then 2 else 0) + (if orBondDf (x + 2) t then 4 else 0) := by
      intro t; unfold row4Df orBondDf
      rw [show x + 1 + 1 = x + 2 by omega, show x + 2 + 1 = x + 3 by omega]
      exact (by decide : forall b0 b1 b2 b3 : Bool, obsOr3Df (packRow4Df b0 b1 b2 b3) =
        (if (b0 || b1) then 1 else 0) + (if (b1 || b2) then 2 else 0) + (if (b2 || b3) then 4 else 0)) _ _ _ _
    have hobs_per : forall t : Nat, T ≤ t -> obsOr3Df (row4Df x t) = obsOr3Df (row4Df x (t + P)) := by
      intro t ht; rw [hobs_eq t, hobs_eq (t + P), hp0 t ht, hp1 t ht, hp2 t ht]
    obtain ⟨S, _, hpair⟩ := rank_descent_forces_pair01_periodic_df cert_or3_ok_df hP
      (fun t => (row4Df_props x t).1) (fun t => ⟨_, _, (row4Df_props x t).2.2.2⟩) hobs_per
    rcases hpair with hpP | hp1_const
    · refine not_adjacent x ⟨S, P, hP, fun t ht => ?_⟩ ⟨S, P, hP, fun t ht => ?_⟩
      · have h := (hpP t ht).1; rwa [(row4Df_props x (t + P)).2.1, (row4Df_props x t).2.1] at h
      · have h := (hpP t ht).2; rwa [(row4Df_props x (t + P)).2.2.1, (row4Df_props x t).2.2.1] at h
    · refine not_adjacent x ⟨S, 1, by decide, fun t ht => ?_⟩ ⟨S, 1, by decide, fun t ht => ?_⟩
      · have h := (hp1_const t ht).1; rwa [(row4Df_props x (t + 1)).2.1, (row4Df_props x t).2.1] at h
      · have h := (hp1_const t ht).2; rwa [(row4Df_props x (t + 1)).2.2.1, (row4Df_props x t).2.2.1] at h
  refine ⟨hor3, ?_⟩
  obtain ⟨j, hj, hnot_or⟩ := hor3
  refine ⟨j, hj, fun ⟨Tv, Pv, hPv, hpv⟩ => hnot_or ⟨Tv, Pv, hPv, fun t ht => ?_⟩⟩
  have hdm : forall s : Nat, orBondDf (x + (j : Int)) s = !(voidBondDf (x + (j : Int)) s) := by
    intro s; unfold orBondDf voidBondDf; cases cell s (x + (j : Int)) <;> cases cell s (x + (j : Int) + 1) <;> rfl
  rw [hdm (t + Pv), hdm t, hpv t ht]

/-- Unconditional `3`-bond horizontal aperiodicity for oriented `01` rising-edge / sink bonds: at
every spatial site `x : Int` in single-seed Rule 30, at least one of the three adjacent `01`
rising-edge streams `sinkBondDf x .. sinkBondDf (x + 2)` is not eventually periodic
(`three_rising_sink_bonds_aperiodic`). -/
theorem three_rising_sink_bonds_aperiodic (x : Int) :
    exists j : Nat, j < 3 ∧ ¬ EventuallyPeriodic (sinkBondDf (x + (j : Int))) := by
  apply Classical.byContradiction; intro hnone
  have hall : forall j : Nat, j < 3 -> EventuallyPeriodic (sinkBondDf (x + (j : Int))) := by
    intro j hj; apply Classical.byContradiction; intro hnp; exact hnone ⟨j, hj, hnp⟩
  have h0 := hall 0 (by decide); rw [show x + ((0 : Nat) : Int) = x by omega] at h0
  have h1 := hall 1 (by decide); rw [show x + ((1 : Nat) : Int) = x + 1 by omega] at h1
  have h2 := hall 2 (by decide); rw [show x + ((2 : Nat) : Int) = x + 2 by omega] at h2
  obtain ⟨T, P, hP, hp0, hp1, hp2⟩ := common_period3_df h0 h1 h2
  have hobs_eq : forall t : Nat, obsSink3Df (row4Df x t) =
      (if sinkBondDf x t then 1 else 0) + (if sinkBondDf (x + 1) t then 2 else 0) + (if sinkBondDf (x + 2) t then 4 else 0) := by
    intro t; unfold row4Df sinkBondDf
    rw [show x + 1 + 1 = x + 2 by omega, show x + 2 + 1 = x + 3 by omega]
    exact (by decide : forall b0 b1 b2 b3 : Bool, obsSink3Df (packRow4Df b0 b1 b2 b3) =
      (if (!b0 && b1) then 1 else 0) + (if (!b1 && b2) then 2 else 0) + (if (!b2 && b3) then 4 else 0)) _ _ _ _
  have hobs_per : forall t : Nat, T ≤ t -> obsSink3Df (row4Df x t) = obsSink3Df (row4Df x (t + P)) := by
    intro t ht; rw [hobs_eq t, hobs_eq (t + P), hp0 t ht, hp1 t ht, hp2 t ht]
  obtain ⟨S, _, hpair⟩ := rank_descent_forces_pair01_periodic_df cert_sink3_ok_df hP
    (fun t => (row4Df_props x t).1) (fun t => ⟨_, _, (row4Df_props x t).2.2.2⟩) hobs_per
  rcases hpair with hpP | hp1_const
  · refine not_adjacent x ⟨S, P, hP, fun t ht => ?_⟩ ⟨S, P, hP, fun t ht => ?_⟩
    · have h := (hpP t ht).1; rwa [(row4Df_props x (t + P)).2.1, (row4Df_props x t).2.1] at h
    · have h := (hpP t ht).2; rwa [(row4Df_props x (t + P)).2.2.1, (row4Df_props x t).2.2.1] at h
  · refine not_adjacent x ⟨S, 1, by decide, fun t ht => ?_⟩ ⟨S, 1, by decide, fun t ht => ?_⟩
    · have h := (hp1_const t ht).1; rwa [(row4Df_props x (t + 1)).2.1, (row4Df_props x t).2.1] at h
    · have h := (hp1_const t ht).2; rwa [(row4Df_props x (t + 1)).2.2.1, (row4Df_props x t).2.2.1] at h

/-! ### 3. `4`-Bond Falling-Edge (`10`-Source) Aperiodicity & Chiral / Nested-Mask Sharpness (Headline 5) -/

def hasSquareBelowDf (n : Nat) : Nat -> Bool
  | 0 => false
  | k + 1 => decide (k * k = n) || hasSquareBelowDf n k

def isSquareDf (n : Nat) : Bool := hasSquareBelowDf n (n + 1)

private theorem hasSquareBelowDf_true {n k : Nat} (hsq : k * k = n) :
    forall B : Nat, k < B -> hasSquareBelowDf n B = true
  | 0, h => by omega
  | B' + 1, h => by
    dsimp only [hasSquareBelowDf]
    by_cases he : k = B'
    · subst he; rw [decide_eq_true hsq]; rfl
    · rw [hasSquareBelowDf_true hsq B' (by omega), Bool.or_true]

private theorem hasSquareBelowDf_false {n : Nat} (hno : forall k : Nat, k * k ≠ n) :
    forall B : Nat, hasSquareBelowDf n B = false
  | 0 => rfl
  | B' + 1 => by
    dsimp only [hasSquareBelowDf]
    rw [decide_eq_false (hno B'), Bool.false_or]
    exact hasSquareBelowDf_false hno B'

theorem not_eventuallyPeriodic_isSquareDf : ¬ EventuallyPeriodic isSquareDf := by
  rintro ⟨T, P, hP, hper⟩
  let m : Nat := T + P + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_le_sq : m ≤ m * m := by
    have := Nat.mul_le_mul_left m hm1; rwa [Nat.mul_one] at this
  have hT_le : T ≤ m * m := by dsimp only [m] at hm_le_sq ⊢; omega
  have hsq_true : isSquareDf (m * m) = true := by
    unfold isSquareDf; exact hasSquareBelowDf_true rfl (m * m + 1) (by omega)
  have hno_sq : forall k : Nat, k * k ≠ m * m + P := by
    intro k hk_eq
    by_cases hle : k ≤ m
    · have h1 : k * k ≤ m * m := Nat.mul_le_mul hle hle; omega
    · have hge : m + 1 ≤ k := by omega
      have h2 : (m + 1) * (m + 1) ≤ k * k := Nat.mul_le_mul hge hge
      have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      dsimp only [m] at hexp hk_eq h2; omega
  have hsq_false : isSquareDf (m * m + P) = false := by
    unfold isSquareDf; exact hasSquareBelowDf_false hno_sq _
  have heq := hper (m * m) hT_le
  rw [hsq_false, hsq_true] at heq; nomatch heq

def src3LoopAStateDf : Nat -> Nat | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 7 | _ => 0
def src3LoopALRDf : Nat -> Bool × Bool
  | 0 => (true, false) | 1 => (true, false) | 2 => (false, false) | 3 => (true, true) | _ => (false, false)
def src3LoopBStateDf : Nat -> Nat | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 15 | _ => 0
def src3LoopBLRDf : Nat -> Bool × Bool
  | 0 => (true, false) | 1 => (false, false) | 2 => (true, false) | 3 => (true, false) | 4 => (true, false) | _ => (false, false)

def src3SharpRowDf (t : Nat) : Nat :=
  if isSquareDf (t / 5) then src3LoopBStateDf (t % 5) else src3LoopAStateDf (t % 5)

def src3SharpLRDf (t : Nat) : Bool × Bool :=
  if isSquareDf (t / 5) then src3LoopBLRDf (t % 5) else src3LoopALRDf (t % 5)

def obsSource3Df (a : Nat) : Nat := (a &&& (15 - (a >>> 1))) % 8

def nestLoopAStateDf : Nat -> Nat | _ => 0
def nestLoopALRDf : Nat -> Bool × Bool | _ => (false, false)
def nestLoopBStateDf : Nat -> Nat | 0 => 0 | 1 => 9 | 2 => 15 | _ => 0
def nestLoopBLRDf : Nat -> Bool × Bool
  | 0 => (true, true) | 1 => (false, false) | 2 => (true, false) | _ => (false, false)

def nestSharpRowDf (t : Nat) : Nat := if isSquareDf (t / 3) then nestLoopBStateDf (t % 3) else nestLoopAStateDf (t % 3)
def nestSharpLRDf (t : Nat) : Bool × Bool := if isSquareDf (t / 3) then nestLoopBLRDf (t % 3) else nestLoopALRDf (t % 3)

/-- Unconditional `4`-bond horizontal aperiodicity for oriented `10` falling-edge / source bonds,
together with chiral `3`-vs-`4` sharpness and nested-mask `{0, 3}`-vs-`{1, 2}` sharpness on driven
width-4 Rule 30 strips (`four_falling_source_bonds_aperiodic_and_threshold_sharpness`). -/
theorem four_falling_source_bonds_aperiodic_and_threshold_sharpness :
    (forall x : Int, exists j : Nat, j < 4 ∧ ¬ EventuallyPeriodic (sourceBondDf (x + (j : Int)))) ∧
    ((forall t : Nat, src3SharpRowDf (t + 1) = shiftWDf 4 (src3SharpRowDf t) (src3SharpLRDf t).1 (src3SharpLRDf t).2) ∧
     (forall t : Nat, obsSource3Df (src3SharpRowDf (t + 5)) = obsSource3Df (src3SharpRowDf t)) ∧
     (forall j : Nat, j < 4 -> ¬ EventuallyPeriodic (fun t => (src3SharpRowDf t).testBit j))) ∧
    ((forall t : Nat, nestSharpRowDf (t + 1) = shiftWDf 4 (nestSharpRowDf t) (nestSharpLRDf t).1 (nestSharpLRDf t).2) ∧
     (forall t : Nat, xor ((nestSharpRowDf t).testBit 0) ((nestSharpRowDf t).testBit 3) = false ∧
       xor ((nestSharpRowDf t).testBit 1) ((nestSharpRowDf t).testBit 2) = false) ∧
     (forall j : Nat, j < 4 -> ¬ EventuallyPeriodic (fun t => (nestSharpRowDf t).testBit j))) := by
  have hsrc4 : forall x : Int, exists j : Nat, j < 4 ∧ ¬ EventuallyPeriodic (sourceBondDf (x + (j : Int))) := by
    intro x; apply Classical.byContradiction; intro hnone
    have hall : forall j : Nat, j < 4 -> EventuallyPeriodic (sourceBondDf (x + (j : Int))) := by
      intro j hj; apply Classical.byContradiction; intro hnp; exact hnone ⟨j, hj, hnp⟩
    have h0 := hall 0 (by decide); rw [show x + ((0 : Nat) : Int) = x by omega] at h0
    have h1 := hall 1 (by decide); rw [show x + ((1 : Nat) : Int) = x + 1 by omega] at h1
    have h2 := hall 2 (by decide); rw [show x + ((2 : Nat) : Int) = x + 2 by omega] at h2
    have h3 := hall 3 (by decide); rw [show x + ((3 : Nat) : Int) = x + 3 by omega] at h3
    obtain ⟨T, P, hP, hp0, hp1, hp2, hp3⟩ := common_period4_df h0 h1 h2 h3
    have hobs_eq : forall t : Nat, obsSource4Df (row5Df x t) =
        (if sourceBondDf x t then 1 else 0) + (if sourceBondDf (x + 1) t then 2 else 0) +
        (if sourceBondDf (x + 2) t then 4 else 0) + (if sourceBondDf (x + 3) t then 8 else 0) := by
      intro t; unfold row5Df sourceBondDf
      rw [show x + 1 + 1 = x + 2 by omega, show x + 2 + 1 = x + 3 by omega, show x + 3 + 1 = x + 4 by omega]
      exact (by decide : forall b0 b1 b2 b3 b4 : Bool, obsSource4Df (packRow5Df b0 b1 b2 b3 b4) =
        (if (b0 && !b1) then 1 else 0) + (if (b1 && !b2) then 2 else 0) +
        (if (b2 && !b3) then 4 else 0) + (if (b3 && !b4) then 8 else 0)) _ _ _ _ _
    have hobs_per : forall t : Nat, T ≤ t -> obsSource4Df (row5Df x t) = obsSource4Df (row5Df x (t + P)) := by
      intro t ht; rw [hobs_eq t, hobs_eq (t + P), hp0 t ht, hp1 t ht, hp2 t ht, hp3 t ht]
    obtain ⟨S, _, hpair⟩ := rank_descent_forces_pair01_periodic_df cert_source4_ok_df hP
      (fun t => (row5Df_props x t).1) (fun t => ⟨_, _, (row5Df_props x t).2.2.2⟩) hobs_per
    rcases hpair with hpP | hp1_const
    · refine not_adjacent x ⟨S, P, hP, fun t ht => ?_⟩ ⟨S, P, hP, fun t ht => ?_⟩
      · have h := (hpP t ht).1; rwa [(row5Df_props x (t + P)).2.1, (row5Df_props x t).2.1] at h
      · have h := (hpP t ht).2; rwa [(row5Df_props x (t + P)).2.2.1, (row5Df_props x t).2.2.1] at h
    · refine not_adjacent x ⟨S, 1, by decide, fun t ht => ?_⟩ ⟨S, 1, by decide, fun t ht => ?_⟩
      · have h := (hp1_const t ht).1; rwa [(row5Df_props x (t + 1)).2.1, (row5Df_props x t).2.1] at h
      · have h := (hp1_const t ht).2; rwa [(row5Df_props x (t + 1)).2.2.1, (row5Df_props x t).2.2.1] at h
  have hsrc3_step : forall t : Nat, src3SharpRowDf (t + 1) = shiftWDf 4 (src3SharpRowDf t) (src3SharpLRDf t).1 (src3SharpLRDf t).2 := by
    intro t; unfold src3SharpRowDf src3SharpLRDf
    have hrem : t % 5 < 5 := Nat.mod_lt t (by decide)
    by_cases hlast : t % 5 = 4
    · have hdiv1 : (t + 1) / 5 = t / 5 + 1 := by
        have hdm := Nat.div_add_mod t 5; rw [hlast] at hdm
        rw [show t + 1 = (t / 5 + 1) * 5 by omega, Nat.mul_div_cancel _ (by decide)]
      have hmod1 : (t + 1) % 5 = 0 := by
        have hdm := Nat.div_add_mod t 5; rw [hlast] at hdm
        rw [show t + 1 = (t / 5 + 1) * 5 by omega, Nat.mul_mod_left]
      rw [hdiv1, hmod1, hlast]
      exact (by decide : forall bCur bNxt : Bool,
        (if bNxt then src3LoopBStateDf 0 else src3LoopAStateDf 0) =
        shiftWDf 4 (if bCur then src3LoopBStateDf 4 else src3LoopAStateDf 4)
          (if bCur then src3LoopBLRDf 4 else src3LoopALRDf 4).1
          (if bCur then src3LoopBLRDf 4 else src3LoopALRDf 4).2) _ _
    · have hdiv0 : (t + 1) / 5 = t / 5 := by
        have hdm := Nat.div_add_mod t 5
        rw [show t + 1 = (t % 5 + 1) + 5 * (t / 5) by omega, Nat.mul_comm 5 (t / 5),
            Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod0 : (t + 1) % 5 = t % 5 + 1 := by
        have hdm := Nat.div_add_mod t 5
        rw [show t + 1 = (t % 5 + 1) + (t / 5) * 5 by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv0, hmod0]
      have htbl : (List.range 4).all (fun r => decide (forall bCur : Bool,
          (if bCur then src3LoopBStateDf (r + 1) else src3LoopAStateDf (r + 1)) =
          shiftWDf 4 (if bCur then src3LoopBStateDf r else src3LoopAStateDf r)
            (if bCur then src3LoopBLRDf r else src3LoopALRDf r).1
            (if bCur then src3LoopBLRDf r else src3LoopALRDf r).2)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.1 htbl (t % 5) (List.mem_range.2 (by omega))) _
  have hsrc3_obs : forall t : Nat, obsSource3Df (src3SharpRowDf (t + 5)) = obsSource3Df (src3SharpRowDf t) := by
    intro t; unfold src3SharpRowDf
    rw [Nat.add_mod_right]
    have htbl : (List.range 5).all (fun r => decide (forall b1 b2 : Bool,
        obsSource3Df (if b1 then src3LoopBStateDf r else src3LoopAStateDf r) =
        obsSource3Df (if b2 then src3LoopBStateDf r else src3LoopAStateDf r))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.1 htbl (t % 5) (List.mem_range.2 (Nat.mod_lt t (by decide)))) _ _
  have hsrc3_aper : forall j : Nat, j < 4 -> ¬ EventuallyPeriodic (fun t => (src3SharpRowDf t).testBit j) := by
    intro j hj ⟨T0, P0, hP0, hpj⟩
    apply not_eventuallyPeriodic_isSquareDf
    refine ⟨T0, P0, hP0, fun k hk => ?_⟩
    have hph : forall m : Nat, (src3SharpRowDf (4 + m * 5)).testBit j = isSquareDf m := by
      intro m; unfold src3SharpRowDf
      rw [Nat.add_mul_div_right _ _ (by decide), show 4 / 5 = 0 by decide, Nat.zero_add,
          Nat.add_mul_mod_self_right, show 4 % 5 = 4 by decide]
      have hbit : (List.range 4).all (fun i => decide (forall b : Bool,
          (if b then src3LoopBStateDf 4 else src3LoopAStateDf 4).testBit i = b)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.1 hbit j (List.mem_range.2 hj)) _
    have hmul := periodic_mul (f := fun t => (src3SharpRowDf t).testBit j) hpj 5 (4 + k * 5) (by omega)
    rw [show 4 + k * 5 + 5 * P0 = 4 + (k + P0) * 5 by rw [Nat.add_mul, Nat.mul_comm P0 5]; omega] at hmul
    rwa [hph (k + P0), hph k] at hmul
  have hnest_step : forall t : Nat, nestSharpRowDf (t + 1) = shiftWDf 4 (nestSharpRowDf t) (nestSharpLRDf t).1 (nestSharpLRDf t).2 := by
    intro t; unfold nestSharpRowDf nestSharpLRDf
    have hrem : t % 3 < 3 := Nat.mod_lt t (by decide)
    by_cases hlast : t % 3 = 2
    · have hdiv1 : (t + 1) / 3 = t / 3 + 1 := by
        have hdm := Nat.div_add_mod t 3; rw [hlast] at hdm
        rw [show t + 1 = (t / 3 + 1) * 3 by omega, Nat.mul_div_cancel _ (by decide)]
      have hmod1 : (t + 1) % 3 = 0 := by
        have hdm := Nat.div_add_mod t 3; rw [hlast] at hdm
        rw [show t + 1 = (t / 3 + 1) * 3 by omega, Nat.mul_mod_left]
      rw [hdiv1, hmod1, hlast]
      exact (by decide : forall bCur bNxt : Bool,
        (if bNxt then nestLoopBStateDf 0 else nestLoopAStateDf 0) =
        shiftWDf 4 (if bCur then nestLoopBStateDf 2 else nestLoopAStateDf 2)
          (if bCur then nestLoopBLRDf 2 else nestLoopALRDf 2).1
          (if bCur then nestLoopBLRDf 2 else nestLoopALRDf 2).2) _ _
    · have hdiv0 : (t + 1) / 3 = t / 3 := by
        have hdm := Nat.div_add_mod t 3
        rw [show t + 1 = (t % 3 + 1) + 3 * (t / 3) by omega, Nat.mul_comm 3 (t / 3),
            Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod0 : (t + 1) % 3 = t % 3 + 1 := by
        have hdm := Nat.div_add_mod t 3
        rw [show t + 1 = (t % 3 + 1) + (t / 3) * 3 by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv0, hmod0]
      have htbl : (List.range 2).all (fun r => decide (forall bCur : Bool,
          (if bCur then nestLoopBStateDf (r + 1) else nestLoopAStateDf (r + 1)) =
          shiftWDf 4 (if bCur then nestLoopBStateDf r else nestLoopAStateDf r)
            (if bCur then nestLoopBLRDf r else nestLoopALRDf r).1
            (if bCur then nestLoopBLRDf r else nestLoopALRDf r).2)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.1 htbl (t % 3) (List.mem_range.2 (by omega))) _
  have hnest_obs : forall t : Nat, xor ((nestSharpRowDf t).testBit 0) ((nestSharpRowDf t).testBit 3) = false ∧
      xor ((nestSharpRowDf t).testBit 1) ((nestSharpRowDf t).testBit 2) = false := by
    intro t; unfold nestSharpRowDf
    have htbl : (List.range 3).all (fun r => decide (forall b : Bool,
        xor ((if b then nestLoopBStateDf r else nestLoopAStateDf r).testBit 0)
            ((if b then nestLoopBStateDf r else nestLoopAStateDf r).testBit 3) = false ∧
        xor ((if b then nestLoopBStateDf r else nestLoopAStateDf r).testBit 1)
            ((if b then nestLoopBStateDf r else nestLoopAStateDf r).testBit 2) = false)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.1 htbl (t % 3) (List.mem_range.2 (Nat.mod_lt t (by decide)))) _
  have hnest_aper : forall j : Nat, j < 4 -> ¬ EventuallyPeriodic (fun t => (nestSharpRowDf t).testBit j) := by
    intro j hj ⟨T0, P0, hP0, hpj⟩
    apply not_eventuallyPeriodic_isSquareDf
    refine ⟨T0, P0, hP0, fun k hk => ?_⟩
    have hph : forall m : Nat, (nestSharpRowDf (2 + m * 3)).testBit j = isSquareDf m := by
      intro m; unfold nestSharpRowDf
      rw [Nat.add_mul_div_right _ _ (by decide), show 2 / 3 = 0 by decide, Nat.zero_add,
          Nat.add_mul_mod_self_right, show 2 % 3 = 2 by decide]
      have hbit : (List.range 4).all (fun i => decide (forall b : Bool,
          (if b then nestLoopBStateDf 2 else nestLoopAStateDf 2).testBit i = b)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.1 hbit j (List.mem_range.2 hj)) _
    have hmul := periodic_mul (f := fun t => (nestSharpRowDf t).testBit j) hpj 3 (2 + k * 3) (by omega)
    rw [show 2 + k * 3 + 3 * P0 = 2 + (k + P0) * 3 by rw [Nat.add_mul, Nat.mul_comm P0 3]; omega] at hmul
    rwa [hph (k + P0), hph k] at hmul
  exact ⟨hsrc4, ⟨hsrc3_step, hsrc3_obs, hsrc3_aper⟩, ⟨hnest_step, hnest_obs, hnest_aper⟩⟩

end Ruliology.CellularAutomata.Rule30BondAndMaskAperiodicity
