module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30BondAndMaskAperiodicity

/-!
# Finitary multi-window synchronization and quantitative doubling-defect bounds for Rule 30 masks and chiral bonds

Establishes periodicity-free finite-window synchronization theorems, two-stream linear
doubling-window defect bounds, logarithmic two-stream defect-accumulation bounds, and finite-horizon
pair-rank defect deadlines for horizontal `xorBond` pairs, non-nested `F_2` parity masks, and chiral
horizontal `OR` / `00` / `01` / `10` bond windows (built over `Rule30Prize` and `Rule30BondAndMaskAperiodicity`):

## Headlines

1. `three_window_and_reset_xorBond_synchronization`: at every site `x : Int`, three finite
   windows `t1 < t2 < t3` of `(xorBondDf x, xorBondDf (x + 1))` of length `t3 + x.natAbs` cannot
   agree (with no periodicity assumed), and two windows `t1 < t2` already collide whenever
   `xorBondDf (x + 1)` hits `false`.
2. `multi_window_and_doubling_defect_non_nested_f2_masks`: for any non-nested `F_2` parity masks
   spanning `[a1, b1]` and `[a2, b2]` (`w = b2 - a1 - 1`), `2^w + 1` shifted windows of length
   `ts (2^w) + a1.natAbs` cannot agree, forcing at least one of the two parity streams to break
   period `P` inside every linear doubling window `[n, 2 * n + 2^(w + 1) * P + a1.natAbs)` (`P > 0`).
3. `unconditional_logarithmic_defect_growth_masks_translates_and_xorBonds`: two-stream joint
   period-`P` defects grow logarithmically (`>= r` before `(2^r - 1) * K <= 2^r * K`, i.e. roughly
   `log_2(N / K)` joint defects up to `N` with `K` scaling as `2^w * P`) for every non-nested `F_2`
   mask pair, every pair of distinct `xorBondDf` streams, and every `(cell . j, xorBondDf k)` pair
   across `Z x Z`.
4. `finitary_three_or_void_and_sink_bond_deadlines`: proves finite-horizon period-`P` defect
   deadlines `rankDeadlineQd K (B + 1) T = 2^(B + 1) * (T + K) - K` (with `K = P + x.natAbs + 1`,
   exponential in the rank bound `B`, where `B = 50` / `51` levels for three `OR` bonds and, by
   De Morgan negation `void3DefectIndQd = or3DefectIndQd`, three `00`-void bonds; and `B = 33` /
   `34` levels for three `01`-sink bonds) and unbounded defect counts (`~ log_2(N) / (B + 1)` up to
   `N`) from every onset `T`.
5. `finitary_four_source_bond_deadlines_and_two_window_xorBond_sharpness`: proves the analogous
   exponential finite-horizon period-`P` defect deadline `rankDeadlineQd K 121 T = 2^121 * (T + K) - K`
   (`B = 120`) and unbounded defect counts for four `10`-source bonds, paired with complementary
   driven width-3 strip fixed points (`2 = 010_2` vs `5 = 101_2`) showing why two windows of
   `(xorBond 0, xorBond 1)` without a `false` reset can stay anti-synchronized on driven strips.

## How the proofs work

- **Three-window phase pigeonhole and single-`false` reset for `xorBond` pairs.** In terms of
  `b0 = cell t x`, `b1 = cell t (x + 1)`, and `b2 = cell t (x + 2)`, Rule 30 updates
  `cell (t + 1) (x + 1)` to `xorBondDf x t` whenever `xorBondDf (x + 1) t = false` (a 1-tick phase
  lock), and to `xor b1 (!(xorBondDf x t))` whenever `xorBondDf (x + 1) t = true`. Across three
  windows `t1 < t2 < t3`, Boolean pigeonhole matches `cell ta (x + 1) = cell tb (x + 1)` on two
  windows `ta < tb`, locking columns `x` and `x + 1` across `tb + x.natAbs` steps and marching
  westward to the left lightcone edge `-(tb : Int)` where `false = true`.
- **`(2^w + 1)`-window strip pinning and linear doubling windows.** For non-nested `F_2` masks
  (`a1 <= b1 < b2` and `a1 < a2 <= b2`), the `w`-cell open interior `(a1, b2)` recovers both outer
  cells `a1` and `b2` at each step. Across `2^w + 1` windows `n + k * P` (`0 <= k <= 2^w`),
  `Rule30Jen.pigeonhole` matches two interior strip states at `u < v <= 2^w`, forcing a joint
  period-`P` defect strictly below `2 * n + 2^(w + 1) * P + a1.natAbs`. Stacking the disjoint
  shells `[doublingHorizonQd K r, doublingHorizonQd K (r + 1))` yields `>= r` joint defects below
  `(2^r - 1) * K`.
- **Bounded-rank plateau pigeonhole for nonlinear chiral bonds.** Adding rank ceilings `B = 50`,
  `33`, and `120` to the three rank tables of `Rule30BondAndMaskAperiodicity` ensures that across
  each defect-free block `[S, 2 * S + K]` (`K = P + x.natAbs + 1`), either the rank stays constant
  (locking columns `x, x + 1` into period `P` or `1` long enough to reach the left lightcone edge)
  or the rank drops by at least `1`. At most `B + 1` nested blocks can occur, yielding the closed
  form `rankDeadlineQd K (B + 1) T = 2^(B + 1) * (T + K) - K` (exponential in `B`).

## Relation to the kit and scope

- **Two-stream pair bounds vs conditional single-stream bounds:** `Rule30MaskedJen.finitary_jen`
  gives the periodicity-free pair form for `(center, orCol 0)` on `[n - P, 2 * n]`, while
  `Rule30QuantitativeMaskedJen` counts defects of `orCol` alone assuming a periodic column.
  Headlines 2 and 3 extend the pair form to non-nested `F_2` masks, distinct `xorBond` pairs, and
  `(cell . j, xorBond k)`—trading `Rule30QuantitativeMaskedJen`'s periodic-column hypothesis for a
  two-stream joint-defect conclusion (neither form implies the other).
- **Finite-horizon versions of multi-bond rank tables:** Headlines 4 and 5 give finite-horizon versions
  of the `3-OR` / `3-00`, `3-01`, and `4-10` bond theorems of `Rule30BondAndMaskAperiodicity`,
  importing its definitions, rank tables, and `cert_or3_ok_df`, `cert_sink3_ok_df`, and
  `cert_source4_ok_df` certificates directly and adding only `checkMaxRankQd`
  (they do not re-treat the four `11` bonds of `Rule30FourBondAperiodicity`).
- Two-window sharpness in Headline 5 applies to **driven width-3 strips**; `Problem1` for a single
  column remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30QuantitativeBondAndMaskDefects
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30BondAndMaskAperiodicity

/-! ### 1. Finite-Window Westward Cone Contradiction Across Arbitrary Spatial Sites `x : Int` -/

private theorem cell_west_step_qd (t : Nat) (p : Int) :
    cell t (p - 1) = xor (cell (t + 1) p) (cell t p || cell t (p + 1)) := by
  change cell t (p - 1) = xor (xor (cell t (p - 1)) (cell t p || cell t (p + 1))) (cell t p || cell t (p + 1))
  cases cell t (p - 1) <;> cases (cell t p || cell t (p + 1)) <;> rfl

private theorem west_cone_agree_qd (x : Int) {t1 t2 m : Nat}
    (h0 : forall s : Nat, s ≤ m -> cell (t1 + s) x = cell (t2 + s) x)
    (h1 : forall s : Nat, s ≤ m -> cell (t1 + s) (x + 1) = cell (t2 + s) (x + 1)) :
    forall k : Nat, k ≤ m -> forall s : Nat, s ≤ m - k ->
      cell (t1 + s) (x - (k : Int)) = cell (t2 + s) (x - (k : Int)) ∧
      cell (t1 + s) (x - (k : Int) + 1) = cell (t2 + s) (x - (k : Int) + 1)
  | 0, _, s, hs => by
    rw [show x - ((0 : Nat) : Int) = x by omega]
    exact ⟨h0 s (by omega), h1 s (by omega)⟩
  | k + 1, hk, s, hs => by
    have ih0 := west_cone_agree_qd x h0 h1 k (by omega) s (by omega)
    have ih1 := west_cone_agree_qd x h0 h1 k (by omega) (s + 1) (by omega)
    have hright : cell (t1 + s) (x - (((k + 1) : Nat) : Int) + 1) =
        cell (t2 + s) (x - (((k + 1) : Nat) : Int) + 1) := by
      rw [show x - (((k + 1) : Nat) : Int) + 1 = x - (k : Int) by omega]; exact ih0.1
    refine ⟨?_, hright⟩
    rw [show x - (((k + 1) : Nat) : Int) = (x - (k : Int)) - 1 by omega]
    rw [cell_west_step_qd (t1 + s) (x - (k : Int)), cell_west_step_qd (t2 + s) (x - (k : Int))]
    have hnxt : cell (t1 + s + 1) (x - (k : Int)) = cell (t2 + s + 1) (x - (k : Int)) := by
      have := ih1.1; rwa [show t1 + (s + 1) = t1 + s + 1 by omega, show t2 + (s + 1) = t2 + s + 1 by omega] at this
    rw [hnxt, ih0.1, ih0.2]

private theorem two_adj_cols_window_contradiction_qd (x : Int) {t1 t2 m : Nat}
    (hlt : t1 < t2) (hm : t2 + x.natAbs ≤ m)
    (h0 : forall s : Nat, s ≤ m -> cell (t1 + s) x = cell (t2 + s) x)
    (h1 : forall s : Nat, s ≤ m -> cell (t1 + s) (x + 1) = cell (t2 + s) (x + 1)) : False := by
  by_cases hge : 0 ≤ x + (t2 : Int)
  · let k : Nat := (x + (t2 : Int)).toNat
    have hk_le : k ≤ m := by dsimp only [k]; omega
    have heq := (west_cone_agree_qd x h0 h1 k hk_le 0 (by omega)).1
    rw [Nat.add_zero, Nat.add_zero, show x - (k : Int) = -(t2 : Int) by dsimp only [k]; omega] at heq
    rw [cell_eq_false_of_lt t1 (-(t2 : Int)) (by omega), cell_left_edge t2] at heq
    nomatch heq
  · let s0 : Nat := x.natAbs - t2
    have hs0_le : s0 ≤ m := by dsimp only [s0]; omega
    have heq := h0 s0 hs0_le
    have hx_eq : x = -(((t2 + s0) : Nat) : Int) := by dsimp only [s0]; omega
    have hx_lt : x < -(((t1 + s0) : Nat) : Int) := by dsimp only [s0]; omega
    rw [cell_eq_false_of_lt (t1 + s0) x hx_lt] at heq
    rw [hx_eq, cell_left_edge (t2 + s0)] at heq
    nomatch heq

/-! ### 2. Three-Window & Single-Reset Finitary Synchronization for Horizontal `xorBond` Pairs (Headline 1) -/

private theorem xor_cancel_left_qd (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl
private theorem xor_cancel_right_qd (a b : Bool) : xor (xor a b) b = a := by cases a <;> cases b <;> rfl

private theorem cell_succ_xp1_from_xorBonds_qd (x : Int) (t : Nat) :
    cell (t + 1) (x + 1) = (if xorBondDf (x + 1) t then xor (cell t (x + 1)) (!(xorBondDf x t)) else xorBondDf x t) := by
  have hstep : cell (t + 1) (x + 1) = rule (cell t x) (cell t (x + 1)) (cell t (x + 2)) := by
    change rule (cell t (x + 1 - 1)) (cell t (x + 1)) (cell t (x + 1 + 1)) = _
    rw [show x + 1 - 1 = x by omega, show x + 1 + 1 = x + 2 by omega]
  rw [hstep]; unfold xorBondDf
  rw [show x + 1 + 1 = x + 2 by omega]
  exact (by decide : forall b0 b1 b2 : Bool,
    rule b0 b1 b2 = (if xor b1 b2 then xor b1 (!(xor b0 b1)) else xor b0 b1)) _ _ _

private theorem xorBond_synced_cols_agree_qd (x : Int) {ta tb M : Nat}
    (hphase : cell ta (x + 1) = cell tb (x + 1))
    (hb0 : forall s : Nat, s ≤ M -> xorBondDf x (ta + s) = xorBondDf x (tb + s))
    (hb1 : forall s : Nat, s ≤ M -> xorBondDf (x + 1) (ta + s) = xorBondDf (x + 1) (tb + s)) :
    forall s : Nat, s ≤ M -> cell (ta + s) x = cell (tb + s) x ∧ cell (ta + s) (x + 1) = cell (tb + s) (x + 1) := by
  have hxp1 : forall s : Nat, s ≤ M -> cell (ta + s) (x + 1) = cell (tb + s) (x + 1) := by
    intro s; induction s with
    | zero => intro _; simpa using hphase
    | succ s' ih =>
      intro hs
      rw [show ta + (s' + 1) = (ta + s') + 1 by omega, show tb + (s' + 1) = (tb + s') + 1 by omega]
      rw [cell_succ_xp1_from_xorBonds_qd x (ta + s'), cell_succ_xp1_from_xorBonds_qd x (tb + s')]
      rw [hb1 s' (by omega), hb0 s' (by omega), ih (by omega)]
  intro s hs
  have h1 := hxp1 s hs
  refine ⟨?_, h1⟩
  have hxA : cell (ta + s) x = xor (xorBondDf x (ta + s)) (cell (ta + s) (x + 1)) := by
    unfold xorBondDf; exact (xor_cancel_right_qd _ _).symm
  have hxB : cell (tb + s) x = xor (xorBondDf x (tb + s)) (cell (tb + s) (x + 1)) := by
    unfold xorBondDf; exact (xor_cancel_right_qd _ _).symm
  rw [hxA, hxB, hb0 s hs, h1]

/-- Periodicity-free finite-window synchronization for horizontal `xorBond` pairs: at every site
`x : Int`, three finite windows `t1 < t2 < t3` of `(xorBondDf x, xorBondDf (x + 1))` of length
`t3 + x.natAbs` cannot agree, and two finite windows `t1 < t2` already collide whenever
`xorBondDf (x + 1)` hits `false` at some offset `r`
(`three_window_and_reset_xorBond_synchronization`). -/
theorem three_window_and_reset_xorBond_synchronization (x : Int) :
    (forall {t1 t2 t3 m : Nat}, t1 < t2 -> t2 < t3 -> t3 + x.natAbs ≤ m ->
      (forall s : Nat, s ≤ m -> xorBondDf x (t1 + s) = xorBondDf x (t2 + s) ∧
        xorBondDf x (t2 + s) = xorBondDf x (t3 + s)) ->
      (forall s : Nat, s ≤ m -> xorBondDf (x + 1) (t1 + s) = xorBondDf (x + 1) (t2 + s) ∧
        xorBondDf (x + 1) (t2 + s) = xorBondDf (x + 1) (t3 + s)) -> False) ∧
    (forall {t1 t2 r m : Nat}, t1 < t2 -> (t2 + r + 1) + x.natAbs ≤ m ->
      xorBondDf (x + 1) (t1 + r) = false ->
      (forall s : Nat, s ≤ r + 1 + m -> xorBondDf x (t1 + s) = xorBondDf x (t2 + s)) ->
      (forall s : Nat, s ≤ r + 1 + m -> xorBondDf (x + 1) (t1 + s) = xorBondDf (x + 1) (t2 + s)) -> False) := by
  refine ⟨?_, ?_⟩
  · intro t1 t2 t3 m h12 h23 hm hx0 hx1
    have hpig : cell t1 (x + 1) = cell t2 (x + 1) ∨ cell t1 (x + 1) = cell t3 (x + 1) ∨
        cell t2 (x + 1) = cell t3 (x + 1) := by
      cases cell t1 (x + 1) <;> cases cell t2 (x + 1) <;> cases cell t3 (x + 1) <;> simp
    rcases hpig with h12_eq | h13_eq | h23_eq
    · have hsync := xorBond_synced_cols_agree_qd x h12_eq (fun s hs => (hx0 s hs).1) (fun s hs => (hx1 s hs).1)
      exact two_adj_cols_window_contradiction_qd x h12 (by omega) (fun s hs => (hsync s hs).1) (fun s hs => (hsync s hs).2)
    · have hsync := xorBond_synced_cols_agree_qd x h13_eq
        (fun s hs => (hx0 s hs).1.trans (hx0 s hs).2) (fun s hs => (hx1 s hs).1.trans (hx1 s hs).2)
      exact two_adj_cols_window_contradiction_qd x (by omega : t1 < t3) hm (fun s hs => (hsync s hs).1) (fun s hs => (hsync s hs).2)
    · have hsync := xorBond_synced_cols_agree_qd x h23_eq (fun s hs => (hx0 s hs).2) (fun s hs => (hx1 s hs).2)
      exact two_adj_cols_window_contradiction_qd x h23 hm (fun s hs => (hsync s hs).1) (fun s hs => (hsync s hs).2)
  · intro t1 t2 r m h12 hm hreset hx0 hx1
    have hreset2 : xorBondDf (x + 1) (t2 + r) = false := by rw [← hx1 r (by omega), hreset]
    have hlock : cell (t1 + r + 1) (x + 1) = cell (t2 + r + 1) (x + 1) := by
      rw [cell_succ_xp1_from_xorBonds_qd x (t1 + r), cell_succ_xp1_from_xorBonds_qd x (t2 + r)]
      rw [hreset, hreset2]; exact hx0 r (by omega)
    have hsync := xorBond_synced_cols_agree_qd x (M := m) hlock
      (fun s hs => by rw [show t1 + r + 1 + s = t1 + (r + 1 + s) by omega, show t2 + r + 1 + s = t2 + (r + 1 + s) by omega]; exact hx0 (r + 1 + s) (by omega))
      (fun s hs => by rw [show t1 + r + 1 + s = t1 + (r + 1 + s) by omega, show t2 + r + 1 + s = t2 + (r + 1 + s) by omega]; exact hx1 (r + 1 + s) (by omega))
    exact two_adj_cols_window_contradiction_qd x (by omega : t1 + r + 1 < t2 + r + 1) hm
      (fun s hs => (hsync s hs).1) (fun s hs => (hsync s hs).2)

/-! ### 3. Universal `(2^w + 1)`-Window & Linear Doubling-Window Defect Bounds for Non-Nested `F_2` Masks (Headlines 2 & 3) -/

private theorem interiorXorQd_congr (a : Int) (tap : Int -> Bool) :
    forall (n t1 t2 : Nat),
      (forall p : Int, a < p -> p ≤ a + (n : Int) -> cell t1 p = cell t2 p) ->
      interiorXorDf a tap n t1 = interiorXorDf a tap n t2
  | 0, _, _, _ => rfl
  | n + 1, t1, t2, h => by
    dsimp only [interiorXorDf]
    rw [interiorXorQd_congr a tap n t1 t2 (fun p hp1 hp2 => h p hp1 (by omega)), h (a + 1 + (n : Int)) (by omega) (by omega)]

private theorem recover_left_qd {a b : Int} (tap : Int -> Bool) (t : Nat) :
    cell t a = (if a = b then spanParityDf a b tap t
      else xor (spanParityDf a b tap t) (xor (interiorXorDf a tap (b - a - 1).toNat t) (cell t b))) := by
  by_cases heq : a = b
  · rw [ite_eq_left heq]; subst heq; exact (spanParityDf_singleton a tap t).symm
  · rw [ite_eq_right heq]; unfold spanParityDf; rw [ite_eq_right heq]
    generalize cell t a = ca; generalize xor (interiorXorDf a tap (b - a - 1).toNat t) (cell t b) = rest
    cases ca <;> cases rest <;> rfl

private theorem recover_right_qd {a b : Int} (tap : Int -> Bool) (t : Nat) :
    cell t b = (if a = b then spanParityDf a b tap t
      else xor (xor (cell t a) (interiorXorDf a tap (b - a - 1).toNat t)) (spanParityDf a b tap t)) := by
  by_cases heq : a = b
  · rw [ite_eq_left heq]; subst heq; exact (spanParityDf_singleton a tap t).symm
  · rw [ite_eq_right heq]; unfold spanParityDf; rw [ite_eq_right heq]
    generalize cell t a = ca; generalize interiorXorDf a tap (b - a - 1).toNat t = mid; generalize cell t b = cb
    cases ca <;> cases mid <;> cases cb <;> rfl

private def openStripQd (a b : Int) (t : Nat) : List Bool :=
  (List.range (b - a - 1).toNat).map (fun (d : Nat) => cell t (a + 1 + (d : Int)))

private theorem openStripQd_length (a b : Int) (t : Nat) :
    (openStripQd a b t).length = (b - a - 1).toNat := by
  unfold openStripQd; rw [List.length_map, List.length_range]

private theorem cell_eq_of_openStripQd_eq {a b : Int} {t1 t2 : Nat}
    (hs : openStripQd a b t1 = openStripQd a b t2) :
    forall p : Int, a < p -> p < b -> cell t1 p = cell t2 p := by
  intro p hp1 hp2
  let d : Nat := (p - a - 1).toNat
  have hd_lt : d < (b - a - 1).toNat := by dsimp only [d]; omega
  have hp_eq : a + 1 + (d : Int) = p := by dsimp only [d]; omega
  have hget : ((List.range (b - a - 1).toNat).map (fun (k : Nat) => cell t1 (a + 1 + (k : Int))))[d]? =
      ((List.range (b - a - 1).toNat).map (fun (k : Nat) => cell t2 (a + 1 + (k : Int))))[d]? := by
    change (openStripQd a b t1)[d]? = (openStripQd a b t2)[d]?; rw [hs]
  have hmap_get : forall (f : Nat -> Bool) (n i : Nat), i < n -> ((List.range n).map f)[i]? = some (f i) := by
    intro f n; induction n with
    | zero => intro i hi; omega
    | succ n' ih =>
      intro i hi; rw [List.range_succ, List.map_append]
      by_cases hlt : i < n'
      · rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hlt)]; exact ih i hlt
      · have hieq : i = n' := by omega
        subst hieq
        rw [List.getElem?_append_right (by rw [List.length_map, List.length_range]; exact Nat.le_refl _)]
        rw [List.length_map, List.length_range, Nat.sub_self]; rfl
  rw [hmap_get _ _ d hd_lt, hmap_get _ _ d hd_lt, hp_eq] at hget; injection hget

private theorem non_nested_strip_bounded_agree_qd
    {a1 b1 a2 b2 : Int} (_h1 : a1 ≤ b1) (_h2 : a2 ≤ b2) (ha : a1 < a2) (hb : b1 < b2)
    (tap1 tap2 : Int -> Bool) {t1 t2 M : Nat}
    (hinit : openStripQd a1 b2 t1 = openStripQd a1 b2 t2)
    (hm1 : forall r : Nat, r ≤ M -> spanParityDf a1 b1 tap1 (t1 + r) = spanParityDf a1 b1 tap1 (t2 + r))
    (hm2 : forall r : Nat, r ≤ M -> spanParityDf a2 b2 tap2 (t1 + r) = spanParityDf a2 b2 tap2 (t2 + r)) :
    forall r : Nat, r ≤ M -> forall p : Int, a1 ≤ p -> p ≤ b2 -> cell (t1 + r) p = cell (t2 + r) p := by
  have hinter : forall r : Nat, r ≤ M -> forall p : Int, a1 < p -> p < b2 -> cell (t1 + r) p = cell (t2 + r) p := by
    intro r; induction r with
    | zero => intro _ p hp1 hp2; simp only [Nat.add_zero]; exact cell_eq_of_openStripQd_eq hinit p hp1 hp2
    | succ r' ih =>
      intro hr
      have ih' := ih (by omega)
      have ha1_eq : cell (t1 + r') a1 = cell (t2 + r') a1 := by
        rw [recover_left_qd tap1 (t1 + r'), recover_left_qd tap1 (t2 + r')]
        by_cases he1 : a1 = b1
        · rw [ite_eq_left he1, ite_eq_left he1, hm1 r' (by omega)]
        · rw [ite_eq_right he1, ite_eq_right he1, hm1 r' (by omega)]
          rw [interiorXorQd_congr a1 tap1 _ _ _ (fun q hq1 hq2 => ih' q hq1 (by omega)), ih' b1 (by omega) hb]
      have hb2_eq : cell (t1 + r') b2 = cell (t2 + r') b2 := by
        rw [recover_right_qd tap2 (t1 + r'), recover_right_qd tap2 (t2 + r')]
        by_cases he2 : a2 = b2
        · rw [ite_eq_left he2, ite_eq_left he2, hm2 r' (by omega)]
        · rw [ite_eq_right he2, ite_eq_right he2, hm2 r' (by omega)]
          rw [ih' a2 ha (by omega), interiorXorQd_congr a2 tap2 _ _ _ (fun q hq1 hq2 => ih' q (by omega) (by omega))]
      have hfull : forall q : Int, a1 ≤ q -> q ≤ b2 -> cell (t1 + r') q = cell (t2 + r') q := by
        intro q hq1 hq2
        by_cases hqa : q = a1; · subst hqa; exact ha1_eq
        · by_cases hqb : q = b2; · subst hqb; exact hb2_eq
          · exact ih' q (by omega) (by omega)
      intro p hp1 hp2
      rw [show t1 + (r' + 1) = (t1 + r') + 1 by omega, show t2 + (r' + 1) = (t2 + r') + 1 by omega]
      dsimp only [cell]
      rw [hfull (p - 1) (by omega) (by omega), hfull p (by omega) (by omega), hfull (p + 1) (by omega) (by omega)]
  intro r hr p hp1 hp2
  by_cases hpa : p = a1
  · subst hpa
    rw [recover_left_qd tap1 (t1 + r), recover_left_qd tap1 (t2 + r)]
    by_cases he1 : p = b1
    · rw [ite_eq_left he1, ite_eq_left he1, hm1 r hr]
    · rw [ite_eq_right he1, ite_eq_right he1, hm1 r hr]
      rw [interiorXorQd_congr p tap1 _ _ _ (fun q hq1 hq2 => hinter r hr q hq1 (by omega)), hinter r hr b1 (by omega) hb]
  · by_cases hpb : p = b2
    · subst hpb
      rw [recover_right_qd tap2 (t1 + r), recover_right_qd tap2 (t2 + r)]
      by_cases he2 : a2 = p
      · rw [ite_eq_left he2, ite_eq_left he2, hm2 r hr]
      · rw [ite_eq_right he2, ite_eq_right he2, hm2 r hr]
        rw [hinter r hr a2 ha (by omega), interiorXorQd_congr a2 tap2 _ _ _ (fun q hq1 hq2 => hinter r hr q (by omega) (by omega))]
    · exact hinter r hr p (by omega) (by omega)

/-- Universal `(2^w + 1)`-window periodicity-free synchronization & unconditional linear
doubling-window `[n, 2 * n + 2^(w + 1) * P + a1.natAbs)` defect theorem for any non-nested
`F_2`-linear spatial parity masks (`multi_window_and_doubling_defect_non_nested_f2_masks`). -/
theorem multi_window_and_doubling_defect_non_nested_f2_masks
    {a1 b1 a2 b2 : Int} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (ha : a1 < a2) (hb : b1 < b2)
    (tap1 tap2 : Int -> Bool) :
    let w : Nat := (b2 - a1 - 1).toNat
    (forall (ts : Nat -> Nat) (M : Nat),
      (forall i j : Nat, i < j -> j ≤ 2 ^ w -> ts i < ts j) ->
      ts (2 ^ w) + a1.natAbs ≤ M ->
      (forall k s : Nat, k ≤ 2 ^ w -> s ≤ M -> spanParityDf a1 b1 tap1 (ts k + s) = spanParityDf a1 b1 tap1 (ts 0 + s)) ->
      (forall k s : Nat, k ≤ 2 ^ w -> s ≤ M -> spanParityDf a2 b2 tap2 (ts k + s) = spanParityDf a2 b2 tap2 (ts 0 + s)) ->
      False) ∧
    (forall (P n : Nat), 0 < P ->
      exists t : Nat, n ≤ t ∧ t < 2 * n + (2 ^ (w + 1)) * P + a1.natAbs ∧
        (spanParityDf a1 b1 tap1 (t + P) ≠ spanParityDf a1 b1 tap1 t ∨
         spanParityDf a2 b2 tap2 (t + P) ≠ spanParityDf a2 b2 tap2 t)) := by
  dsimp only
  have hmulti : forall (ts : Nat -> Nat) (M : Nat),
      (forall i j : Nat, i < j -> j ≤ 2 ^ (b2 - a1 - 1).toNat -> ts i < ts j) ->
      ts (2 ^ (b2 - a1 - 1).toNat) + a1.natAbs ≤ M ->
      (forall k s : Nat, k ≤ 2 ^ (b2 - a1 - 1).toNat -> s ≤ M -> spanParityDf a1 b1 tap1 (ts k + s) = spanParityDf a1 b1 tap1 (ts 0 + s)) ->
      (forall k s : Nat, k ≤ 2 ^ (b2 - a1 - 1).toNat -> s ≤ M -> spanParityDf a2 b2 tap2 (ts k + s) = spanParityDf a2 b2 tap2 (ts 0 + s)) ->
      False := by
    intro ts M hmono hM hm1 hm2
    by_cases hadj : b2 = a1 + 1
    · have hw0 : (b2 - a1 - 1).toNat = 0 := by omega
      have he1 : a1 = b1 := by omega
      have he2 : a2 = b2 := by omega
      subst he1 he2
      have hpow : 2 ^ (a2 - a1 - 1).toNat = 1 := by rw [hw0]
      have h01 : ts 0 < ts 1 := hmono 0 1 (by decide) (by omega)
      have hM1 : ts 1 + a1.natAbs ≤ M := by rw [hpow] at hM; exact hM
      have hc0 : forall s : Nat, s ≤ M -> cell (ts 0 + s) a1 = cell (ts 1 + s) a1 := by
        intro s hs; rw [← spanParityDf_singleton a1 tap1, ← spanParityDf_singleton a1 tap1]
        exact (hm1 1 s (by omega) hs).symm
      have hc1 : forall s : Nat, s ≤ M -> cell (ts 0 + s) (a1 + 1) = cell (ts 1 + s) (a1 + 1) := by
        intro s hs; rw [← hadj, ← spanParityDf_singleton a2 tap2, ← spanParityDf_singleton a2 tap2]
        exact (hm2 1 s (by omega) hs).symm
      exact two_adj_cols_window_contradiction_qd a1 h01 hM1 hc0 hc1
    · let w : Nat := (b2 - a1 - 1).toNat
      obtain ⟨u, v, huv, hv_b, hstrip⟩ := pigeonhole w (fun k => openStripQd a1 b2 (ts k))
        (fun k => openStripQd_length a1 b2 (ts k))
      have hv_le : v ≤ 2 ^ (b2 - a1 - 1).toNat := by dsimp only [w] at hv_b; omega
      have htu_lt : ts u < ts v := hmono u v huv hv_le
      have htv_le : ts v ≤ ts (2 ^ (b2 - a1 - 1).toNat) := by
        by_cases he : v = 2 ^ (b2 - a1 - 1).toNat
        · rw [he]; exact Nat.le_refl _
        · exact Nat.le_of_lt (hmono v (2 ^ (b2 - a1 - 1).toNat) (by omega) (Nat.le_refl _))
      have hall := non_nested_strip_bounded_agree_qd h1 h2 ha hb tap1 tap2 (M := M) hstrip
        (fun r hr => (hm1 u r (by omega) hr).trans (hm1 v r hv_le hr).symm)
        (fun r hr => (hm2 u r (by omega) hr).trans (hm2 v r hv_le hr).symm)
      exact two_adj_cols_window_contradiction_qd a1 htu_lt (by omega)
        (fun s hs => hall s hs a1 (Int.le_refl _) (by omega))
        (fun s hs => hall s hs (a1 + 1) (by omega) (by omega))
  refine ⟨hmulti, fun P n hP => ?_⟩
  apply Classical.byContradiction; intro hno
  let w : Nat := (b2 - a1 - 1).toNat
  have hclean : forall t : Nat, n ≤ t -> t < 2 * n + (2 ^ (w + 1)) * P + a1.natAbs ->
      spanParityDf a1 b1 tap1 (t + P) = spanParityDf a1 b1 tap1 t ∧
      spanParityDf a2 b2 tap2 (t + P) = spanParityDf a2 b2 tap2 t := by
    intro t htn hthi
    refine ⟨Classical.byContradiction fun hne1 => hno ⟨t, htn, hthi, Or.inl hne1⟩,
            Classical.byContradiction fun hne2 => hno ⟨t, htn, hthi, Or.inr hne2⟩⟩
  let ts : Nat -> Nat := fun k => n + k * P
  let M : Nat := ts (2 ^ w) + a1.natAbs
  have hpow_succ : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
  have hshift : forall k : Nat, k ≤ 2 ^ w -> forall s : Nat, s ≤ M ->
      spanParityDf a1 b1 tap1 (ts k + s) = spanParityDf a1 b1 tap1 (ts 0 + s) ∧
      spanParityDf a2 b2 tap2 (ts k + s) = spanParityDf a2 b2 tap2 (ts 0 + s) := by
    intro k; induction k with
    | zero => intro _ s _; exact ⟨rfl, rfl⟩
    | succ k' ih =>
      intro hk s hs
      have ih' := ih (by omega) s hs
      have ht_lo : n ≤ ts k' + s := by dsimp only [ts]; omega
      have hk_mul : k' * P + P ≤ (2 ^ w) * P := by
        have := Nat.mul_le_mul_right P (show k' + 1 ≤ 2 ^ w by omega); rwa [Nat.add_mul, Nat.one_mul] at this
      have ht_hi : ts k' + s < 2 * n + (2 ^ (w + 1)) * P + a1.natAbs := by
        dsimp only [ts, M] at hs ⊢; rw [hpow_succ, Nat.add_mul]; omega
      have hstep := hclean (ts k' + s) ht_lo ht_hi
      have hidx : ts (k' + 1) + s = ts k' + s + P := by dsimp only [ts]; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hidx, hstep.1, hstep.2]; exact ih'
  exact hmulti ts M
    (fun i j hij _ => by dsimp only [ts]; have := Nat.mul_lt_mul_of_pos_right hij hP; omega)
    (Nat.le_refl M)
    (fun k s hk hs => (hshift k hk s hs).1)
    (fun k s hk hs => (hshift k hk s hs).2)

def countIndQd (d : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => countIndQd d n + (if d n then 1 else 0)

def pairDefectIndQd (f g : Nat -> Bool) (P t : Nat) : Bool :=
  (f (t + P) != f t) || (g (t + P) != g t)

def pairDefectCountQd (f g : Nat -> Bool) (P N : Nat) : Nat :=
  countIndQd (pairDefectIndQd f g P) N

def doublingHorizonQd (K : Nat) : Nat -> Nat
  | 0 => 0
  | r + 1 => 2 * doublingHorizonQd K r + K

private theorem countIndQd_mono (d : Nat -> Bool) (a : Nat) :
    forall b : Nat, a ≤ b -> countIndQd d a ≤ countIndQd d b
  | 0, hab => by
    have ha0 : a = 0 := by omega
    rw [ha0]; exact Nat.le_refl _
  | b + 1, hab => by
    by_cases he : a = b + 1
    · rw [he]; exact Nat.le_refl _
    · have ih := countIndQd_mono d a b (by omega)
      dsimp only [countIndQd]
      cases d b <;> omega

private theorem countIndQd_jump_of_witness (d : Nat -> Bool) {A t B : Nat}
    (hAt : A ≤ t) (htB : t < B) (hd : d t = true) :
    countIndQd d A + 1 ≤ countIndQd d B := by
  have h1 : countIndQd d A ≤ countIndQd d t := countIndQd_mono d A t hAt
  have h2 : countIndQd d (t + 1) = countIndQd d t + 1 := by dsimp only [countIndQd]; rw [hd]; rfl
  have h3 : countIndQd d (t + 1) ≤ countIndQd d B := countIndQd_mono d (t + 1) B (by omega)
  omega

private theorem doublingHorizonQd_add_le (K : Nat) :
    forall r : Nat, doublingHorizonQd K r + K ≤ (2 ^ r) * K
  | 0 => by dsimp only [doublingHorizonQd]; rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
  | r + 1 => by
    have ih := doublingHorizonQd_add_le K r
    dsimp only [doublingHorizonQd]
    have h2 : 2 * (doublingHorizonQd K r + K) ≤ 2 * ((2 ^ r) * K) := Nat.mul_le_mul_left 2 ih
    have hlhs : 2 * doublingHorizonQd K r + K + K = 2 * (doublingHorizonQd K r + K) := by
      rw [Nat.mul_add]; omega
    have hrhs : (2 ^ (r + 1)) * K = 2 * ((2 ^ r) * K) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
    rw [hlhs, hrhs]; exact h2

private theorem log_ladder_of_doubling_defect_qd {d : Nat -> Bool} {K : Nat}
    (hwin : forall n : Nat, exists t : Nat, n ≤ t ∧ t < 2 * n + K ∧ d t = true) :
    forall r : Nat, r ≤ countIndQd d (doublingHorizonQd K r) ∧ doublingHorizonQd K r ≤ (2 ^ r) * K
  | 0 => ⟨Nat.zero_le _, by have := doublingHorizonQd_add_le K 0; omega⟩
  | r + 1 => by
    obtain ⟨ih_c, _⟩ := log_ladder_of_doubling_defect_qd hwin r
    obtain ⟨t, hlo, hhi, hdt⟩ := hwin (doublingHorizonQd K r)
    have hjump := countIndQd_jump_of_witness d hlo (B := doublingHorizonQd K (r + 1)) (by dsimp only [doublingHorizonQd]; exact hhi) hdt
    have hhor := doublingHorizonQd_add_le K (r + 1)
    exact ⟨by omega, by omega⟩

private theorem pairDefectIndQd_true_of_ne {f g : Nat -> Bool} {P t : Nat}
    (hne : f (t + P) ≠ f t ∨ g (t + P) ≠ g t) : pairDefectIndQd f g P t = true := by
  unfold pairDefectIndQd
  rcases hne with h1 | h2
  · cases hfa : f (t + P) <;> cases hfb : f t <;> simp_all
  · cases hga : g (t + P) <;> cases hgb : g t <;> simp_all

/-- Unconditional logarithmic (`Omega(log N)`) defect accumulation for all non-nested `F_2`
parity masks, shift-invariant `F_2` filter translates, horizontal `xorBond` pairs, and
`(cell . j, xorBondDf k)` pairs across `Z x Z`
(`unconditional_logarithmic_defect_growth_masks_translates_and_xorBonds`). -/
theorem unconditional_logarithmic_defect_growth_masks_translates_and_xorBonds (P : Nat) (hP : 0 < P) :
    (forall {a1 b1 a2 b2 : Int}, a1 ≤ b1 -> a2 ≤ b2 -> a1 < a2 -> b1 < b2 ->
      forall (tap1 tap2 : Int -> Bool) (r : Nat),
        let K := (2 ^ (((b2 - a1 - 1).toNat) + 1)) * P + a1.natAbs
        r ≤ pairDefectCountQd (spanParityDf a1 b1 tap1) (spanParityDf a2 b2 tap2) P (doublingHorizonQd K r) ∧
        doublingHorizonQd K r ≤ (2 ^ r) * K) ∧
    (forall (j k : Int), j ≠ k -> forall r : Nat,
      let K := (2 ^ (((max j k - min j k).toNat) + 1)) * P + (min j k).natAbs
      r ≤ pairDefectCountQd (xorBondDf j) (xorBondDf k) P (doublingHorizonQd K r)) ∧
    (forall (j k : Int) (r : Nat),
      let K := (2 ^ (((max (k + 1) j - min k j).toNat) + 1)) * P + (min k j).natAbs + P
      r ≤ pairDefectCountQd (fun t => cell t j) (xorBondDf k) P (doublingHorizonQd K r)) := by
  have hmask : forall {a1 b1 a2 b2 : Int}, a1 ≤ b1 -> a2 ≤ b2 -> a1 < a2 -> b1 < b2 ->
      forall (tap1 tap2 : Int -> Bool) (r : Nat),
        let K := (2 ^ (((b2 - a1 - 1).toNat) + 1)) * P + a1.natAbs
        r ≤ pairDefectCountQd (spanParityDf a1 b1 tap1) (spanParityDf a2 b2 tap2) P (doublingHorizonQd K r) ∧
        doublingHorizonQd K r ≤ (2 ^ r) * K := by
    intro a1 b1 a2 b2 h1 h2 ha hb tap1 tap2 r; dsimp only
    apply log_ladder_of_doubling_defect_qd
    intro n
    obtain ⟨t, hlo, hhi, hne⟩ := (multi_window_and_doubling_defect_non_nested_f2_masks h1 h2 ha hb tap1 tap2).2 P n hP
    exact ⟨t, hlo, by omega, pairDefectIndQd_true_of_ne hne⟩
  have hxor : forall (j k : Int), j ≠ k -> forall r : Nat,
      let K := (2 ^ (((max j k - min j k).toNat) + 1)) * P + (min j k).natAbs
      r ≤ pairDefectCountQd (xorBondDf j) (xorBondDf k) P (doublingHorizonQd K r) := by
    intro j k hjk r; dsimp only
    apply (log_ladder_of_doubling_defect_qd ?_ r).1
    intro n
    have heq : forall x : Int, xorBondDf x = spanParityDf x (x + 1) (fun _ => false) := by
      intro x; funext t; exact (spanParityDf_xorBond x _ t).symm
    by_cases hlt : j < k
    · obtain ⟨t, hlo, hhi, hne⟩ := (multi_window_and_doubling_defect_non_nested_f2_masks
        (a1 := j) (b1 := j + 1) (a2 := k) (b2 := k + 1) (by omega) (by omega) hlt (by omega) (fun _ => false) (fun _ => false)).2 P n hP
      rw [← heq j, ← heq k] at hne
      have hK : ((k + 1 - j - 1).toNat) = (max j k - min j k).toNat ∧ j.natAbs = (min j k).natAbs := by
        rw [Int.max_eq_right (by omega), Int.min_eq_left (by omega)]; exact ⟨by omega, rfl⟩
      rw [hK.1, hK.2] at hhi
      exact ⟨t, hlo, by omega, pairDefectIndQd_true_of_ne hne⟩
    · have hgt : k < j := by omega
      obtain ⟨t, hlo, hhi, hne⟩ := (multi_window_and_doubling_defect_non_nested_f2_masks
        (a1 := k) (b1 := k + 1) (a2 := j) (b2 := j + 1) (by omega) (by omega) hgt (by omega) (fun _ => false) (fun _ => false)).2 P n hP
      rw [← heq k, ← heq j] at hne
      have hK : ((j + 1 - k - 1).toNat) = (max j k - min j k).toNat ∧ k.natAbs = (min j k).natAbs := by
        rw [Int.max_eq_left (by omega), Int.min_eq_right (by omega)]; exact ⟨by omega, rfl⟩
      rw [hK.1, hK.2] at hhi
      exact ⟨t, hlo, by omega, pairDefectIndQd_true_of_ne hne.symm⟩
  refine ⟨hmask, hxor, fun j k r => ?_⟩
  dsimp only
  apply (log_ladder_of_doubling_defect_qd ?_ r).1
  intro n
  let K := (2 ^ (((max (k + 1) j - min k j).toNat) + 1)) * P + (min k j).natAbs + P
  have h1pow : 1 ≤ 2 ^ (((max (k + 1) j - min k j).toNat) + 1) := Nat.one_le_pow _ 2 (by decide)
  by_cases hlt : j < k
  · obtain ⟨t, hlo, hhi, hne⟩ := (multi_window_and_doubling_defect_non_nested_f2_masks
      (a1 := j) (b1 := j) (a2 := k) (b2 := k + 1) (Int.le_refl j) (by omega) hlt (by omega) (fun _ => false) (fun _ => false)).2 P n hP
    have h1 : spanParityDf j j (fun _ => false) = (fun t => cell t j) := funext (spanParityDf_singleton j _)
    have h2 : spanParityDf k (k + 1) (fun _ => false) = xorBondDf k := funext (spanParityDf_xorBond k _)
    rw [h1, h2] at hne
    have hle_exp : (k + 1 - j - 1).toNat + 1 ≤ (max (k + 1) j - min k j).toNat + 1 := by
      rw [Int.max_eq_left (by omega), Int.min_eq_right (by omega)]; omega
    have hpow_le : 2 ^ ((k + 1 - j - 1).toNat + 1) ≤ 2 ^ ((max (k + 1) j - min k j).toNat + 1) :=
      Nat.pow_le_pow_right (by decide) hle_exp
    have hmul_le := Nat.mul_le_mul_right P hpow_le
    have hmin_eq : j.natAbs = (min k j).natAbs := by rw [Int.min_eq_right (by omega)]
    exact ⟨t, hlo, by omega, pairDefectIndQd_true_of_ne hne⟩
  · by_cases heq0 : j = k
    · subst heq0
      apply Classical.byContradiction; intro hno
      have hclean : forall s : Nat, s ≤ (n + P) + j.natAbs ->
          cell (n + s) j = cell (n + P + s) j ∧ cell (n + s) (j + 1) = cell (n + P + s) (j + 1) := by
        intro s hs
        have hlt_K : n + s < 2 * n + K := by
          have hP_le : P ≤ (2 ^ (((max (j + 1) j - min j j).toNat) + 1)) * P := by
            have := Nat.mul_le_mul_right P h1pow; rwa [Nat.one_mul] at this
          have hmin_j : (min j j).natAbs = j.natAbs := by rw [Int.min_self]
          dsimp only [K]; omega
        have hc : cell (n + s + P) j = cell (n + s) j :=
          Classical.byContradiction fun hne => hno ⟨n + s, by omega, hlt_K, pairDefectIndQd_true_of_ne (Or.inl hne)⟩
        have hb : xorBondDf j (n + s + P) = xorBondDf j (n + s) :=
          Classical.byContradiction fun hne => hno ⟨n + s, by omega, hlt_K, pairDefectIndQd_true_of_ne (Or.inr hne)⟩
        rw [show n + P + s = n + s + P by omega]
        refine ⟨hc.symm, ?_⟩
        have hx1 : forall u : Nat, cell u (j + 1) = xor (cell u j) (xorBondDf j u) := by
          intro u; unfold xorBondDf; exact (xor_cancel_left_qd _ _).symm
        rw [hx1 (n + s), hx1 (n + s + P), hc, hb]
      exact two_adj_cols_window_contradiction_qd j (by omega : n < n + P) (Nat.le_refl _)
        (fun s hs => (hclean s hs).1) (fun s hs => (hclean s hs).2)
    · by_cases heq1 : j = k + 1
      · subst heq1
        apply Classical.byContradiction; intro hno
        have hclean : forall s : Nat, s ≤ (n + P) + k.natAbs ->
            cell (n + s) k = cell (n + P + s) k ∧ cell (n + s) (k + 1) = cell (n + P + s) (k + 1) := by
          intro s hs
          have hlt_K : n + s < 2 * n + K := by
            have hP_le : P ≤ (2 ^ (((max (k + 1) (k + 1) - min k (k + 1)).toNat) + 1)) * P := by
              have := Nat.mul_le_mul_right P h1pow; rwa [Nat.one_mul] at this
            have hmin_k : (min k (k + 1)).natAbs = k.natAbs := by rw [Int.min_eq_left (by omega)]
            dsimp only [K]; omega
          have hc : cell (n + s + P) (k + 1) = cell (n + s) (k + 1) :=
            Classical.byContradiction fun hne => hno ⟨n + s, by omega, hlt_K, pairDefectIndQd_true_of_ne (Or.inl hne)⟩
          have hb : xorBondDf k (n + s + P) = xorBondDf k (n + s) :=
            Classical.byContradiction fun hne => hno ⟨n + s, by omega, hlt_K, pairDefectIndQd_true_of_ne (Or.inr hne)⟩
          rw [show n + P + s = n + s + P by omega]
          refine ⟨?_, hc.symm⟩
          have hx0 : forall u : Nat, cell u k = xor (xorBondDf k u) (cell u (k + 1)) := by
            intro u; unfold xorBondDf; exact (xor_cancel_right_qd _ _).symm
          rw [hx0 (n + s), hx0 (n + s + P), hc, hb]
        exact two_adj_cols_window_contradiction_qd k (by omega : n < n + P) (Nat.le_refl _)
          (fun s hs => (hclean s hs).1) (fun s hs => (hclean s hs).2)
      · have hgt : k + 1 < j := by omega
        obtain ⟨t, hlo, hhi, hne⟩ := (multi_window_and_doubling_defect_non_nested_f2_masks
          (a1 := k) (b1 := k + 1) (a2 := j) (b2 := j) (by omega) (Int.le_refl j) (by omega) hgt (fun _ => false) (fun _ => false)).2 P n hP
        have h1 : spanParityDf k (k + 1) (fun _ => false) = xorBondDf k := funext (spanParityDf_xorBond k _)
        have h2 : spanParityDf j j (fun _ => false) = (fun t => cell t j) := funext (spanParityDf_singleton j _)
        rw [h1, h2] at hne
        have hle_exp : (j - k - 1).toNat + 1 ≤ (max (k + 1) j - min k j).toNat + 1 := by
          rw [Int.max_eq_right (by omega), Int.min_eq_left (by omega)]; omega
        have hpow_le : 2 ^ ((j - k - 1).toNat + 1) ≤ 2 ^ ((max (k + 1) j - min k j).toNat + 1) :=
          Nat.pow_le_pow_right (by decide) hle_exp
        have hmul_le := Nat.mul_le_mul_right P hpow_le
        have hmin_eq : k.natAbs = (min k j).natAbs := by rw [Int.min_eq_left (by omega)]
        exact ⟨t, hlo, by omega, pairDefectIndQd_true_of_ne hne.symm⟩

/-! ### 4. Bounded-Rank Plateau Pigeonhole & Finitary Chiral Bond Window Deadlines (Headlines 4 & 5) -/

def or3DefectIndQd (x : Int) (P t : Nat) : Bool :=
  (orBondDf x (t + P) != orBondDf x t) || (orBondDf (x + 1) (t + P) != orBondDf (x + 1) t) ||
  (orBondDf (x + 2) (t + P) != orBondDf (x + 2) t)

def void3DefectIndQd (x : Int) (P t : Nat) : Bool :=
  (voidBondDf x (t + P) != voidBondDf x t) || (voidBondDf (x + 1) (t + P) != voidBondDf (x + 1) t) ||
  (voidBondDf (x + 2) (t + P) != voidBondDf (x + 2) t)

def sink3DefectIndQd (x : Int) (P t : Nat) : Bool :=
  (sinkBondDf x (t + P) != sinkBondDf x t) || (sinkBondDf (x + 1) (t + P) != sinkBondDf (x + 1) t) ||
  (sinkBondDf (x + 2) (t + P) != sinkBondDf (x + 2) t)

def source4DefectIndQd (x : Int) (P t : Nat) : Bool :=
  (sourceBondDf x (t + P) != sourceBondDf x t) || (sourceBondDf (x + 1) (t + P) != sourceBondDf (x + 1) t) ||
  (sourceBondDf (x + 2) (t + P) != sourceBondDf (x + 2) t) || (sourceBondDf (x + 3) (t + P) != sourceBondDf (x + 3) t)

def checkMaxRankQd (w maxR dat : Nat) : Bool :=
  let N := 2 ^ w
  (List.range N).all fun a => (List.range N).all fun b =>
    decide (getRkDf dat N a b ≤ maxR)

theorem cert_or3_max50_qd : checkMaxRankQd 4 50 rkOr3DataDf = true := by decide +kernel
theorem cert_sink3_max33_qd : checkMaxRankQd 4 33 rkSink3DataDf = true := by decide +kernel
theorem cert_source4_max120_qd : checkMaxRankQd 5 120 rkSource4DataDf = true := by decide +kernel

def rankDeadlineQd (K : Nat) : Nat -> Nat -> Nat
  | 0, T => T
  | d + 1, T => rankDeadlineQd K d (2 * T + K)

def iterRankHorizonQd (K d : Nat) : Nat -> Nat
  | 0 => 0
  | r + 1 => rankDeadlineQd K d (iterRankHorizonQd K d r) + 1

private theorem le_rankDeadlineQd (K : Nat) : forall (d T : Nat), T ≤ rankDeadlineQd K d T
  | 0, _ => Nat.le_refl _
  | d + 1, T => Nat.le_trans (by omega : T ≤ 2 * T + K) (le_rankDeadlineQd K d (2 * T + K))

private theorem maxRank_of_checkMaxRankQd {w maxR dat : Nat}
    (hm : checkMaxRankQd w maxR dat = true) {a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    getRkDf dat (2 ^ w) a b ≤ maxR := by
  have hA := List.all_eq_true.1 hm a (List.mem_range.2 ha)
  have hB := List.all_eq_true.1 hA b (List.mem_range.2 hb)
  exact of_decide_eq_true hB

private theorem localOK_of_checkCertDf_qd {w : Nat} {obs : Nat -> Nat} {dat : Nat}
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

private theorem plateau_drop_or_contradiction_qd {w : Nat} {obs : Nat -> Nat} {dat : Nat}
    (hcert : checkCertDf w obs dat = true) (x : Int) {A : Nat -> Nat} {P : Nat} (hP : 0 < P)
    (hAlt : forall t : Nat, A t < 2 ^ w)
    (hb0 : forall t : Nat, (A t).testBit 0 = cell t x)
    (hb1 : forall t : Nat, (A t).testBit 1 = cell t (x + 1))
    (hstep : forall t : Nat, exists l r : Bool, A (t + 1) = shiftWDf w (A t) l r) :
    let K := P + x.natAbs + 1
    forall B S : Nat, getRkDf dat (2 ^ w) (A S) (A (S + P)) ≤ B ->
      (forall t : Nat, S ≤ t -> t ≤ rankDeadlineQd K (B + 1) S -> obs (A t) = obs (A (t + P))) -> False := by
  intro K B; induction B with
  | zero =>
    intro S hrk0 hobs
    dsimp only [rankDeadlineQd] at hobs
    let L : Nat := S + P + x.natAbs
    have hSLK : 2 * S + K = S + L + 1 := by dsimp only [K, L]; omega
    have hok : forall s : Nat, s ≤ L -> localOKDf dat (2 ^ w) (A (S + s)) (A (S + s + P)) (A (S + s + 1)) (A (S + s + P + 1)) = true := by
      intro s hs
      obtain ⟨l, r, h1⟩ := hstep (S + s)
      obtain ⟨L0, R0, h2⟩ := hstep (S + s + P)
      have ho1 := hobs (S + s) (by omega) (by omega)
      have ho2 : obs (shiftWDf w (A (S + s)) l r) = obs (shiftWDf w (A (S + s + P)) L0 R0) := by
        rw [← h1, ← h2, show S + s + P + 1 = (S + s + 1) + P by omega]; exact hobs (S + s + 1) (by omega) (by omega)
      have hloc := localOK_of_checkCertDf_qd hcert (hAlt (S + s)) (hAlt (S + s + P)) l r L0 R0 ho1 ho2
      rwa [← h1, ← h2] at hloc
    have hrk_zero : forall s : Nat, s ≤ L + 1 -> getRkDf dat (2 ^ w) (A (S + s)) (A (S + s + P)) = 0 := by
      intro s; induction s with
      | zero => intro _; simpa using Nat.eq_zero_of_le_zero hrk0
      | succ s' ih =>
        intro hs
        have hloc := hok s' (by omega)
        unfold localOKDf at hloc; simp only [Bool.and_eq_true] at hloc
        have hle := of_decide_eq_true hloc.1
        have ih' := ih (by omega)
        rw [show S + (s' + 1) = S + s' + 1 by omega, show S + s' + 1 + P = S + s' + P + 1 by omega]; omega
    have hplat : forall s : Nat, s ≤ L ->
        pair01EqDf (A (S + s)) (A (S + s + P)) = pair01EqDf (A (S + s + 1)) (A (S + s + P + 1)) ∧
        (pair01EqDf (A (S + s)) (A (S + s + P)) = false ->
          (A (S + s)).testBit 0 = (A (S + s + 1)).testBit 0 ∧ (A (S + s)).testBit 1 = (A (S + s + 1)).testBit 1) := by
      intro s hs
      have hloc := hok s hs
      unfold localOKDf at hloc; dsimp only at hloc
      have hz1 := hrk_zero s (by omega)
      have hz2 : getRkDf dat (2 ^ w) (A (S + s + 1)) (A (S + s + P + 1)) = 0 := by
        have := hrk_zero (s + 1) (by omega); rwa [show S + (s + 1) = S + s + 1 by omega, show S + s + 1 + P = S + s + P + 1 by omega] at this
      rw [hz1, hz2] at hloc; simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hloc
      refine ⟨hloc.2.1, fun hmf => ?_⟩
      have h22 := hloc.2.2; rw [hmf, Bool.false_or] at h22; simp only [Bool.and_eq_true, beq_iff_eq] at h22; exact h22
    have hm_const : forall s : Nat, s ≤ L -> pair01EqDf (A (S + s)) (A (S + s + P)) = pair01EqDf (A S) (A (S + P)) := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s' ih =>
        intro hs
        rw [show S + (s' + 1) = S + s' + 1 by omega, show S + s' + 1 + P = S + s' + P + 1 by omega]
        rw [← (hplat s' (by omega)).1]; exact ih (by omega)
    cases hm0 : pair01EqDf (A S) (A (S + P)) with
    | true =>
      have hc : forall s : Nat, s ≤ L -> cell (S + s) x = cell (S + P + s) x ∧ cell (S + s) (x + 1) = cell (S + P + s) (x + 1) := by
        intro s hs
        have hms := hm_const s hs; rw [hm0] at hms
        unfold pair01EqDf at hms; simp only [Bool.and_eq_true, beq_iff_eq] at hms
        rw [hb0 (S + s), hb0 (S + s + P), hb1 (S + s), hb1 (S + s + P), show S + s + P = S + P + s by omega] at hms
        exact hms
      exact two_adj_cols_window_contradiction_qd x (by omega : S < S + P) (Nat.le_refl L) (fun s hs => (hc s hs).1) (fun s hs => (hc s hs).2)
    | false =>
      have hc : forall s : Nat, s ≤ L -> cell (S + s) x = cell (S + 1 + s) x ∧ cell (S + s) (x + 1) = cell (S + 1 + s) (x + 1) := by
        intro s hs
        have hms := hm_const s hs; rw [hm0] at hms
        have hr := (hplat s hs).2 hms
        rw [hb0 (S + s), hb0 (S + s + 1), hb1 (S + s), hb1 (S + s + 1), show S + s + 1 = S + 1 + s by omega] at hr
        exact hr
      exact two_adj_cols_window_contradiction_qd x (by omega : S < S + 1) (by dsimp only [L]; omega) (fun s hs => (hc s hs).1) (fun s hs => (hc s hs).2)
  | succ B' ih =>
    intro S hrkB hobs
    let S1 : Nat := 2 * S + K
    have hrd_step : rankDeadlineQd K (B' + 1 + 1) S = rankDeadlineQd K (B' + 1) S1 := rfl
    rw [hrd_step] at hobs
    have hS1_le : S1 ≤ rankDeadlineQd K (B' + 1) S1 := le_rankDeadlineQd K (B' + 1) S1
    by_cases hdrop : getRkDf dat (2 ^ w) (A S1) (A (S1 + P)) ≤ B'
    · exact ih S1 hdrop (fun t hlo hhi => hobs t (by dsimp only [S1] at hlo; omega) hhi)
    · let L : Nat := S + P + x.natAbs
      have hSL1 : S1 = S + L + 1 := by dsimp only [S1, K, L]; omega
      have hok : forall s : Nat, s ≤ L -> localOKDf dat (2 ^ w) (A (S + s)) (A (S + s + P)) (A (S + s + 1)) (A (S + s + P + 1)) = true := by
        intro s hs
        obtain ⟨l, r, h1⟩ := hstep (S + s)
        obtain ⟨L0, R0, h2⟩ := hstep (S + s + P)
        have ho1 := hobs (S + s) (by omega) (by omega)
        have ho2 : obs (shiftWDf w (A (S + s)) l r) = obs (shiftWDf w (A (S + s + P)) L0 R0) := by
          rw [← h1, ← h2, show S + s + P + 1 = (S + s + 1) + P by omega]; exact hobs (S + s + 1) (by omega) (by omega)
        have hloc := localOK_of_checkCertDf_qd hcert (hAlt (S + s)) (hAlt (S + s + P)) l r L0 R0 ho1 ho2
        rwa [← h1, ← h2] at hloc
      have hmono_seg : forall a b : Nat, a ≤ b -> b ≤ L + 1 ->
          getRkDf dat (2 ^ w) (A (S + b)) (A (S + b + P)) ≤ getRkDf dat (2 ^ w) (A (S + a)) (A (S + a + P)) := by
        intro a b; induction b with
        | zero =>
          intro hab _
          have ha0 : a = 0 := by omega
          rw [ha0]; exact Nat.le_refl _
        | succ b' ihb =>
          intro hab hbL
          by_cases he : a = b' + 1
          · rw [he]; exact Nat.le_refl _
          · have hloc := hok b' (by omega)
            unfold localOKDf at hloc; simp only [Bool.and_eq_true] at hloc
            have hstep_le := of_decide_eq_true hloc.1
            have ihb' := ihb (by omega) (by omega)
            rw [show S + (b' + 1) = S + b' + 1 by omega, show S + b' + 1 + P = S + b' + P + 1 by omega]; omega
      have hrk_const : forall s : Nat, s ≤ L + 1 -> getRkDf dat (2 ^ w) (A (S + s)) (A (S + s + P)) = B' + 1 := by
        intro s hs
        have h1 := hmono_seg 0 s (Nat.zero_le s) hs; simp only [Nat.add_zero] at h1
        have h2 := hmono_seg s (L + 1) hs (Nat.le_refl _)
        rw [show S + (L + 1) = S1 by omega] at h2; omega
      have hplat : forall s : Nat, s ≤ L ->
          pair01EqDf (A (S + s)) (A (S + s + P)) = pair01EqDf (A (S + s + 1)) (A (S + s + P + 1)) ∧
          (pair01EqDf (A (S + s)) (A (S + s + P)) = false ->
            (A (S + s)).testBit 0 = (A (S + s + 1)).testBit 0 ∧ (A (S + s)).testBit 1 = (A (S + s + 1)).testBit 1) := by
        intro s hs
        have hloc := hok s hs; unfold localOKDf at hloc; dsimp only at hloc
        have hc1 := hrk_const s (by omega)
        have hc2 : getRkDf dat (2 ^ w) (A (S + s + 1)) (A (S + s + P + 1)) = B' + 1 := by
          have := hrk_const (s + 1) (by omega); rwa [show S + (s + 1) = S + s + 1 by omega, show S + s + 1 + P = S + s + P + 1 by omega] at this
        rw [hc1, hc2] at hloc; simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hloc
        refine ⟨hloc.2.1, fun hmf => ?_⟩
        have h22 := hloc.2.2; rw [hmf, Bool.false_or] at h22; simp only [Bool.and_eq_true, beq_iff_eq] at h22; exact h22
      have hm_const : forall s : Nat, s ≤ L -> pair01EqDf (A (S + s)) (A (S + s + P)) = pair01EqDf (A S) (A (S + P)) := by
        intro s; induction s with
        | zero => intro _; simp
        | succ s' ihs =>
          intro hs
          rw [show S + (s' + 1) = S + s' + 1 by omega, show S + s' + 1 + P = S + s' + P + 1 by omega]
          rw [← (hplat s' (by omega)).1]; exact ihs (by omega)
      cases hm0 : pair01EqDf (A S) (A (S + P)) with
      | true =>
        have hc : forall s : Nat, s ≤ L -> cell (S + s) x = cell (S + P + s) x ∧ cell (S + s) (x + 1) = cell (S + P + s) (x + 1) := by
          intro s hs; have hms := hm_const s hs; rw [hm0] at hms
          unfold pair01EqDf at hms; simp only [Bool.and_eq_true, beq_iff_eq] at hms
          rw [hb0 (S + s), hb0 (S + s + P), hb1 (S + s), hb1 (S + s + P), show S + s + P = S + P + s by omega] at hms; exact hms
        exact two_adj_cols_window_contradiction_qd x (by omega : S < S + P) (Nat.le_refl L) (fun s hs => (hc s hs).1) (fun s hs => (hc s hs).2)
      | false =>
        have hc : forall s : Nat, s ≤ L -> cell (S + s) x = cell (S + 1 + s) x ∧ cell (S + s) (x + 1) = cell (S + 1 + s) (x + 1) := by
          intro s hs; have hms := hm_const s hs; rw [hm0] at hms; have hr := (hplat s hs).2 hms
          rw [hb0 (S + s), hb0 (S + s + 1), hb1 (S + s), hb1 (S + s + 1), show S + s + 1 = S + 1 + s by omega] at hr; exact hr
        exact two_adj_cols_window_contradiction_qd x (by omega : S < S + 1) (by dsimp only [L]; omega) (fun s hs => (hc s hs).1) (fun s hs => (hc s hs).2)

private theorem count_unbounded_of_rankDeadline_qd {ind : Nat -> Bool} {K d : Nat}
    (hwin : forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K d T ∧ ind t = true) :
    forall r : Nat, r ≤ countIndQd ind (iterRankHorizonQd K d r)
  | 0 => Nat.zero_le _
  | r + 1 => by
    have ih := count_unbounded_of_rankDeadline_qd hwin r
    obtain ⟨t, hlo, hhi, hdt⟩ := hwin (iterRankHorizonQd K d r)
    have hj := countIndQd_jump_of_witness ind hlo (B := iterRankHorizonQd K d (r + 1)) (by dsimp only [iterRankHorizonQd]; omega) hdt
    omega

private def packRow4Qd (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
private def row4Qd (x : Int) (t : Nat) : Nat :=
  packRow4Qd (cell t x) (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3))

private theorem row4Qd_props (x : Int) (t : Nat) :
    row4Qd x t < 16 ∧ (row4Qd x t).testBit 0 = cell t x ∧ (row4Qd x t).testBit 1 = cell t (x + 1) ∧
    row4Qd x (t + 1) = shiftWDf 4 (row4Qd x t) (cell t (x - 1)) (cell t (x + 4)) := by
  refine ⟨(by decide : forall b0 b1 b2 b3 : Bool, packRow4Qd b0 b1 b2 b3 < 16) _ _ _ _,
          (by decide : forall b0 b1 b2 b3 : Bool, (packRow4Qd b0 b1 b2 b3).testBit 0 = b0) _ _ _ _,
          (by decide : forall b0 b1 b2 b3 : Bool, (packRow4Qd b0 b1 b2 b3).testBit 1 = b1) _ _ _ _, ?_⟩
  unfold row4Qd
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
    packRow4Qd (rule bm1 b0 b1) (rule b0 b1 b2) (rule b1 b2 b3) (rule b2 b3 b4) =
    shiftWDf 4 (packRow4Qd b0 b1 b2 b3) bm1 b4) _ _ _ _ _ _

private def packRow5Qd (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)
private def row5Qd (x : Int) (t : Nat) : Nat :=
  packRow5Qd (cell t x) (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4))

private theorem row5Qd_props (x : Int) (t : Nat) :
    row5Qd x t < 32 ∧ (row5Qd x t).testBit 0 = cell t x ∧ (row5Qd x t).testBit 1 = cell t (x + 1) ∧
    row5Qd x (t + 1) = shiftWDf 5 (row5Qd x t) (cell t (x - 1)) (cell t (x + 5)) := by
  refine ⟨(by decide : forall b0 b1 b2 b3 b4 : Bool, packRow5Qd b0 b1 b2 b3 b4 < 32) _ _ _ _ _,
          (by decide : forall b0 b1 b2 b3 b4 : Bool, (packRow5Qd b0 b1 b2 b3 b4).testBit 0 = b0) _ _ _ _ _,
          (by decide : forall b0 b1 b2 b3 b4 : Bool, (packRow5Qd b0 b1 b2 b3 b4).testBit 1 = b1) _ _ _ _ _, ?_⟩
  unfold row5Qd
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
    packRow5Qd (rule bm1 b0 b1) (rule b0 b1 b2) (rule b1 b2 b3) (rule b2 b3 b4) (rule b3 b4 b5) =
    shiftWDf 5 (packRow5Qd b0 b1 b2 b3 b4) bm1 b5) _ _ _ _ _ _ _

private theorem bne_false_eq_qd (a b : Bool) (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Unconditional finite-horizon period-`P` defect deadlines and unbounded cumulative defect
counts for three adjacent `OR` bonds (`51` levels), three adjacent `00`-void bonds (`51` levels),
and three adjacent oriented `01` rising-edge bonds (`34` levels) at every site `x : Int`
(`finitary_three_or_void_and_sink_bond_deadlines`). -/
theorem finitary_three_or_void_and_sink_bond_deadlines (x : Int) (P : Nat) (hP : 0 < P) :
    let K := P + x.natAbs + 1
    ((forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K 51 T ∧ or3DefectIndQd x P t = true) ∧
     (forall r : Nat, r ≤ countIndQd (or3DefectIndQd x P) (iterRankHorizonQd K 51 r))) ∧
    ((forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K 51 T ∧ void3DefectIndQd x P t = true) ∧
     (forall r : Nat, r ≤ countIndQd (void3DefectIndQd x P) (iterRankHorizonQd K 51 r))) ∧
    ((forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K 34 T ∧ sink3DefectIndQd x P t = true) ∧
     (forall r : Nat, r ≤ countIndQd (sink3DefectIndQd x P) (iterRankHorizonQd K 34 r))) := by
  dsimp only
  let K := P + x.natAbs + 1
  have hor_win : forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K 51 T ∧ or3DefectIndQd x P t = true := by
    intro T; apply Classical.byContradiction; intro hno
    have hobs_eq : forall u : Nat, obsOr3Df (row4Qd x u) =
        (if orBondDf x u then 1 else 0) + (if orBondDf (x + 1) u then 2 else 0) + (if orBondDf (x + 2) u then 4 else 0) := by
      intro u; unfold row4Qd orBondDf; rw [show x + 1 + 1 = x + 2 by omega, show x + 2 + 1 = x + 3 by omega]
      exact (by decide : forall b0 b1 b2 b3 : Bool, obsOr3Df (packRow4Qd b0 b1 b2 b3) =
        (if (b0 || b1) then 1 else 0) + (if (b1 || b2) then 2 else 0) + (if (b2 || b3) then 4 else 0)) _ _ _ _
    have hobs : forall t : Nat, T ≤ t -> t ≤ rankDeadlineQd K 51 T -> obsOr3Df (row4Qd x t) = obsOr3Df (row4Qd x (t + P)) := by
      intro t hlo hhi
      have hfalse : or3DefectIndQd x P t = false := by
        cases hd : or3DefectIndQd x P t with
        | false => rfl
        | true => exfalso; exact hno ⟨t, hlo, hhi, hd⟩
      unfold or3DefectIndQd at hfalse; simp only [Bool.or_eq_false_iff] at hfalse
      rw [hobs_eq t, hobs_eq (t + P), bne_false_eq_qd _ _ hfalse.1.1, bne_false_eq_qd _ _ hfalse.1.2, bne_false_eq_qd _ _ hfalse.2]
    have hmax := maxRank_of_checkMaxRankQd cert_or3_max50_qd (row4Qd_props x T).1 (row4Qd_props x (T + P)).1
    exact plateau_drop_or_contradiction_qd cert_or3_ok_df x hP (fun t => (row4Qd_props x t).1)
      (fun t => (row4Qd_props x t).2.1) (fun t => (row4Qd_props x t).2.2.1) (fun t => ⟨_, _, (row4Qd_props x t).2.2.2⟩) 50 T hmax hobs
  have hvoid_eq2 : void3DefectIndQd x P = or3DefectIndQd x P := by
    funext t; unfold void3DefectIndQd or3DefectIndQd voidBondDf orBondDf
    have hdm : forall u v : Bool, (!u && !v) = !(u || v) := by intro u v; cases u <;> cases v <;> rfl
    have hbne_not : forall u v : Bool, ((!u) != (!v)) = (u != v) := by intro u v; cases u <;> cases v <;> rfl
    rw [hdm, hdm, hdm, hdm, hdm, hdm, hbne_not, hbne_not, hbne_not]
  have hvoid_win : forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K 51 T ∧ void3DefectIndQd x P t = true := by
    intro T; obtain ⟨t, h1, h2, h3⟩ := hor_win T; rw [← hvoid_eq2] at h3; exact ⟨t, h1, h2, h3⟩
  have hsink_win : forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K 34 T ∧ sink3DefectIndQd x P t = true := by
    intro T; apply Classical.byContradiction; intro hno
    have hobs_eq : forall u : Nat, obsSink3Df (row4Qd x u) =
        (if sinkBondDf x u then 1 else 0) + (if sinkBondDf (x + 1) u then 2 else 0) + (if sinkBondDf (x + 2) u then 4 else 0) := by
      intro u; unfold row4Qd sinkBondDf; rw [show x + 1 + 1 = x + 2 by omega, show x + 2 + 1 = x + 3 by omega]
      exact (by decide : forall b0 b1 b2 b3 : Bool, obsSink3Df (packRow4Qd b0 b1 b2 b3) =
        (if (!b0 && b1) then 1 else 0) + (if (!b1 && b2) then 2 else 0) + (if (!b2 && b3) then 4 else 0)) _ _ _ _
    have hobs : forall t : Nat, T ≤ t -> t ≤ rankDeadlineQd K 34 T -> obsSink3Df (row4Qd x t) = obsSink3Df (row4Qd x (t + P)) := by
      intro t hlo hhi
      have hfalse : sink3DefectIndQd x P t = false := by
        cases hd : sink3DefectIndQd x P t with
        | false => rfl
        | true => exfalso; exact hno ⟨t, hlo, hhi, hd⟩
      unfold sink3DefectIndQd at hfalse; simp only [Bool.or_eq_false_iff] at hfalse
      rw [hobs_eq t, hobs_eq (t + P), bne_false_eq_qd _ _ hfalse.1.1, bne_false_eq_qd _ _ hfalse.1.2, bne_false_eq_qd _ _ hfalse.2]
    have hmax := maxRank_of_checkMaxRankQd cert_sink3_max33_qd (row4Qd_props x T).1 (row4Qd_props x (T + P)).1
    exact plateau_drop_or_contradiction_qd cert_sink3_ok_df x hP (fun t => (row4Qd_props x t).1)
      (fun t => (row4Qd_props x t).2.1) (fun t => (row4Qd_props x t).2.2.1) (fun t => ⟨_, _, (row4Qd_props x t).2.2.2⟩) 33 T hmax hobs
  exact ⟨⟨hor_win, count_unbounded_of_rankDeadline_qd hor_win⟩,
         ⟨hvoid_win, count_unbounded_of_rankDeadline_qd hvoid_win⟩,
         ⟨hsink_win, count_unbounded_of_rankDeadline_qd hsink_win⟩⟩

/-- Unconditional finite-horizon period-`P` defect deadlines (`121` levels) and unbounded
cumulative defect counts for four adjacent oriented `10` falling-edge / source bonds at every
site `x : Int`, together with stationary complementary driven width-3 Rule 30 strip fixed points
(`2 = 010_2` vs `5 = 101_2`) demonstrating why two windows of `(xorBond 0, xorBond 1)` without a
`false` reset can stay permanently anti-synchronized on driven strips
(`finitary_four_source_bond_deadlines_and_two_window_xorBond_sharpness`). -/
theorem finitary_four_source_bond_deadlines_and_two_window_xorBond_sharpness :
    (forall (x : Int) (P : Nat), 0 < P ->
      let K := P + x.natAbs + 1
      (forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K 121 T ∧ source4DefectIndQd x P t = true) ∧
      (forall r : Nat, r ≤ countIndQd (source4DefectIndQd x P) (iterRankHorizonQd K 121 r))) ∧
    (shiftWDf 3 2 true true = 2 ∧ shiftWDf 3 5 false false = 5 ∧
     xor ((2 : Nat).testBit 0) ((2 : Nat).testBit 1) = xor ((5 : Nat).testBit 0) ((5 : Nat).testBit 1) ∧
     xor ((2 : Nat).testBit 1) ((2 : Nat).testBit 2) = xor ((5 : Nat).testBit 1) ((5 : Nat).testBit 2) ∧
     xor ((2 : Nat).testBit 1) ((2 : Nat).testBit 2) = true ∧
     (forall j : Nat, j < 3 -> (2 : Nat).testBit j = !((5 : Nat).testBit j))) := by
  refine ⟨fun x P hP => ?_, by decide⟩
  dsimp only
  let K := P + x.natAbs + 1
  have hsrc_win : forall T : Nat, exists t : Nat, T ≤ t ∧ t ≤ rankDeadlineQd K 121 T ∧ source4DefectIndQd x P t = true := by
    intro T; apply Classical.byContradiction; intro hno
    have hobs_eq : forall u : Nat, obsSource4Df (row5Qd x u) =
        (if sourceBondDf x u then 1 else 0) + (if sourceBondDf (x + 1) u then 2 else 0) +
        (if sourceBondDf (x + 2) u then 4 else 0) + (if sourceBondDf (x + 3) u then 8 else 0) := by
      intro u; unfold row5Qd sourceBondDf
      rw [show x + 1 + 1 = x + 2 by omega, show x + 2 + 1 = x + 3 by omega, show x + 3 + 1 = x + 4 by omega]
      exact (by decide : forall b0 b1 b2 b3 b4 : Bool, obsSource4Df (packRow5Qd b0 b1 b2 b3 b4) =
        (if (b0 && !b1) then 1 else 0) + (if (b1 && !b2) then 2 else 0) +
        (if (b2 && !b3) then 4 else 0) + (if (b3 && !b4) then 8 else 0)) _ _ _ _ _
    have hobs : forall t : Nat, T ≤ t -> t ≤ rankDeadlineQd K 121 T -> obsSource4Df (row5Qd x t) = obsSource4Df (row5Qd x (t + P)) := by
      intro t hlo hhi
      have hfalse : source4DefectIndQd x P t = false := by
        cases hd : source4DefectIndQd x P t with
        | false => rfl
        | true => exfalso; exact hno ⟨t, hlo, hhi, hd⟩
      unfold source4DefectIndQd at hfalse; simp only [Bool.or_eq_false_iff] at hfalse
      rw [hobs_eq t, hobs_eq (t + P), bne_false_eq_qd _ _ hfalse.1.1.1, bne_false_eq_qd _ _ hfalse.1.1.2,
          bne_false_eq_qd _ _ hfalse.1.2, bne_false_eq_qd _ _ hfalse.2]
    have hmax := maxRank_of_checkMaxRankQd cert_source4_max120_qd (row5Qd_props x T).1 (row5Qd_props x (T + P)).1
    exact plateau_drop_or_contradiction_qd cert_source4_ok_df x hP (fun t => (row5Qd_props x t).1)
      (fun t => (row5Qd_props x t).2.1) (fun t => (row5Qd_props x t).2.2.1) (fun t => ⟨_, _, (row5Qd_props x t).2.2.2⟩) 120 T hmax hobs
  exact ⟨hsrc_win, count_unbounded_of_rankDeadline_qd hsrc_win⟩

end Ruliology.CellularAutomata.Rule30QuantitativeBondAndMaskDefects
