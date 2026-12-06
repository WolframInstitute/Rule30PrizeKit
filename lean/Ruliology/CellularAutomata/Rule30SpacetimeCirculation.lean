module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30P2Bridge

/-!
# Two-dimensional Gauss-Green shield circulation, cylindrical seam cancellation, and block-wall correlations

Establishes five universally quantified 2D spacetime shield-circulation and boundary laws in Rule 30:

1. One-step spatial-row shift (`rowShieldXor r0 t0 x0 W = xor (horizXor r0 (t0 + 1) x0 W) (horizXor r0 t0 (x0 - 1) W)`)
   and 2D `H x W` rectangular Gauss-Green divergence (`1 <= W`), equating `rectShieldXor r0 t0 x0 H W`
   to the four-border XOR of `horizXor` at `t0 + H` and `t0` (width `W - 1`) and `vertXor` at
   `x0 + W - 1` and `x0 - 1` (height `H`), together with its multiplicative `sign` identity.
2. Cylindrical ring seam cancellation (`rectShieldXor r0 t0 x0 H W = xor (horizXor r0 (t0 + H) x0 W) (horizXor r0 t0 x0 W)`)
   for any spatially `W`-periodic row (`1 <= W`, `r0 (x + W) = r0 x`), compact-support global parity
   balance on `[A - T, B + T]` (`A <= B`), and the singleton whole-cone negation law
   `horizXor seed T (-T) (2 * T + 1) = ! rectShieldXor seed 0 (-T) T (2 * T + 1)`.
3. Height-`H`, width-`W` (`1 <= W`) vertical-wall block `crossCorr` between column `-W` on `[t0, t0 + H)`
   and column `0` on `[t0 + 1, t0 + H + 1)`, plus equivalence of `Problem2` with `DensityHalf` of the
   XOR of `cell t0 (-W)`, `rowShieldXor seed t0 (1 - W) W`, and the width-`(W - 1)` horizontal caps
   at `t0 + 1` and `t0`.
4. Westward transfer of period `P` (`0 < P` not required; holds for any `P` from threshold `T0`) to
   `evol r0 . (x0 - 1)` from common period `P` of the three 1-bit aggregates `horizXor r0 . x0 (W - 1)`,
   `evol r0 . (x0 + W - 1)`, and `rowShieldXor r0 . x0 W` (`1 <= W`).
5. Causal-diamond null-grid circulation (`diamondShieldXor r0 t0 x0 M L = xor (swNullXor r0 (t0 + L) (x0 + L - 1) M) (swNullXor r0 t0 (x0 - 1) M)`)
   and singleton inward null-segment parity `swNullXor seed m m (m + 1) = xor (diamondShieldXor seed 0 1 (m + 1) m) (decide ((m + 1) % 2 = 1))`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SpacetimeCirculation
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)
open Ruliology.CellularAutomata.Rule30P2Bridge (sign sumTo ones z S crossCorr DensityHalf problem2_iff_densityHalf)
/-! ### 1. 2D Rectangular Gauss-Green Shield Divergence -/

def orShield (r0 : Int -> Bool) (t : Nat) (x : Int) : Bool :=
  evol r0 t x || evol r0 t (x + 1)

def horizXor (r0 : Int -> Bool) (t : Nat) (x0 : Int) : Nat -> Bool
  | 0 => false
  | W + 1 => xor (horizXor r0 t x0 W) (evol r0 t (x0 + (W : Int)))

def vertXor (r0 : Int -> Bool) (t0 : Nat) (x : Int) : Nat -> Bool
  | 0 => false
  | H + 1 => xor (vertXor r0 t0 x H) (evol r0 (t0 + H) x)

def rowShieldXor (r0 : Int -> Bool) (t : Nat) (x0 : Int) : Nat -> Bool
  | 0 => false
  | W + 1 => xor (rowShieldXor r0 t x0 W) (orShield r0 t (x0 + (W : Int)))

def rectShieldXor (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) : Nat -> Nat -> Bool
  | 0, _ => false
  | H + 1, W => xor (rectShieldXor r0 t0 x0 H W) (rowShieldXor r0 (t0 + H) x0 W)

private theorem rule_xor_or_sc (a b d : Bool) : rule a b d = xor a (b || d) := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem xor_self_sc (b : Bool) : xor b b = false := by
  cases b <;> rfl

private theorem xor_false_l_sc (b : Bool) : xor false b = b := by
  cases b <;> rfl

private theorem xor_false_r_sc (b : Bool) : xor b false = b := by
  cases b <;> rfl

private theorem xor_comm_sc (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc_sc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_four_swap_sc (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem sign_xor_mul_sc (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

private theorem gauss_row_bool (h1 h0 e1 e0 : Bool) :
    xor (xor h1 e1) (xor e0 h0) = xor (xor h1 h0) (xor e1 e0) := by
  cases h1 <;> cases h0 <;> cases e1 <;> cases e0 <;> rfl

private theorem gauss_step_bool (hH h0 vE vW hH1 eE eW : Bool) :
    xor (xor (xor hH h0) (xor vE vW)) (xor (xor hH1 hH) (xor eE eW)) =
    xor (xor hH1 h0) (xor (xor vE eE) (xor vW eW)) := by
  cases hH <;> cases h0 <;> cases vE <;> cases vW <;> cases hH1 <;> cases eE <;> cases eW <;> rfl

private theorem evol_step_shield_sc (r0 : Int -> Bool) (t : Nat) (x : Int) :
    orShield r0 t x = xor (evol r0 (t + 1) x) (evol r0 t (x - 1)) := by
  dsimp only [evol, orShield]
  rw [rule_xor_or_sc]
  cases evol r0 t (x - 1) <;> cases (evol r0 t x || evol r0 t (x + 1)) <;> rfl

private theorem rowShieldXor_shifted_horiz (r0 : Int -> Bool) (t : Nat) (x0 : Int) :
    forall W : Nat, rowShieldXor r0 t x0 W = xor (horizXor r0 (t + 1) x0 W) (horizXor r0 t (x0 - 1) W)
  | 0 => rfl
  | W + 1 => by
    dsimp only [rowShieldXor, horizXor]
    rw [rowShieldXor_shifted_horiz r0 t x0 W, evol_step_shield_sc r0 t (x0 + (W : Int)),
        show x0 + (W : Int) - 1 = (x0 - 1) + (W : Int) by omega,
        xor_four_swap_sc]

private theorem horizXor_cons_left (r0 : Int -> Bool) (t : Nat) (x0 : Int) :
    forall m : Nat, horizXor r0 t (x0 - 1) (m + 1) = xor (evol r0 t (x0 - 1)) (horizXor r0 t x0 m)
  | 0 => by dsimp only [horizXor]; rw [Int.ofNat_zero, Int.add_zero, xor_false_l_sc, xor_false_r_sc]
  | m + 1 => by
    have ih := horizXor_cons_left r0 t x0 m
    have hstep : horizXor r0 t (x0 - 1) (m + 2) = xor (horizXor r0 t (x0 - 1) (m + 1)) (evol r0 t ((x0 - 1) + (((m + 1 : Nat) : Int)))) := rfl
    have hrhs : horizXor r0 t x0 (m + 1) = xor (horizXor r0 t x0 m) (evol r0 t (x0 + (m : Int))) := rfl
    rw [hstep, ih, hrhs, show (x0 - 1) + (((m + 1 : Nat) : Int)) = x0 + (m : Int) by omega, xor_assoc_sc]

private theorem rowShieldXor_decomp (r0 : Int -> Bool) (t : Nat) (x0 : Int) (m : Nat) :
    rowShieldXor r0 t x0 (m + 1) =
      xor (xor (horizXor r0 (t + 1) x0 m) (horizXor r0 t x0 m))
          (xor (evol r0 (t + 1) (x0 + (m : Int))) (evol r0 t (x0 - 1))) := by
  rw [rowShieldXor_shifted_horiz r0 t x0 (m + 1), horizXor_cons_left r0 t x0 m]
  have htop : horizXor r0 (t + 1) x0 (m + 1) = xor (horizXor r0 (t + 1) x0 m) (evol r0 (t + 1) (x0 + (m : Int))) := rfl
  rw [htop, gauss_row_bool]

private theorem rectShieldXor_decomp (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) (m : Nat) :
    forall H : Nat,
      rectShieldXor r0 t0 x0 H (m + 1) =
        xor (xor (horizXor r0 (t0 + H) x0 m) (horizXor r0 t0 x0 m))
            (xor (vertXor r0 (t0 + 1) (x0 + (m : Int)) H) (vertXor r0 t0 (x0 - 1) H))
  | 0 => by dsimp only [rectShieldXor, vertXor]; rw [Nat.add_zero, xor_self_sc]; rfl
  | H + 1 => by
    dsimp only [rectShieldXor, vertXor]
    rw [rectShieldXor_decomp r0 t0 x0 m H, rowShieldXor_decomp r0 (t0 + H) x0 m,
        show t0 + H + 1 = t0 + (H + 1) by omega,
        show t0 + 1 + H = t0 + (H + 1) by omega,
        gauss_step_bool]

/-- Rectangular Gauss-Green shield divergence: for every initial configuration `r0`, origin `(t0, x0)`,
and width `W`, `rowShieldXor r0 t0 x0 W = xor (horizXor r0 (t0 + 1) x0 W) (horizXor r0 t0 (x0 - 1) W)`;
for `1 <= W` and every height `H`, `rectShieldXor r0 t0 x0 H W` cancels all interior cells to the
four-border XOR of `horizXor` at `t0 + H` and `t0` (width `W - 1`) and `vertXor` at `x0 + W - 1`
and `x0 - 1` (height `H`), with matching multiplicative `sign` circulation. -/
theorem rectangular_gauss_green_shield_divergence :
    (forall (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) (W : Nat),
      rowShieldXor r0 t0 x0 W = xor (horizXor r0 (t0 + 1) x0 W) (horizXor r0 t0 (x0 - 1) W)) ∧
    (forall (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) (H W : Nat), 1 ≤ W ->
      rectShieldXor r0 t0 x0 H W =
        xor (xor (horizXor r0 (t0 + H) x0 (W - 1)) (horizXor r0 t0 x0 (W - 1)))
            (xor (vertXor r0 (t0 + 1) (x0 + (W : Int) - 1) H) (vertXor r0 t0 (x0 - 1) H)) ∧
      sign (rectShieldXor r0 t0 x0 H W) =
        (sign (horizXor r0 (t0 + H) x0 (W - 1)) * sign (horizXor r0 t0 x0 (W - 1))) *
        (sign (vertXor r0 (t0 + 1) (x0 + (W : Int) - 1) H) * sign (vertXor r0 t0 (x0 - 1) H))) := by
  refine ⟨rowShieldXor_shifted_horiz, fun r0 t0 x0 H W hW => ?_⟩
  have hrect : rectShieldXor r0 t0 x0 H W =
      xor (xor (horizXor r0 (t0 + H) x0 (W - 1)) (horizXor r0 t0 x0 (W - 1)))
          (xor (vertXor r0 (t0 + 1) (x0 + (W : Int) - 1) H) (vertXor r0 t0 (x0 - 1) H)) := by
    have hm := rectShieldXor_decomp r0 t0 x0 (W - 1) H
    rw [show W - 1 + 1 = W by omega, show x0 + (((W - 1 : Nat) : Int)) = x0 + (W : Int) - 1 by omega] at hm
    exact hm
  refine ⟨hrect, ?_⟩
  rw [hrect, sign_xor_mul_sc, sign_xor_mul_sc, sign_xor_mul_sc]

/-! ### 2. Cylindrical Ring Seam Cancellation & Compact-Support / Whole-Cone Parity -/

private theorem evol_periodic_space {r0 : Int -> Bool} {W : Nat}
    (hper : forall x : Int, r0 (x + (W : Int)) = r0 x) :
    forall (t : Nat) (x : Int), evol r0 t (x + (W : Int)) = evol r0 t x
  | 0, x => hper x
  | t + 1, x => by
    dsimp only [evol]
    rw [show x + (W : Int) - 1 = (x - 1) + (W : Int) by omega,
        show x + (W : Int) + 1 = (x + 1) + (W : Int) by omega,
        evol_periodic_space hper t (x - 1),
        evol_periodic_space hper t x,
        evol_periodic_space hper t (x + 1)]

private theorem horizXor_all_false (r0 : Int -> Bool) (t : Nat) (x0 : Int) :
    forall n : Nat, (forall i : Nat, i < n -> evol r0 t (x0 + (i : Int)) = false) -> horizXor r0 t x0 n = false
  | 0, _ => rfl
  | n + 1, h => by
    dsimp only [horizXor]
    rw [horizXor_all_false r0 t x0 n (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]; rfl

private theorem vertXor_all_false (r0 : Int -> Bool) (t0 : Nat) (x : Int) :
    forall H : Nat, (forall s : Nat, s < H -> evol r0 (t0 + s) x = false) -> vertXor r0 t0 x H = false
  | 0, _ => rfl
  | H + 1, h => by
    dsimp only [vertXor]
    rw [vertXor_all_false r0 t0 x H (fun s hs => h s (by omega)), h H (Nat.lt_succ_self H)]; rfl

private theorem horizXor_add_split (r0 : Int -> Bool) (t : Nat) (x0 : Int) (a : Nat) :
    forall b : Nat, horizXor r0 t x0 (a + b) = xor (horizXor r0 t x0 a) (horizXor r0 t (x0 + (a : Int)) b)
  | 0 => by rw [Nat.add_zero]; dsimp only [horizXor]; rw [xor_false_r_sc]
  | b + 1 => by
    rw [Nat.add_succ]; dsimp only [horizXor]
    rw [horizXor_add_split r0 t x0 a b, show x0 + (((a + b : Nat) : Int)) = (x0 + (a : Int)) + (b : Int) by omega, xor_assoc_sc]

private theorem evol_compact_outside_zero {r0 : Int -> Bool} {A B : Int}
    (hout : forall x : Int, (x < A ∨ B < x) -> r0 x = false) :
    forall (t : Nat) (x : Int), (x < A - (t : Int) ∨ B + (t : Int) < x) -> evol r0 t x = false
  | 0, x, hx => hout x (by omega)
  | t + 1, x, hx => by
    dsimp only [evol]
    rw [evol_compact_outside_zero hout t (x - 1) (by omega),
        evol_compact_outside_zero hout t x (by omega),
        evol_compact_outside_zero hout t (x + 1) (by omega)]
    rfl

private theorem rectShieldXor_trim_right_col (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) (W : Nat) :
    forall H : Nat, (forall s : Nat, s < H -> orShield r0 (t0 + s) (x0 + (W : Int)) = false) ->
      rectShieldXor r0 t0 x0 H (W + 1) = rectShieldXor r0 t0 x0 H W
  | 0, _ => rfl
  | H + 1, h => by
    dsimp only [rectShieldXor, rowShieldXor]
    rw [rectShieldXor_trim_right_col r0 t0 x0 W H (fun s hs => h s (by omega)), h H (Nat.lt_succ_self H), xor_false_r_sc]

/-- Cylindrical ring seam cancellation and compact-support / singleton whole-cone parity laws:
(1) for every spatial period `1 <= W` and spatially `W`-periodic initial row `r0`, `evol r0 t`
remains `W`-periodic and the east/west vertical seams cancel so `rectShieldXor r0 t0 x0 H W =
xor (horizXor r0 (t0 + H) x0 W) (horizXor r0 t0 x0 W)`; (2) for any `r0` vanishing outside `[A, B]`
(`A <= B`) and horizon `T`, total spacetime shield parity on `[0, T) x [A - T, B + T]` equals
`xor (horizXor r0 T (A - T) ((B - A).toNat + 2 * T + 1)) (horizXor r0 0 A ((B - A).toNat + 1))`;
and (3) on `seed`, for every `T : Nat`, row-`T` parity across `[-T, T]` equals
`! rectShieldXor seed 0 (-T) T (2 * T + 1)`. -/
theorem cylindrical_ring_and_compact_support_parity_laws :
    (forall (r0 : Int -> Bool) (W : Nat), 1 ≤ W -> (forall x : Int, r0 (x + (W : Int)) = r0 x) ->
      (forall (t : Nat) (x : Int), evol r0 t (x + (W : Int)) = evol r0 t x) ∧
      (forall (t0 : Nat) (x0 : Int) (H : Nat),
        rectShieldXor r0 t0 x0 H W = xor (horizXor r0 (t0 + H) x0 W) (horizXor r0 t0 x0 W))) ∧
    (forall (r0 : Int -> Bool) (A B : Int) (T : Nat), A ≤ B ->
      (forall x : Int, (x < A ∨ B < x) -> r0 x = false) ->
      rectShieldXor r0 0 (A - (T : Int)) T ((B - A).toNat + 2 * T + 1) =
        xor (horizXor r0 T (A - (T : Int)) ((B - A).toNat + 2 * T + 1))
            (horizXor r0 0 A ((B - A).toNat + 1))) ∧
    (forall T : Nat,
      horizXor seed T (-(T : Int)) (2 * T + 1) = ! rectShieldXor seed 0 (-(T : Int)) T (2 * T + 1)) := by
  have h_compact : forall (r0 : Int -> Bool) (A B : Int) (T : Nat), A ≤ B ->
      (forall x : Int, (x < A ∨ B < x) -> r0 x = false) ->
      rectShieldXor r0 0 (A - (T : Int)) T ((B - A).toNat + 2 * T + 1) =
        xor (horizXor r0 T (A - (T : Int)) ((B - A).toNat + 2 * T + 1))
            (horizXor r0 0 A ((B - A).toNat + 1)) := by
    intro r0 A B T hAB hout
    let K := (B - A).toNat + 2 * T + 1
    have htrim : rectShieldXor r0 0 (A - (T : Int)) T (K + 1) = rectShieldXor r0 0 (A - (T : Int)) T K :=
      rectShieldXor_trim_right_col r0 0 (A - (T : Int)) K T (fun s hs => by
        dsimp only [orShield, K]; rw [Nat.zero_add]
        rw [evol_compact_outside_zero hout s _ (by omega), evol_compact_outside_zero hout s _ (by omega)]; rfl)
    rw [← htrim, rectShieldXor_decomp r0 0 (A - (T : Int)) K T, Nat.zero_add, Nat.zero_add]
    have hvE : vertXor r0 1 (A - (T : Int) + (K : Int)) T = false :=
      vertXor_all_false r0 1 _ T (fun s hs => evol_compact_outside_zero hout (1 + s) _ (by dsimp only [K]; omega))
    have hvW : vertXor r0 0 (A - (T : Int) - 1) T = false :=
      vertXor_all_false r0 0 _ T (fun s hs => evol_compact_outside_zero hout (0 + s) _ (by omega))
    have hbot : horizXor r0 0 (A - (T : Int)) K = horizXor r0 0 A ((B - A).toNat + 1) := by
      have hsp1 := horizXor_add_split r0 0 (A - (T : Int)) T ((B - A).toNat + 1 + T)
      rw [show T + ((B - A).toNat + 1 + T) = K by dsimp only [K]; omega,
          show (A - (T : Int)) + (T : Int) = A by omega] at hsp1
      have hsp2 := horizXor_add_split r0 0 A ((B - A).toNat + 1) T
      have hl0 : horizXor r0 0 (A - (T : Int)) T = false :=
        horizXor_all_false r0 0 (A - (T : Int)) T (fun i hi => hout _ (by omega))
      have hr0 : horizXor r0 0 (A + (((B - A).toNat + 1 : Nat) : Int)) T = false :=
        horizXor_all_false r0 0 _ T (fun i hi => hout _ (by omega))
      rw [hsp1, hl0, xor_false_l_sc, hsp2, hr0, xor_false_r_sc]
    rw [hvE, hvW, hbot]; dsimp only [K]; rw [xor_false_r_sc, xor_false_r_sc]
  refine ⟨fun r0 W hW hper => ⟨evol_periodic_space hper, fun t0 x0 H => ?_⟩, h_compact, fun T => ?_⟩
  · have hev := evol_periodic_space hper
    have hshift : forall t : Nat, horizXor r0 t (x0 - 1) W = horizXor r0 t x0 W := by
      intro t
      let m := W - 1
      have hWm : W = m + 1 := by omega
      rw [hWm, horizXor_cons_left r0 t x0 m]
      have hrhs : horizXor r0 t x0 (m + 1) = xor (horizXor r0 t x0 m) (evol r0 t (x0 + (m : Int))) := rfl
      have heq_end : evol r0 t (x0 + (m : Int)) = evol r0 t (x0 - 1) := by
        have hp := hev t (x0 - 1)
        rwa [show (x0 - 1) + (W : Int) = x0 + (m : Int) by omega] at hp
      rw [hrhs, heq_end, xor_comm_sc]
    induction H with
    | zero => dsimp only [rectShieldXor]; rw [Nat.add_zero, xor_self_sc]
    | succ H' ih =>
      dsimp only [rectShieldXor]
      rw [ih, rowShieldXor_shifted_horiz r0 (t0 + H') x0 W, hshift (t0 + H'),
          show t0 + (H' + 1) = t0 + H' + 1 by omega]
      cases horizXor r0 (t0 + H') x0 W <;> cases horizXor r0 t0 x0 W <;> cases horizXor r0 (t0 + H' + 1) x0 W <;> rfl
  · have hseed_out : forall x : Int, (x < 0 ∨ 0 < x) -> seed x = false := by
      intro x hx; have hs := evol_seed 0 x; dsimp only [evol, cell] at hs; rw [hs]; exact decide_eq_false (by omega)
    have hseed0 : horizXor seed 0 0 1 = true := by
      dsimp only [horizXor]; rw [Int.ofNat_zero, Int.add_zero, xor_false_l_sc]
      rw [evol_seed 0 0]; rfl
    have hc := h_compact seed 0 0 T (by omega) hseed_out
    rw [show (0 : Int) - (T : Int) = -(T : Int) by omega,
        show ((0 : Int) - 0).toNat + 2 * T + 1 = 2 * T + 1 by omega,
        show ((0 : Int) - 0).toNat + 1 = 1 by omega,
        hseed0] at hc
    rw [hc]; cases horizXor seed T (-(T : Int)) (2 * T + 1) <;> rfl

/-! ### 3. Vertical-Wall Block Cross-Correlation & Problem 2 Width-`W` Equivalence -/

private theorem sumTo_congr_sc {f g : Nat -> Int} : forall N : Nat,
    (forall t : Nat, t < N -> f t = g t) -> sumTo f N = sumTo g N
  | 0, _ => rfl
  | N + 1, h => by dsimp only [sumTo]; rw [sumTo_congr_sc N (fun t ht => h t (by omega)), h N (Nat.lt_succ_self N)]

private theorem cond_le_one_sc (b : Bool) : (if b = true then 1 else 0) ≤ 1 := by
  cases b <;> decide

private theorem ones_shift1_sc (f : Nat -> Bool) : forall T : Nat,
    ones f (T + 1) = (if f 0 = true then 1 else 0) + ones (fun t => f (t + 1)) T
  | 0 => by dsimp only [ones]; omega
  | T + 1 => by
    have ih := ones_shift1_sc f T
    have hf1 : ones f (T + 1 + 1) = ones f (T + 1) + (if f (T + 1) = true then 1 else 0) := rfl
    have hf2 : ones (fun t => f (t + 1)) (T + 1) = ones (fun t => f (t + 1)) T + (if f (T + 1) = true then 1 else 0) := rfl
    rw [hf1, hf2, ih]; omega

private theorem densityHalf_shift1_iff_sc (f : Nat -> Bool) :
    DensityHalf (fun t => f (t + 1)) ↔ DensityHalf f := by
  refine ⟨fun hsh m => ?_, fun hf m => ?_⟩
  · by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, fun T _ => by rw [Nat.zero_mul]; exact Nat.zero_le T⟩
    · obtain ⟨T0, hT0⟩ := hsh (2 * m)
      refine ⟨T0 + 1 + 2 * m, fun T hT => ?_⟩
      let U := T - 1
      have hTU : T = U + 1 := by omega
      have h_sh : (2 * m) * (2 * (ones (fun t => f (t + 1)) U : Int) - (U : Int)).natAbs ≤ U := hT0 U (by omega)
      have h_ones := ones_shift1_sc f U
      have hb0 := cond_le_one_sc (f 0)
      have hdiff : (2 * (ones f T : Int) - (T : Int)).natAbs ≤
                   (2 * (ones (fun t => f (t + 1)) U : Int) - (U : Int)).natAbs + 1 := by
        rw [hTU, h_ones]; omega
      have hm2 : 2 * (m * (2 * (ones f T : Int) - (T : Int)).natAbs) ≤ 2 * T := by
        rw [← Nat.mul_assoc 2 m]
        have h1 := Nat.mul_le_mul_left (2 * m) hdiff
        rw [Nat.mul_add, Nat.mul_one] at h1
        have h2 := Nat.add_le_add_right h_sh (2 * m)
        have h3 : U + 2 * m ≤ 2 * T := by dsimp only [U] at *; omega
        exact Nat.le_trans h1 (Nat.le_trans h2 h3)
      omega
  · by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, fun T _ => by rw [Nat.zero_mul]; exact Nat.zero_le T⟩
    · obtain ⟨T0, hT0⟩ := hf (2 * m)
      refine ⟨T0 + 1 + 2 * m, fun T hT => ?_⟩
      have h_f : (2 * m) * (2 * (ones f (T + 1) : Int) - ((T + 1 : Nat) : Int)).natAbs ≤ T + 1 := hT0 (T + 1) (by omega)
      have h_ones := ones_shift1_sc f T
      have hb0 := cond_le_one_sc (f 0)
      have hdiff : (2 * (ones (fun t => f (t + 1)) T : Int) - (T : Int)).natAbs ≤
                   (2 * (ones f (T + 1) : Int) - ((T + 1 : Nat) : Int)).natAbs + 1 := by
        rw [h_ones]; omega
      have hm2 : 2 * (m * (2 * (ones (fun t => f (t + 1)) T : Int) - (T : Int)).natAbs) ≤ 2 * T := by
        rw [← Nat.mul_assoc 2 m]
        have h1 := Nat.mul_le_mul_left (2 * m) hdiff
        rw [Nat.mul_add, Nat.mul_one] at h1
        have h2 := Nat.add_le_add_right h_f (2 * m)
        have h3 : (T + 1) + 2 * m ≤ 2 * T := by omega
        exact Nat.le_trans h1 (Nat.le_trans h2 h3)
      omega

/-- Vertical-wall block cross-correlation and Problem 2 width-`W` equivalence: for every `r0`,
block height `H`, spatial width `1 <= W`, and horizon `N`, `crossCorr` between the height-`H`
vertical parity on column `-W` (`[t0, t0 + H)`) and on column `0` (`[t0 + 1, t0 + H + 1)`) equals
`S` of the `H x W` rectangle shield XOR its width-`(W - 1)` horizontal caps at `t0 + H` and `t0`;
on `seed`, for every width `1 <= W`, `Problem2` holds iff the XOR of `cell t0 (-W)`,
`rowShieldXor seed t0 (1 - W) W`, and the width-`(W - 1)` horizontal caps at `t0 + 1` and `t0`
satisfies `DensityHalf`. -/
theorem vertical_wall_block_cross_correlation_and_problem2_iff :
    (forall (r0 : Int -> Bool) (H W N : Nat), 1 ≤ W ->
      crossCorr (fun t0 => vertXor r0 t0 (-(W : Int)) H) (fun t0 => vertXor r0 (t0 + 1) 0 H) N =
      S (fun t0 => xor (rectShieldXor r0 t0 (1 - (W : Int)) H W)
                       (xor (horizXor r0 (t0 + H) (1 - (W : Int)) (W - 1))
                            (horizXor r0 t0 (1 - (W : Int)) (W - 1)))) N) ∧
    (forall W : Nat, 1 ≤ W ->
      (Problem2 ↔ DensityHalf (fun t0 =>
        xor (cell t0 (-(W : Int)))
            (xor (rowShieldXor seed t0 (1 - (W : Int)) W)
                 (xor (horizXor seed (t0 + 1) (1 - (W : Int)) (W - 1))
                      (horizXor seed t0 (1 - (W : Int)) (W - 1))))))) := by
  refine ⟨fun r0 H W N hW => ?_, fun W hW => ?_⟩
  · dsimp only [crossCorr, S]
    refine sumTo_congr_sc N (fun t0 _ => ?_)
    dsimp only [z]
    have hgg := (rectangular_gauss_green_shield_divergence.2 r0 t0 (1 - (W : Int)) H W hW).1
    rw [show (1 - (W : Int)) + (W : Int) - 1 = 0 by omega,
        show (1 - (W : Int)) - 1 = -(W : Int) by omega] at hgg
    have h_v : xor (rectShieldXor r0 t0 (1 - (W : Int)) H W)
                   (xor (horizXor r0 (t0 + H) (1 - (W : Int)) (W - 1)) (horizXor r0 t0 (1 - (W : Int)) (W - 1))) =
               xor (vertXor r0 t0 (-(W : Int)) H) (vertXor r0 (t0 + 1) 0 H) := by
      rw [hgg]
      cases horizXor r0 (t0 + H) (1 - (W : Int)) (W - 1) <;> cases horizXor r0 t0 (1 - (W : Int)) (W - 1) <;>
        cases vertXor r0 (t0 + 1) 0 H <;> cases vertXor r0 t0 (-(W : Int)) H <;> rfl
    rw [h_v, sign_xor_mul_sc]
  · have hfn : (fun t0 => xor (cell t0 (-(W : Int)))
                 (xor (rowShieldXor seed t0 (1 - (W : Int)) W)
                      (xor (horizXor seed (t0 + 1) (1 - (W : Int)) (W - 1))
                           (horizXor seed t0 (1 - (W : Int)) (W - 1))))) =
               (fun t0 => center (t0 + 1)) := by
      funext t0
      have hr := rowShieldXor_decomp seed t0 (1 - (W : Int)) (W - 1)
      rw [show W - 1 + 1 = W by omega,
          show (1 - (W : Int)) + (((W - 1 : Nat) : Int)) = 0 by omega,
          show (1 - (W : Int)) - 1 = -(W : Int) by omega,
          evol_seed (t0 + 1) 0, evol_seed t0 (-(W : Int))] at hr
      rw [hr]; dsimp only [center]
      cases cell t0 (-(W : Int)) <;> cases horizXor seed (t0 + 1) (1 - (W : Int)) (W - 1) <;>
        cases horizXor seed t0 (1 - (W : Int)) (W - 1) <;> cases cell (t0 + 1) 0 <;> rfl
    rw [hfn]
    exact problem2_iff_densityHalf.trans (densityHalf_shift1_iff_sc center).symm

/-! ### 4. Three-Bit Aggregate Westward Period Transfer -/

/-- Three-bit aggregate westward period transfer: for any configuration `r0`, spatial origin `x0`,
width `1 <= W`, period `0 < P`, and threshold `T0`, if the aggregate interior parity
`horizXor r0 . x0 (W - 1)`, the east wall `evol r0 . (x0 + W - 1)`, and the aggregate row-shield
parity `rowShieldXor r0 . x0 W` all have period `P` from `T0` onward, then the west boundary
column `evol r0 . (x0 - 1)` also has period `P` from `T0` onward. -/
theorem three_bit_aggregate_westward_period_transfer
    (r0 : Int -> Bool) (x0 : Int) (W T0 P : Nat) (hW : 1 ≤ W)
    (h_horiz : forall t : Nat, T0 ≤ t -> horizXor r0 (t + P) x0 (W - 1) = horizXor r0 t x0 (W - 1))
    (h_east  : forall t : Nat, T0 ≤ t -> evol r0 (t + P) (x0 + (W : Int) - 1) = evol r0 t (x0 + (W : Int) - 1))
    (h_sh    : forall t : Nat, T0 ≤ t -> rowShieldXor r0 (t + P) x0 W = rowShieldXor r0 t x0 W) :
    forall t : Nat, T0 ≤ t -> evol r0 (t + P) (x0 - 1) = evol r0 t (x0 - 1) := by
  have h_solve : forall t : Nat, evol r0 t (x0 - 1) =
      xor (rowShieldXor r0 t x0 W)
          (xor (xor (horizXor r0 (t + 1) x0 (W - 1)) (horizXor r0 t x0 (W - 1)))
               (evol r0 (t + 1) (x0 + (W : Int) - 1))) := by
    intro t
    have hd := rowShieldXor_decomp r0 t x0 (W - 1)
    rw [show W - 1 + 1 = W by omega, show x0 + (((W - 1 : Nat) : Int)) = x0 + (W : Int) - 1 by omega] at hd
    rw [hd]
    cases horizXor r0 (t + 1) x0 (W - 1) <;> cases horizXor r0 t x0 (W - 1) <;>
      cases evol r0 (t + 1) (x0 + (W : Int) - 1) <;> cases evol r0 t (x0 - 1) <;> rfl
  intro t ht
  rw [h_solve (t + P), h_solve t,
      show t + P + 1 = (t + 1) + P by omega,
      h_sh t ht, h_horiz (t + 1) (by omega), h_horiz t ht, h_east (t + 1) (by omega)]

/-! ### 5. Causal-Diamond Null-Grid Circulation -/

def nullRayShieldXor (r0 : Int -> Bool) (t : Nat) (x : Int) : Nat -> Bool
  | 0 => false
  | L + 1 => xor (nullRayShieldXor r0 t x L) (orShield r0 (t + L) (x + (L : Int)))

def diamondShieldXor (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) : Nat -> Nat -> Bool
  | 0, _ => false
  | M + 1, L => xor (diamondShieldXor r0 t0 x0 M L) (nullRayShieldXor r0 (t0 + M) (x0 - (M : Int)) L)

def swNullXor (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) : Nat -> Bool
  | 0 => false
  | M + 1 => xor (swNullXor r0 t0 x0 M) (evol r0 (t0 + M) (x0 - (M : Int)))

private theorem nullRayShieldXor_eq (r0 : Int -> Bool) (t : Nat) (x : Int) :
    forall L : Nat, nullRayShieldXor r0 t x L = xor (evol r0 (t + L) (x + (L : Int) - 1)) (evol r0 t (x - 1))
  | 0 => by dsimp only [nullRayShieldXor]; rw [Nat.add_zero, Int.ofNat_zero, Int.add_zero, xor_self_sc]
  | L + 1 => by
    dsimp only [nullRayShieldXor]
    rw [nullRayShieldXor_eq r0 t x L, evol_step_shield_sc r0 (t + L) (x + (L : Int)),
        show t + (L + 1) = t + L + 1 by omega,
        show x + (((L + 1 : Nat) : Int)) - 1 = x + (L : Int) by omega]
    cases evol r0 (t + L) (x + (L : Int) - 1) <;> cases evol r0 t (x - 1) <;> cases evol r0 (t + L + 1) (x + (L : Int)) <;> rfl

private theorem diamondShieldXor_eq (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) (L : Nat) :
    forall M : Nat,
      diamondShieldXor r0 t0 x0 M L =
        xor (swNullXor r0 (t0 + L) (x0 + (L : Int) - 1) M) (swNullXor r0 t0 (x0 - 1) M)
  | 0 => rfl
  | M + 1 => by
    dsimp only [diamondShieldXor, swNullXor]
    rw [diamondShieldXor_eq r0 t0 x0 L M, nullRayShieldXor_eq r0 (t0 + M) (x0 - (M : Int)) L,
        show t0 + M + L = t0 + L + M by omega,
        show x0 - (M : Int) + (L : Int) - 1 = x0 + (L : Int) - 1 - (M : Int) by omega,
        show x0 - (M : Int) - 1 = x0 - 1 - (M : Int) by omega,
        xor_four_swap_sc]

private theorem evol_seed_west_edge : forall j : Nat, evol seed j (-(j : Int)) = true
  | 0 => by rw [evol_seed]; decide
  | j + 1 => by
    have hseed_out : forall x : Int, (x < 0 ∨ 0 < x) -> seed x = false := by
      intro x hx; have hs := evol_seed 0 x; dsimp only [evol, cell] at hs; rw [hs]; exact decide_eq_false (by omega)
    dsimp only [evol]
    rw [evol_compact_outside_zero hseed_out j (-(((j + 1 : Nat) : Int)) - 1) (by omega),
        evol_compact_outside_zero hseed_out j (-(((j + 1 : Nat) : Int))) (by omega),
        show -(((j + 1 : Nat) : Int)) + 1 = -(j : Int) by omega,
        evol_seed_west_edge j]
    rfl

private theorem swNullXor_seed_west : forall K : Nat, swNullXor seed 0 0 K = decide (K % 2 = 1)
  | 0 => rfl
  | K + 1 => by
    dsimp only [swNullXor]
    rw [swNullXor_seed_west K, Nat.zero_add, show (0 : Int) - (K : Int) = -(K : Int) by omega, evol_seed_west_edge K]
    by_cases hk : K % 2 = 1
    · have hk2 : (K + 1) % 2 ≠ 1 := by omega
      rw [decide_eq_true hk, decide_eq_false hk2]; rfl
    · have hk2 : (K + 1) % 2 = 1 := by omega
      rw [decide_eq_false hk, decide_eq_true hk2]; rfl

/-- Causal-diamond null-grid circulation: stacking `M` parallel length-`L` eastward null rays
shifted southwest along `(t0 + j, x0 - j)` cancels all interior cells and leaves only the
two southwest-directed null borders `swNullXor r0 (t0 + L) (x0 + L - 1) M` and
`swNullXor r0 t0 (x0 - 1) M`; on `seed`, for every `m : Nat`, the parity `swNullXor seed m m (m + 1)`
along `(m + j, m - j)` (`j = 0..m`, from `(m, m)` to `center (2 * m)`) equals
`xor (diamondShieldXor seed 0 1 (m + 1) m) (decide ((m + 1) % 2 = 1))`. -/
theorem causal_diamond_null_grid_circulation :
    (forall (r0 : Int -> Bool) (t0 : Nat) (x0 : Int) (M L : Nat),
      diamondShieldXor r0 t0 x0 M L =
        xor (swNullXor r0 (t0 + L) (x0 + (L : Int) - 1) M) (swNullXor r0 t0 (x0 - 1) M)) ∧
    (forall m : Nat,
      swNullXor seed m (m : Int) (m + 1) =
        xor (diamondShieldXor seed 0 1 (m + 1) m) (decide ((m + 1) % 2 = 1))) := by
  refine ⟨fun r0 t0 x0 M L => diamondShieldXor_eq r0 t0 x0 L M, fun m => ?_⟩
  have hd := diamondShieldXor_eq seed 0 1 m (m + 1)
  rw [Nat.zero_add, show (1 : Int) + (m : Int) - 1 = (m : Int) by omega,
      show (1 : Int) - 1 = 0 by omega, swNullXor_seed_west (m + 1)] at hd
  rw [hd]; cases swNullXor seed m (m : Int) (m + 1) <;> cases decide ((m + 1) % 2 = 1) <;> rfl

end Ruliology.CellularAutomata.Rule30SpacetimeCirculation
