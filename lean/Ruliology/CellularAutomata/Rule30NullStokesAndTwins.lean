module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30P2Bridge

/-!
# Null-ray Stokes shield telescoping, antithetic western involutions, and the anti-center singleton twin

Establishes five universally quantified boundary and Problem 2 density laws in Rule 30:

1. Null-ray Stokes shield telescoping (`nullShieldXor` over length-`L` lightlike rays `(t + k, x + k)`
   equals `xor (evol r0 (t + L) (x + L - 1)) (evol r0 t (x - 1))`) and singleton interior ray
   representation `cell L (L - m) = nullShieldXor seed 0 (1 - m) L` (`m >= 1`) with `(m - 1) / 2`
   leading vacuum zeros.
2. Arbitrary-depth null-lag spacetime cross-correlation `crossCorr (col(-L)) (center(. + L)) T =
   S (nullShieldXor seed . (1 - L) L) T` and `Problem2` equivalence with `DensityHalf` of
   `xor (cell t (-L)) (nullShieldXor seed t (1 - L) L)` for every depth `L`.
3. Eastern-pinned western-border bijection (`westTrace` / `invWestWord`) for any fixed origin `b0`
   and eastern configuration `E`, inducing the fixed-point-free antithetic involution `antiWestWord`
   (`1 <= T`): the two western borders share the fixed origin `b0` at time `0` and produce
   complementary center readings on `1..T`, so the sum of `ones` along their two center traces
   over `0..T` equals `T + 2 * (if b0 then 1 else 0)`.
4. Eastern-independent `binomNat T k` multiplicity of western borders achieving `k` positive-time
   black center cells (`1..T`) and exact ensemble sum `(T + 2 * (if b0 then 1 else 0)) * 2 ^ (T - 1)`.
5. Global realization and uniqueness of `antiCenterSeed` (agreeing with `seed` on `p >= 0` while
   satisfying `evol antiCenterSeed t 0 = ! center t` for all `t >= 1`), exact finite-horizon
   cancellation `blackCount N + ones (evol antiCenterSeed . 0) N = N + 1`, and mirror equivalences
   for both `Problem1` and `Problem2`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NullStokesAndTwins
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization (evol rh lc conf evol_conf realize unique seed evol_seed)
open Ruliology.CellularAutomata.Rule30P2Bridge (sign sumTo ones z S crossCorr DensityHalf blackCount_eq_ones problem2_iff_densityHalf)
/-! ### 1. Null-Ray Stokes Shield Telescoping & Singleton Vacuum Ray Formula -/

def shield (r0 : Int -> Bool) (t : Nat) (x : Int) : Bool :=
  evol r0 t x || evol r0 t (x + 1)

def nullShieldXor (r0 : Int -> Bool) (t : Nat) (x : Int) : Nat -> Bool
  | 0 => false
  | L + 1 => xor (nullShieldXor r0 t x L) (shield r0 (t + L) (x + (L : Int)))

private theorem rule_eq_xor_or_ns (a b d : Bool) : rule a b d = xor a (b || d) := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem xor_self_ns (b : Bool) : xor b b = false := by
  cases b <;> rfl

private theorem xor_false_r_ns (b : Bool) : xor b false = b := by
  cases b <;> rfl

private theorem xor_reassoc_ns (a b c : Bool) : xor (xor a b) c = xor (xor a c) b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_cancel_left_ns (a b : Bool) : xor a (xor b a) = b := by
  cases a <;> cases b <;> rfl

private theorem xor_inj_left_ns {a1 a2 m : Bool} (h : xor a1 m = xor a2 m) : a1 = a2 := by
  cases a1 <;> cases a2 <;> cases m <;> simp at h <;> rfl

private theorem sign_xor_mul_ns (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

private theorem nullShieldXor_telescopes (r0 : Int -> Bool) (t : Nat) (x : Int) :
    forall L : Nat, nullShieldXor r0 t x L = xor (evol r0 (t + L) (x + (L : Int) - 1)) (evol r0 t (x - 1))
  | 0 => by
    dsimp only [nullShieldXor]
    rw [Nat.add_zero, Int.ofNat_zero, Int.add_zero, xor_self_ns]
  | L + 1 => by
    dsimp only [nullShieldXor]
    rw [nullShieldXor_telescopes r0 t x L, xor_reassoc_ns]
    have hstep : xor (evol r0 (t + L) (x + (L : Int) - 1)) (shield r0 (t + L) (x + (L : Int))) =
        evol r0 (t + L + 1) (x + (L : Int)) := by
      dsimp only [evol, shield]
      rw [rule_eq_xor_or_ns]
    rw [hstep, show t + (L + 1) = t + L + 1 by omega, show x + (((L + 1 : Nat) : Int)) - 1 = x + (L : Int) by omega]

private theorem evol_seed_west_zero : forall (t : Nat) (p : Int), p < -(t : Int) -> evol seed t p = false
  | 0, p, hp => by rw [evol_seed 0 p]; dsimp only [cell]; exact decide_eq_false (by omega)
  | t + 1, p, hp => by
    dsimp only [evol]
    rw [evol_seed_west_zero t (p - 1) (by omega), evol_seed_west_zero t p (by omega), evol_seed_west_zero t (p + 1) (by omega)]
    rfl

/-- Null-ray Stokes shield telescoping: along any length-`L` eastward lightlike ray `(t + k, x + k)`,
the XOR parity `nullShieldXor r0 t x L` of OR-shields telescopes to the two-endpoint boundary XOR
`xor (evol r0 (t + L) (x + L - 1)) (evol r0 t (x - 1))` (and multiplicative `sign` product); on
`seed`, for every depth `m >= 1`, `cell L (L - m) = nullShieldXor seed 0 (1 - m) L` with the first
`(m - 1) / 2` shield terms vanishing identically outside the western light-cone edge. -/
theorem null_ray_stokes_shield_telescoping :
    (forall (r0 : Int -> Bool) (t : Nat) (x : Int) (L : Nat),
      nullShieldXor r0 t x L = xor (evol r0 (t + L) (x + (L : Int) - 1)) (evol r0 t (x - 1))) ∧
    (forall (r0 : Int -> Bool) (t : Nat) (x : Int) (L : Nat),
      sign (nullShieldXor r0 t x L) = sign (evol r0 (t + L) (x + (L : Int) - 1)) * sign (evol r0 t (x - 1))) ∧
    (forall (m L : Nat), 1 ≤ m ->
      cell L ((L : Int) - (m : Int)) = nullShieldXor seed 0 (1 - (m : Int)) L ∧
      forall k : Nat, k < (m - 1) / 2 -> shield seed k (1 - (m : Int) + (k : Int)) = false) := by
  refine ⟨nullShieldXor_telescopes, fun r0 t x L => ?_, fun m L hm => ⟨?_, fun k hk => ?_⟩⟩
  · rw [nullShieldXor_telescopes r0 t x L, sign_xor_mul_ns]
  · rw [nullShieldXor_telescopes seed 0 (1 - (m : Int)) L, Nat.zero_add]
    rw [show (1 - (m : Int)) + (L : Int) - 1 = (L : Int) - (m : Int) by omega,
        show (1 - (m : Int)) - 1 = -(m : Int) by omega]
    have hvac : evol seed 0 (-(m : Int)) = false := evol_seed_west_zero 0 (-(m : Int)) (by omega)
    rw [hvac, xor_false_r_ns, evol_seed L ((L : Int) - (m : Int))]
  · dsimp only [shield]
    have hw1 : evol seed k (1 - (m : Int) + (k : Int)) = false := evol_seed_west_zero k _ (by omega)
    have hw2 : evol seed k (1 - (m : Int) + (k : Int) + 1) = false := evol_seed_west_zero k _ (by omega)
    rw [hw1, hw2]; rfl

/-! ### 2. Multi-Step Null-Lag Cross-Correlation & Problem 2 Shield Equivalence -/

private theorem sumTo_congr_ns {f g : Nat -> Int} : forall T : Nat,
    (forall t : Nat, t < T -> f t = g t) -> sumTo f T = sumTo g T
  | 0, _ => rfl
  | T + 1, h => by
    dsimp only [sumTo]
    rw [sumTo_congr_ns T (fun t ht => h t (by omega)), h T (Nat.lt_succ_self T)]

private theorem ones_add_ns (f : Nat -> Bool) (L : Nat) : forall T : Nat,
    ones f (L + T) = ones f L + ones (fun t => f (t + L)) T
  | 0 => by rw [Nat.add_zero]; dsimp only [ones]; omega
  | T + 1 => by
    rw [Nat.add_succ]; dsimp only [ones]
    rw [ones_add_ns f L T, Nat.add_comm L T]; omega

private theorem cond_nat_le_one (b : Bool) : (if b = true then 1 else 0) ≤ 1 := by
  cases b <;> decide

private theorem cond_nat_not (b : Bool) : (if (!b) = true then 1 else 0) + (if b = true then 1 else 0) = 1 := by
  cases b <;> decide

private theorem ones_le_ns (f : Nat -> Bool) : forall n : Nat, ones f n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by dsimp only [ones]; have ih := ones_le_ns f n; have hb := cond_nat_le_one (f n); omega

private theorem densityHalf_shift_iff_ns (f : Nat -> Bool) (L : Nat) :
    DensityHalf (fun t => f (t + L)) ↔ DensityHalf f := by
  refine ⟨fun hsh m => ?_, fun hf m => ?_⟩
  · by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, fun T _ => by rw [Nat.zero_mul]; exact Nat.zero_le T⟩
    · obtain ⟨T0, hT0⟩ := hsh (2 * m)
      refine ⟨L + T0 + (2 * m) * L, fun T hT => ?_⟩
      let U := T - L
      have hTU : T = L + U := by omega
      have h_sh : (2 * m) * (2 * (ones (fun t => f (t + L)) U : Int) - (U : Int)).natAbs ≤ U := hT0 U (by omega)
      have h_ones := ones_add_ns f L U
      have h_leL := ones_le_ns f L
      have hdiff : (2 * (ones f T : Int) - (T : Int)).natAbs ≤
                   (2 * (ones (fun t => f (t + L)) U : Int) - (U : Int)).natAbs + L := by
        rw [hTU, h_ones]; omega
      have hm2 : 2 * (m * (2 * (ones f T : Int) - (T : Int)).natAbs) ≤ 2 * T := by
        rw [← Nat.mul_assoc 2 m]
        have h1 := Nat.mul_le_mul_left (2 * m) hdiff
        rw [Nat.mul_add] at h1
        have h2 := Nat.add_le_add_right h_sh ((2 * m) * L)
        have h3 : U + (2 * m) * L ≤ 2 * T := by dsimp only [U] at *; omega
        exact Nat.le_trans h1 (Nat.le_trans h2 h3)
      omega
  · by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, fun T _ => by rw [Nat.zero_mul]; exact Nat.zero_le T⟩
    · obtain ⟨T0, hT0⟩ := hf (2 * m)
      refine ⟨T0 + L + (2 * m) * L, fun T hT => ?_⟩
      have h_f : (2 * m) * (2 * (ones f (L + T) : Int) - ((L + T : Nat) : Int)).natAbs ≤ L + T := hT0 (L + T) (by omega)
      have h_ones := ones_add_ns f L T
      have h_leL := ones_le_ns f L
      have hdiff : (2 * (ones (fun t => f (t + L)) T : Int) - (T : Int)).natAbs ≤
                   (2 * (ones f (L + T) : Int) - ((L + T : Nat) : Int)).natAbs + L := by
        rw [h_ones]; omega
      have hm2 : 2 * (m * (2 * (ones (fun t => f (t + L)) T : Int) - (T : Int)).natAbs) ≤ 2 * T := by
        rw [← Nat.mul_assoc 2 m]
        have h1 := Nat.mul_le_mul_left (2 * m) hdiff
        rw [Nat.mul_add] at h1
        have h2 := Nat.add_le_add_right h_f ((2 * m) * L)
        have h3 : (L + T) + (2 * m) * L ≤ 2 * T := by omega
        exact Nat.le_trans h1 (Nat.le_trans h2 h3)
      omega

/-- Multi-step null-lag cross-correlation and Problem 2 shield equivalence: for every `r0`,
depth `L`, and horizon `T`, `crossCorr` between column `-L` at time `t` and column `0` at time
`t + L` equals `S` of the `L`-step null shield parity `nullShieldXor r0 . (1 - L) L`; on `seed`,
this gives the arbitrary-depth correlation `crossCorr (col(-L)) (center(. + L)) T` and proves
that `Problem2` holds iff `xor (cell t (-L)) (nullShieldXor seed t (1 - L) L)` has `DensityHalf`. -/
theorem multistep_null_cross_correlation_and_problem2_iff :
    (forall (r0 : Int -> Bool) (L T : Nat),
      crossCorr (fun t => evol r0 t (-(L : Int))) (fun t => evol r0 (t + L) 0) T =
      S (fun t => nullShieldXor r0 t (1 - (L : Int)) L) T) ∧
    (forall (L T : Nat),
      crossCorr (fun t => cell t (-(L : Int))) (fun t => center (t + L)) T =
      S (fun t => nullShieldXor seed t (1 - (L : Int)) L) T) ∧
    (forall L : Nat,
      Problem2 ↔ DensityHalf (fun t => xor (cell t (-(L : Int))) (nullShieldXor seed t (1 - (L : Int)) L))) := by
  have hgen : forall (r0 : Int -> Bool) (L T : Nat),
      crossCorr (fun t => evol r0 t (-(L : Int))) (fun t => evol r0 (t + L) 0) T =
      S (fun t => nullShieldXor r0 t (1 - (L : Int)) L) T := by
    intro r0 L T; dsimp only [crossCorr, S]
    refine sumTo_congr_ns T (fun t _ => ?_)
    dsimp only [z]
    rw [nullShieldXor_telescopes r0 t (1 - (L : Int)) L,
        show (1 - (L : Int)) + (L : Int) - 1 = 0 by omega,
        show (1 - (L : Int)) - 1 = -(L : Int) by omega,
        sign_xor_mul_ns, Int.mul_comm]
  refine ⟨hgen, fun L T => ?_, fun L => ?_⟩
  · have h := hgen seed L T
    have hlhs : crossCorr (fun t => cell t (-(L : Int))) (fun t => center (t + L)) T =
                crossCorr (fun t => evol seed t (-(L : Int))) (fun t => evol seed (t + L) 0) T := by
      dsimp only [crossCorr, z, center]
      exact sumTo_congr_ns T (fun t _ => by rw [evol_seed t (-(L : Int)), evol_seed (t + L) 0])
    rw [hlhs, h]
  · have hfun_eq : (fun t => xor (cell t (-(L : Int))) (nullShieldXor seed t (1 - (L : Int)) L)) =
                   (fun t => center (t + L)) := by
      funext t
      rw [nullShieldXor_telescopes seed t (1 - (L : Int)) L,
          show (1 - (L : Int)) + (L : Int) - 1 = 0 by omega,
          show (1 - (L : Int)) - 1 = -(L : Int) by omega,
          evol_seed (t + L) 0, evol_seed t (-(L : Int)), xor_cancel_left_ns]
      rfl
    rw [hfun_eq]
    exact problem2_iff_densityHalf.trans (densityHalf_shift_iff_ns center L).symm

/-! ### 3. Eastern-Pinned Western-Border Bijection & Antithetic Involution -/

def tabulateBool : Nat -> (Nat -> Bool) -> List Bool
  | 0, _ => []
  | n + 1, f => f 0 :: tabulateBool n (fun i => f (i + 1))

def patchWest (w : List Bool) (b0 : Bool) (E : Int -> Bool) (p : Int) : Bool :=
  if 1 ≤ p then E p else if p = 0 then b0 else w.getD ((-p - 1).toNat) false

def westTrace (T : Nat) (b0 : Bool) (E : Int -> Bool) (w : List Bool) : List Bool :=
  tabulateBool T (fun s => evol (patchWest w b0 E) (s + 1) 0)

def traceCol (b0 : Bool) (cs : List Bool) : Nat -> Bool
  | 0 => b0
  | s + 1 => cs.getD s false

def invWestWord (T : Nat) (b0 : Bool) (E : Int -> Bool) (cs : List Bool) : List Bool :=
  tabulateBool T (fun m => lc E (traceCol b0 cs) (m + 1) 0)

def antiWestWord (T : Nat) (b0 : Bool) (E : Int -> Bool) (w : List Bool) : List Bool :=
  invWestWord T b0 E ((westTrace T b0 E w).map (!·))

private theorem tabulateBool_len : forall (n : Nat) (f : Nat -> Bool), (tabulateBool n f).length = n
  | 0, _ => rfl
  | n + 1, f => by dsimp only [tabulateBool, List.length]; rw [tabulateBool_len n]

private theorem tabulateBool_getD : forall (n i : Nat) (f : Nat -> Bool) (d : Bool),
    i < n -> (tabulateBool n f).getD i d = f i
  | 0, _, _, _, hi => by omega
  | n + 1, 0, f, _, _ => rfl
  | n + 1, i + 1, f, d, hi => tabulateBool_getD n i (fun j => f (j + 1)) d (by omega)

private theorem tabulateBool_of_list : forall (cs : List Bool),
    tabulateBool cs.length (fun i => cs.getD i false) = cs
  | [] => rfl
  | b :: bs => by
    dsimp only [List.length, tabulateBool]
    have ih := tabulateBool_of_list bs
    exact congrArg (b :: ·) ih

private theorem tabulateBool_congr : forall (n : Nat) {f g : Nat -> Bool},
    (forall i : Nat, i < n -> f i = g i) -> tabulateBool n f = tabulateBool n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp only [tabulateBool]
    rw [h 0 (Nat.succ_pos n), tabulateBool_congr n (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

private theorem evol_cone_local_ns {a b : Int -> Bool} :
    forall (t : Nat) (x0 : Int),
      (forall p : Int, x0 - (t : Int) ≤ p -> p ≤ x0 + (t : Int) -> a p = b p) ->
      evol a t x0 = evol b t x0
  | 0, x0, h => h x0 (by omega) (by omega)
  | t + 1, x0, h => by
    dsimp only [evol]
    rw [evol_cone_local_ns t (x0 - 1) (fun p h1 h2 => h p (by omega) (by omega)),
        evol_cone_local_ns t x0 (fun p h1 h2 => h p (by omega) (by omega)),
        evol_cone_local_ns t (x0 + 1) (fun p h1 h2 => h p (by omega) (by omega))]

private theorem agree_east_cone_ns {x1 x2 : Int -> Bool} {T : Nat}
    (hE : forall p : Int, 1 ≤ p -> x1 p = x2 p)
    (h0 : forall t : Nat, t ≤ T -> evol x1 t 0 = evol x2 t 0) :
    forall (s : Nat) (p : Int), s ≤ T -> 1 ≤ p -> evol x1 s p = evol x2 s p
  | 0, p, _, hp => hE p hp
  | s + 1, p, hs, hp => by
    dsimp only [evol]
    have h_l : evol x1 s (p - 1) = evol x2 s (p - 1) := by
      by_cases hp1 : p = 1
      · subst hp1; simpa using h0 s (by omega)
      · exact agree_east_cone_ns hE h0 s (p - 1) (by omega) (by omega)
    rw [h_l, agree_east_cone_ns hE h0 s p (by omega) hp,
        agree_east_cone_ns hE h0 s (p + 1) (by omega) (by omega)]

private theorem agree_west_cone_ns {x1 x2 : Int -> Bool} {T : Nat}
    (hE : forall p : Int, 1 ≤ p -> x1 p = x2 p)
    (h0 : forall t : Nat, t ≤ T -> evol x1 t 0 = evol x2 t 0) :
    forall (d s : Nat), d + s ≤ T -> evol x1 s (-(d : Int)) = evol x2 s (-(d : Int))
  | 0, s, hds => by simpa using h0 s (by omega)
  | d + 1, s, hds => by
    have h_top : evol x1 (s + 1) (-(d : Int)) = evol x2 (s + 1) (-(d : Int)) :=
      agree_west_cone_ns hE h0 d (s + 1) (by omega)
    have h_mid : evol x1 s (-(d : Int)) = evol x2 s (-(d : Int)) :=
      agree_west_cone_ns hE h0 d s (by omega)
    have h_rt : evol x1 s (-(d : Int) + 1) = evol x2 s (-(d : Int) + 1) := by
      cases d with
      | zero => simpa using agree_east_cone_ns hE h0 s 1 (by omega) (by omega)
      | succ d' =>
        rw [show -(((d' + 1 : Nat) : Int)) + 1 = -(d' : Int) by omega]
        exact agree_west_cone_ns hE h0 d' s (by omega)
    dsimp only [evol] at h_top
    rw [rule_eq_xor_or_ns, rule_eq_xor_or_ns, h_mid, h_rt,
        show -(d : Int) - 1 = -(((d + 1 : Nat) : Int)) by omega] at h_top
    exact xor_inj_left_ns h_top

private theorem patchWest_pos (w : List Bool) (b0 : Bool) (E : Int -> Bool) {p : Int} (hp : 1 ≤ p) :
    patchWest w b0 E p = E p := by
  dsimp only [patchWest]
  split
  · rfl
  · next hnp => exact absurd hp hnp

private theorem patchWest_neg (w : List Bool) (b0 : Bool) (E : Int -> Bool) {p : Int} (hp : p ≤ -1) :
    patchWest w b0 E p = w.getD ((-p - 1).toNat) false := by
  dsimp only [patchWest]
  split
  · omega
  · split
    · omega
    · rfl

private theorem conf_neg_eq_lc (E : Int -> Bool) (c : Nat -> Bool) {p : Int} (hp : p ≤ -1) :
    conf E c p = lc E c (-p).toNat 0 := by
  have hcf := evol_conf E c 0 p
  dsimp only [evol] at hcf; rw [hcf]
  split
  · omega
  · rfl

private theorem westTrace_invWestWord (T : Nat) (b0 : Bool) (E : Int -> Bool) {cs : List Bool} (hcs : cs.length = T) :
    westTrace T b0 E (invWestWord T b0 E cs) = cs := by
  let c := traceCol b0 cs
  let w := invWestWord T b0 E cs
  have h_loc : forall p : Int, -(T : Int) ≤ p -> p ≤ (T : Int) -> patchWest w b0 E p = conf E c p := by
    intro p hp1 hp2
    by_cases hp_pos : 1 ≤ p
    · rw [patchWest_pos w b0 E hp_pos, (realize E c).1 p hp_pos]
    · by_cases hp0 : p = 0
      · subst hp0
        have hc0 : conf E c 0 = b0 := (realize E c).2 0
        rw [hc0]; rfl
      · have hp_neg : p ≤ -1 := by omega
        rw [patchWest_neg w b0 E hp_neg, conf_neg_eq_lc E c hp_neg]
        have h_get : w.getD ((-p - 1).toNat) false = lc E c ((-p - 1).toNat + 1) 0 :=
          tabulateBool_getD T ((-p - 1).toNat) (fun m => lc E c (m + 1) 0) false (by omega)
        rw [h_get, show (-p).toNat = (-p - 1).toNat + 1 by omega]
  have h_step : forall s : Nat, s < T -> evol (patchWest w b0 E) (s + 1) 0 = cs.getD s false := by
    intro s hs
    have heq := evol_cone_local_ns (a := patchWest w b0 E) (b := conf E c) (s + 1) 0
      (fun p h1 h2 => h_loc p (by omega) (by omega))
    rw [heq, (realize E c).2 (s + 1)]; rfl
  dsimp only [westTrace]
  rw [tabulateBool_congr T h_step, ← hcs]
  exact tabulateBool_of_list cs

private theorem invWestWord_westTrace (T : Nat) (b0 : Bool) (E : Int -> Bool) {w : List Bool} (hw : w.length = T) :
    invWestWord T b0 E (westTrace T b0 E w) = w := by
  let cs := westTrace T b0 E w
  let c := traceCol b0 cs
  have hE : forall p : Int, 1 ≤ p -> patchWest w b0 E p = conf E c p := by
    intro p hp; rw [patchWest_pos w b0 E hp, (realize E c).1 p hp]
  have h0 : forall t : Nat, t ≤ T -> evol (patchWest w b0 E) t 0 = evol (conf E c) t 0 := by
    intro t ht; rw [(realize E c).2 t]
    cases t with
    | zero => dsimp only [evol, patchWest, c, traceCol]; rfl
    | succ s =>
      dsimp only [c, traceCol, cs, westTrace]
      exact (tabulateBool_getD T s (fun j => evol (patchWest w b0 E) (j + 1) 0) false (by omega)).symm
  have hw_eq : forall m : Nat, m < T -> lc E c (m + 1) 0 = w.getD m false := by
    intro m hm
    have hag := agree_west_cone_ns hE h0 (m + 1) 0 (by omega)
    dsimp only [evol] at hag
    have hp_neg : (-(((m + 1 : Nat) : Int))) ≤ -1 := by omega
    rw [patchWest_neg w b0 E hp_neg, conf_neg_eq_lc E c hp_neg,
        show (-(-(((m + 1 : Nat) : Int))) - 1).toNat = m by omega,
        show (-(-(((m + 1 : Nat) : Int)))).toNat = m + 1 by omega] at hag
    exact hag.symm
  dsimp only [invWestWord]
  rw [tabulateBool_congr T hw_eq, ← hw]
  exact tabulateBool_of_list w

private theorem map_not_not_ns : forall l : List Bool, (l.map (!·)).map (!·) = l
  | [] => rfl
  | b :: bs => by dsimp only [List.map]; rw [Bool.not_not, map_not_not_ns bs]

private theorem getD_map_not_ns : forall (l : List Bool) (i : Nat),
    i < l.length -> (l.map (!·)).getD i false = ! (l.getD i false)
  | [], _, hi => by dsimp only [List.length] at hi; omega
  | b :: _, 0, _ => rfl
  | _ :: bs, i + 1, hi => getD_map_not_ns bs i (by dsimp only [List.length] at hi; omega)

private theorem ones_complement_from_one_ns (f g : Nat -> Bool) :
    forall T : Nat, f 0 = g 0 -> (forall t : Nat, 1 ≤ t -> t ≤ T -> g t = ! f t) ->
      ones f (T + 1) + ones g (T + 1) = T + 2 * (if f 0 then 1 else 0)
  | 0, h0, _ => by dsimp only [ones]; rw [← h0]; cases f 0 <;> omega
  | T + 1, h0, hc => by
    have ih := ones_complement_from_one_ns f g T h0 (fun t h1 h2 => hc t h1 (by omega))
    have hlast := hc (T + 1) (by omega) (Nat.le_refl _)
    have hb := cond_nat_not (f (T + 1))
    have hf1 : ones f (T + 1 + 1) = ones f (T + 1) + (if f (T + 1) = true then 1 else 0) := rfl
    have hg1 : ones g (T + 1 + 1) = ones g (T + 1) + (if g (T + 1) = true then 1 else 0) := rfl
    rw [hf1, hg1]; simp only [hlast]; omega

/-- Eastern-pinned western-border bijection and antithetic involution: for every fixed horizon `T`,
origin bit `b0`, and eastern configuration `E`, `westTrace T b0 E` is a bijection from length-`T`
western borders onto length-`T` center traces `1..T` with inverse `invWestWord T b0 E`; flipping
the trace defines an involution `antiWestWord` (fixed-point-free for `1 <= T`) whose center
trajectory shares `b0` at time `0` and complements `w`'s center readings on `1..T`, so the sum of
`ones` along the two center traces over `0..T` equals `T + 2 * (if b0 then 1 else 0)`. -/
theorem eastern_pinned_western_bijection_and_antithetic_involution (T : Nat) (b0 : Bool) (E : Int -> Bool) :
    (forall cs : List Bool, cs.length = T ->
      (invWestWord T b0 E cs).length = T ∧
      westTrace T b0 E (invWestWord T b0 E cs) = cs ∧
      forall w : List Bool, w.length = T -> (westTrace T b0 E w = cs ↔ w = invWestWord T b0 E cs)) ∧
    (forall w : List Bool, w.length = T ->
      (antiWestWord T b0 E w).length = T ∧
      antiWestWord T b0 E (antiWestWord T b0 E w) = w ∧
      (1 ≤ T -> antiWestWord T b0 E w ≠ w) ∧
      (forall t : Nat, 1 ≤ t -> t ≤ T ->
        evol (patchWest (antiWestWord T b0 E w) b0 E) t 0 = ! evol (patchWest w b0 E) t 0) ∧
      ones (fun t => evol (patchWest w b0 E) t 0) (T + 1) +
        ones (fun t => evol (patchWest (antiWestWord T b0 E w) b0 E) t 0) (T + 1) =
        T + 2 * (if b0 then 1 else 0)) := by
  refine ⟨fun cs hcs => ⟨tabulateBool_len T _, westTrace_invWestWord T b0 E hcs, fun w hw => ⟨fun htr => ?_, fun hweq => ?_⟩⟩,
          fun w hw => ?_⟩
  · rw [← htr]; exact (invWestWord_westTrace T b0 E hw).symm
  · rw [hweq]; exact westTrace_invWestWord T b0 E hcs
  · have htr_len : (westTrace T b0 E w).length = T := tabulateBool_len T _
    have hmap_len : ((westTrace T b0 E w).map (!·)).length = T := by rw [List.length_map, htr_len]
    have hanti_len : (antiWestWord T b0 E w).length = T := tabulateBool_len T _
    have htr_anti : westTrace T b0 E (antiWestWord T b0 E w) = (westTrace T b0 E w).map (!·) :=
      westTrace_invWestWord T b0 E hmap_len
    have hinv2 : antiWestWord T b0 E (antiWestWord T b0 E w) = w := by
      change invWestWord T b0 E ((westTrace T b0 E (antiWestWord T b0 E w)).map (!·)) = w
      rw [htr_anti, map_not_not_ns]
      exact invWestWord_westTrace T b0 E hw
    have hfp : 1 ≤ T -> antiWestWord T b0 E w ≠ w := by
      intro hT1 heq
      have h0_eq : (westTrace T b0 E (antiWestWord T b0 E w)).getD 0 false = (westTrace T b0 E w).getD 0 false := by rw [heq]
      rw [htr_anti, getD_map_not_ns (westTrace T b0 E w) 0 (by omega)] at h0_eq
      cases hbit : (westTrace T b0 E w).getD 0 false <;> rw [hbit] at h0_eq <;> nomatch h0_eq
    have hcomp : forall t : Nat, 1 ≤ t -> t ≤ T ->
        evol (patchWest (antiWestWord T b0 E w) b0 E) t 0 = ! evol (patchWest w b0 E) t 0 := by
      intro t ht1 htT
      have hg1 := tabulateBool_getD T (t - 1) (fun s => evol (patchWest (antiWestWord T b0 E w) b0 E) (s + 1) 0) false (by omega)
      have hg2 := tabulateBool_getD T (t - 1) (fun s => evol (patchWest w b0 E) (s + 1) 0) false (by omega)
      rw [show t - 1 + 1 = t by omega] at hg1 hg2
      change (westTrace T b0 E (antiWestWord T b0 E w)).getD (t - 1) false = _ at hg1
      change (westTrace T b0 E w).getD (t - 1) false = _ at hg2
      rw [← hg1, ← hg2, htr_anti, getD_map_not_ns (westTrace T b0 E w) (t - 1) (by omega)]
    have hsum := ones_complement_from_one_ns
      (fun t => evol (patchWest w b0 E) t 0) (fun t => evol (patchWest (antiWestWord T b0 E w) b0 E) t 0)
      T rfl hcomp
    exact ⟨hanti_len, hinv2, hfp, hcomp, hsum⟩

/-! ### 4. Eastern-Independent Western Ensemble Sum & Binomial(`T`, `k`) Multiplicity -/

def allWords : Nat -> List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

def countTrue : List Bool -> Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

def binomNat : Nat -> Nat -> Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binomNat n (k + 1) + binomNat n k

def sumNatList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

def NoDupNs {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupNs xs

private theorem allWords_len : forall n : Nat, (allWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    dsimp only [allWords]; rw [List.length_append, List.length_map, List.length_map, allWords_len n, Nat.pow_succ]; omega

private theorem mem_allWords_iff : forall (n : Nat) (w : List Bool), w ∈ allWords n ↔ w.length = n
  | 0, [] => Iff.intro (fun _ => rfl) (fun _ => List.mem_singleton.mpr rfl)
  | 0, _ :: _ => Iff.intro (fun h => by simp [allWords] at h) (fun h => by dsimp only [List.length] at h; omega)
  | n + 1, [] => Iff.intro (fun h => by simp [allWords] at h) (fun h => by dsimp only [List.length] at h; omega)
  | n + 1, false :: ws => by
    dsimp only [allWords, List.length]; rw [List.mem_append, List.mem_map, List.mem_map]
    refine ⟨fun h => ?_, fun h => Or.inl ⟨ws, (mem_allWords_iff n ws).mpr (by omega), rfl⟩⟩
    rcases h with ⟨u, hu, heq⟩ | ⟨_, _, heq⟩
    · injection heq with _ huw; subst huw; have := (mem_allWords_iff n u).mp hu; omega
    · nomatch heq
  | n + 1, true :: ws => by
    dsimp only [allWords, List.length]; rw [List.mem_append, List.mem_map, List.mem_map]
    refine ⟨fun h => ?_, fun h => Or.inr ⟨ws, (mem_allWords_iff n ws).mpr (by omega), rfl⟩⟩
    rcases h with ⟨_, _, heq⟩ | ⟨u, hu, heq⟩
    · nomatch heq
    · injection heq with _ huw; subst huw; have := (mem_allWords_iff n u).mp hu; omega

private theorem nodup_append_ns {α : Type} : forall {l1 l2 : List α},
    NoDupNs l1 -> NoDupNs l2 -> (forall x, x ∈ l1 -> x ∉ l2) -> NoDupNs (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | x :: xs, l2, ⟨hx, hnd1⟩, h2, hdisj => by
    refine ⟨fun hm => ?_, nodup_append_ns hnd1 h2 (fun y hy => hdisj y (List.mem_cons_of_mem _ hy))⟩
    have hm' : x ∈ xs ++ l2 := hm
    rw [List.mem_append] at hm'
    rcases hm' with h_in1 | h_in2
    · exact hx h_in1
    · exact hdisj x List.mem_cons_self h_in2

private theorem nodup_map_ns {α β : Type} {f : α -> β} : forall {l : List α},
    NoDupNs l -> (forall x y, x ∈ l -> y ∈ l -> f x = f y -> x = y) -> NoDupNs (l.map f)
  | [], _, _ => trivial
  | x :: xs, ⟨hx, hnd⟩, hinj => by
    dsimp only [List.map, NoDupNs]
    refine ⟨fun hm => ?_, nodup_map_ns hnd (fun a b ha hb => hinj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have heq := hinj y x (List.mem_cons_of_mem _ hy) List.mem_cons_self hfy
    subst heq; exact hx hy

private theorem nodup_filter_ns {α : Type} (p : α -> Bool) : forall {l : List α}, NoDupNs l -> NoDupNs (l.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx, hnd⟩ => by
    dsimp only [List.filter]
    cases p x
    · exact nodup_filter_ns p hnd
    · exact ⟨fun hm => hx (List.mem_filter.mp hm).1, nodup_filter_ns p hnd⟩

private theorem allWords_nodup : forall n : Nat, NoDupNs (allWords n)
  | 0 => And.intro (fun h => nomatch h) trivial
  | n + 1 => by
    dsimp only [allWords]
    refine nodup_append_ns
      (nodup_map_ns (allWords_nodup n) (fun _ _ _ _ h => by injection h))
      (nodup_map_ns (allWords_nodup n) (fun _ _ _ _ h => by injection h))
      (fun z hz1 hz2 => ?_)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz1
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hz2
    nomatch heq

private theorem filter_erase_lt_ns {α : Type} [DecidableEq α] : forall (l : List α) (a : α),
    a ∈ l -> (l.filter (fun x => decide (x ≠ a))).length < l.length
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    dsimp only [List.filter]
    by_cases hxa : x = a
    · subst hxa; rw [decide_eq_false (fun hne => hne rfl)]; dsimp only [List.length_cons]
      have hle := List.length_filter_le (fun y => decide (y ≠ x)) xs; omega
    · have hm : a ∈ xs := by cases h with | head => exact absurd rfl hxa | tail _ ht => exact ht
      have ih := filter_erase_lt_ns xs a hm
      rw [decide_eq_true hxa]; dsimp only [List.length_cons]; omega

private theorem nodup_le_cover_ns {α : Type} [DecidableEq α] : forall (xs univ : List α),
    NoDupNs xs -> (forall x, x ∈ xs -> x ∈ univ) -> xs.length ≤ univ.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, univ, ⟨hnx, hnd⟩, hsub => by
    let univ' := univ.filter (fun y => decide (y ≠ x))
    have hlt := filter_erase_lt_ns univ x (hsub x List.mem_cons_self)
    have ih := nodup_le_cover_ns xs univ' hnd (fun y hy => List.mem_filter.mpr ⟨hsub y (List.mem_cons_of_mem _ hy), decide_eq_true (fun heq => by subst heq; exact hnx hy)⟩)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

-- Universal western-bijection filter transfer: for ANY predicate `P : List Bool -> Bool`,
-- filtering `w` in `allWords T` by `P (westTrace T b0 E w)` has the EXACT same cardinality as `(allWords T).filter P`!
private theorem filter_westTrace_card (T : Nat) (b0 : Bool) (E : Int -> Bool) (P : List Bool -> Bool) :
    ((allWords T).filter (fun w => P (westTrace T b0 E w))).length = ((allWords T).filter P).length := by
  let L1 := (allWords T).filter (fun w => P (westTrace T b0 E w))
  let F_cs := (allWords T).filter P
  let L2 := F_cs.map (invWestWord T b0 E)
  have hnd1 : NoDupNs L1 := nodup_filter_ns _ (allWords_nodup T)
  have hnd2 : NoDupNs L2 := nodup_map_ns (nodup_filter_ns P (allWords_nodup T)) (fun c1 c2 hc1 hc2 heq => by
    have hl1 : c1.length = T := (mem_allWords_iff T c1).mp (List.mem_filter.mp hc1).1
    have hl2 : c2.length = T := (mem_allWords_iff T c2).mp (List.mem_filter.mp hc2).1
    rw [← westTrace_invWestWord T b0 E hl1, ← westTrace_invWestWord T b0 E hl2, heq])
  have h12 : L1.length ≤ L2.length := nodup_le_cover_ns L1 L2 hnd1 (fun w hw => by
    obtain ⟨hw_all, hPw⟩ := List.mem_filter.mp hw
    have hwl : w.length = T := (mem_allWords_iff T w).mp hw_all
    refine List.mem_map.mpr ⟨westTrace T b0 E w, List.mem_filter.mpr ⟨(mem_allWords_iff T _).mpr (tabulateBool_len T _), hPw⟩, invWestWord_westTrace T b0 E hwl⟩)
  have h21 : L2.length ≤ L1.length := nodup_le_cover_ns L2 L1 hnd2 (fun w hw => by
    obtain ⟨cs, hcs_f, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hcs_all, hPcs⟩ := List.mem_filter.mp hcs_f
    have hcsl : cs.length = T := (mem_allWords_iff T cs).mp hcs_all
    refine List.mem_filter.mpr ⟨(mem_allWords_iff T _).mpr (tabulateBool_len T _), ?_⟩
    rwa [westTrace_invWestWord T b0 E hcsl])
  have hl2_eq : L2.length = F_cs.length := List.length_map _
  dsimp only [L1, F_cs] at *; omega

private theorem binomNat_zero_r : forall n : Nat, binomNat n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem allWords_filter_countTrue : forall (T k : Nat),
    ((allWords T).filter (fun cs => decide (countTrue cs = k))).length = binomNat T k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | T + 1, 0 => by
    rw [show allWords (T + 1) = (allWords T).map (false :: ·) ++ (allWords T).map (true :: ·) from rfl]
    dsimp only [binomNat]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    have hf : ((fun cs => decide (countTrue cs = 0)) ∘ (false :: ·)) = (fun cs => decide (countTrue cs = 0)) := by
      funext cs; simp [Function.comp, countTrue]
    have ht : (allWords T).filter ((fun cs => decide (countTrue cs = 0)) ∘ (true :: ·)) = [] := by
      rw [List.filter_eq_nil_iff]; intro cs _; simp [Function.comp, countTrue]
    rw [hf, allWords_filter_countTrue T 0, ht, binomNat_zero_r T]; rfl
  | T + 1, k + 1 => by
    rw [show allWords (T + 1) = (allWords T).map (false :: ·) ++ (allWords T).map (true :: ·) from rfl]
    dsimp only [binomNat]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    have hf : ((fun cs => decide (countTrue cs = k + 1)) ∘ (false :: ·)) = (fun cs => decide (countTrue cs = k + 1)) := by
      funext cs; simp [Function.comp, countTrue]
    have ht : ((fun cs => decide (countTrue cs = k + 1)) ∘ (true :: ·)) = (fun cs => decide (countTrue cs = k)) := by
      funext cs; dsimp only [Function.comp]
      have hct : countTrue (true :: cs) = 1 + countTrue cs := rfl
      exact decide_eq_decide.mpr ⟨fun h => by rw [hct] at h; omega, fun h => by rw [hct]; omega⟩
    rw [hf, ht, allWords_filter_countTrue T (k + 1), allWords_filter_countTrue T k]

private theorem countTrue_tabulate_eq_ones : forall (T : Nat) (f : Nat -> Bool),
    countTrue (tabulateBool T f) = ones f T
  | 0, _ => rfl
  | T + 1, f => by
    dsimp only [tabulateBool, countTrue]
    rw [countTrue_tabulate_eq_ones T (fun i => f (i + 1))]
    have hsh := ones_add_ns f 1 T
    rw [Nat.add_comm 1 T] at hsh
    have h1 : ones f 1 = (if f 0 = true then 1 else 0) := by rw [ones, ones]; omega
    rw [h1] at hsh; exact hsh.symm

private theorem allWords_coord_true_count : forall (T s : Nat),
    1 ≤ T -> s < T -> ((allWords T).filter (fun cs => cs.getD s false)).length = 2 ^ (T - 1)
  | 0, _, hT, _ => by omega
  | 1, 0, _, _ => rfl
  | 1, _ + 1, _, hs => by omega
  | T + 2, 0, _, _ => by
    rw [show allWords (T + 2) = (allWords (T + 1)).map (false :: ·) ++ (allWords (T + 1)).map (true :: ·) from rfl]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    have hf : (allWords (T + 1)).filter ((fun cs : List Bool => cs.getD 0 false) ∘ (false :: ·)) = [] := by
      rw [List.filter_eq_nil_iff]; intro _ _; simp [Function.comp]
    have ht : (allWords (T + 1)).filter ((fun cs : List Bool => cs.getD 0 false) ∘ (true :: ·)) = allWords (T + 1) := by
      rw [List.filter_eq_self]; intro _ _; rfl
    rw [hf, ht, allWords_len (T + 1)]; dsimp only [List.length]; rw [Nat.zero_add]; rfl
  | T + 2, s + 1, _, hs => by
    rw [show allWords (T + 2) = (allWords (T + 1)).map (false :: ·) ++ (allWords (T + 1)).map (true :: ·) from rfl]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    have hf : ((fun cs : List Bool => cs.getD (s + 1) false) ∘ (false :: ·)) = (fun cs => cs.getD s false) := rfl
    have ht : ((fun cs : List Bool => cs.getD (s + 1) false) ∘ (true :: ·)) = (fun cs => cs.getD s false) := rfl
    rw [hf, ht, allWords_coord_true_count (T + 1) s (by omega) (by omega)]
    rw [show T + 2 - 1 = (T + 1 - 1) + 1 by omega, Nat.pow_succ]; omega

private theorem sumNatList_add_map {α : Type} (f g : α -> Nat) : forall l : List α,
    sumNatList (l.map (fun x => f x + g x)) = sumNatList (l.map f) + sumNatList (l.map g)
  | [] => rfl
  | x :: xs => by dsimp only [List.map, sumNatList]; rw [sumNatList_add_map f g xs]; omega

private theorem sumNatList_const {α : Type} (c : Nat) : forall l : List α,
    sumNatList (l.map (fun _ => c)) = c * l.length
  | [] => by dsimp only [List.map, sumNatList, List.length]; omega
  | _ :: xs => by dsimp only [List.map, sumNatList, List.length]; rw [sumNatList_const c xs, Nat.mul_add, Nat.mul_one]; omega

private theorem sumNatList_ind_bool {α : Type} (p : α -> Bool) : forall l : List α,
    sumNatList (l.map (fun x => if p x then 1 else 0)) = (l.filter p).length
  | [] => rfl
  | x :: xs => by
    dsimp only [List.map, sumNatList, List.filter]
    cases hpx : p x
    · simp [sumNatList_ind_bool p xs]
    · simp [sumNatList_ind_bool p xs]; omega

/-- Eastern-independent western ensemble sum and binomial law: for every fixed origin `b0` and
eastern configuration `E`, across all `2 ^ T` western borders in `allWords T`, (1) the number of
western borders producing `k` positive-time black center cells (`1..T`) equals `binomNat T k`,
and (2) for `1 <= T`, summing `ones` on `0..T` across `allWords T` equals
`(T + 2 * (if b0 then 1 else 0)) * 2 ^ (T - 1)`. -/
theorem eastern_independent_western_ensemble_sum_and_binomial_law (T : Nat) (b0 : Bool) (E : Int -> Bool) :
    (forall k : Nat,
      ((allWords T).filter (fun w => decide (ones (fun s => evol (patchWest w b0 E) (s + 1) 0) T = k))).length =
        binomNat T k) ∧
    (1 ≤ T ->
      sumNatList ((allWords T).map (fun w => ones (fun t => evol (patchWest w b0 E) t 0) (T + 1))) =
        (T + 2 * (if b0 then 1 else 0)) * 2 ^ (T - 1)) := by
  refine ⟨fun k => ?_, fun hT1 => ?_⟩
  · have hpred : (fun w => decide (ones (fun s => evol (patchWest w b0 E) (s + 1) 0) T = k)) =
                 (fun w => decide (countTrue (westTrace T b0 E w) = k)) := by
      funext w
      have hc : ones (fun s => evol (patchWest w b0 E) (s + 1) 0) T = countTrue (westTrace T b0 E w) :=
        (countTrue_tabulate_eq_ones T (fun s => evol (patchWest w b0 E) (s + 1) 0)).symm
      rw [hc]
    rw [hpred, filter_westTrace_card T b0 E (fun cs => decide (countTrue cs = k)), allWords_filter_countTrue T k]
  · -- Split `ones _ (T + 1)` into `(if b0 then 1 else 0)` + sum of `s < T` indicators:
    have hpos_sum : forall m : Nat, m ≤ T ->
        sumNatList ((allWords T).map (fun w => ones (fun s => evol (patchWest w b0 E) (s + 1) 0) m)) =
        m * 2 ^ (T - 1) := by
      intro m; induction m with
      | zero =>
        intro _
        change sumNatList ((allWords T).map (fun _ => 0)) = 0 * 2 ^ (T - 1)
        rw [sumNatList_const 0, Nat.zero_mul, Nat.zero_mul]
      | succ m' ihm =>
        intro hm1
        have h_ih := ihm (by omega)
        have hfn : (fun w : List Bool => ones (fun s => evol (patchWest w b0 E) (s + 1) 0) (m' + 1)) =
                   (fun w => ones (fun s => evol (patchWest w b0 E) (s + 1) 0) m' +
                             (if (westTrace T b0 E w).getD m' false then 1 else 0)) := by
          funext w; rw [ones]
          have hg : evol (patchWest w b0 E) (m' + 1) 0 = (westTrace T b0 E w).getD m' false :=
            (tabulateBool_getD T m' (fun s => evol (patchWest w b0 E) (s + 1) 0) false (by omega)).symm
          simp only [hg]
        rw [show (allWords T).map (fun w => ones (fun s => evol (patchWest w b0 E) (s + 1) 0) (m' + 1)) =
                 (allWords T).map (fun w => ones (fun s => evol (patchWest w b0 E) (s + 1) 0) m' +
                   (if (westTrace T b0 E w).getD m' false then 1 else 0)) by rw [hfn],
            sumNatList_add_map, h_ih, sumNatList_ind_bool (fun w => (westTrace T b0 E w).getD m' false),
            filter_westTrace_card T b0 E (fun cs => cs.getD m' false),
            allWords_coord_true_count T m' hT1 (by omega), Nat.succ_mul]
    have htot_fn : (fun w : List Bool => ones (fun t => evol (patchWest w b0 E) t 0) (T + 1)) =
                   (fun w => (if b0 then 1 else 0) + ones (fun s => evol (patchWest w b0 E) (s + 1) 0) T) := by
      funext w
      have h := ones_add_ns (fun t => evol (patchWest w b0 E) t 0) 1 T
      dsimp only [ones, evol, patchWest] at h
      have hrw : (fun t => evol (patchWest w b0 E) (t + 1) 0) = (fun s => evol (patchWest w b0 E) (s + 1) 0) := rfl
      rw [Nat.zero_add] at h
      rw [show 1 + T = T + 1 by omega] at h
      exact h
    rw [show (allWords T).map (fun w => ones (fun t => evol (patchWest w b0 E) t 0) (T + 1)) =
             (allWords T).map (fun w => (if b0 then 1 else 0) + ones (fun s => evol (patchWest w b0 E) (s + 1) 0) T) by rw [htot_fn],
        sumNatList_add_map, sumNatList_const (if b0 then 1 else 0), allWords_len T, hpos_sum T (Nat.le_refl T)]
    rw [show 2 ^ T = 2 ^ (T - 1) * 2 by conv => lhs; rw [show T = (T - 1) + 1 by omega, Nat.pow_succ]]
    cases b0 with
    | false =>
      change 0 * (2 ^ (T - 1) * 2) + T * 2 ^ (T - 1) = (T + 0) * 2 ^ (T - 1)
      rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    | true =>
      change 1 * (2 ^ (T - 1) * 2) + T * 2 ^ (T - 1) = (T + 2) * 2 ^ (T - 1)
      rw [Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 ^ (T - 1)) 2]; omega

/-! ### 5. Infinite-Horizon Anti-Center Singleton Twin & Problem 2 Mirror -/

def antiCenterTarget (t : Nat) : Bool :=
  if t = 0 then true else ! center t

def antiCenterSeed : Int -> Bool :=
  conf (fun _ => false) antiCenterTarget

private theorem seed_zero_true : seed 0 = true := by
  have h := evol_seed 0 0; dsimp only [evol, cell] at h; simpa using h

private theorem seed_pos_false {p : Int} (hp : 1 ≤ p) : seed p = false := by
  have h := evol_seed 0 p; dsimp only [evol, cell] at h
  rw [h]; exact decide_eq_false (by omega)

private theorem ones_not_sum_ns (g : Nat -> Bool) : forall T : Nat,
    ones (fun t => ! g t) T + ones g T = T
  | 0 => rfl
  | T + 1 => by dsimp only [ones]; have ih := ones_not_sum_ns g T; have hb := cond_nat_not (g T); omega

private theorem densityHalf_not_iff_ns (g : Nat -> Bool) :
    DensityHalf (fun t => ! g t) ↔ DensityHalf g := by
  have habs : forall T : Nat, (2 * (ones (fun t => ! g t) T : Int) - (T : Int)).natAbs =
                              (2 * (ones g T : Int) - (T : Int)).natAbs := by
    intro T; have hs := ones_not_sum_ns g T; omega
  refine ⟨fun h m => ?_, fun h m => ?_⟩
  · obtain ⟨T0, hT0⟩ := h m; exact ⟨T0, fun T hT => by rw [← habs T]; exact hT0 T hT⟩
  · obtain ⟨T0, hT0⟩ := h m; exact ⟨T0, fun T hT => by rw [habs T]; exact hT0 T hT⟩

private theorem S_antiCenter_sum : forall k : Nat,
    S center (k + 1) + S (fun t => evol antiCenterSeed t 0) (k + 1) = -2
  | 0 => by
    dsimp only [S, sumTo, z]
    have hc0 : center 0 = true := rfl
    have ha0 : evol antiCenterSeed 0 0 = true := (realize (fun _ => false) antiCenterTarget).2 0
    rw [hc0, ha0]; rfl
  | k + 1 => by
    have ih := S_antiCenter_sum k
    have hat : evol antiCenterSeed (k + 1) 0 = ! center (k + 1) :=
      (realize (fun _ => false) antiCenterTarget).2 (k + 1)
    dsimp only [S, sumTo, z] at ih ⊢
    rw [hat]
    have hpair : sign (center (k + 1)) + sign (! center (k + 1)) = 0 := by cases center (k + 1) <;> rfl
    omega

/-- Anti-center singleton twin and Problem 2 mirror: `antiCenterSeed` is the unique global
configuration agreeing with `seed` on the entire non-negative half-line `p >= 0` whose center
column satisfies `evol antiCenterSeed t 0 = ! center t` for all `t >= 1`; for every `N >= 1`,
`blackCount N + ones (evol antiCenterSeed . 0) N = N + 1` and `S center N + S (evol antiCenterSeed . 0) N = -2`,
yielding exact mirror equivalences for both `Problem1` and `Problem2`. -/
theorem anti_center_singleton_twin_and_problem2_mirror :
    ((forall p : Int, 0 ≤ p -> antiCenterSeed p = seed p) ∧
     (forall t : Nat, 1 ≤ t -> evol antiCenterSeed t 0 = ! center t) ∧
     (forall x : Int -> Bool,
       (forall p : Int, 0 ≤ p -> x p = seed p) ->
       (forall t : Nat, 1 ≤ t -> evol x t 0 = ! center t) -> x = antiCenterSeed)) ∧
    (forall N : Nat, 1 ≤ N ->
      blackCount N + ones (fun t => evol antiCenterSeed t 0) N = N + 1 ∧
      S center N + S (fun t => evol antiCenterSeed t 0) N = -2) ∧
    ((Problem1 ↔ ¬ EventuallyPeriodic (fun t => evol antiCenterSeed t 0)) ∧
     (Problem2 ↔ DensityHalf (fun t => evol antiCenterSeed t 0))) := by
  have ha0_eq : evol antiCenterSeed 0 0 = true := (realize (fun _ => false) antiCenterTarget).2 0
  have h_east : forall p : Int, 0 ≤ p -> antiCenterSeed p = seed p := by
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0; dsimp only [evol] at ha0_eq; rw [ha0_eq, seed_zero_true]
    · unfold antiCenterSeed
      rw [(realize (fun _ => false) antiCenterTarget).1 p (by omega), seed_pos_false (by omega)]
  have h_flip : forall t : Nat, 1 ≤ t -> evol antiCenterSeed t 0 = ! center t := by
    intro t ht; unfold antiCenterSeed
    rw [(realize (fun _ => false) antiCenterTarget).2 t]
    dsimp only [antiCenterTarget]; split
    · next h0 => omega
    · rfl
  refine ⟨⟨h_east, h_flip, fun x hxE hx0 => ?_⟩, fun N hN => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine unique (fun p hp => by rw [hxE p (by omega), h_east p (by omega)]) (fun t => ?_)
    cases t with
    | zero =>
      dsimp only [evol]; rw [hxE 0 (by omega), h_east 0 (by omega)]
    | succ s => rw [hx0 (s + 1) (by omega), h_flip (s + 1) (by omega)]
  · rw [blackCount_eq_ones N, show N = (N - 1) + 1 by omega]
    have hc0 : center 0 = evol antiCenterSeed 0 0 := by rw [ha0_eq]; rfl
    have hsum := ones_complement_from_one_ns center (fun t => evol antiCenterSeed t 0) (N - 1) hc0
      (fun t h1 _ => h_flip t h1)
    have hc0_t : (if center 0 = true then 1 else 0) = 1 := rfl
    rw [hc0_t] at hsum; omega
  · rw [show N = (N - 1) + 1 by omega]; exact S_antiCenter_sum (N - 1)
  · dsimp only [Problem1]
    refine ⟨fun hnp hep => hnp ?_, fun hnp hep => hnp ?_⟩
    · obtain ⟨N0, p, hp, hper⟩ := hep
      refine ⟨N0 + 1, p, hp, fun t ht => ?_⟩
      have heq := hper t (by omega)
      dsimp only at heq
      rw [h_flip (t + p) (by omega), h_flip t (by omega)] at heq
      have hnn := congrArg (!·) heq; rwa [Bool.not_not, Bool.not_not] at hnn
    · obtain ⟨N0, p, hp, hper⟩ := hep
      refine ⟨N0 + 1, p, hp, fun t ht => ?_⟩
      dsimp only
      rw [h_flip (t + p) (by omega), h_flip t (by omega), hper t (by omega)]
  · -- `Problem2` mirror via shift by `1` + bitwise complement invariance of `DensityHalf`:
    have hsh_eq : (fun t => evol antiCenterSeed (t + 1) 0) = (fun t => ! center (t + 1)) := by
      funext t; exact h_flip (t + 1) (by omega)
    exact problem2_iff_densityHalf.trans
      ((densityHalf_shift_iff_ns center 1).symm.trans
        ((densityHalf_not_iff_ns (fun t => center (t + 1))).symm.trans
          (by rw [← hsh_eq]; exact densityHalf_shift_iff_ns (fun t => evol antiCenterSeed t 0) 1)))

end Ruliology.CellularAutomata.Rule30NullStokesAndTwins
