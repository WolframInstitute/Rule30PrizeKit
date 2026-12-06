module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Relational distinction horizons, chiral medium refraction, and strained retrodictive minimal-path jumps

Establishes five universally quantified laws on relational distinction waves (`xor (evol a0) (evol b0)`)
and boundary-strained retrodictive minimal paths in Rule 30:

1. Involutive reconstruction, medium-invariant eastern distinction horizons across arbitrary backgrounds,
   and single-column eastern detection.
2. Exact chiral medium-refraction law for western distinction horizons.
3. Two-column indiscernibility westward collapse and relative Jen aperiodicity over periodic media.
4. Finite-cone retrodictive uniqueness and `xor`-gauge invariance of `coneDistWeight` on `[-T, T]`.
5. Chiral cloaking of `cloakSeed` at column `0` (`evol cloakSeed t 0 = false` vs. eastern detection)
   and linear minimal-path jump `0 -> (T + 3) / 2` for `observational_strain_linear_minimal_path_jump`
   with `T ≥ 1`, a fixed initial right segment (black at site `1`, white at sites `2..T`),
   and a white observed column `0` through `T`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DistinctionHorizons

set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization
/-! ### 1. Involutive Relational Distinction & Medium-Invariant Eastern Horizon -/

def distinction (a0 b0 : Int -> Bool) (t : Nat) (x : Int) : Bool :=
  xor (evol a0 t x) (evol b0 t x)

def HasRightmostDistinction (a0 b0 : Int -> Bool) (r : Int) : Prop :=
  a0 r ≠ b0 r ∧ forall x : Int, r < x -> a0 x = b0 x

def HasLeftmostDistinction (a0 b0 : Int -> Bool) (ell : Int) : Prop :=
  a0 ell ≠ b0 ell ∧ forall x : Int, x < ell -> a0 x = b0 x

private theorem distinction_step (a0 b0 : Int -> Bool) (t : Nat) (x : Int) :
    distinction a0 b0 (t + 1) x =
      xor (distinction a0 b0 t (x - 1))
        (xor ((evol a0 t x) || (evol a0 t (x + 1))) ((evol b0 t x) || (evol b0 t (x + 1)))) := by
  dsimp only [distinction, evol, rule]
  cases evol a0 t (x - 1) <;> cases evol b0 t (x - 1) <;>
    cases (evol a0 t x || evol a0 t (x + 1)) <;> cases (evol b0 t x || evol b0 t (x + 1)) <;> rfl

private theorem xor_eq_false_iff_eq (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem xor_eq_true_iff_ne (a b : Bool) : xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem east_horizon_aux {a0 b0 : Int -> Bool} {r : Int} (h : HasRightmostDistinction a0 b0 r) :
    forall t : Nat, (forall x : Int, r + (t : Int) < x -> distinction a0 b0 t x = false) ∧
                    distinction a0 b0 t (r + (t : Int)) = true
  | 0 => ⟨fun x hx => (xor_eq_false_iff_eq _ _).mpr (h.2 x (by omega)),
          by dsimp only [distinction, evol]; rw [Int.ofNat_zero, Int.add_zero]; exact (xor_eq_true_iff_ne _ _).mpr h.1⟩
  | t + 1 => by
    obtain ⟨hzero, hfront⟩ := east_horizon_aux h t
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [distinction_step]
      have hl : distinction a0 b0 t (x - 1) = false := hzero (x - 1) (by omega)
      have hc : evol a0 t x = evol b0 t x := (xor_eq_false_iff_eq _ _).mp (hzero x (by omega))
      have hr : evol a0 t (x + 1) = evol b0 t (x + 1) := (xor_eq_false_iff_eq _ _).mp (hzero (x + 1) (by omega))
      rw [hl, hc, hr, Bool.xor_self]; rfl
    · rw [distinction_step]
      have hl : distinction a0 b0 t (r + (((t + 1 : Nat) : Int)) - 1) = true := by
        rw [show r + (((t + 1 : Nat) : Int)) - 1 = r + (t : Int) by omega]; exact hfront
      have hc : evol a0 t (r + (((t + 1 : Nat) : Int))) = evol b0 t (r + (((t + 1 : Nat) : Int))) :=
        (xor_eq_false_iff_eq _ _).mp (hzero _ (by omega))
      have hr : evol a0 t (r + (((t + 1 : Nat) : Int)) + 1) = evol b0 t (r + (((t + 1 : Nat) : Int)) + 1) :=
        (xor_eq_false_iff_eq _ _).mp (hzero _ (by omega))
      rw [hl, hc, hr, Bool.xor_self]; rfl

-- Discrete easternmost disagreement finder in `[L, R]`:
private theorem exists_rightmost_diff (a0 b0 : Int -> Bool) (R : Int) (hag_east : forall x : Int, R < x -> a0 x = b0 x) :
    forall (k : Nat) (L : Int), R - L ≤ (k : Int) ->
      (forall x : Int, L ≤ x -> a0 x = b0 x) ∨ (exists r : Int, L ≤ r ∧ r ≤ R ∧ HasRightmostDistinction a0 b0 r)
  | 0, L, hle => by
    by_cases hRL : R < L
    · exact Or.inl (fun x hx => hag_east x (by omega))
    · have heq : L = R := by omega
      subst heq
      by_cases hd : a0 L = b0 L
      · exact Or.inl (fun x hx => if hxL : x = L then by subst hxL; exact hd else hag_east x (by omega))
      · exact Or.inr ⟨L, Int.le_refl L, Int.le_refl L, hd, hag_east⟩
  | k + 1, L, hle => by
    by_cases hRL : R < L
    · exact Or.inl (fun x hx => hag_east x (by omega))
    · -- Check at `R` first? Even simpler: step `L + 1`!
      rcases exists_rightmost_diff a0 b0 R hag_east k (L + 1) (by omega) with hall1 | ⟨r, hr1, hr2, hdist⟩
      · by_cases hdL : a0 L = b0 L
        · exact Or.inl (fun x hx => if hxL : x = L then by subst hxL; exact hdL else hall1 x (by omega))
        · exact Or.inr ⟨L, Int.le_refl L, by omega, hdL, fun x hx => hall1 x (by omega)⟩
      · exact Or.inr ⟨r, by omega, hr2, hdist⟩

/-- Involutive relational distinction and medium-invariant eastern horizon: (1) `a0`'s evolution
is reconstructed from reference `b0` via `xor (evol b0 t x) (distinction a0 b0 t x)`, (2) any
rightmost distinction `r` propagates unattenuated along `r + t` across *every* reference universe
`b0`, and (3) agreement east of `R` plus agreement at a single column `x0 >= R` up to time
`(x0 - L).toNat` forces `a0 x = b0 x` for all `x >= L`. -/
theorem relational_distinction_and_east_horizon_invariance (a0 b0 : Int -> Bool) :
    (forall (t : Nat) (x : Int),
      evol a0 t x = xor (evol b0 t x) (distinction a0 b0 t x) ∧
      (distinction a0 b0 t x = false ↔ evol a0 t x = evol b0 t x)) ∧
    (forall (r : Int), HasRightmostDistinction a0 b0 r ->
      forall t : Nat, (forall x : Int, r + (t : Int) < x -> distinction a0 b0 t x = false) ∧
                      distinction a0 b0 t (r + (t : Int)) = true) ∧
    (forall (L R x0 : Int), R ≤ x0 -> (forall x : Int, R < x -> a0 x = b0 x) ->
      (forall t : Nat, t ≤ (x0 - L).toNat -> evol a0 t x0 = evol b0 t x0) ->
      forall x : Int, L ≤ x -> a0 x = b0 x) := by
  refine ⟨fun t x => ⟨?_, xor_eq_false_iff_eq _ _⟩, fun r hr => east_horizon_aux hr, fun L R x0 hRx0 hag hcol x hx => ?_⟩
  · dsimp only [distinction]; cases evol a0 t x <;> cases evol b0 t x <;> rfl
  · rcases exists_rightmost_diff a0 b0 R hag (R - L).toNat L (by omega) with hall | ⟨r, hLr, hrR, hdist⟩
    · exact hall x hx
    · let t_hit : Nat := (x0 - r).toNat
      have ht_le : t_hit ≤ (x0 - L).toNat := by dsimp only [t_hit]; omega
      have hx0_eq : r + (t_hit : Int) = x0 := by dsimp only [t_hit]; omega
      have htr := (east_horizon_aux hdist t_hit).2
      rw [hx0_eq] at htr
      have hfa : distinction a0 b0 t_hit x0 = false := (xor_eq_false_iff_eq _ _).mpr (hcol t_hit ht_le)
      rw [htr] at hfa; nomatch hfa

/-! ### 2. Medium-Refracted Western Distinction Horizon -/

/-- Medium-refracted western distinction horizon: for every pair `(a0, b0)` with a leftmost
distinction `ell`, (1) `distinction a0 b0 t x = false` for all `x < ell - t`, and (2) at the
western horizon `ell - t`, `distinction a0 b0 t (ell - t) = true` holds if and only if every
encountered reference cell `evol b0 s (ell - s - 1)` (`s < t`) is white (`false`). -/
theorem western_distinction_horizon_refraction {a0 b0 : Int -> Bool} {ell : Int}
    (h : HasLeftmostDistinction a0 b0 ell) :
    forall t : Nat,
      (forall x : Int, x < ell - (t : Int) -> distinction a0 b0 t x = false) ∧
      (distinction a0 b0 t (ell - (t : Int)) = true ↔
        forall s : Nat, s < t -> evol b0 s (ell - (s : Int) - 1) = false) := by
  intro t; induction t with
  | zero =>
    refine ⟨fun x hx => (xor_eq_false_iff_eq _ _).mpr (h.2 x (by omega)), ?_⟩
    dsimp only [distinction, evol]; rw [Int.ofNat_zero, Int.sub_zero]
    exact ⟨fun _ s hs => by omega, fun _ => (xor_eq_true_iff_ne _ _).mpr h.1⟩
  | succ t' ih =>
    obtain ⟨hvac, hiff⟩ := ih
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [distinction_step]
      have hl : distinction a0 b0 t' (x - 1) = false := hvac (x - 1) (by omega)
      have hc : evol a0 t' x = evol b0 t' x := (xor_eq_false_iff_eq _ _).mp (hvac x (by omega))
      have hr : evol a0 t' (x + 1) = evol b0 t' (x + 1) := (xor_eq_false_iff_eq _ _).mp (hvac (x + 1) (by omega))
      rw [hl, hc, hr, Bool.xor_self]; rfl
    · let x_new : Int := ell - (((t' + 1 : Nat) : Int))
      change distinction a0 b0 (t' + 1) x_new = true ↔ _
      rw [distinction_step]
      have hl : distinction a0 b0 t' (x_new - 1) = false := hvac (x_new - 1) (by dsimp only [x_new]; omega)
      have hc_eq : evol a0 t' x_new = evol b0 t' x_new := (xor_eq_false_iff_eq _ _).mp (hvac x_new (by dsimp only [x_new]; omega))
      have hx_p1 : x_new + 1 = ell - (t' : Int) := by dsimp only [x_new]; omega
      have hx_eq : x_new = ell - (t' : Int) - 1 := by dsimp only [x_new]; omega
      rw [hl, Bool.false_xor, hc_eq, hx_p1]
      -- Notice `xor (u || a_r) (u || b_r) = true <-> u = false ∧ xor a_r b_r = true`!
      have hgate : forall u ar br : Bool, (xor (u || ar) (u || br) = true) ↔ (u = false ∧ xor ar br = true) := by
        intro u ar br; cases u <;> cases ar <;> cases br <;> decide
      rw [hgate (evol b0 t' x_new) (evol a0 t' (ell - (t' : Int))) (evol b0 t' (ell - (t' : Int)))]
      change (evol b0 t' x_new = false ∧ distinction a0 b0 t' (ell - (t' : Int)) = true) ↔ _
      rw [hx_eq, hiff]
      refine ⟨fun ⟨hnow, hprev⟩ s hs => ?_, fun hall => ⟨hall t' (by omega), fun s hs => hall s (by omega)⟩⟩
      by_cases hst : s = t'
      · subst hst; exact hnow
      · exact hprev s (by omega)

/-! ### 3. Two-Column Indiscernibility Collapse & Relative Jen Transfer Over Periodic Media -/

private theorem periodic_mul_dh {f : Nat -> Bool} {T P : Nat} (hf : forall t, T ≤ t -> f (t + P) = f t) :
    forall (k t : Nat), T ≤ t -> f (t + k * P) = f t
  | 0, t, _ => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, t, ht => by rw [Nat.succ_mul, ← Nat.add_assoc, hf (t + k * P) (by omega), periodic_mul_dh hf k t ht]

private theorem step_west_period_pair {a0 : Int -> Bool} {x0 : Int} {T P : Nat}
    (ha0 : forall t, T ≤ t -> evol a0 (t + P) x0 = evol a0 t x0)
    (ha1 : forall t, T ≤ t -> evol a0 (t + P) (x0 + 1) = evol a0 t (x0 + 1)) :
    forall (d t : Nat), T ≤ t -> evol a0 (t + P) (x0 - (d : Int)) = evol a0 t (x0 - (d : Int)) := by
  have hone : forall (y : Int),
      (forall t, T ≤ t -> evol a0 (t + P) y = evol a0 t y) ->
      (forall t, T ≤ t -> evol a0 (t + P) (y + 1) = evol a0 t (y + 1)) ->
      forall t, T ≤ t -> evol a0 (t + P) (y - 1) = evol a0 t (y - 1) := by
    intro y hy0 hy1 t ht
    have hinv : forall s : Nat, evol a0 s (y - 1) = xor (evol a0 (s + 1) y) (evol a0 s y || evol a0 s (y + 1)) := by
      intro s; dsimp only [evol, rule]; cases evol a0 s (y - 1) <;> cases (evol a0 s y || evol a0 s (y + 1)) <;> rfl
    rw [hinv (t + P), hinv t, show t + P + 1 = (t + 1) + P by omega, hy0 (t + 1) (by omega), hy0 t ht, hy1 t ht]
  have hall : forall (n : Nat) (y : Int),
      (forall t, T ≤ t -> evol a0 (t + P) y = evol a0 t y) ->
      (forall t, T ≤ t -> evol a0 (t + P) (y + 1) = evol a0 t (y + 1)) ->
      forall t, T ≤ t -> evol a0 (t + P) (y - (n : Int)) = evol a0 t (y - (n : Int)) := by
    intro n; induction n with
    | zero => intro y hy0 _ t ht; rw [Int.ofNat_zero, Int.sub_zero]; exact hy0 t ht
    | succ n' ihn =>
      intro y hy0 hy1 t ht
      have hm1 := hone y hy0 hy1
      have hrec := ihn (y - 1) hm1 (fun s hs => by rw [show y - 1 + 1 = y by omega]; exact hy0 s hs) t ht
      rwa [show y - 1 - (n' : Int) = y - (((n' + 1 : Nat) : Int)) by omega] at hrec
  exact fun d t ht => hall d x0 ha0 ha1 t ht

/-- Two-column indiscernibility collapse and relative Jen aperiodicity over periodic media:
(1) if `a0` and `b0` become indiscernible on `(x0, x0 + 1)` from `T0` onward, they are
indiscernible on `(x0 - d)` for all `d : Nat` and `t >= T0`; and (2) if `b0` is white west of
`ell` and temporally periodic on `(x0, x0 + 1)` while `HasLeftmostDistinction a0 b0 ell` holds,
then `distinction a0 b0` at `x0` and `x0 + 1` cannot both be eventually periodic. -/
theorem two_column_indiscernibility_and_periodic_medium_transfer (a0 b0 : Int -> Bool) :
    (forall (x0 : Int) (T0 : Nat),
      (forall t : Nat, T0 ≤ t -> distinction a0 b0 t x0 = false ∧ distinction a0 b0 t (x0 + 1) = false) ->
      forall (d t : Nat), T0 ≤ t -> distinction a0 b0 t (x0 - (d : Int)) = false) ∧
    (forall (ell x0 : Int), HasLeftmostDistinction a0 b0 ell -> (forall x : Int, x < ell -> b0 x = false) ->
      EventuallyPeriodic (fun t => evol b0 t x0) -> EventuallyPeriodic (fun t => evol b0 t (x0 + 1)) ->
      ¬ (EventuallyPeriodic (fun t => distinction a0 b0 t x0) ∧
         EventuallyPeriodic (fun t => distinction a0 b0 t (x0 + 1)))) := by
  refine ⟨?_, ?_⟩
  · intro x0 T0 hpair d
    induction d generalizing x0 with
    | zero => intro t ht; rw [Int.ofNat_zero, Int.sub_zero]; exact (hpair t ht).1
    | succ d' ih =>
      have hm1 : forall t : Nat, T0 ≤ t -> distinction a0 b0 t (x0 - 1) = false := by
        intro t ht
        have hst := distinction_step a0 b0 t x0
        have htop : distinction a0 b0 (t + 1) x0 = false := (hpair (t + 1) (by omega)).1
        have hc : evol a0 t x0 = evol b0 t x0 := (xor_eq_false_iff_eq _ _).mp (hpair t ht).1
        have hr : evol a0 t (x0 + 1) = evol b0 t (x0 + 1) := (xor_eq_false_iff_eq _ _).mp (hpair t ht).2
        rw [htop, hc, hr, Bool.xor_self, Bool.xor_false] at hst; exact hst.symm
      intro t ht
      have hrec := ih (x0 - 1) (fun s hs => ⟨hm1 s hs, by rw [show x0 - 1 + 1 = x0 by omega]; exact (hpair s hs).1⟩) t ht
      rwa [show x0 - 1 - (d' : Int) = x0 - (((d' + 1 : Nat) : Int)) by omega] at hrec
  · intro ell x0 hld hb_vac ⟨Tb0, Pb0, hPb0, hb0⟩ ⟨Tb1, Pb1, hPb1, hb1⟩ ⟨⟨Td0, Pd0, hPd0, hd0⟩, ⟨Td1, Pd1, hPd1, hd1⟩⟩
    -- Combine the 4 periods into `P = Pb0 * Pb1 * Pd0 * Pd1 > 0` from `T = Tb0 + Tb1 + Td0 + Td1`:
    let T := Tb0 + Tb1 + Td0 + Td1
    let P := Pb0 * Pb1 * Pd0 * Pd1
    have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hPb0 hPb1) hPd0) hPd1
    have hb0_P : forall t, T ≤ t -> evol b0 (t + P) x0 = evol b0 t x0 := fun t ht => by
      have heq : P = (Pb1 * Pd0 * Pd1) * Pb0 := by
        dsimp only [P]
        rw [Nat.mul_comm Pb0 Pb1, Nat.mul_assoc Pb1 Pb0 Pd0, Nat.mul_comm Pb0 Pd0, ← Nat.mul_assoc Pb1 Pd0 Pb0,
            Nat.mul_assoc (Pb1 * Pd0) Pb0 Pd1, Nat.mul_comm Pb0 Pd1, ← Nat.mul_assoc (Pb1 * Pd0) Pd1 Pb0]
      rw [heq]; exact periodic_mul_dh (f := fun s => evol b0 s x0) hb0 (Pb1 * Pd0 * Pd1) t (by dsimp only [T] at ht; omega)
    have hb1_P : forall t, T ≤ t -> evol b0 (t + P) (x0 + 1) = evol b0 t (x0 + 1) := fun t ht => by
      have heq : P = (Pb0 * Pd0 * Pd1) * Pb1 := by
        dsimp only [P]
        rw [Nat.mul_assoc Pb0 Pb1 Pd0, Nat.mul_comm Pb1 Pd0, ← Nat.mul_assoc Pb0 Pd0 Pb1,
            Nat.mul_assoc (Pb0 * Pd0) Pb1 Pd1, Nat.mul_comm Pb1 Pd1, ← Nat.mul_assoc (Pb0 * Pd0) Pd1 Pb1]
      rw [heq]; exact periodic_mul_dh (f := fun s => evol b0 s (x0 + 1)) hb1 (Pb0 * Pd0 * Pd1) t (by dsimp only [T] at ht; omega)
    have hd0_P : forall t, T ≤ t -> distinction a0 b0 (t + P) x0 = distinction a0 b0 t x0 := fun t ht => by
      have heq : P = (Pb0 * Pb1 * Pd1) * Pd0 := by dsimp only [P]; rw [Nat.mul_assoc (Pb0 * Pb1) Pd0 Pd1, Nat.mul_comm Pd0 Pd1, ← Nat.mul_assoc]
      rw [heq]; exact periodic_mul_dh (f := fun s => distinction a0 b0 s x0) hd0 (Pb0 * Pb1 * Pd1) t (by dsimp only [T] at ht; omega)
    have hd1_P : forall t, T ≤ t -> distinction a0 b0 (t + P) (x0 + 1) = distinction a0 b0 t (x0 + 1) := fun t ht =>
      periodic_mul_dh (f := fun s => distinction a0 b0 s (x0 + 1)) hd1 (Pb0 * Pb1 * Pd0) t (by dsimp only [T] at ht; omega)
    -- Then `a0` is ALSO `P`-periodic at `x0` and `x0 + 1` via `evol a0 = xor (evol b0) distinction`!
    have ha0_P : forall t, T ≤ t -> evol a0 (t + P) x0 = evol a0 t x0 := fun t ht => by
      rw [(relational_distinction_and_east_horizon_invariance a0 b0).1 (t + P) x0 |>.1,
          (relational_distinction_and_east_horizon_invariance a0 b0).1 t x0 |>.1, hb0_P t ht, hd0_P t ht]
    have ha1_P : forall t, T ≤ t -> evol a0 (t + P) (x0 + 1) = evol a0 t (x0 + 1) := fun t ht => by
      rw [(relational_distinction_and_east_horizon_invariance a0 b0).1 (t + P) (x0 + 1) |>.1,
          (relational_distinction_and_east_horizon_invariance a0 b0).1 t (x0 + 1) |>.1, hb1_P t ht, hd1_P t ht]
    have ha_west := step_west_period_pair ha0_P ha1_P
    have hb_west := step_west_period_pair hb0_P hb1_P
    -- Furthermore, `b0` stays `false` strictly west of `ell - t` for all `t`!
    have hb_cone_vac : forall (t : Nat) (x : Int), x < ell - (t : Int) -> evol b0 t x = false := by
      intro t; induction t with
      | zero => intro x hx; exact hb_vac x (by omega)
      | succ t' ih => intro x hx; dsimp only [evol]; rw [ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]; rfl
    -- Pick `t_star >= T` such that `ell - (t_star + P) <= x0`!
    let t_star : Nat := T + (ell - x0).toNat
    let d : Nat := (x0 - (ell - (((t_star + P : Nat) : Int)))).toNat
    have hd_pos : x0 - (d : Int) = ell - (((t_star + P : Nat) : Int)) := by dsimp only [d, t_star]; omega
    have hd_per : distinction a0 b0 (t_star + P) (x0 - (d : Int)) = distinction a0 b0 t_star (x0 - (d : Int)) := by
      dsimp only [distinction]; rw [ha_west d t_star (by dsimp only [t_star]; omega), hb_west d t_star (by dsimp only [t_star]; omega)]
    have htr : distinction a0 b0 (t_star + P) (x0 - (d : Int)) = true := by
      rw [hd_pos]; exact (western_distinction_horizon_refraction hld (t_star + P)).2.mpr (fun s _ => hb_cone_vac s _ (by omega))
    have hfa : distinction a0 b0 t_star (x0 - (d : Int)) = false := by
      rw [hd_pos]; exact (western_distinction_horizon_refraction hld t_star).1 _ (by omega)
    rw [htr, hfa] at hd_per; nomatch hd_per

private theorem realize_dh_helper (R : Int -> Bool) (c : Nat -> Bool) :
    exists r0 : Int -> Bool, (forall x : Int, 1 ≤ x -> r0 x = R x) ∧ (forall t : Nat, evol r0 t 0 = c t) := by
  obtain ⟨r0, hR, hc, _⟩ := column_realizable_unique R c
  exact ⟨r0, hR, hc⟩

/-! ### 4. Finite-Cone Retrodictive Uniqueness & Distinction Metric Invariance -/

def westDistSum (a0 b0 : Int -> Bool) : Nat -> Nat
  | 0 => 0
  | m + 1 => westDistSum a0 b0 m + (if xor (a0 (-(((m + 1 : Nat) : Int)))) (b0 (-(((m + 1 : Nat) : Int)))) then 1 else 0)

def eastDistSum (a0 b0 : Int -> Bool) : Nat -> Nat
  | 0 => 0
  | m + 1 => eastDistSum a0 b0 m + (if xor (a0 (((m + 1 : Nat) : Int))) (b0 (((m + 1 : Nat) : Int))) then 1 else 0)

def coneDistWeight (T : Nat) (a0 b0 : Int -> Bool) : Nat :=
  westDistSum a0 b0 T + (if xor (a0 0) (b0 0) then 1 else 0) + eastDistSum a0 b0 T

def coneSeedWeight (T : Nat) (r0 : Int -> Bool) : Nat :=
  coneDistWeight T r0 (fun _ => false)

private theorem westDistSum_zero_iff (a0 b0 : Int -> Bool) :
    forall T : Nat, westDistSum a0 b0 T = 0 ↔ (forall m : Nat, 1 ≤ m -> m ≤ T -> a0 (-(m : Int)) = b0 (-(m : Int)))
  | 0 => ⟨fun _ _ h1 h2 => by omega, fun _ => rfl⟩
  | T + 1 => by
    dsimp only [westDistSum]
    refine ⟨fun hz m hm1 hm2 => ?_, fun hall => ?_⟩
    · by_cases hmT : m ≤ T
      · exact (westDistSum_zero_iff a0 b0 T).mp (by omega) m hm1 hmT
      · have hmeq : m = T + 1 := by omega
        subst hmeq
        cases hxb : xor (a0 (-(((T + 1 : Nat) : Int)))) (b0 (-(((T + 1 : Nat) : Int))))
        · exact (xor_eq_false_iff_eq _ _).mp hxb
        · rw [hxb, ite_eq_left rfl] at hz; omega
    · have hzT : westDistSum a0 b0 T = 0 := (westDistSum_zero_iff a0 b0 T).mpr (fun m h1 h2 => hall m h1 (by omega))
      have heq : a0 (-(((T + 1 : Nat) : Int))) = b0 (-(((T + 1 : Nat) : Int))) := hall (T + 1) (by omega) (Nat.le_refl _)
      rw [hzT, heq, Bool.xor_self]; rfl

private theorem eastDistSum_zero_iff (a0 b0 : Int -> Bool) :
    forall T : Nat, eastDistSum a0 b0 T = 0 ↔ (forall m : Nat, 1 ≤ m -> m ≤ T -> a0 (m : Int) = b0 (m : Int))
  | 0 => ⟨fun _ _ h1 h2 => by omega, fun _ => rfl⟩
  | T + 1 => by
    dsimp only [eastDistSum]
    refine ⟨fun hz m hm1 hm2 => ?_, fun hall => ?_⟩
    · by_cases hmT : m ≤ T
      · exact (eastDistSum_zero_iff a0 b0 T).mp (by omega) m hm1 hmT
      · have hmeq : m = T + 1 := by omega
        subst hmeq
        cases hxb : xor (a0 (((T + 1 : Nat) : Int))) (b0 (((T + 1 : Nat) : Int)))
        · exact (xor_eq_false_iff_eq _ _).mp hxb
        · rw [hxb, ite_eq_left rfl] at hz; omega
    · have hzT : eastDistSum a0 b0 T = 0 := (eastDistSum_zero_iff a0 b0 T).mpr (fun m h1 h2 => hall m h1 (by omega))
      have heq : a0 (((T + 1 : Nat) : Int)) = b0 (((T + 1 : Nat) : Int)) := hall (T + 1) (by omega) (Nat.le_refl _)
      rw [hzT, heq, Bool.xor_self]; rfl

private theorem cone_retrodiction_agree {r1 r2 : Int -> Bool} {T : Nat}
    (heast : forall x : Int, 1 ≤ x -> x ≤ (T : Int) -> r1 x = r2 x)
    (hcol : forall t : Nat, t ≤ T -> evol r1 t 0 = evol r2 t 0) :
    forall x : Int, -(T : Int) ≤ x -> x ≤ (T : Int) -> r1 x = r2 x := by
  have htri_e : forall (t : Nat), t ≤ T -> forall (p : Int), 1 ≤ p -> p ≤ (T : Int) - (t : Int) -> evol r1 t p = evol r2 t p := by
    intro t; induction t with
    | zero => intro _ p hp1 hp2; exact heast p hp1 (by omega)
    | succ t' ih =>
      intro ht1 p hp1 hp2; dsimp only [evol]
      have hc : evol r1 t' p = evol r2 t' p := ih (by omega) p hp1 (by omega)
      have hr : evol r1 t' (p + 1) = evol r2 t' (p + 1) := ih (by omega) (p + 1) (by omega) (by omega)
      have hl : evol r1 t' (p - 1) = evol r2 t' (p - 1) := by
        by_cases hp_one : p = 1
        · subst hp_one; simpa using hcol t' (by omega)
        · exact ih (by omega) (p - 1) (by omega) (by omega)
      rw [hl, hc, hr]
  have htri_w : forall (m : Nat), m ≤ T -> forall (t : Nat), t ≤ T - m -> evol r1 t (-(m : Int)) = evol r2 t (-(m : Int)) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro hmT t ht
      rcases m with _ | m'
      · rw [Int.ofNat_zero, Int.neg_zero]; exact hcol t (by omega)
      · have hinv : forall r : Int -> Bool, evol r t (-(((m' + 1 : Nat) : Int))) =
            xor (evol r (t + 1) (-(m' : Int))) (evol r t (-(m' : Int)) || evol r t (-(m' : Int) + 1)) := by
          intro r; dsimp only [evol, rule]
          rw [show -(m' : Int) - 1 = -(((m' + 1 : Nat) : Int)) by omega]
          cases evol r t (-(((m' + 1 : Nat) : Int))) <;> cases (evol r t (-(m' : Int)) || evol r t (-(m' : Int) + 1)) <;> rfl
        rw [hinv r1, hinv r2]
        have htop : evol r1 (t + 1) (-(m' : Int)) = evol r2 (t + 1) (-(m' : Int)) := ihm m' (by omega) (by omega) (t + 1) (by omega)
        have hc : evol r1 t (-(m' : Int)) = evol r2 t (-(m' : Int)) := ihm m' (by omega) (by omega) t (by omega)
        have hr : evol r1 t (-(m' : Int) + 1) = evol r2 t (-(m' : Int) + 1) := by
          rcases m' with _ | m''
          · rw [Int.ofNat_zero, Int.neg_zero, Int.zero_add]; exact htri_e t (by omega) 1 (by omega) (by omega)
          · rw [show -(((m'' + 1 : Nat) : Int)) + 1 = -(m'' : Int) by omega]
            exact ihm m'' (by omega) (by omega) t (by omega)
        rw [htop, hc, hr]
  intro x hx1 hx2
  by_cases hpos : 1 ≤ x
  · exact heast x hpos hx2
  · let m : Nat := (-x).toNat
    have hx_eq : x = -(m : Int) := by dsimp only [m]; omega
    rw [hx_eq]; exact htri_w m (by dsimp only [m]; omega) 0 (by omega)

/-- Finite-cone retrodictive uniqueness and distinction metric invariance: (1) `coneDistWeight T`
satisfies Leibniz indiscernibility on `[-T, T]` and `xor`-gauge invariance, and (2) for every
target column history `c` and eastern boundary `R`, there exists an initial configuration `r0`
matching `R` on `[1, T]` and `c` on `[0, T]`, and any two such configurations have
`coneDistWeight T r1 r2 = 0` (`identical across [-T, T]`). -/
theorem cone_retrodiction_uniqueness_and_distinction_metric (T : Nat) :
    (forall a0 b0 : Int -> Bool,
      (coneDistWeight T a0 b0 = 0 ↔ forall x : Int, -(T : Int) ≤ x -> x ≤ (T : Int) -> a0 x = b0 x) ∧
      (forall g : Int -> Bool, coneDistWeight T (fun x => xor (a0 x) (g x)) (fun x => xor (b0 x) (g x)) = coneDistWeight T a0 b0)) ∧
    (forall (R : Int -> Bool) (c : Nat -> Bool),
      (exists r0 : Int -> Bool, (forall x : Int, 1 ≤ x -> x ≤ (T : Int) -> r0 x = R x) ∧ (forall t : Nat, t ≤ T -> evol r0 t 0 = c t)) ∧
      (forall r1 r2 : Int -> Bool,
        (forall x : Int, 1 ≤ x -> x ≤ (T : Int) -> r1 x = R x) ->
        (forall x : Int, 1 ≤ x -> x ≤ (T : Int) -> r2 x = R x) ->
        (forall t : Nat, t ≤ T -> evol r1 t 0 = c t) ->
        (forall t : Nat, t ≤ T -> evol r2 t 0 = c t) ->
        coneDistWeight T r1 r2 = 0)) := by
  have hzero_iff : forall a0 b0 : Int -> Bool,
      coneDistWeight T a0 b0 = 0 ↔ forall x : Int, -(T : Int) ≤ x -> x ≤ (T : Int) -> a0 x = b0 x := by
    intro a0 b0; dsimp only [coneDistWeight]
    refine ⟨fun hz x hx1 hx2 => ?_, fun hall => ?_⟩
    · have hw := (westDistSum_zero_iff a0 b0 T).mp (by omega)
      have he := (eastDistSum_zero_iff a0 b0 T).mp (by omega)
      by_cases hx_pos : 1 ≤ x
      · let m : Nat := x.toNat; rw [show x = (m : Int) by dsimp only [m]; omega]; exact he m (by dsimp only [m]; omega) (by dsimp only [m]; omega)
      · by_cases hx0 : x = 0
        · subst hx0
          cases hxb : xor (a0 0) (b0 0)
          · exact (xor_eq_false_iff_eq _ _).mp hxb
          · rw [hxb, ite_eq_left rfl] at hz; omega
        · let m : Nat := (-x).toNat; rw [show x = -(m : Int) by dsimp only [m]; omega]; exact hw m (by dsimp only [m]; omega) (by dsimp only [m]; omega)
    · have hw : westDistSum a0 b0 T = 0 := (westDistSum_zero_iff a0 b0 T).mpr (fun m h1 h2 => hall (-(m : Int)) (by omega) (by omega))
      have he : eastDistSum a0 b0 T = 0 := (eastDistSum_zero_iff a0 b0 T).mpr (fun m h1 h2 => hall (m : Int) (by omega) (by omega))
      have h0 : a0 0 = b0 0 := hall 0 (by omega) (by omega)
      rw [hw, he, h0, Bool.xor_self]; rfl
  have hxor_inv : forall (a0 b0 g : Int -> Bool),
      coneDistWeight T (fun x => xor (a0 x) (g x)) (fun x => xor (b0 x) (g x)) = coneDistWeight T a0 b0 := by
    intro a0 b0 g
    have hxx : forall u v w : Bool, xor (xor u w) (xor v w) = xor u v := by
      intro u v w; cases u <;> cases v <;> cases w <;> rfl
    have hw : forall k : Nat, westDistSum (fun x => xor (a0 x) (g x)) (fun x => xor (b0 x) (g x)) k = westDistSum a0 b0 k := by
      intro k; induction k with | zero => rfl | succ k' ih => dsimp only [westDistSum]; rw [ih, hxx]
    have he : forall k : Nat, eastDistSum (fun x => xor (a0 x) (g x)) (fun x => xor (b0 x) (g x)) k = eastDistSum a0 b0 k := by
      intro k; induction k with | zero => rfl | succ k' ih => dsimp only [eastDistSum]; rw [ih, hxx]
    dsimp only [coneDistWeight]; rw [hw T, he T, hxx]
  refine ⟨fun a0 b0 => ⟨hzero_iff a0 b0, hxor_inv a0 b0⟩, fun R c => ⟨?_, fun r1 r2 hR1 hR2 hc1 hc2 => ?_⟩⟩
  · obtain ⟨r0, hR, hc⟩ := realize_dh_helper R c
    exact ⟨r0, fun x h1 _ => hR x h1, fun t _ => hc t⟩
  · refine (hzero_iff r1 r2).mpr (cone_retrodiction_agree ?_ ?_)
    · intro x h1 h2; rw [hR1 x h1 h2, hR2 x h1 h2]
    · intro t ht; rw [hc1 t ht, hc2 t ht]

/-! ### 5. Observational Strain Linear Minimal-Path Jump & Chiral Cloaking -/

def cloakSeed (x : Int) : Bool :=
  decide (x ≤ 1 ∧ x % 2 ≠ 0)

private theorem evol_cloakSeed_frozen_west : forall (t : Nat) (x : Int),
    x ≤ 1 -> evol cloakSeed t x = cloakSeed x
  | 0, _, _ => rfl
  | t + 1, x, hx1 => by
    dsimp only [evol]
    by_cases hx_eq1 : x = 1
    · subst hx_eq1
      have hl : evol cloakSeed t 0 = false := by rw [evol_cloakSeed_frozen_west t 0 (by omega)]; decide
      have hc : evol cloakSeed t 1 = true := by rw [evol_cloakSeed_frozen_west t 1 (by omega)]; decide
      rw [show (1 : Int) - 1 = 0 by omega, hl, hc]; dsimp only [rule]; rw [Bool.true_or]; decide
    · have hxl : x - 1 ≤ 1 := by omega
      have hxc : x ≤ 1 := by omega
      have hxr : x + 1 ≤ 1 := by omega
      rw [evol_cloakSeed_frozen_west t (x - 1) hxl, evol_cloakSeed_frozen_west t x hxc, evol_cloakSeed_frozen_west t (x + 1) hxr]
      dsimp only [cloakSeed, rule]
      by_cases hpar : x % 2 = 0
      · have hl_t : decide (x - 1 ≤ 1 ∧ (x - 1) % 2 ≠ 0) = true := decide_eq_true ⟨hxl, by omega⟩
        have hc_f : decide (x ≤ 1 ∧ x % 2 ≠ 0) = false := decide_eq_false (by omega)
        have hr_t : decide (x + 1 ≤ 1 ∧ (x + 1) % 2 ≠ 0) = true := decide_eq_true ⟨hxr, by omega⟩
        rw [hl_t, hc_f, hr_t]; rfl
      · have hl_f : decide (x - 1 ≤ 1 ∧ (x - 1) % 2 ≠ 0) = false := decide_eq_false (by omega)
        have hc_t : decide (x ≤ 1 ∧ x % 2 ≠ 0) = true := decide_eq_true ⟨hxc, hpar⟩
        have hr_f : decide (x + 1 ≤ 1 ∧ (x + 1) % 2 ≠ 0) = false := decide_eq_false (by omega)
        rw [hl_f, hc_t, hr_f]; rfl

private theorem westSeedSum_cloak : forall m : Nat, westDistSum cloakSeed (fun _ => false) m = (m + 1) / 2
  | 0 => rfl
  | m + 1 => by
    dsimp only [westDistSum]
    rw [westSeedSum_cloak m, Bool.xor_false]
    by_cases hpar : (-(((m + 1 : Nat) : Int))) % 2 = 0
    · have hf : cloakSeed (-(((m + 1 : Nat) : Int))) = false := by dsimp only [cloakSeed]; exact decide_eq_false (by omega)
      rw [hf, ite_eq_right Bool.false_ne_true]; omega
    · have ht : cloakSeed (-(((m + 1 : Nat) : Int))) = true := by dsimp only [cloakSeed]; exact decide_eq_true ⟨by omega, hpar⟩
      rw [ht, ite_eq_left rfl]; omega

private theorem eastSeedSum_cloak : forall m : Nat, 1 ≤ m -> eastDistSum cloakSeed (fun _ => false) m = 1
  | 0, h => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have hstep : eastDistSum cloakSeed (fun _ => false) (m + 2) =
        eastDistSum cloakSeed (fun _ => false) (m + 1) + (if xor (cloakSeed (((m + 2 : Nat) : Int))) false then 1 else 0) := rfl
    rw [hstep, eastSeedSum_cloak (m + 1) (by omega), Bool.xor_false]
    have hf : cloakSeed (((m + 2 : Nat) : Int)) = false := by dsimp only [cloakSeed]; exact decide_eq_false (by omega)
    rw [hf]; rfl

/-- Observational strain linear minimal-path jump and chiral cloaking: (1) unstrained vacuum
observation `evol r0 t 0 = false` has minimal seed weight `0` via `zeroRow`, (2) `cloakSeed`
is completely invisible at column `0` (`evol cloakSeed t 0 = false` for all `t`) yet visible at
every eastern column `x0 >= 1` (`evol cloakSeed (x0 - 1).toNat x0 = true`), and (3) for every
horizon `T >= 1`, imposing the `1`-bit eastern strain `r0 1 = true` and `r0 x = false` on `[2, T]`
uniquely forces `r0` on `[-T, T]` to match `cloakSeed`, jumping `coneSeedWeight T r0` from `0`
to `(T + 3) / 2`. -/
theorem observational_strain_linear_minimal_path_jump :
    (forall T : Nat, coneSeedWeight T (fun _ => false) = 0 ∧ forall t : Nat, evol (fun _ => false) t 0 = false) ∧
    ((forall t : Nat, evol cloakSeed t 0 = false) ∧
     (forall x0 : Int, 1 ≤ x0 -> evol cloakSeed (x0 - 1).toNat x0 = true)) ∧
    (forall (T : Nat) (r0 : Int -> Bool), 1 ≤ T ->
      (forall t : Nat, t ≤ T -> evol r0 t 0 = false) ->
      r0 1 = true -> (forall x : Int, 2 ≤ x -> x ≤ (T : Int) -> r0 x = false) ->
      (forall x : Int, -(T : Int) ≤ x -> x ≤ (T : Int) -> r0 x = cloakSeed x) ∧
      coneSeedWeight T r0 = (T + 3) / 2) := by
  have hvac_evol : forall (t : Nat) (x : Int), evol (fun _ => false) t x = false := by
    intro t; induction t with | zero => intro _; rfl | succ t' ih => intro x; dsimp only [evol]; rw [ih, ih, ih]; rfl
  refine ⟨fun T => ⟨?_, fun t => hvac_evol t 0⟩, ⟨?_, ?_⟩, fun T r0 hT hcol hr1 hr_rest => ?_⟩
  · exact ((cone_retrodiction_uniqueness_and_distinction_metric T).1 _ _).1.mpr (fun _ _ _ => rfl)
  · intro t; rw [evol_cloakSeed_frozen_west t 0 (by omega)]; decide
  · intro x0 hx0
    have hrd : HasRightmostDistinction cloakSeed (fun _ => false) 1 := by
      refine ⟨by decide, fun x hx => ?_⟩
      dsimp only [cloakSeed]; exact decide_eq_false (by omega)
    have hfront := (east_horizon_aux hrd (x0 - 1).toNat).2
    rw [show (1 : Int) + (((x0 - 1).toNat : Nat) : Int) = x0 by omega] at hfront
    dsimp only [distinction] at hfront
    rw [hvac_evol _ x0, Bool.xor_false] at hfront; exact hfront
  · have hag_east : forall x : Int, 1 ≤ x -> x ≤ (T : Int) -> r0 x = cloakSeed x := by
      intro x hx1 hxT
      by_cases hx_one : x = 1
      · subst hx_one; rw [hr1]; decide
      · rw [hr_rest x (by omega) hxT]; dsimp only [cloakSeed]; exact (decide_eq_false (by omega)).symm
    have hcol_ag : forall t : Nat, t ≤ T -> evol r0 t 0 = evol cloakSeed t 0 := by
      intro t ht; rw [hcol t ht, evol_cloakSeed_frozen_west t 0 (by omega)]; decide
    have hall_ag : forall x : Int, -(T : Int) ≤ x -> x ≤ (T : Int) -> r0 x = cloakSeed x :=
      cone_retrodiction_agree hag_east hcol_ag
    refine ⟨hall_ag, ?_⟩
    have hw_eq : westDistSum r0 (fun _ => false) T = westDistSum cloakSeed (fun _ => false) T := by
      have hsub : forall k : Nat, k ≤ T -> westDistSum r0 (fun _ => false) k = westDistSum cloakSeed (fun _ => false) k := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k' ih => intro hk; dsimp only [westDistSum]; rw [ih (by omega), hall_ag (-(((k' + 1 : Nat) : Int))) (by omega) (by omega)]
      exact hsub T (Nat.le_refl T)
    have he_eq : eastDistSum r0 (fun _ => false) T = eastDistSum cloakSeed (fun _ => false) T := by
      have hsub : forall k : Nat, k ≤ T -> eastDistSum r0 (fun _ => false) k = eastDistSum cloakSeed (fun _ => false) k := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k' ih => intro hk; dsimp only [eastDistSum]; rw [ih (by omega), hall_ag (((k' + 1 : Nat) : Int)) (by omega) (by omega)]
      exact hsub T (Nat.le_refl T)
    dsimp only [coneSeedWeight, coneDistWeight]
    rw [hw_eq, he_eq, hall_ag 0 (by omega) (by omega), westSeedSum_cloak T, eastSeedSum_cloak T hT]
    have hc0 : cloakSeed 0 = false := by decide
    rw [hc0, Bool.xor_self, ite_eq_right Bool.false_ne_true]; omega

end Ruliology.CellularAutomata.Rule30DistinctionHorizons
