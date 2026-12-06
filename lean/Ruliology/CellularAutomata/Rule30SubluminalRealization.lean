module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30P2Bridge
public import Ruliology.CellularAutomata.Rule30SubluminalBorders
public import Ruliology.CellularAutomata.Rule30StrobedBorders

/-!
# Sub-luminal worldline realizability, global antithetic involutions, and prefix tail-freedom

Establishes five universally quantified realizability and symmetry laws along rational-speed
eastward sub-luminal worldlines `(q * s, x0 + (q - 1) * s)` (`1 <= q`, speed `(q - 1) / q`) in Rule 30:

1. Two-row `m`-step left-tip XOR difference (`1 <= m`) and exact finite-horizon equivalence (`<->`)
   between agreement on `[x0 - T, +inf)` and agreement on `[x0 + 1, +inf)` plus worldline samples `0..T`.
2. Global sub-luminal worldline realizability and uniqueness (`subluminalConf q x0 R c`) for every
   `1 <= q`, anchor `x0`, eastern half-line `R`, and target trace `c : Nat -> Bool`.
3. Global fixed-point-free antithetic involution `antiSubluminalConf q x0` on `Int -> Bool` preserving
   `z >= x0`, complementing `subluminalTrace . q x0 s` for `s >= 1`, and summing in `ones` over
   `0..T` to `T + 2 * (if x x0 = true then 1 else 0)`.
4. Sub-luminal prefix cloning and tail-freedom (`spliceSubluminalTail`), yielding both eventually
   periodic and non-eventually-periodic (`isPow2`) continuations agreeing with `seed` on `[-N, +inf)`.
5. Unique global `antiSubluminalSeed q` twin agreeing with `seed` on `z >= 0` and complementing
   `cellWorldline (q - 1) q 0` for `s >= 1`, preserving `EventuallyPeriodic` and `DensityHalf`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SubluminalRealization
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)
open Ruliology.CellularAutomata.Rule30P2Bridge (ones DensityHalf)
open Ruliology.CellularAutomata.Rule30SubluminalBorders (rayPos worldline cellWorldline)
open Ruliology.CellularAutomata.Rule30StrobedBorders (isPow2 single_column_phase_decoupled_realizability)

private theorem isPow2_not_evPer : ¬ EventuallyPeriodic isPow2 := single_column_phase_decoupled_realizability.1
/-! ### 1. Two-Row Left-Tip XOR Difference & Finite-Horizon Sub-Luminal Uniqueness -/

abbrev subluminalTrace (x : Int -> Bool) (q : Nat) (x0 : Int) (s : Nat) : Bool :=
  worldline x ((q - 1 : Nat) : Int) q x0 (q * s)

abbrev cellSubluminalTrace (q : Nat) (x0 : Int) (s : Nat) : Bool :=
  cellWorldline ((q - 1 : Nat) : Int) q x0 (q * s)

private theorem ite_true_sr {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) : (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false_sr {α : Type} {P : Prop} [Decidable P] (hn : ¬ P) (a b : α) : (if P then a else b) = b := by
  split
  · next h => exact absurd h hn
  · rfl

private theorem rule_xor_or_sr (a b d : Bool) : rule a b d = xor a (b || d) := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem evol_cone_congr_sr {x y : Int -> Bool} : forall (m : Nat) (pos : Int),
    (forall z : Int, pos - (m : Int) ≤ z -> z ≤ pos + (m : Int) -> x z = y z) ->
    evol x m pos = evol y m pos
  | 0, pos, h => h pos (by omega) (by omega)
  | m + 1, pos, h => by
    dsimp only [evol]
    rw [evol_cone_congr_sr m (pos - 1) (fun z h1 h2 => h z (by omega) (by omega)),
        evol_cone_congr_sr m pos (fun z h1 h2 => h z (by omega) (by omega)),
        evol_cone_congr_sr m (pos + 1) (fun z h1 h2 => h z (by omega) (by omega))]

private theorem evol_left_tip_xor_diff {x y : Int -> Bool} : forall (k : Nat) (pos : Int),
    (forall z : Int, pos - (((k + 1 : Nat) : Int)) < z -> x z = y z) ->
    evol x (k + 1) pos = xor (xor (x (pos - (((k + 1 : Nat) : Int)))) (y (pos - (((k + 1 : Nat) : Int))))) (evol y (k + 1) pos)
  | 0, pos, h => by
    dsimp only [evol]
    rw [rule_xor_or_sr, rule_xor_or_sr,
        show pos - (((0 + 1 : Nat) : Int)) = pos - 1 by omega,
        h pos (by omega), h (pos + 1) (by omega)]
    cases x (pos - 1) <;> cases y (pos - 1) <;> cases (y pos || y (pos + 1)) <;> rfl
  | k + 1, pos, h => by
    have hc : evol x (k + 1) pos = evol y (k + 1) pos :=
      evol_cone_congr_sr (k + 1) pos (fun z h1 _ => h z (by omega))
    have hr : evol x (k + 1) (pos + 1) = evol y (k + 1) (pos + 1) :=
      evol_cone_congr_sr (k + 1) (pos + 1) (fun z h1 _ => h z (by omega))
    have hl := evol_left_tip_xor_diff k (pos - 1) (fun z hz => h z (by omega))
    have hexp : evol x (k + 2) pos = rule (evol x (k + 1) (pos - 1)) (evol x (k + 1) pos) (evol x (k + 1) (pos + 1)) := rfl
    have heyp : evol y (k + 2) pos = rule (evol y (k + 1) (pos - 1)) (evol y (k + 1) pos) (evol y (k + 1) (pos + 1)) := rfl
    rw [hexp, heyp, rule_xor_or_sr, rule_xor_or_sr, hc, hr, hl,
        show (pos - 1) - (((k + 1 : Nat) : Int)) = pos - (((k + 1 + 1 : Nat) : Int)) by omega]
    cases x (pos - (((k + 1 + 1 : Nat) : Int))) <;> cases y (pos - (((k + 1 + 1 : Nat) : Int))) <;>
      cases evol y (k + 1) (pos - 1) <;> cases (evol y (k + 1) pos || evol y (k + 1) (pos + 1)) <;> rfl

private theorem mul_q_ediv_q (p : Int) (q : Nat) (hq : 1 ≤ q) (s : Nat) :
    (p * ((q * s : Nat) : Int)) / (q : Int) = p * (s : Int) := by
  have hmul : p * ((q * s : Nat) : Int) = (p * (s : Int)) * (q : Int) := by
    rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_right_comm p (q : Int) (s : Int)]
  rw [hmul]
  exact Int.mul_ediv_cancel (p * (s : Int)) (by omega : (q : Int) ≠ 0)

private theorem rayPos_strobed_tip_eq (q : Nat) (hq : 1 ≤ q) (x0 : Int) (s : Nat) :
    rayPos ((q - 1 : Nat) : Int) q x0 (q * (s + 1)) - (((q * (s + 1) : Nat) : Int)) = x0 - (((s + 1 : Nat) : Int)) := by
  dsimp only [rayPos]
  rw [mul_q_ediv_q ((q - 1 : Nat) : Int) q hq (s + 1)]
  have hq1 : (((q - 1 : Nat) : Int)) = (q : Int) - 1 := by omega
  rw [hq1, Int.sub_mul, Int.one_mul, Int.natCast_mul]
  omega

private theorem subluminalTrace_zero (x : Int -> Bool) (q : Nat) (hq : 1 ≤ q) (x0 : Int) :
    subluminalTrace x q x0 0 = x x0 := by
  dsimp only [subluminalTrace, worldline, rayPos]
  have hd := mul_q_ediv_q ((q - 1 : Nat) : Int) q hq 0
  rw [Nat.mul_zero] at hd ⊢
  dsimp only [evol]; rw [hd, Int.ofNat_zero, Int.mul_zero]
  exact congrArg x (by omega)

private theorem subluminal_horizon_agree_iff (q : Nat) (hq : 1 ≤ q) (x0 : Int) {x x' : Int -> Bool}
    (hR : forall z : Int, x0 + 1 ≤ z -> x z = x' z) :
    forall T : Nat,
      (forall s : Nat, s ≤ T -> subluminalTrace x q x0 s = subluminalTrace x' q x0 s) ↔
      (forall z : Int, x0 - (T : Int) ≤ z -> x z = x' z)
  | 0 => by
    refine ⟨fun hw z hz => ?_, fun hz s hs => ?_⟩
    · by_cases hzx : x0 + 1 ≤ z
      · exact hR z hzx
      · have hzeq : z = x0 := by omega
        have h0 := hw 0 (Nat.le_refl 0)
        rw [subluminalTrace_zero x q hq x0, subluminalTrace_zero x' q hq x0] at h0
        rw [hzeq]; exact h0
    · have hs0 : s = 0 := by omega
      rw [hs0, subluminalTrace_zero x q hq x0, subluminalTrace_zero x' q hq x0]
      exact hz x0 (by omega)
  | T + 1 => by
    refine ⟨fun hw => ?_, fun hz s hs => ?_⟩
    · have ih := (subluminal_horizon_agree_iff q hq x0 hR T).mp (fun s hs => hw s (by omega))
      intro z hz
      by_cases hgt : x0 - (T : Int) ≤ z
      · exact ih z hgt
      · have hzeq : z = x0 - (((T + 1 : Nat) : Int)) := by omega
        rw [hzeq]
        have hwT := hw (T + 1) (Nat.le_refl (T + 1))
        dsimp only [subluminalTrace, worldline] at hwT
        let m := q * (T + 1)
        have hm1 : 1 ≤ m := by dsimp only [m]; have := Nat.mul_le_mul_right (T + 1) hq; omega
        let pos := rayPos ((q - 1 : Nat) : Int) q x0 (q * (T + 1))
        have htip := rayPos_strobed_tip_eq q hq x0 T
        have hdiff := evol_left_tip_xor_diff (m - 1) pos (x := x) (y := x') (fun u hu => ih u (by
          rw [show m - 1 + 1 = m by omega] at hu; dsimp only [pos, m] at hu; omega))
        rw [show m - 1 + 1 = m by omega] at hdiff
        dsimp only [pos, m] at hdiff
        rw [htip, hwT] at hdiff
        revert hdiff
        cases x (x0 - (((T + 1 : Nat) : Int))) <;> cases x' (x0 - (((T + 1 : Nat) : Int))) <;>
          cases evol x' (q * (T + 1)) (rayPos ((q - 1 : Nat) : Int) q x0 (q * (T + 1))) <;> decide
    · by_cases hs0 : s = 0
      · rw [hs0, subluminalTrace_zero x q hq x0, subluminalTrace_zero x' q hq x0]
        exact hz x0 (by omega)
      · let s' := s - 1
        have hss : s = s' + 1 := by omega
        rw [hss]; dsimp only [subluminalTrace, worldline]
        refine evol_cone_congr_sr (x := x) (y := x') (q * (s' + 1)) (rayPos ((q - 1 : Nat) : Int) q x0 (q * (s' + 1))) (fun u hu _ => ?_)
        have htip := rayPos_strobed_tip_eq q hq x0 s'
        exact hz u (by omega)

/-- Sub-luminal left-tip XOR difference and finite-horizon uniqueness: (1) for every step count
`1 <= m`, position `pos`, and configurations `x, y` agreeing strictly east of `pos - m`,
`evol x m pos = xor (xor (x (pos - m)) (y (pos - m))) (evol y m pos)`; and (2) for every `1 <= q`,
anchor `x0`, horizon `T`, and `x, x'` agreeing on `z >= x0 + 1`, agreement of
`subluminalTrace . q x0 s` (`= worldline . (q - 1) q x0 (q * s)`) for all `s <= T` holds iff
`x` and `x'` agree on all `z >= x0 - T`. -/
theorem subluminal_left_tip_and_horizon_uniqueness :
    (forall (m : Nat) (pos : Int) (x y : Int -> Bool), 1 ≤ m ->
      (forall z : Int, pos - (m : Int) < z -> x z = y z) ->
      evol x m pos = xor (xor (x (pos - (m : Int))) (y (pos - (m : Int)))) (evol y m pos)) ∧
    (forall (q : Nat) (x0 : Int) (T : Nat) (x x' : Int -> Bool), 1 ≤ q ->
      (forall z : Int, x0 + 1 ≤ z -> x z = x' z) ->
      ((forall s : Nat, s ≤ T -> subluminalTrace x q x0 s = subluminalTrace x' q x0 s) ↔
       (forall z : Int, x0 - (T : Int) ≤ z -> x z = x' z))) := by
  refine ⟨fun m pos x y hm h => ?_, fun q x0 T x x' hq hR => subluminal_horizon_agree_iff q hq x0 hR T⟩
  have hd := evol_left_tip_xor_diff (m - 1) pos (x := x) (y := y) (fun z hz => h z (by omega))
  rwa [show m - 1 + 1 = m by omega] at hd

/-! ### 2. Global Sub-Luminal Worldline Realizability & Uniqueness -/

def stageRow (q : Nat) (x0 : Int) (R : Int -> Bool) (c : Nat -> Bool) : Nat -> Int -> Bool
  | 0, z => if x0 + 1 ≤ z then R z else if z = x0 then c 0 else false
  | s + 1, z =>
    let prev := stageRow q x0 R c s
    if z = x0 - (((s + 1 : Nat) : Int)) then
      xor (c (s + 1)) (subluminalTrace prev q x0 (s + 1))
    else prev z

def subluminalConf (q : Nat) (x0 : Int) (R : Int -> Bool) (c : Nat -> Bool) (z : Int) : Bool :=
  if x0 + 1 ≤ z then R z
  else stageRow q x0 R c (x0 - z).toNat z

private theorem stageRow_east (q : Nat) (x0 : Int) (R : Int -> Bool) (c : Nat -> Bool) :
    forall (s : Nat) (z : Int), x0 + 1 ≤ z -> stageRow q x0 R c s z = R z
  | 0, z, hz => by dsimp only [stageRow]; exact ite_true_sr hz _ _
  | s + 1, z, hz => by
    dsimp only [stageRow]
    rw [ite_false_sr (by omega : z ≠ x0 - (((s + 1 : Nat) : Int)))]
    exact stageRow_east q x0 R c s z hz

private theorem stageRow_below_zero (q : Nat) (x0 : Int) (R : Int -> Bool) (c : Nat -> Bool) :
    forall (s : Nat) (z : Int), z < x0 - (s : Int) -> stageRow q x0 R c s z = false
  | 0, z, hz => by
    dsimp only [stageRow]
    rw [ite_false_sr (by omega : ¬ (x0 + 1 ≤ z)), ite_false_sr (by omega : z ≠ x0)]
  | s + 1, z, hz => by
    dsimp only [stageRow]
    rw [ite_false_sr (by omega : z ≠ x0 - (((s + 1 : Nat) : Int)))]
    exact stageRow_below_zero q x0 R c s z (by omega)

private theorem stageRow_stable_above (q : Nat) (x0 : Int) (R : Int -> Bool) (c : Nat -> Bool) :
    forall (s N : Nat) (z : Int), s ≤ N -> x0 - (s : Int) ≤ z -> stageRow q x0 R c N z = stageRow q x0 R c s z
  | s, 0, _, hs0, _ => by rw [show s = 0 by omega]
  | s, N' + 1, z, hsN, hz => by
    by_cases heq : s = N' + 1
    · rw [heq]
    · dsimp only [stageRow]
      rw [ite_false_sr (by omega : z ≠ x0 - (((N' + 1 : Nat) : Int)))]
      exact stageRow_stable_above q x0 R c s N' z (by omega) hz

private theorem subluminalConf_eq_stageRow (q : Nat) (x0 : Int) (R : Int -> Bool) (c : Nat -> Bool)
    (s : Nat) {z : Int} (hz : x0 - (s : Int) ≤ z) :
    subluminalConf q x0 R c z = stageRow q x0 R c s z := by
  dsimp only [subluminalConf]
  by_cases hzx : x0 + 1 ≤ z
  · rw [ite_true_sr hzx, stageRow_east q x0 R c s z hzx]
  · rw [ite_false_sr hzx]
    exact (stageRow_stable_above q x0 R c (x0 - z).toNat s z (by omega) (by omega)).symm

private theorem subluminalConf_realizes (q : Nat) (hq : 1 ≤ q) (x0 : Int) (R : Int -> Bool) (c : Nat -> Bool) :
    forall s : Nat, subluminalTrace (subluminalConf q x0 R c) q x0 s = c s
  | 0 => by
    rw [subluminalTrace_zero _ q hq x0, subluminalConf_eq_stageRow q x0 R c 0 (by omega : x0 - (0 : Int) ≤ x0)]
    dsimp only [stageRow]; rw [ite_false_sr (by omega : ¬ (x0 + 1 ≤ x0)), ite_true_sr rfl]
  | s + 1 => by
    dsimp only [subluminalTrace, worldline]
    let m := q * (s + 1)
    have hm1 : 1 ≤ m := by dsimp only [m]; have := Nat.mul_le_mul_right (s + 1) hq; omega
    let pos := rayPos ((q - 1 : Nat) : Int) q x0 (q * (s + 1))
    have htip := rayPos_strobed_tip_eq q hq x0 s
    let y := stageRow q x0 R c s
    have hdiff := (subluminal_left_tip_and_horizon_uniqueness.1 m pos (subluminalConf q x0 R c) y hm1 (fun z hz => by
      dsimp only [pos, m] at hz; rw [htip] at hz
      exact subluminalConf_eq_stageRow q x0 R c s (by omega)))
    dsimp only [pos, m] at hdiff; rw [htip] at hdiff
    have hy_tip : y (x0 - (((s + 1 : Nat) : Int))) = false :=
      stageRow_below_zero q x0 R c s _ (by omega)
    have hx_tip : subluminalConf q x0 R c (x0 - (((s + 1 : Nat) : Int))) =
                  xor (c (s + 1)) (evol y (q * (s + 1)) (rayPos ((q - 1 : Nat) : Int) q x0 (q * (s + 1)))) := by
      rw [subluminalConf_eq_stageRow q x0 R c (s + 1) (by omega)]
      dsimp only [stageRow, subluminalTrace, worldline]; rw [ite_true_sr rfl]
    rw [hdiff, hx_tip, hy_tip]
    cases c (s + 1) <;> cases evol y (q * (s + 1)) (rayPos ((q - 1 : Nat) : Int) q x0 (q * (s + 1))) <;> rfl

/-- Global sub-luminal worldline realizability and uniqueness: for every `1 <= q`, anchor `x0`,
eastern half-line `R`, and target trace `c`, `subluminalConf q x0 R c` matches `R` on `z >= x0 + 1`,
realizes `c s` along `subluminalTrace . q x0 s` (`= worldline . (q - 1) q x0 (q * s)`) for every
`s : Nat`, and is the unique initial configuration `x' : Int -> Bool` with those two properties. -/
theorem subluminal_worldline_realizable_unique (q : Nat) (hq : 1 ≤ q) (x0 : Int)
    (R : Int -> Bool) (c : Nat -> Bool) :
    (forall z : Int, x0 + 1 ≤ z -> subluminalConf q x0 R c z = R z) ∧
    (forall s : Nat, subluminalTrace (subluminalConf q x0 R c) q x0 s = c s) ∧
    (forall x' : Int -> Bool,
      (forall z : Int, x0 + 1 ≤ z -> x' z = R z) ->
      (forall s : Nat, subluminalTrace x' q x0 s = c s) ->
      x' = subluminalConf q x0 R c) := by
  have hEast : forall z : Int, x0 + 1 ≤ z -> subluminalConf q x0 R c z = R z := by
    intro z hz; dsimp only [subluminalConf]; exact ite_true_sr hz _ _
  have hReal := subluminalConf_realizes q hq x0 R c
  refine ⟨hEast, hReal, fun x' hx'E hx'W => funext (fun z => ?_)⟩
  by_cases hzx : x0 + 1 ≤ z
  · rw [hx'E z hzx, hEast z hzx]
  · let T := (x0 - z).toNat
    have hag := (subluminal_horizon_agree_iff q hq x0 (x := x') (x' := subluminalConf q x0 R c)
      (fun u hu => (hx'E u hu).trans (hEast u hu).symm) T).mp
      (fun s _ => (hx'W s).trans (hReal s).symm)
    exact hag z (by dsimp only [T]; omega)

/-! ### 3. Global Antithetic Sub-Luminal Involution & Trace Sum -/

def flipPosTrace (c : Nat -> Bool) : Nat -> Bool
  | 0 => c 0
  | s + 1 => ! c (s + 1)

def antiSubluminalConf (q : Nat) (x0 : Int) (x : Int -> Bool) : Int -> Bool :=
  subluminalConf q x0 x (flipPosTrace (subluminalTrace x q x0))

private theorem ones_complement_from_one_sr {f g : Nat -> Bool} (h0 : f 0 = g 0) :
    forall T : Nat, (forall s : Nat, 1 ≤ s -> s ≤ T -> g s = ! f s) ->
      ones f (T + 1) + ones g (T + 1) = T + 2 * (if f 0 = true then 1 else 0)
  | 0, _ => by dsimp only [ones]; rw [h0]; omega
  | T + 1, hc => by
    have ih := ones_complement_from_one_sr h0 T (fun s hs1 hsT => hc s hs1 (by omega))
    have hlast : g (T + 1) = ! f (T + 1) := hc (T + 1) (by omega) (Nat.le_refl _)
    have hb : (if (! f (T + 1)) = true then 1 else 0) + (if f (T + 1) = true then 1 else 0) = 1 := by
      cases f (T + 1) <;> rfl
    have hf1 : ones f (T + 1 + 1) = ones f (T + 1) + (if f (T + 1) = true then 1 else 0) := rfl
    have hg1 : ones g (T + 1 + 1) = ones g (T + 1) + (if g (T + 1) = true then 1 else 0) := rfl
    rw [hf1, hg1]; simp only [hlast]; omega

/-- Global antithetic sub-luminal involution and trace sum: for every `1 <= q`, anchor `x0`, and
configuration `x : Int -> Bool`, `antiSubluminalConf q x0` preserves `x` on `z >= x0`, flips cell
`x0 - 1`, complements `subluminalTrace x q x0 s` for every `s >= 1`, satisfies
`antiSubluminalConf q x0 (antiSubluminalConf q x0 x) = x` and `antiSubluminalConf q x0 x != x`,
and for every horizon `T : Nat` the two strobed sub-luminal traces over `0..T` sum in `ones`
to `T + 2 * (if x x0 = true then 1 else 0)`. -/
theorem subluminal_antithetic_involution_and_trace_sum (q : Nat) (hq : 1 ≤ q) (x0 : Int) (x : Int -> Bool) :
    (forall z : Int, x0 ≤ z -> antiSubluminalConf q x0 x z = x z) ∧
    antiSubluminalConf q x0 x (x0 - 1) = ! x (x0 - 1) ∧
    (forall s : Nat, 1 ≤ s ->
      subluminalTrace (antiSubluminalConf q x0 x) q x0 s = ! subluminalTrace x q x0 s) ∧
    antiSubluminalConf q x0 (antiSubluminalConf q x0 x) = x ∧
    antiSubluminalConf q x0 x ≠ x ∧
    (forall T : Nat,
      ones (subluminalTrace x q x0) (T + 1) +
      ones (subluminalTrace (antiSubluminalConf q x0 x) q x0) (T + 1) =
        T + 2 * (if x x0 = true then 1 else 0)) := by
  have hrel := subluminal_worldline_realizable_unique q hq x0 x (flipPosTrace (subluminalTrace x q x0))
  have hw0 : subluminalTrace x q x0 0 = x x0 := subluminalTrace_zero x q hq x0
  have hanti_z : forall z : Int, x0 ≤ z -> antiSubluminalConf q x0 x z = x z := by
    intro z hz
    by_cases hzx : x0 + 1 ≤ z
    · exact hrel.1 z hzx
    · have hzeq : z = x0 := by omega
      rw [hzeq]; dsimp only [antiSubluminalConf]
      rw [subluminalConf_eq_stageRow q x0 x _ 0 (by omega : x0 - (0 : Int) ≤ x0)]
      dsimp only [stageRow, flipPosTrace]; rw [ite_false_sr (by omega : ¬ (x0 + 1 ≤ x0)), ite_true_sr rfl, hw0]
  have hanti_w : forall s : Nat, 1 ≤ s ->
      subluminalTrace (antiSubluminalConf q x0 x) q x0 s = ! subluminalTrace x q x0 s := by
    intro s hs1; dsimp only [antiSubluminalConf]; rw [hrel.2.1 s]
    cases s with | zero => omega | succ s' => rfl
  have hflip_m1 : antiSubluminalConf q x0 x (x0 - 1) = ! x (x0 - 1) := by
    let pos1 := rayPos ((q - 1 : Nat) : Int) q x0 (q * 1)
    have htip1 := rayPos_strobed_tip_eq q hq x0 0
    have hd := subluminal_left_tip_and_horizon_uniqueness.1 (q * 1) pos1 (antiSubluminalConf q x0 x) x
      (by omega) (fun z hz => by dsimp only [pos1] at hz; rw [htip1] at hz; exact hanti_z z (by omega))
    dsimp only [pos1] at hd; rw [htip1, show x0 - (((0 + 1 : Nat) : Int)) = x0 - 1 by omega] at hd
    have hw1 := hanti_w 1 (Nat.le_refl 1)
    dsimp only [subluminalTrace, worldline] at hw1
    rw [hw1] at hd; revert hd
    cases antiSubluminalConf q x0 x (x0 - 1) <;> cases x (x0 - 1) <;>
      cases evol x (q * 1) (rayPos ((q - 1 : Nat) : Int) q x0 (q * 1)) <;> decide
  have hinv : antiSubluminalConf q x0 (antiSubluminalConf q x0 x) = x := by
    symm
    refine (subluminal_worldline_realizable_unique q hq x0 (antiSubluminalConf q x0 x)
      (flipPosTrace (subluminalTrace (antiSubluminalConf q x0 x) q x0))).2.2 x
      (fun z hz => (hanti_z z (by omega)).symm) (fun s => ?_)
    cases s with
    | zero =>
      dsimp only [flipPosTrace]; rw [subluminalTrace_zero _ q hq x0, subluminalTrace_zero _ q hq x0]
      exact (hanti_z x0 (Int.le_refl x0)).symm
    | succ s' =>
      dsimp only [flipPosTrace]; rw [hanti_w (s' + 1) (by omega), Bool.not_not]
  have hne : antiSubluminalConf q x0 x ≠ x := by
    intro heq
    have hm1 := congrFun heq (x0 - 1)
    rw [hflip_m1] at hm1; revert hm1; cases x (x0 - 1) <;> decide
  refine ⟨hanti_z, hflip_m1, hanti_w, hinv, hne, fun T => ?_⟩
  have hw0_anti : subluminalTrace (antiSubluminalConf q x0 x) q x0 0 = x x0 := by
    rw [subluminalTrace_zero _ q hq x0]; exact hanti_z x0 (Int.le_refl x0)
  have hsum := ones_complement_from_one_sr (hw0.trans hw0_anti.symm) T (fun s hs1 _ => hanti_w s hs1)
  rwa [hw0] at hsum

/-! ### 4. Sub-Luminal Prefix Cloning & Periodic / Aperiodic Tail-Freedom -/

def spliceSubluminalTail (q : Nat) (x0 : Int) (x_base : Int -> Bool) (N : Nat) (tail : Nat -> Bool) : Int -> Bool :=
  subluminalConf q x0 x_base (fun s => if s ≤ N then subluminalTrace x_base q x0 s else tail (s - (N + 1)))

/-- Sub-luminal prefix cloning and tail-freedom: for every `1 <= q`, anchor `x0`, base configuration
`x_base`, prefix horizon `N`, and tail sequence `tail`, `spliceSubluminalTail q x0 x_base N tail`
agrees with `x_base` on all `z >= x0 - N`, matches `subluminalTrace x_base q x0 s` for `s <= N`,
and equals `tail k` at `s = N + 1 + k`; on `seed` at `x0 = 0`, every prefix `[-N, +inf)` admits
both a configuration `x_per` with `EventuallyPeriodic (subluminalTrace x_per q 0)` and a
configuration `x_ap` for which neither `subluminalTrace x_ap q 0` nor the full every-step
`worldline x_ap (q - 1) q 0` is eventually periodic. -/
theorem subluminal_prefix_cloning_and_tail_freedom (q : Nat) (hq : 1 ≤ q) :
    (forall (x0 : Int) (x_base : Int -> Bool) (N : Nat) (tail : Nat -> Bool),
      let xp := spliceSubluminalTail q x0 x_base N tail
      (forall z : Int, x0 - (N : Int) ≤ z -> xp z = x_base z) ∧
      (forall s : Nat, s ≤ N -> subluminalTrace xp q x0 s = subluminalTrace x_base q x0 s) ∧
      (forall k : Nat, subluminalTrace xp q x0 (N + 1 + k) = tail k)) ∧
    (forall N : Nat,
      let x_per := spliceSubluminalTail q 0 seed N (fun _ => false)
      let x_ap  := spliceSubluminalTail q 0 seed N isPow2
      (forall z : Int, -(N : Int) ≤ z -> x_per z = seed z ∧ x_ap z = seed z) ∧
      (forall s : Nat, s ≤ N ->
        subluminalTrace x_per q 0 s = cellSubluminalTrace q 0 s ∧
        subluminalTrace x_ap  q 0 s = cellSubluminalTrace q 0 s) ∧
      EventuallyPeriodic (subluminalTrace x_per q 0) ∧
      ¬ EventuallyPeriodic (subluminalTrace x_ap q 0) ∧
      ¬ EventuallyPeriodic (worldline x_ap ((q - 1 : Nat) : Int) q 0)) := by
  have h_gen : forall (x0 : Int) (x_base : Int -> Bool) (N : Nat) (tail : Nat -> Bool),
      let xp := spliceSubluminalTail q x0 x_base N tail
      (forall z : Int, x0 - (N : Int) ≤ z -> xp z = x_base z) ∧
      (forall s : Nat, s ≤ N -> subluminalTrace xp q x0 s = subluminalTrace x_base q x0 s) ∧
      (forall k : Nat, subluminalTrace xp q x0 (N + 1 + k) = tail k) := by
    intro x0 x_base N tail
    have hrel := subluminal_worldline_realizable_unique q hq x0 x_base
      (fun s => if s ≤ N then subluminalTrace x_base q x0 s else tail (s - (N + 1)))
    have hw_le : forall s : Nat, s ≤ N ->
        subluminalTrace (spliceSubluminalTail q x0 x_base N tail) q x0 s =
        subluminalTrace x_base q x0 s := by
      intro s hs; dsimp only [spliceSubluminalTail]; rw [hrel.2.1 s, ite_true_sr hs]
    have hz_ge : forall z : Int, x0 - (N : Int) ≤ z -> spliceSubluminalTail q x0 x_base N tail z = x_base z :=
      (subluminal_horizon_agree_iff q hq x0 hrel.1 N).mp hw_le
    refine ⟨hz_ge, hw_le, fun k => ?_⟩
    dsimp only [spliceSubluminalTail]; rw [hrel.2.1 (N + 1 + k), ite_false_sr (by omega : ¬ (N + 1 + k ≤ N)),
      show N + 1 + k - (N + 1) = k by omega]
  refine ⟨h_gen, fun N => ?_⟩
  have hp := h_gen 0 seed N (fun _ => false)
  have ha := h_gen 0 seed N isPow2
  have hseed_cw : forall s : Nat, subluminalTrace seed q 0 s = cellSubluminalTrace q 0 s := by
    intro s; dsimp only [subluminalTrace, cellSubluminalTrace, worldline, cellWorldline]; exact evol_seed _ _
  have hnot_sub : ¬ EventuallyPeriodic (subluminalTrace (spliceSubluminalTail q 0 seed N isPow2) q 0) := by
    intro ⟨T0, P, hP, hper⟩
    refine isPow2_not_evPer ⟨T0, P, hP, fun k hk => ?_⟩
    have hk_add := ha.2.2 (k + P)
    have hk_0 := ha.2.2 k
    rw [← hk_add, ← hk_0, show N + 1 + (k + P) = (N + 1 + k) + P by omega]
    exact hper (N + 1 + k) (by omega)
  refine ⟨fun z hz => ⟨hp.1 z (by omega), ha.1 z (by omega)⟩,
          fun s hs => ⟨(hp.2.1 s hs).trans (hseed_cw s), (ha.2.1 s hs).trans (hseed_cw s)⟩,
          eventuallyPeriodic_of_const (T := N + 1) (b := false) (fun s hs => by
            have h := hp.2.2 (s - (N + 1))
            rwa [show N + 1 + (s - (N + 1)) = s by omega] at h),
          hnot_sub, fun ⟨T0, P, hP, hper_full⟩ => hnot_sub ⟨T0, P, hP, fun s hs => ?_⟩⟩
  have hiter : forall (t m : Nat), T0 ≤ t ->
      worldline (spliceSubluminalTail q 0 seed N isPow2) ((q - 1 : Nat) : Int) q 0 (t + m * P) =
      worldline (spliceSubluminalTail q 0 seed N isPow2) ((q - 1 : Nat) : Int) q 0 t := by
    intro t m ht; induction m with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ m' ih =>
      rw [show t + (m' + 1) * P = (t + m' * P) + P by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
          hper_full (t + m' * P) (by omega), ih]
  dsimp only [subluminalTrace]
  rw [Nat.mul_add]
  exact hiter (q * s) q (by have := Nat.mul_le_mul_right s hq; omega)

/-! ### 5. Anti-Sub-Luminal Singleton Twin & Period / Density Equivalences -/

def antiSubluminalSeed (q : Nat) : Int -> Bool :=
  antiSubluminalConf q 0 seed

private theorem cond_le_one_sr (b : Bool) : (if b = true then 1 else 0) ≤ 1 := by
  cases b <;> decide

private theorem densityHalf_complement_from_one_sr {f g : Nat -> Bool}
    (hflip : forall s : Nat, 1 ≤ s -> g s = ! f s) : DensityHalf f ↔ DensityHalf g := by
  have hones : forall T : Nat,
      ones f (T + 1) + ones g (T + 1) =
        T + (if f 0 = true then 1 else 0) + (if g 0 = true then 1 else 0) := by
    intro T; induction T with
    | zero => dsimp only [ones]; omega
    | succ T' ih =>
      have hl := hflip (T' + 1) (by omega)
      have hb : (if (! f (T' + 1)) = true then 1 else 0) + (if f (T' + 1) = true then 1 else 0) = 1 := by
        cases f (T' + 1) <;> rfl
      have hf1 : ones f (T' + 1 + 1) = ones f (T' + 1) + (if f (T' + 1) = true then 1 else 0) := rfl
      have hg1 : ones g (T' + 1 + 1) = ones g (T' + 1) + (if g (T' + 1) = true then 1 else 0) := rfl
      rw [hf1, hg1]; simp only [hl]; omega
  have hdir : forall {u v : Nat -> Bool},
      (forall T : Nat, ones u (T + 1) + ones v (T + 1) = T + (if u 0 = true then 1 else 0) + (if v 0 = true then 1 else 0)) ->
      DensityHalf u -> DensityHalf v := by
    intro u v hsum hu m
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, fun n _ => by rw [Nat.zero_mul]; exact Nat.zero_le n⟩
    · obtain ⟨N0, hN0⟩ := hu (2 * m)
      refine ⟨max N0 (4 * m + 1), fun n hn => ?_⟩
      let T := n - 1
      have hnT : n = T + 1 := by omega
      have h_u : (2 * m) * (2 * (ones u n : Int) - (n : Int)).natAbs ≤ n := hN0 n (by omega)
      have hs := hsum T
      rw [← hnT] at hs
      have hu0 := cond_le_one_sr (u 0)
      have hv0 := cond_le_one_sr (v 0)
      have hdiff : (2 * (ones v n : Int) - (n : Int)).natAbs ≤ (2 * (ones u n : Int) - (n : Int)).natAbs + 2 := by
        rw [hnT] at *; omega
      have hm2 : 2 * (m * (2 * (ones v n : Int) - (n : Int)).natAbs) ≤ 2 * n := by
        rw [← Nat.mul_assoc 2 m]
        have h1 := Nat.mul_le_mul_left (2 * m) hdiff
        rw [Nat.mul_add] at h1
        have h2 := Nat.add_le_add_right h_u (2 * m * 2)
        have h3 : n + 2 * m * 2 ≤ 2 * n := by omega
        exact Nat.le_trans h1 (Nat.le_trans h2 h3)
      omega
  exact ⟨hdir hones, hdir (fun T => by rw [Nat.add_comm (ones g _), Nat.add_right_comm (T) (if g 0 = true then 1 else 0), hones T])⟩

/-- Anti-sub-luminal singleton twin and period/density equivalences: for every `1 <= q`,
`antiSubluminalSeed q` agrees with `seed` on `z >= 0`, sets cell `-1` black, complements
`cellSubluminalTrace q 0 s` (`= cellWorldline (q - 1) q 0 (q * s)`) for every `s >= 1`, is the
unique initial configuration `x` agreeing with `seed` on `z >= 0` with that property, and
preserves both `EventuallyPeriodic` and `DensityHalf` along the `q`-strobed speed-`(q - 1)/q` trace. -/
theorem anti_subluminal_singleton_twin_and_equiv (q : Nat) (hq : 1 ≤ q) :
    (forall z : Int, 0 ≤ z -> antiSubluminalSeed q z = seed z) ∧
    antiSubluminalSeed q (-1) = true ∧
    (forall s : Nat, 1 ≤ s ->
      subluminalTrace (antiSubluminalSeed q) q 0 s = ! cellSubluminalTrace q 0 s) ∧
    (forall x : Int -> Bool,
      (forall z : Int, 0 ≤ z -> x z = seed z) ->
      (forall s : Nat, 1 ≤ s -> subluminalTrace x q 0 s = ! cellSubluminalTrace q 0 s) ->
      x = antiSubluminalSeed q) ∧
    (EventuallyPeriodic (subluminalTrace (antiSubluminalSeed q) q 0) ↔
     EventuallyPeriodic (cellSubluminalTrace q 0)) ∧
    (DensityHalf (subluminalTrace (antiSubluminalSeed q) q 0) ↔
     DensityHalf (cellSubluminalTrace q 0)) := by
  have hanti := subluminal_antithetic_involution_and_trace_sum q hq 0 seed
  have hseed_cw : forall s : Nat, subluminalTrace seed q 0 s = cellSubluminalTrace q 0 s := by
    intro s; dsimp only [subluminalTrace, cellSubluminalTrace, worldline, cellWorldline]; exact evol_seed _ _
  have hflip : forall s : Nat, 1 ≤ s ->
      subluminalTrace (antiSubluminalSeed q) q 0 s = ! cellSubluminalTrace q 0 s := by
    intro s hs1; dsimp only [antiSubluminalSeed]; rw [hanti.2.2.1 s hs1, hseed_cw s]
  have hm1 : antiSubluminalSeed q (-1) = true := by
    dsimp only [antiSubluminalSeed]
    have h1 := hanti.2.1; rw [show (0 : Int) - 1 = -1 by omega] at h1; rw [h1]
    have hs := evol_seed 0 (-1); dsimp only [evol] at hs; rw [hs]; decide
  refine ⟨hanti.1, hm1, hflip, fun x hx0 hxw => ?_, ?_, (densityHalf_complement_from_one_sr hflip).symm⟩
  · refine (subluminal_worldline_realizable_unique q hq 0 seed
      (flipPosTrace (subluminalTrace seed q 0))).2.2 x
      (fun z hz => hx0 z (by omega)) (fun s => ?_)
    cases s with
    | zero =>
      dsimp only [flipPosTrace]; rw [subluminalTrace_zero _ q hq 0, subluminalTrace_zero _ q hq 0]
      exact hx0 0 (Int.le_refl 0)
    | succ s' =>
      dsimp only [flipPosTrace]; rw [hxw (s' + 1) (by omega), hseed_cw (s' + 1)]
  · refine ⟨fun ⟨N0, P, hP, hp⟩ => ⟨N0 + 1, P, hP, fun s hs => ?_⟩, fun ⟨N0, P, hP, hp⟩ => ⟨N0 + 1, P, hP, fun s hs => ?_⟩⟩
    · have he := hp s (by omega)
      rw [hflip (s + P) (by omega), hflip s (by omega)] at he
      have hnn := congrArg (!·) he; rwa [Bool.not_not, Bool.not_not] at hnn
    · rw [hflip (s + P) (by omega), hflip s (by omega), hp s (by omega)]

end Ruliology.CellularAutomata.Rule30SubluminalRealization
