module

public import Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes
public import Ruliology.CellularAutomata.Rule30RelaxedWindows
public import Ruliology.CellularAutomata.Rule30EveryKLine
public import Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5

/-!
# Bit-sliced doubling-lane checker and unconditional closure for `e ≤ 5`

For any `FirstLoss d a e` and `NextWhite d a b` on a recurrent strip with `PrefixClocks`, every
wheel in `[a, b]` inherits temporal period `L = 2 ^ (e + 1)` (`period_between_whites`), and
time-shifting preserves `[a, b]` catches.
Running `2 ^ n` anti-periodic half-words in parallel via `Nat`/`List`/`Bool` recursors closes all
`65,814` anti-periodic drivers for `0 ≤ e ≤ 4` (`L ≤ 32`) unconditionally (`catch_of_firstLoss_le_four`),
and a packed 64-tick × `16,384`-lane Kogge-Stone parallel-prefix certificate over the `8,274`
MSB-first rotation-minimal 17-bit prefixes (`DoublingLanesE5`) closes all `2 ^ 31` (`2,147,483,648`
after half-period symmetry, `2 ^ 32` total) anti-periodic drivers for `e = 5` (`L = 64`,
`catch_of_firstLoss_five`). Together these close all `0 ≤ e ≤ 5` unconditionally
(`catch_of_firstLoss_le_five`), reducing `DL` (`dl_iff_from_six`), `DLMinusOne`
(`dlMinusOne_iff_from_six`), and both wall and whole-line `EveryK` to `e ≥ 6` (`L ≥ 128`).
Section 7 gives capture-step witnesses for `e = 0..6`
(`5, 12, 33, 43, 69, 152, 154`) via explicit periodic witness strips (`sharp_152_steps_e5`,
`sharp_154_steps_e6`, `sharp_steps_e0_to_e5`, `sharp_steps_e0_to_e6`) and `e = 0..5` fuel cutoffs
(`check_sharp_fuel_e0_to_e5`), checked with `decide +kernel`.
-/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

namespace Ruliology.CellularAutomata.Rule30DoublingLanes

open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals Rule30EveryKStatement
open Ruliology.CellularAutomata.Rule30RecurrentStrip (Clock Reset)
open Ruliology.CellularAutomata.Rule30RootedWhiteReturns (Column)
open Ruliology.CellularAutomata.Rule30ResetCompactness (LInfinity cap_of_unbounded_resets)
open Ruliology.CellularAutomata.Rule30RelaxedWindows
open Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes
  (band pat yFree pat_spec pats_getD pack testBit_pack pack_lt getD_tail headD_eq)

/-! ## 1. Bit-sliced kernel engine -/

noncomputable def endCarry : List Nat → List Nat → Nat → Nat := fun p2 =>
  List.rec (motive := fun _ => List Nat → Nat → Nat)
    (fun _ acc => acc)
    (fun a _ ih p1 acc =>
      ih (List.tail p1) (Nat.xor a (Nat.lor (List.headD p1 0) acc)))
    p2

noncomputable def emitCol : List Nat → List Nat → Nat → List Nat := fun p2 =>
  List.rec (motive := fun _ => List Nat → Nat → List Nat)
    (fun _ _ => [])
    (fun a _ ih p1 acc =>
      acc :: ih (List.tail p1) (Nat.xor a (Nat.lor (List.headD p1 0) acc)))
    p2

noncomputable def orAll : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.lor x ih)

noncomputable def andAll (all1 : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) all1 (fun x _ ih => Nat.land x ih)

noncomputable def maskList (m : Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x _ ih => Nat.land m x :: ih)

noncomputable def stepDFA (all1 active : Nat) :
    List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
      List Nat × List Nat × List Nat × List Nat × List Nat := fun p1 =>
  List.rec
    (motive := fun _ => List Nat → List Nat → List Nat → List Nat → List Nat →
      List Nat × List Nat × List Nat × List Nat × List Nat)
    (fun _ _ _ _ _ => ([], [], [], [], []))
    (fun z _ ih z0 m1 m2 m0 caught =>
      let z0h := List.headD z0 0
      let m1h := List.headD m1 0
      let m2h := List.headD m2 0
      let m0h := List.headD m0 0
      let ch  := List.headD caught 0
      let nz  := Nat.xor all1 z
      let ch' := Nat.lor ch (Nat.land active (Nat.land m1h nz))
      let m1' := Nat.land (Nat.lor z0h m0h) z
      let m2' := Nat.land m1h z
      let m0' := Nat.land m2h z
      let r := ih (List.tail z0) (List.tail m1) (List.tail m2) (List.tail m0) (List.tail caught)
      (nz :: r.1, m1' :: r.2.1, m2' :: r.2.2.1, m0' :: r.2.2.2.1, ch' :: r.2.2.2.2))
    p1

noncomputable def runLanes (all1 : Nat) (fuel : Nat) :
    Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → Bool :=
  Nat.rec
    (motive := fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → Bool)
    (fun active _ _ _ _ _ _ caught =>
      band (Nat.beq active 0) (Nat.beq (andAll all1 caught) all1))
    (fun _ ih active p2 p1 z0 m1 m2 m0 caught =>
      let dfa := stepDFA all1 active p1 z0 m1 m2 m0 caught
      let allCaught := andAll all1 dfa.2.2.2.2
      let still := Nat.land active (Nat.land (orAll p1) (Nat.xor all1 allCaught))
      Bool.rec
        (let p2s := maskList still p2
         let p1s := maskList still p1
         let z_start := endCarry p2s p1s 0
         let nxt := emitCol p2s p1s z_start
         band (Nat.beq (endCarry p2s p1s z_start) z_start)
           (ih still p1 nxt dfa.1 dfa.2.1 dfa.2.2.1 dfa.2.2.2.1 dfa.2.2.2.2))
        (Nat.beq allCaught all1)
        (Nat.beq still 0))
    fuel

noncomputable def initCol (e n c all1 : Nat) : List Nat :=
  let P := Nat.pow 2 e
  let m := Nat.sub P 1
  let pats := (List.range n).map (pat n)
  let lo := ((List.range m).map (yFree n c all1 pats)) ++ [0]
  lo ++ lo.map (Nat.xor all1)

noncomputable def check (e fuel n c : Nat) : Bool :=
  let P := Nat.pow 2 e
  let L := Nat.mul 2 P
  let all1 := Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1
  runLanes all1 fuel all1 (List.replicate L 0) (initCol e n c all1)
    (List.replicate L all1) (List.replicate L 0) (List.replicate L 0)
    (List.replicate L 0) (List.replicate L 0)

/-! ## 2. Equational & bitwise projection lemmas -/

theorem band_eq_true (a b : Bool) : band a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem endCarry_nil (p1 : List Nat) (acc : Nat) : endCarry [] p1 acc = acc := rfl
theorem endCarry_cons (a : Nat) (as p1 : List Nat) (acc : Nat) :
    endCarry (a :: as) p1 acc = endCarry as p1.tail (a ^^^ (p1.headD 0 ||| acc)) := rfl

theorem emitCol_nil (p1 : List Nat) (acc : Nat) : emitCol [] p1 acc = [] := rfl
theorem emitCol_cons (a : Nat) (as p1 : List Nat) (acc : Nat) :
    emitCol (a :: as) p1 acc = acc :: emitCol as p1.tail (a ^^^ (p1.headD 0 ||| acc)) := rfl

theorem emitCol_length : ∀ (p2 p1 : List Nat) (acc : Nat), (emitCol p2 p1 acc).length = p2.length
  | [], _, _ => rfl
  | a :: as, p1, acc => by simp [emitCol_cons, emitCol_length as p1.tail _]

theorem emitCol_head {p2 p1 : List Nat} (acc : Nat) (h : 0 < p2.length) :
    (emitCol p2 p1 acc).getD 0 0 = acc := by
  cases p2 with
  | nil => simp at h
  | cons a as => rfl

theorem emitCol_step : ∀ (p2 p1 : List Nat) (acc p t : Nat), t + 1 < p2.length →
    ((emitCol p2 p1 acc).getD (t + 1) 0).testBit p =
      xor ((p2.getD t 0).testBit p)
        (((p1.getD t 0).testBit p) || ((emitCol p2 p1 acc).getD t 0).testBit p)
  | [], _, _, _, _, ht => by simp at ht
  | a :: as, p1, acc, p, 0, ht => by
    cases as with
    | nil => simp at ht
    | cons a2 as2 =>
      simp only [emitCol_cons, List.getD_cons_zero, List.getD_cons_succ, headD_eq,
        Nat.testBit_xor, Nat.testBit_or]
  | a :: as, p1, acc, p, t + 1, ht => by
    simp only [emitCol_cons, List.getD_cons_succ]
    rw [emitCol_step as p1.tail _ p t (by simp at ht; omega), getD_tail]

theorem emitCol_last : ∀ (p2 p1 : List Nat) (acc p : Nat), 0 < p2.length →
    (endCarry p2 p1 acc).testBit p =
      xor ((p2.getD (p2.length - 1) 0).testBit p)
        (((p1.getD (p2.length - 1) 0).testBit p) ||
          ((emitCol p2 p1 acc).getD (p2.length - 1) 0).testBit p)
  | [], _, _, _, h => by simp at h
  | [a], p1, acc, p, _ => by
    change (endCarry [a] p1 acc).testBit p =
      xor (a.testBit p) (((p1.getD 0 0).testBit p) || ((emitCol [a] p1 acc).getD 0 0).testBit p)
    rw [endCarry_cons, endCarry_nil, emitCol_cons, List.getD_cons_zero, headD_eq,
        Nat.testBit_xor, Nat.testBit_or]
  | a :: b :: as, p1, acc, p, _ => by
    have ih := emitCol_last (b :: as) p1.tail (a ^^^ (p1.headD 0 ||| acc)) p (by simp)
    simpa [endCarry_cons, emitCol_cons, getD_tail] using ih

theorem orAll_testBit_true : ∀ (xs : List Nat) (p : Nat),
    (orAll xs).testBit p = true ↔ ∃ t, t < xs.length ∧ (xs.getD t 0).testBit p = true
  | [], p => by simp [orAll]
  | x :: xs, p => by
    show (x ||| orAll xs).testBit p = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, orAll_testBit_true xs p]
    constructor
    · rintro (hx | ⟨t, ht, hxt⟩)
      · exact ⟨0, by simp, hx⟩
      · exact ⟨t + 1, by simp; omega, hxt⟩
    · rintro ⟨t, ht, hxt⟩
      cases t with
      | zero => exact Or.inl hxt
      | succ t => exact Or.inr ⟨t, by simp at ht; omega, hxt⟩

theorem andAll_testBit_false (all1 : Nat) : ∀ (xs : List Nat) (p s0 : Nat),
    s0 < xs.length → (xs.getD s0 0).testBit p = false → (andAll all1 xs).testBit p = false
  | [], _, _, hs, _ => by simp at hs
  | x :: xs, p, 0, _, hf => by
    change x.testBit p = false at hf
    show (x &&& andAll all1 xs).testBit p = false
    rw [Nat.testBit_and, hf, Bool.false_and]
  | x :: xs, p, s0 + 1, hs, hf => by
    show (x &&& andAll all1 xs).testBit p = false
    rw [Nat.testBit_and, andAll_testBit_false all1 xs p s0 (by simp at hs; omega) hf, Bool.and_false]

theorem maskList_length (m : Nat) : ∀ xs : List Nat, (maskList m xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    show ((m &&& x) :: maskList m xs).length = (x :: xs).length
    simp [maskList_length m xs]

theorem maskList_getD (m : Nat) : ∀ (xs : List Nat) (t p : Nat),
    ((maskList m xs).getD t 0).testBit p = (m.testBit p && (xs.getD t 0).testBit p)
  | [], t, p => by simp [maskList]
  | x :: xs, 0, p => by show (m &&& x).testBit p = _; rw [Nat.testBit_and]; rfl
  | x :: xs, t + 1, p => by show ((maskList m xs).getD t 0).testBit p = _; exact maskList_getD m xs t p

theorem stepDFA_nil (all1 active : Nat) (z0 m1 m2 m0 caught : List Nat) :
    stepDFA all1 active [] z0 m1 m2 m0 caught = ([], [], [], [], []) := rfl

theorem stepDFA_cons (all1 active z : Nat) (zs z0 m1 m2 m0 caught : List Nat) :
    stepDFA all1 active (z :: zs) z0 m1 m2 m0 caught =
      let r := stepDFA all1 active zs z0.tail m1.tail m2.tail m0.tail caught.tail
      ((all1 ^^^ z) :: r.1,
       ((z0.headD 0 ||| m0.headD 0) &&& z) :: r.2.1,
       (m1.headD 0 &&& z) :: r.2.2.1,
       (m2.headD 0 &&& z) :: r.2.2.2.1,
       (caught.headD 0 ||| (active &&& (m1.headD 0 &&& (all1 ^^^ z)))) :: r.2.2.2.2) := rfl

theorem stepDFA_spec (all1 active : Nat) :
    ∀ (p1 z0 m1 m2 m0 caught : List Nat),
      let r := stepDFA all1 active p1 z0 m1 m2 m0 caught
      r.1.length = p1.length ∧ r.2.1.length = p1.length ∧ r.2.2.1.length = p1.length ∧
      r.2.2.2.1.length = p1.length ∧ r.2.2.2.2.length = p1.length ∧
      ∀ t p, t < p1.length →
        (r.1.getD t 0).testBit p = xor (all1.testBit p) ((p1.getD t 0).testBit p) ∧
        (r.2.1.getD t 0).testBit p =
          (((z0.getD t 0).testBit p || (m0.getD t 0).testBit p) && (p1.getD t 0).testBit p) ∧
        (r.2.2.1.getD t 0).testBit p = ((m1.getD t 0).testBit p && (p1.getD t 0).testBit p) ∧
        (r.2.2.2.1.getD t 0).testBit p = ((m2.getD t 0).testBit p && (p1.getD t 0).testBit p) ∧
        (r.2.2.2.2.getD t 0).testBit p =
          ((caught.getD t 0).testBit p ||
            (active.testBit p && ((m1.getD t 0).testBit p &&
              xor (all1.testBit p) ((p1.getD t 0).testBit p))))
  | [], _, _, _, _, _ => by simp [stepDFA_nil]
  | z :: zs, z0, m1, m2, m0, caught => by
    obtain ⟨hl1, hl2, hl3, hl4, hl5, hbit⟩ :=
      stepDFA_spec all1 active zs z0.tail m1.tail m2.tail m0.tail caught.tail
    rw [stepDFA_cons]
    refine ⟨by simp [hl1], by simp [hl2], by simp [hl3], by simp [hl4], by simp [hl5], fun t p ht => ?_⟩
    cases t with
    | zero =>
      simp only [List.getD_cons_zero, headD_eq, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and,
        and_self]
    | succ t =>
      have ih := hbit t p (by simp at ht; omega)
      simpa only [List.getD_cons_succ, getD_tail] using ih

/-! ## 3. Period propagation across `[a, b]` and half-period shift symmetry -/

theorem period_mul_add (f : Column) {p : Nat} (hp : PeriodFrom f 0 p) :
    ∀ k t, f (t + k * p) = f t
  | 0, t => by simp
  | k + 1, t => by
    rw [show t + (k + 1) * p = (t + k * p) + p by rw [Nat.succ_mul]; omega,
        hp _ (Nat.zero_le _), period_mul_add f hp k t]

theorem period_next_of_nonwhite {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {i L : Nat} (hp0 : PeriodFrom (d i) 0 L) (hp1 : PeriodFrom (d (i + 1)) 0 L)
    (hnw : ¬ White d (i + 1)) : PeriodFrom (d (i + 2)) 0 L := by
  have ⟨t0, ht0⟩ : ∃ t0, d (i + 1) t0 = true := by
    refine Classical.byContradiction fun h => hnw fun t => ?_
    cases hb : d (i + 1) t
    · rfl
    · exact absurd ⟨t, hb⟩ h
  have htail : ∀ u, d (i + 2) (t0 + 1 + u + L) = d (i + 2) (t0 + 1 + u) := by
    intro u
    induction u with
    | zero =>
      simp only [Nat.add_zero]
      rw [show t0 + 1 + L = (t0 + L) + 1 by omega, hd.2.2 i (t0 + L), hd.2.2 i t0,
          hp0 t0 (Nat.zero_le _), hp1 t0 (Nat.zero_le _), ht0]
      simp
    | succ u ih =>
      rw [show t0 + 1 + (u + 1) + L = (t0 + 1 + u + L) + 1 by omega,
          show t0 + 1 + (u + 1) = (t0 + 1 + u) + 1 by omega,
          hd.2.2 i (t0 + 1 + u + L), hd.2.2 i (t0 + 1 + u),
          hp0 (t0 + 1 + u) (Nat.zero_le _), hp1 (t0 + 1 + u) (Nat.zero_le _), ih]
  obtain ⟨q, hq, hcq⟩ := clocks (i + 2)
  have hp2q : PeriodFrom (d (i + 2)) 0 q := hcq (i + 2) (Nat.le_refl _)
  intro t _
  have hge : t0 + 1 ≤ t + (t0 + 1) * q := by
    have : 1 * (t0 + 1) ≤ q * (t0 + 1) := Nat.mul_le_mul_right (t0 + 1) hq
    rw [Nat.one_mul, Nat.mul_comm] at this; omega
  have h1 := period_mul_add (d (i + 2)) hp2q (t0 + 1) t
  have h2 := period_mul_add (d (i + 2)) hp2q (t0 + 1) (t + L)
  have h3 := htail (t + (t0 + 1) * q - (t0 + 1))
  rw [show t0 + 1 + (t + (t0 + 1) * q - (t0 + 1)) = t + (t0 + 1) * q by omega] at h3
  rw [show t + L + (t0 + 1) * q = t + (t0 + 1) * q + L by omega] at h2
  exact h2.symm.trans (h3.trans h1)

/-- Every wheel in a white-to-white interval `[a, b]` inherits any temporal period of `d (a + 1)`. -/
theorem period_between_whites {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a b L : Nat} (hwa : White d a) (hp1 : PeriodFrom (d (a + 1)) 0 L) (hab : NextWhite d a b) :
    ∀ i, a ≤ i → i ≤ b → PeriodFrom (d i) 0 L := by
  suffices h : ∀ k, a + k ≤ b → PeriodFrom (d (a + k)) 0 L by
    intro i hai hib
    simpa [show a + (i - a) = i by omega] using h (i - a) (by omega)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rcases k with _ | _ | k
    · intro t _; simp [hwa t, hwa (t + L)]
    · exact hp1
    · by_cases heq : a + (k + 2) = b
      · rw [heq]; intro t _; simp [hab.2.1 t, hab.2.1 (t + L)]
      · exact period_next_of_nonwhite hd clocks
          (ih k (by omega) (by omega)) (ih (k + 1) (by omega) (by omega))
          (hab.2.2 (a + k + 1) (by omega) (by omega))

/-! ## 4. Soundness of `runLanes` and `check` -/

theorem runLanes_zero (all1 active : Nat) (p2 p1 z0 m1 m2 m0 caught : List Nat) :
    runLanes all1 0 active p2 p1 z0 m1 m2 m0 caught =
      band (Nat.beq active 0) (Nat.beq (andAll all1 caught) all1) := rfl

theorem runLanes_succ (all1 fuel active : Nat) (p2 p1 z0 m1 m2 m0 caught : List Nat) :
    runLanes all1 (fuel + 1) active p2 p1 z0 m1 m2 m0 caught =
      let dfa := stepDFA all1 active p1 z0 m1 m2 m0 caught
      let allCaught := andAll all1 dfa.2.2.2.2
      let still := active &&& (orAll p1 &&& (all1 ^^^ allCaught))
      Bool.rec
        (let p2s := maskList still p2
         let p1s := maskList still p1
         let z_start := endCarry p2s p1s 0
         let nxt := emitCol p2s p1s z_start
         band (Nat.beq (endCarry p2s p1s z_start) z_start)
           (runLanes all1 fuel still p1 nxt dfa.1 dfa.2.1 dfa.2.2.1 dfa.2.2.2.1 dfa.2.2.2.2))
        (Nat.beq allCaught all1)
        (Nat.beq still 0) := rfl

/-- Once lane `p` is inactive (`active.testBit p = false`) with tick `s0` still uncaught,
`runLanes` can never succeed. -/
theorem runLanes_dead_false (all1 p s0 L : Nat) (hALL : all1.testBit p = true) (hs0 : s0 < L) :
    ∀ fuel active p2 p1 z0 m1 m2 m0 caught,
      p2.length = L → p1.length = L → caught.length = L →
      active.testBit p = false → (caught.getD s0 0).testBit p = false →
      runLanes all1 fuel active p2 p1 z0 m1 m2 m0 caught = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro active p2 p1 z0 m1 m2 m0 caught _ _ hcl _ hcf hrun
    rw [runLanes_zero, band_eq_true, Nat.beq_eq, Nat.beq_eq] at hrun
    have hf := andAll_testBit_false all1 caught p s0 (by omega) hcf
    rw [hrun.2, hALL] at hf; exact absurd hf (by decide)
  | succ fuel ih =>
    intro active p2 p1 z0 m1 m2 m0 caught hp2 hp1 hcl hact hcf hrun
    rw [runLanes_succ] at hrun
    dsimp only at hrun
    have hd := stepDFA_spec all1 active p1 z0 m1 m2 m0 caught
    have hcf' : ((stepDFA all1 active p1 z0 m1 m2 m0 caught).2.2.2.2.getD s0 0).testBit p = false := by
      rw [(hd.2.2.2.2.2 s0 p (by omega)).2.2.2.2, hcf, hact]; rfl
    have hac_false : (andAll all1 (stepDFA all1 active p1 z0 m1 m2 m0 caught).2.2.2.2).testBit p = false :=
      andAll_testBit_false all1 _ p s0 (by omega) hcf'
    let still := active &&& (orAll p1 &&& (all1 ^^^ andAll all1 (stepDFA all1 active p1 z0 m1 m2 m0 caught).2.2.2.2))
    cases hst : Nat.beq still 0
    · rw [hst] at hrun
      dsimp only at hrun
      rw [band_eq_true] at hrun
      have hst_p : still.testBit p = false := by simp [still, Nat.testBit_and, hact]
      refine ih still p1 _ _ _ _ _ _ hp1 ?_ (by omega) hst_p hcf' hrun.2
      rw [emitCol_length, maskList_length]; exact hp2
    · rw [hst] at hrun
      dsimp only at hrun
      rw [Nat.beq_eq] at hrun
      rw [hrun, hALL] at hac_false; exact absurd hac_false (by decide)

/-- Trailing black run length of `f` on `a + 1 .. a + k` anchored at `f a = false`. -/
def trailingOnes (f : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if f (a + k + 1) then trailingOnes f a k + 1 else 0

theorem trailingOnes_spec (f : Nat → Bool) (a : Nat) (ha : f a = false) :
    ∀ k, let r := trailingOnes f a k
      r ≤ k ∧ f (a + k - r) = false ∧ ∀ u, u < r → f (a + k - r + 1 + u) = true
  | 0 => ⟨Nat.le_refl 0, ha, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  | k + 1 => by
    obtain ⟨hr, hf0, hones⟩ := trailingOnes_spec f a ha k
    dsimp only [trailingOnes]
    cases hfk : f (a + k + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, by simpa [Nat.add_assoc] using hfk, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
    · simp only [↓reduceIte]
      refine ⟨by omega, by rw [show a + (k + 1) - (trailingOnes f a k + 1) = a + k - trailingOnes f a k by omega]; exact hf0, ?_⟩
      intro u hu
      by_cases hul : u < trailingOnes f a k
      · rw [show a + (k + 1) - (trailingOnes f a k + 1) + 1 + u = a + k - trailingOnes f a k + 1 + u by omega]
        exact hones u hul
      · have : u = trailingOnes f a k := by omega
        subst this
        rw [show a + (k + 1) - (trailingOnes f a k + 1) + 1 + trailingOnes f a k = a + k + 1 by omega]
        exact hfk

/-- Uniqueness of the `L`-periodic next column when `col1` has at least one `true` bit. -/
theorem emitCol_eq_next {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {i L p acc : Nat} {p2 p1 : List Nat} (hL : 0 < L)
    (hp2_len : p2.length = L) (hp1_len : p1.length = L)
    (hp0 : PeriodFrom (d i) 0 L) (hp1 : PeriodFrom (d (i + 1)) 0 L)
    (hcol2 : ∀ t, t < L → (p2.getD t 0).testBit p = d i t)
    (hcol1 : ∀ t, t < L → (p1.getD t 0).testBit p = d (i + 1) t)
    (ht0_ex : ∃ t0, t0 < L ∧ d (i + 1) t0 = true)
    (hcert : (endCarry p2 p1 acc).testBit p = acc.testBit p) :
    PeriodFrom (d (i + 2)) 0 L ∧
      ∀ t, t < L → ((emitCol p2 p1 acc).getD t 0).testBit p = d (i + 2) t := by
  obtain ⟨t0, ht0L, ht0⟩ := ht0_ex
  have hnw : ¬ White d (i + 1) := fun hw => absurd ( (hw t0).symm.trans ht0 ) (by decide)
  have hp2_per := period_next_of_nonwhite hd clocks hp0 hp1 hnw
  refine ⟨hp2_per, ?_⟩
  let Z : Nat → Bool := fun u => ((emitCol p2 p1 acc).getD (u % L) 0).testBit p
  have hZ_step : ∀ u, Z (u + 1) = xor (d i u) (d (i + 1) u || Z u) := by
    intro u
    let r := u % L
    have hrL : r < L := Nat.mod_lt u hL
    have hu_eq : u = r + L * (u / L) := (Nat.mod_add_div u L).symm
    have hdi : d i u = d i r := by
      rw [hu_eq, Nat.mul_comm]; exact period_mul_add (d i) hp0 (u / L) r
    have hdi1 : d (i + 1) u = d (i + 1) r := by
      rw [hu_eq, Nat.mul_comm]; exact period_mul_add (d (i + 1)) hp1 (u / L) r
    rw [hdi, hdi1, ← hcol2 r hrL, ← hcol1 r hrL]
    by_cases hr1 : r + 1 < L
    · have hmod1 : (u + 1) % L = r + 1 := by
        rw [hu_eq, show r + L * (u / L) + 1 = (r + 1) + L * (u / L) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
      dsimp only [Z]; rw [hmod1]
      exact emitCol_step p2 p1 acc p r (by omega)
    · have hreq : r = L - 1 := by omega
      have hmod0 : (u + 1) % L = 0 := by
        rw [hu_eq, show r + L * (u / L) + 1 = L * (u / L + 1) by rw [Nat.mul_succ]; omega,
            Nat.mul_mod_right]
      dsimp only [Z]; change ((emitCol p2 p1 acc).getD ((u + 1) % L) 0).testBit p = xor ((p2.getD r 0).testBit p) (((p1.getD r 0).testBit p) || ((emitCol p2 p1 acc).getD r 0).testBit p)
      rw [hmod0, emitCol_head acc (by omega), ← hcert, hreq]
      simpa [hp2_len] using emitCol_last p2 p1 acc p (by omega)
  have hZ_tail : ∀ u, Z (t0 + 1 + u) = d (i + 2) (t0 + 1 + u) := by
    intro u
    induction u with
    | zero => simp only [Nat.add_zero]; rw [hZ_step t0, hd.2.2 i t0, ht0]; simp
    | succ u ih =>
      rw [show t0 + 1 + (u + 1) = (t0 + 1 + u) + 1 by omega,
          hZ_step (t0 + 1 + u), hd.2.2 i (t0 + 1 + u), ih]
  intro t htL
  have h1 : Z (t + L) = Z t := by dsimp only [Z]; rw [Nat.add_mod_right]
  have h2 : d (i + 2) (t + L) = d (i + 2) t := hp2_per t (Nat.zero_le _)
  have h3 := hZ_tail (t + L - (t0 + 1))
  rw [show t0 + 1 + (t + L - (t0 + 1)) = t + L by omega, h1, h2] at h3
  simpa [Z, Nat.mod_eq_of_lt htL] using h3

/-- **One-lane soundness of `runLanes`:** if `¬ Catch d a b s0`, lane `p` forces `False`. -/
theorem runLanes_sound {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a b L all1 p s0 : Nat} (hL : 0 < L) (hALL : all1.testBit p = true) (hs0 : s0 < L)
    (hwa : White d a) (hab : NextWhite d a b) (hnc : ¬ Catch d a b s0) :
    ∀ fuel k active p2 p1 z0 m1 m2 m0 caught,
      a + k + 1 ≤ b →
      p2.length = L → p1.length = L → z0.length = L → m1.length = L →
      m2.length = L → m0.length = L → caught.length = L →
      PeriodFrom (d (a + k)) 0 L → PeriodFrom (d (a + k + 1)) 0 L →
      (∀ t, t < L → (p2.getD t 0).testBit p = d (a + k) t) →
      (∀ t, t < L → (p1.getD t 0).testBit p = d (a + k + 1) t) →
      active.testBit p = true →
      (let r := trailingOnes (fun i => d i s0) a k
       (z0.getD s0 0).testBit p = decide (r = 0) ∧
       (m1.getD s0 0).testBit p = decide (r % 3 = 1) ∧
       (m2.getD s0 0).testBit p = decide (r % 3 = 2) ∧
       (m0.getD s0 0).testBit p = decide (0 < r ∧ r % 3 = 0)) →
      (caught.getD s0 0).testBit p = false →
      runLanes all1 fuel active p2 p1 z0 m1 m2 m0 caught = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k active p2 p1 z0 m1 m2 m0 caught _ _ _ _ _ _ _ _ _ _ _ _ hact _ _ hrun
    rw [runLanes_zero, band_eq_true, Nat.beq_eq] at hrun
    rw [hrun.1, Nat.zero_testBit] at hact; exact absurd hact (by decide)
  | succ fuel ih =>
    intro k active p2 p1 z0 m1 m2 m0 caught hkb hp2 hp1 hz0 hm1 hm2 hm0 hcl
      hper0 hper1 hcol2 hcol1 hact ⟨hz0b, hm1b, hm2b, hm0b⟩ hcf hrun
    rw [runLanes_succ] at hrun
    dsimp only at hrun
    have hd_spec := stepDFA_spec all1 active p1 z0 m1 m2 m0 caught
    obtain ⟨hl1, hl2, hl3, hl4, hl5, hbits⟩ := hd_spec
    obtain ⟨hb_nz, hb_m1, hb_m2, hb_m0, hb_ch⟩ := hbits s0 p (by omega)
    let rk := trailingOnes (fun i => d i s0) a k
    have hp1_s0 : (p1.getD s0 0).testBit p = d (a + k + 1) s0 := hcol1 s0 hs0
    -- Show `caught` at `s0` in lane `p` stays `false` because `m1 && !z` would give `Catch d a b s0`
    have hcf' : ((stepDFA all1 active p1 z0 m1 m2 m0 caught).2.2.2.2.getD s0 0).testBit p = false := by
      rw [hb_ch, hcf, hact, hm1b, hALL, hp1_s0, Bool.false_or, Bool.true_and]
      cases hbit : d (a + k + 1) s0
      · simp only [Bool.xor_false]
        by_cases hmod : rk % 3 = 1
        · obtain ⟨hrk_le, hleft, hmid⟩ := trailingOnes_spec (fun i => d i s0) a (hwa s0) k
          exfalso; apply hnc
          refine ⟨a + k - rk, rk, by omega, by omega, hmod, hleft, hmid, ?_⟩
          simpa [show a + k - rk + 1 + rk = a + k + 1 by omega] using hbit
        · rw [Bool.and_true]; exact decide_eq_false hmod
      · simp
    have hac_false : (andAll all1 (stepDFA all1 active p1 z0 m1 m2 m0 caught).2.2.2.2).testBit p = false :=
      andAll_testBit_false all1 _ p s0 (by omega) hcf'
    let dfa := stepDFA all1 active p1 z0 m1 m2 m0 caught
    let still := active &&& (orAll p1 &&& (all1 ^^^ andAll all1 dfa.2.2.2.2))
    cases hst0 : Nat.beq still 0
    · rw [hst0] at hrun
      dsimp only at hrun
      rw [band_eq_true, Nat.beq_eq] at hrun
      have hst_eq : still.testBit p = (orAll p1).testBit p := by
        simp [still, dfa, Nat.testBit_and, Nat.testBit_xor, hact, hALL, hac_false]
      cases hor : (orAll p1).testBit p
      · have hst_p : still.testBit p = false := hst_eq.trans hor
        exact runLanes_dead_false all1 p s0 L hALL hs0 fuel still p1 _ _ _ _ _ _
          hp1 (by rw [emitCol_length, maskList_length]; exact hp2) (by omega) hst_p hcf' hrun.2
      · have hst_p : still.testBit p = true := hst_eq.trans hor
        have ht0_ex : ∃ t0, t0 < L ∧ d (a + k + 1) t0 = true := by
          obtain ⟨t0, ht0_lt, ht0_b⟩ := (orAll_testBit_true p1 p).mp hor
          exact ⟨t0, by omega, (hcol1 t0 (by omega)).symm.trans ht0_b⟩
        have hnw1 : ¬ White d (a + k + 1) := by
          obtain ⟨t0, _, ht0_b⟩ := ht0_ex
          intro hw; exact absurd ((hw t0).symm.trans ht0_b) (by decide)
        have hkb' : a + (k + 1) + 1 ≤ b := by
          by_cases heq : a + k + 1 = b
          · exfalso; apply hnw1; rw [heq]; exact hab.2.1
          · omega
        let p2s := maskList still p2
        let p1s := maskList still p1
        let z_start := endCarry p2s p1s 0
        have hp2s_col : ∀ t, t < L → (p2s.getD t 0).testBit p = d (a + k) t := by
          intro t ht; rw [maskList_getD, hst_p, Bool.true_and]; exact hcol2 t ht
        have hp1s_col : ∀ t, t < L → (p1s.getD t 0).testBit p = d (a + k + 1) t := by
          intro t ht; rw [maskList_getD, hst_p, Bool.true_and]; exact hcol1 t ht
        have hcert_p : (endCarry p2s p1s z_start).testBit p = z_start.testBit p := by
          rw [hrun.1]
        obtain ⟨hper2, hnxt_col⟩ := emitCol_eq_next hd clocks hL
          (by rw [maskList_length]; exact hp2) (by rw [maskList_length]; exact hp1)
          hper0 hper1 hp2s_col hp1s_col ht0_ex hcert_p
        refine ih (k + 1) still p1 (emitCol p2s p1s z_start) dfa.1 dfa.2.1 dfa.2.2.1 dfa.2.2.2.1 dfa.2.2.2.2
          hkb' hp1 (by rw [emitCol_length, maskList_length]; exact hp2)
          (hl1.trans hp1) (hl2.trans hp1) (hl3.trans hp1) (hl4.trans hp1) (hl5.trans hp1)
          hper1 hper2 hcol1
          (fun t ht => by simpa [show a + k + 2 = a + (k + 1) + 1 by omega] using hnxt_col t ht)
          hst_p ?_ hcf' hrun.2
        dsimp only
        have htr1 : trailingOnes (fun i => d i s0) a (k + 1) =
            if d (a + k + 1) s0 then rk + 1 else 0 := rfl
        rw [htr1, hb_nz, hb_m1, hb_m2, hb_m0, hALL, hp1_s0, hz0b, hm1b, hm2b, hm0b]
        by_cases hbit : d (a + k + 1) s0 = true
        · rw [hbit]
          simp only [↓reduceIte, Bool.xor_true, Bool.not_true, Bool.and_true]
          refine ⟨rfl, ?_, ?_, ?_⟩
          · change (decide (rk = 0) || decide (0 < rk ∧ rk % 3 = 0)) = decide ((rk + 1) % 3 = 1)
            rw [← Bool.decide_or]
            exact decide_eq_decide.mpr ⟨by omega, by omega⟩
          · change decide (rk % 3 = 1) = decide ((rk + 1) % 3 = 2)
            exact decide_eq_decide.mpr ⟨by omega, by omega⟩
          · change decide (rk % 3 = 2) = decide (0 < rk + 1 ∧ (rk + 1) % 3 = 0)
            exact decide_eq_decide.mpr ⟨by omega, by omega⟩
        · rw [Bool.not_eq_true] at hbit; rw [hbit]; simp
    · rw [hst0] at hrun
      dsimp only at hrun
      rw [Nat.beq_eq] at hrun
      rw [hrun, hALL] at hac_false; exact absurd hac_false (by decide)

theorem initCol_spec (e n c all1 p : Nat) (_hn : n ≤ 2 ^ e - 1) (hp : p < 2 ^ n)
    (hALL : all1.testBit p = true) {f : Column}
    (hflip : ∀ t, f (t + 2 ^ e) = !(f t)) (htop : f (2 ^ e - 1) = false)
    (hp_eq : p = pack f n) (hc_eq : c = pack (fun s => f (n + s)) (2 ^ e - 1 - n)) :
    (initCol e n c all1).length = 2 * 2 ^ e ∧
      ∀ t, t < 2 * 2 ^ e → ((initCol e n c all1).getD t 0).testBit p = f t := by
  let P := 2 ^ e
  have hP : 1 ≤ P := Nat.two_pow_pos e
  let m := P - 1
  let pats := (List.range n).map (pat n)
  let lo := ((List.range m).map (yFree n c all1 pats)) ++ [0]
  have hlo_len : lo.length = P := by simp [lo, m]; omega
  have hlo_bit : ∀ t, t < P → (lo.getD t 0).testBit p = f t := by
    intro t ht
    rw [List.getD_eq_getElem?_getD]
    by_cases htm : t < m
    · rw [List.getElem?_append_left (by simp [htm]), List.getElem?_map, List.getElem?_range htm]
      dsimp only [Option.map, Option.getD, yFree]
      by_cases htn : t < n
      · rw [ite_eq_left htn, pats_getD n t htn, pat_spec n t p htn hp, hp_eq, testBit_pack]
        simp [htn]
      · rw [ite_eq_right htn, hc_eq, testBit_pack]
        have hsub : t - n < 2 ^ e - 1 - n := by dsimp only [m, P] at htm; omega
        have hf_eq : f (n + (t - n)) = f t := by rw [show n + (t - n) = t by omega]
        rw [decide_eq_true hsub, Bool.true_and, hf_eq]
        cases f t
        · simp
        · simpa using hALL
    · have hteq : t = P - 1 := by omega
      subst hteq
      rw [List.getElem?_append_right (by simp [m])]
      simpa [m] using htop
  refine ⟨by simp [initCol]; omega, fun t ht => ?_⟩
  change ((lo ++ lo.map (Nat.xor all1)).getD t 0).testBit p = f t
  rw [List.getD_eq_getElem?_getD]
  by_cases htP : t < P
  · rw [List.getElem?_append_left (by rw [hlo_len]; exact htP)]
    rw [← List.getD_eq_getElem?_getD]
    exact hlo_bit t htP
  · rw [List.getElem?_append_right (by rw [hlo_len]; omega), List.getElem?_map]
    have hsub : t - P < P := by omega
    have hget : lo[t - P]? = some (lo.getD (t - P) 0) := by
      rw [List.getD_eq_getElem?_getD]
      cases hq : lo[t - P]? with
      | none => exfalso; have := List.getElem?_eq_none_iff.mp hq; omega
      | some v => rfl
    rw [hlo_len, hget]
    dsimp only [Option.map, Option.getD]
    show (all1 ^^^ lo.getD (t - P) 0).testBit p = f t
    rw [Nat.testBit_xor, hALL, hlo_bit (t - P) hsub]
    have hf2 := hflip (t - P)
    rw [show t - P + 2 ^ e = t by omega] at hf2
    rw [hf2]; cases f (t - P) <;> rfl

/-- Time-shifting a strip by `S` preserves `Recurrence`, `PrefixClocks`, `FirstLoss`, and `NextWhite`. -/
def shiftStrip (d : Nat → Column) (S : Nat) : Nat → Column := fun i t => d i (t + S)

theorem shiftStrip_props {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e b : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b) (S : Nat) :
    Recurrence (shiftStrip d S) ∧ PrefixClocks (shiftStrip d S) ∧
    FirstLoss (shiftStrip d S) a e ∧ NextWhite (shiftStrip d S) a b := by
  refine ⟨⟨fun t => ?_, fun t => ?_, fun i t => ?_⟩, fun m => ?_,
          { clock := ?_, least := ?_, white := fun t => loss.white (t + S), flip := fun t => ?_ },
          ⟨hab.1, fun t => hab.2.1 (t + S), fun i hai hib hwi => hab.2.2 i hai hib fun t => ?_⟩⟩
  · show d 0 (t + 1 + S) = d 0 (t + S)
    rw [show t + 1 + S = (t + S) + 1 by omega]; exact hd.1 (t + S)
  · show d 1 (t + 1 + S) = (d 0 (t + S) || d 1 (t + S))
    rw [show t + 1 + S = (t + S) + 1 by omega]; exact hd.2.1 (t + S)
  · show d (i + 2) (t + 1 + S) = _
    rw [show t + 1 + S = (t + S) + 1 by omega]; exact hd.2.2 i (t + S)
  · obtain ⟨q, hq, hcq⟩ := clocks m
    exact ⟨q, hq, fun i hi t _ => by
      show d i (t + q + S) = d i (t + S)
      rw [show t + q + S = (t + S) + q by omega]; exact hcq i hi (t + S) (Nat.zero_le _)⟩
  · intro i hi t _
    show d i (t + 2 ^ e + S) = d i (t + S)
    rw [show t + 2 ^ e + S = (t + S) + 2 ^ e by omega]
    exact loss.clock i hi (t + S) (Nat.zero_le _)
  · intro q hq hcq; apply loss.least q hq; intro i hi t _
    obtain ⟨r, hr, hcr⟩ := clocks i
    have hper_r : PeriodFrom (d i) 0 r := hcr i (Nat.le_refl _)
    have hge : S ≤ t + S * r := by
      have : S * 1 ≤ S * r := Nat.mul_le_mul_left S hr; omega
    have h1 := period_mul_add (d i) hper_r S t
    have h2 := period_mul_add (d i) hper_r S (t + q)
    have h3 := hcq i hi (t + S * r - S) (Nat.zero_le _)
    dsimp only [shiftStrip] at h3
    rw [show t + S * r - S + q + S = t + q + S * r by omega,
        show t + S * r - S + S = t + S * r by omega] at h3
    exact h2.symm.trans (h3.trans h1)
  · show d (a + 1) (t + 2 ^ e + S) = !(d (a + 1) (t + S))
    rw [show t + 2 ^ e + S = (t + S) + 2 ^ e by omega]; exact loss.flip (t + S)
  · obtain ⟨r, hr, hcr⟩ := clocks i
    have hper_r : PeriodFrom (d i) 0 r := hcr i (Nat.le_refl _)
    have hge : S ≤ t + S * r := by
      have : S * 1 ≤ S * r := Nat.mul_le_mul_left S hr; omega
    rw [← period_mul_add (d i) hper_r S t]
    simpa [shiftStrip, show t + S * r - S + S = t + S * r by omega] using hwi (t + S * r - S)

/-- **Soundness of chunked doubling-lane verification (`catch_of_checks`):** if every chunk `< 2^(2^e-1-n)`
passes, every `FirstLoss d a e` and `NextWhite d a b` catches all ticks `s`. -/
theorem catch_of_checks (e fuel n : Nat) (hn : n ≤ 2 ^ e - 1)
    (hc : ∀ c, c < 2 ^ (2 ^ e - 1 - n) → check e fuel n c = true)
    {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a b : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b) (s : Nat) :
    Catch d a b s := by
  let P := 2 ^ e
  let L := 2 * P
  have hL : 0 < L := by dsimp only [L, P]; have := Nat.two_pow_pos e; omega
  have hp1_orig : PeriodFrom (d (a + 1)) 0 L := fun t _ => by
    show d (a + 1) (t + 2 * 2 ^ e) = d (a + 1) t
    rw [show t + 2 * 2 ^ e = (t + 2 ^ e) + 2 ^ e by omega, loss.flip, loss.flip, Bool.not_not]
  have hper_ab := period_between_whites hd clocks loss.white hp1_orig hab
  -- Reduce to `s % L` and shift by `0` or `2 ^ e` so `d' (a + 1) (2 ^ e - 1) = false`
  let S := if d (a + 1) (P - 1) then P else 0
  let d' := shiftStrip d S
  obtain ⟨hd', clocks', loss', hab'⟩ := shiftStrip_props hd clocks loss hab S
  have htop : d' (a + 1) (P - 1) = false := by
    dsimp only [d', shiftStrip, S]
    cases hb : d (a + 1) (P - 1)
    · simp [hb]
    · simp only [↓reduceIte]; rw [loss.flip, hb]; rfl
  -- Suffices to show `Catch d' a b s'` where `s' = (s + S) % L` (since `S + S = 0` or `2P = L`!)
  let t_back := if d (a + 1) (P - 1) then (s + P) % L else s % L
  suffices hcatch' : Catch d' a b t_back by
    obtain ⟨j, len, hj, hjlen, hmod, h0, hmid, h1⟩ := hcatch'
    have heq_col : ∀ i, a ≤ i → i ≤ b → d' i t_back = d i s := by
      intro i hai hib
      have hpi := hper_ab i hai hib
      dsimp only [d', shiftStrip, S, t_back]
      cases hb : d (a + 1) (P - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hs : s = s % L + (s / L) * L := by rw [Nat.mul_comm]; exact (Nat.mod_add_div s L).symm
        conv => rhs; rw [hs]
        exact (period_mul_add (d i) hpi (s / L) (s % L)).symm
      · simp only [↓reduceIte]
        have hsP : (s + P) % L + P = (s + P) % L + ((s + P) / L) * L + P - ((s + P) / L) * L := by omega
        have h1' := period_mul_add (d i) hpi ((s + P) / L) ((s + P) % L + P)
        rw [show (s + P) % L + P + (s + P) / L * L = ((s + P) % L + L * ((s + P) / L)) + P by
              rw [Nat.mul_comm]; omega,
            Nat.mod_add_div (s + P) L, show s + P + P = s + L by dsimp only [L]; omega,
            hpi s (Nat.zero_le _)] at h1'
        exact h1'.symm
    refine ⟨j, len, hj, hjlen, hmod, (heq_col j hj (by omega)).symm.trans h0,
      fun u hu => (heq_col _ (by omega) (by omega)).symm.trans (hmid u hu),
      (heq_col _ (by omega) hjlen).symm.trans h1⟩
  refine Classical.byContradiction fun hnc => ?_
  let lane := pack (d' (a + 1)) n
  let chunk := pack (fun u => d' (a + 1) (n + u)) (2 ^ e - 1 - n)
  have hlane : lane < 2 ^ n := pack_lt _ _
  have hchunk : chunk < 2 ^ (2 ^ e - 1 - n) := pack_lt _ _
  let all1 := 2 ^ 2 ^ n - 1
  have hALL : all1.testBit lane = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hlane
  obtain ⟨hlen_init, hbit_init⟩ :=
    initCol_spec e n chunk all1 lane hn hlane hALL loss'.flip htop rfl rfl
  have hp1' : PeriodFrom (d' (a + 1)) 0 L := fun t _ => by
    have hf1 := loss'.flip (t + 2 ^ e); have hf2 := loss'.flip t
    dsimp only [d', L, P] at *; rw [show t + 2 * 2 ^ e = t + 2 ^ e + 2 ^ e by omega, hf1, hf2, Bool.not_not]
  have hs0_lt : t_back < L := by
    dsimp only [t_back]; split <;> exact Nat.mod_lt _ hL
  have hrep0 : ∀ t, t < L → ((List.replicate L 0).getD t 0).testBit lane = false := by
    intro t ht; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left ht]; exact Nat.zero_testBit lane
  have hrep1 : ∀ t, t < L → ((List.replicate L all1).getD t 0).testBit lane = true := by
    intro t ht; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left ht]; exact hALL
  exact runLanes_sound hd' clocks' hL hALL hs0_lt loss'.white hab' hnc fuel 0 all1
    (List.replicate L 0) (initCol e n chunk all1)
    (List.replicate L all1) (List.replicate L 0) (List.replicate L 0)
    (List.replicate L 0) (List.replicate L 0)
    (by have := hab'.1; omega) (by simp) hlen_init (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun t _ => (loss'.white (t + L)).trans (loss'.white t).symm) hp1'
    (fun t ht => (hrep0 t ht).trans (loss'.white t).symm)
    hbit_init hALL
    ⟨hrep1 t_back hs0_lt, hrep0 t_back hs0_lt, hrep0 t_back hs0_lt, hrep0 t_back hs0_lt⟩
    (hrep0 t_back hs0_lt) (hc chunk hchunk)

def ChunksOK (e fuel n lo cnt : Nat) : Prop :=
  ∀ c, lo ≤ c → c < lo + cnt → check e fuel n c = true

theorem chunksOK_one {e fuel n c : Nat} (h : check e fuel n c = true) : ChunksOK e fuel n c 1 :=
  fun c' h1 h2 => by rw [show c' = c by omega]; exact h

theorem chunksOK_append {e fuel n lo a b : Nat} (h1 : ChunksOK e fuel n lo a)
    (h2 : ChunksOK e fuel n (lo + a) b) : ChunksOK e fuel n lo (a + b) := fun c hc1 hc2 => by
  rcases Nat.lt_or_ge c (lo + a) with h | h
  · exact h1 c hc1 h
  · exact h2 c h (by omega)

theorem catch_of_chunks (e fuel n : Nat) (hn : n ≤ 2 ^ e - 1)
    (h : ChunksOK e fuel n 0 (2 ^ (2 ^ e - 1 - n)))
    {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a b : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b) (s : Nat) :
    Catch d a b s :=
  catch_of_checks e fuel n hn (fun c hc => h c (Nat.zero_le _) (by omega)) hd clocks loss hab s

/-! ## 5. Unconditional closure for `0 ≤ e ≤ 4` (`65,814` anti-periodic drivers) & `e ≥ 5` reductions -/

theorem check_e0 : check 0 6 0 0 = true := by decide +kernel
theorem check_e1 : check 1 13 1 0 = true := by decide +kernel
theorem check_e2 : check 2 34 3 0 = true := by decide +kernel
theorem check_e3 : check 3 44 7 0 = true := by decide +kernel

theorem check_e4 : check 4 70 15 0 = true := by decide +kernel

/-- **Unconditional Single-Interval Doubling Capture for `e ≤ 4` (`L ≤ 32`):**
on every recurrent strip with `PrefixClocks`, every `FirstLoss d a e` with `e ≤ 4` catches every
tick `s : Nat` before the very next white wheel `b`. -/
theorem catch_of_firstLoss_le_four {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b : Nat} (he : e ≤ 4)
    (loss : FirstLoss d a e) (hab : NextWhite d a b) (s : Nat) :
    Catch d a b s := by
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact catch_of_chunks 0 6 0 (by decide) (chunksOK_one check_e0) hd clocks loss hab s
  · exact catch_of_chunks 1 13 1 (by decide) (chunksOK_one check_e1) hd clocks loss hab s
  · exact catch_of_chunks 2 34 3 (by decide) (chunksOK_one check_e2) hd clocks loss hab s
  · exact catch_of_chunks 3 44 7 (by decide) (chunksOK_one check_e3) hd clocks loss hab s
  · exact catch_of_chunks 4 70 15 (by decide) (chunksOK_one check_e4) hd clocks loss hab s

/-- Single-interval doubling hypothesis restricted to exponents `e ≥ e0`. -/
def DLFrom (e0 : Nat) : Prop :=
  ∀ (d : Nat → Column), Recurrence d → d 0 0 = true → PrefixClocks d →
    ∀ a e b, e0 ≤ e → FirstLoss d a e → NextWhite d a b → ∀ s, Catch d a b s

/-- Two-interval relaxed doubling hypothesis restricted to exponents `e ≥ e0`. -/
def DLMinusOneFrom (e0 : Nat) : Prop :=
  ∀ (d : Nat → Column), Recurrence d → d 0 0 = true → PrefixClocks d →
    ∀ a e b c, e0 ≤ e → FirstLoss d a e → NextWhite d a b → NextWhite d b c → ∀ s, Catch d a c s

/-- **Exact Single-Interval Equivalence (`DL ↔ DLFrom 5`):**
because all `e ≤ 4` (`L ≤ 32`) catch unconditionally in `[a, b]`, single-interval `DL` holds across
all exponents if and only if it holds for `e ≥ 5` (`L ≥ 64`). -/
theorem dl_iff_from_five : DL ↔ DLFrom 5 := by
  constructor
  · intro h d hd h0 clocks a e b _ loss hab s
    exact h d hd h0 clocks a e b loss hab s
  · intro h d hd h0 clocks a e b loss hab s
    by_cases he : 5 ≤ e
    · exact h d hd h0 clocks a e b he loss hab s
    · exact catch_of_firstLoss_le_four hd clocks (by omega) loss hab s

/-- **Exact Equivalence (`DLMinusOne ↔ DLMinusOneFrom 5`):**
because all `e ≤ 4` (`L ≤ 32`) catch unconditionally in `[a, b]`, `DLMinusOne` holds if and only
if two-interval capture holds for `e ≥ 5` (`L ≥ 64`). -/
theorem dlMinusOne_iff_from_five : DLMinusOne ↔ DLMinusOneFrom 5 := by
  constructor
  · intro h d hd h0 clocks a e b _c _ loss hab hbc s
    exact h d hd h0 clocks a e b _c loss hab hbc s
  · intro h d hd h0 clocks a e b c loss hab hbc s
    by_cases he : 5 ≤ e
    · exact h d hd h0 clocks a e b c he loss hab hbc s
    · have hc1 := catch_of_firstLoss_le_four hd clocks (by omega) loss hab s
      exact (catch_split (Nat.le_of_lt hab.1) (Nat.le_of_lt hbc.1) (hab.2.1 s)).mpr (Or.inl hc1)

theorem dlMinusOne_of_dlFrom_five (h : DLFrom 5) : DLMinusOne :=
  dlMinusOne_iff_from_five.mpr fun d hd h0 clocks a e b _c he loss hab hbc s =>
    (catch_split (Nat.le_of_lt hab.1) (Nat.le_of_lt hbc.1) (hab.2.1 s)).mpr
      (Or.inl (h d hd h0 clocks a e b he loss hab s))

theorem lInfinity_of_dlFrom_five (h : DLFrom 5) : LInfinity :=
  lInfinity_of_dlMinusOne (dlMinusOne_of_dlFrom_five h)

theorem everyK_of_dlFrom_five (h : DLFrom 5) :
    EveryK (fun k => settlingBound (widthFor (cap_of_unbounded_resets
      (lInfinity_of_dlFrom_five h)) k)) :=
  everyK_of_dlMinusOne (dlMinusOne_of_dlFrom_five h)

theorem every_k_line_of_dlFrom_five (h : DLFrom 5) (k : Nat) :
    ∃ age : Nat, ∀ (x : Int → Bool) (lo : Int), x lo = true → (∀ p, p < lo → x p = false) →
      ∀ t, age ≤ t → ∀ V : Int → Bool,
        (∀ p, Rule30Realization.evol V k p = Rule30Realization.evol x t p) →
          V (lo - t + k) = true ∧ ∀ p, p < lo - t + k → V p = false :=
  Rule30EveryKLine.every_k_line_of_dlMinusOne (dlMinusOne_of_dlFrom_five h) k

/-! ## 6. Packed `e = 5` (`L = 64`) Kogge-Stone soundness & unconditional closure for `e ≤ 5` -/

section E5Soundness

open Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5

private theorem testBit_eq_div_mod_two (x b : Nat) :
    x.testBit b = decide ((x / 2 ^ b) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (x / 2 ^ b) % 2 with
  | zero => decide
  | succ k =>
    have hk : k = 0 := by have := Nat.mod_lt (x / 2 ^ b) (by decide : 0 < 2); omega
    subst hk; decide

private theorem testBit_sub_two_pow_self {q b : Nat} (hle : 2 ^ b ≤ q) :
    (q - 2 ^ b).testBit b = !(q.testBit b) := by
  rw [testBit_eq_div_mod_two, testBit_eq_div_mod_two]
  have hdiv : q / 2 ^ b = (q - 2 ^ b) / 2 ^ b + 1 := by
    have h := Nat.add_div_right (q - 2 ^ b) (Nat.two_pow_pos b)
    rwa [Nat.sub_add_cancel hle] at h
  rw [hdiv]
  have hmod := Nat.mod_lt ((q - 2 ^ b) / 2 ^ b) (by decide : 0 < 2)
  rcases (by omega : (q - 2 ^ b) / 2 ^ b % 2 = 0 ∨ (q - 2 ^ b) / 2 ^ b % 2 = 1) with h0 | h1
  · have h1' : ((q - 2 ^ b) / 2 ^ b + 1) % 2 = 1 := by omega
    rw [h0, h1']; decide
  · have h0' : ((q - 2 ^ b) / 2 ^ b + 1) % 2 = 0 := by omega
    rw [h1, h0']; decide

private theorem add_two_pow_eq_lor_of_testBit_false : ∀ (b x : Nat),
    x.testBit b = false → x + 2 ^ b = x ||| 2 ^ b
  | 0, x, hx => by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_eq_div_mod_two] at hx
    have heven : x % 2 = 0 := by
      have := Nat.mod_lt x (by decide : 0 < 2)
      simp only [Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not] at hx
      omega
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      rw [testBit_eq_div_mod_two]
      simp only [Nat.pow_zero, Nat.div_one]
      have h1 : (x + 1) % 2 = 1 := by omega
      have hpow1 : (1 : Nat).testBit 0 = true := by decide
      rw [h1, hpow1, Bool.or_true]; decide
    | succ i =>
      rw [testBit_eq_div_mod_two, testBit_eq_div_mod_two]
      have h2 : (x + 1) / 2 ^ (i + 1) = x / 2 ^ (i + 1) := by
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      have hpow : (1 : Nat).testBit (i + 1) = false := by
        rw [Nat.testBit_lt_two_pow]; have := Nat.two_pow_pos i; rw [Nat.pow_succ]; omega
      rw [h2, hpow, Bool.or_false]
  | b + 1, x, hx => by
    have hx' : (x / 2).testBit b = false := by
      rw [← Nat.testBit_div_two] at hx; exact hx
    have ih := add_two_pow_eq_lor_of_testBit_false b (x / 2) hx'
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      rw [testBit_eq_div_mod_two, testBit_eq_div_mod_two]
      simp only [Nat.pow_zero, Nat.div_one]
      have hev : 2 ^ (b + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      have h1 : (x + 2 ^ (b + 1)) % 2 = x % 2 := by omega
      have hpow0 : (2 ^ (b + 1)).testBit 0 = false := by
        rw [testBit_eq_div_mod_two]; simp [hev]
      rw [h1, hpow0, Bool.or_false]
    | succ i =>
      have hdiv : (x + 2 ^ (b + 1)) / 2 = x / 2 + 2 ^ b := by
        rw [Nat.pow_succ, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      rw [← Nat.testBit_div_two, hdiv, ih, Nat.testBit_or, Nat.testBit_div_two]
      have hpow : (2 ^ (b + 1)).testBit (i + 1) = (2 ^ b).testBit i := by
        rw [Nat.testBit_two_pow, Nat.testBit_two_pow]
        exact decide_eq_decide.mpr ⟨by omega, by omega⟩
      rw [hpow]

private theorem testBit_sub_two_pow_ne {q b j : Nat} (hq : q.testBit b = true) (hne : j ≠ b) :
    (q - 2 ^ b).testBit j = q.testBit j := by
  have hle : 2 ^ b ≤ q := Classical.byContradiction fun hlt => by
    have := Nat.testBit_lt_two_pow (show q < 2 ^ b by omega)
    rw [hq] at this; exact Bool.noConfusion this
  have h0 : (q - 2 ^ b).testBit b = false := by
    rw [testBit_sub_two_pow_self hle, hq]; rfl
  have hlor := add_two_pow_eq_lor_of_testBit_false b (q - 2 ^ b) h0
  rw [Nat.sub_add_cancel hle] at hlor
  conv => rhs; rw [hlor]
  rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (Ne.symm hne), Bool.or_false]

private theorem patFastLoop_spec (s N : Nat) : ∀ (m acc : Nat), s + 1 + m ≤ N →
    (∀ q, acc.testBit q = true ↔
      q < 2 ^ N ∧ q.testBit s = true ∧ ∀ j, s + 1 ≤ j → j < s + 1 + m → q.testBit j = false) →
    ∀ q, (patFastLoop s m acc).testBit q = true ↔ q < 2 ^ N ∧ q.testBit s = true := by
  intro m
  induction m with
  | zero =>
    intro acc _ hacc q
    show acc.testBit q = true ↔ _
    rw [hacc q]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun _ hj1 hj2 => by omega⟩⟩
  | succ m ih =>
    intro acc hle hacc q
    let b := s + (1 + m)
    have hb_eq : b = s + 1 + m := by omega
    have hb_lt : b < N := by omega
    show (patFastLoop s m (acc ||| (acc <<< 2 ^ b))).testBit q = true ↔ _
    refine ih (acc ||| (acc <<< 2 ^ b)) (by omega) ?_ q
    intro r
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
    cases hrb : r.testBit b
    · have hsh : (decide (2 ^ b ≤ r) && acc.testBit (r - 2 ^ b)) = false := by
        by_cases hge : 2 ^ b ≤ r
        · rw [decide_eq_true hge, Bool.true_and]
          cases ha : acc.testBit (r - 2 ^ b)
          · rfl
          · exfalso
            have h1 := ((hacc (r - 2 ^ b)).mp ha).2.2 b (by omega) (by omega)
            rw [testBit_sub_two_pow_self hge, hrb] at h1
            exact Bool.noConfusion h1
        · simp [hge]
      rw [hsh, Bool.false_eq_true, or_false, hacc r]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun j hj1 hj2 => h3 j hj1 (by omega)⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun j hj1 hj2 => ?_⟩
        by_cases hjb : j = b
        · subst hjb; exact hrb
        · exact h3 j hj1 (by omega)
    · have hge : 2 ^ b ≤ r := Classical.byContradiction fun hlt => by
        have := Nat.testBit_lt_two_pow (show r < 2 ^ b by omega)
        rw [hrb] at this; exact Bool.noConfusion this
      have hunsh : acc.testBit r = false := by
        cases ha : acc.testBit r
        · rfl
        · exfalso
          have h1 := ((hacc r).mp ha).2.2 b (by omega) (by omega)
          rw [hrb] at h1; exact Bool.noConfusion h1
      rw [hunsh, Bool.false_eq_true, false_or, decide_eq_true hge, Bool.true_and, hacc (r - 2 ^ b)]
      have hsub_ne : ∀ j, j ≠ b → (r - 2 ^ b).testBit j = r.testBit j :=
        fun j hne => testBit_sub_two_pow_ne hrb hne
      have hlt_iff : r - 2 ^ b < 2 ^ N ↔ r < 2 ^ N := by
        constructor
        · intro hlt
          refine Nat.lt_pow_two_of_testBit r fun j hj => ?_
          rw [← hsub_ne j (by omega)]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hj))
        · intro hlt; exact Nat.lt_of_le_of_lt (Nat.sub_le r (2 ^ b)) hlt
      rw [hlt_iff, hsub_ne s (by omega)]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun j hj1 hj2 => by rw [← hsub_ne j (by omega)]; exact h3 j hj1 (by omega)⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun j hj1 hj2 => ?_⟩
        by_cases hjb : j = b
        · subst hjb; rw [testBit_sub_two_pow_self hge, hrb]; rfl
        · rw [hsub_ne j hjb]; exact h3 j hj1 (by omega)

theorem patFast_testBit (n s q : Nat) (hs : s < n) :
    (patFast n s).testBit q = (decide (q < 2 ^ n) && q.testBit s) := by
  have hiff : (patFast n s).testBit q = true ↔ q < 2 ^ n ∧ q.testBit s = true := by
    unfold patFast
    refine patFastLoop_spec s n (n - 1 - s) _ (by omega) ?_ q
    intro r
    change ((2 ^ 2 ^ s - 1) <<< 2 ^ s).testBit r = true ↔ _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
    have h2 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
    constructor
    · rintro ⟨hge, hsub⟩
      have hr : r < 2 ^ (s + 1) := by omega
      have hrN : r < 2 ^ n := Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
      have hrs : r.testBit s = true := by
        rw [Rule30ZeroBoundaryLanes.testBit_low_block s r hr]; simp [hge]
      refine ⟨hrN, hrs, fun j hj1 _ => ?_⟩
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hj1))
    · rintro ⟨hrN, hrs, hzero⟩
      have hr_lt : r < 2 ^ (s + 1) := by
        refine Nat.lt_pow_two_of_testBit r fun j hj => ?_
        by_cases hjn : j < n
        · exact hzero j hj (by omega)
        · exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hrN (Nat.pow_le_pow_right (by decide) (by omega)))
      have hge : 2 ^ s ≤ r := Classical.byContradiction fun hlt => by
        have := Nat.testBit_lt_two_pow (show r < 2 ^ s by omega)
        rw [hrs] at this; exact Bool.noConfusion this
      exact ⟨hge, by omega⟩
  cases hb : (patFast n s).testBit q
  · symm; rw [Bool.eq_false_iff]; intro h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Bool.noConfusion (hb.symm.trans (hiff.mpr h))
  · symm; rw [Bool.and_eq_true, decide_eq_true_eq]; exact hiff.mp hb

theorem patFast_lt (n s : Nat) (hs : s < n) : patFast n s < 2 ^ (2 ^ n) :=
  Nat.lt_pow_two_of_testBit _ fun q hq => by
    rw [patFast_testBit n s q hs, decide_eq_false (by omega), Bool.false_and]

theorem rotL_lt (W d x : Nat) (hx : x < 2 ^ (64 * W)) :
    rotL W (2 ^ (64 * W) - 1) d x < 2 ^ (64 * W) := by
  refine Nat.lt_pow_two_of_testBit _ fun k hk => ?_
  unfold rotL
  change (((x <<< (d * W)) &&& (2 ^ (64 * W) - 1)) ||| (x >>> ((64 - d) * W))).testBit k = false
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    decide_eq_false (by omega), Bool.and_false, Bool.false_or]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_trans hk (Nat.le_add_left k _))))

theorem rotL_testBit (W d x t lane : Nat) (hd : d ≤ 64) (hx : x < 2 ^ (64 * W))
    (ht : t < 64) (hlane : lane < W) :
    (rotL W (2 ^ (64 * W) - 1) d x).testBit (t * W + lane) =
      x.testBit (((t + 64 - d) % 64) * W + lane) := by
  unfold rotL
  change (((x <<< (d * W)) &&& (2 ^ (64 * W) - 1)) ||| (x >>> ((64 - d) * W))).testBit (t * W + lane) = _
  have hklt : t * W + lane < 64 * W := by
    have : (t + 1) * W ≤ 64 * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at this; omega
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hklt,
    Bool.and_true, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases htd : d ≤ t
  · have hge : d * W ≤ t * W + lane := by
      have := Nat.mul_le_mul_right W htd; omega
    have hhi : 64 * W ≤ (64 - d) * W + (t * W + lane) := by
      have : 64 * W = (64 - d) * W + d * W := by rw [← Nat.add_mul, Nat.sub_add_cancel hd]
      omega
    have hright : x.testBit ((64 - d) * W + (t * W + lane)) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hhi))
    have hsub : t * W + lane - d * W = (t - d) * W + lane := by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_right W htd; omega
    have hmod : (t + 64 - d) % 64 = t - d := by omega
    rw [decide_eq_true hge, Bool.true_and, hright, Bool.or_false, hsub, hmod]
  · have hlt : t * W + lane < d * W := by
      have : (t + 1) * W ≤ d * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.succ_mul] at this; omega
    have hadd : (64 - d) * W + (t * W + lane) = (t + 64 - d) * W + lane := by
      have : (64 - d) * W + t * W = (64 - d + t) * W := (Nat.add_mul (64 - d) t W).symm
      rw [show t + 64 - d = 64 - d + t by omega]; omega
    have hmod : (t + 64 - d) % 64 = t + 64 - d := Nat.mod_eq_of_lt (by omega)
    rw [decide_eq_false (by omega), Bool.false_and, Bool.false_or, hadd, hmod]

private theorem halfAnd_testBit_false (W m x t lane : Nat) (_hm : 0 < m) (ht : t < 2 * m)
    (hx : x.testBit (t * W + lane) = false) :
    (x &&& (x >>> (m * W))).testBit ((t % m) * W + lane) = false := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases htm : t < m
  · rw [Nat.mod_eq_of_lt htm, hx, Bool.false_and]
  · have hmod : t % m = t - m := by
      have : t = (t - m) + m := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hadd : m * W + ((t - m) * W + lane) = t * W + lane := by
      have : m * W + (t - m) * W = (m + (t - m)) * W := (Nat.add_mul m (t - m) W).symm
      rw [show m + (t - m) = t by omega] at this; omega
    rw [hadd, hx, Bool.and_false]

theorem andAll64_testBit_false (W x t0 lane : Nat) (ht0 : t0 < 64)
    (hx : x.testBit (t0 * W + lane) = false) :
    (andAll64 W x).testBit lane = false := by
  unfold andAll64
  have h1 := halfAnd_testBit_false W 32 x t0 lane (by decide) (by omega) hx
  have h2 := halfAnd_testBit_false W 16 _ (t0 % 32) lane (by decide) (by omega) h1
  have h3 := halfAnd_testBit_false W 8 _ (t0 % 32 % 16) lane (by decide) (by omega) h2
  have h4 := halfAnd_testBit_false W 4 _ (t0 % 32 % 16 % 8) lane (by decide) (by omega) h3
  have h5 := halfAnd_testBit_false W 2 _ (t0 % 32 % 16 % 8 % 4) lane (by decide) (by omega) h4
  have h6 := halfAnd_testBit_false W 1 _ (t0 % 32 % 16 % 8 % 4 % 2) lane (by decide) (by omega) h5
  rw [Nat.one_mul, Nat.mod_one, Nat.zero_mul, Nat.zero_add] at h6
  exact h6

/-- One-tick affine Rule 30 column step on `Bool`. -/
private def stepAff (d2 d1 : Nat → Bool) (u : Nat) (x : Bool) : Bool :=
  xor (d2 u) (d1 u || x)

/-- `k`-tick iterated Rule 30 column step starting from tick `u`. -/
private def evalK (d2 d1 : Nat → Bool) : Nat → Nat → Bool → Bool
  | 0, _, x => x
  | k + 1, u, x => stepAff d2 d1 (u + k) (evalK d2 d1 k u x)

private theorem evalK_add (d2 d1 : Nat → Bool) : ∀ a b u x,
    evalK d2 d1 (a + b) u x = evalK d2 d1 b (u + a) (evalK d2 d1 a u x)
  | a, 0, u, x => rfl
  | a, b + 1, u, x => by
    show stepAff d2 d1 (u + (a + b)) (evalK d2 d1 (a + b) u x) =
      stepAff d2 d1 (u + a + b) (evalK d2 d1 b (u + a) (evalK d2 d1 a u x))
    rw [evalK_add d2 d1 a b u x, Nat.add_assoc]

private theorem evalK_mod64 (d2 d1 : Nat → Bool)
    (hp2 : PeriodFrom d2 0 64) (hp1 : PeriodFrom d1 0 64) :
    ∀ k u v x, u % 64 = v % 64 → evalK d2 d1 k u x = evalK d2 d1 k v x := by
  have hper : ∀ (f : Nat → Bool), PeriodFrom f 0 64 → ∀ a b, a % 64 = b % 64 → f a = f b := by
    intro f hpf a b hab
    have ha := period_mul_add f hpf (a / 64) (a % 64)
    have hb := period_mul_add f hpf (b / 64) (b % 64)
    rw [show a % 64 + a / 64 * 64 = a by rw [Nat.mul_comm]; exact Nat.mod_add_div a 64] at ha
    rw [show b % 64 + b / 64 * 64 = b by rw [Nat.mul_comm]; exact Nat.mod_add_div b 64] at hb
    rw [ha, hb, hab]
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro u v x huv
    show stepAff d2 d1 (u + k) (evalK d2 d1 k u x) = stepAff d2 d1 (v + k) (evalK d2 d1 k v x)
    have hmod : (u + k) % 64 = (v + k) % 64 := by omega
    rw [ih u v x huv]
    unfold stepAff
    rw [hper d2 hp2 (u + k) (v + k) hmod, hper d1 hp1 (u + k) (v + k) hmod]

private theorem evalK_recurrence {d : Nat → Column} (hd : Recurrence d) (i : Nat) :
    ∀ k u, evalK (d i) (d (i + 1)) k u (d (i + 2) u) = d (i + 2) (u + k)
  | 0, u => rfl
  | k + 1, u => by
    show stepAff (d i) (d (i + 1)) (u + k) (evalK (d i) (d (i + 1)) k u (d (i + 2) u)) =
      d (i + 2) (u + (k + 1))
    rw [evalK_recurrence hd i k u, show u + (k + 1) = (u + k) + 1 by omega]
    exact (hd.2.2 i (u + k)).symm

private theorem aff_compose_step (W lane k P G : Nat) (d2 d1 : Nat → Bool)
    (hlane : lane < W) (hk : 2 * k ≤ 64)
    (hP_lt : P < 2 ^ (64 * W)) (hG_lt : G < 2 ^ (64 * W))
    (hp2 : PeriodFrom d2 0 64) (hp1 : PeriodFrom d1 0 64)
    (hP_spec : ∀ t, t < 64 →
      (P.testBit (t * W + lane) = true ↔ ∀ j, j < k → d1 (t + (64 - k) + j) = false))
    (hG_spec : ∀ t x, t < 64 →
      xor (P.testBit (t * W + lane) && x) (G.testBit (t * W + lane)) =
        evalK d2 d1 k (t + (64 - k)) x) :
    let all64 := 2 ^ (64 * W) - 1
    let Pr := rotL W all64 k P
    let Gr := rotL W all64 k G
    let G' := (P &&& Gr) ^^^ G
    let P' := P &&& Pr
    P' < 2 ^ (64 * W) ∧ G' < 2 ^ (64 * W) ∧
    (∀ t, t < 64 →
      (P'.testBit (t * W + lane) = true ↔ ∀ j, j < 2 * k → d1 (t + (64 - 2 * k) + j) = false)) ∧
    (∀ t x, t < 64 →
      xor (P'.testBit (t * W + lane) && x) (G'.testBit (t * W + lane)) =
        evalK d2 d1 (2 * k) (t + (64 - 2 * k)) x) := by
  intro all64 Pr Gr G' P'
  have hP'_lt : P' < 2 ^ (64 * W) := Nat.lt_pow_two_of_testBit _ fun b hb => by
    rw [Nat.testBit_and,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hP_lt (Nat.pow_le_pow_right (by decide) hb)),
      Bool.false_and]
  have hG'_lt : G' < 2 ^ (64 * W) := Nat.lt_pow_two_of_testBit _ fun b hb => by
    rw [Nat.testBit_xor, Nat.testBit_and,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hP_lt (Nat.pow_le_pow_right (by decide) hb)),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hG_lt (Nat.pow_le_pow_right (by decide) hb)),
      Bool.false_and, Bool.xor_false]
  have hd1_mod : ∀ a b, a % 64 = b % 64 → d1 a = d1 b := by
    intro a b hab
    have ha := period_mul_add d1 hp1 (a / 64) (a % 64)
    have hb := period_mul_add d1 hp1 (b / 64) (b % 64)
    rw [show a % 64 + a / 64 * 64 = a by rw [Nat.mul_comm]; exact Nat.mod_add_div a 64] at ha
    rw [show b % 64 + b / 64 * 64 = b by rw [Nat.mul_comm]; exact Nat.mod_add_div b 64] at hb
    rw [ha, hb, hab]
  refine ⟨hP'_lt, hG'_lt, ?_, ?_⟩
  · intro t ht
    let t' := (t + 64 - k) % 64
    have ht' : t' < 64 := Nat.mod_lt _ (by decide)
    have hPr_b : Pr.testBit (t * W + lane) = P.testBit (t' * W + lane) :=
      rotL_testBit W k P t lane (by omega) hP_lt ht hlane
    rw [Nat.testBit_and, Bool.and_eq_true, hPr_b, hP_spec t ht, hP_spec t' ht']
    constructor
    · rintro ⟨hhi, hlo⟩ j hj
      by_cases hjk : j < k
      · have hmod : (t + (64 - 2 * k) + j) % 64 = (t' + (64 - k) + j) % 64 := by omega
        rw [hd1_mod _ _ hmod]; exact hlo j hjk
      · have hsub : t + (64 - 2 * k) + j = t + (64 - k) + (j - k) := by omega
        rw [hsub]; exact hhi (j - k) (by omega)
    · intro hall
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have hsub : t + (64 - k) + j = t + (64 - 2 * k) + (k + j) := by omega
        rw [hsub]; exact hall (k + j) (by omega)
      · have hmod : (t' + (64 - k) + j) % 64 = (t + (64 - 2 * k) + j) % 64 := by omega
        rw [hd1_mod _ _ hmod]; exact hall j (by omega)
  · intro t x ht
    let t' := (t + 64 - k) % 64
    have ht' : t' < 64 := Nat.mod_lt _ (by decide)
    have hPr_b : Pr.testBit (t * W + lane) = P.testBit (t' * W + lane) :=
      rotL_testBit W k P t lane (by omega) hP_lt ht hlane
    have hGr_b : Gr.testBit (t * W + lane) = G.testBit (t' * W + lane) :=
      rotL_testBit W k G t lane (by omega) hG_lt ht hlane
    have haff : ∀ pA gA pB gB x : Bool,
        xor ((pA && pB) && x) (xor (pA && gB) gA) = xor (pA && xor (pB && x) gB) gA := by
      intro pA gA pB gB x; cases pA <;> cases gA <;> cases pB <;> cases gB <;> cases x <;> decide
    have hstep : xor (P'.testBit (t * W + lane) && x) (G'.testBit (t * W + lane)) =
        xor (P.testBit (t * W + lane) && xor (P.testBit (t' * W + lane) && x) (G.testBit (t' * W + lane)))
          (G.testBit (t * W + lane)) := by
      simp only [P', G', Nat.testBit_and, Nat.testBit_xor, hPr_b, hGr_b]
      exact haff _ _ _ _ _
    rw [hstep, hG_spec t' x ht', hG_spec t _ ht]
    have hmod : (t' + (64 - k)) % 64 = (t + (64 - 2 * k)) % 64 := by omega
    rw [evalK_mod64 d2 d1 hp2 hp1 k _ _ x hmod]
    have hadd := evalK_add d2 d1 k k (t + (64 - 2 * k)) x
    rw [show k + k = 2 * k by omega, show t + (64 - 2 * k) + k = t + (64 - k) by omega] at hadd
    exact hadd.symm

theorem nextCol64_spec {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {W i lane p2 p1 : Nat} (hlane : lane < W)
    (hp2_lt : p2 < 2 ^ (64 * W)) (hp1_lt : p1 < 2 ^ (64 * W))
    (hper0 : PeriodFrom (d i) 0 64) (hper1 : PeriodFrom (d (i + 1)) 0 64)
    (hcol2 : ∀ t, t < 64 → p2.testBit (t * W + lane) = d i t)
    (hcol1 : ∀ t, t < 64 → p1.testBit (t * W + lane) = d (i + 1) t) :
    let all64 := 2 ^ (64 * W) - 1
    let nxt := nextCol64 W all64 p2 p1
    nxt.2 < 2 ^ (64 * W) ∧
    (nxt.1.testBit lane = false →
      (∃ u, u < 64 ∧ d (i + 1) u = true) ∧
      PeriodFrom (d (i + 2)) 0 64 ∧
      ∀ t, t < 64 → nxt.2.testBit (t * W + lane) = d (i + 2) t) := by
  intro all64 nxt
  have hx0_lt : all64 ^^^ p1 < 2 ^ (64 * W) := Nat.lt_pow_two_of_testBit _ fun b hb => by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp1_lt (Nat.pow_le_pow_right (by decide) hb))]; rfl
  have hg0_pre_lt : p2 ^^^ p1 < 2 ^ (64 * W) := Nat.lt_pow_two_of_testBit _ fun b hb => by
    rw [Nat.testBit_xor,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp2_lt (Nat.pow_le_pow_right (by decide) hb)),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp1_lt (Nat.pow_le_pow_right (by decide) hb))]; rfl
  let p0 := rotL W all64 1 (all64 ^^^ p1)
  let g0 := rotL W all64 1 (p2 ^^^ p1)
  have hp0_lt : p0 < 2 ^ (64 * W) := rotL_lt W 1 _ hx0_lt
  have hg0_lt : g0 < 2 ^ (64 * W) := rotL_lt W 1 _ hg0_pre_lt
  have hd_mod : ∀ (f : Nat → Bool), PeriodFrom f 0 64 → ∀ u, f (u % 64) = f u := by
    intro f hpf u
    have hu := period_mul_add f hpf (u / 64) (u % 64)
    rw [show u % 64 + u / 64 * 64 = u by rw [Nat.mul_comm]; exact Nat.mod_add_div u 64] at hu
    exact hu.symm
  have hp0_spec : ∀ t, t < 64 →
      (p0.testBit (t * W + lane) = true ↔ ∀ j, j < 1 → d (i + 1) (t + (64 - 1) + j) = false) := by
    intro t ht
    rw [rotL_testBit W 1 _ t lane (by decide) hx0_lt ht hlane]
    let t' := (t + 64 - 1) % 64
    have ht' : t' < 64 := Nat.mod_lt _ (by decide)
    have hklt : t' * W + lane < 64 * W := by
      have : (t' + 1) * W ≤ 64 * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.succ_mul] at this; omega
    change (all64 ^^^ p1).testBit (t' * W + lane) = true ↔ _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hklt, hcol1 t' ht',
      show t' = (t + 63) % 64 by dsimp only [t']; omega, hd_mod _ hper1 (t + 63)]
    cases hd1 : d (i + 1) (t + 63)
    · constructor
      · intro _ j hj
        have hj0 : j = 0 := by omega
        rw [hj0, Nat.add_zero]
        exact hd1
      · intro _; rfl
    · constructor
      · intro h; exact Bool.noConfusion h
      · intro h; have := h 0 (by decide); rw [Nat.add_zero, hd1] at this; exact Bool.noConfusion this
  have hg0_spec : ∀ t x, t < 64 →
      xor (p0.testBit (t * W + lane) && x) (g0.testBit (t * W + lane)) =
        evalK (d i) (d (i + 1)) 1 (t + (64 - 1)) x := by
    intro t x ht
    rw [rotL_testBit W 1 _ t lane (by decide) hx0_lt ht hlane,
      rotL_testBit W 1 _ t lane (by decide) hg0_pre_lt ht hlane]
    let t' := (t + 64 - 1) % 64
    have ht' : t' < 64 := Nat.mod_lt _ (by decide)
    have hklt : t' * W + lane < 64 * W := by
      have : (t' + 1) * W ≤ 64 * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.succ_mul] at this; omega
    change xor ((all64 ^^^ p1).testBit (t' * W + lane) && x) ((p2 ^^^ p1).testBit (t' * W + lane)) = _
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hklt,
      hcol2 t' ht', hcol1 t' ht', show t' = (t + 63) % 64 by dsimp only [t']; omega,
      hd_mod _ hper0 (t + 63), hd_mod _ hper1 (t + 63)]
    show xor (xor true (d (i + 1) (t + 63)) && x) (xor (d i (t + 63)) (d (i + 1) (t + 63))) =
      xor (d i (t + 63)) (d (i + 1) (t + 63) || x)
    cases d i (t + 63) <;> cases d (i + 1) (t + 63) <;> cases x <;> decide
  let g1 := (p0 &&& rotL W all64 1 g0) ^^^ g0
  let p1' := p0 &&& rotL W all64 1 p0
  obtain ⟨hp1_lt', hg1_lt', hp1_spec, hg1_spec⟩ :=
    aff_compose_step W lane 1 p0 g0 (d i) (d (i + 1)) hlane (by decide) hp0_lt hg0_lt hper0 hper1 hp0_spec hg0_spec
  let g2 := (p1' &&& rotL W all64 2 g1) ^^^ g1
  let p2' := p1' &&& rotL W all64 2 p1'
  obtain ⟨hp2_lt', hg2_lt', hp2_spec, hg2_spec⟩ :=
    aff_compose_step W lane 2 p1' g1 (d i) (d (i + 1)) hlane (by decide) hp1_lt' hg1_lt' hper0 hper1 hp1_spec hg1_spec
  let g4 := (p2' &&& rotL W all64 4 g2) ^^^ g2
  let p4' := p2' &&& rotL W all64 4 p2'
  obtain ⟨hp4_lt', hg4_lt', hp4_spec, hg4_spec⟩ :=
    aff_compose_step W lane 4 p2' g2 (d i) (d (i + 1)) hlane (by decide) hp2_lt' hg2_lt' hper0 hper1 hp2_spec hg2_spec
  let g8 := (p4' &&& rotL W all64 8 g4) ^^^ g4
  let p8' := p4' &&& rotL W all64 8 p4'
  obtain ⟨hp8_lt', hg8_lt', hp8_spec, hg8_spec⟩ :=
    aff_compose_step W lane 8 p4' g4 (d i) (d (i + 1)) hlane (by decide) hp4_lt' hg4_lt' hper0 hper1 hp4_spec hg4_spec
  let g16 := (p8' &&& rotL W all64 16 g8) ^^^ g8
  let p16' := p8' &&& rotL W all64 16 p8'
  obtain ⟨hp16_lt', hg16_lt', hp16_spec, hg16_spec⟩ :=
    aff_compose_step W lane 16 p8' g8 (d i) (d (i + 1)) hlane (by decide) hp8_lt' hg8_lt' hper0 hper1 hp8_spec hg8_spec
  let g32 := (p16' &&& rotL W all64 32 g16) ^^^ g16
  let p32' := p16' &&& rotL W all64 32 p16'
  obtain ⟨_, hg32_lt', hp32_spec, hg32_spec⟩ :=
    aff_compose_step W lane 32 p16' g16 (d i) (d (i + 1)) hlane (by decide) hp16_lt' hg16_lt' hper0 hper1 hp16_spec hg16_spec
  have hnxt_eq : nxt = (p32', g32) := rfl
  rw [hnxt_eq]
  refine ⟨hg32_lt', fun hp32_false => ?_⟩
  have hex : ∃ u, u < 64 ∧ d (i + 1) u = true := by
    refine Classical.byContradiction fun hne => ?_
    have hall0 : ∀ j, j < 64 → d (i + 1) (0 + (64 - 64) + j) = false := by
      intro j hj
      rw [show 0 + (64 - 64) + j = j by omega]
      cases hb : d (i + 1) j
      · rfl
      · exact absurd ⟨j, hj, hb⟩ hne
    have htrue := (hp32_spec 0 (by decide)).mpr hall0
    simp only [Nat.zero_mul, Nat.zero_add] at htrue
    exact Bool.noConfusion (hp32_false.symm.trans htrue)
  obtain ⟨u0, hu0, hdu0⟩ := hex
  have hnw : ¬ White d (i + 1) := fun hw => Bool.noConfusion ((hw u0).symm.trans hdu0)
  have hper2 : PeriodFrom (d (i + 2)) 0 64 := period_next_of_nonwhite hd clocks hper0 hper1 hnw
  refine ⟨⟨u0, hu0, hdu0⟩, hper2, fun t ht => ?_⟩
  have hp32_t : p32'.testBit (t * W + lane) = false := by
    cases hb : p32'.testBit (t * W + lane)
    · rfl
    · exfalso
      have hall := (hp32_spec t ht).mp hb
      let j := (u0 + 64 - t) % 64
      have hj : j < 64 := Nat.mod_lt _ (by decide)
      have h0 := hall j hj
      have hmod : (t + (64 - 64) + j) % 64 = u0 % 64 := by omega
      have heq : d (i + 1) (t + (64 - 64) + j) = d (i + 1) u0 := by
        rw [← hd_mod _ hper1 (t + (64 - 64) + j), ← hd_mod _ hper1 u0, hmod]
      rw [heq, hdu0] at h0; exact Bool.noConfusion h0
  have hgx := hg32_spec t (d (i + 2) t) ht
  change xor (p32'.testBit (t * W + lane) && d (i + 2) t) (g32.testBit (t * W + lane)) =
    evalK (d i) (d (i + 1)) 64 (t + (64 - 64)) (d (i + 2) t) at hgx
  rw [hp32_t, Bool.false_and, Bool.false_xor, show t + (64 - 64) = t by omega,
    evalK_recurrence hd i 64 t, hper2 t (Nat.zero_le _)] at hgx
  exact hgx

private theorem runPacked_zero (W all1 all64 p2 p1 z0 m1 m2 m0 caught : Nat) :
    runPacked W all1 all64 0 p2 p1 z0 m1 m2 m0 caught = false := rfl

private theorem runPacked_succ (W all1 all64 fuel p2 p1 z0 m1 m2 m0 caught : Nat) :
    runPacked W all1 all64 (fuel + 1) p2 p1 z0 m1 m2 m0 caught =
      let nz := all64 ^^^ p1
      let caught' := caught ||| (m1 &&& nz)
      let allCaught := all1 &&& andAll64 W caught'
      Bool.rec
        (let rem := all1 ^^^ allCaught
         let nxt := nextCol64 W all64 p2 p1
         Bool.rec
           false
           (let m1' := (z0 ||| m0) &&& p1
            let m2' := m1 &&& p1
            let m0' := m2 &&& p1
            runPacked W all1 all64 fuel p1 nxt.2 nz m1' m2' m0' caught')
           (Nat.beq (rem &&& nxt.1) 0))
        true
        (Nat.beq allCaught all1) := rfl

theorem runPacked_sound {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a b W lane s0 : Nat} (hlane : lane < W) (hs0 : s0 < 64)
    (hwa : White d a) (hab : NextWhite d a b) (hnc : ¬ Catch d a b s0) :
    let all1 := 2 ^ W - 1
    let all64 := 2 ^ (64 * W) - 1
    let idx := s0 * W + lane
    ∀ fuel k p2 p1 z0 m1 m2 m0 caught,
      a + k + 1 ≤ b →
      p2 < 2 ^ (64 * W) → p1 < 2 ^ (64 * W) →
      PeriodFrom (d (a + k)) 0 64 → PeriodFrom (d (a + k + 1)) 0 64 →
      (∀ t, t < 64 → p2.testBit (t * W + lane) = d (a + k) t) →
      (∀ t, t < 64 → p1.testBit (t * W + lane) = d (a + k + 1) t) →
      (let r := trailingOnes (fun i => d i s0) a k
       z0.testBit idx = decide (r = 0) ∧
       m1.testBit idx = decide (r % 3 = 1) ∧
       m2.testBit idx = decide (r % 3 = 2) ∧
       m0.testBit idx = decide (0 < r ∧ r % 3 = 0)) →
      caught.testBit idx = false →
      runPacked W all1 all64 fuel p2 p1 z0 m1 m2 m0 caught = true → False := by
  intro all1 all64 idx fuel
  have hALL1 : all1.testBit lane = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlane
  have hidx_lt : idx < 64 * W := by
    have : (s0 + 1) * W ≤ 64 * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at this; omega
  have hALL64 : all64.testBit idx = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hidx_lt
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
    rw [runPacked_zero] at hrun; exact Bool.noConfusion hrun
  | succ fuel ih =>
    intro k p2 p1 z0 m1 m2 m0 caught hkb hp2_lt hp1_lt hper0 hper1 hcol2 hcol1
      ⟨hz0b, hm1b, hm2b, hm0b⟩ hcf hrun
    rw [runPacked_succ] at hrun
    dsimp only at hrun
    let rk := trailingOnes (fun i => d i s0) a k
    have hp1_s0 : p1.testBit idx = d (a + k + 1) s0 := hcol1 s0 hs0
    let nz := all64 ^^^ p1
    have hnz_b : nz.testBit idx = xor true (d (a + k + 1) s0) := by
      simp only [nz, Nat.testBit_xor, hALL64, hp1_s0]
    let caught' := caught ||| (m1 &&& nz)
    have hcf' : caught'.testBit idx = false := by
      simp only [caught', Nat.testBit_or, Nat.testBit_and, hcf, hm1b, hnz_b, Bool.false_or]
      cases hbit : d (a + k + 1) s0
      · simp only [Bool.xor_false, Bool.and_true]
        by_cases hmod : rk % 3 = 1
        · obtain ⟨hrk_le, hleft, hmid⟩ := trailingOnes_spec (fun i => d i s0) a (hwa s0) k
          exfalso; apply hnc
          refine ⟨a + k - rk, rk, by omega, by omega, hmod, hleft, hmid, ?_⟩
          simpa [show a + k - rk + 1 + rk = a + k + 1 by omega] using hbit
        · exact decide_eq_false hmod
      · simp
    let allCaught := all1 &&& andAll64 W caught'
    have hac_false : allCaught.testBit lane = false := by
      rw [Nat.testBit_and, andAll64_testBit_false W caught' s0 lane hs0 hcf', Bool.and_false]
    have hneq_all : Nat.beq allCaught all1 = false := by
      cases hq : Nat.beq allCaught all1
      · rfl
      · rw [Nat.beq_eq] at hq
        rw [hq, hALL1] at hac_false; exact Bool.noConfusion hac_false
    rw [hneq_all] at hrun
    dsimp only at hrun
    let rem := all1 ^^^ allCaught
    let nxt := nextCol64 W all64 p2 p1
    cases hzero : Nat.beq (rem &&& nxt.1) 0
    · rw [hzero] at hrun; exact Bool.noConfusion hrun
    · rw [hzero] at hrun; dsimp only at hrun
      rw [Nat.beq_eq] at hzero
      have hrem_lane : rem.testBit lane = true := by
        simp only [rem, Nat.testBit_xor, hALL1, hac_false]; rfl
      have hnxt1_false : nxt.1.testBit lane = false := by
        have hbit0 : (rem &&& nxt.1).testBit lane = false := by rw [hzero]; exact Nat.zero_testBit lane
        rw [Nat.testBit_and, hrem_lane, Bool.true_and] at hbit0
        exact hbit0
      obtain ⟨hnxt2_lt, hspec⟩ :=
        nextCol64_spec hd clocks hlane hp2_lt hp1_lt hper0 hper1 hcol2 hcol1
      obtain ⟨⟨u0, _, hdu0⟩, hper2, hnxt2_col⟩ := hspec hnxt1_false
      have hnw1 : ¬ White d (a + k + 1) := fun hw => Bool.noConfusion ((hw u0).symm.trans hdu0)
      have hkb' : a + (k + 1) + 1 ≤ b := by
        by_cases heq : a + k + 1 = b
        · exfalso; apply hnw1; rw [heq]; exact hab.2.1
        · omega
      refine ih (k + 1) p1 nxt.2 nz ((z0 ||| m0) &&& p1) (m1 &&& p1) (m2 &&& p1) caught'
        hkb' hp1_lt hnxt2_lt hper1 hper2 hcol1
        (fun t ht => by simpa [show a + k + 2 = a + (k + 1) + 1 by omega] using hnxt2_col t ht)
        ?_ hcf' hrun
      dsimp only
      have htr1 : trailingOnes (fun i => d i s0) a (k + 1) =
          if d (a + k + 1) s0 then rk + 1 else 0 := rfl
      rw [htr1]
      simp only [Nat.testBit_and, Nat.testBit_or, hnz_b, hp1_s0, hz0b, hm1b, hm2b, hm0b]
      by_cases hbit : d (a + k + 1) s0 = true
      · rw [hbit]
        simp only [↓reduceIte, Bool.xor_true, Bool.and_true]
        refine ⟨rfl, ?_, ?_, ?_⟩
        · change (decide (rk = 0) || decide (0 < rk ∧ rk % 3 = 0)) = decide ((rk + 1) % 3 = 1)
          rw [← Bool.decide_or]
          exact decide_eq_decide.mpr ⟨by omega, by omega⟩
        · change decide (rk % 3 = 1) = decide ((rk + 1) % 3 = 2)
          exact decide_eq_decide.mpr ⟨by omega, by omega⟩
        · change decide (rk % 3 = 2) = decide (0 < rk + 1 ∧ (rk + 1) % 3 = 0)
          exact decide_eq_decide.mpr ⟨by omega, by omega⟩
      · rw [Bool.not_eq_true] at hbit; rw [hbit]; simp

private theorem buildFree14_zero (W acc : Nat) : buildFree14 W 0 acc = acc := rfl
private theorem buildFree14_succ (W m acc : Nat) :
    buildFree14 W (m + 1) acc = buildFree14 W m (acc ||| (patFast 14 m <<< ((17 + m) * W))) := rfl

private theorem buildFree14_spec (W : Nat) (hW : W = 2 ^ 14) : ∀ (m acc : Nat), m ≤ 14 →
    acc < 2 ^ (32 * W) →
    buildFree14 W m acc < 2 ^ (32 * W) ∧
    ∀ t lane, t < 32 → lane < W →
      (buildFree14 W m acc).testBit (t * W + lane) =
        (acc.testBit (t * W + lane) ||
          (decide (17 ≤ t ∧ t < 17 + m) && lane.testBit (t - 17))) := by
  intro m
  induction m with
  | zero =>
    intro acc _ hlt
    refine ⟨hlt, fun t lane _ _ => ?_⟩
    rw [buildFree14_zero]
    have hnot : ¬ (17 ≤ t ∧ t < 17 + 0) := by omega
    rw [decide_eq_false hnot, Bool.false_and, Bool.or_false]
  | succ m ih =>
    intro acc hm hlt
    let sh := (17 + m) * W
    let term := patFast 14 m <<< sh
    have hpat_lt : patFast 14 m < 2 ^ W := by rw [hW]; exact patFast_lt 14 m (by omega)
    have hterm_lt : term < 2 ^ (32 * W) := Nat.lt_pow_two_of_testBit _ fun k hk => by
      rw [Nat.testBit_shiftLeft]
      by_cases hge : sh ≤ k
      · rw [decide_eq_true hge, Bool.true_and]
        have hWle : W ≤ k - sh := by
          have : (17 + m + 1) * W ≤ 32 * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.succ_mul] at this; dsimp only [sh]; omega
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hpat_lt (Nat.pow_le_pow_right (by decide) hWle))
      · simp [hge]
    have hacc'_lt : acc ||| term < 2 ^ (32 * W) := Nat.lt_pow_two_of_testBit _ fun k hk => by
      rw [Nat.testBit_or,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hk)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hterm_lt (Nat.pow_le_pow_right (by decide) hk))]; rfl
    obtain ⟨hres_lt, hres_bit⟩ := ih (acc ||| term) (by omega) hacc'_lt
    rw [buildFree14_succ]
    refine ⟨hres_lt, fun t lane ht hlane => ?_⟩
    rw [hres_bit t lane ht hlane, Nat.testBit_or]
    have hterm_b : term.testBit (t * W + lane) =
        (decide (t = 17 + m) && lane.testBit m) := by
      dsimp only [term, sh]
      rw [Nat.testBit_shiftLeft]
      by_cases heq : t = 17 + m
      · subst heq
        have hsub : (17 + m) * W + lane - (17 + m) * W = lane := by omega
        have hlane14 : lane < 2 ^ 14 := hW ▸ hlane
        rw [decide_eq_true (by omega), Bool.true_and, hsub, patFast_testBit 14 m lane (by omega),
          decide_eq_true hlane14, Bool.true_and, decide_eq_true rfl, Bool.true_and]
      · rw [decide_eq_false heq, Bool.false_and]
        by_cases hge : (17 + m) * W ≤ t * W + lane
        · have hgt : 17 + m < t := by
            refine Classical.byContradiction fun hle => ?_
            have : t + 1 ≤ 17 + m := by omega
            have hmul : (t + 1) * W ≤ (17 + m) * W := Nat.mul_le_mul_right W this
            rw [Nat.succ_mul] at hmul; omega
          have hsub_ge : 2 ^ 14 ≤ t * W + lane - (17 + m) * W := by
            have h1 : (17 + m + 1) * W ≤ t * W := Nat.mul_le_mul_right W (by omega)
            rw [Nat.succ_mul] at h1; rw [← hW]; omega
          rw [decide_eq_true hge, Bool.true_and, patFast_testBit 14 m _ (by omega),
            decide_eq_false (by omega), Bool.false_and]
        · simp [hge]
    rw [hterm_b, Bool.or_assoc]
    congr 1
    by_cases h1 : t = 17 + m
    · subst h1; simp
    · by_cases h2 : 17 ≤ t ∧ t < 17 + m
      · have h3 : 17 ≤ t ∧ t < 17 + (m + 1) := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (17 ≤ t ∧ t < 17 + (m + 1)) := by omega
        simp [h1, h2, h3]

private theorem placePrefix17_zero (W all1 p acc : Nat) : placePrefix17 W all1 p 0 acc = acc := rfl
private theorem placePrefix17_succ (W all1 p m acc : Nat) :
    placePrefix17 W all1 p (m + 1) acc =
      placePrefix17 W all1 p m
        (Bool.rec (motive := fun _ => Nat) acc (acc ||| (all1 <<< (m * W))) (p.testBit (16 - m))) := rfl

private theorem placePrefix17_spec (W p : Nat) : ∀ (m acc : Nat), m ≤ 17 →
    acc < 2 ^ (32 * W) →
    placePrefix17 W (2 ^ W - 1) p m acc < 2 ^ (32 * W) ∧
    ∀ t lane, t < 32 → lane < W →
      (placePrefix17 W (2 ^ W - 1) p m acc).testBit (t * W + lane) =
        (acc.testBit (t * W + lane) || (decide (t < m) && p.testBit (16 - t))) := by
  intro m
  induction m with
  | zero =>
    intro acc _ hlt
    refine ⟨hlt, fun t lane _ _ => ?_⟩
    rw [placePrefix17_zero]
    have hnot : ¬ (t < 0) := by omega
    rw [decide_eq_false hnot, Bool.false_and, Bool.or_false]
  | succ m ih =>
    intro acc hm hlt
    let all1 := 2 ^ W - 1
    let term := all1 <<< (m * W)
    have hterm_lt : term < 2 ^ (32 * W) := Nat.lt_pow_two_of_testBit _ fun k hk => by
      rw [Nat.testBit_shiftLeft]
      by_cases hge : m * W ≤ k
      · have hsub_ge : W ≤ k - m * W := by
          have : (m + 1) * W ≤ 32 * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.succ_mul] at this; omega
        rw [decide_eq_true hge, Bool.true_and, Nat.testBit_two_pow_sub_one,
          decide_eq_false (by omega)]
      · simp [hge]
    let acc' := Bool.rec (motive := fun _ => Nat) acc (acc ||| term) (p.testBit (16 - m))
    have hacc'_lt : acc' < 2 ^ (32 * W) := by
      dsimp only [acc']
      cases p.testBit (16 - m)
      · exact hlt
      · exact Nat.lt_pow_two_of_testBit _ fun k hk => by
          rw [Nat.testBit_or,
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hk)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hterm_lt (Nat.pow_le_pow_right (by decide) hk))]; rfl
    obtain ⟨hres_lt, hres_bit⟩ := ih acc' (by omega) hacc'_lt
    rw [placePrefix17_succ]
    refine ⟨hres_lt, fun t lane ht hlane => ?_⟩
    rw [hres_bit t lane ht hlane]
    have hacc'_b : acc'.testBit (t * W + lane) =
        (acc.testBit (t * W + lane) || (decide (t = m) && p.testBit (16 - m))) := by
      dsimp only [acc']
      cases hp : p.testBit (16 - m)
      · simp
      · simp only [Nat.testBit_or, Bool.and_true]
        congr 1
        dsimp only [term, all1]
        rw [Nat.testBit_shiftLeft]
        by_cases heq : t = m
        · subst heq
          have hsub : t * W + lane - t * W = lane := by omega
          rw [decide_eq_true (by omega), Bool.true_and, hsub, Nat.testBit_two_pow_sub_one,
            decide_eq_true hlane, decide_eq_true rfl]
        · rw [decide_eq_false heq]
          by_cases hge : m * W ≤ t * W + lane
          · have hgt : m < t := Classical.byContradiction fun hle => by
              have hmul : (t + 1) * W ≤ m * W := Nat.mul_le_mul_right W (by omega)
              rw [Nat.succ_mul] at hmul; omega
            have hsub_ge : W ≤ t * W + lane - m * W := by
              have h1 : (m + 1) * W ≤ t * W := Nat.mul_le_mul_right W (by omega)
              rw [Nat.succ_mul] at h1; omega
            rw [decide_eq_true hge, Bool.true_and, Nat.testBit_two_pow_sub_one,
              decide_eq_false (by omega)]
          · simp [hge]
    rw [hacc'_b, Bool.or_assoc]
    congr 1
    by_cases h1 : t = m
    · subst h1; simp
    · by_cases h2 : t < m
      · have h3 : t < m + 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (t < m + 1) := by omega
        simp [h1, h2, h3]

/-- Packs the first `m` values of `f` MSB-first: bit `m - 1 - t` equals `f t` for `t < m`. -/
def packMSB (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => (packMSB f m <<< 1) ||| (if f m then 1 else 0)

theorem testBit_packMSB (f : Nat → Bool) : ∀ m i,
    (packMSB f m).testBit i = (decide (i < m) && f (m - 1 - i))
  | 0, _ => by simp [packMSB]
  | m + 1, i => by
    simp only [packMSB, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [Nat.not_le.mpr (by decide : 0 < 1), decide_false, Bool.false_and, Bool.false_or,
        Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_sub_cancel, Nat.sub_zero]
      cases f m <;> decide
    | succ i =>
      have hge : 1 ≤ i + 1 := by omega
      have hhi : (if f m then (1 : Nat) else 0).testBit (i + 1) = false := by
        cases f m
        · exact Nat.zero_testBit _
        · simp only [↓reduceIte]
          refine Nat.testBit_lt_two_pow ?_
          have hp : 1 ≤ 2 ^ i := Nat.two_pow_pos i
          rw [Nat.pow_succ]; omega
      rw [decide_eq_true hge, Bool.true_and, hhi, Bool.or_false, show i + 1 - 1 = i by omega,
        testBit_packMSB f m i]
      by_cases hi : i < m
      · have hi1 : i + 1 < m + 1 := by omega
        rw [decide_eq_true hi, decide_eq_true hi1, Bool.true_and, Bool.true_and,
          show m + 1 - 1 - (i + 1) = m - 1 - i by omega]
      · have hi1 : ¬ (i + 1 < m + 1) := by omega
        rw [decide_eq_false hi, decide_eq_false hi1, Bool.false_and, Bool.false_and]

theorem packMSB_lt (f : Nat → Bool) (m : Nat) : packMSB f m < 2 ^ m :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_packMSB, decide_eq_false (by omega), Bool.false_and]

private theorem packMSB_shiftRight (f : Nat → Bool) {k m : Nat} (hkm : k ≤ m) :
    packMSB f m >>> (m - k) = packMSB f k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, testBit_packMSB, testBit_packMSB]
  by_cases hi : i < k
  · have hi' : m - k + i < m := by omega
    rw [decide_eq_true hi, decide_eq_true hi', Bool.true_and, Bool.true_and,
      show m - 1 - (m - k + i) = k - 1 - i by omega]
  · have hi' : ¬ (m - k + i < m) := by omega
    rw [decide_eq_false hi, decide_eq_false hi', Bool.false_and, Bool.false_and]

private theorem packMSB_and_mask (f : Nat → Bool) {len m : Nat} (hle : len ≤ m) :
    packMSB f m &&& ((1 <<< len) - 1) = packMSB (fun t => f ((m - len) + t)) len := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (1 <<< len) = 2 ^ len by rw [Nat.shiftLeft_eq, Nat.one_mul],
    Nat.testBit_two_pow_sub_one, testBit_packMSB, testBit_packMSB]
  by_cases hi : i < len
  · have him : i < m := by omega
    rw [decide_eq_true hi, decide_eq_true him, Bool.true_and, Bool.and_true, Bool.true_and,
      show m - len + (len - 1 - i) = m - 1 - i by omega]
  · rw [decide_eq_false hi, Bool.and_false, Bool.false_and]

private theorem shiftRight_mono {a b : Nat} (hab : a ≤ b) (k : Nat) : a >>> k ≤ b >>> k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right hab

/-- MSB-first 32-bit half-word integer of a column `g`. -/
def halfWordMSB (g : Column) : Nat := packMSB g 32

private def argminNat (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := argminNat v n
    if v (n + 1) < v prev then n + 1 else prev

private theorem argminNat_le (v : Nat → Nat) : ∀ n, argminNat v n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    dsimp only [argminNat]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (argminNat_le v n) (Nat.le_succ n)

private theorem argminNat_min (v : Nat → Nat) : ∀ n S, S ≤ n → v (argminNat v n) ≤ v S
  | 0, S, hS => by rw [show S = 0 by omega]; exact Nat.le_refl _
  | n + 1, S, hS => by
    dsimp only [argminNat]
    split
    · rename_i hlt
      by_cases heq : S = n + 1
      · subst heq; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt hlt) (argminNat_min v n S (by omega))
    · rename_i hge
      by_cases heq : S = n + 1
      · subst heq; omega
      · exact argminNat_min v n S (by omega)

private theorem checkShiftU_of_le (p : Nat) : ∀ n,
    (∀ u, 1 ≤ u → u ≤ n → p >>> u ≤ p &&& ((1 <<< (17 - u)) - 1)) →
    checkShiftU p n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold checkShiftU
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h (n + 1) (by omega) (by omega), checkShiftU_of_le p n fun u h1 h2 => h u h1 (by omega)⟩

private theorem checkShiftV_of_le (p comp : Nat) : ∀ n,
    (∀ v, v < n → p >>> v ≤ comp &&& ((1 <<< (17 - v)) - 1)) →
    checkShiftV p comp n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold checkShiftV
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h n (by omega), checkShiftV_of_le p comp n fun v hv => h v (by omega)⟩

private theorem minimal_rotation_props {g : Column}
    (hflip : ∀ t, g (t + 32) = !(g t))
    (hmin : ∀ S, S < 64 → halfWordMSB g ≤ halfWordMSB (fun t => g (t + S))) :
    g 31 = false ∧ canBeMinimal17 (halfWordMSB g >>> 15) = true := by
  have hper64 : PeriodFrom g 0 64 := fun t _ => by
    rw [show t + 64 = (t + 32) + 32 by omega, hflip, hflip, Bool.not_not]
  have hper_mod : ∀ u, g (u % 64) = g u := by
    intro u
    have hu := period_mul_add g hper64 (u / 64) (u % 64)
    rw [show u % 64 + u / 64 * 64 = u by rw [Nat.mul_comm]; exact Nat.mod_add_div u 64] at hu
    exact hu.symm
  have hmin_any : ∀ S, halfWordMSB g ≤ halfWordMSB (fun t => g (S + t)) := by
    intro S
    have heq : halfWordMSB (fun t => g (S + t)) = halfWordMSB (fun t => g (t + S % 64)) := by
      apply Nat.eq_of_testBit_eq; intro i
      unfold halfWordMSB
      rw [testBit_packMSB, testBit_packMSB]
      by_cases hi : i < 32
      · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
        rw [← hper_mod (S + (31 - i)), ← hper_mod ((31 - i) + S % 64)]
        congr 1; omega
      · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
    rw [heq]; exact hmin (S % 64) (Nat.mod_lt S (by decide))
  -- 1. `g 31 = false` by comparing against shift `63`
  have hg31 : g 31 = false := by
    cases hb31 : g 31
    · rfl
    · exfalso
      have h63 := hmin_any 63
      have hhalf : halfWordMSB (fun t => g (63 + t)) = halfWordMSB g / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        have hdiv2 : halfWordMSB g / 2 = halfWordMSB g >>> 1 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        rw [hdiv2]
        unfold halfWordMSB
        rw [Nat.testBit_shiftRight, testBit_packMSB, testBit_packMSB]
        by_cases hi : i < 31
        · have hi1 : i < 32 := by omega
          have hi2 : 1 + i < 32 := by omega
          rw [decide_eq_true hi1, decide_eq_true hi2, Bool.true_and, Bool.true_and]
          rw [show 63 + (31 - i) = (30 - i) + 64 by omega, hper64 _ (Nat.zero_le _),
            show 31 - (1 + i) = 30 - i by omega]
        · by_cases hi31 : i = 31
          · subst hi31
            simp only [Nat.lt_succ_self, decide_true, Bool.true_and, Nat.sub_self, Nat.add_zero]
            have h63_eq : g 63 = false := by
              rw [show (63 : Nat) = 31 + 32 by decide, hflip 31, hb31]; rfl
            rw [h63_eq]; rfl
          · have hi1 : ¬ (i < 32) := by omega
            have hi2 : ¬ (1 + i < 32) := by omega
            rw [decide_eq_false hi1, decide_eq_false hi2, Bool.false_and, Bool.false_and]
      have hpos : 0 < halfWordMSB g := Classical.byContradiction fun h0 => by
        have heq0 : halfWordMSB g = 0 := by omega
        have hb0 : (halfWordMSB g).testBit 0 = true := by
          unfold halfWordMSB; rw [testBit_packMSB]; simp [hb31]
        rw [heq0, Nat.zero_testBit] at hb0; exact Bool.noConfusion hb0
      rw [hhalf] at h63; omega
  -- 2. `g 0 = false` by comparing against shift `32`
  have hg0 : g 0 = false := by
    cases hb0 : g 0
    · rfl
    · exfalso
      have h32 := hmin_any 32
      have hlt_comp : halfWordMSB (fun t => g (32 + t)) < 2 ^ 31 := by
        refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
        unfold halfWordMSB; rw [testBit_packMSB]
        by_cases hi32 : i < 32
        · have hi31 : i = 31 := by omega
          subst hi31
          simp only [Nat.lt_succ_self, decide_true, Bool.true_and, Nat.sub_self, Nat.add_zero]
          have : g 32 = false := by rw [show (32 : Nat) = 0 + 32 by decide, hflip 0, hb0]; rfl
          exact this
        · rw [decide_eq_false hi32, Bool.false_and]
      have hge_g : 2 ^ 31 ≤ halfWordMSB g := Classical.byContradiction fun hlt => by
        have := Nat.testBit_lt_two_pow (show halfWordMSB g < 2 ^ 31 by omega)
        unfold halfWordMSB at this; rw [testBit_packMSB] at this
        simp [hb0] at this
      omega
  -- 3. `p := halfWordMSB g >>> 15 = packMSB g 17` satisfies `canBeMinimal17 p = true`
  refine ⟨hg31, ?_⟩
  let p := halfWordMSB g >>> 15
  have hp_eq : p = packMSB g 17 := by
    dsimp only [p, halfWordMSB]
    simpa using packMSB_shiftRight g (k := 17) (m := 32) (by decide)
  have hp_lt : p < 65536 := by
    rw [hp_eq]
    change packMSB g 17 < 2 ^ 16
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [testBit_packMSB]
    by_cases hi17 : i < 17
    · have hi16 : i = 16 := by omega
      subst hi16; simp [hg0]
    · rw [decide_eq_false hi17, Bool.false_and]
  have hU : checkShiftU p 16 = true := by
    refine checkShiftU_of_le p 16 fun u hu1 hu16 => ?_
    rw [hp_eq, packMSB_and_mask g (len := 17 - u) (m := 17) (by omega),
      show 17 - (17 - u) = u by omega]
    have hlhs : packMSB g 17 >>> u = halfWordMSB g >>> (15 + u) := by
      have h1 := packMSB_shiftRight g (k := 17 - u) (m := 17) (by omega)
      have h2 := packMSB_shiftRight g (k := 17 - u) (m := 32) (by omega)
      rw [show 17 - (17 - u) = u by omega] at h1
      rw [show 32 - (17 - u) = 15 + u by omega] at h2
      exact h1.trans h2.symm
    have hrhs : packMSB (fun t => g (u + t)) (17 - u) = halfWordMSB (fun t => g (u + t)) >>> (15 + u) := by
      have h2 := packMSB_shiftRight (fun t => g (u + t)) (k := 17 - u) (m := 32) (by omega)
      rw [show 32 - (17 - u) = 15 + u by omega] at h2
      exact h2.symm
    rw [hlhs, hrhs]
    exact shiftRight_mono (hmin_any u) (15 + u)
  have hcomp_eq : 131071 ^^^ p = packMSB (fun t => g (32 + t)) 17 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, show (131071 : Nat) = 2 ^ 17 - 1 by decide,
      Nat.testBit_two_pow_sub_one, hp_eq, testBit_packMSB, testBit_packMSB]
    by_cases hi : i < 17
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and,
        show 32 + (16 - i) = (16 - i) + 32 by omega, hflip (16 - i)]
      cases g (16 - i) <;> rfl
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]; rfl
  have hV : checkShiftV p (131071 ^^^ p) 17 = true := by
    refine checkShiftV_of_le p (131071 ^^^ p) 17 fun v hv => ?_
    rw [hcomp_eq, hp_eq, packMSB_and_mask (fun t => g (32 + t)) (len := 17 - v) (m := 17) (by omega),
      show 17 - (17 - v) = v by omega]
    have hlhs : packMSB g 17 >>> v = halfWordMSB g >>> (15 + v) := by
      have h1 := packMSB_shiftRight g (k := 17 - v) (m := 17) (by omega)
      have h2 := packMSB_shiftRight g (k := 17 - v) (m := 32) (by omega)
      rw [show 17 - (17 - v) = v by omega] at h1
      rw [show 32 - (17 - v) = 15 + v by omega] at h2
      exact h1.trans h2.symm
    have hrhs : packMSB (fun t => g (32 + (v + t))) (17 - v) =
        halfWordMSB (fun t => g (32 + v + t)) >>> (15 + v) := by
      have hfun : (fun t => g (32 + (v + t))) = (fun t => g (32 + v + t)) := by
        funext t; rw [Nat.add_assoc]
      rw [hfun]
      have h2 := packMSB_shiftRight (fun t => g (32 + v + t)) (k := 17 - v) (m := 32) (by omega)
      rw [show 32 - (17 - v) = 15 + v by omega] at h2
      exact h2.symm
    rw [hlhs, hrhs]
    exact shiftRight_mono (hmin_any (32 + v)) (15 + v)
  unfold canBeMinimal17
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hp_lt, hU⟩, hV⟩

private noncomputable def checkPrefix17W (W p fuel : Nat) : Bool :=
  let all1 := Nat.sub (Nat.pow 2 W) 1
  let all32 := Nat.sub (Nat.pow 2 (Nat.mul 32 W)) 1
  let all64 := Nat.sub (Nat.pow 2 (Nat.mul 64 W)) 1
  let lo := Nat.lor (buildFree14 W 14 0) (placePrefix17 W all1 p 17 0)
  let f := Nat.lor lo (Nat.shiftLeft (Nat.xor all32 lo) (Nat.mul 32 W))
  let nf := Nat.xor all64 f
  let col3 := rotL W all64 1 nf
  runPacked W all1 all64 fuel all64 col3 0 nf f 0 0

private theorem checkPrefix17_eq_W (p fuel : Nat) :
    checkPrefix17 p fuel = checkPrefix17W 16384 p fuel := by
  unfold checkPrefix17
  generalize (16384 : Nat) = W0
  rfl

/-- Single-interval doubling capture for `e = 5` (`L = 64`):
on every recurrent strip with `PrefixClocks`, every `FirstLoss d a 5` catches every tick `s : Nat`
before the next white wheel `b`. Checked via the `DoublingLanesE5` packed Kogge-Stone
certificate over all 8,274 rotation-minimal 17-bit prefixes (16,384 lanes each, fuel 160). -/
theorem catch_of_firstLoss_five {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a b : Nat} (loss : FirstLoss d a 5)
    (hab : NextWhite d a b) (s : Nat) :
    Catch d a b s := by
  have hp1_orig : PeriodFrom (d (a + 1)) 0 64 := fun t _ => by
    have hf1 := loss.flip (t + 32)
    have hf2 := loss.flip t
    rw [show t + 64 = (t + 32) + 32 by omega, hf1, hf2, Bool.not_not]
  have hper_ab := period_between_whites hd clocks loss.white hp1_orig hab
  -- Pick `S_min < 64` minimizing `halfWordMSB (shiftStrip d S (a + 1))`
  let val : Nat → Nat := fun S => halfWordMSB (fun t => d (a + 1) (t + S))
  let S_min := argminNat val 63
  have hS_lt : S_min < 64 := Nat.lt_succ_of_le (argminNat_le val 63)
  let d' := shiftStrip d S_min
  obtain ⟨hd', clocks', loss', hab'⟩ := shiftStrip_props hd clocks loss hab S_min
  let g : Column := d' (a + 1)
  have hg_flip : ∀ t, g (t + 32) = !(g t) := loss'.flip
  have hg_per64 : PeriodFrom g 0 64 := fun t _ => by
    rw [show t + 64 = (t + 32) + 32 by omega, hg_flip, hg_flip, Bool.not_not]
  have hmin_g : ∀ S, S < 64 → halfWordMSB g ≤ halfWordMSB (fun t => g (t + S)) := by
    intro S hS
    have hmod_eq : halfWordMSB (fun t => g (t + S)) = val ((S + S_min) % 64) := by
      apply Nat.eq_of_testBit_eq; intro i
      dsimp only [val]
      unfold halfWordMSB
      rw [testBit_packMSB, testBit_packMSB]
      by_cases hi : i < 32
      · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
        dsimp only [g, d', shiftStrip]
        have h1 := period_mul_add (d (a + 1)) hp1_orig ((31 - i + S + S_min) / 64) ((31 - i + S + S_min) % 64)
        have h2 := period_mul_add (d (a + 1)) hp1_orig ((31 - i + (S + S_min) % 64) / 64) ((31 - i + (S + S_min) % 64) % 64)
        rw [show (31 - i + S + S_min) % 64 + (31 - i + S + S_min) / 64 * 64 = 31 - i + S + S_min by
          rw [Nat.mul_comm]; exact Nat.mod_add_div _ 64] at h1
        rw [show (31 - i + (S + S_min) % 64) % 64 + (31 - i + (S + S_min) % 64) / 64 * 64 = 31 - i + (S + S_min) % 64 by
          rw [Nat.mul_comm]; exact Nat.mod_add_div _ 64] at h2
        rw [h1, h2]; congr 1; omega
      · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
    rw [hmod_eq]
    exact argminNat_min val 63 ((S + S_min) % 64) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
  obtain ⟨hg31, hcanMin⟩ := minimal_rotation_props hg_flip hmin_g
  -- Reduce `Catch d a b s` to `Catch d' a b s0` where `s0 = (s + 64 - S_min) % 64 < 64`
  let s0 := (s + (64 - S_min)) % 64
  have hs0_lt : s0 < 64 := Nat.mod_lt _ (by decide)
  suffices hcatch' : Catch d' a b s0 by
    obtain ⟨j, len, hj, hjlen, hmod, h0, hmid, h1⟩ := hcatch'
    have heq_col : ∀ i, a ≤ i → i ≤ b → d' i s0 = d i s := by
      intro i hai hib
      have hpi := hper_ab i hai hib
      dsimp only [d', shiftStrip]
      have h1 := period_mul_add (d i) hpi ((s0 + S_min) / 64) ((s0 + S_min) % 64)
      have h2 := period_mul_add (d i) hpi (s / 64) (s % 64)
      rw [show (s0 + S_min) % 64 + (s0 + S_min) / 64 * 64 = s0 + S_min by
        rw [Nat.mul_comm]; exact Nat.mod_add_div _ 64] at h1
      rw [show s % 64 + s / 64 * 64 = s by
        rw [Nat.mul_comm]; exact Nat.mod_add_div _ 64] at h2
      rw [h1, h2]; congr 1; dsimp only [s0]; omega
    refine ⟨j, len, hj, hjlen, hmod, (heq_col j hj (by omega)).symm.trans h0,
      fun u hu => (heq_col _ (by omega) (by omega)).symm.trans (hmid u hu),
      (heq_col _ (by omega) hjlen).symm.trans h1⟩
  refine Classical.byContradiction fun hnc => ?_
  -- Column `d' (a + 2)` is all-true (hence non-white) and `d' (a + 3)` is `!g` shifted by 1
  have hd'_rec : ∀ i t, d' (i + 2) (t + 1) = xor (d' i t) (d' (i + 1) t || d' (i + 2) t) := hd'.2.2
  have hwa' : ∀ t, d' a t = false := loss'.white
  have hg_nw : ¬ White d' (a + 1) := by
    intro hw
    have h0 := hw 0
    have h32 := hw 32
    have hf := hg_flip 0
    rw [show (0 : Nat) + 32 = 32 by decide] at hf
    change g 0 = false at h0; change g 32 = false at h32
    rw [h0, h32] at hf; exact Bool.noConfusion hf
  have hper_a : PeriodFrom (d' a) 0 64 := fun t _ => (hwa' (t + 64)).trans (hwa' t).symm
  have hper_a2 : PeriodFrom (d' (a + 2)) 0 64 := period_next_of_nonwhite hd' clocks' hper_a hg_per64 hg_nw
  have ha2_true : ∀ t, d' (a + 2) t = true := by
    have ⟨t0, ht0_lt, ht0⟩ : ∃ t0, t0 < 64 ∧ g t0 = true := by
      cases h0 : g 0
      · refine ⟨32, by decide, ?_⟩
        have hf := hg_flip 0
        rw [show (0 : Nat) + 32 = 32 by decide, h0] at hf; exact hf
      · exact ⟨0, by decide, h0⟩
    have htail : ∀ u, d' (a + 2) (t0 + 1 + u) = true := by
      intro u
      induction u with
      | zero =>
        rw [Nat.add_zero, hd'_rec a t0, hwa' t0]
        change xor false (g t0 || d' (a + 2) t0) = true
        rw [ht0]; rfl
      | succ u ih =>
        rw [show t0 + 1 + (u + 1) = (t0 + 1 + u) + 1 by omega,
          hd'_rec a (t0 + 1 + u), hwa' (t0 + 1 + u), ih]
        simp
    intro t
    rw [← hper_a2 t (Nat.zero_le _)]
    have h1 := htail (t + 64 - (t0 + 1))
    rwa [show t0 + 1 + (t + 64 - (t0 + 1)) = t + 64 by omega] at h1
  have ha2_nw : ¬ White d' (a + 2) := fun hw => Bool.noConfusion ((hw 0).symm.trans (ha2_true 0))
  have hper_a3 : PeriodFrom (d' (a + 3)) 0 64 :=
    period_next_of_nonwhite hd' clocks' hg_per64 hper_a2 ha2_nw
  have ha3_eq : ∀ t, t < 64 → d' (a + 3) t = !(g ((t + 63) % 64)) := by
    intro t ht
    cases t with
    | zero =>
      rw [← hper_a3 0 (Nat.zero_le _), show (0 : Nat) + 64 = 63 + 1 by decide,
        show a + 3 = (a + 1) + 2 from rfl, hd'_rec (a + 1) 63, ha2_true 63]
      change xor (g 63) (true || d' (a + 3) 63) = !(g 63)
      simp only [Bool.true_or]; cases g 63 <;> decide
    | succ u =>
      rw [show a + 3 = (a + 1) + 2 from rfl, hd'_rec (a + 1) u, ha2_true u,
        show (u + 1 + 63) % 64 = u by omega]
      change xor (g u) (true || d' (a + 3) u) = !(g u)
      simp only [Bool.true_or]; cases g u <;> decide
  have ha1_lt_b : a + 1 < b := by
    by_cases h1 : a + 1 = b
    · exfalso; apply hg_nw; rw [h1]; exact hab'.2.1
    · have := hab'.1; omega
  have ha2_lt_b : a + 2 < b := by
    by_cases h2 : a + 2 = b
    · exfalso; apply ha2_nw; rw [h2]; exact hab'.2.1
    · omega
  -- Evaluate `DoublingLanesE5.all_min_prefixes_any_ok` on `p = halfWordMSB g >>> 15`
  let p := halfWordMSB g >>> 15
  have hcert : checkPrefix17 p 160 = true := all_min_prefixes_any_ok p hcanMin
  rw [checkPrefix17_eq_W] at hcert
  have hrun_false : ∀ (W fuel : Nat), W = 16384 → checkPrefix17W W p fuel = true → False := by
    intro W fuel hW hrun
    unfold checkPrefix17W at hrun
    let all1 := 2 ^ W - 1
    let all32 := 2 ^ (32 * W) - 1
    let all64 := 2 ^ (64 * W) - 1
    let lo := buildFree14 W 14 0 ||| placePrefix17 W all1 p 17 0
    let f := lo ||| ((all32 ^^^ lo) <<< (32 * W))
    let nf := all64 ^^^ f
    let col3 := rotL W all64 1 nf
    let lane := pack (fun u => g (17 + u)) 14
    have hW14 : W = 2 ^ 14 := hW
    have hlane : lane < W := by rw [hW14]; exact pack_lt (fun u => g (17 + u)) 14
    have hp_eq : p = packMSB g 17 := by
      dsimp only [p, halfWordMSB]
      simpa using packMSB_shiftRight g (k := 17) (m := 32) (by decide)
    obtain ⟨hfree_lt, hfree_bit⟩ :=
      buildFree14_spec W hW14 14 0 (Nat.le_refl 14) (Nat.two_pow_pos _)
    obtain ⟨hpref_lt, hpref_bit⟩ :=
      placePrefix17_spec W p 17 0 (Nat.le_refl 17) (Nat.two_pow_pos _)
    have hlo_lt : lo < 2 ^ (32 * W) := Nat.lt_pow_two_of_testBit _ fun k hk => by
      rw [Nat.testBit_or,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfree_lt (Nat.pow_le_pow_right (by decide) hk)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hpref_lt (Nat.pow_le_pow_right (by decide) hk))]; rfl
    have hlo_bit : ∀ t, t < 32 → lo.testBit (t * W + lane) = g t := by
      intro t ht
      dsimp only [lo]
      rw [Nat.testBit_or, hfree_bit t lane ht hlane, hpref_bit t lane ht hlane, Nat.zero_testBit,
        Bool.false_or, Bool.false_or]
      by_cases h17 : t < 17
      · have hnot : ¬ (17 ≤ t ∧ t < 17 + 14) := by omega
        rw [decide_eq_false hnot, Bool.false_and, Bool.false_or, decide_eq_true h17, Bool.true_and,
          hp_eq, testBit_packMSB, decide_eq_true (by omega), Bool.true_and,
          show 16 - (16 - t) = t by omega]
      · by_cases h31 : t < 31
        · have hge : 17 ≤ t ∧ t < 17 + 14 := by omega
          rw [decide_eq_true hge, Bool.true_and, decide_eq_false h17, Bool.false_and, Bool.or_false]
          dsimp only [lane]; rw [testBit_pack, decide_eq_true (by omega), Bool.true_and,
            show 17 + (t - 17) = t by omega]
        · have heq : t = 31 := by omega
          subst heq; simp [hg31]
    have hf_lt : f < 2 ^ (64 * W) := Nat.lt_pow_two_of_testBit _ fun k hk => by
      have hk32 : 32 * W ≤ k := by omega
      rw [Nat.testBit_or,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by decide) hk32)),
        Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true hk32, Bool.true_and, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, decide_eq_false (by omega),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    have hf_bit : ∀ t, t < 64 → f.testBit (t * W + lane) = g t := by
      intro t ht
      dsimp only [f]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h32 : t < 32
      · have hlt : t * W + lane < 32 * W := by
          have : (t + 1) * W ≤ 32 * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.succ_mul] at this; omega
        rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false, hlo_bit t h32]
      · have hge : 32 * W ≤ t * W + lane := by
          have := Nat.mul_le_mul_right W (show 32 ≤ t by omega); omega
        have hlo0 : lo.testBit (t * W + lane) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by decide) hge))
        have hsub : t * W + lane - 32 * W = (t - 32) * W + lane := by
          rw [Nat.sub_mul]; have := Nat.mul_le_mul_right W (show 32 ≤ t by omega); omega
        have hsub_lt : (t - 32) * W + lane < 32 * W := by
          have : (t - 32 + 1) * W ≤ 32 * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.succ_mul] at this; omega
        rw [hlo0, Bool.false_or, decide_eq_true hge, Bool.true_and, hsub, Nat.testBit_xor,
          Nat.testBit_two_pow_sub_one, decide_eq_true hsub_lt, hlo_bit (t - 32) (by omega)]
        have hfl := hg_flip (t - 32)
        rw [show t - 32 + 32 = t by omega] at hfl
        rw [hfl]; cases g (t - 32) <;> rfl
    have hnf_lt : nf < 2 ^ (64 * W) := Nat.lt_pow_two_of_testBit _ fun k hk => by
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hf_lt (Nat.pow_le_pow_right (by decide) hk))]; rfl
    have hnf_bit : ∀ t, t < 64 → nf.testBit (t * W + lane) = !(g t) := by
      intro t ht
      have hklt : t * W + lane < 64 * W := by
        have : (t + 1) * W ≤ 64 * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.succ_mul] at this; omega
      dsimp only [nf]
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hklt, hf_bit t ht]
      cases g t <;> rfl
    have hcol3_lt : col3 < 2 ^ (64 * W) := rotL_lt W 1 nf hnf_lt
    have hcol3_bit : ∀ t, t < 64 → col3.testBit (t * W + lane) = d' (a + 3) t := by
      intro t ht
      rw [rotL_testBit W 1 nf t lane (by decide) hnf_lt ht hlane,
        show t + 64 - 1 = t + 63 by omega,
        hnf_bit ((t + 63) % 64) (Nat.mod_lt _ (by decide)), ha3_eq t ht]
    have hall64_lt : all64 < 2 ^ (64 * W) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    have hall64_bit : ∀ t, t < 64 → all64.testBit (t * W + lane) = d' (a + 2) t := by
      intro t ht
      have hklt : t * W + lane < 64 * W := by
        have : (t + 1) * W ≤ 64 * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.succ_mul] at this; omega
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hklt, ha2_true t]
    refine runPacked_sound hd' clocks' hlane hs0_lt loss'.white hab' hnc fuel 2
      all64 col3 0 nf f 0 0 (by omega) hall64_lt hcol3_lt hper_a2 hper_a3 hall64_bit hcol3_bit
      ?_ (Nat.zero_testBit _) hrun
    dsimp only
    have htr2 : trailingOnes (fun i => d' i s0) a 2 = if g s0 then 2 else 1 := by
      unfold trailingOnes
      change (if d' (a + 2) s0 then (if d' (a + 1) s0 then 0 + 1 else 0) + 1 else 0) = _
      rw [ha2_true s0]
      change (if g s0 then 1 else 0) + 1 = if g s0 then 2 else 1
      cases g s0 <;> rfl
    rw [htr2, hnf_bit s0 hs0_lt, hf_bit s0 hs0_lt]
    cases g s0 <;> simp
  exact hrun_false 16384 160 rfl hcert

end E5Soundness

/-- Single-interval doubling capture for `e ≤ 5` (`L ≤ 64`):
on every recurrent strip with `PrefixClocks`, every `FirstLoss d a e` with `e ≤ 5` catches every
tick `s : Nat` before the next white wheel `b`. -/
theorem catch_of_firstLoss_le_five {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b : Nat} (he : e ≤ 5)
    (loss : FirstLoss d a e) (hab : NextWhite d a b) (s : Nat) :
    Catch d a b s := by
  by_cases h5 : e = 5
  · subst h5; exact catch_of_firstLoss_five hd clocks loss hab s
  · exact catch_of_firstLoss_le_four hd clocks (by omega) loss hab s

/-- Single-interval equivalence (`DL ↔ DLFrom 6`):
because all `e ≤ 5` (`L ≤ 64`) catch in `[a, b]`, single-interval `DL` holds across
all exponents if and only if it holds for `e ≥ 6` (`L ≥ 128`). -/
theorem dl_iff_from_six : DL ↔ DLFrom 6 := by
  constructor
  · intro h d hd h0 clocks a e b _ loss hab s
    exact h d hd h0 clocks a e b loss hab s
  · intro h d hd h0 clocks a e b loss hab s
    by_cases he : 6 ≤ e
    · exact h d hd h0 clocks a e b he loss hab s
    · exact catch_of_firstLoss_le_five hd clocks (by omega) loss hab s

/-- Two-interval equivalence (`DLMinusOne ↔ DLMinusOneFrom 6`):
because all `e ≤ 5` (`L ≤ 64`) catch in `[a, b]`, `DLMinusOne` holds if and only
if two-interval capture holds for `e ≥ 6` (`L ≥ 128`). -/
theorem dlMinusOne_iff_from_six : DLMinusOne ↔ DLMinusOneFrom 6 := by
  constructor
  · intro h d hd h0 clocks a e b _c _ loss hab hbc s
    exact h d hd h0 clocks a e b _c loss hab hbc s
  · intro h d hd h0 clocks a e b c loss hab hbc s
    by_cases he : 6 ≤ e
    · exact h d hd h0 clocks a e b c he loss hab hbc s
    · have hc1 := catch_of_firstLoss_le_five hd clocks (by omega) loss hab s
      exact (catch_split (Nat.le_of_lt hab.1) (Nat.le_of_lt hbc.1) (hab.2.1 s)).mpr (Or.inl hc1)

theorem dlMinusOne_of_dlFrom_six (h : DLFrom 6) : DLMinusOne :=
  dlMinusOne_iff_from_six.mpr fun d hd h0 clocks a e b _c he loss hab hbc s =>
    (catch_split (Nat.le_of_lt hab.1) (Nat.le_of_lt hbc.1) (hab.2.1 s)).mpr
      (Or.inl (h d hd h0 clocks a e b he loss hab s))

theorem lInfinity_of_dlFrom_six (h : DLFrom 6) : LInfinity :=
  lInfinity_of_dlMinusOne (dlMinusOne_of_dlFrom_six h)

theorem everyK_of_dlFrom_six (h : DLFrom 6) :
    EveryK (fun k => settlingBound (widthFor (cap_of_unbounded_resets
      (lInfinity_of_dlFrom_six h)) k)) :=
  everyK_of_dlMinusOne (dlMinusOne_of_dlFrom_six h)

theorem every_k_line_of_dlFrom_six (h : DLFrom 6) (k : Nat) :
    ∃ age : Nat, ∀ (x : Int → Bool) (lo : Int), x lo = true → (∀ p, p < lo → x p = false) →
      ∀ t, age ≤ t → ∀ V : Int → Bool,
        (∀ p, Rule30Realization.evol V k p = Rule30Realization.evol x t p) →
          V (lo - t + k) = true ∧ ∀ p, p < lo - t + k → V p = false :=
  Rule30EveryKLine.every_k_line_of_dlMinusOne (dlMinusOne_of_dlFrom_six h) k

/-! ## 7. Exact Capture-Step Sharpness Witnesses (`e = 0..5`: `5, 12, 33, 43, 69, 152`) -/

/-- Anti-periodic `(2 * 2 ^ e)`-bit word whose lower half (`t < 2 ^ e`) is `x % 2 ^ (2 ^ e)` and
whose upper half (`2 ^ e ≤ t < 2 * 2 ^ e`) is its bitwise complement. -/
def antiCol (e x : Nat) : Nat :=
  let P := 2 ^ e
  let lo := x % 2 ^ P
  lo ||| ((2 ^ P - 1 ^^^ lo) <<< P)

def stepBit (b2 b1 a : Bool) : Bool := xor b2 (b1 || a)

def carry1Aux (p2 p1 : Nat) : Nat → Bool → Bool
  | 0, a => a
  | t + 1, a => stepBit (p2.testBit t) (p1.testBit t) (carry1Aux p2 p1 t a)

def emit1Aux (p2 p1 : Nat) : Nat → Bool → Nat × Bool
  | 0, a => (0, a)
  | t + 1, a =>
    let (col, cur) := emit1Aux p2 p1 t a
    let col' := if cur then col + (1 <<< t) else col
    (col', stepBit (p2.testBit t) (p1.testBit t) cur)

/-- Single-lane `L`-periodic next-column operator (`d (i + 2)` from `d i` and `d (i + 1)`). -/
def nextCol1 (L p2 p1 : Nat) : Nat :=
  let a0 := carry1Aux p2 p1 L false
  (emit1Aux p2 p1 L a0).1

def stripPair (e x : Nat) : Nat → Nat × Nat
  | 0 => (0, antiCol e x)
  | i + 1 =>
    let (p2, p1) := stripPair e x i
    (p1, nextCol1 (2 * 2 ^ e) p2 p1)

/-- Column `i` (packed as a `(2 * 2 ^ e)`-bit `Nat`) of the canonical periodic strip generated by
white column `0` and anti-periodic column `1 = antiCol e x`. -/
def stripCol (e x i : Nat) : Nat := (stripPair e x i).1

/-- Concrete `(2 * 2 ^ e)`-periodic strip starting from white column `0` and anti-periodic
column `1` specified by `x_lsb = x`. -/
def witnessStrip (e x : Nat) : Nat → Column :=
  fun i t => (stripCol e x i).testBit (t % (2 * 2 ^ e))

/-- Predicate asserting that `witnessStrip e x` satisfies the Rule 30 sideways recurrence through
column `steps`, has no white wheel on `1 .. steps - 1`, fails to catch tick `sLast` in
`0 .. steps - 1`, and catches every tick `s : Nat` in `0 .. steps`. -/
def SharpCaptureWitness (e x steps sLast : Nat) : Prop :=
  let d := witnessStrip e x
  let P := 2 ^ e
  let L := 2 * P
  White d 0 ∧
  (∀ t, d 1 (t + P) = !(d 1 t)) ∧
  (∀ i, PeriodFrom (d i) 0 L) ∧
  (∀ i, i + 2 ≤ steps → ∀ t, d (i + 2) (t + 1) = xor (d i t) (d (i + 1) t || d (i + 2) t)) ∧
  (∀ i, 0 < i → i < steps → ¬ White d i) ∧
  ¬ Catch d 0 (steps - 1) sLast ∧
  (∀ s, Catch d 0 steps s)

private theorem testBit_antiCol (e x t : Nat) (ht : t < 2 * 2 ^ e) :
    (antiCol e x).testBit t =
      if t < 2 ^ e then (x % 2 ^ (2 ^ e)).testBit t
      else !((x % 2 ^ (2 ^ e)).testBit (t - 2 ^ e)) := by
  let P := 2 ^ e
  let lo := x % 2 ^ P
  have hlo : lo < 2 ^ P := Nat.mod_lt x (Nat.two_pow_pos P)
  change (lo ||| ((2 ^ P - 1 ^^^ lo) <<< P)).testBit t = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hlt : t < P
  · have hge : ¬ (P ≤ t) := by omega
    rw [decide_eq_false hge, Bool.false_and, Bool.or_false]
    simp only [P] at hlt
    simp only [hlt, ↓reduceIte]
    rfl
  · have hge : P ≤ t := by omega
    have hsub : t - P < P := by omega
    have hlo0 : lo.testBit t = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge))
    rw [hlo0, Bool.false_or, decide_eq_true hge, Bool.true_and, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, decide_eq_true hsub]
    simp only [P] at hlt
    simp only [hlt, ↓reduceIte]
    cases lo.testBit (t - P) <;> rfl

private theorem witnessStrip_anti_one (e x : Nat) :
    ∀ t, witnessStrip e x 1 (t + 2 ^ e) = !(witnessStrip e x 1 t) := by
  intro t
  let P := 2 ^ e
  let L := 2 * P
  have hP : 0 < P := Nat.two_pow_pos e
  have hL : 0 < L := by omega
  have hcol1 : stripCol e x 1 = antiCol e x := rfl
  change (stripCol e x 1).testBit ((t + P) % L) = !((stripCol e x 1).testBit (t % L))
  rw [hcol1]
  have hr : t % L < L := Nat.mod_lt t hL
  have hdiv : t = L * (t / L) + t % L := (Nat.div_add_mod t L).symm
  by_cases hlt : t % L < P
  · have hm : (t + P) % L = t % L + P := by
      have h1 : t + P = (t % L + P) + (t / L) * L := by rw [Nat.mul_comm]; omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, testBit_antiCol e x (t % L + P) (by omega), testBit_antiCol e x (t % L) hr]
    have hnot : ¬ (t % L + P < 2 ^ e) := by dsimp only [P]; omega
    have hltP : t % L < 2 ^ e := hlt
    simp only [hnot, hltP, ↓reduceIte, P, Nat.add_sub_cancel]
  · have hm : (t + P) % L = t % L - P := by
      have h1 : t + P = (t % L - P) + (t / L + 1) * L := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, testBit_antiCol e x (t % L - P) (by omega), testBit_antiCol e x (t % L) hr]
    have hlt' : t % L - P < 2 ^ e := by dsimp only [P]; omega
    have hnot : ¬ (t % L < 2 ^ e) := hlt
    simp only [hlt', hnot, ↓reduceIte, P, Bool.not_not]

private theorem emit1Aux_spec (p2 p1 : Nat) : ∀ (n : Nat) (a : Bool),
    (emit1Aux p2 p1 n a).1 < 2 ^ n ∧
    (emit1Aux p2 p1 n a).2 = carry1Aux p2 p1 n a ∧
    (∀ t, t < n → (emit1Aux p2 p1 n a).1.testBit t = carry1Aux p2 p1 t a)
  | 0, a => ⟨Nat.zero_lt_one, rfl, fun _ ht => by omega⟩
  | n + 1, a => by
    obtain ⟨hlt, hc, hbit⟩ := emit1Aux_spec p2 p1 n a
    dsimp only [emit1Aux, carry1Aux]
    rw [hc]
    have hsh : (1 <<< n) = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hlt' : (if carry1Aux p2 p1 n a then (emit1Aux p2 p1 n a).1 + (1 <<< n) else (emit1Aux p2 p1 n a).1) < 2 ^ (n + 1) := by
      rw [hsh, Nat.pow_succ]
      cases carry1Aux p2 p1 n a <;> simp <;> omega
    refine ⟨hlt', rfl, fun t ht => ?_⟩
    rw [hsh]
    by_cases htn : t < n
    · cases carry1Aux p2 p1 n a with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hbit t htn
      | true =>
        simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt htn]
        exact hbit t htn
    · have hteq : t = n := by omega
      subst hteq
      cases hb : carry1Aux p2 p1 t a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.testBit_lt_two_pow hlt
      | true =>
        simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl

private theorem nextCol1_step {L p2 p1 : Nat} (hL : 0 < L)
    (hclosed : carry1Aux p2 p1 L (carry1Aux p2 p1 L false) = carry1Aux p2 p1 L false) :
    ∀ t, (nextCol1 L p2 p1).testBit ((t + 1) % L) =
      xor (p2.testBit (t % L)) (p1.testBit (t % L) || (nextCol1 L p2 p1).testBit (t % L)) := by
  intro t
  unfold nextCol1
  dsimp only
  let a0 := carry1Aux p2 p1 L false
  obtain ⟨_, _, hbit⟩ := emit1Aux_spec p2 p1 L a0
  have hr : t % L < L := Nat.mod_lt t hL
  have hcur : (emit1Aux p2 p1 L a0).1.testBit (t % L) = carry1Aux p2 p1 (t % L) a0 := hbit (t % L) hr
  have hdiv : t = L * (t / L) + t % L := (Nat.div_add_mod t L).symm
  by_cases hr1 : t % L + 1 < L
  · have hm : (t + 1) % L = t % L + 1 := by
      have h1 : t + 1 = (t % L + 1) + (t / L) * L := by rw [Nat.mul_comm]; omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
    rw [hm, hbit (t % L + 1) hr1, hcur]; rfl
  · have hreq : t % L + 1 = L := by omega
    have hm : (t + 1) % L = 0 := by
      have h1 : t + 1 = (t / L + 1) * L := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      rw [h1, Nat.mul_mod_left]
    rw [hm, hbit 0 hL, hcur]
    have hstep : carry1Aux p2 p1 L a0 = stepBit (p2.testBit (t % L)) (p1.testBit (t % L)) (carry1Aux p2 p1 (t % L) a0) := by
      conv => lhs; rw [← hreq]
      rfl
    exact hclosed.symm.trans hstep

private theorem stripCol_succ_succ (e x i : Nat) :
    stripCol e x (i + 2) = nextCol1 (2 * 2 ^ e) (stripCol e x i) (stripCol e x (i + 1)) := by
  unfold stripCol
  change (stripPair e x (i + 2)).1 = nextCol1 (2 * 2 ^ e) (stripPair e x i).1 (stripPair e x (i + 1)).1
  cases hp : stripPair e x i with
  | mk p2 p1 =>
    simp [stripPair, hp]

private def stripColsAux (L : Nat) : Nat → Nat → Nat → List Nat
  | 0, p2, _ => [p2]
  | n + 1, p2, p1 => p2 :: stripColsAux L n p1 (nextCol1 L p2 p1)

private def stripCols (e x N : Nat) : List Nat :=
  stripColsAux (2 * 2 ^ e) N 0 (antiCol e x)

private theorem stripColsAux_spec (e x : Nat) : ∀ (n i : Nat),
    let L := 2 * 2 ^ e
    let cs := stripColsAux L n (stripCol e x i) (stripCol e x (i + 1))
    cs.length = n + 1 ∧ ∀ k, k ≤ n → cs.getD k 0 = stripCol e x (i + k)
  | 0, i => ⟨rfl, fun k hk => by cases k with | zero => rfl | succ _ => omega⟩
  | n + 1, i => by
    have hnext := (stripCol_succ_succ e x i).symm
    have ih := stripColsAux_spec e x n (i + 1)
    dsimp only [stripColsAux]
    rw [hnext]
    refine ⟨by simp [ih.1], fun k hk => ?_⟩
    cases k with
    | zero => rfl
    | succ k =>
      simpa [List.getD_cons_succ, show i + 1 + k = i + (k + 1) by omega] using ih.2 k (by omega)

private theorem stripCols_spec (e x N : Nat) :
    (stripCols e x N).length = N + 1 ∧
    ∀ k, k ≤ N → (stripCols e x N).getD k 0 = stripCol e x k := by
  simpa [stripCols, stripCol, stripPair] using stripColsAux_spec e x N 0

/-- Linear DFA scanning a column list at tick `s` for a closed black run of length `≡ 1 (mod 3)`
(`Reset`). Starting at `r = 0` with `cols.getD 0 0` white at `s`, returns `true` iff a `Reset`
occurs within `cols`. -/
private def scanCatch (s : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | c :: cs, r =>
    if c.testBit s then scanCatch s cs (r + 1)
    else if r % 3 == 1 then true
    else scanCatch s cs 0

private theorem scanCatch_sound (s : Nat) (f : Nat → Bool) :
    ∀ (cs : List Nat) (pos r : Nat),
      (∀ k, k < cs.length → (cs.getD k 0).testBit s = f (pos + k)) →
      r + 1 ≤ pos →
      f (pos - 1 - r) = false →
      (∀ u, u < r → f (pos - r + u) = true) →
      scanCatch s cs r = true →
      ∃ j n, pos - 1 - r ≤ j ∧ j + 1 + n < pos + cs.length ∧ Reset f j n
  | [], _, _, _, _, _, _, h => Bool.noConfusion h
  | c :: cs, pos, r, hcs, hr, hleft, hmid, hscan => by
    unfold scanCatch at hscan
    have hc : c.testBit s = f pos := by simpa using hcs 0 (by simp)
    cases hbit : c.testBit s with
    | true =>
      rw [hbit] at hscan hc
      simp only [↓reduceIte] at hscan
      have ih := scanCatch_sound s f cs (pos + 1) (r + 1)
        (fun k hk => by
          simpa [List.getD_cons_succ, show pos + 1 + k = pos + (k + 1) by omega] using
            hcs (k + 1) (by simp; omega))
        (by omega) (by rw [show pos + 1 - 1 - (r + 1) = pos - 1 - r by omega]; exact hleft)
        (fun u hu => by
          rw [show pos + 1 - (r + 1) + u = pos - r + u by omega]
          by_cases hul : u < r
          · exact hmid u hul
          · have hu_eq : u = r := by omega
            rw [hu_eq, show pos - r + r = pos by omega]
            exact hc.symm)
        hscan
      obtain ⟨j, n, hj, hjn, hres⟩ := ih
      exact ⟨j, n, by omega, by simp at hjn ⊢; omega, hres⟩
    | false =>
      rw [hbit] at hscan hc
      simp only [Bool.false_eq_true, ↓reduceIte] at hscan
      cases hmod : (r % 3 == 1) with
      | true =>
        refine ⟨pos - 1 - r, r, Nat.le_refl _, by simp; omega,
          beq_iff_eq.mp hmod, hleft,
          fun k hk => by rw [show pos - 1 - r + 1 + k = pos - r + k by omega]; exact hmid k hk,
          ?_⟩
        rw [show pos - 1 - r + 1 + r = pos by omega]
        exact hc.symm
      | false =>
        rw [hmod] at hscan
        simp only [Bool.false_eq_true, ↓reduceIte] at hscan
        have ih := scanCatch_sound s f cs (pos + 1) 0
          (fun k hk => by
            simpa [List.getD_cons_succ, show pos + 1 + k = pos + (k + 1) by omega] using
              hcs (k + 1) (by simp; omega))
          (by omega) (by simpa using hc.symm)
          (fun _ hu => by omega) hscan
        obtain ⟨j, n, hj, hjn, hres⟩ := ih
        exact ⟨j, n, by omega, by simp at hjn ⊢; omega, hres⟩

private theorem scanCatch_complete (s : Nat) (f : Nat → Bool) :
    ∀ (cs : List Nat) (pos r : Nat),
      (∀ k, k < cs.length → (cs.getD k 0).testBit s = f (pos + k)) →
      r + 1 ≤ pos →
      f (pos - 1 - r) = false →
      (∀ u, u < r → f (pos - r + u) = true) →
      scanCatch s cs r = false →
      ∀ j n, pos - 1 - r ≤ j → j + 1 + n < pos + cs.length → ¬ Reset f j n
  | [], pos, r, _, hr, _, hmid, _, j, n, hj, hjn, hres => by
    simp only [List.length_nil, Nat.add_zero] at hjn
    by_cases hgt : pos - 1 - r < j
    · have hjt := hmid (j - (pos - r)) (by omega)
      rw [show pos - r + (j - (pos - r)) = j by omega] at hjt
      exact absurd (hres.2.1.symm.trans hjt) (by decide)
    · have hjeq : j = pos - 1 - r := by omega
      subst hjeq
      have hnt := hmid n (by omega)
      rw [show pos - r + n = pos - 1 - r + 1 + n by omega] at hnt
      exact absurd (hres.2.2.2.symm.trans hnt) (by decide)
  | c :: cs, pos, r, hcs, hr, hleft, hmid, hscan, j, n, hj, hjn, hres => by
    unfold scanCatch at hscan
    have hc : c.testBit s = f pos := by simpa using hcs 0 (by simp)
    cases hbit : c.testBit s with
    | true =>
      rw [hbit] at hscan hc
      simp only [↓reduceIte] at hscan
      exact scanCatch_complete s f cs (pos + 1) (r + 1)
        (fun k hk => by
          simpa [List.getD_cons_succ, show pos + 1 + k = pos + (k + 1) by omega] using
            hcs (k + 1) (by simp; omega))
        (by omega) (by rw [show pos + 1 - 1 - (r + 1) = pos - 1 - r by omega]; exact hleft)
        (fun u hu => by
          rw [show pos + 1 - (r + 1) + u = pos - r + u by omega]
          by_cases hul : u < r
          · exact hmid u hul
          · have hu_eq : u = r := by omega
            rw [hu_eq, show pos - r + r = pos by omega]
            exact hc.symm)
        hscan j n (by omega) (by simp at hjn ⊢; omega) hres
    | false =>
      rw [hbit] at hscan hc
      simp only [Bool.false_eq_true, ↓reduceIte] at hscan
      cases hmod : (r % 3 == 1) with
      | true => rw [hmod] at hscan; exact Bool.noConfusion hscan
      | false =>
        rw [hmod] at hscan
        simp only [Bool.false_eq_true, ↓reduceIte] at hscan
        by_cases hjpos : pos ≤ j
        · exact scanCatch_complete s f cs (pos + 1) 0
            (fun k hk => by
              simpa [List.getD_cons_succ, show pos + 1 + k = pos + (k + 1) by omega] using
                hcs (k + 1) (by simp; omega))
            (by omega) (by simpa using hc.symm) (fun _ hu => by omega)
            hscan j n (by omega) (by simp at hjn ⊢; omega) hres
        · have hj_eq : j = pos - 1 - r := by
            by_cases hgt : pos - 1 - r < j
            · have hjt := hmid (j - (pos - r)) (by omega)
              rw [show pos - r + (j - (pos - r)) = j by omega] at hjt
              exact absurd (hres.2.1.symm.trans hjt) (by decide)
            · omega
          subst hj_eq
          by_cases hlt : pos - 1 - r + 1 + n < pos
          · have hnt := hmid n (by omega)
            rw [show pos - r + n = pos - 1 - r + 1 + n by omega] at hnt
            exact absurd (hres.2.2.2.symm.trans hnt) (by decide)
          · by_cases hgt : pos < pos - 1 - r + 1 + n
            · have hpt := hres.2.2.1 r (by omega)
              rw [show pos - 1 - r + 1 + r = pos by omega] at hpt
              exact absurd (hc.trans hpt) (by decide)
            · have hnr : n = r := by omega
              subst hnr
              have hm1 : (n % 3 == 1) = true := beq_iff_eq.mpr hres.1
              rw [hmod] at hm1
              exact Bool.noConfusion hm1

private def checkColsClosed (L : Nat) : List Nat → Bool
  | p2 :: p1 :: p0 :: rest =>
    let a0 := carry1Aux p2 p1 L false
    (carry1Aux p2 p1 L a0 == a0) && checkColsClosed L (p1 :: p0 :: rest)
  | _ => true

private theorem checkColsClosed_spec (L : Nat) :
    ∀ (cs : List Nat), checkColsClosed L cs = true →
      ∀ i, i + 2 < cs.length →
        let p2 := cs.getD i 0
        let p1 := cs.getD (i + 1) 0
        carry1Aux p2 p1 L (carry1Aux p2 p1 L false) = carry1Aux p2 p1 L false
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | [_, _], _, i, hi => by simp at hi; omega
  | p2 :: p1 :: p0 :: rest, h, i, hi => by
    unfold checkColsClosed at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      exact checkColsClosed_spec L (p1 :: p0 :: rest) h.2 i (by simp at hi ⊢; omega)

private def checkInteriorNonWhite (L : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | _ :: rest => (rest.dropLast).all (fun c => (c % 2 ^ L) != 0)

private theorem exists_testBit_of_mod_ne_zero {c L : Nat} (h : c % 2 ^ L ≠ 0) :
    ∃ t, t < L ∧ c.testBit t = true := by
  refine Classical.byContradiction fun hno => h ?_
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases ht : t < L
  · rw [decide_eq_true ht, Bool.true_and]
    cases hb : c.testBit t
    · rfl
    · exact absurd ⟨t, ht, hb⟩ hno
  · simp [ht]

private theorem checkInteriorNonWhite_spec (L : Nat) :
    ∀ (cs : List Nat), checkInteriorNonWhite L cs = true →
      ∀ i, 0 < i → i + 1 < cs.length → (cs.getD i 0) % 2 ^ L ≠ 0
  | [], _, i, _, hi => by simp at hi
  | [_], _, i, _, hi => by simp at hi
  | y :: x :: xs, h, 0, hi0, _ => by omega
  | y :: x :: xs, h, k + 1, _, hi => by
    change ((x :: xs).dropLast).all (fun c => (c % 2 ^ L) != 0) = true at h
    have hk_dl : k < (x :: xs).dropLast.length := by simp at hi ⊢; omega
    have hk_rest : k < (x :: xs).length := by simp at hi ⊢; omega
    have hmem : (x :: xs).dropLast[k] ∈ (x :: xs).dropLast := List.getElem_mem hk_dl
    have hok := List.all_eq_true.mp h _ hmem
    have hget : (y :: x :: xs).getD (k + 1) 0 = (x :: xs).dropLast[k] := by
      rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_rest,
        Option.getD_some]
      exact (List.getElem_dropLast (i := k) hk_dl).symm
    rw [hget]
    exact bne_iff_ne.mp hok

private def checkSharpWitness (e x steps sLast : Nat) : Bool :=
  let L := 2 * 2 ^ e
  let cs := stripCols e x steps
  decide (1 ≤ steps) &&
  decide (sLast < L) &&
  checkColsClosed L cs &&
  checkInteriorNonWhite L cs &&
  !(scanCatch sLast (cs.tail.take (steps - 1)) 0) &&
  (List.range L).all (fun s => scanCatch s cs.tail 0)

private theorem sharpCaptureWitness_of_check {e x steps sLast : Nat}
    (hc : checkSharpWitness e x steps sLast = true) :
    SharpCaptureWitness e x steps sLast := by
  let P := 2 ^ e
  let L := 2 * P
  have hP : 0 < P := Nat.two_pow_pos e
  have hL : 0 < L := by omega
  let cs := stripCols e x steps
  obtain ⟨hlen, hget⟩ := stripCols_spec e x steps
  have hcs_len : cs.length = steps + 1 := hlen
  unfold checkSharpWitness at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hsteps1, hsLastL⟩, hclosed⟩, hnw⟩, hnoCatch⟩, hallCatch⟩ := hc
  have hwhite0 : White (witnessStrip e x) 0 := fun t => by
    simp [witnessStrip, stripCol, stripPair]
  have hanti1 : ∀ t, witnessStrip e x 1 (t + P) = !(witnessStrip e x 1 t) :=
    witnessStrip_anti_one e x
  have hper : ∀ i, PeriodFrom (witnessStrip e x i) 0 L := fun i t _ => by
    simp [witnessStrip, L, P, Nat.add_mod_right]
  have hrec : ∀ i, i + 2 ≤ steps → ∀ t,
      witnessStrip e x (i + 2) (t + 1) =
        xor (witnessStrip e x i t) (witnessStrip e x (i + 1) t || witnessStrip e x (i + 2) t) := by
    intro i hi t
    have hcl := checkColsClosed_spec L cs hclosed i (by omega)
    dsimp only at hcl
    rw [hget i (by omega), hget (i + 1) (by omega)] at hcl
    have hcol2 := stripCol_succ_succ e x i
    change (stripCol e x (i + 2)).testBit ((t + 1) % L) =
      xor ((stripCol e x i).testBit (t % L))
        ((stripCol e x (i + 1)).testBit (t % L) || (stripCol e x (i + 2)).testBit (t % L))
    rw [hcol2]
    exact nextCol1_step hL hcl t
  have hinterior : ∀ i, 0 < i → i < steps → ¬ White (witnessStrip e x) i := by
    intro i hi0 hi hw
    have hne := checkInteriorNonWhite_spec L cs hnw i hi0 (by omega)
    rw [hget i (by omega)] at hne
    obtain ⟨t, htL, htb⟩ := exists_testBit_of_mod_ne_zero hne
    have hwt := hw t
    dsimp only [L, P] at htL
    simp only [witnessStrip, Nat.mod_eq_of_lt htL] at hwt
    exact Bool.noConfusion (hwt.symm.trans htb)
  have htail_len : cs.tail.length = steps := by
    rw [List.length_tail, hcs_len]; omega
  have htail_get : ∀ k, k < steps → cs.tail.getD k 0 = stripCol e x (k + 1) := by
    intro k hk
    rw [getD_tail]
    exact hget (k + 1) (by omega)
  have hnc : ¬ Catch (witnessStrip e x) 0 (steps - 1) sLast := by
    rintro ⟨j, n, _, hjn, hres⟩
    have htake_len : (cs.tail.take (steps - 1)).length = steps - 1 := by
      rw [List.length_take, htail_len]; omega
    have htake_get : ∀ k, k < (cs.tail.take (steps - 1)).length →
        ((cs.tail.take (steps - 1)).getD k 0).testBit sLast = witnessStrip e x (1 + k) sLast := by
      intro k hk
      rw [htake_len] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, ← List.getD_eq_getElem?_getD,
        htail_get k (by omega)]
      simp [witnessStrip, Nat.mod_eq_of_lt hsLastL, show 1 + k = k + 1 by omega]
    exact scanCatch_complete sLast (fun i => witnessStrip e x i sLast)
      (cs.tail.take (steps - 1)) 1 0 htake_get (by decide) (hwhite0 sLast) (fun _ hu => by omega)
      hnoCatch j n (by omega) (by rw [htake_len]; omega) hres
  have hall : ∀ s, Catch (witnessStrip e x) 0 steps s := by
    intro s
    let s' := s % L
    have hs'L : s' < L := Nat.mod_lt s hL
    have hscan := hallCatch s' hs'L
    have hcs_get : ∀ k, k < cs.tail.length →
        (cs.tail.getD k 0).testBit s' = witnessStrip e x (1 + k) s' := by
      intro k hk
      rw [htail_len] at hk
      rw [htail_get k hk]
      dsimp only [L, P] at hs'L
      simp [witnessStrip, Nat.mod_eq_of_lt hs'L, show 1 + k = k + 1 by omega]
    obtain ⟨j, n, _, hjn, hres⟩ :=
      scanCatch_sound s' (fun i => witnessStrip e x i s') cs.tail 1 0 hcs_get (by decide)
        (hwhite0 s') (fun _ hu => by omega) hscan
    have hmod_eq : ∀ i, witnessStrip e x i s' = witnessStrip e x i s := fun i => by
      simp [witnessStrip, s', L, P]
    refine ⟨j, n, Nat.zero_le _, by rw [htail_len] at hjn; omega, hres.1,
      (hmod_eq j).symm.trans hres.2.1,
      fun k hk => (hmod_eq _).symm.trans (hres.2.2.1 k hk),
      (hmod_eq _).symm.trans hres.2.2.2⟩
  exact ⟨hwhite0, hanti1, hper, hrec, hinterior, hnc, hall⟩

private theorem chk_sharp_e0 : checkSharpWitness 0 0x0 5 1 = true := by decide +kernel
private theorem chk_sharp_e1 : checkSharpWitness 1 0x0 12 3 = true := by decide +kernel
private theorem chk_sharp_e2 : checkSharpWitness 2 0x2 33 7 = true := by decide +kernel
private theorem chk_sharp_e3 : checkSharpWitness 3 0x18 43 4 = true := by decide +kernel
private theorem chk_sharp_e4 : checkSharpWitness 4 0x0b8c 69 21 = true := by decide +kernel
private theorem chk_sharp_e5 : checkSharpWitness 5 0x07638b08 152 13 = true := by decide +kernel
private theorem chk_sharp_e6 : checkSharpWitness 6 0x249dc1f7f06cdd20 154 50 = true := by decide +kernel

/-- Capture-step witness at `e = 5` (`L = 64`, 152 steps):
the anti-periodic 64-periodic driver `x_lsb = 0x07638b08` (`min_rot_msb = 0x077971c8`,
`prefix17 = 3826`, `lane14 = 2503`) generates a valid 64-periodic Rule 30 strip from white
column 0 that stays non-white across `1 .. 152`, has no `Reset` in `0 .. 151` at tick 13,
and catches every tick `s : Nat` in `0 .. 152` (checked with `decide +kernel`). -/
theorem sharp_152_steps_e5 :
    SharpCaptureWitness 5 0x07638b08 152 13 ∧ ¬ White (witnessStrip 5 0x07638b08) 152 := by
  refine ⟨sharpCaptureWitness_of_check chk_sharp_e5, ?_⟩
  have h152 : (stripCol 5 0x07638b08 152) % 2 ^ 64 ≠ 0 := by decide +kernel
  intro hw
  obtain ⟨t, htL, htb⟩ := exists_testBit_of_mod_ne_zero h152
  have hwt := hw t
  simp only [witnessStrip, show 2 * 2 ^ 5 = 64 from rfl, Nat.mod_eq_of_lt htL] at hwt
  exact Bool.noConfusion (hwt.symm.trans htb)

/-- Capture-step witness at `e = 6` (`L = 128`, 154 steps):
the anti-periodic 128-periodic driver `x_lsb = 0x249dc1f7f06cdd20` generates a valid
128-periodic Rule 30 strip from white column 0 that stays non-white across `1 .. 154`,
has no `Reset` in `0 .. 153` at tick 50, and catches every tick `s : Nat` in `0 .. 154`
(checked with `decide +kernel`). -/
theorem sharp_154_steps_e6 :
    SharpCaptureWitness 6 0x249dc1f7f06cdd20 154 50 ∧ ¬ White (witnessStrip 6 0x249dc1f7f06cdd20) 154 := by
  refine ⟨sharpCaptureWitness_of_check chk_sharp_e6, ?_⟩
  have h154 : (stripCol 6 0x249dc1f7f06cdd20 154) % 2 ^ 128 ≠ 0 := by decide +kernel
  intro hw
  obtain ⟨t, htL, htb⟩ := exists_testBit_of_mod_ne_zero h154
  have hwt := hw t
  simp only [witnessStrip, show 2 * 2 ^ 6 = 128 from rfl, Nat.mod_eq_of_lt htL] at hwt
  exact Bool.noConfusion (hwt.symm.trans htb)

/-- Capture-step witnesses for `e = 0..5` (`5, 12, 33, 43, 69, 152` steps):
each exponent `e ∈ {0, 1, 2, 3, 4, 5}` attains its maximum capture step count
`(5, 12, 33, 43, 69, 152)` on an explicit periodic strip witness (checked with `decide +kernel`). -/
theorem sharp_steps_e0_to_e5 :
    SharpCaptureWitness 0 0x0 5 1 ∧
    SharpCaptureWitness 1 0x0 12 3 ∧
    SharpCaptureWitness 2 0x2 33 7 ∧
    SharpCaptureWitness 3 0x18 43 4 ∧
    SharpCaptureWitness 4 0x0b8c 69 21 ∧
    SharpCaptureWitness 5 0x07638b08 152 13 :=
  ⟨sharpCaptureWitness_of_check chk_sharp_e0,
   sharpCaptureWitness_of_check chk_sharp_e1,
   sharpCaptureWitness_of_check chk_sharp_e2,
   sharpCaptureWitness_of_check chk_sharp_e3,
   sharpCaptureWitness_of_check chk_sharp_e4,
   sharpCaptureWitness_of_check chk_sharp_e5⟩

/-- Capture-step witnesses for `e = 0..6` (`5, 12, 33, 43, 69, 152, 154` steps):
extends `sharp_steps_e0_to_e5` with the `e = 6` (`L = 128`, 154 steps, tick 50)
periodic strip witness `0x249dc1f7f06cdd20` (checked with `decide +kernel`). -/
theorem sharp_steps_e0_to_e6 :
    SharpCaptureWitness 0 0x0 5 1 ∧
    SharpCaptureWitness 1 0x0 12 3 ∧
    SharpCaptureWitness 2 0x2 33 7 ∧
    SharpCaptureWitness 3 0x18 43 4 ∧
    SharpCaptureWitness 4 0x0b8c 69 21 ∧
    SharpCaptureWitness 5 0x07638b08 152 13 ∧
    SharpCaptureWitness 6 0x249dc1f7f06cdd20 154 50 :=
  ⟨sharpCaptureWitness_of_check chk_sharp_e0,
   sharpCaptureWitness_of_check chk_sharp_e1,
   sharpCaptureWitness_of_check chk_sharp_e2,
   sharpCaptureWitness_of_check chk_sharp_e3,
   sharpCaptureWitness_of_check chk_sharp_e4,
   sharpCaptureWitness_of_check chk_sharp_e5,
   sharpCaptureWitness_of_check chk_sharp_e6⟩

/-- Checker fuel cutoffs for `e = 0..5` (`5, 12, 33, 43, 69, 152`):
the bit-sliced checker `check` transitions from `false` to `true` at
`5, 12, 33, 43, 69` for `e = 0..4`, and `checkPrefix17` (starting at
column 3, offset 2) transitions from `false` to `true` at `149 → 150` (`152 = 2 + 150`
columns) on prefix 3826 (checked with `decide +kernel`). -/
theorem check_sharp_fuel_e0_to_e5 :
    (check 0 4 0 0 = false ∧ check 0 5 0 0 = true) ∧
    (check 1 11 1 0 = false ∧ check 1 12 1 0 = true) ∧
    (check 2 32 3 0 = false ∧ check 2 33 3 0 = true) ∧
    (check 3 42 7 0 = false ∧ check 3 43 7 0 = true) ∧
    (check 4 68 15 0 = false ∧ check 4 69 15 0 = true) ∧
    (Rule30Certificates.DoublingLanesE5.checkPrefix17 3826 149 = false ∧
      Rule30Certificates.DoublingLanesE5.checkPrefix17 3826 150 = true) :=
  ⟨⟨by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel⟩,
   ⟨Rule30Certificates.DoublingLanesE5.checkPrefix17_3826_149_false,
    Rule30Certificates.DoublingLanesE5.checkPrefix17_3826_150_true⟩⟩


end Ruliology.CellularAutomata.Rule30DoublingLanes
