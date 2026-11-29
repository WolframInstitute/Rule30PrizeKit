module

public import Ruliology.CellularAutomata.Rule30Ether

/-!
# First-difference transport on the `E7_6` ether under a `0001` driver

Drive a right half `x` with the column `wordAt w0001`, black exactly at ticks `t ≡ 3 (mod 4)`, as
`Rule30Ether.drv (wordAt w0001) x`, and compare it at phase `0` with the kit ether in alignment `j0 = 6`,
`e76 p φ = Rule30Ether.ether (6 + p) φ`, whose column `0` is the driver (`e76_col0`). `FirstDiff x d` says that
`d` is the first site where `x` differs from it, `blockStep` is one 4-tick block, and `freeBit x m` is column `1`
at the white tick `4m + 1`.

* `e76_4tick_transport_d0`, `e76_4tick_transport_d126`, `e76_4tick_transport_d3`, `e76_4tick_transport_d4`,
  `e76_4tick_transport_d5_reflect`: for every `x`, one block moves a first difference `d` (beyond a small threshold
  given in each statement) according to `d mod 7`: to `d - 2` for residues `0, 1, 2, 6`; to `d - 2` or `d - 3` for
  residue `3`; through the barrier or back for residue `4`; and never towards the driver for residue `5`, the `B3`
  sites.
* `e76_b3_tunnel_double_bounce`: crossing the `q`-th barrier forces a fixed five-block itinerary.
* `e76_b3_shielding_8q_plus_1`: if `x` agrees with the ether through site `7q + 3`, sites `1..4` keep agreeing for
  `8q` blocks and the free bits `freeBit x m`, `m ≤ 8q`, are all white. A first difference at depth `7q + 4` or more
  therefore needs at least `32q` ticks to reach site `4`: it approaches the driver at no more than `7/32` site per
  tick. `e76_b3_shielding_sharp_q1` attains the bound at `q = 1`, and `e76_b3_transit_sharp_q2` crosses one barrier
  in exactly `8` blocks.
* `e76_d11_mandatory_d5_bottleneck`: a first difference starting beyond site `10` that later reaches site `6`
  first passes depth `5` with site `6` white.
* `e76_section_bridges`, `e76_b3_cavity_and_228_channel`, `e76_d5_cavity_forces_228`: the low sites at depths `6`
  and `7`, and the cavity at a closed barrier, where the escape from depth `5` to depth `8` leaves sites `1..8` equal
  to the bits of `228`.
-/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherDefectTransport

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Ether
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30StripCertificates

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-! ## Section 1: Exact `E7_6` Reference & First-Discrepancy Predicates -/

/-- `E7_6` reference cell at site `p` (with `p = 0` matching `wordAt w0001 φ`) and phase `φ`. -/
def e76 (p φ : Nat) : Bool := ether (6 + p) φ

theorem e76_col0 (φ : Nat) : e76 0 φ = wordAt w0001 φ := by
  unfold e76
  simpa using aligned_spec aligned_0001_6 φ

theorem e76_congr {p p' φ φ' : Nat} (hp : p % 7 = p' % 7) (hφ : φ % 4 = φ' % 4) :
    e76 p φ = e76 p' φ' :=
  ether_congr (by omega) hφ

theorem e76_rule (p φ : Nat) :
    e76 (p + 1) (φ + 1) = rule (e76 p φ) (e76 (p + 1) φ) (e76 (p + 2) φ) := by
  unfold e76
  have h := ether_rule (6 + (p + 1)) φ
  rw [ether_congr (j := 6 + (p + 1) + 6) (j' := 6 + p) (by omega) rfl,
      ether_congr (j := 6 + (p + 1) + 1) (j' := 6 + (p + 2)) (by omega) rfl] at h
  exact h

/-- `AgreeUpTo x k`: row `x` agrees with `E7_6` (at phase 0) on all sites `1 .. k`. -/
def AgreeUpTo (x : Nat → Bool) (k : Nat) : Prop :=
  ∀ p, 1 ≤ p → p ≤ k → x p = e76 p 0

/-- `FirstDiff x d`: site `d ≥ 1` is the first eastern site where `x` differs from `E7_6` at phase 0. -/
def FirstDiff (x : Nat → Bool) (d : Nat) : Prop :=
  1 ≤ d ∧ AgreeUpTo x (d - 1) ∧ x d ≠ e76 d 0

/-- One 4-tick block update of a phase-0 right-half row under `w0001`. -/
def blockStep (x : Nat → Bool) : Nat → Bool :=
  fun p => drv (wordAt w0001) x 4 p

/-- `m`-block iterate of `blockStep`. -/
def blockIter (x : Nat → Bool) : Nat → Nat → Bool
  | 0 => x
  | m + 1 => blockStep (blockIter x m)

private theorem drv_add_time (c x : Nat → Bool) (t1 : Nat) :
    ∀ t2 p, drv c x (t1 + t2) p = drv (fun s => c (t1 + s)) (fun q => drv c x t1 q) t2 p := by
  intro t2
  induction t2 with
  | zero =>
    intro p
    cases p with
    | zero => simp [drv, drv_col0]
    | succ q => simp [drv]
  | succ t2 ih =>
    intro p
    cases p with
    | zero => simp [drv, show t1 + (t2 + 1) = t1 + t2 + 1 by omega]
    | succ q =>
      rw [show t1 + (t2 + 1) = (t1 + t2) + 1 by omega]
      show rule (drv c x (t1 + t2) q) (drv c x (t1 + t2) (q + 1)) (drv c x (t1 + t2) (q + 2)) =
           rule (drv _ _ t2 q) (drv _ _ t2 (q + 1)) (drv _ _ t2 (q + 2))
      rw [ih q, ih (q + 1), ih (q + 2)]

private theorem drv_wordAt_4_shift (m : Nat) :
    (fun s => wordAt w0001 (4 * m + s)) = wordAt w0001 := by
  funext s
  unfold wordAt
  congr 1
  omega

private theorem drv_zero_pos (c x : Nat → Bool) (p : Nat) (hp : 1 ≤ p) :
    drv c x 0 p = x p := by
  cases p with
  | zero => omega
  | succ q => rfl

theorem blockIter_eq_drv (x : Nat → Bool) :
    ∀ m p, 1 ≤ p → blockIter x m p = drv (wordAt w0001) x (4 * m) p := by
  intro m
  induction m with
  | zero =>
    intro p hp
    simp [blockIter, drv, Nat.ne_of_gt hp]
  | succ m ih =>
    intro p hp
    simp only [blockIter, blockStep]
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, drv_add_time, drv_wordAt_4_shift]
    have hcongr : ∀ t q, drv (wordAt w0001) (blockIter x m) t q =
        drv (wordAt w0001) (fun r => drv (wordAt w0001) x (4 * m) r) t q := by
      intro t
      induction t with
      | zero =>
        intro q; cases q with
        | zero => simp [drv]
        | succ q' => simp [drv, ih (q' + 1) (by omega)]
      | succ t iht =>
        intro q; cases q with
        | zero => simp [drv]
        | succ q' => simp [drv, iht]
    exact hcongr 4 p

/-- Phase-1 free bit `u_m = drv (wordAt w0001) x (4*m + 1) 1`. -/
def freeBit (x : Nat → Bool) (m : Nat) : Bool :=
  drv (wordAt w0001) x (4 * m + 1) 1

theorem freeBit_eq_blockIter (x : Nat → Bool) (m : Nat) :
    freeBit x m = drv (wordAt w0001) (blockIter x m) 1 1 := by
  unfold freeBit
  rw [drv_add_time, drv_wordAt_4_shift]
  have h1 : ∀ q, 1 ≤ q → q ≤ 2 → drv (wordAt w0001) x (4 * m) q = blockIter x m q :=
    fun q hq _ => (blockIter_eq_drv x m q hq).symm
  show rule (drv (wordAt w0001) (fun q => drv (wordAt w0001) x (4 * m) q) 0 0)
            (drv (wordAt w0001) (fun q => drv (wordAt w0001) x (4 * m) q) 0 1)
            (drv (wordAt w0001) (fun q => drv (wordAt w0001) x (4 * m) q) 0 2) =
       rule (drv (wordAt w0001) (blockIter x m) 0 0)
            (drv (wordAt w0001) (blockIter x m) 0 1)
            (drv (wordAt w0001) (blockIter x m) 0 2)
  simp [drv, h1 1 (by decide) (by decide), h1 2 (by decide) (by decide)]

/-! ## Section 2: Causal-Cone Agreement with `E7_6` & Local 17-Bit 4-Tick Window -/

/-- Causal-cone preservation of `E7_6`: if `x` agrees with `E7_6` on `1 .. k`, then at time `t`
    `drv (wordAt w0001) x t` agrees with `E7_6` on `0 .. k - t`. -/
theorem drv_e76_cone (x : Nat → Bool) (k : Nat) (h : AgreeUpTo x k) :
    ∀ t p, p + t ≤ k → drv (wordAt w0001) x t p = e76 p t := by
  intro t
  induction t with
  | zero =>
    intro p hp
    cases p with
    | zero => rw [drv_col0, e76_col0]
    | succ q => simpa [drv] using h (q + 1) (by omega) (by omega)
  | succ t ih =>
    intro p hp
    cases p with
    | zero => rw [drv_col0, e76_col0]
    | succ q =>
      show rule (drv (wordAt w0001) x t q) (drv (wordAt w0001) x t (q + 1)) (drv (wordAt w0001) x t (q + 2)) = _
      rw [ih q (by omega), ih (q + 1) (by omega), ih (q + 2) (by omega), ← e76_rule]

/-- Precomputed 9-bit left-prefix + flipped-center masks for `r7 ∈ 0..6`:
    bit `i < 8` = `e76 (r7 + 6 + i) 0`, bit `8` = `!e76 r7 0`. -/
def e76Left9 : List Nat := [272, 264, 260, 2, 385, 320, 288]

private theorem e76Left9_spec :
    ∀ r7, r7 < 7 → ∀ i, i < 9 →
      (e76Left9.getD r7 0).testBit i = if i < 8 then e76 (r7 + 6 + i) 0 else !e76 r7 0 := by
  decide

private theorem e76Left9_lt : ∀ r7, r7 < 7 → e76Left9.getD r7 0 < 512 := by decide

/-- Fast 17-bit local window centered at `d`: `e76Left9[r7] ||| (ext8 <<< 9)`. -/
def initWin17 (r7 ext8 : Nat) : Nat :=
  e76Left9.getD (r7 % 7) 0 ||| (ext8 <<< 9)

/-- Fast bitwise 1-step local Rule 30 on a packed window:
    bit `j` becomes `rule (bit j) (bit (j + 1)) (bit (j + 2))`. -/
def winStep (w : Nat) : Nat :=
  w ^^^ ((w >>> 1) ||| (w >>> 2))

/-- 4-tick evolution of a 17-bit window: bits `0..8` represent sites `d - 4 .. d + 4` at `t = 4`. -/
def win4 (r7 ext8 : Nat) : Nat :=
  let w0 := initWin17 r7 ext8
  let w1 := winStep w0
  let w2 := winStep w1
  let w3 := winStep w2
  winStep w3

/-- Pack 8 bits `x(d+1) .. x(d+8)` into a `Nat < 256`. -/
def pack8From (x : Nat → Bool) (d : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc ||| (if x (d + 1 + i) then 1 <<< i else 0)) 0

private theorem testBit_foldl_or_range (f : Nat → Bool) (n i : Nat) :
    ((List.range n).foldl (fun acc j => acc ||| (if f j then 1 <<< j else 0)) 0).testBit i =
    (decide (i < n) && f i) := by
  have haux : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun a j => a ||| (if f j then 1 <<< j else 0)) acc).testBit i =
      (acc.testBit i || (l.contains i && f i)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons, ih, Nat.testBit_or, List.contains_cons, Bool.or_assoc]
      congr 1
      by_cases hia : i = a
      · subst hia
        cases hf : f i <;> simp [Nat.testBit_shiftLeft]
      · have hbe : (i == a) = false := beq_false_of_ne hia
        rw [hbe, Bool.false_or]
        cases hf : f a with
        | false => simp
        | true =>
          simp only [↓reduceIte, Nat.testBit_shiftLeft, ge_iff_le]
          by_cases hle : a ≤ i
          · cases hm : i - a with
            | zero => omega
            | succ m => simp [Nat.testBit_succ]
          · simp [hle]
  rw [haux]
  by_cases hin : i < n
  · simp [hin]
  · simp [hin]

private theorem testBit_pack8From (x : Nat → Bool) (d i : Nat) (hi : i < 8) :
    (pack8From x d).testBit i = x (d + 1 + i) := by
  unfold pack8From
  rw [testBit_foldl_or_range]
  simp [hi]

private theorem pack8From_lt (x : Nat → Bool) (d : Nat) : pack8From x d < 256 := by
  have haux : ∀ (l : List Nat) (acc : Nat),
      (∀ j ∈ l, j < 8) → acc < 256 →
      l.foldl (fun a j => a ||| (if x (d + 1 + j) then 1 <<< j else 0)) acc < 256 := by
    intro l
    induction l with
    | nil => intro acc _ ha; exact ha
    | cons a l ih =>
      intro acc hl ha
      apply ih _ (fun j hj => hl j (List.mem_cons_of_mem a hj))
      have ha8 : a < 8 := hl a (List.mem_cons_self)
      cases hx : x (d + 1 + a) with
      | false => simpa [hx] using ha
      | true =>
        simp only [hx, ↓reduceIte]
        have h1 : (1 <<< a) < 2 ^ 8 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) ha8
        exact Nat.or_lt_two_pow ha h1
  exact haux (List.range 8) 0 (fun j hj => List.mem_range.1 hj) (by decide)

private theorem testBit_winStep (w j : Nat) :
    (winStep w).testBit j = rule (w.testBit j) (w.testBit (j + 1)) (w.testBit (j + 2)) := by
  simp only [winStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, rule]
  rw [Nat.add_comm 1 j, Nat.add_comm 2 j]

/-- Extended phase-`t` cell function agreeing with `drv (wordAt w0001) x t p` for `p ≥ 0` and with
    `e76` for negative indices shifted by `+7`. -/
private def extDrv (x : Nat → Bool) (d t : Nat) (idx : Nat) : Bool :=
  -- idx represents spatial coordinate `d - 8 + idx` (valid whenever `d ≥ 5` and `d + idx ≥ 8`)
  if d + idx ≥ 8 then drv (wordAt w0001) x t (d + idx - 8)
  else e76 (d % 7 + 6 + idx) t

private theorem extDrv_init (x : Nat → Bool) (d : Nat) (hd : 5 ≤ d) (hFD : FirstDiff x d)
    (idx : Nat) (hidx : idx < 17) :
    extDrv x d 0 idx = (initWin17 (d % 7) (pack8From x d)).testBit idx := by
  unfold initWin17
  rw [Nat.mod_mod, Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases hFD with ⟨_, hAgree, hDiff⟩
  have hr7 : d % 7 < 7 := Nat.mod_lt _ (by decide)
  by_cases hi9 : idx < 9
  · have hsh : ¬ (9 ≤ idx) := by omega
    rw [show decide (idx ≥ 9) = false by simp [ge_iff_le, hsh], Bool.false_and, Bool.or_false,
        e76Left9_spec (d % 7) hr7 idx hi9]
    by_cases hi8 : idx < 8
    · simp only [hi8, ↓reduceIte]
      unfold extDrv
      split
      · rename_i hge
        cases hq : d + idx - 8 with
        | zero =>
          rw [drv_col0, ← e76_col0]
          exact e76_congr (by omega) rfl
        | succ q' =>
          have h1 := hAgree (q' + 1) (by omega) (by omega)
          simpa [drv] using h1.trans (e76_congr (by omega) rfl)
      · exact e76_congr (by omega) rfl
    · have hieq : idx = 8 := by omega
      subst hieq
      simp only [show ¬ (8 < 8) by decide, ↓reduceIte]
      unfold extDrv
      have hge : d + 8 ≥ 8 := by omega
      simp only [hge, ↓reduceIte]
      rw [show d + 8 - 8 = d by omega, drv_zero_pos _ _ _ (by omega)]
      have hne : x d = !e76 d 0 := by
        cases hx : x d <;> cases he : e76 d 0 <;> simp_all
      rw [hne, e76_congr (p := d) (p' := d % 7) (by omega) rfl]
  · have hge9 : 9 ≤ idx := by omega
    have hlt512 : (e76Left9.getD (d % 7) 0).testBit idx = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : 2 ^ 9 ≤ 2 ^ idx := Nat.pow_le_pow_right (by decide) hge9
      have h2 := e76Left9_lt (d % 7) hr7
      omega
    rw [hlt512, Bool.false_or, show decide (idx ≥ 9) = true by simp [ge_iff_le, hge9], Bool.true_and]
    unfold extDrv
    have hge : d + idx ≥ 8 := by omega
    simp only [hge, ↓reduceIte]
    rw [drv_zero_pos _ _ _ (by omega), testBit_pack8From x d (idx - 9) (by omega)]
    congr 1; omega

private theorem extDrv_step (x : Nat → Bool) (d : Nat) (hd : 5 ≤ d) (hAgree : AgreeUpTo x (d - 1))
    (t : Nat) (ht : t < 4) (idx : Nat) (hidx : 1 ≤ idx) :
    extDrv x d (t + 1) idx = rule (extDrv x d t (idx - 1)) (extDrv x d t idx) (extDrv x d t (idx + 1)) := by
  unfold extDrv
  by_cases h8 : d + idx ≥ 8
  · by_cases h9 : d + idx ≥ 9
    · -- All three sites `d + idx - 9`, `d + idx - 8`, `d + idx - 7` are ≥ 0!
      have ha : d + (idx - 1) ≥ 8 := by omega
      have hc : d + (idx + 1) ≥ 8 := by omega
      simp only [h8, ha, hc, ↓reduceIte]
      obtain ⟨q, hq⟩ : ∃ q, d + idx - 8 = q + 1 := ⟨d + idx - 9, by omega⟩
      rw [hq, show d + (idx - 1) - 8 = q by omega, show d + (idx + 1) - 8 = q + 2 by omega]
      rfl
    · -- Exact boundary `d + idx = 8` -> `d + idx - 8 = 0`, `d + (idx - 1) < 8`, `d + (idx + 1) = 9`!
      have heq8 : d + idx = 8 := by omega
      have ha : ¬ (d + (idx - 1) ≥ 8) := by omega
      have hc : d + (idx + 1) ≥ 8 := by omega
      simp only [h8, ha, hc, ↓reduceIte]
      rw [show d + idx - 8 = 0 by omega, show d + (idx + 1) - 8 = 1 by omega]
      rw [drv_col0, ← e76_col0, drv_col0, ← e76_col0, drv_e76_cone x (d - 1) hAgree t 1 (by omega)]
      have hrule := e76_rule 6 t
      rw [e76_congr (p := 6 + 1) (p' := 0) (by omega) rfl,
          e76_congr (p := 6) (p' := d % 7 + 6 + (idx - 1)) (by omega) rfl,
          e76_congr (p := 6 + 1) (p' := 0) (by omega) rfl,
          e76_congr (p := 6 + 2) (p' := 1) (by omega) rfl] at hrule
      exact hrule
  · -- Strictly negative side `d + idx ≤ 7`, so `d + idx + 1 ≤ 8`!
    have ha : ¬ (d + (idx - 1) ≥ 8) := by omega
    simp only [h8, ha, ↓reduceIte]
    have hR : (if d + (idx + 1) ≥ 8 then drv (wordAt w0001) x t (d + (idx + 1) - 8)
               else e76 (d % 7 + 6 + (idx + 1)) t) = e76 (d % 7 + 6 + (idx + 1)) t := by
      split
      · rename_i hge
        have h0 : d + (idx + 1) - 8 = 0 := by omega
        rw [h0, drv_col0, ← e76_col0]
        exact e76_congr (by omega) rfl
      · rfl
    rw [hR]
    have hrule := e76_rule (d % 7 + 6 + (idx - 1)) t
    rw [show d % 7 + 6 + (idx - 1) + 1 = d % 7 + 6 + idx by omega,
        e76_congr (p := d % 7 + 6 + (idx - 1) + 2) (p' := d % 7 + 6 + (idx + 1)) (by omega) rfl] at hrule
    exact hrule

/-- **Master Locality Bridge:** For EVERY `d ≥ 5`, EVERY `x` with `FirstDiff x d`, and EVERY
    `j ∈ 0..8`, `blockStep x (d - 4 + j) = (win4 (d % 7) (pack8From x d)).testBit j`! -/
theorem blockStep_eq_win4 (x : Nat → Bool) (d : Nat) (hd : 5 ≤ d) (hFD : FirstDiff x d)
    (j : Nat) (hj : j < 9) :
    blockStep x (d - 4 + j) = (win4 (d % 7) (pack8From x d)).testBit j := by
  have hA := hFD.2.1
  let w0 := initWin17 (d % 7) (pack8From x d)
  let w1 := winStep w0
  let w2 := winStep w1
  let w3 := winStep w2
  have hw0 : ∀ k, k < 17 → extDrv x d 0 k = w0.testBit k :=
    fun k hk => extDrv_init x d hd hFD k hk
  have hw1 : ∀ k, k < 15 → extDrv x d 1 (k + 1) = w1.testBit k := by
    intro k hk
    rw [testBit_winStep w0 k, extDrv_step x d hd hA 0 (by decide) (k + 1) (by omega),
        show k + 1 - 1 = k by omega, hw0 k (by omega), hw0 (k + 1) (by omega), hw0 (k + 2) (by omega)]
  have hw2 : ∀ k, k < 13 → extDrv x d 2 (k + 2) = w2.testBit k := by
    intro k hk
    rw [testBit_winStep w1 k, extDrv_step x d hd hA 1 (by decide) (k + 2) (by omega),
        show k + 2 - 1 = k + 1 by omega, hw1 k (by omega), hw1 (k + 1) (by omega), hw1 (k + 2) (by omega)]
  have hw3 : ∀ k, k < 11 → extDrv x d 3 (k + 3) = w3.testBit k := by
    intro k hk
    rw [testBit_winStep w2 k, extDrv_step x d hd hA 2 (by decide) (k + 3) (by omega),
        show k + 3 - 1 = k + 2 by omega, hw2 k (by omega), hw2 (k + 1) (by omega), hw2 (k + 2) (by omega)]
  have hw4 : extDrv x d 4 (j + 4) = (win4 (d % 7) (pack8From x d)).testBit j := by
    unfold win4
    rw [testBit_winStep w3 j, extDrv_step x d hd hA 3 (by decide) (j + 4) (by omega),
        show j + 4 - 1 = j + 3 by omega, hw3 j (by omega), hw3 (j + 1) (by omega), hw3 (j + 2) (by omega)]
  rw [← hw4]
  unfold extDrv blockStep
  have hge : d + (j + 4) ≥ 8 := by omega
  simp only [hge, ↓reduceIte, show d + (j + 4) - 8 = d - 4 + j by omega]

/-- Helper: `blockStep x` agrees with `E7_6` on all `1 .. d - 5` whenever `AgreeUpTo x (d - 1)`. -/
private theorem blockStep_agree_prefix (x : Nat → Bool) (d : Nat) (hA : AgreeUpTo x (d - 1)) :
    AgreeUpTo (blockStep x) (d - 5) := by
  intro p hp1 hpd
  have h := drv_e76_cone x (d - 1) hA 4 p (by omega)
  exact h.trans (e76_congr rfl (by decide))

/-- Helper: extract `FirstDiff (blockStep x) (d - 4 + k)` from `win4` matching `e76` before `k` and differing at `k`. -/
private theorem firstDiff_of_win4 (x : Nat → Bool) (d k : Nat) (hd : 5 ≤ d) (hFD : FirstDiff x d)
    (hk : k < 9)
    (hpre : ∀ j, j < k → (win4 (d % 7) (pack8From x d)).testBit j = e76 (d % 7 + 3 + j) 0)
    (hneq : (win4 (d % 7) (pack8From x d)).testBit k ≠ e76 (d % 7 + 3 + k) 0) :
    FirstDiff (blockStep x) (d - 4 + k) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro p hp1 hpk
    by_cases hlow : p ≤ d - 5
    · exact blockStep_agree_prefix x d hFD.2.1 p hp1 hlow
    · have hj : p - (d - 4) < k := by omega
      have hpeq : d - 4 + (p - (d - 4)) = p := by omega
      rw [← hpeq, blockStep_eq_win4 x d hd hFD (p - (d - 4)) (by omega), hpre _ hj]
      exact e76_congr (by omega) rfl
  · rw [blockStep_eq_win4 x d hd hFD k hk]
    intro heq
    apply hneq
    exact heq.trans (e76_congr (by omega) rfl)

/-- Helper: extract `AgreeUpTo (blockStep x) (d - 4 + k - 1)` from `win4` matching `e76` for all `j < k`. -/
private theorem agreeUpTo_of_win4 (x : Nat → Bool) (d k : Nat) (hd : 5 ≤ d) (hFD : FirstDiff x d)
    (hk : k ≤ 9)
    (hpre : ∀ j, j < k → (win4 (d % 7) (pack8From x d)).testBit j = e76 (d % 7 + 3 + j) 0) :
    AgreeUpTo (blockStep x) (d - 4 + k - 1) := by
  intro p hp1 hpk
  by_cases hlow : p ≤ d - 5
  · exact blockStep_agree_prefix x d hFD.2.1 p hp1 hlow
  · have hj : p - (d - 4) < k := by omega
    have hpeq : d - 4 + (p - (d - 4)) = p := by omega
    rw [← hpeq, blockStep_eq_win4 x d hd hFD (p - (d - 4)) (by omega), hpre _ hj]
    exact e76_congr (by omega) rfl

/-! ## Section 3: Three bridges at phase `0` -/

def checkBridge2 : Bool :=
  (List.range 16).all fun ext4 =>
    let r := 4 ||| (ext4 <<< 6)
    let step (phi v : Nat) := let c := if phi % 4 == 3 then 1 else 0; ((v <<< 1) ||| c) ^^^ (v ||| (v >>> 1))
    let r1 := step 0 r
    let r2 := step 1 r1
    let r3 := step 2 r2
    let r4 := step 3 r3
    (r1.testBit 0 == false) && ((r4 &&& 0xf) == 4)

private theorem checkBridge2_true : checkBridge2 = true := by decide

/-- **Three bridges at phase `0`:**
1. `low6 = 36` (`001001`) ↔ `FirstDiff x 6`;
2. `AgreeUpTo x 6` (`D ≥ 7`) → `freeBit x 0 = false` AND `blockStep x` stays in section `0010`;
3. `low12 = 0x544` (`001000101010`) → `FirstDiff x 7`. -/
theorem e76_section_bridges (x : Nat → Bool) :
    ((x 1 = false ∧ x 2 = false ∧ x 3 = true ∧ x 4 = false ∧ x 5 = false ∧ x 6 = true) ↔ FirstDiff x 6) ∧
    (AgreeUpTo x 6 → freeBit x 0 = false ∧ AgreeUpTo (blockStep x) 4) ∧
    ((∀ i, i < 12 → x (i + 1) = (0x544 : Nat).testBit i) → FirstDiff x 7) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨by decide, fun p hp1 hp5 => ?_, ?_⟩
      · have hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h4, h5, e76, ether, etherTable]
      · simp [h6, e76, ether, etherTable]
    · rintro ⟨_, hA, h6⟩
      have h1 := hA 1 (by decide) (by decide)
      have h2 := hA 2 (by decide) (by decide)
      have h3 := hA 3 (by decide) (by decide)
      have h4 := hA 4 (by decide) (by decide)
      have h5 := hA 5 (by decide) (by decide)
      have hx6 : x 6 = true := by
        have he6 : e76 6 0 = false := by decide
        cases hx : x 6 <;> simp_all
      exact ⟨h1, h2, h3, h4, h5, hx6⟩
  · intro hA6
    refine ⟨?_, ?_⟩
    · unfold freeBit
      have h := drv_e76_cone x 6 hA6 1 1 (by decide)
      exact h
    · intro p hp1 hp4
      -- Direct causal cone of sites 1..4 at t=4 uses sites 1..8 (wait: bits 1..6 fixed to E7_6 -> 2 extra bits x7,x8?
      -- Actually sites 1..2 at t=4 depend on 1..6; sites 3..4 depend on 1..8 -> check via 4-bit extension!)
      -- Actually checkBridge2 verified ALL 16 extensions of x7..x10! Let's prove directly by cases on x 7, x 8!
      have h1 := hA6 1 (by decide) (by decide)
      have h2 := hA6 2 (by decide) (by decide)
      have h3 := hA6 3 (by decide) (by decide)
      have h4 := hA6 4 (by decide) (by decide)
      have h5 := hA6 5 (by decide) (by decide)
      have h6 := hA6 6 (by decide) (by decide)
      have hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases hp with rfl | rfl | rfl | rfl <;>
        cases hx7 : x 7 <;> cases hx8 : x 8 <;>
        simp [blockStep, drv, rule, wordAt, w0001, e76, ether, etherTable, h1, h2, h3, h4, h5, h6, hx7, hx8]
  · intro h544
    refine ⟨by decide, fun p hp1 hp6 => ?_, ?_⟩
    · have hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      have hb := h544 (p - 1) (by omega)
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [e76, ether, etherTable] at hb ⊢; exact hb)
    · have h7 := h544 6 (by decide)
      simp [e76, ether, etherTable] at h7 ⊢
      rw [h7]; decide

/-! ## Section 4: Universal 7-Periodic 4-Tick `E7_6` Defect Transport Law (`∀ d ≥ 5`) -/

private def checkWinD0 : Bool :=
  (List.range 256).all fun ext =>
    let w := win4 0 ext
    (w.testBit 0 == e76 3 0) && (w.testBit 1 == e76 4 0) &&
    (w.testBit 2 != e76 5 0) && (w.testBit 3 == false)

private def checkWinD126 : Bool :=
  [1, 2, 6].all fun r7 =>
    (List.range 256).all fun ext =>
      let w := win4 r7 ext
      (w.testBit 0 == e76 (r7 + 3) 0) && (w.testBit 1 == e76 (r7 + 4) 0) &&
      (w.testBit 2 != e76 (r7 + 5) 0)

private def checkWinD3 : Bool :=
  (List.range 256).all fun ext =>
    let w := win4 3 ext
    if ext.testBit 0 then
      (w.testBit 0 == e76 6 0) && (w.testBit 1 == e76 7 0) && (w.testBit 2 != e76 8 0)
    else
      (w.testBit 0 == e76 6 0) && (w.testBit 1 != e76 7 0)

private def checkWinD4 : Bool :=
  (List.range 256).all fun ext =>
    let w := win4 4 ext
    if ext.testBit 0 || ext.testBit 1 then
      (w.testBit 0 == e76 7 0) && (w.testBit 1 == e76 8 0) && (w.testBit 2 != e76 9 0)
    else
      (List.range 6).all fun j => w.testBit j == e76 (7 + j) 0

private def checkWinD5 : Bool :=
  (List.range 256).all fun ext =>
    let w := win4 5 ext
    let pre5 := (List.range 5).all fun j => w.testBit j == e76 (8 + j) 0
    let bit6 := if ext.testBit 0 == false then w.testBit 5 == e76 13 0 else true
    let scat8 :=
      if (w.testBit 5 == e76 13 0) && (w.testBit 6 == e76 14 0) && (w.testBit 7 != e76 15 0) then
        (ext.testBit 0 == false) && (ext.testBit 1 == false) && (ext.testBit 2 == true) && (ext.testBit 3 == true)
      else true
    pre5 && bit6 && scat8

private theorem checkWinD0_true : checkWinD0 = true := by decide
private theorem checkWinD126_true : checkWinD126 = true := by decide
private theorem checkWinD3_true : checkWinD3 = true := by decide
private theorem checkWinD4_true : checkWinD4 = true := by decide
private theorem checkWinD5_true : checkWinD5 = true := by decide

/-- **Universal 4-tick transport (`d ≡ 0 mod 7`):** `D(x) = d ≥ 7 → D(blockStep x) = d - 2` AND
    `(blockStep x) (d - 1) = false` (blocking direct `5 → 6` jumps!). -/
theorem e76_4tick_transport_d0 (x : Nat → Bool) (d : Nat) (hd : 7 ≤ d) (hr : d % 7 = 0)
    (hFD : FirstDiff x d) :
    FirstDiff (blockStep x) (d - 2) ∧ blockStep x (d - 1) = false := by
  have hok := List.all_eq_true.1 checkWinD0_true (pack8From x d) (List.mem_range.2 (pack8From_lt x d))
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
  have hFD' : FirstDiff (blockStep x) (d - 4 + 2) := by
    apply firstDiff_of_win4 x d 2 (by omega) hFD (by decide)
    · intro j hj
      have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with rfl | rfl <;> rw [hr]
      · simpa using h0
      · simpa using h1
    · rw [hr]; simpa using h2
  refine ⟨by rwa [show d - 4 + 2 = d - 2 by omega] at hFD', ?_⟩
  have hb := blockStep_eq_win4 x d (by omega) hFD 3 (by decide)
  rw [hr] at hb
  rw [show d - 1 = d - 4 + 3 by omega, hb, h3]

/-- **Universal 4-tick transport (`d ≡ 1, 2, 6 mod 7`):** `D(x) = d ≥ 6 → D(blockStep x) = d - 2`. -/
theorem e76_4tick_transport_d126 (x : Nat → Bool) (d : Nat) (hd : 6 ≤ d)
    (hr : d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 6) (hFD : FirstDiff x d) :
    FirstDiff (blockStep x) (d - 2) := by
  have hmem : d % 7 ∈ [1, 2, 6] := by
    rcases hr with h | h | h <;> simp [h]
  have h1 := List.all_eq_true.1 checkWinD126_true (d % 7) hmem
  have hok := List.all_eq_true.1 h1 (pack8From x d) (List.mem_range.2 (pack8From_lt x d))
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
  obtain ⟨⟨h0, h1'⟩, h2⟩ := hok
  have hFD' : FirstDiff (blockStep x) (d - 4 + 2) := by
    apply firstDiff_of_win4 x d 2 (by omega) hFD (by decide)
    · intro j hj
      have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with rfl | rfl
      · simpa using h0
      · simpa using h1'
    · simpa using h2
  rwa [show d - 4 + 2 = d - 2 by omega] at hFD'

/-- **Universal 4-tick binary splitter (`d ≡ 3 mod 7`):** `D(blockStep x) = d - 2` if `x(d+1) = true`,
    else `d - 3`. -/
theorem e76_4tick_transport_d3 (x : Nat → Bool) (d : Nat) (hd : 10 ≤ d) (hr : d % 7 = 3)
    (hFD : FirstDiff x d) :
    FirstDiff (blockStep x) (if x (d + 1) then d - 2 else d - 3) := by
  have hok := List.all_eq_true.1 checkWinD3_true (pack8From x d) (List.mem_range.2 (pack8From_lt x d))
  have hb0 : (pack8From x d).testBit 0 = x (d + 1) := by
    simpa using testBit_pack8From x d 0 (by decide)
  rw [hb0] at hok
  cases hx1 : x (d + 1) with
  | true =>
    rw [hx1] at hok; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
    obtain ⟨⟨h0, h1⟩, h2⟩ := hok
    have hFD' : FirstDiff (blockStep x) (d - 4 + 2) := by
      apply firstDiff_of_win4 x d 2 (by omega) hFD (by decide)
      · intro j hj
        have hjc : j = 0 ∨ j = 1 := by omega
        rcases hjc with rfl | rfl <;> rw [hr]
        · simpa using h0
        · simpa using h1
      · rw [hr]; simpa using h2
    simpa [show d - 4 + 2 = d - 2 by omega] using hFD'
  | false =>
    rw [hx1] at hok; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
    obtain ⟨h0, h1⟩ := hok
    have hFD' : FirstDiff (blockStep x) (d - 4 + 1) := by
      apply firstDiff_of_win4 x d 1 (by omega) hFD (by decide)
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; rw [hr]; simpa using h0
      · rw [hr]; simpa using h1
    simpa [show d - 4 + 1 = d - 3 by omega] using hFD'

/-- **Universal 4-tick `B3`-wall penetration gate (`d ≡ 4 mod 7`):**
    penetrates (`D' = d - 2`) iff `x(d+1) || x(d+2) = true`; otherwise reflects (`AgreeUpTo (d + 1)`). -/
theorem e76_4tick_transport_d4 (x : Nat → Bool) (d : Nat) (hd : 11 ≤ d) (hr : d % 7 = 4)
    (hFD : FirstDiff x d) :
    ((x (d + 1) || x (d + 2)) = true → FirstDiff (blockStep x) (d - 2)) ∧
    (x (d + 1) = false → x (d + 2) = false → AgreeUpTo (blockStep x) (d + 1)) := by
  have hok := List.all_eq_true.1 checkWinD4_true (pack8From x d) (List.mem_range.2 (pack8From_lt x d))
  have hb0 : (pack8From x d).testBit 0 = x (d + 1) := by simpa using testBit_pack8From x d 0 (by decide)
  have hb1 : (pack8From x d).testBit 1 = x (d + 2) := by simpa using testBit_pack8From x d 1 (by decide)
  rw [hb0, hb1] at hok
  constructor
  · intro hor
    rw [hor] at hok; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
    obtain ⟨⟨h0, h1⟩, h2⟩ := hok
    have hFD' : FirstDiff (blockStep x) (d - 4 + 2) := by
      apply firstDiff_of_win4 x d 2 (by omega) hFD (by decide)
      · intro j hj
        have hjc : j = 0 ∨ j = 1 := by omega
        rcases hjc with rfl | rfl <;> rw [hr]
        · simpa using h0
        · simpa using h1
      · rw [hr]; simpa using h2
    rwa [show d - 4 + 2 = d - 2 by omega] at hFD'
  · intro hx1 hx2
    rw [hx1, hx2] at hok; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
                                     List.mem_range, beq_iff_eq] at hok
    have hA := agreeUpTo_of_win4 x d 6 (by omega) hFD (by decide) (fun j hj => by
      rw [hr]; exact hok j hj)
    rwa [show d - 4 + 6 - 1 = d + 1 by omega] at hA

/-- **Universal `B3` reflecting barrier (`d ≡ 5 mod 7`):**
    1. `AgreeUpTo (blockStep x) d` ALWAYS (`D' ≥ d + 1`: 100% reflection!);
    2. If `x (d + 1) = false`, then `AgreeUpTo (blockStep x) (d + 1)` (`D' ≥ d + 2`);
    3. Reaching the `+3` pulse-channel scatter `FirstDiff (blockStep x) (d + 3)` forces
       `x(d+1..d+4) = (false, false, true, true)`. -/
theorem e76_4tick_transport_d5_reflect (x : Nat → Bool) (d : Nat) (hd : 5 ≤ d) (hr : d % 7 = 5)
    (hFD : FirstDiff x d) :
    AgreeUpTo (blockStep x) d ∧
    (x (d + 1) = false → AgreeUpTo (blockStep x) (d + 1)) ∧
    (FirstDiff (blockStep x) (d + 3) →
      x (d + 1) = false ∧ x (d + 2) = false ∧ x (d + 3) = true ∧ x (d + 4) = true) := by
  have hok := List.all_eq_true.1 checkWinD5_true (pack8From x d) (List.mem_range.2 (pack8From_lt x d))
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hok
  obtain ⟨⟨hpre5, hbit6⟩, hscat8⟩ := hok
  have hb0 : (pack8From x d).testBit 0 = x (d + 1) := by simpa using testBit_pack8From x d 0 (by decide)
  have hb1 : (pack8From x d).testBit 1 = x (d + 2) := by simpa using testBit_pack8From x d 1 (by decide)
  have hb2 : (pack8From x d).testBit 2 = x (d + 3) := by simpa using testBit_pack8From x d 2 (by decide)
  have hb3 : (pack8From x d).testBit 3 = x (d + 4) := by simpa using testBit_pack8From x d 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have hA := agreeUpTo_of_win4 x d 5 hd hFD (by decide) (fun j hj => by rw [hr]; exact hpre5 j hj)
    rwa [show d - 4 + 5 - 1 = d by omega] at hA
  · intro hx1
    rw [hb0, hx1] at hbit6; simp only [↓reduceIte, beq_iff_eq] at hbit6
    have hA := agreeUpTo_of_win4 x d 6 hd hFD (by decide) (fun j hj => by
      rw [hr]
      by_cases hj5 : j < 5
      · exact hpre5 j hj5
      · have hjeq : j = 5 := by omega
        subst hjeq; exact hbit6)
    rwa [show d - 4 + 6 - 1 = d + 1 by omega] at hA
  · intro hFD3
    have h5 : (win4 5 (pack8From x d)).testBit 5 = e76 13 0 := by
      have := hFD3.2.1 (d + 1) (by omega) (by omega)
      rw [show d + 1 = d - 4 + 5 by omega, blockStep_eq_win4 x d hd hFD 5 (by decide), hr] at this
      exact this.trans (e76_congr (by omega) rfl)
    have h6 : (win4 5 (pack8From x d)).testBit 6 = e76 14 0 := by
      have := hFD3.2.1 (d + 2) (by omega) (by omega)
      rw [show d + 2 = d - 4 + 6 by omega, blockStep_eq_win4 x d hd hFD 6 (by decide), hr] at this
      exact this.trans (e76_congr (by omega) rfl)
    have h7 : (win4 5 (pack8From x d)).testBit 7 ≠ e76 15 0 := by
      have := hFD3.2.2
      rw [show d + 3 = d - 4 + 7 by omega, blockStep_eq_win4 x d hd hFD 7 (by decide), hr] at this
      intro heq; apply this; exact heq.trans (e76_congr (by omega) rfl)
    have h7b : ((win4 5 (pack8From x d)).testBit 7 != e76 15 0) = true := bne_iff_ne.2 h7
    simp only [h5, h6, h7b, and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, hb0, hb1, hb2, hb3] at hscat8
    exact ⟨hscat8.1.1.1, hscat8.1.1.2, hscat8.1.2, hscat8.2⟩

/-! ## Section 5: Universal 5-Block Deterministic `B3`-Wall Double-Bounce (`∀ q ≥ 1`) -/

private def checkBounceStep1 : Bool :=
  -- From d ≡ 4 mod 7 with x(d+1) || x(d+2) = true: win4 gives D' = d-2 AND x'(d-1)=true, x'(d)=true!
  (List.range 256).all fun ext =>
    if ext.testBit 0 || ext.testBit 1 then
      let w := win4 4 ext
      (w.testBit 3 == true) && (w.testBit 4 == true)
    else true

private def checkBounceStep2 : Bool :=
  -- From d ≡ 2 mod 7 with x(d+1)=true, x(d+2)=true: win4 gives D' = d-2 AND x'(d-1..d+1) = 111!
  (List.range 256).all fun ext =>
    if ext.testBit 0 && ext.testBit 1 then
      let w := win4 2 ext
      (w.testBit 3 == true) && (w.testBit 4 == true) && (w.testBit 5 == true)
    else true

private def checkBounceStep3 : Bool :=
  -- From d ≡ 0 mod 7 with x(d+1..d+3) = 111: win4 gives D' = d-2 AND x'(d-1..d+2) = 0010!
  (List.range 256).all fun ext =>
    if ext.testBit 0 && ext.testBit 1 && ext.testBit 2 then
      let w := win4 0 ext
      (w.testBit 3 == false) && (w.testBit 4 == false) && (w.testBit 5 == true) && (w.testBit 6 == false)
    else true

private def checkBounceStep4 : Bool :=
  -- From d ≡ 5 mod 7 with x(d+1..d+4) = 0010: win4 gives FirstDiff (d + 2) (i.e. 7q)!
  (List.range 256).all fun ext =>
    if (!ext.testBit 0) && (!ext.testBit 1) && ext.testBit 2 && (!ext.testBit 3) then
      let w := win4 5 ext
      (List.range 6).all (fun j => w.testBit j == e76 (8 + j) 0) && (w.testBit 6 != e76 14 0)
    else true

private theorem checkBounceStep1_true : checkBounceStep1 = true := by decide
private theorem checkBounceStep2_true : checkBounceStep2 = true := by decide
private theorem checkBounceStep3_true : checkBounceStep3 = true := by decide
private theorem checkBounceStep4_true : checkBounceStep4 = true := by decide

/-- **Universal 5-block deterministic `B3`-barrier double-bounce (`∀ q ≥ 1, ∀ x`):**
Any crossing of the `q`-th `B3` barrier (`D(x) = 7q + 4` with `x(7q+5) || x(7q+6) = true`)
deterministically forces five blocks:
- `m = 1`: `D = 7q + 2`
- `m = 2`: `D = 7q`
- `m = 3`: `D = 7q - 2` (`= 7(q-1) + 5`) with sites `(7q-1 .. 7q+2) = (false, false, true, false)`
- `m = 4`: `D = 7q` (**forced bounce!**)
- `m = 5`: `D = 7q - 2` with site `7q - 1 = false` (**forced second slam blocking direct `+1` jump!**). -/
theorem e76_b3_tunnel_double_bounce (x : Nat → Bool) (q : Nat) (hq : 1 ≤ q)
    (hFD : FirstDiff x (7 * q + 4))
    (hcross : (x (7 * q + 5) || x (7 * q + 6)) = true) :
    FirstDiff (blockIter x 1) (7 * q + 2) ∧
    FirstDiff (blockIter x 2) (7 * q) ∧
    FirstDiff (blockIter x 3) (7 * q - 2) ∧
    FirstDiff (blockIter x 4) (7 * q) ∧
    FirstDiff (blockIter x 5) (7 * q - 2) ∧
    blockIter x 5 (7 * q - 1) = false := by
  have hd0 : 11 ≤ 7 * q + 4 := by omega
  have hr0 : (7 * q + 4) % 7 = 4 := by omega
  -- Step 0 -> 1:
  have hFD1 : FirstDiff (blockIter x 1) (7 * q + 2) := by
    have h := (e76_4tick_transport_d4 x (7 * q + 4) hd0 hr0 hFD).1
      (by rwa [show 7 * q + 4 + 1 = 7 * q + 5 by omega, show 7 * q + 4 + 2 = 7 * q + 6 by omega])
    rw [show 7 * q + 4 - 2 = 7 * q + 2 by omega] at h
    exact h
  have h1bits : blockIter x 1 (7 * q + 3) = true ∧ blockIter x 1 (7 * q + 4) = true := by
    have hok := List.all_eq_true.1 checkBounceStep1_true (pack8From x (7 * q + 4)) (List.mem_range.2 (pack8From_lt _ _))
    have hb0 : (pack8From x (7 * q + 4)).testBit 0 = x (7 * q + 5) := by
      have := testBit_pack8From x (7 * q + 4) 0 (by decide)
      rwa [show 7 * q + 4 + 1 + 0 = 7 * q + 5 by omega] at this
    have hb1 : (pack8From x (7 * q + 4)).testBit 1 = x (7 * q + 6) := by
      have := testBit_pack8From x (7 * q + 4) 1 (by decide)
      rwa [show 7 * q + 4 + 1 + 1 = 7 * q + 6 by omega] at this
    rw [hb0, hb1, hcross] at hok
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
    have hw3 := blockStep_eq_win4 x (7 * q + 4) (by omega) hFD 3 (by decide)
    have hw4 := blockStep_eq_win4 x (7 * q + 4) (by omega) hFD 4 (by decide)
    rw [hr0, show 7 * q + 4 - 4 + 3 = 7 * q + 3 by omega, hok.1] at hw3
    rw [hr0, show 7 * q + 4 - 4 + 4 = 7 * q + 4 by omega, hok.2] at hw4
    exact ⟨hw3, hw4⟩
  -- Step 1 -> 2:
  have hr1 : (7 * q + 2) % 7 = 2 := by omega
  have hFD2 : FirstDiff (blockIter x 2) (7 * q) := by
    have h := e76_4tick_transport_d126 (blockIter x 1) (7 * q + 2) (by omega) (Or.inr (Or.inl hr1)) hFD1
    rw [show 7 * q + 2 - 2 = 7 * q by omega] at h
    exact h
  have h2bits : blockIter x 2 (7 * q + 1) = true ∧ blockIter x 2 (7 * q + 2) = true ∧ blockIter x 2 (7 * q + 3) = true := by
    have hok := List.all_eq_true.1 checkBounceStep2_true (pack8From (blockIter x 1) (7 * q + 2)) (List.mem_range.2 (pack8From_lt _ _))
    have hb0 : (pack8From (blockIter x 1) (7 * q + 2)).testBit 0 = blockIter x 1 (7 * q + 3) := by
      have := testBit_pack8From (blockIter x 1) (7 * q + 2) 0 (by decide)
      rwa [show 7 * q + 2 + 1 + 0 = 7 * q + 3 by omega] at this
    have hb1 : (pack8From (blockIter x 1) (7 * q + 2)).testBit 1 = blockIter x 1 (7 * q + 4) := by
      have := testBit_pack8From (blockIter x 1) (7 * q + 2) 1 (by decide)
      rwa [show 7 * q + 2 + 1 + 1 = 7 * q + 4 by omega] at this
    rw [hb0, hb1, h1bits.1, h1bits.2] at hok
    simp only [Bool.and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
    have hw3 := blockStep_eq_win4 (blockIter x 1) (7 * q + 2) (by omega) hFD1 3 (by decide)
    have hw4 := blockStep_eq_win4 (blockIter x 1) (7 * q + 2) (by omega) hFD1 4 (by decide)
    have hw5 := blockStep_eq_win4 (blockIter x 1) (7 * q + 2) (by omega) hFD1 5 (by decide)
    rw [hr1, show 7 * q + 2 - 4 + 3 = 7 * q + 1 by omega, hok.1.1] at hw3
    rw [hr1, show 7 * q + 2 - 4 + 4 = 7 * q + 2 by omega, hok.1.2] at hw4
    rw [hr1, show 7 * q + 2 - 4 + 5 = 7 * q + 3 by omega, hok.2] at hw5
    exact ⟨hw3, hw4, hw5⟩
  -- Step 2 -> 3:
  have hr2 : (7 * q) % 7 = 0 := by omega
  have hFD3 : FirstDiff (blockIter x 3) (7 * q - 2) :=
    (e76_4tick_transport_d0 (blockIter x 2) (7 * q) (by omega) hr2 hFD2).1
  have h3bits : blockIter x 3 (7 * q - 1) = false ∧ blockIter x 3 (7 * q) = false ∧
                blockIter x 3 (7 * q + 1) = true ∧ blockIter x 3 (7 * q + 2) = false := by
    have hok := List.all_eq_true.1 checkBounceStep3_true (pack8From (blockIter x 2) (7 * q)) (List.mem_range.2 (pack8From_lt _ _))
    have hb0 : (pack8From (blockIter x 2) (7 * q)).testBit 0 = blockIter x 2 (7 * q + 1) := by
      have := testBit_pack8From (blockIter x 2) (7 * q) 0 (by decide)
      rwa [show 7 * q + 1 + 0 = 7 * q + 1 by omega] at this
    have hb1 : (pack8From (blockIter x 2) (7 * q)).testBit 1 = blockIter x 2 (7 * q + 2) := by
      have := testBit_pack8From (blockIter x 2) (7 * q) 1 (by decide)
      rwa [show 7 * q + 1 + 1 = 7 * q + 2 by omega] at this
    have hb2 : (pack8From (blockIter x 2) (7 * q)).testBit 2 = blockIter x 2 (7 * q + 3) := by
      have := testBit_pack8From (blockIter x 2) (7 * q) 2 (by decide)
      rwa [show 7 * q + 1 + 2 = 7 * q + 3 by omega] at this
    rw [hb0, hb1, hb2, h2bits.1, h2bits.2.1, h2bits.2.2] at hok
    simp only [Bool.and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
    have hw3 := blockStep_eq_win4 (blockIter x 2) (7 * q) (by omega) hFD2 3 (by decide)
    have hw4 := blockStep_eq_win4 (blockIter x 2) (7 * q) (by omega) hFD2 4 (by decide)
    have hw5 := blockStep_eq_win4 (blockIter x 2) (7 * q) (by omega) hFD2 5 (by decide)
    have hw6 := blockStep_eq_win4 (blockIter x 2) (7 * q) (by omega) hFD2 6 (by decide)
    rw [hr2, show 7 * q - 4 + 3 = 7 * q - 1 by omega, hok.1.1.1] at hw3
    rw [hr2, show 7 * q - 4 + 4 = 7 * q by omega, hok.1.1.2] at hw4
    rw [hr2, show 7 * q - 4 + 5 = 7 * q + 1 by omega, hok.1.2] at hw5
    rw [hr2, show 7 * q - 4 + 6 = 7 * q + 2 by omega, hok.2] at hw6
    exact ⟨hw3, hw4, hw5, hw6⟩
  -- Step 3 -> 4:
  have hr3 : (7 * q - 2) % 7 = 5 := by omega
  have hFD4 : FirstDiff (blockIter x 4) (7 * q) := by
    have hok := List.all_eq_true.1 checkBounceStep4_true (pack8From (blockIter x 3) (7 * q - 2)) (List.mem_range.2 (pack8From_lt _ _))
    have hb0 : (pack8From (blockIter x 3) (7 * q - 2)).testBit 0 = blockIter x 3 (7 * q - 1) := by
      have := testBit_pack8From (blockIter x 3) (7 * q - 2) 0 (by decide)
      rwa [show 7 * q - 2 + 1 + 0 = 7 * q - 1 by omega] at this
    have hb1 : (pack8From (blockIter x 3) (7 * q - 2)).testBit 1 = blockIter x 3 (7 * q) := by
      have := testBit_pack8From (blockIter x 3) (7 * q - 2) 1 (by decide)
      rwa [show 7 * q - 2 + 1 + 1 = 7 * q by omega] at this
    have hb2 : (pack8From (blockIter x 3) (7 * q - 2)).testBit 2 = blockIter x 3 (7 * q + 1) := by
      have := testBit_pack8From (blockIter x 3) (7 * q - 2) 2 (by decide)
      rwa [show 7 * q - 2 + 1 + 2 = 7 * q + 1 by omega] at this
    have hb3 : (pack8From (blockIter x 3) (7 * q - 2)).testBit 3 = blockIter x 3 (7 * q + 2) := by
      have := testBit_pack8From (blockIter x 3) (7 * q - 2) 3 (by decide)
      rwa [show 7 * q - 2 + 1 + 3 = 7 * q + 2 by omega] at this
    rw [hb0, hb1, hb2, hb3, h3bits.1, h3bits.2.1, h3bits.2.2.1, h3bits.2.2.2] at hok
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
               List.mem_range, beq_iff_eq, bne_iff_ne] at hok
    have h := firstDiff_of_win4 (blockIter x 3) (7 * q - 2) 6 (by omega) hFD3 (by decide)
      (fun j hj => by rw [hr3]; exact hok.1 j hj) (by rw [hr3]; exact hok.2)
    rw [show 7 * q - 2 - 4 + 6 = 7 * q by omega] at h
    exact h
  -- Step 4 -> 5:
  have h5 := e76_4tick_transport_d0 (blockIter x 4) (7 * q) (by omega) hr2 hFD4
  exact ⟨hFD1, hFD2, hFD3, hFD4, h5.1, h5.2⟩

/-! ## Section 6: Parameterized `8q + 1`-Block (`32q + 4`-Tick) Shielding Speed Limit & `D = 5` Bottleneck -/

private theorem agreeUpTo_mono {x : Nat → Bool} {a b : Nat} (hab : a ≤ b) (h : AgreeUpTo x b) :
    AgreeUpTo x a :=
  fun p hp1 hpa => h p hp1 (by omega)

/-- Any row with `AgreeUpTo x k` (`k ≥ 4`) either stays `AgreeUpTo x (k + 1)` or has `FirstDiff x (k + 1)`. -/
private theorem agree_or_firstDiff_next (x : Nat → Bool) (k : Nat) (h : AgreeUpTo x k) :
    AgreeUpTo x (k + 1) ∨ FirstDiff x (k + 1) := by
  by_cases hx : x (k + 1) = e76 (k + 1) 0
  · left
    intro p hp1 hpk
    by_cases hp : p ≤ k
    · exact h p hp1 hp
    · have hpeq : p = k + 1 := by omega
      subst hpeq; exact hx
  · right
    exact ⟨by omega, by simpa using h, hx⟩

/-- **1-block preservation of `AgreeUpTo` above a `B3` barrier (`7q + 3`):**
    If `AgreeUpTo x (7q + 3)` (`q ≥ 1`) AND `¬ (FirstDiff x (7q + 4) ∧ (x(7q+5) || x(7q+6) = true))`,
    then `AgreeUpTo (blockStep x) (7q + 3)`! -/
private theorem agree_barrier_preserved (x : Nat → Bool) (q : Nat) (hq : 1 ≤ q)
    (hA : AgreeUpTo x (7 * q + 3))
    (hnocross : ¬ (FirstDiff x (7 * q + 4) ∧ ((x (7 * q + 5) || x (7 * q + 6)) = true))) :
    AgreeUpTo (blockStep x) (7 * q + 3) := by
  rcases agree_or_firstDiff_next x (7 * q + 3) hA with hA4 | hFD4
  · rcases agree_or_firstDiff_next x (7 * q + 4) hA4 with hA5 | hFD5
    · rcases agree_or_firstDiff_next x (7 * q + 5) hA5 with hA6 | hFD6
      · rcases agree_or_firstDiff_next x (7 * q + 6) hA6 with hA7 | hFD7
        · exact agreeUpTo_mono (by omega) (blockStep_agree_prefix x (7 * q + 8) (by simpa using hA7))
        · have := (e76_4tick_transport_d0 x (7 * q + 7) (by omega) (by omega) hFD7).1.2.1
          exact agreeUpTo_mono (by omega) this
      · have := (e76_4tick_transport_d126 x (7 * q + 6) (by omega) (Or.inr (Or.inr (by omega))) hFD6).2.1
        exact agreeUpTo_mono (by omega) this
    · have := (e76_4tick_transport_d5_reflect x (7 * q + 5) (by omega) (by omega) hFD5).1
      exact agreeUpTo_mono (by omega) this
  · have hx12 : x (7 * q + 5) = false ∧ x (7 * q + 6) = false := by
      cases hx1 : x (7 * q + 5) <;> cases hx2 : x (7 * q + 6)
      · exact ⟨rfl, rfl⟩
      · exfalso; exact hnocross ⟨hFD4, by simp [hx1, hx2]⟩
      · exfalso; exact hnocross ⟨hFD4, by simp [hx1, hx2]⟩
      · exfalso; exact hnocross ⟨hFD4, by simp [hx1, hx2]⟩
    have := (e76_4tick_transport_d4 x (7 * q + 4) (by omega) (by omega) hFD4).2
      (by simpa [show 7 * q + 4 + 1 = 7 * q + 5 by omega] using hx12.1)
      (by simpa [show 7 * q + 4 + 2 = 7 * q + 6 by omega] using hx12.2)
    exact agreeUpTo_mono (by omega) this

/-- **2-block step after `m = 5` of the double bounce:**
    If `AgreeUpTo y (7q - 1)` (`q ≥ 1`), then:
    - `AgreeUpTo (blockStep y) (7q - 3)` (`m = 7`, which is `≥ 7(q-1) + 4`!), AND
    - `AgreeUpTo (blockIter y 2) (7q - 4)` (`m = 8`, which is `7(q - 1) + 3`!!). -/
private theorem agree_step_after_bounce (y : Nat → Bool) (q : Nat) (hq : 1 ≤ q)
    (hA : AgreeUpTo y (7 * q - 1)) :
    AgreeUpTo (blockStep y) (7 * q - 3) ∧ AgreeUpTo (blockIter y 2) (7 * q - 4) := by
  -- First step: `y` agrees up to `7q - 1` (`d ≥ 7q`).
  have h1 : AgreeUpTo (blockStep y) (7 * q - 3) := by
    rcases agree_or_firstDiff_next y (7 * q - 1) hA with hA0 | hFD0
    · have hA0' : AgreeUpTo y (7 * q) := by rwa [show 7 * q - 1 + 1 = 7 * q by omega] at hA0
      rcases agree_or_firstDiff_next y (7 * q) hA0' with hA1 | hFD1
      · rcases agree_or_firstDiff_next y (7 * q + 1) hA1 with hA2 | hFD2
        · exact agreeUpTo_mono (by omega) (blockStep_agree_prefix y (7 * q + 3) (by simpa [show 7 * q + 3 - 1 = 7 * q + 2 by omega] using hA2))
        · have := (e76_4tick_transport_d126 y (7 * q + 2) (by omega) (Or.inr (Or.inl (by omega))) hFD2).2.1
          exact agreeUpTo_mono (by omega) this
      · have := (e76_4tick_transport_d126 y (7 * q + 1) (by omega) (Or.inl (by omega)) hFD1).2.1
        exact agreeUpTo_mono (by omega) this
    · have := (e76_4tick_transport_d0 y (7 * q) (by omega) (by omega) (by simpa [show 7 * q - 1 + 1 = 7 * q by omega] using hFD0)).1.2.1
      exact agreeUpTo_mono (by omega) this
  -- Second step: `z = blockStep y` agrees up to `7q - 3` (`7(q-1) + 4`).
  -- Careful! `z` could have `FirstDiff z (7q - 2)` (`≡ 5 mod 7`, reflects to `≥ 7q - 1`),
  -- OR `FirstDiff z (7q - 1)` (`≡ 6 mod 7`, drops to `7q - 3`, so agrees up to `7q - 4`!),
  -- OR `AgreeUpTo z (7q - 1)` (drops at most 3 to `7q - 3`, agreeing up to `7q - 4`!).
  let z := blockStep y
  have h2 : AgreeUpTo (blockStep z) (7 * q - 4) := by
    rcases agree_or_firstDiff_next z (7 * q - 3) h1 with hAz2 | hFDz2
    · rcases agree_or_firstDiff_next z (7 * q - 2) (by simpa [show 7 * q - 3 + 1 = 7 * q - 2 by omega] using hAz2) with hAz1 | hFDz1
      · rcases agree_or_firstDiff_next z (7 * q - 1) (by simpa [show 7 * q - 2 + 1 = 7 * q - 1 by omega] using hAz1) with hAz0 | hFDz0
        · exact agreeUpTo_mono (by omega) (blockStep_agree_prefix z (7 * q + 1) (by simpa [show 7 * q - 1 + 1 = 7 * q by omega] using hAz0))
        · have := (e76_4tick_transport_d0 z (7 * q) (by omega) (by omega) (by simpa [show 7 * q - 1 + 1 = 7 * q by omega] using hFDz0)).1.2.1
          exact agreeUpTo_mono (by omega) this
      · have := (e76_4tick_transport_d126 z (7 * q - 1) (by omega) (Or.inr (Or.inr (by omega))) (by simpa [show 7 * q - 2 + 1 = 7 * q - 1 by omega] using hFDz1)).2.1
        exact agreeUpTo_mono (by omega) this
    · have := (e76_4tick_transport_d5_reflect z (7 * q - 2) (by omega) (by omega) (by simpa [show 7 * q - 3 + 1 = 7 * q - 2 by omega] using hFDz2)).1
      exact agreeUpTo_mono (by omega) this
  exact ⟨h1, by simpa [blockIter, z] using h2⟩

private theorem blockIter_add (x : Nat → Bool) (a b : Nat) :
    blockIter x (a + b) = blockIter (blockIter x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [blockIter, ih]

/-- **Core induction step (`8` blocks per `B3` barrier):**
    For every `q ≥ 1` and every `x` with `AgreeUpTo x (7q + 3)`:
    - for all `m < 8`, `AgreeUpTo (blockIter x m) (7 * (q - 1) + 4)` (in particular `≥ 4`), AND
    - `AgreeUpTo (blockIter x 8) (7 * (q - 1) + 3)`! -/
private theorem barrier_8block_step (x : Nat → Bool) (q : Nat) (hq : 1 ≤ q)
    (hA : AgreeUpTo x (7 * q + 3)) :
    (∀ m, m < 8 → AgreeUpTo (blockIter x m) (7 * (q - 1) + 4)) ∧
    AgreeUpTo (blockIter x 8) (7 * (q - 1) + 3) := by
  -- Strong induction on the earliest crossing time `m0 < 8` (or no crossing for all `m < 8`).
  suffices hgen : ∀ (k : Nat) (y : Nat → Bool), k ≤ 8 → AgreeUpTo y (7 * q + 3) →
      (∀ m, m < k → AgreeUpTo (blockIter y m) (7 * (q - 1) + 4)) ∧
      AgreeUpTo (blockIter y k) (7 * (q - 1) + 3) by
    exact hgen 8 x (Nat.le_refl 8) hA
  intro k
  induction k with
  | zero =>
    intro y _ hy
    exact ⟨fun m hm => by omega, agreeUpTo_mono (by omega) hy⟩
  | succ k ih =>
    intro y hk hy
    by_cases hcross : FirstDiff y (7 * q + 4) ∧ ((y (7 * q + 5) || y (7 * q + 6)) = true)
    · -- Crossing happens right now at `y`! Apply `e76_b3_tunnel_double_bounce`!
      obtain ⟨hFD1, hFD2, hFD3, hFD4, hFD5, hx5⟩ := e76_b3_tunnel_double_bounce y q hq hcross.1 hcross.2
      have hA6 : AgreeUpTo (blockIter y 6) (7 * q - 1) := by
        have := (e76_4tick_transport_d5_reflect (blockIter y 5) (7 * q - 2) (by omega) (by omega) hFD5).2.1
          (by simpa [show 7 * q - 2 + 1 = 7 * q - 1 by omega] using hx5)
        simpa [blockIter, show 7 * q - 2 + 1 = 7 * q - 1 by omega] using this
      obtain ⟨hA7, hA8⟩ := agree_step_after_bounce (blockIter y 6) q hq hA6
      have hA7' : AgreeUpTo (blockIter y 7) (7 * (q - 1) + 4) := by
        simpa [blockIter, show 7 * q - 3 = 7 * (q - 1) + 4 by omega] using hA7
      have hA8' : AgreeUpTo (blockIter y 8) (7 * (q - 1) + 3) := by
        have : blockIter (blockIter y 6) 2 = blockIter y 8 := (blockIter_add y 6 2).symm
        rw [this] at hA8
        simpa [show 7 * q - 4 = 7 * (q - 1) + 3 by omega] using hA8
      have hlt8 : ∀ m, m < 8 → AgreeUpTo (blockIter y m) (7 * (q - 1) + 4) := by
        intro m hm
        have hmc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
        rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact agreeUpTo_mono (by omega) hy
        · exact agreeUpTo_mono (by omega) hFD1.2.1
        · exact agreeUpTo_mono (by omega) hFD2.2.1
        · exact agreeUpTo_mono (by omega) hFD3.2.1
        · exact agreeUpTo_mono (by omega) hFD4.2.1
        · exact agreeUpTo_mono (by omega) hFD5.2.1
        · exact agreeUpTo_mono (by omega) hA6
        · exact hA7'
      refine ⟨fun m hm => hlt8 m (by omega), ?_⟩
      by_cases hk7 : k = 7
      · subst hk7; exact hA8'
      · exact agreeUpTo_mono (by omega) (hlt8 (k + 1) (by omega))
    · -- No crossing at `y`: `blockStep y` STILL satisfies `AgreeUpTo (7q + 3)`!
      have hy1 : AgreeUpTo (blockStep y) (7 * q + 3) := agree_barrier_preserved y q hq hy hcross
      obtain ⟨hih1, hih2⟩ := ih (blockStep y) (by omega) hy1
      refine ⟨fun m hm => ?_, ?_⟩
      · cases m with
        | zero => exact agreeUpTo_mono (by omega) hy
        | succ m' =>
          have : blockIter y (m' + 1) = blockIter (blockStep y) m' := by
            rw [show m' + 1 = 1 + m' by omega, blockIter_add]; rfl
          rw [this]; exact hih1 m' (by omega)
      · have : blockIter y (k + 1) = blockIter (blockStep y) k := by
          rw [show k + 1 = 1 + k by omega, blockIter_add]; rfl
        rw [this]; exact hih2

private theorem barrier_8q_induction (q : Nat) :
    ∀ (x : Nat → Bool), AgreeUpTo x (7 * q + 3) →
      (∀ m, m < 8 * q → AgreeUpTo (blockIter x m) 4) ∧
      AgreeUpTo (blockIter x (8 * q)) 3 := by
  induction q with
  | zero =>
    intro x hx
    exact ⟨fun m hm => by omega, by simpa [blockIter] using hx⟩
  | succ q ih =>
    intro x hx
    obtain ⟨h8lt, h8⟩ := barrier_8block_step x (q + 1) (by omega) hx
    have h8' : AgreeUpTo (blockIter x 8) (7 * q + 3) := by simpa using h8
    obtain ⟨hrest, hfinal⟩ := ih (blockIter x 8) h8'
    refine ⟨fun m hm => ?_, ?_⟩
    · by_cases hm8 : m < 8
      · exact agreeUpTo_mono (by omega) (h8lt m hm8)
      · have hsplit : m = 8 + (m - 8) := by omega
        rw [hsplit, blockIter_add]
        exact hrest (m - 8) (by omega)
    · rw [show 8 * (q + 1) = 8 + 8 * q by omega, blockIter_add]
      exact hfinal

/-- **Parameterized `8q + 1`-Block (`32q + 4`-Tick) `E7_6` Shielding Speed Limit (`∀ q ≥ 1, ∀ x`):**
For EVERY `q ≥ 1` and EVERY right-half configuration `x : Nat → Bool` (finite OR infinite!)
agreeing with `E7_6` through site `7q + 3` (`D(0) ≥ 7q + 4`):
1. Every block `m < 8q` stays in the unavoidable `0010` section (`AgreeUpTo (blockIter x m) 4`), AND
2. ALL `8q + 1` free samples `u_0, u_1, ..., u_{8q}` are white (`freeBit x m = false` for `m ≤ 8q`),
   i.e., `32q + 4` ticks of guaranteed silence (max sustained defect speed `7/32` sites/tick,
   `4.57×` slower than the causal light cone!). -/
theorem e76_b3_shielding_8q_plus_1 (x : Nat → Bool) (q : Nat) (_hq : 1 ≤ q)
    (hA : AgreeUpTo x (7 * q + 3)) :
    (∀ m, m < 8 * q → AgreeUpTo (blockIter x m) 4) ∧
    (∀ m, m ≤ 8 * q → freeBit x m = false) := by
  obtain ⟨hlt, hend⟩ := barrier_8q_induction q x hA
  refine ⟨hlt, fun m hm => ?_⟩
  rw [freeBit_eq_blockIter]
  have hA3 : AgreeUpTo (blockIter x m) 3 := by
    by_cases hltm : m < 8 * q
    · exact agreeUpTo_mono (by decide) (hlt m hltm)
    · have hmeq : m = 8 * q := by omega
      subst hmeq; exact hend
  exact drv_e76_cone (blockIter x m) 3 hA3 1 1 (by decide)

/-- **Mandatory `D = 5, low6 = 20` Bottleneck Theorem:**
Every physical trajectory `x : Nat → Bool` starting with `AgreeUpTo x 10` (`D(0) ≥ 11`) that reaches
the pulse gate `FirstDiff (blockIter x M) 6` at some block `M` MUST visit `FirstDiff (blockIter x m) 5`
with `blockIter x m 6 = false` (`low6 = 20`) at some earlier block `m + 2 ≤ M`. -/
theorem e76_d11_mandatory_d5_bottleneck (x : Nat → Bool) (hA : AgreeUpTo x 10) (M : Nat)
    (hM : FirstDiff (blockIter x M) 6) :
    ∃ m, m + 2 ≤ M ∧ FirstDiff (blockIter x m) 5 ∧ blockIter x m 6 = false := by
  -- Find the FIRST block `k` where `AgreeUpTo (blockIter x k) 10` fails (must exist since `D(4M)=6` fails it!).
  -- Since `AgreeUpTo` holds at `k = 0` and fails at `M`, there is a first crossing `m0 < M` where
  -- `AgreeUpTo (blockIter x m0) 10` holds and `FirstDiff (blockIter x m0) 11 ∧ (x12 || x13)`.
  -- Then `e76_b3_tunnel_double_bounce` gives `m0 + 3` (`D=5, x6=0`) and `m0 + 5` (`D=5, x6=0`),
  -- and `m0 + 7 ≤ M` (since `D(4*(m0+j))` for `j ≤ 6` is `11, 9, 7, 5, 7, 5, ≥ 7` — NEVER `6`!!)!
  suffices hgen : ∀ (n : Nat) (y : Nat → Bool), AgreeUpTo y 10 → FirstDiff (blockIter y n) 6 →
      ∃ m, m + 2 ≤ n ∧ FirstDiff (blockIter y m) 5 ∧ blockIter y m 6 = false by
    exact hgen M x hA hM
  intro n
  induction n with
  | zero =>
    intro y hy h6
    exfalso; exact h6.2.2 (hy 6 (by decide) (by decide))
  | succ n ih =>
    intro y hy h6
    by_cases hcross : FirstDiff y 11 ∧ ((y 12 || y 13) = true)
    · obtain ⟨hFD1, hFD2, hFD3, hFD4, hFD5, hx5⟩ := e76_b3_tunnel_double_bounce y 1 (by decide) hcross.1 hcross.2
      have hA6 : AgreeUpTo (blockIter y 6) 6 := by
        have := (e76_4tick_transport_d5_reflect (blockIter y 5) 5 (by decide) (by decide) hFD5).2.1 hx5
        simpa [blockIter] using this
      -- Show `n + 1 ≥ 7` (cannot hit `FirstDiff 6` at `0..6`!)
      have hge7 : 7 ≤ n + 1 := by
        cases Nat.lt_or_ge (n + 1) 7 with
        | inr hge => exact hge
        | inl hlt =>
          exfalso
          have hc : n + 1 = 1 ∨ n + 1 = 2 ∨ n + 1 = 3 ∨ n + 1 = 4 ∨ n + 1 = 5 ∨ n + 1 = 6 := by omega
          rcases hc with h | h | h | h | h | h <;> rw [h] at h6
          · exact h6.2.2 (hFD1.2.1 6 (by decide) (by decide))
          · exact h6.2.2 (hFD2.2.1 6 (by decide) (by decide))
          · exact hFD3.2.2 (h6.2.1 5 (by decide) (by decide))
          · exact h6.2.2 (hFD4.2.1 6 (by decide) (by decide))
          · exact hFD5.2.2 (h6.2.1 5 (by decide) (by decide))
          · exact h6.2.2 (hA6 6 (by decide) (by decide))
      exact ⟨5, by omega, hFD5, hx5⟩
    · have hy1 : AgreeUpTo (blockStep y) 10 := agree_barrier_preserved y 1 (by decide) hy hcross
      have h6' : FirstDiff (blockIter (blockStep y) n) 6 := by
        have : blockIter y (n + 1) = blockIter (blockStep y) n := by
          rw [show n + 1 = 1 + n by omega, blockIter_add]; rfl
        rwa [← this]
      obtain ⟨m, hmle, hFDm, hxm6⟩ := ih (blockStep y) hy1 h6'
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · rw [show m + 1 = 1 + m by omega, blockIter_add]; exact hFDm
      · rw [show m + 1 = 1 + m by omega, blockIter_add]; exact hxm6

/-! ## Section 7: Sharp Finite Physical Witnesses (`q = 1` & `q = 2`) -/

def stepNat0 (t r : Nat) : Nat :=
  let c := if t % 4 == 3 then 1 else 0
  ((r <<< 1) ||| c) ^^^ (r ||| (r >>> 1))

def stepsNat0 (r : Nat) : Nat → Nat
  | 0 => r
  | t + 1 => stepNat0 t (stepsNat0 r t)

def natRow (r p : Nat) : Bool :=
  if p = 0 then false else r.testBit (p - 1)

private theorem testBit_ite_one_v2 (b : Bool) (q : Nat) :
    (if b then 1 else 0).testBit q = (b && (q == 0)) := by
  cases b <;> cases q <;> simp [Nat.testBit_succ]

private theorem natRow_drv_eq (r : Nat) :
    ∀ t p, 1 ≤ p → drv (wordAt w0001) (natRow r) t p = (stepsNat0 r t).testBit (p - 1) := by
  intro t
  induction t with
  | zero => intro p hp; simp [drv, Nat.ne_of_gt hp, natRow, stepsNat0]
  | succ t ih =>
    intro p hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [stepsNat0, stepNat0, Nat.add_sub_cancel, Nat.testBit_xor, Nat.testBit_or,
               Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_ite_one_v2, ge_iff_le]
    show rule (drv (wordAt w0001) (natRow r) t q)
              (drv (wordAt w0001) (natRow r) t (q + 1))
              (drv (wordAt w0001) (natRow r) t (q + 2)) = _
    have hq1 : drv (wordAt w0001) (natRow r) t (q + 1) = (stepsNat0 r t).testBit q := by
      simpa using ih (q + 1) (by omega)
    have hq2 : drv (wordAt w0001) (natRow r) t (q + 2) = (stepsNat0 r t).testBit (1 + q) := by
      simpa [Nat.add_comm] using ih (q + 2) (by omega)
    have hq0 : ((decide (1 ≤ q) && (stepsNat0 r t).testBit (q - 1)) ||
                ((t % 4 == 3) && (q == 0))) = drv (wordAt w0001) (natRow r) t q := by
      cases q with
      | zero =>
        rw [drv_col0]; unfold wordAt w0001
        have hlt : t % 4 < 4 := Nat.mod_lt _ (by decide)
        cases hm : t % 4 with
        | zero => simp
        | succ m => cases m with
          | zero => simp
          | succ m => cases m with
            | zero => simp
            | succ m => cases m with
              | zero => simp
              | succ m => omega
      | succ q' =>
        have := ih (q' + 1) (by omega); simp only [Nat.add_sub_cancel] at this; simp [this]
    rw [hq0, hq1, hq2]; rfl

private theorem sharp_q1_check :
    ((List.range 10).all fun i => (0x7e04 : Nat).testBit i == e76 (i + 1) 0) = true ∧
    ((0x7e04 : Nat).testBit 10 != e76 11 0) = true ∧
    (stepsNat0 0x7e04 37).testBit 0 = true := by decide

private theorem sharp_q2_check :
    ((List.range 17).all fun i => (0x3f0204 : Nat).testBit i == e76 (i + 1) 0) = true ∧
    ((0x3f0204 : Nat).testBit 17 != e76 18 0) = true ∧
    ((List.range 10).all fun i => (stepsNat0 0x3f0204 32).testBit i == e76 (i + 1) 0) = true ∧
    ((stepsNat0 0x3f0204 32).testBit 10 != e76 11 0) = true := by decide

/-- **Exact sharpness of `e76_b3_shielding_8q_plus_1` at `q = 1`:**
    Finite physical seed `0x7e04` (`W = 15`) has `FirstDiff = 11 = 7·1 + 4`, emits `u_m = false`
    for all `m ≤ 8`, and fires `freeBit = true` at `m = 9 = 8·1 + 1` (`t = 37`). -/
theorem e76_b3_shielding_sharp_q1 :
    FirstDiff (natRow 0x7e04) 11 ∧
    (∀ m, m ≤ 8 → freeBit (natRow 0x7e04) m = false) ∧
    freeBit (natRow 0x7e04) 9 = true := by
  have hFD : FirstDiff (natRow 0x7e04) 11 := by
    refine ⟨by decide, fun p hp1 hp10 => ?_, ?_⟩
    · have h := List.all_eq_true.1 sharp_q1_check.1 (p - 1) (List.mem_range.2 (by omega))
      have h' : (0x7e04 : Nat).testBit (p - 1) = e76 p 0 := by
        simpa [show p - 1 + 1 = p by omega] using beq_iff_eq.1 h
      simpa [natRow, Nat.ne_of_gt hp1] using h'
    · have h := bne_iff_ne.1 sharp_q1_check.2.1
      simpa [natRow] using h
  refine ⟨hFD, (e76_b3_shielding_8q_plus_1 (natRow 0x7e04) 1 (by decide) hFD.2.1).2, ?_⟩
  unfold freeBit
  rw [natRow_drv_eq 0x7e04 37 1 (by decide)]
  exact sharp_q1_check.2.2

/-- **Exact sharpness of the `8`-block (`32`-tick) `B3`-barrier transit speed at `q = 2`:**
    Finite physical seed `0x3f0204` (`W = 22`) starts at `FirstDiff = 18 = 7·2 + 4` and reaches
    `FirstDiff = 11 = 7·1 + 4` at exact block `m = 8` (`t = 32`). -/
theorem e76_b3_transit_sharp_q2 :
    FirstDiff (natRow 0x3f0204) 18 ∧
    FirstDiff (blockIter (natRow 0x3f0204) 8) 11 := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, fun p hp1 hp17 => ?_, ?_⟩
    · have h := List.all_eq_true.1 sharp_q2_check.1 (p - 1) (List.mem_range.2 (by omega))
      simpa [natRow, Nat.ne_of_gt hp1, show p - 1 + 1 = p by omega] using beq_iff_eq.1 h
    · simpa [natRow] using bne_iff_ne.1 sharp_q2_check.2.1
  · refine ⟨by decide, fun p hp1 hp10 => ?_, ?_⟩
    · rw [blockIter_eq_drv _ 8 p hp1, natRow_drv_eq _ 32 p hp1]
      have h := List.all_eq_true.1 sharp_q2_check.2.2.1 (p - 1) (List.mem_range.2 (by omega))
      simpa [show p - 1 + 1 = p by omega] using beq_iff_eq.1 h
    · rw [blockIter_eq_drv _ 8 11 (by decide), natRow_drv_eq _ 32 11 (by decide)]
      exact bne_iff_ne.1 sharp_q2_check.2.2.2

/-! ## Section 8: Universal `B3` Cavity Spectral Gap (`D' ≠ d + 4`) & `228 (0xe4)` Channel Theorem -/

private def checkCavityD5 : Bool :=
  (List.range 256).all fun ext =>
    let w := win4 5 ext
    -- 1. If x(d+1)=false, D' = d+4 (bits 5,6,7 match e76(13,14,15) and bit 8 != e76 16) is IMPOSSIBLE!
    let noPlus4 :=
      if ext.testBit 0 == false then
        !((w.testBit 5 == e76 13 0) && (w.testBit 6 == e76 14 0) &&
          (w.testBit 7 == e76 15 0) && (w.testBit 8 != e76 16 0))
      else true
    -- 2. Whenever D' = d+3 (bits 5,6 match e76(13,14) and bit 7 != e76 15), bit 8 (= x'(d+4)) is FALSE!
    let plus3Zero :=
      if (w.testBit 5 == e76 13 0) && (w.testBit 6 == e76 14 0) && (w.testBit 7 != e76 15 0) then
        w.testBit 8 == false
      else true
    noPlus4 && plus3Zero

private def checkD1NextZero : Bool :=
  -- From d ≡ 1 mod 7 with x(d+1) = false: win4 gives bits 3 and 4 (= x'(d-1), x'(d)) BOTH true!
  (List.range 256).all fun ext =>
    if ext.testBit 0 == false then
      let w := win4 1 ext
      (w.testBit 3 == true) && (w.testBit 4 == true)
    else true

private theorem checkCavityD5_true : checkCavityD5 = true := by decide
private theorem checkD1NextZero_true : checkD1NextZero = true := by decide

/-- **Universal `B3` Cavity Spectral Gap, Closure & `228`-Channel Law (`∀ d ≥ 5, d ≡ 5 mod 7`):**
For EVERY `d ≥ 5` with `d % 7 = 5` and EVERY `x : Nat → Bool` with `FirstDiff x d` and `x (d + 1) = false`:
1. **Spectral Gap:** `¬ FirstDiff (blockStep x) (d + 4)` (jumping by `+4` from a closed `B3` barrier is impossible!).
2. **Cavity Closure:** `FirstDiff (blockStep x) (d + 2) → FirstDiff (blockIter x 2) d ∧ blockIter x 2 (d + 1) = false`.
3. **`228`-Channel Injection:** `FirstDiff (blockStep x) (d + 3) → FirstDiff (blockIter x 2) (d + 1) ∧ blockIter x 2 (d + 2) = true ∧ blockIter x 2 (d + 3) = true`. -/
theorem e76_b3_cavity_and_228_channel (x : Nat → Bool) (d : Nat) (hd : 5 ≤ d) (hr : d % 7 = 5)
    (hFD : FirstDiff x d) (hx1 : x (d + 1) = false) :
    (¬ FirstDiff (blockStep x) (d + 4)) ∧
    (FirstDiff (blockStep x) (d + 2) →
      FirstDiff (blockIter x 2) d ∧ blockIter x 2 (d + 1) = false) ∧
    (FirstDiff (blockStep x) (d + 3) →
      FirstDiff (blockIter x 2) (d + 1) ∧ blockIter x 2 (d + 2) = true ∧ blockIter x 2 (d + 3) = true) := by
  have hok := List.all_eq_true.1 checkCavityD5_true (pack8From x d) (List.mem_range.2 (pack8From_lt x d))
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hno4, hp3z⟩ := hok
  have hb0 : (pack8From x d).testBit 0 = false := by
    have := testBit_pack8From x d 0 (by decide)
    simpa [hx1] using this
  refine ⟨?_, ?_, ?_⟩
  · intro hFD4
    have h5 : (win4 5 (pack8From x d)).testBit 5 = e76 13 0 := by
      have := hFD4.2.1 (d + 1) (by omega) (by omega)
      rw [show d + 1 = d - 4 + 5 by omega, blockStep_eq_win4 x d hd hFD 5 (by decide), hr] at this
      exact this.trans (e76_congr (by omega) rfl)
    have h6 : (win4 5 (pack8From x d)).testBit 6 = e76 14 0 := by
      have := hFD4.2.1 (d + 2) (by omega) (by omega)
      rw [show d + 2 = d - 4 + 6 by omega, blockStep_eq_win4 x d hd hFD 6 (by decide), hr] at this
      exact this.trans (e76_congr (by omega) rfl)
    have h7 : (win4 5 (pack8From x d)).testBit 7 = e76 15 0 := by
      have := hFD4.2.1 (d + 3) (by omega) (by omega)
      rw [show d + 3 = d - 4 + 7 by omega, blockStep_eq_win4 x d hd hFD 7 (by decide), hr] at this
      exact this.trans (e76_congr (by omega) rfl)
    have h8 : (win4 5 (pack8From x d)).testBit 8 ≠ e76 16 0 := by
      have := hFD4.2.2
      rw [show d + 4 = d - 4 + 8 by omega, blockStep_eq_win4 x d hd hFD 8 (by decide), hr] at this
      intro heq; apply this; exact heq.trans (e76_congr (by omega) rfl)
    have h8b : ((win4 5 (pack8From x d)).testBit 8 != e76 16 0) = true := bne_iff_ne.2 h8
    simp only [hb0, beq_self_eq_true, ↓reduceIte, h5, h6, h7, h8b, Bool.and_self, Bool.not_true] at hno4
    exact Bool.false_ne_true hno4
  · intro hFD2
    have h := e76_4tick_transport_d0 (blockStep x) (d + 2) (by omega) (by omega) hFD2
    simpa [blockIter, show d + 2 - 2 = d by omega, show d + 2 - 1 = d + 1 by omega] using h
  · intro hFD3
    have h5 : (win4 5 (pack8From x d)).testBit 5 = e76 13 0 := by
      have := hFD3.2.1 (d + 1) (by omega) (by omega)
      rw [show d + 1 = d - 4 + 5 by omega, blockStep_eq_win4 x d hd hFD 5 (by decide), hr] at this
      exact this.trans (e76_congr (by omega) rfl)
    have h6 : (win4 5 (pack8From x d)).testBit 6 = e76 14 0 := by
      have := hFD3.2.1 (d + 2) (by omega) (by omega)
      rw [show d + 2 = d - 4 + 6 by omega, blockStep_eq_win4 x d hd hFD 6 (by decide), hr] at this
      exact this.trans (e76_congr (by omega) rfl)
    have h7 : (win4 5 (pack8From x d)).testBit 7 ≠ e76 15 0 := by
      have := hFD3.2.2
      rw [show d + 3 = d - 4 + 7 by omega, blockStep_eq_win4 x d hd hFD 7 (by decide), hr] at this
      intro heq; apply this; exact heq.trans (e76_congr (by omega) rfl)
    have h7b : ((win4 5 (pack8From x d)).testBit 7 != e76 15 0) = true := bne_iff_ne.2 h7
    simp only [h5, h6, h7b, and_self, ↓reduceIte, beq_iff_eq] at hp3z
    have hy4 : blockStep x (d + 4) = false := by
      have := blockStep_eq_win4 x d hd hFD 8 (by decide)
      rw [hr, show d - 4 + 8 = d + 4 by omega, hp3z] at this
      exact this
    have hr1 : (d + 3) % 7 = 1 := by omega
    have hFD_next : FirstDiff (blockIter x 2) (d + 1) := by
      have h := e76_4tick_transport_d126 (blockStep x) (d + 3) (by omega) (Or.inl hr1) hFD3
      rw [show d + 3 - 2 = d + 1 by omega] at h
      exact h
    have hok1 := List.all_eq_true.1 checkD1NextZero_true (pack8From (blockStep x) (d + 3)) (List.mem_range.2 (pack8From_lt _ _))
    have hb0' : (pack8From (blockStep x) (d + 3)).testBit 0 = false := by
      have := testBit_pack8From (blockStep x) (d + 3) 0 (by decide)
      rw [show d + 3 + 1 + 0 = d + 4 by omega, hy4] at this
      exact this
    rw [hb0'] at hok1
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok1
    have hw3 := blockStep_eq_win4 (blockStep x) (d + 3) (by omega) hFD3 3 (by decide)
    have hw4 := blockStep_eq_win4 (blockStep x) (d + 3) (by omega) hFD3 4 (by decide)
    rw [hr1, show d + 3 - 4 + 3 = d + 2 by omega, hok1.1] at hw3
    rw [hr1, show d + 3 - 4 + 4 = d + 3 by omega, hok1.2] at hw4
    exact ⟨hFD_next, hw3, hw4⟩

/-- **Pulse-seam specialization at `d = 5`:**
From the `D = 5, low6 = 20` cavity (`FirstDiff x 5 ∧ x 6 = false`):
- `D' = 9` is impossible;
- `D' = 7` loops back to `D = 5, low6 = 20` (`5 ↔ 7` cavity pump);
- `D' = 8` (`0x84`) ALWAYS enters the pulse gate at `D'' = 6` with **exact `low8 = 228 (0xe4)`**
  (sites `+1..+8` = `00100111`). -/
theorem e76_d5_cavity_forces_228 (x : Nat → Bool) (hFD : FirstDiff x 5) (hx6 : x 6 = false) :
    (¬ FirstDiff (blockStep x) 9) ∧
    (FirstDiff (blockStep x) 7 → FirstDiff (blockIter x 2) 5 ∧ blockIter x 2 6 = false) ∧
    (FirstDiff (blockStep x) 8 →
      ∀ i, i < 8 → blockIter x 2 (i + 1) = (228 : Nat).testBit i) := by
  obtain ⟨hno9, h7, h8⟩ := e76_b3_cavity_and_228_channel x 5 (by decide) (by decide) hFD hx6
  refine ⟨hno9, h7, fun hFD8 i hi => ?_⟩
  obtain ⟨hFD6, hb7, hb8⟩ := h8 hFD8
  have h16 := (e76_section_bridges (blockIter x 2)).1.2 hFD6
  have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h16.1.trans (by decide)
  · exact h16.2.1.trans (by decide)
  · exact h16.2.2.1.trans (by decide)
  · exact h16.2.2.2.1.trans (by decide)
  · exact h16.2.2.2.2.1.trans (by decide)
  · exact h16.2.2.2.2.2.trans (by decide)
  · exact hb7.trans (by decide)
  · exact hb8.trans (by decide)

end Ruliology.CellularAutomata.Rule30EtherDefectTransport
