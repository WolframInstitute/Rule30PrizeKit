module

public import Ruliology.CellularAutomata.Rule30PeriodTwo
public import Ruliology.CellularAutomata.Rule30GateTrap
public import Ruliology.CellularAutomata.Rule30GateTrapWords
public import Ruliology.CellularAutomata.Rule30SidewaysLocks
public import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13

/-!
# Arbitrary-width lock elimination, local `GE3` exclusions, the `(2, 5, 5, 3)` gate-trap bridge, and width-free `NoSeed` reductions

Under an alternating center column `Rule30PeriodTwoWidth13.AltFrom T`, the driven eastern half
`drv altCol R` exhibits periodic locks (formalized for arbitrary width and period in
`Rule30SidewaysLocks`) alongside the `{3, 5}` gate trap `Rule30GateTrap.trap`. Without adding any
fixed-width condensation certificate, this module proves:

- **Arbitrary-width lock elimination (`altFrom_never_enters_lock`, `altFrom_never_enters_kit_locks`):**
  for **every** strip width `V + 1`, **every** period `p ≥ 1`, word, and `codes` passing
  `Rule30SidewaysLocks.lockCheck`, an `AltFrom T` trajectory never enters any class of the lock at
  any odd tick (ruling out `lock2`, `lock5`, `lock7`, and `lock7b` simultaneously).
- **Local causal exclusions on every right half `R` (`not_reads_225`, `not_reads_4524`,
  `not_reads_352_of_pos`, `not_reads_2552_of_pos`):** for **every** right half `R : Nat → Bool`
  (finite or infinite, without `AltFrom T`), `u R` never reads `gapWord [2, 2, 5]` or
  `gapWord [4, 5, 2, 4]` from any step `s`, and never reads `gapWord [3, 5, 2]` or
  `gapWord [2, 5, 5, 2]` from any step `s ≥ 1` (forced locally at widths `6`, `12`, `6`, and `8`).
- **One-way `{3, 5}` gate-trap bridge for `(2, 5, 5, 3)` (`reads_2553_enters_trap`,
  `reads_2553_at_most_once`, `eventually_not_reads_2553`, `not_finSupp_Psi_of_reads_2553`):** for
  **every** right half `R` and `s ≥ 1`, reading `gapWord [2, 5, 5, 3]` forces the odd-tick window
  `win R (2 * (s + 15) + 1)` into `Rule30GateTrap.trap`, where gap `2` never recurs; thus
  `gapWord [2, 5, 5, 3]` occurs **at most once** for `s ≥ 1` along any trajectory `u R`.
- **Width-free `NoSeed` reduction (`GE2FiveWords`, `NoSeedGE2FiveWords`, `lang_GE2FiveWords`,
  `not_eventually_period_two_of_noSeed_GE2FiveWords`):** refines `Rule30PeriodTwoWidth13.GE2` purely
  by excluding those five gap words on the negated even-time left trace, giving a width-free
  weakening of `NoSeedGE2` (and of `Q01`) that still excludes eventual period `2` of column `0`.
-/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 200000

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoExclusions

open Rule30Jen Rule30Prize Rule30PeriodTwo
open Rule30Ether (drv drv_col0 drv_init cell_eq_drv rowOf seg_congr)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u Psi)
open Rule30GateTrap (win trap trapCodes decode gaps_of_entry Q01Gap not_finSupp_Psi_of_Q01Gap)
open Rule30GateTrapWords (gapWord Reads)
open Rule30SidewaysLocks (winW cls lockCheck u_of_lock lock2Codes lock5Codes lock7Codes lock7bCodes
  lock2_ok lock5_ok lock7_ok lock7b_ok)
open Rule30PeriodTwoWidth13 (tr GE2 NoSeedGE2 lang_GE2 rowNat tr_rowNat alt_guard alt_guard0
  not_eventually_const exists_half noSeed_GE2_of_Q01)

/-! ### Section 1: Universal Arbitrary-Width Lock Elimination Under `AltFrom T` -/

/-- Right-half slice of the global single-cell evolution at time `T`. -/
def cellRight (T : Nat) (q : Nat) : Bool := cell T (q : Int)

private theorem altCol_even_val (k : Nat) : altCol (2 * k) = true := by
  simp [altCol, Nat.mul_mod_right]

private theorem altCol_odd_val (k : Nat) : altCol (2 * k + 1) = false := by
  simp [altCol, Nat.add_mod, Nat.mul_mod_right]

private theorem drv_step_pos (c R : Nat → Bool) (t p : Nat) :
    drv c R (t + 1) (p + 1) =
      bne (drv c R t p) (drv c R t (p + 1) || drv c R t (p + 2)) := rfl

private theorem drv_driver_congr {c1 c2 x : Nat → Bool} (hc : ∀ t, c1 t = c2 t) :
    ∀ t p, drv c1 x t p = drv c2 x t p
  | 0, 0 => by simp [drv, hc 0]
  | 0, _ + 1 => rfl
  | t + 1, 0 => by simp [drv, hc (t + 1)]
  | t + 1, p + 1 => by
    rw [drv_step_pos, drv_step_pos,
        drv_driver_congr hc t p, drv_driver_congr hc t (p + 1), drv_driver_congr hc t (p + 2)]

theorem cell_eq_drv_altCol {T : Nat} (hT : Rule30PeriodTwoWidth13.AltFrom T) (t q : Nat) :
    cell (T + t) (q : Int) = drv altCol (cellRight T) t q := by
  have hc_eq : ∀ s, center (T + s) = altCol s := by
    intro s
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k := ⟨s / 2, by omega⟩
      rw [altCol_even_val]; exact (hT k).1
    · obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
      rw [altCol_odd_val]; exact (hT k).2
  rw [cell_eq_drv T t q]
  exact drv_driver_congr hc_eq t q

/-- **Arbitrary-Width Periodic Lock Elimination (`altFrom_never_enters_lock`):** for **every**
eastern window width `V + 1`, **every** period `p ≥ 1`, word, and `codes` passing `lockCheck`,
under `AltFrom T` the eastern window `winW (V + 1) (cellRight T) (2 * s0 + 1)` never enters class
`k` of the lock at any odd step `2 * s0 + 1`. -/
theorem altFrom_never_enters_lock {T V p : Nat} {word : List Bool} {codes : List (List Nat)}
    (hT : Rule30PeriodTwoWidth13.AltFrom T)
    (hc : lockCheck (V + 1) p word codes = true)
    (hp : 0 < p) (s0 k : Nat) (hk : k < p) :
    winW (V + 1) (cellRight T) (2 * s0 + 1) ∉ cls (V + 1) codes k := by
  intro hw
  have hper_u : ∀ j, s0 ≤ j → cell (T + 2 * (j + p) + 1) 1 = cell (T + 2 * j + 1) 1 := by
    intro j hj
    let n := j - s0
    have hu1 := u_of_lock hc hp (cellRight T) hk hw (n + p)
    have hu2 := u_of_lock hc hp (cellRight T) hk hw n
    have hmod : (k + (n + p)) % p = (k + n) % p := by
      rw [show k + (n + p) = (k + n) + 1 * p by omega, Nat.add_mul_mod_self_right]
    rw [hmod] at hu1
    have hu_eq : u (cellRight T) (j + p) = u (cellRight T) j := by
      rw [show j + p = s0 + (n + p) by omega, show j = s0 + n by omega]
      exact hu1.trans hu2.symm
    have e1 := cell_eq_drv_altCol hT (2 * (j + p) + 1) 1
    have e2 := cell_eq_drv_altCol hT (2 * j + 1) 1
    rw [show T + (2 * (j + p) + 1) = T + 2 * (j + p) + 1 by omega] at e1
    rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega] at e2
    exact e1.trans (hu_eq.trans e2.symm)
  refine Rule30Jen.not_adjacent (-1)
    ⟨T + 2 * s0, 2 * p, by omega, fun t ht => ?_⟩
    ⟨T, 2, by decide, fun t ht => ?_⟩
  · change cell (t + 2 * p) (-1) = cell t (-1)
    rcases Nat.mod_two_eq_zero_or_one (t - T) with he | ho
    · obtain ⟨j, hj⟩ : ∃ j, t = T + 2 * j := ⟨(t - T) / 2, by omega⟩
      have e1 : t + 2 * p = T + 2 * (j + p) := by omega
      rw [e1, hj, Rule30PeriodTwo.m1_even hT (j + p), Rule30PeriodTwo.m1_even hT j]
    · obtain ⟨j, hj⟩ : ∃ j, t = T + 2 * j + 1 := ⟨(t - T) / 2, by omega⟩
      have hjs : s0 ≤ j := by omega
      have e1 : t + 2 * p = T + 2 * (j + p) + 1 := by omega
      rw [e1, hj]
      have h1 := Rule30PeriodTwo.p1_odd hT (j + p)
      have h2 := Rule30PeriodTwo.p1_odd hT j
      have hkp := hper_u j hjs
      rw [h1, h2] at hkp
      revert hkp
      cases cell (T + 2 * (j + p) + 1) (-1) <;> cases cell (T + 2 * j + 1) (-1) <;> decide
  · change cell (t + 2) 0 = cell t 0
    rcases Nat.mod_two_eq_zero_or_one (t - T) with he | ho
    · obtain ⟨j, hj⟩ : ∃ j, t = T + 2 * j := ⟨(t - T) / 2, by omega⟩
      have e1 : t + 2 = T + 2 * (j + 1) := by omega
      rw [e1, hj, (hT (j + 1)).1, (hT j).1]
    · obtain ⟨j, hj⟩ : ∃ j, t = T + 2 * j + 1 := ⟨(t - T) / 2, by omega⟩
      have e1 : t + 2 = T + 2 * (j + 1) + 1 := by omega
      rw [e1, hj, (hT (j + 1)).2, (hT j).2]

/-- Simultaneous exclusion of all four explicit kit locks (`lock2` at width 19, `lock5` at width 34,
`lock7` at width 30, and `lock7b` at width 45) under `AltFrom T`. -/
theorem altFrom_never_enters_kit_locks {T : Nat} (hT : Rule30PeriodTwoWidth13.AltFrom T) (s0 : Nat) :
    (∀ k < 2, winW 19 (cellRight T) (2 * s0 + 1) ∉ cls 19 lock2Codes k) ∧
    (∀ k < 5, winW 34 (cellRight T) (2 * s0 + 1) ∉ cls 34 lock5Codes k) ∧
    (∀ k < 7, winW 30 (cellRight T) (2 * s0 + 1) ∉ cls 30 lock7Codes k) ∧
    (∀ k < 7, winW 45 (cellRight T) (2 * s0 + 1) ∉ cls 45 lock7bCodes k) :=
  ⟨fun k hk => altFrom_never_enters_lock hT lock2_ok (by decide) s0 k hk,
   fun k hk => altFrom_never_enters_lock hT lock5_ok (by decide) s0 k hk,
   fun k hk => altFrom_never_enters_lock hT lock7_ok (by decide) s0 k hk,
   fun k hk => altFrom_never_enters_lock hT lock7b_ok (by decide) s0 k hk⟩

/-! ### Section 2: Bitwise Odd-Tick Strip Simulation & Zero-Table `foldBits` Soundness -/

private theorem testBit_zero_eq (n : Nat) : n.testBit 0 = (n % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem testBit_succ_eq (n i : Nat) : n.testBit (i + 1) = (n / 2).testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_succ_inside]

private theorem testBit_of_div_pow (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

private theorem testBit_zero_of_lt_pow2 {a w i : Nat} (ha : a < 2 ^ w) (hi : w ≤ i) :
    a.testBit i = false := by
  have hm : a % 2 ^ w = a := Nat.mod_eq_of_lt ha
  rw [← hm, Nat.testBit_mod_two_pow]
  simp [Nat.not_lt.mpr hi]

private theorem testBit_nat_xor (a b i : Nat) :
    (Nat.xor a b).testBit i = bne (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

private theorem testBit_nat_lor (a b i : Nat) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

/-- Pack sites `1 .. w` of `row` into a `w`-bit integer (bit `i` = `row (i + 1)`). -/
def encOddW : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | w + 1, row => (if row 1 then 1 else 0) + 2 * encOddW w (fun p => row (p + 1))

private theorem encOddW_lt : ∀ (w : Nat) (row : Nat → Bool), encOddW w row < 2 ^ w
  | 0, _ => Nat.zero_lt_one
  | w + 1, row => by
    dsimp [encOddW]
    have ih := encOddW_lt w (fun p => row (p + 1))
    have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ']
    cases row 1 <;> simp <;> omega

private theorem testBit_encOddW : ∀ (w : Nat) (row : Nat → Bool) (i : Nat),
    (encOddW w row).testBit i = (decide (i < w) && row (i + 1))
  | 0, _, _ => by simp [encOddW]
  | w + 1, row, 0 => by dsimp [encOddW]; rw [testBit_zero_eq]; cases row 1 <;> simp
  | w + 1, row, i + 1 => by
    dsimp [encOddW]
    rw [testBit_succ_eq]
    have hdiv : ((if row 1 then 1 else 0) + 2 * encOddW w (fun p => row (p + 1))) / 2 =
        encOddW w (fun p => row (p + 1)) := by cases row 1 <;> simp <;> omega
    rw [hdiv, testBit_encOddW w]
    by_cases h : i < w <;> simp [h, show (i + 1 < w + 1) ↔ i < w by omega]

private theorem encOddW_succ_right : ∀ (w : Nat) (row : Nat → Bool),
    encOddW (w + 1) row = encOddW w row + (if row (w + 1) then 2 ^ w else 0)
  | 0, row => by simp [encOddW]
  | w + 1, row => by
    change (if row 1 then 1 else 0) + 2 * encOddW (w + 1) (fun p => row (p + 1)) =
      ((if row 1 then 1 else 0) + 2 * encOddW w (fun p => row (p + 1))) +
        (if row (w + 1 + 1) then 2 ^ (w + 1) else 0)
    rw [encOddW_succ_right w (fun p => row (p + 1)), Nat.pow_succ']
    cases row 1 <;> cases row (w + 1 + 1) <;> simp <;> omega

/-- One step from even tick `t = 0` (`altCol 0 = true`) on a `(W + 1)`-bit initial row `u0` to the
`W`-bit odd-tick window at `t = 1`. -/
def oddFromInitW (W u0 : Nat) : Nat :=
  (Nat.xor ((u0 <<< 1) + 1) (Nat.lor u0 (u0 >>> 1))) % (1 <<< W)

/-- Odd-to-odd double step on a `W`-bit window `u` with outer odd-tick cells `x1`, `x2`. -/
def oddDstepW (W u : Nat) (x1 x2 : Bool) : Nat :=
  let full := u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)
  let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< (W + 1))
  (Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< W)

private theorem shift1_eq_pow (n : Nat) : (1 <<< n) = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem shiftL1_eq_mul2 (a : Nat) : (a <<< 1) = a * 2 := by
  rw [Nat.shiftLeft_eq]

private theorem shiftR1_eq_div2 (a : Nat) : (a >>> 1) = a / 2 := by
  rw [Nat.shiftRight_eq_div_pow]

private theorem encOddW_drv_one (W : Nat) (R : Nat → Bool) :
    encOddW W (drv altCol R 1) = oddFromInitW W (encOddW (W + 1) (drv altCol R 0)) := by
  let u0 := encOddW (W + 1) (drv altCol R 0)
  have h1 : encOddW W (drv altCol R 1) < 2 ^ W := encOddW_lt W _
  have h2 : oddFromInitW W u0 < 2 ^ W := by
    unfold oddFromInitW; rw [shift1_eq_pow]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · rw [testBit_encOddW]
    simp only [hi, decide_true, Bool.true_and]
    rw [drv_step_pos]
    unfold oddFromInitW
    rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    congr 1
    · cases i with
      | zero => rw [testBit_zero_eq, drv_col0]; simp [altCol]
      | succ j =>
        rw [testBit_succ_eq, show (u0 * 2 + 1) / 2 = u0 by omega]
        have he := testBit_encOddW (W + 1) (drv altCol R 0) j
        simp only [show j < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
    · congr 1
      · have he := testBit_encOddW (W + 1) (drv altCol R 0) i
        simp only [show i < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
      · have he := testBit_encOddW (W + 1) (drv altCol R 0) (i + 1)
        simp only [show i + 1 < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
  · have hge : W ≤ i := by omega
    rw [testBit_zero_of_lt_pow2 h1 hge, testBit_zero_of_lt_pow2 h2 hge]

private theorem encOddW_drv_step2 (W : Nat) (R : Nat → Bool) (t : Nat) (ht : t % 2 = 1) :
    encOddW W (drv altCol R (t + 2)) =
      oddDstepW W (encOddW W (drv altCol R t))
        (drv altCol R t (W + 1)) (drv altCol R t (W + 2)) := by
  let u := encOddW W (drv altCol R t)
  let x1 := drv altCol R t (W + 1)
  let x2 := drv altCol R t (W + 2)
  let full := u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)
  have hfull_eq : full = encOddW (W + 2) (drv altCol R t) := by
    dsimp only [full, u, x1, x2]
    rw [shift1_eq_pow, shift1_eq_pow,
        encOddW_succ_right (W + 1) (drv altCol R t),
        encOddW_succ_right W (drv altCol R t)]
  let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< (W + 1))
  have hev_eq : ev = encOddW (W + 1) (drv altCol R (t + 1)) := by
    have he1 : ev < 2 ^ (W + 1) := by
      dsimp only [ev]; rw [shift1_eq_pow]; exact Nat.mod_lt _ (Nat.two_pow_pos (W + 1))
    have he2 : encOddW (W + 1) (drv altCol R (t + 1)) < 2 ^ (W + 1) := encOddW_lt (W + 1) _
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < W + 1
    · dsimp only [ev]
      rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, hfull_eq,
          Nat.testBit_mod_two_pow, testBit_encOddW]
      simp only [hi, decide_true, Bool.true_and]
      rw [drv_step_pos, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
      congr 1
      · cases i with
        | zero =>
          rw [testBit_zero_eq, drv_col0]
          have ha : altCol t = false := by unfold altCol; simp [ht]
          rw [ha]; simp
        | succ j =>
          rw [testBit_succ_eq, show (encOddW (W + 2) (drv altCol R t) * 2) / 2 =
              encOddW (W + 2) (drv altCol R t) by omega]
          have he := testBit_encOddW (W + 2) (drv altCol R t) j
          simp only [show j < W + 2 by omega, decide_true, Bool.true_and] at he
          exact he
      · congr 1
        · have he := testBit_encOddW (W + 2) (drv altCol R t) i
          simp only [show i < W + 2 by omega, decide_true, Bool.true_and] at he
          exact he
        · have he := testBit_encOddW (W + 2) (drv altCol R t) (i + 1)
          simp only [show i + 1 < W + 2 by omega, decide_true, Bool.true_and] at he
          exact he
    · have hge : W + 1 ≤ i := by omega
      rw [testBit_zero_of_lt_pow2 he1 hge, testBit_zero_of_lt_pow2 he2 hge]
  have h1 : encOddW W (drv altCol R (t + 2)) < 2 ^ W := encOddW_lt W _
  have h2 : oddDstepW W u x1 x2 < 2 ^ W := by
    unfold oddDstepW; rw [shift1_eq_pow]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · rw [testBit_encOddW]
    simp only [hi, decide_true, Bool.true_and]
    rw [show t + 2 = (t + 1) + 1 by omega, drv_step_pos]
    change _ = ((Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< W)).testBit i
    rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, hev_eq, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    congr 1
    · cases i with
      | zero =>
        rw [testBit_zero_eq, drv_col0]
        have ha : altCol (t + 1) = true := by unfold altCol; simp; omega
        rw [ha]; simp
      | succ j =>
        rw [testBit_succ_eq, show (encOddW (W + 1) (drv altCol R (t + 1)) * 2 + 1) / 2 =
            encOddW (W + 1) (drv altCol R (t + 1)) by omega]
        have he := testBit_encOddW (W + 1) (drv altCol R (t + 1)) j
        simp only [show j < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
    · congr 1
      · have he := testBit_encOddW (W + 1) (drv altCol R (t + 1)) i
        simp only [show i < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
      · have he := testBit_encOddW (W + 1) (drv altCol R (t + 1)) (i + 1)
        simp only [show i + 1 < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
  · have hge : W ≤ i := by omega
    rw [testBit_zero_of_lt_pow2 h1 hge, testBit_zero_of_lt_pow2 h2 hge]

private theorem oddDstepW_bit0_true_div8 {W u : Nat} {x1 x2 : Bool}
    (hW : 3 ≤ W) (hu : u < 2 ^ W) (h0 : (oddDstepW W u x1 x2).testBit 0 = true) :
    u = (u / 8) <<< 3 ∧ u / 8 < 1 <<< (W - 3) := by
  have hfull_low : ∀ j < 3,
      (u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)).testBit j = u.testBit j := by
    intro j hj
    have hm1 := Nat.testBit_mod_two_pow (u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)) W j
    have hm2 := Nat.testBit_mod_two_pow u W j
    simp only [show j < W by omega, decide_true, Bool.true_and] at hm1 hm2
    rw [shift1_eq_pow, shift1_eq_pow] at hm1 ⊢
    have hpow1 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
    have hmod : (u + (if x1 then 2 ^ W else 0) + (if x2 then 2 ^ (W + 1) else 0)) % 2 ^ W = u % 2 ^ W := by
      rw [hpow1]
      cases x1 with
      | false =>
        cases x2 with
        | false => simp
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [Nat.add_mul_mod_self_right]
      | true =>
        cases x2 with
        | false =>
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have e : u + 2 ^ W = u + 1 * 2 ^ W := by omega
          rw [e, Nat.add_mul_mod_self_right]
        | true =>
          simp only [↓reduceIte]
          have e : u + 2 ^ W + 2 * 2 ^ W = u + 3 * 2 ^ W := by omega
          rw [e, Nat.add_mul_mod_self_right]
    rw [← hm1, hmod, hm2]
  rw [shift1_eq_pow, shift1_eq_pow] at hfull_low
  have hodd_m : ∀ z : Nat, (z * 2 + 1) % 2 = 1 := fun _ => by omega
  have hev_m : ∀ z : Nat, (z * 2) % 2 = 0 := fun _ => by omega
  have hmul_div : ∀ z : Nat, (z * 2) / 2 = z := fun _ => by omega
  unfold oddDstepW at h0
  dsimp only at h0
  rw [shift1_eq_pow, shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2,
      shiftL1_eq_mul2, shiftR1_eq_div2, Nat.testBit_mod_two_pow] at h0
  simp only [show 0 < W by omega, decide_true, Bool.true_and] at h0
  rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq, testBit_zero_eq, hodd_m] at h0
  simp only [beq_self_eq_true, Nat.testBit_mod_two_pow,
             show 0 < W + 1 by omega, show 1 < W + 1 by omega, decide_true, Bool.true_and] at h0
  rw [testBit_nat_xor, testBit_nat_xor, testBit_nat_lor, testBit_nat_lor,
      testBit_zero_eq, hev_m, testBit_succ_eq (_ * 2) 0, hmul_div,
      ← testBit_succ_eq _ 0, ← testBit_succ_eq _ 1] at h0
  simp only [Nat.zero_add, hfull_low 0 (by omega), hfull_low 1 (by omega), hfull_low 2 (by omega)] at h0
  have hbits : u.testBit 0 = false ∧ u.testBit 1 = false ∧ u.testBit 2 = false := by
    revert h0
    cases u.testBit 0 <;> cases u.testBit 1 <;> cases u.testBit 2 <;> decide
  have r0 : (u % 2 == 1) = false := (testBit_zero_eq u).symm.trans hbits.1
  have r1 : ((u / 2) % 2 == 1) = false := by
    simpa [Nat.pow_one] using (testBit_of_div_pow u 1).symm.trans hbits.2.1
  have r2 : ((u / 4) % 2 == 1) = false := by
    simpa [show 2 ^ 2 = 4 from rfl] using (testBit_of_div_pow u 2).symm.trans hbits.2.2
  simp only [beq_eq_false_iff_ne] at r0 r1 r2
  have hpW : 2 ^ W = 8 * 2 ^ (W - 3) := by
    calc 2 ^ W = 2 ^ ((W - 3) + 3) := by congr 1; omega
    _ = 2 ^ (W - 3) * 8 := by rw [Nat.pow_add]
    _ = 8 * 2 ^ (W - 3) := Nat.mul_comm _ _
  rw [Nat.shiftLeft_eq, shift1_eq_pow]
  refine ⟨by omega, by omega⟩

/-- Divide-and-conquer GMP bitset scan skipping empty sub-blocks in `O(1)`. -/
def foldBits {α : Type} (f : Nat → α → α) : Nat → Nat → Nat → α → α
  | 0, base, S, acc => if Nat.beq (S % 2) 0 then acc else f base acc
  | d + 1, base, S, acc =>
    if Nat.beq S 0 then acc
    else
      let half := 1 <<< d
      let lo := S % (1 <<< half)
      let hi := S >>> half
      let acc1 := foldBits f d base lo acc
      foldBits f d (base + half) hi acc1

private theorem foldBits_preserves {α : Type} {f : Nat → α → α} {P : α → Prop}
    (hP : ∀ u a, P a → P (f u a)) :
    ∀ d base S a, P a → P (foldBits f d base S a)
  | 0, base, S, a, ha => by
    dsimp only [foldBits]
    cases Nat.beq (S % 2) 0
    · exact hP base a ha
    · exact ha
  | d + 1, base, S, a, ha => by
    dsimp only [foldBits]
    cases Nat.beq S 0
    · exact foldBits_preserves hP d _ _ _ (foldBits_preserves hP d _ _ _ ha)
    · exact ha

private theorem foldBits_hits {α : Type} {f : Nat → α → α} {Q : Nat → α → Prop}
    (h_intro : ∀ u a, Q u (f u a))
    (h_mono : ∀ u v a, Q u a → Q u (f v a)) :
    ∀ d base y S a, y < 2 ^ d → S.testBit y = true → Q (base + y) (foldBits f d base S a)
  | 0, base, y, S, a, hy, hbit => by
    have hy0 : y = 0 := by omega
    subst hy0
    dsimp only [foldBits]
    rw [testBit_zero_eq] at hbit
    simp only [beq_iff_eq] at hbit
    rw [hbit]; simp only [Nat.add_zero]
    exact h_intro base a
  | d + 1, base, y, S, a, hy, hbit => by
    dsimp only [foldBits]
    have hne : S ≠ 0 := by intro h0; subst h0; simp at hbit
    have hbeq : Nat.beq S 0 = false := by
      cases hb : Nat.beq S 0 with
      | false => rfl
      | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    let half := 1 <<< d
    have hhalf : half = 2 ^ d := shift1_eq_pow d
    by_cases hlt : y < half
    · have hlo_bit : (S % (1 <<< half)).testBit y = true := by
        rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
        simpa [hlt] using hbit
      have h1 := foldBits_hits h_intro h_mono d base y (S % (1 <<< half)) a (by omega) hlo_bit
      exact foldBits_preserves (fun v acc hq => h_mono (base + y) v acc hq) d (base + half) (S >>> half) _ h1
    · let y' := y - half
      have hy'_lt : y' < 2 ^ d := by
        rw [Nat.pow_succ'] at hy; omega
      have hhi_bit : (S >>> half).testBit y' = true := by
        rw [Nat.shiftRight_eq_div_pow, testBit_of_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
            show half + y' = y by omega, ← testBit_of_div_pow]
        exact hbit
      have h2 := foldBits_hits h_intro h_mono d (base + half) y' (S >>> half)
        (foldBits f d base (S % (1 <<< half)) a) hy'_lt hhi_bit
      simpa [show base + half + y' = base + y by omega] using h2

/-- Initial `s = 0` (`t = 0 -> t = 1`) windows at width `W` with `u R 0 = true`. -/
def initZeroTrueLoop (W : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | u0 + 1, acc =>
    let v := oddFromInitW W u0
    let na := if Nat.beq (v % 2) 1 then Nat.lor acc (1 <<< v) else acc
    initZeroTrueLoop W u0 na

/-- Warm (`s ≥ 1`) odd-tick windows at width `W` (`3 ≤ W`) with `u R s = true`. -/
def warmOddTrueLoop (W : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let u := k <<< 3
    let insT (v a : Nat) : Nat := if Nat.beq (v % 2) 1 then Nat.lor a (1 <<< v) else a
    let a1 := insT (oddDstepW W u false false) acc
    let a2 := insT (oddDstepW W u false true) a1
    let a3 := insT (oddDstepW W u true false) a2
    warmOddTrueLoop W k (insT (oddDstepW W u true true) a3)

def stepMaskBits (W : Nat) (wantBit : Bool) (S : Nat) : Nat :=
  let wb := if wantBit then 1 else 0
  foldBits (fun u acc =>
    let insIf (v a : Nat) : Nat := if Nat.beq (v % 2) wb then Nat.lor a (1 <<< v) else a
    let a1 := insIf (oddDstepW W u false false) acc
    let a2 := insIf (oddDstepW W u false true) a1
    let a3 := insIf (oddDstepW W u true false) a2
    insIf (oddDstepW W u true true) a3) W 0 S 0

def simZeroTrueTail (W : Nat) (bs : List Bool) : Nat :=
  bs.foldl (fun S b => stepMaskBits W b S) (initZeroTrueLoop W (1 <<< (W + 1)) 0)

def simWarmTrueTail (W : Nat) (bs : List Bool) : Nat :=
  bs.foldl (fun S b => stepMaskBits W b S) (warmOddTrueLoop W (1 <<< (W - 3)) 0)

private theorem testBit_ins_self (v a : Nat) : (Nat.lor a (1 <<< v)).testBit v = true := by
  rw [testBit_nat_lor, shift1_eq_pow, Nat.testBit_two_pow]; simp

private theorem testBit_ins_mono {y v a : Nat} (h : a.testBit y = true) :
    (Nat.lor a (1 <<< v)).testBit y = true := by
  rw [testBit_nat_lor, h]; rfl

private theorem initZeroTrueLoop_hits (W : Nat) :
    ∀ N u0 acc, u0 < N → (oddFromInitW W u0).testBit 0 = true →
      (initZeroTrueLoop W N acc).testBit (oddFromInitW W u0) = true
  | 0, _, _, hlt, _ => by omega
  | n + 1, u0, acc, hlt, h0 => by
    have mono : ∀ m y a, a.testBit y = true → (initZeroTrueLoop W m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih =>
        intro y a h; dsimp only [initZeroTrueLoop]
        cases Nat.beq (oddFromInitW W m % 2) 1
        · exact ih y a h
        · exact ih y _ (testBit_ins_mono h)
    dsimp only [initZeroTrueLoop]
    by_cases heq : u0 = n
    · subst heq
      rw [testBit_zero_eq] at h0; simp only [beq_iff_eq] at h0
      rw [h0]; simp only [Nat.beq_refl, ↓reduceIte]
      exact mono u0 _ _ (testBit_ins_self _ _)
    · exact initZeroTrueLoop_hits W n u0 _ (by omega) h0

private theorem warmOddTrueLoop_hits (W : Nat) :
    ∀ N k acc (x1 x2 : Bool), k < N → (oddDstepW W (k <<< 3) x1 x2).testBit 0 = true →
      (warmOddTrueLoop W N acc).testBit (oddDstepW W (k <<< 3) x1 x2) = true
  | 0, _, _, _, _, hlt, _ => by omega
  | n + 1, k, acc, x1, x2, hlt, h0 => by
    let insT (v a : Nat) : Nat := if Nat.beq (v % 2) 1 then Nat.lor a (1 <<< v) else a
    have ins_m : ∀ y v a, a.testBit y = true → (insT v a).testBit y = true := by
      intro y v a h; dsimp only [insT]; cases Nat.beq (v % 2) 1
      · exact h
      · exact testBit_ins_mono h
    have ins_s : ∀ v a, v.testBit 0 = true → (insT v a).testBit v = true := by
      intro v a hv; dsimp only [insT]
      rw [testBit_zero_eq] at hv; simp only [beq_iff_eq] at hv
      rw [hv]; simp only [Nat.beq_refl, ↓reduceIte]; exact testBit_ins_self _ _
    have mono : ∀ m y a, a.testBit y = true → (warmOddTrueLoop W m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih =>
        intro y a h; dsimp only [warmOddTrueLoop]
        exact ih y _ (ins_m _ _ _ (ins_m _ _ _ (ins_m _ _ _ (ins_m _ _ _ h))))
    dsimp only [warmOddTrueLoop]
    by_cases heq : k = n
    · subst heq
      apply mono k
      cases x1 <;> cases x2
      · exact ins_m _ _ _ (ins_m _ _ _ (ins_m _ _ _ (ins_s _ _ h0)))
      · exact ins_m _ _ _ (ins_m _ _ _ (ins_s _ _ h0))
      · exact ins_m _ _ _ (ins_s _ _ h0)
      · exact ins_s _ _ h0
    · exact warmOddTrueLoop_hits W n k _ x1 x2 (by omega) h0

private theorem stepMaskBits_hits {W u : Nat} {wantBit : Bool} {S : Nat} (x1 x2 : Bool)
    (hu_lt : u < 2 ^ W) (hS : S.testBit u = true)
    (hb : (oddDstepW W u x1 x2).testBit 0 = wantBit) :
    (stepMaskBits W wantBit S).testBit (oddDstepW W u x1 x2) = true := by
  unfold stepMaskBits
  let wb := if wantBit then 1 else 0
  let insIf (v a : Nat) : Nat := if Nat.beq (v % 2) wb then Nat.lor a (1 <<< v) else a
  have ins_m : ∀ y v a, a.testBit y = true → (insIf v a).testBit y = true := by
    intro y v a h; dsimp only [insIf]; cases Nat.beq (v % 2) wb
    · exact h
    · exact testBit_ins_mono h
  have ins_s : ∀ v a, v.testBit 0 = wantBit → (insIf v a).testBit v = true := by
    intro v a hv; dsimp only [insIf, wb]
    rw [testBit_zero_eq] at hv
    cases wantBit with
    | false =>
      simp only [beq_eq_false_iff_ne] at hv
      have r0 : v % 2 = 0 := by omega
      rw [r0]; exact testBit_ins_self _ _
    | true =>
      simp only [beq_iff_eq] at hv
      rw [hv]; exact testBit_ins_self _ _
  let stepU (z a : Nat) : Nat :=
    insIf (oddDstepW W z true true)
      (insIf (oddDstepW W z true false)
        (insIf (oddDstepW W z false true)
          (insIf (oddDstepW W z false false) a)))
  let Q (z res : Nat) : Prop :=
    ∀ b1 b2, (oddDstepW W z b1 b2).testBit 0 = wantBit → res.testBit (oddDstepW W z b1 b2) = true
  have h_intro : ∀ z a, Q z (stepU z a) := by
    intro z a b1 b2 hbit
    dsimp only [stepU]
    cases b1 <;> cases b2
    · exact ins_m _ _ _ (ins_m _ _ _ (ins_m _ _ _ (ins_s _ _ hbit)))
    · exact ins_m _ _ _ (ins_m _ _ _ (ins_s _ _ hbit))
    · exact ins_m _ _ _ (ins_s _ _ hbit)
    · exact ins_s _ _ hbit
  have h_mono : ∀ z v a, Q z a → Q z (stepU v a) := by
    intro z v a hq b1 b2 hbit
    dsimp only [stepU]
    exact ins_m _ _ _ (ins_m _ _ _ (ins_m _ _ _ (ins_m _ _ _ (hq b1 b2 hbit))))
  have h := foldBits_hits h_intro h_mono W 0 u S 0 hu_lt hS
  simp only [Nat.zero_add] at h
  exact h x1 x2 hb

private theorem foldl_stepMaskBits_hits (W : Nat) (hW : 1 ≤ W) (R : Nat → Bool) :
    ∀ (bs : List Bool) (s : Nat) (S : Nat),
      S.testBit (encOddW W (drv altCol R (2 * s + 1))) = true →
      (∀ i, i < bs.length → u R (s + 1 + i) = bs.getD i false) →
      (bs.foldl (fun M b => stepMaskBits W b M) S).testBit
        (encOddW W (drv altCol R (2 * (s + bs.length) + 1))) = true
  | [], s, S, hS, _ => by simpa using hS
  | b :: bs, s, S, hS, hread => by
    simp only [List.foldl_cons, List.length_cons]
    have hstep := encOddW_drv_step2 W R (2 * s + 1) (by omega)
    rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at hstep
    have hb0 : (encOddW W (drv altCol R (2 * (s + 1) + 1))).testBit 0 = b := by
      have he := testBit_encOddW W (drv altCol R (2 * (s + 1) + 1)) 0
      simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
      exact he.trans (hread 0 (by simp))
    rw [hstep] at hb0
    have hS1 := stepMaskBits_hits (drv altCol R (2 * s + 1) (W + 1)) (drv altCol R (2 * s + 1) (W + 2))
      (encOddW_lt W _) hS hb0
    rw [← hstep] at hS1
    have ih := foldl_stepMaskBits_hits W hW R bs (s + 1) (stepMaskBits W b S) hS1 (fun i hi => by
      have hr := hread (i + 1) (by simp; omega)
      simpa [show s + 1 + 1 + i = s + 1 + (i + 1) by omega] using hr)
    simpa [show s + 1 + bs.length = s + (bs.length + 1) by omega] using ih

private theorem simZeroTrueTail_hits {W : Nat} (hW : 1 ≤ W) (R : Nat → Bool) (bs : List Bool)
    (hr : Reads (u R) 0 (true :: bs)) :
    (simZeroTrueTail W bs).testBit (encOddW W (drv altCol R (2 * bs.length + 1))) = true := by
  unfold simZeroTrueTail
  have hu0_lt : encOddW (W + 1) (drv altCol R 0) < 1 <<< (W + 1) := by
    rw [shift1_eq_pow]; exact encOddW_lt (W + 1) _
  have hstep1 := encOddW_drv_one W R
  have hb0 : (encOddW W (drv altCol R 1)).testBit 0 = true := by
    have he := testBit_encOddW W (drv altCol R 1) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    exact he.trans (hr 0 (by simp))
  rw [hstep1] at hb0
  have hinit := initZeroTrueLoop_hits W (1 <<< (W + 1)) (encOddW (W + 1) (drv altCol R 0)) 0 hu0_lt hb0
  rw [← hstep1] at hinit
  have h := foldl_stepMaskBits_hits W hW R bs 0 _ hinit (fun i hi => by
    simpa [show 0 + 1 + i = i + 1 by omega] using hr (i + 1) (by simp; omega))
  simpa using h

private theorem simWarmTrueTail_hits {W s : Nat} (hW : 3 ≤ W) (hs : 1 ≤ s) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) s (true :: bs)) :
    (simWarmTrueTail W bs).testBit (encOddW W (drv altCol R (2 * (s + bs.length) + 1))) = true := by
  unfold simWarmTrueTail
  let sp := s - 1
  have hstep := encOddW_drv_step2 W R (2 * sp + 1) (by omega)
  rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega] at hstep
  have hb0 : (encOddW W (drv altCol R (2 * s + 1))).testBit 0 = true := by
    have he := testBit_encOddW W (drv altCol R (2 * s + 1)) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    exact he.trans (hr 0 (by simp))
  rw [hstep] at hb0
  obtain ⟨hdiv8, hk_lt⟩ := oddDstepW_bit0_true_div8 hW (encOddW_lt W _) hb0
  rw [hdiv8] at hb0 hstep
  have hwarm := warmOddTrueLoop_hits W (1 <<< (W - 3))
    (encOddW W (drv altCol R (2 * sp + 1)) / 8) 0
    (drv altCol R (2 * sp + 1) (W + 1)) (drv altCol R (2 * sp + 1) (W + 2)) hk_lt hb0
  rw [← hstep] at hwarm
  exact foldl_stepMaskBits_hits W (by omega) R bs s _ hwarm (fun i hi => by
    simpa [show s + (i + 1) = s + 1 + i by omega] using hr (i + 1) (by simp; omega))

/-! ### Section 3: Four Unconditional Local `GE3` Exclusions on Every Right Half `R` -/

private theorem chk_225_zero :
    simZeroTrueTail 6 [false, true, false, true, false, false, false, false, true] = 0 := by
  decide +kernel

private theorem chk_225_warm :
    simWarmTrueTail 6 [false, true, false, true, false, false, false, false, true] = 0 := by
  decide +kernel

private theorem chk_352_warm :
    simWarmTrueTail 6 [false, false, true, false, false, false, false, true, false, true] = 0 := by
  decide +kernel

private theorem chk_2552_warm :
    simWarmTrueTail 8 [false, true, false, false, false, false, true, false, false, false, false, true, false, true] = 0 := by
  decide +kernel

private theorem chk_4524_zero :
    simZeroTrueTail 11 [false, false, false, true, false, false, false, false, true, false, true, false, false, false, true] = 0 := by
  decide +kernel

private theorem chk_4524_warm :
    simWarmTrueTail 11 [false, false, false, true, false, false, false, false, true, false, true, false, false, false, true] = 0 := by
  decide +kernel

/-- **Universal Exclusion of `(2, 2, 5)` (`not_reads_225`):** for **every** right half `R` and
**every** step `s`, `u R` does not read `gapWord [2, 2, 5]` from `s`. -/
theorem not_reads_225 (R : Nat → Bool) (s : Nat) : ¬ Reads (u R) s (gapWord [2, 2, 5]) := by
  intro hr
  have hgw : gapWord [2, 2, 5] = true :: [false, true, false, true, false, false, false, false, true] := rfl
  rw [hgw] at hr
  cases s with
  | zero =>
    have hh := simZeroTrueTail_hits (W := 6) (by decide) R _ hr
    rw [chk_225_zero] at hh; simp at hh
  | succ s' =>
    have hh := simWarmTrueTail_hits (W := 6) (by decide) (by omega) R _ hr
    rw [chk_225_warm] at hh; simp at hh

/-- **Universal Exclusion of `(4, 5, 2, 4)` (`not_reads_4524`):** for **every** right half `R` and
**every** step `s`, `u R` does not read `gapWord [4, 5, 2, 4]` from `s`. -/
theorem not_reads_4524 (R : Nat → Bool) (s : Nat) : ¬ Reads (u R) s (gapWord [4, 5, 2, 4]) := by
  intro hr
  have hgw : gapWord [4, 5, 2, 4] =
      true :: [false, false, false, true, false, false, false, false, true, false, true, false, false, false, true] := rfl
  rw [hgw] at hr
  cases s with
  | zero =>
    have hh := simZeroTrueTail_hits (W := 11) (by decide) R _ hr
    rw [chk_4524_zero] at hh; simp at hh
  | succ s' =>
    have hh := simWarmTrueTail_hits (W := 11) (by decide) (by omega) R _ hr
    rw [chk_4524_warm] at hh; simp at hh

/-- **Universal Exclusion of `(3, 5, 2)` for `s ≥ 1` (`not_reads_352_of_pos`):** for **every**
right half `R` and **every** `s ≥ 1`, `u R` does not read `gapWord [3, 5, 2]` from `s`. -/
theorem not_reads_352_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 5, 2]) := by
  intro hr
  have hgw : gapWord [3, 5, 2] = true :: [false, false, true, false, false, false, false, true, false, true] := rfl
  rw [hgw] at hr
  have hh := simWarmTrueTail_hits (W := 6) (by decide) hs R _ hr
  rw [chk_352_warm] at hh; simp at hh

/-- **Universal Exclusion of `(2, 5, 5, 2)` for `s ≥ 1` (`not_reads_2552_of_pos`):** for **every**
right half `R` and **every** `s ≥ 1`, `u R` does not read `gapWord [2, 5, 5, 2]` from `s`. -/
theorem not_reads_2552_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [2, 5, 5, 2]) := by
  intro hr
  have hgw : gapWord [2, 5, 5, 2] =
      true :: [false, true, false, false, false, false, true, false, false, false, false, true, false, true] := rfl
  rw [hgw] at hr
  have hh := simWarmTrueTail_hits (W := 8) (by decide) hs R _ hr
  rw [chk_2552_warm] at hh; simp at hh

/-! ### Section 4: The One-Way `{3, 5}` Gate-Trap Bridge for `(2, 5, 5, 3)` -/

def codesMask : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => codesMask cs (Nat.lor acc (1 <<< c))

private theorem codesMask_mem : ∀ (cs : List Nat) (acc u : Nat),
    (codesMask cs acc).testBit u = true → acc.testBit u = true ∨ u ∈ cs
  | [], _, _, h => Or.inl h
  | c :: cs, acc, u, h => by
    rcases codesMask_mem cs (Nat.lor acc (1 <<< c)) u h with hor | hmem
    · rw [testBit_nat_lor, Bool.or_eq_true] at hor
      rcases hor with ha | hc
      · exact Or.inl ha
      · rw [shift1_eq_pow, Nat.testBit_two_pow] at hc
        have heq : c = u := by simpa using hc
        exact Or.inr (List.mem_cons.mpr (Or.inl heq.symm))
    · exact Or.inr (List.mem_cons.mpr (Or.inr hmem))

private theorem chk_2553_trap :
    let endM := simWarmTrueTail 16
      [false, true, false, false, false, false, true, false, false, false, false, true, false, false, true]
    let trapM := codesMask trapCodes 0
    Nat.beq (Nat.lor endM trapM) trapM = true := by
  decide +kernel

private theorem decode_encOddW_16 (R : Nat → Bool) (t : Nat) :
    decode (encOddW 16 (drv altCol R t)) = win R t := by
  unfold decode win rowOf
  refine seg_congr 16 _ _ (fun i hi => ?_)
  have he := testBit_encOddW 16 (drv altCol R t) i
  simp only [hi, decide_true, Bool.true_and] at he
  rw [he, show i + 1 = 0 + i + 1 by omega]

/-- **One-Way `{3, 5}` Gate-Trap Entry on `(2, 5, 5, 3)` (`reads_2553_enters_trap`):** for **every**
right half `R` and **every** `s ≥ 1`, reading `gapWord [2, 5, 5, 3]` from `s` puts the odd-tick
width-16 window `win R (2 * (s + 15) + 1)` inside `Rule30GateTrap.trap`. -/
theorem reads_2553_enters_trap (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 5, 5, 3])) :
    win R (2 * (s + 15) + 1) ∈ trap := by
  have hgw : gapWord [2, 5, 5, 3] =
      true :: [false, true, false, false, false, false, true, false, false, false, false, true, false, false, true] := rfl
  rw [hgw] at hr
  have hh := simWarmTrueTail_hits (W := 16) (by decide) hs R _ hr
  simp only [List.length_cons, List.length_nil] at hh
  have hsub := chk_2553_trap
  dsimp only at hsub
  simp only [Nat.beq_eq] at hsub
  have hor : (Nat.lor (simWarmTrueTail 16
      [false, true, false, false, false, false, true, false, false, false, false, true, false, false, true])
      (codesMask trapCodes 0)).testBit (encOddW 16 (drv altCol R (2 * (s + 15) + 1))) = true := by
    rw [testBit_nat_lor, hh]; rfl
  rw [hsub] at hor
  rcases codesMask_mem trapCodes 0 _ hor with h0 | hmem
  · simp at h0
  · rw [← decode_encOddW_16 R (2 * (s + 15) + 1)]
    exact List.mem_map_of_mem hmem

private theorem not_reads_2553_strict_gt (R : Nat → Bool) {s1 s2 : Nat}
    (hs1 : 1 ≤ s1) (hlt : s1 < s2)
    (h1 : Reads (u R) s1 (gapWord [2, 5, 5, 3]))
    (h2 : Reads (u R) s2 (gapWord [2, 5, 5, 3])) : False := by
  have hu2_0 : u R s2 = true := by simpa [gapWord] using h2 0 (by decide)
  have hu2_2 : u R (s2 + 2) = true := by simpa [gapWord] using h2 2 (by decide)
  by_cases hover : s2 < s1 + 15
  · let d := s2 - s1
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ 14 := by omega
    have hs2_eq : s2 = s1 + d := by omega
    have hs22_eq : s2 + 2 = s1 + (d + 2) := by omega
    rw [hs2_eq] at hu2_0
    rw [hs22_eq] at hu2_2
    have hbit_d : (gapWord [2, 5, 5, 3]).getD d false = true := by
      rw [← h1 d (by show d < 16; omega)]; exact hu2_0
    by_cases hd14 : d = 14
    · rw [hd14] at hbit_d; simp [gapWord] at hbit_d
    · have hbit_d2 : (gapWord [2, 5, 5, 3]).getD (d + 2) false = true := by
        rw [← h1 (d + 2) (by show d + 2 < 16; omega)]; exact hu2_2
      have hbad : ∀ k < 14, k ≥ 1 →
          !((gapWord [2, 5, 5, 3]).getD k false && (gapWord [2, 5, 5, 3]).getD (k + 2) false) = true := by
        intro k hk14 hk1
        have hall : (List.range 14).all (fun k =>
            decide (k = 0) || !((gapWord [2, 5, 5, 3]).getD k false && (gapWord [2, 5, 5, 3]).getD (k + 2) false)) = true := by
          decide +kernel
        have hm := List.all_eq_true.mp hall k (List.mem_range.mpr hk14)
        simpa [show k ≠ 0 by omega] using hm
      have hf := hbad d (by omega) hd_pos
      rw [hbit_d, hbit_d2] at hf; simp at hf
  · have hge15 : s1 + 15 ≤ s2 := by omega
    have htrap := reads_2553_enters_trap R hs1 h1
    rcases gaps_of_entry R (by omega) htrap s2 (by omega) hu2_0 with ⟨_, hf2, _⟩ | ⟨_, hf2, _⟩
    · rw [hf2] at hu2_2; exact Bool.noConfusion hu2_2
    · rw [hf2] at hu2_2; exact Bool.noConfusion hu2_2

/-- **At-Most-Once Theorem for `(2, 5, 5, 3)` (`reads_2553_at_most_once`):** for **every** right
half `R : Nat → Bool`, `gapWord [2, 5, 5, 3]` can be read from at most one step `s ≥ 1`. -/
theorem reads_2553_at_most_once (R : Nat → Bool) {s1 s2 : Nat}
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (h1 : Reads (u R) s1 (gapWord [2, 5, 5, 3]))
    (h2 : Reads (u R) s2 (gapWord [2, 5, 5, 3])) : s1 = s2 := by
  by_cases hlt : s1 < s2
  · exact False.elim (not_reads_2553_strict_gt R hs1 hlt h1 h2)
  · by_cases hgt : s2 < s1
    · exact False.elim (not_reads_2553_strict_gt R hs2 hgt h2 h1)
    · omega

/-- **Eventual Absence of `(2, 5, 5, 3)` on Every Right Half (`eventually_not_reads_2553`):**
every right half `R` has a cutoff `S` beyond which `u R` never reads `gapWord [2, 5, 5, 3]`. -/
theorem eventually_not_reads_2553 (R : Nat → Bool) :
    ∃ S, ∀ s, S ≤ s → ¬ Reads (u R) s (gapWord [2, 5, 5, 3]) := by
  by_cases hex : ∃ s1, 1 ≤ s1 ∧ Reads (u R) s1 (gapWord [2, 5, 5, 3])
  · obtain ⟨s1, hs1, h1⟩ := hex
    refine ⟨s1 + 1, fun s hs hr => ?_⟩
    have heq := reads_2553_at_most_once R hs1 (by omega) h1 hr
    omega
  · refine ⟨1, fun s hs hr => hex ⟨s, hs, hr⟩⟩

/-- **Coupled `Psi R` Consequence of `(2, 5, 5, 3)` (`not_finSupp_Psi_of_reads_2553`):** under open
`Q01Gap`, any right half `R` that ever reads `gapWord [2, 5, 5, 3]` at `s ≥ 1` has `¬ FinSupp (Psi R)`. -/
theorem not_finSupp_Psi_of_reads_2553 (hQ : Q01Gap) (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 5, 5, 3])) :
    ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_Q01Gap hQ R (by omega) (reads_2553_enters_trap R hs hr)

/-! ### Section 5: Width-Free `NoSeed` Reduction (`GE2FiveWords` & `NoSeedGE2FiveWords`) -/

/-- Negated even-time sample stream `j ↦ !b (2 * j)` of a left trace `b`. -/
def kickOfLeft (b : Nat → Bool) (j : Nat) : Bool := !b (2 * j)

/-- `b` avoids reading `w` on `kickOfLeft b` inside the `m`-pair prefix `0 .. m - 1`. -/
def AvoidsWordBefore (b : Nat → Bool) (m : Nat) (w : List Bool) : Prop :=
  ∀ j, j + w.length ≤ m → ¬ Reads (kickOfLeft b) j w

/-- The five excluded `GE3` gap words established without any fixed-width condensation table. -/
def fiveExcludedGapWords : List (List Bool) :=
  ([[2, 2, 5], [3, 5, 2], [2, 5, 5, 2], [4, 5, 2, 4], [2, 5, 5, 3]] : List (List Nat)).map gapWord

/-- **Width-Free Strengthened Left-Trace Language (`GE2FiveWords`):** `GE2 b m` together with
exclusion of `[2, 2, 5]`, `[3, 5, 2]`, `[2, 5, 5, 2]`, `[4, 5, 2, 4]`, and `[2, 5, 5, 3]` on
`kickOfLeft b` across `0 .. m - 1`. -/
def GE2FiveWords (b : Nat → Bool) (m : Nat) : Prop :=
  GE2 b m ∧ ∀ w ∈ fiveExcludedGapWords, AvoidsWordBefore b m w

/-- **Open Width-Free Hypothesis `NoSeedGE2FiveWords`:** no finite integer left seed `X` keeps all
its trace prefixes in `GE2FiveWords`. -/
def NoSeedGE2FiveWords : Prop := ∀ X : Nat, ¬ ∀ m, GE2FiveWords (tr X) m

theorem noSeed_GE2FiveWords_of_noSeed_GE2 (h : NoSeedGE2) : NoSeedGE2FiveWords :=
  fun X hall => h X (fun m => (hall m).1)

theorem noSeed_GE2FiveWords_of_Q01 (hQ : Rule30PeriodTwo.Q01) : NoSeedGE2FiveWords :=
  noSeed_GE2FiveWords_of_noSeed_GE2 (noSeed_GE2_of_Q01 hQ)

/-- **Eventual `GE2FiveWords` Membership Under `AltFrom T` (`lang_GE2FiveWords`):** under
`AltFrom T`, every late left trace starting at a white cell of column `-1` lies in `GE2FiveWords`
for all prefix lengths `m`. -/
theorem lang_GE2FiveWords (T : Nat) (hT : Rule30PeriodTwoWidth13.AltFrom T) :
    ∃ K, ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) = false →
      ∀ m, GE2FiveWords (fun s => cell (T + 2 * k0 + 1 + s) (-1)) m := by
  obtain ⟨K1, hK1⟩ := lang_GE2 T hT
  obtain ⟨S, hS⟩ := eventually_not_reads_2553 (cellRight T)
  refine ⟨K1 + S + 1, fun k0 hk0 hw m => ⟨hK1 k0 (by omega) hw m, ?_⟩⟩
  intro w hw_mem j hj hr
  have hrel : ∀ i, kickOfLeft (fun s => cell (T + 2 * k0 + 1 + s) (-1)) (j + i) =
      u (cellRight T) (k0 + j + i) := by
    intro i
    dsimp only [kickOfLeft]
    rw [show T + 2 * k0 + 1 + 2 * (j + i) = T + 2 * (k0 + j + i) + 1 by omega,
        ← Rule30PeriodTwo.p1_odd hT (k0 + j + i),
        show T + 2 * (k0 + j + i) + 1 = T + (2 * (k0 + j + i) + 1) by omega]
    exact cell_eq_drv_altCol hT (2 * (k0 + j + i) + 1) 1
  have hr_u : Reads (u (cellRight T)) (k0 + j) w := by
    intro i hi
    rw [← hrel i]
    exact hr i hi
  have hk_pos : 1 ≤ k0 + j := by omega
  have hk_S : S ≤ k0 + j := by omega
  unfold fiveExcludedGapWords at hw_mem
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
  rcases hw_mem with ⟨gs, rfl | rfl | rfl | rfl | rfl, rfl⟩
  · exact not_reads_225 (cellRight T) (k0 + j) hr_u
  · exact not_reads_352_of_pos (cellRight T) hk_pos hr_u
  · exact not_reads_2552_of_pos (cellRight T) hk_pos hr_u
  · exact not_reads_4524 (cellRight T) (k0 + j) hr_u
  · exact hS (k0 + j) hk_S hr_u

/-- **Width-Free Period-Two Exclusion (`not_eventually_period_two_of_noSeed_GE2FiveWords`):**
if no finite left seed stays in `GE2FiveWords` forever, column `0` of single-cell Rule 30 is not
eventually 2-periodic for any transient. -/
theorem not_eventually_period_two_of_noSeed_GE2FiveWords (h : NoSeedGE2FiveWords) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
  rintro ⟨T0, hp⟩
  obtain ⟨T, hT⟩ := Rule30PeriodTwo.normalize hp
  obtain ⟨K, hK⟩ := lang_GE2FiveWords T hT
  have hwhite : ∃ k0, K ≤ k0 ∧ cell (T + 2 * k0 + 1) (-1) = false := by
    refine Classical.byContradiction fun hno' => ?_
    have hno : ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) ≠ false :=
      fun k0 hk hc => hno' ⟨k0, hk, hc⟩
    apply not_eventually_const (rowNat T) (T + 2 * K)
    intro t ht
    rw [tr_rowNat T (alt_guard0 hT) t]
    rcases exists_half t with ⟨j, rfl | rfl⟩
    · exact Rule30PeriodTwo.m1_even hT j
    · rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega]
      cases hc : cell (T + 2 * j + 1) (-1)
      · exact absurd hc (hno j (by omega))
      · rfl
  obtain ⟨k0, hk0, hw⟩ := hwhite
  apply h (rowNat (T + 2 * k0 + 1))
  intro m
  have hfun : tr (rowNat (T + 2 * k0 + 1)) = fun s => cell (T + 2 * k0 + 1 + s) (-1) :=
    funext (tr_rowNat _ (alt_guard hT k0))
  rw [hfun]
  exact hK k0 hk0 hw m

end Rule30PeriodTwoExclusions
end Ruliology.CellularAutomata
