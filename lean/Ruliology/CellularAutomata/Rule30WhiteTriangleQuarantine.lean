module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Rule 30: universal East-Tip large-jump precursors and white-triangle quarantine

Precursor obstructions and local white-triangle jump ceilings for East-Tip trajectories on
arbitrary bi-infinite Rule 30 evolutions `Rule30Realization.evol x`.

An East-Tip step `IsEastTipStep x t x0 x1` tracks a black cell `x0` at time `t` whose next black
cell at time `t + 1` at or east of `x0 - 1` sits at `x1`, with every cell in `[x0 - 1, x1)` white
at time `t + 1`. Every eastward jump `x1 - x0 = k ≥ 1` forces a solid black bar across
`[x0 - 2, x0 + k - 2]` at time `t`. If there is a preceding step, its tip is at
`z = x0 + 1` at time `t - 1`. For `k ≥ 4`, the bar from `z + 1` through `x0 + k - 2` then
forces a `(1, 0, 0)` prefix starting at `z` in that earlier row. Backward propagation via
`Rule30Realization.rule_left` and finite-state checks give the following obstructions
without periodicity or single-seed assumptions.

* `east_tip_large_jump_forbidden_patterns`: no East-Tip trajectory executes `[+j, -1, -1, +k]`
  with `j ≥ 0` and `k ≥ 4`, `[+1, -1, +k]` with `k ≥ 7` (4-state 5-step check), or
  `[-1, -1, -1, +k]` with `k ≥ 13` (16-state 9-step check).
* `universal_large_jump_precursor_ge13`: in any Rule 30 evolution `evol x` with an East-Tip
  sequence `IsEastTipSeq x xL`, every jump `xL (t + 1) - xL t ≥ 13` at `t ≥ 3` forces
  `xL (t - 1) - xL (t - 2) = 0 ∧ xL t - xL (t - 1) = -1`.
* `white_triangle_quarantine_Q1_to_Q4`: from a local white-triangle tip
  `(evol x t x0, evol x t (x0 + 1), evol x t (x0 + 2)) = (true, true, false)`, 32-state and
  128-state checks enforce the four jump ceilings `[0, 0, -1, +k] → k ≤ 3`,
  `[-1, 0, -1, +k] → k ≤ 12`, `[-1, -1, 0, -1, +k] → k ≤ 12`, and `[0, -1, 0, -1, +k] → k ≤ 18`.

Unlike static vertical white-run column walls (`Rule30FiniteWhiteRuns`, `Rule30WhiteTenWall`,
`Rule30WhiteEighteenWall`, `Rule30WhiteRunBlocks`) or single-row sideways preimage synchronization
(`Rule30SidewaysSynchronization`), these bounds constrain moving East-Tip step sequences and
multi-row preimages directly on `Rule30Realization.evol`. Rule 30 Prize Problems 1, 2, and 3 remain
open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteTriangleQuarantine

open Rule30Jen Rule30Realization

/-- One step of an East-Tip trajectory from `x0` at time `t` to `x1` at time `t + 1`:
`x0` is black at `t`, `x1 ≥ x0 - 1`, every cell in `[x0 - 1, x1)` is white at `t + 1`,
and `x1` is black at `t + 1`. -/
def IsEastTipStep (x : Int → Bool) (t : Nat) (x0 x1 : Int) : Prop :=
  evol x t x0 = true ∧ x0 - 1 ≤ x1 ∧
  (∀ y : Int, x0 - 1 ≤ y → y < x1 → evol x (t + 1) y = false) ∧
  evol x (t + 1) x1 = true

/-- A full East-Tip trajectory `xL : Nat → Int` on `Rule30Realization.evol x`. -/
def IsEastTipSeq (x : Int → Bool) (xL : Nat → Int) : Prop :=
  (∀ t, evol x t (xL t) = true) ∧
  (∀ t, xL t - 1 ≤ xL (t + 1)) ∧
  (∀ t (y : Int), xL t - 1 ≤ y → y < xL (t + 1) → evol x (t + 1) y = false)

private theorem isEastTipSeq_step {x : Int → Bool} {xL : Nat → Int}
    (hL : IsEastTipSeq x xL) (t : Nat) : IsEastTipStep x t (xL t) (xL (t + 1)) :=
  ⟨hL.1 t, hL.2.1 t, hL.2.2 t, hL.1 (t + 1)⟩

private theorem rule_false_of_right_true {a b : Bool} (h : rule a b true = false) : a = true := by
  cases a <;> cases b <;> simp [rule] at h ⊢

private theorem rule_false_of_mid_true {a c : Bool} (h : rule a true c = false) : a = true := by
  cases a <;> cases c <;> simp [rule] at h ⊢

private theorem rule_true_of_left_true {b c : Bool} (h : rule true b c = true) :
    b = false ∧ c = false := by
  cases b <;> cases c <;> simp [rule] at h ⊢

private theorem rule_true_of_left_mid_false {c : Bool} (h : rule false false c = true) :
    c = true := by
  cases c <;> simp [rule] at h ⊢

private theorem evol_left (x : Int → Bool) (t : Nat) (p : Int) :
    xor (evol x (t + 1) p) (evol x t p || evol x t (p + 1)) = evol x t (p - 1) :=
  (rule_left (evol x t (p - 1)) (evol x t p) (evol x t (p + 1))).symm

/-- Every eastward jump `+k` (`k ≥ 1`) from `x0` at time `t` forces a solid black bar
`evol x t y = true` for all `x0 - 2 ≤ y ≤ x0 + k - 2`. -/
private theorem jump_solid_bar {x : Int → Bool} {t : Nat} {x0 : Int} {k : Nat} (hk : 1 ≤ k)
    (hstep : IsEastTipStep x t x0 (x0 + (k : Int))) :
    ∀ y : Int, x0 - 2 ≤ y → y ≤ x0 + (k : Int) - 2 → evol x t y = true := by
  have hx0 : evol x t x0 = true := hstep.1
  have hxm1 : evol x t (x0 - 1) = true := by
    have h0 : evol x (t + 1) x0 = false := hstep.2.2.1 x0 (by omega) (by omega)
    change rule (evol x t (x0 - 1)) (evol x t x0) (evol x t (x0 + 1)) = false at h0
    rw [hx0] at h0
    exact rule_false_of_mid_true h0
  have hxm2 : evol x t (x0 - 2) = true := by
    have h0 : evol x (t + 1) (x0 - 1) = false := hstep.2.2.1 (x0 - 1) (by omega) (by omega)
    change rule (evol x t ((x0 - 1) - 1)) (evol x t (x0 - 1)) (evol x t ((x0 - 1) + 1)) = false at h0
    rw [show (x0 - 1) - 1 = x0 - 2 by omega,
        show (x0 - 1) + 1 = x0 by omega, hx0] at h0
    exact rule_false_of_right_true h0
  have hright : ∀ m : Nat, m ≤ k - 2 → evol x t (x0 + (m : Int)) = true := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hx0
    | succ m ih =>
      intro hm
      have hprev : evol x t (x0 + (m : Int)) = true := ih (by omega)
      have h1 : evol x (t + 1) (x0 + (m : Int) + 1) = false :=
        hstep.2.2.1 (x0 + (m : Int) + 1) (by omega) (by omega)
      have h2 : evol x (t + 1) (x0 + (m : Int) + 2) = false :=
        hstep.2.2.1 (x0 + (m : Int) + 2) (by omega) (by omega)
      change rule (evol x t ((x0 + (m : Int) + 1) - 1)) (evol x t (x0 + (m : Int) + 1))
        (evol x t ((x0 + (m : Int) + 1) + 1)) = false at h1
      rw [show (x0 + (m : Int) + 1) - 1 = x0 + (m : Int) by omega,
          show (x0 + (m : Int) + 1) + 1 = x0 + (m : Int) + 2 by omega, hprev] at h1
      change rule (evol x t ((x0 + (m : Int) + 2) - 1)) (evol x t (x0 + (m : Int) + 2))
        (evol x t ((x0 + (m : Int) + 2) + 1)) = false at h2
      rw [show (x0 + (m : Int) + 2) - 1 = x0 + (m : Int) + 1 by omega] at h2
      have htarget : evol x t (x0 + (m : Int) + 1) = true := by
        cases hcur : evol x t (x0 + (m : Int) + 1)
        · rw [hcur] at h1 h2
          cases hnxt : evol x t (x0 + (m : Int) + 2)
          · rw [hnxt] at h1; simp [rule] at h1
          · rw [hnxt] at h2; simp [rule] at h2
        · rfl
      rw [show x0 + ((m + 1 : Nat) : Int) = x0 + (m : Int) + 1 by omega]
      exact htarget
  intro y hy1 hy2
  by_cases h1 : y = x0 - 2
  · rw [h1]; exact hxm2
  · by_cases h2 : y = x0 - 1
    · rw [h2]; exact hxm1
    · have hdef : y = x0 + ((y - x0).toNat : Int) := by omega
      rw [hdef]
      exact hright (y - x0).toNat (by omega)

/-- If a step precedes an eastward jump `+k` (`k ≥ 1`), that step has displacement `-1`. -/
private theorem jump_preceded_by_neg1 {x : Int → Bool} {t : Nat} {x_prev x0 : Int} {k : Nat}
    (hk : 1 ≤ k)
    (hprev : IsEastTipStep x t x_prev x0)
    (hnext : IsEastTipStep x (t + 1) x0 (x0 + (k : Int))) :
    x_prev = x0 + 1 := by
  have hxm1 : evol x (t + 1) (x0 - 1) = true :=
    jump_solid_bar hk hnext (x0 - 1) (by omega) (by omega)
  have hle : x_prev - 1 ≤ x0 := hprev.2.1
  by_cases hne : x_prev = x0 + 1
  · exact hne
  · exfalso
    have hfalse : evol x (t + 1) (x0 - 1) = false := hprev.2.2.1 (x0 - 1) (by omega) (by omega)
    rw [hxm1] at hfalse
    contradiction

/-- No eastward jump `+k ≥ 1` can be preceded by `[+j, -1]` with `j ≥ 2`. -/
private theorem no_jump_after_ge2_neg1 {x : Int → Bool} {t : Nat} {x0 : Int} {j k : Nat}
    (hj : 2 ≤ j) (hk : 1 ≤ k)
    (h0 : IsEastTipStep x t x0 (x0 + (j : Int)))
    (_h1 : IsEastTipStep x (t + 1) (x0 + (j : Int)) (x0 + (j : Int) - 1))
    (h2 : IsEastTipStep x (t + 2) (x0 + (j : Int) - 1) (x0 + (j : Int) - 1 + (k : Int))) :
    False := by
  have hbar : evol x (t + 2) (x0 + (j : Int) - 2) = true :=
    jump_solid_bar hk h2 (x0 + (j : Int) - 2) (by omega) (by omega)
  have hf1 : evol x (t + 1) (x0 + (j : Int) - 3) = false := h0.2.2.1 _ (by omega) (by omega)
  have hf2 : evol x (t + 1) (x0 + (j : Int) - 2) = false := h0.2.2.1 _ (by omega) (by omega)
  have hf3 : evol x (t + 1) (x0 + (j : Int) - 1) = false := h0.2.2.1 _ (by omega) (by omega)
  change rule (evol x (t + 1) ((x0 + (j : Int) - 2) - 1)) (evol x (t + 1) (x0 + (j : Int) - 2))
    (evol x (t + 1) ((x0 + (j : Int) - 2) + 1)) = true at hbar
  rw [show (x0 + (j : Int) - 2) - 1 = x0 + (j : Int) - 3 by omega,
      show (x0 + (j : Int) - 2) + 1 = x0 + (j : Int) - 1 by omega,
      hf1, hf2, hf3] at hbar
  simp [rule] at hbar

/-- A black cell `evol x t z = true` followed by a solid black bar on `z + 1 .. z + L` in row
`t + 1` forces row `t` to be `(1, 0, 0)`-periodic across `z + m`. -/
private theorem solid_bar_forces_100_periodic {x : Int → Bool} {t : Nat} {z : Int} {L : Nat}
    (hz : evol x t z = true)
    (hbar : ∀ j : Nat, 1 ≤ j → j ≤ L → evol x (t + 1) (z + (j : Int)) = true) :
    (∀ q : Nat, 3 * q ≤ L + 1 → evol x t (z + ((3 * q : Nat) : Int)) = true) ∧
    (∀ q : Nat, 3 * q + 1 ≤ L →
      evol x t (z + ((3 * q + 1 : Nat) : Int)) = false ∧
      evol x t (z + ((3 * q + 2 : Nat) : Int)) = false) := by
  have hmain : ∀ q : Nat,
      (3 * q ≤ L + 1 → evol x t (z + ((3 * q : Nat) : Int)) = true) ∧
      (3 * q + 1 ≤ L →
        evol x t (z + ((3 * q + 1 : Nat) : Int)) = false ∧
        evol x t (z + ((3 * q + 2 : Nat) : Int)) = false) := by
    intro q
    induction q with
    | zero =>
      refine ⟨fun _ => by simpa using hz, fun h1 => ?_⟩
      have hb1 : evol x (t + 1) (z + 1) = true := hbar 1 (by omega) (by omega)
      change rule (evol x t ((z + 1) - 1)) (evol x t (z + 1)) (evol x t ((z + 1) + 1)) = true at hb1
      rw [show (z + 1) - 1 = z by omega, hz] at hb1
      have ⟨hf1, hf2⟩ := rule_true_of_left_true hb1
      exact ⟨by simpa using hf1, by simpa [show z + (2 : Int) = (z + 1) + 1 by omega] using hf2⟩
    | succ q ih =>
      have h0 : 3 * (q + 1) ≤ L + 1 → evol x t (z + ((3 * (q + 1) : Nat) : Int)) = true := by
        intro hle
        have ⟨hf1, hf2⟩ := ih.2 (by omega)
        have hb2 : evol x (t + 1) (z + ((3 * q + 2 : Nat) : Int)) = true :=
          hbar (3 * q + 2) (by omega) (by omega)
        change rule (evol x t (z + ((3 * q + 2 : Nat) : Int) - 1))
          (evol x t (z + ((3 * q + 2 : Nat) : Int)))
          (evol x t (z + ((3 * q + 2 : Nat) : Int) + 1)) = true at hb2
        rw [show z + ((3 * q + 2 : Nat) : Int) - 1 = z + ((3 * q + 1 : Nat) : Int) by omega,
            show z + ((3 * q + 2 : Nat) : Int) + 1 = z + ((3 * (q + 1) : Nat) : Int) by omega,
            hf1, hf2] at hb2
        exact rule_true_of_left_mid_false hb2
      refine ⟨h0, fun h1 => ?_⟩
      have hcur : evol x t (z + ((3 * (q + 1) : Nat) : Int)) = true := h0 (by omega)
      have hb : evol x (t + 1) (z + ((3 * (q + 1) + 1 : Nat) : Int)) = true :=
        hbar (3 * (q + 1) + 1) (by omega) (by omega)
      change rule (evol x t (z + ((3 * (q + 1) + 1 : Nat) : Int) - 1))
        (evol x t (z + ((3 * (q + 1) + 1 : Nat) : Int)))
        (evol x t (z + ((3 * (q + 1) + 1 : Nat) : Int) + 1)) = true at hb
      rw [show z + ((3 * (q + 1) + 1 : Nat) : Int) - 1 = z + ((3 * (q + 1) : Nat) : Int) by omega,
          show z + ((3 * (q + 1) + 1 : Nat) : Int) + 1 = z + ((3 * (q + 1) + 2 : Nat) : Int) by omega,
          hcur] at hb
      exact rule_true_of_left_true hb
  exact ⟨fun q hq => (hmain q).1 hq, fun q hq => (hmain q).2 hq⟩

private theorem solid_bar_100_at {x : Int → Bool} {t : Nat} {z : Int} {L : Nat}
    (hz : evol x t z = true)
    (hbar : ∀ j : Nat, 1 ≤ j → j ≤ L → evol x (t + 1) (z + (j : Int)) = true) :
    ∀ m : Nat, m ≤ L ∨ (m = L + 1 ∧ m % 3 ≠ 1) →
      evol x t (z + (m : Int)) = decide (m % 3 = 0) := by
  have ⟨h0, h12⟩ := solid_bar_forces_100_periodic hz hbar
  intro m hm
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have hq := h0 (m / 3) (by omega)
    rw [show (m : Int) = ((3 * (m / 3) : Nat) : Int) by omega, hq, h]
    rfl
  · have hq := (h12 (m / 3) (by omega)).1
    rw [show (m : Int) = ((3 * (m / 3) + 1 : Nat) : Int) by omega, hq, h]
    rfl
  · have hq := (h12 (m / 3) (by omega)).2
    rw [show (m : Int) = ((3 * (m / 3) + 2 : Nat) : Int) by omega, hq, h]
    rfl

private def rowRev (x : Int → Bool) (r : Nat) (base : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => evol x r (base + ((n + 1 : Nat) : Int)) :: rowRev x r base n

private def mod3Rev (offset : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => decide ((offset + n) % 3 = 0) :: mod3Rev offset n

private theorem rowRev_eq_mod3Rev {x : Int → Bool} {r : Nat} {z base : Int} {offset L : Nat}
    (hbase : base + 1 = z + (offset : Int))
    (h100 : ∀ m : Nat, m ≤ L ∨ (m = L + 1 ∧ m % 3 ≠ 1) →
      evol x r (z + (m : Int)) = decide (m % 3 = 0)) :
    ∀ n : Nat, (∀ i : Nat, i < n → offset + i ≤ L ∨ (offset + i = L + 1 ∧ (offset + i) % 3 ≠ 1)) →
      rowRev x r base n = mod3Rev offset n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [rowRev, mod3Rev]
    rw [show base + ((n + 1 : Nat) : Int) = z + ((offset + n : Nat) : Int) by omega,
        h100 (offset + n) (hn n (by omega)),
        rowRev_eq_mod3Rev hbase h100 n (fun i hi => hn i (by omega))]

/-! ### Backward transitions (4, 16, 32, and 128 states) -/

private def step4 (st : Bool × Bool) (r1x : Bool) : Bool × Bool :=
  (xor r1x (st.1 || st.2), st.1)

private theorem step4_spec (x : Int → Bool) (t : Nat) (y : Int) :
    step4 (evol x t y, evol x t (y + 1)) (evol x (t + 1) y) =
    (evol x t (y - 1), evol x t y) := by
  simp only [step4, Prod.mk.injEq, and_true]
  exact evol_left x t y

private theorem runStep4_rowRev (x : Int → Bool) (t : Nat) (base : Int) :
    ∀ n : Nat,
      List.foldl step4 (evol x t (base + (n : Int)), evol x t (base + (n : Int) + 1))
        (rowRev x (t + 1) base n) =
      (evol x t base, evol x t (base + 1))
  | 0 => by simp [rowRev]
  | n + 1 => by
    simp only [rowRev, List.foldl_cons]
    rw [step4_spec x t (base + ((n + 1 : Nat) : Int)),
        show base + ((n + 1 : Nat) : Int) - 1 = base + (n : Int) by omega,
        show base + ((n + 1 : Nat) : Int) = base + (n : Int) + 1 by omega]
    exact runStep4_rowRev x t base n

private def step16 (st : Bool × Bool × Bool × Bool) (r2x : Bool) : Bool × Bool × Bool × Bool :=
  let (r1x, r1xp1, r0xp1, r0xp2) := st
  (xor r2x (r1x || r1xp1), r1x, xor r1xp1 (r0xp1 || r0xp2), r0xp1)

private theorem step16_spec (x : Int → Bool) (t : Nat) (y : Int) :
    step16 (evol x (t + 1) y, evol x (t + 1) (y + 1), evol x t (y + 1), evol x t (y + 2))
      (evol x (t + 2) y) =
    (evol x (t + 1) (y - 1), evol x (t + 1) y, evol x t y, evol x t (y + 1)) := by
  simp only [step16, Prod.mk.injEq, and_true, true_and]
  refine ⟨evol_left x (t + 1) y, ?_⟩
  have h := evol_left x t (y + 1)
  rw [show (y + 1) - 1 = y by omega, show (y + 1) + 1 = y + 2 by omega] at h
  exact h

private theorem runStep16_rowRev (x : Int → Bool) (t : Nat) (base : Int) :
    ∀ n : Nat,
      List.foldl step16
        (evol x (t + 1) (base + (n : Int)), evol x (t + 1) (base + (n : Int) + 1),
         evol x t (base + (n : Int) + 1), evol x t (base + (n : Int) + 2))
        (rowRev x (t + 2) base n) =
      (evol x (t + 1) base, evol x (t + 1) (base + 1), evol x t (base + 1), evol x t (base + 2))
  | 0 => by simp [rowRev]
  | n + 1 => by
    simp only [rowRev, List.foldl_cons]
    rw [step16_spec x t (base + ((n + 1 : Nat) : Int)),
        show base + ((n + 1 : Nat) : Int) - 1 = base + (n : Int) by omega,
        show base + ((n + 1 : Nat) : Int) = base + (n : Int) + 1 by omega,
        show base + (n : Int) + 1 + 1 = base + (n : Int) + 2 by omega]
    exact runStep16_rowRev x t base n

private def step32 (st : Bool × Bool × Bool × Bool × Bool) (r2x : Bool) :
    Bool × Bool × Bool × Bool × Bool :=
  let (r1x, r1xp1, r0xp1, r0xp2, _r0xp3) := st
  (xor r2x (r1x || r1xp1), r1x, xor r1xp1 (r0xp1 || r0xp2), r0xp1, r0xp2)

private theorem step32_spec (x : Int → Bool) (t : Nat) (y : Int) :
    step32
      (evol x (t + 1) y, evol x (t + 1) (y + 1),
       evol x t (y + 1), evol x t (y + 2), evol x t (y + 3))
      (evol x (t + 2) y) =
    (evol x (t + 1) (y - 1), evol x (t + 1) y,
     evol x t y, evol x t (y + 1), evol x t (y + 2)) := by
  simp only [step32, Prod.mk.injEq, and_true, true_and]
  refine ⟨evol_left x (t + 1) y, ?_⟩
  have h := evol_left x t (y + 1)
  rw [show (y + 1) - 1 = y by omega, show (y + 1) + 1 = y + 2 by omega] at h
  exact h

private theorem runStep32_rowRev (x : Int → Bool) (t : Nat) (base : Int) :
    ∀ n : Nat,
      List.foldl step32
        (evol x (t + 1) (base + (n : Int)), evol x (t + 1) (base + (n : Int) + 1),
         evol x t (base + (n : Int) + 1), evol x t (base + (n : Int) + 2),
         evol x t (base + (n : Int) + 3))
        (rowRev x (t + 2) base n) =
      (evol x (t + 1) base, evol x (t + 1) (base + 1),
       evol x t (base + 1), evol x t (base + 2), evol x t (base + 3))
  | 0 => by simp [rowRev]
  | n + 1 => by
    simp only [rowRev, List.foldl_cons]
    rw [step32_spec x t (base + ((n + 1 : Nat) : Int)),
        show base + ((n + 1 : Nat) : Int) - 1 = base + (n : Int) by omega,
        show base + ((n + 1 : Nat) : Int) = base + (n : Int) + 1 by omega,
        show base + (n : Int) + 1 + 1 = base + (n : Int) + 2 by omega,
        show base + (n : Int) + 1 + 2 = base + (n : Int) + 3 by omega]
    exact runStep32_rowRev x t base n

private def step128 (st : Bool × Bool × Bool × Bool × Bool × Bool × Bool) (r3x : Bool) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  let (r2x, r2xp1, r1xp1, r1xp2, r0xp2, r0xp3, _r0xp4) := st
  (xor r3x (r2x || r2xp1), r2x, xor r2xp1 (r1xp1 || r1xp2), r1xp1,
   xor r1xp2 (r0xp2 || r0xp3), r0xp2, r0xp3)

private theorem step128_spec (x : Int → Bool) (t : Nat) (y : Int) :
    step128
      (evol x (t + 2) y, evol x (t + 2) (y + 1),
       evol x (t + 1) (y + 1), evol x (t + 1) (y + 2),
       evol x t (y + 2), evol x t (y + 3), evol x t (y + 4))
      (evol x (t + 3) y) =
    (evol x (t + 2) (y - 1), evol x (t + 2) y,
     evol x (t + 1) y, evol x (t + 1) (y + 1),
     evol x t (y + 1), evol x t (y + 2), evol x t (y + 3)) := by
  simp only [step128, Prod.mk.injEq, and_true, true_and]
  refine ⟨evol_left x (t + 2) y, ?_, ?_⟩
  · have h := evol_left x (t + 1) (y + 1)
    rw [show (y + 1) - 1 = y by omega, show (y + 1) + 1 = y + 2 by omega] at h
    exact h
  · have h := evol_left x t (y + 2)
    rw [show (y + 2) - 1 = y + 1 by omega, show (y + 2) + 1 = y + 3 by omega] at h
    exact h

private theorem runStep128_rowRev (x : Int → Bool) (t : Nat) (base : Int) :
    ∀ n : Nat,
      List.foldl step128
        (evol x (t + 2) (base + (n : Int)), evol x (t + 2) (base + (n : Int) + 1),
         evol x (t + 1) (base + (n : Int) + 1), evol x (t + 1) (base + (n : Int) + 2),
         evol x t (base + (n : Int) + 2), evol x t (base + (n : Int) + 3),
         evol x t (base + (n : Int) + 4))
        (rowRev x (t + 3) base n) =
      (evol x (t + 2) base, evol x (t + 2) (base + 1),
       evol x (t + 1) (base + 1), evol x (t + 1) (base + 2),
       evol x t (base + 2), evol x t (base + 3), evol x t (base + 4))
  | 0 => by simp [rowRev]
  | n + 1 => by
    simp only [rowRev, List.foldl_cons]
    rw [step128_spec x t (base + ((n + 1 : Nat) : Int)),
        show base + ((n + 1 : Nat) : Int) - 1 = base + (n : Int) by omega,
        show base + ((n + 1 : Nat) : Int) = base + (n : Int) + 1 by omega,
        show base + (n : Int) + 1 + 1 = base + (n : Int) + 2 by omega,
        show base + (n : Int) + 1 + 2 = base + (n : Int) + 3 by omega,
        show base + (n : Int) + 1 + 3 = base + (n : Int) + 4 by omega]
    exact runStep128_rowRev x t base n

private theorem lemma2_sync_decide :
    ∀ a b : Bool, (List.foldl step4 (a, b) (mod3Rev 0 5)).1 = false := by
  decide

private theorem lemma3_sync_decide :
    ∀ a b c d : Bool, (List.foldl step16 (a, b, c, d) (mod3Rev 2 9)).2.2.1 = false := by
  decide

private theorem q1_sync_decide :
    ∀ a b c d e : Bool,
      let out := List.foldl step32 (a, b, c, d, e) (mod3Rev 0 3)
      ¬ (out.1 = false ∧ out.2.1 = true ∧ out.2.2.1 = true ∧
         out.2.2.2.1 = true ∧ out.2.2.2.2 = false) := by
  decide

private theorem q2_sync_decide :
    ∀ a b c d e : Bool,
      let out := List.foldl step32 (a, b, c, d, e) (mod3Rev 1 10)
      ¬ (out.1 = true ∧ out.2.2.1 = true ∧ out.2.2.2.1 = true ∧ out.2.2.2.2 = false) := by
  decide

private theorem q3_sync_decide :
    ∀ a b c d e f g : Bool,
      let out := List.foldl step128 (a, b, c, d, e, f, g) (mod3Rev 1 10)
      ¬ (out.1 = true ∧ out.2.2.1 = true ∧ out.2.2.2.2.1 = true ∧
         out.2.2.2.2.2.1 = true ∧ out.2.2.2.2.2.2 = false) := by
  decide

private theorem q4_sync_decide :
    ∀ a b c d e f g : Bool,
      let out := List.foldl step128 (a, b, c, d, e, f, g) (mod3Rev 0 17)
      ¬ (out.2.1 = true ∧ out.2.2.1 = false ∧ out.2.2.2.1 = true ∧
         out.2.2.2.2.1 = true ∧ out.2.2.2.2.2.1 = true ∧ out.2.2.2.2.2.2 = false) := by
  decide

/-! ### Universal East-Tip large-jump precursor obstructions -/

private theorem no_ge0_neg1_neg1_ge4 {x : Int → Bool} {t : Nat} {x0 : Int} {j k : Nat}
    (hk : 4 ≤ k)
    (h0 : IsEastTipStep x t x0 (x0 + (j : Int)))
    (h1 : IsEastTipStep x (t + 1) (x0 + (j : Int)) (x0 + (j : Int) - 1))
    (_h2 : IsEastTipStep x (t + 2) (x0 + (j : Int) - 1) (x0 + (j : Int) - 2))
    (h3 : IsEastTipStep x (t + 3) (x0 + (j : Int) - 2) (x0 + (j : Int) - 2 + (k : Int))) :
    False := by
  have hr1_jm1 : evol x (t + 1) (x0 + (j : Int) - 1) = false := h0.2.2.1 _ (by omega) (by omega)
  have hr1_j : evol x (t + 1) (x0 + (j : Int)) = true := h0.2.2.2
  have hr2_j : evol x (t + 2) (x0 + (j : Int)) = true := by
    change rule (evol x (t + 1) (x0 + (j : Int) - 1)) (evol x (t + 1) (x0 + (j : Int)))
      (evol x (t + 1) (x0 + (j : Int) + 1)) = true
    rw [hr1_jm1, hr1_j]
    simp [rule]
  have hr2_jm1 : evol x (t + 2) (x0 + (j : Int) - 1) = true := h1.2.2.2
  have hr3_j : evol x (t + 3) (x0 + (j : Int)) = true :=
    jump_solid_bar (by omega) h3 (x0 + (j : Int)) (by omega) (by omega)
  change rule (evol x (t + 2) (x0 + (j : Int) - 1)) (evol x (t + 2) (x0 + (j : Int)))
    (evol x (t + 2) (x0 + (j : Int) + 1)) = true at hr3_j
  rw [hr2_jm1, hr2_j] at hr3_j
  simp [rule] at hr3_j

private theorem no_pos1_neg1_ge7 {x : Int → Bool} {t : Nat} {x0 : Int} {k : Nat}
    (hk : 7 ≤ k)
    (h0 : IsEastTipStep x t x0 (x0 + 1))
    (_h1 : IsEastTipStep x (t + 1) (x0 + 1) x0)
    (h2 : IsEastTipStep x (t + 2) x0 (x0 + (k : Int))) :
    False := by
  have hbar : ∀ j : Nat, 1 ≤ j → j ≤ 4 → evol x (t + 2) ((x0 + 1) + (j : Int)) = true :=
    fun j hj1 hj2 => jump_solid_bar (by omega) h2 ((x0 + 1) + (j : Int)) (by omega) (by omega)
  have h100 := solid_bar_100_at h0.2.2.2 hbar
  have hslice : rowRev x (t + 1) x0 5 = mod3Rev 0 5 :=
    rowRev_eq_mod3Rev (by omega) h100 5 (fun i hi => Or.inl (by omega))
  have hrun := runStep4_rowRev x t x0 5
  rw [hslice] at hrun
  have hf := lemma2_sync_decide (evol x t (x0 + (5 : Nat))) (evol x t (x0 + (5 : Nat) + 1))
  rw [hrun] at hf
  rw [h0.1] at hf
  contradiction

private theorem no_neg1_neg1_neg1_ge13 {x : Int → Bool} {t : Nat} {x0 : Int} {k : Nat}
    (hk : 13 ≤ k)
    (h0 : IsEastTipStep x t x0 (x0 - 1))
    (h1 : IsEastTipStep x (t + 1) (x0 - 1) (x0 - 2))
    (_h2 : IsEastTipStep x (t + 2) (x0 - 2) (x0 - 3))
    (h3 : IsEastTipStep x (t + 3) (x0 - 3) (x0 - 3 + (k : Int))) :
    False := by
  have hbar : ∀ j : Nat, 1 ≤ j → j ≤ 10 → evol x (t + 3) ((x0 - 2) + (j : Int)) = true :=
    fun j hj1 hj2 => jump_solid_bar (by omega) h3 ((x0 - 2) + (j : Int)) (by omega) (by omega)
  have h100 := solid_bar_100_at h1.2.2.2 hbar
  have hslice : rowRev x (t + 2) (x0 - 1) 9 = mod3Rev 2 9 :=
    rowRev_eq_mod3Rev (by omega) h100 9 (fun i hi => Or.inl (by omega))
  have hrun := runStep16_rowRev x t (x0 - 1) 9
  rw [hslice, show (x0 - 1) + 1 = x0 by omega, show (x0 - 1) + 2 = x0 + 1 by omega] at hrun
  have hf := lemma3_sync_decide
    (evol x (t + 1) ((x0 - 1) + (9 : Nat))) (evol x (t + 1) ((x0 - 1) + (9 : Nat) + 1))
    (evol x t ((x0 - 1) + (9 : Nat) + 1)) (evol x t ((x0 - 1) + (9 : Nat) + 2))
  rw [hrun] at hf
  rw [h0.1] at hf
  contradiction

/-- In any Rule 30 evolution `Rule30Realization.evol x`, no East-Tip trajectory can execute
`[+j, -1, -1, +k]` with `j ≥ 0` and `k ≥ 4`, `[+1, -1, +k]` with `k ≥ 7`, or `[-1, -1, -1, +k]`
with `k ≥ 13`. -/
theorem east_tip_large_jump_forbidden_patterns (x : Int → Bool) :
    (∀ (t : Nat) (x0 : Int) (j k : Nat), 4 ≤ k →
      IsEastTipStep x t x0 (x0 + (j : Int)) →
      IsEastTipStep x (t + 1) (x0 + (j : Int)) (x0 + (j : Int) - 1) →
      IsEastTipStep x (t + 2) (x0 + (j : Int) - 1) (x0 + (j : Int) - 2) →
      IsEastTipStep x (t + 3) (x0 + (j : Int) - 2) (x0 + (j : Int) - 2 + (k : Int)) → False) ∧
    (∀ (t : Nat) (x0 : Int) (k : Nat), 7 ≤ k →
      IsEastTipStep x t x0 (x0 + 1) →
      IsEastTipStep x (t + 1) (x0 + 1) x0 →
      IsEastTipStep x (t + 2) x0 (x0 + (k : Int)) → False) ∧
    (∀ (t : Nat) (x0 : Int) (k : Nat), 13 ≤ k →
      IsEastTipStep x t x0 (x0 - 1) →
      IsEastTipStep x (t + 1) (x0 - 1) (x0 - 2) →
      IsEastTipStep x (t + 2) (x0 - 2) (x0 - 3) →
      IsEastTipStep x (t + 3) (x0 - 3) (x0 - 3 + (k : Int)) → False) :=
  ⟨fun _ _ _ _ hk h0 h1 h2 h3 => no_ge0_neg1_neg1_ge4 hk h0 h1 h2 h3,
   fun _ _ _ hk h0 h1 h2 => no_pos1_neg1_ge7 hk h0 h1 h2,
   fun _ _ _ hk h0 h1 h2 h3 => no_neg1_neg1_neg1_ge13 hk h0 h1 h2 h3⟩

/-- In any Rule 30 evolution `Rule30Realization.evol x` with an East-Tip sequence `xL`, every
eastward jump `xL (t + 1) - xL t ≥ 13` at `t ≥ 3` forces `xL (t - 1) - xL (t - 2) = 0` and
`xL t - xL (t - 1) = -1`. -/
theorem universal_large_jump_precursor_ge13 {x : Int → Bool} {xL : Nat → Int}
    (hL : IsEastTipSeq x xL) {t : Nat} (ht : 3 ≤ t)
    (hjump : 13 ≤ xL (t + 1) - xL t) :
    xL (t - 1) - xL (t - 2) = 0 ∧ xL t - xL (t - 1) = -1 := by
  obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 3 := ⟨t - 3, by omega⟩
  have hs0 := isEastTipSeq_step hL t0
  have hs1 := isEastTipSeq_step hL (t0 + 1)
  have hs2 := isEastTipSeq_step hL (t0 + 2)
  have hs3 := isEastTipSeq_step hL (t0 + 3)
  have h31 : 3 + 1 = 4 := rfl
  have h11 : 1 + 1 = 2 := rfl
  have h21 : 2 + 1 = 3 := rfl
  simp only [Nat.add_assoc, h31, h11, h21] at hs1 hs2 hs3 hjump
  let k : Nat := (xL (t0 + 4) - xL (t0 + 3)).toNat
  have hk : 13 ≤ k := by omega
  have hx4 : xL (t0 + 4) = xL (t0 + 3) + (k : Int) := by omega
  rw [hx4] at hs3
  have hdx2 : xL (t0 + 2) = xL (t0 + 3) + 1 :=
    jump_preceded_by_neg1 (by omega) hs2 hs3
  have hdx2' : xL (t0 + 3) - xL (t0 + 2) = -1 := by omega
  refine ⟨?_, ?_⟩
  · show xL (t0 + 2) - xL (t0 + 1) = 0
    have hge1 : -1 ≤ xL (t0 + 2) - xL (t0 + 1) := by have := hs1.2.1; omega
    by_cases hneg : xL (t0 + 2) - xL (t0 + 1) = -1
    · exfalso
      have hge0 : -1 ≤ xL (t0 + 1) - xL t0 := by have := hs0.2.1; omega
      by_cases hneg0 : xL (t0 + 1) - xL t0 = -1
      · have he1 : xL (t0 + 1) = xL t0 - 1 := by omega
        have he2 : xL (t0 + 2) = xL t0 - 2 := by omega
        have he3 : xL (t0 + 3) = xL t0 - 3 := by omega
        rw [he1] at hs0 hs1
        rw [he2] at hs1 hs2
        rw [he3] at hs2 hs3
        exact no_neg1_neg1_neg1_ge13 hk hs0 hs1 hs2 hs3
      · let j : Nat := (xL (t0 + 1) - xL t0).toNat
        have he1 : xL (t0 + 1) = xL t0 + (j : Int) := by omega
        have he2 : xL (t0 + 2) = xL t0 + (j : Int) - 1 := by omega
        have he3 : xL (t0 + 3) = xL t0 + (j : Int) - 2 := by omega
        rw [he1] at hs0 hs1
        rw [he2] at hs1 hs2
        rw [he3] at hs2 hs3
        exact no_ge0_neg1_neg1_ge4 (by omega) hs0 hs1 hs2 hs3
    · by_cases hzero : xL (t0 + 2) - xL (t0 + 1) = 0
      · exact hzero
      · exfalso
        by_cases hone : xL (t0 + 2) - xL (t0 + 1) = 1
        · have he2 : xL (t0 + 2) = xL (t0 + 1) + 1 := by omega
          have he3 : xL (t0 + 3) = xL (t0 + 1) := by omega
          rw [he2] at hs1 hs2
          rw [he3] at hs2 hs3
          exact no_pos1_neg1_ge7 (by omega) hs1 hs2 hs3
        · let j : Nat := (xL (t0 + 2) - xL (t0 + 1)).toNat
          have hj : 2 ≤ j := by omega
          have he2 : xL (t0 + 2) = xL (t0 + 1) + (j : Int) := by omega
          have he3 : xL (t0 + 3) = xL (t0 + 1) + (j : Int) - 1 := by omega
          rw [he2] at hs1 hs2
          rw [he3] at hs2 hs3
          exact no_jump_after_ge2_neg1 hj (by omega) hs1 hs2 hs3
  · show xL (t0 + 3) - xL (t0 + 2) = -1
    exact hdx2'

/-! ### White-triangle quarantine ceilings Q1 through Q4 -/

private theorem quarantine_Q1 {x : Int → Bool} {t : Nat} {x0 : Int} {k : Nat}
    (hw1 : evol x t (x0 + 1) = true) (hw2 : evol x t (x0 + 2) = false)
    (h0 : IsEastTipStep x t x0 x0)
    (h1 : IsEastTipStep x (t + 1) x0 x0)
    (_h2 : IsEastTipStep x (t + 2) x0 (x0 - 1))
    (h3 : IsEastTipStep x (t + 3) (x0 - 1) (x0 - 1 + (k : Int))) :
    k ≤ 3 := by
  by_cases hle : k ≤ 3
  · exact hle
  · exfalso
    have hk : 4 ≤ k := by omega
    have hbar : ∀ j : Nat, 1 ≤ j → j ≤ 1 → evol x (t + 3) (x0 + (j : Int)) = true :=
      fun j hj1 hj2 => jump_solid_bar (by omega) h3 (x0 + (j : Int)) (by omega) (by omega)
    have h100 := solid_bar_100_at h1.2.2.2 hbar
    have hslice : rowRev x (t + 2) (x0 - 1) 3 = mod3Rev 0 3 :=
      rowRev_eq_mod3Rev (by omega) h100 3 (fun i hi => by
        by_cases h1 : i ≤ 1
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩)
    have hrun := runStep32_rowRev x t (x0 - 1) 3
    rw [hslice, show (x0 - 1) + 1 = x0 by omega,
        show (x0 - 1) + 2 = x0 + 1 by omega, show (x0 - 1) + 3 = x0 + 2 by omega] at hrun
    have hno := q1_sync_decide
      (evol x (t + 1) ((x0 - 1) + (3 : Nat))) (evol x (t + 1) ((x0 - 1) + (3 : Nat) + 1))
      (evol x t ((x0 - 1) + (3 : Nat) + 1)) (evol x t ((x0 - 1) + (3 : Nat) + 2))
      (evol x t ((x0 - 1) + (3 : Nat) + 3))
    rw [hrun] at hno
    exact hno ⟨h0.2.2.1 (x0 - 1) (by omega) (by omega), h0.2.2.2, h0.1, hw1, hw2⟩

private theorem quarantine_Q2 {x : Int → Bool} {t : Nat} {x0 : Int} {k : Nat}
    (hw1 : evol x t (x0 + 1) = true) (hw2 : evol x t (x0 + 2) = false)
    (h0 : IsEastTipStep x t x0 (x0 - 1))
    (h1 : IsEastTipStep x (t + 1) (x0 - 1) (x0 - 1))
    (_h2 : IsEastTipStep x (t + 2) (x0 - 1) (x0 - 2))
    (h3 : IsEastTipStep x (t + 3) (x0 - 2) (x0 - 2 + (k : Int))) :
    k ≤ 12 := by
  by_cases hle : k ≤ 12
  · exact hle
  · exfalso
    have hk : 13 ≤ k := by omega
    have hbar : ∀ j : Nat, 1 ≤ j → j ≤ 10 → evol x (t + 3) ((x0 - 1) + (j : Int)) = true :=
      fun j hj1 hj2 => jump_solid_bar (by omega) h3 ((x0 - 1) + (j : Int)) (by omega) (by omega)
    have h100 := solid_bar_100_at h1.2.2.2 hbar
    have hslice : rowRev x (t + 2) (x0 - 1) 10 = mod3Rev 1 10 :=
      rowRev_eq_mod3Rev (by omega) h100 10 (fun i hi => Or.inl (by omega))
    have hrun := runStep32_rowRev x t (x0 - 1) 10
    rw [hslice, show (x0 - 1) + 1 = x0 by omega,
        show (x0 - 1) + 2 = x0 + 1 by omega, show (x0 - 1) + 3 = x0 + 2 by omega] at hrun
    have hno := q2_sync_decide
      (evol x (t + 1) ((x0 - 1) + (10 : Nat))) (evol x (t + 1) ((x0 - 1) + (10 : Nat) + 1))
      (evol x t ((x0 - 1) + (10 : Nat) + 1)) (evol x t ((x0 - 1) + (10 : Nat) + 2))
      (evol x t ((x0 - 1) + (10 : Nat) + 3))
    rw [hrun] at hno
    exact hno ⟨h0.2.2.2, h0.1, hw1, hw2⟩

private theorem quarantine_Q3 {x : Int → Bool} {t : Nat} {x0 : Int} {k : Nat}
    (hw1 : evol x t (x0 + 1) = true) (hw2 : evol x t (x0 + 2) = false)
    (h0 : IsEastTipStep x t x0 (x0 - 1))
    (h1 : IsEastTipStep x (t + 1) (x0 - 1) (x0 - 2))
    (h2 : IsEastTipStep x (t + 2) (x0 - 2) (x0 - 2))
    (_h3 : IsEastTipStep x (t + 3) (x0 - 2) (x0 - 3))
    (h4 : IsEastTipStep x (t + 4) (x0 - 3) (x0 - 3 + (k : Int))) :
    k ≤ 12 := by
  by_cases hle : k ≤ 12
  · exact hle
  · exfalso
    have hk : 13 ≤ k := by omega
    have hbar : ∀ j : Nat, 1 ≤ j → j ≤ 10 → evol x (t + 4) ((x0 - 2) + (j : Int)) = true :=
      fun j hj1 hj2 => jump_solid_bar (by omega) h4 ((x0 - 2) + (j : Int)) (by omega) (by omega)
    have h100 := solid_bar_100_at h2.2.2.2 hbar
    have hslice : rowRev x (t + 3) (x0 - 2) 10 = mod3Rev 1 10 :=
      rowRev_eq_mod3Rev (by omega) h100 10 (fun i hi => Or.inl (by omega))
    have hrun := runStep128_rowRev x t (x0 - 2) 10
    rw [hslice, show (x0 - 2) + 1 = x0 - 1 by omega, show (x0 - 2) + 2 = x0 by omega,
        show (x0 - 2) + 3 = x0 + 1 by omega, show (x0 - 2) + 4 = x0 + 2 by omega] at hrun
    have hno := q3_sync_decide
      (evol x (t + 2) ((x0 - 2) + (10 : Nat))) (evol x (t + 2) ((x0 - 2) + (10 : Nat) + 1))
      (evol x (t + 1) ((x0 - 2) + (10 : Nat) + 1)) (evol x (t + 1) ((x0 - 2) + (10 : Nat) + 2))
      (evol x t ((x0 - 2) + (10 : Nat) + 2)) (evol x t ((x0 - 2) + (10 : Nat) + 3))
      (evol x t ((x0 - 2) + (10 : Nat) + 4))
    rw [hrun] at hno
    exact hno ⟨h1.2.2.2, h0.2.2.2, h0.1, hw1, hw2⟩

private theorem quarantine_Q4 {x : Int → Bool} {t : Nat} {x0 : Int} {k : Nat}
    (hw1 : evol x t (x0 + 1) = true) (hw2 : evol x t (x0 + 2) = false)
    (h0 : IsEastTipStep x t x0 x0)
    (h1 : IsEastTipStep x (t + 1) x0 (x0 - 1))
    (h2 : IsEastTipStep x (t + 2) (x0 - 1) (x0 - 1))
    (_h3 : IsEastTipStep x (t + 3) (x0 - 1) (x0 - 2))
    (h4 : IsEastTipStep x (t + 4) (x0 - 2) (x0 - 2 + (k : Int))) :
    k ≤ 18 := by
  by_cases hle : k ≤ 18
  · exact hle
  · exfalso
    have hk : 19 ≤ k := by omega
    have hbar : ∀ j : Nat, 1 ≤ j → j ≤ 16 → evol x (t + 4) ((x0 - 1) + (j : Int)) = true :=
      fun j hj1 hj2 => jump_solid_bar (by omega) h4 ((x0 - 1) + (j : Int)) (by omega) (by omega)
    have h100 := solid_bar_100_at h2.2.2.2 hbar
    have hslice : rowRev x (t + 3) (x0 - 2) 17 = mod3Rev 0 17 :=
      rowRev_eq_mod3Rev (by omega) h100 17 (fun i hi => Or.inl (by omega))
    have hrun := runStep128_rowRev x t (x0 - 2) 17
    rw [hslice, show (x0 - 2) + 1 = x0 - 1 by omega, show (x0 - 2) + 2 = x0 by omega,
        show (x0 - 2) + 3 = x0 + 1 by omega, show (x0 - 2) + 4 = x0 + 2 by omega] at hrun
    have hno := q4_sync_decide
      (evol x (t + 2) ((x0 - 2) + (17 : Nat))) (evol x (t + 2) ((x0 - 2) + (17 : Nat) + 1))
      (evol x (t + 1) ((x0 - 2) + (17 : Nat) + 1)) (evol x (t + 1) ((x0 - 2) + (17 : Nat) + 2))
      (evol x t ((x0 - 2) + (17 : Nat) + 2)) (evol x t ((x0 - 2) + (17 : Nat) + 3))
      (evol x t ((x0 - 2) + (17 : Nat) + 4))
    rw [hrun] at hno
    exact hno ⟨h1.2.2.2, h0.2.2.1 (x0 - 1) (by omega) (by omega), h0.2.2.2, h0.1, hw1, hw2⟩

/-- From a local white-triangle tip `(evol x t x0, evol x t (x0 + 1), evol x t (x0 + 2)) = (1, 1, 0)`
in any Rule 30 evolution `Rule30Realization.evol x`, the four East-Tip step sequences satisfy
`[0, 0, -1, +k] → k ≤ 3`, `[-1, 0, -1, +k] → k ≤ 12`, `[-1, -1, 0, -1, +k] → k ≤ 12`, and
`[0, -1, 0, -1, +k] → k ≤ 18`. -/
theorem white_triangle_quarantine_Q1_to_Q4 (x : Int → Bool) (t : Nat) (x0 : Int)
    (hw1 : evol x t (x0 + 1) = true) (hw2 : evol x t (x0 + 2) = false) :
    (∀ k : Nat,
      IsEastTipStep x t x0 x0 →
      IsEastTipStep x (t + 1) x0 x0 →
      IsEastTipStep x (t + 2) x0 (x0 - 1) →
      IsEastTipStep x (t + 3) (x0 - 1) (x0 - 1 + (k : Int)) → k ≤ 3) ∧
    (∀ k : Nat,
      IsEastTipStep x t x0 (x0 - 1) →
      IsEastTipStep x (t + 1) (x0 - 1) (x0 - 1) →
      IsEastTipStep x (t + 2) (x0 - 1) (x0 - 2) →
      IsEastTipStep x (t + 3) (x0 - 2) (x0 - 2 + (k : Int)) → k ≤ 12) ∧
    (∀ k : Nat,
      IsEastTipStep x t x0 (x0 - 1) →
      IsEastTipStep x (t + 1) (x0 - 1) (x0 - 2) →
      IsEastTipStep x (t + 2) (x0 - 2) (x0 - 2) →
      IsEastTipStep x (t + 3) (x0 - 2) (x0 - 3) →
      IsEastTipStep x (t + 4) (x0 - 3) (x0 - 3 + (k : Int)) → k ≤ 12) ∧
    (∀ k : Nat,
      IsEastTipStep x t x0 x0 →
      IsEastTipStep x (t + 1) x0 (x0 - 1) →
      IsEastTipStep x (t + 2) (x0 - 1) (x0 - 1) →
      IsEastTipStep x (t + 3) (x0 - 1) (x0 - 2) →
      IsEastTipStep x (t + 4) (x0 - 2) (x0 - 2 + (k : Int)) → k ≤ 18) :=
  ⟨fun _ h0 h1 h2 h3 => quarantine_Q1 hw1 hw2 h0 h1 h2 h3,
   fun _ h0 h1 h2 h3 => quarantine_Q2 hw1 hw2 h0 h1 h2 h3,
   fun _ h0 h1 h2 h3 h4 => quarantine_Q3 hw1 hw2 h0 h1 h2 h3 h4,
   fun _ h0 h1 h2 h3 h4 => quarantine_Q4 hw1 hw2 h0 h1 h2 h3 h4⟩

end Ruliology.CellularAutomata.Rule30WhiteTriangleQuarantine
