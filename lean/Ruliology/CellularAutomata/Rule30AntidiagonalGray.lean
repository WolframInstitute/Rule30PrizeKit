module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30Popcount

/-!
# The antidiagonals of a zero-boundary row as a Gray code

For the zero-wall dynamics `Rule30ZeroBoundary.zrow L` of a finitely supported left boundary
(`∀ k, B₀ < k → L k = false`), encode the antidiagonal `r ↦ zrow L (M - 1 - r) (r + 1)` as the
natural number `A M = zrowAntiDiag L B₀ M`. For every `M ≥ max 1 B₀`:

- **Gray-code recurrence** (`zrow_antidiag_gray_inv`):
  `grayCode (A (M + 1)) = A M ||| (2 * A (M - 1))`, so `A (M + 1) = grayInv (A M ||| (2 * A (M - 1)))`,
  and the cell next to the wall is a parity: `zrow L M 1 = pop2 (A M ||| (2 * A (M - 1)))`.
- **Vertical-rise parity** (`zbl_vertical_rise_parity`, `zrow_vertical_rise_parity`):
  `(X₂ % 2 == 1) = pop2 (X₁ &&& (X₁ ^^^ X₀))` for three consecutive antidiagonals, with no shift.
- **Run balance** (`zbl_integer_run_balance`, `zrow_integer_run_balance`): an exact identity
  between `popcount`, the number `bonds1` of adjacent `11` pairs, and `grayCode`.

## Relation to existing modules

- `Rule30ZeroCoastBridge.antidiag_step_spec` already proves the antidiagonal recurrence for the
  integer form, as a running XOR that starts at the bit next to the wall. What is new here is that
  finite support lets the XOR start from the other end, so that bit is the parity `pop2`.
- `Rule30Popcount` supplies `popcount`, shared with `Rule30ZeroCoastBridge`.

## What is not claimed

No direct bearing on Rule 30 Prize Problems 1, 2, or 3 is claimed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AntidiagonalGray
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30ZeroBoundary (zrow zrow_wall zrow_succ zrow_zero_of_pos)
open Ruliology.CellularAutomata.Rule30Popcount (popcount popcount_zero popcount_step)

/-- Binary Gray code `G(x) = x ^^^ (x >>> 1)`. -/
def grayCode (x : Nat) : Nat := x ^^^ (x >>> 1)

/-- Fuel-bounded Gray-code inverse `G⁻¹(b) = ⨁_{k ≥ 0} (b >>> k)`. -/
def grayInvFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, b => if b = 0 then 0 else b ^^^ grayInvFuel fuel (b >>> 1)

/-- Exact inverse of `grayCode`. -/
def grayInv (b : Nat) : Nat := grayInvFuel (b + 1) b

/-- Parity of the binary Hamming weight of `x`. -/
def pop2 (x : Nat) : Bool := (popcount x % 2 == 1)

/-- Number of adjacent `11` bit pairs in `x : Nat`. -/
def bonds1 (x : Nat) : Nat := popcount (x &&& (x >>> 1))

private theorem popcount_eq_rec (x : Nat) (hx : 0 < x) :
    popcount x = (if x % 2 == 1 then 1 else 0) + popcount (x / 2) := by
  rw [popcount_step (by omega)]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

private theorem grayInvFuel_zero (fuel : Nat) : grayInvFuel fuel 0 = 0 := by
  induction fuel with
  | zero => rfl
  | succ f _ => simp [grayInvFuel]

private theorem grayInvFuel_ge (b : Nat) :
    ∀ f1 f2, b < f1 → b < f2 → grayInvFuel f1 b = grayInvFuel f2 b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        unfold grayInvFuel
        by_cases hb0 : b = 0
        · subst hb0; simp
        · rw [ite_eq_right hb0, ite_eq_right hb0]
          congr 1
          have hsh : b >>> 1 = b / 2 := Nat.shiftRight_eq_div_pow b 1
          rw [hsh]; exact ih (b / 2) (by omega) f1' f2' (by omega) (by omega)

private theorem grayInv_eq_rec (b : Nat) (hb : 0 < b) :
    grayInv b = b ^^^ grayInv (b >>> 1) := by
  have hbne : b ≠ 0 := by omega
  change (if b = 0 then 0 else b ^^^ grayInvFuel b (b >>> 1)) =
         b ^^^ grayInvFuel (b >>> 1 + 1) (b >>> 1)
  rw [ite_eq_right hbne]
  congr 1
  have hsh : b >>> 1 = b / 2 := Nat.shiftRight_eq_div_pow b 1
  rw [hsh]; exact grayInvFuel_ge (b / 2) b (b / 2 + 1) (by omega) (by omega)

private theorem grayCode_pos {x : Nat} (hx0 : x ≠ 0) : 0 < grayCode x := by
  refine Nat.pos_of_ne_zero fun h0 => hx0 ?_
  have hlt : x >>> 1 < x := by rw [Nat.shiftRight_eq_div_pow]; omega
  have heq : x = x >>> 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit k) h0
    simp only [grayCode, Nat.testBit_xor, Nat.zero_testBit] at hk
    cases h1 : x.testBit k <;> cases h2 : (x >>> 1).testBit k <;> simp_all
  omega

private theorem grayInv_grayCode (x : Nat) : grayInv (grayCode x) = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; rfl
    · have hg_pos : 0 < grayCode x := grayCode_pos hx0
      rw [grayInv_eq_rec _ hg_pos]
      have hsh : grayCode x >>> 1 = grayCode (x >>> 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [grayCode, Nat.testBit_shiftRight, Nat.testBit_xor]
      rw [hsh, ih (x >>> 1) (by rw [Nat.shiftRight_eq_div_pow]; omega)]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [grayCode, Nat.testBit_xor]
      cases x.testBit k <;> cases (x >>> 1).testBit k <;> rfl

private theorem testBit_zero_eq (x : Nat) : x.testBit 0 = (x % 2 == 1) := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [Nat.testBit_zero, h]

private theorem mod2_add_beq (a b : Nat) :
    ((a + b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2 <;>
    rw [hab, ha, hb] <;> rfl

private theorem bit0_eq_pop2_grayCode (x : Nat) : (x % 2 == 1) = pop2 (grayCode x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; rfl
    · have hg_pos : 0 < grayCode x := grayCode_pos hx0
      unfold pop2
      rw [popcount_eq_rec _ hg_pos]
      have hdiv : grayCode x / 2 = grayCode (x / 2) := by
        rw [← Nat.shiftRight_eq_div_pow (grayCode x) 1, ← Nat.shiftRight_eq_div_pow x 1]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [grayCode, Nat.testBit_shiftRight, Nat.testBit_xor]
      rw [hdiv]
      have hsub := ih (x / 2) (by omega)
      unfold pop2 at hsub
      have hg0 : (grayCode x % 2 == 1) = xor (x % 2 == 1) ((x / 2) % 2 == 1) := by
        rw [← testBit_zero_eq, ← testBit_zero_eq, ← testBit_zero_eq]
        unfold grayCode
        rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_zero, show (1 : Nat) = 0 + 1 by rfl, Nat.testBit_succ]
      rw [hg0, mod2_add_beq, ← hsub]
      cases (x % 2 == 1) <;> cases ((x / 2) % 2 == 1) <;> simp

/-- Encode the anti-diagonal `r ↦ zrow L (M - 1 - r) (r + 1)` of `Rule30ZeroBoundary.zrow L`
    into a natural number `zrowAntiDiag L B₀ M`. -/
def zrowAntiDiag (L : Nat → Bool) (B0 M : Nat) : Nat :=
  (List.range ((M + B0) / 2)).foldl
    (fun acc r => if r + 1 ≤ M && zrow L (M - 1 - r) (r + 1) then acc + 2 ^ r else acc) 0

private theorem zrow_vanish_of_bound {L : Nat → Bool} {B0 : Nat} (hL : ∀ k, B0 < k → L k = false) :
    ∀ t k, B0 + t < k → zrow L t k = false
  | 0, k, hk => by
    cases k with
    | zero => exact zrow_wall L 0
    | succ k' => rw [zrow_zero_of_pos L (by omega)]; exact hL (k' + 1) (by omega)
  | t + 1, k, hk => by
    cases k with
    | zero => exact zrow_wall L (t + 1)
    | succ k' =>
      rw [zrow_succ, zrow_vanish_of_bound hL t (k' + 2) (by omega),
          zrow_vanish_of_bound hL t (k' + 1) (by omega),
          zrow_vanish_of_bound hL t k' (by omega)]; rfl

private theorem foldl_bits_testBit (f : Nat → Bool) (K r : Nat) :
    ((List.range K).foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0).testBit r =
      (decide (r < K) && f r) := by
  induction K with
  | zero => simp
  | succ K' ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlt : (List.range K').foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0 < 2 ^ K' := by
      clear ih
      induction K' with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
        split <;> omega
    by_cases hfK : f K' = true
    · simp only [hfK, ↓reduceIte]
      have hor : ((List.range K').foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0) + 2 ^ K' =
          ((List.range K').foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0) ||| 2 ^ K' :=
        (Nat.or_two_pow_eq_add_of_lt hlt).symm
      rw [hor, Nat.testBit_or, ih, Nat.testBit_two_pow]
      by_cases hrK : r = K'
      · subst hrK; simp [hfK]
      · by_cases hlt' : r < K'
        · simp [hlt', show r < K' + 1 by omega, show K' ≠ r by omega]
        · simp [hlt', show ¬ (r < K' + 1) by omega, show K' ≠ r by omega]
    · have hff : f K' = false := by cases h : f K' <;> simp_all
      simp only [hff, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hrK : r = K'
      · subst hrK; simp [hff]
      · by_cases hlt' : r < K'
        · simp [hlt', show r < K' + 1 by omega]
        · simp [hlt', show ¬ (r < K' + 1) by omega]

private theorem zrowAntiDiag_testBit {L : Nat → Bool} {B0 : Nat} (hL : ∀ k, B0 < k → L k = false)
    (M r : Nat) :
    (zrowAntiDiag L B0 M).testBit r = (if r + 1 ≤ M then zrow L (M - 1 - r) (r + 1) else false) := by
  unfold zrowAntiDiag
  rw [foldl_bits_testBit]
  by_cases hr : r < (M + B0) / 2
  · simp only [hr, decide_true, Bool.true_and]
    by_cases hrm : r + 1 ≤ M <;> simp [hrm]
  · simp only [hr, decide_false, Bool.false_and]
    by_cases hrm : r + 1 ≤ M
    · simp only [hrm, ↓reduceIte]
      exact (zrow_vanish_of_bound hL (M - 1 - r) (r + 1) (by omega)).symm
    · simp [hrm]

/-- **ZBL antidiagonal Gray-code recurrence & inverse:**
    For any finitely supported start `L` (`∀ k, B₀ < k → L k = false`) and every `M ≥ max 1 B₀`:
    1. `grayCode (zrowAntiDiag L B₀ (M + 1)) = (zrowAntiDiag L B₀ M ||| (2 * zrowAntiDiag L B₀ (M - 1)))`;
    2. `zrowAntiDiag L B₀ (M + 1) = grayInv (zrowAntiDiag L B₀ M ||| (2 * zrowAntiDiag L B₀ (M - 1)))`;
    3. `zrow L M 1 = (zrowAntiDiag L B₀ (M + 1) % 2 == 1)`;
    4. `zrow L M 1 = pop2 (zrowAntiDiag L B₀ M ||| (2 * zrowAntiDiag L B₀ (M - 1)))`. -/
theorem zrow_antidiag_gray_inv {L : Nat → Bool} {B0 : Nat}
    (hL : ∀ k, B0 < k → L k = false) (M : Nat) (hM1 : 1 ≤ M) (hMB : B0 ≤ M) :
    grayCode (zrowAntiDiag L B0 (M + 1)) = (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) ∧
    zrowAntiDiag L B0 (M + 1) = grayInv (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) ∧
    zrow L M 1 = (zrowAntiDiag L B0 (M + 1) % 2 == 1) ∧
    zrow L M 1 = pop2 (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) := by
  have hgray : grayCode (zrowAntiDiag L B0 (M + 1)) =
      (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) := by
    apply Nat.eq_of_testBit_eq
    intro r
    simp only [grayCode, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or,
               zrowAntiDiag_testBit hL]
    have hmul2 : ∀ x, (2 * x).testBit r = (if r = 0 then false else x.testBit (r - 1)) := by
      intro x
      cases r with
      | zero => simp [Nat.testBit_zero]
      | succ r' =>
        rw [Nat.mul_comm, show x * 2 = x <<< 1 by rw [Nat.shiftLeft_eq, Nat.pow_one], Nat.testBit_shiftLeft]
        simp
    rw [hmul2, zrowAntiDiag_testBit hL]
    cases r with
    | zero =>
      simp only [show 0 + 1 ≤ M + 1 by omega, show 0 + 1 ≤ M by omega, ↓reduceIte, Bool.or_false]
      have hloc := zrow_succ L (M - 1) 0
      rw [show M - 1 + 1 = M by omega, zrow_wall L (M - 1)] at hloc
      simp only [show 1 + 1 ≤ M + 1 by omega, ↓reduceIte]
      rw [show M + 1 - 1 - 0 = M by omega, show M + 1 - 1 - 1 = M - 1 by omega,
          show M - 1 - 0 = M - 1 by omega, hloc, Bool.or_false]
      cases zrow L (M - 1) 2 <;> cases zrow L (M - 1) 1 <;> rfl
    | succ r' =>
      simp only [show r' + 1 ≠ 0 by omega, ↓reduceIte, show r' + 1 - 1 = r' by omega]
      by_cases hle : r' + 1 ≤ M
      · have hle1 : r' + 1 + 1 ≤ M + 1 := by omega
        by_cases hle3 : r' + 2 ≤ M
        · simp only [hle1, show r' + 1 + 1 ≤ M by omega, show r' + 1 ≤ M - 1 by omega,
                     show 1 + (r' + 1) + 1 ≤ M + 1 by omega, ↓reduceIte]
          have hloc := zrow_succ L (M - 1 - (r' + 1)) (r' + 1)
          rw [show M + 1 - 1 - (r' + 1) = M - 1 - (r' + 1) + 1 by omega,
              show M + 1 - 1 - (1 + (r' + 1)) = M - 1 - (r' + 1) by omega,
              show M - 1 - 1 - r' = M - 1 - (r' + 1) by omega,
              show r' + 1 + 1 = r' + 2 by omega,
              show 1 + (r' + 1) + 1 = r' + 2 + 1 by omega, hloc]
          cases zrow L (M - 1 - (r' + 1)) (r' + 2 + 1) <;>
            cases (zrow L (M - 1 - (r' + 1)) (r' + 2) || zrow L (M - 1 - (r' + 1)) (r' + 1)) <;> rfl
        · simp only [hle1, show ¬ (1 + (r' + 1) + 1 ≤ M + 1) by omega,
                     show ¬ (r' + 1 + 1 ≤ M) by omega, show ¬ (r' + 1 ≤ M - 1) by omega, ↓reduceIte]
          have hvan : zrow L (M + 1 - 1 - (r' + 1)) (r' + 1 + 1) = false :=
            zrow_vanish_of_bound hL _ _ (by omega)
          rw [hvan]; rfl
      · simp only [show ¬ (r' + 1 + 1 ≤ M + 1) by omega, show ¬ (1 + (r' + 1) + 1 ≤ M + 1) by omega,
                   show ¬ (r' + 1 + 1 ≤ M) by omega, show ¬ (r' + 1 ≤ M - 1) by omega, ↓reduceIte]
        rfl
  have hinv : zrowAntiDiag L B0 (M + 1) =
      grayInv (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) := by
    rw [← hgray, grayInv_grayCode]
  have hbit0 : zrow L M 1 = (zrowAntiDiag L B0 (M + 1) % 2 == 1) := by
    have ht := zrowAntiDiag_testBit hL (M + 1) 0
    simp only [show 0 + 1 ≤ M + 1 by omega, ↓reduceIte, show M + 1 - 1 - 0 = M by omega] at ht
    rw [testBit_zero_eq] at ht
    exact ht.symm
  refine ⟨hgray, hinv, hbit0, ?_⟩
  rw [hbit0, bit0_eq_pop2_grayCode, hgray]

private theorem pop2_xor (a b : Nat) : pop2 (a ^^^ b) = xor (pop2 a) (pop2 b) := by
  have hsum : ∀ n, ∀ a b, a + b ≤ n → pop2 (a ^^^ b) = xor (pop2 a) (pop2 b) := by
    intro n
    induction n with
    | zero =>
      intro a b h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ n' ih =>
      intro a b h
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; rfl
      · have hstep : ∀ x : Nat, pop2 x = xor (x % 2 == 1) (pop2 (x / 2)) := by
          intro x
          by_cases hx : x = 0
          · subst hx; rfl
          · unfold pop2; rw [popcount_eq_rec x (by omega), mod2_add_beq]
            cases (x % 2 == 1) <;> simp
        rw [hstep (a ^^^ b), hstep a, hstep b]
        have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow a 1, ← Nat.shiftRight_eq_div_pow b 1]
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_shiftRight, Nat.testBit_xor]
        have hbit : ((a ^^^ b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
          rw [← testBit_zero_eq, ← testBit_zero_eq, ← testBit_zero_eq, Nat.testBit_xor]
        rw [hdiv, hbit, ih (a / 2) (b / 2) (by omega)]
        cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> cases pop2 (a / 2) <;> cases pop2 (b / 2) <;> rfl
  exact hsum (a + b) a b (Nat.le_refl _)

private theorem popcount_or_add_and (a b : Nat) :
    popcount (a ||| b) + popcount (a &&& b) = popcount a + popcount b := by
  have hsum : ∀ n, ∀ a b, a + b ≤ n → popcount (a ||| b) + popcount (a &&& b) = popcount a + popcount b := by
    intro n
    induction n with
    | zero =>
      intro a b h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ n' ih =>
      intro a b h
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; rfl
      · have hstep : ∀ x : Nat, popcount x = (if x % 2 == 1 then 1 else 0) + popcount (x / 2) := by
          intro x
          by_cases hx : x = 0
          · subst hx; rfl
          · exact popcount_eq_rec x (by omega)
        rw [hstep (a ||| b), hstep (a &&& b), hstep a, hstep b]
        have hd_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow a 1, ← Nat.shiftRight_eq_div_pow b 1]
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_shiftRight, Nat.testBit_or]
        have hd_and : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow a 1, ← Nat.shiftRight_eq_div_pow b 1]
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_shiftRight, Nat.testBit_and]
        have hb_or : ((a ||| b) % 2 == 1) = ((a % 2 == 1) || (b % 2 == 1)) := by
          rw [← testBit_zero_eq, ← testBit_zero_eq, ← testBit_zero_eq, Nat.testBit_or]
        have hb_and : ((a &&& b) % 2 == 1) = ((a % 2 == 1) && (b % 2 == 1)) := by
          rw [← testBit_zero_eq, ← testBit_zero_eq, ← testBit_zero_eq, Nat.testBit_and]
        rw [hd_or, hd_and, hb_or, hb_and]
        have hih := ih (a / 2) (b / 2) (by omega)
        cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> simp <;> omega
  exact hsum (a + b) a b (Nat.le_refl _)

private theorem popcount_mul2 (x : Nat) : popcount (2 * x) = popcount x := by
  by_cases hx : x = 0
  · subst hx; rfl
  · rw [popcount_eq_rec (2 * x) (by omega)]
    simp [show (2 * x) % 2 = 0 by omega, show (2 * x) / 2 = x by omega]

/-- **Shift-free vertical-rise parity law:**
    For any `Xp X0 X1 X2 : Nat` satisfying `grayCode X1 = (X0 ||| (2 * Xp))` and
    `grayCode X2 = (X1 ||| (2 * X0))`:
    1. Submask dominance: `X0 &&& grayCode X1 = X0` and `(2 * Xp) &&& grayCode X1 = 2 * Xp`;
    2. Bilinear submask parity: `pop2 X0 = xor (pop2 (X0 &&& X1)) (pop2 (X0 &&& (X1 >>> 1)))`;
    3. Shift-free vertical-rise parity: `(X2 % 2 == 1) = pop2 (X1 &&& (X1 ^^^ X0))`. -/
theorem zbl_vertical_rise_parity (Xp X0 X1 X2 : Nat)
    (h1 : grayCode X1 = (X0 ||| (2 * Xp)))
    (h2 : grayCode X2 = (X1 ||| (2 * X0))) :
    (X0 &&& grayCode X1 = X0) ∧
    ((2 * Xp) &&& grayCode X1 = 2 * Xp) ∧
    (pop2 X0 = xor (pop2 (X0 &&& X1)) (pop2 (X0 &&& (X1 >>> 1)))) ∧
    ((X2 % 2 == 1) = pop2 (X1 &&& (X1 ^^^ X0))) := by
  have hsub1 : X0 &&& grayCode X1 = X0 := by
    rw [h1]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]; cases X0.testBit k <;> cases (2 * Xp).testBit k <;> rfl
  have hsub2 : (2 * Xp) &&& grayCode X1 = 2 * Xp := by
    rw [h1]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]; cases X0.testBit k <;> cases (2 * Xp).testBit k <;> rfl
  have hbilin : pop2 X0 = xor (pop2 (X0 &&& X1)) (pop2 (X0 &&& (X1 >>> 1))) := by
    have hdist : X0 &&& grayCode X1 = (X0 &&& X1) ^^^ (X0 &&& (X1 >>> 1)) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [grayCode, Nat.testBit_and, Nat.testBit_xor]
      cases X0.testBit k <;> cases X1.testBit k <;> cases (X1 >>> 1).testBit k <;> rfl
    calc pop2 X0 = pop2 (X0 &&& grayCode X1) := by rw [hsub1]
      _ = pop2 ((X0 &&& X1) ^^^ (X0 &&& (X1 >>> 1))) := by rw [hdist]
      _ = xor (pop2 (X0 &&& X1)) (pop2 (X0 &&& (X1 >>> 1))) := pop2_xor _ _
  have hrise : (X2 % 2 == 1) = pop2 (X1 &&& (X1 ^^^ X0)) := by
    rw [bit0_eq_pop2_grayCode, h2]
    have hor_xor : (X1 ||| (2 * X0)) = (X1 ^^^ (2 * X0)) ^^^ (X1 &&& (2 * X0)) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
      cases X1.testBit k <;> cases (2 * X0).testBit k <;> rfl
    have hsh_eq : pop2 (X1 &&& (2 * X0)) = pop2 (X0 &&& (X1 >>> 1)) := by
      have heq : X1 &&& (2 * X0) = 2 * (X0 &&& (X1 >>> 1)) := by
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k' =>
          have h2k : ∀ u, (2 * u).testBit (k' + 1) = u.testBit k' := fun u => by
            rw [Nat.mul_comm, show u * 2 = u <<< 1 by rw [Nat.shiftLeft_eq, Nat.pow_one], Nat.testBit_shiftLeft]; simp
          simp only [Nat.testBit_and, h2k, Nat.testBit_shiftRight]
          rw [show 1 + k' = k' + 1 by omega, Bool.and_comm]
      rw [heq]; unfold pop2; rw [popcount_mul2]
    have h2x0 : pop2 (2 * X0) = pop2 X0 := by unfold pop2; rw [popcount_mul2]
    have hand_sub : X1 ^^^ (X0 &&& X1) = X1 &&& (X1 ^^^ X0) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor, Nat.testBit_and]
      cases X1.testBit k <;> cases X0.testBit k <;> rfl
    rw [hor_xor, pop2_xor, pop2_xor, h2x0, hsh_eq, hbilin, ← hand_sub, pop2_xor]
    cases pop2 X1 <;> cases pop2 (X0 &&& X1) <;> cases pop2 (X0 &&& (X1 >>> 1)) <;> rfl
  exact ⟨hsub1, hsub2, hbilin, hrise⟩

/-- **Physical `Rule30ZeroBoundary.zrow` shift-free vertical-rise parity:**
    For every finitely supported start `L` (`∀ k, B₀ < k → L k = false`) and every `M ≥ max 1 B₀`,
    column `-1` at time `M + 1` is given without any bit-shift by
    `zrow L (M + 1) 1 = pop2 (A (M + 1) &&& (A (M + 1) ^^^ A M))`. -/
theorem zrow_vertical_rise_parity {L : Nat → Bool} {B0 : Nat}
    (hL : ∀ k, B0 < k → L k = false) (M : Nat) (hM1 : 1 ≤ M) (hMB : B0 ≤ M) :
    zrow L (M + 1) 1 =
      pop2 (zrowAntiDiag L B0 (M + 1) &&& (zrowAntiDiag L B0 (M + 1) ^^^ zrowAntiDiag L B0 M)) := by
  have h1 := zrow_antidiag_gray_inv hL M hM1 hMB
  have h2 := zrow_antidiag_gray_inv hL (M + 1) (by omega) (by omega)
  have hv := zbl_vertical_rise_parity
    (zrowAntiDiag L B0 (M - 1)) (zrowAntiDiag L B0 M)
    (zrowAntiDiag L B0 (M + 1)) (zrowAntiDiag L B0 (M + 2))
    h1.1 (by simpa using h2.1)
  rw [h2.2.2.1, hv.2.2.2]

/-- **Universal exact integer run-balance law:**
    1. For every `X : Nat`, `bonds1 X ≤ popcount X` and
       `popcount (grayCode X) + (if X % 2 == 1 then 1 else 0) = 2 * (popcount X - bonds1 X)`.
    2. Whenever `grayCode X2 = (X1 ||| (2 * X0))`,
       `2 * (popcount X2 - bonds1 X2) = (if X2 % 2 == 1 then 1 else 0) + popcount X1 + popcount X0 - popcount (X1 &&& (2 * X0))`. -/
theorem zbl_integer_run_balance :
    (∀ X : Nat, bonds1 X ≤ popcount X ∧
      popcount (grayCode X) + (if X % 2 == 1 then 1 else 0) = 2 * (popcount X - bonds1 X)) ∧
    (∀ X0 X1 X2 : Nat, grayCode X2 = (X1 ||| (2 * X0)) →
      2 * (popcount X2 - bonds1 X2) =
        (if X2 % 2 == 1 then 1 else 0) + popcount X1 + popcount X0 - popcount (X1 &&& (2 * X0))) := by
  have h1 : ∀ X : Nat, bonds1 X ≤ popcount X ∧
      popcount (grayCode X) + (if X % 2 == 1 then 1 else 0) = 2 * (popcount X - bonds1 X) := by
    intro X
    have hxor_and : ∀ a b : Nat, popcount (a ^^^ b) + 2 * popcount (a &&& b) = popcount a + popcount b := by
      intro a b
      have hw1 := popcount_or_add_and a b
      have hw2 : popcount (a ||| b) = popcount (a ^^^ b) + popcount (a &&& b) := by
        have hor : (a ||| b) = (a ^^^ b) ||| (a &&& b) := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
          cases a.testBit k <;> cases b.testBit k <;> rfl
        have hdisj : (a ^^^ b) &&& (a &&& b) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
          cases a.testBit k <;> cases b.testBit k <;> rfl
        have hwa := popcount_or_add_and (a ^^^ b) (a &&& b)
        rw [← hor, hdisj, popcount_zero, Nat.add_zero] at hwa
        exact hwa
      omega
    have hsh : popcount (X >>> 1) + (if X % 2 == 1 then 1 else 0) = popcount X := by
      rw [Nat.shiftRight_eq_div_pow X 1, Nat.pow_one]
      by_cases hX : X = 0
      · subst hX; rfl
      · rw [popcount_eq_rec X (by omega)]; omega
    have hmain := hxor_and X (X >>> 1)
    unfold grayCode bonds1
    omega
  refine ⟨h1, fun X0 X1 X2 h2 => ?_⟩
  have ⟨_, hbal⟩ := h1 X2
  have hor := popcount_or_add_and X1 (2 * X0)
  rw [← h2, popcount_mul2] at hor
  omega

/-- **Physical `Rule30ZeroBoundary.zrow` antidiagonal integer run-balance law:**
    For every finitely supported start `L` (`∀ k, B₀ < k → L k = false`) and every `M ≥ max 1 B₀`,
    letting `A m := zrowAntiDiag L B₀ m`,
    `2 * (popcount (A (M + 1)) - bonds1 (A (M + 1))) = (if zrow L M 1 then 1 else 0) + popcount (A M) + popcount (A (M - 1)) - popcount (A M &&& (2 * A (M - 1)))`. -/
theorem zrow_integer_run_balance {L : Nat → Bool} {B0 : Nat}
    (hL : ∀ k, B0 < k → L k = false) (M : Nat) (hM1 : 1 ≤ M) (hMB : B0 ≤ M) :
    2 * (popcount (zrowAntiDiag L B0 (M + 1)) - bonds1 (zrowAntiDiag L B0 (M + 1))) =
      (if zrow L M 1 then 1 else 0) + popcount (zrowAntiDiag L B0 M) +
      popcount (zrowAntiDiag L B0 (M - 1)) -
      popcount (zrowAntiDiag L B0 M &&& (2 * zrowAntiDiag L B0 (M - 1))) := by
  have hinv := zrow_antidiag_gray_inv hL M hM1 hMB
  have hbal := zbl_integer_run_balance.2
    (zrowAntiDiag L B0 (M - 1)) (zrowAntiDiag L B0 M) (zrowAntiDiag L B0 (M + 1)) hinv.1
  rw [← hinv.2.2.1] at hbal
  exact hbal

end Ruliology.CellularAutomata.Rule30AntidiagonalGray
