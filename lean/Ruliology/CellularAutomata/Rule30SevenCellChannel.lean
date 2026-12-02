module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30HorizontalWords
public import Ruliology.CellularAutomata.Rule30TerminalHearing
public import Ruliology.CellularAutomata.Rule30Certificates.SevenCellChannel

/-!
A seven-cell observer bounds the masked eastern words of every Rule 30
history with a given center word by 24 times (63/53) to the word length.
Compared with the five-cell 39/32 bound in Rule30HorizontalDiversity,
this crosses the fourth-root-of-two threshold. The existing terminal
census criterion therefore suffices at PairDensity 1 8.

The strip simulation is checked one state at a time. A packed arithmetic
inequality checks the Lyapunov weights for all 256 center continuations
per state. Data is in Rule30Certificates.SevenCellChannel.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SevenCellChannel

open Rule30Jen Rule30Realization Rule30MaskedJen
open Ruliology.CellularAutomata.Rule30SevenCellChannel.Data

/-- Encode a 7-cell strip `(a1 .. a7)` into `0..127` (`a1` = bit 0, `a7` = bit 6). -/
def code7 (a1 a2 a3 a4 a5 a6 a7 : Bool) : Nat :=
  a1.toNat + 2 * a2.toNat + 4 * a3.toNat + 8 * a4.toNat +
  16 * a5.toNat + 32 * a6.toNat + 64 * a7.toNat

theorem code7_lt (a1 a2 a3 a4 a5 a6 a7 : Bool) : code7 a1 a2 a3 a4 a5 a6 a7 < 128 := by
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> decide

theorem code7_mod_two (a1 a2 a3 a4 a5 a6 a7 : Bool) :
    decide (code7 a1 a2 a3 a4 a5 a6 a7 % 2 = 1) = a1 := by
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> rfl

/-- Direct Rule 30 one-step transition on a 7-bit strip code `s < 128` with center `c` and right input `x`. -/
def nextStrip7 (c : Bool) (s : Nat) (x : Bool) : Nat :=
  let left := (if c then 1 else 0) ||| ((s <<< 1) &&& 127)
  let right := (s >>> 1) ||| (if x then 64 else 0)
  (left ^^^ (s ||| right)) &&& 127

theorem nextStrip7_code7 (c a1 a2 a3 a4 a5 a6 a7 x : Bool) :
    nextStrip7 c (code7 a1 a2 a3 a4 a5 a6 a7) x =
      code7 (rule c a1 a2) (rule a1 a2 a3) (rule a2 a3 a4) (rule a3 a4 a5)
            (rule a4 a5 a6) (rule a5 a6 a7) (rule a6 a7 x) := by
  cases c <;> cases a1 <;> cases a2 <;> cases a3 <;>
    cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> cases x <;> rfl

/-- Bitwise subset inclusion (`A ⊆ B`) on `Nat` bitmasks. -/
def SubMask (A B : Nat) : Prop := ∀ i, A.testBit i = true → B.testBit i = true

theorem subMask_of_land_eq {A B : Nat} (h : (A &&& B) = A) : SubMask A B := by
  intro i hi
  have h1 : (A &&& B).testBit i = true := by rw [h]; exact hi
  rw [Nat.testBit_and] at h1
  exact (Bool.and_eq_true _ _).mp h1 |>.2

theorem subMask_trans {A B C : Nat} (h1 : SubMask A B) (h2 : SubMask B C) : SubMask A C :=
  fun i hi => h2 i (h1 i hi)

theorem subMask_land_left (A M : Nat) {B : Nat} (h : SubMask A B) :
    SubMask (A &&& M) (B &&& M) := by
  intro i hi
  rw [Nat.testBit_and] at hi ⊢
  have ⟨ha, hm⟩ := (Bool.and_eq_true _ _).mp hi
  rw [h i ha, hm]; rfl

theorem subMask_lor {A1 A2 B1 B2 : Nat} (h1 : SubMask A1 B1) (h2 : SubMask A2 B2) :
    SubMask (A1 ||| A2) (B1 ||| B2) := by
  intro i hi
  rw [Nat.testBit_or] at hi ⊢
  rcases (Bool.or_eq_true _ _).mp hi with h | h
  · rw [h1 i h]; rfl
  · rw [h2 i h, Bool.or_true]

theorem subMask_shiftLeft {A B : Nat} (k : Nat) (h : SubMask A B) :
    SubMask (A <<< k) (B <<< k) := by
  intro i hi
  rw [Nat.testBit_shiftLeft] at hi ⊢
  by_cases hki : k ≤ i
  · simp only [decide_eq_true hki, Bool.true_and] at hi ⊢
    exact h (i - k) hi
  · simp [hki] at hi

theorem subMask_shiftRight {A B : Nat} (k : Nat) (h : SubMask A B) :
    SubMask (A >>> k) (B >>> k) := by
  intro i hi
  rw [Nat.testBit_shiftRight] at hi ⊢
  exact h (k + i) hi

def FULL7 : Nat := (1 <<< 128) - 1
def FULL8 : Nat := (1 <<< 256) - 1
def MASK_EVEN7 : Nat := 0x55555555555555555555555555555555
def MASK_ODD7  : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

def BM8_0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def BM8_1 : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
def BM8_2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def BM8_3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def BM8_4 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
def BM8_5 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
def BM8_6 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
def BM8_7 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000

def flipStep7 (k Lm bk T : Nat) : Nat :=
  let nLm := FULL8 ^^^ Lm
  let nbk := FULL8 ^^^ bk
  let nb7 := FULL8 ^^^ BM8_7
  (T &&& nLm &&& nbk &&& nb7) |||
  (((T &&& nLm &&& nbk &&& BM8_7) >>> 128) <<< (1 <<< k)) |||
  ((T &&& nLm &&& bk &&& nb7) <<< 128) |||
  (T &&& nLm &&& bk &&& BM8_7) |||
  ((T &&& Lm &&& nbk &&& nb7) <<< (1 <<< k)) |||
  ((T &&& Lm &&& nbk &&& BM8_7) >>> 128) |||
  (((T &&& Lm &&& bk &&& nb7) >>> (1 <<< k)) <<< 128) |||
  ((T &&& Lm &&& bk &&& BM8_7) >>> (1 <<< k))

private theorem flipStep7_mono (k Lm bk : Nat) {A B : Nat} (h : SubMask A B) :
    SubMask (flipStep7 k Lm bk A) (flipStep7 k Lm bk B) := by
  unfold flipStep7
  dsimp only
  refine subMask_lor (subMask_lor (subMask_lor (subMask_lor (subMask_lor (subMask_lor (subMask_lor ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact subMask_land_left _ _ (subMask_land_left _ _ (subMask_land_left _ _ h))
  · exact subMask_shiftLeft _ (subMask_shiftRight _ (subMask_land_left _ _ (subMask_land_left _ _ (subMask_land_left _ _ h))))
  · exact subMask_shiftLeft _ (subMask_land_left _ _ (subMask_land_left _ _ (subMask_land_left _ _ h)))
  · exact subMask_land_left _ _ (subMask_land_left _ _ (subMask_land_left _ _ h))
  · exact subMask_shiftLeft _ (subMask_land_left _ _ (subMask_land_left _ _ (subMask_land_left _ _ h)))
  · exact subMask_shiftRight _ (subMask_land_left _ _ (subMask_land_left _ _ (subMask_land_left _ _ h)))
  · exact subMask_shiftLeft _ (subMask_shiftRight _ (subMask_land_left _ _ (subMask_land_left _ _ (subMask_land_left _ _ h))))
  · exact subMask_shiftRight _ (subMask_land_left _ _ (subMask_land_left _ _ (subMask_land_left _ _ h)))

/-- Exact 7-step bit-parallel forward image of a 128-bit strip set `S` under center color `c`
and arbitrary eastern bit `x ∈ {false, true}`. -/
def fimage7 (c : Bool) (S : Nat) : Nat :=
  let S' := S &&& FULL7
  let T0 := S' ||| (S' <<< 128)
  let T1 := flipStep7 6 BM8_5 BM8_6 T0
  let T2 := flipStep7 5 BM8_4 BM8_5 T1
  let T3 := flipStep7 4 BM8_3 BM8_4 T2
  let T4 := flipStep7 3 BM8_2 BM8_3 T3
  let T5 := flipStep7 2 BM8_1 BM8_2 T4
  let T6 := flipStep7 1 BM8_0 BM8_1 T5
  let T7 := flipStep7 0 (if c then FULL8 else 0) BM8_0 T6
  (T7 ||| (T7 >>> 128)) &&& FULL7

theorem fimage7_mono (c : Bool) {A B : Nat} (h : SubMask A B) :
    SubMask (fimage7 c A) (fimage7 c B) := by
  unfold fimage7
  dsimp only
  apply subMask_land_left
  apply subMask_lor
  · apply flipStep7_mono; apply flipStep7_mono; apply flipStep7_mono; apply flipStep7_mono
    apply flipStep7_mono; apply flipStep7_mono; apply flipStep7_mono
    apply subMask_lor
    · exact subMask_land_left A FULL7 h
    · exact subMask_shiftLeft 128 (subMask_land_left A FULL7 h)
  · apply subMask_shiftRight
    apply flipStep7_mono; apply flipStep7_mono; apply flipStep7_mono; apply flipStep7_mono
    apply flipStep7_mono; apply flipStep7_mono; apply flipStep7_mono
    apply subMask_lor
    · exact subMask_land_left A FULL7 h
    · exact subMask_shiftLeft 128 (subMask_land_left A FULL7 h)

private theorem fimage7_singleton :
    ∀ (c : Bool) (s : Fin 128) (x : Bool),
      (fimage7 c (1 <<< s.val)).testBit (nextStrip7 c s.val x) = true := by
  decide +kernel

theorem fimage7_sound (c : Bool) (S s : Nat) (hs : s < 128) (hmem : S.testBit s = true) (x : Bool) :
    (fimage7 c S).testBit (nextStrip7 c s x) = true := by
  have hsub : SubMask (1 <<< s) S := by
    intro i hi
    rw [Nat.testBit_shiftLeft] at hi
    by_cases hsi : s ≤ i
    · simp only [decide_eq_true hsi, Bool.true_and] at hi
      have h0 : i - s = 0 := by
        cases hd : i - s with
        | zero => rfl
        | succ k => rw [hd] at hi; simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
      have heq : i = s := by omega
      rw [heq]; exact hmem
    · simp [hsi] at hi
  exact fimage7_mono c hsub _ (fimage7_singleton c ⟨s, hs⟩ x)

/-- Filter a 128-bit strip mask `S` to strips consistent with center color `c` and masked
observation `o = c || a1`. -/
def obsFilter7 (c o : Bool) (S : Nat) : Nat :=
  if c then (if o then S else 0)
  else (if o then S &&& MASK_ODD7 else S &&& MASK_EVEN7)

private theorem testBit_mask_even7 : ∀ s : Fin 128,
    MASK_EVEN7.testBit s.val = decide (s.val % 2 = 0) := by decide +kernel

private theorem testBit_mask_odd7 : ∀ s : Fin 128,
    MASK_ODD7.testBit s.val = decide (s.val % 2 = 1) := by decide +kernel

theorem obsFilter7_mem (c o : Bool) (S s : Nat) (hs : s < 128)
    (hmem : S.testBit s = true) (hobs : (c || decide (s % 2 = 1)) = o) :
    (obsFilter7 c o S).testBit s = true := by
  cases c <;> cases o
  · simp only [obsFilter7, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, hmem, Bool.true_and]
    rw [testBit_mask_even7 ⟨s, hs⟩]
    simp only [Bool.false_or, decide_eq_false_iff_not] at hobs
    simp [show s % 2 = 0 by omega]
  · simp only [obsFilter7, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, hmem, Bool.true_and]
    rw [testBit_mask_odd7 ⟨s, hs⟩]
    simp only [Bool.false_or] at hobs
    exact hobs
  · simp at hobs
  · simpa [obsFilter7] using hmem

/-! ============================================================================
    PART 3: SWAR-IN-A-`Nat` SIMD KERNEL ARITHMETIC & SOUNDNESS PROOFS
    ============================================================================ -/

def repMask (bits : Nat) (pat : Nat) : Nat → Nat
  | 0 => pat
  | k + 1 => let m := repMask bits pat k; m ||| (m <<< (bits <<< k))

def GUARD48    : Nat := repMask 48 (1 <<< 23) 7
def MASK_EV48  : Nat := repMask 48 ((1 <<< 24) - 1) 7
def MASK_LO128 : Nat := (1 <<< 3072) - 1

def scatterStage (w M x : Nat) : Nat :=
  (x &&& M) ||| (((x >>> w) &&& M) <<< (2 * w))

def SM6 : Nat := repMask 6144 ((1 <<< 1536) - 1) 0
def SM5 : Nat := repMask 3072 ((1 <<< 768)  - 1) 1
def SM4 : Nat := repMask 1536 ((1 <<< 384)  - 1) 2
def SM3 : Nat := repMask 768  ((1 <<< 192)  - 1) 3
def SM2 : Nat := repMask 384  ((1 <<< 96)   - 1) 4
def SM1 : Nat := repMask 192  ((1 <<< 48)   - 1) 5
def SM0 : Nat := repMask 96   ((1 <<< 24)   - 1) 6

/-- Scatter 128 24-bit lanes (3072 bits) into even slots of 48-bit stride (6144 bits) in 7 GMP ops. -/
def spread24to48 (x : Nat) : Nat :=
  let x := scatterStage 1536 SM6 x
  let x := scatterStage 768  SM5 x
  let x := scatterStage 384  SM4 x
  let x := scatterStage 192  SM3 x
  let x := scatterStage 96   SM2 x
  let x := scatterStage 48   SM1 x
  scatterStage 24 SM0 x

def UM7 : Nat := repMask 6144 ((1 <<< 1536) - 1) 0
def UM6 : Nat := repMask 3072 ((1 <<< 768)  - 1) 1
def UM5 : Nat := repMask 1536 ((1 <<< 384)  - 1) 2
def UM4 : Nat := repMask 768  ((1 <<< 192)  - 1) 3
def UM3 : Nat := repMask 384  ((1 <<< 96)   - 1) 4
def UM2 : Nat := repMask 192  ((1 <<< 48)   - 1) 5
def UM1 : Nat := repMask 96   ((1 <<< 24)   - 1) 6
def UM0 : Nat := repMask 48   ((1 <<< 12)   - 1) 7

/-- Unpack 256 12-bit lanes (3072 bits) into 256 24-bit lanes (6144 bits) in 8 GMP ops. -/
def unpack12to24 (x : Nat) : Nat :=
  let x := scatterStage 1536 UM7 x
  let x := scatterStage 768  UM6 x
  let x := scatterStage 384  UM5 x
  let x := scatterStage 192  UM4 x
  let x := scatterStage 96   UM3 x
  let x := scatterStage 48   UM2 x
  let x := scatterStage 24   UM1 x
  scatterStage 12 UM0 x

/-- 128-lane simultaneous inequality check `q * A ≤ p * B` at 48-bit stride (values `< 2^23`). -/
def swarLe48 (p q A B : Nat) : Bool :=
  (((GUARD48 + p * B) - q * A) &&& GUARD48) == GUARD48

def guardN : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ 23 + 2 ^ 48 * guardN n

private theorem guard48_eq : GUARD48 = guardN 128 := by decide +kernel

private theorem mod_pow_add_mul (a b k : Nat) (ha : a < 2 ^ k) :
    (a + 2 ^ k * b) % 2 ^ k = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem div_pow_add_mul (a b k : Nat) (ha : a < 2 ^ k) :
    (a + 2 ^ k * b) / 2 ^ k = b := by
  rw [Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt ha, Nat.add_zero]

private theorem testBit_false_of_lt {a j : Nat} (h : a < 2 ^ j) : a.testBit j = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem testBit_add_mul_pow48 (a b i : Nat) (ha : a < 2 ^ 48) :
    (a + 2 ^ 48 * b).testBit i =
      if i < 48 then a.testBit i else b.testBit (i - 48) := by
  by_cases hi : i < 48
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 48 = 2 ^ i * 2 ^ (48 - i) := by rw [← Nat.pow_add, show i + (48 - i) = 48 by omega]
    have hdiv : (a + 2 ^ 48 * b) / 2 ^ i = a / 2 ^ i + 2 ^ (48 - i) * b := by
      rw [hpow, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.add_comm]
    have h2 : 2 ^ (48 - i) = 2 * 2 ^ (48 - i - 1) := by
      cases hk : 48 - i with
      | zero => omega
      | succ k => simp [Nat.pow_succ']
    rw [hdiv, h2, Nat.mul_assoc, Nat.and_comm 1, Nat.and_comm 1,
        Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ 48 * 2 ^ (i - 48) := by rw [← Nat.pow_add, show 48 + (i - 48) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, div_pow_add_mul a b 48 ha]

private theorem swar_sub_lanes :
    ∀ (n X Y : Nat),
      (∀ r, r < n → (X / 2 ^ (48 * r)) % 2 ^ 48 < 2 ^ 23) →
      (∀ r, r < n → (Y / 2 ^ (48 * r)) % 2 ^ 48 < 2 ^ 23) →
      (((guardN n + Y) - X) &&& guardN n) = guardN n →
      ∀ r, r < n → (X / 2 ^ (48 * r)) % 2 ^ 48 ≤ (Y / 2 ^ (48 * r)) % 2 ^ 48
  | 0, _, _, _, _, _, _, hr => by omega
  | n + 1, X, Y, hX, hY, hG, r, hr => by
    let x0 := X % 2 ^ 48
    let X' := X / 2 ^ 48
    let y0 := Y % 2 ^ 48
    let Y' := Y / 2 ^ 48
    have hx0 : x0 < 2 ^ 23 := by simpa [x0] using hX 0 (by omega)
    have hy0 : y0 < 2 ^ 23 := by simpa [y0] using hY 0 (by omega)
    have hXsplit : X = x0 + 2 ^ 48 * X' := by
      dsimp [x0, X']; rw [Nat.add_comm]; exact (Nat.div_add_mod X (2 ^ 48)).symm
    have hYsplit : Y = y0 + 2 ^ 48 * Y' := by
      dsimp [y0, Y']; rw [Nat.add_comm]; exact (Nat.div_add_mod Y (2 ^ 48)).symm
    let d0 := 2 ^ 23 + y0 - x0
    have hd0_lt : d0 < 2 ^ 48 := by dsimp [d0]; omega
    have hsub : (guardN (n + 1) + Y) - X = d0 + 2 ^ 48 * ((guardN n + Y') - X') := by
      rw [guardN, hXsplit, hYsplit]
      have h1 : (2 ^ 23 + 2 ^ 48 * guardN n) + (y0 + 2 ^ 48 * Y') =
                (2 ^ 23 + y0) + 2 ^ 48 * (guardN n + Y') := by
        rw [Nat.mul_add]; omega
      rw [h1]
      by_cases hle : X' ≤ guardN n + Y'
      · have : 2 ^ 48 * X' ≤ 2 ^ 48 * (guardN n + Y') := Nat.mul_le_mul_left _ hle
        have hmul : 2 ^ 48 * (guardN n + Y') - 2 ^ 48 * X' = 2 ^ 48 * ((guardN n + Y') - X') :=
          (Nat.mul_sub_left_distrib (2 ^ 48) (guardN n + Y') X').symm
        dsimp [d0]; omega
      · have hbig : (2 ^ 23 + y0) + 2 ^ 48 * (guardN n + Y') < x0 + 2 ^ 48 * X' := by
          have : 2 ^ 48 * (guardN n + Y' + 1) ≤ 2 ^ 48 * X' := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hzero : ((2 ^ 23 + y0) + 2 ^ 48 * (guardN n + Y')) - (x0 + 2 ^ 48 * X') = 0 := by omega
        rw [guardN, hXsplit, hYsplit, h1, hzero, Nat.zero_and] at hG
        have hb23 := congrArg (fun z => z.testBit 23) hG
        have hgn : (2 ^ 23 + 2 ^ 48 * guardN n).testBit 23 = true := by
          rw [testBit_add_mul_pow48 (2 ^ 23) (guardN n) 23 (by decide)]
          simp only [show (23 : Nat) < 48 by decide, ↓reduceIte]
          decide
        rw [Nat.zero_testBit, hgn] at hb23
        cases hb23
    have hbit23 : d0.testBit 23 = true := by
      have h23 := congrArg (fun z => z.testBit 23) hG
      rw [Nat.testBit_and, hsub, guardN,
          testBit_add_mul_pow48 d0 _ 23 hd0_lt,
          testBit_add_mul_pow48 (2 ^ 23) (guardN n) 23 (by decide)] at h23
      simp only [show (23 : Nat) < 48 by decide, ↓reduceIte] at h23
      have h23_1 : (2 ^ 23 : Nat).testBit 23 = true := by decide
      rw [h23_1, Bool.and_true] at h23
      exact h23
    have hx0_le_y0 : x0 ≤ y0 := by
      by_cases hle : x0 ≤ y0
      · exact hle
      · exfalso
        have hd_lt : d0 < 2 ^ 23 := by dsimp [d0]; omega
        have hfalse : d0.testBit 23 = false := testBit_false_of_lt hd_lt
        rw [hfalse] at hbit23; cases hbit23
    cases r with
    | zero => simpa [x0, y0] using hx0_le_y0
    | succ r' =>
      have hG' : (((guardN n + Y') - X') &&& guardN n) = guardN n := by
        apply Nat.eq_of_testBit_eq; intro i
        have hi := congrArg (fun z => z.testBit (i + 48)) hG
        rw [Nat.testBit_and, hsub, guardN,
            testBit_add_mul_pow48 d0 _ (i + 48) hd0_lt,
            testBit_add_mul_pow48 (2 ^ 23) (guardN n) (i + 48) (by decide)] at hi
        simp only [show ¬ (i + 48 < 48) by omega, ↓reduceIte, Nat.add_sub_cancel] at hi
        rw [Nat.testBit_and]; exact hi
      have hX' : ∀ k, k < n → (X' / 2 ^ (48 * k)) % 2 ^ 48 < 2 ^ 23 := by
        intro k hk
        have := hX (k + 1) (by omega)
        rwa [show 48 * (k + 1) = 48 + 48 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul] at this
      have hY' : ∀ k, k < n → (Y' / 2 ^ (48 * k)) % 2 ^ 48 < 2 ^ 23 := by
        intro k hk
        have := hY (k + 1) (by omega)
        rwa [show 48 * (k + 1) = 48 + 48 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul] at this
      have ih := swar_sub_lanes n X' Y' hX' hY' hG' r' (by omega)
      rwa [show 48 * (r' + 1) = 48 + 48 * r' by omega, Nat.pow_add,
           ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

private theorem mul_lane48 :
    ∀ (n c A : Nat),
      (∀ r, r < n → c * ((A / 2 ^ (48 * r)) % 2 ^ 48) < 2 ^ 48) →
      ∀ r, r < n → ((c * A) / 2 ^ (48 * r)) % 2 ^ 48 = c * ((A / 2 ^ (48 * r)) % 2 ^ 48)
  | 0, _, _, _, _, hr => by omega
  | n + 1, c, A, hbound, r, hr => by
    let a0 := A % 2 ^ 48; let A' := A / 2 ^ 48
    have hA : A = a0 + 2 ^ 48 * A' := by
      dsimp [a0, A']; rw [Nat.add_comm]; exact (Nat.div_add_mod A (2 ^ 48)).symm
    have hca0 : c * a0 < 2 ^ 48 := by simpa [a0] using hbound 0 (by omega)
    have hmul : c * A = c * a0 + 2 ^ 48 * (c * A') := by
      rw [hA, Nat.mul_add, Nat.mul_left_comm]
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [hmul, mod_pow_add_mul (c * a0) (c * A') 48 hca0]
    | succ r' =>
      have hbound' : ∀ k, k < n → c * ((A' / 2 ^ (48 * k)) % 2 ^ 48) < 2 ^ 48 := by
        intro k hk
        have := hbound (k + 1) (by omega)
        rwa [show 48 * (k + 1) = 48 + 48 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul] at this
      have ih := mul_lane48 n c A' hbound' r' (by omega)
      rw [show 48 * (r' + 1) = 48 + 48 * r' by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul, hmul, div_pow_add_mul (c * a0) (c * A') 48 hca0]
      exact ih

private theorem add_lane24 :
    ∀ (n A B : Nat),
      (∀ r, r < n → (A / 2 ^ (24 * r)) % 2 ^ 24 + (B / 2 ^ (24 * r)) % 2 ^ 24 < 2 ^ 24) →
      ∀ r, r < n → ((A + B) / 2 ^ (24 * r)) % 2 ^ 24 =
        (A / 2 ^ (24 * r)) % 2 ^ 24 + (B / 2 ^ (24 * r)) % 2 ^ 24
  | 0, _, _, _, _, hr => by omega
  | n + 1, A, B, hbound, r, hr => by
    let a0 := A % 2 ^ 24; let A' := A / 2 ^ 24
    let b0 := B % 2 ^ 24; let B' := B / 2 ^ 24
    have hA : A = a0 + 2 ^ 24 * A' := by dsimp [a0, A']; rw [Nat.add_comm]; exact (Nat.div_add_mod A _).symm
    have hB : B = b0 + 2 ^ 24 * B' := by dsimp [b0, B']; rw [Nat.add_comm]; exact (Nat.div_add_mod B _).symm
    have hab0 : a0 + b0 < 2 ^ 24 := by simpa [a0, b0] using hbound 0 (by omega)
    have hsum : A + B = (a0 + b0) + 2 ^ 24 * (A' + B') := by rw [hA, hB, Nat.mul_add]; omega
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [hsum, mod_pow_add_mul (a0 + b0) (A' + B') 24 hab0]
    | succ r' =>
      have hbound' : ∀ k, k < n → (A' / 2 ^ (24 * k)) % 2 ^ 24 + (B' / 2 ^ (24 * k)) % 2 ^ 24 < 2 ^ 24 := by
        intro k hk
        have := hbound (k + 1) (by omega)
        rwa [show 24 * (k + 1) = 24 + 24 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
      have ih := add_lane24 n A' B' hbound' r' (by omega)
      rw [show 24 * (r' + 1) = 24 + 24 * r' by omega, Nat.pow_add,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          hsum, div_pow_add_mul (a0 + b0) (A' + B') 24 hab0]
      exact ih

theorem swarLe48_sound (p q A B : Nat)
    (hA : ∀ r, r < 128 → q * ((A / 2 ^ (48 * r)) % 2 ^ 48) < 2 ^ 23)
    (hB : ∀ r, r < 128 → p * ((B / 2 ^ (48 * r)) % 2 ^ 48) < 2 ^ 23)
    (hok : swarLe48 p q A B = true) :
    ∀ r, r < 128 → q * ((A / 2 ^ (48 * r)) % 2 ^ 48) ≤ p * ((B / 2 ^ (48 * r)) % 2 ^ 48) := by
  have hqA := mul_lane48 128 q A (fun r hr => Nat.lt_trans (hA r hr) (by decide))
  have hpB := mul_lane48 128 p B (fun r hr => Nat.lt_trans (hB r hr) (by decide))
  have hG : (((guardN 128 + p * B) - q * A) &&& guardN 128) = guardN 128 := by
    unfold swarLe48 at hok
    rw [beq_iff_eq, guard48_eq] at hok
    exact hok
  have hlanes := swar_sub_lanes 128 (q * A) (p * B)
    (fun r hr => by rw [hqA r hr]; exact hA r hr)
    (fun r hr => by rw [hpB r hr]; exact hB r hr)
    hG
  intro r hr
  have := hlanes r hr
  rwa [hqA r hr, hpB r hr] at this

private theorem testBit_extract (x k m b : Nat) :
    ((x / 2 ^ k) % 2 ^ m).testBit b = (decide (b < m) && x.testBit (k + b)) := by
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private theorem testBit_repMask_blk (stride w : Nat) (hw : w ≤ stride) :
    ∀ (k i : Nat),
      (repMask stride ((1 <<< w) - 1) k).testBit i =
        decide (i < stride * 2 ^ k ∧ i % stride < w)
  | 0, i => by
    simp only [repMask, Nat.pow_zero, Nat.mul_one, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < w
    · have hst : i < stride := by omega
      have hmod : i % stride = i := Nat.mod_eq_of_lt hst
      simp [hi, hst, hmod]
    · by_cases hst : i < stride
      · have hmod : i % stride = i := Nat.mod_eq_of_lt hst
        simp [hi, hst, hmod]
      · simp [hi, hst]
  | k + 1, i => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft]
    rw [testBit_repMask_blk stride w hw k i,
        testBit_repMask_blk stride w hw k (i - (stride <<< k))]
    have hsh : stride <<< k = stride * 2 ^ k := Nat.shiftLeft_eq _ _
    have h2s : stride * 2 ^ (k + 1) = stride * 2 ^ k + stride * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hsh]
    by_cases h1 : i < stride * 2 ^ k
    · have h2 : i < stride * 2 ^ (k + 1) := by omega
      simp [h1, h2, show ¬ (stride * 2 ^ k ≤ i) by omega]
    · by_cases h2 : i < stride * 2 ^ (k + 1)
      · have hle : stride * 2 ^ k ≤ i := by omega
        have hsub : i - stride * 2 ^ k < stride * 2 ^ k := by omega
        have hmod : (i - stride * 2 ^ k) % stride = i % stride := by
          have heq : (i - stride * 2 ^ k) + stride * 2 ^ k = i := by omega
          calc
            (i - stride * 2 ^ k) % stride = ((i - stride * 2 ^ k) + stride * 2 ^ k) % stride :=
              (Nat.add_mul_mod_self_left ..).symm
            _ = i % stride := by rw [heq]
        simp [h1, h2, hle, hsub, hmod]
      · have hle : stride * 2 ^ k ≤ i := by omega
        have hsub : ¬ (i - stride * 2 ^ k < stride * 2 ^ k) := by omega
        simp [h1, h2, hle, hsub]

private theorem testBit_scatterStage (w k x q b : Nat) (hw : 0 < w)
    (hq : q < 2 ^ (k + 1)) (hb : b < 2 * w) :
    (scatterStage w (repMask (4 * w) ((1 <<< w) - 1) k) x).testBit (2 * w * q + b) =
      if b < w then x.testBit (4 * w * (q / 2) + w * (q % 2) + b) else false := by
  unfold scatterStage
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    testBit_repMask_blk (4 * w) w (by omega) k]
  have hj : q / 2 < 2 ^ k := by rw [Nat.pow_succ] at hq; omega
  have hlt_all : 2 * w * q + b < 4 * w * 2 ^ k := by
    have h1 : 2 * w * (q + 1) ≤ 2 * w * (2 * 2 ^ k) :=
      Nat.mul_le_mul_left _ (by rw [Nat.pow_succ] at hq; omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    have heq : 2 * w * (2 * 2 ^ k) = 4 * w * 2 ^ k := by
      rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
    omega
  have h24 : 2 * w * (2 * (q / 2)) = 4 * w * (q / 2) := by
    rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
  have hq2 : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  rcases Nat.mod_two_eq_zero_or_one q with ht | ht
  · have hq_eq : 2 * w * q + b = 4 * w * (q / 2) + b := by
      calc 2 * w * q + b = 2 * w * (2 * (q / 2) + 0) + b := by rw [← ht, ← hq2]
        _ = 4 * w * (q / 2) + b := by rw [Nat.add_zero, h24]
    have hmod : (2 * w * q + b) % (4 * w) = b := by
      rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hsecond : (decide (2 * w ≤ 2 * w * q + b) &&
        (x.testBit (w + (2 * w * q + b - 2 * w)) &&
         decide (2 * w * q + b - 2 * w < 4 * w * 2 ^ k ∧ (2 * w * q + b - 2 * w) % (4 * w) < w))) = false := by
      by_cases hle : 2 * w ≤ 2 * w * q + b
      · have hpos : 0 < q / 2 := by
          cases hqd : q / 2 with
          | zero => rw [hq_eq, hqd, Nat.mul_zero, Nat.zero_add] at hle; omega
          | succ _ => omega
        have hsub_eq : 2 * w * q + b - 2 * w = 4 * w * (q / 2 - 1) + (2 * w + b) := by
          have : 4 * w * (q / 2 - 1) + 4 * w = 4 * w * (q / 2) := by
            rw [← Nat.mul_add_one, show q / 2 - 1 + 1 = q / 2 by omega]
          omega
        have hmod2 : (2 * w * q + b - 2 * w) % (4 * w) = 2 * w + b := by
          rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp [hle, hmod2, show ¬ (2 * w + b < w) by omega]
      · simp [hle]
    rw [hsecond, Bool.or_false, hmod]
    by_cases hbw : b < w
    · rw [decide_eq_true ⟨hlt_all, hbw⟩, Bool.and_true, ite_eq_left hbw, ht, Nat.mul_zero, Nat.add_zero, hq_eq]
    · simp [hbw]
  · have hq_eq : 2 * w * q + b = 4 * w * (q / 2) + (2 * w + b) := by
      calc 2 * w * q + b = 2 * w * (2 * (q / 2) + 1) + b := by rw [← ht, ← hq2]
        _ = 2 * w * (2 * (q / 2)) + 2 * w + b := by rw [Nat.mul_add, Nat.mul_one]
        _ = 4 * w * (q / 2) + (2 * w + b) := by rw [h24]; omega
    have hmod : (2 * w * q + b) % (4 * w) = 2 * w + b := by
      rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hle : 2 * w ≤ 2 * w * q + b := by omega
    have hsub_eq : 2 * w * q + b - 2 * w = 4 * w * (q / 2) + b := by omega
    have hsub_lt : 2 * w * q + b - 2 * w < 4 * w * 2 ^ k := by omega
    have hmod2 : (2 * w * q + b - 2 * w) % (4 * w) = b := by
      rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hfirst : (x.testBit (2 * w * q + b) &&
        decide (2 * w * q + b < 4 * w * 2 ^ k ∧ (2 * w * q + b) % (4 * w) < w)) = false := by
      rw [hmod]
      simp [show ¬ (2 * w + b < w) by omega]
    rw [hfirst, Bool.false_or, hmod2]
    by_cases hbw : b < w
    · rw [decide_eq_true hle, decide_eq_true ⟨hsub_lt, hbw⟩, Bool.and_true, Bool.true_and, ite_eq_left hbw,
          ht, Nat.mul_one, hsub_eq, show w + (4 * w * (q / 2) + b) = 4 * w * (q / 2) + w + b by omega]
    · simp [hbw]

private theorem unpack12to24_lane24 (x q : Nat) (hq : q < 256) :
    (unpack12to24 x / 2 ^ (24 * q)) % 2 ^ 24 = (x / 2 ^ (12 * q)) % 2 ^ 12 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_extract, testBit_extract]
  by_cases hb24 : b < 24
  · simp only [decide_eq_true hb24, Bool.true_and]
    unfold unpack12to24 UM0 UM1 UM2 UM3 UM4 UM5 UM6 UM7
    dsimp only
    rw [testBit_scatterStage 12 7 _ q b (by decide) (by omega) hb24]
    by_cases hb12 : b < 12
    · rw [ite_eq_left hb12, decide_eq_true hb12, Bool.true_and]
      rw [show 4 * 12 * (q / 2) + 12 * (q % 2) + b = 2 * 24 * (q / 2) + (12 * (q % 2) + b) by omega,
          testBit_scatterStage 24 6 _ (q / 2) (12 * (q % 2) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 24 * (q / 2 / 2) + 24 * (q / 2 % 2) + (12 * (q % 2) + b) =
              2 * 48 * (q / 4) + (12 * (q % 4) + b) by omega,
          testBit_scatterStage 48 5 _ (q / 4) (12 * (q % 4) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 48 * (q / 4 / 2) + 48 * (q / 4 % 2) + (12 * (q % 4) + b) =
              2 * 96 * (q / 8) + (12 * (q % 8) + b) by omega,
          testBit_scatterStage 96 4 _ (q / 8) (12 * (q % 8) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 96 * (q / 8 / 2) + 96 * (q / 8 % 2) + (12 * (q % 8) + b) =
              2 * 192 * (q / 16) + (12 * (q % 16) + b) by omega,
          testBit_scatterStage 192 3 _ (q / 16) (12 * (q % 16) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 192 * (q / 16 / 2) + 192 * (q / 16 % 2) + (12 * (q % 16) + b) =
              2 * 384 * (q / 32) + (12 * (q % 32) + b) by omega,
          testBit_scatterStage 384 2 _ (q / 32) (12 * (q % 32) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 384 * (q / 32 / 2) + 384 * (q / 32 % 2) + (12 * (q % 32) + b) =
              2 * 768 * (q / 64) + (12 * (q % 64) + b) by omega,
          testBit_scatterStage 768 1 _ (q / 64) (12 * (q % 64) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 768 * (q / 64 / 2) + 768 * (q / 64 % 2) + (12 * (q % 64) + b) =
              2 * 1536 * (q / 128) + (12 * (q % 128) + b) by omega,
          testBit_scatterStage 1536 0 _ (q / 128) (12 * (q % 128) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      congr 1; omega
    · simp [hb12]
  · simp [hb24, show ¬ (b < 12) by omega]

private theorem spread24to48_lane48 (y r : Nat) (hr : r < 128) :
    (spread24to48 y / 2 ^ (48 * r)) % 2 ^ 48 = (y / 2 ^ (24 * r)) % 2 ^ 24 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_extract, testBit_extract]
  by_cases hb48 : b < 48
  · simp only [decide_eq_true hb48, Bool.true_and]
    unfold spread24to48 SM0 SM1 SM2 SM3 SM4 SM5 SM6
    dsimp only
    rw [testBit_scatterStage 24 6 _ r b (by decide) (by omega) hb48]
    by_cases hb24 : b < 24
    · rw [ite_eq_left hb24, decide_eq_true hb24, Bool.true_and]
      rw [show 4 * 24 * (r / 2) + 24 * (r % 2) + b = 2 * 48 * (r / 2) + (24 * (r % 2) + b) by omega,
          testBit_scatterStage 48 5 _ (r / 2) (24 * (r % 2) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 48 * (r / 2 / 2) + 48 * (r / 2 % 2) + (24 * (r % 2) + b) =
              2 * 96 * (r / 4) + (24 * (r % 4) + b) by omega,
          testBit_scatterStage 96 4 _ (r / 4) (24 * (r % 4) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 96 * (r / 4 / 2) + 96 * (r / 4 % 2) + (24 * (r % 4) + b) =
              2 * 192 * (r / 8) + (24 * (r % 8) + b) by omega,
          testBit_scatterStage 192 3 _ (r / 8) (24 * (r % 8) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 192 * (r / 8 / 2) + 192 * (r / 8 % 2) + (24 * (r % 8) + b) =
              2 * 384 * (r / 16) + (24 * (r % 16) + b) by omega,
          testBit_scatterStage 384 2 _ (r / 16) (24 * (r % 16) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 384 * (r / 16 / 2) + 384 * (r / 16 % 2) + (24 * (r % 16) + b) =
              2 * 768 * (r / 32) + (24 * (r % 32) + b) by omega,
          testBit_scatterStage 768 1 _ (r / 32) (24 * (r % 32) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      rw [show 4 * 768 * (r / 32 / 2) + 768 * (r / 32 % 2) + (24 * (r % 32) + b) =
              2 * 1536 * (r / 64) + (24 * (r % 64) + b) by omega,
          testBit_scatterStage 1536 0 _ (r / 64) (24 * (r % 64) + b) (by decide) (by omega) (by omega),
          ite_eq_left (by omega)]
      congr 1; omega
    · simp [hb24]
  · simp [hb48, show ¬ (b < 24) by omega]

private theorem testBit_lowMask (n j : Nat) : ((1 <<< n) - 1).testBit j = decide (j < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private theorem ev48_lane48 (z k : Nat) (hk : k < 128) :
    ((z &&& MASK_EV48) / 2 ^ (48 * k)) % 2 ^ 48 = (z / 2 ^ (24 * (2 * k))) % 2 ^ 24 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_extract, testBit_extract, Nat.testBit_and]
  unfold MASK_EV48
  rw [testBit_repMask_blk 48 24 (by decide) 7]
  by_cases hb48 : b < 48
  · have hlt : 48 * k + b < 48 * 2 ^ 7 := by omega
    have hmod : (48 * k + b) % 48 = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb48]
    rw [hmod]
    by_cases hb24 : b < 24
    · rw [decide_eq_true hb48, decide_eq_true hb24, decide_eq_true ⟨hlt, hb24⟩,
          Bool.and_true, Bool.true_and, Bool.true_and, show 48 * k + b = 24 * (2 * k) + b by omega]
    · simp [hb48, hb24]
  · simp [hb48, show ¬ (b < 24) by omega]

private theorem odd48_lane48 (z k : Nat) (hk : k < 128) :
    (((z >>> 24) &&& MASK_EV48) / 2 ^ (48 * k)) % 2 ^ 48 = (z / 2 ^ (24 * (2 * k + 1))) % 2 ^ 24 := by
  rw [ev48_lane48 (z >>> 24) k hk]
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_extract, testBit_extract, Nat.testBit_shiftRight]
  congr 1; congr 1; omega

private theorem lo128_lane24 (z k : Nat) (hk : k < 128) :
    ((z &&& MASK_LO128) / 2 ^ (24 * k)) % 2 ^ 24 = (z / 2 ^ (24 * k)) % 2 ^ 24 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_extract, testBit_extract, Nat.testBit_and]
  unfold MASK_LO128
  rw [testBit_lowMask]
  by_cases hb : b < 24
  · rw [decide_eq_true hb, decide_eq_true (show 24 * k + b < 3072 by omega), Bool.and_true]
  · simp only [decide_eq_false hb, Bool.false_and]

private theorem hi128_lane24 (z k : Nat) :
    ((z >>> 3072) / 2 ^ (24 * k)) % 2 ^ 24 = (z / 2 ^ (24 * (k + 128))) % 2 ^ 24 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_extract, testBit_extract, Nat.testBit_shiftRight]
  congr 1; congr 1; omega

def checkStateTrans (s : Nat) : Bool :=
  let S := labelOf s
  let u1 := next1 s
  let u00 := next00 s
  let u01 := next01 s
  let i1 := fimage7 true S
  let i00 := fimage7 false (S &&& MASK_EVEN7)
  let i01 := fimage7 false (S &&& MASK_ODD7)
  (u1 ≤ NSTATES) && (u00 ≤ NSTATES) && (u01 ≤ NSTATES) &&
  ((i1 &&& labelOf u1) == i1) &&
  ((i00 &&& labelOf u00) == i00) &&
  ((i01 &&& labelOf u01) == i01) &&
  (100 ≤ (wrowOf s &&& 4095))

private def rangeCheck (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => if test (start+n) then rangeCheck test start n else false

private theorem range_sound {test : Nat → Bool} {start n : Nat}
    (pass : rangeCheck test start n=true) {i : Nat} (lower : start ≤ i) (fit : i < start+n) :
    test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold rangeCheck at pass
    split at pass
    · rename_i tested
      by_cases last : i = start+n
      · simpa only [last] using tested
      · exact ih pass (by omega)
    · contradiction

private theorem label_zero_eq : labelOf 0 = FULL7 := by decide +kernel
private theorem label_rej_eq  : labelOf NSTATES = 0 := by decide +kernel
private theorem rej_edges_ok  :
    next1 NSTATES = NSTATES ∧ next00 NSTATES = NSTATES ∧ next01 NSTATES = NSTATES := by
  decide +kernel

private theorem checkInit_ok :
    ∀ q : Fin 256, ((wrowOf 0 >>> (12 * q.val)) &&& 4095) ≤ 2400 := by
  decide +kernel

def checkStateSwar (s : Nat) : Bool :=
  let r   := unpack12to24 (wrowOf s)
  let r1  := unpack12to24 (wrowOf (next1 s))
  let r00 := unpack12to24 (wrowOf (next00 s))
  let r01 := unpack12to24 (wrowOf (next01 s))
  let we  := r &&& MASK_EV48
  let wo  := (r >>> 24) &&& MASK_EV48
  let r1L := spread24to48 (r1 &&& MASK_LO128)
  let r1H := spread24to48 (r1 >>> 3072)
  let s0  := r00 + r01
  let s0L := spread24to48 (s0 &&& MASK_LO128)
  let s0H := spread24to48 (s0 >>> 3072)
  swarLe48 63 53 r1L wo && swarLe48 63 53 r1H wo &&
  swarLe48 63 53 s0L we && swarLe48 63 53 s0H we

private theorem transition_check_0 : rangeCheck checkStateTrans 0 128 = true := by decide +kernel
private theorem transition_check_1 : rangeCheck checkStateTrans 128 128 = true := by decide +kernel
private theorem transition_check_2 : rangeCheck checkStateTrans 256 128 = true := by decide +kernel
private theorem transition_check_3 : rangeCheck checkStateTrans 384 128 = true := by decide +kernel
private theorem transition_check_4 : rangeCheck checkStateTrans 512 128 = true := by decide +kernel
private theorem transition_check_5 : rangeCheck checkStateTrans 640 128 = true := by decide +kernel
private theorem transition_check_6 : rangeCheck checkStateTrans 768 128 = true := by decide +kernel
private theorem transition_check_7 : rangeCheck checkStateTrans 896 128 = true := by decide +kernel
private theorem transition_check_8 : rangeCheck checkStateTrans 1024 128 = true := by decide +kernel
private theorem transition_check_9 : rangeCheck checkStateTrans 1152 128 = true := by decide +kernel
private theorem transition_check_10 : rangeCheck checkStateTrans 1280 128 = true := by decide +kernel
private theorem transition_check_11 : rangeCheck checkStateTrans 1408 128 = true := by decide +kernel
private theorem transition_check_12 : rangeCheck checkStateTrans 1536 128 = true := by decide +kernel
private theorem transition_check_13 : rangeCheck checkStateTrans 1664 128 = true := by decide +kernel
private theorem transition_check_14 : rangeCheck checkStateTrans 1792 128 = true := by decide +kernel
private theorem transition_check_15 : rangeCheck checkStateTrans 1920 128 = true := by decide +kernel
private theorem transition_check_16 : rangeCheck checkStateTrans 2048 128 = true := by decide +kernel
private theorem transition_check_17 : rangeCheck checkStateTrans 2176 128 = true := by decide +kernel
private theorem transition_check_18 : rangeCheck checkStateTrans 2304 128 = true := by decide +kernel
private theorem transition_check_19 : rangeCheck checkStateTrans 2432 128 = true := by decide +kernel
private theorem transition_check_20 : rangeCheck checkStateTrans 2560 128 = true := by decide +kernel
private theorem transition_check_21 : rangeCheck checkStateTrans 2688 128 = true := by decide +kernel
private theorem transition_check_22 : rangeCheck checkStateTrans 2816 128 = true := by decide +kernel
private theorem transition_check_23 : rangeCheck checkStateTrans 2944 128 = true := by decide +kernel
private theorem transition_check_24 : rangeCheck checkStateTrans 3072 128 = true := by decide +kernel
private theorem transition_check_25 : rangeCheck checkStateTrans 3200 128 = true := by decide +kernel
private theorem transition_check_26 : rangeCheck checkStateTrans 3328 128 = true := by decide +kernel
private theorem transition_check_27 : rangeCheck checkStateTrans 3456 128 = true := by decide +kernel
private theorem transition_check_28 : rangeCheck checkStateTrans 3584 128 = true := by decide +kernel
private theorem transition_check_29 : rangeCheck checkStateTrans 3712 56 = true := by decide +kernel

private theorem transition_check_forall (i : Nat) (fit : i < NSTATES) : checkStateTrans i = true := by
  change i < 3768 at fit
  by_cases h0 : i < 128
  · exact range_sound transition_check_0 (by omega) h0
  by_cases h1 : i < 256
  · exact range_sound transition_check_1 (by omega) h1
  by_cases h2 : i < 384
  · exact range_sound transition_check_2 (by omega) h2
  by_cases h3 : i < 512
  · exact range_sound transition_check_3 (by omega) h3
  by_cases h4 : i < 640
  · exact range_sound transition_check_4 (by omega) h4
  by_cases h5 : i < 768
  · exact range_sound transition_check_5 (by omega) h5
  by_cases h6 : i < 896
  · exact range_sound transition_check_6 (by omega) h6
  by_cases h7 : i < 1024
  · exact range_sound transition_check_7 (by omega) h7
  by_cases h8 : i < 1152
  · exact range_sound transition_check_8 (by omega) h8
  by_cases h9 : i < 1280
  · exact range_sound transition_check_9 (by omega) h9
  by_cases h10 : i < 1408
  · exact range_sound transition_check_10 (by omega) h10
  by_cases h11 : i < 1536
  · exact range_sound transition_check_11 (by omega) h11
  by_cases h12 : i < 1664
  · exact range_sound transition_check_12 (by omega) h12
  by_cases h13 : i < 1792
  · exact range_sound transition_check_13 (by omega) h13
  by_cases h14 : i < 1920
  · exact range_sound transition_check_14 (by omega) h14
  by_cases h15 : i < 2048
  · exact range_sound transition_check_15 (by omega) h15
  by_cases h16 : i < 2176
  · exact range_sound transition_check_16 (by omega) h16
  by_cases h17 : i < 2304
  · exact range_sound transition_check_17 (by omega) h17
  by_cases h18 : i < 2432
  · exact range_sound transition_check_18 (by omega) h18
  by_cases h19 : i < 2560
  · exact range_sound transition_check_19 (by omega) h19
  by_cases h20 : i < 2688
  · exact range_sound transition_check_20 (by omega) h20
  by_cases h21 : i < 2816
  · exact range_sound transition_check_21 (by omega) h21
  by_cases h22 : i < 2944
  · exact range_sound transition_check_22 (by omega) h22
  by_cases h23 : i < 3072
  · exact range_sound transition_check_23 (by omega) h23
  by_cases h24 : i < 3200
  · exact range_sound transition_check_24 (by omega) h24
  by_cases h25 : i < 3328
  · exact range_sound transition_check_25 (by omega) h25
  by_cases h26 : i < 3456
  · exact range_sound transition_check_26 (by omega) h26
  by_cases h27 : i < 3584
  · exact range_sound transition_check_27 (by omega) h27
  by_cases h28 : i < 3712
  · exact range_sound transition_check_28 (by omega) h28
  exact range_sound transition_check_29 (by omega) fit

private theorem weight_check_0 : rangeCheck checkStateSwar 0 128 = true := by decide +kernel
private theorem weight_check_1 : rangeCheck checkStateSwar 128 128 = true := by decide +kernel
private theorem weight_check_2 : rangeCheck checkStateSwar 256 128 = true := by decide +kernel
private theorem weight_check_3 : rangeCheck checkStateSwar 384 128 = true := by decide +kernel
private theorem weight_check_4 : rangeCheck checkStateSwar 512 128 = true := by decide +kernel
private theorem weight_check_5 : rangeCheck checkStateSwar 640 128 = true := by decide +kernel
private theorem weight_check_6 : rangeCheck checkStateSwar 768 128 = true := by decide +kernel
private theorem weight_check_7 : rangeCheck checkStateSwar 896 128 = true := by decide +kernel
private theorem weight_check_8 : rangeCheck checkStateSwar 1024 128 = true := by decide +kernel
private theorem weight_check_9 : rangeCheck checkStateSwar 1152 128 = true := by decide +kernel
private theorem weight_check_10 : rangeCheck checkStateSwar 1280 128 = true := by decide +kernel
private theorem weight_check_11 : rangeCheck checkStateSwar 1408 128 = true := by decide +kernel
private theorem weight_check_12 : rangeCheck checkStateSwar 1536 128 = true := by decide +kernel
private theorem weight_check_13 : rangeCheck checkStateSwar 1664 128 = true := by decide +kernel
private theorem weight_check_14 : rangeCheck checkStateSwar 1792 128 = true := by decide +kernel
private theorem weight_check_15 : rangeCheck checkStateSwar 1920 128 = true := by decide +kernel
private theorem weight_check_16 : rangeCheck checkStateSwar 2048 128 = true := by decide +kernel
private theorem weight_check_17 : rangeCheck checkStateSwar 2176 128 = true := by decide +kernel
private theorem weight_check_18 : rangeCheck checkStateSwar 2304 128 = true := by decide +kernel
private theorem weight_check_19 : rangeCheck checkStateSwar 2432 128 = true := by decide +kernel
private theorem weight_check_20 : rangeCheck checkStateSwar 2560 128 = true := by decide +kernel
private theorem weight_check_21 : rangeCheck checkStateSwar 2688 128 = true := by decide +kernel
private theorem weight_check_22 : rangeCheck checkStateSwar 2816 128 = true := by decide +kernel
private theorem weight_check_23 : rangeCheck checkStateSwar 2944 128 = true := by decide +kernel
private theorem weight_check_24 : rangeCheck checkStateSwar 3072 128 = true := by decide +kernel
private theorem weight_check_25 : rangeCheck checkStateSwar 3200 128 = true := by decide +kernel
private theorem weight_check_26 : rangeCheck checkStateSwar 3328 128 = true := by decide +kernel
private theorem weight_check_27 : rangeCheck checkStateSwar 3456 128 = true := by decide +kernel
private theorem weight_check_28 : rangeCheck checkStateSwar 3584 128 = true := by decide +kernel
private theorem weight_check_29 : rangeCheck checkStateSwar 3712 56 = true := by decide +kernel

private theorem weight_check_forall (i : Nat) (fit : i < NSTATES) : checkStateSwar i = true := by
  change i < 3768 at fit
  by_cases h0 : i < 128
  · exact range_sound weight_check_0 (by omega) h0
  by_cases h1 : i < 256
  · exact range_sound weight_check_1 (by omega) h1
  by_cases h2 : i < 384
  · exact range_sound weight_check_2 (by omega) h2
  by_cases h3 : i < 512
  · exact range_sound weight_check_3 (by omega) h3
  by_cases h4 : i < 640
  · exact range_sound weight_check_4 (by omega) h4
  by_cases h5 : i < 768
  · exact range_sound weight_check_5 (by omega) h5
  by_cases h6 : i < 896
  · exact range_sound weight_check_6 (by omega) h6
  by_cases h7 : i < 1024
  · exact range_sound weight_check_7 (by omega) h7
  by_cases h8 : i < 1152
  · exact range_sound weight_check_8 (by omega) h8
  by_cases h9 : i < 1280
  · exact range_sound weight_check_9 (by omega) h9
  by_cases h10 : i < 1408
  · exact range_sound weight_check_10 (by omega) h10
  by_cases h11 : i < 1536
  · exact range_sound weight_check_11 (by omega) h11
  by_cases h12 : i < 1664
  · exact range_sound weight_check_12 (by omega) h12
  by_cases h13 : i < 1792
  · exact range_sound weight_check_13 (by omega) h13
  by_cases h14 : i < 1920
  · exact range_sound weight_check_14 (by omega) h14
  by_cases h15 : i < 2048
  · exact range_sound weight_check_15 (by omega) h15
  by_cases h16 : i < 2176
  · exact range_sound weight_check_16 (by omega) h16
  by_cases h17 : i < 2304
  · exact range_sound weight_check_17 (by omega) h17
  by_cases h18 : i < 2432
  · exact range_sound weight_check_18 (by omega) h18
  by_cases h19 : i < 2560
  · exact range_sound weight_check_19 (by omega) h19
  by_cases h20 : i < 2688
  · exact range_sound weight_check_20 (by omega) h20
  by_cases h21 : i < 2816
  · exact range_sound weight_check_21 (by omega) h21
  by_cases h22 : i < 2944
  · exact range_sound weight_check_22 (by omega) h22
  by_cases h23 : i < 3072
  · exact range_sound weight_check_23 (by omega) h23
  by_cases h24 : i < 3200
  · exact range_sound weight_check_24 (by omega) h24
  by_cases h25 : i < 3328
  · exact range_sound weight_check_25 (by omega) h25
  by_cases h26 : i < 3456
  · exact range_sound weight_check_26 (by omega) h26
  by_cases h27 : i < 3584
  · exact range_sound weight_check_27 (by omega) h27
  by_cases h28 : i < 3712
  · exact range_sound weight_check_28 (by omega) h28
  exact range_sound weight_check_29 (by omega) fit

private theorem weightOf_lt (s q : Nat) : weightOf s q < 4096 :=
  Nat.mod_lt _ (by decide)

private theorem weight_zero_le (q : Nat) (hq : q < 256) : weightOf 0 q ≤ 2400 := by
  have h := checkInit_ok ⟨q, hq⟩
  simpa only [weightOf, Nat.shiftRight_eq_div_pow,
    show ∀ a, a &&& 4095 = a % 2 ^ 12 from fun a => by
      simpa using Nat.and_two_pow_sub_one_eq_mod a 12] using h

private theorem trans_props (s : Nat) (hs : s < NSTATES) :
    next1 s ≤ NSTATES ∧ next00 s ≤ NSTATES ∧ next01 s ≤ NSTATES ∧
    SubMask (fimage7 true (labelOf s)) (labelOf (next1 s)) ∧
    SubMask (fimage7 false (labelOf s &&& MASK_EVEN7)) (labelOf (next00 s)) ∧
    SubMask (fimage7 false (labelOf s &&& MASK_ODD7)) (labelOf (next01 s)) ∧
    100 ≤ weightOf s 0 := by
  have h := transition_check_forall s hs
  unfold checkStateTrans at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hu1, hu00⟩, hu01⟩, h1⟩, h00⟩, h01⟩, hw0⟩
  refine ⟨hu1, hu00, hu01, subMask_of_land_eq h1, subMask_of_land_eq h00, subMask_of_land_eq h01, ?_⟩
  simpa only [weightOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    show ∀ a, a &&& 4095 = a % 2 ^ 12 from fun a => by
      simpa using Nat.and_two_pow_sub_one_eq_mod a 12] using hw0

private theorem weight_step_true (s q : Nat) (hs : s < NSTATES) (hq : q < 256) :
    53 * weightOf (next1 s) q ≤ 63 * weightOf s (2 * (q % 128) + 1) := by
  have h := weight_check_forall s hs
  unfold checkStateSwar at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h1L, h1H⟩, _⟩, _⟩
  let r := unpack12to24 (wrowOf s)
  let r1 := unpack12to24 (wrowOf (next1 s))
  let wo := (r >>> 24) &&& MASK_EV48
  let r1L := spread24to48 (r1 &&& MASK_LO128)
  let r1H := spread24to48 (r1 >>> 3072)
  have hwo : ∀ k, k < 128 → (wo / 2 ^ (48 * k)) % 2 ^ 48 = weightOf s (2 * k + 1) := fun k hk => by
    dsimp [wo, r]; rw [odd48_lane48 _ k hk, unpack12to24_lane24 _ (2 * k + 1) (by omega)]; rfl
  have hr1L : ∀ k, k < 128 → (r1L / 2 ^ (48 * k)) % 2 ^ 48 = weightOf (next1 s) k := fun k hk => by
    dsimp [r1L, r1]; rw [spread24to48_lane48 _ k hk, lo128_lane24 _ k hk, unpack12to24_lane24 _ k (by omega)]; rfl
  have hr1H : ∀ k, k < 128 → (r1H / 2 ^ (48 * k)) % 2 ^ 48 = weightOf (next1 s) (k + 128) := fun k hk => by
    dsimp [r1H, r1]; rw [spread24to48_lane48 _ k hk, hi128_lane24 _ k, unpack12to24_lane24 _ (k + 128) (by omega)]; rfl
  by_cases hql : q < 128
  · have hstep := swarLe48_sound 63 53 r1L wo
      (fun k hk => by rw [hr1L k hk]; have := weightOf_lt (next1 s) k; omega)
      (fun k hk => by rw [hwo k hk]; have := weightOf_lt s (2 * k + 1); omega)
      h1L q hql
    rw [hr1L q hql, hwo q hql] at hstep
    rwa [Nat.mod_eq_of_lt hql]
  · have hq' : q - 128 < 128 := by omega
    have hstep := swarLe48_sound 63 53 r1H wo
      (fun k hk => by rw [hr1H k hk]; have := weightOf_lt (next1 s) (k + 128); omega)
      (fun k hk => by rw [hwo k hk]; have := weightOf_lt s (2 * k + 1); omega)
      h1H (q - 128) hq'
    rw [hr1H (q - 128) hq', hwo (q - 128) hq',
        show q - 128 + 128 = q by omega, show q - 128 = q % 128 by omega] at hstep
    exact hstep

private theorem weight_step_false (s q : Nat) (hs : s < NSTATES) (hq : q < 256) :
    53 * (weightOf (next00 s) q + weightOf (next01 s) q) ≤ 63 * weightOf s (2 * (q % 128)) := by
  have h := weight_check_forall s hs
  unfold checkStateSwar at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨_, h0L⟩, h0H⟩
  let r := unpack12to24 (wrowOf s)
  let r00 := unpack12to24 (wrowOf (next00 s))
  let r01 := unpack12to24 (wrowOf (next01 s))
  let we := r &&& MASK_EV48
  let s0 := r00 + r01
  let s0L := spread24to48 (s0 &&& MASK_LO128)
  let s0H := spread24to48 (s0 >>> 3072)
  have hwe : ∀ k, k < 128 → (we / 2 ^ (48 * k)) % 2 ^ 48 = weightOf s (2 * k) := fun k hk => by
    dsimp [we, r]; rw [ev48_lane48 _ k hk, unpack12to24_lane24 _ (2 * k) (by omega)]; rfl
  have hs0_lane : ∀ t, t < 256 → (s0 / 2 ^ (24 * t)) % 2 ^ 24 = weightOf (next00 s) t + weightOf (next01 s) t := by
    intro t ht
    dsimp [s0]
    rw [add_lane24 256 r00 r01 (fun u hu => by
      dsimp [r00, r01]
      rw [unpack12to24_lane24 _ u hu, unpack12to24_lane24 _ u hu]
      have h1 := weightOf_lt (next00 s) u; have h2 := weightOf_lt (next01 s) u
      change weightOf (next00 s) u + weightOf (next01 s) u < 2 ^ 24
      omega) t ht]
    dsimp [r00, r01]
    rw [unpack12to24_lane24 _ t ht, unpack12to24_lane24 _ t ht]; rfl
  have hs0L : ∀ k, k < 128 → (s0L / 2 ^ (48 * k)) % 2 ^ 48 = weightOf (next00 s) k + weightOf (next01 s) k :=
    fun k hk => by dsimp [s0L]; rw [spread24to48_lane48 _ k hk, lo128_lane24 _ k hk, hs0_lane k (by omega)]
  have hs0H : ∀ k, k < 128 → (s0H / 2 ^ (48 * k)) % 2 ^ 48 = weightOf (next00 s) (k + 128) + weightOf (next01 s) (k + 128) :=
    fun k hk => by dsimp [s0H]; rw [spread24to48_lane48 _ k hk, hi128_lane24 _ k, hs0_lane (k + 128) (by omega)]
  by_cases hql : q < 128
  · have hstep := swarLe48_sound 63 53 s0L we
      (fun k hk => by rw [hs0L k hk]; have := weightOf_lt (next00 s) k; have := weightOf_lt (next01 s) k; omega)
      (fun k hk => by rw [hwe k hk]; have := weightOf_lt s (2 * k); omega)
      h0L q hql
    rw [hs0L q hql, hwe q hql] at hstep
    rwa [Nat.mod_eq_of_lt hql]
  · have hq' : q - 128 < 128 := by omega
    have hstep := swarLe48_sound 63 53 s0H we
      (fun k hk => by rw [hs0H k hk]; have := weightOf_lt (next00 s) (k + 128); have := weightOf_lt (next01 s) (k + 128); omega)
      (fun k hk => by rw [hwe k hk]; have := weightOf_lt s (2 * k); omega)
      h0H (q - 128) hq'
    rw [hs0H (q - 128) hq', hwe (q - 128) hq',
        show q - 128 + 128 = q by omega, show q - 128 = q % 128 by omega] at hstep
    exact hstep

/-! ============================================================================
    PART 6: CANDIDATE GENERATOR, CHANNEL COUNT (`63/53`), AND COMPLETENESS
    ============================================================================ -/

/-- Explicit finite list of masked right-neighbor observations generated from automaton state `s`
for center word `c`. -/
def words : List Bool → Nat → List (List Bool)
  | [], s => if s < NSTATES then [[]] else []
  | true :: cs, s => (words cs (next1 s)).map (true :: ·)
  | false :: cs, s => (words cs (next00 s)).map (false :: ·) ++ (words cs (next01 s)).map (true :: ·)

def queue : List Bool → Nat
  | [] => 0
  | b :: cs => (if b then 1 else 0) + 2 * (queue cs % 128)

private theorem queue_lt (c : List Bool) : queue c < 256 := by
  cases c with
  | nil => decide
  | cons b cs =>
    cases b <;> simp [queue] <;> omega

private theorem words_rej (c : List Bool) : words c NSTATES = [] := by
  induction c with
  | nil => simp [words]
  | cons b cs ih =>
    cases b
    · simp only [words, rej_edges_ok.2.1, rej_edges_ok.2.2, ih, List.map_nil, List.append_nil]
    · simp only [words, rej_edges_ok.1, ih, List.map_nil]

private theorem potential_bound (c : List Bool) :
    ∀ s, s ≤ NSTATES → 100 * (words c s).length * 53 ^ c.length ≤ weightOf s (queue c) * 63 ^ c.length := by
  induction c with
  | nil =>
    intro s hs
    by_cases hlt : s < NSTATES
    · have hw := (trans_props s hlt).2.2.2.2.2.2
      simp only [words, hlt, ↓reduceIte, List.length_singleton, List.length_nil, Nat.pow_zero,
        Nat.mul_one, queue]
      exact hw
    · have heq : s = NSTATES := by omega
      subst heq
      simp [words]
  | cons b cs ih =>
    intro s hs
    by_cases hlt : s < NSTATES
    · have hp := trans_props s hlt
      cases b
      · have ih0 := ih (next00 s) hp.2.1
        have ih1 := ih (next01 s) hp.2.2.1
        have hstep := weight_step_false s (queue cs) hlt (queue_lt cs)
        have hlen : (words (false :: cs) s).length =
            (words cs (next00 s)).length + (words cs (next01 s)).length := by
          simp [words]
        have hq : queue (false :: cs) = 2 * (queue cs % 128) := by simp [queue]
        rw [hlen, hq, List.length_cons, Nat.pow_succ 53, Nat.pow_succ 63]
        calc
          100 * ((words cs (next00 s)).length + (words cs (next01 s)).length) * (53 ^ cs.length * 53)
            = (100 * (words cs (next00 s)).length * 53 ^ cs.length +
               100 * (words cs (next01 s)).length * 53 ^ cs.length) * 53 := by
                rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; ac_rfl
          _ ≤ (weightOf (next00 s) (queue cs) * 63 ^ cs.length +
               weightOf (next01 s) (queue cs) * 63 ^ cs.length) * 53 :=
                Nat.mul_le_mul_right 53 (Nat.add_le_add ih0 ih1)
          _ = (53 * (weightOf (next00 s) (queue cs) + weightOf (next01 s) (queue cs))) * 63 ^ cs.length := by
                rw [← Nat.add_mul]; ac_rfl
          _ ≤ (63 * weightOf s (2 * (queue cs % 128))) * 63 ^ cs.length :=
                Nat.mul_le_mul_right _ hstep
          _ = weightOf s (2 * (queue cs % 128)) * (63 ^ cs.length * 63) := by ac_rfl
      · have ih1 := ih (next1 s) hp.1
        have hstep := weight_step_true s (queue cs) hlt (queue_lt cs)
        have hlen : (words (true :: cs) s).length = (words cs (next1 s)).length := by
          simp [words]
        have hq : queue (true :: cs) = 2 * (queue cs % 128) + 1 := by simp [queue]; omega
        rw [hlen, hq, List.length_cons, Nat.pow_succ 53, Nat.pow_succ 63]
        calc
          100 * (words cs (next1 s)).length * (53 ^ cs.length * 53)
            = (100 * (words cs (next1 s)).length * 53 ^ cs.length) * 53 := by ac_rfl
          _ ≤ (weightOf (next1 s) (queue cs) * 63 ^ cs.length) * 53 :=
                Nat.mul_le_mul_right 53 ih1
          _ = (53 * weightOf (next1 s) (queue cs)) * 63 ^ cs.length := by ac_rfl
          _ ≤ (63 * weightOf s (2 * (queue cs % 128) + 1)) * 63 ^ cs.length :=
                Nat.mul_le_mul_right _ hstep
          _ = weightOf s (2 * (queue cs % 128) + 1) * (63 ^ cs.length * 63) := by ac_rfl
    · have heq : s = NSTATES := by omega
      subst heq
      rw [words_rej]
      simp

/-- `63/53` masked-word count. For every center word `c`, the explicit width-7
candidate list has size at most `24 · (63/53)^|c|`. -/
theorem masked_word_count (c : List Bool) :
    (words c 0).length * 53 ^ c.length ≤ 24 * 63 ^ c.length := by
  have h1 := potential_bound c 0 (by decide)
  have h2 := weight_zero_le (queue c) (queue_lt c)
  have h3 : 100 * ((words c 0).length * 53 ^ c.length) ≤ 100 * (24 * 63 ^ c.length) := by
    calc
      100 * ((words c 0).length * 53 ^ c.length)
        = 100 * (words c 0).length * 53 ^ c.length := (Nat.mul_assoc ..).symm
      _ ≤ weightOf 0 (queue c) * 63 ^ c.length := h1
      _ ≤ 2400 * 63 ^ c.length := Nat.mul_le_mul_right _ h2
      _ = 100 * (24 * 63 ^ c.length) := by rw [← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left h3 (by decide)

/-- Length-`n` temporal segment of a Boolean sequence `f` starting at `t`. -/
def segment (f : Nat → Bool) (t : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => f t :: segment f (t + 1) n

def strip7 (x : Int → Bool) (t : Nat) : Nat :=
  code7 (evol x t 1) (evol x t 2) (evol x t 3) (evol x t 4)
        (evol x t 5) (evol x t 6) (evol x t 7)

private theorem strip7_lt (x : Int → Bool) (t : Nat) : strip7 x t < 128 :=
  code7_lt ..

private theorem strip7_step (x : Int → Bool) (t : Nat) :
    strip7 x (t + 1) = nextStrip7 (evol x t 0) (strip7 x t) (evol x t 8) := by
  unfold strip7
  rw [nextStrip7_code7]
  rfl

private theorem observations_mem_aux (x : Int → Bool) :
    ∀ (n t s : Nat), s < NSTATES → (labelOf s).testBit (strip7 x t) = true →
      segment (fun k => evol x k 0 || evol x k 1) t n ∈
        words (segment (fun k => evol x k 0) t n) s
  | 0, _, s, hs, _ => by simp [segment, words, hs]
  | n + 1, t, s, hs, hmem => by
    have hp := trans_props s hs
    have hlt := strip7_lt x t
    have hobs : (evol x t 0 || decide (strip7 x t % 2 = 1)) = (evol x t 0 || evol x t 1) := by
      unfold strip7; rw [code7_mod_two]
    cases hc : evol x t 0
    · cases h1 : evol x t 1
      · have hfilt : (labelOf s &&& MASK_EVEN7).testBit (strip7 x t) = true := by
          have := obsFilter7_mem false false (labelOf s) (strip7 x t) hlt hmem (by rw [← hc, hobs, hc, h1]; rfl)
          simpa [obsFilter7] using this
        have hf : (fimage7 false (labelOf s &&& MASK_EVEN7)).testBit (strip7 x (t + 1)) = true := by
          rw [strip7_step, hc]
          exact fimage7_sound false (labelOf s &&& MASK_EVEN7) (strip7 x t) hlt hfilt (evol x t 8)
        have hnext : (labelOf (next00 s)).testBit (strip7 x (t + 1)) = true := hp.2.2.2.2.1 _ hf
        have hlt' : next00 s < NSTATES :=
          Nat.lt_of_le_of_ne hp.2.1 (fun heq => by rw [heq, label_rej_eq, Nat.zero_testBit] at hnext; cases hnext)
        have ih := observations_mem_aux x n (t + 1) (next00 s) hlt' hnext
        simp only [segment, hc, h1, Bool.false_or, words, List.mem_append, List.mem_map]
        exact Or.inl ⟨_, ih, rfl⟩
      · have hfilt : (labelOf s &&& MASK_ODD7).testBit (strip7 x t) = true := by
          have := obsFilter7_mem false true (labelOf s) (strip7 x t) hlt hmem (by rw [← hc, hobs, hc, h1]; rfl)
          simpa [obsFilter7] using this
        have hf : (fimage7 false (labelOf s &&& MASK_ODD7)).testBit (strip7 x (t + 1)) = true := by
          rw [strip7_step, hc]
          exact fimage7_sound false (labelOf s &&& MASK_ODD7) (strip7 x t) hlt hfilt (evol x t 8)
        have hnext : (labelOf (next01 s)).testBit (strip7 x (t + 1)) = true := hp.2.2.2.2.2.1 _ hf
        have hlt' : next01 s < NSTATES :=
          Nat.lt_of_le_of_ne hp.2.2.1 (fun heq => by rw [heq, label_rej_eq, Nat.zero_testBit] at hnext; cases hnext)
        have ih := observations_mem_aux x n (t + 1) (next01 s) hlt' hnext
        simp only [segment, hc, h1, Bool.false_or, words, List.mem_append, List.mem_map]
        exact Or.inr ⟨_, ih, rfl⟩
    · have hf : (fimage7 true (labelOf s)).testBit (strip7 x (t + 1)) = true := by
        rw [strip7_step, hc]
        exact fimage7_sound true (labelOf s) (strip7 x t) hlt hmem (evol x t 8)
      have hnext : (labelOf (next1 s)).testBit (strip7 x (t + 1)) = true := hp.2.2.2.1 _ hf
      have hlt' : next1 s < NSTATES :=
        Nat.lt_of_le_of_ne hp.1 (fun heq => by rw [heq, label_rej_eq, Nat.zero_testBit] at hnext; cases hnext)
      have ih := observations_mem_aux x n (t + 1) (next1 s) hlt' hnext
      simp only [segment, hc, Bool.true_or, words, List.mem_map]
      exact ⟨_, ih, rfl⟩

/-- **Headline 2 (Universal Observation Containment):** Every Rule 30 evolution `x` at every age `t`
produces a masked right-neighbor word contained in `words (center_seg) 0`. -/
theorem observations_mem (x : Int → Bool) (t n : Nat) :
    segment (fun k => evol x k 0 || evol x k 1) t n ∈
      words (segment (fun k => evol x k 0) t n) 0 := by
  apply observations_mem_aux x n t 0 (by decide)
  rw [label_zero_eq]
  unfold FULL7
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (strip7_lt x t)

/-- Universal `63/53` channel bound. All Rule 30 histories sharing one
temporal center word `c` lie in one finite candidate list of size `≤ 24 · (63/53)^|c|`. -/
theorem genuine_channel_bound (c : List Bool) :
    ∃ candidates : List (List Bool),
      candidates.length * 53 ^ c.length ≤ 24 * 63 ^ c.length ∧
      ∀ (x : Int → Bool) (t : Nat),
        segment (fun k => evol x k 0) t c.length = c →
        segment (fun k => evol x k 0 || evol x k 1) t c.length ∈ candidates := by
  refine ⟨words c 0, masked_word_count c, fun x t hc => ?_⟩
  simpa [hc] using observations_mem x t c.length

private theorem segment_eq_catalog (f : Nat → Bool) (t n : Nat) :
    segment f t n = Rule30Certificates.HorizontalDiversity.segment f t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [segment,Rule30Certificates.HorizontalDiversity.segment,ih]

theorem candidate_cover : Rule30HorizontalDiversity.Covers (fun c => words c 0) := by
  intro x t n
  rw [← segment_eq_catalog,← segment_eq_catalog]
  exact observations_mem x t n

private theorem candidate_length (c : List Bool) :
    (words c 0).length ≤ 24*63^c.length/53^c.length :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (masked_word_count c)

theorem horizontal_count : Rule30TerminalHearing.HorizontalCap 24 63 53 := by
  intro T P hp per w
  exact Rule30HorizontalDiversity.horizontal_count_of_channel (budget := fun n => 24*63^n/53^n) _ candidate_length candidate_cover hp per w

theorem one_in_eight (h : Rule30TerminalHearing.PairDensity 1 8) : Rule30Prize.Problem1 :=
  Rule30TerminalHearing.problem1_of_hearing_and_pairs
    (K := 24) (p := 63) (q := 53) (by decide) (by decide)
    horizontal_count (by decide) h

end Ruliology.CellularAutomata.Rule30SevenCellChannel
