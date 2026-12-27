module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30Certificates.FlipReachCube

/-!
# Row-concatenation and five-zone seam engine for `Rule30AllEightBitsNecessity`

Reusable pure-`Nat` row infrastructure, bitwise certificate packing, and unified five-zone periodic
seam engine supporting `Rule30AllEightBitsNecessity`.

* Row transition layer: `tripleOf` encodes a three-cell neighborhood as a natural number in `0..7`;
  `r30Bit` matches `Rule30Jen.rule` (`r30Bit_tripleOf`); `ValidStep b w prev nxt` checks agreement
  with Rule 30 at all triples other than `b`; `concatRow_validStep` and `concatRow_weight` lift
  disjointly separated sub-evolutions across arbitrary gaps.
* Bitmask verification: `checkStepBits5` and `checkStepBits7` verify `ValidStep` on packed integer
  rows in one bitwise word operation per row (`validStep_of_checkStepBits5`,
  `validStep_of_checkStepBits7`); `packZone` and `packTwoZone` pack `ZoneSpec` rows into integers
  for fast kernel verification; `popcountBits` computes exact bit weights.
* Five-zone seam engine: `ZoneSpec`, `evalZone`, and `evalTwoZone` represent rows with fixed left,
  middle, and right boundary words separated by period-3 bulk strips. `zone_step_sound` lifts a
  single small-width `ValidStep` certificate to all congruent widths with buffers at least 6,
  `concat_twoZone_eq_zone` lifts healed-row concatenation across scales, and `fiveZone_spec`
  proves the all-`k` recursive witness validity and exact cone-weight formula from finite kernel
  checks.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.AllEightBitsSeam

open Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary renaming total → sumNat

open Ruliology.CellularAutomata

def tripleOf (l c r : Bool) : Nat :=
  (if l then 4 else 0) + (if c then 2 else 0) + (if r then 1 else 0)

def r30Bit (tr : Nat) : Bool := ((30 >>> tr) &&& 1) == 1

def ecaBit (rule tr : Nat) : Bool := ((rule >>> tr) &&& 1) == 1

def rowAt (w : Nat) (r : Nat → Bool) (j : Nat) : Bool :=
  if j < w then r j else false

def tripleAt (w : Nat) (r : Nat → Bool) (j : Nat) : Nat :=
  tripleOf (if 2 ≤ j then rowAt w r (j - 2) else false)
           (if 1 ≤ j then rowAt w r (j - 1) else false)
           (rowAt w r j)

def ValidStep (b w : Nat) (prev nxt : Nat → Bool) : Prop :=
  ∀ j < w + 2, tripleAt w prev j ≠ b → nxt j = r30Bit (tripleAt w prev j)

def rowWeight (w : Nat) (r : Nat → Bool) : Nat :=
  sumNat w (fun j => (r j).toNat)

def stepECA (rule w : Nat) (r : Nat → Bool) (j : Nat) : Bool :=
  ecaBit rule (tripleAt w r j)

def iterECA (rule : Nat) : Nat → Nat → Bool
  | 0, j => j == 0
  | t + 1, j => stepECA rule (2 * t + 1) (iterECA rule t) j

def concatRow (wL gap : Nat) (rL rR : Nat → Bool) (j : Nat) : Bool :=
  if j < wL then rL j
  else if j < wL + gap then false
  else rR (j - (wL + gap))

abbrev allBelow (m : Nat) (P : Nat → Bool) : Bool := Rule30StripCertificates.allBelow P m

def checkStepBits7 (w p q : Nat) : Bool :=
  let mask := (1 <<< (w + 2)) - 1
  let p1 := p <<< 1
  let p2 := p <<< 2
  let r30 := p2 ^^^ (p1 ||| p)
  let m7 := p2 &&& p1 &&& p
  decide (p < 2 ^ w) && (((q ^^^ r30) &&& (mask ^^^ m7)) == 0)

def checkStepBits5 (w p q : Nat) : Bool :=
  let mask := (1 <<< (w + 2)) - 1
  let p1 := p <<< 1
  let p2 := p <<< 2
  let r30 := p2 ^^^ (p1 ||| p)
  let m5 := p2 &&& (mask ^^^ (p1 &&& mask)) &&& p
  decide (p < 2 ^ w) && (((q ^^^ r30) &&& (mask ^^^ m5)) == 0)

def checkStepBits (b w p q : Nat) : Bool :=
  if b == 5 then checkStepBits5 w p q else checkStepBits7 w p q

def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => (x &&& 1) + popcountBits w (x >>> 1)

structure ZoneSpec where
  L : Nat
  M : Nat
  R : Nat
  lBits : Nat
  mBits : Nat
  rBits : Nat
  bL0 : Bool
  bL1 : Bool
  bL2 : Bool
  bR0 : Bool
  bR1 : Bool
  bR2 : Bool

def bulkAt (b0 b1 b2 : Bool) (j : Nat) : Bool :=
  match j % 3 with
  | 0 => b0
  | 1 => b1
  | _ => b2

def evalZone (z : ZoneSpec) (w ms j : Nat) : Bool :=
  if j < z.L then z.lBits.testBit j
  else if j < ms then bulkAt z.bL0 z.bL1 z.bL2 j
  else if j < ms + z.M then z.mBits.testBit (j - ms)
  else if j < w - z.R then bulkAt z.bR0 z.bR1 z.bR2 j
  else if j < w then z.rBits.testBit (w - 1 - j)
  else false

def evalTwoZone (z : ZoneSpec) (w j : Nat) : Bool :=
  if j < z.L then z.lBits.testBit j
  else if j < w - z.R then bulkAt z.bL0 z.bL1 z.bL2 j
  else if j < w then z.rBits.testBit (w - 1 - j)
  else false

def glueBits (w1 a b : Nat) : Nat :=
  (a &&& ((1 <<< w1) - 1)) ||| (b <<< w1)

def revBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x.testBit n then 1 else 0) ||| (revBits n x <<< 1)

def bulkBits (b0 b1 b2 : Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => (if bulkAt b0 b1 b2 start then 1 else 0) ||| (bulkBits b0 b1 b2 (start + 1) len <<< 1)

def packTwoZone (z : ZoneSpec) (w : Nat) : Nat :=
  glueBits z.L z.lBits
    (glueBits (w - z.R - z.L) (bulkBits z.bL0 z.bL1 z.bL2 z.L (w - z.R - z.L))
      (revBits z.R z.rBits))

def packZone (z : ZoneSpec) (w ms : Nat) : Nat :=
  glueBits z.L z.lBits
    (glueBits (ms - z.L) (bulkBits z.bL0 z.bL1 z.bL2 z.L (ms - z.L))
      (glueBits z.M z.mBits
        (glueBits (w - z.R - (ms + z.M)) (bulkBits z.bR0 z.bR1 z.bR2 (ms + z.M) (w - z.R - (ms + z.M)))
          (revBits z.R z.rBits))))

def checkStepLoop (b w : Nat) (prev nxt : Nat → Bool) : Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _ => true
  | rem + 1, j, l, c =>
    let r := if j < w then prev j else false
    let tr := tripleOf l c r
    (if tr == b then true else nxt j == r30Bit tr) && checkStepLoop b w prev nxt rem (j + 1) c r

def checkValidStep (b w : Nat) (prev nxt : Nat → Bool) : Bool :=
  checkStepLoop b w prev nxt (w + 2) 0 false false

def zoneConstWt (z : ZoneSpec) : Nat :=
  popcountBits z.L z.lBits + popcountBits z.M z.mBits + popcountBits z.R z.rBits

def zoneBulkLWt (z : ZoneSpec) : Nat := z.bL0.toNat + z.bL1.toNat + z.bL2.toNat

def zoneBulkRWt (z : ZoneSpec) : Nat := z.bR0.toNat + z.bR1.toNat + z.bR2.toNat

def zoneWeightFast (z : ZoneSpec) (w ms : Nat) : Nat :=
  zoneConstWt z +
  ((ms - z.L) / 3) * zoneBulkLWt z +
  sumNat ((ms - z.L) % 3) (fun i => (bulkAt z.bL0 z.bL1 z.bL2 (z.L + i)).toNat) +
  ((w - z.R - (ms + z.M)) / 3) * zoneBulkRWt z +
  sumNat ((w - z.R - (ms + z.M)) % 3) (fun i => (bulkAt z.bR0 z.bR1 z.bR2 (ms + z.M + i)).toNat)

def twoZoneWeightFast (z : ZoneSpec) (w : Nat) : Nat :=
  popcountBits z.L z.lBits +
  ((w - z.R - z.L) / 3) * zoneBulkLWt z +
  sumNat ((w - z.R - z.L) % 3) (fun i => (bulkAt z.bL0 z.bL1 z.bL2 (z.L + i)).toNat) +
  popcountBits z.R z.rBits

def isHealedZone (z : ZoneSpec) (msMod : Nat) : Bool :=
  (z.bL0 == z.bR0) && (z.bL1 == z.bR1) && (z.bL2 == z.bR2) &&
  allBelow z.M fun u => z.mBits.testBit u == bulkAt z.bL0 z.bL1 z.bL2 (msMod + u)

def checkConcatBits (zL zR z0 : ZoneSpec) (wL0 gap wR0 ms0 : Nat) : Bool :=
  glueBits (wL0 + gap) (packTwoZone zL wL0) (packTwoZone zR wR0) ==
    packZone z0 (wL0 + gap + wR0) ms0

def fiveZoneT (C k : Nat) : Nat := C * 2 ^ k - 12

theorem fiveZone_term_bounds (C shift t : Nat) (hC : 24 ≤ C) (hshift : shift ≤ 4)
    (ht : ¬ t ≤ 2 * C - 12) :
    let k := Nat.log2 ((t + 11) / C)
    let Tk := fiveZoneT C k
    shift + (t - Tk) < t ∧ t - Tk < t := by
  dsimp only
  have hCpos : 0 < C := Nat.lt_of_lt_of_le (by decide : 0 < 24) hC
  have hge2 : 2 ≤ (t + 11) / C := (Nat.le_div_iff_mul_le hCpos).mpr (by omega)
  have hpos : (t + 11) / C ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hge2)
  have hk1 : 1 ≤ Nat.log2 ((t + 11) / C) := (Nat.le_log2 hpos).mpr hge2
  have h2k : 2 ≤ 2 ^ Nat.log2 ((t + 11) / C) :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hk1)
  have hle : 2 ^ Nat.log2 ((t + 11) / C) ≤ (t + 11) / C := (Nat.le_log2 hpos).mp (Nat.le_refl _)
  have hmul : C * 2 ^ Nat.log2 ((t + 11) / C) ≤ t + 11 :=
    Nat.le_trans (Nat.mul_le_mul_left C hle) (Nat.mul_div_le (t + 11) C)
  have hC2 : 2 * C ≤ C * 2 ^ Nat.log2 ((t + 11) / C) := by
    rw [Nat.mul_comm 2 C]; exact Nat.mul_le_mul_left C h2k
  unfold fiveZoneT
  omega

def fiveZoneRow (C shift msOff : Nat) (base : Nat → Nat) (zone : Nat → ZoneSpec)
    (hC : 24 ≤ C) (hshift : shift ≤ 4) (t : Nat) : Nat → Bool :=
  if ht : t ≤ 2 * C - 12 then fun j => (base t).testBit j
  else
    let k := Nat.log2 ((t + 11) / C)
    let Tk := fiveZoneT C k
    if _hconc : t ≤ 2 * Tk - 5 then
      let s := t - Tk
      have hterm := fiveZone_term_bounds C shift t hC hshift ht
      have _ : shift + s < t := hterm.1
      have _ : s < t := hterm.2
      concatRow (2 * (shift + s) + 1) (2 * Tk - 2 * shift - 1 - 2 * s)
        (fiveZoneRow C shift msOff base zone hC hshift (shift + s))
        (fiveZoneRow C shift msOff base zone hC hshift s)
    else
      evalZone (zone (t - (2 * Tk - 5))) (2 * t + 1) (2 * Tk - msOff)
termination_by t

structure FiveZoneCert where
  b : Nat
  C : Nat
  shift : Nat
  msOff : Nat
  L : Nat
  M : Nat
  R : Nat
  w0 : Nat
  ms0 : Nat
  msMod : Nat
  base : Nat → Nat
  zone : Nat → ZoneSpec
  wBase16 : Nat
  wSlope16 : Nat
  wTail4Base : Nat
  wTail4Slope : Nat
  wTailRBase : Nat
  wTailRSlope : Nat
  sumShift : Nat
  sumT0 : Nat
  sumT1 : Nat
  A : Nat
  B : Nat
  D : Nat

structure FiveZoneArith (c : FiveZoneCert) : Prop where
  hC3 : c.C % 3 = 0
  hshift1 : 1 ≤ c.shift
  hshift4 : c.shift ≤ 4
  hshiftL : 2 * c.shift + 1 ≤ c.L
  hR1 : 1 ≤ c.R
  hbuf0L : c.L + 6 ≤ c.ms0
  hbuf0R : c.ms0 + c.M + 6 ≤ c.w0 - c.R
  hRw0 : c.R ≤ c.w0
  hbuf1L : c.L + 6 ≤ 2 * (2 * c.C - 12) - c.msOff
  hbuf1R : 2 * (2 * c.C - 12) - c.msOff + c.M + 6 ≤ 4 * (2 * c.C - 12) - 9 - c.R
  hseamA : c.L + 3 ≤ 2 * (2 * c.C - 12) - 9 + 2 * c.shift - c.R
  hseamB : 2 * (2 * c.C - 12) - 9 + 2 * c.shift - c.R ≤ 2 * (2 * c.C - 12) - c.msOff
  hseamC : 2 * (2 * c.C - 12) - c.msOff ≤ 2 * (2 * c.C - 12) - 9 + 2 * c.shift
  hseamF : 2 * (2 * c.C - 12) + c.L ≤ 2 * (2 * c.C - 12) - c.msOff + c.M
  hLR : c.L + c.R ≤ 2 * (2 * c.C - 12) - 9
  hmodMs : (2 * (2 * c.C - 12) - c.msOff) % 3 = c.ms0 % 3
  hmodW : (4 * (2 * c.C - 12) - 9) % 3 = c.w0 % 3
  hmodHeal : (2 * (2 * c.C - 12) - c.msOff) % 3 = c.msMod % 3
  hBA : 2 * c.B ≤ 3 * c.A
  hT0 : 2 * c.sumT0 + c.B = c.A + c.D
  hT1 : 2 * c.sumT1 = 3 * c.A - 2 * c.B + c.D
  hSlope : c.B + 2 * c.wTail4Slope + 2 * c.wTailRSlope = 2 * c.wSlope16
  hConst : 2 * (c.sumShift + (2 * c.wSlope16 - c.wBase16)) =
           2 * c.D + 2 * (2 * c.wTail4Slope - c.wTail4Base) + 2 * (2 * c.wTailRSlope - c.wTailRBase)
  hB16 : c.wBase16 ≤ 2 * c.wSlope16
  hT4 : c.wTail4Base ≤ 2 * c.wTail4Slope
  hTR : c.wTailRBase ≤ 2 * c.wTailRSlope

/-! ### Row, bitmask, and five-zone seam theorems -/

theorem r30Bit_tripleOf (l c r : Bool) :
    r30Bit (tripleOf l c r) = Rule30Jen.rule l c r := by
  cases l <;> cases c <;> cases r <;> rfl

theorem tripleOf_lt8 (l c r : Bool) : tripleOf l c r < 8 := by
  cases l <;> cases c <;> cases r <;> decide

theorem sumNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_add (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumNat]
  | succ k ih =>
    rw [← Nat.add_assoc, sumNat, ih, sumNat, Nat.add_assoc]

theorem sumNat_add_fn (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat, ih]
    rw [Nat.add_assoc, Nat.add_left_comm (sumNat k g), ← Nat.add_assoc]

theorem sumNat_zero (n : Nat) (f : Nat → Nat) (h : ∀ i < n, f i = 0) :
    sumNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp only [sumNat, Nat.zero_mul]
  | succ k ih => simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_mul_left (d n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => d * f i) = d * sumNat n f := by
  induction n with
  | zero => simp only [sumNat, Nat.mul_zero]
  | succ k ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mono_len (a b : Nat) (h : a ≤ b) (f : Nat → Nat) :
    sumNat a f ≤ sumNat b f := by
  rw [← Nat.add_sub_of_le h, sumNat_add]
  exact Nat.le_add_right _ _

theorem sumNat_period3 (q : Nat) (f : Nat → Nat) (hp : ∀ i, f (i + 3) = f i) :
    sumNat (3 * q) f = q * (f 0 + f 1 + f 2) := by
  have hshift : ∀ k r, f (3 * k + r) = f r := by
    intro k r
    induction k with
    | zero => simp only [Nat.mul_zero, Nat.zero_add]
    | succ m ihm =>
      rw [Nat.mul_succ, Nat.add_right_comm, hp, ihm]
  induction q with
  | zero => simp only [Nat.zero_mul, sumNat]
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 from Nat.mul_succ 3 k, sumNat_add, ih]
    simp only [sumNat, Nat.zero_add, hshift k 0, hshift k 1, hshift k 2]
    rw [Nat.succ_mul]

theorem sumNat_rev (n : Nat) (f : Nat → Nat) :
    sumNat n (fun j => f (n - 1 - j)) = sumNat n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : sumNat (k + 1) (fun j => f (k - j)) =
              f k + sumNat k (fun j => f (k - 1 - j)) := by
      rw [Nat.add_comm k 1, sumNat_add]
      simp only [sumNat, Nat.zero_add, Nat.sub_zero]
      congr 1
      exact sumNat_congr k _ _ (fun i _ => by rw [Nat.add_comm 1 i, Nat.sub_add_eq, Nat.sub_right_comm])
    have h0 : sumNat (k + 1) (fun j => f (k + 1 - 1 - j)) = sumNat (k + 1) (fun j => f (k - j)) :=
      sumNat_congr (k + 1) _ _ (fun _ _ => by rw [Nat.add_sub_cancel])
    rw [h0, h1, ih, sumNat, Nat.add_comm]

theorem log2_pow2_add (k s : Nat) (hs : s < 2 ^ k) : Nat.log2 (2 ^ k + s) = k := by
  have h1 : 2 ^ k ≤ 2 ^ k + s := Nat.le_add_right _ _
  have h2 : 2 ^ k + s < 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left hs _
  have hpos : 2 ^ k + s ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h1)
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hpos).mpr h2)) ((Nat.le_log2 hpos).mpr h1)

theorem popcountBits_eq_sumNat (w : Nat) :
    ∀ x, popcountBits w x = sumNat w (fun j => (x.testBit j).toNat) := by
  induction w with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    rw [popcountBits, ih (x >>> 1)]
    have hsp : sumNat (k + 1) (fun j => (x.testBit j).toNat) =
               (x.testBit 0).toNat + sumNat k (fun i => (x.testBit (1 + i)).toNat) := by
      rw [Nat.add_comm k 1, sumNat_add]
      simp only [sumNat, Nat.zero_add]
    rw [hsp]
    have h0 : (x &&& 1) = (x.testBit 0).toNat := by
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
      generalize x % 2 = r at hlt
      match r, hlt with | 0, _ | 1, _ => rfl
    rw [h0]
    congr 1
    exact sumNat_congr k _ _ (fun i _ => by rw [Nat.testBit_shiftRight, Nat.add_comm 1 i])

theorem rowWeight_testBit_eq_popcountBits (w x : Nat) :
    rowWeight w (fun j => x.testBit j) = popcountBits w x :=
  (popcountBits_eq_sumNat w x).symm

theorem tripleAt_lt8 (w : Nat) (r : Nat → Bool) (j : Nat) : tripleAt w r j < 8 :=
  tripleOf_lt8 _ _ _

theorem tripleAt_congr (w : Nat) (r1 r2 : Nat → Bool) (h : ∀ j < w, r1 j = r2 j) (j : Nat) :
    tripleAt w r1 j = tripleAt w r2 j := by
  unfold tripleAt rowAt
  congr 1
  · by_cases h2 : 2 ≤ j
    · by_cases hlt : j - 2 < w
      · simp only [h2, hlt, ↓reduceIte, h (j - 2) hlt]
      · simp only [h2, hlt, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
  · by_cases h1 : 1 ≤ j
    · by_cases hlt : j - 1 < w
      · simp only [h1, hlt, ↓reduceIte, h (j - 1) hlt]
      · simp only [h1, hlt, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  · by_cases hlt : j < w
    · simp only [hlt, ↓reduceIte, h j hlt]
    · simp only [hlt, ↓reduceIte]

theorem validStep_congr (b w : Nat) (p1 p2 n1 n2 : Nat → Bool)
    (hp : ∀ j < w, p1 j = p2 j) (hn : ∀ j < w + 2, n1 j = n2 j)
    (hv : ValidStep b w p1 n1) : ValidStep b w p2 n2 := by
  intro j hj hne
  rw [← tripleAt_congr w p1 p2 hp j] at hne ⊢
  rw [← hn j hj]
  exact hv j hj hne

theorem validStep_of_eca (b rule w : Nat) (r : Nat → Bool)
    (hagree : ∀ tr < 8, tr ≠ b → ecaBit rule tr = r30Bit tr) :
    ValidStep b w r (stepECA rule w r) := by
  intro j _ hne
  exact hagree _ (tripleAt_lt8 w r j) hne

private theorem rowAt_concat_left (wL gap wR : Nat) (pL pR : Nat → Bool) (i : Nat) (hi : i < wL + gap + 2) :
    rowAt (wL + gap + 2 + wR) (concatRow wL (gap + 2) pL pR) i = rowAt wL pL i := by
  unfold rowAt concatRow
  have h1 : i < wL + gap + 2 + wR := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  have h2 : i < wL + (gap + 2) := by rw [← Nat.add_assoc]; exact hi
  by_cases hL : i < wL
  · simp only [h1, hL, ↓reduceIte]
  · simp only [h1, hL, h2, ↓reduceIte]

private theorem rowAt_concat_right (wL gap wR : Nat) (pL pR : Nat → Bool) (i : Nat) (hi : wL + 2 + gap ≤ i) :
    rowAt (wL + gap + 2 + wR) (concatRow wL (gap + 2) pL pR) i = rowAt wR pR (i - (wL + 2 + gap)) := by
  unfold rowAt concatRow
  have hcomm : wL + (gap + 2) = wL + 2 + gap := by rw [Nat.add_comm gap 2, Nat.add_assoc]
  have hcomm2 : wL + gap + 2 = wL + 2 + gap := by rw [Nat.add_assoc, Nat.add_comm gap 2, ← Nat.add_assoc]
  have nL : ¬ i < wL := Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right wL 2) (Nat.le_add_right _ gap)) hi)
  have nM : ¬ i < wL + 2 + gap := Nat.not_lt.mpr hi
  rw [hcomm, hcomm2]
  by_cases hR : i - (wL + 2 + gap) < wR
  · have htot : i < wL + 2 + gap + wR := by
      have := Nat.add_lt_add_left hR (wL + 2 + gap)
      rwa [Nat.add_sub_of_le hi] at this
    simp only [htot, nL, nM, hR, ↓reduceIte]
  · have htot : ¬ i < wL + 2 + gap + wR := fun h => hR (Nat.sub_lt_left_of_lt_add hi h)
    simp only [htot, hR, ↓reduceIte]

theorem concatRow_tripleAt_left (wL gap wR : Nat) (pL pR : Nat → Bool) (j : Nat) (hjL : j < wL + 2) :
    tripleAt (wL + gap + 2 + wR) (concatRow wL (gap + 2) pL pR) j = tripleAt wL pL j := by
  have hjM : j < wL + gap + 2 := by
    have : wL + 2 ≤ wL + gap + 2 := by rw [Nat.add_assoc, Nat.add_comm gap 2, ← Nat.add_assoc]; exact Nat.le_add_right _ _
    exact Nat.lt_of_lt_of_le hjL this
  unfold tripleAt
  rw [rowAt_concat_left wL gap wR pL pR j hjM]
  congr 1
  · by_cases h2 : 2 ≤ j
    · simp only [h2, ↓reduceIte, rowAt_concat_left wL gap wR pL pR (j - 2) (Nat.lt_of_le_of_lt (Nat.sub_le j 2) hjM)]
    · simp only [h2, ↓reduceIte]
  · by_cases h1 : 1 ≤ j
    · simp only [h1, ↓reduceIte, rowAt_concat_left wL gap wR pL pR (j - 1) (Nat.lt_of_le_of_lt (Nat.sub_le j 1) hjM)]
    · simp only [h1, ↓reduceIte]

theorem concatRow_tripleAt_mid (wL gap wR : Nat) (pL pR : Nat → Bool) (j : Nat)
    (hj1 : ¬ (j < wL + 2)) (hj2 : j < wL + 2 + gap) :
    tripleAt (wL + gap + 2 + wR) (concatRow wL (gap + 2) pL pR) j = 0 := by
  have hge : wL + 2 ≤ j := Nat.le_of_not_lt hj1
  have hjM : j < wL + gap + 2 := by rw [Nat.add_assoc, Nat.add_comm gap 2, ← Nat.add_assoc]; exact hj2
  have h2 : 2 ≤ j := Nat.le_trans (Nat.le_add_left 2 wL) hge
  have h1 : 1 ≤ j := Nat.le_trans (by decide : 1 ≤ 2) h2
  have n2 : ¬ j - 2 < wL := Nat.not_lt.mpr (Nat.le_sub_of_add_le hge)
  have n1 : ¬ j - 1 < wL := Nat.not_lt.mpr (Nat.le_trans (Nat.le_sub_of_add_le hge) (Nat.sub_le_sub_left (by decide : 1 ≤ 2) j))
  have n0 : ¬ j < wL := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right wL 2) hge)
  unfold tripleAt
  simp only [h2, h1, ↓reduceIte]
  rw [rowAt_concat_left wL gap wR pL pR (j - 2) (Nat.lt_of_le_of_lt (Nat.sub_le j 2) hjM),
      rowAt_concat_left wL gap wR pL pR (j - 1) (Nat.lt_of_le_of_lt (Nat.sub_le j 1) hjM),
      rowAt_concat_left wL gap wR pL pR j hjM]
  unfold rowAt
  simp only [n2, n1, n0, ↓reduceIte]
  rfl

theorem concatRow_tripleAt_right (wL gap wR : Nat) (pL pR : Nat → Bool) (j : Nat)
    (hj : ¬ (j < wL + 2 + gap)) :
    tripleAt (wL + gap + 2 + wR) (concatRow wL (gap + 2) pL pR) j =
      tripleAt wR pR (j - (wL + 2 + gap)) := by
  have hge : wL + 2 + gap ≤ j := Nat.le_of_not_lt hj
  have h2 : 2 ≤ j := Nat.le_trans (Nat.le_trans (Nat.le_add_left 2 wL) (Nat.le_add_right _ gap)) hge
  have h1 : 1 ≤ j := Nat.le_trans (by decide : 1 ≤ 2) h2
  unfold tripleAt
  simp only [h2, h1, ↓reduceIte, rowAt_concat_right wL gap wR pL pR j hge]
  congr 1
  · by_cases hu2 : 2 ≤ j - (wL + 2 + gap)
    · have hge2 : wL + 2 + gap ≤ j - 2 := by
        have := Nat.add_le_add_left hu2 (wL + 2 + gap)
        rw [Nat.add_sub_of_le hge] at this
        exact Nat.le_sub_of_add_le this
      have hsub : j - 2 - (wL + 2 + gap) = j - (wL + 2 + gap) - 2 := Nat.sub_right_comm j 2 _
      simp only [hu2, ↓reduceIte, rowAt_concat_right wL gap wR pL pR (j - 2) hge2, hsub]
    · have hlt2 : j - 2 < wL + gap + 2 := by
        have hlt : j - (wL + 2 + gap) < 2 := Nat.lt_of_not_ge hu2
        have hjlt : j < wL + 2 + gap + 2 := by
          have := Nat.add_lt_add_left hlt (wL + 2 + gap)
          rwa [Nat.add_sub_of_le hge] at this
        have hsub : j - 2 < wL + 2 + gap := Nat.sub_lt_left_of_lt_add h2 (by rw [Nat.add_comm]; exact hjlt)
        rwa [Nat.add_assoc, Nat.add_comm gap 2, ← Nat.add_assoc]
      have nL : ¬ j - 2 < wL := Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_add_right (wL + 2) gap) hge))
      simp only [hu2, ↓reduceIte]
      rw [rowAt_concat_left wL gap wR pL pR (j - 2) hlt2]
      unfold rowAt; simp only [nL, ↓reduceIte]
  · by_cases hu1 : 1 ≤ j - (wL + 2 + gap)
    · have hge1 : wL + 2 + gap ≤ j - 1 := by
        have := Nat.add_le_add_left hu1 (wL + 2 + gap)
        rw [Nat.add_sub_of_le hge] at this
        exact Nat.le_sub_of_add_le this
      have hsub : j - 1 - (wL + 2 + gap) = j - (wL + 2 + gap) - 1 := Nat.sub_right_comm j 1 _
      simp only [hu1, ↓reduceIte, rowAt_concat_right wL gap wR pL pR (j - 1) hge1, hsub]
    · have hlt1 : j - 1 < wL + gap + 2 := by
        have hlt : j - (wL + 2 + gap) < 1 := Nat.lt_of_not_ge hu1
        have heq : j = wL + 2 + gap := Nat.le_antisymm (Nat.le_of_sub_eq_zero (Nat.lt_one_iff.mp hlt)) hge
        have hpos : 0 < wL + 2 + gap := Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans (Nat.le_add_left 2 wL) (Nat.le_add_right _ gap))
        have hsub : j - 1 < wL + 2 + gap := by rw [heq]; exact Nat.sub_lt hpos (by decide : 0 < 1)
        rwa [Nat.add_assoc, Nat.add_comm gap 2, ← Nat.add_assoc]
      have nL : ¬ j - 1 < wL := by
        have hgeL : wL + 2 ≤ j := Nat.le_trans (Nat.le_add_right _ gap) hge
        exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_sub_of_add_le hgeL) (Nat.sub_le_sub_left (by decide : 1 ≤ 2) j))
      simp only [hu1, ↓reduceIte]
      rw [rowAt_concat_left wL gap wR pL pR (j - 1) hlt1]
      unfold rowAt; simp only [nL, ↓reduceIte]

theorem concatRow_validStep (b wL gap wR : Nat) (pL nL pR nR : Nat → Bool)
    (hL : ValidStep b wL pL nL) (hR : ValidStep b wR pR nR) :
    ValidStep b (wL + gap + 2 + wR) (concatRow wL (gap + 2) pL pR) (concatRow (wL + 2) gap nL nR) := by
  intro j hj hne
  by_cases hjL : j < wL + 2
  · rw [concatRow_tripleAt_left wL gap wR pL pR j hjL] at hne ⊢
    simp only [concatRow, hjL, ↓reduceIte]; exact hL j hjL hne
  · by_cases hjM : j < wL + 2 + gap
    · rw [concatRow_tripleAt_mid wL gap wR pL pR j hjL hjM]
      simp only [concatRow, hjL, hjM, ↓reduceIte]; rfl
    · rw [concatRow_tripleAt_right wL gap wR pL pR j hjM] at hne ⊢
      simp only [concatRow, hjL, hjM, ↓reduceIte]
      have hge : wL + 2 + gap ≤ j := Nat.le_of_not_lt hjM
      have hlt : j - (wL + 2 + gap) < wR + 2 := by
        have hj' : j < wL + 2 + gap + (wR + 2) := by
          have : wL + gap + 2 + wR + 2 = wL + 2 + gap + (wR + 2) := by
            rw [Nat.add_assoc wL gap 2, Nat.add_comm gap 2, ← Nat.add_assoc, Nat.add_assoc]
          rwa [← this]
        exact Nat.sub_lt_left_of_lt_add hge hj'
      exact hR (j - (wL + 2 + gap)) hlt hne

theorem concatRow_stepECA (rule wL gap wR : Nat) (h0 : ecaBit rule 0 = false) (pL pR : Nat → Bool) (j : Nat) :
    stepECA rule (wL + gap + 2 + wR) (concatRow wL (gap + 2) pL pR) j =
      concatRow (wL + 2) gap (stepECA rule wL pL) (stepECA rule wR pR) j := by
  unfold stepECA
  by_cases hjL : j < wL + 2
  · rw [concatRow_tripleAt_left wL gap wR pL pR j hjL]; simp only [concatRow, hjL, ↓reduceIte]
  · by_cases hjM : j < wL + 2 + gap
    · rw [concatRow_tripleAt_mid wL gap wR pL pR j hjL hjM]; simp only [concatRow, hjL, hjM, ↓reduceIte, h0]
    · rw [concatRow_tripleAt_right wL gap wR pL pR j hjM]; simp only [concatRow, hjL, hjM, ↓reduceIte]

theorem concatRow_weight (wL gap wR : Nat) (rL rR : Nat → Bool) :
    rowWeight (wL + gap + wR) (concatRow wL gap rL rR) = rowWeight wL rL + rowWeight wR rR := by
  unfold rowWeight
  rw [sumNat_add (wL + gap) wR, sumNat_add wL gap]
  have h1 : sumNat wL (fun j => (concatRow wL gap rL rR j).toNat) = sumNat wL (fun j => (rL j).toNat) :=
    sumNat_congr wL _ _ (fun j hj => by simp only [concatRow, hj, ↓reduceIte])
  have h2 : sumNat gap (fun i => (concatRow wL gap rL rR (wL + i)).toNat) = 0 :=
    sumNat_zero gap _ (fun i hi => by
      simp only [concatRow, Nat.not_lt.mpr (Nat.le_add_right wL i), Nat.add_lt_add_left hi wL, ↓reduceIte]; rfl)
  have h3 : sumNat wR (fun i => (concatRow wL gap rL rR (wL + gap + i)).toNat) = sumNat wR (fun i => (rR i).toNat) :=
    sumNat_congr wR _ _ (fun i _ => by
      simp only [concatRow,
        Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right wL gap) (Nat.le_add_right _ i)),
        Nat.not_lt.mpr (Nat.le_add_right (wL + gap) i), ↓reduceIte, Nat.add_sub_cancel_left])
  rw [h1, h2, h3, Nat.add_zero]

private theorem testBit_mask_lt (n j : Nat) (hj : j < n) :
    ((1 <<< n) - 1).testBit j = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

private theorem rowAt_testBit_of_lt (w p j : Nat) (hp : p < 2 ^ w) :
    rowAt w (fun i => p.testBit i) j = p.testBit j := by
  unfold rowAt
  by_cases hj : j < w
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hj)))).symm

private theorem tripleAt_testBit_eq (w p j : Nat) (hp : p < 2 ^ w) :
    tripleAt w (fun i => p.testBit i) j =
      tripleOf ((p <<< 2).testBit j) ((p <<< 1).testBit j) (p.testBit j) := by
  unfold tripleAt
  rw [rowAt_testBit_of_lt w p j hp]
  congr 1
  · by_cases h2 : 2 ≤ j
    · simp only [h2, ↓reduceIte, rowAt_testBit_of_lt w p (j - 2) hp, Nat.testBit_shiftLeft, decide_true, Bool.true_and]
    · rw [Nat.testBit_shiftLeft, decide_eq_false h2, Bool.false_and]; simp only [h2, ↓reduceIte]
  · by_cases h1 : 1 ≤ j
    · simp only [h1, ↓reduceIte, rowAt_testBit_of_lt w p (j - 1) hp, Nat.testBit_shiftLeft, decide_true, Bool.true_and]
    · rw [Nat.testBit_shiftLeft, decide_eq_false h1, Bool.false_and]; simp only [h1, ↓reduceIte]

private theorem validStep_of_checkStepBits7 (w p q : Nat) (h : checkStepBits7 w p q = true) :
    ValidStep 7 w (fun i => p.testBit i) (fun i => q.testBit i) := by
  unfold checkStepBits7 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hp, hzero⟩ := h
  intro j hj hne
  rw [tripleAt_testBit_eq w p j hp] at hne ⊢
  rw [r30Bit_tripleOf]
  have hbit := congrArg (fun n => n.testBit j) hzero
  simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
             testBit_mask_lt (w + 2) j hj] at hbit
  dsimp only at hne hbit ⊢
  revert hne hbit
  cases (p <<< 2).testBit j <;> cases (p <<< 1).testBit j <;> cases p.testBit j <;>
    cases q.testBit j <;> decide

private theorem validStep_of_checkStepBits5 (w p q : Nat) (h : checkStepBits5 w p q = true) :
    ValidStep 5 w (fun i => p.testBit i) (fun i => q.testBit i) := by
  unfold checkStepBits5 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hp, hzero⟩ := h
  intro j hj hne
  rw [tripleAt_testBit_eq w p j hp] at hne ⊢
  rw [r30Bit_tripleOf]
  have hbit := congrArg (fun n => n.testBit j) hzero
  simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
             testBit_mask_lt (w + 2) j hj] at hbit
  dsimp only at hne hbit ⊢
  revert hne hbit
  cases (p <<< 2).testBit j <;> cases (p <<< 1).testBit j <;> cases p.testBit j <;>
    cases q.testBit j <;> decide

theorem validStep_of_checkStepBits (b w p q : Nat) (hb : b = 5 ∨ b = 7) (h : checkStepBits b w p q = true) :
    ValidStep b w (fun i => p.testBit i) (fun i => q.testBit i) := by
  rcases hb with rfl | rfl
  · exact validStep_of_checkStepBits5 w p q h
  · exact validStep_of_checkStepBits7 w p q h

theorem testBit_glueBits (w1 a b j : Nat) :
    (glueBits w1 a b).testBit j = if j < w1 then a.testBit j else b.testBit (j - w1) := by
  unfold glueBits
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : j < w1
  · simp only [h, decide_true, Bool.and_true, Nat.not_le.mpr h, decide_false, Bool.false_and, Bool.or_false, ↓reduceIte]
  · simp only [h, decide_false, Bool.and_false, Nat.le_of_not_lt h, decide_true, Bool.true_and, Bool.false_or, ↓reduceIte]

private theorem testBit_bit01_succ (b : Bool) (j' : Nat) :
    (if b then 1 else 0).testBit (j' + 1) = false := by
  cases b
  · exact Nat.zero_testBit _
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le j'))))

theorem testBit_revBits (n x : Nat) :
    ∀ j, (revBits n x).testBit j = if j < n then x.testBit (n - 1 - j) else false := by
  induction n with
  | zero => intro j; simp only [revBits, Nat.zero_testBit, Nat.not_lt_zero, ↓reduceIte]
  | succ k ih =>
    intro j
    rw [revBits, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_lt_succ, Nat.add_sub_cancel, Nat.sub_zero, ↓reduceIte,
                 Nat.not_le.mpr (by decide : 0 < 1), decide_false, Bool.false_and, Bool.or_false]
      cases x.testBit k <;> rfl
    | succ j' =>
      rw [testBit_bit01_succ, Bool.false_or]
      simp only [Nat.succ_le_succ (Nat.zero_le j'), decide_true, Bool.true_and, Nat.add_sub_cancel, ih j']
      by_cases hlt : j' < k
      · simp only [hlt, Nat.succ_lt_succ hlt, ↓reduceIte]
        rw [Nat.sub_add_eq, Nat.sub_right_comm]
      · simp only [hlt, show ¬ (j' + 1 < k + 1) from fun h => hlt (Nat.lt_of_succ_lt_succ h), ↓reduceIte]

theorem testBit_bulkBits (b0 b1 b2 : Bool) :
    ∀ len start j, (bulkBits b0 b1 b2 start len).testBit j =
      if j < len then bulkAt b0 b1 b2 (start + j) else false := by
  intro len
  induction len with
  | zero => intro _ j; simp only [bulkBits, Nat.zero_testBit, Nat.not_lt_zero, ↓reduceIte]
  | succ k ih =>
    intro start j
    rw [bulkBits, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_lt_succ, Nat.add_zero, ↓reduceIte,
                 Nat.not_le.mpr (by decide : 0 < 1), decide_false, Bool.false_and, Bool.or_false]
      cases bulkAt b0 b1 b2 start <;> rfl
    | succ j' =>
      rw [testBit_bit01_succ, Bool.false_or]
      simp only [Nat.succ_le_succ (Nat.zero_le j'), decide_true, Bool.true_and, Nat.add_sub_cancel, ih (start + 1) j']
      by_cases hlt : j' < k
      · simp only [hlt, Nat.succ_lt_succ hlt, ↓reduceIte, Nat.add_right_comm start 1 j', Nat.add_assoc]
      · simp only [hlt, show ¬ (j' + 1 < k + 1) from fun h => hlt (Nat.lt_of_succ_lt_succ h), ↓reduceIte]

private theorem rev_idx_eq (w r j : Nat) (hr : r ≤ w) (h1 : w - r ≤ j) (h2 : j < w) :
    r - 1 - (j - (w - r)) = w - 1 - j := by omega

theorem testBit_packTwoZone (z : ZoneSpec) (w j : Nat) (h1 : z.L + z.R ≤ w) :
    (packTwoZone z w).testBit j = evalTwoZone z w j := by
  unfold packTwoZone evalTwoZone
  rw [testBit_glueBits]
  by_cases hL : j < z.L
  · simp only [hL, ↓reduceIte]
  · simp only [hL, ↓reduceIte, testBit_glueBits]
    have hLle : z.L ≤ j := Nat.le_of_not_lt hL
    have hLwr : z.L ≤ w - z.R := Nat.le_sub_of_add_le h1
    by_cases hB : j < w - z.R
    · have hsub : j - z.L < w - z.R - z.L := Nat.sub_lt_sub_right hLle hB
      simp only [hB, hsub, ↓reduceIte, testBit_bulkBits, Nat.add_sub_of_le hLle]
    · have nsub : ¬ j - z.L < w - z.R - z.L := fun h => hB (by
        have := Nat.add_lt_add_left h z.L
        rwa [Nat.add_sub_of_le hLle, Nat.add_sub_of_le hLwr] at this)
      simp only [hB, nsub, ↓reduceIte, testBit_revBits]
      have hwr : w - z.R ≤ j := Nat.le_of_not_lt hB
      have hRw : z.R ≤ w := Nat.le_trans (Nat.le_add_left z.R z.L) h1
      have hidx : j - z.L - (w - z.R - z.L) = j - (w - z.R) := by rw [Nat.sub_sub, Nat.add_sub_of_le hLwr]
      rw [hidx]
      by_cases hW : j < w
      · have hltR : j - (w - z.R) < z.R := Nat.sub_lt_left_of_lt_add hwr (by rwa [Nat.sub_add_cancel hRw])
        simp only [hW, hltR, ↓reduceIte, rev_idx_eq w z.R j hRw hwr hW]
      · have nR : ¬ j - (w - z.R) < z.R := fun h => hW (by
          have := Nat.add_lt_add_left h (w - z.R)
          rwa [Nat.add_sub_of_le hwr, Nat.sub_add_cancel hRw] at this)
        simp only [hW, nR, ↓reduceIte]

theorem testBit_packZone (z : ZoneSpec) (w ms j : Nat)
    (h1 : z.L ≤ ms) (h2 : ms + z.M ≤ w - z.R) (h3 : z.R ≤ w) :
    (packZone z w ms).testBit j = evalZone z w ms j := by
  unfold packZone evalZone
  rw [testBit_glueBits]
  by_cases hL : j < z.L
  · simp only [hL, ↓reduceIte]
  · simp only [hL, ↓reduceIte, testBit_glueBits]
    have hLle : z.L ≤ j := Nat.le_of_not_lt hL
    by_cases hms : j < ms
    · have hsub : j - z.L < ms - z.L := Nat.sub_lt_sub_right hLle hms
      simp only [hms, hsub, ↓reduceIte, testBit_bulkBits, Nat.add_sub_of_le hLle]
    · have hmsle : ms ≤ j := Nat.le_of_not_lt hms
      have nsub1 : ¬ j - z.L < ms - z.L := fun h => hms (by
        have := Nat.add_lt_add_left h z.L
        rwa [Nat.add_sub_of_le hLle, Nat.add_sub_of_le h1] at this)
      have hidx1 : j - z.L - (ms - z.L) = j - ms := by rw [Nat.sub_sub, Nat.add_sub_of_le h1]
      simp only [hms, nsub1, ↓reduceIte, hidx1]
      by_cases hM : j < ms + z.M
      · have hsub2 : j - ms < z.M := Nat.sub_lt_left_of_lt_add hmsle hM
        simp only [hM, hsub2, ↓reduceIte]
      · have hMle : ms + z.M ≤ j := Nat.le_of_not_lt hM
        have nsub2 : ¬ j - ms < z.M := fun h => hM (by
          have := Nat.add_lt_add_left h ms
          rwa [Nat.add_sub_of_le hmsle] at this)
        have hidx2 : j - ms - z.M = j - (ms + z.M) := Nat.sub_sub j ms z.M
        simp only [hM, nsub2, ↓reduceIte, hidx2]
        by_cases hBR : j < w - z.R
        · have hsub3 : j - (ms + z.M) < w - z.R - (ms + z.M) := Nat.sub_lt_sub_right hMle hBR
          simp only [hBR, hsub3, ↓reduceIte, testBit_bulkBits, Nat.add_sub_of_le hMle]
        · have hBRle : w - z.R ≤ j := Nat.le_of_not_lt hBR
          have nsub3 : ¬ j - (ms + z.M) < w - z.R - (ms + z.M) := fun h => hBR (by
            have := Nat.add_lt_add_left h (ms + z.M)
            rwa [Nat.add_sub_of_le hMle, Nat.add_sub_of_le h2] at this)
          have hidx3 : j - (ms + z.M) - (w - z.R - (ms + z.M)) = j - (w - z.R) := by
            rw [Nat.sub_sub, Nat.add_sub_of_le h2]
          simp only [hBR, nsub3, ↓reduceIte, hidx3, testBit_revBits]
          by_cases hW : j < w
          · have hltR : j - (w - z.R) < z.R := Nat.sub_lt_left_of_lt_add hBRle (by rwa [Nat.sub_add_cancel h3])
            simp only [hW, hltR, ↓reduceIte, rev_idx_eq w z.R j h3 hBRle hW]
          · have nR : ¬ j - (w - z.R) < z.R := fun h => hW (by
              have := Nat.add_lt_add_left h (w - z.R)
              rwa [Nat.add_sub_of_le hBRle, Nat.sub_add_cancel h3] at this)
            simp only [hW, nR, ↓reduceIte]

theorem bulkAt_mod3 (b0 b1 b2 : Bool) (j1 j2 : Nat) (h : j1 % 3 = j2 % 3) :
    bulkAt b0 b1 b2 j1 = bulkAt b0 b1 b2 j2 := by
  unfold bulkAt; rw [h]

private theorem checkStepLoop_sound (b w : Nat) (prev nxt : Nat → Bool) :
    ∀ rem j l c,
      l = (if 2 ≤ j then rowAt w prev (j - 2) else false) →
      c = (if 1 ≤ j then rowAt w prev (j - 1) else false) →
      checkStepLoop b w prev nxt rem j l c = true →
      ∀ k, j ≤ k → k < j + rem → tripleAt w prev k ≠ b → nxt k = r30Bit (tripleAt w prev k)
  | 0, _, _, _, _, _, _, _, hk1, hk2, _ => absurd hk2 (Nat.not_lt.mpr hk1)
  | rem + 1, j, l, c, hl, hc, h, k, hk1, hk2, hne => by
    unfold checkStepLoop at h
    simp only [Bool.and_eq_true] at h
    by_cases hkj : j = k
    · subst k
      have htr : tripleOf l c (if j < w then prev j else false) = tripleAt w prev j := by
        rw [hl, hc]; rfl
      have h1 := h.1
      rw [htr, beq_false_of_ne hne] at h1
      exact beq_iff_eq.mp h1
    · exact checkStepLoop_sound b w prev nxt rem (j + 1) c (if j < w then prev j else false)
        (by rw [hc]; simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub])
        (by simp only [Nat.succ_le_succ (Nat.zero_le j), ↓reduceIte, Nat.add_sub_cancel, rowAt])
        h.2 k (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 hkj)) (by rwa [Nat.succ_add]) hne

theorem validStep_of_check (b w : Nat) (prev nxt : Nat → Bool)
    (h : checkValidStep b w prev nxt = true) : ValidStep b w prev nxt := by
  intro j hj hne
  exact checkStepLoop_sound b w prev nxt (w + 2) 0 false false rfl rfl h j (Nat.zero_le j) (by rwa [Nat.zero_add]) hne

theorem validStep_evalZone_of_checkStepBits (b w ms : Nat) (z1 z2 : ZoneSpec)
    (hb : b = 5 ∨ b = 7)
    (h1a : z1.L ≤ ms) (h1b : ms + z1.M ≤ w - z1.R) (h1c : z1.R ≤ w)
    (h2a : z2.L ≤ ms) (h2b : ms + z2.M ≤ w + 2 - z2.R) (h2c : z2.R ≤ w + 2)
    (hchk : checkStepBits b w (packZone z1 w ms) (packZone z2 (w + 2) ms) = true) :
    ValidStep b w (evalZone z1 w ms) (evalZone z2 (w + 2) ms) :=
  validStep_congr b w _ _ _ _
    (fun j _ => testBit_packZone z1 w ms j h1a h1b h1c)
    (fun j _ => testBit_packZone z2 (w + 2) ms j h2a h2b h2c)
    (validStep_of_checkStepBits b w _ _ hb hchk)

theorem concatEqZone_of_checkConcatBits (zL zR z0 : ZoneSpec) (wL0 gap wR0 ms0 : Nat)
    (hL : zL.L + zL.R ≤ wL0) (hR : zR.L + zR.R ≤ wR0)
    (h0a : z0.L ≤ ms0) (h0b : ms0 + z0.M ≤ wL0 + gap + wR0 - z0.R) (h0c : z0.R ≤ wL0 + gap + wR0)
    (hchk : checkConcatBits zL zR z0 wL0 gap wR0 ms0 = true) :
    ∀ j < wL0 + gap + wR0,
      concatRow wL0 gap (evalTwoZone zL wL0) (evalTwoZone zR wR0) j =
      evalZone z0 (wL0 + gap + wR0) ms0 j := by
  have heq : glueBits (wL0 + gap) (packTwoZone zL wL0) (packTwoZone zR wR0) =
             packZone z0 (wL0 + gap + wR0) ms0 := beq_iff_eq.mp hchk
  intro j _
  have hb := congrArg (fun n => n.testBit j) heq
  rw [testBit_glueBits, testBit_packTwoZone zL wL0 j hL,
      testBit_packTwoZone zR wR0 (j - (wL0 + gap)) hR,
      testBit_packZone z0 (wL0 + gap + wR0) ms0 j h0a h0b h0c] at hb
  rw [← hb]
  unfold concatRow
  by_cases h1 : j < wL0
  · simp only [h1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right wL0 gap), ↓reduceIte]
  · by_cases h2 : j < wL0 + gap
    · simp only [h1, h2, ↓reduceIte, evalTwoZone]
      have nL : ¬ j < zL.L := Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right zL.L zL.R) hL) (Nat.le_of_not_lt h1))
      have nR : ¬ j < wL0 - zL.R := Nat.not_lt.mpr (Nat.le_trans (Nat.sub_le wL0 zL.R) (Nat.le_of_not_lt h1))
      simp only [nL, nR, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]

/-! ### Fast pure-`Nat` arithmetic and five-zone seam lifting -/

private theorem nat_mod3_add_eq (x x0 a a0 : Nat) (ha : a % 3 = a0 % 3) (heq : x0 + a = x + a0) :
    x % 3 = x0 % 3 := by omega

private theorem nat_mod3_sub (a b d : Nat) (ha : d ≤ a) (hb : d ≤ b) (h : a % 3 = b % 3) :
    (a - d) % 3 = (b - d) % 3 := by omega

private theorem nat_mod3_sub2 (a b c d : Nat) (ha : c ≤ a) (hb : d ≤ b) (h1 : a % 3 = b % 3) (h2 : c % 3 = d % 3) :
    (a - c) % 3 = (b - d) % 3 := by omega

private theorem nat_ge_sub2_of_add_eq (x x0 a a0 : Nat) (h1 : 2 ≤ a) (h2 : 2 ≤ a0) (hx : a - 2 ≤ x) (heq : x0 + a = x + a0) :
    a0 - 2 ≤ x0 := by omega

private theorem nat_lt_of_add_eq (x x0 a a0 : Nat) (hx : x < a) (heq : x0 + a = x + a0) : x0 < a0 := by omega

private theorem nat_lt_add_of_add_eq (x x0 a a0 d : Nat) (hx : x < a + d) (heq : x0 + a = x + a0) : x0 < a0 + d := by omega

private theorem nat_sub1_eq_of_add_eq (x x0 a a0 : Nat) (hx : x < a) (heq : x0 + a = x + a0) :
    a - 1 - x = a0 - 1 - x0 := by omega

private theorem nat_lt_sub_of_add_eq (x x0 a a0 r : Nat) (hr : r ≤ a) (hr0 : r ≤ a0) (hx : x < a - r) (heq : x0 + a = x + a0) :
    x0 < a0 - r := by omega

private theorem nat_ge_sub_sub2_of_add_eq (x x0 a a0 r : Nat) (_hr : 2 ≤ a - r) (_hr0 : 2 ≤ a0 - r)
    (hc : r ≤ a) (_hc0 : r ≤ a0) (hx : a - r - 2 ≤ x) (heq : x0 + a = x + a0) :
    a0 - r - 2 ≤ x0 := by omega

private theorem exists_mod3_window (a b s j : Nat) (h1 : a + 3 ≤ b) (h2 : s ≤ j) (hm : a % 3 = s % 3) :
    ∃ j0, a ≤ j0 ∧ j0 < b ∧ j % 3 = j0 % 3 := by
  refine ⟨a + (j - s) % 3, Nat.le_add_right _ _, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) a) h1, ?_⟩
  rw [Nat.add_mod, hm, ← Nat.add_mod, Nat.add_mod_mod, Nat.add_sub_of_le h2]

private theorem tripleAt_eq_of_ge2 (w w0 : Nat) (r r0 : Nat → Bool) (j j0 : Nat)
    (hj2 : 2 ≤ j) (hjw : j < w) (hj02 : 2 ≤ j0) (hj0w : j0 < w0)
    (e2 : r (j - 2) = r0 (j0 - 2)) (e1 : r (j - 1) = r0 (j0 - 1)) (e0 : r j = r0 j0) :
    tripleAt w r j = tripleAt w0 r0 j0 := by
  unfold tripleAt rowAt
  have a1 : 1 ≤ j := Nat.le_trans (by decide : 1 ≤ 2) hj2
  have a2 : 1 ≤ j0 := Nat.le_trans (by decide : 1 ≤ 2) hj02
  have a3 : j - 2 < w := Nat.lt_of_le_of_lt (Nat.sub_le j 2) hjw
  have a4 : j - 1 < w := Nat.lt_of_le_of_lt (Nat.sub_le j 1) hjw
  have a5 : j0 - 2 < w0 := Nat.lt_of_le_of_lt (Nat.sub_le j0 2) hj0w
  have a6 : j0 - 1 < w0 := Nat.lt_of_le_of_lt (Nat.sub_le j0 1) hj0w
  simp only [hj2, a1, hj02, a2, a3, a4, hjw, a5, a6, hj0w, ↓reduceIte, e2, e1, e0]

private theorem evalZone_reg1 (z : ZoneSpec) (w0 ms0 w ms x : Nat)
    (h1 : z.L + 2 ≤ ms0) (h2 : z.L + 2 ≤ ms) (hx : x < z.L + 2) :
    evalZone z w ms x = evalZone z w0 ms0 x := by
  unfold evalZone
  by_cases hL : x < z.L
  · simp only [hL, ↓reduceIte]
  · simp only [hL, Nat.lt_of_lt_of_le hx h2, Nat.lt_of_lt_of_le hx h1, ↓reduceIte]

private theorem evalZone_reg2 (z : ZoneSpec) (w0 ms0 w ms x x0 : Nat)
    (h1 : z.L ≤ x) (h2 : x < ms) (h3 : z.L ≤ x0) (h4 : x0 < ms0) (hm : x % 3 = x0 % 3) :
    evalZone z w ms x = evalZone z w0 ms0 x0 := by
  unfold evalZone
  simp only [Nat.not_lt.mpr h1, h2, Nat.not_lt.mpr h3, h4, ↓reduceIte]
  exact bulkAt_mod3 _ _ _ x x0 hm

private theorem evalZone_reg3 (z : ZoneSpec) (w0 ms0 w ms x x0 : Nat)
    (hL0 : z.L + 2 ≤ ms0) (hL : z.L + 2 ≤ ms)
    (hR0 : ms0 + z.M + 2 ≤ w0 - z.R) (hR : ms + z.M + 2 ≤ w - z.R)
    (hmod : ms % 3 = ms0 % 3)
    (hx1 : ms - 2 ≤ x) (hx2 : x < ms + z.M + 2) (heq : x0 + ms = x + ms0) :
    evalZone z w ms x = evalZone z w0 ms0 x0 := by
  have hm : x % 3 = x0 % 3 := nat_mod3_add_eq x x0 ms ms0 hmod heq
  have nL : ¬ x < z.L := Nat.not_lt.mpr (Nat.le_trans (Nat.le_sub_of_add_le hL) hx1)
  have hx0_1 : ms0 - 2 ≤ x0 := nat_ge_sub2_of_add_eq x x0 ms ms0 (Nat.le_trans (Nat.le_add_left 2 z.L) hL) (Nat.le_trans (Nat.le_add_left 2 z.L) hL0) hx1 heq
  have nL0 : ¬ x0 < z.L := Nat.not_lt.mpr (Nat.le_trans (Nat.le_sub_of_add_le hL0) hx0_1)
  unfold evalZone
  by_cases hlt1 : x < ms
  · have hlt10 : x0 < ms0 := nat_lt_of_add_eq x x0 ms ms0 hlt1 heq
    simp only [nL, hlt1, nL0, hlt10, ↓reduceIte]
    exact bulkAt_mod3 _ _ _ x x0 hm
  · have hge1 : ms ≤ x := Nat.le_of_not_lt hlt1
    have hge10 : ms0 ≤ x0 := Nat.le_of_not_lt (fun h => hlt1 (nat_lt_of_add_eq x0 x ms0 ms h heq.symm))
    have hlt10 : ¬ x0 < ms0 := Nat.not_lt.mpr hge10
    have hsub : x - ms = x0 - ms0 := by
      have : (x - ms) + ms + ms0 = (x0 - ms0) + ms0 + ms := by
        rw [Nat.sub_add_cancel hge1, Nat.sub_add_cancel hge10, ← heq, Nat.add_comm]
      exact Nat.add_right_cancel (Nat.add_right_cancel (by rwa [Nat.add_right_comm (x0 - ms0) ms0 ms] at this))
    by_cases hlt2 : x < ms + z.M
    · have hlt20 : x0 < ms0 + z.M := nat_lt_add_of_add_eq x x0 ms ms0 z.M hlt2 heq
      simp only [nL, hlt1, hlt2, nL0, hlt10, hlt20, ↓reduceIte, hsub]
    · have hlt20 : ¬ x0 < ms0 + z.M := fun h => hlt2 (nat_lt_add_of_add_eq x0 x ms0 ms z.M h heq.symm)
      have hwr : x < w - z.R := Nat.lt_of_lt_of_le hx2 hR
      have hlt2_0 : x0 < ms0 + z.M + 2 := by
        rw [Nat.add_assoc]; exact nat_lt_add_of_add_eq x x0 ms ms0 (z.M + 2) (by rwa [← Nat.add_assoc]) heq
      have hwr0 : x0 < w0 - z.R := Nat.lt_of_lt_of_le hlt2_0 hR0
      simp only [nL, hlt1, hlt2, hwr, nL0, hlt10, hlt20, hwr0, ↓reduceIte]
      exact bulkAt_mod3 _ _ _ x x0 hm

private theorem evalZone_reg4 (z : ZoneSpec) (w0 ms0 w ms x x0 : Nat)
    (hL0 : z.L ≤ ms0) (hL : z.L ≤ ms)
    (h1 : ms + z.M ≤ x) (h2 : x < w - z.R) (h3 : ms0 + z.M ≤ x0) (h4 : x0 < w0 - z.R)
    (hm : x % 3 = x0 % 3) :
    evalZone z w ms x = evalZone z w0 ms0 x0 := by
  unfold evalZone
  have n2 : ¬ x < ms := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right ms z.M) h1)
  have n1 : ¬ x < z.L := Nat.not_lt.mpr (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right ms z.M) h1))
  have n5 : ¬ x0 < ms0 := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right ms0 z.M) h3)
  have n4 : ¬ x0 < z.L := Nat.not_lt.mpr (Nat.le_trans hL0 (Nat.le_trans (Nat.le_add_right ms0 z.M) h3))
  simp only [n1, n2, Nat.not_lt.mpr h1, h2, n4, n5, Nat.not_lt.mpr h3, h4, ↓reduceIte]
  exact bulkAt_mod3 _ _ _ x x0 hm

private theorem evalZone_reg5_sub (z : ZoneSpec) (w0 ms0 w ms x x0 : Nat)
    (hL0 : z.L ≤ ms0) (hL : z.L ≤ ms)
    (hR0 : ms0 + z.M + 2 ≤ w0 - z.R) (hR : ms + z.M + 2 ≤ w - z.R) (hc0 : z.R ≤ w0) (hc : z.R ≤ w)
    (hmod : w % 3 = w0 % 3)
    (hx1 : w - z.R - 2 ≤ x) (heq : x0 + w = x + w0) :
    rowAt w (evalZone z w ms) x = rowAt w0 (evalZone z w0 ms0) x0 := by
  have hm : x % 3 = x0 % 3 := nat_mod3_add_eq x x0 w w0 hmod heq
  unfold rowAt evalZone
  by_cases hltw : x < w
  · have hltw0 : x0 < w0 := nat_lt_of_add_eq x x0 w w0 hltw heq
    have hM : ms + z.M ≤ x := Nat.le_trans (Nat.le_sub_of_add_le hR) hx1
    have hx0_1 : w0 - z.R - 2 ≤ x0 :=
      nat_ge_sub_sub2_of_add_eq x x0 w w0 z.R (Nat.le_trans (Nat.le_add_left 2 _) hR) (Nat.le_trans (Nat.le_add_left 2 _) hR0) hc hc0 hx1 heq
    have hM0 : ms0 + z.M ≤ x0 := Nat.le_trans (Nat.le_sub_of_add_le hR0) hx0_1
    have n3 : ¬ x < ms + z.M := Nat.not_lt.mpr hM
    have n2 : ¬ x < ms := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right ms z.M) hM)
    have n1 : ¬ x < z.L := Nat.not_lt.mpr (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right ms z.M) hM))
    have n6 : ¬ x0 < ms0 + z.M := Nat.not_lt.mpr hM0
    have n5 : ¬ x0 < ms0 := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right ms0 z.M) hM0)
    have n4 : ¬ x0 < z.L := Nat.not_lt.mpr (Nat.le_trans hL0 (Nat.le_trans (Nat.le_add_right ms0 z.M) hM0))
    by_cases hltR : x < w - z.R
    · have hltR0 : x0 < w0 - z.R := nat_lt_sub_of_add_eq x x0 w w0 z.R hc hc0 hltR heq
      simp only [hltw, hltw0, n1, n2, n3, n4, n5, n6, hltR, hltR0, ↓reduceIte]
      exact bulkAt_mod3 _ _ _ x x0 hm
    · have hltR0 : ¬ x0 < w0 - z.R := fun h => hltR (nat_lt_sub_of_add_eq x0 x w0 w z.R hc0 hc h heq.symm)
      have hsub1 : w - 1 - x = w0 - 1 - x0 := nat_sub1_eq_of_add_eq x x0 w w0 hltw heq
      simp only [hltw, hltw0, n1, n2, n3, n4, n5, n6, hltR, hltR0, ↓reduceIte, hsub1]
  · have hltw0 : ¬ x0 < w0 := fun h => hltw (nat_lt_of_add_eq x0 x w0 w h heq.symm)
    simp only [hltw, hltw0, ↓reduceIte]

private theorem buf_le_w (L M R ms w : Nat) (ha : L + 6 ≤ ms) (hb : ms + M + 6 ≤ w - R) :
    L + 2 ≤ ms ∧ ms + M + 2 ≤ w - R ∧ ms + 2 ≤ w ∧ L + 2 ≤ w ∧ 2 ≤ ms := by
  have h1 : L + 2 ≤ ms := Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 6) L) ha
  have h2 : ms + M + 2 ≤ w - R := Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 6) (ms + M)) hb
  have h3 : ms + 2 ≤ w := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right ms M) 2) (Nat.le_trans h2 (Nat.sub_le w R))
  have h4 : L + 2 ≤ w := Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right ms 2) h3)
  have h5 : 2 ≤ ms := Nat.le_trans (Nat.le_add_left 2 L) h1
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem zone_step_c1 (b : Nat) (z1 z2 : ZoneSpec) (w0 ms0 w ms j : Nat)
    (hL : z2.L = z1.L)
    (ha0 : z1.L + 6 ≤ ms0) (hb0 : ms0 + z1.M + 6 ≤ w0 - z1.R)
    (ha : z1.L + 6 ≤ ms) (hb : ms + z1.M + 6 ≤ w - z1.R)
    (hv0 : ValidStep b w0 (evalZone z1 w0 ms0) (evalZone z2 (w0 + 2) ms0))
    (c1 : j < z1.L + 2) (hne : tripleAt w (evalZone z1 w ms) j ≠ b) :
    evalZone z2 (w + 2) ms j = r30Bit (tripleAt w (evalZone z1 w ms) j) := by
  obtain ⟨qL0, _, _, qW0, _⟩ := buf_le_w z1.L z1.M z1.R ms0 w0 ha0 hb0
  obtain ⟨qL, _, _, qW, _⟩ := buf_le_w z1.L z1.M z1.R ms w ha hb
  have hjw : j < w := Nat.lt_of_lt_of_le c1 qW
  have hjw0 : j < w0 := Nat.lt_of_lt_of_le c1 qW0
  have htr : tripleAt w (evalZone z1 w ms) j = tripleAt w0 (evalZone z1 w0 ms0) j := by
    unfold tripleAt rowAt
    congr 1
    · by_cases h2 : 2 ≤ j
      · simp only [h2, Nat.lt_of_le_of_lt (Nat.sub_le j 2) hjw, Nat.lt_of_le_of_lt (Nat.sub_le j 2) hjw0, ↓reduceIte]
        exact evalZone_reg1 z1 w0 ms0 w ms (j - 2) qL0 qL (Nat.lt_of_le_of_lt (Nat.sub_le j 2) c1)
      · simp only [h2, ↓reduceIte]
    · by_cases h1 : 1 ≤ j
      · simp only [h1, Nat.lt_of_le_of_lt (Nat.sub_le j 1) hjw, Nat.lt_of_le_of_lt (Nat.sub_le j 1) hjw0, ↓reduceIte]
        exact evalZone_reg1 z1 w0 ms0 w ms (j - 1) qL0 qL (Nat.lt_of_le_of_lt (Nat.sub_le j 1) c1)
      · simp only [h1, ↓reduceIte]
    · simp only [hjw, hjw0, ↓reduceIte]
      exact evalZone_reg1 z1 w0 ms0 w ms j qL0 qL c1
  have hnxt : evalZone z2 (w + 2) ms j = evalZone z2 (w0 + 2) ms0 j :=
    evalZone_reg1 z2 (w0 + 2) ms0 (w + 2) ms j (hL ▸ qL0) (hL ▸ qL) (hL ▸ c1)
  rw [htr] at hne ⊢
  rw [hnxt]
  exact hv0 j (Nat.lt_trans hjw0 (Nat.lt_add_of_pos_right (by decide))) hne

private theorem zone_step_c2 (b : Nat) (z1 z2 : ZoneSpec) (w0 ms0 w ms j : Nat)
    (hL : z2.L = z1.L)
    (ha0 : z1.L + 6 ≤ ms0) (hb0 : ms0 + z1.M + 6 ≤ w0 - z1.R)
    (ha : z1.L + 6 ≤ ms) (hb : ms + z1.M + 6 ≤ w - z1.R)
    (hv0 : ValidStep b w0 (evalZone z1 w0 ms0) (evalZone z2 (w0 + 2) ms0))
    (nc1 : ¬ j < z1.L + 2) (c2 : j < ms) (hne : tripleAt w (evalZone z1 w ms) j ≠ b) :
    evalZone z2 (w + 2) ms j = r30Bit (tripleAt w (evalZone z1 w ms) j) := by
  obtain ⟨_, _, qms0, _, _⟩ := buf_le_w z1.L z1.M z1.R ms0 w0 ha0 hb0
  obtain ⟨_, _, qms, _, _⟩ := buf_le_w z1.L z1.M z1.R ms w ha hb
  have hwin : z1.L + 2 + 3 ≤ ms0 := Nat.le_trans (Nat.add_le_add_left (by decide : 5 ≤ 6) z1.L) ha0
  have hge : z1.L + 2 ≤ j := Nat.le_of_not_lt nc1
  obtain ⟨j0, hj0_ge, hj0_lt, hmodj⟩ := exists_mod3_window (z1.L + 2) ms0 (z1.L + 2) j hwin hge rfl
  have p2 : 2 ≤ j := Nat.le_trans (Nat.le_add_left 2 z1.L) hge
  have p02 : 2 ≤ j0 := Nat.le_trans (Nat.le_add_left 2 z1.L) hj0_ge
  have pw : j < w := Nat.lt_of_lt_of_le c2 (Nat.le_trans (Nat.le_add_right ms 2) qms)
  have p0w : j0 < w0 := Nat.lt_of_lt_of_le hj0_lt (Nat.le_trans (Nat.le_add_right ms0 2) qms0)
  have g2 : z1.L ≤ j - 2 := Nat.le_sub_of_add_le hge
  have g02 : z1.L ≤ j0 - 2 := Nat.le_sub_of_add_le hj0_ge
  have g1 : z1.L ≤ j - 1 := Nat.le_trans g2 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) j)
  have g01 : z1.L ≤ j0 - 1 := Nat.le_trans g02 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) j0)
  have g0 : z1.L ≤ j := Nat.le_trans (Nat.le_add_right z1.L 2) hge
  have g00 : z1.L ≤ j0 := Nat.le_trans (Nat.le_add_right z1.L 2) hj0_ge
  have htr : tripleAt w (evalZone z1 w ms) j = tripleAt w0 (evalZone z1 w0 ms0) j0 :=
    tripleAt_eq_of_ge2 w w0 _ _ j j0 p2 pw p02 p0w
      (evalZone_reg2 z1 w0 ms0 w ms (j - 2) (j0 - 2) g2 (Nat.lt_of_le_of_lt (Nat.sub_le j 2) c2) g02 (Nat.lt_of_le_of_lt (Nat.sub_le j0 2) hj0_lt) (nat_mod3_sub j j0 2 p2 p02 hmodj))
      (evalZone_reg2 z1 w0 ms0 w ms (j - 1) (j0 - 1) g1 (Nat.lt_of_le_of_lt (Nat.sub_le j 1) c2) g01 (Nat.lt_of_le_of_lt (Nat.sub_le j0 1) hj0_lt) (nat_mod3_sub j j0 1 (Nat.le_of_succ_le p2) (Nat.le_of_succ_le p02) hmodj))
      (evalZone_reg2 z1 w0 ms0 w ms j j0 g0 c2 g00 hj0_lt hmodj)
  have hnxt : evalZone z2 (w + 2) ms j = evalZone z2 (w0 + 2) ms0 j0 :=
    evalZone_reg2 z2 (w0 + 2) ms0 (w + 2) ms j j0 (hL ▸ g0) c2 (hL ▸ g00) hj0_lt hmodj
  rw [htr] at hne ⊢
  rw [hnxt]
  exact hv0 j0 (Nat.lt_trans p0w (Nat.lt_add_of_pos_right (by decide))) hne

private theorem zone_step_c3 (b : Nat) (z1 z2 : ZoneSpec) (w0 ms0 w ms j : Nat)
    (hL : z2.L = z1.L) (hM : z2.M = z1.M) (hR : z2.R = z1.R)
    (ha0 : z1.L + 6 ≤ ms0) (hb0 : ms0 + z1.M + 6 ≤ w0 - z1.R)
    (ha : z1.L + 6 ≤ ms) (hb : ms + z1.M + 6 ≤ w - z1.R)
    (hmod_ms : ms % 3 = ms0 % 3)
    (hv0 : ValidStep b w0 (evalZone z1 w0 ms0) (evalZone z2 (w0 + 2) ms0))
    (nc2 : ¬ j < ms) (c3 : j < ms + z1.M + 2) (hne : tripleAt w (evalZone z1 w ms) j ≠ b) :
    evalZone z2 (w + 2) ms j = r30Bit (tripleAt w (evalZone z1 w ms) j) := by
  obtain ⟨qL0, qR0, _, _, h2ms0⟩ := buf_le_w z1.L z1.M z1.R ms0 w0 ha0 hb0
  obtain ⟨qL, qR, _, _, h2ms⟩ := buf_le_w z1.L z1.M z1.R ms w ha hb
  have hms_le : ms ≤ j := Nat.le_of_not_lt nc2
  let u := j - ms
  have hj_eq : j = ms + u := (Nat.add_sub_of_le hms_le).symm
  let j0 := ms0 + u
  have heq : j0 + ms = j + ms0 := by dsimp only [j0]; rw [hj_eq, Nat.add_right_comm ms0 u ms, Nat.add_comm ms0 ms, Nat.add_right_comm ms ms0 u]
  have hu_lt : u < z1.M + 2 := Nat.sub_lt_left_of_lt_add hms_le (by rwa [Nat.add_assoc] at c3)
  have hj0_lt : j0 < ms0 + z1.M + 2 := by dsimp only [j0]; rw [Nat.add_assoc]; exact Nat.add_lt_add_left hu_lt ms0
  have p2 : 2 ≤ j := Nat.le_trans h2ms hms_le
  have p02 : 2 ≤ j0 := Nat.le_trans h2ms0 (Nat.le_add_right ms0 u)
  have pw : j < w := Nat.lt_of_lt_of_le c3 (Nat.le_trans qR (Nat.sub_le w z1.R))
  have p0w : j0 < w0 := Nat.lt_of_lt_of_le hj0_lt (Nat.le_trans qR0 (Nat.sub_le w0 z1.R))
  have sub_eq : ∀ d ≤ 2, (j0 - d) + ms = (j - d) + ms0 := fun d hd => by
    rw [← Nat.sub_add_comm (Nat.le_trans hd p02), heq, Nat.sub_add_comm (Nat.le_trans hd p2)]
  have a2 : ms - 2 ≤ j - 2 := Nat.sub_le_sub_right hms_le 2
  have a1 : ms - 2 ≤ j - 1 := Nat.le_trans a2 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) j)
  have a0 : ms - 2 ≤ j := Nat.le_trans (Nat.sub_le ms 2) hms_le
  have htr : tripleAt w (evalZone z1 w ms) j = tripleAt w0 (evalZone z1 w0 ms0) j0 :=
    tripleAt_eq_of_ge2 w w0 _ _ j j0 p2 pw p02 p0w
      (evalZone_reg3 z1 w0 ms0 w ms (j - 2) (j0 - 2) qL0 qL qR0 qR hmod_ms a2 (Nat.lt_of_le_of_lt (Nat.sub_le j 2) c3) (sub_eq 2 (Nat.le_refl 2)))
      (evalZone_reg3 z1 w0 ms0 w ms (j - 1) (j0 - 1) qL0 qL qR0 qR hmod_ms a1 (Nat.lt_of_le_of_lt (Nat.sub_le j 1) c3) (sub_eq 1 (by decide)))
      (evalZone_reg3 z1 w0 ms0 w ms j j0 qL0 qL qR0 qR hmod_ms a0 c3 heq)
  have rR0 : ms0 + z2.M + 2 ≤ w0 + 2 - z2.R := by rw [hM, hR]; exact Nat.le_trans qR0 (Nat.sub_le_sub_right (Nat.le_add_right w0 2) z1.R)
  have rR : ms + z2.M + 2 ≤ w + 2 - z2.R := by rw [hM, hR]; exact Nat.le_trans qR (Nat.sub_le_sub_right (Nat.le_add_right w 2) z1.R)
  have hnxt : evalZone z2 (w + 2) ms j = evalZone z2 (w0 + 2) ms0 j0 :=
    evalZone_reg3 z2 (w0 + 2) ms0 (w + 2) ms j j0 (hL ▸ qL0) (hL ▸ qL) rR0 rR hmod_ms a0 (hM ▸ c3) heq
  rw [htr] at hne ⊢
  rw [hnxt]
  exact hv0 j0 (Nat.lt_trans p0w (Nat.lt_add_of_pos_right (by decide))) hne

private theorem zone_step_c4 (b : Nat) (z1 z2 : ZoneSpec) (w0 ms0 w ms j : Nat)
    (hL : z2.L = z1.L) (hM : z2.M = z1.M) (hR : z2.R = z1.R)
    (ha0 : z1.L + 6 ≤ ms0) (hb0 : ms0 + z1.M + 6 ≤ w0 - z1.R)
    (ha : z1.L + 6 ≤ ms) (_hb : ms + z1.M + 6 ≤ w - z1.R)
    (hmod_ms : ms % 3 = ms0 % 3)
    (hv0 : ValidStep b w0 (evalZone z1 w0 ms0) (evalZone z2 (w0 + 2) ms0))
    (nc3 : ¬ j < ms + z1.M + 2) (c4 : j < w - z1.R) (hne : tripleAt w (evalZone z1 w ms) j ≠ b) :
    evalZone z2 (w + 2) ms j = r30Bit (tripleAt w (evalZone z1 w ms) j) := by
  have hm_shift : (ms0 + z1.M + 2) % 3 = (ms + z1.M + 2) % 3 := by
    rw [Nat.add_mod (ms0 + z1.M), Nat.add_mod ms0, ← hmod_ms, ← Nat.add_mod ms, ← Nat.add_mod (ms + z1.M)]
  have hwin : ms0 + z1.M + 2 + 3 ≤ w0 - z1.R := Nat.le_trans (Nat.add_le_add_left (by decide : 5 ≤ 6) (ms0 + z1.M)) hb0
  have hge : ms + z1.M + 2 ≤ j := Nat.le_of_not_lt nc3
  obtain ⟨j0, hj0_ge, hj0_lt, hmodj⟩ := exists_mod3_window (ms0 + z1.M + 2) (w0 - z1.R) (ms + z1.M + 2) j hwin hge hm_shift
  have p2 : 2 ≤ j := Nat.le_trans (Nat.le_add_left 2 _) hge
  have p02 : 2 ≤ j0 := Nat.le_trans (Nat.le_add_left 2 _) hj0_ge
  have pw : j < w := Nat.lt_of_lt_of_le c4 (Nat.sub_le w z1.R)
  have p0w : j0 < w0 := Nat.lt_of_lt_of_le hj0_lt (Nat.sub_le w0 z1.R)
  have qL0 : z1.L ≤ ms0 := Nat.le_trans (Nat.le_add_right z1.L 6) ha0
  have qL : z1.L ≤ ms := Nat.le_trans (Nat.le_add_right z1.L 6) ha
  have g2 : ms + z1.M ≤ j - 2 := Nat.le_sub_of_add_le hge
  have g02 : ms0 + z1.M ≤ j0 - 2 := Nat.le_sub_of_add_le hj0_ge
  have g1 : ms + z1.M ≤ j - 1 := Nat.le_trans g2 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) j)
  have g01 : ms0 + z1.M ≤ j0 - 1 := Nat.le_trans g02 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) j0)
  have g0 : ms + z1.M ≤ j := Nat.le_trans (Nat.le_add_right _ 2) hge
  have g00 : ms0 + z1.M ≤ j0 := Nat.le_trans (Nat.le_add_right _ 2) hj0_ge
  have htr : tripleAt w (evalZone z1 w ms) j = tripleAt w0 (evalZone z1 w0 ms0) j0 :=
    tripleAt_eq_of_ge2 w w0 _ _ j j0 p2 pw p02 p0w
      (evalZone_reg4 z1 w0 ms0 w ms (j - 2) (j0 - 2) qL0 qL g2 (Nat.lt_of_le_of_lt (Nat.sub_le j 2) c4) g02 (Nat.lt_of_le_of_lt (Nat.sub_le j0 2) hj0_lt) (nat_mod3_sub j j0 2 p2 p02 hmodj))
      (evalZone_reg4 z1 w0 ms0 w ms (j - 1) (j0 - 1) qL0 qL g1 (Nat.lt_of_le_of_lt (Nat.sub_le j 1) c4) g01 (Nat.lt_of_le_of_lt (Nat.sub_le j0 1) hj0_lt) (nat_mod3_sub j j0 1 (Nat.le_of_succ_le p2) (Nat.le_of_succ_le p02) hmodj))
      (evalZone_reg4 z1 w0 ms0 w ms j j0 qL0 qL g0 c4 g00 hj0_lt hmodj)
  have r1 : j < w + 2 - z2.R := by rw [hR]; exact Nat.lt_of_lt_of_le c4 (Nat.sub_le_sub_right (Nat.le_add_right w 2) z1.R)
  have r2 : j0 < w0 + 2 - z2.R := by rw [hR]; exact Nat.lt_of_lt_of_le hj0_lt (Nat.sub_le_sub_right (Nat.le_add_right w0 2) z1.R)
  have hnxt : evalZone z2 (w + 2) ms j = evalZone z2 (w0 + 2) ms0 j0 :=
    evalZone_reg4 z2 (w0 + 2) ms0 (w + 2) ms j j0 (hL ▸ qL0) (hL ▸ qL) (hM ▸ g0) r1 (hM ▸ g00) r2 hmodj
  rw [htr] at hne ⊢
  rw [hnxt]
  exact hv0 j0 (Nat.lt_trans p0w (Nat.lt_add_of_pos_right (by decide))) hne

private theorem c5_j0_props (w0 w r j : Nat) (hc0 : r ≤ w0) (hc : r ≤ w) (hge : w - r ≤ j) (hj : j < w + 2) :
    let j0 := w0 + 2 - (w + 2 - j)
    j0 < w0 + 2 ∧ w0 - r ≤ j0 ∧ j0 + (w + 2) = j + (w0 + 2) ∧ j0 + w = j + w0 := by
  dsimp only; omega

private theorem zone_step_c5 (b : Nat) (z1 z2 : ZoneSpec) (w0 ms0 w ms j : Nat)
    (hL : z2.L = z1.L) (hM : z2.M = z1.M) (hR : z2.R = z1.R)
    (ha0 : z1.L + 6 ≤ ms0) (hb0 : ms0 + z1.M + 6 ≤ w0 - z1.R) (hc0 : z1.R ≤ w0)
    (ha : z1.L + 6 ≤ ms) (hb : ms + z1.M + 6 ≤ w - z1.R) (hc : z1.R ≤ w)
    (hmod_w : w % 3 = w0 % 3)
    (hv0 : ValidStep b w0 (evalZone z1 w0 ms0) (evalZone z2 (w0 + 2) ms0))
    (nc4 : ¬ j < w - z1.R) (hj : j < w + 2) (hne : tripleAt w (evalZone z1 w ms) j ≠ b) :
    evalZone z2 (w + 2) ms j = r30Bit (tripleAt w (evalZone z1 w ms) j) := by
  obtain ⟨_, qR0, _, _, _⟩ := buf_le_w z1.L z1.M z1.R ms0 w0 ha0 hb0
  obtain ⟨_, qR, _, _, _⟩ := buf_le_w z1.L z1.M z1.R ms w ha hb
  have qL0 : z1.L ≤ ms0 := Nat.le_trans (Nat.le_add_right z1.L 6) ha0
  have qL : z1.L ≤ ms := Nat.le_trans (Nat.le_add_right z1.L 6) ha
  have hge : w - z1.R ≤ j := Nat.le_of_not_lt nc4
  let j0 := w0 + 2 - (w + 2 - j)
  obtain ⟨hj0, hj0_ge, heq2, heq⟩ :
      j0 < w0 + 2 ∧ w0 - z1.R ≤ j0 ∧ j0 + (w + 2) = j + (w0 + 2) ∧ j0 + w = j + w0 :=
    c5_j0_props w0 w z1.R j hc0 hc hge hj
  have p1 : 2 ≤ j := Nat.le_trans (Nat.le_trans (Nat.le_add_left 2 _) qR) hge
  have p2 : 1 ≤ j := Nat.le_of_succ_le p1
  have p3 : 2 ≤ j0 := Nat.le_trans (Nat.le_trans (Nat.le_add_left 2 _) qR0) hj0_ge
  have p4 : 1 ≤ j0 := Nat.le_of_succ_le p3
  have sub_eq : ∀ d ≤ 2, (j0 - d) + w = (j - d) + w0 := fun d hd => by
    rw [← Nat.sub_add_comm (Nat.le_trans hd p3), heq, Nat.sub_add_comm (Nat.le_trans hd p1)]
  have a2 : w - z1.R - 2 ≤ j - 2 := Nat.sub_le_sub_right hge 2
  have a1 : w - z1.R - 2 ≤ j - 1 := Nat.le_trans a2 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) j)
  have a0 : w - z1.R - 2 ≤ j := Nat.le_trans (Nat.sub_le _ 2) hge
  have htr : tripleAt w (evalZone z1 w ms) j = tripleAt w0 (evalZone z1 w0 ms0) j0 := by
    unfold tripleAt
    simp only [p1, p2, p3, p4, ↓reduceIte]
    congr 1
    · exact evalZone_reg5_sub z1 w0 ms0 w ms (j - 2) (j0 - 2) qL0 qL qR0 qR hc0 hc hmod_w a2 (sub_eq 2 (Nat.le_refl 2))
    · exact evalZone_reg5_sub z1 w0 ms0 w ms (j - 1) (j0 - 1) qL0 qL qR0 qR hc0 hc hmod_w a1 (sub_eq 1 (by decide))
    · exact evalZone_reg5_sub z1 w0 ms0 w ms j j0 qL0 qL qR0 qR hc0 hc hmod_w a0 heq
  have r1 : ms0 + z2.M + 2 ≤ w0 + 2 - z2.R := by rw [hM, hR]; exact Nat.le_trans qR0 (Nat.sub_le_sub_right (Nat.le_add_right w0 2) z1.R)
  have r2 : ms + z2.M + 2 ≤ w + 2 - z2.R := by rw [hM, hR]; exact Nat.le_trans qR (Nat.sub_le_sub_right (Nat.le_add_right w 2) z1.R)
  have r3 : (w + 2) % 3 = (w0 + 2) % 3 := by rw [Nat.add_mod, hmod_w, ← Nat.add_mod]
  have r4 : w + 2 - z2.R - 2 ≤ j := by rw [hR, Nat.sub_right_comm, Nat.add_sub_cancel]; exact hge
  have hr := evalZone_reg5_sub z2 (w0 + 2) ms0 (w + 2) ms j j0 (hL ▸ qL0) (hL ▸ qL) r1 r2
    (hR ▸ Nat.le_trans hc0 (Nat.le_add_right w0 2)) (hR ▸ Nat.le_trans hc (Nat.le_add_right w 2)) r3 r4 heq2
  simp only [rowAt, hj, hj0, ↓reduceIte] at hr
  rw [htr] at hne ⊢
  rw [hr]
  exact hv0 j0 hj0 hne

/-- Lifting a verified `ValidStep b w0` at one canonical small `(w0, ms0)` with buffers at least 6
to every `(w, ms)` matching `(ms % 3, w % 3)` with buffers at least 6. -/
theorem zone_step_sound (b : Nat) (z1 z2 : ZoneSpec) (w0 ms0 w ms : Nat)
    (hL : z2.L = z1.L) (hM : z2.M = z1.M) (hR : z2.R = z1.R)
    (hbuf0 : z1.L + 6 ≤ ms0 ∧ ms0 + z1.M + 6 ≤ w0 - z1.R ∧ z1.R ≤ w0)
    (hbuf : z1.L + 6 ≤ ms ∧ ms + z1.M + 6 ≤ w - z1.R ∧ z1.R ≤ w)
    (hmod_ms : ms % 3 = ms0 % 3) (hmod_w : w % 3 = w0 % 3)
    (hv0 : ValidStep b w0 (evalZone z1 w0 ms0) (evalZone z2 (w0 + 2) ms0)) :
    ValidStep b w (evalZone z1 w ms) (evalZone z2 (w + 2) ms) := by
  obtain ⟨ha0, hb0, hc0⟩ := hbuf0
  obtain ⟨ha, hb, hc⟩ := hbuf
  intro j hj hne
  by_cases c1 : j < z1.L + 2
  · exact zone_step_c1 b z1 z2 w0 ms0 w ms j hL ha0 hb0 ha hb hv0 c1 hne
  · by_cases c2 : j < ms
    · exact zone_step_c2 b z1 z2 w0 ms0 w ms j hL ha0 hb0 ha hb hv0 c1 c2 hne
    · by_cases c3 : j < ms + z1.M + 2
      · exact zone_step_c3 b z1 z2 w0 ms0 w ms j hL hM hR ha0 hb0 ha hb hmod_ms hv0 c2 c3 hne
      · by_cases c4 : j < w - z1.R
        · exact zone_step_c4 b z1 z2 w0 ms0 w ms j hL hM hR ha0 hb0 ha hb hmod_ms hv0 c3 c4 hne
        · exact zone_step_c5 b z1 z2 w0 ms0 w ms j hL hM hR ha0 hb0 hc0 ha hb hc hmod_w hv0 c4 hj hne

private theorem bulkAt_triple_sum (b0 b1 b2 : Bool) (a : Nat) :
    (bulkAt b0 b1 b2 (a + 0)).toNat + (bulkAt b0 b1 b2 (a + 1)).toNat + (bulkAt b0 b1 b2 (a + 2)).toNat =
      b0.toNat + b1.toNat + b2.toNat := by
  have hm : a % 3 < 3 := Nat.mod_lt a (by decide)
  unfold bulkAt
  rw [Nat.add_zero, Nat.add_mod a 1 3, Nat.add_mod a 2 3]
  generalize a % 3 = r at hm
  match r, hm with
  | 0, _ => rfl
  | 1, _ =>
    change b1.toNat + b2.toNat + b0.toNat = b0.toNat + b1.toNat + b2.toNat
    rw [Nat.add_comm _ b0.toNat, Nat.add_assoc]
  | 2, _ =>
    change b2.toNat + b0.toNat + b1.toNat = b0.toNat + b1.toNat + b2.toNat
    rw [Nat.add_comm b2.toNat, Nat.add_assoc, Nat.add_comm b2.toNat, ← Nat.add_assoc]

theorem sumNat_bulk (a len : Nat) (b0 b1 b2 : Bool) :
    sumNat len (fun i => (bulkAt b0 b1 b2 (a + i)).toNat) =
      (len / 3) * (b0.toNat + b1.toNat + b2.toNat) + sumNat (len % 3) (fun i => (bulkAt b0 b1 b2 (a + i)).toNat) := by
  have hsplit : len = 3 * (len / 3) + len % 3 := (Nat.div_add_mod len 3).symm
  conv => lhs; rw [hsplit]
  rw [sumNat_add]
  have hp : ∀ i, (bulkAt b0 b1 b2 (a + (i + 3))).toNat = (bulkAt b0 b1 b2 (a + i)).toNat := fun i => by
    congr 1; exact bulkAt_mod3 b0 b1 b2 _ _ (by rw [← Nat.add_assoc, Nat.add_mod_right])
  have h1 := sumNat_period3 (len / 3) (fun i => (bulkAt b0 b1 b2 (a + i)).toNat) hp
  have h2 : sumNat (len % 3) (fun i => (bulkAt b0 b1 b2 (a + (3 * (len / 3) + i))).toNat) =
            sumNat (len % 3) (fun i => (bulkAt b0 b1 b2 (a + i)).toNat) :=
    sumNat_congr _ _ _ (fun i _ => by
      congr 1; exact bulkAt_mod3 b0 b1 b2 _ _ (by rw [Nat.add_left_comm a (3 * (len / 3)) i, Nat.mul_add_mod_self_left]))
  rw [h1, bulkAt_triple_sum, h2]

theorem evalZone_weight (z : ZoneSpec) (w ms : Nat)
    (h1 : z.L ≤ ms) (h2 : ms + z.M ≤ w - z.R) (h3 : z.R ≤ w) :
    rowWeight w (evalZone z w ms) = zoneWeightFast z w ms := by
  unfold rowWeight zoneWeightFast
  have hms_eq : z.L + (ms - z.L) = ms := Nat.add_sub_of_le h1
  have hwr_eq : z.L + (ms - z.L) + z.M + (w - z.R - (ms + z.M)) = w - z.R := by
    rw [hms_eq, Nat.add_sub_of_le h2]
  have htot : z.L + (ms - z.L) + z.M + (w - z.R - (ms + z.M)) + z.R = w := by
    rw [hwr_eq, Nat.sub_add_cancel h3]
  conv => lhs; arg 1; rw [← htot]
  rw [sumNat_add, sumNat_add, sumNat_add, sumNat_add]
  have s1 : sumNat z.L (fun j => (evalZone z w ms j).toNat) = popcountBits z.L z.lBits := by
    rw [popcountBits_eq_sumNat]
    exact sumNat_congr _ _ _ (fun j hj => by simp only [evalZone, hj, ↓reduceIte])
  have s2 : sumNat (ms - z.L) (fun i => (evalZone z w ms (z.L + i)).toNat) =
            (ms - z.L) / 3 * (z.bL0.toNat + z.bL1.toNat + z.bL2.toNat) +
            sumNat ((ms - z.L) % 3) (fun i => (bulkAt z.bL0 z.bL1 z.bL2 (z.L + i)).toNat) := by
    rw [← sumNat_bulk z.L (ms - z.L)]
    exact sumNat_congr _ _ _ (fun i hi => by
      have hlt : z.L + i < ms := by have := Nat.add_lt_add_left hi z.L; rwa [hms_eq] at this
      simp only [evalZone, Nat.not_lt.mpr (Nat.le_add_right z.L i), hlt, ↓reduceIte])
  have s3 : sumNat z.M (fun i => (evalZone z w ms (z.L + (ms - z.L) + i)).toNat) = popcountBits z.M z.mBits := by
    rw [hms_eq, popcountBits_eq_sumNat]
    exact sumNat_congr _ _ _ (fun i hi => by
      simp only [evalZone, Nat.not_lt.mpr (Nat.le_trans h1 (Nat.le_add_right ms i)),
                 Nat.not_lt.mpr (Nat.le_add_right ms i), Nat.add_lt_add_left hi ms, ↓reduceIte,
                 Nat.add_sub_cancel_left])
  have s4 : sumNat (w - z.R - (ms + z.M)) (fun i => (evalZone z w ms (z.L + (ms - z.L) + z.M + i)).toNat) =
            (w - z.R - (ms + z.M)) / 3 * (z.bR0.toNat + z.bR1.toNat + z.bR2.toNat) +
            sumNat ((w - z.R - (ms + z.M)) % 3) (fun i => (bulkAt z.bR0 z.bR1 z.bR2 (ms + z.M + i)).toNat) := by
    rw [hms_eq, ← sumNat_bulk (ms + z.M) (w - z.R - (ms + z.M))]
    exact sumNat_congr _ _ _ (fun i hi => by
      have hgeM : ms + z.M ≤ ms + z.M + i := Nat.le_add_right _ i
      have hltR : ms + z.M + i < w - z.R := by have := Nat.add_lt_add_left hi (ms + z.M); rwa [Nat.add_sub_of_le h2] at this
      simp only [evalZone, Nat.not_lt.mpr (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right ms z.M) hgeM)),
                 Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right ms z.M) hgeM),
                 Nat.not_lt.mpr hgeM, hltR, ↓reduceIte])
  have s5 : sumNat z.R (fun i => (evalZone z w ms (z.L + (ms - z.L) + z.M + (w - z.R - (ms + z.M)) + i)).toNat) =
            popcountBits z.R z.rBits := by
    rw [hwr_eq, popcountBits_eq_sumNat, ← sumNat_rev z.R (fun i => (z.rBits.testBit i).toNat)]
    exact sumNat_congr _ _ _ (fun i hi => by
      have hgeR : w - z.R ≤ w - z.R + i := Nat.le_add_right _ i
      have hgeM : ms + z.M ≤ w - z.R + i := Nat.le_trans h2 hgeR
      have hltW : w - z.R + i < w := by have := Nat.add_lt_add_left hi (w - z.R); rwa [Nat.sub_add_cancel h3] at this
      have hsub : w - 1 - (w - z.R + i) = z.R - 1 - i := by
        rw [Nat.sub_right_comm w 1, Nat.sub_add_eq, Nat.sub_sub_self h3, Nat.sub_right_comm z.R i 1]
      simp only [evalZone, Nat.not_lt.mpr (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right ms z.M) hgeM)),
                 Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right ms z.M) hgeM),
                 Nat.not_lt.mpr hgeM, Nat.not_lt.mpr hgeR, hltW, ↓reduceIte, hsub])
  rw [s1, s2, s3, s4, s5]
  unfold zoneConstWt zoneBulkLWt zoneBulkRWt; omega

theorem evalTwoZone_weight (z : ZoneSpec) (w : Nat) (h1 : z.L + z.R ≤ w) :
    rowWeight w (evalTwoZone z w) = twoZoneWeightFast z w := by
  unfold rowWeight twoZoneWeightFast zoneBulkLWt
  have hLwr : z.L ≤ w - z.R := Nat.le_sub_of_add_le h1
  have hRw : z.R ≤ w := Nat.le_trans (Nat.le_add_left z.R z.L) h1
  have hwr_eq : z.L + (w - z.R - z.L) = w - z.R := Nat.add_sub_of_le hLwr
  have htot : z.L + (w - z.R - z.L) + z.R = w := by rw [hwr_eq, Nat.sub_add_cancel hRw]
  conv => lhs; arg 1; rw [← htot]
  rw [sumNat_add, sumNat_add]
  have s1 : sumNat z.L (fun j => (evalTwoZone z w j).toNat) = popcountBits z.L z.lBits := by
    rw [popcountBits_eq_sumNat]
    exact sumNat_congr _ _ _ (fun j hj => by simp only [evalTwoZone, hj, ↓reduceIte])
  have s2 : sumNat (w - z.R - z.L) (fun i => (evalTwoZone z w (z.L + i)).toNat) =
            (w - z.R - z.L) / 3 * (z.bL0.toNat + z.bL1.toNat + z.bL2.toNat) +
            sumNat ((w - z.R - z.L) % 3) (fun i => (bulkAt z.bL0 z.bL1 z.bL2 (z.L + i)).toNat) := by
    rw [← sumNat_bulk z.L (w - z.R - z.L)]
    exact sumNat_congr _ _ _ (fun i hi => by
      have hlt : z.L + i < w - z.R := by have := Nat.add_lt_add_left hi z.L; rwa [hwr_eq] at this
      simp only [evalTwoZone, Nat.not_lt.mpr (Nat.le_add_right z.L i), hlt, ↓reduceIte])
  have s3 : sumNat z.R (fun i => (evalTwoZone z w (z.L + (w - z.R - z.L) + i)).toNat) =
            popcountBits z.R z.rBits := by
    rw [hwr_eq, popcountBits_eq_sumNat, ← sumNat_rev z.R (fun i => (z.rBits.testBit i).toNat)]
    exact sumNat_congr _ _ _ (fun i hi => by
      have hgeR : w - z.R ≤ w - z.R + i := Nat.le_add_right _ i
      have hltW : w - z.R + i < w := by have := Nat.add_lt_add_left hi (w - z.R); rwa [Nat.sub_add_cancel hRw] at this
      have hsub : w - 1 - (w - z.R + i) = z.R - 1 - i := by
        rw [Nat.sub_right_comm w 1, Nat.sub_add_eq, Nat.sub_sub_self hRw, Nat.sub_right_comm z.R i 1]
      simp only [evalTwoZone, Nat.not_lt.mpr (Nat.le_trans hLwr hgeR), Nat.not_lt.mpr hgeR, hltW, ↓reduceIte, hsub])
  rw [s1, s2, s3, ← Nat.add_assoc]

theorem twoZoneWeightFast_linear (z : ZoneSpec) (w0 dw : Nat) (h1 : z.L + z.R ≤ w0) :
    twoZoneWeightFast z (w0 + 3 * dw) = twoZoneWeightFast z w0 + dw * zoneBulkLWt z := by
  unfold twoZoneWeightFast
  have hsub : w0 + 3 * dw - z.R - z.L = (w0 - z.R - z.L) + 3 * dw := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm z.R z.L, Nat.sub_add_comm h1]
  rw [hsub, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_mul_mod_self_left, Nat.add_mul]
  omega

theorem zoneWeightFast_linear (z : ZoneSpec) (w0 ms0 dw dm : Nat)
    (h1 : z.L ≤ ms0) (h2 : ms0 + z.M ≤ w0 - z.R) (h3 : z.R ≤ w0) (h4 : dm ≤ dw) :
    zoneWeightFast z (w0 + 3 * dw) (ms0 + 3 * dm) =
      zoneWeightFast z w0 ms0 + dm * zoneBulkLWt z + (dw - dm) * zoneBulkRWt z := by
  unfold zoneWeightFast
  have hsub1 : ms0 + 3 * dm - z.L = (ms0 - z.L) + 3 * dm := Nat.sub_add_comm h1
  have hsub2 : w0 + 3 * dw - z.R - (ms0 + 3 * dm + z.M) = (w0 - z.R - (ms0 + z.M)) + 3 * (dw - dm) := by
    rw [Nat.sub_add_comm h3, Nat.add_right_comm ms0 (3 * dm) z.M,
        show 3 * dw = 3 * (dw - dm) + 3 * dm by rw [← Nat.mul_add, Nat.sub_add_cancel h4],
        ← Nat.add_assoc, Nat.add_sub_add_right, Nat.sub_add_comm h2]
  have hmod : ∀ i, bulkAt z.bR0 z.bR1 z.bR2 (ms0 + 3 * dm + z.M + i) = bulkAt z.bR0 z.bR1 z.bR2 (ms0 + z.M + i) :=
    fun i => bulkAt_mod3 _ _ _ _ _ (by
      rw [Nat.add_right_comm ms0 (3 * dm) z.M, Nat.add_right_comm (ms0 + z.M) (3 * dm) i, Nat.add_mul_mod_self_left])
  have hR : sumNat ((w0 - z.R - (ms0 + z.M)) % 3) (fun i => (bulkAt z.bR0 z.bR1 z.bR2 (ms0 + 3 * dm + z.M + i)).toNat) =
            sumNat ((w0 - z.R - (ms0 + z.M)) % 3) (fun i => (bulkAt z.bR0 z.bR1 z.bR2 (ms0 + z.M + i)).toNat) :=
    sumNat_congr _ _ _ (fun i _ => by rw [hmod i])
  rw [hsub1, hsub2, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_mul_mod_self_left, hR,
      Nat.add_mul, Nat.add_mul]
  omega

theorem evalZone_eq_twoZone (z : ZoneSpec) (w ms msMod : Nat)
    (hmod : ms % 3 = msMod % 3) (hheal : isHealedZone z msMod = true)
    (_h1 : z.L ≤ ms) (h2 : ms + z.M ≤ w - z.R) :
    ∀ j, evalZone z w ms j = evalTwoZone z w j := by
  unfold isHealedZone at hheal
  simp only [Bool.and_eq_true, beq_iff_eq] at hheal
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hm⟩ := hheal
  intro j
  unfold evalZone evalTwoZone
  by_cases hL : j < z.L
  · simp only [hL, ↓reduceIte]
  · by_cases hms : j < ms
    · simp only [hL, hms, Nat.lt_of_lt_of_le hms (Nat.le_trans (Nat.le_add_right ms z.M) h2), ↓reduceIte]
    · by_cases hM : j < ms + z.M
      · have hmsle : ms ≤ j := Nat.le_of_not_lt hms
        simp only [hL, hms, hM, Nat.lt_of_lt_of_le hM h2, ↓reduceIte]
        have hu := Rule30StripCertificates.allBelow_spec hm (j - ms) (Nat.sub_lt_left_of_lt_add hmsle hM)
        rw [beq_iff_eq.mp hu]
        exact bulkAt_mod3 _ _ _ (msMod + (j - ms)) j (by
          rw [Nat.add_mod, ← hmod, ← Nat.add_mod, Nat.add_sub_of_le hmsle])
      · by_cases hR : j < w - z.R
        · simp only [hL, hms, hM, hR, ↓reduceIte, hb0, hb1, hb2]
        · simp only [hL, hms, hM, hR, ↓reduceIte]

private theorem concat_zone_c2 (zL zR z0 : ZoneSpec) (wL0 gap wR0 ms0 wL wR ms j : Nat)
    (hLL : zL.L = z0.L)
    (b0a : z0.L + 3 ≤ wL0 - zL.R) (b0b : wL0 - zL.R ≤ ms0) (bb : wL - zL.R ≤ ms)
    (h0 : ∀ j0 < wL0 + gap + wR0, concatRow wL0 gap (evalTwoZone zL wL0) (evalTwoZone zR wR0) j0 = evalZone z0 (wL0 + gap + wR0) ms0 j0)
    (nc1 : ¬ j < z0.L) (c2 : j < wL - zL.R) :
    concatRow wL gap (evalTwoZone zL wL) (evalTwoZone zR wR) j = evalZone z0 (wL + gap + wR) ms j := by
  obtain ⟨j0, hj0_ge, hj0_lt, hmodj⟩ := exists_mod3_window z0.L (wL0 - zL.R) z0.L j b0a (Nat.le_of_not_lt nc1) rfl
  have p4 : j0 < wL0 := Nat.lt_of_lt_of_le hj0_lt (Nat.sub_le wL0 zL.R)
  have p0 : j0 < wL0 + gap + wR0 := Nat.lt_of_lt_of_le p4 (Nat.le_trans (Nat.le_add_right wL0 gap) (Nat.le_add_right _ wR0))
  have p1 : j < ms := Nat.lt_of_lt_of_le c2 bb
  have p2 : j < wL := Nat.lt_of_lt_of_le c2 (Nat.sub_le wL zL.R)
  have p7 : ¬ j0 < z0.L := Nat.not_lt.mpr hj0_ge
  have p8 : j0 < ms0 := Nat.lt_of_lt_of_le hj0_lt b0b
  have h := h0 j0 p0
  unfold concatRow evalTwoZone evalZone at h ⊢
  simp only [nc1, c2, hj0_lt, p1, p2, hLL ▸ nc1, p4, hLL ▸ p7, p7, p8, ↓reduceIte] at h ⊢
  rw [bulkAt_mod3 _ _ _ j j0 hmodj, h, bulkAt_mod3 _ _ _ j0 j hmodj.symm]

private theorem c2b_j0_props (wL0 wL r j : Nat) (b0e : r ≤ wL0) (be : r ≤ wL) (hge : wL - r ≤ j) (hj : j < wL) :
    let j0 := wL0 - (wL - j)
    j0 < wL0 ∧ wL0 - r ≤ j0 ∧ j0 + wL = j + wL0 ∧ wL - 1 - j = wL0 - 1 - j0 := by
  dsimp only; omega

private theorem c2b_j0_lt_ms0 (j j0 wL wL0 ms ms0 : Nat)
    (heq : j0 + wL = j + wL0) (hshift : wL + ms0 = wL0 + ms) (h : j < ms) : j0 < ms0 := by omega

private theorem concat_zone_c2b (zL zR z0 : ZoneSpec) (wL0 gap wR0 ms0 wL wR ms j : Nat)
    (hLL : zL.L = z0.L) (hshift : wL + ms0 = wL0 + ms)
    (b0a : z0.L + 3 ≤ wL0 - zL.R) (b0e : zL.R ≤ wL0) (bc : ms ≤ wL) (be : zL.R ≤ wL)
    (hmod_L : wL % 3 = wL0 % 3)
    (h0 : ∀ j0 < wL0 + gap + wR0, concatRow wL0 gap (evalTwoZone zL wL0) (evalTwoZone zR wR0) j0 = evalZone z0 (wL0 + gap + wR0) ms0 j0)
    (nc1 : ¬ j < z0.L) (nc2 : ¬ j < wL - zL.R) (c2b : j < ms) :
    concatRow wL gap (evalTwoZone zL wL) (evalTwoZone zR wR) j = evalZone z0 (wL + gap + wR) ms j := by
  have p1 : j < wL := Nat.lt_of_lt_of_le c2b bc
  let j0 := wL0 - (wL - j)
  obtain ⟨p4, h6, heq, peq⟩ : j0 < wL0 ∧ wL0 - zL.R ≤ j0 ∧ j0 + wL = j + wL0 ∧ wL - 1 - j = wL0 - 1 - j0 :=
    c2b_j0_props wL0 wL zL.R j b0e be (Nat.le_of_not_lt nc2) p1
  have hmodj : j % 3 = j0 % 3 := nat_mod3_add_eq j j0 wL wL0 hmod_L heq
  have p0 : j0 < wL0 + gap + wR0 := Nat.lt_of_lt_of_le p4 (Nat.le_trans (Nat.le_add_right wL0 gap) (Nat.le_add_right _ wR0))
  have p7 : ¬ j0 < z0.L := Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right z0.L 3) b0a) h6)
  have p8 : j0 < ms0 := c2b_j0_lt_ms0 j j0 wL wL0 ms ms0 heq hshift c2b
  have h := h0 j0 p0
  unfold concatRow evalTwoZone evalZone at h ⊢
  simp only [nc1, nc2, c2b, p1, hLL ▸ nc1, p4, hLL ▸ p7, Nat.not_lt.mpr h6, p7, p8, ↓reduceIte] at h ⊢
  rw [peq, h, bulkAt_mod3 _ _ _ j0 j hmodj.symm]

private theorem concat_zone_c3 (zL zR z0 : ZoneSpec) (wL0 gap wR0 ms0 wL wR ms j : Nat)
    (hLL : zL.L = z0.L) (hRR : zR.R = z0.R) (hshift : wL + ms0 = wL0 + ms)
    (b0a : z0.L + 3 ≤ wL0 - zL.R) (b0b : wL0 - zL.R ≤ ms0)
    (b0d : ms0 + z0.M + 3 ≤ wL0 + gap + wR0 - z0.R) (b0g : z0.R ≤ wR0)
    (bd : ms + z0.M + 3 ≤ wL + gap + wR - z0.R) (bg : z0.R ≤ wR)
    (h0 : ∀ j0 < wL0 + gap + wR0, concatRow wL0 gap (evalTwoZone zL wL0) (evalTwoZone zR wR0) j0 = evalZone z0 (wL0 + gap + wR0) ms0 j0)
    (nc1 : ¬ j < z0.L) (nc2 : ¬ j < wL - zL.R) (nc2b : ¬ j < ms) (c3 : j < ms + z0.M) :
    concatRow wL gap (evalTwoZone zL wL) (evalTwoZone zR wR) j = evalZone z0 (wL + gap + wR) ms j := by
  have hms_le : ms ≤ j := Nat.le_of_not_lt nc2b
  let u := j - ms
  have hj_eq : j = ms + u := (Nat.add_sub_of_le hms_le).symm
  let j0 := ms0 + u
  have hu_lt : u < z0.M := Nat.sub_lt_left_of_lt_add hms_le c3
  have p3 : j0 < ms0 + z0.M := Nat.add_lt_add_left hu_lt ms0
  have p0 : j0 < wL0 + gap + wR0 :=
    Nat.lt_of_lt_of_le p3 (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_trans b0d (Nat.sub_le _ z0.R)))
  have p1 : ¬ j0 < z0.L := Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right z0.L 3) (Nat.le_trans b0a b0b)) (Nat.le_add_right ms0 u))
  have p2 : ¬ j0 < ms0 := Nat.not_lt.mpr (Nat.le_add_right ms0 u)
  have p4 : j0 - ms0 = u := Nat.add_sub_cancel_left ms0 u
  have heqL : j0 + wL = j + wL0 := by
    have : j0 + wL = (wL + ms0) + u := by dsimp only [j0]; rw [Nat.add_right_comm ms0 u wL, Nat.add_comm ms0 wL]
    rw [this, hshift, Nat.add_assoc wL0 ms u, ← hj_eq, Nat.add_comm]
  have h := h0 j0 p0
  unfold concatRow evalTwoZone evalZone at h ⊢
  simp only [nc1, nc2b, c3, p1, p2, p3, p4, ↓reduceIte] at h ⊢
  rw [← h]
  by_cases hwL : j < wL
  · have q1 : j0 < wL0 := nat_lt_of_add_eq j j0 wL wL0 hwL heqL
    have q4 : ¬ j0 < wL0 - zL.R := Nat.not_lt.mpr (Nat.le_trans b0b (Nat.le_add_right ms0 u))
    have qe : wL - 1 - j = wL0 - 1 - j0 := nat_sub1_eq_of_add_eq j j0 wL wL0 hwL heqL
    simp only [hwL, q1, hLL ▸ nc1, hLL ▸ p1, nc2, q4, ↓reduceIte, qe]
  · have hgeL : wL ≤ j := Nat.le_of_not_lt hwL
    have hgeL0 : wL0 ≤ j0 := Nat.le_of_not_lt (fun h => hwL (nat_lt_of_add_eq j0 j wL0 wL h heqL.symm))
    have q1 : ¬ j0 < wL0 := Nat.not_lt.mpr hgeL0
    have hsubL : j - wL = j0 - wL0 := by
      have : (j - wL) + wL + wL0 = (j0 - wL0) + wL0 + wL := by
        rw [Nat.sub_add_cancel hgeL, Nat.sub_add_cancel hgeL0, ← heqL, Nat.add_comm]
      exact Nat.add_right_cancel (Nat.add_right_cancel (by rwa [Nat.add_right_comm (j0 - wL0) wL0 wL] at this))
    by_cases hgap : j < wL + gap
    · have q2 : j0 < wL0 + gap := nat_lt_add_of_add_eq j j0 wL wL0 gap hgap heqL
      simp only [hwL, hgap, q1, q2, ↓reduceIte]
    · have hgeG : wL + gap ≤ j := Nat.le_of_not_lt hgap
      have hgeG0 : wL0 + gap ≤ j0 := Nat.le_of_not_lt (fun h => hgap (nat_lt_add_of_add_eq j0 j wL0 wL gap h heqL.symm))
      have q2 : ¬ j0 < wL0 + gap := Nat.not_lt.mpr hgeG0
      have qe : j - (wL + gap) = j0 - (wL0 + gap) := by rw [← Nat.sub_sub, hsubL, Nat.sub_sub]
      simp only [hwL, hgap, q1, q2, ↓reduceIte]
      by_cases hRL : j - (wL + gap) < zR.L
      · simp only [qe ▸ hRL, ↓reduceIte, qe]
      · have hltR : j < wL + gap + (wR - zR.R) := by
          rw [hRR, ← Nat.add_sub_assoc bg]; exact Nat.lt_of_lt_of_le c3 (Nat.le_trans (Nat.le_add_right _ 3) bd)
        have hltR0 : j0 < wL0 + gap + (wR0 - zR.R) := by
          rw [hRR, ← Nat.add_sub_assoc b0g]; exact Nat.lt_of_lt_of_le p3 (Nat.le_trans (Nat.le_add_right _ 3) b0d)
        have q4 : j - (wL + gap) < wR - zR.R := Nat.sub_lt_left_of_lt_add hgeG hltR
        have q5 : j0 - (wL0 + gap) < wR0 - zR.R := Nat.sub_lt_left_of_lt_add hgeG0 hltR0
        simp only [hRL, qe ▸ hRL, q4, q5, ↓reduceIte]
        rw [qe]

private theorem concat_zone_c4 (zL zR z0 : ZoneSpec) (wL0 gap wR0 ms0 wL wR ms j : Nat)
    (hRR : zR.R = z0.R) (hshift : wL + ms0 = wL0 + ms)
    (b0a : z0.L + 3 ≤ wL0 - zL.R) (b0b : wL0 - zL.R ≤ ms0)
    (b0d : ms0 + z0.M + 3 ≤ wL0 + gap + wR0 - z0.R) (b0f : ms0 + z0.M ≥ wL0 + gap + zR.L) (b0g : z0.R ≤ wR0)
    (bf : ms + z0.M ≥ wL + gap + zR.L) (bg : z0.R ≤ wR)
    (hmod_L : wL % 3 = wL0 % 3)
    (h0 : ∀ j0 < wL0 + gap + wR0, concatRow wL0 gap (evalTwoZone zL wL0) (evalTwoZone zR wR0) j0 = evalZone z0 (wL0 + gap + wR0) ms0 j0)
    (nc1 : ¬ j < z0.L) (nc2b : ¬ j < ms) (nc3 : ¬ j < ms + z0.M) (c4 : j < wL + gap + wR - z0.R) :
    concatRow wL gap (evalTwoZone zL wL) (evalTwoZone zR wR) j = evalZone z0 (wL + gap + wR) ms j := by
  have hmod_ms : ms % 3 = ms0 % 3 := nat_mod3_add_eq ms ms0 wL wL0 hmod_L (by rw [Nat.add_comm ms0 wL, hshift, Nat.add_comm])
  have hm_m : (ms0 + z0.M) % 3 = (ms + z0.M) % 3 := by rw [Nat.add_mod, ← hmod_ms, ← Nat.add_mod]
  have hgeM : ms + z0.M ≤ j := Nat.le_of_not_lt nc3
  obtain ⟨j0, hj0_ge, hj0_lt, hmodj⟩ := exists_mod3_window (ms0 + z0.M) (wL0 + gap + wR0 - z0.R) (ms + z0.M) j b0d hgeM hm_m
  have hgeG : wL + gap + zR.L ≤ j := Nat.le_trans bf hgeM
  have hgeG0 : wL0 + gap + zR.L ≤ j0 := Nat.le_trans b0f hj0_ge
  have hgeWG : wL + gap ≤ j := Nat.le_trans (Nat.le_add_right _ zR.L) hgeG
  have hgeWG0 : wL0 + gap ≤ j0 := Nat.le_trans (Nat.le_add_right _ zR.L) hgeG0
  have hmod_r : (j - (wL + gap)) % 3 = (j0 - (wL0 + gap)) % 3 :=
    nat_mod3_sub2 j j0 (wL + gap) (wL0 + gap) hgeWG hgeWG0 hmodj (by rw [Nat.add_mod, hmod_L, ← Nat.add_mod])
  have p0 : j0 < wL0 + gap + wR0 := Nat.lt_of_lt_of_le hj0_lt (Nat.sub_le _ z0.R)
  have p1 : ¬ j < wL := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right wL gap) hgeWG)
  have p2 : ¬ j < wL + gap := Nat.not_lt.mpr hgeWG
  have p3 : ¬ j - (wL + gap) < zR.L := Nat.not_lt.mpr (Nat.le_sub_of_add_le (by rwa [Nat.add_comm]))
  have p4 : j - (wL + gap) < wR - zR.R := by rw [hRR]; exact Nat.sub_lt_left_of_lt_add hgeWG (by rwa [← Nat.add_sub_assoc bg])
  have p5 : ¬ j0 < wL0 := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right wL0 gap) hgeWG0)
  have p6 : ¬ j0 < wL0 + gap := Nat.not_lt.mpr hgeWG0
  have p7 : ¬ j0 - (wL0 + gap) < zR.L := Nat.not_lt.mpr (Nat.le_sub_of_add_le (by rwa [Nat.add_comm]))
  have p8 : j0 - (wL0 + gap) < wR0 - zR.R := by rw [hRR]; exact Nat.sub_lt_left_of_lt_add hgeWG0 (by rwa [← Nat.add_sub_assoc b0g])
  have p11 : ¬ j0 < ms0 + z0.M := Nat.not_lt.mpr hj0_ge
  have p10 : ¬ j0 < ms0 := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right ms0 z0.M) hj0_ge)
  have p9 : ¬ j0 < z0.L := Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right z0.L 3) (Nat.le_trans b0a b0b)) (Nat.le_trans (Nat.le_add_right ms0 z0.M) hj0_ge))
  have h := h0 j0 p0
  unfold concatRow evalTwoZone evalZone at h ⊢
  simp only [nc1, nc2b, nc3, c4, hj0_lt, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, ↓reduceIte] at h ⊢
  rw [bulkAt_mod3 _ _ _ (j - (wL + gap)) (j0 - (wL0 + gap)) hmod_r, h, bulkAt_mod3 _ _ _ j0 j hmodj.symm]

private theorem c5_concat_props (A B A0 B0 r j : Nat) (hB : r ≤ B) (hB0 : r ≤ B0)
    (hge : A + B - r ≤ j) (hj : j < A + B) :
    let j0 := (A0 + B0) - (A + B - j)
    j0 < A0 + B0 ∧ A0 + B0 - r ≤ j0 ∧
    B - 1 - (j - A) = B0 - 1 - (j0 - A0) ∧
    A + B - 1 - j = A0 + B0 - 1 - j0 := by
  dsimp only; omega

private theorem concat_zone_c5 (zL zR z0 : ZoneSpec) (wL0 gap wR0 ms0 wL wR ms j : Nat)
    (hRR : zR.R = z0.R)
    (b0a : z0.L + 3 ≤ wL0 - zL.R) (b0b : wL0 - zL.R ≤ ms0)
    (b0d : ms0 + z0.M + 3 ≤ wL0 + gap + wR0 - z0.R) (b0f : ms0 + z0.M ≥ wL0 + gap + zR.L) (b0g : z0.R ≤ wR0)
    (bf : ms + z0.M ≥ wL + gap + zR.L) (bg : z0.R ≤ wR)
    (h0 : ∀ j0 < wL0 + gap + wR0, concatRow wL0 gap (evalTwoZone zL wL0) (evalTwoZone zR wR0) j0 = evalZone z0 (wL0 + gap + wR0) ms0 j0)
    (nc1 : ¬ j < z0.L) (nc2b : ¬ j < ms) (nc3 : ¬ j < ms + z0.M) (nc4 : ¬ j < wL + gap + wR - z0.R) (hj : j < wL + gap + wR) :
    concatRow wL gap (evalTwoZone zL wL) (evalTwoZone zR wR) j = evalZone z0 (wL + gap + wR) ms j := by
  let j0 := (wL0 + gap + wR0) - (wL + gap + wR - j)
  obtain ⟨p15, hj0_geR, qe1, qe2⟩ :
      j0 < wL0 + gap + wR0 ∧ wL0 + gap + wR0 - z0.R ≤ j0 ∧
      wR - 1 - (j - (wL + gap)) = wR0 - 1 - (j0 - (wL0 + gap)) ∧
      wL + gap + wR - 1 - j = wL0 + gap + wR0 - 1 - j0 :=
    c5_concat_props (wL + gap) wR (wL0 + gap) wR0 z0.R j bg b0g (Nat.le_of_not_lt nc4) hj
  have hj0_geM : ms0 + z0.M ≤ j0 := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) b0d) hj0_geR
  have hgeG : wL + gap + zR.L ≤ j := Nat.le_trans bf (Nat.le_of_not_lt nc3)
  have hgeG0 : wL0 + gap + zR.L ≤ j0 := Nat.le_trans b0f hj0_geM
  have hgeWG : wL + gap ≤ j := Nat.le_trans (Nat.le_add_right _ zR.L) hgeG
  have hgeWG0 : wL0 + gap ≤ j0 := Nat.le_trans (Nat.le_add_right _ zR.L) hgeG0
  have p1 : ¬ j < wL := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right wL gap) hgeWG)
  have p2 : ¬ j < wL + gap := Nat.not_lt.mpr hgeWG
  have p3 : ¬ j - (wL + gap) < zR.L := Nat.not_lt.mpr (Nat.le_sub_of_add_le (by rwa [Nat.add_comm]))
  have p4 : ¬ j - (wL + gap) < wR - zR.R := Nat.not_lt.mpr (by rw [hRR]; exact Nat.le_sub_of_add_le (by rw [Nat.add_comm, ← Nat.add_sub_assoc bg]; exact Nat.le_of_not_lt nc4))
  have p5 : j - (wL + gap) < wR := Nat.sub_lt_left_of_lt_add hgeWG hj
  have p6 : ¬ j0 < wL0 := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right wL0 gap) hgeWG0)
  have p7 : ¬ j0 < wL0 + gap := Nat.not_lt.mpr hgeWG0
  have p8 : ¬ j0 - (wL0 + gap) < zR.L := Nat.not_lt.mpr (Nat.le_sub_of_add_le (by rwa [Nat.add_comm]))
  have p9 : ¬ j0 - (wL0 + gap) < wR0 - zR.R := Nat.not_lt.mpr (by rw [hRR]; exact Nat.le_sub_of_add_le (by rwa [Nat.add_comm, ← Nat.add_sub_assoc b0g]))
  have p10 : j0 - (wL0 + gap) < wR0 := Nat.sub_lt_left_of_lt_add hgeWG0 p15
  have p13 : ¬ j0 < ms0 + z0.M := Nat.not_lt.mpr hj0_geM
  have p12 : ¬ j0 < ms0 := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right ms0 z0.M) hj0_geM)
  have p11 : ¬ j0 < z0.L := Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right z0.L 3) (Nat.le_trans b0a b0b)) (Nat.le_trans (Nat.le_add_right ms0 z0.M) hj0_geM))
  have p14 : ¬ j0 < wL0 + gap + wR0 - z0.R := Nat.not_lt.mpr hj0_geR
  have h := h0 j0 p15
  unfold concatRow evalTwoZone evalZone at h ⊢
  simp only [nc1, nc2b, nc3, nc4, hj, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, ↓reduceIte] at h ⊢
  rw [qe1, h, qe2]

theorem concat_twoZone_eq_zone (zL zR z0 : ZoneSpec) (wL0 gap wR0 ms0 wL wR ms : Nat)
    (hLL : zL.L = z0.L) (hRR : zR.R = z0.R)
    (hshift : wL + ms0 = wL0 + ms)
    (hbuf0 : z0.L + 3 ≤ wL0 - zL.R ∧ wL0 - zL.R ≤ ms0 ∧ ms0 ≤ wL0 ∧ ms0 + z0.M + 3 ≤ wL0 + gap + wR0 - z0.R ∧
             zL.R ≤ wL0 ∧ ms0 + z0.M ≥ wL0 + gap + zR.L ∧ z0.R ≤ wR0)
    (hbuf : z0.L + 3 ≤ wL - zL.R ∧ wL - zL.R ≤ ms ∧ ms ≤ wL ∧ ms + z0.M + 3 ≤ wL + gap + wR - z0.R ∧
            zL.R ≤ wL ∧ ms + z0.M ≥ wL + gap + zR.L ∧ z0.R ≤ wR)
    (hmod_L : wL % 3 = wL0 % 3)
    (h0 : ∀ j0 < wL0 + gap + wR0, concatRow wL0 gap (evalTwoZone zL wL0) (evalTwoZone zR wR0) j0 = evalZone z0 (wL0 + gap + wR0) ms0 j0) :
    ∀ j < wL + gap + wR, concatRow wL gap (evalTwoZone zL wL) (evalTwoZone zR wR) j =
      evalZone z0 (wL + gap + wR) ms j := by
  obtain ⟨b0a, b0b, _, b0d, b0e, b0f, b0g⟩ := hbuf0
  obtain ⟨ba, bb, bc, bd, be, bf, bg⟩ := hbuf
  intro j hj
  by_cases c1 : j < z0.L
  · have p2 : j < wL0 := Nat.lt_of_lt_of_le c1 (Nat.le_trans (Nat.le_trans (Nat.le_add_right z0.L 3) b0a) (Nat.sub_le wL0 zL.R))
    have p1 : j < wL := Nat.lt_of_lt_of_le c1 (Nat.le_trans (Nat.le_trans (Nat.le_add_right z0.L 3) ba) (Nat.sub_le wL zL.R))
    have h := h0 j (Nat.lt_of_lt_of_le p2 (Nat.le_trans (Nat.le_add_right wL0 gap) (Nat.le_add_right _ wR0)))
    unfold concatRow evalTwoZone evalZone at h ⊢
    simp only [c1, p1, p2, hLL ▸ c1, ↓reduceIte] at h ⊢
    exact h
  · by_cases c2 : j < wL - zL.R
    · exact concat_zone_c2 zL zR z0 wL0 gap wR0 ms0 wL wR ms j hLL b0a b0b bb h0 c1 c2
    · by_cases c2b : j < ms
      · exact concat_zone_c2b zL zR z0 wL0 gap wR0 ms0 wL wR ms j hLL hshift b0a b0e bc be hmod_L h0 c1 c2 c2b
      · by_cases c3 : j < ms + z0.M
        · exact concat_zone_c3 zL zR z0 wL0 gap wR0 ms0 wL wR ms j hLL hRR hshift b0a b0b b0d b0g bd bg h0 c1 c2 c2b c3
        · by_cases c4 : j < wL + gap + wR - z0.R
          · exact concat_zone_c4 zL zR z0 wL0 gap wR0 ms0 wL wR ms j hRR hshift b0a b0b b0d b0f b0g bf bg hmod_L h0 c1 c2b c3 c4
          · exact concat_zone_c5 zL zR z0 wL0 gap wR0 ms0 wL wR ms j hRR b0a b0b b0d b0f b0g bf bg h0 c1 c2b c3 c4 hj

/-! ### Unified five-zone recursive witness engine -/

private theorem fz_T1_ge36 (C : Nat) (hC : 24 ≤ C) : 36 ≤ 2 * C - 12 := by
  exact Nat.le_sub_of_add_le (Nat.le_trans (by decide : 36 + 12 ≤ 2 * 24) (Nat.mul_le_mul_left 2 hC))

private theorem fz_mod3_sub_of_mod3 (a b : Nat) (h : b ≤ a) (ha : a % 3 = 0) (hb : b % 3 = 0) :
    (a - b) % 3 = 0 := by
  have h1 := Nat.div_add_mod (a - b) 3
  have h2 := Nat.add_sub_of_le h
  have h3 : (b + (a - b)) % 3 = 0 := by rw [h2]; exact ha
  rw [Nat.add_mod, hb, Nat.zero_add, Nat.mod_mod] at h3
  exact h3

private theorem fz_mod3_zero (C k : Nat) (hC : 24 ≤ C) (hC3 : C % 3 = 0) :
    fiveZoneT C k % 3 = 0 := by
  unfold fiveZoneT
  have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have h2 : 12 ≤ C * 2 ^ k := Nat.le_trans (by decide : 12 ≤ 24) (Nat.le_trans hC (Nat.le_mul_of_pos_right C h1))
  have h3 : (C * 2 ^ k) % 3 = 0 := by rw [Nat.mul_mod, hC3, Nat.zero_mul]
  exact fz_mod3_sub_of_mod3 (C * 2 ^ k) 12 h2 h3 rfl

private theorem fz_T1_mod3 (C : Nat) (hC : 24 ≤ C) (hC3 : C % 3 = 0) :
    (2 * C - 12) % 3 = 0 := by
  have h1 := fz_mod3_zero C 1 hC hC3
  unfold fiveZoneT at h1
  rwa [Nat.pow_one, Nat.mul_comm] at h1

private theorem fz_T1_le_Tk (C k : Nat) (hk : 1 ≤ k) : 2 * C - 12 ≤ fiveZoneT C k := by
  have h2k : 2 ≤ 2 ^ k := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  unfold fiveZoneT
  exact Nat.sub_le_sub_right (by rw [Nat.mul_comm 2 C]; exact Nat.mul_le_mul_left C h2k) 12

private theorem log2_div_fiveZoneT (C k t : Nat) (hC : 24 ≤ C) (_hk : 1 ≤ k)
    (hlo : fiveZoneT C k < t) (hhi : t ≤ fiveZoneT C (k + 1)) :
    Nat.log2 ((t + 11) / C) = k := by
  unfold fiveZoneT at hlo hhi
  have hCpos : 0 < C := Nat.lt_of_lt_of_le (by decide : 0 < 24) hC
  have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have h12 : 12 ≤ C * 2 ^ k := Nat.le_trans (by decide : 12 ≤ 24) (Nat.le_trans hC (Nat.le_mul_of_pos_right C hpos))
  have h12' : 12 ≤ C * 2 ^ (k + 1) := Nat.le_trans h12 (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)))
  have hmul1 : C * 2 ^ k ≤ t + 11 := by
    have : C * 2 ^ k - 12 + 12 ≤ t + 11 := by
      have hsucc : C * 2 ^ k - 12 + 1 ≤ t := hlo
      have := Nat.add_le_add_right hsucc 11
      rwa [Nat.add_assoc] at this
    rwa [Nat.sub_add_cancel h12] at this
  have hmul2 : t + 11 < C * 2 ^ (k + 1) := by
    have := Nat.add_le_add_right hhi 11
    have hlt : C * 2 ^ (k + 1) - 12 + 11 < C * 2 ^ (k + 1) - 12 + 12 := Nat.add_lt_add_left (by decide) _
    rw [Nat.sub_add_cancel h12'] at hlt
    exact Nat.lt_of_le_of_lt this hlt
  have h1 : 2 ^ k ≤ (t + 11) / C := (Nat.le_div_iff_mul_le hCpos).mpr (by rw [Nat.mul_comm]; exact hmul1)
  have h2 : (t + 11) / C < 2 ^ (k + 1) := (Nat.div_lt_iff_lt_mul hCpos).mpr (by rw [Nat.mul_comm]; exact hmul2)
  have hnz : (t + 11) / C ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hpos h1)
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hnz).mpr h2)) ((Nat.le_log2 hnz).mpr h1)

private theorem fiveZoneT_succ (C k : Nat) (hC : 24 ≤ C) :
    fiveZoneT C (k + 1) = 2 * fiveZoneT C k + 12 := by
  unfold fiveZoneT
  have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have h12 : 12 ≤ C * 2 ^ k := Nat.le_trans (by decide : 12 ≤ 24) (Nat.le_trans hC (Nat.le_mul_of_pos_right C hpos))
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (C * 2 ^ k) 2, Nat.mul_sub_left_distrib]
  have h24 : 2 * 12 ≤ 2 * (C * 2 ^ k) := Nat.mul_le_mul_left 2 h12
  exact (Nat.eq_sub_of_add_eq (by
    rw [Nat.add_assoc, show 12 + 12 = 2 * 12 by rfl, Nat.sub_add_cancel h24])).symm

private theorem fiveZoneRow_le (C shift msOff : Nat) (base : Nat → Nat) (zone : Nat → ZoneSpec)
    (hC : 24 ≤ C) (hshift : shift ≤ 4) (t j : Nat) (ht : t ≤ 2 * C - 12) :
    fiveZoneRow C shift msOff base zone hC hshift t j = (base t).testBit j := by
  rw [fiveZoneRow]; simp only [ht, ↓reduceDIte]

private theorem fiveZoneRow_concat (C shift msOff : Nat) (base : Nat → Nat) (zone : Nat → ZoneSpec)
    (hC : 24 ≤ C) (hshift : shift ≤ 4) (k s j : Nat) (hk : 1 ≤ k) (hs1 : 1 ≤ s) (hs2 : s ≤ fiveZoneT C k - 5) :
    fiveZoneRow C shift msOff base zone hC hshift (fiveZoneT C k + s) j =
      concatRow (2 * (shift + s) + 1) (2 * fiveZoneT C k - 2 * shift - 1 - 2 * s)
        (fiveZoneRow C shift msOff base zone hC hshift (shift + s))
        (fiveZoneRow C shift msOff base zone hC hshift s) j := by
  have hTk : 2 * C - 12 ≤ fiveZoneT C k := fz_T1_le_Tk C k hk
  have hTnext := fiveZoneT_succ C k hC
  have h5 : 5 ≤ fiveZoneT C k := Nat.le_trans (Nat.le_trans (by decide : 5 ≤ 36) (fz_T1_ge36 C hC)) hTk
  have hlo : fiveZoneT C k < fiveZoneT C k + s := Nat.lt_add_of_pos_right hs1
  have hle_conc : fiveZoneT C k + s ≤ 2 * fiveZoneT C k - 5 := by
    rw [Nat.two_mul, Nat.add_sub_assoc h5]; exact Nat.add_le_add_left hs2 _
  have hhi : fiveZoneT C k + s ≤ fiveZoneT C (k + 1) := by
    rw [hTnext]; exact Nat.le_trans hle_conc (Nat.le_trans (Nat.sub_le _ 5) (Nat.le_add_right _ 12))
  have hnotle : ¬ (fiveZoneT C k + s ≤ 2 * C - 12) := Nat.not_le.mpr (Nat.lt_of_le_of_lt hTk hlo)
  have hlog : Nat.log2 ((fiveZoneT C k + s + 11) / C) = k :=
    log2_div_fiveZoneT C k (fiveZoneT C k + s) hC hk hlo hhi
  rw [fiveZoneRow]
  simp only [hnotle, ↓reduceDIte, hlog, hle_conc, Nat.add_sub_cancel_left]

private theorem fiveZoneRow_zone (C shift msOff : Nat) (base : Nat → Nat) (zone : Nat → ZoneSpec)
    (hC : 24 ≤ C) (hshift : shift ≤ 4) (k i j : Nat) (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ 17) :
    fiveZoneRow C shift msOff base zone hC hshift (2 * fiveZoneT C k - 5 + i) j =
      evalZone (zone i) (4 * fiveZoneT C k - 9 + 2 * i) (2 * fiveZoneT C k - msOff) j := by
  have hTk : 2 * C - 12 ≤ fiveZoneT C k := fz_T1_le_Tk C k hk
  have hTnext := fiveZoneT_succ C k hC
  have h36 : 36 ≤ fiveZoneT C k := Nat.le_trans (fz_T1_ge36 C hC) hTk
  have h5 : 5 ≤ fiveZoneT C k := Nat.le_trans (by decide : 5 ≤ 36) h36
  have h2_5 : 5 ≤ 2 * fiveZoneT C k := Nat.le_trans h5 (Nat.le_mul_of_pos_left _ (by decide))
  have hlo : fiveZoneT C k < 2 * fiveZoneT C k - 5 + i := by
    rw [Nat.two_mul, Nat.add_sub_assoc h5, Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_trans hi1 (Nat.le_add_left i _)))
  have hhi : 2 * fiveZoneT C k - 5 + i ≤ fiveZoneT C (k + 1) := by
    rw [hTnext]
    have h1 := Nat.add_le_add_left hi2 (2 * fiveZoneT C k - 5)
    have h2 : 2 * fiveZoneT C k - 5 + 17 = 2 * fiveZoneT C k + 12 := by
      rw [← Nat.sub_add_comm h2_5, Nat.add_sub_assoc (by decide : 5 ≤ 17)]
    rwa [h2] at h1
  have hnotle : ¬ (2 * fiveZoneT C k - 5 + i ≤ 2 * C - 12) := Nat.not_le.mpr (Nat.lt_of_le_of_lt hTk hlo)
  have hnotc : ¬ (2 * fiveZoneT C k - 5 + i ≤ 2 * fiveZoneT C k - 5) := Nat.not_le.mpr (Nat.lt_add_of_pos_right hi1)
  have hlog : Nat.log2 ((2 * fiveZoneT C k - 5 + i + 11) / C) = k :=
    log2_div_fiveZoneT C k (2 * fiveZoneT C k - 5 + i) hC hk hlo hhi
  have hw_eq : 2 * (2 * fiveZoneT C k - 5 + i) + 1 = 4 * fiveZoneT C k - 9 + 2 * i := by
    rw [Nat.mul_add, Nat.mul_sub_left_distrib, ← Nat.mul_assoc 2 2, Nat.add_right_comm]
    have h10 : 10 ≤ 4 * fiveZoneT C k := Nat.le_trans (by decide : 10 ≤ 4 * 36) (Nat.mul_le_mul_left 4 h36)
    have hsub : 4 * fiveZoneT C k - 10 + 1 = 4 * fiveZoneT C k - 9 := by
      rw [← Nat.sub_add_comm h10, show 4 * fiveZoneT C k + 1 - 10 = 4 * fiveZoneT C k - 9 by
        rw [Nat.sub_add_eq (4 * fiveZoneT C k + 1) 1 9, Nat.add_sub_cancel]]
    rw [hsub]
  rw [fiveZoneRow]
  simp only [hnotle, ↓reduceDIte, hlog, hnotc, Nat.add_sub_cancel_left, hw_eq]

private theorem fiveZone_tail_concat (C shift L R : Nat) (base : Nat → Nat) (z17 : ZoneSpec)
    (hC : 24 ≤ C) (_hshift : shift ≤ 4) (hdim : z17.L = L ∧ z17.R = R)
    (hL : L + R + 1 ≤ 2 * (2 * C - 12) + 1) (hshiftL : 2 * shift + 1 ≤ L) (hR : 1 ≤ R)
    (hbulk : z17.bL0 = false ∧ z17.bL1 = false ∧ z17.bL2 = false)
    (hchk : packTwoZone z17 (2 * (2 * C - 12) + 1) =
            glueBits (2 * (2 * C - 12)) (base shift &&& ((1 <<< (2 * shift + 1)) - 1)) (base 0))
    (k : Nat) (hk : 1 ≤ k) (j : Nat) (hj : j < 2 * fiveZoneT C k + 1) :
    evalTwoZone z17 (2 * fiveZoneT C k + 1) j =
      concatRow (2 * shift + 1) (2 * fiveZoneT C k - (2 * shift + 1))
        (fun i => (base shift).testBit i) (fun i => (base 0).testBit i) j := by
  let T1 := 2 * C - 12
  have hT1_36 : 36 ≤ T1 := fz_T1_ge36 C hC
  have hTk : T1 ≤ fiveZoneT C k := fz_T1_le_Tk C k hk
  have hLR_T1 : L + R ≤ 2 * T1 := Nat.le_of_succ_le_succ hL
  have hsh_T1 : 2 * shift + 1 ≤ 2 * T1 := Nat.le_trans hshiftL (Nat.le_trans (Nat.le_add_right L R) hLR_T1)
  have hsh_Tk : 2 * shift + 1 ≤ 2 * fiveZoneT C k := Nat.le_trans hsh_T1 (Nat.mul_le_mul_left 2 hTk)
  have hmid_T1 : 2 * shift + 1 + (2 * T1 - (2 * shift + 1)) = 2 * T1 := Nat.add_sub_of_le hsh_T1
  have hmid_Tk : 2 * shift + 1 + (2 * fiveZoneT C k - (2 * shift + 1)) = 2 * fiveZoneT C k := Nat.add_sub_of_le hsh_Tk
  have h0 : ∀ j0 < 2 * T1 + 1, evalTwoZone z17 (2 * T1 + 1) j0 =
      concatRow (2 * shift + 1) (2 * T1 - (2 * shift + 1))
        (fun i => (base shift).testBit i) (fun i => (base 0).testBit i) j0 := by
    intro j0 hj0
    have hb := congrArg (fun n => n.testBit j0) hchk
    rw [testBit_packTwoZone z17 (2 * T1 + 1) j0 (by rw [hdim.1, hdim.2]; exact Nat.le_trans hLR_T1 (Nat.le_succ _)),
        testBit_glueBits] at hb
    rw [hb]; unfold concatRow; rw [hmid_T1]
    change (if j0 < 2 * T1 then _ else _) = _
    by_cases h1 : j0 < 2 * shift + 1
    · have h2 : j0 < 2 * T1 := Nat.lt_of_lt_of_le h1 hsh_T1
      simp only [h1, h2, ↓reduceIte, Nat.testBit_and, testBit_mask_lt (2 * shift + 1) j0 h1, Bool.and_true]
    · by_cases h2 : j0 < 2 * T1
      · rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_false h1, Bool.and_false]
        simp only [h1, h2, ↓reduceIte]
      · have hje : j0 = 2 * T1 := Nat.le_antisymm (Nat.le_of_lt_succ hj0) (Nat.le_of_not_lt h2)
        subst hje
        simp only [h1, Nat.lt_irrefl, ↓reduceIte]; rfl
  have hL_2T1 : L ≤ 2 * T1 := Nat.le_trans (Nat.le_add_right L R) hLR_T1
  by_cases hLlt : j < L
  · have := h0 j (Nat.lt_of_lt_of_le hLlt (Nat.le_trans hL_2T1 (Nat.le_succ _)))
    unfold evalTwoZone concatRow at this ⊢
    rw [hmid_T1] at this; rw [hmid_Tk]
    simp only [hdim.1, hLlt, ↓reduceIte] at this ⊢
    by_cases hs : j < 2 * shift + 1
    · simp only [hs, ↓reduceIte] at this ⊢; exact this
    · have hj_T1 : j < 2 * T1 := Nat.lt_of_lt_of_le hLlt hL_2T1
      have hj_Tk : j < 2 * fiveZoneT C k := Nat.lt_of_lt_of_le hj_T1 (Nat.mul_le_mul_left 2 hTk)
      simp only [hs, hj_T1, hj_Tk, ↓reduceIte] at this ⊢; exact this
  · by_cases hRlt : j < 2 * fiveZoneT C k + 1 - R
    · unfold evalTwoZone concatRow; rw [hmid_Tk]
      have nsh : ¬ j < 2 * shift + 1 := Nat.not_lt.mpr (Nat.le_trans hshiftL (Nat.le_of_not_lt hLlt))
      have hj_Tk : j < 2 * fiveZoneT C k := Nat.lt_of_lt_of_le hRlt (Nat.sub_le_sub_left hR _)
      simp only [hdim.1, hdim.2, hLlt, hRlt, nsh, hj_Tk, ↓reduceIte, hbulk.1, hbulk.2.1, hbulk.2.2]
      unfold bulkAt; split <;> rfl
    · have hR_T1 : R ≤ 2 * T1 + 1 := Nat.le_trans (Nat.le_add_left R L) (Nat.le_trans hLR_T1 (Nat.le_succ _))
      have hR_Tk : R ≤ 2 * fiveZoneT C k + 1 := Nat.le_trans hR_T1 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hTk))
      let j0 := 2 * T1 + 1 - (2 * fiveZoneT C k + 1 - j)
      have hgeR : 2 * fiveZoneT C k + 1 - R ≤ j := Nat.le_of_not_lt hRlt
      obtain ⟨hj0, hgeR0, _, heq⟩ :
          j0 < 2 * T1 + 1 ∧ 2 * T1 + 1 - R ≤ j0 ∧
          j0 + (2 * fiveZoneT C k + 1) = j + (2 * T1 + 1) ∧
          j0 + (2 * fiveZoneT C k + 1 - 1) = j + (2 * T1 + 1 - 1) := by
        have hpos_diff : 1 ≤ 2 * fiveZoneT C k + 1 - j := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hj)
        have hle_diff : 2 * fiveZoneT C k + 1 - j ≤ R := by
          apply Nat.sub_le_of_le_add
          have := Nat.add_le_add_right hgeR R
          rw [Nat.sub_add_cancel hR_Tk, Nat.add_comm j R] at this
          exact this
        have hj0_lt : j0 < 2 * T1 + 1 := Nat.sub_lt (Nat.succ_pos _) hpos_diff
        have hj0_ge : 2 * T1 + 1 - R ≤ j0 := Nat.sub_le_sub_left hle_diff (2 * T1 + 1)
        have hadd : j0 + (2 * fiveZoneT C k + 1) = j + (2 * T1 + 1) := by
          dsimp only [j0]
          have hle_d : 2 * fiveZoneT C k + 1 - j ≤ 2 * T1 + 1 := Nat.le_trans hle_diff hR_T1
          have hsub_j : (2 * T1 + 1 - (2 * fiveZoneT C k + 1 - j)) + (2 * fiveZoneT C k + 1 - j) = 2 * T1 + 1 := Nat.sub_add_cancel hle_d
          have := congrArg (· + j) hsub_j
          rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hj), Nat.add_comm (2 * T1 + 1) j] at this
          exact this
        have hadd1 : j0 + (2 * fiveZoneT C k + 1 - 1) = j + (2 * T1 + 1 - 1) := by
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
          exact Nat.add_right_cancel (m := 1) (by rw [Nat.add_assoc, Nat.add_assoc]; exact hadd)
        exact ⟨hj0_lt, hj0_ge, hadd, hadd1⟩
      have heq0 : j0 + 2 * fiveZoneT C k = j + 2 * T1 := by simpa only [Nat.add_sub_cancel] using heq
      have := h0 j0 hj0
      unfold evalTwoZone concatRow at this ⊢
      rw [hmid_T1] at this; rw [hmid_Tk]
      have n1 : ¬ j0 < L := Nat.not_lt.mpr (Nat.le_trans (Nat.le_sub_of_add_le (Nat.le_trans hLR_T1 (Nat.le_succ _))) hgeR0)
      have n2 : ¬ j0 < 2 * T1 + 1 - R := Nat.not_lt.mpr hgeR0
      have n3 : ¬ j < 2 * shift + 1 := Nat.not_lt.mpr (Nat.le_trans hshiftL (Nat.le_of_not_lt hLlt))
      have n4 : ¬ j0 < 2 * shift + 1 := Nat.not_lt.mpr (Nat.le_trans hshiftL (Nat.le_of_not_lt n1))
      have hsub : 2 * fiveZoneT C k + 1 - 1 - j = 2 * T1 + 1 - 1 - j0 :=
        nat_sub1_eq_of_add_eq j j0 (2 * fiveZoneT C k + 1) (2 * T1 + 1) hj (by
          have := congrArg (· + 1) heq0; rwa [Nat.add_assoc, Nat.add_assoc] at this)
      simp only [hdim.1, hdim.2, hLlt, hRlt, hj, n1, n2, hj0, n3, n4, ↓reduceIte] at this ⊢
      rw [hsub, this]
      by_cases hlast : j < 2 * fiveZoneT C k
      · have hlast0 : j0 < 2 * T1 := nat_lt_of_add_eq j j0 (2 * fiveZoneT C k) (2 * T1) hlast heq0
        simp only [hlast, hlast0, ↓reduceIte]
      · have hje : j = 2 * fiveZoneT C k := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlast)
        have hje0 : j0 = 2 * T1 := by
          have := heq0; rw [hje, Nat.add_comm (2 * fiveZoneT C k)] at this; exact Nat.add_right_cancel this
        subst hje; rw [hje0]
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]

private theorem fz_weights_arith (C shift msOff L M R : Nat) (hC : 24 ≤ C) (_hshift : shift ≤ 4)
    (hb1 : L + 6 ≤ 2 * (2 * C - 12) - msOff)
    (hb2 : 2 * (2 * C - 12) - msOff + M + 6 ≤ 4 * (2 * C - 12) - 9 - R)
    (hLR : L + R ≤ 2 * (2 * C - 12) - 9) :
    msOff ≤ 2 * (2 * C - 12) ∧ 7 ≤ 4 * (2 * C - 12) ∧ 7 ≤ 2 * (2 * C - 12) ∧
    (∀ idx < 16, L ≤ 2 * (2 * C - 12) - msOff ∧
      2 * (2 * C - 12) - msOff + M ≤ 4 * (2 * C - 12) - 7 + 2 * idx - R ∧
      R ≤ 4 * (2 * C - 12) - 7 + 2 * idx) ∧
    (∀ idx < 4, L + R ≤ 2 * (2 * C - 12) - 7 + 2 * idx) ∧
    (∀ idx < 4 - shift, L + R ≤ 2 * (2 * C - 12) - 7 + 2 * shift + 2 * idx) := by
  have hT1 : 36 ≤ 2 * C - 12 := fz_T1_ge36 C hC
  have hms : msOff ≤ 2 * (2 * C - 12) := by
    have hpos : 0 < 2 * (2 * C - 12) - msOff := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 L) hb1)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have h7_2 : 7 ≤ 2 * (2 * C - 12) := Nat.le_trans (by decide : 7 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hT1)
  have h7_4 : 7 ≤ 4 * (2 * C - 12) := Nat.le_trans (by decide : 7 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hT1)
  have h9_2 : 2 * (2 * C - 12) - 9 ≤ 2 * (2 * C - 12) - 7 := Nat.sub_le_sub_left (by decide : 7 ≤ 9) _
  have h9_4 : 4 * (2 * C - 12) - 9 ≤ 4 * (2 * C - 12) - 7 := Nat.sub_le_sub_left (by decide : 7 ≤ 9) _
  have hR_le : R ≤ 4 * (2 * C - 12) - 9 := by
    have hpos : 0 < 4 * (2 * C - 12) - 9 - R := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 _) hb2)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  refine ⟨hms, h7_4, h7_2, fun idx _ => ⟨Nat.le_trans (Nat.le_add_right L 6) hb1, ?_, ?_⟩,
          fun idx _ => Nat.le_trans hLR (Nat.le_trans h9_2 (Nat.le_add_right _ _)),
          fun idx _ => Nat.le_trans hLR (Nat.le_trans h9_2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · exact Nat.le_trans (Nat.le_add_right _ 6) (Nat.le_trans hb2 (Nat.sub_le_sub_right (Nat.le_trans h9_4 (Nat.le_add_right _ _)) R))
  · exact Nat.le_trans hR_le (Nat.le_trans h9_4 (Nat.le_add_right _ _))

private theorem fiveZone_weights_linear (c : FiveZoneCert)
    (hC : 24 ≤ c.C) (ha : FiveZoneArith c)
    (hdim : ∀ i < 18, (c.zone i).L = c.L ∧ (c.zone i).M = c.M ∧ (c.zone i).R = c.R)
    (hbase :
      sumNat 16 (fun idx => zoneWeightFast (c.zone (idx + 1)) (4 * (2 * c.C - 12) - 7 + 2 * idx) (2 * (2 * c.C - 12) - c.msOff)) = c.wBase16 ∧
      sumNat 16 (fun idx => (2 * (c.C / 3)) * zoneBulkLWt (c.zone (idx + 1)) + (2 * (c.C / 3)) * zoneBulkRWt (c.zone (idx + 1))) = c.wSlope16 ∧
      sumNat 4 (fun idx => twoZoneWeightFast (c.zone (13 + idx)) (2 * (2 * c.C - 12) - 7 + 2 * idx)) = c.wTail4Base ∧
      sumNat 4 (fun idx => (2 * (c.C / 3)) * zoneBulkLWt (c.zone (13 + idx))) = c.wTail4Slope ∧
      sumNat (4 - c.shift) (fun idx => twoZoneWeightFast (c.zone (13 + c.shift + idx)) (2 * (2 * c.C - 12) - 7 + 2 * c.shift + 2 * idx)) = c.wTailRBase ∧
      sumNat (4 - c.shift) (fun idx => (2 * (c.C / 3)) * zoneBulkLWt (c.zone (13 + c.shift + idx))) = c.wTailRSlope)
    (k : Nat) (hk : 1 ≤ k) :
    let Tk := fiveZoneT c.C k
    let d := 2 ^ k - 2
    sumNat 16 (fun idx => zoneWeightFast (c.zone (idx + 1)) (4 * Tk - 7 + 2 * idx) (2 * Tk - c.msOff)) = c.wBase16 + d * c.wSlope16 ∧
    sumNat 4 (fun idx => twoZoneWeightFast (c.zone (13 + idx)) (2 * Tk - 7 + 2 * idx)) = c.wTail4Base + d * c.wTail4Slope ∧
    sumNat (4 - c.shift) (fun idx => twoZoneWeightFast (c.zone (13 + c.shift + idx)) (2 * Tk - 7 + 2 * c.shift + 2 * idx)) = c.wTailRBase + d * c.wTailRSlope := by
  have h2k : 2 ≤ 2 ^ k := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  let d := 2 ^ k - 2
  let step := 2 * (c.C / 3)
  have h3step : 3 * step = 2 * c.C := by
    have hdiv : 3 * (c.C / 3) = c.C := by
      have h1 := Nat.div_add_mod c.C 3; rw [ha.hC3, Nat.add_zero] at h1; exact h1
    dsimp only [step]; rw [Nat.mul_left_comm, hdiv]
  have hdiff : fiveZoneT c.C k = (2 * c.C - 12) + c.C * d := by
    unfold fiveZoneT; dsimp only [d]
    have h12 : 12 ≤ 2 * c.C := Nat.le_trans (by decide : 12 ≤ 2 * 24) (Nat.mul_le_mul_left 2 hC)
    have : c.C * 2 ^ k = c.C * 2 + c.C * (2 ^ k - 2) := by rw [← Nat.mul_add, Nat.add_sub_of_le h2k]
    rw [this, Nat.mul_comm c.C 2, Nat.sub_add_comm h12]
  have h2diff : 2 * fiveZoneT c.C k = 2 * (2 * c.C - 12) + 3 * (step * d) := by
    rw [hdiff, Nat.mul_add, ← Nat.mul_assoc 2 c.C d, ← h3step, Nat.mul_assoc 3 step d]
  have h4diff : 4 * fiveZoneT c.C k = 4 * (2 * c.C - 12) + 3 * (2 * (step * d)) := by
    have h2' := congrArg (2 * ·) h2diff
    rw [← Nat.mul_assoc 2 2, Nat.mul_add, ← Nat.mul_assoc 2 2, Nat.mul_left_comm 2 3] at h2'
    exact h2'
  obtain ⟨hms_le, h7_4, h7_2, h16a, h4a, hRa⟩ :=
    fz_weights_arith c.C c.shift c.msOff c.L c.M c.R hC ha.hshift4 ha.hbuf1L ha.hbuf1R ha.hLR
  have hsd : ∀ x, step * d * x = d * (step * x) := fun x => by rw [Nat.mul_comm step d, Nat.mul_assoc]
  have h2sub : 2 * (step * d) - step * d = step * d := by rw [Nat.two_mul, Nat.add_sub_cancel]
  have hsd_le : step * d ≤ 2 * (step * d) := by rw [Nat.two_mul]; exact Nat.le_add_right _ _
  refine ⟨?_, ?_, ?_⟩
  · have heq : ∀ idx < 16,
        zoneWeightFast (c.zone (idx + 1)) (4 * fiveZoneT c.C k - 7 + 2 * idx) (2 * fiveZoneT c.C k - c.msOff) =
        zoneWeightFast (c.zone (idx + 1)) (4 * (2 * c.C - 12) - 7 + 2 * idx) (2 * (2 * c.C - 12) - c.msOff) +
        d * (step * zoneBulkLWt (c.zone (idx + 1)) + step * zoneBulkRWt (c.zone (idx + 1))) := by
      intro idx hidx
      obtain ⟨hdL, hdM, hdR⟩ := hdim (idx + 1) (Nat.lt_trans (Nat.succ_lt_succ hidx) (by decide))
      obtain ⟨a1, a2, a3⟩ := h16a idx hidx
      have hw_eq : 4 * fiveZoneT c.C k - 7 + 2 * idx = (4 * (2 * c.C - 12) - 7 + 2 * idx) + 3 * (2 * (step * d)) := by
        rw [h4diff, Nat.sub_add_comm h7_4, Nat.add_right_comm]
      have hms_eq : 2 * fiveZoneT c.C k - c.msOff = (2 * (2 * c.C - 12) - c.msOff) + 3 * (step * d) := by
        rw [h2diff, Nat.sub_add_comm hms_le]
      have hlin := zoneWeightFast_linear (c.zone (idx + 1)) (4 * (2 * c.C - 12) - 7 + 2 * idx) (2 * (2 * c.C - 12) - c.msOff)
        (2 * (step * d)) (step * d) (hdL ▸ a1) (hdM ▸ hdR ▸ a2) (hdR ▸ a3) hsd_le
      rw [hw_eq, hms_eq, hlin, h2sub, hsd, hsd, Nat.add_assoc, ← Nat.mul_add d]
    rw [sumNat_congr 16 _ _ heq, sumNat_add_fn, hbase.1, sumNat_mul_left, hbase.2.1]
  · have heq : ∀ idx < 4,
        twoZoneWeightFast (c.zone (13 + idx)) (2 * fiveZoneT c.C k - 7 + 2 * idx) =
        twoZoneWeightFast (c.zone (13 + idx)) (2 * (2 * c.C - 12) - 7 + 2 * idx) +
        d * (step * zoneBulkLWt (c.zone (13 + idx))) := by
      intro idx hidx
      obtain ⟨hdL, _, hdR⟩ := hdim (13 + idx) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx 13) (by decide))
      have hw_eq : 2 * fiveZoneT c.C k - 7 + 2 * idx = (2 * (2 * c.C - 12) - 7 + 2 * idx) + 3 * (step * d) := by
        rw [h2diff, Nat.sub_add_comm h7_2, Nat.add_right_comm]
      have hlin := twoZoneWeightFast_linear (c.zone (13 + idx)) (2 * (2 * c.C - 12) - 7 + 2 * idx) (step * d) (hdL ▸ hdR ▸ h4a idx hidx)
      rw [hw_eq, hlin, hsd]
    rw [sumNat_congr 4 _ _ heq, sumNat_add_fn, hbase.2.2.1, sumNat_mul_left, hbase.2.2.2.1]
  · have heq : ∀ idx < 4 - c.shift,
        twoZoneWeightFast (c.zone (13 + c.shift + idx)) (2 * fiveZoneT c.C k - 7 + 2 * c.shift + 2 * idx) =
        twoZoneWeightFast (c.zone (13 + c.shift + idx)) (2 * (2 * c.C - 12) - 7 + 2 * c.shift + 2 * idx) +
        d * (step * zoneBulkLWt (c.zone (13 + c.shift + idx))) := by
      intro idx hidx
      have hlt18 : 13 + c.shift + idx < 18 := by
        have h1 : c.shift + idx < 4 := by
          have := Nat.add_lt_add_left hidx c.shift; rwa [Nat.add_sub_of_le ha.hshift4] at this
        rw [Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left h1 13) (by decide)
      obtain ⟨hdL, _, hdR⟩ := hdim (13 + c.shift + idx) hlt18
      have hw_eq : 2 * fiveZoneT c.C k - 7 + 2 * c.shift + 2 * idx =
          (2 * (2 * c.C - 12) - 7 + 2 * c.shift + 2 * idx) + 3 * (step * d) := by
        rw [h2diff, Nat.sub_add_comm h7_2, Nat.add_right_comm _ (3 * (step * d)) (2 * c.shift), Nat.add_right_comm]
      have hlin := twoZoneWeightFast_linear (c.zone (13 + c.shift + idx)) (2 * (2 * c.C - 12) - 7 + 2 * c.shift + 2 * idx) (step * d) (hdL ▸ hdR ▸ hRa idx hidx)
      rw [hw_eq, hlin, hsd]
    rw [sumNat_congr (4 - c.shift) _ _ heq, sumNat_add_fn, hbase.2.2.2.2.1, sumNat_mul_left, hbase.2.2.2.2.2]

private theorem fz_Tk_conc_arith (C shift L R Tk : Nat) (hC : 24 ≤ C) (hsh : shift ≤ 4)
    (hLR : L + R ≤ 2 * (2 * C - 12) - 9) (hTk : 2 * C - 12 ≤ Tk) :
    Tk - 5 + 5 = Tk ∧ L + R + 1 ≤ 2 * (2 * C - 12) + 1 ∧ shift ≤ 2 * C - 12 ∧ 0 ≤ 2 * C - 12 := by
  have hT1 : 36 ≤ 2 * C - 12 := fz_T1_ge36 C hC
  have h5 : 5 ≤ Tk := Nat.le_trans (Nat.le_trans (by decide : 5 ≤ 36) hT1) hTk
  exact ⟨Nat.sub_add_cancel h5,
         Nat.succ_le_succ (Nat.le_trans hLR (Nat.sub_le _ 9)),
         Nat.le_trans hsh (Nat.le_trans (by decide : 4 ≤ 36) hT1),
         Nat.zero_le _⟩

private theorem fiveZone_Tk_conc (c : FiveZoneCert) (hC : 24 ≤ c.C) (ha : FiveZoneArith c)
    (hdim : ∀ i < 18, (c.zone i).L = c.L ∧ (c.zone i).M = c.M ∧ (c.zone i).R = c.R)
    (hbulk17 : (c.zone 17).bL0 = false ∧ (c.zone 17).bL1 = false ∧ (c.zone 17).bL2 = false)
    (ht0 : packTwoZone (c.zone 17) (2 * (2 * c.C - 12) + 1) =
           glueBits (2 * (2 * c.C - 12)) (c.base c.shift &&& ((1 <<< (2 * c.shift + 1)) - 1)) (c.base 0))
    (k : Nat) (hk : 1 ≤ k)
    (htail : ∀ r < 6, ∀ j < 2 * (fiveZoneT c.C k - 5 + r) + 1,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - 5 + r) j =
      evalTwoZone (c.zone (12 + r)) (2 * (fiveZoneT c.C k - 5 + r) + 1) j) :
    ∀ j < 2 * fiveZoneT c.C k + 1,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k) j =
      concatRow (2 * c.shift + 1) (2 * fiveZoneT c.C k - (2 * c.shift + 1))
        (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 c.shift)
        (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 0) j := by
  obtain ⟨hTk5, hLR1, hshLe, h0Le⟩ := fz_Tk_conc_arith c.C c.shift c.L c.R (fiveZoneT c.C k) hC ha.hshift4 ha.hLR (fz_T1_le_Tk c.C k hk)
  intro j hj
  have ht5 := htail 5 (by decide) j (by rw [hTk5]; exact hj)
  rw [hTk5] at ht5
  have hd17 := hdim 17 (by decide)
  rw [ht5, fiveZone_tail_concat c.C c.shift c.L c.R c.base (c.zone 17) hC ha.hshift4 ⟨hd17.1, hd17.2.2⟩
      hLR1 ha.hshiftL ha.hR1 hbulk17 ht0 k hk j hj]
  unfold concatRow
  by_cases hs : j < 2 * c.shift + 1
  · simp only [hs, ↓reduceIte, fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 c.shift j hshLe]
  · by_cases hm : j < 2 * c.shift + 1 + (2 * fiveZoneT c.C k - (2 * c.shift + 1))
    · simp only [hs, hm, ↓reduceIte]
    · simp only [hs, hm, ↓reduceIte, fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 0 _ h0Le]

private theorem fz_seam_tot (T shift : Nat) (hT : 36 ≤ T) (hsh : shift ≤ 4) :
    (2 * T - 9 + 2 * shift) + (9 - 2 * shift) + (2 * T - 9) = 4 * T - 9 := by
  have h9 : 9 ≤ 2 * T := Nat.le_trans (by decide : 9 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hT)
  have h2sh : 2 * shift ≤ 9 := Nat.le_trans (Nat.mul_le_mul_left 2 hsh) (by decide)
  rw [Nat.add_assoc (2 * T - 9) (2 * shift) (9 - 2 * shift), Nat.add_sub_of_le h2sh,
      Nat.sub_add_cancel h9, ← Nat.add_sub_assoc h9, show 2 * T + 2 * T = 4 * T by
        rw [← Nat.add_mul]]

private theorem fz_seam_base_arith (C shift msOff L M R : Nat) (hC : 24 ≤ C) (hsh4 : shift ≤ 4)
    (hb1 : L + 6 ≤ 2 * (2 * C - 12) - msOff)
    (hb2 : 2 * (2 * C - 12) - msOff + M + 6 ≤ 4 * (2 * C - 12) - 9 - R)
    (hLR : L + R ≤ 2 * (2 * C - 12) - 9) :
    let T1 := 2 * C - 12
    L + R ≤ 2 * T1 - 9 + 2 * shift ∧ L + R ≤ 2 * T1 - 9 ∧
    L ≤ 2 * T1 - msOff ∧
    2 * T1 - msOff + M ≤ (2 * T1 - 9 + 2 * shift) + (9 - 2 * shift) + (2 * T1 - 9) - R ∧
    R ≤ (2 * T1 - 9 + 2 * shift) + (9 - 2 * shift) + (2 * T1 - 9) := by
  dsimp only
  have hT1 : 36 ≤ 2 * C - 12 := fz_T1_ge36 C hC
  have htot := fz_seam_tot (2 * C - 12) shift hT1 hsh4
  rw [htot]
  have hR : R ≤ 4 * (2 * C - 12) - 9 := by
    have hpos : 0 < 4 * (2 * C - 12) - 9 - R := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 _) hb2)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  exact ⟨Nat.le_trans hLR (Nat.le_add_right _ _), hLR, Nat.le_trans (Nat.le_add_right L 6) hb1,
         Nat.le_trans (Nat.le_add_right _ 6) hb2, hR⟩

private theorem fz_seam_scale_arith (C shift msOff L M R Tk : Nat) (hC : 24 ≤ C) (hC3 : C % 3 = 0)
    (_hsh1 : 1 ≤ shift) (hsh4 : shift ≤ 4)
    (hb1 : L + 6 ≤ 2 * (2 * C - 12) - msOff)
    (hb2 : 2 * (2 * C - 12) - msOff + M + 6 ≤ 4 * (2 * C - 12) - 9 - R)
    (hsa : L + 3 ≤ 2 * (2 * C - 12) - 9 + 2 * shift - R)
    (hsb : 2 * (2 * C - 12) - 9 + 2 * shift - R ≤ 2 * (2 * C - 12) - msOff)
    (hsc : 2 * (2 * C - 12) - msOff ≤ 2 * (2 * C - 12) - 9 + 2 * shift)
    (hsf : 2 * (2 * C - 12) + L ≤ 2 * (2 * C - 12) - msOff + M)
    (hLR : L + R ≤ 2 * (2 * C - 12) - 9)
    (hTk : 2 * C - 12 ≤ Tk) (hTk3 : Tk % 3 = 0) :
    let T1 := 2 * C - 12
    (2 * Tk - 5 = Tk + (Tk - 5) ∧ 1 ≤ Tk - 5 ∧
     2 * (shift + (Tk - 5)) + 1 = 2 * Tk - 9 + 2 * shift ∧
     2 * Tk - 2 * shift - 1 - 2 * (Tk - 5) = 9 - 2 * shift ∧
     Tk - 5 + shift = shift + (Tk - 5) ∧
     2 * (Tk - 5) + 1 = 2 * Tk - 9 ∧
     (2 * Tk - 9 + 2 * shift) + (9 - 2 * shift) + (2 * Tk - 9) = 4 * Tk - 9) ∧
    (2 * Tk - 9 + 2 * shift) + (2 * T1 - msOff) = (2 * T1 - 9 + 2 * shift) + (2 * Tk - msOff) ∧
    (L + 3 ≤ 2 * T1 - 9 + 2 * shift - R ∧ 2 * T1 - 9 + 2 * shift - R ≤ 2 * T1 - msOff ∧
     2 * T1 - msOff ≤ 2 * T1 - 9 + 2 * shift ∧
     2 * T1 - msOff + M + 3 ≤ (2 * T1 - 9 + 2 * shift) + (9 - 2 * shift) + (2 * T1 - 9) - R ∧
     R ≤ 2 * T1 - 9 + 2 * shift ∧
     2 * T1 - msOff + M ≥ (2 * T1 - 9 + 2 * shift) + (9 - 2 * shift) + L ∧ R ≤ 2 * T1 - 9) ∧
    (L + 3 ≤ 2 * Tk - 9 + 2 * shift - R ∧ 2 * Tk - 9 + 2 * shift - R ≤ 2 * Tk - msOff ∧
     2 * Tk - msOff ≤ 2 * Tk - 9 + 2 * shift ∧
     2 * Tk - msOff + M + 3 ≤ (2 * Tk - 9 + 2 * shift) + (9 - 2 * shift) + (2 * Tk - 9) - R ∧
     R ≤ 2 * Tk - 9 + 2 * shift ∧
     2 * Tk - msOff + M ≥ (2 * Tk - 9 + 2 * shift) + (9 - 2 * shift) + L ∧ R ≤ 2 * Tk - 9) ∧
    (2 * Tk - 9 + 2 * shift) % 3 = (2 * T1 - 9 + 2 * shift) % 3 := by
  dsimp only
  let T1 := 2 * C - 12
  let d := Tk - T1
  have hT1 : 36 ≤ T1 := fz_T1_ge36 C hC
  have hTk36 : 36 ≤ Tk := Nat.le_trans hT1 hTk
  have hTk_eq : Tk = T1 + d := (Nat.add_sub_of_le hTk).symm
  have hd3 : d % 3 = 0 := fz_mod3_sub_of_mod3 Tk T1 hTk hTk3 (fz_T1_mod3 C hC hC3)
  have h5 : 5 ≤ Tk := Nat.le_trans (by decide : 5 ≤ 36) hTk36
  have h9_T1 : 9 ≤ 2 * T1 := Nat.le_trans (by decide : 9 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hT1)
  have h9_Tk : 9 ≤ 2 * Tk := Nat.le_trans (by decide : 9 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hTk36)
  have h10_Tk : 10 ≤ 2 * Tk := Nat.le_trans (by decide : 10 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hTk36)
  have h2sh9 : 2 * shift ≤ 9 := Nat.le_trans (Nat.mul_le_mul_left 2 hsh4) (by decide)
  have hms_le : msOff ≤ 2 * T1 := by
    have hpos : 0 < 2 * T1 - msOff := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 L) hb1)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have hR_T1 : R ≤ 2 * T1 - 9 := Nat.le_trans (Nat.le_add_left R L) hLR
  have hR_T1sh : R ≤ 2 * T1 - 9 + 2 * shift := Nat.le_trans hR_T1 (Nat.le_add_right _ _)
  have hR_4T1 : R ≤ 4 * T1 - 9 := by
    have hpos : 0 < 4 * T1 - 9 - R := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 _) hb2)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have h2Tk_sub9 : 2 * Tk - 9 = (2 * T1 - 9) + 2 * d := by rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm h9_T1]
  have h2Tk_sh : 2 * Tk - 9 + 2 * shift = (2 * T1 - 9 + 2 * shift) + 2 * d := by
    rw [h2Tk_sub9, Nat.add_right_comm]
  have h2Tk_ms : 2 * Tk - msOff = (2 * T1 - msOff) + 2 * d := by rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm hms_le]
  have h4Tk_sub9 : 4 * Tk - 9 = (4 * T1 - 9) + 4 * d := by
    rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm (Nat.le_trans (by decide : 9 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hT1))]
  have htot_T1 := fz_seam_tot T1 shift hT1 hsh4
  have htot_Tk := fz_seam_tot Tk shift hTk36 hsh4
  have hsum_L_T1 : (2 * T1 - 9 + 2 * shift) + (9 - 2 * shift) = 2 * T1 := by
    rw [Nat.add_assoc, Nat.add_sub_of_le h2sh9, Nat.sub_add_cancel h9_T1]
  have hsum_L_Tk : (2 * Tk - 9 + 2 * shift) + (9 - 2 * shift) = 2 * Tk := by
    rw [Nat.add_assoc, Nat.add_sub_of_le h2sh9, Nat.sub_add_cancel h9_Tk]
  have he6 : 2 * (Tk - 5) + 1 = 2 * Tk - 9 := by
    rw [Nat.mul_sub_left_distrib, ← Nat.sub_add_comm h10_Tk,
        Nat.sub_add_eq (2 * Tk + 1) 1 9, Nat.add_sub_cancel]
  have he3 : 2 * (shift + (Tk - 5)) + 1 = 2 * Tk - 9 + 2 * shift := by
    rw [Nat.mul_add, Nat.add_assoc, he6, Nat.add_comm]
  have he4 : 2 * Tk - 2 * shift - 1 - 2 * (Tk - 5) = 9 - 2 * shift := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_sub, Nat.sub_sub]
    symm
    apply Nat.eq_sub_of_add_eq
    have h1 : (9 - 2 * shift) + 2 * shift + 1 + (2 * Tk - 10) = 2 * Tk := by
      rw [Nat.sub_add_cancel h2sh9, Nat.add_assoc, Nat.add_comm 1 (2 * Tk - 10), ← Nat.add_assoc,
          Nat.add_comm 9, Nat.add_assoc, show 9 + 1 = 10 by rfl, Nat.sub_add_cancel h10_Tk]
    simpa only [Nat.add_assoc] using h1
  have hb2_3 : 2 * T1 - msOff + M + 3 ≤ 4 * T1 - 9 - R :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 6) _) hb2
  have h2d4d : 2 * d ≤ 4 * d := Nat.mul_le_mul_right d (by decide)
  refine ⟨⟨by rw [Nat.two_mul, Nat.add_sub_assoc h5],
           Nat.le_sub_of_add_le (Nat.le_trans (by decide : 1 + 5 ≤ 36) hTk36),
           he3, he4, Nat.add_comm _ _, he6, htot_Tk⟩,
          by rw [h2Tk_sh, h2Tk_ms, Nat.add_right_comm, Nat.add_assoc],
          ⟨hsa, hsb, hsc, htot_T1.symm ▸ hb2_3, hR_T1sh, hsum_L_T1.symm ▸ hsf, hR_T1⟩,
          ⟨by rw [h2Tk_sh, Nat.sub_add_comm hR_T1sh]; exact Nat.le_trans hsa (Nat.le_add_right _ _),
           by rw [h2Tk_sh, Nat.sub_add_comm hR_T1sh, h2Tk_ms]; exact Nat.add_le_add_right hsb _,
           by rw [h2Tk_ms, h2Tk_sh]; exact Nat.add_le_add_right hsc _,
           by rw [htot_Tk, h4Tk_sub9, Nat.sub_add_comm hR_4T1, h2Tk_ms, Nat.add_right_comm _ (2 * d) M, Nat.add_right_comm _ (2 * d) 3]
              exact Nat.add_le_add hb2_3 h2d4d,
           by rw [h2Tk_sh]; exact Nat.le_trans hR_T1sh (Nat.le_add_right _ _),
           by rw [hsum_L_Tk, h2Tk_ms, hTk_eq, Nat.mul_add, Nat.add_right_comm (2 * T1) (2 * d) L,
                  Nat.add_right_comm (2 * T1 - msOff) (2 * d) M]
              exact Nat.add_le_add_right hsf _,
           by rw [h2Tk_sub9]; exact Nat.le_trans hR_T1 (Nat.le_add_right _ _)⟩,
          by rw [h2Tk_sh, Nat.add_mod, show (2 * d) % 3 = 0 by rw [Nat.mul_mod, hd3, Nat.mul_zero],
                 Nat.add_zero, Nat.mod_mod]⟩

private theorem fiveZone_seam_k (c : FiveZoneCert) (hC : 24 ≤ c.C) (ha : FiveZoneArith c)
    (hdim : ∀ i < 18, (c.zone i).L = c.L ∧ (c.zone i).M = c.M ∧ (c.zone i).R = c.R)
    (hseam : checkConcatBits (c.zone (12 + c.shift)) (c.zone 12) (c.zone 0)
      (2 * (2 * c.C - 12) - 9 + 2 * c.shift) (9 - 2 * c.shift) (2 * (2 * c.C - 12) - 9) (2 * (2 * c.C - 12) - c.msOff) = true)
    (k : Nat) (hk : 1 ≤ k)
    (htail : ∀ r < 6, ∀ j < 2 * (fiveZoneT c.C k - 5 + r) + 1,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - 5 + r) j =
      evalTwoZone (c.zone (12 + r)) (2 * (fiveZoneT c.C k - 5 + r) + 1) j) :
    ∀ j < 4 * fiveZoneT c.C k - 9,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (2 * fiveZoneT c.C k - 5) j =
      evalZone (c.zone 0) (4 * fiveZoneT c.C k - 9) (2 * fiveZoneT c.C k - c.msOff) j := by
  let T1 := 2 * c.C - 12
  obtain ⟨hd0L, hd0M, hd0R⟩ := hdim 0 (by decide)
  obtain ⟨hd12L, _, hd12R⟩ := hdim 12 (by decide)
  obtain ⟨hdSL, _, hdSR⟩ := hdim (12 + c.shift) (Nat.lt_of_le_of_lt (Nat.add_le_add_left ha.hshift4 12) (by decide))
  obtain ⟨sb1, sb2, sb3, sb4, sb5⟩ := fz_seam_base_arith c.C c.shift c.msOff c.L c.M c.R hC ha.hshift4 ha.hbuf1L ha.hbuf1R ha.hLR
  have hseam0 := concatEqZone_of_checkConcatBits (c.zone (12 + c.shift)) (c.zone 12) (c.zone 0)
    (2 * T1 - 9 + 2 * c.shift) (9 - 2 * c.shift) (2 * T1 - 9) (2 * T1 - c.msOff)
    (hdSL ▸ hdSR ▸ sb1) (hd12L ▸ hd12R ▸ sb2) (hd0L ▸ sb3) (hd0M ▸ hd0R ▸ sb4) (hd0R ▸ sb5) hseam
  obtain ⟨⟨e1, e2, hlenL, hgap, e5, e6, htot⟩, hsh_eq, hbuf0, hbuf, hmodL⟩ :=
    fz_seam_scale_arith c.C c.shift c.msOff c.L c.M c.R (fiveZoneT c.C k) hC ha.hC3 ha.hshift1 ha.hshift4
      ha.hbuf1L ha.hbuf1R ha.hseamA ha.hseamB ha.hseamC ha.hseamF ha.hLR
      (fz_T1_le_Tk c.C k hk) (fz_mod3_zero c.C k hC ha.hC3)
  have hsh6 : c.shift < 6 := Nat.lt_of_le_of_lt ha.hshift4 (by decide)
  intro j hj
  rw [e1, fiveZoneRow_concat c.C c.shift c.msOff c.base c.zone hC ha.hshift4 k (fiveZoneT c.C k - 5) j hk e2 (Nat.le_refl _),
      hlenL, hgap]
  have heq_conc : concatRow (2 * fiveZoneT c.C k - 9 + 2 * c.shift) (9 - 2 * c.shift)
                    (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (c.shift + (fiveZoneT c.C k - 5)))
                    (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - 5)) j =
                  concatRow (2 * fiveZoneT c.C k - 9 + 2 * c.shift) (9 - 2 * c.shift)
                    (evalTwoZone (c.zone (12 + c.shift)) (2 * fiveZoneT c.C k - 9 + 2 * c.shift))
                    (evalTwoZone (c.zone 12) (2 * fiveZoneT c.C k - 9)) j := by
    unfold concatRow
    by_cases h1 : j < 2 * fiveZoneT c.C k - 9 + 2 * c.shift
    · simp only [h1, ↓reduceIte]
      have := htail c.shift hsh6 j (by rw [e5, hlenL]; exact h1)
      rw [e5, hlenL] at this; exact this
    · by_cases h2 : j < 2 * fiveZoneT c.C k - 9 + 2 * c.shift + (9 - 2 * c.shift)
      · simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        have hsub : j - (2 * fiveZoneT c.C k - 9 + 2 * c.shift + (9 - 2 * c.shift)) < 2 * fiveZoneT c.C k - 9 :=
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) (by rwa [htot])
        have := htail 0 (by decide) (j - (2 * fiveZoneT c.C k - 9 + 2 * c.shift + (9 - 2 * c.shift))) (by rw [Nat.add_zero (fiveZoneT c.C k - 5), e6]; exact hsub)
        rw [Nat.add_zero, e6] at this; exact this
  rw [heq_conc]
  have hcz := concat_twoZone_eq_zone (c.zone (12 + c.shift)) (c.zone 12) (c.zone 0)
    (2 * T1 - 9 + 2 * c.shift) (9 - 2 * c.shift) (2 * T1 - 9) (2 * T1 - c.msOff)
    (2 * fiveZoneT c.C k - 9 + 2 * c.shift) (2 * fiveZoneT c.C k - 9) (2 * fiveZoneT c.C k - c.msOff)
    (hdSL.trans hd0L.symm) (hd12R.trans hd0R.symm) hsh_eq
    (by rw [hd0L, hd0M, hd0R, hdSR, hd12L]; exact hbuf0)
    (by rw [hd0L, hd0M, hd0R, hdSR, hd12L]; exact hbuf)
    hmodL hseam0 j (by rw [htot]; exact hj)
  rwa [htot] at hcz

private theorem fz_step_conc_arith (C shift Tk t : Nat) (hC : 24 ≤ C) (hsh4 : shift ≤ 4)
    (hTk : 2 * C - 12 ≤ Tk) (hlt : ¬ t < Tk) (hconc : t < 2 * Tk - 5) :
    let s := t - Tk
    t = Tk + s ∧ Tk + s + 1 = Tk + (s + 1) ∧
    (s = 0 → 2 * Tk - 2 * shift - 1 - 2 * (s + 1) + 2 = 2 * Tk - (2 * shift + 1)) ∧
    (s ≠ 0 → 1 ≤ s ∧ s ≤ Tk - 5 ∧ 2 * Tk - 2 * shift - 1 - 2 * s = 2 * Tk - 2 * shift - 1 - 2 * (s + 1) + 2) ∧
    1 ≤ s + 1 ∧ s + 1 ≤ Tk - 5 ∧
    2 * (shift + (s + 1)) + 1 = 2 * (shift + s) + 1 + 2 ∧
    shift + (s + 1) = shift + s + 1 ∧
    2 * (Tk + s) + 1 = (2 * (shift + s) + 1) + (2 * Tk - 2 * shift - 1 - 2 * (s + 1)) + 2 + (2 * s + 1) ∧
    shift + s < Tk ∧ s < Tk := by
  dsimp only
  have hTk36 : 36 ≤ Tk := Nat.le_trans (fz_T1_ge36 C hC) hTk
  have h5 : 5 ≤ Tk := Nat.le_trans (by decide : 5 ≤ 36) hTk36
  have hge : Tk ≤ t := Nat.le_of_not_lt hlt
  have ht_eq : t = Tk + (t - Tk) := (Nat.add_sub_of_le hge).symm
  have hs_lt5 : t - Tk < Tk - 5 := by
    apply Nat.sub_lt_left_of_lt_add hge
    rwa [← Nat.add_sub_assoc h5, ← Nat.two_mul]
  have hs1_le5 : t - Tk + 1 ≤ Tk - 5 := hs_lt5
  have hs_lt : t - Tk < Tk := Nat.lt_of_lt_of_le hs_lt5 (Nat.sub_le Tk 5)
  have hsh_lt : shift + (t - Tk) < Tk := by
    have h1 : shift + (t - Tk) < 4 + (Tk - 5) + 1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hsh4 hs_lt5) (Nat.le_succ _)
    have h2 : 4 + (Tk - 5) + 1 = Tk := by
      rw [Nat.add_right_comm 4 _ 1, show 4 + 1 = 5 by rfl, Nat.add_sub_of_le h5]
    rwa [h2] at h1
  have h2sh_s : 2 * shift + 1 + 2 * (t - Tk + 1) ≤ 2 * Tk := by
    have h1 : 2 * shift + 2 * (t - Tk + 1) ≤ 2 * 4 + 2 * (Tk - 5) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 hsh4) (Nat.mul_le_mul_left 2 hs1_le5)
    have h10 : 10 ≤ 2 * Tk := Nat.le_trans (by decide : 10 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hTk36)
    have h2 : 2 * 4 + 2 * (Tk - 5) + 1 ≤ 2 * Tk := by
      rw [Nat.mul_sub_left_distrib, Nat.add_comm (2 * 4), ← Nat.sub_add_comm h10,
          ← Nat.sub_add_comm (Nat.le_trans h10 (Nat.le_add_right _ _)), Nat.add_assoc]
      exact Nat.sub_le_of_le_add (Nat.add_le_add_left (by decide : 2 * 4 + 1 ≤ 2 * 5) _)
    rw [Nat.add_right_comm (2 * shift) 1]
    exact Nat.le_trans (Nat.add_le_add_right h1 1) h2
  have hle_s2 : 2 * shift + 1 + 2 * (t - Tk) + 2 ≤ 2 * Tk := by
    rwa [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at h2sh_s
  have hgap_step : 2 * Tk - 2 * shift - 1 - 2 * (t - Tk) = 2 * Tk - 2 * shift - 1 - 2 * (t - Tk + 1) + 2 := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    symm
    apply Nat.eq_sub_of_add_eq
    have h1 : (2 * Tk - (2 * shift + 1 + 2 * (t - Tk) + 2)) + (2 * shift + 1 + 2 * (t - Tk) + 2) = 2 * Tk :=
      Nat.sub_add_cancel hle_s2
    simpa only [Nat.add_assoc, Nat.add_left_comm 2, Nat.add_comm 2] using h1
  have hw : 2 * (Tk + (t - Tk)) + 1 =
      (2 * (shift + (t - Tk)) + 1) + (2 * Tk - 2 * shift - 1 - 2 * (t - Tk + 1)) + 2 + (2 * (t - Tk) + 1) := by
    rw [Nat.add_assoc (2 * (shift + (t - Tk)) + 1) _ 2, ← hgap_step,
        Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc (2 * shift) 1 (2 * (t - Tk))]
    have hle : 2 * shift + 1 + 2 * (t - Tk) ≤ 2 * Tk := Nat.le_trans (Nat.le_add_right _ 2) hle_s2
    rw [Nat.add_right_comm (2 * shift) (2 * (t - Tk)) 1, Nat.add_sub_of_le hle, Nat.add_assoc]
  refine ⟨ht_eq, Nat.add_assoc Tk (t - Tk) 1,
          fun hs0 => by
            have hg := hgap_step
            rw [hs0] at hg ⊢
            rw [Nat.mul_zero, Nat.sub_zero, Nat.sub_sub] at hg
            exact hg.symm,
          fun hsne => ⟨Nat.pos_of_ne_zero hsne, Nat.le_of_lt hs_lt5, hgap_step⟩,
          Nat.succ_le_succ (Nat.zero_le _), hs1_le5,
          by rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one, Nat.add_right_comm],
          (Nat.add_assoc shift (t - Tk) 1).symm, hw, hsh_lt, hs_lt⟩

private theorem fz_step_zone_arith (C msOff L M R w0 ms0 Tk t : Nat) (hC : 24 ≤ C) (hC3 : C % 3 = 0)
    (hb0L : L + 6 ≤ ms0) (hb0R : ms0 + M + 6 ≤ w0 - R) (hRw0 : R ≤ w0)
    (hb1L : L + 6 ≤ 2 * (2 * C - 12) - msOff) (hb1R : 2 * (2 * C - 12) - msOff + M + 6 ≤ 4 * (2 * C - 12) - 9 - R)
    (hmodMs : (2 * (2 * C - 12) - msOff) % 3 = ms0 % 3) (hmodW : (4 * (2 * C - 12) - 9) % 3 = w0 % 3)
    (hTk : 2 * C - 12 ≤ Tk) (hTk3 : Tk % 3 = 0)
    (hconc : ¬ t < 2 * Tk - 5) (ht : t < 2 * Tk + 12) :
    let i := t - (2 * Tk - 5)
    (i < 17 ∧ t = 2 * Tk - 5 + i ∧ 2 * t + 1 = 4 * Tk - 9 + 2 * i ∧
     (i = 0 → t = 2 * Tk - 5) ∧ (i ≠ 0 → 1 ≤ i ∧ i ≤ 17) ∧
     t + 1 = 2 * Tk - 5 + (i + 1) ∧ 1 ≤ i + 1 ∧ i + 1 ≤ 17 ∧
     4 * Tk - 9 + 2 * (i + 1) = 4 * Tk - 9 + 2 * i + 2) ∧
    (L ≤ ms0 ∧ ms0 + M ≤ w0 + 2 * i - R ∧ R ≤ w0 + 2 * i ∧
     ms0 + M ≤ w0 + 2 * i + 2 - R ∧ R ≤ w0 + 2 * i + 2) ∧
    (L + 6 ≤ ms0 ∧ ms0 + M + 6 ≤ w0 + 2 * i - R ∧ R ≤ w0 + 2 * i) ∧
    (L + 6 ≤ 2 * Tk - msOff ∧ 2 * Tk - msOff + M + 6 ≤ 4 * Tk - 9 + 2 * i - R ∧ R ≤ 4 * Tk - 9 + 2 * i) ∧
    (2 * Tk - msOff) % 3 = ms0 % 3 ∧ (4 * Tk - 9 + 2 * i) % 3 = (w0 + 2 * i) % 3 := by
  dsimp only
  let T1 := 2 * C - 12
  let d := Tk - T1
  let i := t - (2 * Tk - 5)
  have hT1 : 36 ≤ T1 := fz_T1_ge36 C hC
  have hTk36 : 36 ≤ Tk := Nat.le_trans hT1 hTk
  have hTk_eq : Tk = T1 + d := (Nat.add_sub_of_le hTk).symm
  have hd3 : d % 3 = 0 := fz_mod3_sub_of_mod3 Tk T1 hTk hTk3 (fz_T1_mod3 C hC hC3)
  have h5_2Tk : 5 ≤ 2 * Tk := Nat.le_trans (by decide : 5 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hTk36)
  have h10_4Tk : 10 ≤ 4 * Tk := Nat.le_trans (by decide : 10 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hTk36)
  have hge : 2 * Tk - 5 ≤ t := Nat.le_of_not_lt hconc
  have hti : t = 2 * Tk - 5 + i := (Nat.add_sub_of_le hge).symm
  have hi17 : i < 17 := by
    apply Nat.sub_lt_left_of_lt_add hge
    rwa [← Nat.sub_add_comm h5_2Tk, Nat.add_sub_assoc (by decide : 5 ≤ 17)]
  have hw : 2 * t + 1 = 4 * Tk - 9 + 2 * i := by
    rw [hti, Nat.mul_add, Nat.mul_sub_left_distrib, ← Nat.mul_assoc 2 2, Nat.add_right_comm]
    have : 4 * Tk - 10 + 1 = 4 * Tk - 9 := by
      rw [← Nat.sub_add_comm h10_4Tk, Nat.sub_add_eq (4 * Tk + 1) 1 9, Nat.add_sub_cancel]
    rw [this]
  have hms_le : msOff ≤ 2 * T1 := by
    have hpos : 0 < 2 * T1 - msOff := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 L) hb1L)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have hR_4T1 : R ≤ 4 * T1 - 9 := by
    have hpos : 0 < 4 * T1 - 9 - R := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 _) hb1R)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have h2Tk_ms : 2 * Tk - msOff = (2 * T1 - msOff) + 2 * d := by rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm hms_le]
  have h4Tk_9 : 4 * Tk - 9 = (4 * T1 - 9) + 4 * d := by
    rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm (Nat.le_trans (by decide : 9 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hT1))]
  have hbuf_w0 : ms0 + M + 6 ≤ w0 + 2 * i - R := Nat.le_trans hb0R (Nat.sub_le_sub_right (Nat.le_add_right w0 _) R)
  have hbuf_Tk : 2 * Tk - msOff + M + 6 ≤ 4 * Tk - 9 + 2 * i - R := by
    rw [h2Tk_ms, h4Tk_9, Nat.add_right_comm _ (2 * d) M, Nat.add_right_comm _ (2 * d) 6]
    have h1 : (2 * T1 - msOff + M + 6) + 2 * d ≤ (4 * T1 - 9 - R) + 4 * d :=
      Nat.add_le_add hb1R (Nat.mul_le_mul_right d (by decide : 2 ≤ 4))
    rw [← Nat.sub_add_comm hR_4T1] at h1
    exact Nat.le_trans h1 (Nat.sub_le_sub_right (Nat.le_add_right _ (2 * i)) R)
  have hmodMs' : (2 * Tk - msOff) % 3 = ms0 % 3 := by
    rw [h2Tk_ms, Nat.add_mod, show (2 * d) % 3 = 0 by rw [Nat.mul_mod, hd3, Nat.mul_zero],
        Nat.add_zero, Nat.mod_mod, hmodMs]
  have hmodW' : (4 * Tk - 9 + 2 * i) % 3 = (w0 + 2 * i) % 3 := by
    rw [h4Tk_9, Nat.add_right_comm, Nat.add_mod, show (4 * d) % 3 = 0 by rw [Nat.mul_mod, hd3, Nat.mul_zero],
        Nat.add_zero, Nat.mod_mod, Nat.add_mod, hmodW, ← Nat.add_mod]
  refine ⟨⟨hi17, hti, hw,
           fun h0 => by dsimp only [i] at hti; rw [hti, h0, Nat.add_zero],
           fun hne => ⟨Nat.pos_of_ne_zero hne, Nat.le_of_lt hi17⟩,
           by rw [← Nat.add_assoc, ← hti], Nat.succ_le_succ (Nat.zero_le _), hi17,
           by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]⟩,
          ⟨Nat.le_trans (Nat.le_add_right L 6) hb0L,
           Nat.le_trans (Nat.le_add_right _ 6) hbuf_w0,
           Nat.le_trans hRw0 (Nat.le_add_right w0 _),
           Nat.le_trans (Nat.le_add_right _ 6) (Nat.le_trans hbuf_w0 (Nat.sub_le_sub_right (Nat.le_add_right _ 2) R)),
           Nat.le_trans hRw0 (Nat.le_trans (Nat.le_add_right w0 _) (Nat.le_add_right _ 2))⟩,
          ⟨hb0L, hbuf_w0, Nat.le_trans hRw0 (Nat.le_add_right w0 _)⟩,
          ⟨by rw [h2Tk_ms]; exact Nat.le_trans hb1L (Nat.le_add_right _ _),
           hbuf_Tk,
           by rw [h4Tk_9]; exact Nat.le_trans hR_4T1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩,
          hmodMs', hmodW'⟩

private theorem fiveZone_step_val (c : FiveZoneCert) (hb : c.b = 5 ∨ c.b = 7) (hC : 24 ≤ c.C) (ha : FiveZoneArith c)
    (hdim : ∀ i < 18, (c.zone i).L = c.L ∧ (c.zone i).M = c.M ∧ (c.zone i).R = c.R)
    (hzone_steps : allBelow 17 (fun i => checkStepBits c.b (c.w0 + 2 * i) (packZone (c.zone i) (c.w0 + 2 * i) c.ms0) (packZone (c.zone (i + 1)) (c.w0 + 2 * i + 2) c.ms0)) = true)
    (k : Nat) (hk : 1 ≤ k)
    (hval : ∀ t < fiveZoneT c.C k, ValidStep c.b (2 * t + 1)
      (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)
      (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (t + 1)))
    (hTk_conc : ∀ j < 2 * fiveZoneT c.C k + 1,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k) j =
      concatRow (2 * c.shift + 1) (2 * fiveZoneT c.C k - (2 * c.shift + 1))
        (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 c.shift)
        (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 0) j)
    (hseam_k : ∀ j < 4 * fiveZoneT c.C k - 9,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (2 * fiveZoneT c.C k - 5) j =
      evalZone (c.zone 0) (4 * fiveZoneT c.C k - 9) (2 * fiveZoneT c.C k - c.msOff) j) :
    ∀ t < fiveZoneT c.C (k + 1), ValidStep c.b (2 * t + 1)
      (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)
      (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (t + 1)) := by
  have hTk := fz_T1_le_Tk c.C k hk
  have hTk3 := fz_mod3_zero c.C k hC ha.hC3
  have hTnext := fiveZoneT_succ c.C k hC
  intro t ht
  by_cases hlt : t < fiveZoneT c.C k
  · exact hval t hlt
  · by_cases hconc : t < 2 * fiveZoneT c.C k - 5
    · let s := t - fiveZoneT c.C k
      obtain ⟨hts, hts1, hs0_eq, hsne, hs1_1, hs1_2, hlen_eq, hsh_eq, hw, hsh_lt, hs_lt⟩ :=
        fz_step_conc_arith c.C c.shift (fiveZoneT c.C k) t hC ha.hshift4 hTk hlt hconc
      rw [hts, hts1]
      have hp : ∀ j < 2 * (fiveZoneT c.C k + s) + 1,
          fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k + s) j =
          concatRow (2 * (c.shift + s) + 1) ((2 * fiveZoneT c.C k - 2 * c.shift - 1 - 2 * (s + 1)) + 2)
            (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (c.shift + s))
            (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 s) j := by
        intro j hj
        by_cases hs0 : s = 0
        · rw [hs0_eq hs0]; rw [hs0] at hj ⊢; simpa only [Nat.add_zero] using hTk_conc j (by simpa only [Nat.add_zero] using hj)
        · obtain ⟨a1, a2, a3⟩ := hsne hs0
          rw [fiveZoneRow_concat c.C c.shift c.msOff c.base c.zone hC ha.hshift4 k s j hk a1 a2, a3]
      have hn : ∀ j < 2 * (fiveZoneT c.C k + s) + 1 + 2,
          fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k + (s + 1)) j =
          concatRow (2 * (c.shift + s) + 1 + 2) (2 * fiveZoneT c.C k - 2 * c.shift - 1 - 2 * (s + 1))
            (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (c.shift + s + 1))
            (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (s + 1)) j := by
        intro j _
        rw [fiveZoneRow_concat c.C c.shift c.msOff c.base c.zone hC ha.hshift4 k (s + 1) j hk hs1_1 hs1_2, hlen_eq, hsh_eq]
      apply validStep_congr c.b (2 * (fiveZoneT c.C k + s) + 1) _ _ _ _ (fun j hj => (hp j hj).symm) (fun j hj => (hn j hj).symm)
      rw [hw]
      exact concatRow_validStep c.b (2 * (c.shift + s) + 1) (2 * fiveZoneT c.C k - 2 * c.shift - 1 - 2 * (s + 1)) (2 * s + 1)
        _ _ _ _ (hval (c.shift + s) hsh_lt) (hval s hs_lt)
    · rw [hTnext] at ht
      let i := t - (2 * fiveZoneT c.C k - 5)
      obtain ⟨⟨hi, hti, hw, hi0_eq, hine, hti1, hi1_1, hi1_2, hw2⟩, ⟨p1, p2, p3, p4, p5⟩, hbuf0, hbuf, hm1, hm2⟩ :=
        fz_step_zone_arith c.C c.msOff c.L c.M c.R c.w0 c.ms0 (fiveZoneT c.C k) t hC ha.hC3
          ha.hbuf0L ha.hbuf0R ha.hRw0 ha.hbuf1L ha.hbuf1R ha.hmodMs ha.hmodW hTk hTk3 hconc ht
      have hp : ∀ j < 2 * t + 1, fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t j =
          evalZone (c.zone i) (4 * fiveZoneT c.C k - 9 + 2 * i) (2 * fiveZoneT c.C k - c.msOff) j := by
        intro j hj
        by_cases hi0 : i = 0
        · rw [hi0_eq hi0, hi0]
          dsimp only [i] at hi0
          rw [hw, hi0] at hj
          simpa only [Nat.mul_zero, Nat.add_zero] using hseam_k j (by simpa only [Nat.mul_zero, Nat.add_zero] using hj)
        · obtain ⟨a1, a2⟩ := hine hi0
          rw [hti]; exact fiveZoneRow_zone c.C c.shift c.msOff c.base c.zone hC ha.hshift4 k i j hk a1 a2
      have hn : ∀ j < 2 * t + 1 + 2, fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (t + 1) j =
          evalZone (c.zone (i + 1)) (4 * fiveZoneT c.C k - 9 + 2 * i + 2) (2 * fiveZoneT c.C k - c.msOff) j := by
        intro j _
        rw [hti1, fiveZoneRow_zone c.C c.shift c.msOff c.base c.zone hC ha.hshift4 k (i + 1) j hk hi1_1 hi1_2, hw2]
      apply validStep_congr c.b (2 * t + 1) _ _ _ _ (fun j hj => (hp j hj).symm) (fun j hj => (hn j hj).symm)
      rw [hw]
      obtain ⟨d1L, d1M, d1R⟩ := hdim i (Nat.lt_succ_of_lt hi)
      obtain ⟨d2L, d2M, d2R⟩ := hdim (i + 1) (Nat.succ_lt_succ hi)
      have hv0 := validStep_evalZone_of_checkStepBits c.b (c.w0 + 2 * i) c.ms0 (c.zone i) (c.zone (i + 1)) hb
        (d1L ▸ p1) (d1M ▸ d1R ▸ p2) (d1R ▸ p3) (d2L ▸ p1) (d2M ▸ d2R ▸ p4) (d2R ▸ p5)
        (Rule30StripCertificates.allBelow_spec hzone_steps i hi)
      exact zone_step_sound c.b (c.zone i) (c.zone (i + 1)) (c.w0 + 2 * i) c.ms0
        (4 * fiveZoneT c.C k - 9 + 2 * i) (2 * fiveZoneT c.C k - c.msOff)
        (d2L.trans d1L.symm) (d2M.trans d1M.symm) (d2R.trans d1R.symm)
        (by rw [d1L, d1M, d1R]; exact hbuf0) (by rw [d1L, d1M, d1R]; exact hbuf) hm1 hm2 hv0

private theorem fz_sum_lin (S S1 S2 dW16 dW4 dWR dB B2 A3 wBase16 wSlope16 wTail4Base wTail4Slope wTailRBase wTailRSlope sumShift B D : Nat)
    (hS_lin : 2 * S + B2 = A3 + D)
    (hshift_eq : S1 + sumShift + (wTailRBase + dWR) = S)
    (hdrop4 : S2 + (wTail4Base + dW4) = S)
    (hBd : B2 = dB + 2 * B)
    (hmul_d : dB + 2 * dW4 + 2 * dWR = 2 * dW16)
    (hSl : B + 2 * wTail4Slope + 2 * wTailRSlope = 2 * wSlope16)
    (hC1 : 2 * (sumShift + (2 * wSlope16 - wBase16)) =
           2 * D + 2 * (2 * wTail4Slope - wTail4Base) + 2 * (2 * wTailRSlope - wTailRBase))
    (hB16 : wBase16 ≤ 2 * wSlope16) (hT4 : wTail4Base ≤ 2 * wTail4Slope) (hTR : wTailRBase ≤ 2 * wTailRSlope) :
    2 * (S + (S1 + S2) + (wBase16 + dW16)) + 2 * B2 = 3 * A3 + D := by
  omega

private theorem fz_sum_idx_arith (C shift msOff L M R Tk : Nat) (hC : 24 ≤ C) (hsh4 : shift ≤ 4)
    (hLR : L + R ≤ 2 * (2 * C - 12) - 9)
    (hb1L : L + 6 ≤ 2 * (2 * C - 12) - msOff) (hb1R : 2 * (2 * C - 12) - msOff + M + 6 ≤ 4 * (2 * C - 12) - 9 - R)
    (hTk : 2 * C - 12 ≤ Tk) :
    2 * Tk + 12 = Tk + (Tk - 4) + 16 ∧
    shift + (Tk - 4) + (4 - shift) = Tk ∧
    Tk - 4 + 4 = Tk ∧
    (∀ s < Tk - 4, 2 * (Tk + s) + 1 = (2 * (shift + s) + 1) + (2 * Tk - 2 * shift - 1 - 2 * s) + (2 * s + 1) ∧
      (s = 0 → 2 * Tk - 2 * shift - 1 - 0 = 2 * Tk - (2 * shift + 1)) ∧
      (s ≠ 0 → 1 ≤ s ∧ s ≤ Tk - 5)) ∧
    (∀ idx < 4, 1 + idx < 6 ∧ 13 + idx < 18 ∧ Tk - 5 + (1 + idx) = Tk - 4 + idx ∧
      2 * (Tk - 4 + idx) + 1 = 2 * Tk - 7 + 2 * idx ∧ L + R ≤ 2 * Tk - 7 + 2 * idx) ∧
    (∀ idx < 4 - shift, 1 + shift + idx < 6 ∧ 13 + shift + idx < 18 ∧
      Tk - 5 + (1 + shift + idx) = Tk - (4 - shift) + idx ∧
      shift + (Tk - 4) + idx = Tk - (4 - shift) + idx ∧
      2 * (Tk - (4 - shift) + idx) + 1 = 2 * Tk - 7 + 2 * shift + 2 * idx ∧
      L + R ≤ 2 * Tk - 7 + 2 * shift + 2 * idx) ∧
    (∀ idx < 16, idx + 1 < 18 ∧ Tk + (Tk - 4) + idx = 2 * Tk - 5 + (idx + 1) ∧
      2 * (2 * Tk - 5 + (idx + 1)) + 1 = 4 * Tk - 7 + 2 * idx ∧
      4 * Tk - 9 + 2 * (idx + 1) = 4 * Tk - 7 + 2 * idx ∧
      1 ≤ idx + 1 ∧ idx + 1 ≤ 17 ∧
      L ≤ 2 * Tk - msOff ∧ 2 * Tk - msOff + M ≤ 4 * Tk - 7 + 2 * idx - R ∧ R ≤ 4 * Tk - 7 + 2 * idx) := by
  let T1 := 2 * C - 12
  let d := Tk - T1
  have hT1 : 36 ≤ T1 := fz_T1_ge36 C hC
  have hTk36 : 36 ≤ Tk := Nat.le_trans hT1 hTk
  have hTk_eq : Tk = T1 + d := (Nat.add_sub_of_le hTk).symm
  have h4 : 4 ≤ Tk := Nat.le_trans (by decide : 4 ≤ 36) hTk36
  have h5 : 5 ≤ Tk := Nat.le_trans (by decide : 5 ≤ 36) hTk36
  have h8_2Tk : 8 ≤ 2 * Tk := Nat.le_trans (by decide : 8 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hTk36)
  have h10_4Tk : 10 ≤ 4 * Tk := Nat.le_trans (by decide : 10 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hTk36)
  have hLR_Tk : L + R ≤ 2 * Tk - 7 := Nat.le_trans hLR (Nat.le_trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hTk) 9) (Nat.sub_le_sub_left (by decide : 7 ≤ 9) _))
  have hms_le : msOff ≤ 2 * T1 := by
    have hpos : 0 < 2 * T1 - msOff := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 L) hb1L)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have hR_4T1 : R ≤ 4 * T1 - 9 := by
    have hpos : 0 < 4 * T1 - 9 - R := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 _) hb1R)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have h2Tk_ms : 2 * Tk - msOff = (2 * T1 - msOff) + 2 * d := by rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm hms_le]
  have h4Tk_9 : 4 * Tk - 9 = (4 * T1 - 9) + 4 * d := by
    rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm (Nat.le_trans (by decide : 9 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hT1))]
  have h9_7_4Tk : 4 * Tk - 9 + 2 = 4 * Tk - 7 := by
    have h9 : 9 ≤ 4 * Tk := Nat.le_trans (by decide : 9 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hTk36)
    rw [← Nat.sub_add_comm h9, Nat.sub_add_eq (4 * Tk + 2) 2 7, Nat.add_sub_cancel]
  have h8_7_2Tk : 2 * Tk - 8 + 1 = 2 * Tk - 7 := by
    rw [← Nat.sub_add_comm h8_2Tk, Nat.sub_add_eq (2 * Tk + 1) 1 7, Nat.add_sub_cancel]
  have hTk5_1 : Tk - 5 + 1 = Tk - 4 := by
    rw [← Nat.sub_add_comm h5, Nat.sub_add_eq (Tk + 1) 1 4, Nat.add_sub_cancel]
  have hsh_sub : shift + (Tk - 4) = Tk - (4 - shift) := by
    apply Nat.eq_sub_of_add_eq
    rw [Nat.add_right_comm shift (Tk - 4), Nat.add_comm shift (4 - shift),
        Nat.sub_add_cancel hsh4, Nat.add_comm 4, Nat.sub_add_cancel h4]
  refine ⟨?_, ?_, Nat.sub_add_cancel h4, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_assoc, show (Tk - 4) + 16 = Tk + 12 by
      rw [← Nat.sub_add_comm h4, Nat.add_sub_assoc (by decide : 4 ≤ 16)], ← Nat.add_assoc, ← Nat.two_mul]
  · rw [hsh_sub, Nat.sub_add_cancel (Nat.le_trans (Nat.sub_le 4 shift) h4)]
  · intro s hs
    have hs5 : s ≤ Tk - 5 := by
      have : s + 1 ≤ Tk - 4 := hs
      rw [← hTk5_1] at this; exact Nat.le_of_succ_le_succ this
    have hle : 2 * shift + 1 + 2 * s ≤ 2 * Tk := by
      have h1 : 2 * shift + 2 * s ≤ 2 * 4 + 2 * (Tk - 5) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hsh4) (Nat.mul_le_mul_left 2 hs5)
      have h10 : 10 ≤ 2 * Tk := Nat.le_trans (by decide : 10 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hTk36)
      have h2 : 2 * 4 + 2 * (Tk - 5) + 1 ≤ 2 * Tk := by
        rw [Nat.mul_sub_left_distrib, Nat.add_comm (2 * 4), ← Nat.sub_add_comm h10,
            ← Nat.sub_add_comm (Nat.le_trans h10 (Nat.le_add_right _ _)), Nat.add_assoc]
        exact Nat.sub_le_of_le_add (Nat.add_le_add_left (by decide : 2 * 4 + 1 ≤ 2 * 5) _)
      rw [Nat.add_right_comm (2 * shift) 1]; exact Nat.le_trans (Nat.add_le_add_right h1 1) h2
    refine ⟨by rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_add,
                   Nat.add_right_comm (2 * shift) (2 * s) 1, ← Nat.add_assoc (2 * shift) 1 (2 * s),
                   Nat.add_sub_of_le hle, Nat.add_assoc],
            fun _ => by rw [Nat.sub_zero, Nat.sub_sub],
            fun hne => ⟨Nat.pos_of_ne_zero hne, hs5⟩⟩
  · intro idx hidx
    refine ⟨Nat.lt_trans (Nat.add_lt_add_left hidx 1) (by decide),
            Nat.lt_trans (Nat.add_lt_add_left hidx 13) (by decide),
            by rw [← Nat.add_assoc, hTk5_1],
            by rw [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.add_right_comm, h8_7_2Tk],
            Nat.le_trans hLR_Tk (Nat.le_add_right _ _)⟩
  · intro idx hidx
    have hsh_idx : shift + idx < 4 := by
      have := Nat.add_lt_add_left hidx shift; rwa [Nat.add_sub_of_le hsh4] at this
    have he1 : 1 + shift + idx < 6 := by rw [Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left hsh_idx 1) (by decide)
    have he2 : 13 + shift + idx < 18 := by rw [Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left hsh_idx 13) (by decide)
    have he3 : Tk - 5 + (1 + shift + idx) = Tk - (4 - shift) + idx := by
      rw [← Nat.add_assoc (Tk - 5), ← Nat.add_assoc (Tk - 5), hTk5_1, Nat.add_comm (Tk - 4) shift, hsh_sub]
    have he5 : 2 * (Tk - (4 - shift) + idx) + 1 = 2 * Tk - 7 + 2 * shift + 2 * idx := by
      rw [← hsh_sub, Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib, Nat.add_right_comm _ (2 * idx) 1,
          Nat.add_assoc (2 * shift), h8_7_2Tk, Nat.add_comm (2 * shift)]
    exact ⟨he1, he2, he3, by rw [hsh_sub], he5, Nat.le_trans hLR_Tk (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
  · intro idx hidx
    have he2 : Tk + (Tk - 4) + idx = 2 * Tk - 5 + (idx + 1) := by
      rw [← Nat.add_sub_assoc h4, ← Nat.two_mul, Nat.add_comm idx 1, ← Nat.add_assoc,
          ← Nat.sub_add_comm (Nat.le_trans (by decide : 5 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hTk36)),
          Nat.sub_add_eq (2 * Tk + 1) 1 4, Nat.add_sub_cancel]
    have he4 : 4 * Tk - 9 + 2 * (idx + 1) = 4 * Tk - 7 + 2 * idx := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.add_right_comm _ (2 * idx) 2, h9_7_4Tk]
    have he3 : 2 * (2 * Tk - 5 + (idx + 1)) + 1 = 4 * Tk - 7 + 2 * idx := by
      rw [Nat.mul_add, Nat.mul_sub_left_distrib, ← Nat.mul_assoc 2 2, Nat.add_right_comm]
      have h10 : 4 * Tk - 10 + 1 = 4 * Tk - 9 := by
        rw [← Nat.sub_add_comm h10_4Tk, Nat.sub_add_eq (4 * Tk + 1) 1 9, Nat.add_sub_cancel]
      rw [h10, he4]
    have hbuf : 2 * Tk - msOff + M ≤ 4 * Tk - 7 + 2 * idx - R := by
      rw [h2Tk_ms, Nat.add_right_comm _ (2 * d) M]
      have h1 : (2 * T1 - msOff + M) + 2 * d ≤ (4 * T1 - 9 - R) + 4 * d :=
        Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ 6) hb1R) (Nat.mul_le_mul_right d (by decide : 2 ≤ 4))
      rw [← Nat.sub_add_comm hR_4T1, ← h4Tk_9] at h1
      exact Nat.le_trans h1 (Nat.sub_le_sub_right (Nat.le_trans (Nat.sub_le_sub_left (by decide : 7 ≤ 9) _) (Nat.le_add_right _ _)) R)
    have hR : R ≤ 4 * Tk - 7 + 2 * idx := by
      rw [← h9_7_4Tk]; exact Nat.le_trans hR_4T1 (by rw [h4Tk_9]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    exact ⟨Nat.lt_trans (Nat.succ_lt_succ hidx) (by decide), he2, he3, he4,
           Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.le_of_lt hidx),
           by rw [h2Tk_ms]; exact Nat.le_trans (Nat.le_add_right L 6) (Nat.le_trans hb1L (Nat.le_add_right _ _)),
           hbuf, hR⟩

private theorem fiveZone_step_sum (c : FiveZoneCert) (hC : 24 ≤ c.C) (ha : FiveZoneArith c)
    (hdim : ∀ i < 18, (c.zone i).L = c.L ∧ (c.zone i).M = c.M ∧ (c.zone i).R = c.R)
    (hsumShift : sumNat c.shift (fun t => popcountBits (2 * t + 1) (c.base t)) = c.sumShift)
    (k : Nat) (hk : 1 ≤ k)
    (htail : ∀ r < 6, ∀ j < 2 * (fiveZoneT c.C k - 5 + r) + 1,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - 5 + r) j =
      evalTwoZone (c.zone (12 + r)) (2 * (fiveZoneT c.C k - 5 + r) + 1) j)
    (hTk_conc : ∀ j < 2 * fiveZoneT c.C k + 1,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k) j =
      concatRow (2 * c.shift + 1) (2 * fiveZoneT c.C k - (2 * c.shift + 1))
        (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 c.shift)
        (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 0) j)
    (hwts_k :
      sumNat 16 (fun idx => zoneWeightFast (c.zone (idx + 1)) (4 * fiveZoneT c.C k - 7 + 2 * idx) (2 * fiveZoneT c.C k - c.msOff)) = c.wBase16 + (2 ^ k - 2) * c.wSlope16 ∧
      sumNat 4 (fun idx => twoZoneWeightFast (c.zone (13 + idx)) (2 * fiveZoneT c.C k - 7 + 2 * idx)) = c.wTail4Base + (2 ^ k - 2) * c.wTail4Slope ∧
      sumNat (4 - c.shift) (fun idx => twoZoneWeightFast (c.zone (13 + c.shift + idx)) (2 * fiveZoneT c.C k - 7 + 2 * c.shift + 2 * idx)) = c.wTailRBase + (2 ^ k - 2) * c.wTailRSlope)
    (hsum : 2 * sumNat (fiveZoneT c.C k) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) = c.A * 3 ^ k - c.B * 2 ^ k + c.D) :
    2 * sumNat (fiveZoneT c.C (k + 1)) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) = c.A * 3 ^ (k + 1) - c.B * 2 ^ (k + 1) + c.D := by
  have h2k : 2 ≤ 2 ^ k := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hTk := fz_T1_le_Tk c.C k hk
  have hTnext := fiveZoneT_succ c.C k hC
  obtain ⟨hsp_main, hsp_sh, hsp_4, hconc_a, h4_a, hR_a, h16_a⟩ :=
    fz_sum_idx_arith c.C c.shift c.msOff c.L c.M c.R (fiveZoneT c.C k) hC ha.hshift4 ha.hLR ha.hbuf1L ha.hbuf1R hTk
  rw [hTnext, hsp_main, sumNat_add, sumNat_add]
  have hconc_sum :
      sumNat (fiveZoneT c.C k - 4) (fun s => rowWeight (2 * (fiveZoneT c.C k + s) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k + s))) =
      sumNat (fiveZoneT c.C k - 4) (fun s => rowWeight (2 * (c.shift + s) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (c.shift + s))) +
      sumNat (fiveZoneT c.C k - 4) (fun s => rowWeight (2 * s + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 s)) := by
    have hwt_s : ∀ s < fiveZoneT c.C k - 4,
        rowWeight (2 * (fiveZoneT c.C k + s) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k + s)) =
        rowWeight (2 * (c.shift + s) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (c.shift + s)) +
        rowWeight (2 * s + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 s) := by
      intro s hs
      obtain ⟨hw, hs0_eq, hsne⟩ := hconc_a s hs
      rw [hw, ← concatRow_weight (2 * (c.shift + s) + 1) (2 * fiveZoneT c.C k - 2 * c.shift - 1 - 2 * s) (2 * s + 1)]
      apply sumNat_congr; intro j hj; congr 1
      by_cases hs0 : s = 0
      · have heq0 := hs0_eq hs0
        rw [hs0] at hj hw ⊢; rw [Nat.add_zero, Nat.mul_zero, heq0]; exact hTk_conc j (by rw [← hw, Nat.add_zero] at hj; exact hj)
      · obtain ⟨a1, a2⟩ := hsne hs0; exact fiveZoneRow_concat c.C c.shift c.msOff c.base c.zone hC ha.hshift4 k s j hk a1 a2
    rw [sumNat_congr _ _ _ hwt_s, sumNat_add_fn]
  have htail4_eq :
      sumNat 4 (fun idx => rowWeight (2 * (fiveZoneT c.C k - 4 + idx) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - 4 + idx))) =
      c.wTail4Base + (2 ^ k - 2) * c.wTail4Slope := by
    have hwt_t : ∀ idx < 4,
        rowWeight (2 * (fiveZoneT c.C k - 4 + idx) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - 4 + idx)) =
        twoZoneWeightFast (c.zone (13 + idx)) (2 * fiveZoneT c.C k - 7 + 2 * idx) := by
      intro idx hidx
      obtain ⟨a1, a2, a3, a4, a5⟩ := h4_a idx hidx
      have h1 := htail (1 + idx) a1
      rw [a3, ← Nat.add_assoc 12 1 idx, a4] at h1
      obtain ⟨hdL, _, hdR⟩ := hdim (13 + idx) a2
      rw [a4, ← evalTwoZone_weight (c.zone (13 + idx)) (2 * fiveZoneT c.C k - 7 + 2 * idx) (hdL ▸ hdR ▸ a5)]
      exact sumNat_congr _ _ _ (fun j hj => by rw [h1 j hj])
    rw [sumNat_congr 4 _ _ hwt_t]; exact hwts_k.2.1
  have htailR_eq :
      sumNat (4 - c.shift) (fun idx => rowWeight (2 * (fiveZoneT c.C k - (4 - c.shift) + idx) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - (4 - c.shift) + idx))) =
      c.wTailRBase + (2 ^ k - 2) * c.wTailRSlope := by
    have hwt_t : ∀ idx < 4 - c.shift,
        rowWeight (2 * (fiveZoneT c.C k - (4 - c.shift) + idx) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - (4 - c.shift) + idx)) =
        twoZoneWeightFast (c.zone (13 + c.shift + idx)) (2 * fiveZoneT c.C k - 7 + 2 * c.shift + 2 * idx) := by
      intro idx hidx
      obtain ⟨a1, a2, a3, _, a5, a6⟩ := hR_a idx hidx
      have h1 := htail (1 + c.shift + idx) a1
      rw [a3, show 12 + (1 + c.shift + idx) = 13 + c.shift + idx from by rw [← Nat.add_assoc, ← Nat.add_assoc], a5] at h1
      obtain ⟨hdL, _, hdR⟩ := hdim (13 + c.shift + idx) a2
      rw [a5, ← evalTwoZone_weight (c.zone (13 + c.shift + idx)) (2 * fiveZoneT c.C k - 7 + 2 * c.shift + 2 * idx) (hdL ▸ hdR ▸ a6)]
      exact sumNat_congr _ _ _ (fun j hj => by rw [h1 j hj])
    rw [sumNat_congr (4 - c.shift) _ _ hwt_t]; exact hwts_k.2.2
  have hshift_eq :
      sumNat (fiveZoneT c.C k - 4) (fun s => rowWeight (2 * (c.shift + s) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (c.shift + s))) +
      c.sumShift + (c.wTailRBase + (2 ^ k - 2) * c.wTailRSlope) =
      sumNat (fiveZoneT c.C k) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) := by
    have hsp := sumNat_add c.shift (fiveZoneT c.C k - 4) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t))
    have hsp2 := sumNat_add (c.shift + (fiveZoneT c.C k - 4)) (4 - c.shift) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t))
    rw [hsp_sh] at hsp2
    have hmid_tail : sumNat (4 - c.shift) (fun idx => rowWeight (2 * (c.shift + (fiveZoneT c.C k - 4) + idx) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (c.shift + (fiveZoneT c.C k - 4) + idx))) =
                     c.wTailRBase + (2 ^ k - 2) * c.wTailRSlope := by
      rw [← htailR_eq]
      exact sumNat_congr (4 - c.shift) _ _ (fun idx hidx => by rw [(hR_a idx hidx).2.2.2.1])
    have hsv : sumNat c.shift (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) = c.sumShift := by
      rw [← hsumShift]
      have hsh_T1 : c.shift ≤ 2 * c.C - 12 := Nat.le_trans ha.hshift4 (Nat.le_trans (by decide : 4 ≤ 2 * 24 - 12) (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hC) 12))
      exact sumNat_congr c.shift _ _ (fun t ht => by
        rw [← rowWeight_testBit_eq_popcountBits]
        exact sumNat_congr _ _ _ (fun j _ => by rw [fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t j (Nat.le_of_lt (Nat.lt_of_lt_of_le ht hsh_T1))]))
    rw [hsp2, hsp, hsv, hmid_tail, Nat.add_comm c.sumShift]
  have hdrop4 :
      sumNat (fiveZoneT c.C k - 4) (fun s => rowWeight (2 * s + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 s)) +
      (c.wTail4Base + (2 ^ k - 2) * c.wTail4Slope) =
      sumNat (fiveZoneT c.C k) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) := by
    have hsp := sumNat_add (fiveZoneT c.C k - 4) 4 (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t))
    rw [hsp_4] at hsp; rw [hsp, htail4_eq]
  have hmid16 :
      sumNat 16 (fun idx => rowWeight (2 * (fiveZoneT c.C k + (fiveZoneT c.C k - 4) + idx) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k + (fiveZoneT c.C k - 4) + idx))) =
      c.wBase16 + (2 ^ k - 2) * c.wSlope16 := by
    have hwt_m : ∀ idx < 16,
        rowWeight (2 * (fiveZoneT c.C k + (fiveZoneT c.C k - 4) + idx) + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k + (fiveZoneT c.C k - 4) + idx)) =
        zoneWeightFast (c.zone (idx + 1)) (4 * fiveZoneT c.C k - 7 + 2 * idx) (2 * fiveZoneT c.C k - c.msOff) := by
      intro idx hidx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h16_a idx hidx
      obtain ⟨hdL, hdM, hdR⟩ := hdim (idx + 1) a1
      rw [a2, a3, ← evalZone_weight (c.zone (idx + 1)) (4 * fiveZoneT c.C k - 7 + 2 * idx) (2 * fiveZoneT c.C k - c.msOff) (hdL ▸ a7) (hdM ▸ hdR ▸ a8) (hdR ▸ a9)]
      exact sumNat_congr _ _ _ (fun j _ => by
        rw [fiveZoneRow_zone c.C c.shift c.msOff c.base c.zone hC ha.hshift4 k (idx + 1) j hk a5 a6, a4])
    rw [sumNat_congr 16 _ _ hwt_m]; exact hwts_k.1
  rw [hconc_sum, hmid16]
  have hBA : c.B * 2 ^ k ≤ c.A * 3 ^ k := by
    cases k with
    | zero => exact absurd hk (Nat.not_le_of_lt (by decide : 0 < 1))
    | succ r =>
      have hpow : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
      rw [Nat.pow_succ 2, Nat.pow_succ 3, Nat.mul_left_comm c.B, Nat.mul_left_comm c.A,
          Nat.mul_comm c.B 2, Nat.mul_comm c.A 3]
      exact Nat.mul_le_mul hpow ha.hBA
  have hBA1 : c.B * 2 ^ (k + 1) ≤ c.A * 3 ^ (k + 1) := by
    rw [Nat.pow_succ 2, Nat.pow_succ 3, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (c.B * 2 ^ k) (by decide : 2 ≤ 3)) (Nat.mul_le_mul_right 3 hBA)
  have hS_lin : 2 * sumNat (fiveZoneT c.C k) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) + c.B * 2 ^ k = c.A * 3 ^ k + c.D := by
    rw [hsum, Nat.add_right_comm, Nat.sub_add_cancel hBA]
  have h3p : c.A * 3 ^ (k + 1) = 3 * (c.A * 3 ^ k) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3]
  have h2p : c.B * 2 ^ (k + 1) = 2 * (c.B * 2 ^ k) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
  have hBd : c.B * 2 ^ k = (2 ^ k - 2) * c.B + 2 * c.B := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2k, Nat.mul_comm]
  have hmul_d : (2 ^ k - 2) * c.B + 2 * ((2 ^ k - 2) * c.wTail4Slope) + 2 * ((2 ^ k - 2) * c.wTailRSlope) = 2 * ((2 ^ k - 2) * c.wSlope16) := by
    have h := congrArg ((2 ^ k - 2) * ·) ha.hSlope
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (2 ^ k - 2) 2, Nat.mul_left_comm (2 ^ k - 2) 2, Nat.mul_left_comm (2 ^ k - 2) 2] at h
    exact h
  have hgoal_lin := fz_sum_lin _ _ _ ((2 ^ k - 2) * c.wSlope16) ((2 ^ k - 2) * c.wTail4Slope) ((2 ^ k - 2) * c.wTailRSlope)
    ((2 ^ k - 2) * c.B) (c.B * 2 ^ k) (c.A * 3 ^ k) c.wBase16 c.wSlope16 c.wTail4Base c.wTail4Slope c.wTailRBase c.wTailRSlope
    c.sumShift c.B c.D hS_lin hshift_eq hdrop4 hBd hmul_d ha.hSlope ha.hConst ha.hB16 ha.hT4 ha.hTR
  rw [← h3p, ← h2p] at hgoal_lin
  exact Nat.add_right_cancel (m := c.B * 2 ^ (k + 1)) (by
    rw [hgoal_lin, Nat.add_right_comm (c.A * 3 ^ (k + 1) - c.B * 2 ^ (k + 1)) c.D, Nat.sub_add_cancel hBA1])

private theorem fz_base_tail_arith (C L R r : Nat) (hC : 24 ≤ C) (hLR : L + R ≤ 2 * (2 * C - 12) - 9) (hr : r < 6) :
    (2 * C - 12) - 5 + r = 2 * C - 17 + r ∧
    (2 * C - 12) - 5 + r ≤ 2 * C - 12 ∧
    12 + r < 18 ∧
    L + R ≤ 2 * (2 * C - 17 + r) + 1 := by
  have hT1 : 36 ≤ 2 * C - 12 := fz_T1_ge36 C hC
  have h5 : 5 ≤ 2 * C - 12 := Nat.le_trans (by decide : 5 ≤ 36) hT1
  have h10 : 10 ≤ 2 * (2 * C - 12) := Nat.le_trans (by decide : 10 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hT1)
  have heq : (2 * C - 12) - 5 = 2 * C - 17 := Nat.sub_sub (2 * C) 12 5
  have hle : (2 * C - 12) - 5 + r ≤ 2 * C - 12 := by
    have : (2 * C - 12) - 5 + r ≤ (2 * C - 12) - 5 + 5 := Nat.add_le_add_left (Nat.le_of_lt_succ hr) _
    rwa [Nat.sub_add_cancel h5] at this
  have hLR' : L + R ≤ 2 * (2 * C - 17 + r) + 1 := by
    rw [← heq, Nat.mul_add, Nat.mul_sub_left_distrib, Nat.add_right_comm]
    have h9 : 2 * (2 * C - 12) - 10 + 1 = 2 * (2 * C - 12) - 9 := by
      rw [← Nat.sub_add_comm h10, Nat.sub_add_eq (2 * (2 * C - 12) + 1) 1 9, Nat.add_sub_cancel]
    rw [h9]; exact Nat.le_trans hLR (Nat.le_add_right _ _)
  exact ⟨congrArg (· + r) heq, hle, Nat.add_lt_add_left hr 12, hLR'⟩

private theorem fz_step_tail_arith (C msOff L M R msMod Tk idx : Nat) (hC : 24 ≤ C) (hC3 : C % 3 = 0)
    (hb1L : L + 6 ≤ 2 * (2 * C - 12) - msOff) (hb1R : 2 * (2 * C - 12) - msOff + M + 6 ≤ 4 * (2 * C - 12) - 9 - R)
    (hmh : (2 * (2 * C - 12) - msOff) % 3 = msMod % 3)
    (hTk : 2 * C - 12 ≤ Tk) (hTk3 : Tk % 3 = 0) (hidx : idx < 6) :
    (2 * Tk + 12) - 5 + idx = 2 * Tk - 5 + (12 + idx) ∧
    1 ≤ 12 + idx ∧ 12 + idx ≤ 17 ∧ 12 + idx < 18 ∧
    2 * (2 * Tk - 5 + (12 + idx)) + 1 = 4 * Tk - 9 + 2 * (12 + idx) ∧
    (2 * Tk - msOff) % 3 = msMod % 3 ∧
    L ≤ 2 * Tk - msOff ∧
    2 * Tk - msOff + M ≤ 4 * Tk - 9 + 2 * (12 + idx) - R := by
  let T1 := 2 * C - 12
  let d := Tk - T1
  have hT1 : 36 ≤ T1 := fz_T1_ge36 C hC
  have hTk36 : 36 ≤ Tk := Nat.le_trans hT1 hTk
  have hTk_eq : Tk = T1 + d := (Nat.add_sub_of_le hTk).symm
  have hd3 : d % 3 = 0 := fz_mod3_sub_of_mod3 Tk T1 hTk hTk3 (fz_T1_mod3 C hC hC3)
  have h5_2Tk : 5 ≤ 2 * Tk := Nat.le_trans (by decide : 5 ≤ 2 * 36) (Nat.mul_le_mul_left 2 hTk36)
  have h10_4Tk : 10 ≤ 4 * Tk := Nat.le_trans (by decide : 10 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hTk36)
  have hms_le : msOff ≤ 2 * T1 := by
    have hpos : 0 < 2 * T1 - msOff := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 L) hb1L)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have hR_4T1 : R ≤ 4 * T1 - 9 := by
    have hpos : 0 < 4 * T1 - 9 - R := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans (Nat.le_add_left 6 _) hb1R)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  have h2Tk_ms : 2 * Tk - msOff = (2 * T1 - msOff) + 2 * d := by rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm hms_le]
  have h4Tk_9 : 4 * Tk - 9 = (4 * T1 - 9) + 4 * d := by
    rw [hTk_eq, Nat.mul_add, Nat.sub_add_comm (Nat.le_trans (by decide : 9 ≤ 4 * 36) (Nat.mul_le_mul_left 4 hT1))]
  have he1 : (2 * Tk + 12) - 5 + idx = 2 * Tk - 5 + (12 + idx) := by
    rw [Nat.sub_add_comm h5_2Tk, Nat.add_assoc]
  have he5 : 2 * (2 * Tk - 5 + (12 + idx)) + 1 = 4 * Tk - 9 + 2 * (12 + idx) := by
    rw [Nat.mul_add, Nat.mul_sub_left_distrib, ← Nat.mul_assoc 2 2, Nat.add_right_comm]
    have h10 : 4 * Tk - 10 + 1 = 4 * Tk - 9 := by
      rw [← Nat.sub_add_comm h10_4Tk, Nat.sub_add_eq (4 * Tk + 1) 1 9, Nat.add_sub_cancel]
    rw [h10]
  have he6 : (2 * Tk - msOff) % 3 = msMod % 3 := by
    rw [h2Tk_ms, Nat.add_mod, show (2 * d) % 3 = 0 by rw [Nat.mul_mod, hd3, Nat.mul_zero],
        Nat.add_zero, Nat.mod_mod, hmh]
  have he8 : 2 * Tk - msOff + M ≤ 4 * Tk - 9 + 2 * (12 + idx) - R := by
    rw [h2Tk_ms, Nat.add_right_comm _ (2 * d) M]
    have h1 : (2 * T1 - msOff + M) + 2 * d ≤ (4 * T1 - 9 - R) + 4 * d :=
      Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ 6) hb1R) (Nat.mul_le_mul_right d (by decide : 2 ≤ 4))
    rw [← Nat.sub_add_comm hR_4T1, ← h4Tk_9] at h1
    exact Nat.le_trans h1 (Nat.sub_le_sub_right (Nat.le_add_right _ _) R)
  exact ⟨he1, Nat.le_trans (by decide : 1 ≤ 12) (Nat.le_add_right 12 idx),
         Nat.le_of_lt_succ (Nat.add_lt_add_left hidx 12), Nat.add_lt_add_left hidx 12,
         he5, he6, by rw [h2Tk_ms]; exact Nat.le_trans (Nat.le_add_right L 6) (Nat.le_trans hb1L (Nat.le_add_right _ _)), he8⟩

theorem fiveZone_spec (c : FiveZoneCert)
    (hb : c.b = 5 ∨ c.b = 7) (hC : 24 ≤ c.C) (ha : FiveZoneArith c)
    (h0bit : (c.base 0).testBit 0 = true)
    (hbase_valid : allBelow (2 * c.C - 12) (fun t => checkStepBits c.b (2 * t + 1) (c.base t) (c.base (t + 1))) = true)
    (hdims : allBelow 18 (fun i => (c.zone i).L == c.L && (c.zone i).M == c.M && (c.zone i).R == c.R) = true)
    (hbulk17 : (c.zone 17).bL0 = false ∧ (c.zone 17).bL1 = false ∧ (c.zone 17).bL2 = false)
    (htail_base : allBelow 6 (fun r => c.base (2 * c.C - 17 + r) == packTwoZone (c.zone (12 + r)) (2 * (2 * c.C - 17 + r) + 1)) = true)
    (hzone_steps : allBelow 17 (fun i => checkStepBits c.b (c.w0 + 2 * i) (packZone (c.zone i) (c.w0 + 2 * i) c.ms0) (packZone (c.zone (i + 1)) (c.w0 + 2 * i + 2) c.ms0)) = true)
    (hhealed : allBelow 6 (fun r => isHealedZone (c.zone (12 + r)) c.msMod) = true)
    (hseam : checkConcatBits (c.zone (12 + c.shift)) (c.zone 12) (c.zone 0) (2 * (2 * c.C - 12) - 9 + 2 * c.shift) (9 - 2 * c.shift) (2 * (2 * c.C - 12) - 9) (2 * (2 * c.C - 12) - c.msOff) = true)
    (ht0 : packTwoZone (c.zone 17) (2 * (2 * c.C - 12) + 1) =
           glueBits (2 * (2 * c.C - 12)) (c.base c.shift &&& ((1 <<< (2 * c.shift + 1)) - 1)) (c.base 0))
    (hsums :
      sumNat c.shift (fun t => popcountBits (2 * t + 1) (c.base t)) = c.sumShift ∧
      sumNat (c.C - 12) (fun t => popcountBits (2 * t + 1) (c.base t)) = c.sumT0 ∧
      sumNat (2 * c.C - 12) (fun t => popcountBits (2 * t + 1) (c.base t)) = c.sumT1)
    (hwts :
      sumNat 16 (fun idx => zoneWeightFast (c.zone (idx + 1)) (4 * (2 * c.C - 12) - 7 + 2 * idx) (2 * (2 * c.C - 12) - c.msOff)) = c.wBase16 ∧
      sumNat 16 (fun idx => (2 * (c.C / 3)) * zoneBulkLWt (c.zone (idx + 1)) + (2 * (c.C / 3)) * zoneBulkRWt (c.zone (idx + 1))) = c.wSlope16 ∧
      sumNat 4 (fun idx => twoZoneWeightFast (c.zone (13 + idx)) (2 * (2 * c.C - 12) - 7 + 2 * idx)) = c.wTail4Base ∧
      sumNat 4 (fun idx => (2 * (c.C / 3)) * zoneBulkLWt (c.zone (13 + idx))) = c.wTail4Slope ∧
      sumNat (4 - c.shift) (fun idx => twoZoneWeightFast (c.zone (13 + c.shift + idx)) (2 * (2 * c.C - 12) - 7 + 2 * c.shift + 2 * idx)) = c.wTailRBase ∧
      sumNat (4 - c.shift) (fun idx => (2 * (c.C / 3)) * zoneBulkLWt (c.zone (13 + c.shift + idx))) = c.wTailRSlope) :
    let row := fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4
    row 0 0 = true ∧
    (∀ t, ValidStep c.b (2 * t + 1) (row t) (row (t + 1))) ∧
    (∀ k : Nat, 2 * sumNat (c.C * 2 ^ k - 12) (fun t => rowWeight (2 * t + 1) (row t)) = c.A * 3 ^ k + c.D - c.B * 2 ^ k) := by
  let T1 := 2 * c.C - 12
  have hdim : ∀ i < 18, (c.zone i).L = c.L ∧ (c.zone i).M = c.M ∧ (c.zone i).R = c.R := fun i hi => by
    have h := Rule30StripCertificates.allBelow_spec hdims i hi
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  let Inv : Nat → Prop := fun k =>
    (∀ t < fiveZoneT c.C k, ValidStep c.b (2 * t + 1)
      (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)
      (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (t + 1))) ∧
    (∀ r < 6, ∀ j < 2 * (fiveZoneT c.C k - 5 + r) + 1,
      fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (fiveZoneT c.C k - 5 + r) j =
      evalTwoZone (c.zone (12 + r)) (2 * (fiveZoneT c.C k - 5 + r) + 1) j) ∧
    2 * sumNat (fiveZoneT c.C k) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) = c.A * 3 ^ k - c.B * 2 ^ k + c.D
  have hInv1 : Inv 1 := by
    have hT1 : fiveZoneT c.C 1 = T1 := by unfold fiveZoneT; dsimp only [T1]; rw [Nat.pow_one, Nat.mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [hT1] at ht
      have hv := validStep_of_checkStepBits c.b (2 * t + 1) (c.base t) (c.base (t + 1)) hb
        (Rule30StripCertificates.allBelow_spec hbase_valid t ht)
      exact validStep_congr c.b (2 * t + 1) _ _ _ _
        (fun j _ => (fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t j (Nat.le_of_lt ht)).symm)
        (fun j _ => (fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (t + 1) j (Nat.succ_le_of_lt ht)).symm) hv
    · intro r hr j hj
      rw [hT1] at hj ⊢
      obtain ⟨heq_t, hle_t, h12r, hLR_r⟩ := fz_base_tail_arith c.C c.L c.R r hC ha.hLR hr
      rw [fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 (T1 - 5 + r) j hle_t, heq_t]
      have hbeq := beq_iff_eq.mp (Rule30StripCertificates.allBelow_spec htail_base r hr)
      have hb' := congrArg (fun n => n.testBit j) hbeq
      obtain ⟨hdL, _, hdR⟩ := hdim (12 + r) h12r
      rwa [testBit_packTwoZone (c.zone (12 + r)) (2 * (2 * c.C - 17 + r) + 1) j (hdL ▸ hdR ▸ hLR_r)] at hb'
    · rw [hT1]
      have hsum_eq : sumNat T1 (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) = c.sumT1 := by
        rw [← hsums.2.2]
        exact sumNat_congr T1 _ _ (fun t ht => by
          rw [← rowWeight_testBit_eq_popcountBits]
          exact sumNat_congr _ _ _ (fun j _ => by rw [fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t j (Nat.le_of_lt ht)]))
      rw [hsum_eq, Nat.pow_one, Nat.pow_one, Nat.mul_comm c.A 3, Nat.mul_comm c.B 2]
      exact ha.hT1
  have hInv_all : ∀ k, 1 ≤ k → Inv k := by
    intro k hk
    induction k with
    | zero => exact absurd hk (Nat.not_le_of_lt (by decide : 0 < 1))
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr; exact hInv1
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
        obtain ⟨hval, htail, hsum⟩ := ih hr1
        have hTk_conc := fiveZone_Tk_conc c hC ha hdim hbulk17 ht0 r hr1 htail
        have hseam_k := fiveZone_seam_k c hC ha hdim hseam r hr1 htail
        have hwts_k := fiveZone_weights_linear c hC ha hdim hwts r hr1
        have hTnext := fiveZoneT_succ c.C r hC
        have hTr := fz_T1_le_Tk c.C r hr1
        have hTr3 := fz_mod3_zero c.C r hC ha.hC3
        refine ⟨fiveZone_step_val c hb hC ha hdim hzone_steps r hr1 hval hTk_conc hseam_k, ?_,
                fiveZone_step_sum c hC ha hdim hsums.1 r hr1 htail hTk_conc hwts_k hsum⟩
        intro idx hidx j _
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
          fz_step_tail_arith c.C c.msOff c.L c.M c.R c.msMod (fiveZoneT c.C r) idx hC ha.hC3 ha.hbuf1L ha.hbuf1R ha.hmodHeal hTr hTr3 hidx
        rw [hTnext, e1, fiveZoneRow_zone c.C c.shift c.msOff c.base c.zone hC ha.hshift4 r (12 + idx) j hr1 e2 e3, e5]
        obtain ⟨hdL, hdM, hdR⟩ := hdim (12 + idx) e4
        exact evalZone_eq_twoZone (c.zone (12 + idx)) (4 * fiveZoneT c.C r - 9 + 2 * (12 + idx)) (2 * fiveZoneT c.C r - c.msOff) c.msMod
          e6 (Rule30StripCertificates.allBelow_spec hhealed idx hidx) (hdL ▸ e7) (hdM ▸ hdR ▸ e8) j
  refine ⟨by rw [fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 0 0 (Nat.zero_le _)]; exact h0bit, ?_, ?_⟩
  · intro t
    have hlt : t < fiveZoneT c.C (t + 1) := by
      unfold fiveZoneT
      have h1 : t + 1 < 2 ^ (t + 1) := Nat.lt_two_pow_self
      have h2 : 24 * (t + 1) ≤ c.C * 2 ^ (t + 1) := Nat.mul_le_mul hC (Nat.le_of_lt h1)
      have h3 : t + 12 < 24 * (t + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 12 < 24) t) (Nat.add_le_add_right (Nat.le_mul_of_pos_left t (by decide)) 24)
      exact Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le h3 h2)
    exact (hInv_all (t + 1) (Nat.succ_le_succ (Nat.zero_le t))).1 t hlt
  · intro k
    cases k with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one]
      have hC_le : c.C - 12 ≤ 2 * c.C - 12 := Nat.sub_le_sub_right (Nat.le_mul_of_pos_left c.C (by decide)) 12
      have hsum0 : sumNat (c.C - 12) (fun t => rowWeight (2 * t + 1) (fiveZoneRow c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t)) = c.sumT0 := by
        rw [← hsums.2.1]
        exact sumNat_congr (c.C - 12) _ _ (fun t ht => by
          rw [← rowWeight_testBit_eq_popcountBits]
          exact sumNat_congr _ _ _ (fun j _ => by rw [fiveZoneRow_le c.C c.shift c.msOff c.base c.zone hC ha.hshift4 t j (Nat.le_of_lt (Nat.lt_of_lt_of_le ht hC_le))]))
      rw [hsum0]
      exact Nat.eq_sub_of_add_eq ha.hT0
    | succ r =>
      have hm := (hInv_all (r + 1) (Nat.succ_le_succ (Nat.zero_le r))).2.2
      have hpow : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
      have hBA : c.B * 2 ^ (r + 1) ≤ c.A * 3 ^ (r + 1) := by
        rw [Nat.pow_succ 2, Nat.pow_succ 3, Nat.mul_left_comm c.B, Nat.mul_left_comm c.A,
            Nat.mul_comm c.B 2, Nat.mul_comm c.A 3]
        exact Nat.mul_le_mul hpow ha.hBA
      unfold fiveZoneT at hm
      rw [hm, Nat.sub_add_comm hBA]

/-! ### Plain-`Nat` boundary-step helpers for deterministic and Rule 94 witnesses -/

private theorem eca26_mod2_interior (j : Nat) (hj2 : 2 ≤ j) :
    ecaBit 26 (tripleOf ((j - 2) % 2 == 0) ((j - 1) % 2 == 0) (j % 2 == 0)) = false := by
  have hm : j % 2 < 2 := Nat.mod_lt j (by decide)
  have ⟨h1, h2⟩ : (j - 2) % 2 = j % 2 ∧ (j - 1) % 2 = (j % 2 + 1) % 2 := by omega
  rw [h1, h2]
  generalize j % 2 = r at hm
  match r, hm with | 0, _ | 1, _ => rfl

theorem step26_mod2 (N j : Nat) (hN : 4 ≤ N) (hmod2 : N % 2 = 0) (hj : j < N + 1)
    (r : Nat → Bool) (hr : ∀ i < N - 1, r i = (i % 2 == 0)) :
    ecaBit 26 (tripleAt (N - 1) r j) = ((j == 0) || (j == N)) := by
  unfold tripleAt rowAt
  have h3 : 3 ≤ N - 1 := Nat.le_sub_of_add_le hN
  match j with
  | 0 => simp only [Nat.not_le.mpr (by decide : 0 < 2), Nat.not_le.mpr (by decide : 0 < 1),
                    Nat.lt_of_lt_of_le (by decide : 0 < 3) h3, ↓reduceIte, hr 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3)]; rfl
  | 1 =>
    have hne : (1 == N) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 4) hN))
    simp only [Nat.not_le.mpr (by decide : 1 < 2), Nat.le_refl 1,
               Nat.lt_of_lt_of_le (by decide : 0 < 3) h3, Nat.lt_of_lt_of_le (by decide : 1 < 3) h3,
               ↓reduceIte, hr 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3),
               hr 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3), hne]; rfl
  | k + 2 =>
    have p2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
    have p1 : 1 ≤ k + 2 := Nat.le_add_left 1 (k + 1)
    have hleN : k + 2 ≤ N := Nat.le_of_lt_succ hj
    by_cases hje : k + 2 = N
    · rw [hje]
      have p2N : 2 ≤ N := Nat.le_trans (by decide : 2 ≤ 4) hN
      have p1N : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 4) hN
      have hlt2 : N - 2 < N - 1 := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (by decide : 1 < 4) hN) (by decide : 1 < 2)
      have n1 : ¬ N - 1 < N - 1 := Nat.lt_irrefl _
      have n0 : ¬ N < N - 1 := Nat.not_lt.mpr (Nat.sub_le N 1)
      have hev : (N - 2) % 2 = 0 := by
        have hsum : (N - 2 + 2) % 2 = 0 := by rw [Nat.sub_add_cancel p2N]; exact hmod2
        rwa [Nat.add_mod_right] at hsum
      simp only [p2N, p1N, hlt2, n1, n0, ↓reduceIte, hr (N - 2) hlt2, hev, beq_self_eq_true, Bool.or_true]; rfl
    · have hltN : k + 2 < N := Nat.lt_of_le_of_ne hleN hje
      have hleN1 : k + 2 ≤ N - 1 := Nat.le_sub_of_add_le hltN
      have z0 : (k + 2 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
      have zN : (k + 2 == N) = false := beq_false_of_ne hje
      by_cases hje1 : k + 2 = N - 1
      · have hlt2 : k + 2 - 2 < N - 1 := by rw [hje1]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3) (by decide : 0 < 2)
        have hlt1 : k + 2 - 1 < N - 1 := by rw [hje1]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3) (by decide : 0 < 1)
        have n0 : ¬ k + 2 < N - 1 := by rw [hje1]; exact Nat.lt_irrefl _
        have h2m : (k + 2 - 2) % 2 = 1 := by
          rw [hje1, Nat.sub_sub]
          have hsum : (N - 3 + 3) % 2 = 0 := by rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 4) hN)]; exact hmod2
          rw [Nat.add_mod] at hsum; have hlt := Nat.mod_lt (N - 3) (by decide : 0 < 2)
          generalize (N - 3) % 2 = r at hsum hlt; match r, hlt, hsum with | 1, _, _ => rfl
        have h1m : (k + 2 - 1) % 2 = 0 := by
          rw [hje1, Nat.sub_sub]
          have hsum : (N - 2 + 2) % 2 = 0 := by rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 4) hN)]; exact hmod2
          rwa [Nat.add_mod_right] at hsum
        simp only [p2, p1, hlt2, hlt1, n0, ↓reduceIte, hr _ hlt2, hr _ hlt1, h2m, h1m, z0, zN]; rfl
      · have hlt0 : k + 2 < N - 1 := Nat.lt_of_le_of_ne hleN1 hje1
        have hlt2 : k + 2 - 2 < N - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ 2) hlt0
        have hlt1 : k + 2 - 1 < N - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt0
        simp only [p2, p1, hlt2, hlt1, hlt0, ↓reduceIte, hr _ hlt2, hr _ hlt1, hr _ hlt0, z0, zN, Bool.or_false]
        exact eca26_mod2_interior (k + 2) p2

private theorem eca22_mod4_interior (j : Nat) (hj2 : 2 ≤ j) :
    ecaBit 22 (tripleOf (((j - 2) % 4 == 0) || ((j - 2) % 4 == 1) || ((j - 2) % 4 == 2))
                        (((j - 1) % 4 == 0) || ((j - 1) % 4 == 1) || ((j - 1) % 4 == 2))
                        ((j % 4 == 0) || (j % 4 == 1) || (j % 4 == 2))) = false := by
  have hm : j % 4 < 4 := Nat.mod_lt j (by decide)
  have h1 : (j - 2) % 4 = (j % 4 + 2) % 4 := by
    have hsum : (j - 2 + 2) % 4 = j % 4 := by rw [Nat.sub_add_cancel hj2]
    rw [← hsum, Nat.add_mod (j - 2) 2 4]
    have hlt := Nat.mod_lt (j - 2) (by decide : 0 < 4)
    generalize (j - 2) % 4 = r at hlt; match r, hlt with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have h2 : (j - 1) % 4 = (j % 4 + 3) % 4 := by
    have hsum : (j - 1 + 1) % 4 = j % 4 := by rw [Nat.sub_add_cancel (Nat.le_of_succ_le hj2)]
    rw [← hsum, Nat.add_mod (j - 1) 1 4]
    have hlt := Nat.mod_lt (j - 1) (by decide : 0 < 4)
    generalize (j - 1) % 4 = r at hlt; match r, hlt with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  rw [h1, h2]
  generalize j % 4 = r at hm
  match r, hm with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem step22_mod4 (N j : Nat) (hN : 8 ≤ N) (hmod4 : N % 4 = 0) (hj : j < N + 1)
    (r : Nat → Bool) (hr : ∀ i < N - 1, r i = ((i % 4 == 0) || (i % 4 == 1) || (i % 4 == 2))) :
    ecaBit 22 (tripleAt (N - 1) r j) = ((j == 0) || (j == N)) := by
  unfold tripleAt rowAt
  have h7 : 7 ≤ N - 1 := Nat.le_sub_of_add_le hN
  match j with
  | 0 => simp only [Nat.not_le.mpr (by decide : 0 < 2), Nat.not_le.mpr (by decide : 0 < 1),
                    Nat.lt_of_lt_of_le (by decide : 0 < 7) h7, ↓reduceIte, hr 0 (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7)]; rfl
  | 1 =>
    have hne : (1 == N) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 8) hN))
    simp only [Nat.not_le.mpr (by decide : 1 < 2), Nat.le_refl 1,
               Nat.lt_of_lt_of_le (by decide : 0 < 7) h7, Nat.lt_of_lt_of_le (by decide : 1 < 7) h7,
               ↓reduceIte, hr 0 (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7),
               hr 1 (Nat.lt_of_lt_of_le (by decide : 1 < 7) h7), hne]; rfl
  | k + 2 =>
    have p2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
    have p1 : 1 ≤ k + 2 := Nat.le_add_left 1 (k + 1)
    have hleN : k + 2 ≤ N := Nat.le_of_lt_succ hj
    by_cases hje : k + 2 = N
    · rw [hje]
      have p2N : 2 ≤ N := Nat.le_trans (by decide : 2 ≤ 8) hN
      have p1N : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 8) hN
      have hlt2 : N - 2 < N - 1 := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (by decide : 1 < 8) hN) (by decide : 1 < 2)
      have n1 : ¬ N - 1 < N - 1 := Nat.lt_irrefl _
      have n0 : ¬ N < N - 1 := Nat.not_lt.mpr (Nat.sub_le N 1)
      have hm2 : (N - 2) % 4 = 2 := by
        have hsum : (N - 2 + 2) % 4 = 0 := by rw [Nat.sub_add_cancel p2N]; exact hmod4
        rw [Nat.add_mod] at hsum; have hlt := Nat.mod_lt (N - 2) (by decide : 0 < 4)
        generalize (N - 2) % 4 = r at hsum hlt
        match r, hlt, hsum with | 2, _, _ => rfl | 3, _, h => exact absurd h (by decide)
      simp only [p2N, p1N, hlt2, n1, n0, ↓reduceIte, hr (N - 2) hlt2, hm2, beq_self_eq_true, Bool.or_true]; rfl
    · have hltN : k + 2 < N := Nat.lt_of_le_of_ne hleN hje
      have hleN1 : k + 2 ≤ N - 1 := Nat.le_sub_of_add_le hltN
      have z0 : (k + 2 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
      have zN : (k + 2 == N) = false := beq_false_of_ne hje
      by_cases hje1 : k + 2 = N - 1
      · have hlt2 : k + 2 - 2 < N - 1 := by rw [hje1]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7) (by decide : 0 < 2)
        have hlt1 : k + 2 - 1 < N - 1 := by rw [hje1]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7) (by decide : 0 < 1)
        have n0 : ¬ k + 2 < N - 1 := by rw [hje1]; exact Nat.lt_irrefl _
        have h2m : (k + 2 - 2) % 4 = 1 := by
          rw [hje1, Nat.sub_sub]
          have hsum : (N - 3 + 3) % 4 = 0 := by rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 8) hN)]; exact hmod4
          rw [Nat.add_mod] at hsum; have hlt := Nat.mod_lt (N - 3) (by decide : 0 < 4)
          generalize (N - 3) % 4 = r at hsum hlt
          match r, hlt, hsum with | 1, _, _ => rfl | 2, _, h | 3, _, h => exact absurd h (by decide)
        have h1m : (k + 2 - 1) % 4 = 2 := by
          rw [hje1, Nat.sub_sub]
          have hsum : (N - 2 + 2) % 4 = 0 := by rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 8) hN)]; exact hmod4
          rw [Nat.add_mod] at hsum; have hlt := Nat.mod_lt (N - 2) (by decide : 0 < 4)
          generalize (N - 2) % 4 = r at hsum hlt
          match r, hlt, hsum with | 2, _, _ => rfl | 3, _, h => exact absurd h (by decide)
        simp only [p2, p1, hlt2, hlt1, n0, ↓reduceIte, hr _ hlt2, hr _ hlt1, h2m, h1m, z0, zN]; rfl
      · have hlt0 : k + 2 < N - 1 := Nat.lt_of_le_of_ne hleN1 hje1
        have hlt2 : k + 2 - 2 < N - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ 2) hlt0
        have hlt1 : k + 2 - 1 < N - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt0
        simp only [p2, p1, hlt2, hlt1, hlt0, ↓reduceIte, hr _ hlt2, hr _ hlt1, hr _ hlt0, z0, zN, Bool.or_false]
        exact eca22_mod4_interior (k + 2) p2

theorem tripleAt_const_true (w j : Nat) (hw : 2 ≤ w) (hj : j < w + 2)
    (r : Nat → Bool) (hr : ∀ i < w, r i = true) :
    tripleAt w r j =
      if j = 0 then 1
      else if j = 1 then 3
      else if j = w then 6
      else if j = w + 1 then 4
      else 7 := by
  unfold tripleAt rowAt
  by_cases h0 : j = 0
  · subst h0; simp [show 0 < w by omega, hr 0 (by omega), tripleOf]
  · by_cases h1 : j = 1
    · subst h1; simp [show 0 < w by omega, show 1 < w by omega, hr 0 (by omega), hr 1 (by omega), tripleOf]
    · by_cases hw0 : j = w
      · subst j
        have p1 : 2 ≤ w := hw
        have p2 : 1 ≤ w := by omega
        have p3 : w - 2 < w := by omega
        have p4 : w - 1 < w := by omega
        simp [h0, h1, p1, p2, p3, p4, hr (w - 2) p3, hr (w - 1) p4, tripleOf]
      · by_cases hw1 : j = w + 1
        · subst j
          have p1 : 2 ≤ w + 1 := by omega
          have p2 : 1 ≤ w + 1 := by omega
          have p3 : w + 1 - 2 = w - 1 := by omega
          have p4 : w - 1 < w := by omega
          simp [p1, p2, p3, p4, show w ≠ 0 by omega, show ¬ (w + 1 < w) by omega, hr (w - 1) p4, tripleOf]
        · have p1 : 2 ≤ j := by omega
          have p2 : 1 ≤ j := by omega
          have p3 : j - 2 < w := by omega
          have p4 : j - 1 < w := by omega
          have p5 : j < w := by omega
          simp [h0, h1, hw0, hw1, p1, p2, p3, p4, p5, hr (j - 2) p3, hr (j - 1) p4, hr j p5, tripleOf]

theorem tripleAt_const_true_ne5 (w j : Nat) (hw : 2 ≤ w) (hj : j < w + 2)
    (r : Nat → Bool) (hr : ∀ i < w, r i = true) : tripleAt w r j ≠ 5 := by
  rw [tripleAt_const_true w j hw hj r hr]
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

theorem eca94_const_true (w j : Nat) (hw : 2 ≤ w) (hj : j < w + 2)
    (r : Nat → Bool) (hr : ∀ i < w, r i = true) :
    ecaBit 94 (tripleAt w r j) = ((j == 0) || (j == 1) || (j == w) || (j == w + 1)) := by
  rw [tripleAt_const_true w j hw hj r hr]
  by_cases h0 : j = 0
  · subst j; simp [ecaBit]
  · by_cases h1 : j = 1
    · subst j; simp [ecaBit]
    · by_cases hw0 : j = w
      · subst j; simp [h0, h1, ecaBit]
      · by_cases hw1 : j = w + 1
        · subst j; simp [show w ≠ 0 by omega, ecaBit]
        · simp [h0, h1, hw0, hw1, ecaBit]

theorem modR94_const_true (w j : Nat) (hw : 2 ≤ w) (hj : j < w + 2)
    (r : Nat → Bool) (hr : ∀ i < w, r i = true) :
    (if (j == w) && (tripleAt w r j == 6) then false else ecaBit 94 (tripleAt w r j)) =
      ((j == 0) || (j == 1) || (j == w + 1)) := by
  rw [tripleAt_const_true w j hw hj r hr]
  by_cases h0 : j = 0
  · subst j; simp [ecaBit]
  · by_cases h1 : j = 1
    · subst j; simp [ecaBit]
    · by_cases hw0 : j = w
      · subst j; simp [h0, h1]
      · by_cases hw1 : j = w + 1
        · subst j; simp [show w ≠ 0 by omega, ecaBit]
        · simp [h0, h1, hw0, hw1, ecaBit]

end Ruliology.CellularAutomata.Rule30Certificates.AllEightBitsSeam
