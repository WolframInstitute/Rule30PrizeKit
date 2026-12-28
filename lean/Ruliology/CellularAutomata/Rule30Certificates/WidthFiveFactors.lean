module

/-!
# Certificate data and verifiers for width-5 cubic Rule 30 local factors

Computable verifiers and verified finite tables covering the 1,086 conjugation-canonical
nonlinear `x0`-coefficient masks for minimal-span width-5 Boolean rules of ANF degree at most 3:
- 619 masks excluded by closed 120-pair left-closing witnesses (`stage0AllData`);
- 467 masks partitioned across eight balanced pages (`stage1Page0Data` .. `stage1Page7Data`) and
  checked in `WidthFiveFactorsP0` .. `WidthFiveFactorsP7` by an `x0`-factored 16,384-bit SIMD
  filter with inline SWAR 4-balance, finite-diamond, and periodic-ring refutation witnesses for
  each survivor and its complement-conjugate.

`Rule30WidthFiveFactors` proves the soundness of every verifier in this module and combines
them with the eight page checks to establish `width_five_nonpermutive_cubic_not_exact`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactors
set_option autoImplicit false
set_option Elab.async false

/-- Boolean equality check. -/
def bEq (a b : Bool) : Bool := !(xor a b)

/-- Extract bit `z` from a natural number representing a 16-bit mask. -/
def bit16 (m z : Nat) : Bool := Nat.beq ((m >>> z) &&& 1) 1

/-- Extract bit `w` from a natural number representing a 32-bit truth table. -/
def tbit (tt w : Nat) : Bool := Nat.beq ((tt >>> w) &&& 1) 1

/-- Basis masks for the 11-dimensional space of degree-at-most-2 Boolean functions on 4 variables. -/
def basis11 : Nat → Nat
  | 0 => 0xffff | 1 => 0xaaaa | 2 => 0xcccc | 3 => 0x8888
  | 4 => 0xf0f0 | 5 => 0xa0a0 | 6 => 0xc0c0 | 7 => 0xff00
  | 8 => 0xaa00 | 9 => 0xcc00 | _ => 0xf000

/-- Reconstruct the 16-bit `x0`-coefficient mask indexed by `c < 2048`. -/
def quadPMask (c : Nat) : Nat :=
  Nat.rec 0 (fun i ih => if c.testBit i then basis11 i ^^^ ih else ih) 11

/-- Pack `n` consecutive Boolean values starting at `k` into a natural number. -/
def packBitsFromCert : Nat → Nat → (Nat → Bool) → Nat
  | _, 0, _ => 0
  | k, n + 1, f => (if f k then 1 else 0) + 2 * packBitsFromCert (k + 1) n f

/-- Compute the 11-bit basis index of a degree-at-most-2 mask `pm`. -/
def quadIdxOf (pm : Nat) : Nat :=
  let b := pm.testBit
  let a0  := b 0
  let a1  := xor (b 0) (b 1)
  let a2  := xor (b 0) (b 2)
  let a12 := xor (xor (b 0) (b 1)) (xor (b 2) (b 3))
  let a3  := xor (b 0) (b 4)
  let a13 := xor (xor (b 0) (b 1)) (xor (b 4) (b 5))
  let a23 := xor (xor (b 0) (b 2)) (xor (b 4) (b 6))
  let a4  := xor (b 0) (b 8)
  let a14 := xor (xor (b 0) (b 1)) (xor (b 8) (b 9))
  let a24 := xor (xor (b 0) (b 2)) (xor (b 8) (b 10))
  let a34 := xor (xor (b 0) (b 4)) (xor (b 8) (b 12))
  a0.toNat + 2 * (a1.toNat + 2 * (a2.toNat + 2 * (a12.toNat + 2 * (a3.toNat +
  2 * (a13.toNat + 2 * (a23.toNat + 2 * (a4.toNat + 2 * (a14.toNat +
  2 * (a24.toNat + 2 * a34.toNat)))))))))

/-- Bit-reversal conjugation of a 16-bit mask. -/
def conjPMask (pm : Nat) : Nat :=
  packBitsFromCert 0 16 (fun z => pm.testBit (15 - z))

/-- Conjugation index on `0 .. 2047`. -/
def conjIdx (c : Nat) : Nat :=
  quadIdxOf (conjPMask (quadPMask c))

/-- Bit-reversal accumulator on the lowest `k` bits. -/
def rev32Go : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, cur, acc => rev32Go k (cur >>> 1) ((acc <<< 1) ||| (cur &&& 1))

/-- Fast computable conjugation matching `conjTT` on 32-bit truth tables. -/
def conjTTFast (tt : Nat) : Nat :=
  let r := rev32Go 32 tt 0
  if ((tt >>> 31) &&& 1) == 1 then 4294967295 ^^^ r else r

/-- Clear a list of bit positions from a natural-number bitmask. -/
def clearBits (m : Nat) : List Nat → Nat
  | [] => m
  | c :: cs => clearBits (if bit16 m c then m - (1 <<< c) else m) cs

/-- Check `j` consecutive 5-bit sliding windows of `w1` and `w2` agree under `tt`. -/
def checkDiamondStepsFast (tt w1 w2 : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
      bEq (tbit tt (w1 &&& 31)) (tbit tt (w2 &&& 31)) &&
      checkDiamondStepsFast tt (w1 >>> 1) (w2 >>> 1) j

/-- Check that `(l, r, u1, u2)` forms a finite diamond of inner length `m` for `tt`. -/
def checkDiamondFast (m tt l r u1 u2 : Nat) : Bool :=
  (1 ≤ m) && (l < 16) && (r < 16) && (u1 < (1 <<< m)) && (u2 < (1 <<< m)) && (u1 != u2) &&
  checkDiamondStepsFast tt
    (l ||| ((u1 <<< 4) ||| (r <<< (4 + m))))
    (l ||| ((u2 <<< 4) ||| (r <<< (4 + m))))
    (m + 4)

/-- Bit-parallel single Rule 30 step on a periodic ring of length `L` with mask `maskL = 2^L - 1`. -/
def stepRingBit (L maskL mask : Nat) : Nat :=
  let lf := ((mask <<< 1) ||| (mask >>> (L - 1))) &&& maskL
  let rt := (mask >>> 1) ||| ((mask &&& 1) <<< (L - 1))
  (lf ^^^ (mask ||| rt)) &&& maskL

/-- Bitwise multiplexer choosing bits of `b` where `sel = 1` and bits of `a` where `sel = 0`. -/
def muxL (sel a b : Nat) : Nat :=
  a ^^^ (sel &&& (a ^^^ b))

/-- Broadcast a Boolean across the lowest `L` bits represented by `maskL`. -/
def bcastL (maskL : Nat) (b : Bool) : Nat :=
  if b then maskL else 0

/-- Bit-parallel 5-bit sliding-window observation of `tt` on a ring of length `L ≥ 4`. -/
def obsRingBit (L maskL tt mask : Nat) : Nat :=
  let rep := mask ||| (mask <<< L)
  let x0 := rep &&& maskL
  let x1 := (rep >>> 1) &&& maskL
  let x2 := (rep >>> 2) &&& maskL
  let x3 := (rep >>> 3) &&& maskL
  let x4 := (rep >>> 4) &&& maskL
  let m0 (k : Nat) := muxL x0 (bcastL maskL (tbit tt (2 * k))) (bcastL maskL (tbit tt (2 * k + 1)))
  let m1 (k : Nat) := muxL x1 (m0 (2 * k)) (m0 (2 * k + 1))
  let m2 (k : Nat) := muxL x2 (m1 (2 * k)) (m1 (2 * k + 1))
  let m3 (k : Nat) := muxL x3 (m2 (2 * k)) (m2 (2 * k + 1))
  muxL x4 (m3 0) (m3 1)

/-- Verify observation separation across the cycle phase and closure at `(px, py)`. -/
def walkOrbitPer (L maskL tt px py : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | 1, cx, cy => (stepRingBit L maskL cx == px) && (stepRingBit L maskL cy == py)
  | rem + 2, cx, cy =>
      let nx := stepRingBit L maskL cx
      let ny := stepRingBit L maskL cy
      (obsRingBit L maskL tt nx != obsRingBit L maskL tt ny) &&
      walkOrbitPer L maskL tt px py (rem + 1) nx ny

/-- Verify observation separation through pre-period `pre` and then enter `walkOrbitPer`. -/
def walkOrbitFull (L maskL tt per : Nat) : Nat → Nat → Nat → Bool
  | 0, cx, cy => walkOrbitPer L maskL tt cx cy per cx cy
  | pre + 1, cx, cy =>
      let nx := stepRingBit L maskL cx
      let ny := stepRingBit L maskL cy
      (obsRingBit L maskL tt nx != obsRingBit L maskL tt ny) &&
      walkOrbitFull L maskL tt per pre nx ny

/-- Check a periodic-ring separation witness `(L, xMask, yMask, pre, per)` for `tt`. -/
def checkOrbitFast (L tt xMask yMask pre per : Nat) : Bool :=
  (4 ≤ L) && (1 ≤ pre) && (1 ≤ per) && (xMask < (1 <<< L)) && (yMask < (1 <<< L)) &&
  let maskL := (1 <<< L) - 1
  (obsRingBit L maskL tt xMask == obsRingBit L maskL tt yMask) &&
  walkOrbitFull L maskL tt per pre xMask yMask

/-- Witness refuting exactness of a width-5 rule truth table. -/
inductive RefWit where
  | diam (m l r u1 u2 : Nat)
  | orbit (L x y pre per : Nat)

/-- Check a refutation witness against a 32-bit truth table `tt`. -/
def checkRefWit (tt : Nat) : RefWit → Bool
  | .diam m l r u1 u2 => checkDiamondFast m tt l r u1 u2
  | .orbit L x y pre per => checkOrbitFast L tt x y pre per

/-- Inline refutation entry for a surviving index `idx < 16384`. -/
inductive SurvEntry where
  | b4 (idx v : Nat)
  | rw (idx : Nat) (w1 w2 : RefWit)

/-- Duplicate each of the low 8 bits of `b` into adjacent pairs. -/
def stretchByte (b : Nat) : Nat :=
  let x := (b ||| (b <<< 4)) &&& 0x0f0f
  let x := (x ||| (x <<< 2)) &&& 0x3333
  let x := (x ||| (x <<< 1)) &&& 0x5555
  x ||| (x <<< 1)

/-- Spread each of the low 8 bits of `b` into even bit positions `2 * k`. -/
def stretchEvByte (b : Nat) : Nat :=
  let x := (b ||| (b <<< 4)) &&& 0x0f0f
  let x := (x ||| (x <<< 2)) &&& 0x3333
  (x ||| (x <<< 1)) &&& 0x5555

/-- Duplicate each of the low 32 bits of `x32` into adjacent pairs. -/
def stretch32 (x32 : Nat) : Nat :=
  stretchByte (x32 &&& 0xff) |||
  (stretchByte ((x32 >>> 8) &&& 0xff) <<< 16) |||
  (stretchByte ((x32 >>> 16) &&& 0xff) <<< 32) |||
  (stretchByte ((x32 >>> 24) &&& 0xff) <<< 48)

/-- Spread each of the low 16 bits of `x16` into even bit positions `2 * k`. -/
def stretchEv16 (x16 : Nat) : Nat :=
  stretchEvByte (x16 &&& 0xff) ||| (stretchEvByte ((x16 >>> 8) &&& 0xff) <<< 16)

/-- Population count of the low 8 bits of `b`. -/
def popByte (b : Nat) : Nat :=
  let x := (b &&& 0x55) + ((b >>> 1) &&& 0x55)
  let x := (x &&& 0x33) + ((x >>> 2) &&& 0x33)
  (x + (x >>> 4)) &&& 0x0f

/-- Population count of the low 32 bits of `w`. -/
def pop32 (w : Nat) : Nat :=
  popByte (w &&& 0xff) + popByte ((w >>> 8) &&& 0xff) +
  popByte ((w >>> 16) &&& 0xff) + popByte ((w >>> 24) &&& 0xff)

/-- Population count of the low 128 bits of `w`. -/
def pop128 (w : Nat) : Nat :=
  pop32 (w &&& 0xffffffff) + pop32 ((w >>> 32) &&& 0xffffffff) +
  pop32 ((w >>> 64) &&& 0xffffffff) + pop32 ((w >>> 96) &&& 0xffffffff)

/-- Population count of the low 256 bits of `w`. -/
def pop256 (w : Nat) : Nat :=
  pop128 (w &&& 0xffffffffffffffffffffffffffffffff) +
  pop128 ((w >>> 128) &&& 0xffffffffffffffffffffffffffffffff)

/-- Non-recursive 256-bit SWAR check that 4-block fiber `v < 16` of `tt` has size different from 16. -/
def badB4SWAR (tt v : Nat) : Bool :=
  let m256 := (1 <<< 256) - 1
  let s0a := tt ||| (tt <<< 32)
  let s0b := s0a ||| (s0a <<< 64)
  let s0 := s0b ||| (s0b <<< 128)
  let t1 := stretch32 tt
  let s1a := t1 ||| (t1 <<< 64)
  let s1 := s1a ||| (s1a <<< 128)
  let t2 := stretch32 (t1 &&& 0xffffffff) ||| (stretch32 (t1 >>> 32) <<< 64)
  let s2 := t2 ||| (t2 <<< 128)
  let s3 := stretch32 (t2 &&& 0xffffffff) |||
            (stretch32 ((t2 >>> 32) &&& 0xffffffff) <<< 64) |||
            (stretch32 ((t2 >>> 64) &&& 0xffffffff) <<< 128) |||
            (stretch32 ((t2 >>> 96) &&& 0xffffffff) <<< 192)
  let w0 := if (v &&& 1) == 1 then s0 else m256 ^^^ s0
  let w1 := if ((v >>> 1) &&& 1) == 1 then s1 else m256 ^^^ s1
  let w2 := if ((v >>> 2) &&& 1) == 1 then s2 else m256 ^^^ s2
  let w3 := if ((v >>> 3) &&& 1) == 1 then s3 else m256 ^^^ s3
  pop256 (w0 &&& w1 &&& w2 &&& w3 &&& m256) != 16

/-- Bit parity of the low 8 bits of `b`. -/
def par8 (b : Nat) : Bool :=
  let y := Nat.xor b (b >>> 4)
  let y := Nat.xor y (y >>> 2)
  let y := Nat.xor y (y >>> 1)
  (y &&& 1) == 1

/-- Bit parity of the low 14 bits of `idx`. -/
def par14 (idx : Nat) : Bool :=
  xor (par8 (idx &&& 0xff)) (par8 ((idx >>> 8) &&& 0x3f))

/-- Reconstruct the 32-bit truth table determined by `x0`-mask `P` and degree-at-most-3 index `idx`. -/
def buildTTFast (P idx : Nat) : Nat :=
  let q15 := if par14 idx then 1 else 0
  let qm := ((idx &&& 16383) <<< 1) ||| (q15 <<< 15)
  stretchEv16 qm ||| (stretchEv16 (qm ^^^ P) <<< 1)

/-- Full 14-bit mask covering indices `0 .. 16383`. -/
def all14 : Nat := (1 <<< 16384) - 1

/-- Repeat bit pattern `pat` of period `w` across `2^s` copies by doubling shifts. -/
def dupPlane : Nat → Nat → Nat → Nat
  | 0, _, pat => pat
  | s + 1, w, pat => dupPlane s (2 * w) (pat ||| (pat <<< w))

/-- Construct the 16,384-bit coordinate plane whose bit `idx` equals `idx.testBit b`. -/
def mkQPlane (b : Nat) : Nat :=
  let half := 1 <<< b
  dupPlane (13 - b) (2 * half) (((1 <<< half) - 1) <<< half)

/-- Precomputed 16,384-bit coordinate planes for `Q(1) .. Q(15)` with `Q(0) = 0`. -/
structure Planes where
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat
  q10 : Nat
  q11 : Nat
  q12 : Nat
  q13 : Nat
  q14 : Nat
  q15 : Nat

/-- Canonical coordinate planes for all 16,384 degree-at-most-3 functions with `Q(0) = 0`. -/
def mkPlanes : Planes :=
  let q1 := mkQPlane 0; let q2 := mkQPlane 1; let q3 := mkQPlane 2; let q4 := mkQPlane 3
  let q5 := mkQPlane 4; let q6 := mkQPlane 5; let q7 := mkQPlane 6; let q8 := mkQPlane 7
  let q9 := mkQPlane 8; let q10 := mkQPlane 9; let q11 := mkQPlane 10; let q12 := mkQPlane 11
  let q13 := mkQPlane 12; let q14 := mkQPlane 13
  let q15 := Nat.xor q1 (Nat.xor q2 (Nat.xor q3 (Nat.xor q4 (Nat.xor q5 (Nat.xor q6 (Nat.xor q7
    (Nat.xor q8 (Nat.xor q9 (Nat.xor q10 (Nat.xor q11 (Nat.xor q12 (Nat.xor q13 q14))))))))))))
  { q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15 }

/-- Force evaluation of `x` to weak head normal form before passing it to `k`. -/
def forceNat (x : Nat) (k : Nat → Bool) : Bool :=
  Nat.casesOn x (k 0) (fun n => k (n + 1))

/-- Select coordinate plane `Q(z)` for `z < 16`. -/
def getQ (pl : Planes) : Nat → Nat
  | 0 => 0 | 1 => pl.q1 | 2 => pl.q2 | 3 => pl.q3 | 4 => pl.q4 | 5 => pl.q5 | 6 => pl.q6 | 7 => pl.q7
  | 8 => pl.q8 | 9 => pl.q9 | 10 => pl.q10 | 11 => pl.q11 | 12 => pl.q12 | 13 => pl.q13 | 14 => pl.q14
  | _ => pl.q15

/-- Bit-parallel truth-table plane for 5-bit input `w` under `x0`-mask `P`. -/
def tpOf (pl : Planes) (P w : Nat) : Nat :=
  let z := w >>> 1
  let qz := getQ pl z
  if (w &&& 1) == 1 && bit16 P z then Nat.xor all14 qz else qz

/-- Bit-sliced addition of 1-bit mask `c` into little-endian bit planes `bs`. -/
def addPlane : List Nat → Nat → List Nat
  | bs, c =>
      if c == 0 then bs
      else match bs with
        | [] => [c]
        | b :: rest => Nat.xor b c :: addPlane rest (Nat.land b c)

/-- Bit-sliced addition of `2 * c` into little-endian bit planes `bs`. -/
def addPlane2 : List Nat → Nat → List Nat
  | bs, c =>
      if c == 0 then bs
      else match bs with
        | [] => [0, c]
        | b0 :: rest => b0 :: addPlane rest c

/-- Bit mask selecting lanes where the low `k` bits of bit-sliced integer `bs` equal `t`. -/
def eqConstMask : List Nat → Nat → Nat → Nat
  | _, _, 0 => all14
  | [], t, k + 1 => if (t &&& 1) == 1 then 0 else eqConstMask [] (t >>> 1) k
  | b :: bs, t, k + 1 =>
      let m := if (t &&& 1) == 1 then b else Nat.xor all14 b
      Nat.land m (eqConstMask bs (t >>> 1) k)

/-- Bit-parallel observation match on `j` consecutive shifted windows starting at `u1`. -/
def matchObsHi (pl : Planes) (P : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, act => act
  | j + 1, u, v, act =>
      if act == 0 then 0
      else
        let p := tpOf pl P (u &&& 31)
        let m := if (v &&& 1) == 1 then p else Nat.xor all14 p
        matchObsHi pl P j (u >>> 1) (v >>> 1) (Nat.land act m)

/-- Bit-sliced cylinder count of `v` of length `m1 + 1`, factoring out `x0 ∈ {0, 1}`. -/
def countPreHalf (pl : Planes) (P m1 v act : Nat) : Nat → List Nat
  | 0 => []
  | u1 + 1 =>
      let bs := countPreHalf pl P m1 v act u1
      let rest := matchObsHi pl P m1 u1 (v >>> 1) act
      if rest == 0 then bs
      else
        let z := u1 &&& 15
        if bit16 P z then addPlane bs rest
        else
          let p := tpOf pl P (z <<< 1)
          let m0 := if (v &&& 1) == 1 then p else Nat.xor all14 p
          addPlane2 bs (Nat.land rest m0)

/-- Filter `act` to lanes whose length-`(m1 + 1)` cylinder count equals 16 for every `v ∈ vs`. -/
def filterBalHalf (pl : Planes) (P m1 : Nat) : List Nat → Nat → Nat
  | [], act => act
  | v :: vs, act =>
      if act == 0 then 0
      else
        let nact := Nat.land act (eqConstMask (countPreHalf pl P m1 v act (1 <<< (m1 + 4))) 16 (m1 + 6))
        filterBalHalf pl P m1 vs nact

/-- Bit mask of lanes admitting an `m = 1` diamond ending at right context `r < 8`. -/
def diam1MaskR (pl : Planes) (P r : Nat) : Nat :=
  let r0 := r &&& 1; let r01 := r &&& 3
  let eqP (a b : Nat) := Nat.xor all14 (Nat.xor (tpOf pl P a) (tpOf pl P b))
  let m0 (k : Nat) := Nat.lor (eqP (2 * k) (2 * k + 16)) (eqP (2 * k + 1) (2 * k + 17))
  let m1 (l23 : Nat) :=
    let a0 := 2 * l23; let a1 := a0 + 1
    Nat.lor (Nat.land (m0 a0) (eqP (a0 + 16 * r0) (a0 + 8 + 16 * r0)))
            (Nat.land (m0 a1) (eqP (a1 + 16 * r0) (a1 + 8 + 16 * r0)))
  let m2 (l3 : Nat) :=
    let a0 := 2 * l3; let a1 := a0 + 1
    Nat.lor (Nat.land (m1 a0) (eqP (a0 + 8 * r01) (a0 + 4 + 8 * r01)))
            (Nat.land (m1 a1) (eqP (a1 + 8 * r01) (a1 + 4 + 8 * r01)))
  Nat.lor (Nat.land (m2 0) (eqP (4 * r) (2 + 4 * r)))
          (Nat.land (m2 1) (eqP (1 + 4 * r) (3 + 4 * r)))

/-- Union of `m = 1` diamond masks over right contexts `0 .. n - 1` where `!(P r && P (r + 8))`. -/
def diam1All (pl : Planes) (P : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
      if !(bit16 P r && bit16 P (r + 8)) then
        Nat.lor (diam1MaskR pl P r) (diam1All pl P r)
      else diam1All pl P r

/-- Bit mask of lanes depending on coordinate 4. -/
def depOr (pl : Planes) (P : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => Nat.lor (Nat.xor (tpOf pl P w) (tpOf pl P (w + 16))) (depOr pl P w)

/-- Bit mask of lanes failing right-permutivity. -/
def notRPOr (pl : Planes) (P : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => Nat.lor (Nat.xor all14 (Nat.xor (tpOf pl P w) (tpOf pl P (w + 16)))) (notRPOr pl P w)

/-- Verify every inline survivor entry in `es` and confirm all set bits of `act` are cleared. -/
def checkSurvList (P : Nat) : Nat → List SurvEntry → Bool
  | act, [] => act == 0
  | act, e :: rest =>
      match e with
      | .b4 idx v =>
          let tt := buildTTFast P idx
          (idx < 16384) && (v < 16) && badB4SWAR tt v &&
          checkSurvList P (act &&& (all14 ^^^ (1 <<< idx))) rest
      | .rw idx w1 w2 =>
          let tt := buildTTFast P idx
          (idx < 16384) && checkRefWit tt w1 && checkRefWit (conjTTFast tt) w2 &&
          checkSurvList P (act &&& (all14 ^^^ (1 <<< idx))) rest

/-- Run the `x0`-factored 16,384-bit SIMD filter and inline survivor check for mask `P`. -/
def runOneCert (pl : Planes) (P : Nat) (es : List SurvEntry) : Bool :=
  let act0 := Nat.land (depOr pl P 16) (notRPOr pl P 16)
  let act1 := Nat.land act0 (Nat.xor all14 (diam1All pl P 8))
  let act2 := filterBalHalf pl P 0 [1] act1
  let act3 := filterBalHalf pl P 1 [3] act2
  let act4 := filterBalHalf pl P 2 [7, 5] act3
  checkSurvList P act4 es

/-- Check a list of Stage-1 mask certificates using precomputed coordinate planes `pl`. -/
def allCertGo (pl : Planes) : List (Nat × List SurvEntry) → Bool
  | [] => true
  | e :: es => runOneCert pl (quadPMask e.1) e.2 && allCertGo pl es

/-- Force all 15 coordinate planes once and verify every Stage-1 certificate in `es`. -/
def allStage1Cert (es : List (Nat × List SurvEntry)) : Bool :=
  forceNat (mkQPlane 0) fun q1 =>
  forceNat (mkQPlane 1) fun q2 =>
  forceNat (mkQPlane 2) fun q3 =>
  forceNat (mkQPlane 3) fun q4 =>
  forceNat (mkQPlane 4) fun q5 =>
  forceNat (mkQPlane 5) fun q6 =>
  forceNat (mkQPlane 6) fun q7 =>
  forceNat (mkQPlane 7) fun q8 =>
  forceNat (mkQPlane 8) fun q9 =>
  forceNat (mkQPlane 9) fun q10 =>
  forceNat (mkQPlane 10) fun q11 =>
  forceNat (mkQPlane 11) fun q12 =>
  forceNat (mkQPlane 12) fun q13 =>
  forceNat (mkQPlane 13) fun q14 =>
  forceNat (Nat.xor q1 (Nat.xor q2 (Nat.xor q3 (Nat.xor q4 (Nat.xor q5 (Nat.xor q6 (Nat.xor q7
    (Nat.xor q8 (Nat.xor q9 (Nat.xor q10 (Nat.xor q11 (Nat.xor q12 (Nat.xor q13 q14))))))))))))) fun q15 =>
  allCertGo { q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15 } es

/-- Index of an unordered distinct pair `{a, b}` in `0 .. 119`. -/
def pairIdx (a b : Nat) : Nat :=
  let lo := if a ≤ b then a else b
  let hi := if a ≤ b then b else a
  (lo * (31 - lo)) / 2 + (hi - lo - 1)

/-- Test membership of pair index `u < 120` in the split 120-bit set `(wLo, wHi)`. -/
def getBit120 (wLo wHi u : Nat) : Bool :=
  if u < 60 then ((wLo >>> u) &&& 1) == 1 else ((wHi >>> (u - 60)) &&& 1) == 1

/-- Reflexive membership test in the 120-pair witness set `(wLo, wHi)`. -/
def inW120 (wLo wHi a b : Nat) : Bool :=
  if a == b then true else getBit120 wLo wHi (pairIdx a b)

/-- Verify closure of active pairs in a 60-bit half of `(wLo, wHi)`. -/
def verifyActive120Go (P wLo wHi : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, zx, zy, bits =>
      let nzx := if zy == 15 then zx + 1 else zx
      let nzy := if zy == 15 then zx + 2 else zy + 1
      if (bits &&& 1) == 0 then
        verifyActive120Go P wLo wHi rem nzx nzy (bits >>> 1)
      else
        let lx := bit16 P zx
        let ly := bit16 P zy
        let sx := (zx * 2) % 16
        let sy := (zy * 2) % 16
        let okM (d xk yk : Bool) : Bool :=
          !(xor (xor (xk && lx) (yk && ly)) d) &&
          inW120 wLo wHi (sx + xk.toNat) (sy + yk.toNat)
        let ok0 := okM false false false || okM false false true ||
                   okM false true false  || okM false true true
        let ok1 := okM true false false  || okM true false true  ||
                   okM true true false   || okM true true true
        ok0 && ok1 && verifyActive120Go P wLo wHi rem nzx nzy (bits >>> 1)

/-- Verify a Stage-0 120-pair left-closing witness `(P, z0, wLo, wHi)`. -/
def verifyW120 (P z0 wLo wHi : Nat) : Bool :=
  (z0 < 16) && !(bit16 P z0) &&
  inW120 wLo wHi ((z0 * 2) % 16) (((z0 * 2) % 16) + 1) &&
  verifyActive120Go P wLo wHi 60 0 1 wLo &&
  verifyActive120Go P wLo wHi 60 4 11 wHi

/-- Verify a list of Stage-0 canonical witness entries `(c, z0, wLo, wHi)`. -/
def allStage0 : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | e :: xs => verifyW120 (quadPMask e.1) e.2.1 e.2.2.1 e.2.2.2 && allStage0 xs

/-- Canonical Stage-0 120-pair left-closing witness entries `(c, z0, wLo, wHi)`. -/
def stage0AllData : List (Nat × Nat × Nat × Nat) :=
  [(2, 0, 1130849991442501, 16908801),
   (4, 1, 73184044371689472, 6342258502812241),
   (6, 0, 900878276640309779, 249666452066980),
   (7, 1, 108244747071744395, 2645969338392),
   (9, 3, 1008877527089291199, 180355194406797313),
   (11, 1, 1116892762894039963, 515396076032),
   (16, 3, 5632248447516672, 372268525201039889),
   (18, 0, 546577543527958821, 200492291523543046),
   (19, 1, 810651441456802491, 219339814905072308),
   (20, 1, 918734598341526032, 7110069789141804),
   (21, 3, 9097384998107823, 113153457653841944),
   (22, 3, 487839416235409674, 108951480173758554),
   (25, 4, 720575943611024027, 4294967936),
   (26, 0, 442643909171069185, 113173042721587224),
   (27, 4, 720575943611024027, 4294967936),
   (32, 3, 0, 444308252021286400),
   (33, 5, 1116963921509497855, 44220983280128),
   (35, 1, 1044835993481945019, 211209311944737),
   (37, 2, 451490588215871919, 558345945088),
   (38, 5, 901159893435047936, 253299994395448),
   (41, 5, 1044906327337868223, 246393683837472),
   (43, 1, 1116893587653574651, 9036628033537),
   (44, 3, 0, 444308252021286400),
   (45, 2, 451490588349573615, 558345945088),
   (46, 5, 905577722566541344, 252887677543208),
   (47, 3, 0, 444308252021286400),
   (65, 6, 433476189839962111, 18014424279482368),
   (66, 2, 22593900989387808, 3380534436497925),
   (67, 6, 1008806371300246427, 18014956855230976),
   (69, 2, 1026825990334717871, 25770000385),
   (70, 3, 290658394329727504, 218505130960783492),
   (71, 2, 450535906089304971, 200481768850325510),
   (73, 6, 433476189706260415, 18014424279482368),
   (74, 2, 18181565104259072, 2396454316150276),
   (75, 6, 1008806371300246427, 18014956855230976),
   (77, 2, 1026825990468419567, 25770000385),
   (78, 6, 293931636001211920, 23995768107042948),
   (79, 3, 13510799150563328, 373816638023172096),
   (97, 6, 1008876705718234111, 18014956855230976),
   (98, 5, 75435293892689920, 8488505534193712),
   (99, 6, 1008806371300246427, 18014956855230976),
   (104, 1, 73184044371689472, 1024718727864255009),
   (107, 1, 1116892762919332235, 2645716697089),
   (109, 2, 451490588215372271, 558345945088),
   (113, 4, 720576765149331199, 4311810177),
   (115, 4, 720575943611024027, 4294967936),
   (121, 4, 720576765015629503, 4294967936),
   (122, 0, 442661501357113601, 108106492602875928),
   (124, 1, 77689843022315520, 6351054327398961),
   (126, 0, 437980888814329663, 1198532102127622),
   (128, 7, 722268982333171840, 1098482760339648787),
   (130, 6, 738587412136962704, 204855212565167594),
   (131, 12, 1009536251948843006, 5087805912076575),
   (132, 1, 556719542432729508, 255683373207193894),
   (133, 8, 225471559252609455, 218513257043069222),
   (134, 4, 190923596556586162, 118873145886080435),
   (137, 8, 1008811593983238079, 197249),
   (138, 13, 721142395365779584, 229314421204546402),
   (139, 1, 1132046010954686382, 34705790669063),
   (144, 2, 919183061122417304, 7814891171507630),
   (145, 7, 4734527187681210, 685411875165327386),
   (146, 5, 1048763210358833832, 246421626224807),
   (148, 10, 1073446602311942538, 406185752788093775),
   (150, 0, 598207344476299, 2151682050),
   (151, 8, 598207344476299, 2151682050),
   (152, 2, 919605264981033608, 212867173060006),
   (155, 8, 14284954158836205, 108955314762567690),
   (160, 2, 1027568634207142016, 192466765090155882),
   (163, 10, 1027582527370043326, 13519047909116547),
   (166, 5, 4011241862203552, 16923685666361442),
   (174, 9, 40233553464527008, 3384298946105378),
   (175, 2, 1032073334428539536, 183477296265706874),
   (192, 14, 758241845892876448, 247010940573130562),
   (194, 14, 758676584792050352, 18226166187761058),
   (195, 8, 1124213255154368507, 1298746959336735),
   (196, 6, 434200824009222272, 244700436230263062),
   (197, 2, 738599357271802778, 16256840520986086),
   (198, 4, 222448244192357586, 197387074039021003),
   (199, 2, 1044516913730437118, 370380190506242335),
   (200, 14, 184595156161792160, 21399811995408674),
   (201, 8, 1009377924277796863, 9298726656955031),
   (204, 1, 509648902140471424, 192913991665268043),
   (207, 14, 1047531911775258752, 462119790433997127),
   (224, 2, 1063298222329430144, 219352573680930),
   (232, 2, 1079166649056692356, 108314715150359842),
   (233, 8, 1125901280245615551, 223936658815865870),
   (234, 7, 1126449796890624, 1015983931279414787),
   (239, 2, 1072866173596736144, 2189679595978018),
   (240, 15, 114843645928013952, 759028096902764035),
   (241, 7, 9272198773829562, 684567246236815362),
   (250, 0, 797534293293507289, 187956010852576686),
   (251, 8, 302573614153148901, 108108143234453766),
   (253, 8, 7583675668049917, 9581593489592722),
   (254, 10, 1027494568698478778, 27921681027),
   (257, 13, 1044835168319210395, 246393683837472),
   (259, 7, 1008877530453180415, 684547658756391424),
   (260, 5, 901379534741831680, 254536978674476),
   (263, 1, 541580182077769867, 11167184650264),
   (265, 3, 1008806371300246427, 180355194406601216),
   (267, 5, 1044906327337902015, 246393684034081),
   (268, 1, 905665442364784640, 215023279551277),
   (273, 4, 720575943611024027, 4294967936),
   (274, 9, 1122512038324635684, 253409015784210457),
   (275, 4, 720575943611024027, 4294967936),
   (278, 0, 1027418977147879435, 329047043262646788),
   (281, 4, 720575943611024027, 4294967936),
   (283, 4, 720575943611024027, 4294967936),
   (285, 7, 9079784473788143, 702562083048259608),
   (286, 0, 1141947677550592015, 865084059699740),
   (289, 7, 1008807195934523323, 684547658756391424),
   (291, 1, 1044906327874771903, 211209311748640),
   (292, 4, 919174247820132352, 219356867869480),
   (295, 1, 546121156776897007, 108097560397414424),
   (297, 5, 1116893587125092347, 35699785007617),
   (299, 1, 1116963922046401535, 9036611191296),
   (300, 1, 919178362945537024, 218270241143464),
   (301, 7, 438245836922218923, 684567383688413208),
   (305, 4, 721772504479739579, 4311810688),
   (307, 4, 720575943611024027, 4294967936),
   (309, 4, 4583883583716075, 255579825551251969),
   (312, 1, 126083198018912288, 183537218851897368),
   (313, 4, 720575943611024027, 4294967936),
   (315, 4, 720575943611024027, 4294967936),
   (317, 2, 22607080342059759, 541435369472),
   (318, 0, 1014457041146085983, 2043485898156045),
   (321, 7, 1008806371325569419, 684549789060170240),
   (323, 6, 1008806371300246427, 18014956855230976),
   (325, 2, 22598294976003051, 8164007068123663),
   (327, 11, 1008917149236535215, 198369624058986503),
   (329, 9, 1045964642335238539, 1199064725137451),
   (331, 6, 1008880038881324031, 18017606850054682),
   (333, 7, 433722450355354539, 973622465232179226),
   (335, 2, 1027951890279303470, 558345945089),
   (337, 4, 720575943611024027, 4294967936),
   (339, 1, 756604741166858907, 211209311748768),
   (340, 13, 924654078483365894, 253450351944494),
   (342, 9, 1067654231314734634, 211784840712741),
   (345, 4, 720575943611024027, 4294967936),
   (347, 11, 720575943611024027, 180355194406601344),
   (348, 1, 919015935879283216, 218261648061228),
   (350, 0, 1067654231061969519, 211767660843557),
   (353, 6, 1009932546253302715, 18014424296129024),
   (355, 1, 1045965741712640395, 1198502034210849),
   (357, 3, 3465682294091759, 183530751763906566),
   (359, 2, 453742400914524591, 11746803122206),
   (361, 7, 1008806371325569419, 684549789060170240),
   (363, 1, 1118023335750568331, 11166915166209),
   (365, 11, 1009022676582965163, 108095457733083167),
   (367, 3, 113319145403072512, 183547799486634521),
   (369, 9, 756604741166858907, 211209311748768),
   (371, 4, 720576768379501247, 4311810689),
   (372, 5, 907076664977096704, 254541273637678),
   (374, 0, 1067653406478380667, 213897964425764),
   (377, 3, 720575943611024027, 180355194406601344),
   (379, 4, 720576768378977023, 4294967936),
   (380, 1, 919178500384490496, 217239482676013),
   (382, 0, 1067653406227696191, 213897964425764),
   (513, 10, 1026825990334717871, 25770000385),
   (514, 2, 960486674197525072, 7163536113818796),
   (515, 10, 1026824081254836619, 5087902418881566),
   (517, 2, 1027951890409336831, 25770000385),
   (518, 10, 353701093631480880, 373423646678268629),
   (519, 1, 542851183266708363, 12004770449434),
   (521, 3, 433476189706389935, 181342487129063424),
   (522, 2, 29283845221662720, 224521116791479909),
   (525, 2, 451490588215873471, 25770000384),
   (528, 2, 630504170121592832, 7289281661140972),
   (529, 4, 145316148083305215, 4311810176),
   (530, 7, 1055414997963032876, 684778912696435262),
   (531, 15, 216173816330911483, 763782892507172549),
   (534, 0, 438579096489634123, 9291481551603718),
   (535, 2, 780849591899487931, 11787308524977844),
   (538, 0, 1046405599549819145, 213902259585574),
   (540, 15, 360289055843680256, 772523606204221248),
   (542, 0, 546415858411112719, 11167218139160),
   (545, 10, 451490588349573615, 558345945088),
   (547, 3, 1008807195959265675, 181342487129063425),
   (549, 2, 451560922608700351, 558345945088),
   (551, 1, 1119347111218060171, 180366822297840138),
   (553, 10, 451490588215871919, 558345945088),
   (555, 10, 1026821594435723179, 25770000385),
   (557, 2, 451560922742402047, 558345945088),
   (559, 2, 702562572863567472, 4904869495169),
   (561, 4, 145311748955205375, 4311810176),
   (562, 0, 447215639748188989, 2043492296763406),
   (565, 4, 758927473062330031, 1231586187876513),
   (566, 7, 360289055843704832, 836137225550301016),
   (569, 4, 153194697571053311, 260540822555533029),
   (570, 0, 442643904877158201, 109302790235553822),
   (573, 2, 776946271765839547, 246419474423456),
   (574, 0, 438068819972864351, 12820780550146),
   (577, 6, 433476189706389935, 18014424279482368),
   (578, 2, 924458972261536304, 372650132195081908),
   (579, 6, 1008807208827394955, 18026746877578266),
   (581, 3, 433476189706389935, 108097557972090880),
   (582, 6, 367229484833322064, 24121862227909293),
   (583, 7, 432530304763390347, 685394778850084894),
   (585, 6, 1009937491899869679, 18014424279482369),
   (586, 0, 900887092060717585, 249666452856484),
   (587, 1, 112785721504524683, 20240307060760),
   (589, 2, 1026891925598904255, 25770000385),
   (590, 6, 298475922986266640, 343122327048947868),
   (592, 7, 0, 1020769005874996736),
   (593, 4, 145316148083325695, 4311810176),
   (594, 11, 546542320769345868, 108098121993715718),
   (595, 1, 180147493884198651, 372251197899108021),
   (597, 4, 9642802911799471, 108091240087552024),
   (598, 0, 443065103663040811, 2324975461009414),
   (599, 4, 803348902499925691, 7142975568436396),
   (603, 1, 180145019647991483, 2392666154995364),
   (604, 1, 324260259361587200, 2399136661571361),
   (607, 2, 18017903538632304, 8339134894914677),
   (608, 7, 0, 1020769005874996736),
   (609, 6, 433476189840108015, 18014956855427072),
   (611, 6, 1008807196093491691, 18014424296128513),
   (613, 2, 451560922608700351, 558345945088),
   (615, 11, 1008983084534270379, 181342517206417415),
   (617, 6, 433476189706389935, 18014956855427072),
   (619, 6, 1008809669861478315, 18225637919629327),
   (620, 7, 0, 1020769005874996736),
   (621, 2, 451560922742418431, 558345945088),
   (623, 2, 630504978691921456, 4789567677991365),
   (625, 4, 145311748955193087, 4311810176),
   (626, 0, 1123073407189813517, 180366822264144390),
   (629, 4, 722907474292255407, 1196711320815749),
   (630, 0, 433497084699680059, 1199623023831054),
   (633, 4, 146438198617849535, 545747963013),
   (634, 2, 456171200862338904, 1207467836047390),
   (637, 4, 733032324961283823, 108298042847079052),
   (638, 0, 438068819839179071, 12958186014722),
   (769, 10, 1026825167889955819, 25786646529),
   (771, 10, 1027951890279303470, 558345945089),
   (776, 6, 3426636712132608, 238560763097544213),
   (779, 10, 1027951342666312175, 3208408138782),
   (781, 9, 541791253957376939, 2645986181144),
   (784, 2, 919183034249379840, 219352573680928),
   (785, 4, 145316148083862203, 4311810176),
   (792, 2, 919183034249379840, 219352573680928),
   (793, 6, 146472837411663535, 126101330946166940),
   (796, 1, 361457843716898816, 950560515657194321),
   (798, 5, 1123939888869940238, 180402560788083724),
   (799, 2, 919183034249379840, 219352573680928),
   (801, 9, 182470845543919595, 3377832868642982),
   (803, 10, 1026825992515783087, 25770000897),
   (805, 6, 721811267513970623, 126101335073423519),
   (807, 6, 1012311889407062015, 198381220824164875),
   (809, 14, 147567947727675307, 21392231378124934),
   (811, 14, 1009937493913143727, 18014956855427585),
   (813, 5, 1117161831480344555, 180401443978674177),
   (815, 13, 469508285264980270, 1234661363875902),
   (833, 10, 1026821594602973675, 25786647041),
   (835, 6, 433479488246017838, 18014943970525214),
   (837, 13, 756895079410756507, 1091235296597682),
   (839, 2, 1027951890279303470, 558345945089),
   (841, 10, 1027954641210108843, 545494468635),
   (843, 6, 1009937494046845423, 198380684003968001),
   (847, 2, 1027951890279303470, 558345945089),
   (864, 2, 919183034249379840, 219352573680928),
   (865, 5, 1116892762382467051, 37830409061400),
   (866, 14, 3391443750633536, 458664043254519301),
   (868, 1, 362158215443529728, 108948133324692313),
   (871, 1, 1116897173859167231, 3277076889631),
   (872, 2, 919183034249379840, 219352573680928),
   (875, 6, 1009936944156830191, 18014956855427073),
   (880, 3, 10135848074887168, 233642098769977857),
   (882, 9, 1124203705683971612, 180366818002872844),
   (885, 2, 738672821633478331, 108086932436688024),
   (890, 0, 792957969894599193, 217510758978693813),
   (897, 8, 720576765149872127, 196737),
   (899, 8, 1008806371300246427, 512),
   (905, 8, 720576765015629759, 196737),
   (906, 7, 1126449796890624, 1020769005887709697),
   (910, 15, 1067443227913501686, 756815972482941606),
   (912, 3, 0, 439558361045571170),
   (913, 4, 4592681864932350, 21213112961026),
   (915, 3, 0, 439558361045571170),
   (922, 0, 545592123722016169, 3396365752533022),
   (923, 8, 13774681974843877, 108106493929193472),
   (924, 1, 774622708878447250, 1202358948276906),
   (925, 8, 13774681974843877, 108106493929193472),
   (926, 12, 1027383788476727426, 562640716288),
   (929, 5, 1063202269679336446, 253446020137760),
   (931, 1, 774623469194246138, 215598818664623),
   (932, 1, 55244655419727904, 2399701328266790),
   (934, 4, 829032754358234018, 212184272472738),
   (937, 8, 1063290269130562495, 218261651194662),
   (939, 8, 1062850597680093115, 216131344269984),
   (942, 0, 1049692638963174311, 211767660645026),
   (961, 8, 1008806371300246427, 512),
   (962, 2, 454957869272119732, 1198527824725510),
   (963, 8, 1008806371300246427, 512),
   (965, 8, 1011221433686851567, 3381084175663111),
   (966, 3, 1028123085534366594, 114080562575305442),
   (969, 3, 146543206273150974, 438326937030396034),
   (970, 2, 454962267569241584, 1198527824593415),
   (971, 8, 1008806371300246427, 512),
   (973, 8, 1011221433686835183, 2396454316343303),
   (974, 6, 726365185915915158, 18027214961576578),
   (992, 3, 1129748600209408, 223412242372014707),
   (995, 6, 1134910665887102970, 18036758109227546),
   (997, 8, 545662509276863407, 255604173737099270),
   (1000, 1, 269072761202745508, 181347300859904256),
   (1001, 8, 1008806371300246427, 512),
   (1003, 8, 1008806371300246427, 512),
   (1009, 4, 919104674855403518, 212321711424294),
   (1014, 0, 851270446009137147, 1196809836888199),
   (1015, 8, 13774681974843877, 108106493929193472),
   (1017, 4, 919175043599597566, 211239396507943),
   (1019, 8, 13774681974843877, 108106493929193472),
   (1025, 12, 1010002880639303679, 4311810177),
   (1026, 15, 366398405475872068, 763745139173249707),
   (1027, 12, 1008806371300246427, 4294967808),
   (1028, 1, 46519961741431840, 330318119678970915),
   (1029, 7, 441428682443258539, 684548217148342278),
   (1030, 0, 919174256429040403, 219395522562850),
   (1031, 1, 1118459125850914539, 1280347218182169),
   (1033, 13, 756604740629987995, 246393683837600),
   (1035, 12, 1008806371300246427, 4294967808),
   (1037, 12, 436925083074849263, 9289652162854918),
   (1038, 13, 420313969734061942, 68230120147202),
   (1041, 4, 720576819952102143, 4294967936),
   (1042, 0, 1025930700285596965, 377769466924040223),
   (1043, 15, 720575943611024283, 756815946709992064),
   (1044, 1, 954767518663328272, 226263833558150102),
   (1045, 4, 433542124939124399, 4295163904),
   (1046, 0, 1063307036691071755, 1062757449347918),
   (1047, 4, 187359414240766603, 6280932664750418),
   (1049, 4, 1010002914865318591, 4295164544),
   (1050, 0, 1011221433610768641, 2396454316343303),
   (1051, 4, 720576819943747323, 4311810689),
   (1053, 4, 433542125106380527, 4295163904),
   (1054, 0, 1140889912900065039, 5993103448212230),
   (1057, 12, 1010002880639286271, 4311810688),
   (1059, 1, 756604741166858907, 211209311748768),
   (1061, 12, 1011133485540839343, 9043259359257),
   (1062, 5, 901159889058333442, 247501788545830),
   (1065, 12, 720576768245242815, 4295164545),
   (1067, 12, 1008809670105686011, 862322075715603),
   (1069, 6, 1011133485674541039, 206462026034905095),
   (1070, 0, 906702801096564519, 220838931663651),
   (1073, 4, 720581215842758399, 4311810688),
   (1075, 4, 720575943611024027, 4294967936),
   (1077, 4, 433542124972673199, 4295163904),
   (1078, 13, 955045544227913728, 225717376279118662),
   (1079, 1, 16888499139510272, 16888501327761506),
   (1080, 1, 16888499139510272, 16888501327761506),
   (1081, 4, 1010002914856931007, 4295164544),
   (1083, 4, 720575943611024027, 4294967936),
   (1085, 14, 433546525300926635, 18014956872073729),
   (1086, 0, 744573146025699167, 2065579477442799),
   (1089, 12, 720647151106928639, 4294967936),
   (1090, 0, 330335527757729061, 6278520935494355),
   (1091, 12, 1008806371300246427, 4294967808),
   (1093, 2, 450368811443585419, 560631906310),
   (1094, 6, 864867075028550160, 18014959006911106),
   (1095, 1, 113049746333204203, 5089083668824094),
   (1097, 15, 720575943611024027, 756815946709992064),
   (1098, 0, 43986907660289, 2286163458),
   (1099, 12, 1008806371300246427, 4294967808),
   (1102, 0, 888688333800738583, 5993085998860643),
   (1105, 4, 721702170103151359, 4295164544),
   (1106, 0, 1014705781916349765, 188450883127345159),
   (1107, 1, 756604741166859163, 211209311748768),
   (1108, 1, 891714911822546448, 14003408551807970),
   (1109, 4, 433542124972673199, 4295163904),
   (1110, 0, 1063290269172306699, 218330370868007),
   (1111, 1, 218864825389103755, 5984058028413226),
   (1113, 4, 1008877530321001151, 4294967936),
   (1115, 1, 756604741166859163, 211209311748768),
   (1117, 4, 433542125106391279, 4295163904),
   (1118, 5, 1140890050740098926, 68797072478978),
   (1119, 7, 9008299034820608, 946055265940148226),
   (1121, 12, 1008877530488269823, 4294967936),
   (1122, 5, 16888498602639360, 16923685699850338),
   (1123, 12, 1008806371300246427, 4294967808),
   (1125, 12, 1011063116763111343, 2392670450155527),
   (1129, 6, 1017885004487748543, 126101330744836614),
   (1131, 15, 720575943611024027, 756815946709992064),
   (1133, 5, 1118093942464884459, 35699785007105),
   (1134, 0, 942731595027988295, 2201488603619663),
   (1137, 14, 721702170103168763, 18014956872073345),
   (1139, 4, 720575943611024027, 4294967936),
   (1141, 4, 433542124972673199, 4295163904),
   (1142, 0, 775059033993315099, 218261651194534),
   (1143, 4, 3641582679042533, 183532857524289536),
   (1145, 14, 720576768245276347, 18014956855231104),
   (1147, 4, 720575943611024027, 4294967936),
   (1149, 4, 433542125106374895, 4295163904),
   (1150, 13, 280704580074882878, 361200865534625938),
   (1281, 14, 720576768236887995, 18014424279482497),
   (1282, 11, 78771497684498500, 109285374661003192),
   (1283, 1, 756604741166858907, 211209311748768),
   (1287, 2, 450438080949797198, 20658843025438),
   (1289, 14, 722898954142400507, 19210796030298243),
   (1291, 1, 756604741166858907, 211209311748768),
   (1293, 11, 1010169188073537195, 110479470059683871),
   (1294, 9, 37529517268556406, 211767678406562),
   (1312, 2, 94201391135866880, 109387938347483711),
   (1315, 1, 774619345893523195, 211235098394785),
   (1316, 1, 918892902229213184, 219352572887846),
   (1317, 3, 9114977217706671, 108086906465583128),
   (1321, 12, 1008806371300246427, 4294967808),
   (1323, 12, 720576768236887999, 4295164033),
   (1329, 4, 721702170095300283, 4311810688),
   (1330, 0, 1125854286939996229, 444330585371050009),
   (1332, 1, 947346822328762368, 113186201715999576),
   (1334, 6, 918734597804655120, 25268504322911018),
   (1335, 4, 263882824313317, 108089041333780480),
   (1337, 4, 720576819943747323, 4311810177),
   (1339, 6, 720575943611024027, 18014956855231104),
   (1345, 6, 721772504479739835, 18014424296129152),
   (1347, 3, 1008880004222745307, 108087464798749214),
   (1353, 6, 1011128814763831291, 19211105535330435),
   (1354, 0, 37181641552157793, 445469438129435203),
   (1356, 1, 946216526522892288, 113186201682314072),
   (1358, 0, 193539839558163, 329328026469810184),
   (1359, 2, 18172758265561616, 5069925963022350),
   (1361, 4, 720575943611024027, 4294967936),
   (1363, 4, 1008877530312646335, 4294967936),
   (1368, 1, 76481524840546304, 110513838388019775),
   (1371, 14, 1008877530312646331, 18014424279286400),
   (1372, 1, 918892928015925776, 2470130185151406),
   (1373, 4, 105578938723055, 108086910760517656),
   (1374, 0, 1028580607122489455, 558362591744),
   (1377, 12, 1008806371300246427, 4294967808),
   (1379, 1, 774620170669832955, 1200726843916449),
   (1380, 6, 884275465420816384, 20089727027907450),
   (1383, 1, 1121190214890127019, 2395277512081439),
   (1384, 2, 144067400223948832, 373411191541671446),
   (1385, 12, 1008806371300246427, 4294967808),
   (1387, 11, 1064049580753092347, 110411299967961279),
   (1390, 5, 72532746343770114, 113190771260145744),
   (1409, 8, 1008811591967342591, 197121),
   (1412, 4, 148639415377888388, 183521795582338185),
   (1417, 8, 1008811591833624511, 197121),
   (1419, 8, 1008807208961638395, 10153386908701),
   (1421, 2, 200692002193698814, 2326631096265130),
   (1422, 0, 257063445061838071, 8163315577879177),
   (1441, 8, 1008811591967325183, 196609),
   (1442, 6, 14703219645104128, 240812565593478677),
   (1447, 8, 4769681743489515, 108106493929193496),
   (1449, 8, 1008811591833623487, 196609),
   (1451, 8, 1008807208961622011, 1199618725720589),
   (1456, 3, 5632248715952128, 219568349253378577),
   (1458, 0, 1050822329478918141, 220705487782462),
   (1461, 4, 905673334890569406, 218815702768800),
   (1462, 6, 469505193426716810, 19213458889441312),
   (1464, 15, 1126121953694397604, 774840400900063263),
   (1466, 0, 1046335213659720105, 213902259585574),
   (1473, 8, 437980901864009727, 1209226870532106),
   (1474, 4, 764865460846929588, 211239463893673),
   (1480, 7, 6261238178795520, 963490908566057493),
   (1482, 0, 761487761008460465, 211235085491360),
   (1483, 6, 1008809683030551546, 131188558845725724),
   (1485, 8, 1010095258907851775, 213902259585542),
   (1489, 4, 401178619866676990, 201556653422220549),
   (1490, 0, 433511382670084489, 108097561193283608),
   (1496, 1, 900878490860388880, 7673019809164748),
   (1497, 4, 4664154114916030, 5069234473287704),
   (1500, 1, 1044836199776567426, 1198502050923041),
   (1502, 0, 546419171127606767, 1205610208231454),
   (1505, 8, 437980888987495423, 29193195882498),
   (1506, 15, 772434062801966212, 775675338276286669),
   (1509, 2, 451648904980208574, 1199064678072326),
   (1511, 8, 1011269513704078331, 11725344938013),
   (1512, 4, 768995355151631508, 185140300261784265),
   (1517, 2, 451719239498365950, 1199064678072326),
   (1537, 10, 1026825990345202607, 25770001025),
   (1538, 6, 879882369952826196, 704631419209936354),
   (1539, 3, 1008807208963718891, 201676950895174799),
   (1540, 1, 111547894816858208, 3384709195173946),
   (1541, 13, 612771096248451600, 2432188507502506),
   (1542, 0, 293465278865673523, 200484453242182787),
   (1543, 11, 433075735589251739, 218499796881936538),
   (1545, 12, 1008811591835721663, 4295164545),
   (1547, 12, 1009941614902837163, 545545191455),
   (1549, 12, 432420383667415535, 4311810048),
   (1550, 11, 396690726884370806, 108095084357060738),
   (1569, 12, 1008811591969422335, 4295164033),
   (1571, 3, 1008806384195795595, 108088014571405343),
   (1577, 12, 1008811591835720639, 4295164033),
   (1578, 5, 73184043834818560, 888680290079315),
   (1580, 1, 73187355791999040, 4232312430950963),
   (1582, 0, 293390475517630759, 3381582408515846),
   (1583, 13, 576460961691730448, 3272146671663074),
   (1585, 6, 145316148083862187, 18014956872073344),
   (1586, 0, 1048727493279802237, 218261735547566),
   (1592, 11, 10134748563259392, 950849138537452051),
   (1594, 0, 1049784123938408249, 218261684814502),
   (1595, 4, 246294933236197, 684549795511013378),
   (1597, 4, 720655124554480367, 213902260178050),
   (1600, 5, 73187355255128128, 2156434477710931),
   (1602, 0, 905748101756783413, 218296045346210),
   (1603, 3, 1116892968576542859, 217444264587133977),
   (1605, 12, 432353313434008495, 1078070411294),
   (1606, 3, 361602435412346194, 695344110508371411),
   (1609, 12, 73684495790079, 2675764627482),
   (1610, 0, 901168635809361777, 218296028568483),
   (1617, 4, 144189973130803967, 4311810176),
   (1618, 0, 1132079824843359053, 794984637559869723),
   (1620, 1, 364794855064748032, 374106909110589267),
   (1622, 0, 437576066714113323, 3381084192309254),
   (1623, 2, 167356759390121659, 1198940423790736),
   (1625, 3, 433542125106900975, 181340356825284608),
   (1627, 4, 218425117761138363, 2043344181999538),
   (1633, 6, 145316182443568047, 18014424296128640),
   (1634, 5, 39929937347506272, 3421199237324846),
   (1637, 2, 1029147849833196479, 1196930096889991),
   (1639, 12, 1012324787036584843, 1078121136159),
   (1640, 11, 12385998621130752, 950849138621861906),
   (1645, 5, 1047091913790496443, 246419457769639),
   (1646, 0, 294494654809653575, 28621965234434),
   (1665, 8, 1009933096000225279, 196609),
   (1666, 2, 26007326670173392, 188447627525310989),
   (1667, 8, 1008806371300246427, 512),
   (1668, 1, 770116364684264580, 13722010883457696),
   (1670, 4, 774708152387932850, 246423751758500),
   (1671, 2, 458510952929852398, 182477893247041566),
   (1673, 8, 1008807195926110143, 196609),
   (1675, 14, 1017885829086321598, 18014963301878274),
   (1676, 1, 756886350354972800, 215538638783264),
   (1677, 2, 1036062944737296362, 180367376331573277),
   (1678, 0, 780320602419762935, 4996310240397477),
   (1696, 2, 24815438420508672, 7205652076195332),
   (1697, 14, 1008806371300246426, 18014956855230976),
   (1699, 8, 1008807195926110139, 196609),
   (1704, 2, 21453123675504640, 224487015933684245),
   (1707, 14, 433479488509067262, 18034529021397018),
   (1708, 1, 774636942309458048, 252372281463588),
   (1709, 2, 452888016231513066, 182478438741313564),
   (1710, 4, 756957563705000610, 211213606716064),
   (1713, 9, 2322736200314622, 7212822587774564),
   (1714, 0, 1022586243449068717, 194853318775996423),
   (1720, 2, 467253199803975820, 108098122027565086),
   (1721, 8, 9009398549593823, 9570563676717072),
   (1722, 2, 21485030617094312, 3377828573678085),
   (1726, 0, 1014437245659692767, 1198532118773767),
   (1729, 8, 1008807196093362175, 512),
   (1730, 2, 70464013527143600, 521995886046063189),
   (1734, 4, 817510491125363410, 2357797868280484),
   (1735, 2, 465267421951966190, 108115861257256990),
   (1737, 6, 1045964641798778810, 19389449519509549),
   (1738, 0, 2349130276638897, 2392666154995204),
   (1739, 8, 1008877564845927419, 512),
   (1744, 2, 19145299943622792, 558345945601),
   (1746, 2, 566878947870746764, 182478434396078110),
   (1747, 1, 900879101798653624, 249666452066980),
   (1748, 14, 1008880825625223102, 19212930608474123),
   (1750, 5, 1063131110531564170, 246952029585952),
   (1752, 2, 19145299943622792, 558345945601),
   (1755, 14, 879400137319259832, 456369989164796037),
   (1761, 6, 1008806371300246426, 18014956855230976),
   (1763, 8, 1008806371300246427, 512),
   (1764, 1, 815152854963851408, 2235556819972301),
   (1767, 2, 1041691374658396078, 14710424594481159),
   (1768, 2, 34907847063502848, 16889068263442949),
   (1769, 6, 1008806371300246426, 18014956855230976),
   (1771, 6, 1014442191038214142, 19212930645098503),
   (1774, 4, 801994934637208258, 185422162482438856),
   (1775, 2, 1026987880540536960, 214988886903812),
   (1793, 12, 1008807196062056443, 4311810177),
   (1794, 0, 44197392515073, 331406036870920162),
   (1796, 1, 401268801688567808, 201569636858866955),
   (1801, 12, 1008807195928338363, 4295164033),
   (1803, 1, 1116897998603991691, 9869902415006),
   (1805, 9, 1118252487433431723, 5986214035409035),
   (1806, 9, 40608502139468918, 5032585066807275),
   (1808, 2, 919183034249379840, 219352573675302),
   (1809, 4, 145319496010869435, 121618542798392467),
   (1812, 1, 294147395292626944, 6361225095162739),
   (1815, 2, 1062956117579349755, 203154694387859655),
   (1816, 2, 927096220533391360, 199362968427561383),
   (1819, 4, 433550065561562879, 118864815926635763),
   (1821, 4, 724230734355315375, 198372355745458826),
   (1823, 2, 919183034249379840, 219352573675302),
   (1825, 7, 1008811607001856651, 832041655887930510),
   (1827, 12, 1008807195928338367, 4295164033),
   (1828, 10, 348331173153341440, 7185858280956751),
   (1831, 1, 1122652761052375787, 222165595643250843),
   (1832, 7, 875314989932478464, 690558794632931827),
   (1835, 12, 1008807196062040063, 4311810177),
   (1836, 1, 324426547509329920, 2400783643182886),
   (1838, 0, 8656553904597031, 201539846932244498),
   (1841, 4, 145316148074950395, 4311810176),
   (1842, 0, 1057437386598286941, 456345800179335375),
   (1845, 4, 724033374031354539, 1196401799138434),
   (1847, 15, 759204326628490237, 774830903665175466),
   (1853, 9, 828738149019729915, 515412918529),
   (1857, 12, 1010002914990796795, 4311810177),
   (1858, 9, 40578514410314788, 204176132084277218),
   (1861, 12, 722907474124512171, 211239380455042),
   (1863, 7, 1012232451816389275, 828874512577012366),
   (1866, 15, 36055191772037120, 759032562222380586),
   (1869, 12, 1012435277377613739, 199354786498150535),
   (1870, 7, 6943920738681878, 696460680824909794),
   (1873, 15, 144190810817735595, 778006981840153739),
   (1875, 10, 486460179696361147, 211235085485734),
   (1876, 10, 418913926963396608, 2426639646336783),
   (1879, 1, 1010135061873625227, 114080553986100578),
   (1880, 2, 919218224015343616, 439456728227278250),
   (1883, 10, 558517773868007163, 5981884508357775),
   (1884, 1, 324426564689592320, 2400783643182886),
   (1888, 2, 919183034249379840, 219352573675302),
   (1889, 12, 145316148083862459, 4311810176),
   (1890, 5, 17447119330738208, 244787179956931171),
   (1892, 6, 366363155258933248, 19309073755409187),
   (1895, 1, 1120275421282385659, 9337546014879),
   (1896, 15, 986531557467493408, 774856305117298951),
   (1899, 1, 1122682177006504075, 1296504902060291),
   (1901, 12, 435947595637631915, 9599336251422),
   (1903, 2, 921438682622214144, 237219654533439),
   (1905, 10, 162200834860564203, 11192971887751),
   (1906, 0, 1123923742066001437, 439475169684884634),
   (1908, 1, 410310081641463808, 255612542481204505),
   (1911, 4, 13774681974860261, 108106635663114240),
   (1913, 9, 180215405571907499, 211235085485990),
   (1915, 4, 432421189091114239, 200490161503022219),
   (1917, 2, 744490818817142523, 114088000409905651),
   (1918, 0, 1121473272004744255, 7192129435541647)]

/-- Canonical Stage-1 mask certificates for verification page 0. -/
def stage1Page0Data : List (Nat × List SurvEntry) :=
  [(68, [.b4 1451 2, .rw 2201 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 2207 (.orbit 4 15 10 1 1) (.orbit 5 16 11 4 5), .rw 2225 (.orbit 4 15 10 1 1) (.orbit 4 12 11 1 8), .rw 2249 (.orbit 5 16 14 1 5) (.orbit 5 16 14 1 5), .rw 2255 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .rw 2273 (.orbit 4 8 6 1 8) (.orbit 5 27 20 3 5), .rw 2279 (.orbit 5 28 26 4 5) (.orbit 4 14 9 1 8), .rw 2329 (.orbit 4 15 10 1 1) (.orbit 5 27 16 2 5), .rw 2335 (.orbit 4 15 10 1 1) (.orbit 4 12 11 1 8), .rw 2353 (.orbit 4 15 10 1 1) (.orbit 5 28 18 3 5), .rw 2359 (.orbit 4 15 12 1 8) (.orbit 4 12 10 1 8), .b4 2360 0, .rw 2383 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 2401 (.orbit 10 695 588 9 15) (.orbit 7 115 72 1 4), .rw 2407 (.orbit 4 15 12 1 8) (.orbit 4 12 9 1 8), .b4 2534 0, .b4 2535 0, .rw 2715 (.orbit 4 12 11 1 8) (.orbit 5 28 22 4 5), .rw 2717 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 2731 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .rw 2733 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .b4 2747 0, .rw 2771 (.orbit 5 25 16 1 5) (.orbit 5 16 14 1 5), .rw 2773 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 2787 (.orbit 4 14 9 1 8) (.orbit 4 15 10 1 1), .rw 2789 (.orbit 5 25 20 3 5) (.orbit 4 15 10 1 1), .rw 2843 (.orbit 5 16 14 1 5) (.orbit 5 16 14 1 5), .rw 2845 (.orbit 5 31 20 3 5) (.orbit 5 26 22 4 5), .rw 2859 (.orbit 5 25 20 3 5) (.orbit 4 15 10 1 1), .rw 2861 (.orbit 4 15 12 1 8) (.orbit 4 15 10 1 1), .rw 2899 (.orbit 4 12 11 1 8) (.orbit 4 12 11 1 8), .rw 2901 (.orbit 6 56 42 7 1) (.orbit 5 29 20 3 5), .rw 2915 (.orbit 10 823 588 9 15) (.orbit 4 15 10 1 1), .rw 2917 (.orbit 4 15 12 1 8) (.orbit 4 15 10 1 1), .b4 3044 2, .rw 3227 (.orbit 4 15 10 1 1) (.orbit 5 25 18 3 5), .rw 3229 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 3243 (.orbit 5 29 18 3 5) (.orbit 5 30 25 2 5), .rw 3245 (.orbit 5 30 25 2 5) (.orbit 4 12 11 1 8), .rw 3283 (.orbit 4 15 10 1 1) (.orbit 5 25 18 3 5), .rw 3285 (.orbit 4 15 10 1 1) (.orbit 4 9 6 1 8), .rw 3299 (.orbit 5 28 26 4 5) (.orbit 5 31 26 4 5), .rw 3301 (.orbit 5 16 14 1 5) (.orbit 10 521 304 5 15), .rw 3355 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 3357 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 3371 (.orbit 5 16 14 1 5) (.orbit 4 14 9 1 8), .rw 3373 (.orbit 10 792 589 8 5) (.orbit 4 15 8 1 8), .rw 3411 (.orbit 4 15 10 1 1) (.orbit 4 12 11 1 8), .rw 3413 (.orbit 4 15 10 1 1) (.orbit 5 26 20 4 5), .rw 3427 (.orbit 5 27 16 2 5) (.orbit 5 25 20 3 5), .rw 3429 (.orbit 4 15 12 1 8) (.orbit 4 12 9 1 8), .b4 3554 0, .b4 3555 0, .rw 3737 (.orbit 6 57 42 8 1) (.orbit 4 15 8 1 8), .rw 3743 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 3767 (.orbit 5 30 25 2 5) (.orbit 4 14 9 1 8), .rw 3785 (.orbit 4 14 9 1 8) (.orbit 4 15 10 1 1), .rw 3791 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .b4 3801 0, .rw 3809 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 3815 (.orbit 7 121 100 1 4) (.orbit 4 15 10 1 1), .rw 3865 (.orbit 5 31 20 3 5) (.orbit 4 15 8 1 8), .rw 3871 (.orbit 5 28 21 4 5) (.orbit 4 12 11 1 8), .rw 3889 (.orbit 5 28 21 4 5) (.orbit 4 15 8 1 8), .rw 3895 (.orbit 5 16 14 1 5) (.orbit 4 15 8 1 8), .rw 3913 (.orbit 5 25 20 3 5) (.orbit 4 15 10 1 1), .rw 3937 (.orbit 5 18 12 5 5) (.orbit 4 15 10 1 1), .rw 3943 (.orbit 4 15 12 1 8) (.orbit 4 15 10 1 1), .rw 4249 (.orbit 4 15 10 1 1) (.orbit 4 15 12 1 8), .rw 4255 (.orbit 4 15 10 1 1) (.orbit 5 25 20 3 5), .rw 4273 (.orbit 4 15 10 1 1) (.orbit 5 25 16 1 5), .rw 4279 (.orbit 4 15 10 1 1) (.orbit 5 23 16 2 5), .rw 4297 (.orbit 4 12 9 1 8) (.orbit 4 15 12 1 8), .rw 4303 (.orbit 4 15 8 1 8) (.orbit 5 23 16 2 5), .rw 4321 (.orbit 6 42 33 10 1) (.orbit 6 60 42 8 1), .rw 4327 (.orbit 5 20 18 3 5) (.orbit 5 31 26 4 5), .b4 4350 2, .rw 4377 (.orbit 4 15 10 1 1) (.orbit 10 950 736 10 15), .rw 4383 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 4401 (.orbit 4 15 10 1 1) (.orbit 4 9 6 1 8), .rw 4407 (.orbit 4 15 10 1 1) (.orbit 10 736 557 9 5), .rw 4425 (.orbit 5 25 20 3 5) (.orbit 5 26 17 5 5), .rw 4431 (.orbit 7 126 72 1 4) (.orbit 5 28 22 4 5), .rw 4449 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 4455 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .b4 4717 0, .rw 4763 (.orbit 4 15 8 1 8) (.orbit 11 1871 1560 2 17), .rw 4765 (.orbit 11 1812 1163 1 17) (.orbit 5 30 16 2 5), .rw 4779 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .b4 4813 4, .rw 4819 (.orbit 4 12 9 1 8) (.orbit 4 15 12 1 8), .rw 4821 (.orbit 11 1562 1232 4 17) (.orbit 5 28 21 4 5), .rw 4835 (.orbit 5 28 21 4 5) (.orbit 4 15 10 1 1), .rw 4837 (.orbit 5 18 8 3 5) (.orbit 4 15 10 1 1), .b4 4860 2, .rw 4891 (.orbit 12 4004 3583 98 102) (.orbit 12 2048 364 41 102), .rw 4893 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 4907 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1), .rw 4909 (.orbit 11 2008 1781 2 17) (.orbit 4 15 10 1 1), .b4 4917 4, .rw 4949 (.orbit 5 28 22 4 5) (.orbit 5 21 16 4 5), .rw 4963 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1), .rw 4965 (.orbit 4 14 12 1 8) (.orbit 4 15 10 1 1), .rw 5275 (.orbit 4 15 10 1 1) (.orbit 5 23 20 3 5), .rw 5277 (.orbit 4 15 10 1 1) (.orbit 5 26 23 4 5), .rw 5293 (.orbit 7 95 72 1 4) (.orbit 5 28 18 3 5), .b4 5323 4, .rw 5331 (.orbit 4 15 10 1 1) (.orbit 4 15 12 1 8), .rw 5333 (.orbit 4 15 10 1 1) (.orbit 10 512 170 17 15), .rw 5347 (.orbit 5 20 18 3 5) (.orbit 5 31 26 4 5), .rw 5349 (.orbit 5 25 20 3 5) (.orbit 4 14 9 1 8), .b4 5370 2, .rw 5403 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 5405 (.orbit 4 15 10 1 1) (.orbit 5 26 20 4 5), .rw 5419 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 5421 (.orbit 5 23 16 2 5) (.orbit 5 28 22 4 5), .b4 5427 4, .rw 5459 (.orbit 4 15 10 1 1) (.orbit 10 512 170 17 15), .rw 5475 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 5477 (.orbit 7 123 110 2 4) (.orbit 7 64 18 1 4), .rw 5785 (.orbit 4 12 9 1 8) (.orbit 4 15 12 1 8), .rw 5791 (.orbit 4 14 9 1 8) (.orbit 7 112 103 1 4), .rw 5809 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 5815 (.orbit 10 515 112 6 15) (.orbit 5 25 18 3 5), .rw 5833 (.orbit 4 12 10 1 8) (.orbit 4 15 12 1 8), .rw 5839 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .rw 5857 (.orbit 5 18 8 3 5) (.orbit 4 15 10 1 1), .rw 5863 (.orbit 5 25 18 3 5) (.orbit 4 15 10 1 1), .rw 5913 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 5919 (.orbit 12 3879 2556 1 102) (.orbit 9 257 108 2 171), .rw 5937 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .rw 5943 (.orbit 12 3903 3558 24 102) (.orbit 9 257 100 6 171), .rw 5961 (.orbit 5 21 16 4 5) (.orbit 4 15 10 1 1), .rw 5967 (.orbit 5 28 21 4 5) (.orbit 4 15 10 1 1), .rw 5985 (.orbit 4 14 12 1 8) (.orbit 4 15 10 1 1), .rw 5991 (.orbit 7 123 110 2 4) (.orbit 4 15 10 1 1), .b4 6326 2, .b4 6337 0, .b4 6430 0, .b4 6764 4, .b4 6851 0, .b4 6940 0, .b4 7013 2, .b4 8033 2, .b4 8479 0, .b4 8939 2, .b4 8989 0, .b4 9499 0, .b4 10009 0, .b4 10185 0, .rw 10393 (.orbit 5 25 16 1 5) (.orbit 5 26 23 4 5), .rw 10399 (.orbit 4 14 12 1 8) (.orbit 5 16 13 4 5), .rw 10417 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 10423 (.orbit 5 16 13 4 5) (.orbit 4 14 9 1 8), .rw 10441 (.orbit 5 16 15 2 5) (.orbit 5 16 15 2 5), .rw 10447 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .rw 10465 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 10471 (.orbit 5 31 20 3 5) (.orbit 4 14 9 1 8), .rw 10521 (.orbit 5 25 18 3 5) (.orbit 5 25 16 1 5), .rw 10527 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 10545 (.orbit 5 22 17 5 5) (.orbit 5 28 18 3 5), .rw 10551 (.orbit 4 12 10 1 8) (.orbit 4 12 10 1 8), .b4 10552 4, .rw 10569 (.orbit 7 124 67 1 4) (.orbit 5 24 17 5 5), .rw 10575 (.orbit 4 12 11 1 8) (.orbit 4 12 11 1 8), .rw 10593 (.orbit 4 14 9 1 8) (.orbit 5 24 17 5 5), .rw 10599 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 10907 (.orbit 7 123 110 2 4) (.orbit 5 28 22 4 5), .rw 10909 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 10923 (.orbit 5 17 8 5 5) (.orbit 5 30 25 2 5), .rw 10925 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .b4 10933 0, .rw 10963 (.orbit 10 790 745 11 5) (.orbit 5 27 16 2 5), .rw 10979 (.orbit 7 91 72 2 4) (.orbit 5 27 16 2 5), .rw 10981 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 11035 (.orbit 5 25 20 3 5) (.orbit 5 25 16 1 5), .rw 11037 (.orbit 5 20 18 3 5) (.orbit 5 26 22 4 5), .rw 11053 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 11091 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 11093 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 11107 (.orbit 4 14 9 1 8) (.orbit 5 24 17 5 5), .rw 11109 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 11325 2, .rw 11419 (.orbit 4 14 12 1 8) (.orbit 5 25 18 3 5), .rw 11421 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 11435 (.orbit 5 28 22 4 5) (.orbit 5 30 25 2 5), .rw 11437 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .b4 11443 0, .rw 11477 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 11491 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 11493 (.orbit 5 16 15 2 5) (.orbit 10 984 769 6 15), .rw 11547 (.orbit 5 16 13 4 5) (.orbit 5 27 20 3 5), .rw 11549 (.orbit 5 28 21 4 5) (.orbit 7 123 68 1 4), .rw 11563 (.orbit 5 26 17 5 5) (.orbit 4 14 9 1 8), .b4 11589 2, .rw 11603 (.orbit 4 8 6 1 8) (.orbit 5 28 21 4 5), .rw 11605 (.orbit 7 123 68 1 4) (.orbit 5 26 20 4 5), .b4 11612 0, .rw 11619 (.orbit 7 91 72 2 4) (.orbit 5 25 20 3 5), .rw 11621 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 11929 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 11935 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 11953 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 11959 (.orbit 5 25 20 3 5) (.orbit 4 14 9 1 8), .rw 11977 (.orbit 11 1794 1108 1 17) (.orbit 11 1794 1577 1 17), .rw 11983 (.orbit 5 16 6 5 5) (.orbit 10 608 402 9 15), .rw 12001 (.orbit 4 14 12 1 8) (.orbit 4 9 8 1 8), .rw 12007 (.orbit 5 24 17 5 5) (.orbit 4 14 9 1 8), .rw 12057 (.orbit 5 20 18 3 5) (.orbit 5 26 22 4 5), .rw 12063 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 12081 (.orbit 5 28 18 3 5) (.orbit 5 16 15 2 5), .rw 12087 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 12103 2, .rw 12105 (.orbit 4 14 9 1 8) (.orbit 5 24 17 5 5), .rw 12111 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 12129 (.orbit 7 123 68 1 4) (.orbit 7 64 55 2 4), .rw 12135 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 12441 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 12447 (.orbit 5 30 24 5 5) (.orbit 5 19 16 1 5), .b4 12455 0, .rw 12465 (.orbit 11 1845 1034 5 17) (.orbit 5 30 17 5 5), .rw 12471 (.orbit 5 25 20 3 5) (.orbit 7 115 100 1 4), .rw 12489 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 12513 (.orbit 5 28 21 4 5) (.orbit 6 60 42 8 1), .rw 12519 (.orbit 5 31 20 3 5) (.orbit 5 31 26 4 5), .rw 12569 (.orbit 7 121 100 1 4) (.orbit 10 521 304 5 15), .rw 12575 (.orbit 5 22 16 4 5) (.orbit 5 23 20 3 5), .rw 12599 (.orbit 4 14 9 1 8) (.orbit 5 22 17 5 5), .rw 12617 (.orbit 5 30 25 2 5) (.orbit 5 17 8 5 5), .rw 12623 (.orbit 7 118 76 2 4) (.orbit 5 28 22 4 5), .rw 12641 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 12647 (.orbit 5 22 17 5 5) (.orbit 5 28 18 3 5), .b4 12829 4, .rw 12955 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .b4 12956 0, .rw 12957 (.orbit 5 30 24 5 5) (.orbit 5 19 16 1 5), .rw 12971 (.orbit 8 133 96 3 8) (.orbit 5 26 20 4 5), .b4 12972 0, .rw 12973 (.orbit 10 792 622 11 5) (.orbit 7 121 110 2 4), .rw 13011 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13013 (.orbit 7 115 64 1 4) (.orbit 5 28 21 4 5), .rw 13027 (.orbit 8 133 96 3 8) (.orbit 5 28 27 2 5), .rw 13029 (.orbit 5 28 26 4 5) (.orbit 4 14 9 1 8), .rw 13083 (.orbit 5 16 15 2 5) (.orbit 5 16 15 2 5), .rw 13085 (.orbit 5 28 26 4 5) (.orbit 5 26 22 4 5), .rw 13099 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 13101 (.orbit 4 14 9 1 8) (.orbit 5 30 17 5 5), .b4 13109 4, .rw 13139 (.orbit 5 30 25 2 5) (.orbit 5 17 8 5 5), .rw 13141 (.orbit 5 29 18 3 5) (.orbit 5 16 11 4 5), .rw 13155 (.orbit 5 30 25 2 5) (.orbit 5 29 18 3 5), .rw 13157 (.orbit 10 915 636 16 15) (.orbit 5 24 22 5 5), .b4 13251 4, .rw 13467 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13469 (.orbit 5 16 10 3 5) (.orbit 5 26 23 4 5), .rw 13483 (.orbit 5 21 16 4 5) (.orbit 6 60 42 8 1), .rw 13485 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 13509 (.diam 2 8 1 1 2) (.diam 2 6 0 1 2), .rw 13523 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13525 (.orbit 5 25 20 3 5) (.orbit 5 26 17 5 5), .rw 13539 (.orbit 5 31 20 3 5) (.orbit 5 28 27 2 5), .rw 13541 (.orbit 7 115 64 1 4) (.orbit 4 14 9 1 8), .rw 13595 (.orbit 5 25 20 3 5) (.orbit 6 54 42 3 1), .rw 13597 (.orbit 4 14 9 1 8) (.orbit 5 26 20 4 5), .rw 13611 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 13613 (.orbit 5 20 17 5 5) (.orbit 5 28 22 4 5), .b4 13619 4, .rw 13651 (.orbit 5 28 22 4 5) (.orbit 5 20 17 5 5), .rw 13653 (.orbit 5 28 27 2 5) (.orbit 10 525 432 12 15), .rw 13667 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 13669 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 13849 0, .b4 13976 0, .rw 13977 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13983 (.orbit 5 18 12 5 5) (.orbit 10 934 728 11 5), .rw 14001 (.orbit 7 126 72 1 4) (.orbit 7 91 64 2 4), .rw 14007 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 14031 (.orbit 5 25 18 3 5) (.orbit 10 1015 836 8 15), .rw 14049 (.orbit 5 28 26 4 5) (.orbit 5 27 22 4 5), .rw 14055 (.orbit 5 16 15 2 5) (.orbit 5 16 15 2 5), .rw 14105 (.orbit 5 28 26 4 5) (.orbit 5 26 22 4 5), .rw 14111 (.orbit 4 14 9 1 8) (.orbit 10 866 717 20 5), .rw 14129 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .rw 14153 (.orbit 5 21 16 4 5) (.orbit 5 24 22 5 5), .rw 14159 (.orbit 5 28 27 2 5) (.orbit 5 27 22 4 5), .rw 14177 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 14183 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 14232 4, .b4 14465 0, .b4 14979 0, .b4 15493 0, .b4 16007 0]),
   (72, [.b4 1821 0, .b4 2294 2, .b4 6381 0, .b4 7401 0, .b4 8975 0, .b4 10059 2, .b4 12494 2, .b4 14217 2, .b4 14477 0, .b4 14541 0, .b4 14697 2, .b4 15497 0, .b4 15561 0]),
   (76, [.b4 2871 0, .b4 3239 4, .b4 5349 0, .b4 6966 0, .rw 9020 (.diam 2 12 1 1 2) (.diam 2 2 2 1 2), .rw 9084 (.diam 4 0 6 2 15) (.diam 4 2 1 0 13), .rw 10587 (.diam 3 8 5 1 6) (.diam 3 6 2 1 6), .b4 13017 0, .b4 13272 0, .b4 13509 0]),
   (153, [.b4 2295 0, .b4 13961 0]),
   (225, [.b4 185 0, .b4 191 0, .b4 491 0, .b4 10601 0]),
   (236, [.b4 8861 0, .b4 9161 0, .b4 15420 0]),
   (238, [.b4 2604 0, .rw 9161 (.diam 2 1 0 0 3) (.diam 2 1 0 0 3), .b4 13740 0, .b4 14280 0, .b4 15420 0]),
   (279, [.b4 2295 0, .b4 3379 0, .b4 5546 0, .rw 7586 (.diam 2 11 1 0 3) (.diam 2 4 14 0 3), .b4 10965 0, .b4 15316 4, .rw 16256 (.diam 2 3 11 0 3) (.diam 2 4 2 0 3)]),
   (322, [.rw 510 (.diam 2 3 9 1 2) (.diam 2 4 2 1 2), .b4 1450 0, .b4 2550 0, .b4 3446 0, .b4 3490 0, .b4 5278 4, .b4 5291 0, .rw 7331 (.diam 2 11 2 1 2) (.diam 2 4 4 1 2), .rw 9180 (.diam 2 3 7 0 3) (.diam 2 4 4 1 2), .b4 11550 2, .b4 13961 0, .rw 15465 (.diam 2 4 0 0 3) (.diam 2 0 3 1 2), .b4 15875 0, .b4 16129 0]),
   (352, [.rw 191 (.diam 2 3 1 1 2) (.diam 2 4 2 1 2), .b4 2231 0, .b4 5534 0, .b4 5610 0, .rw 7650 (.diam 2 11 2 1 2) (.diam 2 4 5 1 2), .rw 8861 (.diam 2 11 2 1 2) (.diam 2 4 5 1 2), .b4 14280 0, .b4 16149 0]),
   (356, [.b4 7113 4]),
   (368, [.b4 9995 0, .b4 10898 0, .b4 11686 2, .b4 12507 0, .b4 12509 0, .b4 13853 0]),
   (378, [.b4 10014 0, .b4 13963 0]),
   (512, []),
   (520, [.b4 2360 0, .b4 3982 4, .b4 4265 4, .b4 6799 0, .b4 6994 0, .b4 11662 4, .b4 12319 0, .b4 13007 2, .b4 13099 2, .b4 13343 0, .b4 14055 0]),
   (537, [.b4 348 2, .b4 11913 0, .b4 16033 0]),
   (568, [.b4 1119 0, .b4 5833 0, .b4 6819 2, .b4 7333 2, .b4 10963 0, .b4 11477 0, .b4 11811 2, .b4 12007 0, .b4 13361 2, .b4 15489 2]),
   (575, [.b4 2998 0, .b4 5419 2, .b4 8379 0, .b4 13513 4]),
   (588, [.b4 223 0, .b4 2423 2, .b4 4343 2, .b4 12463 0, .b4 13613 2]),
   (596, []),
   (602, [.b4 2199 0, .b4 2454 0, .b4 5034 0, .b4 12882 0, .b4 12973 0, .b4 15043 0, .b4 15298 0]),
   (606, [.b4 5039 2, .b4 5329 2, .b4 6971 0, .b4 7333 2, .b4 7588 2, .b4 11208 0, .b4 11739 0, .b4 12087 0, .b4 15783 2]),
   (612, [.b4 10429 0, .b4 13996 0]),
   (908, [.b4 2027 0, .b4 2906 0, .b4 2959 0, .b4 3870 0, .b4 5880 0, .b4 6979 2, .b4 9548 0, .rw 10541 (.orbit 7 112 79 1 4) (.orbit 4 14 9 1 8), .b4 12313 2, .b4 13530 0, .rw 15480 (.orbit 4 15 10 1 1) (.orbit 10 930 584 10 15), .b4 15948 0]),
   (911, [.b4 971 2, .rw 10541 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 12536 2, .rw 15480 (.orbit 12 2048 292 111 102) (.orbit 12 2048 292 111 102)]),
   (935, [.b4 2877 0, .b4 6957 0, .b4 11832 0]),
   (1048, [.b4 2255 0, .b4 3279 0, .b4 4821 0, .b4 4841 0, .b4 5841 0]),
   (1071, [.b4 1211 0, .b4 2771 0, .b4 2827 0, .b4 2940 0, .b4 2948 4, .b4 7290 0, .b4 7833 2, .b4 9101 0, .b4 11596 2, .b4 13537 0, .b4 13542 0, .rw 13563 (.diam 2 12 12 1 2) (.diam 2 3 3 1 2), .b4 13706 4, .b4 13740 2, .b4 15300 0, .b4 15385 0]),
   (1076, [.b4 2863 0, .b4 5841 4, .b4 6813 4, .b4 6885 0, .b4 9383 0, .b4 11363 0]),
   (1285, [.b4 2740 2, .b4 7619 4, .b4 8892 0, .b4 10557 0, .b4 10714 0, .b4 13771 0, .b4 16075 0]),
   (1286, [.b4 6430 2, .b4 7853 0, .b4 7981 0, .b4 8045 0]),
   (1288, [.b4 4909 4, .b4 6991 0, .b4 7499 2, .b4 8695 0, .b4 9359 0, .b4 9461 0, .b4 11446 4, .b4 13643 0]),
   (1328, [.b4 8991 0, .b4 15129 0]),
   (1336, [.b4 3254 0, .b4 11169 0, .b4 11696 0, .b4 13537 0, .b4 14758 0]),
   (1338, [.b4 5044 0, .b4 5827 0, .b4 6731 0, .b4 6836 2, .b4 6949 0, .b4 7619 4, .b4 7892 0, .b4 8667 0, .b4 8735 0, .b4 9675 2]),
   (1352, [.b4 587 0, .b4 1459 0, .b4 7085 0]),
   (1408, [.b4 3019 0]),
   (1440, []),
   (1484, [.b4 557 0, .b4 2828 0, .b4 2998 0, .b4 7115 0, .b4 8969 0, .b4 9883 6]),
   (1507, [.b4 9435 2, .b4 9545 2, .b4 11475 2, .b4 13528 0]),
   (1514, [.b4 6158 0, .b4 10556 2]),
   (1568, [.b4 719 0, .b4 7227 0, .b4 14363 2]),
   (1636, [.b4 1831 2, .b4 1885 0, .b4 3761 0, .b4 6331 4, .rw 6333 (.diam 2 7 1 1 2) (.diam 2 7 2 0 3), .b4 11445 2, .b4 12623 0, .rw 14489 (.diam 2 6 10 1 2) (.diam 2 9 4 1 2), .rw 14553 (.diam 2 4 13 0 3) (.diam 2 9 2 0 3)]),
   (1638, [.b4 2731 4, .b4 10828 0, .b4 10899 0, .b4 13748 0, .b4 15515 2]),
   (1644, [.b4 805 0, .b4 2845 2, .b4 6333 0, .b4 10023 4, .b4 11959 0, .rw 12708 (.diam 2 12 1 1 2) (.diam 2 2 2 1 2), .b4 14489 0, .b4 14553 0]),
   (1773, [.b4 158 2, .b4 351 0, .b4 1371 0, .b4 1402 0, .b4 3442 0, .b4 4619 0, .b4 6659 0, .b4 6671 0, .b4 10486 0, .b4 10639 0, .b4 11506 0, .b4 13068 0, .b4 13740 0]),
   (1813, [.b4 1012 0, .b4 5770 2, .b4 6949 0, .b4 9298 0]),
   (1817, [.b4 3376 0, .b4 9157 0, .b4 10582 0]),
   (1834, [.b4 182 4, .b4 3762 0, .b4 7199 0, .b4 12594 0, .b4 14026 0]),
   (1860, [.b4 10613 0, .b4 13707 0]),
   (1872, [.b4 3475 0, .b4 3926 0, .b4 7077 0, .b4 7979 0, .rw 9434 (.diam 2 2 0 0 3) (.diam 2 1 1 1 2), .b4 13699 2, .b4 15962 0]),
   (1887, [.b4 1498 2, .b4 3937 0, .b4 12618 0, .b4 15013 2]),
   (1909, [.b4 421 0, .b4 1782 0, .b4 9987 0, .b4 12487 0, .b4 15562 0])]

/-- Canonical Stage-1 mask certificates for verification page 1. -/
def stage1Page1Data : List (Nat × List SurvEntry) :=
  [(112, [.b4 6836 0, .b4 6900 0, .b4 7096 0, .b4 7718 0, .b4 9611 0, .b4 9675 0, .b4 11141 0, .b4 11651 0, .b4 11715 0, .b4 12574 0, .b4 12638 0, .b4 13258 0]),
   (127, [.b4 2490 4, .rw 3181 (.diam 2 8 4 0 3) (.diam 2 4 3 0 3), .b4 3187 2, .b4 3245 2, .b4 4787 0, .b4 6052 4, .b4 7890 0, .b4 10522 0, .rw 11596 (.diam 2 4 3 0 3) (.diam 2 8 4 0 3), .b4 11660 2, .b4 11745 0, .b4 13132 2, .b4 13202 0]),
   (154, [.b4 1466 0, .b4 7586 0, .b4 9690 0, .b4 15810 0]),
   (161, [.b4 3221 4, .b4 3230 0, .b4 6558 0, .b4 6939 0, .b4 9371 0, .b4 13131 0, .rw 13158 (.diam 3 4 8 0 5) (.diam 3 4 8 0 5)]),
   (162, [.b4 7731 0, .b4 7782 0, .b4 8627 0, .b4 9779 0, .b4 11338 0, .b4 12750 0]),
   (242, [.b4 2859 2, .rw 7691 (.diam 2 4 0 0 3) (.diam 2 4 4 1 2), .b4 13878 0]),
   (243, [.rw 2910 (.diam 2 4 1 0 3) (.diam 2 11 1 0 3), .b4 11475 0]),
   (248, [.rw 827 (.diam 2 4 5 1 2) (.diam 2 0 3 1 2), .b4 6735 0, .b4 10955 0, .b4 15810 0]),
   (266, [.b4 2854 0, .b4 5775 0, .b4 7795 2, .b4 8590 0, .rw 10556 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 10610 2, .b4 11550 0, .b4 12521 0, .b4 13539 0, .rw 15465 (.orbit 10 512 170 17 15) (.orbit 4 15 10 1 1)]),
   (282, [.rw 2295 (.diam 2 11 15 0 3) (.diam 2 4 0 0 3), .b4 3554 0, .rw 5546 (.diam 2 11 3 0 3) (.diam 2 4 12 0 3), .rw 7586 (.diam 2 11 5 0 3) (.diam 2 4 10 0 3), .rw 10965 (.diam 2 11 3 0 3) (.diam 2 4 12 0 3), .b4 12070 0, .rw 16256 (.diam 2 3 2 0 3) (.diam 2 4 6 0 3)]),
   (290, [.rw 3611 (.orbit 5 16 13 4 5) (.orbit 5 27 20 3 5), .rw 6990 (.orbit 5 16 11 4 5) (.orbit 5 29 18 3 5), .b4 7025 0, .b4 13514 4, .b4 15153 2]),
   (306, [.b4 3507 0, .b4 3570 0, .b4 6311 0, .b4 6580 2, .b4 6838 0, .b4 9758 2, .b4 11939 0, .b4 12208 0, .b4 12240 0, .b4 12622 0, .b4 12941 0, .b4 12980 0, .b4 14981 0, .b4 15086 0]),
   (314, [.b4 2486 0, .b4 2996 0, .b4 4317 2, .b4 6262 0, .b4 6357 2, .b4 7395 0, .b4 7905 0, .b4 8606 0, .b4 10646 0, .b4 10698 0, .b4 11156 0, .b4 11249 0, .b4 13515 0, .b4 14025 0, .b4 15555 0, .b4 16050 0, .b4 16065 0, .b4 16112 0]),
   (354, [.b4 191 0, .b4 662 2, .b4 687 0, .b4 2231 0, .b4 3274 0, .b4 3784 0, .b4 5610 0, .b4 7650 0, .b4 8861 0, .rw 9398 (.diam 2 11 0 1 2) (.diam 2 4 7 1 2), .b4 10963 0, .b4 11084 0, .b4 14280 0, .b4 15630 0]),
   (358, [.b4 4317 4]),
   (383, [.rw 10737 (.diam 2 12 1 0 3) (.diam 2 0 14 0 3), .b4 12178 0]),
   (516, []),
   (523, [.b4 905 0, .b4 3676 2, .b4 5024 2, .rw 5034 (.diam 2 15 11 0 3) (.diam 2 0 4 0 3), .b4 5534 0, .b4 5548 4, .b4 5564 0, .b4 5769 2, .b4 8543 2, .b4 9603 2, .b4 10583 2, .b4 10742 2, .b4 10947 0, .b4 10963 0, .b4 10977 2, .b4 11313 2, .b4 11323 0, .b4 11477 0, .b4 13541 2, .b4 15338 2, .b4 15486 2]),
   (541, [.b4 3222 0, .b4 7652 0, .b4 8403 2, .b4 11062 0, .b4 11568 0, .b4 11573 0]),
   (546, [.b4 10937 0, .b4 12378 0, .b4 12747 0]),
   (560, [.b4 7371 0, .b4 7829 0, .b4 10061 2, .b4 10467 2, .b4 10837 0, .b4 10869 2, .b4 10941 0, .b4 11030 0, .b4 13387 0, .b4 14620 2, .b4 16156 0]),
   (601, [.b4 2388 0, .b4 2708 6, .b4 3412 0, .b4 13803 0, .b4 13957 0]),
   (610, [.b4 2963 0, .b4 3862 0, .b4 11859 0, .b4 13419 0]),
   (614, []),
   (635, [.b4 5710 0, .b4 11658 2]),
   (808, [.b4 2831 0, .b4 2887 2, .b4 2895 0, .b4 3254 0, .b4 3915 0, .b4 4789 0, .b4 6686 0, .b4 6949 0, .b4 7770 0, .b4 13731 0]),
   (870, [.rw 4510 (.orbit 5 16 6 5 5) (.orbit 5 16 6 5 5), .b4 9037 0, .b4 10934 4, .rw 11081 (.orbit 5 25 18 3 5) (.orbit 5 25 18 3 5), .b4 11094 4, .rw 12975 (.diam 4 3 6 7 12) (.diam 4 3 6 7 12), .rw 15900 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8)]),
   (914, [.b4 2685 0, .b4 3131 0, .b4 3386 2, .b4 3515 0, .b4 3641 0, .b4 6510 2, .b4 7020 0, .b4 7976 0, .b4 10335 0, .b4 10590 0, .b4 11291 0, .b4 11546 0, .b4 11801 0, .b4 14415 0, .b4 14670 2, .b4 15180 0, .b4 15371 0, .b4 15626 2]),
   (920, [.b4 1789 0, .b4 5869 0, .b4 6124 0, .b4 10323 2]),
   (938, [.b4 686 0, .b4 2527 0, .b4 12570 2]),
   (940, [.b4 2857 0, .b4 3379 2, .b4 7804 0, .b4 7931 0, .b4 8301 2, .b4 12462 0, .b4 15619 2, .b4 15667 0, .b4 16177 0]),
   (1036, [.b4 2207 0, .b4 2255 0, .b4 2489 0, .b4 2717 0, .b4 3275 2, .b4 4335 0, .b4 4845 2, .b4 11291 0, .b4 11801 0, .b4 12999 0, .b4 13587 0, .b4 16099 0]),
   (1040, [.b4 2255 4, .rw 2819 (.orbit 5 27 16 2 5) (.orbit 4 12 11 1 8), .rw 2821 (.orbit 5 25 20 3 5) (.orbit 4 15 8 1 8), .rw 2843 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 2845 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .b4 2861 0, .b4 2901 0, .rw 2915 (.orbit 5 16 13 4 5) (.orbit 5 27 20 3 5), .rw 2917 (.orbit 4 15 12 1 8) (.orbit 4 12 9 1 8), .rw 2939 (.orbit 4 15 10 1 1) (.orbit 4 14 9 1 8), .rw 2941 (.orbit 4 15 12 1 8) (.orbit 4 12 10 1 8), .b4 3044 2, .rw 3203 (.orbit 4 12 11 1 8) (.orbit 4 15 10 1 1), .rw 3205 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1), .rw 3227 (.orbit 4 12 11 1 8) (.orbit 5 16 14 1 5), .rw 3229 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .b4 3251 4, .b4 3275 0, .rw 3299 (.orbit 4 14 9 1 8) (.orbit 4 15 10 1 1), .rw 3301 (.orbit 5 23 16 2 5) (.orbit 4 15 10 1 1), .rw 3323 (.orbit 4 14 9 1 8) (.orbit 5 30 25 2 5), .rw 3325 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .b4 3737 4, .b4 3763 0, .b4 3883 0, .rw 4779 (.orbit 4 12 11 1 8) (.orbit 5 16 14 1 5), .rw 4781 (.orbit 5 28 18 3 5) (.orbit 5 23 16 2 5), .rw 4787 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 4789 (.orbit 4 15 10 1 1) (.orbit 4 14 9 1 8), .b4 4791 4, .rw 4811 (.orbit 4 15 8 1 8) (.orbit 5 29 18 3 5), .rw 4813 (.orbit 7 121 64 1 4) (.orbit 7 100 93 2 4), .rw 4819 (.orbit 4 15 10 1 1) (.orbit 4 15 12 1 8), .rw 4821 (.orbit 4 15 10 1 1) (.orbit 5 23 16 2 5), .rw 5419 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1), .rw 5421 (.orbit 10 512 170 17 15) (.orbit 4 15 10 1 1), .rw 5427 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .rw 5429 (.orbit 9 429 372 2 171) (.orbit 12 3490 2324 3 102), .rw 5451 (.orbit 7 126 72 1 4) (.orbit 4 15 10 1 1), .rw 5453 (.orbit 10 512 170 17 15) (.orbit 4 15 10 1 1), .rw 5459 (.orbit 11 1693 1524 2 17) (.orbit 11 1744 1162 13 17), .rw 5461 (.orbit 5 28 21 4 5) (.orbit 11 1590 1184 8 17), .b4 5547 0, .b4 5587 0, .b4 5937 2, .b4 6097 0, .b4 6956 2, .b4 7211 4, .b4 7889 4, .b4 9172 4, .rw 10923 (.orbit 5 28 21 4 5) (.orbit 5 30 25 2 5), .rw 10925 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 10931 (.orbit 5 20 17 5 5) (.orbit 5 28 22 4 5), .rw 10933 (.orbit 5 16 15 2 5) (.orbit 7 100 91 2 4), .rw 10955 (.orbit 10 785 546 12 15) (.orbit 7 115 72 1 4), .rw 10957 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .rw 10963 (.orbit 7 68 56 1 4) (.orbit 7 115 72 1 4), .rw 10965 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .b4 11084 4, .b4 11180 4, .b4 11185 2, .rw 11315 (.diam 2 15 2 1 2) (.diam 2 0 3 1 2), .b4 11339 0, .rw 11563 (.orbit 5 26 20 4 5) (.orbit 4 14 9 1 8), .rw 11565 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 11571 (.orbit 5 30 17 5 5) (.orbit 11 1668 1377 4 17), .rw 11573 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 11595 (.orbit 7 93 72 2 4) (.orbit 5 29 20 3 5), .rw 11597 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 11603 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 11605 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 12501 2, .rw 12621 (.diam 2 0 2 0 3) (.diam 2 1 2 0 3), .b4 12700 6, .rw 13059 (.orbit 6 57 42 8 1) (.orbit 5 26 20 4 5), .rw 13061 (.orbit 4 14 9 1 8) (.orbit 5 17 8 5 5), .rw 13083 (.orbit 5 16 11 4 5) (.orbit 5 29 18 3 5), .rw 13085 (.orbit 4 14 9 1 8) (.orbit 5 16 13 4 5), .b4 13109 0, .b4 13133 4, .rw 13155 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 13157 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 13179 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 13181 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 13212 4, .b4 13260 0, .rw 13443 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13445 (.orbit 5 27 22 4 5) (.orbit 5 18 8 3 5), .rw 13467 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13469 (.orbit 5 22 17 5 5) (.orbit 5 28 18 3 5), .b4 13483 4, .b4 13523 0, .rw 13539 (.orbit 11 2010 1296 1 17) (.orbit 5 28 27 2 5), .rw 13541 (.orbit 10 898 841 19 5) (.orbit 4 14 9 1 8), .rw 13563 (.orbit 5 25 20 3 5) (.orbit 5 26 17 5 5), .rw 13565 (.orbit 7 125 72 1 4) (.orbit 7 109 64 2 4), .b4 14049 0, .b4 14772 2]),
   (1058, [.b4 4558 0, .b4 4966 2, .b4 5801 0, .b4 7020 0, .b4 7755 0, .b4 7905 0, .b4 8602 0, .b4 8606 0, .b4 9038 0, .b4 10666 0, .b4 10710 0, .b4 11374 0, .b4 11865 0, .b4 11915 0, .b4 11945 0, .b4 12170 0, .rw 12174 (.diam 2 4 6 0 3) (.diam 2 0 7 1 2), .b4 12200 0, .b4 12240 0, .b4 12850 0, .b4 13422 0, .b4 14033 0, .b4 14288 0]),
   (1068, [.b4 5831 0, .b4 6839 2, .rw 7721 (.diam 2 8 4 1 2) (.diam 2 4 11 1 2), .b4 8415 0, .b4 10670 2, .b4 13457 0, .rw 13953 (.diam 3 14 14 2 5) (.diam 3 1 1 2 5), .b4 14838 0]),
   (1096, [.b4 2263 0, .b4 2383 0, .b4 12949 2, .b4 13105 2, .b4 13969 0]),
   (1101, [.b4 2378 4, .b4 2382 0, .b4 2603 0, .b4 2796 0, .b4 3267 0, .b4 3402 0, .b4 4619 0, .b4 4754 0, .b4 5054 0, .b4 5872 0, .b4 7060 0, .b4 7100 0, .b4 7705 4, .b4 7865 4, .b4 8646 2, .b4 9411 0, .b4 9451 0, .b4 10422 0, .b4 10569 0, .b4 10572 0, .b4 11457 0, .b4 11592 0, .b4 13244 0, .b4 13648 0, .b4 13715 0, .b4 13833 0]),
   (1114, [.b4 692 0, .b4 10429 0, .b4 10684 2, .b4 11046 0, .b4 15165 0, .b4 15225 0]),
   (1290, [.b4 3932 0, .b4 6829 0, .b4 9404 0, .b4 15811 0]),
   (1362, [.b4 12129 0, .b4 13550 0, .b4 13926 0]),
   (1370, [.b4 4326 4, .b4 5527 0, .b4 5603 4, .b4 7402 4, .b4 7779 0, .b4 12107 0, .b4 12743 4, .b4 13997 0, .b4 14542 4, .b4 15819 4]),
   (1376, [.rw 2235 (.diam 2 3 2 1 2) (.diam 2 9 11 0 3), .b4 2923 0, .b4 7691 0, .b4 9405 0, .b4 10429 0, .rw 14147 (.diam 2 0 4 0 3) (.diam 2 2 1 0 3), .b4 14771 0]),
   (1378, [.b4 3798 0, .b4 7382 0, .b4 11434 0, .b4 11467 0, .b4 15523 2]),
   (1411, [.b4 3187 0, .b4 7345 0]),
   (1444, []),
   (1508, [.b4 5731 0, .b4 10855 4, .b4 11875 0, .b4 13005 2]),
   (1519, [.rw 1020 (.diam 2 5 3 0 3) (.diam 2 0 4 0 3), .b4 2931 0, .b4 8395 0, .b4 9483 0, .b4 13086 0, .b4 13325 2]),
   (1546, [.b4 982 0, .b4 5162 2, .b4 7859 2, .b4 10951 0, .b4 11206 0, .b4 11446 0, .b4 13268 0, .b4 15298 2]),
   (1570, [.b4 1717 4, .b4 5817 2]),
   (1576, [.b4 9291 2, .b4 12118 2, .b4 16029 2]),
   (1698, [.b4 4814 0, .b4 5454 0, .b4 5964 0, .b4 13036 0, .b4 14094 0]),
   (1732, [.b4 477 0, .b4 890 0, .b4 2861 0, .b4 2901 4, .b4 3314 0, .b4 3373 0, .b4 3413 0, .b4 4173 0, .b4 4273 0, .b4 4303 0, .b4 4789 0, .b4 4813 0, .b4 5199 0, .b4 5709 0, .b4 5809 0, .b4 5839 0, .b4 6925 0, .b4 6981 4, .b4 7055 0, .b4 8671 2, .b4 9077 0, .b4 9181 2, .b4 9405 0, .b4 9461 2, .b4 10423 4, .b4 10441 4, .b4 10933 4, .b4 11959 0, .b4 11977 4, .b4 13101 0, .b4 13141 4, .b4 13613 0, .b4 13653 0, .b4 14027 4, .b4 15922 0]),
   (1754, [.b4 3410 0, .b4 4941 0, .b4 5306 0, .b4 5961 0, .b4 7346 2, .b4 12751 2, .b4 12861 0, .b4 13011 0, .b4 15141 2]),
   (1792, [.rw 10654 (.diam 3 3 3 1 6) (.diam 3 1 1 3 4)]),
   (1818, [.b4 4807 0, .b4 5358 0, .b4 13997 0]),
   (1826, [.b4 8011 0, .b4 9667 0, .b4 10522 0, .rw 11667 (.diam 2 2 0 0 3) (.diam 2 1 2 0 3)]),
   (1854, [.b4 3323 0, .b4 5059 0, .b4 7348 4, .b4 12054 0, .b4 14067 0]),
   (1867, [.b4 12186 2, .b4 12508 2]),
   (1893, [.b4 7715 0, .b4 10083 2, .b4 11418 0, .b4 15584 0])]

/-- Canonical Stage-1 mask certificates for verification page 2. -/
def stage1Page2Data : List (Nat × List SurvEntry) :=
  [(8, [.rw 2411 (.orbit 5 16 10 3 5) (.orbit 4 14 9 1 8), .b4 2591 0, .rw 2651 (.orbit 5 24 23 5 5) (.orbit 5 16 14 1 5), .b4 2655 0, .rw 3615 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .b4 3675 0, .rw 3885 (.orbit 10 792 589 8 5) (.orbit 4 15 8 1 8), .b4 5799 0, .b4 6381 0, .rw 6776 (.orbit 5 30 25 2 5) (.orbit 5 17 8 5 5), .b4 6926 0, .rw 6986 (.orbit 5 25 20 3 5) (.orbit 4 14 9 1 8), .rw 7230 (.orbit 12 4083 3486 32 102) (.orbit 12 2057 608 22 102), .b4 7401 0, .b4 7946 0, .rw 7950 (.orbit 5 30 17 5 5) (.orbit 5 30 17 5 5), .b4 8010 0, .rw 9594 (.diam 2 12 2 0 3) (.diam 2 2 1 0 3), .b4 10059 0, .b4 10556 0, .rw 10616 (.orbit 4 14 9 1 8) (.orbit 5 16 11 4 5), .rw 11081 (.orbit 7 112 79 1 4) (.orbit 5 24 17 5 5), .rw 11535 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 11580 (.orbit 4 15 12 1 8) (.orbit 4 12 9 1 8), .b4 11640 0, .b4 12995 0, .b4 14381 0, .rw 14426 (.orbit 5 28 27 2 5) (.orbit 10 512 508 16 15), .rw 14441 (.orbit 5 28 27 2 5) (.orbit 10 524 400 14 15), .rw 15405 (.orbit 10 512 170 17 15) (.orbit 4 15 10 1 1), .b4 15465 0, .b4 15497 0, .b4 15561 0, .rw 15900 (.orbit 4 15 10 1 1) (.orbit 4 9 6 1 8)]),
   (40, [.b4 757 0, .b4 861 0, .b4 1261 0, .b4 2335 0, .rw 3182 (.orbit 5 28 18 3 5) (.orbit 4 15 10 1 1), .rw 3692 (.orbit 7 123 110 2 4) (.orbit 7 64 18 1 4), .b4 5802 2, .rw 6459 (.orbit 5 16 14 1 5) (.orbit 4 14 9 1 8), .b4 6758 0, .rw 6969 (.orbit 5 28 22 4 5) (.orbit 7 112 79 1 4), .b4 7778 0, .rw 9447 (.orbit 5 16 15 2 5) (.orbit 5 16 15 2 5), .rw 11342 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1), .rw 11852 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .b4 12972 0, .b4 13006 2, .b4 13041 2, .rw 14553 (.orbit 5 16 15 2 5) (.orbit 5 16 15 2 5), .rw 14619 (.orbit 5 25 18 3 5) (.orbit 5 25 16 1 5), .rw 15129 (.orbit 5 25 20 3 5) (.orbit 5 25 16 1 5), .b4 16161 2]),
   (42, [.b4 2366 2, .b4 2795 0, .rw 3182 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 3215 2, .rw 3470 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .b4 3641 0, .rw 3692 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 3705 0, .b4 3896 0, .b4 3960 0, .rw 6459 (.orbit 12 3879 2556 1 102) (.orbit 9 257 108 2 171), .b4 6510 2, .rw 6969 (.orbit 4 15 10 1 1) (.orbit 5 23 16 2 5), .b4 7721 0, .b4 7769 0, .b4 7785 0, .b4 7976 0, .b4 8040 0, .b4 10271 2, .b4 10335 2, .b4 10526 2, .b4 10590 2, .b4 11031 2, .rw 11342 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 11351 0, .b4 11606 0, .b4 11801 0, .rw 11852 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 13202 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13391 (.diam 3 0 0 2 7) (.diam 3 8 4 0 5), .b4 13418 4, .b4 13646 2, .b4 14351 2, .b4 14415 2, .b4 14606 2, .rw 14619 (.orbit 12 4082 3263 23 102) (.orbit 12 2048 436 24 102), .b4 14670 2, .rw 15129 (.orbit 4 15 10 1 1) (.orbit 10 928 749 10 15), .b4 15945 0]),
   (114, [.b4 253 2, .b4 478 2, .b4 508 0, .b4 827 0, .rw 889 (.diam 3 2 0 1 6) (.diam 3 0 1 1 4), .b4 1194 0, .b4 1226 0, .b4 1243 2, .b4 1273 2, .b4 1712 0, .rw 1917 (.diam 4 0 0 6 15) (.diam 4 14 1 0 9), .b4 2533 0, .b4 2711 0, .b4 2724 0, .b4 2929 4, .b4 2966 0, .b4 3030 0, .rw 3234 (.diam 3 2 0 3 4) (.diam 3 4 5 1 4), .b4 3731 0, .b4 3744 0, .b4 3753 4, .b4 3957 4, .b4 3986 0, .b4 4050 0, .b4 4751 0, .b4 4969 4, .b4 5006 0, .b4 5771 0, .b4 5792 0, .b4 5809 4, .b4 5835 2, .b4 5997 4, .b4 6026 0, .b4 6090 0, .b4 6373 2, .b4 6598 0, .b4 6947 0, .rw 7009 (.diam 4 2 0 7 12) (.diam 4 0 7 2 13), .b4 7093 0, .b4 7363 0, .b4 7393 2, .b4 7402 6, .rw 8037 (.diam 4 6 0 6 15) (.diam 4 8 1 0 9), .b4 8113 0, .b4 8327 4, .b4 8398 0, .b4 8636 0, .b4 8638 2, .b4 8700 0, .rw 9019 (.diam 3 4 0 1 6) (.diam 3 8 7 1 6), .b4 9081 0, .b4 9347 0, .b4 9386 0, .b4 9403 2, .b4 9418 0, .b4 9465 2, .b4 9720 0, .b4 10079 0, .b4 10354 0, .rw 10438 (.diam 3 10 6 2 5) (.diam 3 4 1 2 5), .b4 10685 0, .b4 11059 4, .b4 11382 0, .rw 11458 (.diam 2 2 6 0 3) (.diam 2 4 7 1 2), .b4 11968 0, .b4 12394 2, .rw 12767 (.diam 2 10 0 0 3) (.diam 2 4 1 0 3), .b4 13099 4, .b4 13422 2, .rw 13787 (.diam 3 2 0 2 7) (.diam 3 12 7 0 5), .b4 13919 0, .b4 14495 4, .rw 14501 (.diam 2 4 7 0 3) (.diam 2 2 7 0 3), .b4 14525 4, .b4 14758 0, .b4 14807 0, .rw 15139 (.diam 3 0 0 1 6) (.diam 3 2 1 1 4), .b4 15201 0, .b4 15515 0, .b4 15521 0, .b4 15523 2, .b4 15585 2, .b4 15827 0, .b4 16199 0]),
   (164, [.b4 1965 0, .b4 6056 0, .b4 6843 0, .b4 10365 0, .b4 11531 2, .b4 11603 2, .b4 14456 0]),
   (165, [.b4 4856 0, .b4 6056 0, .b4 11531 0, .b4 14381 0, .b4 14456 0, .b4 15656 0]),
   (169, [.b4 4781 0, .b4 9615 0, .b4 11565 0, .b4 13706 0]),
   (252, [.b4 805 0, .rw 7691 (.diam 2 4 1 1 2) (.diam 2 4 1 1 2), .b4 15525 0]),
   (276, [.b4 3175 0, .b4 3685 0, .b4 13149 0, .b4 15040 2]),
   (304, [.b4 2918 0, .b4 3275 0, .rw 3570 (.diam 3 3 2 3 4) (.diam 3 4 12 0 7), .b4 3749 0, .rw 6311 (.diam 3 3 1 0 7) (.diam 3 4 5 0 7), .b4 6374 2, .b4 6642 0, .b4 7113 0, .b4 9667 4, .b4 9869 0, .rw 12240 (.diam 2 3 0 0 3) (.diam 2 12 7 0 3), .b4 12771 0, .rw 12941 (.diam 3 3 5 2 7) (.diam 3 12 10 0 5), .b4 13803 0, .b4 13902 0, .rw 14981 (.diam 2 3 3 0 3) (.diam 2 12 10 0 3)]),
   (310, [.b4 10061 2, .b4 14043 0]),
   (324, [.b4 3379 0, .b4 3895 2, .b4 5818 0, .b4 9113 0, .b4 9501 0]),
   (326, [.b4 2204 2, .b4 3740 0, .b4 3943 0, .b4 5288 2, .b4 11128 0, .b4 11550 0, .b4 12060 0]),
   (362, [.b4 1275 0, .b4 3315 0, .b4 4526 0, .b4 5064 0, .b4 6566 0, .b4 9945 0, .b4 12053 0, .b4 13196 0, .b4 15125 2]),
   (375, [.b4 5809 0]),
   (526, [.b4 1972 0, .b4 2739 0, .b4 2939 0, .b4 2959 2, .b4 5797 0, .b4 7393 0, .b4 7419 2, .b4 7648 0, .b4 7674 4, .b4 8345 4, .b4 8600 4, .b4 8956 0, .b4 9726 0, .b4 10047 0, .b4 11698 2, .b4 11830 0, .b4 12425 0, .b4 14127 0, .b4 15013 2, .b4 15486 2]),
   (532, []),
   (536, [.b4 10997 0, .b4 15234 0]),
   (564, [.b4 475 0, .rw 2455 (.diam 2 5 11 1 2) (.diam 2 3 2 0 3), .b4 2515 0, .b4 5339 0, .b4 6689 0, .b4 10680 4, .b4 13361 0, .b4 13427 2, .rw 13479 (.diam 2 14 10 0 3) (.diam 2 1 5 0 3), .b4 15909 2]),
   (605, [.b4 6979 0, .b4 11189 0, .b4 15142 0]),
   (616, [.b4 8475 2, .b4 8939 2, .b4 13517 2, .b4 15298 2]),
   (618, [.b4 2743 0, .b4 2998 0, .b4 5199 2, .b4 7877 0, .b4 9594 0]),
   (624, []),
   (639, [.b4 3283 2, .b4 13228 2]),
   (794, [.b4 2482 0, .b4 14029 0, .b4 15015 0, .b4 15237 2, .b4 16099 2, .b4 16113 0]),
   (810, [.b4 1679 0, .b4 1743 0, .b4 2025 2, .b4 5880 2, .b4 9675 2, .b4 10122 0, .b4 10588 0, .b4 11036 0, .rw 11625 (.diam 2 10 0 0 3) (.diam 2 3 7 0 3), .b4 13530 2, .b4 13978 0, .b4 14396 2]),
   (874, [.b4 1515 2, .rw 2411 (.orbit 5 16 10 3 5) (.orbit 4 14 9 1 8), .b4 2471 0, .b4 2535 0, .b4 2876 0, .rw 3218 (.diam 3 5 3 0 7) (.diam 3 4 1 1 6), .b4 5306 2, .b4 5370 2, .b4 6326 0, .rw 7230 (.orbit 5 24 22 5 5) (.orbit 10 640 639 13 15), .b4 10185 2, .b4 13976 2, .b4 14040 2]),
   (886, [.rw 5327 (.diam 2 5 10 1 2) (.diam 2 3 1 1 2), .b4 7390 0, .b4 9696 0, .b4 10654 0, .b4 13114 0, .b4 13563 0, .b4 15154 0]),
   (888, [.b4 2981 2, .b4 3045 2, .b4 4065 2, .b4 6836 2, .b4 7856 0, .b4 7920 2, .b4 8591 0, .b4 8655 0, .b4 9157 0, .b4 9675 0, .b4 10631 0, .b4 10695 0, .b4 11715 2, .b4 12182 0, .b4 12446 0, .b4 13466 0, .b4 13530 0, .b4 13873 0, .b4 14029 2, .b4 14049 0, .b4 14486 0, .b4 15506 0, .b4 15570 2, .b4 16069 0]),
   (933, [.b4 2728 0, .b4 3629 0, .b4 9415 0, .b4 9670 0]),
   (968, [.b4 6774 0, .b4 9651 0, .b4 14934 0]),
   (1052, [.b4 2295 0, .b4 2415 2, .b4 2925 0, .b4 3925 0, .b4 4841 2, .b4 5845 0, .b4 11463 0, .b4 12511 0, .b4 15881 4]),
   (1072, [.b4 733 0, .b4 3195 4, .b4 5835 0, .b4 6303 4, .b4 6941 0, .b4 7323 0, .b4 13187 0, .b4 13902 4, .b4 14981 0, .b4 15977 4]),
   (1100, [.b4 2909 2, .b4 5923 0, .b4 9451 0, .b4 12505 2, .b4 13969 2, .b4 14822 0, .b4 15332 0, .b4 16097 2]),
   (1126, [.b4 2534 0, .b4 3044 2, .b4 3526 0, .b4 4036 0, .b4 4315 0, .b4 6462 0, .b4 6972 0, .b4 6974 0, .b4 8628 0, .b4 9937 0, .b4 10459 0, .b4 11192 0, .b4 11716 0, .b4 11718 2, .b4 12228 2, .b4 13340 2]),
   (1127, [.b4 2498 2, .b4 2742 0, .b4 3593 4, .b4 3833 2, .b4 4366 0, .b4 6580 0, .b4 9931 0, .b4 10701 0, .b4 11721 0, .b4 12749 0, .b4 13769 0]),
   (1128, [.rw 1259 (.diam 3 10 1 1 6) (.diam 3 2 2 1 4), .b4 5044 4, .b4 7351 0, .b4 15252 4, .b4 16033 0]),
   (1144, [.b4 6023 2, .b4 7618 2, .b4 8383 0, .b4 12065 2, .b4 13033 0, .b4 14503 0]),
   (1360, [.b4 419 2, .b4 443 4, .b4 5707 0, .b4 16068 0]),
   (1382, [.b4 7502 0, .b4 8012 2, .b4 9277 2]),
   (1410, [.b4 3038 0, .b4 5235 0, .b4 6919 0, .b4 6940 0, .b4 11275 0, .b4 11506 2, .b4 11742 0]),
   (1413, [.b4 15049 0, .b4 16184 0]),
   (1420, [.b4 1942 0, .b4 2607 0, .b4 6774 0, .b4 11112 0, .b4 13643 0]),
   (1516, [.b4 3033 2, .b4 3388 0, .b4 5036 0, .b4 10663 0]),
   (1536, []),
   (1596, [.b4 1709 0, .b4 5311 0]),
   (1611, [.b4 956 0, .b4 6746 0, .b4 7211 0, .b4 7227 0, .b4 7854 0, .b4 9690 4, .b4 11484 4, .b4 15555 0]),
   (1632, [.rw 2859 (.diam 2 6 3 1 2) (.diam 2 9 0 1 2), .b4 5365 4, .b4 9565 0, .b4 13339 0, .b4 13521 0, .b4 15043 2]),
   (1674, [.b4 3146 2, .b4 5595 0, .b4 10669 0]),
   (1712, [.b4 3155 0, .b4 8733 0, .b4 9699 0, .b4 10773 0, .b4 14945 2]),
   (1736, [.b4 861 0, .b4 2801 0, .b4 3315 0, .b4 4751 0, .b4 4941 0, .b4 4977 0, .b4 5834 0, .b4 5961 0, .b4 6933 0, .b4 6962 0, .b4 11061 2, .b4 12081 2, .b4 13611 0, .b4 13961 0]),
   (1762, [.b4 1881 0, .b4 4650 2, .b4 4726 0, .b4 5746 0, .b4 5961 0, .b4 6088 2, .b4 8222 0, .b4 11355 0, .b4 11865 0]),
   (1804, [.b4 2974 0]),
   (1829, [.b4 2300 0, .b4 3053 2, .b4 13458 0]),
   (1830, [.rw 13613 (.diam 2 4 3 0 3) (.diam 2 1 6 1 2), .b4 14540 2, .b4 15063 0, .b4 15560 4]),
   (1868, [.b4 1201 0, .b4 10718 4, .b4 14732 4, .b4 15153 0, .b4 15452 0]),
   (1874, [.b4 5795 2, .b4 9667 0]),
   (1897, [.b4 2989 0, .b4 3252 0, .b4 13259 0, .b4 13642 2]),
   (1907, [.b4 2789 0, .b4 2871 0, .b4 4758 0, .b4 6827 0, .b4 7444 0, .b4 8444 0, .b4 8883 0, .b4 9107 0, .b4 11118 2, .b4 12974 0, .b4 13553 2, .b4 13722 4])]

/-- Canonical Stage-1 mask certificates for verification page 3. -/
def stage1Page3Data : List (Nat × List SurvEntry) :=
  [(34, [.b4 2154 4, .b4 2664 4, .b4 2674 4, .b4 2711 0, .b4 2966 0, .rw 3182 (.orbit 4 15 12 1 8) (.orbit 4 15 10 1 1), .rw 3692 (.orbit 4 15 12 1 8) (.orbit 4 12 9 1 8), .b4 3787 2, .b4 3957 4, .b4 3986 0, .b4 4050 0, .b4 4751 0, .b4 4969 4, .b4 5006 0, .b4 5771 0, .rw 5835 (.diam 2 4 0 0 3) (.diam 2 10 3 0 3), .b4 5843 2, .b4 6026 0, .b4 6096 0, .rw 6459 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 6969 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 7353 (.orbit 4 12 8 1 8) (.orbit 4 13 12 1 8), .rw 8039 (.orbit 10 896 767 8 15) (.orbit 5 16 6 5 5), .rw 8413 (.orbit 5 28 16 1 5) (.orbit 7 110 97 2 4), .b4 8668 4, .b4 9014 4, .b4 9433 4, .rw 9443 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1), .b4 9779 4, .b4 9843 0, .rw 10077 (.orbit 4 15 10 1 1) (.orbit 5 16 10 3 5), .b4 10354 0, .b4 11059 4, .rw 11342 (.orbit 10 866 660 9 5) (.orbit 4 15 10 1 1), .b4 11382 0, .b4 11833 2, .rw 11852 (.orbit 10 844 743 13 15) (.orbit 7 115 68 1 4), .b4 11913 0, .b4 13158 0, .b4 13206 0, .rw 13422 (.diam 2 12 0 1 2) (.diam 2 2 3 1 2), .b4 13923 0, .rw 14619 (.orbit 5 16 15 2 5) (.orbit 5 16 15 2 5), .rw 15129 (.orbit 7 115 100 1 4) (.orbit 10 944 745 11 15), .b4 15137 2]),
   (167, [.b4 765 0, .b4 2391 0, .rw 4856 (.diam 3 1 7 0 7) (.diam 3 1 2 0 5), .rw 10365 (.diam 2 11 7 0 3) (.diam 2 4 4 0 3), .b4 13740 2, .b4 14381 4, .b4 14456 0]),
   (170, [.b4 4650 0, .b4 8415 0, .b4 11565 0, .rw 12506 (.diam 2 1 2 1 2) (.diam 2 14 9 1 2)]),
   (193, [.rw 971 (.diam 2 1 8 0 3) (.diam 2 9 6 0 3), .b4 2741 0, .b4 2901 0, .b4 3243 0, .b4 3411 0, .b4 4787 0, .b4 4939 0, .b4 5301 0, .rw 5340 (.diam 2 6 9 0 3) (.diam 2 1 8 0 3), .b4 5461 0, .b4 7211 0, .b4 9180 0, .b4 10957 4, .b4 11100 0, .b4 11475 0, .rw 11571 (.diam 2 7 8 0 3) (.diam 2 1 7 0 3), .b4 13003 0, .b4 13500 0, .b4 13517 0, .b4 13621 0, .b4 15420 0]),
   (202, [.b4 9656 0, .b4 9660 0, .b4 9690 0, .b4 10136 0, .b4 15420 0, .b4 15810 0]),
   (293, [.b4 1707 0, .rw 10365 (.orbit 7 125 72 1 4) (.orbit 7 109 64 2 4), .b4 13133 0, .rw 15656 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1)]),
   (294, [.b4 765 0, .b4 2805 0, .b4 6056 0, .b4 8415 0, .rw 9390 (.diam 3 2 0 3 4) (.diam 3 0 6 0 7), .rw 10365 (.orbit 4 14 9 1 8) (.orbit 10 786 608 5 15), .b4 10447 0, .b4 11532 4, .b4 13706 0, .rw 15656 (.orbit 5 25 18 3 5) (.orbit 4 15 8 1 8)]),
   (330, [.rw 1466 (.diam 2 3 3 1 2) (.diam 2 4 2 0 3), .b4 1726 0, .b4 3506 0, .b4 4335 0, .rw 6375 (.diam 2 11 9 0 3) (.diam 2 4 6 0 3), .b4 9997 0, .rw 10136 (.diam 2 3 4 0 3) (.diam 2 4 3 0 3), .b4 13005 0, .b4 13518 0, .b4 13766 0, .b4 14556 2]),
   (332, [.b4 3943 0, .b4 5213 0, .b4 14364 2]),
   (336, [.b4 2733 0, .b4 4917 2, .rw 11204 (.diam 2 3 0 1 2) (.diam 2 1 7 1 2), .b4 11467 2, .b4 13651 0, .b4 13786 0, .b4 15826 2]),
   (341, [.b4 8933 0, .b4 11437 0]),
   (351, [.b4 2510 0, .b4 2858 2, .b4 8176 4, .b4 11686 0, .b4 13525 2]),
   (533, []),
   (539, [.b4 2515 0, .b4 5802 0]),
   (550, [.b4 9389 0]),
   (571, [.b4 1779 2, .b4 2736 0, .b4 2773 2, .b4 2836 0, .b4 4504 2, .b4 12007 0, .b4 12246 0, .b4 13738 2, .b4 13775 2, .b4 14049 2, .b4 14154 0]),
   (622, [.b4 4249 0, .b4 11369 2, .b4 13483 0, .b4 14732 0, .b4 15187 0]),
   (627, [.b4 6867 0, .b4 11351 2, .b4 13833 2, .b4 13966 0]),
   (628, [.b4 11379 2, .b4 11381 2, .b4 14917 0]),
   (780, [.b4 589 0, .b4 2906 2, .b4 5835 0, .b4 7695 0, .b4 8666 0, .rw 9068 (.diam 3 5 0 3 4) (.diam 3 5 0 3 4), .b4 9720 0, .b4 11121 0, .rw 11535 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .b4 11580 0, .b4 11625 0, .b4 12951 0, .b4 13455 0, .b4 14396 2, .rw 14426 (.orbit 10 878 708 10 15) (.orbit 10 878 708 10 15), .b4 14441 0]),
   (806, [.b4 2870 0, .b4 3915 0, .rw 6686 (.diam 2 10 10 0 3) (.diam 2 3 5 0 3), .b4 9013 4, .b4 9465 0, .b4 14059 0]),
   (832, [.b4 1451 2, .b4 1515 2, .b4 2471 0, .b4 3955 0, .b4 5370 2, .b4 5547 0, .b4 6326 0, .b4 6390 0, .b4 9997 0, .b4 10121 2, .b4 10185 2, .b4 14040 2]),
   (846, [.b4 4574 0, .b4 5352 2]),
   (873, [.b4 971 0, .rw 2411 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .b4 3158 0, .rw 7230 (.orbit 5 25 18 3 5) (.orbit 12 3984 3375 12 3), .b4 9102 2, .b4 9902 0, .b4 13098 0, .b4 13897 0, .b4 15419 0, .b4 15937 0]),
   (891, [.b4 3728 4, .b4 6800 0, .b4 11056 0, .b4 11926 0, .b4 13162 0, .b4 14509 0, .b4 15550 0]),
   (896, [.b4 671 0, .b4 2366 0, .b4 2876 0, .b4 3960 0, .b4 5806 0, .b4 6090 0, .b4 6686 0, .b4 6699 0, .b4 6742 0, .b4 9675 2, .b4 9677 0, .b4 10271 2, .rw 10541 (.orbit 7 112 79 1 4) (.orbit 4 14 9 1 8), .b4 11355 2, .b4 12977 0, .b4 13387 6, .b4 14351 2, .b4 15435 2, .rw 15480 (.orbit 12 4022 3583 112 102) (.orbit 12 2048 292 111 102), .b4 15945 2]),
   (904, [.b4 555 0, .b4 941 0, .b4 1016 0, .b4 1935 0, .rw 3623 (.diam 3 0 2 1 6) (.diam 3 0 2 1 6), .b4 3885 0, .b4 3922 0, .b4 4826 0, .b4 5074 0, .b4 5849 0, .b4 6731 0, .b4 6776 0, .b4 8681 2, .rw 9311 (.diam 2 9 2 0 3) (.diam 2 6 1 0 3), .b4 9607 2, .b4 9673 0, .b4 9720 0, .b4 10550 0, .b4 10611 0, .b4 11031 2, .b4 11294 0, .rw 11625 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .b4 11806 0, .b4 12461 2, .b4 12491 0, .b4 13041 2, .b4 13500 0, .rw 13901 (.diam 2 6 1 0 3) (.diam 2 9 2 0 3), .rw 14396 (.orbit 4 12 11 1 8) (.orbit 4 12 11 1 8), .b4 15201 0]),
   (975, [.b4 1758 0, .b4 1882 0, .b4 10713 0]),
   (1002, [.b4 2366 0, .b4 2614 2, .b4 2621 0, .rw 2870 (.diam 2 0 3 1 2) (.diam 2 6 11 1 2), .b4 3705 0, .b4 4495 2, .b4 6666 0, .b4 6956 0, .b4 7275 0, .b4 7530 0, .b4 8040 0, .b4 9879 0, .b4 10134 0, .b4 10233 0, .b4 10271 0, .b4 11355 2, .b4 11610 0, .b4 13334 0, .b4 14606 2, .b4 15406 4, .b4 15435 0, .b4 15690 2, .b4 16200 0]),
   (1024, []),
   (1060, [.b4 7395 0, .b4 7905 0, .b4 8040 2, .b4 8989 0]),
   (1087, [.b4 1099 2, .b4 1267 0, .b4 3570 4, .b4 6558 0, .b4 7379 0, .b4 9132 0, .b4 12813 0, .b4 15116 0, .b4 15593 0]),
   (1132, [.b4 223 0, .b4 733 0, .b4 3749 0, .b4 5795 0, .b4 5809 0, .b4 6343 0, .b4 10073 0, .b4 11481 0]),
   (1148, [.b4 151 0, .b4 661 0, .b4 829 0, .b4 5809 2, .b4 7659 0, .b4 13517 0]),
   (1292, [.b4 699 0, .b4 1468 2, .b4 3006 0, .b4 3677 2, .b4 14529 2]),
   (1381, [.b4 3740 2, .rw 8892 (.diam 3 7 12 3 6) (.diam 3 8 1 1 4), .b4 12431 2, .b4 15420 0]),
   (1386, [.b4 2891 2, .b4 7403 0, .b4 14471 2]),
   (1391, [.b4 2459 4, .b4 3740 2, .b4 3804 2, .b4 5962 0, .b4 6506 0, .rw 7724 (.diam 2 8 3 1 2) (.diam 2 7 12 1 2), .b4 7788 0, .b4 7820 0, .b4 7884 0, .b4 8283 0, .b4 10557 0, .b4 10572 0, .b4 12595 0, .b4 12653 0, .b4 12691 0, .b4 16010 2]),
   (1448, [.b4 2471 0, .b4 2534 0, .b4 2639 0, .b4 5535 0, .rw 13722 (.diam 2 1 0 0 3) (.diam 2 14 3 0 3)]),
   (1459, [.b4 1846 0, .b4 2874 0]),
   (1486, [.b4 2908 0, .b4 4794 2, .b4 4828 0, .b4 7070 0, .b4 7835 0, .b4 11578 0, .b4 13238 0, .b4 13553 2, .b4 13758 2, .b4 14003 0]),
   (1498, [.b4 507 0, .b4 2547 0, .b4 4604 0, .b4 7703 0, .b4 12743 0, .b4 13114 0, .b4 13997 0]),
   (1548, [.b4 3753 0, .b4 8849 0, .b4 13075 0, .b4 13547 0]),
   (1641, [.b4 1958 2, .b4 2022 2, .b4 2392 0, .b4 3735 2, .b4 5182 6, .b4 5302 2, .b4 9307 0, .b4 9923 0]),
   (1642, [.b4 434 4, .b4 1070 2, .b4 6762 4, .b4 6926 0, .b4 7634 0, .b4 7859 0, .b4 8339 0, .b4 8594 0, .b4 8598 4, .b4 9230 0, .b4 13646 0, .b4 14475 0, .b4 16019 0]),
   (1664, []),
   (1715, [.b4 4538 0, .b4 4842 0, .b4 5774 0]),
   (1727, [.b4 3058 4, .b4 4253 0, .b4 7953 0, .b4 8990 0, .b4 11563 0]),
   (1728, [.b4 1341 0, .b4 1881 0, .b4 2075 2, .rw 2571 (.orbit 5 16 6 5 5) (.orbit 5 16 6 5 5), .rw 2579 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 2667 (.orbit 4 15 8 1 8) (.orbit 5 18 8 3 5), .rw 2675 (.orbit 4 15 10 1 1) (.orbit 4 12 11 1 8), .rw 2955 (.orbit 5 18 8 3 5) (.orbit 4 15 8 1 8), .rw 2963 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 3051 (.orbit 5 18 8 3 5) (.orbit 5 18 8 3 5), .rw 3059 (.orbit 4 15 10 1 1) (.orbit 4 14 9 1 8), .rw 3083 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .rw 3091 (.orbit 5 16 14 1 5) (.orbit 5 16 14 1 5), .rw 3179 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .rw 3187 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .b4 3251 0, .b4 3388 0, .b4 3411 4, .rw 3467 (.orbit 4 12 11 1 8) (.orbit 4 15 10 1 1), .rw 3475 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 3563 (.orbit 4 14 9 1 8) (.orbit 4 15 10 1 1), .rw 3571 (.orbit 5 30 25 2 5) (.orbit 5 30 25 2 5), .b4 3875 0, .b4 4407 2, .rw 4781 (.orbit 5 28 22 4 5) (.orbit 5 23 16 2 5), .rw 4789 (.orbit 4 15 10 1 1) (.orbit 7 95 72 1 4), .rw 4813 (.orbit 5 18 12 5 5) (.orbit 5 18 12 5 5), .rw 4821 (.orbit 4 15 10 1 1) (.orbit 5 28 21 4 5), .rw 4909 (.orbit 8 194 187 2 8) (.orbit 8 194 187 2 8), .rw 4917 (.orbit 4 15 10 1 1) (.orbit 4 14 9 1 8), .rw 4941 (.orbit 5 23 16 2 5) (.orbit 5 28 22 4 5), .rw 4949 (.orbit 4 15 10 1 1) (.orbit 10 941 772 5 15), .rw 5293 (.orbit 10 941 772 5 15) (.orbit 4 15 10 1 1), .rw 5301 (.orbit 12 2048 292 111 102) (.orbit 12 4022 3583 112 102), .rw 5325 (.orbit 5 28 21 4 5) (.orbit 4 15 10 1 1), .rw 5333 (.orbit 12 2048 292 111 102) (.orbit 12 2048 292 111 102), .rw 5421 (.orbit 4 14 9 1 8) (.orbit 4 15 10 1 1), .rw 5429 (.orbit 5 25 16 1 5) (.orbit 5 25 16 1 5), .rw 5453 (.orbit 7 95 72 1 4) (.orbit 4 15 10 1 1), .rw 5461 (.orbit 12 4022 3583 112 102) (.orbit 12 2048 292 111 102), .b4 6311 4, .b4 8222 0, .b4 8925 2, .rw 10925 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 10933 (.orbit 4 12 10 1 8) (.orbit 4 12 10 1 8), .rw 10957 (.orbit 11 1826 1269 1 17) (.orbit 7 124 67 1 4), .rw 10965 (.orbit 7 123 68 1 4) (.orbit 5 25 20 3 5), .rw 11053 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 11061 (.orbit 5 25 20 3 5) (.orbit 7 123 68 1 4), .rw 11085 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .rw 11093 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 11437 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 11445 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 11469 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 11477 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 11565 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 11573 (.orbit 7 124 67 1 4) (.orbit 11 1826 1269 1 17), .rw 11597 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 11605 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .b4 12081 2, .b4 12508 0, .b4 12595 2, .rw 12811 (.orbit 5 29 20 3 5) (.orbit 5 29 18 3 5), .rw 12819 (.orbit 11 2036 1547 2 17) (.orbit 5 28 27 2 5), .rw 12907 (.orbit 4 10 9 1 8) (.orbit 4 12 10 1 8), .rw 12915 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .b4 13011 0, .b4 13107 0, .rw 13195 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13203 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13291 (.orbit 5 28 27 2 5) (.orbit 5 27 22 4 5), .b4 13292 2, .rw 13299 (.orbit 5 28 27 2 5) (.orbit 11 2036 1547 2 17), .rw 13323 (.orbit 5 25 18 3 5) (.orbit 7 118 72 2 4), .rw 13331 (.orbit 5 27 22 4 5) (.orbit 5 28 27 2 5), .rw 13419 (.orbit 5 16 15 2 5) (.orbit 5 16 15 2 5), .rw 13427 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .b4 13515 0, .b4 13611 0, .rw 13707 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13715 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 13803 (.orbit 7 118 72 2 4) (.orbit 5 25 18 3 5), .rw 13811 (.orbit 5 29 18 3 5) (.orbit 5 29 20 3 5)]),
   (1772, [.b4 1707 2, .b4 7132 0, .b4 8415 0, .b4 8911 0, .b4 8925 2, .b4 10965 2, .b4 11047 2, .b4 12333 0, .b4 13646 0]),
   (1811, [.b4 12058 0, .b4 13518 0]),
   (1822, [.b4 11482 2]),
   (1824, [.b4 299 0, .b4 2363 0, .b4 3038 0, .b4 10481 0, .b4 10652 4, .b4 13923 2]),
   (1837, [.b4 2238 0, .b4 2493 0, .b4 2924 0, .b4 3513 0]),
   (1839, [.b4 301 0, .b4 2300 0, .b4 6268 4, .b4 6302 0, .b4 6380 4, .b4 7330 0, .b4 7400 4, .b4 7755 0, .b4 7946 0, .b4 8421 0, .b4 12178 0, .b4 14099 0, .b4 15561 0, .b4 15948 0]),
   (1840, [.b4 499 0, .b4 3930 0, .b4 8679 2]),
   (1871, [.b4 6236 0, .b4 6876 4, .b4 7361 0, .b4 9566 0, .b4 15852 0]),
   (1878, [.b4 4788 4, .b4 4807 0]),
   (1904, [.b4 4043 2, .rw 5029 (.diam 4 2 12 1 10) (.diam 4 0 3 4 15), .b4 7958 4, .rw 8662 (.diam 3 3 2 2 5) (.diam 3 1 1 3 4)])]

/-- Canonical Stage-1 mask certificates for verification page 4. -/
def stage1Page4Data : List (Nat × List SurvEntry) :=
  [(24, [.b4 745 0, .b4 916 2, .b4 2591 0, .b4 2655 0, .b4 2846 0, .b4 2997 2, .b4 3302 0, .b4 3314 0, .b4 3675 0, .b4 3812 0, .b4 3930 0, .b4 4317 0, .rw 4346 (.diam 2 6 0 0 3) (.diam 2 8 6 0 3), .b4 5354 0, .b4 5566 2, .b4 6357 0, .rw 6386 (.diam 2 6 0 0 3) (.diam 2 8 7 0 3), .rw 6579 (.diam 3 2 2 0 7) (.diam 3 12 5 0 7), .b4 6671 0, .b4 6735 0, .b4 6926 0, .rw 7089 (.diam 2 2 1 1 2) (.diam 2 12 5 1 2), .b4 7251 0, .b4 7351 2, .b4 7606 2, .b4 7691 0, .b4 7755 0, .b4 7946 0, .b4 8010 0, .b4 8073 0, .b4 8905 0, .b4 9160 0, .b4 9422 0, .rw 9899 (.diam 2 12 1 0 3) (.diam 2 2 6 0 3), .b4 10125 0, .b4 10921 0, .b4 11121 0, .b4 11157 2, .b4 11196 2, .b4 11462 0, .b4 11474 0, .b4 11972 0, .b4 12216 2, .b4 12587 2, .rw 12699 (.diam 4 2 7 5 8) (.diam 4 12 0 5 8), .b4 13197 0, .b4 13471 0, .b4 13514 2, .rw 14739 (.diam 2 2 1 0 3) (.diam 2 12 6 0 3), .b4 14793 0, .rw 15249 (.diam 2 2 2 1 2) (.diam 2 12 0 1 2), .b4 15766 0, .b4 16241 0]),
   (108, [.b4 1881 0, .b4 2335 0, .b4 2901 2, .b4 3033 0, .b4 3127 0, .b4 3645 0, .b4 5065 0, .b4 5857 4, .b4 8911 0, .b4 11971 0, .b4 12990 0, .b4 13101 2, .b4 13542 0, .b4 15630 0, .b4 16161 2]),
   (136, [.rw 1965 (.diam 2 14 1 0 3) (.diam 2 1 10 0 3), .b4 2025 0, .b4 2463 2, .b4 4335 0, .b4 4790 2, .b4 5835 0, .b4 5865 0, .b4 5961 0, .b4 9675 0, .b4 11343 2, .b4 12657 0, .b4 12751 0, .b4 12947 0, .b4 13470 2, .b4 13839 2, .b4 14456 0, .b4 15465 0]),
   (171, [.b4 4781 0, .b4 8415 0, .b4 9615 0, .b4 11565 0]),
   (203, [.b4 986 2, .b4 1946 0, .b4 10136 0, .b4 14940 2, .b4 15420 0, .b4 15810 0]),
   (256, [.b4 1627 0, .b4 2867 0, .b4 4789 0, .b4 6795 0, .rw 7347 (.diam 2 14 7 1 2) (.diam 2 1 8 1 2), .b4 8619 2, .b4 11595 0, .rw 11640 (.orbit 5 28 22 4 5) (.orbit 5 21 16 4 5), .b4 13902 2, .b4 13926 2, .rw 14381 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 15894 0]),
   (269, [.b4 847 0, .b4 1771 0, .b4 1950 0, .b4 3005 0, .b4 3900 0, .rw 3930 (.orbit 7 68 56 1 4) (.orbit 7 115 68 1 4), .b4 5303 0, .b4 5527 0, .b4 5624 0, .b4 5775 0, .rw 6671 (.orbit 4 14 9 1 8) (.orbit 5 31 24 5 5), .b4 11881 0, .b4 15375 0]),
   (277, [.b4 2295 0, .b4 5546 0, .b4 7586 0, .b4 10965 0, .b4 11217 0, .b4 13064 0, .b4 16256 0]),
   (298, [.rw 2655 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .b4 2925 2, .rw 7946 (.orbit 10 847 660 7 5) (.orbit 4 14 9 1 8), .b4 15630 0]),
   (319, [.b4 3570 0, .b4 6311 0, .b4 6356 0, .b4 8565 0, .b4 9003 0, .b4 12240 0, .b4 12941 0, .b4 14517 2, .b4 14981 0, .b4 15284 2]),
   (334, [.b4 12117 0, .b4 13000 2, .b4 15171 0]),
   (349, [.b4 812 2, .b4 2898 0, .b4 6052 2, .b4 9610 0, .b4 10459 0, .b4 10977 2, .b4 13522 0]),
   (364, [.b4 4173 2, .b4 7227 0]),
   (373, [.b4 3747 0, .b4 3749 4, .b4 12762 0, .b4 12773 2, .b4 13516 2]),
   (527, [.b4 414 0, .b4 803 2, .b4 1243 0, .b4 3034 0, .b4 3253 0, .b4 8379 0, .b4 8665 0, .b4 9437 0, .b4 10813 0, .b4 12738 2, .b4 13258 0, .b4 14539 0, .b4 15778 0, .b4 16097 0]),
   (543, [.b4 1852 0, .b4 5932 0]),
   (548, []),
   (631, [.b4 2378 0, .b4 11192 4, .b4 12879 0]),
   (632, [.b4 2355 0, .b4 3253 2, .b4 15043 0, .b4 15553 2]),
   (768, [.b4 2025 2, .rw 3885 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 3915 0, .b4 3926 0, .b4 5579 0, .b4 5790 2, .b4 5880 2, .b4 6686 2, .rw 6776 (.orbit 5 28 22 4 5) (.orbit 5 21 16 4 5), .b4 9675 2, .b4 12469 0, .b4 12494 0, .b4 12499 0, .b4 13342 2, .b4 13500 0, .b4 13530 2, .b4 15390 2, .b4 15406 2]),
   (786, [.b4 2471 0, .b4 3555 2, .b4 5306 2, .b4 6326 0, .b4 7410 2, .b4 11141 0, .b4 12225 2, .b4 13034 0, .b4 14996 0, .b4 15074 0, .b4 16080 2]),
   (787, [.b4 2471 0, .b4 5306 2, .b4 6326 0, .b4 11141 0, .b4 14996 0]),
   (812, [.b4 2025 2, .b4 5880 2, .b4 9675 2, .b4 11065 2, .b4 13530 2, .b4 13537 0]),
   (844, [.b4 11121 0]),
   (884, [.b4 865 0, .rw 2485 (.diam 2 4 1 1 2) (.diam 2 4 1 1 2), .b4 3723 0, .b4 3725 0, .b4 3871 0, .b4 4013 0, .b4 5707 0, .rw 5771 (.diam 2 4 1 1 2) (.diam 2 4 1 1 2), .b4 5773 2, .rw 6791 (.diam 3 3 5 0 7) (.diam 3 3 5 0 7), .b4 7079 0, .b4 7327 0, .b4 7405 0, .b4 7875 2, .b4 9057 0, .b4 10676 0, .b4 10681 0, .b4 11760 2, .b4 12513 4, .b4 14923 0, .b4 15519 0, .b4 15597 4]),
   (930, [.b4 3190 2, .b4 3829 0, .b4 4840 0, .b4 10719 0, .b4 11343 2, .b4 11351 0, .b4 11598 0]),
   (936, [.b4 3167 0, .b4 6510 0, .b4 7020 0, .b4 7976 0, .b4 10335 2, .b4 11291 2, .b4 11795 0, .b4 11801 2, .b4 14415 2, .b4 15371 2]),
   (998, [.b4 7964 0, .b4 8041 0, .b4 10549 0]),
   (1034, [.b4 12981 2, .b4 13236 2]),
   (1063, [.b4 2621 0, .b4 2996 0, .b4 12064 4, .b4 12200 0]),
   (1074, [.b4 1718 0, .b4 3611 0, .b4 4526 0, .b4 5044 4, .b4 5746 0, .b4 5803 0, .b4 5809 4, .b4 5833 0, .b4 6056 0, .b4 6064 4, .b4 7721 0, .b4 11083 0, .b4 11188 0, .b4 11233 0, .b4 11945 4, .b4 11985 0, .b4 12137 0, .b4 12200 4, .b4 12208 0, .b4 12758 0, .b4 13834 0]),
   (1084, [.b4 5310 0, .b4 5841 0, .b4 6311 0, .b4 6813 2, .b4 6974 0, .b4 7833 2, .b4 7849 4, .b4 9013 0, .b4 10577 0, .b4 11070 0, .b4 11865 0, .b4 11937 0]),
   (1088, []),
   (1103, [.b4 803 0, .b4 2948 4, .b4 3753 2, .b4 6908 4, .b4 7160 0, .b4 11212 2, .rw 13563 (.diam 3 10 12 2 5) (.diam 3 0 3 3 4), .b4 15148 0, .b4 15778 4]),
   (1151, [.b4 406 0, .b4 916 0, .b4 1179 0, .b4 6092 0, .b4 10419 0, .b4 13738 0, .b4 13748 2, .b4 15332 0]),
   (1280, [.b4 1867 2, .b4 2419 0, .b4 12659 0, .b4 12745 0, .b4 13105 0, .b4 14517 0]),
   (1295, [.b4 2475 0, .b4 7499 6, .b4 11413 0, .b4 12204 0, .b4 12559 0]),
   (1388, [.b4 9311 0, .b4 12443 0, .b4 12499 0, .b4 13901 0]),
   (1389, [.b4 3804 2, .b4 7752 0, .b4 10549 2]),
   (1465, [.b4 4655 0, .b4 4910 0]),
   (1510, [.b4 956 0, .b4 2364 2, .b4 2860 0, .b4 9449 0, .b4 9530 0, .b4 10550 0, .b4 13005 0, .b4 13100 2, .b4 13644 0, .b4 15433 0]),
   (1515, [.b4 1466 0, .b4 2931 0, .b4 3004 0, .b4 3506 0, .b4 4297 0, .b4 5746 0, .b4 14026 0]),
   (1544, [.b4 1717 4, .b4 4843 0, .b4 7887 0, .b4 14479 0, .b4 15260 2]),
   (1551, [.b4 2988 0, .b4 7292 0, .b4 8120 0, .b4 15812 0]),
   (1604, [.rw 817 (.orbit 4 15 10 1 1) (.orbit 5 16 14 1 5), .rw 823 (.orbit 4 15 12 1 8) (.orbit 4 12 10 1 8), .rw 841 (.orbit 5 25 20 3 5) (.orbit 5 25 20 3 5), .rw 847 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 1201 (.orbit 4 12 11 1 8) (.orbit 4 12 11 1 8), .rw 1207 (.orbit 5 30 16 2 5) (.orbit 4 14 9 1 8), .rw 1225 (.orbit 5 16 14 1 5) (.orbit 4 15 10 1 1), .rw 1231 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .rw 2731 (.orbit 4 12 11 1 8) (.orbit 5 30 25 2 5), .rw 2733 (.orbit 7 100 93 2 4) (.orbit 7 100 93 2 4), .rw 2771 (.orbit 4 15 10 1 1) (.orbit 4 15 12 1 8), .rw 2773 (.orbit 4 15 10 1 1) (.orbit 11 1964 1541 1 17), .b4 2996 4, .b4 3251 0, .rw 3371 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1), .rw 3373 (.orbit 11 1964 1541 1 17) (.orbit 4 15 10 1 1), .rw 3411 (.orbit 8 194 152 2 40) (.orbit 5 28 21 4 5), .rw 3413 (.orbit 6 56 42 7 1) (.orbit 6 56 42 7 1), .rw 4779 (.orbit 6 60 42 8 1) (.orbit 6 60 42 8 1), .rw 4781 (.orbit 5 30 25 2 5) (.orbit 4 12 11 1 8), .rw 4819 (.orbit 4 15 10 1 1) (.orbit 5 21 16 4 5), .rw 4821 (.orbit 4 15 10 1 1) (.orbit 4 9 6 1 8), .b4 5301 4, .b4 5365 4, .rw 5419 (.orbit 5 21 16 4 5) (.orbit 4 15 10 1 1), .rw 5421 (.orbit 4 15 12 1 8) (.orbit 4 15 10 1 1), .rw 5459 (.orbit 4 12 11 1 8) (.orbit 4 12 11 1 8), .rw 5461 (.orbit 5 28 21 4 5) (.orbit 8 194 152 2 40), .b4 5811 0, .rw 6961 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 6967 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 6985 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 6991 (.orbit 5 18 8 3 5) (.orbit 5 18 8 3 5), .rw 7345 (.orbit 4 14 9 1 8) (.orbit 5 30 16 2 5), .rw 7351 (.orbit 7 112 109 2 4) (.orbit 7 112 109 2 4), .rw 7369 (.orbit 4 12 10 1 8) (.orbit 4 15 12 1 8), .rw 7375 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .b4 7847 0, .rw 9009 (.orbit 5 28 18 3 5) (.orbit 5 22 17 5 5), .rw 9015 (.orbit 4 12 10 1 8) (.orbit 4 12 10 1 8), .rw 9033 (.orbit 11 1872 1163 4 17) (.orbit 5 25 20 3 5), .rw 9039 (.orbit 4 8 6 1 8) (.orbit 5 27 22 4 5), .rw 9393 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 9399 (.orbit 5 27 22 4 5) (.orbit 4 8 6 1 8), .rw 9417 (.orbit 10 904 829 13 5) (.orbit 5 16 6 5 5), .rw 9423 (.orbit 5 16 15 2 5) (.orbit 5 16 15 2 5), .b4 10588 0, .rw 10923 (.orbit 5 28 21 4 5) (.orbit 5 30 25 2 5), .rw 10925 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 10963 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 10965 (.orbit 7 115 64 1 4) (.orbit 5 18 12 5 5), .b4 11061 4, .b4 11084 0, .b4 11100 0, .b4 11405 0, .b4 11469 0, .rw 11563 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 11565 (.orbit 4 14 9 1 8) (.orbit 5 21 16 4 5), .rw 11603 (.orbit 5 30 25 2 5) (.orbit 5 28 21 4 5), .rw 11605 (.orbit 5 24 19 5 5) (.orbit 6 42 33 10 1), .rw 12971 (.orbit 6 42 33 10 1) (.orbit 5 24 19 5 5), .rw 12973 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 13011 (.orbit 5 18 12 5 5) (.orbit 7 115 64 1 4), .rw 13013 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .b4 13107 4, .b4 13260 4, .b4 13515 0, .rw 13611 (.orbit 5 21 16 4 5) (.orbit 4 14 9 1 8), .rw 13613 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 13651 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .rw 13653 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 14750 2, .rw 15153 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 15159 (.orbit 5 22 17 5 5) (.orbit 5 28 18 3 5), .rw 15177 (.orbit 5 27 16 2 5) (.orbit 5 24 22 5 5), .rw 15183 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .rw 15537 (.orbit 5 24 22 5 5) (.orbit 5 27 16 2 5), .b4 15542 0, .rw 15543 (.orbit 5 25 20 3 5) (.orbit 11 1872 1163 4 17), .rw 15561 (.orbit 4 15 12 1 8) (.orbit 4 15 12 1 8), .rw 15567 (.orbit 5 16 6 5 5) (.orbit 10 904 829 13 5)]),
   (1643, [.b4 1721 0, .b4 2607 6, .b4 2990 2, .b4 3756 0, .b4 3820 0, .b4 5050 0, .b4 11146 2, .b4 13492 2]),
   (1669, []),
   (1749, [.b4 2763 4, .b4 2771 4, .b4 2859 0, .b4 2867 0, .b4 3275 4, .rw 3283 (.diam 2 3 8 0 3) (.diam 2 12 7 0 3), .b4 3371 0, .rw 3379 (.diam 2 2 7 0 3) (.diam 2 13 8 0 3), .rw 4813 (.diam 2 12 7 0 3) (.diam 2 3 8 0 3), .b4 4821 4, .rw 4909 (.diam 2 13 8 0 3) (.diam 2 2 7 0 3), .b4 4917 0, .b4 5325 4, .b4 5333 4, .b4 5421 0, .b4 5429 0, .b4 10059 0, .b4 11079 0, .b4 11085 4, .b4 11093 0, .b4 11597 4, .b4 11605 0, .b4 13131 0, .b4 13139 0, .b4 13643 0, .b4 13651 0]),
   (1753, [.b4 2206 0, .b4 6286 0, .b4 11079 0]),
   (1765, [.b4 2933 0, .b4 7363 2, .b4 9371 0, .b4 9499 0, .b4 11355 0]),
   (1814, [.b4 4003 2, .rw 8662 (.diam 3 3 0 2 5) (.diam 3 1 2 0 7)]),
   (1833, [.b4 7311 0, .b4 9038 0, .b4 10460 0, .b4 11358 0, .b4 11736 0, .b4 15055 0]),
   (1846, [.b4 2931 0, .b4 7011 0, .b4 15579 0]),
   (1848, [.b4 2959 0]),
   (1851, [.b4 1703 0, .b4 3638 0, .b4 3824 0, .b4 5793 2, .b4 7843 0, .b4 11379 0, .b4 11511 0, .b4 12687 2, .b4 13583 0]),
   (1855, [.b4 2635 2, .b4 2938 0, .b4 3627 0, .b4 13490 0]),
   (1881, [.b4 6857 0, .b4 9654 0, .b4 9680 0, .b4 11573 4, .b4 14863 2]),
   (1900, [.b4 2877 0, .b4 12508 2]),
   (1912, [.b4 2789 0, .b4 4711 0, .b4 5731 0, .b4 13722 0])]

/-- Canonical Stage-1 mask certificates for verification page 5. -/
def stage1Page5Data : List (Nat × List SurvEntry) :=
  [(64, [.b4 1451 0, .b4 1515 0, .b4 2733 0, .b4 2861 0, .b4 2869 4, .b4 2933 4, .b4 3243 4, .b4 3371 0, .b4 3379 0, .b4 3443 0, .b4 4789 0, .b4 4853 0, .b4 4909 4, .b4 4917 0, .b4 5299 4, .b4 5363 4, .b4 5419 0, .b4 5427 0, .b4 6454 0, .b4 6518 0, .b4 7219 0, .b4 7283 0, .b4 7345 0, .b4 7346 0, .b4 7409 0, .b4 7410 0, .b4 9101 0, .b4 9165 0, .b4 9611 0, .b4 9675 0, .b4 10893 0, .b4 10957 0, .b4 11021 0, .b4 11029 4, .b4 11085 0, .b4 11093 4, .b4 11403 4, .b4 11467 4, .b4 11531 0, .b4 11539 0, .b4 11595 0, .b4 11603 0, .b4 13013 0, .b4 13069 4, .b4 13133 4, .b4 13141 0, .b4 13523 4, .b4 13579 0, .b4 13643 0, .b4 13651 0, .b4 15089 0, .b4 15110 0, .b4 15174 0, .b4 15443 0]),
   (110, [.b4 2366 0, .b4 2621 0, .b4 2685 0, .b4 2876 0, .b4 2940 0, .rw 3038 (.diam 4 12 0 4 11) (.diam 4 0 3 4 11), .b4 3128 2, .b4 3131 2, .b4 3192 2, .b4 3195 2, .b4 3641 2, .b4 3705 2, .b4 3803 2, .b4 3896 2, .b4 3899 4, .b4 3960 2, .b4 3963 4, .b4 4058 0, .b4 5275 0, .b4 5339 2, .b4 5530 0, .b4 5594 2, .b4 5789 0, .b4 6044 0, .b4 6510 0, .b4 6701 0, .b4 6765 0, .b4 6956 0, .b4 7020 0, .b4 7211 0, .b4 7275 0, .b4 7721 2, .b4 7785 2, .b4 7976 2, .b4 8040 2, .b4 9135 0, .rw 10219 (.diam 2 2 4 1 2) (.diam 2 12 1 1 2), .b4 10271 0, .b4 10335 0, .b4 10441 0, .b4 10526 0, .b4 10590 0, .b4 10696 2, .b4 11036 0, .b4 11057 0, .b4 11100 0, .b4 11175 0, .b4 11291 0, .b4 11355 0, .b4 11546 0, .b4 11610 0, .b4 11801 0, .rw 12081 (.diam 4 0 5 5 14) (.diam 4 12 2 1 10), .b4 12195 0, .b4 12259 2, .b4 12772 2, .b4 13161 2, .b4 13417 2, .rw 13537 (.diam 4 12 0 2 13) (.diam 4 0 3 2 13), .rw 13672 (.diam 3 12 4 1 6) (.diam 3 0 3 1 6), .b4 13676 0, .b4 13792 0, .b4 13796 0, .b4 14351 0, .b4 14415 0, .b4 14606 0, .b4 14670 0, .b4 15116 0, .b4 15180 0, .b4 15190 0, .b4 15371 2, .b4 15435 2, .b4 15626 2, .b4 15690 2, .b4 15945 0]),
   (205, [.b4 510 0, .b4 2415 0, .b4 10601 0, .b4 12657 0]),
   (258, [.rw 3254 (.diam 2 15 0 1 2) (.diam 2 0 7 1 2), .b4 3727 0, .b4 6558 0, .b4 7000 0, .b4 7699 0, .b4 8686 0, .b4 9443 2, .b4 9827 2, .rw 11640 (.orbit 4 14 9 1 8) (.orbit 5 28 21 4 5), .b4 12476 0, .b4 13257 0, .rw 14381 (.orbit 10 512 170 17 15) (.orbit 4 15 10 1 1)]),
   (262, [.rw 446 (.diam 2 3 3 1 2) (.diam 2 12 8 1 2), .rw 956 (.diam 2 11 7 0 3) (.diam 2 4 8 0 3), .b4 969 0, .b4 2486 0, .rw 2846 (.orbit 5 24 23 5 5) (.orbit 5 16 14 1 5), .b4 2861 0, .b4 2907 0, .b4 4252 0, .b4 5336 0, .b4 5355 0, .b4 5865 0, .b4 6072 2, .rw 7395 (.diam 3 3 3 0 5) (.diam 3 4 8 0 5), .rw 7755 (.orbit 7 123 72 1 4) (.orbit 4 15 10 1 1), .rw 7905 (.diam 2 11 0 0 3) (.diam 2 4 7 0 3), .b4 7921 0, .rw 8606 (.diam 2 11 3 0 3) (.diam 2 4 12 0 3), .rw 9116 (.diam 3 11 0 1 4) (.diam 3 4 8 0 5), .b4 10585 0, .b4 11437 0, .b4 11595 0, .b4 11640 0, .b4 12487 0, .b4 13391 0, .b4 13515 0, .b4 14025 0, .rw 15555 (.diam 2 11 0 0 3) (.diam 2 4 7 0 3)]),
   (264, [.b4 563 2, .b4 2958 0, .b4 2989 0, .b4 5279 0, .b4 5775 0, .b4 7215 0, .b4 7371 2, .b4 8346 2, .b4 9646 0, .rw 10556 (.orbit 12 3374 2996 14 102) (.orbit 12 2605 2372 3 102), .b4 11550 0, .b4 13513 0, .b4 13899 0, .rw 15465 (.orbit 4 14 9 1 8) (.orbit 5 16 15 2 5), .b4 15562 2]),
   (271, [.b4 2131 0, .b4 2389 0, .b4 3390 2, .rw 3930 (.orbit 4 15 10 1 1) (.orbit 4 15 12 1 8), .b4 4058 0, .b4 4247 0, .b4 4825 2, .b4 4907 2, .b4 5021 0, .rw 6671 (.orbit 5 28 22 4 5) (.orbit 5 28 27 2 5), .b4 6947 0, .b4 13492 4, .b4 15375 0]),
   (280, [.b4 2295 0, .b4 3235 0, .b4 3686 2, .b4 5546 0, .b4 7586 0, .b4 10965 0, .b4 13849 0, .b4 16256 0]),
   (303, [.b4 2873 0, .b4 4595 0, .rw 11321 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .b4 11805 2, .rw 14700 (.orbit 7 64 62 1 4) (.orbit 4 12 11 1 8), .b4 15466 0]),
   (320, [.b4 510 0, .b4 1997 0, .b4 2550 0, .b4 5291 0, .b4 5294 2, .b4 7331 0, .b4 9180 0, .b4 11093 4, .b4 13961 0, .b4 14387 0]),
   (338, [.b4 4789 0, .b4 10670 0, .b4 14585 0]),
   (370, [.b4 9602 0, .b4 11474 4]),
   (376, [.b4 827 0, .b4 2987 0, .b4 3513 0, .rw 7781 (.diam 2 11 1 0 3) (.diam 2 4 10 0 3), .b4 12513 2, .b4 12943 0, .b4 15009 0]),
   (524, [.b4 2998 0, .b4 5453 2, .b4 6934 0, .b4 9566 0, .b4 15467 0]),
   (544, [.b4 4814 0, .b4 4837 0]),
   (552, [.b4 5199 0, .b4 8543 0, .b4 14637 0, .b4 15073 2]),
   (558, []),
   (636, [.b4 1629 0, .b4 1955 0, .b4 3447 0, .b4 5548 2, .b4 7588 2, .b4 10835 0, .b4 15710 2, .b4 16003 2]),
   (770, [.b4 2876 0, .rw 3885 (.orbit 4 15 12 1 8) (.orbit 4 15 10 1 1), .b4 4280 0, .b4 5263 0, .b4 5814 0, .b4 6701 0, .b4 6731 2, .rw 6776 (.orbit 6 57 42 8 1) (.orbit 5 24 19 5 5), .b4 10541 2, .b4 10616 0, .b4 11506 2, .b4 11561 0, .b4 11625 0, .b4 11641 0, .b4 11958 0, .b4 12598 2, .b4 12954 0, .b4 13583 0, .b4 13594 2, .b4 13658 2, .b4 14110 0, .b4 14396 2, .b4 14680 0, .b4 15480 0]),
   (778, [.rw 3885 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 6731 2, .rw 6776 (.orbit 6 56 42 7 1) (.orbit 6 56 42 7 1), .b4 10616 0]),
   (782, [.b4 2831 0, .b4 3851 0, .b4 3915 0, .b4 3944 0, .b4 4862 2, .b4 5882 2, .b4 6507 0, .b4 6686 2, .b4 7770 2, .b4 7943 2, .b4 8666 0, .rw 11535 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .b4 13455 0, .b4 13596 0, .rw 14005 (.diam 2 3 9 0 3) (.diam 2 6 2 1 2), .b4 14066 2, .rw 14426 (.orbit 5 28 27 2 5) (.orbit 5 28 22 4 5)]),
   (802, [.b4 182 2, .b4 9579 0, .b4 11491 2]),
   (814, [.b4 2366 0, .b4 2621 0, .b4 3705 0, .b4 6934 0, .b4 6956 0, .b4 8040 0]),
   (836, [.b4 6089 0, .b4 7606 0, .b4 8905 0, .b4 9662 2, .b4 13803 0]),
   (845, [.b4 286 4, .b4 395 0, .b4 926 2, .b4 1482 0, .b4 1487 0, .b4 2366 0, .b4 2831 0, .b4 5339 2, .rw 5576 (.diam 2 3 2 0 3) (.diam 2 3 13 0 3), .b4 5835 0, .b4 6385 0, .b4 6743 2, .b4 7275 0, .b4 8629 0, .b4 9013 2, .b4 10791 0, .b4 13505 2, .b4 13536 0, .b4 15585 0]),
   (883, [.b4 813 0, .rw 3281 (.diam 2 3 4 0 3) (.diam 2 3 4 0 3), .b4 3470 0, .b4 4050 0, .b4 5835 0, .b4 6791 0, .b4 6855 2, .rw 7060 (.diam 2 3 14 1 2) (.diam 2 3 14 1 2), .b4 7124 4, .b4 9387 0, .b4 9451 0, .b4 9716 0, .b4 10676 0, .b4 15585 0]),
   (943, [.b4 2940 0, .b4 3234 0, .b4 3896 0, .b4 6510 0, .b4 7020 0, .b4 7804 4, .b4 7976 0, .b4 8595 0, .b4 10335 2, .b4 11291 2, .b4 11801 2]),
   (960, [.b4 2421 0, .b4 3388 0, .b4 8668 0, .b4 13355 0, .b4 13387 2, .b4 13709 0, .b4 14067 0]),
   (967, [.b4 11578 0]),
   (1012, [.rw 2895 (.orbit 4 15 8 1 8) (.orbit 4 15 10 1 1), .b4 5071 0, .b4 5869 0, .rw 7706 (.orbit 5 26 23 4 5) (.orbit 5 30 25 2 5), .b4 9503 2, .b4 11331 0, .b4 11343 4, .b4 13519 0, .b4 13977 0, .b4 14435 0]),
   (1032, [.b4 5865 0, .b4 10271 0, .b4 10646 4]),
   (1064, [.b4 1881 0, .b4 7985 0, .b4 15555 0, .b4 15690 0]),
   (1092, []),
   (1116, [.b4 12694 0, .b4 13969 0]),
   (1124, [.b4 940 4, .b4 1972 4, .b4 3229 0, .b4 3261 0, .b4 3809 0, .b4 6989 0, .b4 8009 0, .b4 8375 2, .b4 8885 2, .b4 12575 2, .b4 12702 2, .b4 13085 2, .b4 13419 2, .b4 14492 0, .b4 14541 0, .b4 14999 0, .b4 15183 2, .b4 15511 0, .b4 15571 0, .b4 16019 0, .b4 16028 0, .b4 16203 2]),
   (1138, [.b4 5315 0, .b4 5555 2, .b4 5825 2, .b4 6097 2, .b4 6961 0, .b4 9451 0, .b4 10682 2, .b4 10803 0, .b4 11881 0, .b4 12662 0, .b4 12762 0, .b4 13419 0]),
   (1318, [.b4 4815 0, .b4 6988 2, .b4 9548 0, .b4 14786 0, .b4 15690 2]),
   (1344, [.b4 7371 2, .b4 9013 0, .b4 10643 2, .b4 10707 2, .b4 11438 2, .b4 14505 0, .b4 14545 0, .b4 15785 0]),
   (1415, [.b4 4604 0, .b4 11339 0, .b4 14367 0, .b4 14494 0]),
   (1416, [.b4 6679 0, .b4 6965 2, .b4 10123 0]),
   (1418, [.b4 10966 0, .b4 11046 2, .rw 12762 (.diam 2 1 7 0 3) (.diam 2 14 2 0 3), .b4 13258 2, .b4 14005 2, .b4 14035 0]),
   (1472, [.b4 6743 0, .b4 8630 0]),
   (1584, [.b4 899 0, .b4 1955 0, .b4 4835 2, .b4 9399 0, .b4 15483 0]),
   (1587, [.rw 1259 (.diam 2 7 5 0 3) (.diam 2 8 10 0 3), .b4 4535 0, .b4 5175 0, .b4 8628 0, .b4 11379 0, .rw 15252 (.diam 2 10 4 0 3) (.diam 2 5 11 0 3), .b4 16075 2]),
   (1598, [.b4 2739 0, .b4 2803 4, .b4 2994 0, .b4 3058 0, .b4 7130 2, .b4 11481 0, .b4 12950 0, .b4 13155 4, .b4 13441 2]),
   (1608, [.b4 2430 0, .b4 10455 0, .b4 12521 0, .b4 13509 0]),
   (1679, [.b4 1339 0, .b4 2613 2, .b4 2643 0, .b4 3379 0, .b4 4149 0, .b4 5548 0, .b4 7618 2, .b4 11062 2, .b4 12882 0, .b4 13738 2]),
   (1706, [.b4 1119 0, .b4 1629 0, .b4 3346 2, .b4 8630 0, .b4 9181 0, .b4 12710 0, .b4 12751 2, .b4 12845 0]),
   (1770, [.b4 4941 0, .b4 5961 0, .b4 10318 0, .b4 12914 0, .b4 13418 0]),
   (1798, []),
   (1799, [.b4 3246 0, .b4 7817 0, .b4 13453 0]),
   (1820, [.b4 8647 0, .b4 16203 4]),
   (1844, [.rw 2899 (.diam 3 4 10 2 5) (.diam 3 1 3 0 5), .b4 5731 0, .b4 9938 2, .b4 13447 0, .b4 13485 0, .b4 14019 4]),
   (1856, [.b4 974 2, .b4 6379 0, .b4 13553 0, .b4 14547 2]),
   (1862, [.b4 15567 0]),
   (1865, [.b4 7422 0, .b4 8237 0, .b4 16027 0]),
   (1882, [.b4 3250 0, .b4 3898 0, .b4 8598 4, .b4 13106 2, .b4 14000 0]),
   (1910, [.b4 11034 0, .b4 15582 0]),
   (1914, [.b4 7397 0, .b4 9074 0, .b4 9170 0, .b4 11538 0])]

/-- Canonical Stage-1 mask certificates for verification page 6. -/
def stage1Page6Data : List (Nat × List SurvEntry) :=
  [(10, [.b4 2237 0, .b4 2366 2, .rw 2411 (.orbit 5 28 22 4 5) (.orbit 4 15 10 1 1), .b4 2522 0, .rw 2651 (.orbit 4 15 10 1 1) (.orbit 5 25 18 3 5), .rw 3615 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .b4 3641 0, .b4 3705 0, .b4 3870 2, .rw 3885 (.orbit 5 16 14 1 5) (.orbit 5 28 21 4 5), .b4 3896 0, .b4 3960 0, .b4 6317 4, .b4 6381 4, .b4 6446 2, .b4 6510 2, .rw 6602 (.diam 2 8 0 1 2) (.diam 2 6 1 1 2), .rw 6776 (.orbit 4 15 10 1 1) (.orbit 7 91 72 2 4), .rw 6986 (.orbit 4 14 9 1 8) (.orbit 5 27 16 2 5), .rw 7230 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .b4 7311 2, .b4 7566 4, .b4 7695 2, .b4 7721 0, .b4 7785 0, .rw 7950 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .b4 7976 0, .b4 8040 0, .b4 8765 0, .b4 8829 0, .b4 9339 0, .rw 9759 (.diam 3 0 2 3 4) (.diam 3 14 1 3 4), .b4 10014 2, .b4 10271 2, .b4 10335 2, .b4 10526 2, .b4 10590 2, .rw 10616 (.orbit 11 1670 1236 13 17) (.orbit 5 28 21 4 5), .rw 11081 (.orbit 5 25 18 3 5) (.orbit 10 930 749 10 15), .rw 11535 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 11580 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 11801 0, .b4 11865 0, .b4 13100 0, .b4 13610 0, .b4 13674 0, .b4 13839 2, .b4 13854 2, .rw 14094 (.diam 3 0 0 3 4) (.diam 3 8 4 1 4), .b4 14351 2, .b4 14415 2, .rw 14426 (.orbit 7 109 64 2 4) (.orbit 10 959 612 9 15), .rw 14441 (.orbit 10 512 170 17 15) (.orbit 4 15 10 1 1), .b4 14606 2, .b4 14670 2, .rw 15405 (.orbit 4 12 9 1 8) (.orbit 4 12 9 1 8), .rw 15900 (.orbit 5 24 22 5 5) (.orbit 10 668 547 14 5), .b4 15945 0, .b4 16181 2]),
   (39, [.b4 744 0, .b4 902 0, .rw 926 (.diam 2 12 1 1 2) (.diam 2 2 6 1 2), .b4 1262 0, .b4 1710 0, .b4 1772 0, .b4 1922 0, .b4 1952 0, .b4 2010 0, .b4 2518 2, .b4 2548 2, .rw 2664 (.diam 2 8 1 1 2) (.diam 2 0 6 1 2), .b4 2711 0, .b4 2773 0, .rw 3182 (.orbit 5 25 20 3 5) (.orbit 4 15 10 1 1), .b4 3302 0, .b4 3538 2, .b4 3568 2, .b4 3630 0, .rw 3692 (.orbit 4 8 6 1 8) (.orbit 4 12 11 1 8), .b4 3793 0, .b4 4539 0, .b4 4558 0, .b4 4598 0, .b4 4751 0, .b4 5049 0, .b4 5535 0, .b4 5608 2, .b4 5771 0, .b4 5833 0, .b4 5835 0, .rw 6459 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .b4 6579 0, .rw 6969 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 7046 (.diam 3 4 1 0 5) (.diam 3 10 1 2 7), .b4 7984 0, .rw 8066 (.diam 3 4 2 0 5) (.diam 3 2 6 0 5), .b4 8120 0, .b4 8462 0, .b4 8906 2, .b4 9156 0, .b4 9422 0, .b4 9482 0, .b4 9932 0, .b4 10668 0, .rw 10676 (.diam 2 12 7 1 2) (.diam 2 2 0 1 2), .b4 10678 2, .b4 10740 2, .b4 10826 0, .b4 10856 0, .b4 10903 2, .rw 11342 (.orbit 5 28 22 4 5) (.orbit 4 15 10 1 1), .b4 11760 2, .rw 11852 (.orbit 6 48 42 10 1) (.orbit 6 57 42 8 1), .b4 11884 0, .b4 11953 0, .b4 12699 0, .b4 12718 2, .b4 12943 0, .b4 12973 0, .b4 13209 0, .b4 13727 0, .b4 13738 0, .b4 13800 2, .b4 13963 0, .b4 13993 2, .b4 14501 0, .rw 14619 (.orbit 7 123 110 2 4) (.orbit 5 28 21 4 5), .b4 14739 0, .rw 15129 (.orbit 5 28 18 3 5) (.orbit 5 27 22 4 5), .b4 15585 0, .b4 15647 0]),
   (120, [.rw 1008 (.diam 2 6 1 1 2) (.diam 2 6 0 1 2), .b4 2951 0, .b4 3709 0, .b4 3964 2, .rw 4092 (.diam 2 6 0 1 2) (.diam 2 6 1 1 2), .b4 4705 0, .b4 5849 2, .b4 7279 0, .rw 8673 (.diam 2 12 2 0 3) (.diam 2 2 1 0 3), .b4 10932 0, .b4 10966 2, .b4 11745 2, .rw 11757 (.diam 2 2 1 0 3) (.diam 2 12 2 0 3), .b4 12483 0, .b4 14502 0, .b4 14516 0, .b4 15439 0, .b4 15567 0]),
   (168, [.b4 11565 0, .b4 12506 0, .b4 13706 0]),
   (173, [.b4 1721 0, .b4 11321 0, .b4 13515 0]),
   (206, [.b4 5291 0, .rw 7226 (.diam 2 2 7 0 3) (.diam 2 8 8 0 3), .b4 9660 0, .b4 15450 0]),
   (261, [.b4 911 2, .b4 940 0, .b4 1995 0, .rw 2846 (.orbit 11 1034 932 5 17) (.orbit 5 28 21 4 5), .b4 3034 0, .b4 4819 0, .rw 7755 (.orbit 4 15 8 1 8) (.orbit 5 27 20 3 5), .b4 7792 0, .b4 9486 0, .b4 11595 2, .b4 11692 0, .b4 13477 4]),
   (270, [.b4 2009 0, .rw 2040 (.diam 3 11 13 1 6) (.diam 3 4 0 1 6), .b4 2905 0, .b4 3897 0, .rw 3930 (.orbit 5 29 24 5 5) (.orbit 4 14 9 1 8), .b4 4781 0, .b4 5603 0, .b4 6023 2, .rw 6671 (.orbit 4 9 6 1 8) (.orbit 4 15 10 1 1), .rw 6821 (.diam 3 3 15 2 7) (.diam 3 4 4 0 7), .b4 6834 4, .b4 6947 0, .b4 7725 0, .b4 9532 0, .b4 9544 0, .rw 9690 (.diam 2 3 4 0 3) (.diam 2 12 3 0 3), .b4 11730 0, .b4 12431 0, .b4 12440 4, .b4 13467 0, .b4 13611 0, .b4 13763 0, .b4 14909 0, .b4 15169 0, .b4 15375 2, .b4 15465 2]),
   (296, [.rw 2655 (.orbit 4 15 10 1 1) (.orbit 4 12 11 1 8), .b4 3135 0, .b4 3702 0, .b4 7030 2, .rw 7946 (.orbit 5 26 20 4 5) (.orbit 6 42 33 10 1), .b4 10575 0, .b4 12363 0, .b4 14914 0]),
   (308, [.b4 2965 0, .b4 3053 0, .b4 7632 0, .b4 10651 0, .rw 13331 (.diam 2 0 11 1 2) (.diam 2 1 1 1 2), .b4 13419 2]),
   (311, [.b4 817 0, .b4 2353 0, .b4 2486 0, .b4 2996 0, .b4 3378 0, .b4 5293 0, .b4 7395 0, .b4 7401 0, .b4 7409 0, .b4 7905 0, .b4 8606 0, .b4 9550 0, .b4 10646 0, .b4 10994 0, .b4 11156 0, .b4 13515 0, .b4 14025 0, .b4 15555 0, .b4 15561 0, .b4 15569 0, .b4 16065 0]),
   (328, [.b4 239 0, .b4 1466 0, .b4 3119 0, .b4 3506 0, .b4 4335 0, .b4 5551 0, .b4 6375 0, .b4 6671 0, .b4 9111 0, .b4 10136 0, .b4 11094 0, .b4 13005 0, .b4 13897 2]),
   (343, [.b4 2691 0, .b4 2870 0, .rw 3254 (.diam 2 6 2 0 3) (.diam 2 9 4 0 3), .rw 3530 (.diam 2 3 2 0 3) (.diam 2 8 4 0 3), .b4 3745 0, .b4 3850 0, .b4 6941 0, .b4 11338 2, .b4 13085 0, .b4 13386 0]),
   (344, [.b4 6961 0, .b4 9355 2, .b4 15328 0]),
   (554, [.b4 5094 0, .b4 5327 0, .b4 5582 0, .b4 12973 2]),
   (556, [.b4 6628 2, .b4 9471 2]),
   (567, [.b4 2318 0, .b4 3314 0, .b4 4085 0, .b4 6387 0, .b4 6695 0, .b4 7881 0, .b4 12426 0]),
   (572, [.b4 3383 0, .b4 4939 0, .b4 8909 0, .b4 9155 0, .b4 16075 0]),
   (576, []),
   (800, [.b4 9150 0, .b4 11190 0, .b4 12469 0, .b4 13646 2]),
   (840, [.b4 1770 0, .b4 11121 0, .b4 13371 0, .rw 14314 (.diam 2 3 1 0 3) (.diam 2 3 14 0 3), .b4 14925 2, .b4 15557 0]),
   (842, [.b4 8895 0, .b4 9979 0, .b4 13545 0]),
   (898, [.b4 971 0, .b4 1438 0, .b4 2745 0, .b4 5263 0, .b4 5790 0, .b4 6039 0, .b4 6825 0, .b4 7687 0, .b4 8636 0, .b4 9645 0, .rw 10541 (.orbit 4 12 11 1 8) (.orbit 4 15 10 1 1), .b4 10616 0, .b4 11015 4, .b4 12536 0, .b4 13545 0, .b4 14441 0, .b4 14653 0, .rw 15480 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8)]),
   (941, [.b4 3001 0, .b4 3123 0, .b4 4825 0, .b4 5081 0, .b4 6061 0]),
   (964, [.b4 2940 0, .b4 3896 0, .b4 11801 2, .b4 12367 6, .b4 14415 2, .b4 14428 0, .b4 14925 2, .b4 15371 2]),
   (972, [.b4 6686 4]),
   (996, [.b4 439 0, .b4 985 0, .b4 1725 0, .b4 2093 2, .rw 3829 (.diam 2 6 1 1 2) (.diam 2 6 1 1 2), .b4 5096 0, .b4 5805 2, .b4 7753 2, .b4 8411 0, .rw 9311 (.diam 2 6 11 0 3) (.diam 2 6 11 0 3), .b4 13710 0, .b4 13901 0, .b4 14220 2, .b4 15201 0]),
   (1008, [.b4 2747 0, .b4 3627 0, .rw 3851 (.orbit 5 16 6 5 5) (.orbit 5 16 6 5 5), .rw 5869 (.diam 4 6 2 4 15) (.diam 4 6 2 4 15), .rw 6750 (.orbit 4 9 6 1 8) (.orbit 4 9 6 1 8), .rw 9502 (.orbit 5 27 20 3 5) (.orbit 5 27 20 3 5), .b4 13212 0]),
   (1010, [.b4 1878 0, .rw 2044 (.diam 2 6 0 1 2) (.diam 2 1 4 0 3), .b4 2851 0, .rw 3851 (.orbit 5 16 13 4 5) (.orbit 5 27 20 3 5), .b4 5803 0, .rw 5869 (.diam 2 9 0 0 3) (.diam 2 6 3 0 3), .rw 6750 (.orbit 4 15 10 1 1) (.orbit 4 14 9 1 8), .b4 10695 0, .b4 13014 2, .b4 13391 0, .b4 13655 0]),
   (1018, [.b4 1837 2, .rw 2895 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .b4 6390 0, .b4 7130 0, .rw 7706 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .b4 9867 0, .b4 10122 0, .b4 12662 0, .b4 14550 0, .b4 15883 0]),
   (1039, [.b4 986 0, .b4 3290 0, .b4 4907 0, .b4 5331 0, .b4 5586 0, .b4 6980 0, .b4 9645 0, .b4 12774 0, .b4 13101 0, .b4 13284 0, .b4 13371 0, .b4 13405 0, .b4 14940 0, .b4 15387 0, .b4 15525 0]),
   (1104, []),
   (1130, [.b4 2958 0, .b4 4843 0, .b4 5108 0]),
   (1136, [.b4 2948 4, .b4 7964 0]),
   (1146, [.b4 2869 0, .b4 3482 4, .b4 14224 4, .b4 15058 0]),
   (1322, [.b4 566 0, .b4 7530 2, .b4 10959 0, .b4 14090 4, .b4 14154 0]),
   (1423, [.b4 3875 0, .b4 3898 0, .b4 5293 4, .b4 12508 0]),
   (1446, [.rw 10966 (.diam 4 1 15 5 12) (.diam 4 12 0 3 10), .rw 11062 (.diam 4 12 0 3 10) (.diam 4 1 15 5 12), .b4 14028 0, .rw 15564 (.diam 2 4 0 1 2) (.diam 2 6 0 1 2), .rw 15660 (.diam 2 6 0 1 2) (.diam 2 4 0 1 2), .b4 15672 0]),
   (1450, [.b4 7353 0, .b4 7608 0, .b4 8956 0, .b4 9052 0, .rw 10839 (.diam 4 0 0 5 14) (.diam 4 4 1 1 10), .rw 11094 (.diam 2 4 6 0 3) (.diam 2 0 3 1 2), .b4 12447 2, .b4 15946 0]),
   (1475, [.b4 5034 0, .b4 9276 2]),
   (1491, [.b4 10074 0, .rw 11534 (.diam 2 5 3 0 3) (.diam 2 5 7 0 3), .b4 16130 0]),
   (1513, [.b4 444 0, .b4 1466 0, .b4 3383 4, .b4 3493 4, .b4 3506 0, .b4 10841 0, .b4 12831 2, .b4 12970 0, .b4 13515 0, .b4 13851 2, .b4 15555 0, .b4 15561 2]),
   (1616, [.rw 2733 (.diam 2 8 13 1 2) (.diam 2 7 2 1 2), .b4 2893 0, .rw 3253 (.diam 2 6 13 1 2) (.diam 2 9 2 1 2), .b4 3275 4, .b4 3371 0, .b4 3413 0, .rw 4779 (.diam 2 9 2 1 2) (.diam 2 6 13 1 2), .b4 4821 0, .b4 4917 0, .b4 4939 4, .rw 5299 (.diam 2 7 2 1 2) (.diam 2 8 13 1 2), .b4 5459 4, .b4 10925 0, .b4 11085 0, .b4 11445 0, .b4 11467 0, .b4 11563 0, .b4 11605 0, .b4 12971 4, .b4 13013 0, .b4 13109 0, .b4 13131 4, .b4 13491 4, .b4 13651 4]),
   (1624, [.b4 2415 4, .b4 3351 2, .b4 3974 0, .b4 4335 0, .b4 5881 4, .b4 6510 0, .b4 11057 0, .b4 11339 0, .b4 13981 0]),
   (1626, [.b4 2071 0, .b4 2326 0, .b4 11610 2, .b4 13110 2]),
   (1635, [.b4 2478 0, .b4 2990 4, .b4 5841 2, .b4 10955 0, .b4 11210 0]),
   (1760, [.rw 861 (.diam 2 12 7 0 3) (.diam 2 3 8 0 3), .b4 1881 0, .b4 2295 0, .b4 3413 2, .b4 3418 0, .b4 4082 0, .b4 13069 2]),
   (1766, [.b4 3673 0, .b4 3825 4, .b4 4440 0, .b4 12574 0, .b4 12750 0, .b4 12908 0, .b4 13260 4, .b4 13643 0, .b4 14040 4, .b4 15173 0]),
   (1800, [.b4 3313 0, .b4 12453 0, .b4 13169 0]),
   (1802, [.b4 3388 0, .b4 8509 0, .rw 9005 (.diam 2 9 7 1 2) (.diam 2 2 13 0 3), .b4 12988 2, .rw 14682 (.diam 3 3 7 2 7) (.diam 3 10 8 0 5)]),
   (1807, []),
   (1849, [.b4 2654 2, .b4 4583 0]),
   (1852, [.b4 3259 0, .b4 4773 0, .b4 7702 0, .b4 8918 2, .rw 11569 (.diam 3 0 7 0 5) (.diam 3 0 8 2 7), .b4 13115 0, .b4 13507 0, .b4 13513 2]),
   (1864, [.b4 595 0, .b4 2970 0, .b4 3769 0, .b4 4746 0, .b4 9461 2, .b4 10387 0]),
   (1877, [.b4 13253 2]),
   (1885, [.b4 3892 2, .b4 5864 0, .b4 8598 2, .b4 14863 0]),
   (1894, [.b4 2934 0, .b4 7708 0, .rw 10654 (.diam 3 3 3 1 6) (.diam 3 1 4 0 7)]),
   (1898, [.b4 6940 0, .b4 7853 0, .b4 10707 0, .b4 15085 0, .b4 15587 0]),
   (1919, [.b4 9713 2, .b4 13458 4])]

/-- Canonical Stage-1 mask certificates for verification page 7. -/
def stage1Page7Data : List (Nat × List SurvEntry) :=
  [(36, [.b4 157 0, .b4 221 0, .b4 249 2, .b4 285 0, .b4 829 0, .b4 1339 2, .b4 1765 2, .b4 1791 0, .b4 1893 2, .b4 2197 0, .b4 2332 0, .b4 2389 0, .b4 2933 2, .rw 3182 (.orbit 4 13 12 1 8) (.orbit 4 12 8 1 8), .b4 3443 2, .rw 3692 (.orbit 4 13 12 1 8) (.orbit 4 15 10 1 1), .b4 4237 0, .b4 4301 0, .b4 4329 0, .b4 4365 0, .b4 4490 0, .b4 4909 0, .b4 5000 0, .rw 5257 (.diam 3 12 1 2 7) (.diam 3 2 0 0 5), .b4 5321 0, .b4 5419 2, .b4 5871 2, .b4 6277 0, .b4 6341 0, .rw 6459 (.orbit 5 16 14 1 5) (.orbit 4 14 9 1 8), .b4 6902 2, .rw 6969 (.orbit 5 20 18 3 5) (.orbit 5 26 22 4 5), .b4 7013 2, .b4 7297 0, .b4 7303 0, .rw 7361 (.diam 4 4 1 7 12) (.diam 4 2 6 3 8), .b4 7523 2, .b4 7813 0, .b4 8443 0, .b4 8953 2, .b4 8959 2, .b4 8989 0, .b4 9499 0, .b4 9925 2, .b4 9979 0, .b4 10043 0, .b4 10385 2, .b4 11093 2, .rw 11342 (.orbit 4 13 12 1 8) (.orbit 11 1336 1163 1 17), .b4 11603 0, .rw 11852 (.orbit 4 13 12 1 8) (.orbit 4 15 10 1 1), .b4 11927 0, .b4 11955 0, .b4 12019 0, .b4 12147 0, .rw 12975 (.diam 4 4 1 3 8) (.diam 4 10 6 7 12), .b4 13069 0, .b4 13579 0, .b4 13995 0, .b4 14059 0, .b4 14465 0, .b4 14491 0, .rw 14619 (.orbit 5 16 11 4 5) (.orbit 5 29 18 3 5), .b4 15015 2, .rw 15129 (.orbit 5 20 18 3 5) (.orbit 5 26 22 4 5), .b4 15173 2, .b4 15683 0, .b4 16007 2, .b4 16035 0, .b4 16099 0, .b4 16227 0]),
   (96, [.b4 508 0, .b4 2994 0, .b4 6758 2, .b4 10579 4, .b4 11541 0, .b4 11862 2, .b4 14093 4, .b4 15942 2, .b4 16185 2]),
   (106, [.b4 251 0, .b4 506 0, .b4 654 0, .b4 757 0, .b4 761 0, .b4 985 0, .b4 1215 0, .b4 1470 0, .b4 1522 4, .b4 1725 0, .rw 1752 (.diam 2 2 2 0 3) (.diam 2 2 3 0 3), .b4 2366 2, .b4 3127 0, .b4 3382 0, .b4 3641 0, .b4 3705 0, .b4 3896 0, .b4 3960 0, .b4 5322 0, .b4 5336 2, .b4 6116 2, .b4 6222 4, .b4 6510 2, .b4 6626 2, .b4 7016 0, .b4 7136 2, .rw 7470 (.diam 3 6 0 3 4) (.diam 3 8 7 3 4), .b4 7590 2, .b4 7721 0, .b4 7785 0, .b4 7976 0, .b4 8040 0, .b4 8100 2, .b4 8411 0, .b4 8921 0, .b4 9375 0, .b4 9682 0, .b4 9757 0, .b4 9885 0, .b4 10219 2, .rw 10233 (.diam 2 2 3 0 3) (.diam 2 2 2 0 3), .b4 10271 2, .b4 10331 0, .b4 10335 2, .b4 10459 2, .b4 10526 2, .b4 10590 2, .b4 11801 0, .b4 12487 4, .b4 13582 2, .b4 13803 0, .b4 14351 2, .b4 14382 4, .b4 14415 2, .b4 14531 2, .b4 14606 2, .b4 14670 2, .b4 14786 2, .b4 15296 2, .rw 15375 (.diam 3 8 7 3 4) (.diam 3 6 0 3 4), .b4 15495 2, .b4 15630 2, .b4 15750 2, .b4 15783 4, .b4 15945 0, .b4 16260 2]),
   (172, [.b4 1721 0, .b4 14700 0, .b4 15465 0]),
   (226, [.b4 3670 0, .rw 5310 (.diam 2 1 2 1 2) (.diam 2 14 1 1 2), .b4 5610 0, .b4 10601 0, .b4 13491 0]),
   (227, [.rw 491 (.diam 2 1 3 1 2) (.diam 2 1 5 0 3), .b4 5610 0, .b4 10601 0]),
   (272, [.b4 1211 0, .b4 3251 0, .b4 3761 0, .b4 6629 0, .b4 6630 0, .b4 7013 0, .b4 7140 0, .b4 7349 0, .b4 7857 0, .b4 8654 4, .b4 9035 0, .b4 9137 0, .b4 9371 0, .b4 9374 0, .b4 9755 0, .b4 11411 0, .b4 11414 4, .b4 11921 0, .b4 12750 0, .rw 13133 (.diam 2 0 2 0 3) (.diam 2 8 2 0 3), .b4 13367 0, .b4 14790 0, .b4 15173 0, .b4 15300 0, .b4 16036 0]),
   (284, [.b4 15771 0]),
   (287, [.rw 1211 (.diam 3 3 2 1 4) (.diam 3 4 3 0 7), .b4 3251 0, .b4 3761 0, .rw 6630 (.diam 3 11 1 0 7) (.diam 3 4 14 0 7), .rw 7140 (.diam 2 3 2 1 2) (.diam 2 12 5 1 2), .rw 9371 (.diam 3 3 2 1 4) (.diam 3 4 2 1 4), .b4 11411 0, .b4 11921 0, .b4 12750 0, .rw 14790 (.diam 3 11 2 1 4) (.diam 3 4 14 0 5), .b4 15188 0, .rw 15300 (.diam 2 3 2 1 2) (.diam 2 12 0 1 2)]),
   (288, [.b4 2995 0, .rw 3611 (.orbit 4 15 10 1 1) (.orbit 4 15 8 1 8), .rw 6990 (.orbit 4 12 10 1 8) (.orbit 4 10 9 1 8), .b4 12507 0, .b4 13853 0]),
   (302, [.b4 1211 0, .b4 1721 0, .b4 2363 2, .b4 2873 2, .b4 3251 0, .b4 3761 0, .b4 4590 0, .b4 5100 0, .b4 6630 0, .b4 7475 0, .b4 7985 0, .b4 9371 0, .b4 9881 0, .b4 11292 0, .rw 11321 (.orbit 4 12 11 1 8) (.orbit 4 8 6 1 8), .b4 12750 0, .b4 13260 0, .b4 13674 0, .rw 14700 (.orbit 4 15 12 1 8) (.orbit 4 12 9 1 8), .b4 16140 0]),
   (316, [.b4 2515 0, .b4 12193 0, .b4 12337 0, .b4 13391 0, .b4 13901 0, .b4 16067 2]),
   (346, [.b4 13763 2]),
   (360, [.rw 1275 (.diam 2 3 2 1 2) (.diam 2 4 0 0 3), .b4 3086 0, .b4 3315 0, .b4 4526 0, .b4 6507 2, .rw 6566 (.diam 2 11 0 0 3) (.diam 2 4 4 0 3), .rw 9945 (.diam 2 3 4 0 3) (.diam 2 4 4 0 3), .b4 12099 0, .b4 13196 0, .b4 14667 2]),
   (366, [.b4 9500 0, .b4 11939 0, .b4 15562 0]),
   (381, []),
   (563, [.b4 2896 0, .b4 10295 0, .b4 10652 0, .b4 16096 0]),
   (580, []),
   (584, [.b4 4018 0, .b4 7397 0]),
   (591, [.b4 5548 4, .b4 10813 0, .b4 10963 0, .b4 14168 2, .b4 15852 2]),
   (600, [.b4 3826 2, .b4 4265 0, .b4 13037 0, .b4 13387 0, .b4 13546 2, .b4 13589 0, .b4 14218 0]),
   (804, [.b4 5321 0, .b4 5843 0, .b4 7689 2, .rw 10541 (.diam 2 10 7 0 3) (.diam 2 5 0 0 3), .b4 10605 0, .b4 11625 0, .b4 12129 0, .b4 14396 0, .b4 15480 2]),
   (834, [.b4 6940 0, .b4 11036 2, .b4 13406 0, .b4 15945 2]),
   (838, [.b4 1515 2, .b4 2471 0, .b4 2535 0, .b4 2874 2, .b4 2937 0, .b4 5306 2, .b4 5369 0, .b4 5370 2, .b4 6326 0, .b4 10185 2, .b4 11548 0, .b4 13976 2, .b4 14040 2]),
   (889, [.b4 2955 2, .b4 2981 0, .b4 2983 0, .b4 3045 0, .b4 4938 0, .b4 6836 0, .b4 7371 0, .b4 9140 2, .b4 9675 2, .b4 10428 0, .b4 10631 0, .b4 10695 0, .b4 11056 0, .b4 11169 0, .rw 11649 (.diam 2 2 4 0 3) (.diam 2 13 3 0 3), .b4 13466 2, .b4 13530 2, .b4 14486 0]),
   (928, [.b4 3829 0, .b4 4582 0, .b4 13006 2]),
   (994, [.b4 761 0, .b4 971 0, .b4 979 2, .b4 2574 0, .b4 2582 0, .b4 3086 0, .b4 3094 0, .rw 5096 (.diam 3 1 0 2 5) (.diam 3 1 0 2 5), .rw 5550 (.diam 2 14 0 1 2) (.diam 2 1 4 1 2), .b4 5558 0, .b4 7148 0, .b4 8411 0, .b4 8907 0, .b4 8938 0, .rw 9427 (.diam 2 1 0 0 3) (.diam 2 1 0 0 3), .b4 9450 0, .b4 12746 2, .b4 12943 0, .rw 13001 (.diam 2 1 0 0 3) (.diam 2 1 0 0 3), .b4 13097 0, .rw 13455 (.diam 2 1 4 1 2) (.diam 2 14 0 1 2), .b4 15149 0]),
   (1016, [.rw 2895 (.orbit 4 15 8 1 8) (.orbit 5 16 10 3 5), .b4 2940 0, .rw 3123 (.diam 3 0 12 1 6) (.diam 3 1 6 0 7), .b4 3896 0, .b4 6510 0, .rw 7706 (.orbit 5 17 8 5 5) (.orbit 5 30 25 2 5), .b4 14415 2, .b4 15371 2]),
   (1055, [.b4 1211 0, .b4 3275 4, .b4 6606 0, .b4 6759 0, .b4 7116 4, .b4 7227 0, .b4 7586 4, .b4 7730 2, .b4 9690 0, .b4 11057 2, .b4 11100 0, .b4 11355 0, .b4 11515 2, .b4 13076 0, .b4 13548 2, .b4 15300 0]),
   (1056, [.b4 733 0, .b4 765 0, .b4 1371 0, .b4 3251 0, .b4 5363 0, .b4 6941 0, .b4 7353 0, .b4 9830 4, .b4 13260 4, .b4 15371 4]),
   (1066, [.b4 1422 0, .b4 2959 0, .b4 5365 0, .b4 7631 2, .b4 8783 2, .b4 11176 0]),
   (1082, [.b4 5610 0, .b4 7003 0, .b4 7275 0, .b4 13435 0, .b4 15209 2]),
   (1112, [.b4 3478 0, .b4 3994 2, .b4 7889 0, .b4 12462 0, .b4 12523 0, .b4 12949 4, .b4 12985 0, .b4 13619 0, .b4 13763 0, .b4 13969 4, .b4 15902 2]),
   (1120, [.b4 14588 0]),
   (1135, [.b4 4819 0, .b4 5108 4, .b4 9076 0, .b4 9411 0, .b4 11275 0, .b4 11323 4, .b4 13084 2]),
   (1140, [.b4 1235 0, .b4 2207 0, .b4 3359 0, .b4 3425 0, .b4 6837 0, .b4 7857 0, .b4 9674 0, .b4 12959 2, .b4 13025 2, .b4 14177 0, .rw 14618 (.diam 2 6 7 1 2) (.diam 2 2 1 1 2), .b4 14989 0, .b4 15642 0, .b4 16096 0]),
   (1284, [.b4 5037 0, .b4 7367 0, .b4 11474 0, .b4 15164 2]),
   (1314, [.b4 3022 0, .b4 13553 0]),
   (1320, [.b4 7694 0, .b4 11190 2, .b4 14551 0]),
   (1346, [.b4 9306 0, .b4 15241 0, .b4 15494 2, .b4 15558 0, .b4 15931 0]),
   (1414, []),
   (1460, [.b4 703 0, .b4 4730 0, .b4 9118 0, .rw 10909 (.diam 4 1 5 6 15) (.diam 4 4 10 0 9), .rw 11685 (.diam 2 2 1 0 3) (.diam 2 1 1 0 3), .rw 12955 (.diam 4 4 10 0 9) (.diam 4 1 5 6 15), .b4 13475 0, .rw 13731 (.diam 2 1 1 0 3) (.diam 2 2 1 0 3)]),
   (1467, [.b4 1514 0, .b4 3699 0, .b4 7970 4, .b4 12463 2, .b4 14758 0, .b4 15606 0]),
   (1488, [.rw 11045 (.diam 2 0 6 1 2) (.diam 2 0 2 1 2), .b4 15110 0]),
   (1503, [.b4 2379 0, .b4 3763 0, .b4 4269 0]),
   (1504, [.b4 3875 0, .b4 6908 0, .b4 11347 0, .b4 13451 0]),
   (1518, [.b4 1208 0, .b4 2332 0, .b4 2743 0, .b4 2825 0, .b4 2855 0, .b4 2860 2, .b4 2998 0, .b4 5036 2, .b4 9883 0, .b4 14838 2, .b4 15858 0, .b4 16267 0]),
   (1647, [.b4 2989 0, .b4 3251 0, .b4 5100 0, .b4 6732 0, .b4 6889 0, .b4 7769 0, .b4 8459 0, .b4 10665 2, .b4 11411 0, .b4 11491 2, .b4 13260 0, .b4 13521 0, .b4 13611 0, .b4 13780 0, .b4 15049 0]),
   (1672, [.b4 2163 4, .b4 12942 0, .b4 13069 0, .b4 13962 0, .b4 14089 0]),
   (1724, [.b4 2166 0, .b4 2359 2, .b4 3665 0, .b4 4303 0, .b4 4813 0, .b4 6713 4, .b4 15153 0, .b4 15173 0, .b4 15905 2]),
   (1795, [.b4 6798 0, .b4 10907 0, .b4 11164 0, .b4 15502 0]),
   (1797, [.b4 2853 0, .b4 3036 2, .b4 3164 0, .b4 3291 0, .b4 3629 0, .b4 6957 0, .b4 14026 2]),
   (1810, [.b4 5315 4, .b4 11491 0, .b4 12490 0]),
   (1843, []),
   (1850, [.b4 1274 0, .b4 5859 0, .b4 7755 0, .b4 13514 4, .b4 14019 0]),
   (1859, [.b4 3417 2, .b4 12178 0]),
   (1886, [.b4 2878 0, .b4 3898 0, .b4 7787 0, .b4 15947 0]),
   (1891, [.b4 1724 0, .b4 1993 0, .b4 2998 0, .b4 5804 0, .b4 9387 0, .b4 10707 2, .b4 13513 0, .b4 14518 0]),
   (1902, [.b4 7951 0, .b4 11038 2, .b4 11976 0]),
   (1916, [.b4 3233 0, .b4 7779 0, .b4 15665 0, .b4 15939 0, .b4 16203 0])]

/-- Bitmask of the 619 canonical Stage-0 indices. -/
def stage0Mask : Nat := 39542321505185709310246427482467930764607327642834227913210709524029807591750419320988911100113361019216484558812165662550347792080728540101238285483531960997757951552716531537388014894045824856217356547208336824660959011650689778803505320931984659031053222333924714795124984419717001904938409004402231821242193627825499225608567898628300763811675430258106661848997265333242040933503533736954221874409858769494106521690288257650621649524426333161270778129248373581859659558857305109690773780627900306483315685442742050603106014264904068979506122801163625538283196552233837464276

/-- Bitmask of the 467 canonical Stage-1 indices. -/
def stage1Mask : Nat := 55428823675603432095223436213417039225806052138815422800363167022731082219133938491250474773324223837978678969683009983750783452127671339349393630444550349590325418390799758509029280371476228612451540010356343765826595794741416081031071336782211912625215466772670284792618969776912209149033666182148057219517848088833536088235511945634542721314571285212252783121751768388914440728116154859001706885724699033822390373864638694866239140917787299011454321010405704153389077140921321816543001294844207818375279500902449056530066424774174032217920747853236755939734238859029293040896

/-- Every Stage-0 entry satisfies `verifyW120`. -/
theorem stage0All_ok : allStage0 stage0AllData = true := by
  decide +kernel

/-- Every set bit of `stage0Mask` appears in `stage0AllData`. -/
theorem stage0Mask_covered : clearBits stage0Mask (stage0AllData.map Prod.fst) = 0 := by
  decide +kernel

/-- Every set bit of `stage1Mask` appears in the eight Stage-1 pages. -/
theorem stage1Mask_covered :
    clearBits stage1Mask (stage1Page0Data.map Prod.fst ++ stage1Page1Data.map Prod.fst ++ stage1Page2Data.map Prod.fst ++ stage1Page3Data.map Prod.fst ++ stage1Page4Data.map Prod.fst ++ stage1Page5Data.map Prod.fst ++ stage1Page6Data.map Prod.fst ++ stage1Page7Data.map Prod.fst) = 0 := by
  decide +kernel

/-- Every `2 ≤ c < 2048` has `min c (conjIdx c)` in `stage0Mask` or `stage1Mask`. -/
theorem canon_cov_all :
    ((List.range 2048).all (fun c =>
      (c < 2) || (let cm := min c (conjIdx c); bit16 stage0Mask cm || bit16 stage1Mask cm))) = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactors
