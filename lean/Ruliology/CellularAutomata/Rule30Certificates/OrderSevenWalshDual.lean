module

public import Ruliology.CellularAutomata.Rule30Certificates.OrderSixWalsh

/-!
# Interior-offset spectral dual certificates for orders 2 through 5

Encodes seventeen exact spectral-space Farkas-Parseval dual witnesses covering all non-edge
spatial offsets at width `m = 2 * d - 2` for orders `d` from `2` through `5`.
`Rule30OrderSevenWalshDual` connects these certificates to `no_any_offset_coboundary_le_width_up_to_order_five`.
-/

@[expose] public section

set_option Elab.async false
set_option autoImplicit false

namespace Ruliology.CellularAutomata.Rule30OrderSevenWalshDual

open Rule30Jen Rule30OneStepWalshBarriers Rule30OrderSixWalsh

/-- Read the all-white (weight-0) leaf of a `Vec w` tree. -/
def zeroMaskLeaf : {w : Nat} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l _ => zeroMaskLeaf l

/-- Read the single-bit mask leaf at position `idx` of a `Vec w` tree. -/
def unitMaskLeaf : {w : Nat} → Vec w → Nat → Int
  | 0, .leaf v, _ => v
  | _ + 1, .node _ r, 0 => zeroMaskLeaf r
  | _ + 1, .node l _, idx + 1 => unitMaskLeaf l idx

/-- Scaled spin at position `idx` represented on a `Vec w` tree. -/
def spinIdxVec (S : Int) : (w : Nat) → Nat → Vec w
  | 0, _ => .leaf S
  | w + 1, 0 => .node (constVec w S) (constVec w (-S))
  | w + 1, idx + 1 => padLeft (spinIdxVec S w idx)

/-- Check that `spec` is a valid spectral dual for order `d`, width `m`, and spin index `idx0`. -/
def checkSmallSpecDual (d m idx0 : Nat) (spec : Vec (m + 2)) : Bool :=
  allHighZero d spec && (unitMaskLeaf spec idx0 != 0) &&
    isZeroVec (Vec.sub (adjPullStep (Vec.fwht spec)) (adjPad (Vec.fwht spec)))

def sdZero0 : Vec 0 := .leaf 0
def sdZero1 : Vec 1 := .node sdZero0 sdZero0
def sdZero2 : Vec 2 := .node sdZero1 sdZero1
def sdZero3 : Vec 3 := .node sdZero2 sdZero2
def sdZero4 : Vec 4 := .node sdZero3 sdZero3
def sdZero5 : Vec 5 := .node sdZero4 sdZero4
def sdZero6 : Vec 6 := .node sdZero5 sdZero5
def sdZero7 : Vec 7 := .node sdZero6 sdZero6
def sdZero8 : Vec 8 := .node sdZero7 sdZero7

def specDual_d2_i0 : Vec 4 :=
(.node
    (.node (.node sdZero1 (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf (-2)) (.leaf 0)) sdZero1))
    (.node (.node (.node (.leaf 4) (.leaf 0)) sdZero1) sdZero2))

/-- Verification check for `specDual_d2_i0`. -/
theorem specDual_d2_i0_ok : checkSmallSpecDual 2 2 0 specDual_d2_i0 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `2`, width `2`, and spin index `2`. -/
def specDual_d2_i2 : Vec 4 :=
(.node
    (.node (.node sdZero1 (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf (-2)) (.leaf 0)) sdZero1))
    (.node (.node (.node (.leaf 4) (.leaf 0)) sdZero1) sdZero2))

/-- Verification check for `specDual_d2_i2`. -/
theorem specDual_d2_i2_ok : checkSmallSpecDual 2 2 2 specDual_d2_i2 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `3`, width `4`, and spin index `0`. -/
def specDual_d3_i0 : Vec 6 :=
(.node
    (.node
      (.node
        (.node (.node sdZero1 (.node (.leaf 5) (.leaf 0))) (.node (.node (.leaf 2) (.leaf 0)) (.node (.leaf 12) (.leaf 0))))
        (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-28)) (.leaf 0))) (.node (.node (.leaf 24) (.leaf 0)) sdZero1)))
      (.node
        (.node (.node (.node (.leaf 8) (.leaf 0)) sdZero1) (.node (.node (.leaf (-56)) (.leaf 0)) sdZero1))
        (.node (.node (.node (.leaf 48) (.leaf 0)) sdZero1) sdZero2)))
    (.node
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf (-48)) (.leaf 0))) sdZero2)
        (.node (.node (.node (.leaf (-64)) (.leaf 0)) sdZero1) sdZero2))
      (.node
        (.node (.node (.node (.leaf 96) (.leaf 0)) sdZero1) sdZero2)
        sdZero3)))

/-- Verification check for `specDual_d3_i0`. -/
theorem specDual_d3_i0_ok : checkSmallSpecDual 3 4 0 specDual_d3_i0 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `3`, width `4`, and spin index `2`. -/
def specDual_d3_i2 : Vec 6 :=
(.node
    (.node
      (.node
        (.node (.node sdZero1 (.node (.leaf (-5)) (.leaf 0))) (.node (.node (.leaf (-2)) (.leaf 0)) (.node (.leaf (-12)) (.leaf 0))))
        (.node (.node (.node (.leaf 8) (.leaf 0)) (.node (.leaf 28) (.leaf 0))) (.node (.node (.leaf (-24)) (.leaf 0)) sdZero1)))
      (.node
        (.node (.node (.node (.leaf (-8)) (.leaf 0)) sdZero1) (.node (.node (.leaf 56) (.leaf 0)) sdZero1))
        (.node (.node (.node (.leaf (-48)) (.leaf 0)) sdZero1) sdZero2)))
    (.node
      (.node
        (.node (.node (.node (.leaf (-16)) (.leaf 0)) (.node (.leaf 48) (.leaf 0))) sdZero2)
        (.node (.node (.node (.leaf 64) (.leaf 0)) sdZero1) sdZero2))
      (.node
        (.node (.node (.node (.leaf (-96)) (.leaf 0)) sdZero1) sdZero2)
        sdZero3)))

/-- Verification check for `specDual_d3_i2`. -/
theorem specDual_d3_i2_ok : checkSmallSpecDual 3 4 2 specDual_d3_i2 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `3`, width `4`, and spin index `3`. -/
def specDual_d3_i3 : Vec 6 :=
(.node
    (.node
      (.node
        (.node (.node sdZero1 (.node (.leaf 5) (.leaf 0))) (.node (.node (.leaf 2) (.leaf 0)) (.node (.leaf 12) (.leaf 0))))
        (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-28)) (.leaf 0))) (.node (.node (.leaf 24) (.leaf 0)) sdZero1)))
      (.node
        (.node (.node (.node (.leaf 8) (.leaf 0)) sdZero1) (.node (.node (.leaf (-56)) (.leaf 0)) sdZero1))
        (.node (.node (.node (.leaf 48) (.leaf 0)) sdZero1) sdZero2)))
    (.node
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf (-48)) (.leaf 0))) sdZero2)
        (.node (.node (.node (.leaf (-64)) (.leaf 0)) sdZero1) sdZero2))
      (.node
        (.node (.node (.node (.leaf 96) (.leaf 0)) sdZero1) sdZero2)
        sdZero3)))

/-- Verification check for `specDual_d3_i3`. -/
theorem specDual_d3_i3_ok : checkSmallSpecDual 3 4 3 specDual_d3_i3 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `0`. -/
def specDual_d4_i0 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 549) (.leaf 0))) (.node (.node (.leaf (-1000)) (.leaf 0)) (.node (.leaf 98) (.leaf 0))))
            (.node (.node (.node (.leaf 780) (.leaf 0)) (.node (.leaf (-1416)) (.leaf 0))) (.node (.node (.leaf 196) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 960) (.leaf (-1144))) sdZero1) (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1664) (.leaf 0)) (.node (.leaf (-208)) (.leaf 0))) (.node (.node (.leaf 1272) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf (-416))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 544) (.leaf 0)) (.node (.leaf 576) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2576) (.leaf 0)) (.node (.leaf (-192)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-960)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1080)) (.leaf 768)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 1464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-104)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 656) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 640) (.leaf 0)) (.node (.leaf (-784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1616)) (.leaf 0)) (.node (.leaf (-1168)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 3168) (.leaf 0)) (.node (.leaf 1952) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1952)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-752)) (.leaf 0)) (.node (.leaf 1728) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1568)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-528)) (.leaf 0)) (.node (.leaf 896) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i0`. -/
theorem specDual_d4_i0_ok : checkSmallSpecDual 4 6 0 specDual_d4_i0 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `2`. -/
def specDual_d4_i2 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 549) (.leaf 0))) (.node (.node (.leaf (-1000)) (.leaf 0)) (.node (.leaf 98) (.leaf 0))))
            (.node (.node (.node (.leaf 780) (.leaf 0)) (.node (.leaf (-1416)) (.leaf 0))) (.node (.node (.leaf 196) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 960) (.leaf (-1144))) sdZero1) (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1664) (.leaf 0)) (.node (.leaf (-208)) (.leaf 0))) (.node (.node (.leaf 1272) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf (-416))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 544) (.leaf 0)) (.node (.leaf 576) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2576) (.leaf 0)) (.node (.leaf (-192)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-960)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1080)) (.leaf 768)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 1464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-104)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 656) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 640) (.leaf 0)) (.node (.leaf (-784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1616)) (.leaf 0)) (.node (.leaf (-1168)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 3168) (.leaf 0)) (.node (.leaf 1952) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1952)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-752)) (.leaf 0)) (.node (.leaf 1728) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1568)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-528)) (.leaf 0)) (.node (.leaf 896) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i2`. -/
theorem specDual_d4_i2_ok : checkSmallSpecDual 4 6 2 specDual_d4_i2 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `3`. -/
def specDual_d4_i3 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 549) (.leaf 0))) (.node (.node (.leaf (-1000)) (.leaf 0)) (.node (.leaf 98) (.leaf 0))))
            (.node (.node (.node (.leaf 780) (.leaf 0)) (.node (.leaf (-1416)) (.leaf 0))) (.node (.node (.leaf 196) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 960) (.leaf (-1144))) sdZero1) (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1664) (.leaf 0)) (.node (.leaf (-208)) (.leaf 0))) (.node (.node (.leaf 1272) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf (-416))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 544) (.leaf 0)) (.node (.leaf 576) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2576) (.leaf 0)) (.node (.leaf (-192)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-960)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1080)) (.leaf 768)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 1464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-104)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 656) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 640) (.leaf 0)) (.node (.leaf (-784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1616)) (.leaf 0)) (.node (.leaf (-1168)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 3168) (.leaf 0)) (.node (.leaf 1952) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1952)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-752)) (.leaf 0)) (.node (.leaf 1728) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1568)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-528)) (.leaf 0)) (.node (.leaf 896) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i3`. -/
theorem specDual_d4_i3_ok : checkSmallSpecDual 4 6 3 specDual_d4_i3 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `4`. -/
def specDual_d4_i4 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 549) (.leaf 0))) (.node (.node (.leaf (-1000)) (.leaf 0)) (.node (.leaf 98) (.leaf 0))))
            (.node (.node (.node (.leaf 780) (.leaf 0)) (.node (.leaf (-1416)) (.leaf 0))) (.node (.node (.leaf 196) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 960) (.leaf (-1144))) sdZero1) (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1664) (.leaf 0)) (.node (.leaf (-208)) (.leaf 0))) (.node (.node (.leaf 1272) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf (-416))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 544) (.leaf 0)) (.node (.leaf 576) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2576) (.leaf 0)) (.node (.leaf (-192)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-960)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1080)) (.leaf 768)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 1464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-104)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 656) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 640) (.leaf 0)) (.node (.leaf (-784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1616)) (.leaf 0)) (.node (.leaf (-1168)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 3168) (.leaf 0)) (.node (.leaf 1952) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1952)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-752)) (.leaf 0)) (.node (.leaf 1728) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1568)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-528)) (.leaf 0)) (.node (.leaf 896) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i4`. -/
theorem specDual_d4_i4_ok : checkSmallSpecDual 4 6 4 specDual_d4_i4 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `5`. -/
def specDual_d4_i5 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-549)) (.leaf 0))) (.node (.node (.leaf 1000) (.leaf 0)) (.node (.leaf (-98)) (.leaf 0))))
            (.node (.node (.node (.leaf (-780)) (.leaf 0)) (.node (.leaf 1416) (.leaf 0))) (.node (.node (.leaf (-196)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-960)) (.leaf 1144)) sdZero1) (.node (.node (.leaf 416) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-1664)) (.leaf 0)) (.node (.leaf 208) (.leaf 0))) (.node (.node (.leaf (-1272)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 416)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-544)) (.leaf 0)) (.node (.leaf (-576)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-2576)) (.leaf 0)) (.node (.leaf 192) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 960) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 1080) (.leaf (-768))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-1464)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 104) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-1880)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-656)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 416) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 1152) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-640)) (.leaf 0)) (.node (.leaf 784) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 1616) (.leaf 0)) (.node (.leaf 1168) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-3168)) (.leaf 0)) (.node (.leaf (-1952)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 1952) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 752) (.leaf 0)) (.node (.leaf (-1728)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-672)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 1568) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 528) (.leaf 0)) (.node (.leaf (-896)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 1120) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-832)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i5`. -/
theorem specDual_d4_i5_ok : checkSmallSpecDual 4 6 5 specDual_d4_i5 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `0`. -/
def specDual_d5_i0 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf 1259917593238894439) (.leaf 0))) (.node (.node (.leaf (-2546583308638086706)) (.leaf (-128404057070665318))) (.node (.leaf 236763923731482370) (.leaf (-135107988821114880)))))
                (.node (.node (.node (.leaf 678241022700365941) (.leaf (-46164767716968268))) (.node (.leaf (-4799668267280995559)) (.leaf 27021597764222976))) (.node (.node (.leaf 438706845060449060) (.leaf 0)) (.node (.leaf (-53964172355260972)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 3167788874334440016) (.leaf (-7080972911052650432))) (.node (.leaf (-55678768458237549)) (.leaf (-38280596832649216)))) (.node (.node (.leaf (-564753731190432765)) (.leaf 149125156367870952)) (.node (.leaf 2433758368082592) (.leaf 155099265834989703))))
                (.node (.node (.node (.leaf 3009841675568328870) (.leaf (-153875280973006750))) (.node (.leaf (-2656961283991396588)) (.leaf (-143037884323198746)))) (.node (.node (.leaf 2079182975357275793) (.leaf 14503336388742266)) (.node (.leaf 43855757139835470) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 1453990658110766365) (.leaf (-720476581079284017))) (.node (.leaf (-577963743864166433)) (.leaf (-86873379844858708)))) (.node (.node (.leaf (-1130370557341698148)) (.leaf (-191448708781010894))) (.node (.leaf (-1287727351342400480)) (.leaf (-129598504834919521)))))
                (.node (.node (.node (.leaf 7047584287947409820) (.leaf 175186499837147129)) (.node (.leaf 1067851155753813538) (.leaf 171811671653039942))) (.node (.node (.leaf 2548433298299953209) (.leaf 34905768648542028)) (.node (.leaf 129611851687113606) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 2671802364505319628) (.leaf 5067942509230968765)) (.node (.leaf 650826582086970576) (.leaf 29137163641275694))) (.node (.node (.leaf 452841179457188629) (.leaf 154251158773860172)) (.node (.leaf 62085412759134964) (.leaf 0))))
                (.node (.node (.node (.leaf (-1929818245673083051)) (.leaf (-142986416632592564))) (.node (.leaf 384881552658621432) (.leaf 0))) (.node (.node (.leaf (-1919301204438908125)) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-4727623088414231368)) (.leaf 5272047031944712401)) (.node (.leaf (-1610068423244366227)) (.leaf (-260924856132874377)))) (.node (.node (.leaf 855311471782782213) (.leaf 58657591611903900)) (.node (.leaf 668884706882425310) (.leaf 68657328373275669))))
                (.node (.node (.node (.leaf 5626008931947049137) (.leaf 445628679937516946)) (.node (.leaf 582061844962037217) (.leaf 596785105834628619))) (.node (.node (.leaf 2144390516936313690) (.leaf (-2592587995239701089))) (.node (.leaf 33856020378463700) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 2228644440856359199) (.leaf (-8381232295481190857))) (.node (.leaf 286171487525679841) (.leaf 127223817936795828))) (.node (.node (.leaf 2458979437505070359) (.leaf 491747723036720400)) (.node (.leaf (-138135940914318759)) (.leaf 0))))
                (.node (.node (.node (.leaf 19550932515366384) (.leaf 133808744969136964)) (.node (.leaf 255150289906158327) (.leaf 0))) (.node (.node (.leaf (-2839455677458094169)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-2175120674250417051)) (.leaf 1903720733706113443)) (.node (.leaf 81023891469739052) (.leaf (-487159357163323556)))) (.node (.node (.leaf (-2191477518383680142)) (.leaf 39716667350775679)) (.node (.leaf (-130507196885373388)) (.leaf 0))))
                (.node (.node (.node (.leaf 6992104495060891163) (.leaf 462736653450297485)) (.node (.leaf 2751113774943780165) (.leaf 0))) (.node (.node (.leaf 244949155999053355) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-1873165538798640786)) (.leaf 1060106298466427)) (.node (.leaf 3175383722637969216) (.leaf 0))) (.node (.node (.leaf 2366286153838256781) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 787284894851667253) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-10273810272665491555)) (.leaf (-3019329679102156842))) (.node (.leaf (-1646689671272372993)) (.leaf (-273471801108228522)))) (.node (.node (.leaf 161386632623379506) (.leaf 6965870075598560972)) (.node (.leaf (-110171290881064883)) (.leaf 230699059029558141))))
                (.node (.node (.node (.leaf 487686543187299201) (.leaf (-4660689798969739954))) (.node (.leaf (-304545632773940262)) (.leaf 60606121950416933))) (.node (.node (.leaf 49516691159752661) (.leaf 8987111170017183103)) (.node (.leaf (-272240094283752850)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 597718367564759977) (.leaf 1442652813162162852)) (.node (.leaf 147952661589918598) (.leaf (-167630338674885861)))) (.node (.node (.leaf 351657132114058920) (.leaf (-194735345602069062))) (.node (.leaf (-32803382368220927)) (.leaf 0))))
                (.node (.node (.node (.leaf 424465049009613658) (.leaf 24775166440471429)) (.node (.leaf 116451462256731780) (.leaf 0))) (.node (.node (.leaf (-125099921839416025)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-6643437375800318736)) (.leaf 3807491550925710054)) (.node (.leaf 457647973446930332) (.leaf (-319500334888564260)))) (.node (.node (.leaf (-1185616269730612581)) (.leaf (-53172808000028893))) (.node (.leaf (-119628262549545562)) (.leaf 0))))
                (.node (.node (.node (.leaf (-1438246019860071926)) (.leaf (-192934932490173958))) (.node (.leaf (-206093413415144282)) (.leaf 0))) (.node (.node (.leaf (-988149099413393356)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2350041870004420250)) (.leaf 79884554158799438)) (.node (.leaf 723554566609199761) (.leaf 0))) (.node (.node (.leaf 2218177854374265181) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 6108156807535383797) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-7841768459877404692)) (.leaf (-179043740815130647))) (.node (.leaf (-1266888292742776835)) (.leaf (-59857525153477100)))) (.node (.node (.leaf (-2649524322229567859)) (.leaf (-846779212605486683))) (.node (.leaf (-506049309972710182)) (.leaf 0))))
                (.node (.node (.node (.leaf 116357726677125311) (.leaf (-494367114998085155))) (.node (.leaf 12518165625247134) (.leaf 0))) (.node (.node (.leaf 72663082855536199) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-8591883831590574376)) (.leaf 255058076317078594)) (.node (.leaf (-225194808119706126)) (.leaf 0))) (.node (.node (.leaf 1695133887320833318) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2635759751791104682) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-5243850613816230863)) (.leaf 165527355296477111)) (.node (.leaf 568131631717115879) (.leaf 0))) (.node (.node (.leaf 1824773480686199304) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-2193463279210696890)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 1041814383108888480) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 11613998657252033554) (.leaf (-13488480524483100348))) (.node (.leaf 13997472332486386415) (.leaf 471528189247979894))) (.node (.node (.leaf 9202824172703674164) (.leaf 12881482433019695155)) (.node (.leaf (-256716664905801008)) (.leaf (-1078693837286308274)))))
                (.node (.node (.node (.leaf (-5971684653661393593)) (.leaf (-2744383539954529648))) (.node (.leaf 785425115746713978) (.leaf (-169506703469760280)))) (.node (.node (.leaf 3001258383257944305) (.leaf 3572730752089683423)) (.node (.leaf (-197430549386712447)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-4703320034865440538)) (.leaf 1204354659422428530)) (.node (.leaf (-436325122333561361)) (.leaf 1204354659422428530))) (.node (.node (.leaf (-581223790887439968)) (.leaf 636768044139613979)) (.node (.leaf 124434499773658222) (.leaf 0))))
                (.node (.node (.node (.leaf (-3682313118598673937)) (.leaf (-674367573568676623))) (.node (.leaf 350186157902583127) (.leaf 0))) (.node (.node (.leaf (-563500441782125569)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-268601911531712612)) (.leaf 375089641467811802)) (.node (.leaf 54048938601287318) (.leaf (-517877618877235008)))) (.node (.node (.leaf 1288306682068952106) (.leaf 507801953141360476)) sdZero1))
                (.node (.node (.node (.leaf 859830552295627248) (.leaf (-644869674063180168))) (.node (.leaf 363497499963098532) (.leaf 0))) (.node (.node (.leaf (-464086126371147908)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2692659864893201152)) (.leaf (-60887493503720220))) (.node (.leaf 263258774264691192) (.leaf 0))) (.node (.node (.leaf 302423922150012636) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 285999285777958676) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-5283296602827465914)) (.leaf 3023715321728235006)) (.node (.leaf (-78784221708383432)) (.leaf 155663742558012810))) (.node (.node (.leaf 1104881916070684504) (.leaf 296610267398386688)) (.node (.leaf (-147977495849111914)) (.leaf 0))))
                (.node (.node (.node (.leaf (-327558906726956748)) (.leaf (-1212685264387333532))) (.node (.leaf 374205772902671446) (.leaf 0))) (.node (.node (.leaf 1972040229539953476) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2193827817739017916)) (.leaf 315434872386993976)) (.node (.leaf (-425440690318825884)) (.leaf 0))) (.node (.node (.leaf (-164562544506578105)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-2548590115798109907)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 67435533155118886) (.leaf (-332526448502545044))) (.node (.leaf (-46635018087593020)) (.leaf 0))) (.node (.node (.leaf 3012838988217711753) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 3523335368747018467) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 602303689047550360) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-9566347913314849650)) (.leaf 2276806786494680492)) (.node (.leaf (-5269323351333344014)) (.leaf 542598988852118420))) (.node (.node (.leaf 4335661529869199885) (.leaf 2039230581017243512)) (.node (.leaf 15695330716969128) (.leaf 0))))
                (.node (.node (.node (.leaf 34264111512241415) (.leaf (-1458196341139789106))) (.node (.leaf 200477451396814680) (.leaf 0))) (.node (.node (.leaf 542954901683276454) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-3702357536694568)) (.leaf (-512869748152587936))) sdZero1) (.node (.node (.leaf 321405982007284056) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-258605728620505072)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 1113927674196474826) (.leaf 440322097428851334)) (.node (.leaf 445230990472998) (.leaf 0))) (.node (.node (.leaf (-887050762349636067)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1478950409061223067)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-3184670313850527044)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 5916022628063366008) (.leaf (-408007298700234484))) (.node (.leaf (-300832856430521552)) (.leaf 0))) (.node (.node (.leaf 1006526164309183288) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-6823510983035426064)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-2279851087988594412)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-2831990227439912288)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1) (.leaf 1736558940459456278)) (.node (.leaf (-2978054517675284954)) (.leaf 218378857309704242))) (.node (.node (.leaf 14803924869408105025) (.leaf (-11724911641771380))) (.node (.leaf (-71586753555259915)) (.leaf 96361479415120524))))
                (.node (.node (.node (.leaf (-350683035634589275)) (.leaf 1743076599512969770)) (.node (.leaf (-2702203523713770215)) (.leaf 151018307599226882))) (.node (.node (.leaf (-1222939210580302022)) (.leaf (-873748855483820494))) (.node (.leaf 142027036003323486) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-2180928939511753230)) (.leaf (-2135296957307398205))) (.node (.leaf 3273358071969736981) (.leaf (-807136870805949562)))) (.node (.node (.leaf 1201995795756088583) (.leaf 1524769452377850341)) (.node (.leaf (-1159941607336944122)) (.leaf 0))))
                (.node (.node (.node (.leaf (-1473917206164906777)) (.leaf (-720433963369805462))) (.node (.leaf 572292168038365897) (.leaf 0))) (.node (.node (.leaf 720433963369805462) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-3394486239966023664)) (.leaf (-3802095878075123752))) (.node (.leaf 1450724341833977692) (.leaf 341247735618106752))) (.node (.node (.leaf 1666842613654716082) (.leaf 223090091140727056)) (.node (.leaf 727832314390328000) (.leaf 0))))
                (.node (.node (.node (.leaf 4807548382196069586) (.leaf 1036615171846273092)) (.node (.leaf 4646065166878757124) (.leaf 0))) (.node (.node (.leaf (-1068005833280211348)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 7358634158360608768) (.leaf 1303246216460566560)) (.node (.leaf (-1113887143772055624)) (.leaf 0))) (.node (.node (.leaf (-554462450716419646)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-5739754069460382666)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-5996817793534173473)) (.leaf 166981187615229423)) (.node (.leaf (-2537414373701112727)) (.leaf (-629856218382185422)))) (.node (.node (.leaf 5094141971905460994) (.leaf (-171868549733480095))) (.node (.leaf 261030791167976247) (.leaf 0))))
                (.node (.node (.node (.leaf (-1278907072121216968)) (.leaf (-1848286630010033760))) (.node (.leaf 2373710869697696432) (.leaf 0))) (.node (.node (.leaf 1848286630010033760) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-5418329075769228376)) (.leaf 380651851609045348)) (.node (.leaf (-166948321841466312)) (.leaf 0))) (.node (.node (.leaf 118249402794866642) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 5156471231836966482) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-642847767842202476)) (.leaf (-319674424994426292))) (.node (.leaf 1965879733767454000) (.leaf 0))) (.node (.node (.leaf 257783564107495776) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 3043219433375765144) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 744448106628687168) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 9812049526561588265) (.leaf (-5285695068056866962))) (.node (.leaf 6280163331551440142) (.leaf 152667020986272548))) (.node (.node (.leaf (-11834360468805962954)) (.leaf 1708572682429359672)) (.node (.leaf 123885328023060672) (.leaf 0))))
                (.node (.node (.node (.leaf 4421767899202675798) (.leaf 44650986706868628)) (.node (.leaf 20529884481274665884) (.leaf 0))) (.node (.node (.leaf (-605170308669378028)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 10537255978757489030) (.leaf (-269149078440534988))) (.node (.leaf 16560603957295555308) (.leaf 0))) (.node (.node (.leaf 1017188404307073858) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1818801825903303114)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 7317426839512770542) (.leaf 86350643728494604)) (.node (.leaf 12365970780126432232) (.leaf 0))) (.node (.node (.leaf (-894428922440703092)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 572472469470357832) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 1899056041459706744) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-6728178042527063271)) (.leaf (-315982589778321262))) (.node (.leaf (-520031208178979684)) (.leaf 0))) (.node (.node (.leaf 5060447810397954972) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 154988422429456290) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1699552401508816392)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-253062110128984854)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 3504123898687008144) (.leaf (-6560891470824620356))) (.node (.leaf 9694971086835834228) (.leaf 491203868884910658))) (.node (.node (.leaf (-6531008519410603242)) (.leaf 1308821485694158838)) (.node (.leaf 420334960411583082) (.leaf 0))))
                (.node (.node (.node (.leaf 11657147964454186832) (.leaf (-857112865677559872))) (.node (.leaf 25673577638325367344) (.leaf 0))) (.node (.node (.leaf 919894188545436384) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 7340037230844759606) (.leaf (-1116915679879248480))) (.node (.leaf 2349170390795455160) (.leaf 0))) (.node (.node (.leaf 1419924231062595210) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-5166873694057849514)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 368748990271230854) (.leaf 319674424994426292)) (.node (.leaf (-1448668276526443856)) (.leaf 0))) (.node (.node (.leaf (-257783564107495776)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-2274806962587639064)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1778871021110707456)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1568913746739029446)) (.leaf 123781721773861032)) (.node (.leaf (-5182517049816809876)) (.leaf 0))) (.node (.node (.leaf 890461980945996) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3549130202919518228)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-3155286330895128152)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-4633167283708897946)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 9911823889255470700) (.leaf (-509852630865070100))) (.node (.leaf (-686309260070686582)) (.leaf 0))) (.node (.node (.leaf (-19272030829980801404)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-2939593892339308226)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1168558972020898322)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-275959874152840540)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1049657747400313968)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i0`. -/
theorem specDual_d5_i0_ok : checkSmallSpecDual 5 8 0 specDual_d5_i0 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `2`. -/
def specDual_d5_i2 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf (-1551223329419914730)) (.leaf 0))) (.node (.node (.leaf 3007997207647543664) (.leaf (-132943567081417582))) (.node (.leaf 11472518124908810) (.leaf 27021597764222976))))
                (.node (.node (.node (.leaf (-2693267018753648529)) (.leaf 135107988821114880)) (.node (.leaf 3567833916194153641) (.leaf (-137272410560812178)))) (.node (.node (.leaf (-109998530831599962)) (.leaf 0)) (.node (.leaf (-135107988821114880)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 244292316536822143) (.leaf (-410731211449307023))) (.node (.leaf (-68506509937197793)) (.leaf (-135107988821114880)))) (.node (.node (.leaf 3342277728058236760) (.leaf (-27021597764222976))) (.node (.leaf 65000747795394738) (.leaf 366733495388962244))))
                (.node (.node (.node (.leaf (-4350505374275054272)) (.leaf 116879521584143392)) (.node (.leaf 3721614027463842966) (.leaf (-130604389193744384)))) (.node (.node (.leaf (-4134014074753657403)) (.leaf (-54043195528445952))) (.node (.leaf 54043195528445952) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-8193339299610549148)) (.leaf 2188590889616954316)) (.node (.leaf (-621614182893453955)) (.leaf 146065541088063666))) (.node (.node (.leaf 480511528206952245) (.leaf 116879521584143392)) (.node (.leaf 1256471187404783257) (.leaf 1711768414702690894))))
                (.node (.node (.node (.leaf (-3507217608405886500)) (.leaf (-54043195528445952))) (.node (.leaf (-3353661861585243182)) (.leaf 358823524072059368))) (.node (.node (.leaf (-1393760422099062659)) (.leaf 97128838789943118)) (.node (.leaf (-189151184349560832)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-5992649456394508246)) (.leaf (-1539188448506937424))) (.node (.leaf (-742861588505288031)) (.leaf 108086391056891904))) (.node (.node (.leaf (-2594932929310406224)) (.leaf 99293260529640416)) (.node (.leaf 81064793292668928) (.leaf 0))))
                (.node (.node (.node (.leaf 1795112398263489884) (.leaf 162129586585337856)) (.node (.leaf (-56207617268143250)) (.leaf 0))) (.node (.node (.leaf 1746447503936286387) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 10781884496657739486) (.leaf (-6847947753935015470))) (.node (.leaf (-3701595545524373729)) (.leaf 54043195528445952))) (.node (.node (.leaf 22162157863200822) (.leaf 137272410560812178)) (.node (.leaf 2502959910643450599) (.leaf (-109319913566471239)))))
                (.node (.node (.node (.leaf (-7710305647386157904)) (.leaf 29186019503920274)) (.node (.leaf 30592462958836738) (.leaf 1165914364772807778))) (.node (.node (.leaf (-2753344837836075509)) (.leaf 3657946893351879352)) (.node (.leaf 108086391056891904) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-1759404277698514242)) (.leaf 7764479230824737586)) (.node (.leaf 1373096022829972172) (.leaf 0))) (.node (.node (.leaf (-89725967230521289)) (.leaf 74571528073577034)) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf (-4339942807677097386)) (.leaf 180817803325832553)) (.node (.leaf 308011093081890960) (.leaf 0))) (.node (.node (.leaf 1362614271970674308) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-1890220141295302885)) (.leaf (-3381836126878802337))) (.node (.leaf 364070925173552062) (.leaf (-54043195528445952)))) (.node (.node (.leaf 4249725959527886952) (.leaf 195683662121231876)) (.node (.leaf (-27021597764222976)) (.leaf 0))))
                (.node (.node (.node (.leaf 1015199320566160166) (.leaf (-189151184349560832))) (.node (.leaf (-1164545734561426952)) (.leaf 0))) (.node (.node (.leaf 2005273014055947638) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-1955169683569541683)) (.leaf 215848476178722895)) (.node (.leaf (-2022378681023881308)) (.leaf 0))) (.node (.node (.leaf (-4047146309124446529)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1181589644735596843)) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1) (.leaf (-3027578949328697140))) (.node (.leaf 9214198392103980979) (.leaf (-351280770934898688)))) (.node (.node (.leaf (-837392811990157306)) (.leaf 5386532114254193432)) (.node (.leaf 49030459093833446) (.leaf (-324259173170675712)))))
                (.node (.node (.node (.leaf (-1596032880277625765)) (.leaf (-3862252161738189306))) (.node (.leaf 227726469059563265) (.leaf 540431955284459520))) (.node (.node (.leaf (-1059594449145033950)) (.leaf (-2362618362494738698))) (.node (.leaf 135107988821114880) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-2698707752601231934)) (.leaf (-958080715777885610))) (.node (.leaf (-265535081183814066)) (.leaf (-243194379878006784)))) (.node (.node (.leaf (-3077912713299988238)) (.leaf 724196380796301242)) (.node (.leaf 108086391056891904) (.leaf 0))))
                (.node (.node (.node (.leaf (-584315880745425360)) (.leaf 362142092185964328)) (.node (.leaf 162129586585337856) (.leaf 0))) (.node (.node (.leaf 346028748380180798) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 5366756307347007213) (.leaf 7856730076922224282)) (.node (.leaf (-2155486368840903243)) (.leaf (-459367161991790592)))) (.node (.node (.leaf 2514519578930773292) (.leaf 973304340965791638)) (.node (.leaf (-286464057731014512)) (.leaf 0))))
                (.node (.node (.node (.leaf 6212251846024310437) (.leaf 145881506496553104)) (.node (.leaf 2694992643039321289) (.leaf 0))) (.node (.node (.leaf 6165692723280407706) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 5794046424249640048) (.leaf 108086391056891904)) (.node (.leaf (-390410690740563514)) (.leaf 0))) (.node (.node (.leaf (-1029036072705585522)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-13400454919842849808)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 4660616865864728938) (.leaf 108086391056891904)) (.node (.leaf 5960428811203952734) (.leaf 54043195528445952))) (.node (.node (.leaf 5715844427691065060) (.leaf 643131587503632312)) (.node (.leaf (-183764425511841720)) (.leaf 0))))
                (.node (.node (.node (.leaf (-1748300160925714772)) (.leaf 178377666674122608)) (.node (.leaf (-330933911264350796)) (.leaf 0))) (.node (.node (.leaf (-994634898297159638)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 2855445851836541890) (.leaf (-54043195528445952))) (.node (.leaf 2234186274507933700) (.leaf 0))) (.node (.node (.leaf (-3203594655152899196)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-544493334521350734)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 11536395820103742822) (.leaf 135107988821114880)) (.node (.leaf (-1373383609579176026)) (.leaf 0))) (.node (.node (.leaf 1773529408534715810) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2083243351193549648) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 4631643424299765284) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1315073003621960326)) (.leaf 22952225186034773556)) (.node (.leaf (-9230647757007092720)) (.leaf (-675539944105574400)))) (.node (.node (.leaf (-2885826481123055098)) (.leaf (-13772966115689377158))) (.node (.leaf 140582551234461408) (.leaf 0))))
                (.node (.node (.node (.leaf 6483653746898359662) (.leaf 409453998461812538)) (.node (.leaf 692314845648123648) (.leaf 837669530690912256))) (.node (.node (.leaf (-1747455969117095322)) (.leaf 5275037340739336520)) (.node (.leaf 648518346341351424) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 3497633332416132450) (.leaf (-3127751801594411044))) (.node (.leaf 1670742534724752144) (.leaf 1486187877032263680))) (.node (.node (.leaf (-1560373912464138210)) (.leaf (-3447639781842593034))) sdZero1))
                (.node (.node (.node (.leaf 4554835184447114986) (.leaf 54218802679700790)) (.node (.leaf (-2519361190242357456)) (.leaf 0))) (.node (.node (.leaf 532478573917835890) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-9377581609175298004)) (.leaf (-3743104280109187088))) (.node (.leaf (-86627159281642872)) (.leaf (-405323966463344640)))) (.node (.node (.leaf (-3764404931279895592)) (.leaf 2227071355795486760)) sdZero1))
                (.node (.node (.node (.leaf (-234672418680840148)) (.leaf (-216172782113783808))) (.node (.leaf (-1448919583046366976)) (.leaf 0))) (.node (.node (.leaf (-1298709577524789632)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 4061935749607907812) (.leaf 800050022402505888)) (.node (.leaf (-1254293836283459616)) (.leaf 0))) (.node (.node (.leaf (-931095173568881076)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3592040182633766504)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 7238173326483919940) (.leaf (-18943592713050652396))) (.node (.leaf 1854506960236593864) (.leaf 459367161991790592))) (.node (.node (.leaf (-3933243972411739860)) (.leaf (-1026645107889218252))) (.node (.leaf 421747653703384224) (.leaf 0))))
                (.node (.node (.node (.leaf (-8243000221366943348)) (.leaf (-1297036692682702848))) (.node (.leaf 659643078319299312) (.leaf 0))) (.node (.node (.leaf (-435516914838891880)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-97428838474642868)) (.leaf 216172782113783808)) (.node (.leaf 794926674291669024) (.leaf 0))) (.node (.node (.leaf (-1306560867644164696)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-207999751346361152)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 1256836920695615376) (.leaf (-729583139634020352))) (.node (.leaf 670328792419110120) (.leaf 0))) (.node (.node (.leaf (-9347886821025189824)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-6937938081061195088)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 1830783782915834000) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 4444366045051630120) (.leaf (-13499630822412447940))) (.node (.leaf 24897764594006837464) (.leaf (-27021597764222976)))) (.node (.node (.leaf (-15588077856258252132)) (.leaf 335208297997368780)) (.node (.leaf (-281165102468922816)) (.leaf 0))))
                (.node (.node (.node (.leaf 1821898749368383840) (.leaf (-1297036692682702848))) (.node (.leaf (-389251493525814720)) (.leaf 0))) (.node (.node (.leaf 2076861350273909408) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 1081141769222115776) (.leaf (-648518346341351424))) sdZero1) (.node (.node (.leaf (-544172147549676572)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 867794425728587568) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-3488957502681105888)) (.leaf 951230484161150688)) (.node (.leaf (-562330204937845632)) (.leaf 0))) (.node (.node (.leaf 3461934635572965652) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 471853816096773956) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 4308766302991677824) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-12997612375157510384)) (.leaf (-1297036692682702848))) (.node (.leaf 5384704196157521904) (.leaf 0))) (.node (.node (.leaf (-7139768915071459336)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 18572685264213670764) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 4180173736066735084) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 3087612655864909776) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-26377673224528073730)) (.leaf (-4163082127202886624))) (.node (.leaf 4543882219580539768) (.leaf 540431955284459520))) (.node (.node (.leaf (-24043142653352971848)) (.leaf (-256705178760118272))) (.node (.leaf (-7903544296989550096)) (.leaf (-256705178760118272)))))
                (.node (.node (.node (.leaf 59678438629817382188) (.leaf (-11061171405308150016))) (.node (.leaf 33478413245182402592) (.leaf (-270215977642229760)))) (.node (.node (.leaf 10228625222728074624) (.leaf (-1080863910568919040))) (.node (.leaf (-540431955284459520)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-16637969574358531832)) (.leaf (-10439674656731021568))) (.node (.leaf (-27658200379260510880)) (.leaf 567453553048682496))) (.node (.node (.leaf 6714763870471558752) (.leaf 6671318585467296192)) (.node (.leaf 810647932926689280) (.leaf 0))))
                (.node (.node (.node (.leaf 1127764663807402912) (.leaf 1026820715040473088)) (.node (.leaf (-108086391056891904)) (.leaf 0))) (.node (.node (.leaf (-1026820715040473088)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 5596354397773158884) (.leaf 16175747427399069560)) (.node (.leaf 2648331241850619164) (.leaf (-135107988821114880)))) (.node (.node (.leaf (-11429051470634343104)) (.leaf 1368293807631835144)) (.node (.leaf (-156742827747618744)) (.leaf 0))))
                (.node (.node (.node (.leaf (-32131206030843263052)) (.leaf 3167703929432454048)) (.node (.leaf (-39865220448314306804)) (.leaf 0))) (.node (.node (.leaf (-2605373724494608416)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2832671431420836736)) (.leaf (-594475150812905472))) (.node (.leaf 28181822710191909352) (.leaf 0))) (.node (.node (.leaf 183852229087469136) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 19130140638375425392) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 11083822441184709086) (.leaf (-2405888040347746440))) (.node (.leaf 7996319092912862600) (.leaf 162129586585337856))) (.node (.node (.leaf (-17393724218808211048)) (.leaf 3032508137035711752)) (.node (.leaf (-653905105179070536)) (.leaf 0))))
                (.node (.node (.node (.leaf (-5355355263622606692)) (.leaf 9731638552447877664)) (.node (.leaf (-6889190292936691440)) (.leaf 0))) (.node (.node (.leaf (-9731638552447877664)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 17602010830877036416) (.leaf (-734706487744857216))) (.node (.leaf 3842828728717941232) (.leaf 0))) (.node (.node (.leaf (-195152568216671856)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-12906623391590878976)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 11645638135019188416) (.leaf 302712137819799264)) (.node (.leaf 4192294390123768128) (.leaf 0))) (.node (.node (.leaf (-302712137819799264)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-6968313885350887520)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 5461618317234190560) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-21980218609886710622)) (.leaf 12510090988354516976)) (.node (.leaf (-47265165113809911020)) (.leaf 162129586585337856))) (.node (.node (.leaf 9679153597747817688) (.leaf 4384729471730016976)) (.node (.leaf 1107885508333142016) (.leaf 0))))
                (.node (.node (.node (.leaf (-56345852381466037928)) (.leaf 1967453288677440384)) (.node (.leaf (-71329327266829259732)) (.leaf 0))) (.node (.node (.leaf (-842792878801749120)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-22189890247771365184)) (.leaf 735057702047366880)) (.node (.leaf (-41403927181784613224)) (.leaf 0))) (.node (.node (.leaf 2314137532955266704) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-7650103826138289040)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-10633731343548643172)) (.leaf 951230484161150688)) (.node (.leaf (-36238144768482216696)) (.leaf 0))) (.node (.node (.leaf 2844147184866797664) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-14637152021352485296)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-18934315235503510344)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 12361720449541105994) (.leaf 54043195528445952)) (.node (.leaf (-1026820715040473088)) (.leaf 0))) (.node (.node (.leaf (-18842819409005832856)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3777150497517896756)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 3367509036247348608) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 4251726253723649820) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-10792205711253919300)) (.leaf 31502349377826769296)) (.node (.leaf (-45037853608243926600)) (.leaf 216172782113783808))) (.node (.node (.leaf (-22322275145953883552)) (.leaf (-983726644338720144))) (.node (.leaf 594475150812905472) (.leaf 0))))
                (.node (.node (.node (.leaf (-98842083269310282552)) (.leaf 1837468647967162368)) (.node (.leaf (-129426383520621207336)) (.leaf 0))) (.node (.node (.leaf (-2962129057842853632)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-18733397436181710336)) (.leaf 86539355706015456)) (.node (.leaf (-1555678399201253264)) (.leaf 0))) (.node (.node (.leaf (-713686273847745264)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 18926918463169828640) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-14076628995239507564)) (.leaf (-302712137819799264))) (.node (.leaf (-5927883241580943264)) (.leaf 0))) (.node (.node (.leaf 302712137819799264) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 6527214146609356368) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1990440614319840288)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1019607432915743300) (.leaf 0)) (.node (.leaf 7618445130582473248) (.leaf 0))) (.node (.node (.leaf (-1124660409875691264)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 4802321905982460928) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-785226488646614976)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-1107113501185070556)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 3764605089368635540) (.leaf 243194379878006784)) (.node (.leaf (-1486187877032263680)) (.leaf 0))) (.node (.node (.leaf 39042888063928595856) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-21317559031635164456)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 4412261198901677504) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 3115224506218974656) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 6230449012437949312) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i2`. -/
theorem specDual_d5_i2_ok : checkSmallSpecDual 5 8 2 specDual_d5_i2 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `3`. -/
def specDual_d5_i3 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf (-32400152899776843302)) (.leaf 0))) (.node (.node (.leaf 51099158587412694584) (.leaf (-40532396646334464))) (.node (.leaf (-13620082418848323092)) (.leaf (-40532396646334464)))))
                (.node (.node (.node (.leaf 875353686759380032) (.leaf 54043195528445952)) (.node (.leaf 130232770905988746456) (.leaf (-81064793292668928)))) (.node (.node (.leaf (-27186121642168200232)) (.leaf 0)) (.node (.leaf 27021597764222976) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-192712161456118975767)) (.leaf 113496451355291679396)) (.node (.leaf (-38188761334546696525)) (.leaf 0))) (.node (.node (.leaf 39557940006935033900) (.leaf 81064793292668928)) (.node (.leaf 0) (.leaf 7284373808278276267))))
                (.node (.node (.node (.leaf (-123351438019662476771)) (.leaf 0)) (.node (.leaf (-10097900923214763858)) (.leaf 0))) (.node (.node (.leaf (-107167956069872772832)) (.leaf (-27021597764222976))) (.node (.leaf 324259173170675712) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 85041210644320658628) (.leaf (-67754871933965727139))) (.node (.leaf (-6078951948471647726)) (.leaf 162129586585337856))) (.node (.node (.leaf 23870405107305711099) (.leaf (-108086391056891904))) (.node (.leaf 33950475333937347771) (.leaf 15763252562634518091))))
                (.node (.node (.node (.leaf (-200794163699568387494)) (.leaf (-54043195528445952))) (.node (.leaf (-18249112827407465611)) (.leaf 190385549783372968))) (.node (.node (.leaf (-45972990395111550427)) (.leaf (-108086391056891904))) (.node (.leaf 54043195528445952) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-162094619659934009813)) (.leaf (-141399829181811677908))) (.node (.leaf 56034765110421012004) (.leaf 189151184349560832))) (.node (.node (.leaf 118406229679453411421) (.leaf (-135107988821114880))) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf 62505671091585104401) (.leaf 189151184349560832)) (.node (.leaf (-54043195528445952)) (.leaf 0))) (.node (.node (.leaf 54289332080229209511) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1) (.leaf (-122145672198988000462))) (.node (.leaf 113967925665693543221) (.leaf 27021597764222976))) (.node (.node (.leaf (-20684954125787039367)) (.leaf 162129586585337856)) (.node (.leaf 43027732920062468640) (.leaf 9049418220989454652))))
                (.node (.node (.node (.leaf (-232532338007523446040)) (.leaf 135107988821114880)) (.node (.leaf 24318765830280065705) (.leaf (-5028003174075835752)))) (.node (.node (.leaf (-102140867458615762644)) (.leaf 360052724987000912068)) (.node (.leaf 108086391056891904) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-83040512366227753567)) (.leaf 220923386436964079046)) (.node (.leaf 57435360963012273636) (.leaf (-27021597764222976)))) (.node (.node (.leaf (-40244660067674887538)) (.leaf 54043195528445952)) (.node (.leaf (-162129586585337856)) (.leaf 0))))
                (.node (.node (.node (.leaf (-103433716152396215334)) (.leaf 27021597764222976)) (.node (.leaf 1217206264823846056) (.leaf 0))) (.node (.node (.leaf 24047872978322381199) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 132449874247460356286) (.leaf (-180786750493204236788))) (.node (.leaf 44298009032403576929) (.leaf 0))) (.node (.node (.leaf 104585873246867984036) (.leaf 1494211252352042564)) (.node (.leaf 270215977642229760) (.leaf 0))))
                (.node (.node (.node (.leaf (-287066340181571752255)) (.leaf (-81064793292668928))) (.node (.leaf (-112309423506204875575)) (.leaf 0))) (.node (.node (.leaf 4666222518028080417) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 120673059407408714538) (.leaf (-54043195528445952))) (.node (.leaf (-91362161071502079228)) (.leaf 0))) (.node (.node (.leaf (-111293299399793425689)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 57821991389469914285) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 478474868275116023736) (.leaf 246664925326021755842)) (.node (.leaf 79952645062424654788) (.leaf 54043195528445952))) (.node (.node (.leaf 4267292103913809904) (.leaf (-450208347481947107650))) (.node (.leaf 5973700684464857448) (.leaf 270215977642229760))))
                (.node (.node (.node (.leaf (-32585458171046634492)) (.leaf (-118194986246400369070))) (.node (.leaf 22176064803801930828) (.leaf (-81064793292668928)))) (.node (.node (.leaf (-5489876460142896248)) (.leaf 12387269948477720270)) (.node (.leaf 459367161991790592) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-48755714032290284016)) (.leaf (-231219201673050690052))) (.node (.leaf (-13939491472396519700)) (.leaf 0))) (.node (.node (.leaf (-51228154786673939260)) (.leaf (-1988623387427835012))) (.node (.leaf 945755921747804160) (.leaf 0))))
                (.node (.node (.node (.leaf (-22230543686312892200)) (.leaf (-3703096301436408))) (.node (.leaf 459367161991790592) (.leaf 0))) (.node (.node (.leaf 1685063510769488232) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 323042602759321072246) (.leaf (-614155193718347862148))) (.node (.leaf 8868423530142674160) (.leaf (-351280770934898688)))) (.node (.node (.leaf 45442467002227361238) (.leaf (-4071137963423722372))) (.node (.leaf (-380153916849839868)) (.leaf 0))))
                (.node (.node (.node (.leaf 94847190694241535994) (.leaf 675539944105574400)) (.node (.leaf 67319518819505676872) (.leaf 0))) (.node (.node (.leaf 47810593578215708106) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 176854954111959391672) (.leaf 189151184349560832)) (.node (.leaf (-27468964849684918496)) (.leaf 0))) (.node (.node (.leaf (-91467597803233856276)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-322313107039317113548)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 146116386965523278204) (.leaf (-640792049040419472512))) (.node (.leaf 74967846936783635660) (.leaf 0))) (.node (.node (.leaf (-49581379244554059876)) (.leaf (-3697155873742943184))) (.node (.leaf 652221442642787832) (.leaf 0))))
                (.node (.node (.node (.leaf (-30566126102296606692)) (.leaf (-275153439377478304))) (.node (.leaf (-21058939508199899820)) (.leaf 0))) (.node (.node (.leaf (-325343064521654480)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 202811152820618051976) (.leaf (-918734323983581184))) (.node (.leaf 38100376644548258588) (.leaf 0))) (.node (.node (.leaf (-95173586064026214640)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-133791117337740373092)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 9315878550271673288) (.leaf 243194379878006784)) (.node (.leaf (-11798883722731638196)) (.leaf 0))) (.node (.node (.leaf (-10997293808067361492)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 62473568059505599180) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-69264242216874157832)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-544245150590876015988)) (.leaf 639294496025656486692)) (.node (.leaf (-590948276541072120420)) (.leaf (-999799117276250112)))) (.node (.node (.leaf (-436905167899322438428)) (.leaf (-574088991303039806500))) (.node (.leaf 2988422504704085128) (.leaf 2377900603251621888))))
                (.node (.node (.node (.leaf 218454606671288378440) (.leaf 73983351922937020720)) (.node (.leaf 16848436752221779592) (.leaf (-756604737398243328)))) (.node (.node (.leaf (-124552223573958406688)) (.leaf 7431208268720606432)) (.node (.leaf (-135107988821114880)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 106792724272106228116) (.leaf (-20604392584127315992))) (.node (.leaf 31525887942552130084) (.leaf 0))) (.node (.node (.leaf (-42898895216825123984)) (.leaf 22972733404789186088)) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf 166345866638827967880) (.leaf 466773354594663408)) (.node (.leaf (-33454913489999364536)) (.leaf 0))) (.node (.node (.leaf 52968111558529574352) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-60978405715498574376)) (.leaf (-57664290118287432752))) (.node (.leaf (-5162493980180044568)) (.leaf 135107988821114880))) (.node (.node (.leaf (-39071185611888831384)) (.leaf 447157949433313248)) sdZero1))
                (.node (.node (.node (.leaf 143345600665998487792) (.leaf (-5647648374502246000))) (.node (.leaf (-21687905924664960584)) (.leaf 0))) (.node (.node (.leaf (-19403400773711115280)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 65122504609691508152) (.leaf 5343139048272564464)) (.node (.leaf (-19023742593131551168)) (.leaf 0))) (.node (.node (.leaf (-34347154175692471768)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-67939920566632862816)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 270751417549692067404) (.leaf (-351556797392009268516))) (.node (.leaf 32805777960941107044) (.leaf (-27021597764222976)))) (.node (.node (.leaf (-28939541885080692420)) (.leaf 22466729239871822372)) (.node (.leaf 8424835558827795864) (.leaf 0))))
                (.node (.node (.node (.leaf (-83482661536744043872)) (.leaf 1405123083739594752)) (.node (.leaf 10274647861133079592) (.leaf 0))) (.node (.node (.leaf (-56360623664263191984)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-19505056676503136788)) (.leaf 0)) (.node (.leaf 22314957317694243644) (.leaf 0))) (.node (.node (.leaf 29410157800129455232) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 14858802571850007008) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-12367692730535229048)) (.leaf 567453553048682496)) (.node (.leaf 6905454256862248528) (.leaf 0))) (.node (.node (.leaf (-158506119545475954680)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 8607033635806263024) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-61338305695789310528)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 253766020393372161956) (.leaf (-289212833974315691720))) (.node (.leaf 361364902235506440016) (.leaf (-1026820715040473088)))) (.node (.node (.leaf (-116381450517567749040)) (.leaf 4167497882859398984)) (.node (.leaf (-5544499445180602640)) (.leaf 0))))
                (.node (.node (.node (.leaf 198336948840166252280) (.leaf (-54043195528445952))) (.node (.leaf (-5328326663066818832)) (.leaf 0))) (.node (.node (.leaf 27713978114312958560) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 97855576326362943392) (.leaf 2918332558536081408)) sdZero1) (.node (.node (.leaf (-58150075463915773384)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 85662290901677796064) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 74966095105085246336) (.leaf 3728980491462770688)) (.node (.leaf (-9403784905508883680)) (.leaf 0))) (.node (.node (.leaf 61222399154385239496) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 21245359935384989336) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 144287690132352881216) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-111812851983708197876)) (.leaf (-27021597764222976))) (.node (.leaf 70765409344025573704) (.leaf 0))) (.node (.node (.leaf (-13157524314910102056)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 170669721410884699728) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 54150130135642026152) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 43719641337810234320) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-49380704919877151196)) (.leaf (-84027245344428926288))) (.node (.leaf 88348903174801619368) (.leaf (-135107988821114880)))) (.node (.node (.leaf (-655301444191579460480)) (.leaf 13510798882111488)) (.node (.leaf 9702222052647113984) (.leaf 13510798882111488))))
                (.node (.node (.node (.leaf 42913046433610153848) (.leaf (-127373566865127000208))) (.node (.leaf 107744131355950613968) (.leaf (-189151184349560832)))) (.node (.node (.leaf 116257546377001571952) (.leaf 783626335162466304)) (.node (.leaf 216172782113783808) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 80017382895499044536) (.leaf (-50003643935947067152))) (.node (.leaf (-82859347183083113104)) (.leaf (-108086391056891904)))) (.node (.node (.leaf 9398847443773635168) (.leaf 4699423721886817600)) sdZero1))
                (.node (.node (.node (.leaf 119402634938797607392) (.leaf (-486388759756013568))) (.node (.leaf 405323966463344640) (.leaf 0))) (.node (.node (.leaf 486388759756013568) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 18183408716051556672) (.leaf 279184588058763381820)) (.node (.leaf (-181518612421877568292)) (.leaf (-1107885508333142016)))) (.node (.node (.leaf (-210678635262524778960)) (.leaf (-18369669602338045132))) (.node (.leaf 215555599396877740) (.leaf 0))))
                (.node (.node (.node (.leaf (-200768879535550666560)) (.leaf 17365550206043452544)) (.node (.leaf (-208933381113742893248)) (.leaf 0))) (.node (.node (.leaf (-6276551315682247264)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-165882420185934235032)) (.leaf (-405323966463344640))) (.node (.leaf 281816522630502209360) (.leaf 0))) (.node (.node (.leaf 5243558773472713496) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 105013732071493229464) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 323295674306697690240) (.leaf (-6143912057728756656))) (.node (.leaf 347098176571944791424) (.leaf 432345564227567616))) (.node (.node (.leaf (-293538809662391754032)) (.leaf (-6497661559531279616))) (.node (.leaf 513410357520236544) (.leaf 0))))
                (.node (.node (.node (.leaf (-282518051961204761616)) (.leaf 148718832576893747056)) (.node (.leaf (-346466593703116246496)) (.leaf 0))) (.node (.node (.leaf (-148718832576893747056)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 5615381110121375152) (.leaf 9892642396132521520)) (.node (.leaf (-48590326434657283040)) (.leaf 0))) (.node (.node (.leaf (-20599635821493168728)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 9325484832736056552) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 214557695686794636384) (.leaf 6841536137863305488)) (.node (.leaf 14459923045943326336) (.leaf 0))) (.node (.node (.leaf (-3471108168158662288)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-139555002768040680432)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 180636805224453995984) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-400115092575160973594)) (.leaf 241346486644728096544)) (.node (.leaf (-355388351476435014600)) (.leaf 486388759756013568))) (.node (.node (.leaf 525299341357017924216) (.leaf 5524884040019252480)) (.node (.leaf (-945755921747804160)) (.leaf 0))))
                (.node (.node (.node (.leaf 270215977642229760) (.leaf (-2169134013740710896))) (.node (.leaf (-527757557324080778416)) (.leaf 0))) (.node (.node (.leaf 24779477358690689072) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-334780027120622171352)) (.leaf (-1188950301625810944))) (.node (.leaf (-520430446515006998352)) (.leaf 0))) (.node (.node (.leaf 37449306939148760456) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-91842302844041208408)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-5253543810404608854)) (.leaf 6193017791521954064)) (.node (.leaf (-179634325026224507896)) (.leaf 0))) (.node (.node (.leaf 57244466654884300584) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-153392704587234290504)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-45195805485622770344)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 77389815814083112394) (.leaf 1053842312804696064)) (.node (.leaf 1080863910568919040) (.leaf 0))) (.node (.node (.leaf (-285976196501151469128)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-130238993761176661688)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-73939612931506019488)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-130941739912384159446)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-315454681430252344150)) (.leaf 371989801281105720864)) (.node (.leaf 105065625125775591248) (.leaf (-1053842312804696064)))) (.node (.node (.leaf 193929219290476851656) (.leaf 40980630130004929376)) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf (-682368175514430906112)) (.leaf (-764010930001116144))) (.node (.leaf (-1384036685206431634016)) (.leaf 0))) (.node (.node (.leaf (-21413986850721294416)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-390668057863668641488)) (.leaf 216172782113783808)) (.node (.leaf (-159533473208323449168)) (.leaf 0))) (.node (.node (.leaf (-10822486009020411928)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 309654227267496509896) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-147029031706151168010)) (.leaf (-6841536137863305488))) (.node (.leaf (-185784504849298918464)) (.leaf 0))) (.node (.node (.leaf 3471108168158662288) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 78279282715733179024) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 162012358382257188272) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-34001447932687177962)) (.leaf (-6740855939409286400))) (.node (.leaf (-58653348034279160224)) (.leaf 0))) (.node (.node (.leaf (-18807569811017767360)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 160566401120175866432) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 53741548454783577408) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 121832674326022922646) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-422301232096215865428)) (.leaf 405323966463344640)) sdZero1) (.node (.node (.leaf 1024985529532022394160) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 339985075030079596408) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 46797915405892737504) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 46635785819307399648) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 93703917202842366912) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i3`. -/
theorem specDual_d5_i3_ok : checkSmallSpecDual 5 8 3 specDual_d5_i3 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `4`. -/
def specDual_d5_i4 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf (-3360783831223012677)) (.leaf 0))) (.node (.node (.leaf 3659437128555653166) (.leaf 135107988821114880)) (.node (.leaf (-3332346511532601948)) (.leaf 135107988821114880))))
                (.node (.node (.node (.leaf (-4751577803186696560)) (.leaf 65302194596872192)) (.node (.leaf 8596981929530573732) (.leaf 65302194596872192))) (.node (.node (.leaf (-6412491443932456120)) (.leaf 0)) (.node (.leaf 382805968326492160) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-2054303058527946167)) (.leaf 20913599738048797542)) (.node (.leaf (-2811299238895821719)) (.leaf 130604389193744384))) (.node (.node (.leaf (-2829216938298931454)) (.leaf (-135107988821114880))) (.node (.leaf (-135107988821114880)) (.leaf 524140648361130535))))
                (.node (.node (.node (.leaf (-9303408693375191737)) (.leaf 81064793292668928)) (.node (.leaf 8108842482355524758) (.leaf 81064793292668928))) (.node (.node (.leaf 575166966772783904) (.leaf 81064793292668928)) (.node (.leaf 103582791429521408) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 1) (.leaf (-8976471728769576894))) (.node (.leaf 6518803581109043694) (.leaf 189151184349560832))) (.node (.node (.leaf 534196671959564470) (.leaf 135107988821114880)) (.node (.leaf 1672245913592823413) (.leaf 6275684080365622189))))
                (.node (.node (.node (.leaf (-14138541489069076745)) (.leaf 195906583790616576)) (.node (.leaf 880488999085658590) (.leaf 991819882597357736))) (.node (.node (.leaf (-2591119080659029752)) (.leaf (-150870587516911616))) (.node (.leaf (-376050568885436416)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-3259979803018866890)) (.leaf 2646921005092327260)) (.node (.leaf (-3829296862138596228)) (.leaf (-54043195528445952)))) (.node (.node (.leaf (-6264705393155673177)) (.leaf 108086391056891904)) (.node (.leaf (-4503599627370496)) (.leaf 0))))
                (.node (.node (.node (.leaf 13289915175032051302) (.leaf (-103921984257549335))) (.node (.leaf 9346392082768919) (.leaf 0))) (.node (.node (.leaf 12128841753605167169) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 14188595602355116636) (.leaf (-9201322291195661723))) (.node (.leaf 15122762399121907771) (.leaf (-229683580995895296)))) (.node (.node (.leaf (-4849695770549001626)) (.leaf (-4164406799342569))) (.node (.leaf (-9796488403544121736)) (.leaf 1361976597834814916))))
                (.node (.node (.node (.leaf (-12195288655411690254)) (.leaf 70144987052270615)) (.node (.leaf (-7001390044855547298)) (.leaf (-2974425327953740899)))) (.node (.node (.leaf (-236263456657780524)) (.leaf (-5601912912722890362))) (.node (.leaf 355089243551964808) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 6568023036445685136) (.leaf 27676670015055821651)) (.node (.leaf (-512128851261142505)) (.leaf (-436849163854938112)))) (.node (.node (.leaf (-15801784393640333020)) (.leaf 70144987052270615)) (.node (.leaf (-247697979505377280)) (.leaf 0))))
                (.node (.node (.node (.leaf 3131362057561147432) (.leaf (-69805794224242688))) (.node (.leaf (-18014398509481984)) (.leaf 0))) (.node (.node (.leaf 10482692003863293598) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 5082269778861120272) (.leaf 12084690426020192594)) (.node (.leaf (-1813715146699482591)) (.leaf (-90071992547409920)))) (.node (.node (.leaf (-3053439771350363107)) (.leaf 160739332564729104)) (.node (.leaf 304854520640584976) (.leaf 0))))
                (.node (.node (.node (.leaf (-18477391968914118315)) (.leaf (-40515655292085942))) (.node (.leaf (-5348859226301182184)) (.leaf 0))) (.node (.node (.leaf (-7179019941086886932)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 2538302787048311230) (.leaf 243194379878006784)) (.node (.leaf (-4868966506672660527)) (.leaf 0))) (.node (.node (.leaf (-3342968856733623471)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 5833317264030128261) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 15449139889054919328) (.leaf (-5901927431695044128))) (.node (.leaf (-17812403435271525388)) (.leaf 517913957147607040))) (.node (.node (.leaf (-3378727323813174632)) (.leaf (-38441448016068317796))) (.node (.leaf (-8276099003633920144)) (.leaf 292733975779082240))))
                (.node (.node (.node (.leaf 1138286391208140160) (.leaf 27088637857746233880)) (.node (.leaf (-2503238988371326896)) (.leaf (-671036344478203904)))) (.node (.node (.leaf (-2122522169504522108)) (.leaf (-701171287849188620))) (.node (.leaf (-463870761619161088)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-412091082434637280)) (.leaf 16747871554606243752)) (.node (.leaf 6518866351574424776) (.leaf (-252201579132747776)))) (.node (.node (.leaf 9030586923796044040) (.leaf 4897076982779450352)) (.node (.leaf (-274719577269600256)) (.leaf 0))))
                (.node (.node (.node (.leaf 993899300504754464) (.leaf 1505230240117594280)) (.node (.leaf (-54043195528445952)) (.leaf 0))) (.node (.node (.leaf 1543391089954424112) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 18998022687094287116) (.leaf (-39431680155794912920))) (.node (.leaf (-4131576094865325672)) (.leaf 616993148949757952))) (.node (.node (.leaf 7205314098475359968) (.leaf (-21490033561003864))) (.node (.leaf 122987443959612144) (.leaf 0))))
                (.node (.node (.node (.leaf (-5524374702130499708)) (.leaf (-22517998136852480))) (.node (.leaf (-10984128985355160020)) (.leaf 0))) (.node (.node (.leaf (-12575282263147287020)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 1016330935383072364) (.leaf 472877960873902080)) (.node (.leaf 11132984643983283724) (.leaf 0))) (.node (.node (.leaf (-91298638171426444)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2547321310506587300) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 17194304055722335472) (.leaf (-129478489286901760))) (.node (.leaf (-15049074685856105540)) (.leaf (-145241087982698496)))) (.node (.node (.leaf (-9795591147778779700)) (.leaf 1328894727639840560)) (.node (.leaf (-319060446533000840)) (.leaf 0))))
                (.node (.node (.node (.leaf 15815642573432592112) (.leaf (-1026125588030168712))) (.node (.leaf 7741944625240452764) (.leaf 0))) (.node (.node (.leaf (-803077659479509776)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 26089071877413295144) (.leaf (-1342072688956407808))) (.node (.leaf (-5163912479802678476)) (.leaf 0))) (.node (.node (.leaf (-1367124452375681628)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3766792316463159772)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 7634004350948530012) (.leaf 36028797018963968)) (.node (.leaf (-2181393331073827216)) (.leaf 0))) (.node (.node (.leaf (-13743355135568782284)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1285110761144439700)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 7017889315656853068) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-28576953302749407144)) (.leaf 21476276074143627216)) (.node (.leaf (-57266957416042633456)) (.leaf (-2630102182384369664)))) (.node (.node (.leaf (-83876079527086819896)) (.leaf (-63291604830170949000))) (.node (.leaf (-674149690084965648)) (.leaf 2202260217784172544))))
                (.node (.node (.node (.leaf 44825442273929709080) (.leaf 9988741185092280752)) (.node (.leaf 5222726409970734816) (.leaf (-9007199254740992)))) (.node (.node (.leaf 19657511801522888264) (.leaf 17827762766260697624)) (.node (.leaf 162824713595642232) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 3597524465654301832) (.leaf (-11695979343604859872))) (.node (.leaf 3585863816083547536) (.leaf 1360087087465889792))) (.node (.node (.leaf 29196880098026875908) (.leaf (-1055203114946088920))) (.node (.leaf 503012904244886800) (.leaf 0))))
                (.node (.node (.node (.leaf (-21788417316719731156)) (.leaf 90767119557714296)) (.node (.leaf (-2145074224769748952)) (.leaf 0))) (.node (.node (.leaf (-11590148720815989800)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 28048539401624496728) (.leaf 14062427078465752624)) (.node (.leaf 292733975779082240) (.leaf 666532744850833408))) (.node (.node (.leaf 14985619304418543788) (.leaf 10823755188640591296)) sdZero1))
                (.node (.node (.node (.leaf (-2789183320163555084)) (.leaf 2222663383010896000)) (.node (.leaf (-1049671550742869808)) (.leaf 0))) (.node (.node (.leaf 12122401148724719504) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-4052422308957972808)) (.leaf (-2477645470184861280))) (.node (.leaf (-2207429492542631520)) (.leaf 0))) (.node (.node (.leaf 15829239893229036800) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 17417322855023885408) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 19525619756864654696) (.leaf 89982319252500607792)) (.node (.leaf 4606095550465737000) (.leaf (-256705178760118272)))) (.node (.node (.leaf 18801933296463110848) (.leaf (-1057288495977002048))) (.node (.leaf 492615450969537056) (.leaf 0))))
                (.node (.node (.node (.leaf 33412347130340629272) (.leaf 2699379268381080096)) (.node (.leaf 1974632565939974480) (.leaf 0))) (.node (.node (.leaf 9291952108715643984) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 13916856249251056424) (.leaf (-2128479532160091616))) (.node (.leaf 1835716104501793480) (.leaf 0))) (.node (.node (.leaf 2591980112739512972) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 1987007342304104060) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 3082958601270997944) (.leaf 842173130318282752)) (.node (.leaf 704284633455950368) (.leaf 0))) (.node (.node (.leaf 35216696710662726660) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 17536068301084940396) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-9344546584693856088)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-6973591586477523456)) (.leaf 88592545279986562880)) (.node (.leaf (-59584176450853520816)) (.leaf (-1819454249457680384)))) (.node (.node (.leaf 31067635864522639544) (.leaf 6437308055340159984)) (.node (.leaf (-663752236809615904)) (.leaf 0))))
                (.node (.node (.node (.leaf 9536298250247139576) (.leaf 487779013776622320)) (.node (.leaf 2315515883599523424) (.leaf 0))) (.node (.node (.leaf (-16109085331644241184)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-13519740605502824000)) (.leaf 1348299380169931296)) sdZero1) (.node (.node (.leaf 16267884697747704240) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-18422204000399292992)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-13376262537954573408)) (.leaf (-2679974615850989360))) (.node (.leaf (-1569308599476629840)) (.leaf 0))) (.node (.node (.leaf (-6855542824243132264)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-6411305628195466072)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-9402734810545315376)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-10230701695026699728)) (.leaf (-445856363109679104))) (.node (.leaf 5446516137318650864) (.leaf 0))) (.node (.node (.leaf 4476342129008352456) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-12178341509883725848)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 5253617348974382096) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 21791971719794566656) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 25439696009283997696) (.leaf (-5013837735525539008))) (.node (.leaf 68999896720587233760) (.leaf (-378302368699121664)))) (.node (.node (.leaf (-66995877430468994560)) (.leaf (-646266546527666176))) (.node (.leaf (-4905623717270991680)) (.leaf (-646266546527666176)))))
                (.node (.node (.node (.leaf (-143858781192209243008)) (.leaf (-12778983102050475040))) (.node (.leaf (-59677809943256307920)) (.leaf 445856363109679104))) (.node (.node (.leaf 12738450705404140576) (.leaf 828662331436171264)) (.node (.leaf (-279223176896970752)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 45339286197504451216) (.leaf (-149646752279074984))) (.node (.leaf 1731758720591892584) (.leaf 598978750440275968))) (.node (.node (.leaf (-7233720610495217504)) (.leaf (-9428334431166041912))) (.node (.leaf 1784120579449020792) (.leaf 0))))
                (.node (.node (.node (.leaf (-33187100347243259776)) (.leaf (-981784718766768128))) (.node (.leaf 4098275660907151360) (.leaf 0))) (.node (.node (.leaf 981784718766768128) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-1277405902263987040)) (.leaf 15270139371117447808)) (.node (.leaf (-2359320202693197520)) (.leaf (-63050394783186944)))) (.node (.node (.leaf (-13224506627594609904)) (.leaf 4659776456549422816)) (.node (.leaf (-517913957147607040)) (.leaf 0))))
                (.node (.node (.node (.leaf (-63999748189284432)) (.leaf (-163852678171490848))) (.node (.leaf 18199725568053022320) (.leaf 0))) (.node (.node (.leaf 1491357151790722656) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 31733203633744653232) (.leaf (-860187528827764736))) (.node (.leaf (-21961584239756613872)) (.leaf 0))) (.node (.node (.leaf 2223720799465960512) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-24323220763238461792)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-21068151106787734728)) (.leaf (-5665802265039196416))) (.node (.leaf (-142535782791973015280)) (.leaf 324259173170675712))) (.node (.node (.leaf 66732328668428698896) (.leaf 4147423515484250784)) (.node (.leaf (-612489549322387456)) (.leaf 0))))
                (.node (.node (.node (.leaf 28736203610889175504) (.leaf 16491280545265940704)) (.node (.leaf 116763454980649649728) (.leaf 0))) (.node (.node (.leaf (-16491280545265940704)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-52912355247996797488)) (.leaf 1808332217292810368)) (.node (.leaf (-38049012490993190288)) (.leaf 0))) (.node (.node (.leaf 1996817726511282720) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 9088243162151438624) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-16757154798733990880)) (.leaf 684547143360315392)) (.node (.leaf 1174727986219455840) (.leaf 0))) (.node (.node (.leaf (-1168155395075111456)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 17773045859239399104) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-33988678932321935296)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 27857115896841833608) (.leaf (-12492142979919372048))) (.node (.leaf (-433196853194768592)) (.leaf 220676381741154304))) (.node (.node (.leaf 82265087012329033280) (.leaf 31522396298567207984)) (.node (.leaf (-366181823837618928)) (.leaf 0))))
                (.node (.node (.node (.leaf 140033776140957421040) (.leaf 660971728768398400)) (.node (.leaf 69298634660500432992) (.leaf 0))) (.node (.node (.leaf (-18014398509481984)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-18994880140927430976)) (.leaf (-1486853552163352160))) (.node (.leaf 24476149571892764176) (.leaf 0))) (.node (.node (.leaf 8021850545285054304) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 58976463865964887424) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-39319962525884141304)) (.leaf (-360287970189639680))) (.node (.leaf 4687431175791266096) (.leaf 0))) (.node (.node (.leaf 6437308055340159984) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 39506359090937966464) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-10735720726839731616)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 8020265726738034800) (.leaf 130604389193744384)) (.node (.leaf 85568392920039424) (.leaf 0))) (.node (.node (.leaf 67849221376016581904) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 34307635286200218864) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 23985393477475728064) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 2519092759194465672) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-30235312142980998592)) (.leaf (-15074761495554363488))) (.node (.leaf (-119331434385219163984)) (.leaf (-594475150812905472)))) (.node (.node (.leaf 157238944095087308064) (.leaf 45238460960676290432)) (.node (.leaf (-225179981368524800)) (.leaf 0))))
                (.node (.node (.node (.leaf 251172958821775458176) (.leaf 1528443365264751136)) (.node (.leaf 214822033368216442368) (.leaf 0))) (.node (.node (.leaf (-4183452312503214752)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-20686198972367347104)) (.leaf (-918734323983581184))) (.node (.leaf (-11745436335225319568)) (.leaf 0))) (.node (.node (.leaf 6375647914577581792) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-23730135662509893504)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 19343200557303875096) (.leaf (-684547143360315392))) (.node (.leaf 35669680014579130144) (.leaf 0))) (.node (.node (.leaf 1168155395075111456) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 10454084930952831872) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-39700137069275236672)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 4801613230740669368) (.leaf 967216503429592128)) (.node (.leaf 25393701196575057632) (.leaf 0))) (.node (.node (.leaf (-3138617198953259680)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-12819940696737239808)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-7954310869761271616)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 14839494322139222584) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-29336014350075651608)) (.leaf (-85568392920039424))) (.node (.leaf (-157625986957967360)) (.leaf 0))) (.node (.node (.leaf 4935573390648876640) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 127576585685858474080) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-5198540882630267856)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-3512138692842005120)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-9036329002663557440)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i4`. -/
theorem specDual_d5_i4_ok : checkSmallSpecDual 5 8 4 specDual_d5_i4 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `5`. -/
def specDual_d5_i5 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf (-198657172079518038382)) (.leaf 0))) (.node (.node (.leaf 390505889838689460843) (.leaf 0)) (.node (.leaf (-6808454320346615921)) (.leaf 0))))
                (.node (.node (.node (.leaf (-425812307204712747361)) (.leaf (-27021597764222976))) (.node (.leaf 368978510699944744023) (.leaf (-27021597764222976)))) (.node (.node (.leaf (-13670951836221677794)) (.leaf 0)) (.node (.leaf (-108086391056891904)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 1) (.leaf (-184782997123627099464))) (.node (.leaf (-74302786138624394653)) (.leaf (-108086391056891904)))) (.node (.node (.leaf 316234995740543193542) (.leaf 54043195528445952)) (.node (.leaf 297237575406452736) (.leaf (-46134605928550637680)))))
                (.node (.node (.node (.leaf (-560597982629597050967)) (.leaf 81064793292668928)) (.node (.leaf 205689348566951531909) (.leaf 27021597764222976))) (.node (.node (.leaf (-607261627520371637296)) (.leaf (-54043195528445952))) (.node (.leaf (-513410357520236544)) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-718011140769783058576)) (.leaf (-179737288984939038500))) (.node (.leaf (-142342482561767556074)) (.leaf 81064793292668928))) (.node (.node (.leaf 60345872079432217239) (.leaf 216172782113783808)) (.node (.leaf 212341057181328511468) (.leaf 124235576020785170586))))
                (.node (.node (.node (.leaf (-542372988924200419830)) (.leaf (-54043195528445952))) (.node (.leaf (-652032762169783075576)) (.leaf (-108086391056891904)))) (.node (.node (.leaf (-57317239111307490485)) (.leaf (-54043195528445952))) (.node (.leaf (-54043195528445952)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-649931375036450733716)) (.leaf 197441670722851163786)) (.node (.leaf (-2896246570696028570)) (.leaf 0))) (.node (.node (.leaf (-229999311398695827245)) (.leaf (-216172782113783808))) (.node (.leaf (-486388759756013568)) (.leaf 0))))
                (.node (.node (.node (.leaf 474293223190868094972) (.leaf 216172782113783808)) (.node (.leaf 27021597764222976) (.leaf 0))) (.node (.node (.leaf 307270113226778958439) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1466802771229980618832) (.leaf (-1053182603022596768816))) (.node (.leaf (-464544708550880213228)) (.leaf (-378302368699121664)))) (.node (.node (.leaf 17970724928618330500) (.leaf 567453553048682496)) (.node (.leaf 443768606237290394428) (.leaf (-98691303594311183680)))))
                (.node (.node (.node (.leaf (-986263643885792861056)) (.leaf 189151184349560832)) (.node (.leaf 3993457281156763280) (.leaf (-99042584365246082364)))) (.node (.node (.leaf (-411590877054683417344)) (.leaf 595260429289040815036)) (.node (.leaf (-81064793292668928)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-210877576466293790616)) (.leaf 1120196932260399666736)) (.node (.leaf 156563496372484168584) (.leaf (-459367161991790592)))) (.node (.node (.leaf 74478147014205288480) (.leaf (-243194379878006784))) (.node (.leaf (-54043195528445952)) (.leaf 0))))
                (.node (.node (.node (.leaf (-735027799707285006064)) (.leaf 54043195528445952)) (.node (.leaf 3873075013828417072) (.leaf 0))) (.node (.node (.leaf 55803463734696040412) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 331543379838442345992) (.leaf (-862892998007994481352))) (.node (.leaf 77575751670332242484) (.leaf (-108086391056891904)))) (.node (.node (.leaf 546343541694654220604) (.leaf (-15032932893321877696))) (.node (.leaf (-3359664656308180528)) (.leaf 0))))
                (.node (.node (.node (.leaf 49009536344621887212) (.leaf (-3062427080901727792))) (.node (.leaf (-170691349317278660192)) (.leaf 0))) (.node (.node (.leaf 286205903433704017352) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-89885313681734053696)) (.leaf 27021597764222976)) (.node (.leaf (-146402326081408481564)) (.leaf 0))) (.node (.node (.leaf (-397815624854235358492)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 41240708590910526476) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 21496451479019118336) (.leaf (-492439918220571380576))) (.node (.leaf 1222749999397744769488) (.leaf (-540431955284459520)))) (.node (.node (.leaf (-81340738031582022736)) (.leaf 627495162084665201248)) (.node (.leaf 161758283714298051568) (.leaf (-216172782113783808)))))
                (.node (.node (.node (.leaf (-270190304875721103232)) (.leaf (-770918316948080622160))) (.node (.leaf 123450303978915412704) (.leaf 810647932926689280))) (.node (.node (.leaf (-152559700329496498464)) (.leaf 39442298213698499600)) (.node (.leaf (-702561541869797376)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-193024002945753388256)) (.leaf (-68676748298387672272))) (.node (.leaf (-120589156963203568704)) (.leaf 0))) (.node (.node (.leaf (-369449599037509899296)) (.leaf (-13627809809582282944))) (.node (.leaf 27021597764222976) (.leaf 0))))
                (.node (.node (.node (.leaf (-404686856590296288)) (.leaf (-4062226198177977904))) (.node (.leaf (-2981362287609058864)) (.leaf 0))) (.node (.node (.leaf 35889686469722338720) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 1009531806813659807200) (.leaf 866523119269971639872)) (.node (.leaf (-164090711199985311808)) (.leaf (-351280770934898688)))) (.node (.node (.leaf 269645582834231049056) (.leaf (-35758374384219643360))) (.node (.leaf (-135107988821114880)) (.leaf 0))))
                (.node (.node (.node (.leaf 773697267988797204256) (.leaf (-2684124712202606128))) (.node (.leaf 414746570513197921504) (.leaf 0))) (.node (.node (.leaf 901059860755360632800) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 1067443155241064899152) (.leaf (-459367161991790592))) (.node (.leaf (-227106445241520057808)) (.leaf 0))) (.node (.node (.leaf (-85055987374503765888)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1745647918793333300656)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 867118897253446864944) (.leaf 121597189939003392)) (.node (.leaf 581927653647274552304) (.leaf 121597189939003392))) (.node (.node (.leaf 425427833967329589776) (.leaf 17365776834589585136)) (.node (.leaf 1630282399397910064) (.leaf 0))))
                (.node (.node (.node (.leaf (-266555731475924211536)) (.leaf 648518346341351424)) (.node (.leaf (-132358434050524678352)) (.leaf 0))) (.node (.node (.leaf (-45914637243118434352)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 230910263557828644384) (.leaf 108086391056891904)) (.node (.leaf 266184703901708339904) (.leaf 0))) (.node (.node (.leaf (-372986217306489091280)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-96650356777340631552)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 1078451289871873683856) (.leaf (-189151184349560832))) (.node (.leaf (-102702515126459254960)) (.leaf 0))) (.node (.node (.leaf 275829983214475459296) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 318130576764298906784) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 487301272971235579920) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-237850150783259461280)) (.leaf 2491517965420357891744)) (.node (.leaf (-859584125026740129376)) (.leaf (-378302368699121664)))) (.node (.node (.leaf 317209293584766880864) (.leaf (-1082437594658887156848))) (.node (.leaf 14357392949216303296) (.leaf 702561541869797376))))
                (.node (.node (.node (.leaf 577759992534901901664) (.leaf (-13227359961184938752))) (.node (.leaf 141736460844195870592) (.leaf 594475150812905472))) (.node (.node (.leaf (-544421407866361762544)) (.leaf 17608971214467591920)) (.node (.leaf (-4062226198177977904)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 366776593233335493680) (.leaf (-197842622403547258752))) (.node (.leaf 220107646914072633248) (.leaf 621496748577128448))) (.node (.node (.leaf (-446353355189558134368)) (.leaf (-94926314971539658512))) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf 955724098412190868656) (.leaf (-3035405483137504816))) (.node (.leaf (-330337110756576399216)) (.leaf 0))) (.node (.node (.leaf 188480719164932615792) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-847326473295293113072)) (.leaf (-375838109437553588064))) (.node (.leaf (-92080060672751714528)) (.leaf 513410357520236544))) (.node (.node (.leaf (-468152059614758477344)) (.leaf (-114426798029502858752))) sdZero1))
                (.node (.node (.node (.leaf 255311262256969107184) (.leaf (-4323455642275676160))) (.node (.leaf (-177548878423943959904)) (.leaf 0))) (.node (.node (.leaf (-269182228775848642432)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 482777162388874440096) (.leaf 24607503038270714240)) (.node (.leaf (-127649283872621797056)) (.leaf 0))) (.node (.node (.leaf (-261660561037426896288)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-439812515398628273472)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 804598988886931360672) (.leaf (-2818571066154607424096))) (.node (.leaf 216396701486829554032) (.leaf (-81064793292668928)))) (.node (.node (.leaf (-659761512060695452608)) (.leaf (-9151273111396428896))) (.node (.leaf 42531746892364450368) (.leaf 0))))
                (.node (.node (.node (.leaf (-1362817660632164974128)) (.leaf (-972777519512027136))) (.node (.leaf 84685191416029779072) (.leaf 0))) (.node (.node (.leaf (-185012968117567543360)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-207582521265211588080)) (.leaf (-31200772892741120384))) (.node (.leaf 117110922741705464880) (.leaf 0))) (.node (.node (.leaf (-17374692774537875504)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-123910034588193797648)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 7804702231458535696) (.leaf 1053842312804696064)) (.node (.leaf 21590132619352900896) (.leaf 0))) (.node (.node (.leaf (-1302434362343585122192)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-607250999133156912192)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 128065845107751013984) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 787151664429287860992) (.leaf (-2280117382795208747744))) (.node (.leaf 3654716141338397820576) (.leaf (-999799117276250112)))) (.node (.node (.leaf (-1831221481671783302064)) (.leaf (-60528007009075695456))) (.node (.leaf (-28282440334205038976)) (.leaf 0))))
                (.node (.node (.node (.leaf 564247189577573419536) (.leaf 3909083145137171552)) (.node (.leaf (-99799189102644325696)) (.leaf 0))) (.node (.node (.leaf 276117730870578787296) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 377989361072762527200) (.leaf (-1621295865853378560))) sdZero1) (.node (.node (.leaf (-290759382337089152800)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 383803250298776333120) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-41883540745721365984)) (.leaf (-20266074328905975072))) (.node (.leaf (-63770598740782452576)) (.leaf 0))) (.node (.node (.leaf 514838634865976492688) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 187417760742130530128) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 843166524340392024160) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1786607901141440446272)) (.leaf 756604737398243328)) (.node (.leaf 717239102181562876384) (.leaf 0))) (.node (.node (.leaf (-1070860043668245099200)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2184431354002562114368) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 531038651140059124576) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 211971598811884652512) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-3168980079284049817520)) (.leaf (-397278222969317471488))) (.node (.leaf 322207818732923470768) (.leaf (-108086391056891904)))) (.node (.node (.leaf (-2350987507859703434784)) (.leaf 297237575406452736)) (.node (.leaf (-731416360976922194848)) (.leaf 243194379878006784))))
                (.node (.node (.node (.leaf 8522689485905369732784) (.leaf (-1394927819758370361264))) (.node (.leaf 4363497573058811661568) (.leaf (-297237575406452736)))) (.node (.node (.leaf 1337173988788334472368) (.leaf (-270215977642229760))) (.node (.leaf (-1053842312804696064)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-1674945714654535519744)) (.leaf (-1886943206514877930432))) (.node (.leaf (-2589403349480862664352)) (.leaf 999799117276250112))) (.node (.node (.leaf 1466228395744695864176) (.leaf 1382029593088422098672)) (.node (.leaf 5197133304275342896) (.leaf 0))))
                (.node (.node (.node (.leaf 541561020362365929200) (.leaf 675539944105574400)) (.node (.leaf 6341026943917239392) (.leaf 0))) (.node (.node (.leaf (-675539944105574400)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 51314618927571069952) (.leaf 2372689644587216397632)) (.node (.leaf (-1001938155840433732784)) (.leaf 2134706223373615104))) (.node (.node (.leaf (-2011926400739516812832)) (.leaf (-228745509667948825600))) (.node (.leaf (-1945555039024054272)) (.leaf 0))))
                (.node (.node (.node (.leaf (-3135279749667487061680)) (.leaf 542887758827341759152)) (.node (.leaf (-4401164484105404726560)) (.leaf 0))) (.node (.node (.leaf (-486322878158931681200)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-545105934505968604576)) (.leaf 8457698103071163024)) (.node (.leaf 3616826170004365922704) (.leaf 0))) (.node (.node (.leaf 46972275459241549936) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 1806023470772277342128) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1861112969910856937296) (.leaf (-123776208858793379984))) (.node (.leaf 2339916930899492262992) (.leaf 459367161991790592))) (.node (.node (.leaf (-2762414147727199498080)) (.leaf 52529676067996323024)) (.node (.leaf 2197735952446592560) (.leaf 0))))
                (.node (.node (.node (.leaf (-1223664229111039989248)) (.leaf 950109867776762657344)) (.node (.leaf (-1705263076311064608832)) (.leaf 0))) (.node (.node (.leaf (-950109867776762657344)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 1505672021968016197568) (.leaf 83226025136761738368)) (.node (.leaf 225369030254395576640) (.leaf 0))) (.node (.node (.leaf (-325572323016528623936)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1064144332683430997696)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 1446652943352633774528) (.leaf 56672967059466969856)) (.node (.leaf 395525331175720357056) (.leaf 0))) (.node (.node (.leaf (-71084403204211719104)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1006338934213335852608)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 995175011117211405824) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-2781963580563030051136)) (.leaf 1689209318555320664384)) (.node (.leaf (-4672635221819953605440)) (.leaf 81064793292668928))) (.node (.node (.leaf 510665265536184111104) (.leaf 255838999700528053632)) (.node (.leaf (-756604737398243328)) (.leaf 0))))
                (.node (.node (.node (.leaf (-7248661141104089286656)) (.leaf (-28930958680546390400))) (.node (.leaf (-8953105840391484275520)) (.leaf 0))) (.node (.node (.leaf 142493065581594113920) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2264581133674374185824)) (.leaf (-42153444523665328704))) (.node (.leaf (-4968619916895464759232)) (.leaf 0))) (.node (.node (.leaf 325464236625471732032) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1194281596351448679040)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-818723991809010044848)) (.leaf 540431955284459520)) (.node (.leaf (-4171054666095225946048)) (.leaf 0))) (.node (.node (.leaf 347892038775515545184) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1767076004852825522272)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1985496722585552157056)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1356193353857944703776) (.leaf (-1972576636788277248))) (.node (.leaf 1053842312804696064) (.leaf 0))) (.node (.node (.leaf (-3029584121427350881696)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1109479189422903214272)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 140162336952087690624) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 216092165080063742800) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1252859897598882304016)) (.leaf 3677221729267761400384)) (.node (.leaf (-3336251087048942487360)) (.leaf 810647932926689280))) (.node (.node (.leaf (-3805643831639350089088)) (.leaf (-199409227020939090560))) (.node (.leaf (-1486187877032263680)) (.leaf 0))))
                (.node (.node (.node (.leaf (-12991208392776531810592)) (.leaf (-14843781708972316864))) (.node (.leaf (-16390392092878388492608)) (.leaf 0))) (.node (.node (.leaf (-98285979627847839040)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2604861551241491551328)) (.leaf (-27633921987863687552))) (.node (.leaf (-526046539359634255360)) (.leaf 0))) (.node (.node (.leaf (-129216536542946729664)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2469292765270984825600) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-1679626480486490309712)) (.leaf (-56672967059466969856))) (.node (.leaf (-1163131831773273023296)) (.leaf 0))) (.node (.node (.leaf 71084403204211719104) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 610907905462531907648) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 540037990077893926656) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-145254862940400528144)) (.leaf 28822872289489498496)) (.node (.leaf 385034827434001305152) (.leaf 0))) (.node (.node (.leaf (-127541197481564905152)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 866454694378389522752) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 141075297420465065088) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 121710349960899090864) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 390143097311343615072) (.leaf (-675539944105574400))) (.node (.leaf 702561541869797376) (.leaf 0))) (.node (.node (.leaf 5167390467437219252096) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3505186721403544624544)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 347601992960827540704) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 355294099792955928896) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 711020545150139425408) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i5`. -/
theorem specDual_d5_i5_ok : checkSmallSpecDual 5 8 5 specDual_d5_i5 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `6`. -/
def specDual_d5_i6 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node sdZero2 (.node (.node (.leaf (-1)) (.leaf (-1))) sdZero1))
                (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 1))) (.node (.node (.leaf (-1)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 0) (.leaf (-1))) sdZero1) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))))
                (.node sdZero2 (.node (.node (.leaf 1) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 0) (.leaf (-1))) (.node (.leaf 2) (.leaf (-1)))) (.node sdZero1 (.node (.leaf 1) (.leaf 0))))
                (.node sdZero2 (.node (.node (.leaf 0) (.leaf 1)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 0) (.leaf (-1))) sdZero1) sdZero2)
                (.node (.node sdZero1 (.node (.leaf 1) (.leaf 0))) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf 0) (.leaf 1))) (.node (.node (.leaf 0) (.leaf (-2))) (.node (.leaf 0) (.leaf (-1)))))
                (.node (.node (.node (.leaf 0) (.leaf (-1))) sdZero1) (.node (.node (.leaf 0) (.leaf (-2))) sdZero1)))
              (.node
                (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-1)))) (.node (.node (.leaf 0) (.leaf 3)) sdZero1))
                (.node (.node (.node (.leaf 0) (.leaf 3)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 0) (.leaf (-1))) sdZero1) (.node (.node (.leaf 0) (.leaf 2)) sdZero1))
                sdZero3)
              (.node
                (.node (.node (.node (.leaf 0) (.leaf 1)) sdZero1) sdZero2)
                sdZero3))))
        sdZero7)
      sdZero8)
    (.node
      sdZero8
      sdZero8))

/-- Verification check for `specDual_d5_i6`. -/
theorem specDual_d5_i6_ok : checkSmallSpecDual 5 8 6 specDual_d5_i6 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `7`. -/
def specDual_d5_i7 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node sdZero2 (.node (.node (.leaf 1) (.leaf 1)) sdZero1))
                (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node sdZero1 (.node (.leaf 1) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 0) (.leaf 1))) sdZero2)
                (.node sdZero2 (.node (.node (.leaf 0) (.leaf 1)) sdZero1))))
            sdZero5)
          sdZero6)
        sdZero7)
      sdZero8)
    (.node
      sdZero8
      sdZero8))

/-- Verification check for `specDual_d5_i7`. -/
theorem specDual_d5_i7_ok : checkSmallSpecDual 5 8 7 specDual_d5_i7 = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30OrderSevenWalshDual
