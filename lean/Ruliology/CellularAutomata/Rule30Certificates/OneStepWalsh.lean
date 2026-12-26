module

public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Certificates for nine-site and eleven-site one-step Walsh coboundaries

Binary decision trees represent integer functions on contiguous Boolean cell
windows, together with the Rule 30 one-step pullback, the coboundary
operator, the unnormalized fast Walsh-Hadamard transform, and a test that all
Walsh coefficients below a given Hamming weight vanish.

Two witness potentials are certified here: `psi4` on `[0, 6]` at scale `1`
(values in `[-12, 12]`, vanishing below weight `4` on `[-1, 7]`) and `psi5`
on `[0, 8]` at scale `2` (values in `[-53, 53]`, vanishing below weight `5`
on `[-1, 9]`). `Rule30OneStepWalshBarriers` connects these witnesses to
`Rule30Prize.Problem2`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OneStepWalshBarriers

open Rule30Jen

/-- Full binary decision tree encoding an integer function on `w` consecutive cells. -/
inductive Vec : Nat → Type
  | leaf : Int → Vec 0
  | node : {w : Nat} → Vec w → Vec w → Vec (w + 1)

namespace Vec

/-- Evaluate a `Vec w` on the slice `off, off + 1, ..., off + w - 1` of `row`. -/
def eval : {w : Nat} → Vec w → (Int → Bool) → Int → Int
  | 0, .leaf v, _, _ => v
  | _ + 1, .node l r, row, off =>
    if row off then eval r row (off + 1) else eval l row (off + 1)

/-- Minimum leaf value in a `Vec w`. -/
def minVal : {w : Nat} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l r => min (minVal l) (minVal r)

/-- Maximum leaf value in a `Vec w`. -/
def maxVal : {w : Nat} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l r => max (maxVal l) (maxVal r)

/-- Sum of all `2 ^ w` leaf values in a `Vec w`. -/
def sum : {w : Nat} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l r => sum l + sum r

/-- Pointwise addition of two `Vec w` trees. -/
def add : {w : Nat} → Vec w → Vec w → Vec w
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (add l1 l2) (add r1 r2)

/-- Pointwise subtraction of two `Vec w` trees. -/
def sub : {w : Nat} → Vec w → Vec w → Vec w
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (sub l1 l2) (sub r1 r2)

/-- Pointwise negation of a `Vec w` tree. -/
def neg : {w : Nat} → Vec w → Vec w
  | 0, .leaf a => .leaf (-a)
  | _ + 1, .node l r => .node (neg l) (neg r)

/-- Unnormalized fast Walsh-Hadamard transform on a `Vec w`. -/
def fwht : {w : Nat} → Vec w → Vec w
  | 0, .leaf v => .leaf v
  | _ + 1, .node l r =>
    let fl := fwht l
    let fr := fwht r
    .node (add fl fr) (sub fl fr)

end Vec

/-- Extend a `Vec w` with one ignored cell on the right. -/
def padRight : {w : Nat} → Vec w → Vec (w + 1)
  | 0, .leaf v => .node (.leaf v) (.leaf v)
  | _ + 1, .node l r => .node (padRight l) (padRight r)

/-- Extend a `Vec w` with one ignored cell on the left. -/
def padLeft {w : Nat} (v : Vec w) : Vec (w + 1) := .node v v

/-- Constant integer function on `w` consecutive cells. -/
def constVec : (w : Nat) → Int → Vec w
  | 0, c => .leaf c
  | w + 1, c => .node (constVec w c) (constVec w c)

/-- Scaled spin at site `0` represented on the window `[-1, m]`. -/
def spin0Vec (S : Int) (m : Nat) : Vec (m + 2) :=
  padLeft (.node (constVec m S) (constVec m (-S)))

/-- Auxiliary pullback of `psi` through one Rule 30 step given two left context bits. -/
def pullStepAux : {m : Nat} → Vec m → Bool → Bool → Vec m
  | 0, .leaf v, _, _ => .leaf v
  | _ + 1, .node l r, a, b =>
    .node
      (pullStepAux (if rule a b false then r else l) b false)
      (pullStepAux (if rule a b true then r else l) b true)

/-- Pullback of a potential on `[0, m - 1]` through one Rule 30 step to `[-1, m]`. -/
def pullStep {m : Nat} (psi : Vec m) : Vec (m + 2) :=
  .node
    (.node (pullStepAux psi false false) (pullStepAux psi false true))
    (.node (pullStepAux psi true false) (pullStepAux psi true true))

/-- One-step coboundary observable `S * spin (x 0) + psi (stepCfg x) - psi x` on `[-1, m]`. -/
def coboundaryVec {m : Nat} (S : Int) (psi : Vec m) : Vec (m + 2) :=
  Vec.sub (Vec.add (spin0Vec S m) (pullStep psi)) (padLeft (padRight psi))

/-- Test whether every entry of a Walsh-Hadamard tree at Hamming weight `< d` is `0`. -/
def allLowZero : Nat → {w : Nat} → Vec w → Bool
  | 0, _, _ => true
  | _ + 1, 0, .leaf v => v == 0
  | d + 1, _ + 1, .node l r => allLowZero (d + 1) l && allLowZero d r

/-- Seven-site integer potential on `[0, 6]` for the nine-site order-4 coboundary. -/
def psi4 : Vec 7 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.leaf (-1)) (.leaf (-4))) (.node (.leaf 2) (.leaf 5)))
            (.node (.node (.leaf 5) (.leaf (-6))) (.node (.leaf 5) (.leaf 0))))
          (.node
            (.node (.node (.leaf (-2)) (.leaf 1)) (.node (.leaf (-1)) (.leaf (-2))))
            (.node (.node (.leaf (-11)) (.leaf 4)) (.node (.leaf (-5)) (.leaf 2)))))
        (.node
          (.node
            (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf (-7)) (.leaf 12)))
            (.node (.node (.leaf (-2)) (.leaf 9)) (.node (.leaf (-6)) (.leaf (-9)))))
          (.node
            (.node (.node (.leaf 4) (.leaf (-3))) (.node (.leaf (-3)) (.leaf (-8))))
            (.node (.node (.leaf (-2)) (.leaf (-1))) (.node (.leaf 8) (.leaf (-3)))))))
      (.node
        (.node
          (.node
            (.node (.node (.leaf 4) (.leaf 6)) (.node (.leaf (-2)) (.leaf (-8))))
            (.node (.node (.leaf (-12)) (.leaf (-10))) (.node (.leaf (-1)) (.leaf 1))))
          (.node
            (.node (.node (.leaf (-3)) (.leaf (-7))) (.node (.leaf (-3)) (.leaf 7)))
            (.node (.node (.leaf 12) (.leaf (-4))) (.node (.leaf 1) (.leaf (-9))))))
        (.node
          (.node
            (.node (.node (.leaf (-5)) (.leaf (-3))) (.node (.leaf (-1)) (.leaf (-9))))
            (.node (.node (.leaf 3) (.leaf 1)) (.node (.leaf (-2)) (.leaf 0))))
          (.node
            (.node (.node (.leaf (-9)) (.leaf 3)) (.node (.leaf 7) (.leaf (-1))))
            (.node (.node (.leaf (-5)) (.leaf 3)) (.node (.leaf (-8)) (.leaf 6)))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.leaf (-4)) (.leaf (-9))) (.node (.leaf (-3)) (.leaf (-6))))
            (.node (.node (.leaf 6) (.leaf 1)) (.node (.leaf 2) (.leaf 7))))
          (.node
            (.node (.node (.leaf 1) (.leaf 6)) (.node (.leaf 4) (.leaf (-3))))
            (.node (.node (.leaf (-6)) (.leaf 3)) (.node (.leaf (-8)) (.leaf 1)))))
        (.node
          (.node
            (.node (.node (.leaf (-3)) (.leaf (-6))) (.node (.leaf 12) (.leaf 9)))
            (.node (.node (.leaf (-1)) (.leaf (-4))) (.node (.leaf (-5)) (.leaf (-2)))))
          (.node
            (.node (.node (.leaf 5) (.leaf (-4))) (.node (.leaf (-4)) (.leaf (-7))))
            (.node (.node (.leaf (-5)) (.leaf (-6))) (.node (.leaf 9) (.leaf 4))))))
      (.node
        (.node
          (.node
            (.node (.node (.leaf 5) (.leaf 11)) (.node (.leaf (-9)) (.leaf (-3))))
            (.node (.node (.leaf (-11)) (.leaf 3)) (.node (.leaf (-2)) (.leaf (-4)))))
          (.node
            (.node (.node (.leaf (-8)) (.leaf (-12))) (.node (.leaf 4) (.leaf 2)))
            (.node (.node (.leaf 9) (.leaf 1)) (.node (.leaf 0) (.leaf (-6))))))
        (.node
          (.node
            (.node (.node (.leaf (-4)) (.leaf (-6))) (.node (.leaf 0) (.leaf (-8))))
            (.node (.node (.leaf 4) (.leaf (-2))) (.node (.leaf 1) (.leaf (-1)))))
          (.node
            (.node (.node (.leaf 4) (.leaf 8)) (.node (.leaf (-12)) (.leaf 4)))
            (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-5)) (.leaf (-3)))))))))

/-- Minimum leaf value of `psi4` is `-12`. -/
theorem psi4_min : Vec.minVal psi4 = -12 := by rfl

/-- Maximum leaf value of `psi4` is `12`. -/
theorem psi4_max : Vec.maxVal psi4 = 12 := by rfl

/-- All Walsh coefficients of `coboundaryVec 1 psi4` of weight below `4` vanish. -/
theorem psi4_low_zero : allLowZero 4 (Vec.fwht (coboundaryVec 1 psi4)) = true := by
  decide +kernel

/-- Nine-site integer potential on `[0, 8]` for the eleven-site order-5 coboundary. -/
def psi5 : Vec 9 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-4)) (.leaf (-8))) (.node (.leaf 9) (.leaf (-19))))
                (.node (.node (.leaf 24) (.leaf 0)) (.node (.leaf (-12)) (.leaf 8))))
              (.node
                (.node (.node (.leaf (-49)) (.leaf (-8))) (.node (.leaf 51) (.leaf 1)))
                (.node (.node (.leaf 6) (.leaf 15)) (.node (.leaf (-30)) (.leaf (-25))))))
            (.node
              (.node
                (.node (.node (.leaf (-50)) (.leaf 5)) (.node (.leaf 36) (.leaf 30)))
                (.node (.node (.leaf 14) (.leaf (-43))) (.node (.leaf (-30)) (.leaf 46))))
              (.node
                (.node (.node (.leaf 19) (.leaf (-6))) (.node (.leaf (-25)) (.leaf (-40))))
                (.node (.node (.leaf (-35)) (.leaf 6)) (.node (.leaf 11) (.leaf (-1)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-7)) (.leaf 38)) (.node (.leaf (-24)) (.leaf (-48))))
                (.node (.node (.leaf 2) (.leaf (-33))) (.node (.leaf 6) (.leaf 6))))
              (.node
                (.node (.node (.leaf 33) (.leaf (-22))) (.node (.leaf (-21)) (.leaf 28)))
                (.node (.node (.leaf (-16)) (.leaf 21)) (.node (.leaf (-7)) (.leaf (-23))))))
            (.node
              (.node
                (.node (.node (.leaf (-10)) (.leaf (-26))) (.node (.leaf 10) (.leaf 14)))
                (.node (.node (.leaf (-2)) (.leaf (-14))) (.node (.leaf 6) (.leaf (-26)))))
              (.node
                (.node (.node (.leaf 31) (.leaf (-22))) (.node (.leaf (-32)) (.leaf 0)))
                (.node (.node (.leaf (-36)) (.leaf 5)) (.node (.leaf (-4)) (.leaf (-11))))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf 9) (.leaf (-14))) (.node (.leaf (-16)) (.leaf 3)))
                (.node (.node (.leaf (-30)) (.leaf (-3))) (.node (.leaf 5) (.leaf 2))))
              (.node
                (.node (.node (.leaf (-12)) (.leaf 22)) (.node (.leaf (-20)) (.leaf (-1))))
                (.node (.node (.leaf (-6)) (.leaf (-24))) (.node (.leaf 6) (.leaf 16)))))
            (.node
              (.node
                (.node (.node (.leaf (-9)) (.leaf (-9))) (.node (.leaf (-1)) (.leaf (-20))))
                (.node (.node (.leaf (-25)) (.leaf 51)) (.node (.leaf (-5)) (.leaf (-44)))))
              (.node
                (.node (.node (.leaf 4) (.leaf (-2))) (.node (.leaf 27) (.leaf 1)))
                (.node (.node (.leaf 21) (.leaf (-17))) (.node (.leaf 11) (.leaf (-8)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf 24) (.leaf (-11))) (.node (.leaf (-25)) (.leaf 9)))
                (.node (.node (.leaf (-53)) (.leaf 20)) (.node (.leaf 13) (.leaf (-5)))))
              (.node
                (.node (.node (.leaf (-13)) (.leaf (-34))) (.node (.leaf 1) (.leaf 4)))
                (.node (.node (.leaf 22) (.leaf 11)) (.node (.leaf 0) (.leaf (-4))))))
            (.node
              (.node
                (.node (.node (.leaf 12) (.leaf (-3))) (.node (.leaf (-22)) (.leaf (-17))))
                (.node (.node (.leaf (-7)) (.leaf 12)) (.node (.leaf 4) (.leaf (-7)))))
              (.node
                (.node (.node (.leaf (-15)) (.leaf (-1))) (.node (.leaf (-11)) (.leaf 24)))
                (.node (.node (.leaf 14) (.leaf (-34))) (.node (.leaf (-7)) (.leaf 11))))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf 4) (.leaf 4)) (.node (.leaf (-35)) (.leaf 16)))
                (.node (.node (.leaf 9) (.leaf (-13))) (.node (.leaf (-8)) (.leaf (-11)))))
              (.node
                (.node (.node (.leaf (-14)) (.leaf 1)) (.node (.leaf (-29)) (.leaf (-6))))
                (.node (.node (.leaf (-19)) (.leaf (-20))) (.node (.leaf 0) (.leaf 10)))))
            (.node
              (.node
                (.node (.node (.leaf 48) (.leaf (-14))) (.node (.leaf (-53)) (.leaf (-43))))
                (.node (.node (.leaf (-33)) (.leaf (-1))) (.node (.leaf 53) (.leaf (-17)))))
              (.node
                (.node (.node (.leaf 16) (.leaf (-4))) (.node (.leaf (-12)) (.leaf 11)))
                (.node (.node (.leaf 4) (.leaf (-30))) (.node (.leaf (-34)) (.leaf (-12)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-26)) (.leaf (-32))) (.node (.leaf 22) (.leaf 22)))
                (.node (.node (.leaf (-16)) (.leaf 4)) (.node (.leaf 2) (.leaf (-12)))))
              (.node
                (.node (.node (.leaf 27) (.leaf 5)) (.node (.leaf (-17)) (.leaf (-20))))
                (.node (.node (.leaf (-6)) (.leaf (-16))) (.node (.leaf 5) (.leaf 5)))))
            (.node
              (.node
                (.node (.node (.leaf (-5)) (.leaf 21)) (.node (.leaf 39) (.leaf (-22))))
                (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf (-37)) (.leaf 0))))
              (.node
                (.node (.node (.leaf (-43)) (.leaf 2)) (.node (.leaf 23) (.leaf (-26))))
                (.node (.node (.leaf 30) (.leaf 9)) (.node (.leaf (-23)) (.leaf 5)))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-17)) (.leaf (-2))) (.node (.leaf (-3)) (.leaf (-23))))
                (.node (.node (.leaf (-17)) (.leaf 8)) (.node (.leaf (-11)) (.leaf (-23)))))
              (.node
                (.node (.node (.leaf 22) (.leaf 30)) (.node (.leaf (-6)) (.leaf (-48))))
                (.node (.node (.leaf (-16)) (.leaf (-6))) (.node (.leaf 15) (.leaf (-14))))))
            (.node
              (.node
                (.node (.node (.leaf (-21)) (.leaf (-8))) (.node (.leaf 5) (.leaf 26)))
                (.node (.node (.leaf 50) (.leaf (-29))) (.node (.leaf (-48)) (.leaf 7))))
              (.node
                (.node (.node (.leaf (-52)) (.leaf 5)) (.node (.leaf (-26)) (.leaf (-28))))
                (.node (.node (.leaf (-5)) (.leaf (-2))) (.node (.leaf (-19)) (.leaf 12))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-7)) (.leaf (-30))) (.node (.leaf 11) (.leaf 32)))
                (.node (.node (.leaf 37) (.leaf (-2))) (.node (.leaf 8) (.leaf (-9)))))
              (.node
                (.node (.node (.leaf 14) (.leaf (-7))) (.node (.leaf (-14)) (.leaf (-10))))
                (.node (.node (.leaf (-53)) (.leaf 18)) (.node (.leaf (-16)) (.leaf (-1))))))
            (.node
              (.node
                (.node (.node (.leaf 25) (.leaf (-23))) (.node (.leaf (-15)) (.leaf 12)))
                (.node (.node (.leaf (-43)) (.leaf (-9))) (.node (.leaf 10) (.leaf 7))))
              (.node
                (.node (.node (.leaf (-28)) (.leaf 3)) (.node (.leaf 23) (.leaf (-12))))
                (.node (.node (.leaf 7) (.leaf (-14))) (.node (.leaf 14) (.leaf (-4))))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-20)) (.leaf (-12))) (.node (.leaf (-5)) (.leaf (-17))))
                (.node (.node (.leaf (-43)) (.leaf 17)) (.node (.leaf 9) (.leaf 13))))
              (.node
                (.node (.node (.leaf 24) (.leaf (-13))) (.node (.leaf 6) (.leaf (-24))))
                (.node (.node (.leaf 14) (.leaf 17)) (.node (.leaf 0) (.leaf (-13))))))
            (.node
              (.node
                (.node (.node (.leaf 5) (.leaf 22)) (.node (.leaf (-33)) (.leaf 9)))
                (.node (.node (.leaf 28) (.leaf (-19))) (.node (.leaf (-44)) (.leaf (-4)))))
              (.node
                (.node (.node (.leaf 11) (.leaf (-20))) (.node (.leaf (-3)) (.leaf 0)))
                (.node (.node (.leaf (-12)) (.leaf (-21))) (.node (.leaf 24) (.leaf 16))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf 50) (.leaf (-23))) (.node (.leaf (-5)) (.leaf 19)))
                (.node (.node (.leaf (-40)) (.leaf 15)) (.node (.leaf 24) (.leaf (-8)))))
              (.node
                (.node (.node (.leaf (-47)) (.leaf 12)) (.node (.leaf 13) (.leaf 4)))
                (.node (.node (.leaf (-27)) (.leaf (-52))) (.node (.leaf (-2)) (.leaf (-2))))))
            (.node
              (.node
                (.node (.node (.leaf (-46)) (.leaf (-22))) (.node (.leaf (-22)) (.leaf 18)))
                (.node (.node (.leaf 23) (.leaf 11)) (.node (.leaf (-9)) (.leaf (-29)))))
              (.node
                (.node (.node (.leaf (-4)) (.leaf 1)) (.node (.leaf 21) (.leaf (-7))))
                (.node (.node (.leaf 28) (.leaf 11)) (.node (.leaf (-6)) (.leaf (-3))))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-11)) (.leaf 4)) (.node (.leaf (-12)) (.leaf (-7))))
                (.node (.node (.leaf 53) (.leaf (-30))) (.node (.leaf 0) (.leaf 35))))
              (.node
                (.node (.node (.leaf (-1)) (.leaf (-11))) (.node (.leaf (-29)) (.leaf 16)))
                (.node (.node (.leaf (-6)) (.leaf (-4))) (.node (.leaf (-30)) (.leaf 8)))))
            (.node
              (.node
                (.node (.node (.leaf (-2)) (.leaf (-22))) (.node (.leaf 8) (.leaf (-1))))
                (.node (.node (.leaf (-39)) (.leaf 25)) (.node (.leaf 39) (.leaf (-22)))))
              (.node
                (.node (.node (.leaf (-6)) (.leaf (-4))) (.node (.leaf (-5)) (.leaf (-7))))
                (.node (.node (.leaf (-24)) (.leaf (-14))) (.node (.leaf 2) (.leaf (-7)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-5)) (.leaf 26)) (.node (.leaf (-6)) (.leaf (-44))))
                (.node (.node (.leaf (-21)) (.leaf (-18))) (.node (.leaf (-17)) (.leaf 5))))
              (.node
                (.node (.node (.leaf (-51)) (.leaf (-2))) (.node (.leaf 11) (.leaf (-20))))
                (.node (.node (.leaf 49) (.leaf 16)) (.node (.leaf 3) (.leaf (-21))))))
            (.node
              (.node
                (.node (.node (.leaf (-12)) (.leaf (-5))) (.node (.leaf 32) (.leaf (-5))))
                (.node (.node (.leaf (-8)) (.leaf (-3))) (.node (.leaf (-1)) (.leaf 18))))
              (.node
                (.node (.node (.leaf 24) (.leaf (-6))) (.node (.leaf (-20)) (.leaf (-15))))
                (.node (.node (.leaf (-28)) (.leaf (-4))) (.node (.leaf (-39)) (.leaf (-1)))))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf 11) (.leaf 7)) (.node (.leaf 22) (.leaf 11)))
                (.node (.node (.leaf (-7)) (.leaf (-21))) (.node (.leaf (-22)) (.leaf (-43)))))
              (.node
                (.node (.node (.leaf (-18)) (.leaf (-37))) (.node (.leaf (-21)) (.leaf 36)))
                (.node (.node (.leaf 14) (.leaf 3)) (.node (.leaf (-3)) (.leaf (-5))))))
            (.node
              (.node
                (.node (.node (.leaf (-4)) (.leaf (-14))) (.node (.leaf 1) (.leaf (-45))))
                (.node (.node (.leaf (-50)) (.leaf 22)) (.node (.leaf 44) (.leaf (-2)))))
              (.node
                (.node (.node (.leaf (-47)) (.leaf 29)) (.node (.leaf 23) (.leaf 12)))
                (.node (.node (.leaf 18) (.leaf 20)) (.node (.leaf (-26)) (.leaf (-28)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-42)) (.leaf (-8))) (.node (.leaf (-18)) (.leaf (-18))))
                (.node (.node (.leaf 37) (.leaf (-3))) (.node (.leaf (-33)) (.leaf 13))))
              (.node
                (.node (.node (.leaf 10) (.leaf 28)) (.node (.leaf (-16)) (.leaf (-53))))
                (.node (.node (.leaf 0) (.leaf (-2))) (.node (.leaf 3) (.leaf 19)))))
            (.node
              (.node
                (.node (.node (.leaf 28) (.leaf (-6))) (.node (.leaf (-12)) (.leaf 5)))
                (.node (.node (.leaf (-14)) (.leaf 2)) (.node (.leaf (-17)) (.leaf (-2)))))
              (.node
                (.node (.node (.leaf (-17)) (.leaf (-14))) (.node (.leaf (-29)) (.leaf 16)))
                (.node (.node (.leaf (-31)) (.leaf (-34))) (.node (.leaf 24) (.leaf 0)))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-6)) (.leaf (-13))) (.node (.leaf 6) (.leaf 2)))
                (.node (.node (.leaf (-23)) (.leaf 8)) (.node (.leaf 5) (.leaf (-15)))))
              (.node
                (.node (.node (.leaf 14) (.leaf (-18))) (.node (.leaf 14) (.leaf (-8))))
                (.node (.node (.leaf (-21)) (.leaf (-15))) (.node (.leaf 8) (.leaf (-11))))))
            (.node
              (.node
                (.node (.node (.leaf (-1)) (.leaf 6)) (.node (.leaf 3) (.leaf 10)))
                (.node (.node (.leaf 21) (.leaf (-40))) (.node (.leaf (-43)) (.leaf 2))))
              (.node
                (.node (.node (.leaf 21) (.leaf (-32))) (.node (.leaf (-13)) (.leaf 17)))
                (.node (.node (.leaf (-1)) (.leaf 24)) (.node (.leaf (-3)) (.leaf (-6)))))))
          (.node
            (.node
              (.node
                (.node (.node (.leaf (-21)) (.leaf 6)) (.node (.leaf 11) (.leaf (-6))))
                (.node (.node (.leaf 20) (.leaf (-17))) (.node (.leaf (-37)) (.leaf (-24)))))
              (.node
                (.node (.node (.leaf (-7)) (.leaf (-14))) (.node (.leaf 9) (.leaf 33)))
                (.node (.node (.leaf (-3)) (.leaf (-30))) (.node (.leaf (-20)) (.leaf (-7))))))
            (.node
              (.node
                (.node (.node (.leaf (-26)) (.leaf 30)) (.node (.leaf (-44)) (.leaf (-39))))
                (.node (.node (.leaf 17) (.leaf (-41))) (.node (.leaf 10) (.leaf 5))))
              (.node
                (.node (.node (.leaf 18) (.leaf 3)) (.node (.leaf (-9)) (.leaf (-14))))
                (.node (.node (.leaf (-18)) (.leaf 27)) (.node (.leaf 7) (.leaf (-31)))))))))))

/-- Minimum leaf value of `psi5` is `-53`. -/
theorem psi5_min : Vec.minVal psi5 = -53 := by rfl

/-- Maximum leaf value of `psi5` is `53`. -/
theorem psi5_max : Vec.maxVal psi5 = 53 := by rfl

/-- All Walsh coefficients of `coboundaryVec 2 psi5` of weight below `5` vanish. -/
theorem psi5_low_zero : allLowZero 5 (Vec.fwht (coboundaryVec 2 psi5)) = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30OneStepWalshBarriers
