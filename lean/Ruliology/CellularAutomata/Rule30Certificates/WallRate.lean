module

public import Ruliology.CellularAutomata.Rule30Certificates.WallPotential

/-!
# A strict improvement in the asymptotic speed of a black wall

One certificate on the unbounded right half gives scores from 0 to 80.
Each tick before the leading 01 appears consumes at least 7 units.
Removing a leading 01 adds at most 59 units.

The comparison checker adapts the prefix-tree checker in
Rule30Certificates.WallPotential to arbitrary weights and ceilings.
It reads only as many source bits as the tree needs. For each known
destination bit it follows that branch. At a source leaf it bounds
the entire remaining destination subtree.

To find this certificate, begin with the earlier prefix partition. Give
wait edges weight 7 and removal edges weight -59. Whenever a path exceeds
the allowed variation 80, refine prefixes whose known output could admit
several longer destination prefixes. Merge sibling leaves where the
inequalities permit it. The proof needs only the final tree.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WallRate
open Rule30Jen Rule30WallPotential

set_option maxHeartbeats 1000000

/-- A prefix partition, with white on the left and black on the right. -/
inductive Tree where
  | leaf (n : Nat)
  | fork (l r : Tree)

def cut : Tree → Bool → Tree
  | .leaf n, _ => .leaf n
  | .fork l r, b => if b then r else l

def read : Tree → Word → Nat
  | .leaf n, _ => n
  | .fork l r, x => if x 0 then read r (tl x) else read l (tl x)

def top : Tree → Nat
  | .leaf n => n
  | .fork l r => max (top l) (top r)

private theorem readBound (t : Tree) (x : Word) : read t x ≤ top t := by
  induction t generalizing x with
  | leaf => exact Nat.le_refl _
  | fork l r hl hr =>
    cases h : x 0
    · simpa only [read, h, Bool.false_eq_true, ↓reduceIte, top] using
        Nat.le_trans (hl (tl x)) (Nat.le_max_left (top l) (top r))
    · simpa only [read, h, ↓reduceIte, top] using
        Nat.le_trans (hr (tl x)) (Nat.le_max_right (top l) (top r))

private theorem readCut (t : Tree) (x : Word) :
    read t x = read (cut t (x 0)) (tl x) := by
  cases t <;> cases h : x 0 <;> simp only [read, cut, h, Bool.false_eq_true, ↓reduceIte]

/-- Compare a source subtree s with a destination t after a pair removal. -/
def removeOK (A : Nat) : Tree → Tree → Bool
  | .leaf n, t => decide (top t ≤ n+A)
  | .fork l r, t => removeOK A l (cut t false) && removeOK A r (cut t true)

private theorem removeSound {A : Nat} (s t : Tree) (h : removeOK A s t = true) (x : Word) :
    read t x ≤ read s x + A := by
  induction s generalizing t x with
  | leaf n =>
    have z : top t ≤ n+A := of_decide_eq_true h
    exact Nat.le_trans (readBound t x) z
  | fork l r hl hr =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [readCut t, readCut (.fork l r)]
    cases x 0
    · exact hl _ u _
    · exact hr _ v _

/-- Given the two most recent source bits a,b, a new bit c fixes
the next destination bit rule a b c. At a leaf test both continuations. -/
def stepOK (B : Nat) : Tree → Tree → Bool → Bool → Bool
  | .leaf n, t, a, b =>
    decide (top (cut t (rule a b false)) + B ≤ n) &&
    decide (top (cut t (rule a b true)) + B ≤ n)
  | .fork l r, t, a, b =>
    stepOK B l (cut t (rule a b false)) b false &&
    stepOK B r (cut t (rule a b true)) b true

private theorem stepSound {B : Nat} (s t : Tree) (a : Bool) (x : Word)
    (h : stepOK B s t a (x 0) = true) :
    read t (tick a x) + B ≤ read s (tl x) := by
  induction s generalizing t a x with
  | leaf n =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [readCut t, tick, read]
    apply Nat.le_trans (Nat.add_le_add_right (readBound _ _) B)
    cases x 1
    · exact of_decide_eq_true u
    · exact of_decide_eq_true v
  | fork l r hl hr =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [readCut t, shifted, readCut (.fork l r)]
    change read (cut t (rule a (x 0) ((tl x) 0))) (tick (x 0) (tl x)) + B ≤
      read (cut (.fork l r) ((tl x) 0)) (tl (tl x))
    cases e : (tl x) 0
    · apply hl
      rw [e]
      exact u
    · apply hr
      rw [e]
      exact v

def checkAt (A B : Nat) (t : Tree) (a b : Bool) : Bool :=
  let s := cut (cut t a) b
  if !a && b then removeOK A s t else stepOK B s (cut t (rule true a b)) a b

/-- Test the global maximum and the four possible leading pairs. -/
def check (A B C : Nat) (t : Tree) : Bool :=
  decide (top t ≤ C) && checkAt A B t false false && checkAt A B t false true &&
  checkAt A B t true false && checkAt A B t true true

private theorem checkedAt {A B C : Nat} (t : Tree) (h : check A B C t = true) (a b : Bool) :
    checkAt A B t a b = true := by
  simp only [check, Bool.and_eq_true] at h
  cases a <;> cases b
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- A is the cost of a removal, B the saving on a tick and C the initial ceiling. -/
def Scaled (A B C : Nat) (v : Word → Nat) : Prop :=
  ∀ x : Word, v x ≤ C ∧ (Locked x → v (tl (tl x)) ≤ v x + A) ∧
    (¬ Locked x → v (tick true x) + B ≤ v x)

/-- Checking one prefix partition suffices on all infinite words. -/
theorem checkSound {A B C : Nat} (t : Tree) (h : check A B C t = true) :
    Scaled A B C (read t) := by
  intro x
  have z := checkedAt t h (x 0) ((tl x) 0)
  have lock : (!x 0 && (tl x) 0) = true ↔ Locked x := by
    simp only [Locked, tl, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  unfold checkAt at z
  refine ⟨?_,?_,?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.le_trans (readBound _ _) h.1.1.1.1
  · intro l
    rw [ite_eq_left (lock.mpr l)] at z
    rw [readCut t x, readCut _ (tl x)]
    exact removeSound _ _ z _
  · intro l
    rw [ite_eq_right (mt lock.mp l)] at z
    rw [readCut t x, readCut _ (tl x), readCut t (tick true x), shifted]
    exact stepSound _ _ _ _ z

/-- A short subtree in preorder, least significant byte first.
FF is a fork. Other bytes give leaf scores. The decoder is total and
the checker validates the decoded tree regardless of the encoding. -/
def parse : Nat → Nat → Tree × Nat
  | 0, n => (.leaf 0, n)
  | d+1, n =>
    if n%256 = 255 then
      let a := parse d (n/256)
      let b := parse d a.2
      (.fork a.1 b.1,b.2)
    else (.leaf (n%256),n/256)

private def t (n : Nat) : Tree := (parse 24 n).1
private def b := Tree.fork

/-- A complete tree with 10618 leaves and maximum depth 40. -/
private def table : Tree :=
  b
  (b
   (b
    (b
     (b
      (b
       (b (t 0x0e12ff0f12ff0effff0e0effff0eff)
        (b (t 0x0e0eff)
         (b (t 0x20)
          (b
           (b
            (t 0x0e1cff1c1c17ffff1cff181cffffff0e131319191b1cffffff1cff1010ffff13ffffff10ffffff)
            (t 0x1c))
           (b
            (b
            (b
            (b
            (b
            (t 0x10171717171718ff17ffffff18181717171718ffffffffffff18ffffffff18ff13ffff)
            (t 0x1010191818ffff10ffffff19ff19ff101cffff1cff))
            (t 0x130f0fffff0f170f1417ffffff171717ffffffffff1cff))
            (b (t 0x1c)
            (b
            (b
            (b (t 0x10101010101c1a1affff1510ffffffffffffff)
            (t 0x1010101c1c1bffff1cff1c111bffff1cff1b1cffffff1c1b1bffff1bffff1cff10ffffffff))
            (t 0x1c1010ffff))
            (t 0x13131010101c1a1a1b1affffff18ffff1cff10ffffffffffff))))
            (t 0x0e20ff))
            (b (t 0x20)
            (b
            (b (t 0x16)
            (b
            (b
            (b
            (b
            (b (t 0x0f1317ff1713ffff1317ffff17ff1414ffff14ffff)
            (t 0x17171717171717ffffffffffff181817ffff18ff1717ffff17ffff170fffff0f0fffff))
            (b
            (b
            (b
            (b
            (b
            (b
            (b (t 0x18)
            (b
            (b
            (b (t 0x14)
            (b (t 0x1914141918ffffffff)
            (b (t 0x1718181118ffffffff)
            (t 0x19191616ffff19ff16191616ffff19ff11111611ffffffffffff1911111916ffffffffff17ffff))))
            (t 0x14))
            (t 0x18)))
            (t 0x16))
            (t 0x1a1111ffff1aff1a1414ffff1aff14ffff1415ffff15181515ffffffff))
            (t 0x181514ffff18ff1416ffff1616ffff))
            (t 0x0f))
            (t 0x1a1a16ffff16181b1b191b19ffffffff16ffffffff))
            (t 0x0f0f1b1818ffff1bff161affffffff)))
            (b
            (t 0x10191919191affff1aff191aff19191914ffffffffffffff1a1b1a1affff1affffff10ffff)
            (b (t 0x1c1c19191a1a19ffff1aff1515ffff19ffffffffff1cff10ff)
            (b
            (b
            (b
            (b (t 0x1a19191affff1aff1919ffff19ffff1aff1aff191a19ffffff1bff)
            (b (t 0x141519ff14ffff)
            (t 0x14141719ffffff19ff1819ff191918ffff19ff18ffff1818ffff19ff14ffff1415ffff19ff)))
            (t 0x1a181a1cffffff))
            (t 0x1719ff1518ff1819ffff19ff17ffff1719ffff))
            (b
            (b (t 0x19)
            (b (t 0x191414151519171515191affffff1aff17ffffff1915ffffffffffff1aff19ffff)
            (b (t 0x181515ffff19101018ffffff101018ffffffff)
            (t 0x181010ffff1010ffff18ff18ff1019ffff19ff1018ff18ff1515ffff18ff1518ffffff))))
            (t 0x1b))))))
            (t 0x0f18ff0f0f181617ff0fffffffff0fffff0f141417ff17ff0fffffffff))
            (b (t 0x18)
            (b
            (b
            (t 0x141417ffff17ff17131317ffff17ff17ff1313ffff17ff0f0fffff0f171414ffff14ffffffffff)
            (t 0x18))
            (t 0x18)))))
            (b
            (b (t 0x1c0f19ffff191c1a1c1a19ffff1cff1cff1a1affff1cffffffffff1cff18ff)
            (b (t 0x1c)
            (b
            (b
            (t 0x101018181918ffffff1a1a1a1a1b1a1affff1affffffffff1bff1919ffff10ffffffff)
            (t 0x19191b1a1affff181a1111111b1cffffff1cff1affffff19ffffffffff1cff1010ffff))
            (t 0x1b1cff1c1b1bffff1cff10101b19ffffffffff))))
            (t 0x191bff141bff10ffff1010ffff1bff0f13ffff1310ffff1bff1bff1010ffff1cff)))))))))
       (t 0x0e))
      (b
       (b (t 0x0e0e23ffff)
        (b
         (b
          (b
           (b (t 0x1312201f12ffff20ff13ffffff)
            (b (t 0x20)
            (b
            (b (t 0x16)
            (b (t 0x1f20ff1c20ff121f121720ff171720ffff20ff12ffffffffffffff)
            (t 0x1f20ff1d20ff12ffff1212ffff20ff)))
            (t 0x20))))
           (t 0x1d20ff))
          (t 0x1312131212ffffffff))
         (b
          (b
           (b (t 0x13)
            (b (t 0x1f)
            (b
            (b (t 0x13)
            (b
            (b
            (b
            (b (t 0x191bff171bffff)
            (b
            (b
            (b
            (b (t 0x18181b1717ffff1bff1713ffff1313ffff1bff18ffffff1aff)
            (t 0x1c13131a1313ffffffff131cffffff))
            (t 0x1a))
            (t 0x1b1a1affff))
            (t 0x1b)))
            (b
            (b
            (b
            (t 0x1414141dffffff1c1c1dffff1d1c1cffff14ffff1dff141dffffff1c1c1d1cffffff1717ffffff)
            (t 0x131eff1c1c1c1a1cffffffff1effff))
            (b
            (t 0x171dff171dff17ffff1717ffff141dff171dff171717141dffffffffffff141dffffff)
            (b
            (b (t 0x1717181dff17ffffff)
            (b (t 0x1d)
            (b (t 0x1c1d1d1cffff1dff1c1cffff1b1b1b1cff191cff1cffff1bffffffffff)
            (b (t 0x1c1c1419141cff1c19ffff191c19ffffff14ffffffff1cffff1a1cff1affff)
            (t 0x1c1b1cff1c14141cffff1cff14191cffffffffffff)))))
            (b (t 0x1d1d1a1a1f1dffffff1fff1dffffff1dff)
            (b
            (b
            (b
            (b (t 0x1c1dff)
            (t 0x1c1c181a1a1dffffffffff1dff1dff181affff1dff1a18ffff181dffff1dff1c1d1cffffff))
            (t 0x1c1a1c1d1d1fffff1fff1affffffff))
            (t 0x18))
            (t 0x18))))))
            (b
            (t 0x13131cffff131bff1bff13131a13ffffffff13ffff1cff1d171d1d1fff18ffffffffff)
            (b (t 0x1b13181bffffff1c1b1bffff1cff1318ffff181b18ffffff1cffff)
            (b
            (t 0x13131717171bffffff18171bffffffffff1bff1bff1313ffff1b1818ffff131bffffff)
            (t 0x1b1818ffff1bff1818ffff1813ffff1bff131313181bffffffffff))))))
            (b (t 0x1f1f17ffff1fff17171fffff1fff1fffff)
            (t 0x1e1717ffff1eff171818131bffffffffff1b1818ffff19ffff1fff)))
            (t 0x1f)))
            (t 0x12121c1fff1f1f1bffff1fff141bffffffffff))))
           (b (t 0x1223ff1723ffff)
            (b (t 0x1a1717ffff23ff231f1affff23ff1affff1a17171a1a171affffffffffffff23ff)
            (b
            (t 0x12171a16161affff1aff1aff161affff17ffff1aff1a1a1effff1eff17171affffffffffff)
            (b (t 0x1f)
            (b
            (t 0x1219191affff1aff1aff191affff1fff1a1fff1a1a1a1a1a1b1affffffffffffffff161affffff)
            (t 0x12)))))))
          (b
           (b (t 0x1a23ff232317ffff23ff17ffff1717ffff23ff)
            (b (t 0x16121216ffffff)
            (b (t 0x1f)
            (b (t 0x1b1616ffff1bff1616ffff1616161fffffffff12ff)
            (t 0x1516ff1616161616161616161717171bffffffffff1bff16ffffffffffffffffff)))))
           (b
            (b (t 0x1216121f1616ffff16ffffffff)
            (b
            (b
            (b
            (t 0x121cff1c1c1b1cff1c1b1bffff1cff1b1cffffff1bffffff1cff12141fff1cffffffff13ff)
            (b
            (b (t 0x1d171effff1a1fffff)
            (b (t 0x131bff1e1e13131818ffffffffffff)
            (b (t 0x1f)
            (b
            (b (t 0x1e)
            (b
            (t 0x141fff1e1fff1fff1e1effff1fff1dffff1d1effff1fff141fff141fff141fffffffff141fffff)
            (t 0x1f)))
            (t 0x1b1fff)))))
            (t 0x1d171bff1e1d1effff1eff1e1c1bffff1eff1b1effffff1b1fffffffff)))
            (t 0x13))
            (t 0x13)))
            (b
            (b
            (b (t 0x13)
            (b (t 0x20)
            (b
            (b (t 0x1b1cff1c1b14171b1bffffffffffff1b171dffffff)
            (b (t 0x1e1d1d141d1d1effffffffff1eff1eff1e1e1dffff1effffff1eff1eff)
            (t 0x1d1c1d1d141fffffffffff1d1d1fffff1e1fff1fff14ffff1fff1fff141fffffff1f1effff)))
            (b
            (b
            (b
            (b (t 0x1f1414ffff1fff1d1dffff)
            (t 0x1e1d141d1d1d191effffff1eff191dffff1d1dffff1eff14ffffffff1cffff1eff))
            (t 0x1a))
            (t 0x12))
            (t 0x1c)))))
            (t 0x13))
            (t 0x13)))))))
       (b
        (b
         (b (t 0x121212121e1313171317ffffffff1bff1bff1bffff1f12ffffffffffff20ff23ff)
          (t 0x1220ff1220ff12ffff1212ffff20ff20ff121dffff20ff))
         (t 0x0e12ff120e0e120effffff12ff12ff1112ffffff12ff0effff0e0effff19ff))
        (t 0x19))))
     (b
      (b
       (b
        (b
         (b (t 0x2a2a2a2effffff)
          (b
           (t 0x383238ff3438ff3738ff37ffff3734ffff38ff2affff38ff38382a2c382affffffffffffff)
           (b
            (b
            (b (t 0x2a343338ffff2affff)
            (b
            (b (t 0x2a2a2f3537ffffffff)
            (t 0x38352cffff38ff2c2fffff2f2fffff38ff38382cffff38ff2f2f38ffff38ff38ffffff))
            (t 0x38)))
            (t 0x2a))
            (t 0x2a))))
         (t 0x2a))
        (t 0x35353b3b333bffffffffff3fff))
       (b (t 0x38)
        (b (t 0x2a2bff)
         (b
          (b (t 0x2a)
           (b (t 0x38)
            (b
            (b
            (b
            (b
            (b
            (b
            (b (t 0x34)
            (b
            (b
            (b
            (b
            (b
            (b
            (b (t 0x34)
            (b
            (b (t 0x35)
            (b (t 0x3030ff)
            (t 0x303035322dffff35ff2d35ffff35323235ffffffff35ffffff35ff353435ff30ffff35ff30ffff)))
            (t 0x32323035ffffff)))
            (t 0x34))
            (t 0x2b))
            (t 0x3432343537ff32ffffffff))
            (t 0x2b2b323236ffff36ff34ffffff))
            (t 0x343434353434ffff34ffffffff))
            (b
            (b (t 0x3532313134ffff34ffffff35ff3232ffff)
            (b (t 0x37)
            (b
            (b
            (b (t 0x3131312c2c34ffff34ff31ffffff2c34ff2c34ff2cffff2c2cffff34ffffff)
            (t 0x342c2cffff34ff2c34ff34ffff))
            (t 0x35))
            (t 0x35))))
            (b (t 0x37)
            (b
            (b (t 0x333333313134ffff34ff33ffffffff)
            (b
            (t 0x30303435ff30ffffff30303434343434ffffffff34ffffff30ffff35ff3536ff3535ffffff)
            (t 0x343330ffff34ff3130ffff3031ffff35ff)))
            (t 0x36))))))
            (t 0x2f2f2c2c3035ffffff2fffffff35ff2c2cffff))
            (b
            (b (t 0x372c2c2c36363637ff36ffffff3736ffff3636ffff37ff2c2cffff35ffffffffff)
            (t 0x2c2c353434ffff35ff35ff342cffff35ff2c2cffffffff))
            (t 0x3836363638ff36ffffff35ffff38ff3538ff373535363637ff35ffffffff35ffff37ff2cffffff)))
            (b
            (b (t 0x3436352cffff37ff36ffff)
            (b (t 0x332b2bffff2b34ff343333ffff34ff2b2b3334ff33ffffffffff30332bffffffff)
            (t 0x332b2bffff36ff34343232ffff2bffff2b3632ffffff2b2b33ffffffff)))
            (b
            (t 0x2b303033ffff33332f2f2f33ffffff3330ffffffff2bffff34ff2b3236ff33ffffffff)
            (t 0x30303033ffffff333330ffff3030ffff2bffff2b2bffff))))
            (b
            (b
            (b (t 0x33333030ffff302b2b332f2fffff33ff2f2fffff2bffffffffffff33ff32ff)
            (t 0x2b2b2b2b32342bffffffffffff3438ffff38ff))
            (t 0x32))
            (t 0x32)))
            (b
            (b
            (b
            (b (t 0x2f2b3330ffffff)
            (b (t 0x2c2c2c312cffffffff2c2c2c2c383131ffff2cffffffffffff)
            (t 0x2c2c3138ff3638ff2cffff2c2cffff2cffffff)))
            (t 0x2f2f2c2c3437ff373636ffff37ff2cffff2c2cffff37ffffff2fffffff))
            (t 0x2b2fff2f2bffff2fff2b33ffff))
            (b
            (t 0x33333334ff3334ff33ffff3333ffff34ff34ff33ffffff34ff2f2fffff2f34ffff34ff33ff)
            (t 0x33332c35ffffff35ff))))
            (b
            (b
            (b (t 0x333334ff333334ffff34ffff34ff3333ffff332cffff34ff3433ffffff)
            (b (t 0x38)
            (b (t 0x2c2c37373738ff3737ffffffff2cffffff2c38ff2cffff2c2cffff2cff)
            (t 0x2c2c2c2c2c2c37ffff38ff2cffffffffff))))
            (t 0x2a))
            (b (t 0x38)
            (b
            (b (t 0x32)
            (b
            (b
            (b (t 0x2c34ff)
            (b
            (b
            (t 0x2c35353536ffffff3536ff3631ffff3135ffff36ff35353536ff35ffffffffff3535ffffff)
            (t 0x353535363635ffff35ffffffff35353530ffffff36ff35ffff3535ffff))
            (t 0x2c36ff)))
            (t 0x34))
            (t 0x34)))
            (b (t 0x2c37372cffff38ff34ffff)
            (t 0x38382c38383636343635353637ffffffffffffffffff2c2c373434ffff35ffffffffffffff38ff))))))))
          (t 0x2b38ff)))))
      (b (t 0x3c3c3fffff3fff2e35ffff38ff)
       (b
        (b
         (b
          (b
           (b (t 0x2e2a2a2a2e2a2affff2eff2a2dffff2d2dffff2affffffffff)
            (t 0x3f3b2e2e2e2e3b2e2effff2f2f33ffff33ff2f33ff2fffff33ff37ff37ff2effffffffffffffff))
           (t 0x2a))
          (t 0x35))
         (b
          (b (t 0x2f2f2f2f322e2f2f33333affff3aff38ffffffffffffffffff)
           (b
            (b
            (b (t 0x322f2f2f3bffffffff)
            (t 0x2f2f3a3738ffff3aff393aff37ffff3bff3bff3bff3738ffff3bff2fffffff))
            (b
            (b
            (b (t 0x2f2fff)
            (b (t 0x2f2fff)
            (b (t 0x3a343aff2fffff3bff2fff)
            (b
            (t 0x393a3a3bffff30303930393a30ffffffffffff3bff3b30ffff3bff3b373a3bffffffffff3affff)
            (t 0x3b3b39ffff)))))
            (t 0x2f))
            (t 0x2f)))
            (b
            (b (t 0x3b)
            (b
            (b
            (b
            (b
            (b
            (b
            (t 0x37383b3030ffff3bff3b3b3affff3bff3bffff3b3939ffff30ffff3bff393aff3affffffff)
            (t 0x39393affff3aff))
            (t 0x38))
            (t 0x2f))
            (t 0x2f))
            (t 0x3a3a3bffff3bff393affff3a3affff3bff383636393bff3affffffffff3bff3bff))
            (b (t 0x3b)
            (b (t 0x2f2fff)
            (b (t 0x383737ffff38ff2fff)
            (b (t 0x3a)
            (b (t 0x383aff)
            (t 0x393939393affffffff3939393affffff39303affff3aff39ffff3939ffff36ffff3aff3aff))))))))
            (t 0x3b2f3bffff))))
          (b
           (b
            (t 0x3b2f2f2f2f2e2e37373738ff37ffffffffff383737ffff38ffff2fffffffffff3bff3bffff)
            (t 0x2f3bff))
           (b
            (b
            (b (t 0x2f)
            (b
            (b
            (b
            (b
            (b
            (b
            (b
            (b
            (b
            (b (t 0x3a38ff)
            (b (t 0x3333ff)
            (b (t 0x38353538ffff38ff303038ffffff37ffff38ff33ff)
            (b (t 0x38)
            (b
            (t 0x363538ff38ff3538ffff38ff3030ffff3035303538ffffffffff38ff3530ffff3038ffff38ffff)
            (t 0x38))))))
            (t 0x37))
            (t 0x37))
            (t 0x35))
            (b
            (b
            (t 0x363bff393bff38ffff3836ffff3bff3839ffff3939ffff3bff3834ffff3439ffff3bff39ff)
            (t 0x303033333333ffffffffff3339ff3933ffff3333ffff30ffff39ff))
            (t 0x37373734ffff342f342fffffffffff39ff)))
            (t 0x3b3b33333437ff34ffffff35ffffff))
            (t 0x2e))
            (t 0x3838373738ffffffff))
            (b
            (b
            (b
            (b
            (b
            (b (t 0x3b)
            (b (t 0x3333ff)
            (b (t 0x3433ff)
            (b (t 0x3b)
            (b
            (b (t 0x34)
            (b
            (t 0x3439ff3939393636ffff39ff3838ffff38ffffff39ff36ffff3634ffff39ff3839ffff)
            (t 0x3639ff39ff3839ffff39ff)))
            (t 0x3b))))))
            (b (t 0x2f37ff3734ffff3437ffff37ff3437ff2f37ffffff)
            (t 0x372f2f2f37ffffffff372f2fffff2f38ffffff38ff)))
            (t 0x37))
            (t 0x3637ff3637ff383437ff3437ffffffffff383a3939ffff39ffffff))
            (b
            (b
            (b (t 0x393833ffff39ff393839383839ffff383bffffffffff3bff39ffff)
            (t 0x3a3839393b3936ffff3bff3639ffff3939ffff3bffffffffff3bff))
            (b (t 0x39)
            (b
            (t 0x343338383638ffffff3738ff3738ff38ff38ff37373737ffffffffff33ffffffff33ff)
            (t 0x34343838383839ffff39ff38ffffff39ff39ff34ffffff))))
            (t 0x3b3937ffff3739ffff3bff)))
            (t 0x3b)))
            (b
            (b
            (b
            (b (t 0x3b3333ffff3bff3a3939ffffff)
            (b (t 0x3b)
            (b
            (b (t 0x33333839ff39ff38ffffff3930303839ff38ffffff30393838ffff38ffffffffff)
            (t 0x3839ff39ff3334ffff39ff3839ff343939ffffffff))
            (t 0x3b))))
            (t 0x383aff))
            (t 0x2f))
            (t 0x2f))))
            (b
            (t 0x2e3bff363633ffff3bff3333363336ffffffff36ff2e2e323236ffff36ff362effffffffffffff)
            (b (t 0x3b)
            (b (t 0x2e333632363232ffff36ffffff36ff36ff3336ffffffff)
            (b
            (b (t 0x2e)
            (b (t 0x37)
            (b (t 0x36363637ffffff3637ff37ff3636ffff37ff36ffff3636ffff36353635ffffffff)
            (t 0x363636363636ffffffffff))))
            (t 0x2e37ff))))))
            (b
            (b
            (b
            (b (t 0x363333ffff2e362effffff)
            (t 0x36362e3637ff3636363636ffffffff36363637ffffffffff36ffffffff))
            (t 0x363bff))
            (t 0x2e2e32ffff))
            (t 0x3b2f2fffff3bff2f3bff32ffff))))))
        (b
         (b
          (b
           (b (t 0x2f3bff3b2e36ffff3bff323b2f2f3b3b37ffff3bff2fffffffffffffff)
            (b (t 0x3b)
            (b (t 0x2f32322e32ffffff32ffff)
            (t 0x3b3b37303a303affffffffff3bff3a2fffff2f3affff3bff3bff38ffff3bff2f2fffff))))
           (t 0x2f))
          (t 0x2a3fff))
         (b (t 0x3f)
          (b
           (b (t 0x2a)
            (b
            (b (t 0x3636333336ffffffff3bff)
            (b (t 0x3b)
            (b
            (t 0x32323237ffffff3237ff373733ffff32ffff37ff32ffff3232ffff3b3232ffff323237ffffffff)
            (t 0x323132323232ffffffffff))))
            (t 0x373132ffff37ff2e32ffff322e2e32ffffffff3bff)))
           (t 0x3b2f333fff3b372effff3bff37ffffffff))))))))
    (b
     (b
      (b (t 0x1c27312520ffff31ff2d2dffff2d2dffff31ffffff)
       (b (t 0x1d1c1cffff1dff1c1c20ffffff)
        (b
         (b (t 0x1d)
          (b (t 0x2a)
           (b
            (b (t 0x2a)
            (b
            (b
            (b
            (b
            (b (t 0x2426ff261dffff1d1dffff26ff1d1dffff2aff)
            (t 0x26252222ffff25ff25ff1d25ff25212125ffff21ffff25ff1dffff1d22221dffffffff25ffffff))
            (t 0x24))
            (t 0x24))
            (b
            (b
            (b (t 0x292728ff2728ff27ffff2727ffff28ff28282828ffffffff1e29ffffff26ff)
            (b
            (b
            (t 0x22222521212521ffffffffffff25ff2222ffff1d25252526ffffff26ff2525ffff1dffffff)
            (t 0x251d1dffff))
            (t 0x262423221f2222ffffffffffff28ff261dffff1d2428ffffff28ff1d1d25ffffff)))
            (t 0x1d1d25221dffff25ff22ffffff))
            (t 0x26)))
            (b
            (b
            (b (t 0x26)
            (b (t 0x2a)
            (b
            (b
            (b (t 0x26262429272729ffffff26ffffffff1d1d262428ffffffffff)
            (b
            (b
            (b (t 0x2626232326ffffffff26ff)
            (b (t 0x27262626222622ffffffffffff)
            (b
            (b
            (b (t 0x27)
            (b (t 0x2222ff)
            (b (t 0x27271f1f2427ffffff2724242424ffffffffffffff27ff22ff)
            (t 0x262627ffff27ff27ff2227ffff27ff))))
            (t 0x24))
            (t 0x24))))
            (t 0x262424ffff))
            (t 0x1d1d24242324ffffffffff)))
            (b
            (b
            (b (t 0x282aff27ff)
            (b (t 0x29)
            (b
            (b (t 0x282727ffff272728ff2728ff27ffff2727ffff28ffffff)
            (t 0x2222262626272626ffff26ffffffffffff27ff2227ff22ffff2223ffff))
            (t 0x232223222527ff2622ffffffffffff))))
            (t 0x2527ff262326ffff27ff25ffff2525ffff27ff))
            (b (t 0x29)
            (b
            (b (t 0x29)
            (b (t 0x262323ffff1e1e26ffff1e1e26ffff26ffffff)
            (t 0x262323231e26ffffffffff27ff261e1e26ffff26ff1e1effff1effff27ff26ffff)))
            (t 0x27)))))
            (t 0x2a))))
            (t 0x2921211e1e2722ffffffffff27ff2121ffff1effff29ff))
            (b (t 0x2a)
            (b
            (b
            (b (t 0x1e292929ffffff)
            (b
            (b
            (b (t 0x2627ff27262627ffffffff1eff)
            (t 0x272728282829ffffff28ffffff28282828282829ffffffff29ff28ffffff1effff1e1effff))
            (t 0x1e))
            (t 0x1e)))
            (t 0x27272affff2aff2728282828282affffffffff2aff2affffff))
            (t 0x2a))))))
            (b
            (b
            (b
            (b
            (b
            (b (t 0x2a)
            (b (t 0x2a)
            (b (t 0x2727262aff282aff2727281f292aff28ffffffffffffff2827ffffffff1eff)
            (t 0x1e1e292926ffff2aff27ffffff))))
            (t 0x1e))
            (b (t 0x2a)
            (b
            (b
            (b
            (b
            (b (t 0x2a2723232728ffffff2827ffff2727ffff27ffffff1eff)
            (b (t 0x2727ff)
            (b (t 0x2727ff)
            (b (t 0x2727ff)
            (t 0x27272328ff22ffffff22222328ff2728ff272727252728ff25ffffffffffffff23ffffff27ffff)))))
            (t 0x1e))
            (t 0x291e1effff))
            (t 0x26))
            (t 0x26))))
            (t 0x24))
            (t 0x1c))
            (b (t 0x2a)
            (b
            (b
            (b (t 0x1e21211e1e1e2829ff29ff2828ffff29ff2626ffff1effffffffffffff)
            (b (t 0x1e1e1e28282affff2a23ffff2323ffff1effffff1effff)
            (t 0x1e1e29292a2929ffff29292affffffffffffff2aff1e1effff1e1effff2aff)))
            (t 0x1d21ff211dffff1d252225ff1dffffffff))
            (b (t 0x271e1e1e261effffffff1effff2aff25ff)
            (b (t 0x2a)
            (b (t 0x252526252526ffff26ff25ffffffff1eff)
            (t 0x212125252525252526ffff26ff25ffffff26ffffff26ff25ffffff))))))))))
         (b
          (b
           (b (t 0x2a292aff29292affff2aff26ffff2626ffff2aff2424ffff1c2affffff)
            (b
            (t 0x1c1e21211e1e272affffffffff2a271effff1e1effff2121292aff1effffffffff1cffffff)
            (t 0x2a26252affffff2aff1c1cffff)))
           (t 0x1c))
          (t 0x1c)))))
      (b
       (b
        (b
         (b
          (b
           (b
            (b
            (b (t 0x21202d21ffffff)
            (t 0x202eff252eff25ffff2520ffff2eff2d20ffff202affff2eff2d2dffff2d24ffff2eff))
            (t 0x2b))
            (t 0x21))
           (b (t 0x31)
            (b
            (b (t 0x252528312525ffff25ffffffff)
            (b (t 0x2429ff29ff242d24ffffff202dffff)
            (b (t 0x23242dff242424ffffffff)
            (t 0x2924242529ff25ffffff24ffff29ff2424ffff2424ffff29ff2424ffff2424ffff29ff))))
            (t 0x242020ffff24ff2420242dff2329ffffffffff))))
          (t 0x1c))
         (t 0x1c1c31ffff31ff))
        (b (t 0x31)
         (b
          (b (t 0x21)
           (b
            (b
            (b (t 0x20212129252cffff2c2d292b2b2cffff2cff2a292cffffffffffffff2affffffff)
            (t 0x2420242420ffffffff))
            (b
            (b
            (b
            (b (t 0x21)
            (b (t 0x2b2cff2dff)
            (b (t 0x2d)
            (b
            (b
            (b
            (b (t 0x292dff)
            (b (t 0x222dff)
            (b (t 0x2b2dff2d2c2cffff2dff22ffff222bffff2b2cffff22ff)
            (t 0x2d2222ffff2dff222c2b222c2bffffffffffff))))
            (t 0x2c))
            (t 0x21))
            (t 0x26262cffff2cff2cff)))))
            (t 0x2a202a29292affffff2aff2929ffff2929ffff2affffff2aff2021ffff2121ffff))
            (t 0x21))
            (t 0x21)))
            (b (t 0x212dff)
            (b (t 0x2121ff)
            (b
            (b (t 0x21)
            (b
            (b
            (b
            (b
            (b (t 0x2c2b2b2b2cff2bffffff2b2cffffff2cff2cff)
            (t 0x2d2d2b2bffff2dff2d2c2dffff2dff22222dffffffff22ffff2dff))
            (t 0x2a))
            (t 0x292bff))
            (t 0x2d2b2a2b2dff2bffffff2cffff2dff))
            (t 0x2b2b222dffffff2dff2c28ffff2820ffff202affff2a2c2c2b2dff2d2cffffffffffff)))
            (b
            (b
            (b
            (b
            (t 0x2a202822222b2b2b2cff2bffffffffff2c2bffff2cff222bffff2b2affff2cff222bffffffffff)
            (t 0x2c))
            (t 0x292aff2aff2929ffff2bff))
            (t 0x21))
            (t 0x21)))))))
          (b
           (b (t 0x202024ffff2dff21212dffff2dff21212d2d292affffff2dff21ffffffffff)
            (b (t 0x31)
            (b
            (b (t 0x2525282528ffff28ffffff28252d28ffffffff)
            (t 0x2020242428ffff28ff2d2828ffff282828292828ffff28ffffff28ffffff20ffffffff))
            (b
            (b
            (b (t 0x20)
            (b (t 0x29)
            (b (t 0x282728ff27ffff2728ffff24ff)
            (t 0x2829ff2928ffff2828ffff29ff2828ffff2828ffff29ff2828ffff))))
            (t 0x20))
            (t 0x282525ffff2cff282cff28ffff2828282824ffffff28ff2428ffff28ffff25ffff2cff)))))
           (b (t 0x31)
            (b
            (b
            (b
            (b (t 0x20202a2d2929ffff29ffffffff)
            (b
            (b
            (b
            (b
            (b
            (b (t 0x2c222bff2affff)
            (b (t 0x2b)
            (b
            (b (t 0x25)
            (b
            (b (t 0x282aff)
            (t 0x2a2a272aff272aff2aff2227ffff2aff22222a272a27ffffffffffffff222affffffff2aff))
            (t 0x2a2722ffff222a22ffffff2aff2aff292affff2aff)))
            (t 0x2b))))
            (t 0x292621ffff29ff2929262926ffffffffff2a262629ffffff2affff))
            (t 0x282829ffff29ff28262621212525ffffffffff29ff2626ffff2628ffff29ff282aff28ffffffff))
            (t 0x292725ffff29ff))
            (b
            (b
            (b (t 0x2a2cff2cff2d28282b2dffffff2bffff2dff2dff2b2bffff2bffff)
            (b (t 0x2a2bff25252a2a2bffffffffff)
            (t 0x2b22222a2a2a2bffffffffffff2bff222b2b2affff2bff2affffff)))
            (b (t 0x252bff)
            (b
            (b (t 0x25)
            (b
            (b
            (b (t 0x2d)
            (b (t 0x2b)
            (b (t 0x282bff2b2a2a28282bffff2affffff26ffff2bff26ffff262bffff2aff)
            (t 0x2b2a2b262828ffffffffff))))
            (t 0x26))
            (t 0x26)))
            (b (t 0x2a2a2bffff2d2a28ffff2dff2dff2b2a2a2bffffff2bffff26ffff)
            (t 0x26252a2a2a2bffffff2bff292a2729ffff2929ffff2929ffff29ffffff2a2a2a28ffffffffffff)))))
            (b
            (b
            (b (t 0x25262dff2a2dff2b2b2a282a2b2b2dffff2dff28ffffffffffffffff2bffff)
            (t 0x2b2225ffff2bff2525ffff2525ffff2bff2222ffff222bffff))
            (b (t 0x2921212629ff2529ff21ffffffff21ffff29ff29ff)
            (t 0x292621ffff29ff2121ffff2126262626ffffffffff29ff)))
            (t 0x2b2a2121ffff2aff292121ffff29ff2129ffffff2629ff2921ffff29ff21262129ffffffffffff))))
            (b (t 0x2c2c212bffff2cff2b2bffffff)
            (t 0x2d252dff252dffffff2d2726252526262129ffffffffffffffffff))))
            (t 0x21))
            (t 0x21))
            (t 0x21)))))))
       (b (t 0x31)
        (b (t 0x201c1cffff27ff)
         (b (t 0x2e2020ffff2eff1c1c1c201c1c1c20ffffff1fffff20ff1cffffffffff)
          (b (t 0x31)
           (b
            (t 0x3120202d2d20ffff2dff292121212125ffff25ff2521ffffffff29ffff29ff20ffffffff20ffff)
            (t 0x31))))))))
     (b
      (b (t 0x31)
       (b
        (b
         (b
          (b
           (b
            (b (t 0x3d3d3d3d403c3d3d414148ffff48ff46ffffffffffffffffff)
            (b (t 0x49)
            (b
            (b (t 0x49)
            (b (t 0x3d3dff)
            (b
            (b (t 0x3d)
            (b (t 0x48)
            (b
            (b (t 0x46)
            (b (t 0x4748ff4748ff47ffff4747ffff48ff44444748ff47ffffffff)
            (t 0x484847ffff48ff4747ffff4747ffff48ff)))
            (t 0x48))))
            (t 0x3d3d454546ffffffff48ff))))
            (b (t 0x4849ff4849ff4849ff48ffff4848ffff49ffff49ff48ff)
            (b (t 0x49)
            (t 0x48473e473e494848ffff49ffffffffffff49ff4645ffff454847ffffff49ff463dffff3d3dffff))))))
            (b (t 0x49)
            (b
            (b
            (b
            (b
            (b
            (b
            (b
            (b (t 0x414847ffff)
            (b (t 0x41414647ffffff463e46463effffffff47ffff)
            (t 0x474246ffff47ff474641ffff47ff474646ffff47ff41ffffff)))
            (t 0x46))
            (t 0x3d))
            (t 0x3d))
            (b
            (b
            (b (t 0x48)
            (b (t 0x49)
            (b
            (b
            (b
            (b
            (b (t 0x42)
            (t 0x4746444442474746464446ffffffffff44ffffffffffff47ff474446ffff47ff42ffff4242ffff))
            (t 0x41))
            (t 0x41))
            (t 0x453d3dffff45ff45ff453d3dffff463d453dffffffffff))
            (t 0x453d42ffff45ff4245ff453dffff3d42ffff45ff463d453d3d3d45ffffffffffffffff))))
            (t 0x454242ffff46ff46ff4444ffff4446ffff46474746ffffffff))
            (b (t 0x49)
            (b
            (b (t 0x47454947ffffff)
            (b
            (b (t 0x4141424146ffffffff)
            (t 0x42414546ff464546ffff46ff45ffff4541ffff46ff464644ffff46ff41ffffffff))
            (t 0x474647ff4647ff46ffff4646ffff47ff47ff42ffff47ff4246ffff)))
            (b (t 0x4846474747474747ffffffffff49ff49ffffff47ff)
            (t 0x494746474646ffff4646ffff49ff47ffffff464647ffffffff49ff))))))
            (b
            (b
            (b (t 0x4941414245ffffff43ffff3cff)
            (b
            (b
            (b (t 0x45)
            (b (t 0x46464846ffffff)
            (b
            (b
            (b
            (b
            (b (t 0x463e3effff46ff4346ff45ffff4545ffff41ff)
            (b
            (t 0x43434346ff46ffffff3e46ff464343ffff46ff3effff3e4346ff43ffffff3effff46ff46ff)
            (t 0x4446ff)))
            (t 0x41))
            (t 0x41))
            (t 0x45))
            (t 0x45))))
            (t 0x43))
            (t 0x474147ff4147ff47ff4141ffff47ff3e3e47ffffffff42454242ffff45ffffffff47ff)))
            (t 0x3c))
            (t 0x46)))
            (b (t 0x3c444440444040ffffffff41ffff4144ffff41ffff)
            (b (t 0x3c3cff)
            (b
            (t 0x4445ff4445ff454444ffff45ff44ffff4444ffff45ff44444445ff44ffffffffff3cff)
            (t 0x3c3c44434344ffffff45ffffff)))))
            (t 0x444040444440ffffffff3cffff44ff3c444441ffff44ff41ffffff444144ffffff44ff45ff))))
           (t 0x43))
          (t 0x38384dffff4dff))
         (b (t 0x49)
          (b
           (b
            (b
            (b (t 0x49)
            (b
            (b
            (t 0x3d3d49494848ffff49ff3e49ff49ff4849ffff49ff4849ff49ffffff4849ffffff3dffffff)
            (t 0x493d3dffff))
            (t 0x3d3d3d3d494947ffff49ff48423dffff48ff3dffffffffffff)))
            (t 0x3d49ff4947474648ffffff49ff49ff45ffff49ff3dffff3d3dffff49ff403d49ff40ffffff))
            (t 0x493c3c40ffff453c44ffff45ff4444ffff44443c4441ffffffffff49ffffff))
           (b
            (b
            (t 0x4944454545444445ffff44ffffff444444444445ffffffffffffff45ffffff49ff403d40ffffff)
            (t 0x3d))
            (t 0x493d3d3d3d464545ffffffff46ff3dffffff49ffff49ff)))))
        (b (t 0x49)
         (b (t 0x3838494449ffff493d414545ffffffffffffff)
          (t 0x493d403d4949483d4848ffffffffff49ff4646ffff3dffffffffff49ff3d38ffff)))))
      (b
       (b
        (b
         (b
          (b
           (t 0x383d3d40ff4040403c40ffffffff40ffff3d4440493d3d494545ffff3dffffffffffffffffffff)
           (b (t 0x3838ff)
            (b (t 0x49)
            (b
            (b (t 0x3c3c40ffff404040ffffff)
            (b (t 0x4045ff45404145ffffff45ff40ffff4040ffff45ff4045ff404045ff40ffffffff)
            (t 0x40403fffff3f40ffff45ff)))
            (t 0x49)))))
          (t 0x493d40ffff49ff3d3dffff3d493d49ffffffff49ff3d3d48ff3dffffff))
         (b
          (b
           (b
            (t 0x493c3c3c453d3d413dffffff41ff41ff3cffff3c3cffff3c3cffffffff3cffffff38ff)
            (t 0x3c3838383b3b383bffffffffff3cff38ffffff))
           (t 0x38))
          (t 0x43)))
        (b (t 0x3839ff)
         (b (t 0x3938ff)
          (b
           (b (t 0x39)
            (b
            (b
            (b (t 0x404046ffff46ff433d3d4446ff41ffffffffff)
            (b (t 0x46)
            (b
            (b
            (b (t 0x434443443affffffff)
            (t 0x453a3a3a3a45ffffff4545444544ffffffff45ff3a3affff4343443affffffffff45ffffff))
            (t 0x39393e41ffffff41ff3e39ffff3939ffff))
            (t 0x44444343ffff42ffff44ff44414442ffffff44ff41ffff))))
            (b (t 0x46)
            (b (t 0x414143ffff413dffff)
            (t 0x4142ff3d3d424141ffff42ff41ffffff41414142ffffff3dffff42ff3a3a43ffff43ff41ffffff))))
            (b (t 0x46)
            (b
            (b
            (b
            (b
            (b (t 0x3a453a3affff42ffff)
            (t 0x463a3a3a43423affffffff464444444445ff44ffffff44ffffff3affffffff))
            (b
            (b (t 0x423a3a444343ffff4343ffff3a434344ffff43ffffffffffff)
            (b
            (b
            (b (t 0x3a434343444343ffff43ffffffff43ffff)
            (t 0x4344ff3f3f44ffff44ff433fffff3f43ffff43ffff44ff4343ffff))
            (t 0x43))
            (t 0x443a43ffff)))
            (t 0x4244ff)))
            (t 0x40))
            (t 0x38))
            (b (t 0x3a45ff3a45ff3affff3a3affff45ff45ff3a3affff46ff38ff)
            (t 0x424142ff42414241ffffff42ff41ffff4141ffff41ffff46ff))))))
           (b
            (b
            (b
            (b (t 0x444040ffff383a3a453affffff3a46ff3affff3a3affff42ffffff)
            (b
            (b (t 0x3d393e4139ffffffff3f3a3a3a3a3f3affffffff3affffff3dffff)
            (t 0x3d3d3d3a3a3a3a42443affffffffffff45ff3dffffffff))
            (t 0x4139393d393dffffffffff3d453a3dffff45ff3dffffff)))
            (b
            (b
            (b
            (b (t 0x39404044ffff44ff3942ffff4239ffff44ff44ffff)
            (t 0x3a3a42424243ffffffffff43ff3a3affff3a45ffff45ff))
            (b (t 0x45)
            (b
            (b
            (b
            (b
            (b
            (b (t 0x4042ff3f42ff42ffff40ff)
            (t 0x43423f3f42ffff3a3a42ffff3fffff42ff3f3affff3a42ffff3f3a3a42ffffffffffff))
            (t 0x434342ffff423f3e413fffffffffff4241ffff4142423f3fffff42ff42ff4142ffffff41ffffff))
            (t 0x4242424242ffffffff))
            (b
            (b
            (b (t 0x39424043ffffff)
            (b
            (b (t 0x43)
            (b (t 0x433e3effff43ff)
            (b
            (t 0x403e3e3e3e404043ffff43403b43ffffffffffff43ff43423effff43ff3effffffffff)
            (t 0x433e40ffff43ff))))
            (t 0x424243ffff)))
            (t 0x4240454340ffff45ff42ffffff))
            (t 0x4244ff4044ff39ffff3939ffff45ff)))
            (t 0x3d3d3d3e43ff3dffffffff))
            (t 0x3a3a433a3dffff43ff3dffffff))))
            (b (t 0x45)
            (b
            (b
            (b (t 0x3939404042ffff42ff3939ffff393941ffffffffff)
            (t 0x4142ff424141ffff39ffff42ff3e3941ffffff))
            (t 0x41413e3effff3941ffffff))
            (b (t 0x39393e3e3e3e41ffffffffffff)
            (t 0x413939413d3d413dffffff3e413d3d41ffffffffffff3e3e41ffffffffffff41ff)))))
            (b (t 0x46)
            (b (t 0x4040ff)
            (b (t 0x393942ffff42ff4039ffff3939ffff42ff3939ffff42ff46ff40ff)
            (t 0x40403e393d3d41ffff413d3dffff39ffff41ff39ffffff3e41ffffffff46ff))))))
            (t 0x38))
            (t 0x38))))))
       (b (t 0x4349ff3946ffff)
        (b (t 0x49)
         (b
          (b (t 0x38)
           (b
            (b
            (b
            (t 0x463d46ff3a46ffffff463d3d433dffffffffff46463dffff46ff38ffff3845ffff38ff)
            (t 0x3846ff4246ff3846ffffff))
            (t 0x38))
            (t 0x38)))
          (t 0x3c3838ffff3cff38464638ffff46ff38ffffff))))))))
   (b
    (b
     (b (t 0x04010104ffff04ff00ff00ffff04ff00ff)
      (b (t 0x00)
       (b
        (b (t 0x00)
         (b
          (b
           (b
            (b
            (b
            (b (t 0x020202020501020206060dffff0dff0bffffffffffffffffff)
            (b (t 0x0e)
            (b
            (b (t 0x0e)
            (b (t 0x02)
            (b
            (b (t 0x02)
            (b (t 0x0d)
            (b
            (t 0x0d0d0cffff0dff0cff0cff0dff0c0dff0c0dff0cffff0cff0dff09090c0dff0cffffffffff0bff)
            (t 0x0d))))
            (t 0x02020a0a0bffffffff0dff))))
            (b (t 0x0d0eff0d0eff0d0eff0dffff0dff0effff0eff0dff)
            (t 0x0d0c030c030e0dff0effffffffffff0eff0bff0a0d0cffffff0eff0bff02ff0eff)))))
            (b (t 0x0e)
            (b
            (b
            (b
            (b
            (b
            (b
            (t 0x0b0c0bff0cff0c0bff0cff0c0bff0cff06ffffff06060b0cffffff0b0cffffff060d0cffffffff)
            (t 0x02))
            (t 0x02))
            (b
            (b
            (b (t 0x0d)
            (b (t 0x0e)
            (b
            (b
            (t 0x06060c0b0909070c0c0bffff09ffffffffffff0cff0c0bff0cff07ffff07ff07ffffff)
            (t 0x0a02ff0aff0aff0a02ff0b020a02ffffffffff))
            (t 0x0a07ff0aff070aff0a02ffff07ff0aff0b020a0202020affffffffffffffff))))
            (t 0x0a07ff0bff0bff09ff090bffff0cff))
            (b (t 0x0e)
            (b
            (b (t 0x0c0a0e0cffffff)
            (b
            (b (t 0x060607060bffffffff)
            (t 0x07060a0bff0b0a0bffff0bff0affff0aff0bff0b0b09ffff0bff06ffffffff))
            (t 0x0c0b0cff0b0cff0bffff0bff0cff0cff07ffff0cff0bff)))
            (t 0x0e0c0b0c0bff0bff0eff0cffffff0b0b0cffffffff0eff0d0b0c0eff0effffff0cffff)))))
            (b
            (b
            (b (t 0x0e0606070affffff08ffff01ff)
            (b
            (b
            (b (t 0x0a)
            (b (t 0x0b0b0d0bffffff)
            (b
            (b
            (b
            (b
            (b (t 0x0b03ff0bff080bff0affff0aff06ff)
            (t 0x090bff0808080bff0bffffff030bff0b08ff0bff03ffff03080bff08ffffff03ffff0bff0bffff))
            (t 0x06))
            (t 0x06))
            (t 0x0a))
            (t 0x0a))))
            (t 0x08))
            (t 0x0c060cff060cff0cff06ff0cff03030cffffffff070a07ff0affffffff0cff)))
            (t 0x01))
            (t 0x0b)))
            (b (t 0x010909050905ffffff06ffff0609ffff06ffff)
            (b (t 0x01)
            (b (t 0x090aff090aff0a09ff0aff09ffff09ff0aff0909090aff09ffffffffff01ff)
            (t 0x010109080809ffffff0affffff)))))
            (t 0x090505090905ffffffff01ffff09ff01090906ffff09ff06ffffff090609ffffff09ff0aff))))
            (t 0x08))
            (t 0x000012ffff12ff))
           (b (t 0x0e)
            (b
            (b
            (b
            (b (t 0x0e)
            (b
            (t 0x0e02ff02020e0e0dff0eff030eff0eff0d0effff0eff0d0eff0effffff0d0effffff02ffffffff)
            (t 0x020202020e0e0cffff0eff0d07ff0dff02ffffffffffff)))
            (t 0x020eff0e0c0c0b0dffffff0eff0eff0affff0eff02ffff02ff0eff05020eff05ffffff))
            (t 0x0e010105ffff0a09ff0aff09ff0909010906ffffffffff0effffff))
            (b
            (t 0x020e090a0a0a09090affff09ffffff09090909090affffffffffffff0affffff0eff05ffff)
            (t 0x0e020202020b0affffff0bff02ffffff0effff0eff)))))
          (t 0x0e0205020e0e0dffff0eff0bff02ffffffffff0eff02ff00000e090effff0e0affffffffff0eff)))
        (t 0x0e))))
     (t 0x00))
    (b (t 0x15)
     (b
      (b
       (b (t 0x00)
        (b
         (b
          (b (t 0x0f0512ffff)
           (b
            (b (t 0x0408ff04040412ffff12ff04ffffff)
            (b (t 0x12)
            (b (t 0x12)
            (b (t 0x110412060912ffffff12ff090912ffff12ff04ffffffff040e0412ffffffff)
            (t 0x04040f0912ffff12ff11ffffff)))))
            (t 0x0412ff)))
          (b
           (b
            (b (t 0x05)
            (b (t 0x04)
            (b (t 0x1112ff04ff)
            (b
            (b
            (b
            (b
            (b (t 0x11060f0eff0fff0eff06ff06ffffff050e0e100cff0effffff10ffffff)
            (b (t 0x09090a0fffffff0fff09ff09ff060609060fffff09ffffffff)
            (b
            (b (t 0x0a)
            (b (t 0x11)
            (b
            (b (t 0x0e0c0f0f11ffff0effffff)
            (b
            (b (t 0x0e0e0fffff)
            (t 0x0f0a0fff0c0fff0c0a0a0f0cff0fff0fff0f0cff0affff0fff0e0fff0affffffffffffffff))
            (t 0x0f)))
            (t 0x0f0eff0fff0fff))))
            (b (t 0x0e0e0e0fffffff)
            (b (t 0x0d0eff0e0d0b0b0effff0effffff0eff0dffff0d0e0fff0fff0effffff0eff)
            (b
            (b (t 0x0d0b0effff0fff0eff)
            (t 0x0e06ff0eff0b0effff0e060e0e06ff0b0b0effffffff0bffffff0effff0fff))
            (t 0x0c0c0c0b0effffffff0fff)))))))
            (b
            (b
            (b (t 0x05050a0a0a0a0dffffffffffff)
            (t 0x0d0aff0dff0d09ff0dff0dff0a09090d09ffffffffff0dff05ffff05ff0dff))
            (t 0x0d050d0affffff0dff))
            (t 0x0d05ff050e0cff05ffffff0eff05ff05050eff0d0eff0d0effffff0a050dffffffffff0eff)))
            (b
            (b
            (b (t 0x0e0e05050e05ff0cffffff05ffffff0cff)
            (t 0x0d0a0a05050dff090dff09090dffffffff05ffffffffff0dff0cff))
            (t 0x0c))
            (t 0x0c)))
            (b (t 0x1109ff09ff0d090911ff09ffffffff)
            (t 0x0b0b090dffffff050dff0dff0aff0dff09090910ffffffffff)))
            (t 0x1106ff12ff0c10ff090509ffff09ff05ff0dff0dffffff)))))
            (t 0x04))
           (t 0x05)))
         (b
          (b
           (b (t 0x05)
            (b (t 0x12)
            (b
            (b
            (b
            (b
            (b (t 0x120cff0f0910ffffff)
            (b (t 0x05050d0aff0dff0affffff100f10ff10ffff0e10ff10ff0d10ffff0dffffff)
            (b
            (b (t 0x0d)
            (t 0x11100f1011ff1110ffff1011ffff11ff06ffffff060611ffff06060611ffffffffff06ffff11ff))
            (t 0x1011ff))))
            (t 0x09090dffff0fff0f0dff0d090eff0e0dff0eff09090d0eff0dffffffffff0f06ff0dffffffffff))
            (b (t 0x040e0d0d0d0d0eff0eff0d0effff0dffffffff0effff06060611ffffff04ffffff)
            (b (t 0x12)
            (b
            (b (t 0x0c)
            (b
            (b (t 0x0e10ff)
            (b (t 0x0f100fffff)
            (b (t 0x10)
            (b (t 0x06100f0b10100bffff10ff0fffffff0f10ffffff0fffff)
            (t 0x0f10ff0f10ff0f10ff0fffff0fff10ff06ffff)))))
            (t 0x0f10ff100fff06ffff10ff0f10ff06ffff10ff10ff10ff)))
            (b (t 0x0612ff1011ff12ff0fffff0fff12ff0e0f10ff0e06060f10ff0fffffffffffffff)
            (t 0x110611ff06ffff12ff))))))
            (t 0x05))
            (t 0x05))))
           (b (t 0x15)
            (b (t 0x0804ff)
            (b
            (b (t 0x0807ff)
            (b (t 0x15)
            (t 0x080808080808090dff0dff09ff0dffffff11ff08ffffffffff0811ff0811ff08ffff08ff08ffff)))
            (t 0x0415ff)))))
          (b (t 0x15)
           (b (t 0x040415ffff150915ffff15ff090c15ff09ffffff09ffff)
            (b
            (t 0x040c0c08ff0c0b0c0c0bffffffff0c0c0c110dff11ff0cffffffff0cffffffff15ff04ffff)
            (b (t 0x15)
            (b (t 0x0c0c0c08ffff080cffff0cff0cff090cffffff09ff)
            (t 0x0915ff1115ff09ffff09ff15ff15ff0c10ffff15ff09090cffffff)))))))))
       (t 0x0004ff000004ffff04ff00ff04ff04ff04ff040403ffff04ffff04ff00ffff000bffff0bff0bff))
      (t 0x0b)))))
  (b
   (b
    (b
     (b
      (b (t 0x07070b0808ffff07ffffff0bff07ff)
       (b (t 0x19)
        (b
         (b
          (b
           (b
            (b
            (b
            (b
            (b (t 0x090909090c080909140d0dffff12ffffffffffffffffff)
            (b
            (b
            (b (t 0x151414141414ffffffff1415ffffff14ff)
            (t 0x0909131314ffff14ff11151415ff0affff15ff130affff0a13ffff15ff12ffffff12ffffff))
            (b
            (b
            (b
            (t 0x12121313131314ffff14ff13ffffff1313131313ffffffff10101313ffffffffffffff14ff09ff)
            (t 0x121111ffff1109ffff12ff))
            (t 0x09))
            (t 0x09)))
            (t 0x15)))
            (b
            (b
            (t 0x10100dffff10ff1008080c0c10100cffffffffffff10ff080d0d10ffff10ff0dffffffffff11ff)
            (t 0x0d10ff10100dffff10ff08ffff0811100f0fffff10ff08ffff0808ffff08ffffff))
            (b
            (b
            (b (t 0x080d0d100c100cffffffffff10ff0dffff)
            (t 0x0808101010101011ff10ffffffff10101010ffffffffffffff11ff))
            (b (t 0x15)
            (b (t 0x11111114ffffff1214ff1412ffff14ff14ff0fffff0f13ffff08ff)
            (b
            (b
            (b
            (b
            (b (t 0x11)
            (b (t 0x12)
            (b (t 0x0d11ff)
            (b (t 0x0d0dff)
            (b (t 0x12)
            (b
            (b
            (b
            (b (t 0x12)
            (t 0x0a0a120a0f0fffffffffff0f0f0f12ffffff12ff0a0a0f12ff0affffffff0f0f0f12ffffffffff))
            (t 0x10))
            (t 0x11110a12ff0f11ffffffff))
            (t 0x0d0d1211ffffff)))))))
            (t 0x0f))
            (t 0x110e11ff0effff0e0d0d0d0d13ffffff0a0a13ffffffffffff13ff))
            (t 0x0f0f0d0d0e11ffffffffff15ff))
            (t 0x0815ff)))))
            (b (t 0x1513131314121315ffffffffff15ff15ffffff120815ffffff)
            (b
            (b
            (b
            (b
            (b (t 0x14)
            (b
            (b (t 0x0e0e11ffff0e0e0e1109ffffffff12091109090911ffffffffffffffff)
            (t 0x0911ff11ff0912ffff12ff0911ff0911ff11ffffff))
            (b (t 0x0d12ff)
            (t 0x130e0e131213ff13ff0effff13ff1010ffff1012ffff13ff1213ff0effffffff0dffff13ff))))
            (t 0x12101212110effffff10ffffff))
            (b
            (b (t 0x131212ffff12131212121312ffffff13ffffffffff15ff1413ffff)
            (b (t 0x120e0e1212121212ffffffff13ffffff13ff12ffff)
            (t 0x120d0effff12ff0d0dffff0d0e0d111111121112ffff11ffffffff1012ff12ff0dffffffffffff)))
            (t 0x1315ff15ff1113ffff15ff)))
            (t 0x09))
            (b (t 0x0909ff)
            (b (t 0x14)
            (b (t 0x131312ffff13ff13120dffff13ff1213ff1213ff1213ff0dffffffffff12ff)
            (t 0x131314ffff14ff0d13ffff)))))))))
            (t 0x0f))
            (t 0x190707ffff))
            (b
            (b
            (b
            (b
            (b (t 0x0c)
            (t 0x11111010ffff11ff1010ffff1010ffff11ff1010101011ffffffff11ff11ff11ffff10ffff15ff))
            (t 0x09))
            (t 0x15150909111112ffff12ff0909ffff09ffffffffff15ff))
            (t 0x150d10ff10ff0810ffff10ff101011ff10ffffff08080cffffffff15ff))
            (b (t 0x15)
            (b
            (b (t 0x0909091111141213ffff1313ffff15ffffff15ff09ffffffff0c090cffffff)
            (b (t 0x0915ff09090909131315ffff15ff0e14ff09ffffffffffffff)
            (t 0x0915ff1514141415ffff15140a15ffffff1415ffffffffff15ff09ffff0909ffff15ff)))
            (t 0x15)))))
           (b (t 0x0709091415ff15ff12ffffff15ff090cffff0c09ffff15ff09ffff)
            (t 0x1115ff15ff151015ffff07ffff15ff)))
          (t 0x07))
         (t 0x07))))
      (t 0x07))
     (b (t 0x1c)
      (b
       (b (t 0x1207070b0a0bff0bff0b0b0b0707ffff07ffffff0bffffff07ffffffff12ff)
        (b
         (b
          (b
           (b
            (b (t 0x0c)
            (b (t 0x0c0cff)
            (b
            (b (t 0x0c)
            (b (t 0x19)
            (t 0x0b18ff180d0dffff18ff15ffff151415ff15141415ffffff14ffff15ff1414ffff15ffff0bffff)))
            (b
            (b
            (b (t 0x0b150d0bffffff)
            (b
            (b
            (t 0x0d0d0d18ffffff18ff16160d181817ffff16ffffffff1516150d0d1616ffffffffffffffff)
            (b (t 0x1617ff17ff17ff17170d17ff1617ff1617ffffff160dffffffff17ffff)
            (b
            (b
            (b (t 0x17)
            (t 0x1617ff171616121217ff17ff16ffffffffff17ff0dffff0d161616161616ffffffff0dffffffff))
            (t 0x15))
            (t 0x17))))
            (t 0x1317ff)))
            (t 0x1416ff0d16ff101415ff10101414ffffffffffffff1514ffff16ff1416ff1016ffffff))
            (b
            (b (t 0x141010ffff16ff)
            (b
            (b
            (b
            (b (t 0x14)
            (t 0x0d18ff180d0dffff18ff0d18ffff180d0dffff17161817171817ffffffff0dffffffffff18ffff))
            (t 0x17))
            (t 0x140c0cffff))
            (t 0x1417ff17141517ffffff171617ffffffff170c0c1114ff11ffffffffff)))
            (t 0x171016ffff19ff1319ff18ffff))))))
            (b
            (b
            (b
            (b (t 0x0f0eff)
            (t 0x0f0f18ffff0f0f0f0f0fffffffff0f0f0f0f1410101014ffffff0fffff14ff0fffffffffffffff))
            (t 0x0b))
            (t 0x0f))
            (t 0x0b0b0fffff)))
           (b
            (b
            (b
            (b
            (b (t 0x0b)
            (t 0x13131313131418ff13ffffffffffff181313ffff1312131312ffffffffffff18ff0f13ff13ffff))
            (t 0x0b))
            (b
            (b (t 0x171713ffff131010101810ffffffff1cffffff101013ffffff)
            (t 0x1310130f13130fffffffff13ffffff13ff))
            (t 0x101013131013ffffffffff)))
            (t 0x1c0b0bffff))
            (t 0x10101c101cffff101310ffffffffff1cff)))
          (b (t 0x0b0cff)
           (b (t 0x0b0b141414100c10ffff0cffffff17ffff19ff180bffffffff0bff)
            (b
            (b
            (b (t 0x0b)
            (b
            (b (t 0x0d18ff1314ffff)
            (t 0x181810ffff18ff1418ffff101018ffff1211110c14ffffff10101017ffffffffffffff))
            (b
            (b (t 0x141012ffff14ff1018ff14101010ffffffffff)
            (b (t 0x15)
            (b (t 0x131314ffff13ff)
            (b
            (b (t 0x0c0c0c10101014ffffffffffff14ff0c11ffff1111ffff14ff13ff)
            (t 0x0c15ff1315ff0c15ff0cffff0c0cffff15ffff15ff))
            (t 0x1315ff)))))
            (b (t 0x1515ff)
            (b
            (b
            (b
            (b
            (b (t 0x0c0c1111111114ffffffffffff)
            (t 0x0c0c1114ff1014ff14ff1010ffff14ff111014ff14ffffff0cffffffff))
            (t 0x111114ffff14ff0c14ffff))
            (t 0x140c11ffff110c141415ffffffffff15ff0c0c15ff1315ff0cffff0c140cffffff0cffffff))
            (b
            (b
            (b
            (b (t 0x11)
            (b
            (b (t 0x1516ff16ff)
            (t 0x161515ffff151611131311111116ff1316ff1316ff16ffffff1511ffffffffffffffffffff16ff))
            (t 0x1518ff181816ffff1616ffff13ffff1315ffff1516ffff)))
            (b
            (b
            (b
            (b (t 0x151214ffff15ff)
            (t 0x151215ff151212ffff12150dffffff15ff0dffff0d15ffff0d15ff1215ffffffff))
            (t 0x151213ffff15ff1313ffff))
            (t 0x15151516ffffff16ff141415151212ffff14ffff15ff14ffffffff))
            (t 0x16)))
            (t 0x1010161110ffff1010ffff10ffffff))
            (t 0x1010100d16ffffffff160d10ffff0dffff16ff0d16ffff)))
            (b
            (b (t 0x161515ffff1515ffff16ff1016ff0d0d1010ffffffffff)
            (t 0x0d16ff0d0d151516ffff15ffffff0dffff18ff))
            (t 0x171517ff1317ff15ffff1515ffff0cffff18ff)))))))
            (t 0x0c))
            (t 0x0c)))))
         (b
          (b (t 0x0c0b0b0b1819ffffff19ff0cffffff)
           (b (t 0x19)
            (b
            (b
            (b (t 0x19)
            (b (t 0x190b18ffff0b0b191016ffff18ffffffff)
            (t 0x190b15ffff19ff0b180b19100dffff19ff191910ffff19ff0bffffffffffff)))
            (t 0x0f))
            (t 0x19))))
          (t 0x190c16ffff160b190b0b190b0bffff0bffffffffffffff))))
       (t 0x07071cffff))))
    (b (t 0x38505038ffffff)
     (b
      (b
       (b
        (b
         (b
          (b
           (b (t 0x2832343431272c2c272c2cffffffff34ffffff34ffffff34ffffff)
            (b
            (b (t 0x27272bffff2b272b2a30ffffffffff)
            (b
            (b (t 0x2b2b2b2b2b2b2b2b2c2cffffffffff30ff2bffffff2bffffff2a2b2bffffff)
            (t 0x2b2b34ffff34ff2b2b30ffffff))
            (t 0x34273034ffffff)))
            (t 0x2c38ff2c38ff2fffff2f2cffff2c2cffff2c34ffff)))
           (t 0x23))
          (t 0x382323ffff))
         (b
          (b
           (b
            (b (t 0x2b2727ffff342828ffff2828313034ffff34ff28ffffffffff)
            (b
            (b
            (b (t 0x272f2f2e2f2e2effffffff2f2f2f2f2f302fffffffff2fffffff2fffffff27ffff)
            (t 0x2c2c2fffff2f2f2b2b2fffff2fff2fff2b2fffffffff2fff2c2fff2f2fffffffff))
            (t 0x2734ff2f2f2f30ffffff2f30ff2f30ff2fffff2f2fffff2fffff34ff2fffff2f27ffff2727ffff))
            (t 0x342c2fffff2f2fffff2f2f2c2fffff2cffff2fff27272f2f2bffff2fff2f34ff27ffffffffffff)))
            (b (t 0x2828ff)
            (b (t 0x2828ff)
            (b
            (b (t 0x28)
            (b
            (b (t 0x342c2c34ffffff34ff333233ff32ffffff)
            (b
            (b (t 0x32303234ffffff)
            (b
            (b
            (b (t 0x2d2cff)
            (b (t 0x2c2dff)
            (b (t 0x30303031ff30ffffff30303130ffffff30ffff32ff2cff)
            (t 0x2f31ff31ff31ff31323231ffff32ff3131ffff31ffffff))))
            (t 0x2c))
            (t 0x32)))
            (b
            (b
            (t 0x2d34ff32323131ffff32ff3134ff34ffffff3132ffffff323131ffff2d2c3231ffffffffff32ff)
            (b (t 0x32323131ffff32ff3129ffff2929ffff32ff29313132ffff32ff31ffffffff)
            (t 0x323231ffff32ff312cffff2c2cffff2c3132ffffff)))
            (t 0x34323232322f2f3234ffffffffff34ff34ffffff3133ffffff34ff))))
            (b
            (b
            (b
            (b (t 0x34)
            (b (t 0x34)
            (b
            (b
            (b
            (b
            (b (t 0x34)
            (t 0x3132ff322d2f3231312f2f32ffffffff32ff3131ffff32ffff2dffffffff3231322fffffffffff))
            (t 0x2d))
            (t 0x2d))
            (t 0x2c))
            (t 0x2c))))
            (t 0x30282dffff30ff2830ffff30302d3028ffffffff2831ff282830ffff2830ffffffffff32ff))
            (t 0x30))
            (b (t 0x3130ff)
            (b
            (t 0x31302d2dffff31ff2d30ff30ffffff302f2fffff2f2f2d2d2dffffff2f2fffffffffff)
            (t 0x323233ffff33ff3231ffff))))))
            (b
            (b
            (b
            (b
            (b
            (b
            (b
            (b (t 0x332931ffff)
            (b (t 0x32)
            (b
            (b
            (b (t 0x31292e2e292e31ffffff2929312e312effffffffffffffffff31ff31ff2f31ffff)
            (t 0x31302931ff31ff29312effffff31ffffff))
            (t 0x2c))
            (t 0x2c))))
            (t 0x30))
            (t 0x30))
            (t 0x2e30ff))
            (b (t 0x34)
            (b
            (b (t 0x2d282d30ff28ffffff282828282d2c28ffffffffffff30ff30ffff)
            (t 0x32292c2c2c32ff2cffffff29ffffff))
            (t 0x32322d313232312f31343232ffff2fffffffffffffffffffff34ff2c32ffff))))
            (t 0x30282dffff30ff2d2cffff2c2cffff30ff2d2effff34ff34ff))
            (t 0x27))
            (t 0x3034ff3034ff31ffff3127ffff34ff))))))
           (b
            (b
            (b (t 0x2834ff)
            (b
            (b
            (b
            (b
            (b (t 0x3331272f32323233ff33292932323232ffffffffffffff32ffffff32ffffffffff)
            (t 0x30303031ffffff))
            (t 0x28))
            (t 0x28))
            (t 0x34342f2f342932ffff34ff33ffffff313333323433ffffffffffffffff))
            (b
            (b
            (b
            (b
            (b
            (b
            (t 0x2929323234ffff343334ffff292934ffffffffffff34ff333232323232ffffffffff33ff33ffff)
            (t 0x31))
            (t 0x30))
            (t 0x333332313232ffffffffff34ff))
            (t 0x3134ff))
            (t 0x28))
            (t 0x28))))
            (b (t 0x2828ff)
            (b (t 0x2828313030313030ffff31ff30ffffff27ffff31ff28ffffff28ff)
            (b (t 0x34)
            (b
            (b
            (b (t 0x3234ff)
            (b (t 0x28332d2dffff33ffff)
            (t 0x34303334ff34ffffff3429343229323334ff29ffffffff29ffffffff33ffff34ff)))
            (t 0x28))
            (t 0x28))))))
            (b
            (b
            (t 0x28282831ff34343328332934ff3334ff2934ff33ffffff3034ffffffffffffff28ffffffff)
            (t 0x272bff2bff2bff2bff))
            (t 0x313130333430333232ffff313033ffffffffffffffffff34ff2828ffff2827ffff34ff))))
          (t 0x28282834ff282b27282833332cffff33ff31ffffffffffffffffff)))
        (b
         (b
          (b (t 0x2735ff232323262623232327ffffffffff27ff23ffffffffff)
           (b (t 0x38)
            (b (t 0x3438ff)
            (t 0x27272727272734ffff34ff303028282c2828ffff2c28ffffffffffff30ff27ffffffffffff))))
          (t 0x2327ff))
         (t 0x2e)))
       (b
        (b
         (b
          (b (t 0x24)
           (b
            (b
            (b
            (b
            (b
            (b
            (b
            (b (t 0x31)
            (b
            (t 0x2f2f2d2f2e2e2f26302fffffffffffffffffff31ff31ff25252d2d30ffff30ff2effffffff)
            (t 0x2531ff)))
            (t 0x25))
            (b (t 0x2d2dff)
            (b (t 0x2530ff2dff)
            (b (t 0x2530ff)
            (b
            (b (t 0x25)
            (b
            (b
            (t 0x2e2fff2a2a2a2e2e2e2e2c2e2cffffffffffffffffff2fff2929ffff2e2e2a29ffffffffff2eff)
            (t 0x2e))
            (t 0x2e)))
            (t 0x2531ff2e2e2f2e2affff2fff2effffff2e2e2a2f2effffffff2effff31ff2e2fff2effffff))))))
            (t 0x2b))
            (t 0x23))
            (b
            (b
            (b (t 0x252dff2eff2cff)
            (b (t 0x2d28282d2d2c2c2d2c2cffff2cffffffffff2dff2c2cffff2cffffffff)
            (t 0x25252c2c2d2d2c2cffff2cffffffffffff)))
            (t 0x2c24242824ffffffff))
            (b
            (b (t 0x28242c2924ffffffff)
            (b (t 0x31)
            (b (t 0x2525312f2fffff2affffff2a31ff25ffff2525ffff25ff)
            (t 0x252525252a2a31ffff31ff25ffffffffff))))
            (b
            (t 0x252525313030ffff31ff3031ff30ffff3030ffff3025ffff2525ffff25ffffff252525ffffffff)
            (t 0x25252f2f2f30ffffff2dffffff30ff30ff2525ffff30ff2828ffff2825ffff)))))
            (b
            (b
            (b
            (b
            (b (t 0x2d)
            (b (t 0x31)
            (b
            (b
            (b
            (b
            (b (t 0x2f2eff)
            (b
            (b (t 0x2a292a292c2dffffffffff)
            (t 0x2a292d2eff2d2eff2dffff2d2dffff2d2dffff2d29ffff2929ffff2929ffffffff))
            (t 0x2f2e2e2e2e2effffffff2effff2fff2e2fff2effff)))
            (t 0x2c2c2c2d2d2affff2dff2cffffffff))
            (b
            (b (t 0x2e)
            (b
            (t 0x2a2dff2d2d25ffff2dff2a2affff2a2affff2dff25252d2525ffff25ffffff2dff2dffffff)
            (t 0x2d2d2525ffff25252dffffffff2dff)))
            (t 0x30)))
            (t 0x2d2d2a2affff2dff2dff2b2effffff2d2d2effff2eff2dffff2b2dff2bffff))
            (b
            (b
            (b
            (b
            (b (t 0x2d)
            (b (t 0x2e)
            (b
            (t 0x29292e292e2d2dffff2effffff2b2b2effff2e26262b2effffffffff2eff2eff29ffffffff2bff)
            (t 0x2e))))
            (t 0x2d))
            (t 0x24))
            (t 0x2d30ff302e2effff30ff2bffff2b2dffff30ff))
            (t 0x2f2f2bffff2fff2d24ffff2424ffff30ff)))))
            (t 0x2525292eff2eff2525ffff2eff2828ffff28ffffff30ff))
            (b (t 0x31)
            (b
            (b (t 0x312e2effff2e312f2fffff31ff2f2fffff2f2fffff31ffffff)
            (b (t 0x2525ff)
            (b (t 0x2530ff25ff)
            (t 0x25252d2e2d2d2effffffffffff2e2f30ff302f2fffff30ff2effff2e2effff25ffffff))))
            (t 0x3025252525252f2f302f2fffff30ff2f2fffff2fffffffffff30ff2effffffffff))))
            (b (t 0x30)
            (b
            (b (t 0x242429292cffff29ffffff)
            (b (t 0x24242cffff2f2b24ffff242b2b2dffff2dffffff24242cffffffff)
            (b (t 0x292cff2c24ffff)
            (b (t 0x24282cff2cff2828ffff2cff2c29ffff2cff29ffff)
            (t 0x24242d2c2cffff2dff2cffffff2c2c2c2dffffff24ffff)))))
            (t 0x2d30ff30252e2e2e2e2effffffff2fffffff30ff2fffff))))
            (b (t 0x31)
            (b (t 0x2b2bff)
            (b (t 0x2c292424282828282cffffffff2cff24ffffffff29292cffff2cffffff2dff2bff)
            (t 0x313124242b2d24ffffffff24ffffff31ff))))))
            (t 0x31)))
          (t 0x23))
         (t 0x24))
        (t 0x27)))
      (b
       (b
        (b (t 0x2324ff232327ffffff)
         (b (t 0x31)
          (b
           (b (t 0x23)
            (b (t 0x23312c2dffff31ff23ffff)
            (b (t 0x31)
            (b (t 0x313128ffff31ff31ff252531ffff282825252e31ffffffffffffff25ff)
            (t 0x2323282e31ff28283025ffffffffffffff)))))
           (t 0x31232d2d30313030ffff2dffffffff2bffffff31ff313123253123ffffffffffff))))
        (t 0x23))
       (t 0x3834342c38ff34ffffff2effff38ff)))))
   (b
    (b
     (b (t 0x38)
      (b
       (b
        (b (t 0x4a404dffff)
         (b
          (b (t 0x3f43ff3f3f3f4dffff4dff3fffffff)
           (b (t 0x4d)
            (b (t 0x4d)
            (b (t 0x4c3f4d41444dffffff4dff44444dffff4dff3fffffffff3f493f4dffffffff)
            (t 0x3f3f4a444dffff4dff4cffffff)))))
          (t 0x3f4dff)))
        (b
         (b
          (b (t 0x40)
           (b (t 0x3f3fff)
            (b (t 0x4c4dff3fff)
            (b
            (b
            (b
            (b
            (b
            (t 0x4c414a4949ffff4aff4941ffff4141ffff41ffffff4049494b4747ffff49ffffff4bffffff)
            (b (t 0x4444454affffff4aff4444ffff4444ffff414144414affff44ffffffff)
            (b
            (b (t 0x4444444544ffffffff)
            (b (t 0x4c)
            (b
            (b (t 0x49474a4a4cffff49ffffff)
            (b
            (b (t 0x49494affff)
            (b
            (t 0x454aff474aff4745454a4247ffff4aff4aff4a4747ffff45ffff4aff494aff45ffffffffffffff)
            (t 0x4a)))
            (t 0x4a)))
            (t 0x4a4749ffff4aff4aff))))
            (b (t 0x494040494740ffffffff494affffff)
            (b (t 0x4849ff4948464649ffff49ffffff49ff48ffff48494aff4aff49ffffff49ff)
            (b
            (b (t 0x484649ffff4aff49ff)
            (t 0x494141ffff49ff4649ffff494149494141ffff464649ffffffff46ffffff49ffff4aff))
            (t 0x4747474649ffffffff4aff)))))))
            (b
            (b
            (b (t 0x40404545454548ffffffffffff)
            (t 0x484545ffff48ff484444ffff48ff48ff4544444844ffffffffff48ff40ffff4040ffff48ff))
            (t 0x48404845ffffff48ff))
            (b (t 0x49)
            (b (t 0x404049ff4849ff4849ffffff454048ffffffff)
            (t 0x484040ffff40494747ffff40ffffff49ff4040ffff)))))
            (b
            (b
            (b (t 0x49494040494040ffff47ffffff40ffffff47ff)
            (t 0x484545404048ff4448ff444448ffffffff40ffffffffff48ff4747ffff))
            (t 0x47))
            (t 0x47)))
            (b (t 0x4c4444ffff4444ffff4844444cff44ffffffff)
            (t 0x46464448ffffff4048ff48ff4540ffff48ff4444444b44ffffffffffff)))
            (b (t 0x474bff444044ffff44ff4040ffff48ff4448ffffff)
            (t 0x49494c41ffffff4141414141ffffffff3fffff4dff))))))
          (t 0x3f))
         (t 0x40)))
       (b
        (b
         (b (t 0x40)
          (b (t 0x4d)
           (b
            (b
            (b
            (b
            (b (t 0x4d4747ffff4a44444b48ffffffffff)
            (b (t 0x4040484540ffff48ff45ffffff4b4a4bff4bffff494bff4bff484bffff48ffffff)
            (b
            (b (t 0x48)
            (t 0x4c4b4a4b4cff4c4bffff4b4cffff4cff41ffffff41414cffff4141414cffffffffff41ffff4cff))
            (t 0x4b4cff))))
            (b
            (t 0x4a4848ffff484449ff494848ffff49ff44444849ff48ffffffffff4a4141ffff48ffffffff)
            (t 0x444448ffff4aff)))
            (b
            (b
            (t 0x494848484849ff49ff4849ffff48ffffffff49ffff41414141414141ffffffff4cffffff3fffff)
            (t 0x3f))
            (b (t 0x4d)
            (b
            (b (t 0x47)
            (b
            (b (t 0x494bff)
            (b (t 0x4a4b4affff)
            (b (t 0x4b)
            (b (t 0x414b4a464b4b46ffff4bff4affffff4a4bffffff4affff)
            (t 0x4a4bff4a4bff4a4bff4affff4a4affff4bff41ffff)))))
            (t 0x4a4bff4b4a4affff41ffff4bff4a4bff41ffff4bff4bff4bff)))
            (b
            (b (t 0x494a4bff4941414a4bff414a4affffffffffffffff)
            (t 0x414dff4b4b4b4b4b4bffffffffff4cff4dff4affff4a41ffff4dff))
            (t 0x4c414cff41ffff4dff))))))
            (t 0x40))
            (t 0x40))))
         (b (t 0x50)
          (b (t 0x433fff)
           (b
            (b (t 0x433f423fffffff)
            (b (t 0x50)
            (b (t 0x434cff434cff43ffff4343ffff43ff)
            (t 0x4343434343434448ff48ff4444ffff48ffffff4cff43ffffffffff))))
            (t 0x3f50ff)))))
        (b (t 0x50)
         (b (t 0x3f3f50ffff504450ffff50ff444750ff44ffffff444444ffffffff)
          (b
           (b
            (b (t 0x3f)
            (b (t 0x50)
            (b
            (t 0x474343ffff4746474746ffffffff4747474c4847ffff4cff47ffffffff47474747ffffffffffff)
            (t 0x47))))
            (t 0x3f))
           (b (t 0x50)
            (b (t 0x47474743ffff4347ffff47ff47ff4447ffffff44ff)
            (t 0x4450ff4c50ff44ffff4444ffff50ff50ff474bffff50ff444447ffffff)))))))))
     (b (t 0x46)
      (b (t 0x46)
       (b (t 0x3146ff)
        (b
         (b (t 0x31)
          (t 0x31313fffff3fff3331ffff3fff3fff3fff3f3f393e3e3b3e3effffffff31ffffffff3fffff3fff))
         (t 0x353fff))))))
    (b
     (b
      (b
       (b
        (b
         (b
          (b (t 0x31313135ffffff)
           (b (t 0x3131ff)
            (b (t 0x3e3136363c3fff36ffffff333fff3fff3f3636ffff3fffffffffff3fff31ff)
            (t 0x313fff3f3a3bffff31ffff313fffff))))
          (t 0x31))
         (t 0x423c3cffff))
        (b
         (b
          (b
           (b (t 0x31)
            (b
            (b
            (b
            (b
            (b (t 0x3a3a3a3b3b3a3affff3a3bffffff3affffff3bffff)
            (b (t 0x3333333333ffffffff333333333e3333ffff33ffffffffffff)
            (t 0x333333333e3e3e3effffffffff3fff3333ffff33ffffff)))
            (t 0x31))
            (b
            (b
            (b (t 0x3333333effff3eff3bffff)
            (b (t 0x3f)
            (b (t 0x333fff)
            (b (t 0x3e3d3cffff3eff3c3dffff3d3bffff3eff3d3dffff3d3fffff3fff33ff)
            (t 0x3c3eff3b3eff33ffff3333ffff3fff)))))
            (b (t 0x3d)
            (b
            (b (t 0x3b)
            (b (t 0x3c3c3c3c3cffffffff333dffff)
            (b (t 0x333c3dff3c3c3dffff3dff3cffff3c3cffff3dff3cffff)
            (t 0x3c3c3c3c383c3d38ffffffff3c3c3c3cffffffffffffff3dff))))
            (t 0x3b33333c3c3c3dffffff3dff333d3c3cffff3dff3cffffffffffff))))
            (t 0x39393dffff)))
            (b
            (b
            (b (t 0x3b363a3a3a3a3a3a3affffffff3bffffff3bff3a3affff36ffffff3aff)
            (t 0x3c3c33ffff3cff3a3affff))
            (t 0x3a3236ffff))
            (b
            (b (t 0x3236ff363236ffffff323affff)
            (t 0x3636333effffff3e33333b3d3eff33ffffffff33ffff3eff36ffff3636ffff))
            (b (t 0x333fff383fff33ffff3333ffff3fff3333ffff3338ffff3fff36363336ffffffff)
            (t 0x373aff3a32ffff3236ffff3fff)))))
            (b (t 0x3f3f39ffff3fff3c36363f3333383d33ffffffff33ffff3fff3affffffffff)
            (b
            (b
            (b
            (b
            (b (t 0x323236363affff36ffffff3aff3232ffff3237ffff3aff373aff3affff39ff)
            (t 0x3f3b32323232393b32ffffffffffffffff))
            (t 0x39))
            (t 0x39))
            (b
            (b
            (b
            (b
            (b (t 0x32393affff)
            (t 0x323aff373aff3a36363affffffff3a3636ffff3636ffff3affff3aff37373affffffff))
            (t 0x32))
            (t 0x323aff37373affff3737373affffffffff))
            (b (t 0x323aff323aff32323b39ffffff3bff32323affffffffff)
            (t 0x323aff3aff37323a3a3bffff32323a3affffffffffffff3bff)))
            (t 0x3e)))
            (b
            (b
            (b (t 0x3a323b323d39ffffffffff3d323bffff3a3dffffff3b3c3c3dffff3dffffff)
            (t 0x323237373aff3aff32ffffffff))
            (b
            (t 0x3c3c3c3d3d3d3dffffffffff3fff3c3c3c3c3c3d3d3cffffffffffff3eff33ffffffff)
            (b (t 0x3e33333b3b3b3cff3cffffff33ffffffff)
            (t 0x3c3c3d3eff33ffffff33333d3eff3e3d3d3d3dffffffffff3effffff33ffff3eff3eff333effff))))
            (b (t 0x3f)
            (b
            (b (t 0x3636333cffffff3c3733ffff3cff36ffff3636ffff33ff)
            (b
            (b
            (b
            (b (t 0x3b3b3838ffff39ffff3cff39ff)
            (b (t 0x3c)
            (t 0x3b3333333333ffffffff38383b3333ffff38ffffffffff3bff38333bff333bffffffff3b3cffff)))
            (b (t 0x3d)
            (b (t 0x3a38373a3bff38ffffff3b3b37373b37ffffffffff3c3cffffffff)
            (t 0x3a3bff3b3b38383bffffffff3affff3bff3a3affff))))
            (t 0x3b3cff3b3cff3bffff3b3bffff3cff))
            (b (t 0x3e)
            (b (t 0x39393c3effffff3eff3b39ffff393bffff32323d3939ffff3bffffffff)
            (b (t 0x323b393b3c39ffffffffff)
            (b (t 0x3c)
            (b
            (b (t 0x3b)
            (b
            (b (t 0x3939373cffffff)
            (t 0x37373c3c3939ffff3cff3c393cff343cffffffff37ffff3cff37373b3cffffff3cff37ffffffff))
            (t 0x3c)))
            (t 0x3c))))))))
            (t 0x3e))))))))
           (t 0x32))
          (t 0x31))
         (t 0x32)))
       (b
        (b
         (b
          (b
           (b
            (b (t 0x363d42ff394236363e3e42ffff42ff36ffffffffffffff)
            (t 0x39393539ffff39ff36ffff363f3f41364142ff41ffffff42ffffff42ff36ffffff))
            (t 0x36))
           (t 0x31))
          (b (t 0x423d42ffff42ff42363a3e42ff3effffffffff)
           (b
            (b
            (b
            (b (t 0x42)
            (b (t 0x3939393e3a3eff3eff393effffff39ffffffff393839ffffff)
            (t 0x3e3939ffff42ff3942ff3e3939ffff3eff39ffffff)))
            (t 0x393535ffff39ff39393eff39ffffff))
            (t 0x31))
            (t 0x31))))
         (b
          (b
           (b
            (t 0x36423f3f3e3fff35353e3e3e3effffffffffffff36ffff3fff3636ffff3636ffff42ffffff)
            (b (t 0x393535ffff3642ff3639ffffff)
            (b (t 0x42)
            (b
            (t 0x3d3d3d3d3d3effffffffff3e3d3dffff3eff3d3dffff3eff35ffff3eff3eff3d42ffff)
            (t 0x3d353d3affffff3d3d3d353effffffffff)))))
           (b
            (b (t 0x42)
            (b (t 0x42)
            (b (t 0x3636404042ffff42ff36363b41ffffff41ff36ffffffff36ff)
            (t 0x36364142ff42413effff42ff42ff4242414237ffffffff414142ffffffff40ffff42ff36ffffff))))
            (t 0x423636ffff42ff3639ffff3936363f3e42423f41ff403effffffff42ffffff36ffffffffff42ff)))
          (t 0x413636ffff41ff3636ffff36423642ffff3636393642ffffffffffffff)))
        (b
         (b
          (b
           (b (t 0x363636363935363641413affff41ff3fffffffffffffffffff)
            (b (t 0x42)
            (b
            (b
            (b
            (b
            (b
            (t 0x363f414040ffff3e3f3742ff4042ff3742ff414142ffff42ff42ffffffff4041ffffffffffffff)
            (t 0x36))
            (t 0x42424141424141ffff41ffffff3f3d3d4041ffffffffffffff))
            (b
            (b
            (b (t 0x3e3e3fffff36ff)
            (b
            (b
            (t 0x3d3d414040ffff41ff40ffffff404040413740ffff40ffffffff4040404041ffffffffffff41ff)
            (t 0x3f))
            (t 0x41)))
            (t 0x36))
            (t 0x36)))
            (t 0x42))
            (t 0x42))))
           (b (t 0x42)
            (b
            (b
            (b
            (t 0x353a3dff3dff3d3a3dffff3dff3a3affff35353d3d39ffff3939ffff3dffffffffffff)
            (b
            (b
            (b
            (b (t 0x35)
            (t 0x3c3dff3dff3c3dffff3d3e3d3dffff3eff3dffffff3d3d3d3d3d3d3effffff3dffffffff3dffff))
            (t 0x35))
            (t 0x35))
            (t 0x3d3a3d393dff39ffff393dffff3dffffff3dff3a35ffff)))
            (b
            (b
            (b
            (b
            (b
            (b (t 0x3a42ff4140ffff)
            (b (t 0x42)
            (b (t 0x3f3f3f40ffffff40ff3a3affff3b3a3f40ffffff3f3b40ffffffff)
            (t 0x3f40ff3f40ff37ffff3737373f3fffffffffff40ff40ff))))
            (t 0x3f))
            (t 0x36))
            (t 0x36))
            (b (t 0x42)
            (b
            (b
            (b
            (b
            (b (t 0x3f3f40ffff423f3f3f40ffffffff42ff403fffff3f40ffff40ffff)
            (t 0x4240404042ff40ffffff40ffff42ff42ff3f41ffff))
            (b
            (b (t 0x3b3b40403f3f403f3fffff3fffffffffff3bffffff)
            (t 0x3a3a3e3f3f3e3fffffff3effffffff3fff3f3d3fffff3fff3affff3a3bffff))
            (t 0x3a3a3b3a3fffffffff)))
            (t 0x403e4240ffffff))
            (t 0x4041ff4041ff3fffff3f3d3d3f3b3b3effffffffffffff))
            (b (t 0x3e41ff)
            (b (t 0x42)
            (b
            (b
            (t 0x3f363e36ffffff36363effff3e3636363effffffffffff3e3b363e3bffffffff3b363effffffff)
            (b
            (b
            (b (t 0x3b)
            (t 0x3b3b403f3d40ffffff3d3d3b3f3f3d40ff3fffffff40ff40ff3dffffffff3f40ffffffffff42ff))
            (t 0x3a))
            (t 0x3a)))
            (t 0x42)))))))
            (b (t 0x42)
            (b (t 0x353fff)
            (b (t 0x3c3c3a3a3b3bffffffffff3b3eff3eff3a3affff42ffff42ff35ff)
            (b (t 0x42)
            (b
            (b
            (b
            (b (t 0x403b40403f3f3d403fffffffff40ffffff3fffffff40ff)
            (t 0x373740ffff3a3a3a403affffffff3affff))
            (t 0x3b3eff3b3b3effff3eff3effff))
            (t 0x3c))
            (b (t 0x3e3cff)
            (b (t 0x41)
            (b
            (b (t 0x3e)
            (b
            (b
            (b (t 0x3e3e3f3c3cffff37373fffffffffff3fff3aff)
            (t 0x3f3f373f3c37ffff373cffff3c37ffff373f3c3c3fffffff37ffffff3cffffff3dffff3fff))
            (t 0x3a))
            (t 0x3a)))
            (t 0x3f41ff413fffff)))))))))))
            (t 0x42))))
          (t 0x3c))
         (b (t 0x313cff)
          (b
           (b (t 0x31)
            (b (t 0x46)
            (b (t 0x3542ff)
            (t 0x35353a3a3a3636ffff3636ffffffff3effffff42ff3542ff35ffff3535ffff42ff3535ffff))))
           (t 0x3534343135ff34ffffff31ffff35ff3131ffff3135ffff46ff))))))
      (b
       (b
        (b
         (b
          (b
           (b (t 0x2a)
            (b (t 0x1919ff)
            (t 0x191926ffff26ff22221e1e1affff1eff1e1affff1a1affff22ffffff25ff19ffff1919ffff26ff)))
           (t 0x24191919191919ffffffff27ffffff))
          (t 0x15151519181519ff19ff1515ffff19ffffff19ff15ffffffff))
         (t 0x20))
        (b
         (b
          (b
           (b
            (b (t 0x1a)
            (b
            (b (t 0x191923222226ffff26ff22ffffffff)
            (b (t 0x26)
            (b
            (b
            (t 0x2022ff1f22ff1e25ff1e1f1f1a22ffffffffffffff1e26ff26ff261e1effff26ffffff)
            (b
            (b
            (b (t 0x1a22ff211a1a22ffffff1a1a23ffffffff241e24241fffffffffff)
            (b
            (b (t 0x1f1f1f22ff1fffffff1a1a1a1f22ffffffffff)
            (t 0x1a1a221e1fffff22ff221e1effff22ff1affff1a1affff22ffffff))
            (t 0x221a221fffffff22ff)))
            (b
            (b
            (b
            (b (t 0x1e1e1f1effffff)
            (t 0x2222222023ffffffff23ff2222ffff222324ff24ff23ffffff24ff2323232121ffffffffff))
            (b (t 0x1f1fff)
            (b (t 0x262123ffff1fff)
            (b (t 0x2324ff24ff2324ffff232123262624ffff26ff21ffffffffff)
            (t 0x2423241f211f242121ffff24ff1f23ffff2323ffff24ffffff21ffffff2324ffffffff)))))
            (t 0x1e1e1e1e1effffffff))
            (t 0x241b1b1e1e1e1e1b24ffffffffffffffff24ff)))
            (b (t 0x252523ffff25ff242424242426ff26ff2121ffff24ffffffffff26ff24ffff)
            (b (t 0x241a25ffff)
            (b (t 0x232324ffff24ff2323ffff1b1b24ff2324ff232324ffffffff1b24ffffffff)
            (t 0x1e1e232324ffffffff))))))
            (b
            (b
            (b
            (b (t 0x25241b1bffff24ff231effffff)
            (b (t 0x26)
            (b
            (b
            (b (t 0x24)
            (b
            (b (t 0x232223231b1bffff1b2023ffffffffffff)
            (t 0x231b1b23202320ffffffffff23201b2320ffffffff20ffff23ff1b23ffff23ffff))
            (t 0x2123ff23ff)))
            (t 0x1e))
            (t 0x24))))
            (t 0x231f22ff22ff1f2223ff1fffffff221a1f22ffffffffff23ff))
            (t 0x21211f1f1a1a1e22ff1effffff1fffffffffff23ff231a21ffff23ff21ffff212221ffffff23ff))
            (t 0x221e2022ffffff23ff)))))
            (t 0x1a26ff)))
            (b
            (b
            (b (t 0x191e21211d211d1dffff21ffffff21ffff252121ffff1e1e21ffffffffffff)
            (b (t 0x1919ff)
            (b (t 0x212122ffff22ff2121ffff2121ffff22ff2121ffff212126ffffff26ff19ff)
            (t 0x21211dffff1d2120212020ffff21ffffff2121212121212221ffffffffffffffffffff))))
            (t 0x211e21ffff21ff21ff1e1effff21ff211e21ff262aff21ffffffff))
            (t 0x2a)))
           (b
            (b
            (b
            (b
            (b (t 0x1a)
            (b
            (b
            (t 0x2319212323241b242424252024ffff25ff24ffffff1bffffffffffff25ff1b26ff24ffffffffff)
            (t 0x2525261b24ffff26ff2423ffff2324ffff2625ffffffff))
            (b
            (b
            (b (t 0x252425ff25ff252424ffff25ff1b24ffff2424ffff25ffffff25ff25ff)
            (t 0x261b1b1b26ffff26262526ffffff242426ffffffff26ffffff26ff))
            (t 0x2223ff23ff))
            (t 0x241e22ffff22222322ffffffff))))
            (t 0x1a))
            (t 0x1a))
            (b (t 0x1a1aff)
            (b
            (b (t 0x1a)
            (b (t 0x26)
            (b
            (b
            (b (t 0x1a25251fffffff)
            (t 0x2526ff261b25241b25252526ffffff24ffffffff1b1b1b26ffffffffffff26ff2226ffffff))
            (t 0x251e24ffff))
            (t 0x26))))
            (t 0x1a1a192222222223ff2223ffffffffff23ff23ff191b23ffffffffffff26ff))))
            (b
            (t 0x191a1a2622252524ffff25ff2325ff2225ffffffffff251e22ffffff26ff231affffffffff)
            (t 0x1d26ff1d26ff19ffff191dffff1d19ffff))))
          (t 0x1a))
         (t 0x27)))
       (b
        (b
         (b
          (b
           (b
            (b (t 0x1a192627ff1affffff)
            (t 0x1d1d1919262419ffffffff26231926191e271e1effff19ffffffffffffffffffff27ff))
            (t 0x24))
           (t 0x1a))
          (b (t 0x2a)
           (b
            (b
            (b (t 0x1d19191dffffff)
            (b
            (b (t 0x1c1d1d1d1d1d1d1d221e1effff22ff1e1dffff1d1dffff1dffffffffffffffffff)
            (t 0x261d1dffff1d1dffff1d1d22ff1dffffff))
            (t 0x1926ff)))
            (t 0x1e1e211e1e2affff2aff1effffffff))
            (t 0x2a))))
         (t 0x15))
        (t 0x2a2a15ffff2aff))))
     (b (t 0x1520262626191e2affffffffff2aff2affffff)
      (b (t 0x27)
       (b
        (b
         (b (t 0x15)
          (b
           (b
            (b
            (b
            (b
            (b
            (b
            (b
            (b (t 0x1a)
            (b (t 0x1e1eff)
            (t 0x1f1f1f1effff1fff1e1effff1e1effff1fff1fff1e1e1e1effffffffff1f1f1effff1fff1effff)))
            (t 0x17))
            (t 0x23171720ff1f20ff17ffff1717ffff20ffffff))
            (t 0x1e1e1b16ffff1eff16ffff161a16ffffff))
            (b (t 0x1723ff1a1a1717171f1f21212221ffffffffff23ff17ffffffffffffff)
            (b (t 0x23)
            (b (t 0x171717172223ff2223ff222223ffff23ff2223ff2223ffffffffff17ffffffffff)
            (t 0x1c1c2321ffffff23ff1717ffff1717ffff23ff1717ffff)))))
            (t 0x15))
            (b
            (b
            (b
            (b (t 0x2321212123ff23ffffff21ffff23ff23ff202320ffffff1fff)
            (b (t 0x1723ff222223ff22ffffff)
            (b
            (b
            (b (t 0x17)
            (t 0x20202118232218ffff23ff21ffffffffff231821ffff1fffff1f22ffff2122ff20ffff2020ffff))
            (t 0x17))
            (b (t 0x1717ff)
            (b (t 0x1f1f20ffff201fffff20ff17ff)
            (t 0x17172122ff212122ffff21ffff2121ffff2121ffff2121ffff20ffffff22ff))))))
            (t 0x17171a1a1717201b17ffffffff1affffff22ffffff))
            (b (t 0x16161b1effffff1eff1b16ffff16161616ffffffff1fff)
            (b
            (b (t 0x1f)
            (b
            (b
            (b (t 0x20202021ff21ff1cffffff21ff2020ffff2023ffff23ff17ff)
            (b (t 0x22)
            (b
            (b
            (b
            (b
            (t 0x2020201e21201cffff21ff1effffffffff211e20ffff1cffff1c1cffff1c1bffff1b1bffff20ff)
            (t 0x20))
            (t 0x20))
            (t 0x20))
            (t 0x20))))
            (t 0x17))
            (t 0x171722ffff2122ff2122ff21ffff212020212020ffff2020ffffffffffff17ffff)))
            (b
            (b
            (b (t 0x22)
            (b
            (b
            (b
            (b (t 0x20)
            (b (t 0x1c1c1fffff201717171f17ffffff1fffffff1c1c171fffffff1c1fffffffff)
            (t 0x1f1717ffff20ff1f1717ffff20ff1fffff)))
            (t 0x22))
            (t 0x201e1e201f1c1fffffff1effffffff))
            (b (t 0x23211fffff23ff20ff)
            (b (t 0x23)
            (b
            (b
            (t 0x1c1b201e1bffff1b1bffff1f1f1f1f1f20ffff20ff1fffffffff1bffffffff1b1c1bffffff)
            (t 0x202021ffff21ff202020212020ffff20ffffff21ff21ffffff))
            (t 0x22))))))
            (b
            (t 0x1d22ff2022ff22ff2022ffff22ff1fffff1f1dffff22ff16161f22ff1d21ffffffffff)
            (b (t 0x22)
            (b (t 0x1d1d1c1fff1dffffff16ff)
            (b (t 0x1c1c1fffff1fff21ff1fff)
            (b (t 0x21)
            (b
            (b (t 0x1d)
            (b (t 0x20)
            (b (t 0x20)
            (b
            (b
            (t 0x201d20ff20ff1818ffff20ff201d20ff1d1d20ff1dffffffffff20ffff201b1b201fffffffffff)
            (t 0x1b))
            (t 0x1b)))))
            (t 0x1f1f1f1b1f20ff1bffffffffff))))))))
            (b
            (t 0x16161e1effffff161d21ff21ff161f1c1b1821ff1b21ff1bffffffff1d1f1fffffffffffffffff)
            (t 0x1b1b1e1a1a1e1affffffff1bffffff1eff161e1e1e1fff1fff1effffff1fff16ffffff))))))
            (b
            (b
            (b (t 0x161616161f1d16ffffffffffff1fff232322202122ffffffffff22ffff)
            (b (t 0x1f)
            (b (t 0x1e1e1b1b1effffffff1fff)
            (t 0x1b1eff1b1eff16ffff161a1a1e1a1affff1effffff16ffffff1eff1eff))))
            (t 0x1d))
            (t 0x1d))))
            (t 0x23))
           (b (t 0x23)
            (b (t 0x15151e23ff23ff1f23ffffffff)
            (t 0x1723ff1a1a232220ffff23ff17ffffff17172023ffffff1affff23ff15ffff)))))
         (t 0x1515151615ffffffff))
        (t 0x151519ffff)))))))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 16000000 in
private theorem tableOK : check 59 7 80 table = true := by decide +kernel

/-- A uniform score for all infinite right half-lines. -/
theorem rateCertificate : ∃ v, Scaled 59 7 80 v := ⟨_,checkSound table tableOK⟩

end Ruliology.CellularAutomata.Rule30WallRate
