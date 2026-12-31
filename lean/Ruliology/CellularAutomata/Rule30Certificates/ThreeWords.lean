module

public import Ruliology.CellularAutomata.Rule30FastImage

/-!
# The checker of `Rule30ThreeWords`, and the trees of six words

`closes K k v n L c S h` follows all center columns that have not yet read the word `v` of `k` letters, for at
most `n` more ticks. The left half `L` is exact, and `S` is the set of the possible strips of `K` cells right of the
column. The trees of `111` and `000` are in `ThreeWords111` and `ThreeWords000`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ThreeWords

open Rule30StripCertificates (fullSet)
open Rule30FastImage (bm off leftOn)

/-- One tick of the left half beside a column whose cell is `c`. -/
def leftStep (c : Bool) (L : Nat) : Nat := (L >>> 1) ^^^ (L ||| ((L <<< 1) ||| c.toNat))

/-! ## A light strip image

The kit's `fimage` is sound but keeps too many large intermediate numbers for the many images needed
here. The same sweep on two tables of `2 ^ K` bits: `Lo` and `Hi` are the strips whose old cell
`k + 1` is white or black. -/

def lsweep (K : Nat) (a : Bool) : Nat → Nat → Nat → Nat
  | 0, Lo, Hi => Lo ||| Hi
  | k + 1, Lo, Hi =>
    let A := Lo &&& off K k
    let B := Hi &&& off K k
    let C := ((Lo ||| Hi) >>> 2 ^ k) &&& off K k
    let X := (A ^^^ B) &&& leftOn K a k
    let Y := C &&& leftOn K a k
    lsweep K a k ((A ^^^ X) ||| ((B ^^^ X) <<< 2 ^ k)) (Y ||| ((C ^^^ Y) <<< 2 ^ k))

/-- All successors of the strips in `S`, for both values of the cell right of the strip. -/
def limage (K : Nat) (a : Bool) (S : Nat) : Nat := lsweep K a K S S

/-! ## The checker -/

/-- Stop when the last `k` letters are the binary digits of `v`. -/
def stop (k v h : Nat) : Bool := h % 2 ^ k == v && Nat.ble (2 ^ k) h

/-- The tree of columns that have not yet read the word `(k, v)`. `n` is the number of ticks left. -/
def closes (K k v : Nat) : Nat → Nat → Bool → Nat → Nat → Bool
  | 0, _, _, S, h => stop k v h || S == 0
  | n + 1, L, c, S, h =>
    stop k v h || S == 0 ||
      match c with
      | true => closes K k v n (leftStep true L) (!L.testBit 0) (limage K true S)
          (2 * h + (!L.testBit 0).toNat)
      | false =>
        closes K k v n (leftStep false L) (L.testBit 0) (limage K false (S &&& off K 0))
          (2 * h + (L.testBit 0).toNat) &&
        closes K k v n (leftStep false L) (!L.testBit 0) (limage K false (S &&& bm 0 K))
          (2 * h + (!L.testBit 0).toNat)

/-! ## A tree in two parts -/

/-- The states of `closes` after `m` ticks, without the branches that are closed by then. -/
def front (K k v : Nat) : Nat → Nat → Bool → Nat → Nat → List (Nat × Bool × Nat × Nat)
  | 0, L, c, S, h => [(L, c, S, h)]
  | m + 1, L, c, S, h =>
    bif stop k v h || S == 0 then [] else
      match c with
      | true => front K k v m (leftStep true L) (!L.testBit 0) (limage K true S)
          (2 * h + (!L.testBit 0).toNat)
      | false =>
        front K k v m (leftStep false L) (L.testBit 0) (limage K false (S &&& off K 0))
          (2 * h + (L.testBit 0).toNat) ++
        front K k v m (leftStep false L) (!L.testBit 0) (limage K false (S &&& bm 0 K))
          (2 * h + (!L.testBit 0).toNat)

/-- All states of a list close within `n` ticks. -/
def allClose (K k v n : Nat) (l : List (Nat × Bool × Nat × Nat)) : Bool :=
  l.all fun s => closes K k v n s.1 s.2.1 s.2.2.1 s.2.2.2

theorem closes_of_front {K k v n : Nat} : ∀ m L c S h,
    allClose K k v n (front K k v m L c S h) = true → closes K k v (n + m) L c S h = true
  | 0, L, c, S, h, a => by simpa [front, allClose] using a
  | m + 1, L, c, S, h, a => by
    show closes K k v (n + m + 1) L c S h = true
    unfold front at a
    unfold closes
    cases e : (stop k v h || S == 0) with
    | true => rfl
    | false =>
      rw [e] at a
      cases c with
      | true => exact closes_of_front m _ _ _ _ a
      | false =>
        simp only [Bool.cond_false, allClose, List.all_append, Bool.and_eq_true] at a
        rw [Bool.false_or]
        exact Bool.and_eq_true_iff.2 ⟨closes_of_front m _ _ _ _ a.1, closes_of_front m _ _ _ _ a.2⟩

/-- A tree checked in two parts: the first `j` states after `m` ticks, and the others. -/
theorem closes_of_parts {K k v n m L S h : Nat} {c : Bool} (j : Nat)
    (a : allClose K k v n ((front K k v m L c S h).take j) = true)
    (b : allClose K k v n ((front K k v m L c S h).drop j) = true) : closes K k v (n + m) L c S h = true := by
  apply closes_of_front
  rw [← List.take_append_drop j (front K k v m L c S h)]
  unfold allClose at *
  rw [List.all_append, a, b]; rfl

/-! ## Six trees -/

theorem c110 : closes 5 3 6 2 0 true (fullSet 5) 3 = true := by decide +kernel
theorem c101 : closes 5 3 5 6 0 true (fullSet 5) 3 = true := by decide +kernel
theorem c100 : closes 6 3 4 9 0 true (fullSet 6) 3 = true := by decide +kernel
theorem c001 : closes 6 3 1 12 0 true (fullSet 6) 3 = true := by decide +kernel
theorem c010 : closes 6 3 2 14 0 true (fullSet 6) 3 = true := by decide +kernel
theorem c011 : closes 7 3 3 28 0 true (fullSet 7) 3 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30ThreeWords
