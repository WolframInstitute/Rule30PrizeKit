module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# A potential for the advancing checkerboard at a black wall

The table below is a prefix code on the right half-line.
It was found by giving a time step weight 2 and removal of a locked
pair weight -17. For a partition into prefixes, allow an edge to
every prefix compatible with the known output bits. Iteratively
raise each source score to cover every successor score plus the
edge weight. Refine prefixes on paths exceeding the score bound,
then merge siblings when the inequalities still have a solution.
The search is not trusted. The checker walks the resulting tree,
consulting the destination subtree once each output bit is known.

The word to the right of a black input is read from west to east.
If it begins 01, remove the pair. Otherwise advance one tick.
The score in [0,22] loses at least 2 per tick and gains at most 17
per pair removed. It depends only on a bounded prefix of the word.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WallPotential

open Rule30Jen
set_option maxHeartbeats 900000

abbrev Word := Nat → Bool
def tl (x : Word) : Word := fun i => x (i+1)
def tick (a : Bool) (x : Word) : Word
  | 0 => rule a (x 0) (x 1)
  | i+1 => rule (x i) (x (i+1)) (x (i+2))

theorem shifted (a : Bool) (x : Word) : tl (tick a x) = tick (x 0) (tl x) := by
  funext i
  cases i <;> rfl

def Locked (x : Word) := x 0 = false ∧ x 1 = true

private inductive Tree where
  | leaf (n : Nat)
  | fork (l r : Tree)

private def cut : Tree → Bool → Tree
  | .leaf n, _ => .leaf n
  | .fork l r, b => if b then r else l

private def read : Tree → Word → Nat
  | .leaf n, _ => n
  | .fork l r, x => if x 0 then read r (tl x) else read l (tl x)

private def top : Tree → Nat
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
private def removeOK : Tree → Tree → Bool
  | .leaf n, t => decide (top t ≤ n+17)
  | .fork l r, t => removeOK l (cut t false) && removeOK r (cut t true)

private theorem removeSound (s t : Tree) (h : removeOK s t = true) (x : Word) :
    read t x ≤ read s x + 17 := by
  induction s generalizing t x with
  | leaf n =>
    have z : top t ≤ n+17 := of_decide_eq_true h
    exact Nat.le_trans (readBound t x) z
  | fork l r hl hr =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [readCut t, readCut (.fork l r)]
    cases x 0
    · exact hl _ u _
    · exact hr _ v _

/-- Given the two most recent source bits a,b, a new bit c fixes
the next destination bit rule a b c. At a leaf test both continuations. -/
private def stepOK : Tree → Tree → Bool → Bool → Bool
  | .leaf n, t, a, b =>
    decide (top (cut t (rule a b false)) + 2 ≤ n) &&
    decide (top (cut t (rule a b true)) + 2 ≤ n)
  | .fork l r, t, a, b =>
    stepOK l (cut t (rule a b false)) b false &&
    stepOK r (cut t (rule a b true)) b true

private theorem stepSound (s t : Tree) (a : Bool) (x : Word)
    (h : stepOK s t a (x 0) = true) :
    read t (tick a x) + 2 ≤ read s (tl x) := by
  induction s generalizing t a x with
  | leaf n =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [readCut t, tick, read]
    apply Nat.le_trans (Nat.add_le_add_right (readBound _ _) 2)
    cases x 1
    · exact of_decide_eq_true u
    · exact of_decide_eq_true v
  | fork l r hl hr =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [readCut t, shifted, readCut (.fork l r)]
    change read (cut t (rule a (x 0) ((tl x) 0))) (tick (x 0) (tl x)) + 2 ≤
      read (cut (.fork l r) ((tl x) 0)) (tl (tl x))
    cases e : (tl x) 0
    · apply hl
      rw [e]
      exact u
    · apply hr
      rw [e]
      exact v

private def checkAt (t : Tree) (a b : Bool) : Bool :=
  let s := cut (cut t a) b
  if !a && b then removeOK s t else stepOK s (cut t (rule true a b)) a b

private def check (t : Tree) : Bool :=
  decide (top t ≤ 22) && checkAt t false false && checkAt t false true &&
  checkAt t true false && checkAt t true true

private theorem checkedAt (t : Tree) (h : check t = true) (a b : Bool) :
    checkAt t a b = true := by
  simp only [check, Bool.and_eq_true] at h
  cases a <;> cases b
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def Scores (v : Word → Nat) : Prop :=
  ∀ x : Word, v x ≤ 22 ∧ (Locked x → v (tl (tl x)) ≤ v x + 17) ∧
    (¬ Locked x → v (tick true x) + 2 ≤ v x)

private theorem checkSound (t : Tree) (h : check t = true) : Scores (read t) := by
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

/-- Score table. Branch left on white, right on black, nearest cell first.
There are 1197 leaves, with maximum depth 29. Only the inequalities checked
by tableOK are needed. -/
private def table : Tree :=
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.leaf 4)
                (.fork
                  (.fork (.leaf 4) (.leaf 4))
                  (.fork
                    (.leaf 8)
                    (.fork
                      (.fork (.fork (.fork (.leaf 6) (.leaf 4)) (.leaf 7)) (.leaf 7))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.fork (.fork (.leaf 6) (.leaf 6)) (.leaf 6)) (.leaf 6))
                              (.fork
                                (.leaf 7)
                                (.fork
                                  (.fork (.leaf 6) (.leaf 4))
                                  (.fork
                                    (.fork (.leaf 4) (.leaf 4))
                                    (.fork
                                      (.leaf 5)
                                      (.fork
                                        (.fork
                                          (.leaf 5)
                                          (.fork (.fork (.leaf 5) (.leaf 4)) (.leaf 4)))
                                        (.leaf 5)))))))
                            (.leaf 6))
                          (.fork (.leaf 8) (.leaf 4)))
                        (.fork (.leaf 8) (.leaf 6)))))))
              (.leaf 4))
            (.fork
              (.fork
                (.fork (.fork (.leaf 9) (.leaf 4)) (.leaf 4))
                (.fork
                  (.fork
                    (.leaf 8)
                    (.fork
                      (.fork (.fork (.fork (.leaf 5) (.leaf 5)) (.leaf 5)) (.leaf 5))
                      (.leaf 5)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 5)
                        (.fork (.leaf 7) (.fork (.fork (.leaf 5) (.leaf 7)) (.leaf 7))))
                      (.fork
                        (.fork (.fork (.leaf 9) (.leaf 8)) (.fork (.leaf 9) (.leaf 5)))
                        (.fork
                          (.fork
                            (.leaf 9)
                            (.fork
                              (.fork (.leaf 7) (.leaf 7))
                              (.fork (.leaf 8) (.fork (.leaf 8) (.leaf 7)))))
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.leaf 7) (.fork (.leaf 8) (.leaf 7)))
                                  (.leaf 7))
                                (.leaf 7))
                              (.leaf 5))
                            (.fork (.leaf 7) (.fork (.fork (.leaf 7) (.leaf 5)) (.leaf 5)))))))
                    (.fork
                      (.fork
                        (.fork (.leaf 9) (.leaf 8))
                        (.fork
                          (.fork (.leaf 6) (.leaf 6))
                          (.fork
                            (.leaf 8)
                            (.fork
                              (.fork
                                (.leaf 5)
                                (.fork
                                  (.fork
                                    (.fork (.fork (.leaf 8) (.leaf 6)) (.leaf 6))
                                    (.leaf 6))
                                  (.fork
                                    (.fork (.leaf 6) (.leaf 6))
                                    (.fork
                                      (.leaf 7)
                                      (.fork (.fork (.leaf 6) (.leaf 6)) (.leaf 7))))))
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.fork
                                          (.fork
                                            (.fork
                                              (.fork (.leaf 6) (.fork (.leaf 7) (.leaf 6)))
                                              (.leaf 6))
                                            (.leaf 6))
                                          (.leaf 6))
                                        (.leaf 6))
                                      (.leaf 6))
                                    (.leaf 6))
                                  (.leaf 6))
                                (.leaf 6))))))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.leaf 6)
                                  (.fork (.fork (.leaf 6) (.leaf 6)) (.leaf 8)))
                                (.leaf 5))
                              (.fork (.leaf 6) (.fork (.leaf 6) (.leaf 5))))
                            (.leaf 5))
                          (.fork (.fork (.leaf 7) (.leaf 5)) (.leaf 5)))
                        (.leaf 7))))))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9)
                      (.fork
                        (.leaf 7)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.leaf 5) (.leaf 7))
                                  (.fork
                                    (.fork
                                      (.leaf 7)
                                      (.fork
                                        (.leaf 7)
                                        (.fork
                                          (.leaf 7)
                                          (.fork
                                            (.fork
                                              (.fork
                                                (.fork (.leaf 6) (.leaf 5))
                                                (.fork (.fork (.leaf 6) (.leaf 5)) (.leaf 6)))
                                              (.leaf 5))
                                            (.leaf 5)))))
                                    (.leaf 7)))
                                (.leaf 5))
                              (.leaf 5))
                            (.leaf 5))
                          (.leaf 5))))
                    (.fork
                      (.leaf 8)
                      (.fork
                        (.fork (.leaf 7) (.leaf 5))
                        (.fork
                          (.leaf 8)
                          (.fork
                            (.leaf 8)
                            (.fork
                              (.fork (.leaf 5) (.leaf 5))
                              (.fork
                                (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 5)))
                                (.fork (.leaf 7) (.leaf 5)))))))))
                  (.fork (.leaf 6) (.leaf 4)))
                (.leaf 6))))
          (.fork
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.leaf 12)
                    (.fork
                      (.leaf 15)
                      (.fork
                        (.fork (.fork (.fork (.leaf 15) (.leaf 12)) (.leaf 14)) (.leaf 12))
                        (.leaf 12))))
                  (.leaf 12))
                (.fork
                  (.leaf 17)
                  (.fork
                    (.fork
                      (.fork (.fork (.fork (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 15))
                      (.leaf 14))
                    (.leaf 14))))
              (.fork
                (.leaf 15)
                (.fork
                  (.fork (.leaf 12) (.leaf 12))
                  (.fork
                    (.fork
                      (.leaf 12)
                      (.fork
                        (.leaf 15)
                        (.fork
                          (.fork
                            (.leaf 14)
                            (.fork
                              (.fork
                                (.leaf 14)
                                (.fork
                                  (.fork (.leaf 14) (.leaf 12))
                                  (.fork
                                    (.leaf 13)
                                    (.fork
                                      (.fork
                                        (.leaf 12)
                                        (.fork
                                          (.fork (.fork (.leaf 13) (.leaf 12)) (.leaf 13))
                                          (.leaf 13)))
                                      (.fork (.leaf 13) (.leaf 12))))))
                              (.leaf 14)))
                          (.leaf 14))))
                    (.fork (.leaf 15) (.leaf 12))))))
            (.fork
              (.leaf 17)
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork (.leaf 12) (.leaf 13))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.leaf 13)
                                        (.fork
                                          (.leaf 15)
                                          (.fork
                                            (.leaf 15)
                                            (.fork
                                              (.leaf 14)
                                              (.fork
                                                (.fork
                                                  (.leaf 13)
                                                  (.fork (.leaf 14) (.leaf 13)))
                                                (.fork
                                                  (.leaf 14)
                                                  (.fork
                                                    (.fork
                                                      (.fork (.leaf 13) (.leaf 14))
                                                      (.leaf 13))
                                                    (.leaf 13))))))))
                                      (.fork (.fork (.leaf 13) (.leaf 13)) (.leaf 15)))
                                    (.leaf 13))
                                  (.leaf 13))
                                (.leaf 13))
                              (.leaf 13))
                            (.leaf 15))
                          (.leaf 17)))
                      (.leaf 12))
                    (.leaf 14))
                  (.fork
                    (.fork (.leaf 15) (.leaf 15))
                    (.fork
                      (.fork (.leaf 15) (.leaf 15))
                      (.fork
                        (.fork
                          (.leaf 15)
                          (.fork
                            (.fork
                              (.fork (.leaf 15) (.fork (.leaf 16) (.leaf 15)))
                              (.leaf 15))
                            (.leaf 15)))
                        (.fork
                          (.fork
                            (.fork (.leaf 15) (.fork (.leaf 16) (.leaf 15)))
                            (.fork
                              (.fork
                                (.fork
                                  (.leaf 14)
                                  (.fork (.fork (.leaf 14) (.leaf 13)) (.leaf 14)))
                                (.leaf 13))
                              (.leaf 13)))
                          (.leaf 15))))))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork (.leaf 15) (.leaf 14))
                            (.fork
                              (.leaf 16)
                              (.fork (.fork (.leaf 15) (.leaf 13)) (.leaf 15))))
                          (.fork (.leaf 15) (.leaf 13)))
                        (.fork (.leaf 15) (.fork (.fork (.leaf 14) (.leaf 13)) (.leaf 15))))
                      (.leaf 13))
                    (.fork (.leaf 17) (.leaf 12)))
                  (.fork
                    (.leaf 17)
                    (.fork
                      (.fork
                        (.leaf 12)
                        (.fork
                          (.fork
                            (.leaf 16)
                            (.fork
                              (.leaf 16)
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork (.fork (.leaf 15) (.leaf 14)) (.leaf 14))
                                    (.fork (.fork (.leaf 14) (.leaf 14)) (.leaf 16)))
                                  (.leaf 14))
                                (.leaf 14))))
                          (.fork (.leaf 16) (.leaf 14))))
                      (.leaf 16))))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.leaf 13)
                    (.fork
                      (.fork (.leaf 11) (.leaf 11))
                      (.fork
                        (.fork (.leaf 11) (.leaf 12))
                        (.fork (.leaf 13) (.fork (.fork (.leaf 9) (.leaf 12)) (.leaf 13))))))
                  (.leaf 10))
                (.leaf 8))
              (.fork
                (.fork (.leaf 8) (.leaf 8))
                (.fork
                  (.fork
                    (.leaf 8)
                    (.fork
                      (.leaf 11)
                      (.fork
                        (.fork (.leaf 11) (.leaf 10))
                        (.fork
                          (.leaf 10)
                          (.fork
                            (.leaf 10)
                            (.fork
                              (.fork
                                (.leaf 10)
                                (.fork
                                  (.fork (.leaf 10) (.leaf 8))
                                  (.fork
                                    (.fork
                                      (.leaf 8)
                                      (.fork
                                        (.leaf 9)
                                        (.fork
                                          (.fork (.fork (.leaf 8) (.leaf 9)) (.leaf 9))
                                          (.leaf 9))))
                                    (.fork (.leaf 9) (.leaf 8)))))
                              (.leaf 10)))))))
                  (.fork
                    (.fork
                      (.fork (.leaf 11) (.fork (.fork (.leaf 10) (.leaf 8)) (.leaf 11)))
                      (.leaf 8))
                    (.leaf 8)))))
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.leaf 12)
                      (.fork
                        (.leaf 13)
                        (.fork
                          (.fork
                            (.leaf 12)
                            (.fork
                              (.fork
                                (.leaf 12)
                                (.fork
                                  (.fork (.fork (.leaf 10) (.leaf 12)) (.leaf 10))
                                  (.fork (.leaf 11) (.fork (.leaf 11) (.leaf 10)))))
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork (.fork (.leaf 10) (.leaf 10)) (.leaf 10))
                                    (.fork (.leaf 12) (.leaf 10)))
                                  (.leaf 10))
                                (.leaf 10))))
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.leaf 10) (.fork (.leaf 12) (.leaf 10)))
                                (.leaf 9))
                              (.leaf 10))
                            (.leaf 10)))))
                    (.leaf 8))
                  (.fork (.leaf 13) (.fork (.fork (.leaf 13) (.leaf 8)) (.leaf 8))))
                (.fork
                  (.leaf 13)
                  (.fork
                    (.fork
                      (.leaf 9)
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 11)
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 9) (.leaf 10)) (.leaf 10))
                                (.leaf 9))
                              (.leaf 10)))
                          (.fork (.leaf 11) (.leaf 9)))
                        (.leaf 11)))
                    (.fork
                      (.fork
                        (.fork
                          (.leaf 11)
                          (.fork
                            (.leaf 12)
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.fork (.leaf 10) (.leaf 9)) (.leaf 10))
                                  (.leaf 10))
                                (.leaf 9))
                              (.leaf 9))))
                        (.fork
                          (.leaf 13)
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 12) (.leaf 11)) (.leaf 11))
                                (.leaf 11))
                              (.fork (.leaf 11) (.leaf 9)))
                            (.leaf 11))))
                      (.fork
                        (.leaf 13)
                        (.fork (.fork (.fork (.leaf 11) (.leaf 9)) (.leaf 9)) (.leaf 9)))))))
              (.fork
                (.leaf 13)
                (.fork
                  (.fork (.leaf 10) (.leaf 8))
                  (.fork
                    (.fork
                      (.leaf 8)
                      (.fork (.leaf 12) (.fork (.fork (.leaf 9) (.leaf 9)) (.leaf 12))))
                    (.fork
                      (.leaf 13)
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 9)
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.leaf 9)
                                    (.fork
                                      (.leaf 11)
                                      (.fork
                                        (.fork
                                          (.leaf 11)
                                          (.fork
                                            (.fork
                                              (.fork
                                                (.fork
                                                  (.leaf 9)
                                                  (.fork
                                                    (.leaf 10)
                                                    (.fork
                                                      (.fork (.leaf 10) (.leaf 9))
                                                      (.leaf 9))))
                                                (.fork
                                                  (.leaf 10)
                                                  (.fork
                                                    (.fork (.leaf 10) (.leaf 9))
                                                    (.leaf 9))))
                                              (.leaf 9))
                                            (.leaf 9)))
                                        (.leaf 11))))
                                  (.fork
                                    (.leaf 11)
                                    (.fork (.fork (.leaf 9) (.leaf 11)) (.leaf 11))))
                                (.leaf 9))
                              (.leaf 9)))
                          (.leaf 13))
                        (.leaf 13))))))))
          (.fork
            (.fork
              (.leaf 13)
              (.fork
                (.fork
                  (.fork
                    (.fork (.fork (.leaf 19) (.leaf 19)) (.leaf 18))
                    (.fork (.leaf 21) (.fork (.fork (.leaf 21) (.leaf 16)) (.leaf 16))))
                  (.fork
                    (.leaf 20)
                    (.fork
                      (.fork
                        (.leaf 19)
                        (.fork
                          (.fork
                            (.fork (.leaf 20) (.leaf 19))
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.leaf 17)
                                    (.fork
                                      (.leaf 18)
                                      (.fork (.fork (.leaf 18) (.leaf 17)) (.leaf 17))))
                                  (.leaf 18))
                                (.leaf 17))
                              (.leaf 17)))
                          (.leaf 19)))
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 19)
                            (.fork
                              (.leaf 20)
                              (.fork (.fork (.leaf 19) (.leaf 19)) (.leaf 20))))
                          (.leaf 19))
                        (.leaf 19)))))
                (.fork (.leaf 20) (.fork (.fork (.leaf 20) (.leaf 16)) (.leaf 19)))))
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.leaf 19) (.leaf 18))
                                (.fork (.leaf 19) (.fork (.leaf 19) (.leaf 17))))
                              (.leaf 17))
                            (.leaf 18))
                          (.leaf 17))
                        (.leaf 16))
                      (.fork
                        (.fork (.leaf 16) (.leaf 16))
                        (.fork
                          (.leaf 20)
                          (.fork
                            (.fork
                              (.leaf 18)
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork (.leaf 18) (.leaf 18))
                                    (.fork (.leaf 19) (.leaf 18)))
                                  (.leaf 18))
                                (.leaf 18)))
                            (.leaf 20)))))
                    (.leaf 19))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.leaf 16)
                          (.fork
                            (.fork
                              (.fork
                                (.leaf 17)
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.leaf 17) (.leaf 17))
                                      (.fork
                                        (.fork (.leaf 17) (.leaf 17))
                                        (.fork
                                          (.fork
                                            (.leaf 17)
                                            (.fork
                                              (.leaf 18)
                                              (.fork
                                                (.leaf 18)
                                                (.fork
                                                  (.fork
                                                    (.fork
                                                      (.leaf 17)
                                                      (.fork
                                                        (.fork (.leaf 17) (.leaf 17))
                                                        (.leaf 18)))
                                                    (.leaf 17))
                                                  (.leaf 17)))))
                                          (.leaf 19))))
                                    (.leaf 17))
                                  (.leaf 17)))
                              (.leaf 17))
                            (.leaf 19)))
                        (.fork (.fork (.leaf 16) (.leaf 16)) (.leaf 17)))
                      (.leaf 16))
                    (.leaf 18)))
                (.fork
                  (.fork (.leaf 16) (.leaf 16))
                  (.fork
                    (.fork (.leaf 16) (.leaf 16))
                    (.fork
                      (.fork (.leaf 16) (.leaf 18))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.leaf 18)
                              (.fork
                                (.leaf 18)
                                (.fork
                                  (.leaf 18)
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.fork
                                          (.fork (.leaf 17) (.leaf 16))
                                          (.fork (.fork (.leaf 17) (.leaf 16)) (.leaf 17)))
                                        (.leaf 16))
                                      (.leaf 16))
                                    (.leaf 18)))))
                            (.leaf 18))
                          (.leaf 16))
                        (.leaf 16))))))
              (.fork
                (.fork (.leaf 18) (.fork (.leaf 20) (.leaf 18)))
                (.fork
                  (.leaf 20)
                  (.fork
                    (.fork (.leaf 16) (.leaf 19))
                    (.fork
                      (.fork
                        (.fork
                          (.leaf 16)
                          (.fork (.leaf 19) (.fork (.fork (.leaf 16) (.leaf 18)) (.leaf 18))))
                        (.leaf 16))
                      (.leaf 16)))))))))
      (.fork
        (.fork
          (.fork
            (.leaf 0)
            (.fork
              (.leaf 0)
              (.fork
                (.fork
                  (.leaf 0)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 2)
                        (.fork (.leaf 4) (.fork (.fork (.leaf 4) (.leaf 0)) (.leaf 0))))
                      (.fork
                        (.leaf 3)
                        (.fork
                          (.fork
                            (.leaf 2)
                            (.fork
                              (.fork
                                (.fork (.leaf 3) (.leaf 2))
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.leaf 0)
                                        (.fork
                                          (.leaf 1)
                                          (.fork (.fork (.leaf 1) (.leaf 0)) (.leaf 0))))
                                      (.leaf 1))
                                    (.leaf 0))
                                  (.leaf 0)))
                              (.leaf 2)))
                          (.fork
                            (.fork
                              (.fork (.leaf 2) (.fork (.leaf 3) (.fork (.leaf 2) (.leaf 3))))
                              (.leaf 2))
                            (.leaf 2)))))
                    (.fork (.leaf 3) (.fork (.fork (.leaf 3) (.leaf 0)) (.leaf 2)))))
                (.leaf 3))))
          (.leaf 0))
        (.fork
          (.leaf 5)
          (.fork
            (.fork
              (.fork
                (.leaf 0)
                (.fork
                  (.fork
                    (.fork
                      (.leaf 3)
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.leaf 1)
                                (.fork
                                  (.leaf 3)
                                  (.fork (.fork (.leaf 3) (.leaf 1)) (.leaf 1))))
                              (.leaf 1))
                            (.leaf 1))
                          (.leaf 4))
                        (.fork (.leaf 4) (.leaf 1))))
                    (.fork
                      (.fork
                        (.fork
                          (.leaf 1)
                          (.fork
                            (.leaf 1)
                            (.fork
                              (.fork (.leaf 1) (.leaf 3))
                              (.fork
                                (.leaf 3)
                                (.fork
                                  (.fork
                                    (.fork
                                      (.leaf 3)
                                      (.fork
                                        (.leaf 3)
                                        (.fork
                                          (.leaf 1)
                                          (.fork
                                            (.leaf 2)
                                            (.fork
                                              (.fork
                                                (.fork (.fork (.leaf 2) (.leaf 1)) (.leaf 2))
                                                (.leaf 1))
                                              (.leaf 2))))))
                                    (.leaf 3))
                                  (.leaf 3))))))
                        (.leaf 1))
                      (.leaf 1)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 1)
                        (.fork (.leaf 3) (.fork (.fork (.leaf 3) (.leaf 1)) (.leaf 1))))
                      (.fork
                        (.leaf 4)
                        (.fork
                          (.fork (.leaf 1) (.fork (.fork (.leaf 2) (.leaf 1)) (.leaf 1)))
                          (.fork
                            (.fork
                              (.leaf 2)
                              (.fork
                                (.leaf 4)
                                (.fork
                                  (.fork
                                    (.leaf 2)
                                    (.fork
                                      (.leaf 2)
                                      (.fork
                                        (.fork (.leaf 2) (.fork (.leaf 4) (.leaf 2)))
                                        (.fork (.leaf 4) (.leaf 2)))))
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.fork
                                          (.fork
                                            (.leaf 2)
                                            (.fork
                                              (.leaf 4)
                                              (.fork
                                                (.fork
                                                  (.fork
                                                    (.leaf 3)
                                                    (.fork
                                                      (.leaf 2)
                                                      (.fork
                                                        (.fork
                                                          (.leaf 2)
                                                          (.fork (.leaf 3) (.leaf 2)))
                                                        (.fork (.leaf 3) (.leaf 2)))))
                                                  (.leaf 2))
                                                (.leaf 2))))
                                          (.leaf 2))
                                        (.leaf 2))
                                      (.leaf 2))
                                    (.leaf 2)))))
                            (.fork (.leaf 4) (.leaf 1))))))
                    (.fork
                      (.leaf 5)
                      (.fork
                        (.fork (.leaf 4) (.fork (.fork (.leaf 5) (.leaf 1)) (.leaf 1)))
                        (.fork
                          (.fork (.fork (.leaf 1) (.fork (.leaf 5) (.leaf 3))) (.leaf 1))
                          (.fork
                            (.leaf 4)
                            (.fork
                              (.leaf 3)
                              (.fork
                                (.leaf 3)
                                (.fork
                                  (.leaf 4)
                                  (.fork
                                    (.fork (.fork (.leaf 4) (.leaf 2)) (.leaf 3))
                                    (.leaf 4))))))))))))
              (.fork
                (.leaf 2)
                (.fork (.leaf 2) (.fork (.fork (.leaf 2) (.leaf 0)) (.leaf 0)))))
            (.leaf 2)))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf 2)
              (.fork
                (.leaf 6)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork (.leaf 4) (.fork (.fork (.leaf 2) (.leaf 2)) (.leaf 6)))
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.fork (.leaf 4) (.fork (.leaf 5) (.leaf 4))) (.leaf 4))
                              (.leaf 4))
                            (.fork
                              (.leaf 5)
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.fork
                                          (.leaf 2)
                                          (.fork (.fork (.leaf 2) (.leaf 2)) (.leaf 3)))
                                        (.leaf 3))
                                      (.leaf 2))
                                    (.leaf 2))
                                  (.leaf 4))
                                (.leaf 5))))
                          (.fork (.leaf 5) (.leaf 4))))
                      (.fork (.fork (.leaf 4) (.leaf 2)) (.leaf 5)))
                    (.leaf 2))
                  (.leaf 2))))
            (.leaf 2))
          (.fork
            (.leaf 7)
            (.fork
              (.fork
                (.fork (.leaf 4) (.fork (.fork (.leaf 2) (.leaf 2)) (.leaf 4)))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork (.leaf 3) (.fork (.fork (.leaf 3) (.leaf 3)) (.leaf 5)))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.leaf 4)
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.fork
                                          (.fork
                                            (.fork
                                              (.leaf 4)
                                              (.fork
                                                (.leaf 5)
                                                (.fork
                                                  (.fork
                                                    (.leaf 4)
                                                    (.fork
                                                      (.fork
                                                        (.fork
                                                          (.fork (.leaf 4) (.leaf 4))
                                                          (.leaf 4))
                                                        (.leaf 4))
                                                      (.leaf 4)))
                                                  (.leaf 5))))
                                            (.leaf 4))
                                          (.leaf 4))
                                        (.leaf 4))
                                      (.leaf 4))
                                    (.fork
                                      (.fork
                                        (.fork (.fork (.leaf 4) (.leaf 4)) (.leaf 4))
                                        (.leaf 4))
                                      (.leaf 4)))
                                  (.fork (.fork (.leaf 6) (.leaf 4)) (.leaf 4))))
                              (.leaf 3))
                            (.fork (.leaf 4) (.fork (.fork (.leaf 3) (.leaf 4)) (.leaf 4))))
                          (.fork (.leaf 4) (.leaf 3))))
                      (.fork
                        (.fork
                          (.fork
                            (.fork (.fork (.leaf 3) (.leaf 5)) (.leaf 3))
                            (.fork
                              (.fork
                                (.fork
                                  (.leaf 5)
                                  (.fork
                                    (.leaf 6)
                                    (.fork (.fork (.leaf 5) (.leaf 4)) (.leaf 6))))
                                (.leaf 5))
                              (.leaf 5)))
                          (.fork (.fork (.leaf 3) (.leaf 3)) (.leaf 7)))
                        (.fork (.leaf 7) (.leaf 6))))
                    (.fork
                      (.fork (.leaf 3) (.leaf 3))
                      (.fork
                        (.fork
                          (.leaf 3)
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.leaf 3) (.leaf 5))
                                (.fork
                                  (.leaf 5)
                                  (.fork
                                    (.fork
                                      (.leaf 5)
                                      (.fork
                                        (.fork
                                          (.fork
                                            (.leaf 3)
                                            (.fork
                                              (.fork (.leaf 4) (.leaf 3))
                                              (.fork
                                                (.leaf 4)
                                                (.fork (.fork (.leaf 4) (.leaf 3)) (.leaf 4)))))
                                          (.leaf 5))
                                        (.leaf 5)))
                                    (.leaf 5))))
                              (.leaf 3))
                            (.leaf 3)))
                        (.fork (.fork (.leaf 5) (.leaf 3)) (.leaf 3)))))
                  (.fork
                    (.leaf 6)
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.leaf 3)
                                  (.fork (.fork (.leaf 3) (.leaf 3)) (.leaf 5)))
                                (.leaf 3))
                              (.leaf 3))
                            (.leaf 6))
                          (.leaf 3))
                        (.leaf 5))
                      (.leaf 5)))))
              (.fork (.fork (.leaf 7) (.leaf 2)) (.leaf 2)))))
        (.fork
          (.fork (.fork (.fork (.leaf 15) (.leaf 22)) (.leaf 22)) (.leaf 15))
          (.fork
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 14)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 12) (.leaf 12)) (.leaf 11))
                                (.leaf 12))
                              (.leaf 12))
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.fork (.leaf 12) (.leaf 12)) (.leaf 12))
                                  (.leaf 12))
                                (.fork
                                  (.fork (.fork (.leaf 13) (.leaf 12)) (.leaf 12))
                                  (.fork
                                    (.leaf 14)
                                    (.fork (.fork (.leaf 14) (.leaf 12)) (.leaf 12)))))
                              (.leaf 14)))
                          (.leaf 14)))
                      (.leaf 10))
                    (.fork (.fork (.leaf 10) (.leaf 10)) (.leaf 15)))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 13)
                            (.fork
                              (.fork (.leaf 11) (.leaf 11))
                              (.fork
                                (.leaf 12)
                                (.fork
                                  (.leaf 12)
                                  (.fork (.fork (.leaf 12) (.leaf 11)) (.leaf 12))))))
                          (.fork
                            (.fork (.leaf 13) (.leaf 13))
                            (.fork
                              (.fork (.fork (.leaf 13) (.leaf 11)) (.leaf 13))
                              (.fork
                                (.fork (.leaf 13) (.leaf 13))
                                (.fork (.fork (.leaf 13) (.leaf 13)) (.leaf 14))))))
                        (.fork (.leaf 13) (.fork (.fork (.leaf 11) (.leaf 11)) (.leaf 13))))
                      (.fork
                        (.leaf 13)
                        (.fork (.fork (.fork (.leaf 13) (.leaf 11)) (.leaf 12)) (.leaf 13))))
                    (.fork (.leaf 13) (.leaf 11))))
                (.fork
                  (.fork
                    (.fork
                      (.fork (.leaf 10) (.fork (.leaf 14) (.leaf 11)))
                      (.fork
                        (.leaf 15)
                        (.fork
                          (.fork (.leaf 15) (.leaf 13))
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.leaf 11)
                                      (.fork
                                        (.leaf 13)
                                        (.fork
                                          (.fork
                                            (.fork
                                              (.fork
                                                (.fork
                                                  (.fork
                                                    (.leaf 11)
                                                    (.fork
                                                      (.fork (.leaf 11) (.leaf 11))
                                                      (.leaf 12)))
                                                  (.fork
                                                    (.fork (.leaf 11) (.leaf 11))
                                                    (.leaf 12)))
                                                (.leaf 11))
                                              (.leaf 11))
                                            (.leaf 13))
                                          (.leaf 13))))
                                    (.fork
                                      (.leaf 13)
                                      (.fork (.fork (.leaf 13) (.leaf 11)) (.leaf 11))))
                                  (.leaf 11))
                                (.leaf 11))
                              (.leaf 11))
                            (.leaf 11)))))
                    (.leaf 10))
                  (.leaf 12)))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.leaf 10)
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 12)
                            (.fork
                              (.fork
                                (.leaf 12)
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.leaf 10)
                                        (.fork
                                          (.leaf 11)
                                          (.fork (.leaf 11) (.fork (.leaf 11) (.leaf 10)))))
                                      (.leaf 10))
                                    (.leaf 10))
                                  (.leaf 12)))
                              (.leaf 12)))
                          (.leaf 12))
                        (.leaf 13)))
                    (.leaf 10))
                  (.leaf 10))
                (.leaf 10)))
            (.fork
              (.fork
                (.fork
                  (.leaf 10)
                  (.fork
                    (.leaf 13)
                    (.fork
                      (.fork (.leaf 10) (.fork (.fork (.leaf 13) (.leaf 10)) (.leaf 12)))
                      (.leaf 13))))
                (.leaf 10))
              (.fork
                (.leaf 15)
                (.fork
                  (.fork
                    (.leaf 12)
                    (.fork
                      (.fork (.fork (.leaf 14) (.fork (.leaf 15) (.leaf 14))) (.leaf 13))
                      (.leaf 13)))
                  (.leaf 15)))))))
      (.fork
        (.fork
          (.fork
            (.leaf 15)
            (.fork
              (.fork
                (.fork
                  (.fork (.leaf 20) (.leaf 20))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 18)
                            (.fork
                              (.leaf 20)
                              (.fork (.fork (.leaf 20) (.leaf 18)) (.leaf 18))))
                          (.leaf 18))
                        (.leaf 18))
                      (.leaf 21))
                    (.fork (.leaf 21) (.leaf 18))))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 18)
                      (.fork
                        (.fork (.leaf 18) (.leaf 18))
                        (.fork
                          (.fork (.leaf 18) (.leaf 20))
                          (.fork
                            (.leaf 20)
                            (.fork
                              (.fork
                                (.fork
                                  (.leaf 20)
                                  (.fork
                                    (.leaf 20)
                                    (.fork
                                      (.fork (.leaf 18) (.leaf 18))
                                      (.fork
                                        (.leaf 19)
                                        (.fork
                                          (.fork
                                            (.fork (.fork (.leaf 19) (.leaf 18)) (.leaf 19))
                                            (.leaf 18))
                                          (.leaf 19))))))
                                (.leaf 20))
                              (.leaf 20))))))
                    (.leaf 18))
                  (.leaf 18)))
              (.fork
                (.fork
                  (.fork
                    (.leaf 18)
                    (.fork (.leaf 20) (.fork (.fork (.leaf 20) (.leaf 18)) (.leaf 18))))
                  (.fork
                    (.leaf 21)
                    (.fork
                      (.fork (.leaf 18) (.fork (.fork (.leaf 19) (.leaf 18)) (.leaf 18)))
                      (.fork
                        (.fork
                          (.leaf 19)
                          (.fork
                            (.leaf 21)
                            (.fork
                              (.fork
                                (.leaf 19)
                                (.fork
                                  (.fork (.leaf 19) (.leaf 19))
                                  (.fork
                                    (.fork (.leaf 19) (.fork (.leaf 21) (.leaf 19)))
                                    (.fork (.leaf 21) (.leaf 19)))))
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.leaf 19)
                                        (.fork
                                          (.leaf 21)
                                          (.fork
                                            (.fork
                                              (.fork
                                                (.leaf 20)
                                                (.fork
                                                  (.fork (.leaf 19) (.leaf 19))
                                                  (.fork
                                                    (.fork
                                                      (.leaf 19)
                                                      (.fork (.leaf 20) (.leaf 19)))
                                                    (.fork (.leaf 20) (.leaf 19)))))
                                              (.leaf 19))
                                            (.leaf 19))))
                                      (.leaf 19))
                                    (.leaf 19))
                                  (.leaf 19))
                                (.leaf 19)))))
                        (.fork (.leaf 21) (.leaf 18))))))
                (.fork
                  (.leaf 22)
                  (.fork
                    (.fork (.leaf 21) (.fork (.fork (.leaf 22) (.leaf 18)) (.leaf 18)))
                    (.fork
                      (.fork
                        (.fork
                          (.leaf 18)
                          (.fork
                            (.leaf 22)
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.fork (.leaf 20) (.leaf 20)) (.leaf 20))
                                  (.leaf 20))
                                (.leaf 20))
                              (.leaf 20))))
                        (.leaf 18))
                      (.fork
                        (.leaf 21)
                        (.fork
                          (.fork (.leaf 19) (.leaf 20))
                          (.fork
                            (.fork (.leaf 20) (.leaf 19))
                            (.fork
                              (.leaf 21)
                              (.fork
                                (.fork (.fork (.leaf 21) (.leaf 19)) (.leaf 20))
                                (.leaf 21))))))))))))
          (.fork
            (.leaf 19)
            (.fork (.leaf 19) (.fork (.fork (.leaf 19) (.leaf 14)) (.leaf 17)))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.leaf 14)
                      (.fork
                        (.fork (.leaf 14) (.leaf 14))
                        (.fork (.leaf 17) (.fork (.fork (.leaf 16) (.leaf 14)) (.leaf 17)))))
                    (.leaf 14))
                  (.fork (.fork (.leaf 16) (.leaf 16)) (.leaf 18)))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 14)
                        (.fork
                          (.fork
                            (.leaf 16)
                            (.fork
                              (.leaf 16)
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork (.leaf 16) (.leaf 14))
                                    (.fork
                                      (.fork
                                        (.fork (.leaf 15) (.leaf 14))
                                        (.fork
                                          (.leaf 15)
                                          (.fork (.fork (.leaf 15) (.leaf 14)) (.leaf 15))))
                                      (.fork (.leaf 15) (.leaf 14))))
                                  (.leaf 16))
                                (.leaf 16))))
                          (.leaf 16)))
                      (.leaf 14))
                    (.leaf 14))
                  (.leaf 14)))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.leaf 17) (.leaf 16))
                              (.fork
                                (.leaf 17)
                                (.fork (.fork (.leaf 15) (.leaf 17)) (.leaf 17))))
                            (.leaf 15))
                          (.fork (.leaf 17) (.leaf 16)))
                        (.leaf 15))
                      (.leaf 14))
                    (.fork
                      (.leaf 18)
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.leaf 18)
                              (.fork
                                (.fork (.leaf 16) (.leaf 16))
                                (.fork
                                  (.fork (.leaf 16) (.fork (.leaf 18) (.leaf 16)))
                                  (.fork
                                    (.leaf 18)
                                    (.fork (.fork (.leaf 16) (.leaf 16)) (.leaf 17))))))
                            (.leaf 16))
                          (.leaf 14))
                        (.leaf 14))))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 17)
                        (.fork
                          (.fork
                            (.leaf 17)
                            (.fork
                              (.fork (.leaf 15) (.leaf 15))
                              (.fork
                                (.fork
                                  (.leaf 15)
                                  (.fork
                                    (.leaf 16)
                                    (.fork (.fork (.leaf 15) (.leaf 16)) (.leaf 16))))
                                (.leaf 16))))
                          (.fork
                            (.leaf 18)
                            (.fork
                              (.fork (.fork (.leaf 18) (.leaf 17)) (.leaf 17))
                              (.leaf 17)))))
                      (.leaf 17))
                    (.leaf 17)))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 17)
                      (.fork
                        (.leaf 18)
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.fork (.leaf 17) (.leaf 17)) (.leaf 17))
                              (.leaf 17))
                            (.leaf 17))
                          (.leaf 17))))
                    (.leaf 16))
                  (.fork
                    (.fork (.leaf 16) (.leaf 14))
                    (.fork
                      (.fork
                        (.leaf 14)
                        (.fork
                          (.leaf 19)
                          (.fork
                            (.fork (.leaf 17) (.leaf 15))
                            (.fork
                              (.fork (.leaf 15) (.leaf 15))
                              (.fork
                                (.leaf 17)
                                (.fork
                                  (.fork (.leaf 15) (.leaf 15))
                                  (.fork
                                    (.fork (.leaf 15) (.fork (.leaf 17) (.leaf 15)))
                                    (.fork
                                      (.leaf 17)
                                      (.fork
                                        (.fork
                                          (.fork
                                            (.leaf 17)
                                            (.fork
                                              (.fork
                                                (.fork
                                                  (.fork (.leaf 15) (.leaf 15))
                                                  (.fork
                                                    (.fork (.leaf 15) (.leaf 15))
                                                    (.fork
                                                      (.leaf 16)
                                                      (.fork
                                                        (.fork (.leaf 16) (.leaf 15))
                                                        (.leaf 15)))))
                                                (.leaf 16))
                                              (.leaf 16)))
                                          (.leaf 15))
                                        (.leaf 15))))))))))
                      (.fork (.leaf 19) (.fork (.fork (.leaf 15) (.leaf 14)) (.leaf 14))))))))
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 11)
                        (.fork
                          (.fork (.leaf 7) (.leaf 7))
                          (.fork
                            (.leaf 9)
                            (.fork
                              (.fork (.leaf 7) (.leaf 7))
                              (.fork
                                (.fork
                                  (.leaf 7)
                                  (.fork
                                    (.leaf 9)
                                    (.fork
                                      (.fork
                                        (.fork
                                          (.leaf 9)
                                          (.fork
                                            (.fork (.leaf 7) (.leaf 7))
                                            (.fork
                                              (.fork
                                                (.leaf 7)
                                                (.fork
                                                  (.leaf 8)
                                                  (.fork
                                                    (.fork (.leaf 7) (.leaf 8))
                                                    (.leaf 8))))
                                              (.fork
                                                (.leaf 8)
                                                (.fork (.fork (.leaf 7) (.leaf 8)) (.leaf 8))))))
                                        (.leaf 9))
                                      (.leaf 9))))
                                (.fork
                                  (.leaf 9)
                                  (.fork (.fork (.leaf 9) (.leaf 7)) (.leaf 7))))))))
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 10)
                            (.fork
                              (.fork (.fork (.fork (.leaf 7) (.leaf 7)) (.leaf 7)) (.leaf 7))
                              (.leaf 7)))
                          (.leaf 7))
                        (.leaf 9)))
                    (.leaf 6))
                  (.leaf 8))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork (.leaf 7) (.fork (.leaf 9) (.fork (.leaf 9) (.leaf 7))))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.fork (.leaf 9) (.leaf 9)) (.leaf 9))
                                  (.leaf 9))
                                (.leaf 7))
                              (.fork (.fork (.leaf 7) (.leaf 7)) (.leaf 9)))
                            (.fork (.fork (.fork (.leaf 10) (.leaf 9)) (.leaf 9)) (.leaf 9)))
                          (.leaf 11)))
                      (.fork
                        (.fork (.leaf 9) (.fork (.fork (.leaf 7) (.leaf 7)) (.leaf 9)))
                        (.fork
                          (.fork (.leaf 9) (.leaf 7))
                          (.fork
                            (.fork
                              (.leaf 7)
                              (.fork (.fork (.fork (.leaf 8) (.leaf 7)) (.leaf 8)) (.leaf 8)))
                            (.fork
                              (.fork (.leaf 8) (.leaf 7))
                              (.fork
                                (.fork (.leaf 7) (.fork (.leaf 10) (.leaf 8)))
                                (.fork (.leaf 10) (.leaf 8))))))))
                    (.leaf 7))
                  (.leaf 10)))
              (.fork
                (.fork
                  (.fork
                    (.leaf 10)
                    (.fork
                      (.leaf 11)
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 8)
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.fork
                                          (.fork
                                            (.fork
                                              (.fork (.fork (.leaf 8) (.leaf 8)) (.leaf 8))
                                              (.leaf 8))
                                            (.leaf 8))
                                          (.leaf 8))
                                        (.leaf 8))
                                      (.leaf 8))
                                    (.leaf 8))
                                  (.leaf 8))
                                (.fork
                                  (.fork
                                    (.fork (.leaf 8) (.fork (.leaf 9) (.leaf 8)))
                                    (.leaf 8))
                                  (.fork
                                    (.fork (.leaf 8) (.leaf 8))
                                    (.fork (.fork (.leaf 8) (.leaf 8)) (.leaf 10)))))
                              (.fork (.leaf 10) (.leaf 7))))
                          (.leaf 10))
                        (.leaf 11))))
                  (.leaf 6))
                (.fork (.leaf 11) (.fork (.fork (.leaf 6) (.leaf 11)) (.leaf 11))))))
          (.fork
            (.fork
              (.fork
                (.fork
                  (.leaf 11)
                  (.fork
                    (.leaf 11)
                    (.fork
                      (.fork
                        (.fork (.fork (.fork (.leaf 11) (.leaf 10)) (.leaf 7)) (.leaf 10))
                        (.leaf 9))
                      (.leaf 9))))
                (.leaf 8))
              (.leaf 6))
            (.fork
              (.leaf 10)
              (.fork
                (.fork
                  (.fork
                    (.leaf 6)
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.leaf 8)
                                (.fork
                                  (.fork
                                    (.fork
                                      (.leaf 6)
                                      (.fork
                                        (.fork
                                          (.leaf 7)
                                          (.fork (.fork (.leaf 6) (.leaf 6)) (.leaf 7)))
                                        (.leaf 7)))
                                    (.leaf 6))
                                  (.leaf 8)))
                              (.leaf 8))
                            (.leaf 6))
                          (.leaf 8))
                        (.leaf 9))
                      (.fork (.leaf 9) (.fork (.fork (.leaf 9) (.leaf 6)) (.leaf 8)))))
                  (.leaf 6))
                (.leaf 6)))))))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
private theorem tableOK : check table = true := by decide +kernel

/-- A bounded score witnessing a uniform speed for the wall. -/
theorem potential : ∃ v, Scores v := ⟨_, checkSound table tableOK⟩

end Ruliology.CellularAutomata.Rule30WallPotential
