module

public import Ruliology.CellularAutomata.Rule30FivePairRelay
public import Ruliology.CellularAutomata.Rule30WallPotential
public import Ruliology.CellularAutomata.Rule30ExitPhase

/-!
# Sparse periods and the one phase where the west can change

Fix a row with a leftmost black cell and a site `m`. Suppose column `m` has period `p > 0` from `T` and let `k`
be the number of white ticks in `[T, T+p)`. Neither the transient nor the minimality of `p` is assumed.

* `Span.segmentLimit`: an interval from `T` on that ends at a white date `v`, where the eastern neighbour differs
  between `v` and `v+p`, has length at most `Span.limit` of its white count, `v` included. No initial edge is
  needed for this. `Span.limit` begins 0, 9, 23, 48, 82 and continues `b + (13(b/4+1)+10)/2` (`Span.firstLimits`):
  the backwards scan of `Rule30SparseWhitePeriods` and `Rule30FivePairRelay`, with the moving wall of
  `Rule30WallPotential` for its black runs and a width-15 strip check for four whites.
* `Span.periodLimit`: `p ≤ Span.limit k`, which improves `Rule30FivePairRelay.span` from four whites on
  (82 against 139). `ThreeWhites.period47`: `p ≤ 47` when `k = 3`, by two turns of each remaining word.
* `threshold`, `bands`: if `k = 1` or `p > 9 + Span.limit (k-1)`, the cycle cannot be cut into two arcs that
  each end at such a change (`NoSplit k p`), since `Span.limit` is convex.
* `least`: then every eventual period of the column, from any onset, is at least `p`.
* `single`, `active`, `uniquePhase`: then from `T+p` the western neighbour is constant on each phase but one.
  That phase `r` is white. For every positive multiple `h` of `p`, every white date from `T+p` on where the
  eastern neighbour differs at lag `h` lies on phase `r`, and arbitrarily late such dates exist, at which the
  western neighbour differs too. The window is that of `Rule30FiniteMaskedJen.periodic_window`.
* `Exit.exitAtSparse`: for the single seed's centre with `p > 1`, every return to that phase from `T+p` on is a
  refined white phase of `Rule30ExitPhase` at stride `p` itself, where `Rule30ExitPhase.phase_of_periodic`
  refines to a multiple of `p`. Its exit signal is not eventually periodic, so the phase lies in one of the two
  nontrivial cases of `Rule30ExitPhase.ExitBoundCore`.

These are necessary conditions on an eventual period. None of them settles a prize problem.
-/

@[expose] public section

/- The finite checks run one after another, so that their memory does not add up. -/
set_option Elab.async false

section

/-!
# Sparse white dates in an eventual period

Look back from a white date v where the eastern neighbour differs one
period later. With d dates from an earlier white through v (excluding
the earlier white), the moving wall bounds the black run just before
that white. For four whites this leaves only 21 possible initial gaps.
The bounds apply to every column of every row with a leftmost black cell.
-/

namespace Ruliology.CellularAutomata.Rule30SparsePhase.Span
open Rule30Realization Rule30Jen Rule30FastImage Rule30StripCertificates
open Rule30PulseRelay Rule30FivePairRelay

/-- Bound on the length of a segment ending at the chosen mismatch.
The argument counts white dates, including the mismatch itself. -/
def limit : Nat → Nat
  | 0 => 0
  | k+1 => if k = 0 then 9 else if k = 1 then 23 else if k = 2 then 48
    else if k = 3 then 82 else limit k + (13*(limit k/4+1)+10)/2

private def extendBlack (A : Nat) : Nat → Nat
  | 0 => A
  | k+1 => fimage 15 true (extendBlack A k)

set_option maxRecDepth 10000 in
private theorem one : test 9 9 0 (fullSet 9) = true := by decide +kernel

/- The final 23 ticks before v contain two whites. Just before them we
have q black ticks, a white, then at least 58-q blacks, reading backwards.
Each test frees the eastern input on every tick. -/
private def mask (q : Nat) := extendBlack (fimage 15 false (go 15 (58-q))) q

private def combine : List Nat → Nat
  | [] => 0
  | q :: rest => mask q ||| combine rest

private def group (q : Nat) : List Nat :=
  if 13 ≤ q then [13,14,15,16,17,18,19,20,21,22,23,24]
  else if q = 7 ∨ q = 11 then [7,11]
  else [q]

private theorem member (q : Nat) (l : List Nat) (hq : q ∈ l)
    {x : Int → Bool} {m : Int} {t : Nat} (h : Covered x m 15 t (mask q)) :
    Covered x m 15 t (combine l) := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    rcases List.mem_cons.mp hq with e|e
    · subst a
      obtain ⟨r, enc, hr⟩ := h
      exact ⟨r, enc, by rw [combine, Nat.testBit_or, hr]; rfl⟩
    · obtain ⟨r, enc, hr⟩ := ih e
      exact ⟨r, enc, by rw [combine, Nat.testBit_or, hr, Bool.or_true]⟩

/- A branch with nine or more trailing blacks already forces agreement
at width nine. Skip all such subtrees in the width-15 computation. -/
private def pruned (w : Nat) : Nat → Nat → Nat → Bool
 | 0, _, A => agree w A
 | n+1, k, A =>
   if k=0 ∧ 8≤n then true else
   pruned w n k (fimage w true A) &&
   (k == 0 || pruned w n (k-1) (fimage w false A))

private def caseOK (q : Nat) := pruned 15 23 2 (combine (group q))

section
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
private theorem case4 : caseOK 4 = true := by decide +kernel
private theorem case5 : caseOK 5 = true := by decide +kernel
private theorem case6 : caseOK 6 = true := by decide +kernel
private theorem case7 : caseOK 7 = true := by decide +kernel
private theorem case8 : caseOK 8 = true := by decide +kernel
private theorem case9 : caseOK 9 = true := by decide +kernel
private theorem case10 : caseOK 10 = true := by decide +kernel
private theorem case12 : caseOK 12 = true := by decide +kernel
private theorem case13 : caseOK 13 = true := by decide +kernel
end

private theorem recover (q : Nat) (lo : 4 ≤ q) (hi : q ≤ 24) : caseOK q = true := by
  have : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨
    q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨
    q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case7
  · exact case12
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13

private theorem included (q : Nat) (lo : 4 ≤ q) (hi : q ≤ 24) : q ∈ group q := by
  have : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨
    q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨
    q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem extend {x : Int → Bool} {m : Int} {t A : Nat}
    (a : Covered x m 15 t A) (q : Nat) (run : ∀ i, i<q → evol x (t+i) m=true) :
    Covered x m 15 (t+q) (extendBlack A q) := by
  induction q with
  | zero => exact a
  | succ q ih => exact push (ih (fun i hi => run i (by omega))) (run q (by omega))

private theorem reset {x : Int → Bool} {m : Int} {t q : Nat} (tm : 58-q ≤ t)
    (first : ∀ i, i<58-q → evol x (t-(58-q)+i) m=true)
    (white : evol x t m=false) (last : ∀ i, i<q → evol x (t+1+i) m=true) :
    Covered x m 15 (t+1+q) (mask q) := by
  have a := reaches x m 15 (58-q) (t-(58-q)) first
  rw [Nat.sub_add_cancel tm] at a
  have b : Covered x m 15 t (go 15 (58-q)) := a
  exact extend (push b white) q last

private def Cut (f : Nat → Bool) (T v n k : Nat) :=
  ∀ a, T ≤ a → a+n=v → count f a n ≤ k → False

private theorem cutBound {f : Nat → Bool} {T v n k : Nat} (cut : Cut f T v n k)
    {s a : Nat} (hs : T ≤ s) (finish : s+a=v) (few : count f s a ≤ k) :
    a+1 ≤ n := by
  by_cases short : a < n
  · omega
  have eq := splitCount f s (a-n) n
  rw [show a-n+n=a by omega] at eq
  exact False.elim (cut (s+(a-n)) (by omega) (by omega) (by omega))

private theorem prunedSound {x : Int → Bool} {m : Int} {w : Nat} (hw : 0<w)
    {n k A t P : Nat} (ok : pruned w n k A = true)
    (a : Covered x m w t A) (b : Covered x m w (t+P) A)
    {T v : Nat} (late : T ≤ t) (endAt : t+n=v)
    (cut : Cut (fun i => evol x i m) T v 9 0)
    (same : ∀ i, t≤i → evol x (i+P) m = evol x i m)
    (few : count (fun i => evol x i m) t n ≤ k) :
    evol x (t+n+P) (m+1) = evol x (t+n) (m+1) := by
  induction n generalizing k A t with
  | zero => exact (read hw b ok).trans (read hw a ok).symm
  | succ n ih =>
    by_cases h : k=0 ∧ 8≤n
    · have := cutBound cut late endAt (by omega)
      omega
    rw [count] at few
    rw [pruned, ite_eq_right h, Bool.and_eq_true] at ok
    rw [show t+(n+1)=t+1+n by omega]
    have h := push b (same t (Nat.le_refl _))
    rw [show t+P+1=t+1+P by omega] at h
    cases c : evol x t m with
    | true =>
      rw [c] at h few
      exact ih ok.1 (push a c) h (by omega) (by omega) (fun i hi => same i (by omega)) (by simpa using few)
    | false =>
      rw [c] at h few
      simp at few
      have extra : k ≠ 0 := by omega
      have accept : pruned w n (k-1) (fimage w false A) = true := by
        simpa [extra] using ok.2
      exact ih accept (push a c) h (by omega) (by omega) (fun i hi => same i (by omega)) (by omega)

private theorem backwards {f : Nat → Bool} {T v : Nat} (white : f v = false)
    (bound : ∀ s r d, T ≤ s → s+r+d=v → f (s+r)=false →
      (∀ a, a<r → f (s+a)=true) → 2*r < 13*(d/4+1)+9)
    (oneB : Cut f T v 9 0) (twoB : Cut f T v 23 1) (threeB : Cut f T v 48 2)
    (fourB : ∀ s r q, T ≤ s → 58-q ≤ r → 4 ≤ q → q ≤ 24 → s+r+1+q+23=v →
      f (s+r)=false → (∀ a, a<r → f (s+a)=true) →
      (∀ a, a<q → f (s+r+1+a)=true) → count f (s+r+1+q) 23 ≤ 2 → False)
    (n s : Nat) (late : T ≤ s) (finish : s+n=v+1) :
    n ≤ limit (count f s n) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨r,d,e,hit,black,cnt⟩ := firstWhite f s n (by rwa [show s+n=v by omega])
    have b := bound s r d late (by omega) hit black
    have small := backwards white bound oneB twoB threeB fourB d (s+r+1) (by omega) (by omega)
    have endCount := countEnd f s n
    rw [show s+n=v by omega, white, cnt] at endCount
    change _ = count f s n + 1 at endCount
    rw [cnt, limit]
    split
    · exact cutBound oneB late (by omega) (by omega)
    split
    · exact cutBound twoB late (by omega) (by omega)
    split
    · exact cutBound threeB late (by omega) (by omega)
    split
    · rename_i h
      rw [h] at small
      change d ≤ 48 at small
      by_cases enough : n+1 ≤ 82
      · exact enough
      have big : 28 ≤ d := by omega
      let q := d-24
      have eq := splitCount f (s+r+1) q 23
      have ec := countEnd f (s+r+1) (q+23)
      rw [show s+r+1+(q+23)=v by dsimp [q]; omega, white,
        show q+23+1=d by dsimp [q]; omega, h] at ec
      change 3 = _ + 1 at ec
      have last : 2 ≤ count f (s+r+1+q) 23 := by
        apply Classical.byContradiction
        intro fail
        exact twoB (s+r+1+q) (by omega) (by dsimp [q]; omega) (by omega)
      exact False.elim (fourB s r q late (by dsimp [q]; omega) (by dsimp [q]; omega)
        (by dsimp [q]; omega) (by dsimp [q]; omega) hit black
        (blackOfZero (by omega)) (by omega))
    · omega
termination_by n

/-- Bound any segment ending at a white date where the eastern neighbour
differs one period later. No assumption on the starting configuration is
needed once such a mismatch is given. -/
theorem segmentLimit {x : Int → Bool} {m : Int} {T P v : Nat}
    (per : ∀ n, T ≤ n → evol x (n+P) m = evol x n m)
    (white : evol x v m = false)
    (mismatch : evol x (v+P) (m+1) ≠ evol x v (m+1))
    (n s : Nat) (late : T ≤ s) (finish : s+n=v+1) :
    n ≤ limit (count (fun n => evol x n m) s n) := by
  let f := fun n => evol x n m
  have bd (s r d : Nat) (hs : T ≤ s) (he : s+r+d=v) (hw : f (s+r)=false)
      (hb : ∀ a, a<r → f (s+a)=true) : 2*r < 13*(d/4+1)+9 := by
    apply Classical.byContradiction
    intro fail
    apply mismatch
    have p : Pulse x (s+r) m r :=
      ⟨by omega, by rw [Nat.add_sub_cancel]; exact hb, hw⟩
    have q : Pulse x (s+r+P) m r := by
      refine ⟨by omega,?_,(per _ (by omega)).trans hw⟩
      intro a ha
      rw [show s+r+P-r+a=s+a+P by omega, per _ (by omega)]
      exact hb a ha
    have same := Rule30WallPotential.agreement (w:=0) (k:=d/4+1)
      (Rule30WallPotential.periodDrive per (a:=s+r) (by omega))
      (by intro i h h'; omega)
      (by simpa using Rule30WallPotential.moving q (k:=d/4+1) (by omega))
      (by simpa using Rule30WallPotential.moving p (k:=d/4+1) (by omega)) d (by omega)
    rwa [show s+r+P+d=v+P by omega, he] at same
  have oneB : Cut f T v 9 0 := by
    intro a ha hv few
    apply mismatch
    rw [← hv]
    exact testSound (by decide) one (allRows x m 9 a) (allRows x m 9 (a+P))
      (fun i hi => per i (by omega)) few
  have twoB : Cut f T v 23 1 := by
    intro a ha hv few
    apply mismatch
    rw [← hv]
    exact testSound (by decide) two (allRows x m 9 a) (allRows x m 9 (a+P))
      (fun i hi => per i (by omega)) few
  have final (a : Nat) (ha : T ≤ a) (hv : a+23=v) (few : count f a 23 ≤ 2)
      (one : Covered x m 11 a (go 11 25)) (other : Covered x m 11 (a+P) (go 11 25)) :
      False := by
    apply mismatch
    rw [← hv]
    exact testSound (by decide) three one other (fun i hi => per i (by omega)) few
  have threeB : Cut f T v 48 2 := by
    intro a ha hv few
    have eq := splitCount f a 25 23
    change count f a 48 = _ at eq
    by_cases last : count f (a+25) 23 ≤ 1
    · exact twoB (a+25) (by omega) (by omega) last
    have first := blackOfZero (f:=f) (s:=a) (n:=25) (by omega)
    apply final (a+25) (by omega) (by omega) (by omega) (reaches x m 11 25 a first)
    rw [show a+25+P=a+P+25 by omega]
    apply reaches
    intro u hu
    rw [show a+P+u=a+u+P by omega, per _ (by omega)]
    exact first u hu
  exact backwards (f:=f) white bd oneB twoB threeB (by
    intro s r q hs hr l h hv hit blk last few
    apply mismatch
    rw [← hv]
    refine prunedSound (w:=15) (by decide) (n:=23) (k:=2) (A:=combine (group q))
      (recover q l h) ?_ ?_ (by omega) hv oneB (fun i hi => per i (by omega)) few
    · apply member q _ (included q l h)
      apply reset (by omega) _ hit last
      intro i hi
      rw [show s+r-(58-q)+i=s+(r-(58-q)+i) by omega]
      exact blk _ (by omega)
    · rw [show s+r+1+q+P=s+r+P+1+q by omega]
      apply member q _ (included q l h)
      apply reset (by omega) _ ((per _ (by omega)).trans hit)
      · intro i hi
        rw [show s+r+P+1+i=s+r+1+i+P by omega, per _ (by omega)]
        exact last i hi
      · intro i hi
        rw [show s+r+P-(58-q)+i=s+(r-(58-q)+i)+P by omega, per _ (by omega)]
        exact blk _ (by omega)) n s late finish

/-- Period bound with no restriction on the transient or least period. -/
theorem periodLimit {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo=true) (below : ∀ i, i<lo → x i=false)
    (T P : Nat) (pos : 0<P) (per : ∀ n, T≤n → evol x (n+P) m=evol x n m) :
    P ≤ limit (count (fun n => evol x n m) T P) := by
  let f := fun n => evol x n m
  apply Classical.byContradiction
  intro bad
  apply Rule30FiniteMaskedJen.masked_jen left below m (T:=T+P) pos
    (fun n hn => per n (by omega))
  intro v late white
  apply Classical.byContradiction
  intro mismatch
  have e := segmentLimit per white mismatch P (v+1-P) (by omega) (by omega)
  rw [countMove (f:=f) per _ (by omega)] at e
  exact bad e

theorem firstLimits : limit 1 = 9 ∧ limit 2 = 23 ∧ limit 3 = 48 ∧ limit 4 = 82 ∧
    limit 5 = 223 := by decide

end Ruliology.CellularAutomata.Rule30SparsePhase.Span

end

section

/-!
# Three white dates leave at most 47 ticks in a period

A marked white mismatch at v must have another white in the preceding nine
ticks and two in the preceding 23. If the period is 48 with three whites,
this leaves just 162 possible ordered pairs of black runs. Two repeats of
each input force the eastern neighbour on an open strip of width 13.
-/

namespace Ruliology.CellularAutomata.Rule30SparsePhase.ThreeWhites
open Rule30Realization Rule30Jen Rule30FivePairRelay Rule30FastImage
open Rule30StripCertificates Rule30SparsePhase.Span
private def blacks (A : Nat) : Nat → Nat
  | 0 => A
  | r+1 => fimage 13 true (blacks A r)
private def cycle (a b A : Nat) :=
  let C := blacks (fimage 13 false A) (45-a-b)
  let D := blacks (fimage 13 false C) b
  blacks (fimage 13 false D) a
private def good (a b : Nat) :=
  agree 13 (cycle a b (cycle a b (fullSet 13)))
private def block (a b : Nat) : Nat → Bool
  | 0 => true
  | n+1 => good a (b+n) && block a b n
private structure Valid (a b n : Nat) : Prop where
  checked : block a b n = true

section
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
private theorem row0_0 : Valid 0 0 4 := ⟨by decide +kernel⟩
private theorem row0_4 : Valid 0 4 4 := ⟨by decide +kernel⟩
private theorem row0_8 : Valid 0 8 4 := ⟨by decide +kernel⟩
private theorem row0_12 : Valid 0 12 4 := ⟨by decide +kernel⟩
private theorem row0_16 : Valid 0 16 4 := ⟨by decide +kernel⟩
private theorem row0_20 : Valid 0 20 2 := ⟨by decide +kernel⟩
private theorem row1_0 : Valid 1 0 4 := ⟨by decide +kernel⟩
private theorem row1_4 : Valid 1 4 4 := ⟨by decide +kernel⟩
private theorem row1_8 : Valid 1 8 4 := ⟨by decide +kernel⟩
private theorem row1_12 : Valid 1 12 4 := ⟨by decide +kernel⟩
private theorem row1_16 : Valid 1 16 4 := ⟨by decide +kernel⟩
private theorem row1_20 : Valid 1 20 1 := ⟨by decide +kernel⟩
private theorem row2_0 : Valid 2 0 4 := ⟨by decide +kernel⟩
private theorem row2_4 : Valid 2 4 4 := ⟨by decide +kernel⟩
private theorem row2_8 : Valid 2 8 4 := ⟨by decide +kernel⟩
private theorem row2_12 : Valid 2 12 4 := ⟨by decide +kernel⟩
private theorem row2_16 : Valid 2 16 4 := ⟨by decide +kernel⟩
private theorem row3_0 : Valid 3 0 4 := ⟨by decide +kernel⟩
private theorem row3_4 : Valid 3 4 4 := ⟨by decide +kernel⟩
private theorem row3_8 : Valid 3 8 4 := ⟨by decide +kernel⟩
private theorem row3_12 : Valid 3 12 4 := ⟨by decide +kernel⟩
private theorem row3_16 : Valid 3 16 3 := ⟨by decide +kernel⟩
private theorem row4_0 : Valid 4 0 4 := ⟨by decide +kernel⟩
private theorem row4_4 : Valid 4 4 4 := ⟨by decide +kernel⟩
private theorem row4_8 : Valid 4 8 4 := ⟨by decide +kernel⟩
private theorem row4_12 : Valid 4 12 4 := ⟨by decide +kernel⟩
private theorem row4_16 : Valid 4 16 2 := ⟨by decide +kernel⟩
private theorem row5_0 : Valid 5 0 4 := ⟨by decide +kernel⟩
private theorem row5_4 : Valid 5 4 4 := ⟨by decide +kernel⟩
private theorem row5_8 : Valid 5 8 4 := ⟨by decide +kernel⟩
private theorem row5_12 : Valid 5 12 4 := ⟨by decide +kernel⟩
private theorem row5_16 : Valid 5 16 1 := ⟨by decide +kernel⟩
private theorem row6_0 : Valid 6 0 4 := ⟨by decide +kernel⟩
private theorem row6_4 : Valid 6 4 4 := ⟨by decide +kernel⟩
private theorem row6_8 : Valid 6 8 4 := ⟨by decide +kernel⟩
private theorem row6_12 : Valid 6 12 4 := ⟨by decide +kernel⟩
private theorem row7_0 : Valid 7 0 4 := ⟨by decide +kernel⟩
private theorem row7_4 : Valid 7 4 4 := ⟨by decide +kernel⟩
private theorem row7_8 : Valid 7 8 4 := ⟨by decide +kernel⟩
private theorem row7_12 : Valid 7 12 3 := ⟨by decide +kernel⟩
private theorem row8_0 : Valid 8 0 4 := ⟨by decide +kernel⟩
private theorem row8_4 : Valid 8 4 4 := ⟨by decide +kernel⟩
private theorem row8_8 : Valid 8 8 4 := ⟨by decide +kernel⟩
private theorem row8_12 : Valid 8 12 2 := ⟨by decide +kernel⟩

end

private theorem join {a b n : Nat} (front : Valid a 0 b)
    (tail : Valid a b n) : Valid a 0 (b+n) := by
  constructor
  have back := tail.checked
  clear tail
  induction n with
  | zero => exact front.checked
  | succ n ih =>
    rw [block, Bool.and_eq_true] at back
    rw [← Nat.add_assoc, block, Bool.and_eq_true, Nat.zero_add]
    exact ⟨back.1, ih back.2⟩

private theorem row (a : Nat) (ha : a ≤ 8) : Valid a 0 (22-a) := by
  have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact join (join (join (join (join row0_0 row0_4) row0_8) row0_12) row0_16) row0_20
  · exact join (join (join (join (join row1_0 row1_4) row1_8) row1_12) row1_16) row1_20
  · exact join (join (join (join row2_0 row2_4) row2_8) row2_12) row2_16
  · exact join (join (join (join row3_0 row3_4) row3_8) row3_12) row3_16
  · exact join (join (join (join row4_0 row4_4) row4_8) row4_12) row4_16
  · exact join (join (join (join row5_0 row5_4) row5_8) row5_12) row5_16
  · exact join (join (join row6_0 row6_4) row6_8) row6_12
  · exact join (join (join row7_0 row7_4) row7_8) row7_12
  · exact join (join (join row8_0 row8_4) row8_8) row8_12

private theorem certified (a b : Nat) (ha : a ≤ 8) (hab : a+b ≤ 21) :
    good a b = true := by
  suffices ∀ n, block a 0 n = true → b < n → good a b = true from
    this (22-a) (row a ha).checked (by omega)
  intro n
  induction n with
  | zero => intro _ lt; omega
  | succ n ih =>
    intro pass lt
    rw [block, Bool.and_eq_true, Nat.zero_add] at pass
    by_cases eq : b = n
    · exact eq ▸ pass.1
    exact ih pass.2 (by omega)

private theorem run {x : Int → Bool} {m : Int} {t A : Nat}
    (a : Covered x m 13 t A) (r : Nat) (black : ∀ i, i<r → evol x (t+i) m=true) :
    Covered x m 13 (t+r) (blacks A r) := by
  induction r with
  | zero => exact a
  | succ r ih => exact push (ih (fun i hi => black i (by omega))) (black r (by omega))

/-- Read the three black runs a,b,c backwards from the marked endpoint.
The period starts at s, the white date one period before that endpoint. -/
private theorem agreeAfterTwo {x : Int → Bool} {m : Int} {T s a b c : Nat}
    (per : ∀ i, T ≤ i → evol x (i+48) m = evol x i m)
    (late : T+48 ≤ s) (ha : a ≤ 8) (hab : a+b ≤ 21) (len : a+b+c=45)
    (w₀ : evol x s m = false)
    (r₀ : ∀ i, i<c → evol x (s+1+i) m = true)
    (w₁ : evol x (s+1+c) m = false)
    (r₁ : ∀ i, i<b → evol x (s+1+c+1+i) m = true)
    (w₂ : evol x (s+1+c+1+b) m = false)
    (r₂ : ∀ i, i<a → evol x (s+1+c+1+b+1+i) m = true) :
    evol x (s+48+48) (m+1) = evol x (s+48) (m+1) := by
  have follow (u A : Nat) (same : ∀ i, evol x (u+i) m = evol x (s+i) m)
      (initial : Covered x m 13 u A) : Covered x m 13 (u+48) (cycle a b A) := by
    have eq (j k : Nat) (e : u+j=k) : evol x k m = evol x (s+j) m :=
      e ▸ same j
    have q₀ := run (push initial ((same 0).trans w₀)) c (fun i hi =>
      (eq (1+i) _ (by omega)).trans (by rw [← Nat.add_assoc]; exact r₀ i hi))
    have q₁ := run (push (b:=false) q₀ ((eq (1+c) _ (by omega)).trans
      (by rw [← Nat.add_assoc]; exact w₁))) b (fun i hi =>
      (eq (1+c+1+i) _ (by omega)).trans (by simp only [← Nat.add_assoc]; exact r₁ i hi))
    have q₂ := run (push (b:=false) q₁ ((eq (1+c+1+b) _ (by omega)).trans
      (by simp only [← Nat.add_assoc]; exact w₂))) a (fun i hi =>
      (eq (1+c+1+b+1+i) _ (by omega)).trans (by simp only [← Nat.add_assoc]; exact r₂ i hi))
    rw [show u+1+c+1+b+1+a=u+48 by omega] at q₂
    unfold cycle
    rw [show 45-a-b=c by omega]
    exact q₂
  have earlier := follow (s-48) _ (by
    intro i
    rw [← per (s-48+i) (by omega), show s-48+i+48=s+i by omega])
    (allRows x m 13 _)
  rw [Nat.sub_add_cancel (by omega : 48 ≤ s)] at earlier
  have left := follow s _ (fun _ => rfl) earlier
  have right := follow (s+48) _ (by
    intro i
    rw [show s+48+i=s+i+48 by omega, per _ (by omega)])
    (follow s _ (fun _ => rfl) (allRows x m 13 s))
  have ok := certified a b ha hab
  exact (read (by decide) right ok).trans (read (by decide) left ok).symm

private theorem no48 {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo=true) (below : ∀ i, i<lo → x i=false) (T : Nat)
    (per : ∀ i, T ≤ i → evol x (i+48) m = evol x i m)
    (three : count (fun n => evol x n m) T 48 = 3) : False := by
  let f := fun n => evol x n m
  apply Rule30FiniteMaskedJen.masked_jen left below m (T:=T+96) (by decide : 0<48)
    (fun n hn => per n (by omega))
  intro v hv w
  apply Classical.byContradiction
  intro diff
  let s := v-48
  have endAt : s+48=v := by dsimp [s]; omega
  have bound (u n : Nat) (late : T ≤ u) (e : u+n=v+1) :
      n ≤ limit (count f u n) := segmentLimit per w diff n u late e
  have w₀ : evol x s m = false := by rw [← per _ (by omega), endAt, w]
  have total : count f (s+1) 48 = 3 :=
    (countMove (f:=f) per _ (by omega)).trans three
  obtain ⟨c,d,len₀,w₁,r₀,cnt₀⟩ := firstWhite f (s+1) 47 (by rw [show s+1+47=v by omega]; exact w)
  change count f (s+1) 48 = _ at cnt₀
  have cnt₁ : count f (s+1+c+1) d = 2 := by omega
  have h := bound (s+1+c+1) d (by omega) (by omega)
  rw [cnt₁] at h
  change d ≤ 23 at h
  cases d with
  | zero => simp [count] at cnt₁
  | succ d =>
    obtain ⟨b,e,len₁,w₂,r₁,cnt₂⟩ := firstWhite f (s+1+c+1) d
      (by rw [show s+1+c+1+d=v by omega]; exact w)
    change count f (s+1+c+1) (d+1) = 2 at cnt₁
    have cnt₃ : count f (s+1+c+1+b+1) e = 1 := by omega
    have i := bound (s+1+c+1+b+1) e (by omega) (by omega)
    rw [cnt₃] at i
    change e ≤ 9 at i
    cases e with
    | zero => simp [count] at cnt₃
    | succ a =>
      have r₂ : ∀ j, j<a → f (s+1+c+1+b+1+j) = true := by
        have j := countEnd f (s+1+c+1+b+1) a
        rw [show s+1+c+1+b+1+a=v by omega, show f v=false from w] at j
        change _ = _ + 1 at j
        exact blackOfZero (by omega)
      apply diff
      rw [← endAt]
      exact agreeAfterTwo (a:=a) (b:=b) (c:=c) per (by omega) (by omega)
        (by omega) (by omega) w₀ r₀ w₁ r₁ w₂ r₂

/-- Any eventual period with three white dates, at any column and any onset. -/
theorem period47 {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo=true) (below : ∀ i, i<lo → x i=false)
    (T P : Nat) (pos : 0<P) (per : ∀ i, T ≤ i → evol x (i+P) m = evol x i m)
    (three : count (fun n => evol x n m) T P = 3) : P ≤ 47 := by
  have prior := periodLimit m left below T P pos per
  rw [three] at prior
  change P ≤ 48 at prior
  by_cases eq : P = 48
  · subst P
    exact False.elim (no48 m left below T per three)
  omega

end Ruliology.CellularAutomata.Rule30SparsePhase.ThreeWhites

end

section

/-!
# Two changing phases split a period into two bounded intervals

A change at a prescribed period lag is a local endpoint for the sparse
bound. Cut the clock at two such endpoints. They need not occur during
the same turn. With sufficiently few white dates there is room for only
one changing phase. With a leftmost initial black cell, the exceptional
phase supplies every period-lag disagreement on a white tick and is
active arbitrarily late. The given period must also be least.
-/

namespace Ruliology.CellularAutomata.Rule30SparsePhase
open Rule30Jen Rule30Realization Rule30SparsePhase.Span Rule30FivePairRelay Rule30FiniteConfigs

/-- The two arcs cannot both satisfy the local span bound. -/
def NoSplit (k p : Nat) : Prop :=
  ∀ i j : Nat, 0 < i → 0 < j → i+j=k → limit i + limit j < p

private theorem eqPhase {f : Nat → Bool} {T p a b : Nat}
    (per : ∀ t ≥ T, f (t+p) = f t) (ha : T ≤ a) (hb : T ≤ b)
    (e : (a-T)%p = (b-T)%p) : f a = f b := by
  have move (t : Nat) (ht : T ≤ t) (k : Nat) : f (t+p*k) = f t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  have h1 := Nat.mod_add_div (a-T) p
  have h2 := Nat.mod_add_div (b-T) p
  exact (move a ha ((b-T)/p)).symm.trans (by
    rw [show a+p*((b-T)/p) = b+p*((a-T)/p) by omega, move b hb])

private theorem countPhase {f : Nat → Bool} {T p a b : Nat}
    (per : ∀ t ≥ T, f (t+p) = f t) (ha : T ≤ a) (hb : T ≤ b)
    (e : (a-T)%p = (b-T)%p) (n : Nat) : count f a n = count f b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [count, count, eqPhase per ha hb e,
      ih (a:=a+1) (b:=b+1) (by omega) (by omega) (by
        rw [show a+1-T=a-T+1 by omega,show b+1-T=b-T+1 by omega,
          Nat.add_mod, Nat.add_mod (b-T),e])]

/-- Change at a white phase, at lag exactly p. -/
def Change (x : Int → Bool) (m : Int) (T p v : Nat) : Prop :=
  T+p ≤ v ∧ evol x v m = false ∧ evol x (v+p) (m+1) ≠ evol x v (m+1)

-- Transfer the span inequality to a cyclic arc with the same endpoint.
private theorem arc {x : Int → Bool} {m : Int} {T p v s n : Nat} (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (c : Change x m T p v) (hs : T ≤ s) (hn : n ≤ p)
    (phase : (s+n-T)%p = (v+1-T)%p) :
    n ≤ limit (count (fun t => evol x t m) s n) := by
  obtain ⟨late, white, diff⟩ := c
  have z := segmentLimit per white diff n (v+1-n) (by omega) (by omega)
  have e : (s-T)%p = (v+1-n-T)%p := by
    have h : (s+n-T+(p-n))%p = (v+1-T+(p-n))%p := by
      rw [Nat.add_mod, Nat.add_mod (v+1-T), phase]
    rwa [show s+n-T+(p-n)=s-T+p by omega, show v+1-T+(p-n)=v+1-n-T+p by omega,
      Nat.add_mod_right, Nat.add_mod_right] at h
  rw [countPhase (f:=fun t => evol x t m) per hs (by omega) e]
  exact z

private theorem same {x : Int → Bool} {m : Int} {T p u v : Nat} (pos : 0 < p)
    (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p)
    (a : Change x m T p u) (b : Change x m T p v) (lt : (u-T)%p < (v-T)%p) : False := by
  let r := (u-T)%p
  let s := (v-T)%p
  change r < s at lt
  have hs : s < p := Nat.mod_lt _ pos
  let A := T+r+1
  let i := s-r
  let j := p-i
  have hi : 0 < i := by unfold i; omega
  have ij : i+j=p := by unfold i j; omega
  have hj : 0 < j := by unfold j i; omega
  have hu := a.1
  have hv := b.1
  have lenI := arc (s:=A) (n:=i) per b (by unfold A; omega) (by omega) (by
    rw [show A+i-T=s+1 by unfold A i; omega,show v+1-T=v-T+1 by omega,
      Nat.add_mod (v-T), Nat.add_mod s, Nat.mod_eq_of_lt hs])
  have n := arc (s:=A+i) (n:=j) per a (by unfold A; omega) (by omega) (by
    rw [show A+i+j-T=r+1+p by unfold A; omega, Nat.add_mod_right,
      show u+1-T=u-T+1 by omega, Nat.add_mod (u-T), Nat.add_mod r,
      Nat.mod_eq_of_lt (show r < p by omega)])
  let f := fun t => evol x t m
  have h := splitCount f A i j
  rw [ij, countMove (f:=f) per A (by unfold A; omega)] at h
  have l := no (count f A i) (count f (A+i) j)
  change i ≤ limit (count f A i) at lenI
  change j ≤ limit (count f (A+i) j) at n
  have mi : 0 < count f A i := by
    apply Classical.byContradiction
    intro e
    rw [show count f A i = 0 by omega] at lenI
    exact (Nat.not_lt_of_ge lenI) hi
  have nj : 0 < count f (A+i) j := by
    apply Classical.byContradiction
    intro e
    rw [show count f (A+i) j = 0 by omega] at n
    exact (Nat.not_lt_of_ge n) hj
  exact Nat.not_lt_of_ge (ij ▸ Nat.add_le_add lenI n : p ≤ _) (l mi nj h.symm)

/-- At all phases except r, the western neighbour is constant on that phase. -/
def FixedExcept (x : Int → Bool) (m : Int) (T p r : Nat) : Prop :=
  ∀ t u, T+p ≤ t → T+p ≤ u → (t-T)%p = (u-T)%p → (t-T)%p ≠ r →
    evol x t (m-1) = evol x u (m-1)

/-- At most one phase can change. Others settle from T+p at the latest. -/
theorem single {x : Int → Bool} {m : Int} {T p : Nat} (pos : 0 < p)
    (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p) :
    ∃ r < p, FixedExcept x m T p r := by
  have only : ∃ r < p, ∀ v, Change x m T p v → (v-T)%p = r := by
    by_cases h : ∃ u, Change x m T p u
    · obtain ⟨u,a⟩ := h
      refine ⟨(u-T)%p,Nat.mod_lt _ pos,fun v b => ?_⟩
      rcases Nat.lt_trichotomy ((v-T)%p) ((u-T)%p) with lt|e|gt
      · exact False.elim (same pos per no b a lt)
      · exact e
      · exact False.elim (same pos per no a b gt)
    · exact ⟨0,pos,fun v b => False.elim (h ⟨v,b⟩)⟩
  obtain ⟨r,hr,one⟩ := only
  have step (t : Nat) (late : T+p ≤ t) (other : (t-T)%p ≠ r) :
      evol x (t+p) (m-1) = evol x t (m-1) := by
    rw [evol_left, evol_left x t,show t+p+1=t+1+p by omega,
      per (t+1) (by omega), per t (by omega)]
    cases y : evol x t m with
    | true => simp
    | false =>
      have eq : evol x (t+p) (m+1) = evol x t (m+1) :=
        Classical.byContradiction fun d => other (one t ⟨late,y,d⟩)
      rw [eq]
  let f := fun t => if (t-T)%p = r then false else evol x t (m-1)
  have periodic (t : Nat) (late : T+p ≤ t) : f (t+p) = f t := by
    unfold f
    rw [show t+p-T=t-T+p by omega, Nat.add_mod_right]
    split
    · rfl
    · exact step t late (by assumption)
  refine ⟨r,hr,?_⟩
  intro t u ht hu e other
  have m : (t-(T+p))%p = (u-(T+p))%p := by
    rwa [show t-T=t-(T+p)+p by omega, show u-T=u-(T+p)+p by omega,
      Nat.add_mod_right,Nat.add_mod_right] at e
  have q := eqPhase periodic ht hu m
  simpa [f, ← e, other] using q

private theorem later (i : Nat) (h : 4 ≤ i) :
    limit (i+1) = limit i + (13*(limit i/4+1)+10)/2 := by
  rw [limit]
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  rfl

private theorem convex (i : Nat) :
    limit (i+1) + limit (i+1) ≤ limit i + limit (i+2) := by
  by_cases h : i < 4
  · have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide
  rw [later (i+1) (by omega), later i (by omega)]
  omega

private theorem inc (i j : Nat) (h : i ≤ j) :
    limit (i+1) + limit j ≤ limit i + limit (j+1) := by
  induction h with
  | refl => omega
  | step e ih =>
    rename_i n
    change limit (i+1) + limit (n+1) ≤ limit i + limit (n+2)
    have := convex n
    omega

private theorem arcs (a b : Nat) :
    limit (a+1) + limit (b+1) ≤ 9 + limit (a+b+1) := by
  induction b with
  | zero => rw [show limit 1 = 9 by rfl, Nat.add_zero, Nat.add_comm]; exact Nat.le_refl _
  | succ b ih =>
    change limit (a+1) + limit (b+1+1) ≤ 9 + limit (a+b+1+1)
    have := inc (b+1) (a+b+1) (by omega)
    omega

/-- A uniform threshold, including arbitrarily many white dates. -/
theorem threshold {k p : Nat} (h : 9 + limit (k-1) < p) : NoSplit k p := by
  intro i j x y z
  cases i with
  | zero => omega
  | succ a =>
    cases j with
    | zero => omega
    | succ b =>
      rw [show k-1=a+b+1 by omega] at h
      exact Nat.lt_of_le_of_lt (arcs a b) h

/-- Explicit bands for the first five values. -/
theorem bands {k p : Nat}
    (b : k = 1 ∨ (k = 2 ∧ 18 < p) ∨ (k = 3 ∧ 32 < p) ∨
      (k = 4 ∧ 57 < p) ∨ (k = 5 ∧ 91 < p)) : NoSplit k p := by
  rcases b with rfl|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · intro i j x y z; omega
  · exact threshold h
  · exact threshold h
  · exact threshold h
  · exact threshold h


/-- Two eventual periods p and q<p give two periods q and p−q.
The onsets may differ. No divisibility assumption on q is needed. -/
theorem least {x : Int → Bool} {lo m : Int} {T p : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p)
    {U q : Nat} (pos : 0 < q) (other : ∀ t ≥ U, evol x (t+q) m = evol x t m) :
    p ≤ q := by
  apply Nat.le_of_not_gt
  intro lt
  let s := T + U
  let f := fun t => evol x t m
  have a := periodLimit m left below s q pos (fun t ht => other t (by unfold s at ht; omega))
  have b := periodLimit m left below (s+q) (p-q) (by omega) (by
    intro t ht
    rw [← other (t+(p-q)) (by unfold s at ht; omega),
      show t+(p-q)+q=t+p by omega, per t (by unfold s at ht; omega)])
  change q ≤ limit (count f s q) at a
  change p-q ≤ limit (count f (s+q) (p-q)) at b
  have i : 0 < count f s q := by
    apply Classical.byContradiction
    intro n
    rw [show count f s q = 0 by omega, limit] at a
    omega
  have j : 0 < count f (s+q) (p-q) := by
    apply Classical.byContradiction
    intro n
    rw [show count f (s+q) (p-q) = 0 by omega, limit] at b
    omega
  have h := splitCount f s q (p-q)
  rw [show q+(p-q)=p by omega, countMove (f:=f) per _ (by unfold s; omega)] at h
  have bad := no _ _ i j h.symm
  omega

/-- A white discrepancy at a positive period lag forces a western change. -/
private theorem both {x : Int → Bool} {m : Int} {T p v h : Nat}
    (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (late : T ≤ v) (mult : p ∣ h) (white : evol x v m = false)
    (diff : evol x (v+h) (m+1) ≠ evol x v (m+1)) :
    evol x (v+h) (m-1) ≠ evol x v (m-1) := by
  have cl (t : Nat) (ht : T ≤ t) : evol x (t+h) m = evol x t m := by
    obtain ⟨k,rfl⟩ := mult
    exact eqPhase (f:=fun z => evol x z m) per (by omega) ht (by
      rw [show t+p*k-T=t-T+p*k by omega,Nat.add_mul_mod_self_left])
  rw [evol_left, evol_left x v, show v+h+1=v+1+h by omega, cl _ (by omega),
    cl v late, white, Bool.false_or, Bool.false_or]
  cases evol x (v+1) m <;> simp [diff]

/-- At every period lag, all changes observed on white dates are at phase r.
At least one such change occurs in every indicated window. -/
def Active (x : Int → Bool) (lo m : Int) (T p r : Nat) : Prop :=
  FixedExcept x m T p r ∧ ∀ h > 0, p ∣ h →
    (∀ v ≥ T+p, evol x v m = false → evol x (v+h) (m+1) ≠ evol x v (m+1) →
      (v-T)%p = r) ∧
    (∀ S ≥ T+p, ∀ d : Nat, m - (d : Int) = lo - ((S+h : Nat) : Int) →
      ∃ v, S ≤ v ∧ v < S+d ∧ (v-T)%p = r ∧ evol x v m = false ∧
        evol x (v+h) (m+1) ≠ evol x v (m+1) ∧ evol x (v+h) (m-1) ≠ evol x v (m-1))

/-- One phase works simultaneously for all multiples, on the original clock. -/
theorem active {x : Int → Bool} {lo m : Int} {T p : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (pos : 0 < p) (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p) :
    ∃ r < p, Active x lo m T p r := by
  obtain ⟨r,hr,fix⟩ := single pos per no
  refine ⟨r,hr,fix,?_⟩
  intro h hp mult
  have ph (t : Nat) (ht : T ≤ t) : (t+h-T)%p = (t-T)%p := by
    obtain ⟨k,rfl⟩ := mult
    rw [show t+p*k-T=t-T+p*k by omega,Nat.add_mul_mod_self_left]
  have cl (t : Nat) (ht : T ≤ t) : evol x (t+h) m = evol x t m :=
    eqPhase (f:=fun z => evol x z m) per (by omega) ht (ph t ht)
  have only (v : Nat) (late : T+p ≤ v) (white : evol x v m = false)
      (diff : evol x (v+h) (m+1) ≠ evol x v (m+1)) : (v-T)%p = r := by
    apply Classical.byContradiction
    intro ne
    exact both per (by omega) mult white diff
      (fix v (v+h) late (by omega) (ph v (by omega)).symm ne).symm
  refine ⟨only,?_⟩
  intro S late d geom
  obtain ⟨s,start,finish,w,disc⟩ :=
    Rule30FiniteMaskedJen.periodic_window left below hp cl (S+h) d (by omega) geom
  have e : s-h+h=s := by omega
  have white : evol x (s-h) m = false := by
    rw [← cl (s-h) (by omega), e, w]
  have diff : evol x (s-h+h) (m+1) ≠ evol x (s-h) (m+1) := by rwa [e]
  exact ⟨s-h,by omega,by omega,only _ (by omega) white diff,white,diff,
    both per (by omega) mult white diff⟩

/-- The common phase is unique. Its two neighbours change together
arbitrarily late at each requested lag, even for a site west of lo. -/
theorem uniquePhase {x : Int → Bool} {lo m : Int} {T p : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (pos : 0 < p) (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p) :
    ∃ r < p, Active x lo m T p r ∧
      (∀ b, Active x lo m T p b → b = r) ∧
      ∀ h > 0, p ∣ h → ∀ S, ∃ v ≥ S, (v-T)%p = r ∧ evol x v m = false ∧
        evol x (v+h) (m+1) ≠ evol x v (m+1) ∧ evol x (v+h) (m-1) ≠ evol x v (m-1) := by
  obtain ⟨r,hr,a⟩ := active left below pos per no
  have later (h : Nat) (hp : 0 < h) (mult : p ∣ h) (S : Nat) :
      ∃ v ≥ S, (v-T)%p = r ∧ evol x v m = false ∧
        evol x (v+h) (m+1) ≠ evol x v (m+1) ∧ evol x (v+h) (m-1) ≠ evol x v (m-1) := by
    let n := S + T + p + (lo-m).toNat
    let d := ((n : Int) + h + m - lo).toNat
    obtain ⟨v,hv,_,c⟩ := (a.2 h hp mult).2 n (by unfold n; omega)
      d (by unfold d n; omega)
    exact ⟨v,by unfold n at hv; omega,c⟩
  refine ⟨r,hr,a,?_,later⟩
  intro b y
  obtain ⟨v,hv,e,w,ne,_⟩ := later p pos (Nat.dvd_refl p) (T+p)
  exact ((y.2 p pos (Nat.dvd_refl p)).1 v hv w ne).symm.trans e

end Ruliology.CellularAutomata.Rule30SparsePhase

end

section

/-!
# The active sparse phase is an exit phase at stride p

`Rule30ExitPhase.phase_of_periodic` finds a refined white phase for some
multiple p*q of a centre period. Under the sparse split condition with
p > 1, q = 1 already works. The changing phase r is white and its
successor is a different phase, which is fixed. The exit signal on that
phase is not eventually periodic, so the phase lies in one of the two
nontrivial cases of `Rule30ExitPhase.ExitBoundCore`.
-/

namespace Ruliology.CellularAutomata.Rule30SparsePhase.Exit
open Rule30Jen Rule30Realization Rule30Prize Rule30FivePairRelay Rule30SparsePhase

private theorem nextPhase {T p a r : Nat} (hp : 1 < p) (late : T ≤ a)
    (hr : (a-T)%p = r) : (a+1-T)%p ≠ r := by
  rw [show a+1-T = a-T+1 by omega, Nat.add_mod, hr, Nat.mod_eq_of_lt hp]
  have lt : r < p := hr ▸ Nat.mod_lt _ (by omega)
  by_cases h : r+1 < p
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show r+1 = p by omega, Nat.mod_self]; omega

/-- With the sparse split condition and p > 1, take the unique active phase
r of `uniquePhase`. Every return to r from T+p on satisfies
`Rule30ExitPhase.Phase` at stride p. Its exit signal is not eventually
periodic, and the phase is one of the two nontrivial cases. -/
theorem exitAtSparse {T p : Nat} (hp : 1 < p)
    (per : ∀ t ≥ T, center (t+p) = center t)
    (no : NoSplit (count (fun t => cell t 0) T p) p) :
    ∃ r < p, Active seed 0 0 T p r ∧ ∀ a ≥ T+p, (a-T)%p = r →
      Rule30ExitPhase.Phase a p ∧
      ¬ EventuallyPeriodic (fun k => cell (a + k*p) 1) ∧
      (center (a+1) = true ∨ cell (a+1) (-1) ≠ center (a+2)) := by
  have per' : ∀ t ≥ T, evol seed (t+p) 0 = evol seed t 0 := by
    intro t ht
    rw [evol_seed, evol_seed]
    exact per t ht
  have left : seed 0 = true := by decide
  have below : ∀ i, i < (0:Int) → seed i = false := by
    intro i hi
    simp [seed]
    omega
  obtain ⟨r, hr, act, -, later⟩ := uniquePhase (lo := 0) (m := 0) left below (by omega) per'
    (by simpa only [evol_seed] using no)
  refine ⟨r, hr, act, fun a ha ar => ?_⟩
  -- The centre depends only on the phase from T on.
  have norm (x : Nat) (hx : T ≤ x) : center x = center (T + (x-T)%p) := by
    have h := Rule30ExitPhase.center_return (a:=T) (P:=p) per ((x-T)/p) ((x-T)%p)
    have d := Nat.mod_add_div (x-T) p
    rw [Nat.mul_comm] at d
    rwa [show T + (x-T)/p*p + (x-T)%p = x by omega] at h
  obtain ⟨v, hv, vr, vw, -, -⟩ := later p (by omega) (Nat.dvd_refl p) (T+p)
  have aw' : center a = false := by
    rw [norm a (by omega), ar, ← vr, ← norm v (by omega)]
    change cell v 0 = false
    rw [← evol_seed]
    exact vw
  have ph : Rule30ExitPhase.Phase a p := by
    refine ⟨by omega, fun t ht => per t (by omega), ?_, ?_⟩
    · intro k
      have h := Rule30ExitPhase.center_return (a:=a) (P:=p) (fun t ht => per t (by omega)) k 0
      simpa [aw'] using h
    · intro k
      have e : (a + k*p + 1 - T) % p = (a + 1 - T) % p := by
        rw [show a + k*p + 1 - T = a + 1 - T + k*p by omega, Nat.add_mul_mod_self_right]
      have f := act.1 (a + k*p + 1) (a+1) (by omega) (by omega) e
        (by rw [e]; exact nextPhase hp (by omega) ar)
      rw [evol_seed, evol_seed] at f
      simpa using f
  have aper : ¬ EventuallyPeriodic (fun k => cell (a + k*p) 1) := by
    rintro ⟨K, q, hq, hK⟩
    obtain ⟨v, hv, vr, -, ne, -⟩ := later (q*p) (Nat.mul_pos hq (by omega))
      ⟨q, Nat.mul_comm q p⟩ (a + K*p)
    have m0 : (v - a) % p = 0 := by
      have := Nat.sub_mod_eq_zero_of_mod_eq (m := v-T) (n := a-T) (k := p) (vr.trans ar.symm)
      rwa [show v - T - (a - T) = v - a by omega] at this
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero m0
    have kK : K ≤ k := by
      apply Nat.le_of_not_lt
      intro lt
      have := Nat.mul_lt_mul_of_pos_left lt (show 0 < p by omega)
      rw [Nat.mul_comm p K] at this
      omega
    have step := hK k kK
    simp only at step
    apply ne
    rw [evol_seed, evol_seed]
    rw [show v + q*p = a + (k+q)*p by rw [Nat.add_mul, Nat.mul_comm k p]; omega,
      show v = a + k*p by rw [Nat.mul_comm k p]; omega]
    exact step
  refine ⟨ph, aper, ?_⟩
  apply Classical.byContradiction
  intro triv
  have h1 : center (a+1) = false := by
    cases c : center (a+1)
    · rfl
    · exact absurd (Or.inl c) triv
  have he : cell (a+1) (-1) = center (a+2) :=
    Classical.byContradiction fun d => triv (Or.inr d)
  apply aper
  refine ⟨0, 1, by omega, fun k _ => ?_⟩
  simp only
  rw [Rule30ExitPhase.exit_white_of_trivial ph h1 he (k+1),
    Rule30ExitPhase.exit_white_of_trivial ph h1 he k]

end Ruliology.CellularAutomata.Rule30SparsePhase.Exit

end
