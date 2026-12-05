module

public import Ruliology.CellularAutomata.Rule30FastImage

/-!
# Core data structures and kernel checker for multi-width layered strip ladders

Defines the binary-trie `Ladder` representation of a multi-width rank-and-phase strip
certificate and its Boolean verification functions (`checkSub`, `checkBounds`, `bmSpec`).
Soundness for every column of every left-finite Rule 30 configuration is proved in
`Ruliology.CellularAutomata.Rule30LayeredStripCertificates`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripCertificates

open Rule30StripCertificates Rule30FastImage

/-- Binary prefix trie representing a multi-width layered rank-and-phase strip certificate.
  - `T rank`: transient leaf of rank `rank` (every 1-period successor must strictly decrease rank).
  - `P rank per phase uMask`: periodic leaf of rank `rank`, period `per > 0`, phase `phase < per`,
    and deterministic `|w|`-tick OR-mask `uMask`.
  - `B hi c0 c1`: internal branch splitting on the next strip bit; every leaf inside has
    `rank ≤ hi`. -/
inductive Ladder where
  | T (rank : Nat) : Ladder
  | P (rank per phase uMask : Nat) : Ladder
  | B (hi : Nat) (c0 c1 : Ladder) : Ladder

/-- Single-tick strip update with right boundary forced to `false`. -/
def step0 (mask c s : Nat) : Nat :=
  let left := ((s <<< 1) ||| c) &&& mask
  left ^^^ (s ||| (s >>> 1))

/-- Evolve a `d`-bit strip `s` (`d ≥ p`) for `w.length = p` ticks with right boundary `false`.
Returns `(loOut, wallBits, orMask)` where:
  - `loOut` is the exact deterministic lower `d - p` bits at tick `p`;
  - bit `t` of `wallBits` is the left boundary driving the upper `p` strip cells at tick `t`;
  - bit `t` of `orMask` is `w[t] || col1(t)`. -/
def evolveLow (d p mask loMask : Nat) :
    List Bool → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [], _, s, wall, om => (s &&& loMask, wall, om)
  | c :: cs, t, s, wall, om =>
      let wbit := if d == p then c.toNat else (s >>> (d - p - 1)) &&& 1
      let obit := if c || (s &&& 1 != 0) then (1 <<< t) else 0
      evolveLow d p mask loMask cs (t + 1) (step0 mask c.toNat s)
        (wall ||| (wbit <<< t)) (om ||| obit)

/-- One open-East tick on width-`p` strips using a `2^p`-bit `seen` mask for `O(1)` dedup. -/
def stepSeen (pmask topBit c : Nat) : List Nat → Nat → List Nat → List Nat
  | [], _, acc => acc
  | s :: ss, seen, acc =>
      let left := ((s <<< 1) ||| c) &&& pmask
      let base := s ||| (s >>> 1)
      let s0 := left ^^^ base
      let b0 := 1 <<< s0
      if base &&& topBit != 0 then
        if seen &&& b0 == 0 then
          stepSeen pmask topBit c ss (seen ||| b0) (s0 :: acc)
        else
          stepSeen pmask topBit c ss seen acc
      else
        let s1 := s0 ^^^ topBit
        let b1 := 1 <<< s1
        if seen &&& b0 == 0 then
          let seen1 := seen ||| b0
          if seen1 &&& b1 == 0 then
            stepSeen pmask topBit c ss (seen1 ||| b1) (s1 :: s0 :: acc)
          else
            stepSeen pmask topBit c ss seen1 (s0 :: acc)
        else
          if seen &&& b1 == 0 then
            stepSeen pmask topBit c ss (seen ||| b1) (s1 :: acc)
          else
            stepSeen pmask topBit c ss seen acc

/-- Final open-East tick: accumulate reachable width-`p` strips directly into a `2^p`-bit mask. -/
def stepSeenLast (pmask topBit c : Nat) : List Nat → Nat → Nat
  | [], seen => seen
  | s :: ss, seen =>
      let left := ((s <<< 1) ||| c) &&& pmask
      let base := s ||| (s >>> 1)
      let s0 := left ^^^ base
      let seen1 := seen ||| (1 <<< s0)
      if base &&& topBit != 0 then
        stepSeenLast pmask topBit c ss seen1
      else
        stepSeenLast pmask topBit c ss (seen1 ||| (1 <<< (s0 ^^^ topBit)))

/-- Auxiliary `n`-tick open-East reachable bitmask on width-`p` strips driven by `wall`. -/
def reachMaskAux (pmask topBit : Nat) : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | 1, wall, cur => stepSeenLast pmask topBit (wall &&& 1) cur 0
  | n + 1, wall, cur =>
      reachMaskAux pmask topBit n (wall >>> 1) (stepSeen pmask topBit (wall &&& 1) cur 0 [])

/-- Exact `2^p`-bit mask of width-`p` strips reachable from `hi` in `p` open-East ticks
driven by the `p`-bit left boundary `wall`. -/
def reachMask (p wall hi : Nat) : Nat :=
  reachMaskAux ((1 <<< p) - 1) (1 <<< (p - 1)) p wall [hi]

/-- Walk `root` along the lowest `rem` bits of `x`, stopping early at any leaf. -/
def walkPrefix : Nat → Ladder → Nat → Ladder
  | 0, L, _ => L
  | _, .T r, _ => .T r
  | _, .P r p ph u, _ => .P r p ph u
  | rem + 1, .B _ c0 c1, x =>
      if x &&& 1 == 0 then walkPrefix rem c0 (x >>> 1) else walkPrefix rem c1 (x >>> 1)

/-- Check that every upper `p`-bit strip `hi'` present in bitmask `M` satisfies the
rank/phase obligation when descending `sub` starting at bit index `j`. -/
def checkMask (p r per ph : Nat) (bmAt nbmAt : Nat → Nat) : Nat → Nat → Ladder → Bool
  | _, 0, _ => true
  | _, _, .T r' => r' < r
  | _, _, .P r' per' ph' _ =>
      r' < r || (per > 0 && r' == r && per' == per && ph' == (ph + 1) % per)
  | j, M, .B hi c0 c1 =>
      if hi < r then true
      else if j >= p then false
      else checkMask p r per ph bmAt nbmAt (j + 1) (M &&& nbmAt j) c0 &&
           checkMask p r per ph bmAt nbmAt (j + 1) (M &&& bmAt j) c1

/-- Look up the periodic OR-mask table for rank `r`. -/
def lookupPTable (r : Nat) : List (Nat × List Nat) → Option (List Nat)
  | [] => none
  | (rk, ms) :: rest => if rk == r then some ms else lookupPTable r rest

/-- Verify all obligations for a single leaf at depth `d` with strip prefix `s`. -/
def checkLeaf (w : List Bool) (bmAt nbmAt : Nat → Nat) (ptable : List (Nat × List Nat))
    (root : Ladder) (d s r per ph um : Nat) : Bool :=
  let p := w.length
  let okHead :=
    decide (p ≤ d) &&
    (if per == 0 then true
     else decide (ph < per) &&
       match lookupPTable r ptable with
       | none => false
       | some ms => (ms.length == per) && (ms.getD ph 0 == um))
  if !okHead then false
  else
    let mask := (1 <<< d) - 1
    let loMask := (1 <<< (d - p)) - 1
    let (loOut, wall, om) := evolveLow d p mask loMask w 0 s 0 0
    if per > 0 && om != um then false
    else
      match walkPrefix (d - p) root loOut with
      | .T r' => r' < r
      | .P r' per' ph' _ =>
          r' < r || (per > 0 && r' == r && per' == per && ph' == (ph + 1) % per)
      | .B hi c0 c1 =>
          if hi < r then true
          else
            let M := reachMask p wall (s >>> (d - p))
            checkMask p r per ph bmAt nbmAt 0 M (.B hi c0 c1)

/-- Recursively verify every leaf in a subtree `L` rooted at depth `d` with prefix `s`. -/
def checkSub (w : List Bool) (bmAt nbmAt : Nat → Nat) (ptable : List (Nat × List Nat))
    (root : Ladder) (d s : Nat) : Ladder → Bool
  | .T r => checkLeaf w bmAt nbmAt ptable root d s r 0 0 0
  | .P r per ph um => checkLeaf w bmAt nbmAt ptable root d s r per ph um
  | .B _ c0 c1 =>
      checkSub w bmAt nbmAt ptable root (d + 1) s c0 &&
      checkSub w bmAt nbmAt ptable root (d + 1) (s ||| (1 <<< d)) c1

/-- Check that every leaf and branch upper bound inside `L` is at most `bound`. -/
def checkBoundsAux (bound : Nat) : Ladder → Bool
  | .T r => decide (r ≤ bound)
  | .P r _ _ _ => decide (r ≤ bound)
  | .B hi c0 c1 => decide (hi ≤ bound) && checkBoundsAux hi c0 && checkBoundsAux hi c1

/-- Check that every internal branch `.B hi c0 c1` dominates the rank of every leaf inside it. -/
def checkBounds : Ladder → Bool
  | .T _ => true
  | .P _ _ _ _ => true
  | .B hi c0 c1 => checkBoundsAux hi c0 && checkBoundsAux hi c1

/-- Verify precomputed bit-projection tables `bmAt`, `nbmAt` against `Rule30FastImage.bm`. -/
def bmSpecAux (p full : Nat) (bmAt nbmAt : Nat → Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
      let b := bm j p
      (bmAt j == b) && (nbmAt j == (full ^^^ b)) && bmSpecAux p full bmAt nbmAt j

/-- Check that `bmAt j = bm j p` and `nbmAt j = fullSet p ^^^ bm j p` for all `j < p`. -/
def bmSpec (p : Nat) (bmAt nbmAt : Nat → Nat) : Bool :=
  bmSpecAux p (fullSet p) bmAt nbmAt p

/-! ### Bit-parallel base-layer acceleration (`fimageFast` + `checkBaseLevels` + `checkSubSkip`) -/

/-- Precomputed-mask single-cell bit-parallel update matching `Rule30FastImage.flipStep`. -/
def flipFast (shk shK bk nbk bK nbK Lm nLm T : Nat) : Nat :=
  let t0 := T &&& nLm
  let t1 := T &&& Lm
  let t00 := t0 &&& nbk
  let t01 := t0 &&& bk
  let t10 := t1 &&& nbk
  let t11 := t1 &&& bk
  (t00 &&& nbK) |||
  (((t00 &&& bK) >>> shK) <<< shk) |||
  ((t01 &&& nbK) <<< shK) |||
  (t01 &&& bK) |||
  ((t10 &&& nbK) <<< shk) |||
  ((t10 &&& bK) >>> shK) |||
  (((t11 &&& nbK) >>> shk) <<< shK) |||
  ((t11 &&& bK) >>> shk)

/-- Precomputed-mask sweep matching `Rule30FastImage.sweep`. -/
def sweepFast (K : Nat) (bmExt nbmExt : Nat → Nat) (fullExt : Nat) (a : Bool) : Nat → Nat → Nat
  | 0, T => T
  | k + 1, T =>
      let Lm := if k == 0 then (if a then fullExt else 0) else bmExt (k - 1)
      let nLm := if k == 0 then (if a then 0 else fullExt) else nbmExt (k - 1)
      sweepFast K bmExt nbmExt fullExt a k
        (flipFast (1 <<< k) (1 <<< K) (bmExt k) (nbmExt k) (bmExt K) (nbmExt K) Lm nLm T)

/-- Bit-parallel 1-tick open-East image with precomputed `(K + 1)`-bit masks (equal to `fimage K a S`). -/
def fimageFast (K : Nat) (bmExt nbmExt : Nat → Nat) (fullK fullExt : Nat) (a : Bool) (S : Nat) : Nat :=
  let S' := S &&& fullK
  let shK := 1 <<< K
  let T := sweepFast K bmExt nbmExt fullExt a K (S' ||| (S' <<< shK))
  (T ||| (T >>> shK)) &&& fullK

/-- Bit-parallel word image via `fimageFast`. -/
def fimageWFast (K : Nat) (bmExt nbmExt : Nat → Nat) (fullK fullExt : Nat) :
    List Bool → Nat → Nat
  | [], S => S
  | a :: u, S => fimageWFast K bmExt nbmExt fullK fullExt u
      (fimageFast K bmExt nbmExt fullK fullExt a S)

/-- Check that every strip `s < 2^p` present in `M` resolves in `L` to the exact leaf `(r, per, ph, um)`. -/
def checkMaskEq (p r per ph um : Nat) (bmAt nbmAt : Nat → Nat) : Nat → Nat → Ladder → Bool
  | _, 0, _ => true
  | _, _, .T r' => (r' == r) && (per == 0) && (ph == 0) && (um == 0)
  | _, _, .P r' per' ph' um' => (r' == r) && (per' == per) && (ph' == ph) && (um' == um)
  | j, M, .B _ c0 c1 =>
      if j >= p then false
      else checkMaskEq p r per ph um bmAt nbmAt (j + 1) (M &&& nbmAt j) c0 &&
           checkMaskEq p r per ph um bmAt nbmAt (j + 1) (M &&& bmAt j) c1

/-- Check that along `w`, every strip reachable from `S` produces the exact `orCol` bit of `um`
at every white tick of `w` (and bit `t` of `um` is `true` at every black tick of `w`). -/
def checkOrConstFast (p : Nat) (bmAt nbmAt bmExt nbmExt : Nat → Nat) (fullP fullExt : Nat)
    (um : Nat) : List Bool → Nat → Nat → Bool
  | [], _, _ => true
  | c :: cs, t, S =>
      let bitOk :=
        if c then (um &&& (1 <<< t) != 0)
        else if um &&& (1 <<< t) != 0 then (S &&& nbmAt 0 == 0)
        else (S &&& bmAt 0 == 0)
      bitOk &&
        checkOrConstFast p bmAt nbmAt bmExt nbmExt fullP fullExt um cs (t + 1)
          (fimageFast p bmExt nbmExt fullP fullExt c S)

/-- Check one bit-parallel base-layer group `(r, per, ph, um, S)` at width `p = w.length`. -/
def checkBaseEntry (w : List Bool) (bmAt nbmAt bmExt nbmExt : Nat → Nat)
    (fullP fullExt : Nat) (ptable : List (Nat × List Nat)) (root : Ladder)
    (r per ph um S : Nat) : Bool :=
  let p := w.length
  let okHead :=
    (S &&& fullP == S) &&
    checkMaskEq p r per ph um bmAt nbmAt 0 S root &&
    (if per == 0 then true
     else decide (ph < per) &&
       (match lookupPTable r ptable with
        | none => false
        | some ms => (ms.length == per) && (ms.getD ph 0 == um)) &&
       checkOrConstFast p bmAt nbmAt bmExt nbmExt fullP fullExt um w 0 S)
  okHead &&
    checkMask p r per ph bmAt nbmAt 0
      (fimageWFast p bmExt nbmExt fullP fullExt w S) root

/-- Union of all base-layer strip bitmasks. -/
def baseUnion : List (Nat × Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, _, _, S) :: rest => S ||| baseUnion rest

/-- Check all bit-parallel base-layer groups. -/
def checkBaseLevels (w : List Bool) (bmAt nbmAt bmExt nbmExt : Nat → Nat)
    (fullP fullExt : Nat) (ptable : List (Nat × List Nat)) (root : Ladder) :
    List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (r, per, ph, um, S) :: rest =>
      checkBaseEntry w bmAt nbmAt bmExt nbmExt fullP fullExt ptable root r per ph um S &&
      checkBaseLevels w bmAt nbmAt bmExt nbmExt fullP fullExt ptable root rest

/-- Like `checkSub`, but skips any depth-`w.length` leaf already certified inside `skipMask`. -/
def checkSubSkip (w : List Bool) (bmAt nbmAt : Nat → Nat) (ptable : List (Nat × List Nat))
    (root : Ladder) (skipMask : Nat) (d s : Nat) : Ladder → Bool
  | .T r =>
      if d == w.length && (skipMask &&& (1 <<< s) != 0) then true
      else checkLeaf w bmAt nbmAt ptable root d s r 0 0 0
  | .P r per ph um =>
      if d == w.length && (skipMask &&& (1 <<< s) != 0) then true
      else checkLeaf w bmAt nbmAt ptable root d s r per ph um
  | .B _ c0 c1 =>
      checkSubSkip w bmAt nbmAt ptable root skipMask (d + 1) s c0 &&
      checkSubSkip w bmAt nbmAt ptable root skipMask (d + 1) (s ||| (1 <<< d)) c1

end Ruliology.CellularAutomata.Rule30LayeredStripCertificates
