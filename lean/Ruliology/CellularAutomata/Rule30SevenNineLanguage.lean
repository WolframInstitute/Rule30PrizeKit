module

public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30RankedWords
public import Ruliology.CellularAutomata.Rule30Certificates.SevenNineLanguage

/-!
# No cyclic mixture of 7- and 9-white gaps without 7,7,7 or 7,9,7,9 is an eventual centre clock

Write `pulse q` for one black tick followed by `q` white ones and `blocks qs` for the pulses of a list of gaps.
`EventuallyWord w` says that the centre column of Rule 30 from a single black cell equals `w` repeated from some
time on. `gapAt qs i` is the gap at position `i` of the cyclic list.

* `excludes_language`: let every gap of `qs` be 7 or 9, and let the cyclic sequence of gaps have no three
  consecutive 7s and no 7, 9, 7, 9 (`Clean`). Then `¬ EventuallyWord (blocks qs)`, at any onset.

The proof runs on the 13 cells east of the centre, remembering the last three gaps. From any state, fourteen blocks
of such gaps lead into a set of 3,042 nodes (a strip state with a memory). There the nodes fall into three levels,
by which of two small strongly connected parts they can still reach; the level never rises along a path, so it is
eventually constant.
* Level 0 holds a sink part of 1,274 nodes, whose readings of site 1 depend only on the memory and the next gap,
  and transients that no path keeps for more than nine blocks.
* Level 1 holds a part of 126 nodes and transients that no path keeps for more than four blocks.
* Level 2 is a part of 29 nodes.
In each small part, two paths from one node under the same gaps stay related by a certified partner relation and
show the same readings of site 1. By pigeonhole the true path repeats a node at two period boundaries, so its
readings repeat from then on. Then the masked column `orCol 0` is eventually periodic, which masked Jen forbids
(`orCol_not_eventuallyPeriodic`). All finite checks use the kit's bit-parallel image `fimage`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenNineLanguage

open Rule30Jen Rule30Prize Rule30MaskedJen Rule30StripCertificates Rule30RunEnvelopes Rule30RankedWords
open Rule30FastImage Data

/-! ## Blocks and fast images -/

/-- One black tick followed by `q` white ones. -/
def pulse (q : Nat) : List Bool := true :: List.replicate q false

/-- The pulses of a list of gaps. -/
def blocks (qs : List Nat) : List Bool := qs.flatMap pulse

theorem pulse_length (q : Nat) : (pulse q).length = q + 1 := by simp [pulse]

/-- The bit-parallel image of a set of 13-cell strips along a word of centre letters. -/
def fword : List Bool → Nat → Nat
  | [], S => S
  | a :: u, S => fword u (fimage 13 a S)

theorem fword_append : ∀ (u v : List Bool) (S : Nat), fword (u ++ v) S = fword v (fword u S)
  | [], _, _ => rfl
  | a :: u, v, S => fword_append u v (fimage 13 a S)

theorem image_sub_fimage (a : Bool) (S : Nat) : Sub (image 13 a S) (fimage 13 a S) := by
  apply imageAux_forall 13 a S (fun y => (fimage 13 a S).testBit y = true) _ (2 ^ 13) (by omega)
  intro s hs hm z
  exact fimage_mem hs hm z

theorem applyWord_sub_fword : ∀ (u : List Bool) (S : Nat), Sub (applyWord 13 u S) (fword u S)
  | [], _ => fun _ h => h
  | a :: u, S => fun y h => applyWord_sub_fword u (fimage 13 a S) y
      (applyWord_mono 13 u (image_sub_fimage a S) y h)

/-- **The true strip follows the fast image.** -/
theorem fword_sound {t S : Nat} {u : List Bool} (h : Reads t u) (hs : S.testBit (code 13 t) = true) :
    (fword u S).testBit (code 13 (t + u.length)) = true :=
  applyWord_sub_fword u S _ (code_word h hs)

theorem code_lt (t : Nat) : code 13 t < 2 ^ 13 := (enc_encRow 13 t 0).1

theorem code_bit0 (t : Nat) : (code 13 t).testBit 0 = cell t 1 := by
  have h := (enc_encRow 13 t 0).2 0 (by decide)
  simpa using h

/-! ## Readings of site 1 -/

/-- All strips of `X` show one colour at site 1. -/
def const0 (X : Nat) : Bool := (X &&& bm 0 13 == 0) || (X &&& (fullSet 13 ^^^ bm 0 13) == 0)

theorem const0_sound {X r r' : Nat} (h : const0 X = true) (hr : r < 2 ^ 13) (hr' : r' < 2 ^ 13)
    (hx : X.testBit r = true) (hx' : X.testBit r' = true) : r.testBit 0 = r'.testBit 0 := by
  have bit : ∀ y, X.testBit y = true → (X &&& bm 0 13).testBit y = (decide (y < 2 ^ 13) && y.testBit 0) := by
    intro y hy; rw [Nat.testBit_and, hy, testBit_bm, Bool.true_and]
  have bit' : ∀ y, X.testBit y = true →
      (X &&& (fullSet 13 ^^^ bm 0 13)).testBit y = (decide (y < 2 ^ 13) && !y.testBit 0) := by
    intro y hy
    rw [Nat.testBit_and, hy, Nat.testBit_xor, testBit_fullSet, testBit_bm, Bool.true_and]
    cases decide (y < 2 ^ 13) <;> cases y.testBit 0 <;> rfl
  unfold const0 at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hz := beq_iff_eq.mp h
    have e1 := bit r hx; have e2 := bit r' hx'
    rw [hz, Nat.zero_testBit] at e1 e2
    simp only [hr, hr', decide_true, Bool.true_and] at e1 e2
    revert e1 e2
    cases r.testBit 0 <;> cases r'.testBit 0 <;> decide
  · have hz := beq_iff_eq.mp h
    have e1 := bit' r hx; have e2 := bit' r' hx'
    rw [hz, Nat.zero_testBit] at e1 e2
    simp only [hr, hr', decide_true, Bool.true_and] at e1 e2
    revert e1 e2
    cases r.testBit 0 <;> cases r'.testBit 0 <;> decide

/-- One colour at site 1 after each letter of `u`. -/
def chk : List Bool → Nat → Bool
  | [], _ => true
  | a :: u, S => const0 (fimage 13 a S) && chk u (fimage 13 a S)

theorem chk_sound : ∀ (u : List Bool) (S : Nat), chk u S = true →
    ∀ o, 1 ≤ o → o ≤ u.length → const0 (fword (u.take o) S) = true
  | [], _, _, o, h1, h2 => by simp at h2; omega
  | a :: u, S, h, o, h1, h2 => by
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    rcases Nat.eq_zero_or_pos o' with rfl | hp
    · simpa [fword] using h.1
    · simp only [List.take_succ_cons, fword]
      exact chk_sound u _ h.2 o' hp (by simp at h2; omega)

/-- The readings of a block from all strips of `S` agree at its white ticks. -/
def readsOK (S q : Nat) : Bool := chk ((pulse q).take q) S

theorem readsOK_sound {S q : Nat} (h : readsOK S q = true) {o : Nat} (h1 : 1 ≤ o) (h2 : o ≤ q) :
    const0 (fword ((pulse q).take o) S) = true := by
  have := chk_sound _ S h o h1 (by rw [List.length_take, pulse_length]; omega)
  rwa [List.take_take, Nat.min_eq_left h2] at this

/-! ## Sets as bit masks -/

def subB (A B : Nat) : Bool := A &&& B == A

theorem subB_sound {A B s : Nat} (h : subB A B = true) (hs : A.testBit s = true) : B.testBit s = true := by
  have e := congrArg (fun n : Nat => n.testBit s) (beq_iff_eq.mp h)
  simp only [Nat.testBit_and, hs, Bool.true_and] at e
  exact e

theorem testBit_single (x : Nat) : (1 <<< x).testBit x = true := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]

/-- The partner set of a state in a table of (memory, state, partners). -/
def gLook (tbl : List (List Nat × Nat × List Nat)) (m : List Nat) (u : Nat) : Nat :=
  match tbl.find? (fun e => e.1 == m && e.2.1 == u) with
  | some e => ofList e.2.2
  | none => 0

/-! ## Memories and moves -/

/-- The memories: the last three gaps, without 7,7,7. -/
def mems : List (List Nat) := [[7, 7, 9], [7, 9, 7], [7, 9, 9], [9, 7, 7], [9, 7, 9], [9, 9, 7], [9, 9, 9]]

/-- A gap may follow a memory unless it makes 7,7,7 or 7,9,7,9. -/
def allowed (m : List Nat) (q : Nat) : Bool := !(m.drop 1 == [7, 7] && q == 7) && !(m == [7, 9, 7] && q == 9)

def next (m : List Nat) (q : Nat) : List Nat := m.drop 1 ++ [q]

/-- A check over every allowed move. -/
def forMoves (f : List Nat → Nat → List Nat → Bool) : Bool :=
  mems.all (fun m => [7, 9].all (fun q => !allowed m q || f m q (next m q)))

theorem forMoves_spec {f : List Nat → Nat → List Nat → Bool} (h : forMoves f = true) {m : List Nat} {q : Nat}
    (hm : m ∈ mems) (hq : q = 7 ∨ q = 9) (ha : allowed m q = true) : f m q (next m q) = true := by
  unfold forMoves at h
  have h1 := List.all_eq_true.mp h m hm
  have h2 := List.all_eq_true.mp h1 q (by rcases hq with rfl | rfl <;> simp)
  simpa [ha] using h2

/-! ## The certificate -/

def lvl0 (m : List Nat) : Nat := bS m ||| t0 m
def lv1 (m : List Nat) : Nat := p1 m ||| t1 m
def lvl01 (m : List Nat) : Nat := lvl0 m ||| lv1 m
def last (m : List Nat) : Nat := lvl01 m ||| p2 m

/-- Warm-up checkpoints; checkpoint 0 is every state. -/
def W (i : Nat) (m : List Nat) : Nat := if i = 0 then fullSet 13 else warm i m

/-- Two blocks at a time from each checkpoint into the next, and the last checkpoint inside the lasting nodes. -/
def chkWarm : Bool :=
  (List.range warmRounds).all (fun i => forMoves (fun m q m1 => [7, 9].all (fun q2 =>
    !allowed m1 q2 || subB (fword (pulse q ++ pulse q2) (W i m)) (W (i + 1) (next m1 q2))))) &&
  mems.all (fun m => subB (W warmRounds m) (last m))

/-- The levels are forward closed; the sink part is closed; the part of 126 keeps its level-1 successors; the
sink part's readings depend only on the memory and the gap. -/
def chkRegions : Bool :=
  forMoves (fun m q m' =>
    subB (fword (pulse q) (lvl0 m)) (lvl0 m') && subB (fword (pulse q) (lvl01 m)) (lvl01 m') &&
    subB (fword (pulse q) (last m)) (last m') && subB (fword (pulse q) (bS m)) (bS m') &&
    subB (fword (pulse q) (p1 m) &&& lv1 m') (p1 m') && readsOK (bS m) q)

/-- No path stays among the transients of a level for `len` blocks. -/
def chkZ (z : Nat → List Nat → Nat) (t : List Nat → Nat) (len : Nat) : Bool :=
  forMoves (fun m q m' => (List.range len).all (fun j => subB (fword (pulse q) (z j m) &&& t m') (z (j + 1) m'))) &&
  mems.all (fun m => z 0 m == t m && z len m == 0)

/-- A part with partner sets: the diagonal, closure under moves with one gap, the nodes that cannot stay in the
part, and equal readings among the partners that can. -/
def chkPart (P : List Nat → Nat) (C : List Nat → Nat → Nat) (tbl : List (List Nat × Nat × List Nat)) : Bool :=
  forMoves (fun m q m' =>
    checkMask (fun u => (gLook tbl m u).testBit u) 13 0 (P m) &&
    checkMask (fun u =>
      let su := fword (pulse q) (1 <<< u) &&& P m'
      let im := fword (pulse q) (gLook tbl m u) &&& P m'
      checkMask (fun t => subB im (gLook tbl m' t)) 13 0 su) 13 0 (P m) &&
    (fword (pulse q) (P m ^^^ (P m &&& C m q)) &&& P m' == 0) &&
    checkMask (fun u => readsOK (gLook tbl m u &&& C m q) q) 13 0 (C m q))

def c2 (m : List Nat) (_ : Nat) : Nat := p2 m

set_option maxRecDepth 100000 in
theorem chkWarm_ok : chkWarm = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chkRegions_ok : chkRegions = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chkZ0_ok : chkZ z0 t0 z0Len = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chkZ1_ok : chkZ z1 t1 z1Len = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chkP1_ok : chkPart p1 c1 g1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chkP2_ok : chkPart p2 c2 g2 = true := by decide +kernel

/-! ## The true path -/

/-- The gap at position `i` of the cyclic list. -/
def gapAt (qs : List Nat) (i : Nat) : Nat := qs.getD (i % qs.length) 0

/-- No three consecutive 7s and no 7, 9, 7, 9 in the cyclic sequence of gaps. -/
def Clean (qs : List Nat) : Prop := ∀ i,
  ¬ (gapAt qs i = 7 ∧ gapAt qs (i + 1) = 7 ∧ gapAt qs (i + 2) = 7) ∧
  ¬ (gapAt qs i = 7 ∧ gapAt qs (i + 1) = 9 ∧ gapAt qs (i + 2) = 7 ∧ gapAt qs (i + 3) = 9)

/-- The start of block `i`, for an eventual word with its first letter at `T`. -/
def startAt (qs : List Nat) (T i : Nat) : Nat :=
  T + i / qs.length * (blocks qs).length + (blocks (qs.take (i % qs.length))).length

theorem getD_eq {qs : List Nat} {r : Nat} (hr : r < qs.length) : qs.getD r 0 = qs[r] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

theorem blocks_take_succ {qs : List Nat} {r : Nat} (hr : r < qs.length) :
    blocks (qs.take (r + 1)) = blocks (qs.take r) ++ pulse (qs.getD r 0) := by
  unfold blocks
  rw [List.take_add_one, List.getElem?_eq_getElem hr, getD_eq hr, List.flatMap_append]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem blocks_split {qs : List Nat} {r : Nat} (hr : r < qs.length) :
    blocks qs = blocks (qs.take r) ++ (pulse (qs.getD r 0) ++ blocks (qs.drop (r + 1))) := by
  rw [getD_eq hr]
  unfold blocks
  conv => lhs; rw [← List.take_append_drop r qs, List.drop_eq_getElem_cons hr]
  rw [List.flatMap_append, List.flatMap_cons]

theorem startAt_succ {qs : List Nat} (hn : 0 < qs.length) (T i : Nat) :
    startAt qs T (i + 1) = startAt qs T i + gapAt qs i + 1 := by
  have hr : i % qs.length < qs.length := Nat.mod_lt _ hn
  have e : i + 1 = (i % qs.length + 1) + qs.length * (i / qs.length) := by
    have := Nat.div_add_mod i qs.length; omega
  have hd : (i + 1) / qs.length = (i % qs.length + 1) / qs.length + i / qs.length := by
    rw [e, Nat.add_mul_div_left _ _ hn]
  have hm : (i + 1) % qs.length = (i % qs.length + 1) % qs.length := by
    rw [e, Nat.add_mul_mod_self_left]
  have hs := blocks_take_succ hr
  unfold startAt gapAt
  rw [hd, hm]
  by_cases hc : i % qs.length + 1 < qs.length
  · rw [Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, hs, List.length_append, pulse_length, Nat.zero_add]; omega
  · have heq : i % qs.length + 1 = qs.length := by omega
    have hall : (blocks qs).length = (blocks (qs.take (i % qs.length))).length + (qs.getD (i % qs.length) 0 + 1) := by
      rw [← pulse_length, ← List.length_append, ← hs, heq, List.take_length]
    rw [heq, Nat.div_self hn, Nat.mod_self, List.take_zero, hall, Nat.add_mul, Nat.one_mul]
    simp [blocks]
    omega

theorem startAt_add {qs : List Nat} (hn : 0 < qs.length) (T i : Nat) :
    startAt qs T (i + qs.length) = startAt qs T i + (blocks qs).length := by
  unfold startAt
  rw [Nat.add_div_right i hn, Nat.add_mod_right, Nat.add_mul, Nat.one_mul]
  omega

theorem startAt_add_mul {qs : List Nat} (hn : 0 < qs.length) (T i : Nat) :
    ∀ c, startAt qs T (i + c * qs.length) = startAt qs T i + c * (blocks qs).length
  | 0 => by simp
  | c + 1 => by
    rw [show i + (c + 1) * qs.length = (i + c * qs.length) + qs.length by rw [Nat.add_mul]; omega,
      startAt_add hn, startAt_add_mul hn T i c, Nat.add_mul]
    omega

theorem gapAt_add_mul (qs : List Nat) (i : Nat) : ∀ c, gapAt qs (i + c * qs.length) = gapAt qs i
  | 0 => by simp
  | c + 1 => by
    rw [show i + (c + 1) * qs.length = (i + c * qs.length) + qs.length by rw [Nat.add_mul]; omega]
    unfold gapAt
    rw [Nat.add_mod_right]
    exact gapAt_add_mul qs i c

theorem reads_block {qs : List Nat} {T : Nat} (hn : 0 < qs.length)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false) (i : Nat) :
    Reads (startAt qs T i) (pulse (gapAt qs i)) := by
  have hb : ∀ m, Reads (T + m * (blocks qs).length) (blocks qs) := by
    intro m j hj
    rw [hT _ (by omega), show T + m * (blocks qs).length + j - T = j + m * (blocks qs).length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hr : i % qs.length < qs.length := Nat.mod_lt _ hn
  have h1 : Reads (T + i / qs.length * (blocks qs).length)
      (blocks (qs.take (i % qs.length)) ++
        (pulse (qs.getD (i % qs.length) 0) ++ blocks (qs.drop (i % qs.length + 1)))) := by
    rw [← blocks_split hr]; exact hb _
  exact reads_left (reads_right h1)

theorem step_mem {qs : List Nat} {T : Nat} (hn : 0 < qs.length)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false)
    {S : Nat} (i : Nat) (hs : S.testBit (code 13 (startAt qs T i)) = true) :
    (fword (pulse (gapAt qs i)) S).testBit (code 13 (startAt qs T (i + 1))) = true := by
  have h := fword_sound (reads_block hn hT i) hs
  rwa [pulse_length, ← Nat.add_assoc, ← startAt_succ hn] at h

theorem prefix_mem {qs : List Nat} {T : Nat} (hn : 0 < qs.length)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false)
    {S : Nat} (i o : Nat) (ho : o ≤ gapAt qs i + 1) (hs : S.testBit (code 13 (startAt qs T i)) = true) :
    (fword ((pulse (gapAt qs i)).take o) S).testBit (code 13 (startAt qs T i + o)) = true := by
  have hr := reads_block hn hT i
  rw [← List.take_append_drop o (pulse (gapAt qs i))] at hr
  have h := fword_sound (reads_left hr) hs
  rwa [List.length_take, pulse_length, Nat.min_eq_left ho] at h

theorem centre_at {qs : List Nat} {T : Nat} (hn : 0 < qs.length)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false)
    (i o : Nat) (ho : o ≤ gapAt qs i) : cell (startAt qs T i + o) 0 = decide (o = 0) := by
  have h := reads_block hn hT i o (by rw [pulse_length]; omega)
  rw [h]
  cases o with
  | zero => rfl
  | succ o => simp [pulse, List.getD_eq_getElem?_getD, show o < gapAt qs i by omega]

theorem cover {qs : List Nat} (hn : 0 < qs.length) (T k0 : Nat) :
    ∀ d, ∃ i o, o ≤ gapAt qs (k0 + i) ∧ startAt qs T k0 + d = startAt qs T (k0 + i) + o
  | 0 => ⟨0, 0, Nat.zero_le _, rfl⟩
  | d + 1 => by
    obtain ⟨i, o, ho, he⟩ := cover hn T k0 d
    by_cases h : o < gapAt qs (k0 + i)
    · exact ⟨i, o + 1, h, by omega⟩
    · refine ⟨i + 1, 0, Nat.zero_le _, ?_⟩
      rw [show k0 + (i + 1) = (k0 + i) + 1 by omega, startAt_succ hn]
      omega

/-! ## Nodes of the true path -/

/-- The strip at block `k + 3`. -/
def nodeX (qs : List Nat) (T k : Nat) : Nat := code 13 (startAt qs T (k + 3))

/-- The three gaps before block `k + 3`. -/
def memAt (qs : List Nat) (k : Nat) : List Nat := [gapAt qs k, gapAt qs (k + 1), gapAt qs (k + 2)]

/-- The gap of block `k + 3`. -/
def gapQ (qs : List Nat) (k : Nat) : Nat := gapAt qs (k + 3)

theorem memAt_next (qs : List Nat) (k : Nat) : next (memAt qs k) (gapQ qs k) = memAt qs (k + 1) := by
  simp [next, memAt, gapQ]

theorem gap79 {qs : List Nat} (hn : 0 < qs.length) (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) (i : Nat) :
    gapAt qs i = 7 ∨ gapAt qs i = 9 := by
  unfold gapAt
  have hr : i % qs.length < qs.length := Nat.mod_lt _ hn
  rw [getD_eq hr]
  exact h79 _ (List.getElem_mem hr)

theorem memAt_ok {qs : List Nat} (hn : 0 < qs.length) (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) (hcl : Clean qs)
    (k : Nat) : memAt qs k ∈ mems ∧ allowed (memAt qs k) (gapQ qs k) = true ∧
      (gapQ qs k = 7 ∨ gapQ qs k = 9) := by
  have c0 := hcl k
  have c1 := hcl (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega] at c1
  unfold memAt gapQ
  rcases gap79 hn h79 k with e0 | e0 <;> rcases gap79 hn h79 (k + 1) with e1 | e1 <;>
    rcases gap79 hn h79 (k + 2) with e2 | e2 <;> rcases gap79 hn h79 (k + 3) with e3 | e3 <;>
    simp only [e0, e1, e2, e3] at c0 c1 ⊢ <;> simp_all (config := { decide := true })

theorem stepX {qs : List Nat} {T : Nat} (hn : 0 < qs.length)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false)
    {S : Nat} (k : Nat) (hs : S.testBit (nodeX qs T k) = true) :
    (fword (pulse (gapQ qs k)) S).testBit (nodeX qs T (k + 1)) = true := by
  have h := step_mem hn hT (k + 3) hs
  rwa [show k + 3 + 1 = k + 1 + 3 by omega] at h

/-! ## Reading the certificate along the path -/

theorem regions_spec {m : List Nat} {q : Nat} (hm : m ∈ mems) (hq : q = 7 ∨ q = 9) (ha : allowed m q = true) :
    Sub (fword (pulse q) (lvl0 m)) (lvl0 (next m q)) ∧ Sub (fword (pulse q) (lvl01 m)) (lvl01 (next m q)) ∧
    Sub (fword (pulse q) (last m)) (last (next m q)) ∧ Sub (fword (pulse q) (bS m)) (bS (next m q)) ∧
    Sub (fword (pulse q) (p1 m) &&& lv1 (next m q)) (p1 (next m q)) ∧ readsOK (bS m) q = true := by
  have h := forMoves_spec chkRegions_ok hm hq ha
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨fun _ => subB_sound h1, fun _ => subB_sound h2, fun _ => subB_sound h3, fun _ => subB_sound h4,
    fun _ => subB_sound h5, h6⟩

theorem zspec {z : Nat → List Nat → Nat} {t : List Nat → Nat} {len : Nat} (h : chkZ z t len = true) :
    (∀ m, m ∈ mems → z 0 m = t m ∧ z len m = 0) ∧
    ∀ m q, m ∈ mems → (q = 7 ∨ q = 9) → allowed m q = true → ∀ j, j < len →
      Sub (fword (pulse q) (z j m) &&& t (next m q)) (z (j + 1) (next m q)) := by
  unfold chkZ at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun m hm => ?_, fun m q hm hq ha j hj => ?_⟩
  · have := List.all_eq_true.mp h.2 m hm
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this
  · have h1 := forMoves_spec h.1 hm hq ha
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    exact fun _ => subB_sound h2

/-- Closure of a family of sets along the path. -/
theorem along {qs : List Nat} {T : Nat} (hn : 0 < qs.length) (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) (hcl : Clean qs)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false)
    {A : List Nat → Nat}
    (hA : ∀ m q, m ∈ mems → (q = 7 ∨ q = 9) → allowed m q = true →
      Sub (fword (pulse q) (A m)) (A (next m q)))
    (k : Nat) (h : (A (memAt qs k)).testBit (nodeX qs T k) = true) :
    (A (memAt qs (k + 1))).testBit (nodeX qs T (k + 1)) = true := by
  obtain ⟨hm, ha, hq⟩ := memAt_ok hn h79 hcl k
  rw [← memAt_next]
  exact hA _ _ hm hq ha _ (stepX hn hT k h)

/-! ## From two related paths to a periodic masked column -/

theorem blocks_length_pos {qs : List Nat} (hne : qs ≠ []) : 0 < (blocks qs).length := by
  cases qs with
  | nil => exact (hne rfl).elim
  | cons q rest => simp [blocks, pulse]

theorem periodic_of_pairs {qs : List Nat} {T : Nat} (hn : 0 < qs.length) (hL : 0 < (blocks qs).length)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false)
    (a c : Nat) (hc : 0 < c) (S : Nat → Nat)
    (hX : ∀ l, (S l).testBit (nodeX qs T (a + l)) = true)
    (hY : ∀ l, (S l).testBit (nodeX qs T (a + c * qs.length + l)) = true)
    (hR : ∀ l, readsOK (S l) (gapQ qs (a + l)) = true) :
    EventuallyPeriodic (fun t => orCol 0 t) := by
  refine ⟨startAt qs T (a + 3), c * (blocks qs).length, Nat.mul_pos hc hL, fun t ht => ?_⟩
  obtain ⟨i, o, ho, he⟩ := cover hn T (a + 3) (t - startAt qs T (a + 3))
  have ht' : t = startAt qs T (a + 3 + i) + o := by omega
  have hshift : t + c * (blocks qs).length = startAt qs T (a + c * qs.length + i + 3) + o := by
    rw [show a + c * qs.length + i + 3 = (a + 3 + i) + c * qs.length by omega, startAt_add_mul hn]
    omega
  have hgap : gapAt qs (a + c * qs.length + i + 3) = gapAt qs (a + 3 + i) := by
    rw [show a + c * qs.length + i + 3 = (a + 3 + i) + c * qs.length by omega, gapAt_add_mul]
  have ho' : o ≤ gapAt qs (a + c * qs.length + i + 3) := by rw [hgap]; exact ho
  show (cell (t + c * (blocks qs).length) 0 || cell (t + c * (blocks qs).length) (0 + 1)) =
    (cell t 0 || cell t (0 + 1))
  rw [hshift, ht', centre_at hn hT _ _ ho, centre_at hn hT _ _ ho']
  rcases Nat.eq_zero_or_pos o with rfl | hpos
  · rfl
  · have hz : decide (o = 0) = false := by simp; omega
    rw [hz, Bool.false_or, Bool.false_or, show (0 : Int) + 1 = 1 by rfl, ← code_bit0, ← code_bit0]
    have hq : gapQ qs (a + i) = gapAt qs (a + 3 + i) := by unfold gapQ; congr 1; omega
    have hconst := readsOK_sound (hR i) hpos (by rw [hq]; exact ho)
    rw [hq] at hconst
    have m1 := prefix_mem hn hT (S := S i) (a + 3 + i) o (by omega)
      (by have := hX i; unfold nodeX at this; rwa [show a + i + 3 = a + 3 + i by omega] at this)
    have m2 := prefix_mem hn hT (S := S i) (a + c * qs.length + i + 3) o (by omega)
      (by have := hY i; unfold nodeX at this; exact this)
    rw [hgap] at m2
    exact const0_sound hconst (code_lt _) (code_lt _) m2 m1

/-! ## Pigeonhole -/

/-- Pigeonhole, as the kit's private `Rule30EveryKInverse.collision`. -/
theorem collision (N : Nat) (a : Nat → Nat) (h : ∀ t, a t < N) :
    ∃ i j, i < j ∧ j ≤ N ∧ a i = a j := by
  apply Classical.byContradiction
  intro hn
  have nd := Rule30Jen.nodup_map_of_inj a (List.nodup_range (n := N + 1)) (by
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact (hn ⟨i, j, lt, by omega, e⟩).elim
    · exact eq
    · exact (hn ⟨j, i, gt, by omega, e.symm⟩).elim)
  have size := Rule30Jen.length_le_of_subset (l₂ := List.range N) nd (by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h t))
  simp at size
  omega

/-! ## The three kinds of part -/

theorem memAt_add_mul (qs : List Nat) (k c : Nat) : memAt qs (k + c * qs.length) = memAt qs k := by
  unfold memAt
  rw [show k + c * qs.length + 1 = (k + 1) + c * qs.length by omega,
    show k + c * qs.length + 2 = (k + 2) + c * qs.length by omega, gapAt_add_mul, gapAt_add_mul, gapAt_add_mul]

theorem gapQ_add_mul (qs : List Nat) (k c : Nat) : gapQ qs (k + c * qs.length) = gapQ qs k := by
  unfold gapQ
  rw [show k + c * qs.length + 3 = (k + 3) + c * qs.length by omega, gapAt_add_mul]

theorem sink_periodic {qs : List Nat} {T : Nat} (hn : 0 < qs.length) (hL : 0 < (blocks qs).length)
    (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) (hcl : Clean qs)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false)
    {k3 : Nat} (hin : ∀ k, k3 ≤ k → (bS (memAt qs k)).testBit (nodeX qs T k) = true) :
    EventuallyPeriodic (fun t => orCol 0 t) := by
  apply periodic_of_pairs hn hL hT k3 1 (by decide) (fun l => bS (memAt qs (k3 + l)))
  · intro l; exact hin _ (by omega)
  · intro l
    have h := hin (k3 + 1 * qs.length + l) (by omega)
    have e : memAt qs (k3 + 1 * qs.length + l) = memAt qs (k3 + l) := by
      rw [show k3 + 1 * qs.length + l = (k3 + l) + 1 * qs.length by omega, memAt_add_mul]
    rwa [e] at h
  · intro l
    obtain ⟨hm, ha, hq⟩ := memAt_ok hn h79 hcl (k3 + l)
    exact (regions_spec hm hq ha).2.2.2.2.2

theorem part_periodic {qs : List Nat} {T : Nat} (hn : 0 < qs.length) (hL : 0 < (blocks qs).length)
    (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) (hcl : Clean qs)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false)
    {P : List Nat → Nat} {C : List Nat → Nat → Nat} {tbl : List (List Nat × Nat × List Nat)}
    (hchk : chkPart P C tbl = true)
    {k3 : Nat} (hin : ∀ k, k3 ≤ k → (P (memAt qs k)).testBit (nodeX qs T k) = true) :
    EventuallyPeriodic (fun t => orCol 0 t) := by
  -- the four checks at the moves of the path
  have spec : ∀ k,
      (∀ u, u < 2 ^ 13 → (P (memAt qs k)).testBit u = true → (gLook tbl (memAt qs k) u).testBit u = true) ∧
      (∀ u, u < 2 ^ 13 → (P (memAt qs k)).testBit u = true → ∀ t, t < 2 ^ 13 →
        (fword (pulse (gapQ qs k)) (1 <<< u) &&& P (next (memAt qs k) (gapQ qs k))).testBit t = true →
        subB (fword (pulse (gapQ qs k)) (gLook tbl (memAt qs k) u) &&& P (next (memAt qs k) (gapQ qs k)))
          (gLook tbl (next (memAt qs k) (gapQ qs k)) t) = true) ∧
      (fword (pulse (gapQ qs k)) (P (memAt qs k) ^^^ (P (memAt qs k) &&& C (memAt qs k) (gapQ qs k))) &&&
        P (next (memAt qs k) (gapQ qs k)) = 0) ∧
      (∀ u, u < 2 ^ 13 → (C (memAt qs k) (gapQ qs k)).testBit u = true →
        readsOK (gLook tbl (memAt qs k) u &&& C (memAt qs k) (gapQ qs k)) (gapQ qs k) = true) := by
    intro k
    obtain ⟨hm, ha, hq⟩ := memAt_ok hn h79 hcl k
    have h := forMoves_spec hchk hm hq ha
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨fun u hu hp => ?_, fun u hu hp t ht hs => ?_, h3, fun u hu hc => ?_⟩
    · simpa using checkMask_spec _ 13 0 _ h1 u hu hp
    · have := checkMask_spec _ 13 0 _ h2 u hu hp
      simp only [Nat.zero_add] at this
      simpa using checkMask_spec _ 13 0 _ this t ht hs
    · simpa using checkMask_spec _ 13 0 _ h4 u hu hc
  -- every node of the path from k3 on can stay in the part, so it lies in C
  have inC : ∀ k, k3 ≤ k → (C (memAt qs k) (gapQ qs k)).testBit (nodeX qs T k) = true := by
    intro k hk
    apply Classical.byContradiction
    intro hc
    have hc' : (C (memAt qs k) (gapQ qs k)).testBit (nodeX qs T k) = false := by simpa using hc
    have hx : (P (memAt qs k) ^^^ (P (memAt qs k) &&& C (memAt qs k) (gapQ qs k))).testBit
        (nodeX qs T k) = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hin k hk, hc']; rfl
    have h1 := stepX hn hT k hx
    have h2 := hin (k + 1) (by omega)
    rw [← memAt_next] at h2
    have h3 : (fword (pulse (gapQ qs k)) (P (memAt qs k) ^^^ (P (memAt qs k) &&& C (memAt qs k) (gapQ qs k))) &&&
        P (next (memAt qs k) (gapQ qs k))).testBit (nodeX qs T (k + 1)) = true := by
      rw [Nat.testBit_and, h1, h2]; rfl
    rw [(spec k).2.2.1, Nat.zero_testBit] at h3
    exact absurd h3 (by decide)
  -- pigeonhole at period boundaries
  obtain ⟨i, j, hij, -, he⟩ := collision (2 ^ 13) (fun j => nodeX qs T (k3 + j * qs.length)) (fun _ => code_lt _)
  have hb : ∀ l, k3 + i * qs.length + (j - i) * qs.length + l =
      (k3 + i * qs.length + l) + (j - i) * qs.length := fun l => by omega
  have hmem : ∀ l, memAt qs (k3 + i * qs.length + (j - i) * qs.length + l) = memAt qs (k3 + i * qs.length + l) :=
    fun l => by rw [hb, memAt_add_mul]
  have hgq : ∀ l, gapQ qs (k3 + i * qs.length + (j - i) * qs.length + l) = gapQ qs (k3 + i * qs.length + l) :=
    fun l => by rw [hb, gapQ_add_mul]
  have hab : k3 + i * qs.length + (j - i) * qs.length = k3 + j * qs.length := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
  -- the two paths stay partners
  have pair : ∀ l, (gLook tbl (memAt qs (k3 + i * qs.length + l)) (nodeX qs T (k3 + i * qs.length + l))).testBit
      (nodeX qs T (k3 + i * qs.length + (j - i) * qs.length + l)) = true := by
    intro l
    induction l with
    | zero =>
      rw [Nat.add_zero, Nat.add_zero, hab, ← he]
      exact (spec _).1 _ (code_lt _) (hin _ (by omega))
    | succ l ih =>
      have sp := spec (k3 + i * qs.length + l)
      have ht1 := stepX hn hT (S := 1 <<< nodeX qs T (k3 + i * qs.length + l)) (k3 + i * qs.length + l)
        (testBit_single _)
      have ht2 := hin (k3 + i * qs.length + l + 1) (by omega)
      rw [← memAt_next] at ht2
      have hsucc : (fword (pulse (gapQ qs (k3 + i * qs.length + l))) (1 <<< nodeX qs T (k3 + i * qs.length + l)) &&&
          P (next (memAt qs (k3 + i * qs.length + l)) (gapQ qs (k3 + i * qs.length + l)))).testBit
            (nodeX qs T (k3 + i * qs.length + l + 1)) = true := by
        rw [Nat.testBit_and, ht1, ht2]; rfl
      have hcl' := sp.2.1 _ (code_lt _) (hin _ (by omega)) _ (code_lt _) hsucc
      have hy1 := stepX hn hT (k3 + i * qs.length + (j - i) * qs.length + l) ih
      rw [hgq] at hy1
      have hy2 := hin (k3 + i * qs.length + (j - i) * qs.length + l + 1) (by omega)
      rw [show k3 + i * qs.length + (j - i) * qs.length + l + 1 =
          k3 + i * qs.length + (j - i) * qs.length + (l + 1) by omega, hmem,
        show k3 + i * qs.length + (l + 1) = k3 + i * qs.length + l + 1 by omega, ← memAt_next] at hy2
      rw [show k3 + i * qs.length + (j - i) * qs.length + l + 1 =
          k3 + i * qs.length + (j - i) * qs.length + (l + 1) by omega] at hy1
      have hy : (fword (pulse (gapQ qs (k3 + i * qs.length + l)))
          (gLook tbl (memAt qs (k3 + i * qs.length + l)) (nodeX qs T (k3 + i * qs.length + l))) &&&
          P (next (memAt qs (k3 + i * qs.length + l)) (gapQ qs (k3 + i * qs.length + l)))).testBit
            (nodeX qs T (k3 + i * qs.length + (j - i) * qs.length + (l + 1))) = true := by
        rw [Nat.testBit_and, hy1, hy2]; rfl
      have := subB_sound hcl' hy
      rwa [memAt_next, show k3 + i * qs.length + l + 1 = k3 + i * qs.length + (l + 1) by omega] at this
  apply periodic_of_pairs hn hL hT (k3 + i * qs.length) (j - i) (by omega)
    (fun l => gLook tbl (memAt qs (k3 + i * qs.length + l)) (nodeX qs T (k3 + i * qs.length + l)) &&&
      C (memAt qs (k3 + i * qs.length + l)) (gapQ qs (k3 + i * qs.length + l)))
  · intro l
    have hd := (spec (k3 + i * qs.length + l)).1 (nodeX qs T (k3 + i * qs.length + l)) (code_lt _)
      (hin (k3 + i * qs.length + l) (by omega))
    rw [Nat.testBit_and, hd, inC (k3 + i * qs.length + l) (by omega)]; rfl
  · intro l
    have hc := inC (k3 + i * qs.length + (j - i) * qs.length + l) (by omega)
    rw [hmem, hgq] at hc
    rw [Nat.testBit_and, pair l, hc]; rfl
  · intro l
    exact (spec (k3 + i * qs.length + l)).2.2.2 (nodeX qs T (k3 + i * qs.length + l)) (code_lt _)
      (inC (k3 + i * qs.length + l) (by omega))

/-! ## Transients do not last -/

theorem eventually_in {inP inT : Nat → Prop} {Z : Nat → Nat → Prop} {k1 L : Nat}
    (hPT : ∀ k, k1 ≤ k → inP k ∨ inT k) (hP : ∀ k, k1 ≤ k → inP k → inP (k + 1))
    (hZ0 : ∀ k, inT k → Z 0 k) (hZ : ∀ k j, k1 ≤ k → j < L → Z j k → inT (k + 1) → Z (j + 1) (k + 1))
    (hZL : ∀ k, ¬ Z L k) : ∀ k, k1 + L ≤ k → inP k := by
  intro k hk
  apply Classical.byContradiction
  intro hnot
  have hnp : ∀ j, j ≤ L → ¬ inP (k - L + j) := by
    intro j hj hp
    have up : ∀ e, inP (k - L + j + e) := by
      intro e
      induction e with
      | zero => exact hp
      | succ e ih => exact hP (k - L + j + e) (by omega) ih
    have := up (L - j)
    rw [show k - L + j + (L - j) = k by omega] at this
    exact hnot this
  have hzj : ∀ j, j ≤ L → Z j (k - L + j) := by
    intro j hj
    induction j with
    | zero => exact hZ0 _ ((hPT _ (by omega)).resolve_left (hnp 0 (by omega)))
    | succ j ih =>
      have hT' : inT (k - L + j + 1) := by
        have := (hPT (k - L + (j + 1)) (by omega)).resolve_left (hnp (j + 1) hj)
        rwa [show k - L + (j + 1) = k - L + j + 1 by omega] at this
      have := hZ (k - L + j) j (by omega) (by omega) (ih (by omega)) hT'
      rwa [show k - L + j + 1 = k - L + (j + 1) by omega] at this
  have := hzj L (Nat.le_refl _)
  rw [show k - L + L = k by omega] at this
  exact hZL _ this

/-! ## Levels -/

def lev (qs : List Nat) (T k : Nat) : Nat :=
  if (lvl0 (memAt qs k)).testBit (nodeX qs T k) = true then 0
  else if (lvl01 (memAt qs k)).testBit (nodeX qs T k) = true then 1 else 2

theorem lev_mono {qs : List Nat} {T : Nat} (hn : 0 < qs.length) (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) (hcl : Clean qs)
    (hT : ∀ t, T ≤ t → cell t 0 = (blocks qs).getD ((t - T) % (blocks qs).length) false) (k : Nat) :
    lev qs T (k + 1) ≤ lev qs T k := by
  have c0 := along hn h79 hcl hT (A := lvl0) (fun m q hm hq ha => (regions_spec hm hq ha).1) k
  have c1 := along hn h79 hcl hT (A := lvl01) (fun m q hm hq ha => (regions_spec hm hq ha).2.1) k
  unfold lev
  by_cases h0 : (lvl0 (memAt qs k)).testBit (nodeX qs T k) = true
  · simp only [c0 h0, ↓reduceIte]; exact Nat.zero_le _
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (lvl01 (memAt qs k)).testBit (nodeX qs T k) = true
    · simp only [h1, c1 h1, ↓reduceIte]
      split <;> omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      split
      · omega
      · split <;> omega

/-! ## The theorem -/

/-- **No cyclic mixture of 7-gaps and 9-gaps with no 7,7,7 and no 7,9,7,9 is an eventual centre clock.** -/
theorem excludes_language (qs : List Nat) (hne : qs ≠ []) (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) (hcl : Clean qs) :
    ¬ EventuallyWord (blocks qs) := by
  intro hw
  have hn : 0 < qs.length := List.length_pos_iff.mpr hne
  have hL := blocks_length_pos hne
  have hbne : blocks qs ≠ [] := fun h => by rw [h] at hL; exact absurd hL (by decide)
  have hper := eventuallyPeriodic_of_word hbne hw
  apply orCol_not_eventuallyPeriodic 0 hper
  obtain ⟨T, hT⟩ := hw
  -- warm-up into the lasting nodes
  have hchk := chkWarm_ok
  unfold chkWarm at hchk
  simp only [Bool.and_eq_true] at hchk
  have hwarm : ∀ i, i ≤ warmRounds → (W i (memAt qs (2 * i))).testBit (nodeX qs T (2 * i)) = true := by
    intro i hi
    induction i with
    | zero =>
      unfold W
      simp only [↓reduceIte]; rw [testBit_fullSet]; exact decide_eq_true (code_lt _)
    | succ i ih =>
      have hw := ih (by omega)
      obtain ⟨hm, ha, hq⟩ := memAt_ok hn h79 hcl (2 * i)
      obtain ⟨_, ha1, hq1⟩ := memAt_ok hn h79 hcl (2 * i + 1)
      have s1 := stepX hn hT (2 * i) hw
      have s2 := stepX hn hT (2 * i + 1) s1
      rw [← fword_append] at s2
      have h1 := List.all_eq_true.mp hchk.1 i (List.mem_range.mpr (by omega))
      have h2 := forMoves_spec h1 hm hq ha
      rw [memAt_next] at h2
      have h3 := List.all_eq_true.mp h2 (gapQ qs (2 * i + 1)) (by rcases hq1 with h | h <;> simp [h])
      simp only [ha1, Bool.not_true, Bool.false_or] at h3
      have := subB_sound h3 s2
      rwa [memAt_next, show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at this
  have hlast0 : (last (memAt qs (2 * warmRounds))).testBit (nodeX qs T (2 * warmRounds)) = true := by
    have := List.all_eq_true.mp hchk.2 _ (memAt_ok hn h79 hcl (2 * warmRounds)).1
    exact subB_sound this (hwarm _ (Nat.le_refl _))
  have hlast : ∀ k, 2 * warmRounds ≤ k → (last (memAt qs k)).testBit (nodeX qs T k) = true := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = 2 * warmRounds + d := ⟨k - 2 * warmRounds, by omega⟩
    clear hk
    induction d with
    | zero => exact hlast0
    | succ d ih =>
      exact along hn h79 hcl hT (A := last) (fun m q hm hq ha => (regions_spec hm hq ha).2.2.1) _ ih
  -- the level is eventually constant
  obtain ⟨k1, -, hk1⟩ := antitone_eventually_const (lev qs T) 0 (fun t _ => lev_mono hn h79 hcl hT t)
  have hle : lev qs T k1 ≤ 2 := by
    unfold lev; split
    · omega
    · split <;> omega
  rcases (show lev qs T k1 = 0 ∨ lev qs T k1 = 1 ∨ lev qs T k1 = 2 by omega) with h0 | h1 | h2
  · -- level 0: the sink part, after its transients
    have in0 : ∀ k, k1 ≤ k → (lvl0 (memAt qs k)).testBit (nodeX qs T k) = true := by
      intro k hk
      have := hk1 k hk
      rw [h0] at this
      unfold lev at this
      split at this
      · assumption
      · split at this <;> omega
    obtain ⟨hz0, hzs⟩ := zspec chkZ0_ok
    apply sink_periodic hn hL h79 hcl hT (k3 := k1 + z0Len)
    refine eventually_in (inP := fun k => (bS (memAt qs k)).testBit (nodeX qs T k) = true)
      (inT := fun k => (t0 (memAt qs k)).testBit (nodeX qs T k) = true)
      (Z := fun j k => (z0 j (memAt qs k)).testBit (nodeX qs T k) = true) (k1 := k1) (L := z0Len) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have := in0 k hk
      unfold lvl0 at this
      rw [Nat.testBit_or] at this
      exact Bool.or_eq_true_iff.mp this
    · intro k _ h
      exact along hn h79 hcl hT (A := bS) (fun m q hm hq ha => (regions_spec hm hq ha).2.2.2.1) k h
    · intro k h
      show (z0 0 (memAt qs k)).testBit _ = true
      rw [(hz0 _ (memAt_ok hn h79 hcl k).1).1]; exact h
    · intro k j _ hj hz ht
      obtain ⟨hm, ha, hq⟩ := memAt_ok hn h79 hcl k
      have s := stepX hn hT k hz
      show (z0 (j + 1) (memAt qs (k + 1))).testBit _ = true
      change (t0 (memAt qs (k + 1))).testBit _ = true at ht
      rw [← memAt_next] at ht ⊢
      have hand : (fword (pulse (gapQ qs k)) (z0 j (memAt qs k)) &&& t0 (next (memAt qs k) (gapQ qs k))).testBit
          (nodeX qs T (k + 1)) = true := by rw [Nat.testBit_and, s, ht]; rfl
      exact hzs _ _ hm hq ha j hj _ hand
    · intro k h
      change (z0 z0Len (memAt qs k)).testBit _ = true at h
      rw [(hz0 _ (memAt_ok hn h79 hcl k).1).2, Nat.zero_testBit] at h
      exact absurd h (by decide)
  · -- level 1: the part of 126, after its transients
    have in1 : ∀ k, k1 ≤ k → (lv1 (memAt qs k)).testBit (nodeX qs T k) = true := by
      intro k hk
      have := hk1 k hk
      rw [h1] at this
      unfold lev at this
      split at this
      · omega
      · rename_i hn0
        split at this
        · rename_i h01
          unfold lvl01 at h01
          rw [Nat.testBit_or] at h01
          rcases Bool.or_eq_true_iff.mp h01 with h | h
          · exact absurd h hn0
          · exact h
        · omega
    obtain ⟨hz0, hzs⟩ := zspec chkZ1_ok
    apply part_periodic hn hL h79 hcl hT chkP1_ok (k3 := k1 + z1Len)
    refine eventually_in (inP := fun k => (p1 (memAt qs k)).testBit (nodeX qs T k) = true)
      (inT := fun k => (t1 (memAt qs k)).testBit (nodeX qs T k) = true)
      (Z := fun j k => (z1 j (memAt qs k)).testBit (nodeX qs T k) = true) (k1 := k1) (L := z1Len) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have := in1 k hk
      unfold lv1 at this
      rw [Nat.testBit_or] at this
      exact Bool.or_eq_true_iff.mp this
    · intro k hk h
      obtain ⟨hm, ha, hq⟩ := memAt_ok hn h79 hcl k
      have s := stepX hn hT k h
      have hl := in1 (k + 1) (by omega)
      rw [← memAt_next] at hl ⊢
      have hand : (fword (pulse (gapQ qs k)) (p1 (memAt qs k)) &&& lv1 (next (memAt qs k) (gapQ qs k))).testBit
          (nodeX qs T (k + 1)) = true := by rw [Nat.testBit_and, s, hl]; rfl
      exact (regions_spec hm hq ha).2.2.2.2.1 _ hand
    · intro k h
      show (z1 0 (memAt qs k)).testBit _ = true
      rw [(hz0 _ (memAt_ok hn h79 hcl k).1).1]; exact h
    · intro k j _ hj hz ht
      obtain ⟨hm, ha, hq⟩ := memAt_ok hn h79 hcl k
      have s := stepX hn hT k hz
      show (z1 (j + 1) (memAt qs (k + 1))).testBit _ = true
      change (t1 (memAt qs (k + 1))).testBit _ = true at ht
      rw [← memAt_next] at ht ⊢
      have hand : (fword (pulse (gapQ qs k)) (z1 j (memAt qs k)) &&& t1 (next (memAt qs k) (gapQ qs k))).testBit
          (nodeX qs T (k + 1)) = true := by rw [Nat.testBit_and, s, ht]; rfl
      exact hzs _ _ hm hq ha j hj _ hand
    · intro k h
      change (z1 z1Len (memAt qs k)).testBit _ = true at h
      rw [(hz0 _ (memAt_ok hn h79 hcl k).1).2, Nat.zero_testBit] at h
      exact absurd h (by decide)
  · -- level 2: the part of 29
    apply part_periodic hn hL h79 hcl hT chkP2_ok (k3 := k1 + 2 * warmRounds)
    intro k hk
    have hl := hlast k (by omega)
    have := hk1 k (by omega)
    rw [h2] at this
    unfold lev at this
    split at this
    · omega
    · split at this
      · omega
      · rename_i _ h01
        unfold last at hl
        rw [Nat.testBit_or] at hl
        rcases Bool.or_eq_true_iff.mp hl with h | h
        · exact absurd h h01
        · exact h

/-! ## A decidable form, and two clocks no earlier result reaches -/

/-- `Clean`, checked on the windows that start in one period. -/
def cleanB (qs : List Nat) : Bool := (List.range qs.length).all (fun i =>
  !(gapAt qs i == 7 && gapAt qs (i + 1) == 7 && gapAt qs (i + 2) == 7) &&
  !(gapAt qs i == 7 && gapAt qs (i + 1) == 9 && gapAt qs (i + 2) == 7 && gapAt qs (i + 3) == 9))

theorem clean_of_cleanB {qs : List Nat} (hn : 0 < qs.length) (h : cleanB qs = true) : Clean qs := by
  intro i
  have e : ∀ d, gapAt qs (i + d) = gapAt qs (i % qs.length + d) := fun d => by
    unfold gapAt; rw [Nat.mod_add_mod]
  have h1 := List.all_eq_true.mp h (i % qs.length) (List.mem_range.mpr (Nat.mod_lt _ hn))
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h1
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp only [Nat.add_zero] at e0
  rw [e0, e1, e2, e3]
  constructor
  · rintro ⟨a, b, c⟩
    rcases h1.1 with (⟨x | x⟩ | x) <;> simp_all
  · rintro ⟨a, b, c, d⟩
    rcases h1.2 with ((x | x) | x) | x <;> simp_all

/-- The 26-tick clock `1 0^7 1 0^7 1 0^9`. -/
theorem clock_779 : ¬ EventuallyWord (blocks [7, 7, 9]) :=
  excludes_language _ (by simp) (by decide) (clean_of_cleanB (by decide) (by decide))

/-- The 36-tick clock `1 0^7 1 0^7 1 0^9 1 0^9`. -/
theorem clock_7799 : ¬ EventuallyWord (blocks [7, 7, 9, 9]) :=
  excludes_language _ (by simp) (by decide) (clean_of_cleanB (by decide) (by decide))

/-! ## Exact `Clean` Decidability, Shift/Repetition Invariance, and $7 \times 7$ Trace Recurrence -/

/-- **Exact finite-window decidability of `Clean`:** checking the `qs.length` cyclic windows
in one period is both necessary and sufficient for all-time `Clean`. -/
theorem cleanB_eq_true_iff {qs : List Nat} (hn : 0 < qs.length) :
    cleanB qs = true ↔ Clean qs := by
  constructor
  · intro h i
    have e : ∀ d, gapAt qs (i + d) = gapAt qs (i % qs.length + d) := fun d => by
      unfold gapAt; rw [Nat.mod_add_mod]
    have h1 := List.all_eq_true.mp h (i % qs.length) (List.mem_range.mpr (Nat.mod_lt _ hn))
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h1
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2, e3]
    constructor
    · rintro ⟨a, b, c⟩; rcases h1.1 with (x | x) | x <;> simp_all
    · rintro ⟨a, b, c, d⟩; rcases h1.2 with ((x | x) | x) | x <;> simp_all
  · intro hcl
    unfold cleanB
    apply List.all_eq_true.mpr
    intro i _
    obtain ⟨h3, h4⟩ := hcl i
    cases e1 : (gapAt qs i == 7) <;> cases e2 : (gapAt qs (i + 1) == 7) <;>
      cases e3 : (gapAt qs (i + 2) == 7) <;>
      cases e4 : (gapAt qs (i + 1) == 9) <;> cases e5 : (gapAt qs (i + 3) == 9) <;>
      simp_all [beq_iff_eq]

private theorem getD_append_mod (qs : List Nat) (hn : 0 < qs.length) :
    ∀ (k r : Nat), r < k * qs.length →
      ((List.replicate k qs).flatten).getD r 0 = qs.getD (r % qs.length) 0
  | 0, _, hr => by simp at hr
  | k + 1, r, hr => by
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : r < qs.length
    · rw [Nat.mod_eq_of_lt hlt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · have hge : qs.length ≤ r := by omega
      have hsub : r - qs.length < k * qs.length := by rw [Nat.add_mul, Nat.one_mul] at hr; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
      have ih := getD_append_mod qs hn k (r - qs.length) hsub
      simp only [List.getD_eq_getElem?_getD] at ih
      rw [ih, Nat.mod_eq_sub_mod hge]

private theorem flatten_replicate_length (qs : List Nat) :
    ∀ k, ((List.replicate k qs).flatten).length = k * qs.length
  | 0 => by simp
  | k + 1 => by
    simp only [List.replicate_succ, List.flatten_cons, List.length_append,
      flatten_replicate_length qs k, Nat.add_mul, Nat.one_mul]
    omega

/-- **Repetition invariance of `Clean`:** `k`-fold period repetition preserves `Clean` iff `Clean qs`. -/
theorem clean_replicate_iff (qs : List Nat) {k : Nat} (hk : 0 < k) :
    Clean ((List.replicate k qs).flatten) ↔ Clean qs := by
  cases qs with
  | nil =>
    clear hk
    have hempty : (List.replicate k ([] : List Nat)).flatten = [] := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl
    rw [hempty]
  | cons q rest =>
    have hn : 0 < (q :: rest).length := by simp
    have hlen := flatten_replicate_length (q :: rest) k
    have hkpos : 0 < k * (q :: rest).length := Nat.mul_pos hk hn
    have hgap : ∀ i, gapAt ((List.replicate k (q :: rest)).flatten) i = gapAt (q :: rest) i := by
      intro i
      unfold gapAt
      rw [hlen, getD_append_mod (q :: rest) hn k _ (Nat.mod_lt _ hkpos),
          Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)]
    simp only [Clean, hgap]

def rot1 (qs : List Nat) : List Nat := qs.drop 1 ++ qs.take 1

private theorem gapAt_rot1 (qs : List Nat) (i : Nat) :
    gapAt (rot1 qs) i = if qs.length = 0 then 0 else gapAt qs (i + 1) := by
  cases qs with
  | nil => simp [rot1, gapAt]
  | cons a tl =>
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, rot1, List.drop_succ_cons,
      List.drop_zero, List.take_succ_cons, List.take_zero]
    unfold gapAt
    have hlen : (tl ++ [a]).length = tl.length + 1 := by simp
    rw [hlen, List.length_cons]
    have he : (i + 1) % (tl.length + 1) = (i % (tl.length + 1) + 1) % (tl.length + 1) := by
      conv => lhs; rw [← Nat.div_add_mod i (tl.length + 1)]
      rw [show (tl.length + 1) * (i / (tl.length + 1)) + i % (tl.length + 1) + 1 =
          (i % (tl.length + 1) + 1) + (tl.length + 1) * (i / (tl.length + 1)) by omega,
          Nat.add_mul_mod_self_left]
    rw [he]
    by_cases hlt : i % (tl.length + 1) < tl.length
    · have hlt1 : i % (tl.length + 1) + 1 < tl.length + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    · have hr : i % (tl.length + 1) < tl.length + 1 := Nat.mod_lt _ (by omega)
      have heq : i % (tl.length + 1) = tl.length := by omega
      rw [heq, Nat.mod_self]
      simp [List.getD_eq_getElem?_getD]

/-- **Cyclic rotation invariance of `Clean`.** -/
theorem clean_rot1_iff (qs : List Nat) : Clean (rot1 qs) ↔ Clean qs := by
  cases qs with
  | nil => simp [rot1]
  | cons a tl =>
    have hnz : (a :: tl).length ≠ 0 := by simp
    constructor
    · intro h i
      have hshift : ∀ d, gapAt (a :: tl) (i + d) = gapAt (rot1 (a :: tl)) (i + tl.length + d) := by
        intro d
        rw [gapAt_rot1, ite_eq_right hnz]
        unfold gapAt
        have hm : (i + tl.length + d + 1) % (a :: tl).length = (i + d) % (a :: tl).length := by
          simp only [List.length_cons]
          rw [show i + tl.length + d + 1 = (i + d) + (tl.length + 1) by omega, Nat.add_mod_right]
        rw [hm]
      have s0 := hshift 0; simp only [Nat.add_zero] at s0
      rw [s0, hshift 1, hshift 2, hshift 3]
      simpa [Nat.add_assoc] using h (i + tl.length)
    · intro h i
      have hstep : ∀ d, gapAt (rot1 (a :: tl)) (i + d) = gapAt (a :: tl) (i + 1 + d) := by
        intro d; rw [gapAt_rot1, ite_eq_right hnz]; congr 1; omega
      have s0 := hstep 0; simp only [Nat.add_zero] at s0
      rw [s0, hstep 1, hstep 2, hstep 3]
      simpa [Nat.add_assoc] using h (i + 1)

def words79 : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (words79 n).map (7 :: ·) ++ (words79 n).map (9 :: ·)

def countClean79 (n : Nat) : Nat := (words79 n).countP cleanB

def states7 : List Nat := [0, 1, 2, 3, 4, 5, 6]

abbrev Mat7 := Nat → Nat → Nat

def matMul (A B : Mat7) : Mat7 := fun i j =>
  states7.foldr (fun k acc => A i k * B k j + acc) 0

def matAdd (A B : Mat7) : Mat7 := fun i j => A i j + B i j
def matScale (c : Nat) (A : Mat7) : Mat7 := fun i j => c * A i j
def matId : Mat7 := fun i j => if i = j then 1 else 0

def matPow (A : Mat7) : Nat → Mat7
  | 0 => matId
  | n + 1 => matMul A (matPow A n)

def matTrace (A : Mat7) : Nat :=
  states7.foldr (fun i acc => A i i + acc) 0

def memVec : Nat → List Nat
  | 0 => [7, 7, 9]
  | 1 => [7, 9, 7]
  | 2 => [7, 9, 9]
  | 3 => [9, 7, 7]
  | 4 => [9, 7, 9]
  | 5 => [9, 9, 7]
  | _ => [9, 9, 9]

/-- Deterministic 7-state `mems` transition (`0..6`), sending forbidden steps to dead state `7`. -/
def stepMem : Nat → Nat → Nat
  | 0, 7 => 1 | 0, 9 => 2
  | 1, 7 => 3
  | 2, 7 => 5 | 2, 9 => 6
  | 3, 9 => 0
  | 4, 7 => 1 | 4, 9 => 2
  | 5, 7 => 3 | 5, 9 => 4
  | 6, 7 => 5 | 6, 9 => 6
  | _, _ => 7

def cleanMat : Mat7 := fun i j =>
  if i < 7 ∧ j < 7 then
    (if stepMem i 7 == j then 1 else 0) + (if stepMem i 9 == j then 1 else 0)
  else 0

def walkMem : Nat → List Nat → Nat
  | s, [] => s
  | s, q :: qs => walkMem (stepMem s q) qs

private theorem walkMem_seven : ∀ (w : List Nat), walkMem 7 w = 7
  | [] => rfl
  | _ :: qs => walkMem_seven qs

private theorem walkMem_append : ∀ (u v : List Nat) (s : Nat),
    walkMem s (u ++ v) = walkMem (walkMem s u) v
  | [], _, _ => rfl
  | q :: u, v, s => walkMem_append u v (stepMem s q)

private theorem countP_map_append {α β : Type} (f g : α → β) (p : β → Bool) (l : List α) :
    (l.map f ++ l.map g).countP p = l.countP (p ∘ f) + l.countP (p ∘ g) := by
  rw [List.countP_append, List.countP_map, List.countP_map]

private theorem foldr_sum_add (f g : Nat → Nat) :
    ∀ (l : List Nat),
      l.foldr (fun k acc => (f k + g k) + acc) 0 =
      l.foldr (fun k acc => f k + acc) 0 + l.foldr (fun k acc => g k + acc) 0
  | [] => rfl
  | k :: ks => by simp [foldr_sum_add f g ks]; omega

private theorem foldr_indicator7 (t : Nat) (ht : t ≤ 7) (val : Nat → Nat) :
    states7.foldr (fun k acc => (if t == k then 1 else 0) * val k + acc) 0 =
    if t < 7 then val t else 0 := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [states7]

private theorem stepMem_le7 (i q : Nat) : stepMem i q ≤ 7 := by
  by_cases hi : i < 7
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    by_cases hq : q = 7 ∨ q = 9
    · rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl <;> decide
    · rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (unfold stepMem; split <;> omega)
  · have : stepMem i q = 7 := by
      match i, q with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => omega
      | _ + 7, _ => rfl
    omega

private theorem walk_count_eq_matPow : ∀ (n i j : Nat), i < 7 → j < 7 →
    (words79 n).countP (fun w => walkMem i w == j) = matPow cleanMat n i j
  | 0, i, j, hi, hj => by
    have h1 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    have h2 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | n + 1, i, j, hi, hj => by
    unfold words79 matPow matMul
    rw [countP_map_append]
    have hcm : ∀ k, k ∈ states7 →
        cleanMat i k = (if stepMem i 7 == k then 1 else 0) + (if stepMem i 9 == k then 1 else 0) := by
      intro k hk
      have hk7 : k < 7 := by simp [states7] at hk; omega
      simp [cleanMat, hi, hk7]
    have hfold_congr :
        states7.foldr (fun k acc => cleanMat i k * matPow cleanMat n k j + acc) 0 =
        states7.foldr (fun k acc =>
          ((if stepMem i 7 == k then 1 else 0) * matPow cleanMat n k j +
           (if stepMem i 9 == k then 1 else 0) * matPow cleanMat n k j) + acc) 0 := by
      have : ∀ l : List Nat, (∀ k ∈ l, k ∈ states7) →
          l.foldr (fun k acc => cleanMat i k * matPow cleanMat n k j + acc) 0 =
          l.foldr (fun k acc =>
            ((if stepMem i 7 == k then 1 else 0) * matPow cleanMat n k j +
             (if stepMem i 9 == k then 1 else 0) * matPow cleanMat n k j) + acc) 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons k ks ih =>
          simp only [List.foldr_cons, hcm k (hl k (by simp)), Nat.add_mul,
            ih (fun x hx => hl x (by simp [hx]))]
      exact this states7 (fun _ h => h)
    rw [hfold_congr, foldr_sum_add,
        foldr_indicator7 (stepMem i 7) (stepMem_le7 i 7),
        foldr_indicator7 (stepMem i 9) (stepMem_le7 i 9)]
    congr 1
    · by_cases h7 : stepMem i 7 < 7
      · rw [ite_eq_left h7]
        simp only [Function.comp_def, walkMem]
        exact walk_count_eq_matPow n (stepMem i 7) j h7 hj
      · rw [ite_eq_right h7]
        have hs7 : stepMem i 7 = 7 := by have := stepMem_le7 i 7; omega
        have hzero : (fun w => walkMem i (7 :: w) == j) = (fun _ => false) := by
          funext w; simp only [walkMem, hs7, walkMem_seven, beq_eq_false_iff_ne]; omega
        simp [Function.comp_def, hzero]
    · by_cases h9 : stepMem i 9 < 7
      · rw [ite_eq_left h9]
        simp only [Function.comp_def, walkMem]
        exact walk_count_eq_matPow n (stepMem i 9) j h9 hj
      · rw [ite_eq_right h9]
        have hs9 : stepMem i 9 = 7 := by have := stepMem_le7 i 9; omega
        have hzero : (fun w => walkMem i (9 :: w) == j) = (fun _ => false) := by
          funext w; simp only [walkMem, hs9, walkMem_seven, beq_eq_false_iff_ne]; omega
        simp [Function.comp_def, hzero]

private theorem words79_add : ∀ (a b : Nat) (p : List Nat → Bool),
    (words79 (a + b)).countP p =
    (words79 a).foldr (fun u acc => (words79 b).countP (fun v => p (u ++ v)) + acc) 0
  | 0, b, p => by simp [words79]
  | a + 1, b, p => by
    rw [Nat.succ_add, words79, countP_map_append, words79]
    have ih7 := words79_add a b (fun w => p (7 :: w))
    have ih9 := words79_add a b (fun w => p (9 :: w))
    simp only [Function.comp_def]
    rw [ih7, ih9, List.foldr_append, List.foldr_map, List.foldr_map]
    simp only [List.cons_append]
    have hadd : ∀ (l : List (List Nat)) (base : Nat),
        l.foldr (fun x acc => (words79 b).countP (fun v => p (7 :: (x ++ v))) + acc) base =
        l.foldr (fun x acc => (words79 b).countP (fun v => p (7 :: (x ++ v))) + acc) 0 + base := by
      intro l base
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.foldr_cons, ih]; omega
    rw [← hadd]

private theorem walkMem_le7 : ∀ (w : List Nat) (s : Nat), s ≤ 7 → walkMem s w ≤ 7
  | [], _, hs => hs
  | q :: ws, s, _ => walkMem_le7 ws (stepMem s q) (stepMem_le7 s q)

private theorem walkMem_three_target {s t : Nat} (hs : s < 7) (ht : t ≤ 7)
    (v : List Nat) (hv : v ∈ words79 3) :
    (walkMem t v == s) = (decide (v = memVec s) && (walkMem t (memVec s) == s)) := by
  have h1 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  have h2 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  revert v
  rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem words79_mem_spec : ∀ (n : Nat) {w : List Nat},
    w ∈ words79 n → w.length = n ∧ ∀ q ∈ w, q = 7 ∨ q = 9
  | 0, _, hw => by simp [words79] at hw; subst hw; simp
  | n + 1, _, hw => by
    simp only [words79, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨hl, hq⟩ := words79_mem_spec n hu
      exact ⟨by simp [hl], fun r hr => by rcases List.mem_cons.mp hr with rfl | h; exact Or.inl rfl; exact hq r h⟩
    · obtain ⟨hl, hq⟩ := words79_mem_spec n hu
      exact ⟨by simp [hl], fun r hr => by rcases List.mem_cons.mp hr with rfl | h; exact Or.inr rfl; exact hq r h⟩

def okStepB (a b c d : Nat) : Bool :=
  !(a == 7 && b == 7 && c == 7) && !(a == 7 && b == 9 && c == 7 && d == 9)

def edgeOkB (a b c d : Nat) : Bool :=
  !(a == 7 && b == 7 && c == 7) && !(b == 7 && c == 7 && d == 7) &&
  !(a == 7 && b == 9 && c == 7 && d == 9)

private theorem all_congr_mem {α : Type} (f g : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, h a (by simp), all_congr_mem f g l (fun x hx => h x (by simp [hx]))]

private theorem walk_step_iff_sliding : ∀ (w : List Nat) (s : Nat), s < 7 →
    (∀ q ∈ w, q = 7 ∨ q = 9) →
    ∀ (sEnd : Nat), sEnd < 7 →
      (walkMem s (w ++ memVec sEnd) == sEnd) =
      ((List.range w.length).all (fun i =>
        let full := memVec s ++ w ++ memVec sEnd
        edgeOkB (full.getD i 0) (full.getD (i + 1) 0) (full.getD (i + 2) 0) (full.getD (i + 3) 0)) &&
      (let tail := (memVec s ++ w).drop w.length
       let full := tail ++ memVec sEnd
       edgeOkB (full.getD 0 0) (full.getD 1 0) (full.getD 2 0) (full.getD 3 0) &&
       edgeOkB (full.getD 1 0) (full.getD 2 0) (full.getD 3 0) (full.getD 4 0) &&
       edgeOkB (full.getD 2 0) (full.getD 3 0) (full.getD 4 0) (full.getD 5 0)))
  | [], s, hs, _, sEnd, hsEnd => by
    have h1 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
    have h2 : sEnd = 0 ∨ sEnd = 1 ∨ sEnd = 2 ∨ sEnd = 3 ∨ sEnd = 4 ∨ sEnd = 5 ∨ sEnd = 6 := by omega
    rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | q :: ws, s, hs, hq, sEnd, hsEnd => by
    have hq0 : q = 7 ∨ q = 9 := hq q (by simp)
    have hq_ws : ∀ r ∈ ws, r = 7 ∨ r = 9 := fun r hr => hq r (by simp [hr])
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
    have hdead : edgeOkB ((memVec s).getD 0 0) ((memVec s).getD 1 0) ((memVec s).getD 2 0) q = false →
        stepMem s q = 7 := by
      rcases hs_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hq0 with rfl|rfl <;> decide
    have hlive : edgeOkB ((memVec s).getD 0 0) ((memVec s).getD 1 0) ((memVec s).getD 2 0) q = true →
        stepMem s q < 7 ∧ memVec (stepMem s q) = [(memVec s).getD 1 0, (memVec s).getD 2 0, q] := by
      rcases hs_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hq0 with rfl|rfl <;> decide
    have hg0 : (memVec s ++ (q :: ws) ++ memVec sEnd).getD 0 0 = (memVec s).getD 0 0 ∧
               (memVec s ++ (q :: ws) ++ memVec sEnd).getD 1 0 = (memVec s).getD 1 0 ∧
               (memVec s ++ (q :: ws) ++ memVec sEnd).getD 2 0 = (memVec s).getD 2 0 ∧
               (memVec s ++ (q :: ws) ++ memVec sEnd).getD 3 0 = q := by
      rcases hs_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
    cases hok : edgeOkB ((memVec s).getD 0 0) ((memVec s).getD 1 0) ((memVec s).getD 2 0) q
    · have hs7 := hdead hok
      simp only [List.cons_append, walkMem, hs7, walkMem_seven, List.length_cons,
        List.range_succ_eq_map, List.all_cons]
      rw [hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2, hok]
      simp only [Bool.false_and, beq_eq_false_iff_ne]
      omega
    · obtain ⟨hs', hm'⟩ := hlive hok
      simp only [List.cons_append, walkMem]
      rw [walk_step_iff_sliding ws (stepMem s q) hs' hq_ws sEnd hsEnd]
      have h1 : (memVec s ++ (q :: ws)).drop 1 = memVec (stepMem s q) ++ ws := by
        rw [hm']; rcases hs_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      have hshift_list : (memVec s ++ (q :: ws) ++ memVec sEnd).drop 1 =
          memVec (stepMem s q) ++ ws ++ memVec sEnd := by
        rw [hm']; rcases hs_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      have hget_shift : ∀ j, (memVec s ++ (q :: ws) ++ memVec sEnd).getD (j + 1) 0 =
          (memVec (stepMem s q) ++ ws ++ memVec sEnd).getD j 0 := by
        intro j; rw [← hshift_list]
        cases (memVec s ++ (q :: ws) ++ memVec sEnd) <;> simp [List.getD_eq_getElem?_getD]
      have htail_eq : (memVec s ++ (q :: ws)).drop (ws.length + 1) =
          (memVec (stepMem s q) ++ ws).drop ws.length := by
        rw [Nat.add_comm ws.length 1, ← List.drop_drop, h1]
      rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map,
          hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2, hok, Bool.true_and]
      have htail_norm : List.drop (ws.length + 1) (memVec s ++ q :: ws) =
          List.drop ws.length (memVec (stepMem s q) ++ ws) := htail_eq
      rw [htail_norm]
      congr 1
      apply all_congr_mem
      intro i _
      dsimp only [Function.comp_def]
      have sh0 := hget_shift i
      have sh1 := hget_shift (i + 1)
      have sh2 := hget_shift (i + 2)
      have sh3 := hget_shift (i + 3)
      rw [sh0, show i + 1 + 1 = i + 1 + 1 from rfl, sh1,
          show i + 1 + 2 = (i + 2) + 1 by omega, sh2,
          show i + 1 + 3 = (i + 3) + 1 by omega, sh3]

private theorem cleanB_eq_all_edgeOkB (qs : List Nat) (hn : 0 < qs.length) :
    cleanB qs = (List.range qs.length).all (fun i =>
      edgeOkB (gapAt qs i) (gapAt qs (i + 1)) (gapAt qs (i + 2)) (gapAt qs (i + 3))) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hc
    apply List.all_eq_true.mpr
    intro i hi
    have h0 := List.all_eq_true.mp hc i hi
    have h1 := List.all_eq_true.mp hc ((i + 1) % qs.length) (List.mem_range.mpr (Nat.mod_lt _ hn))
    have e : ∀ d, gapAt qs ((i + 1) % qs.length + d) = gapAt qs (i + 1 + d) := by
      intro d; unfold gapAt; rw [Nat.mod_add_mod]
    have e0 := e 0; simp only [Nat.add_zero] at e0
    have e1 := e 1; have e2 := e 2
    rw [e0, e1, e2, show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega] at h1
    unfold edgeOkB
    simp only [Bool.and_eq_true] at h0 h1 ⊢
    exact ⟨⟨h0.1, h1.1⟩, h0.2⟩
  · intro he
    unfold cleanB
    apply List.all_eq_true.mpr
    intro i hi
    have h0 := List.all_eq_true.mp he i hi
    unfold edgeOkB at h0
    simp only [Bool.and_eq_true] at h0 ⊢
    exact ⟨h0.1.1, h0.2⟩

private theorem cleanB_mem_append_eq_walk {s : Nat} (hs : s < 7) (u : List Nat)
    (hq : ∀ q ∈ u, q = 7 ∨ q = 9) :
    cleanB (memVec s ++ u) = (walkMem s (u ++ memVec s) == s) := by
  rw [walk_step_iff_sliding u s hs hq s hs]
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  have hlen3 : (memVec s).length = 3 := by rcases hs_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hlen : (memVec s ++ u).length = u.length + 3 := by simp [hlen3]; omega
  have hwrap : ∀ i d, i < u.length + 3 → d ≤ 3 →
      gapAt (memVec s ++ u) (i + d) = (memVec s ++ u ++ memVec s).getD (i + d) 0 := by
    intro i d hi hd
    unfold gapAt
    rw [hlen]
    by_cases hlt : i + d < u.length + 3
    · rw [Nat.mod_eq_of_lt hlt]
      have hlt' : i + d < (memVec s ++ u).length := by omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hlt']
    · have hge : u.length + 3 ≤ i + d := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      have hge' : (memVec s ++ u).length ≤ i + d := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge', hlen]
      have hsub' : i + d - (u.length + 3) < (memVec s).length := by omega
      rw [List.getElem?_append_left hsub']
  have hdrop : (memVec s ++ u).drop u.length ++ memVec s =
      (memVec s ++ u ++ memVec s).drop u.length := by
    rw [List.drop_append_of_le_length (by omega : u.length ≤ (memVec s ++ u).length)]
  have hdrop_get : ∀ k, ((memVec s ++ u).drop u.length ++ memVec s).getD k 0 =
      (memVec s ++ u ++ memVec s).getD (u.length + k) 0 := by
    intro k; rw [hdrop]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [cleanB_eq_all_edgeOkB (memVec s ++ u) (by omega),
      hlen, show u.length + 3 = u.length + 1 + 1 + 1 by omega,
      List.range_succ, List.range_succ, List.range_succ,
      List.all_append, List.all_append, List.all_append]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
  congr 1
  · apply all_congr_mem
    intro i hi
    have hi' : i < u.length := List.mem_range.mp hi
    have w0 := hwrap i 0 (by omega) (by omega); simp only [Nat.add_zero] at w0
    rw [w0, hwrap i 1 (by omega) (by omega), hwrap i 2 (by omega) (by omega), hwrap i 3 (by omega) (by omega)]
  · congr 1
    · have w0 := hwrap u.length 0 (by omega) (by omega); simp only [Nat.add_zero] at w0
      rw [w0, hwrap u.length 1 (by omega) (by omega), hwrap u.length 2 (by omega) (by omega),
          hwrap u.length 3 (by omega) (by omega),
          hdrop_get 0, hdrop_get 1, hdrop_get 2, hdrop_get 3]; rfl
    · congr 1
      · have w0 := hwrap (u.length + 1) 0 (by omega) (by omega); simp only [Nat.add_zero] at w0
        rw [w0, hwrap (u.length + 1) 1 (by omega) (by omega), hwrap (u.length + 1) 2 (by omega) (by omega),
            hwrap (u.length + 1) 3 (by omega) (by omega),
            hdrop_get 1, hdrop_get 2, hdrop_get 3, hdrop_get 4]
      · have w0 := hwrap (u.length + 2) 0 (by omega) (by omega); simp only [Nat.add_zero] at w0
        rw [w0, hwrap (u.length + 2) 1 (by omega) (by omega), hwrap (u.length + 2) 2 (by omega) (by omega),
            hwrap (u.length + 2) 3 (by omega) (by omega),
            hdrop_get 2, hdrop_get 3, hdrop_get 4, hdrop_get 5]

private theorem cleanB_777_false (u : List Nat) : cleanB ([7, 7, 7] ++ u) = false := by
  have hlen : ([7, 7, 7] ++ u).length = u.length + 3 := by simp
  unfold cleanB
  apply Bool.eq_false_iff.mpr
  intro hall
  have h0 := List.all_eq_true.mp hall 0 (List.mem_range.mpr (by omega))
  have g0 : gapAt ([7, 7, 7] ++ u) 0 = 7 := by unfold gapAt; rw [hlen, Nat.zero_mod]; rfl
  have g1 : gapAt ([7, 7, 7] ++ u) 1 = 7 := by unfold gapAt; rw [hlen, Nat.mod_eq_of_lt (by omega)]; rfl
  have g2 : gapAt ([7, 7, 7] ++ u) 2 = 7 := by unfold gapAt; rw [hlen, Nat.mod_eq_of_lt (by omega)]; rfl
  rw [g0, g1, g2] at h0
  simp at h0

/-- **Exact trace identity for `Clean` `{7, 9}` words:** for every `n ≥ 1`,
`countClean79 n` equals the matrix trace `tr(cleanMat ^ n)` on the 7-state `mems` graph. -/
theorem countClean79_eq_trace {n : Nat} (hn : 1 ≤ n) :
    countClean79 n = matTrace (matPow cleanMat n) := by
  by_cases hsmall : n < 3
  · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · decide
    · decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + m := ⟨n - 3, by omega⟩
    unfold countClean79 matTrace
    rw [words79_add 3 m cleanB]
    have hw3 : words79 3 =
        [[7,7,7], memVec 0, memVec 1, memVec 2, memVec 3, memVec 4, memVec 5, memVec 6] := by decide
    rw [hw3]
    simp only [List.foldr_cons, List.foldr_nil]
    have hz : (words79 m).countP (fun v => cleanB ([7, 7, 7] ++ v)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro v _
      exact Bool.eq_false_iff.mp (cleanB_777_false v)
    rw [hz, Nat.zero_add]
    have hterm : ∀ s, s < 7 →
        (words79 m).countP (fun v => cleanB (memVec s ++ v)) = matPow cleanMat (3 + m) s s := by
      intro s hs
      rw [← walk_count_eq_matPow (3 + m) s s hs hs, Nat.add_comm 3 m, words79_add m 3]
      have hinner : ∀ u ∈ words79 m,
          (words79 3).countP (fun v => walkMem s (u ++ v) == s) =
          (if cleanB (memVec s ++ u) then 1 else 0) := by
        intro u hu
        rw [cleanB_mem_append_eq_walk hs u (words79_mem_spec m hu).2]
        have hv_eq : ∀ v ∈ words79 3,
            (walkMem s (u ++ v) == s) = (decide (v = memVec s) && (walkMem s (u ++ memVec s) == s)) := by
          intro v hv
          rw [walkMem_append u v s, walkMem_append u (memVec s) s]
          exact walkMem_three_target hs (walkMem_le7 u s (by omega)) v hv
        have hcnt : (words79 3).countP (fun v => decide (v = memVec s)) = 1 := by
          have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        cases hwalk : (walkMem s (u ++ memVec s) == s)
        · apply List.countP_eq_zero.mpr
          intro v hv; rw [hv_eq v hv, hwalk, Bool.and_false]; decide
        · have : (words79 3).countP (fun v => walkMem s (u ++ v) == s) =
                 (words79 3).countP (fun v => decide (v = memVec s)) := by
            rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
            congr 1; apply List.filter_congr
            intro v hv; rw [hv_eq v hv, hwalk, Bool.and_true]
          rw [this, hcnt]; rfl
      have hfold_eq : ∀ (l : List (List Nat)), (∀ u ∈ l, u ∈ words79 m) →
          l.foldr (fun u acc => (words79 3).countP (fun v => walkMem s (u ++ v) == s) + acc) 0 =
          l.countP (fun v => cleanB (memVec s ++ v)) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons u us ih =>
          simp only [List.foldr_cons, List.countP_cons, hinner u (hl u (by simp)),
            ih (fun x hx => hl x (by simp [hx]))]
          cases cleanB (memVec s ++ u) <;> omega
      exact (hfold_eq (words79 m) (fun _ h => h)).symm
    rw [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide),
        hterm 4 (by decide), hterm 5 (by decide), hterm 6 (by decide)]
    dsimp [states7]

def tblMat (rows : List (List Nat)) : Mat7 :=
  fun i j => (rows.getD i []).getD j 0

def m1_tbl : List (List Nat) := [[0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1]]
def m2_tbl : List (List Nat) := [[0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1], [0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 1], [1, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1]]
def m3_tbl : List (List Nat) := [[1, 0, 0, 1, 1, 1, 1], [0, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1, 1], [0, 1, 1, 1, 0, 1, 1], [1, 1, 1, 1, 1, 1, 1]]
def m4_tbl : List (List Nat) := [[1, 2, 2, 1, 1, 1, 1], [0, 0, 0, 1, 0, 1, 1], [1, 2, 2, 2, 1, 2, 2], [1, 0, 0, 1, 1, 1, 1], [1, 2, 2, 1, 1, 1, 1], [1, 0, 0, 2, 1, 2, 2], [1, 2, 2, 2, 1, 2, 2]]
def m5_tbl : List (List Nat) := [[1, 2, 2, 3, 1, 3, 3], [1, 0, 0, 1, 1, 1, 1], [2, 2, 2, 4, 2, 4, 4], [1, 2, 2, 1, 1, 1, 1], [1, 2, 2, 3, 1, 3, 3], [2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 4, 2, 4, 4]]
def m6_tbl : List (List Nat) := [[3, 2, 2, 5, 3, 5, 5], [1, 2, 2, 1, 1, 1, 1], [4, 4, 4, 6, 4, 6, 6], [1, 2, 2, 3, 1, 3, 3], [3, 2, 2, 5, 3, 5, 5], [2, 4, 4, 4, 2, 4, 4], [4, 4, 4, 6, 4, 6, 6]]

def chkMatEq (A B : Mat7) : Bool :=
  states7.all (fun i => states7.all (fun j => A i j == B i j))

private theorem chkMatEq_spec {A B : Mat7} (h : chkMatEq A B = true) {i j : Nat}
    (hi : i < 7) (hj : j < 7) : A i j = B i j := by
  have him : i ∈ states7 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hjm : j ∈ states7 := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h i him) j hjm)

def m6_steps_ok : Bool :=
  chkMatEq (matPow cleanMat 1) (tblMat m1_tbl) &&
  chkMatEq (matMul cleanMat (tblMat m1_tbl)) (tblMat m2_tbl) &&
  chkMatEq (matMul cleanMat (tblMat m2_tbl)) (tblMat m3_tbl) &&
  chkMatEq (matMul cleanMat (tblMat m3_tbl)) (tblMat m4_tbl) &&
  chkMatEq (matMul cleanMat (tblMat m4_tbl)) (tblMat m5_tbl) &&
  chkMatEq (matMul cleanMat (tblMat m5_tbl)) (tblMat m6_tbl) &&
  chkMatEq (tblMat m6_tbl) (matAdd (tblMat m5_tbl) (matScale 2 (tblMat m3_tbl)))

private theorem m6_steps_ok_true : m6_steps_ok = true := by decide +kernel

private theorem matMul_congr_right {A B C : Mat7}
    (hBC : ∀ k j, k < 7 → j < 7 → B k j = C k j) {i j : Nat} (hj : j < 7) :
    matMul A B i j = matMul A C i j := by
  unfold matMul
  have : ∀ l : List Nat, (∀ k ∈ l, k < 7) →
      l.foldr (fun k acc => A i k * B k j + acc) 0 =
      l.foldr (fun k acc => A i k * C k j + acc) 0 := by
    intro l hl; induction l with
    | nil => rfl
    | cons k ks ih => simp only [List.foldr_cons, hBC k j (hl k (by simp)) hj, ih (fun x hx => hl x (by simp [hx]))]
  exact this states7 (by intro k hk; simp [states7] at hk; omega)

attribute [irreducible] cleanMat

theorem cleanMat_pow_six {i j : Nat} (hi : i < 7) (hj : j < 7) :
    matPow cleanMat 6 i j = matAdd (matPow cleanMat 5) (matScale 2 (matPow cleanMat 3)) i j := by
  have hs := m6_steps_ok_true; unfold m6_steps_ok at hs
  simp only [Bool.and_eq_true] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s_rel⟩
  have p1 : ∀ x y, x < 7 → y < 7 → matPow cleanMat 1 x y = tblMat m1_tbl x y := fun _ _ hx hy => chkMatEq_spec s1 hx hy
  have p2 : ∀ x y, x < 7 → y < 7 → matPow cleanMat 2 x y = tblMat m2_tbl x y := fun x y hx hy =>
    (matMul_congr_right p1 hy).trans (chkMatEq_spec s2 hx hy)
  have p3 : ∀ x y, x < 7 → y < 7 → matPow cleanMat 3 x y = tblMat m3_tbl x y := fun x y hx hy =>
    (matMul_congr_right p2 hy).trans (chkMatEq_spec s3 hx hy)
  have p4 : ∀ x y, x < 7 → y < 7 → matPow cleanMat 4 x y = tblMat m4_tbl x y := fun x y hx hy =>
    (matMul_congr_right p3 hy).trans (chkMatEq_spec s4 hx hy)
  have p5 : ∀ x y, x < 7 → y < 7 → matPow cleanMat 5 x y = tblMat m5_tbl x y := fun x y hx hy =>
    (matMul_congr_right p4 hy).trans (chkMatEq_spec s5 hx hy)
  have p6 : ∀ x y, x < 7 → y < 7 → matPow cleanMat 6 x y = tblMat m6_tbl x y := fun x y hx hy =>
    (matMul_congr_right p5 hy).trans (chkMatEq_spec s6 hx hy)
  rw [p6 i j hi hj, chkMatEq_spec s_rel hi hj]
  dsimp only [matAdd, matScale]
  rw [← p5 i j hi hj, ← p3 i j hi hj]

private theorem matMul_add_left (A B C : Mat7) (i j : Nat) :
    matMul (matAdd A B) C i j = matAdd (matMul A C) (matMul B C) i j := by
  unfold matMul matAdd
  have hd : ∀ k, (A i k + B i k) * C k j = A i k * C k j + B i k * C k j := fun _ => Nat.add_mul _ _ _
  simp only [hd]
  exact foldr_sum_add (fun k => A i k * C k j) (fun k => B i k * C k j) states7

private theorem matMul_scale_left (c : Nat) (A B : Mat7) (i j : Nat) :
    matMul (matScale c A) B i j = matScale c (matMul A B) i j := by
  unfold matMul matScale
  dsimp [states7]
  simp only [Nat.mul_assoc, Nat.mul_add]

private theorem matMul_assoc_7 (A B C : Mat7) (i j : Nat) :
    matMul (matMul A B) C i j = matMul A (matMul B C) i j := by
  unfold matMul
  dsimp [states7]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

private theorem matPow_add_7 (A : Mat7) :
    ∀ (a b i j : Nat), i < 7 → j < 7 →
      matPow A (a + b) i j = matMul (matPow A a) (matPow A b) i j
  | 0, b, i, j, hi, _ => by
    unfold matPow matMul matId
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp [states7]; simp)
  | a + 1, b, i, j, hi, hj => by
    rw [Nat.succ_add, matPow, matPow, matMul_assoc_7]
    unfold matMul
    have hcongr : ∀ l : List Nat, (∀ k ∈ l, k < 7) →
        l.foldr (fun k acc => A i k * matPow A (a + b) k j + acc) 0 =
        l.foldr (fun k acc => A i k * matMul (matPow A a) (matPow A b) k j + acc) 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons k ks ih =>
        simp only [List.foldr_cons, matPow_add_7 A a b k j (hl k (by simp)) hj,
          ih (fun x hx => hl x (by simp [hx]))]
    exact hcongr states7 (by intro k hk; simp [states7] at hk; omega)

attribute [irreducible] matPow

/-- **Exact 3-term linear recurrence for `Clean` `{7, 9}` gap clocks:**
for every `n ≥ 1`, `countClean79 (n + 3) = countClean79 (n + 2) + 2 * countClean79 n`. -/
theorem countClean79_recurrence {n : Nat} (hn : 1 ≤ n) :
    countClean79 (n + 3) = countClean79 (n + 2) + 2 * countClean79 n := by
  by_cases hsmall : n < 3
  · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · decide +kernel
    · decide +kernel
  · obtain ⟨d, rfl⟩ : ∃ d, n = 3 + d := ⟨n - 3, by omega⟩
    rw [countClean79_eq_trace (by omega), countClean79_eq_trace (by omega), countClean79_eq_trace (by omega)]
    have hcell : ∀ i, i < 7 →
        matPow cleanMat (3 + d + 3) i i =
        matPow cleanMat (3 + d + 2) i i + 2 * matPow cleanMat (3 + d) i i := by
      intro i hi
      have e6 : matPow cleanMat (3 + d + 3) i i = matMul (matPow cleanMat 6) (matPow cleanMat d) i i := by
        rw [show 3 + d + 3 = 6 + d by omega]; exact matPow_add_7 cleanMat 6 d i i hi hi
      have e5 : matPow cleanMat (3 + d + 2) i i = matMul (matPow cleanMat 5) (matPow cleanMat d) i i := by
        rw [show 3 + d + 2 = 5 + d by omega]; exact matPow_add_7 cleanMat 5 d i i hi hi
      have e3 : matPow cleanMat (3 + d) i i = matMul (matPow cleanMat 3) (matPow cleanMat d) i i :=
        matPow_add_7 cleanMat 3 d i i hi hi
      rw [e6, e5, e3]
      have h6 : matMul (matPow cleanMat 6) (matPow cleanMat d) i i =
          matMul (matAdd (matPow cleanMat 5) (matScale 2 (matPow cleanMat 3))) (matPow cleanMat d) i i := by
        unfold matMul
        have : ∀ l : List Nat, (∀ k ∈ l, k < 7) →
            l.foldr (fun k acc => matPow cleanMat 6 i k * matPow cleanMat d k i + acc) 0 =
            l.foldr (fun k acc => matAdd (matPow cleanMat 5) (matScale 2 (matPow cleanMat 3)) i k * matPow cleanMat d k i + acc) 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons k ks ih =>
            simp only [List.foldr_cons, cleanMat_pow_six hi (hl k (by simp)),
              ih (fun x hx => hl x (by simp [hx]))]
        exact this states7 (by intro k hk; simp [states7] at hk; omega)
      rw [h6, matMul_add_left]
      dsimp only [matAdd]
      rw [matMul_scale_left]
      rfl
    unfold matTrace
    dsimp [states7]
    rw [hcell 0 (by decide), hcell 1 (by decide), hcell 2 (by decide), hcell 3 (by decide),
        hcell 4 (by decide), hcell 5 (by decide), hcell 6 (by decide)]
    omega

set_option maxRecDepth 100000 in
theorem countClean79_initial_values :
    [1, 2, 3, 4, 5, 6, 7, 8, 9].map countClean79 = [1, 1, 7, 9, 11, 25, 43, 65, 115] := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30SevenNineLanguage
