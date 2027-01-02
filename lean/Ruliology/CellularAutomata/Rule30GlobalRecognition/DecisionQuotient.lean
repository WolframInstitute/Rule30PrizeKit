module

public import Lean

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

/-!
# Finite center-observation quotient of elementary cellular automata

Standalone Lean 4 proof, targeted to Rule30PrizeKit's pinned Lean 4.35.0.
The packed evaluator and shrinking cone proof adapt Jonathan Hill's
Rule30CenterRecognition (Rule30PrizeKit PR #980). This file uses an
independently named infinite evolution, not the kit's imported definitions.

The finite table and query tree were generated from the accompanying scalar
Python experiment, then checked by kernel reduction against the evaluator.
No claim about classes beyond time 26 is made.
-/

namespace DecisionQuotient

/-- Pairwise disjoint lists of observations. -/
def DisjointObs {α : Type} (a b : List α) : Prop :=
  ∀ x, x ∈ a → x ∈ b → False

def Hits {α : Type} (w : List (List α)) (q : List α) : Prop :=
  ∀ d, d ∈ w → ∃ x, x ∈ d ∧ x ∈ q

/-- Every pairwise disjoint family of separating sets requires at least as many
queries as sets. No distinctness assumption on the query list is necessary. -/
theorem packing_bound {α : Type} [DecidableEq α]
    (w : List (List α)) (q : List α)
    (hd : w.Pairwise DisjointObs) (hh : Hits w q) :
    w.length ≤ q.length := by
  induction w generalizing q with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hdis, hrest⟩ := List.pairwise_cons.mp hd
    obtain ⟨x, hxa, hxq⟩ := hh a (by simp)
    have herase : Hits rest (q.erase x) := by
      intro d hdmem
      obtain ⟨y, hyd, hyq⟩ := hh d (by simp [hdmem])
      have hne : y ≠ x := by
        intro he
        subst y
        exact hdis d hdmem x hxa hyd
      exact ⟨y, hyd, (List.mem_erase_of_ne hne).mpr hyq⟩
    have hbound := ih (q.erase x) hrest herase
    have hlen := List.length_erase_of_mem hxq
    have hpos : 0 < q.length := List.length_pos_iff.mpr (by intro h; simp [h] at hxq)
    simp only [List.length_cons]
    omega

/-- Infinite evolution, with Wolfram neighborhood index 4*l+2*c+r. -/
def evolve (f : Bool → Bool → Bool → Bool) (s : Int → Bool) : Nat → Int → Bool
  | 0, x => s x
  | t+1, x => f (evolve f s t (x-1)) (evolve f s t x) (evolve f s t (x+1))

def singleSeed (x : Int) : Bool := decide (x = 0)

def ruleBit (r : Nat) (l c b : Bool) : Bool :=
  r.testBit (4 * l.toNat + 2 * c.toNat + b.toNat)

def center (r t : Nat) : Bool := evolve (ruleBit r) singleSeed t 0

-- Packed shrinking cone evaluator, adapted from PR #980.
def mux (x a b : Nat) := a ^^^ (x &&& (a ^^^ b))
def leaf (r j : Nat) := if r.testBit j then 2^53 - 1 else 0
def pair (r j b : Nat) := mux b (leaf r j) (leaf r (j+1))
def half (r j c b : Nat) := mux c (pair r j b) (pair r (j+2) b)
def tick (r w : Nat) :=
  mux w (half r 0 (w >>> 1) (w >>> 2)) (half r 4 (w >>> 1) (w >>> 2))
def packed (r : Nat) : Nat → Nat
  | 0 => 2^26
  | t+1 => tick r (packed r t)

private theorem mux_bit (x a b i : Nat) :
    (mux x a b).testBit i = if x.testBit i then b.testBit i else a.testBit i := by
  simp only [mux, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

private theorem leaf_bit (r j i : Nat) (h : i < 53) :
    (leaf r j).testBit i = r.testBit j := by
  simp only [leaf]
  cases r.testBit j
  · simp
  · exact (Nat.testBit_two_pow_sub_one 53 i).trans (decide_eq_true h)

private theorem tick_bit (r w i : Nat) (h : i < 53) :
    (tick r w).testBit i =
      ruleBit r (w.testBit i) (w.testBit (1+i)) (w.testBit (2+i)) := by
  simp only [tick, half, pair, mux_bit, leaf_bit _ _ i h, Nat.testBit_shiftRight]
  cases w.testBit i <;> cases w.testBit (1+i) <;> cases w.testBit (2+i) <;> rfl

private theorem correct (r t i : Nat) (h : i + 2*t < 53) :
    (packed r t).testBit i = evolve (ruleBit r) singleSeed t ((i : Int) + t - 26) := by
  induction t generalizing i with
  | zero =>
    rw [packed, Nat.testBit_two_pow, evolve, singleSeed]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  | succ t ih =>
    rw [packed, tick_bit _ _ _ (by omega), evolve,
      ih i (by omega), ih (1+i) (by omega), ih (2+i) (by omega)]
    congr 2 <;> omega

def readCenter (r t : Nat) := (packed r t).testBit (26-t)

theorem read_eq (r t : Nat) (h : t ≤ 26) :
    readCenter r t = center r t := by
  rw [readCenter, correct _ _ _ (by omega), center]
  congr 1
  omega

/-- Encode the first n samples, with the lowest bit at time 0. -/
def traceBits (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => traceBits r n ||| (if readCenter r n then 2^n else 0)

theorem traceBits_bit (r n t : Nat) :
    (traceBits r n).testBit t = if t < n then readCenter r t else false := by
  induction n with
  | zero => simp [traceBits]
  | succ n ih =>
    rw [traceBits, Nat.testBit_or, ih]
    by_cases hl : t < n
    · have hne : n ≠ t := by omega
      have hs : t < n + 1 := by omega
      cases readCenter r n <;> simp [hl, hs, hne]
    · by_cases he : t = n
      · subst t
        cases readCenter r n <;> simp
      · have hne : n ≠ t := Ne.symm he
        have hs : ¬ t < n + 1 := by omega
        cases readCenter r n <;> simp [hl, hs, hne]

def signature (r : Nat) : Nat := traceBits r 27

theorem signature_bit (r t : Nat) (h : t < 27) :
    (signature r).testBit t = center r t := by
  rw [signature, traceBits_bit, ite_eq_left h, read_eq _ _ (by omega)]


/-- Literal table of candidate packed signatures, checked below against infinite evolution. -/
def table : List Nat := [
  1, 89478485, 1, 44739241, 134217727, 134217727, 3, 44739243, 1, 44739253, 1, 44739241, 134217727, 134217727, 3, 44739243,
  1, 44739241, 1, 44739241, 3, 44739243, 3, 44739243, 1, 44737361, 1, 44739241, 134217727, 134217727, 97100603, 44739243,
  1, 89478485, 1, 44739241, 134217727, 89478487, 3, 44739243, 1, 44739237, 1, 44739241, 134217727, 106805863, 3, 44739243,
  1, 44739241, 89478485, 89478485, 3, 44739243, 53687091, 44739243, 1, 19173961, 89478485, 44739245, 134217727, 44740183, 57521883, 44739243,
  1, 44739253, 1, 44737361, 134217727, 134217727, 134217727, 134217727, 1, 89478485, 1, 14443825, 134217727, 134217727, 134217727, 134217727,
  1, 44739241, 1, 44739241, 3, 44739243, 97100603, 44739243, 1, 14443825, 1, 89478481, 134217727, 134217727, 3, 44739243,
  1, 44739237, 1, 19173961, 134217727, 106805863, 134217727, 44740183, 1, 89478485, 1, 44739577, 134217727, 115043767, 134217727, 44739327,
  1, 44739241, 89478485, 44739245, 3, 44739243, 57521883, 44739243, 1, 44739577, 89478485, 89478485, 134217727, 44739327, 32907, 44739243,
  1, 134184821, 1, 19173961, 134217727, 134217727, 3, 32318131, 1, 44386965, 1, 134217721, 134217727, 134217727, 3, 134217715,
  1, 19173961, 1, 26843545, 3, 32318131, 134217727, 134217727, 1, 1, 1, 134217721, 134217727, 134217727, 125269879, 134217727,
  1, 134184821, 1, 44739241, 134217727, 134217727, 3, 134151915, 1, 134217701, 1, 134217721, 134217727, 134217727, 3, 134217723,
  1, 44739241, 89478485, 89478485, 3, 134151915, 134217727, 134217727, 1, 134217721, 89478485, 134217725, 134217727, 134217727, 125269879, 134217727,
  1, 44386965, 1, 1, 134217727, 134217727, 134217727, 134217727, 1, 89478485, 1, 1, 134217727, 134217727, 134217727, 134217727,
  1, 134217721, 1, 134217721, 3, 134217715, 125269879, 134217727, 1, 1, 1, 1, 134217727, 134217727, 134217727, 134217727,
  1, 134217701, 1, 134217721, 134217727, 134217727, 134217727, 134217727, 1, 134217717, 1, 134217721, 134217727, 134217727, 134217727, 134217727,
  1, 134217721, 89478485, 134217725, 3, 134217723, 125269879, 134217727, 1, 134217721, 89478485, 134217725, 134217727, 134217727, 134217727, 134217727
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem table_check : ∀ r : Fin 256, signature r.val = table[r.val]! := by
  decide +kernel

def quotientWords : List Nat := table.eraseDups

theorem table_length : table.length = 256 := by decide +kernel
theorem quotient_count : quotientWords.length = 35 := by decide +kernel
theorem quotient_nodup : quotientWords.Nodup := by decide +kernel

theorem entry_mem (r : Nat) (hr : r < 256) : table[r]! ∈ quotientWords := by
  apply List.mem_eraseDups.mpr
  have hi : r < table.length := by simpa [table_length] using hr
  rw [getElem!_pos table r hi]
  exact List.getElem_mem hi

theorem signature_mem (r : Nat) (hr : r < 256) : signature r ∈ quotientWords := by
  rw [table_check ⟨r,hr⟩]
  exact entry_mem r hr

/-- Each quotient member is the signature of an actual elementary rule. -/
theorem quotient_realized {a : Nat} (ha : a ∈ quotientWords) :
    ∃ r : Nat, r < 256 ∧ signature r = a := by
  obtain ⟨r,hr,hs⟩ := List.mem_iff_getElem.mp (List.mem_eraseDups.mp ha)
  have h256 : r < 256 := by simpa [table_length] using hr
  refine ⟨r,h256,?_⟩
  rw [table_check ⟨r,h256⟩, getElem!_pos table r hr, hs]

/-- Two center traces through time 26 agree iff their words agree. -/
theorem signature_eq_iff (r s : Nat) :
    signature r = signature s ↔ ∀ t, t < 27 → center r t = center s t := by
  constructor
  · intro h t ht
    rw [← signature_bit r t ht, ← signature_bit s t ht, h]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < 27
    · rw [signature_bit r t ht, signature_bit s t ht, h t ht]
    · simp [signature, traceBits_bit, ht]

/-- Fixed queries separate every two distinct quotient classes. -/
def Recognizes (q : List Nat) : Prop :=
  ∀ a, a ∈ quotientWords → ∀ b, b ∈ quotientWords → a ≠ b →
    ∃ t, t ∈ q ∧ a.testBit t ≠ b.testBit t

def Bounded (q : List Nat) : Prop := ∀ t, t ∈ q → t < 27

def ActualRecognition (q : List Nat) : Prop :=
  ∀ r s, r < 256 → s < 256 →
    (∀ t, t ∈ q → center r t = center s t) →
    (∀ t, t < 27 → center r t = center s t)

/-- Logical transfer from finite quotient words to the actual infinite evolution
at sampled coordinates; the *recognition horizon* remains finite. -/
theorem recognizes_iff_actual (q : List Nat) (hq : Bounded q) :
    Recognizes q ↔ ActualRecognition q := by
  constructor
  · intro h r s hr hs agree
    apply (signature_eq_iff r s).mp
    apply Classical.byContradiction
    intro hne
    obtain ⟨t,ht,hdiff⟩ := h _ (signature_mem r hr) _ (signature_mem s hs) hne
    apply hdiff
    rw [signature_bit r t (hq t ht), signature_bit s t (hq t ht), agree t ht]
  · intro h a ha b hb hab
    obtain ⟨r,hr,ar⟩ := quotient_realized ha
    obtain ⟨s,hs,bs⟩ := quotient_realized hb
    apply Classical.byContradiction
    intro hno
    have hagree : ∀ t, t ∈ q → center r t = center s t := by
      intro t ht
      rw [← signature_bit r t (hq t ht), ← signature_bit s t (hq t ht), ar, bs]
      apply Classical.byContradiction
      intro bad
      exact hno ⟨t,ht,bad⟩
    apply hab
    rw [← ar, ← bs]
    exact (signature_eq_iff r s).mpr (h r s hr hs hagree)

def fixed : List Nat := [1,2,3,4,5,7,12]

def recognizesB (q : List Nat) : Bool :=
  quotientWords.all fun a => quotientWords.all fun b =>
    (a == b) || q.any (fun t => decide (a.testBit t ≠ b.testBit t))

set_option maxRecDepth 8192 in
theorem fixed_check : recognizesB fixed = true := by decide +kernel

theorem fixed_recognizes : Recognizes fixed := by
  intro a ha b hb hne
  have h := List.all_eq_true.mp (List.all_eq_true.mp fixed_check a ha) b hb
  have heq : (a == b) = false := by simpa using hne
  rw [heq] at h
  simp only [Bool.false_or] at h
  obtain ⟨t,ht,hd⟩ := List.any_eq_true.mp h
  exact ⟨t,ht,of_decide_eq_true hd⟩

theorem fixed_bounded : Bounded fixed := by
  intro t ht
  simp [fixed] at ht
  omega

theorem fixed_actual_recognition : ActualRecognition fixed :=
  (recognizes_iff_actual fixed fixed_bounded).mp fixed_recognizes

def witnessPairs : List (Nat × Nat) :=
  [(0,6),(1,91),(41,59),(9,41),(129,233),(37,158),(107,139)]

def diffSet (p : Nat × Nat) : List Nat :=
  (List.range 27).filter fun t => decide (table[p.1]!.testBit t ≠ table[p.2]!.testBit t)

def witnessSets : List (List Nat) := witnessPairs.map diffSet

theorem concrete_witness_sets :
    witnessSets = [[1],[2],[3],[4],[7,15],[5,9,13,17,21,25],[10,12,14,16,18,20,22,24,26]] := by
  decide +kernel

def disjointB (a b : List Nat) : Bool := a.all fun t => !(b.contains t)

def pairwiseDisjointB : List (List Nat) → Bool
  | [] => true
  | a::rest => (rest.all (disjointB a)) && pairwiseDisjointB rest

theorem disjointB_sound {a b : List Nat} (h : disjointB a b = true) :
    DisjointObs a b := by
  intro t ha hb
  have h1 := List.all_eq_true.mp h t ha
  rw [List.contains_iff_mem.mpr hb] at h1
  simp at h1

theorem pairwiseDisjointB_sound (w : List (List Nat))
    (h : pairwiseDisjointB w = true) : w.Pairwise DisjointObs := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rw [pairwiseDisjointB, Bool.and_eq_true] at h
    apply List.pairwise_cons.mpr
    exact ⟨fun b hb => disjointB_sound (List.all_eq_true.mp h.1 b hb), ih h.2⟩

theorem witnesses_disjoint : witnessSets.Pairwise DisjointObs :=
  pairwiseDisjointB_sound witnessSets (by decide +kernel)

theorem witnesses_valid :
    witnessPairs.all (fun p => decide (p.1 < 256 ∧ p.2 < 256 ∧ table[p.1]! ≠ table[p.2]!)) = true := by
  decide +kernel

/-- Every fixed recognition of this finite quotient requires at least 7 observations. -/
theorem fixed_lower (q : List Nat) (hq : Bounded q) (h : Recognizes q) :
    7 ≤ q.length := by
  have hits : Hits witnessSets q := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    obtain ⟨h1,h2,hne⟩ := of_decide_eq_true (List.all_eq_true.mp witnesses_valid p hp)
    obtain ⟨t,ht,hdiff⟩ := h _ (entry_mem _ h1) _ (entry_mem _ h2) hne
    exact ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr (hq t ht), decide_eq_true hdiff⟩, ht⟩
  have hbound := packing_bound witnessSets q witnesses_disjoint hits
  have hlen : witnessSets.length = 7 := by decide
  omega

/-- Optimal fixed recognition stated directly for Rule 30's ECA family and
actual center samples through time 26. -/
theorem fixed_optimal :
    (Bounded fixed ∧ ActualRecognition fixed ∧ fixed.length = 7) ∧
    (∀ q, Bounded q → ActualRecognition q → 7 ≤ q.length) := by
  refine ⟨⟨fixed_bounded, fixed_actual_recognition, by decide⟩,?_⟩
  intro q hq h
  exact fixed_lower q hq ((recognizes_iff_actual q hq).mpr h)


/-- A binary observation tree with a claimed signature at each leaf. -/
inductive QueryTree where
  | leaf : Nat → QueryTree
  | ask : Nat → QueryTree → QueryTree → QueryTree
deriving Repr

namespace QueryTree

def depth : QueryTree → Nat
  | .leaf _ => 0
  | .ask _ l r => max l.depth r.depth + 1

def leaves : QueryTree → List Nat
  | .leaf a => [a]
  | .ask _ l r => l.leaves ++ r.leaves

def queries : QueryTree → List Nat
  | .leaf _ => []
  | .ask t l r => t :: l.queries ++ r.queries

def evaluate : QueryTree → Nat → Nat
  | .leaf a, _ => a
  | .ask t l r, a => if a.testBit t then r.evaluate a else l.evaluate a

def evaluateCenter : QueryTree → Nat → Nat
  | .leaf a, _ => a
  | .ask t l r, a => if center a t then r.evaluateCenter a else l.evaluateCenter a

theorem evaluate_mem_leaves (tr : QueryTree) (a : Nat) : tr.evaluate a ∈ tr.leaves := by
  induction tr with
  | leaf n => simp [evaluate, leaves]
  | ask t l r ihl ihr =>
    cases h : a.testBit t <;> simp [evaluate,leaves,h,ihl,ihr]

theorem leaves_bound (tr : QueryTree) : tr.leaves.length ≤ 2^tr.depth := by
  induction tr with
  | leaf a => simp [leaves,depth]
  | ask t l r ihl ihr =>
    have h1 := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left l.depth r.depth)
    have h2 := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right l.depth r.depth)
    simp only [leaves,List.length_append,depth,Nat.pow_succ]
    omega

theorem evaluateCenter_eq (tr : QueryTree) (r : Nat) (h : Bounded tr.queries) :
    tr.evaluateCenter r = tr.evaluate (signature r) := by
  induction tr with
  | leaf a => rfl
  | ask t l rr ihl ihr =>
    have ht : t < 27 := h t (by simp [queries])
    have hl : Bounded l.queries := fun u hu => h u (by simp [queries,hu])
    have hr : Bounded rr.queries := fun u hu => h u (by simp [queries,hu])
    simp only [evaluateCenter,evaluate,signature_bit r t ht,ihl hl,ihr hr]

end QueryTree

def TreeRecognizes (tr : QueryTree) : Prop := ∀ a, a ∈ quotientWords → tr.evaluate a = a
def TreeActualRecognition (tr : QueryTree) : Prop :=
  ∀ r, r < 256 → tr.evaluateCenter r = signature r

theorem tree_recognizes_iff_actual (tr : QueryTree) (h : Bounded tr.queries) :
    TreeRecognizes tr ↔ TreeActualRecognition tr := by
  constructor
  · intro ok r hr
    rw [tr.evaluateCenter_eq r h, ok _ (signature_mem r hr)]
  · intro ok a ha
    obtain ⟨r,hr,hrsig⟩ := quotient_realized ha
    rw [← hrsig, ← tr.evaluateCenter_eq r h, ok r hr]

/-- All 35 quotient words must occur among the leaves of a correct decision tree,
so its worst depth is at least six. -/
theorem adaptive_lower (tr : QueryTree) (h : TreeRecognizes tr) : 6 ≤ tr.depth := by
  have hsub : quotientWords ⊆ tr.leaves := by
    intro a ha
    rw [← h a ha]
    exact tr.evaluate_mem_leaves a
  have hlen := quotient_nodup.length_le_of_subset hsub
  have hb := tr.leaves_bound
  have hn := quotient_count
  by_cases ht : 6 ≤ tr.depth
  · exact ht
  · have h5 : tr.depth ≤ 5 := by omega
    have hp := Nat.pow_le_pow_right (n:=2) (by decide) h5
    change 2^tr.depth ≤ 32 at hp
    omega


/-- A concrete six-level decision tree from the independent finite search. -/
def decisionTree : QueryTree :=
  QueryTree.ask 1
    (QueryTree.ask 2
      (QueryTree.ask 3
        (QueryTree.ask 6
          (QueryTree.ask 4
            (QueryTree.leaf 1)
            (QueryTree.leaf 14443825))
          (QueryTree.ask 9
            (QueryTree.leaf 89478481)
            (QueryTree.leaf 44737361)))
        (QueryTree.ask 4
          (QueryTree.ask 5
            (QueryTree.leaf 19173961)
            (QueryTree.leaf 44739241))
          (QueryTree.ask 5
            (QueryTree.leaf 26843545)
            (QueryTree.ask 10
              (QueryTree.leaf 44739577)
              (QueryTree.leaf 134217721)))))
      (QueryTree.ask 3
        (QueryTree.ask 6
          (QueryTree.ask 4
            (QueryTree.leaf 44739237)
            (QueryTree.ask 5
              (QueryTree.leaf 44386965)
              (QueryTree.leaf 44739253)))
          (QueryTree.ask 7
            (QueryTree.ask 5
              (QueryTree.leaf 89478485)
              (QueryTree.leaf 134184821))
            (QueryTree.ask 4
              (QueryTree.leaf 134217701)
              (QueryTree.leaf 134217717))))
        (QueryTree.ask 4
          (QueryTree.leaf 44739245)
          (QueryTree.leaf 134217725))))
    (QueryTree.ask 2
      (QueryTree.ask 3
        (QueryTree.ask 7
          (QueryTree.ask 4
            (QueryTree.leaf 3)
            (QueryTree.leaf 53687091))
          (QueryTree.ask 6
            (QueryTree.leaf 32318131)
            (QueryTree.leaf 134217715)))
        (QueryTree.ask 4
          (QueryTree.ask 5
            (QueryTree.leaf 32907)
            (QueryTree.ask 6
              (QueryTree.leaf 44739243)
              (QueryTree.leaf 134151915)))
          (QueryTree.ask 5
            (QueryTree.leaf 57521883)
            (QueryTree.ask 6
              (QueryTree.leaf 97100603)
              (QueryTree.leaf 134217723)))))
      (QueryTree.ask 7
        (QueryTree.ask 5
          (QueryTree.ask 8
            (QueryTree.leaf 44740183)
            (QueryTree.leaf 89478487))
          (QueryTree.ask 4
            (QueryTree.leaf 106805863)
            (QueryTree.leaf 125269879)))
        (QueryTree.ask 3
          (QueryTree.leaf 115043767)
          (QueryTree.ask 8
            (QueryTree.leaf 44739327)
            (QueryTree.leaf 134217727)))))

theorem decisionTree_depth : decisionTree.depth = 6 := by decide +kernel
theorem decisionTree_bound_check :
    decisionTree.queries.all (fun t => decide (t < 27)) = true := by decide +kernel
theorem decisionTree_bounded : Bounded decisionTree.queries := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp decisionTree_bound_check t ht)

theorem decisionTree_check :
    quotientWords.all (fun a => decide (decisionTree.evaluate a = a)) = true := by
  decide +kernel

theorem decisionTree_recognizes : TreeRecognizes decisionTree := by
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp decisionTree_check a ha)

theorem decisionTree_actual : TreeActualRecognition decisionTree :=
  (tree_recognizes_iff_actual decisionTree decisionTree_bounded).mp decisionTree_recognizes

/-- Adaptive optimum, stated directly for actual finite center observations. -/
theorem adaptive_optimal :
    (Bounded decisionTree.queries ∧ TreeActualRecognition decisionTree ∧ decisionTree.depth = 6) ∧
    (∀ tr, Bounded tr.queries → TreeActualRecognition tr → 6 ≤ tr.depth) := by
  refine ⟨⟨decisionTree_bounded, decisionTree_actual, decisionTree_depth⟩,?_⟩
  intro tr h ok
  exact adaptive_lower tr ((tree_recognizes_iff_actual tr h).mpr ok)

#print axioms packing_bound
#print axioms signature_bit
#print axioms table_check
#print axioms quotient_count
#print axioms concrete_witness_sets
#print axioms fixed_optimal
#print axioms adaptive_optimal

end DecisionQuotient

end Ruliology.CellularAutomata.Rule30GlobalRecognition
