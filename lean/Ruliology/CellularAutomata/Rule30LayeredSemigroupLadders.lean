module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

/-!
# Multi-Layer Stratified Semigroup Ladder Engine (`Bitmask + NatTree`) for Padded Words `0^q ++ u`

General Core Lean 4.35.0 soundness engine (`mlLadder_sound`, `mlLadder_sound_center`) combining
dense base-width bitmasks with sparse multi-width balanced binary trees (`NatTree`) and exact
4-child prefix collapse, sharing all base-layer bitmask image primitives (`maskSub`, `maskDiff`,
`evenMask`, `colConstFast`, `imageFast`, `applyWordFast`) and white-run latching lemmas
(`latch_zero_step`, `latch_zero_iter`) directly from `Rule30StratifiedSemigroupLadders`.

### Assumptions relaxed from `Rule30StratifiedStripCertificates`

1. **Non-`T_0`-closed transient strata with `T_0`-closed sinks (`(R_r, Z_r)` split):**
   Inherited from `Rule30StratifiedSemigroupLadders` — transient strata `R_r` need not be
   individually `T_0`-closed (`T_0(R_r) ⊆ R_r`), unlike `FParamStratifiedCert`.
2. **Mixed-width `(Bitmask + NatTree)` strata (`LSet`) and exact 4-child prefix collapse:**
   Where `Rule30StratifiedStripCertificates` and `Rule30StratifiedSemigroupLadders` fix a single
   uniform bitmask width `K` across all strata, `LSet` stores dense base-width `K0` strips in a
   bitmask alongside sparse higher-width strips (`K0 + 2 * layer`) in balanced binary trees
   (`NatTree`), using exact 4-child prefix collapse (`coveredBy2`) to verify cross-width inclusions.
3. **Per-step kernel subcheck lemmas (`mlStepOk_trans_intro`, `mlStepOk_sink_intro`,
   `mlLadderOk_intro`):** Allow large multi-step certificates to be split across independent
   per-step `decide +kernel` checks.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredSemigroupLadders

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs
open Rule30StripCertificates (stripStep stripStep_lt fullSet)
open Rule30StratifiedSemigroupLadders

set_option maxHeartbeats 80000000
set_option maxRecDepth 100000

/-! ### Balanced binary trees (`NatTree`) and `O(N log N)` deduplication -/

/-- Binary search tree of strip encodings (no sortedness invariant needed for soundness). -/
inductive NatTree where
  | empty : NatTree
  | node : Nat → NatTree → NatTree → NatTree

def NatTree.mem (x : Nat) : NatTree → Bool
  | .empty => false
  | .node v l r => if x == v then true else if x < v then l.mem x else r.mem x

def NatTree.all (p : Nat → Bool) : NatTree → Bool
  | .empty => true
  | .node v l r => p v && l.all p && r.all p

private theorem NatTree.all_spec {p : Nat → Bool} {x : Nat} :
    ∀ {t : NatTree}, t.all p = true → t.mem x = true → p x = true
  | .empty, _, hm => Bool.noConfusion hm
  | .node v l r, hall, hm => by
    simp only [NatTree.all, Bool.and_eq_true] at hall
    simp only [NatTree.mem] at hm
    split at hm
    · rename_i heq
      rw [beq_iff_eq.mp heq]
      exact hall.1.1
    · split at hm
      · exact NatTree.all_spec hall.1.2 hm
      · exact NatTree.all_spec hall.2 hm

def NatTree.toList : NatTree → List Nat
  | .empty => []
  | .node v l r => l.toList ++ (v :: r.toList)

private theorem NatTree.mem_toList {x : Nat} :
    ∀ {t : NatTree}, t.mem x = true → x ∈ t.toList
  | .empty, hm => Bool.noConfusion hm
  | .node v l r, hm => by
    simp only [NatTree.mem] at hm
    simp only [NatTree.toList, List.mem_append, List.mem_cons]
    split at hm
    · rename_i heq
      exact Or.inr (Or.inl (beq_iff_eq.mp heq))
    · split at hm
      · exact Or.inl (NatTree.mem_toList hm)
      · exact Or.inr (Or.inr (NatTree.mem_toList hm))

/-- Merge two lists while collapsing equal adjacent heads (structural recursion on fuel;
sound without sortedness or fuel bounds). -/
def mergeDedupAux : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x == y then x :: mergeDedupAux fuel xs ys
    else if x < y then x :: mergeDedupAux fuel xs (y :: ys)
    else y :: mergeDedupAux fuel (x :: xs) ys

def mergeDedup (xs ys : List Nat) : List Nat :=
  mergeDedupAux (xs.length + ys.length) xs ys

/-- Forward membership preservation for `mergeDedupAux`. -/
theorem mem_mergeDedupAux {z : Nat} :
    ∀ (fuel : Nat) {xs ys : List Nat}, z ∈ xs ∨ z ∈ ys → z ∈ mergeDedupAux fuel xs ys
  | 0, xs, ys, h => by
    unfold mergeDedupAux
    exact List.mem_append.mpr h
  | _ + 1, [], ys, h => by
    rcases h with h | h
    · cases h
    · simpa [mergeDedupAux] using h
  | _ + 1, x :: xs, [], h => by
    rcases h with h | h
    · simpa [mergeDedupAux] using h
    · cases h
  | fuel + 1, x :: xs, y :: ys, h => by
    unfold mergeDedupAux
    split
    · rename_i hxy
      have heq : x = y := beq_iff_eq.mp hxy
      rcases h with hx | hy
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergeDedupAux fuel (Or.inl hx'))
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergeDedupAux fuel (Or.inr hy'))
    · split
      · rcases h with hx | hy
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_mergeDedupAux fuel (Or.inl hx'))
        · exact List.mem_cons_of_mem _ (mem_mergeDedupAux fuel (Or.inr hy))
      · rcases h with hx | hy
        · exact List.mem_cons_of_mem _ (mem_mergeDedupAux fuel (Or.inl hx))
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_mergeDedupAux fuel (Or.inr hy'))

/-- Reverse membership inclusion for `mergeDedupAux`: every output element comes from `xs` or
`ys`. -/
theorem mem_of_mem_mergeDedupAux {z : Nat} :
    ∀ (fuel : Nat) {xs ys : List Nat}, z ∈ mergeDedupAux fuel xs ys → z ∈ xs ∨ z ∈ ys
  | 0, xs, ys, h => List.mem_append.mp (by simpa [mergeDedupAux] using h)
  | _ + 1, [], ys, h => Or.inr (by simpa [mergeDedupAux] using h)
  | _ + 1, x :: xs, [], h => Or.inl (by simpa [mergeDedupAux] using h)
  | fuel + 1, x :: xs, y :: ys, h => by
    unfold mergeDedupAux at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl List.mem_cons_self
      · rcases mem_of_mem_mergeDedupAux fuel h' with hx | hy
        · exact Or.inl (List.mem_cons_of_mem _ hx)
        · exact Or.inr (List.mem_cons_of_mem _ hy)
    · split at h
      · rcases List.mem_cons.mp h with rfl | h'
        · exact Or.inl List.mem_cons_self
        · rcases mem_of_mem_mergeDedupAux fuel h' with hx | hy
          · exact Or.inl (List.mem_cons_of_mem _ hx)
          · exact Or.inr hy
      · rcases List.mem_cons.mp h with rfl | h'
        · exact Or.inr List.mem_cons_self
        · rcases mem_of_mem_mergeDedupAux fuel h' with hx | hy
          · exact Or.inl hx
          · exact Or.inr (List.mem_cons_of_mem _ hy)

/-- Forward membership preservation for `mergeDedup`. -/
theorem mem_mergeDedup {z : Nat} {xs ys : List Nat}
    (h : z ∈ xs ∨ z ∈ ys) : z ∈ mergeDedup xs ys :=
  mem_mergeDedupAux (xs.length + ys.length) h

/-- Exact membership characterization for `mergeDedup`. -/
theorem mem_mergeDedup_iff {z : Nat} {xs ys : List Nat} :
    z ∈ mergeDedup xs ys ↔ z ∈ xs ∨ z ∈ ys :=
  ⟨mem_of_mem_mergeDedupAux (xs.length + ys.length), mem_mergeDedup⟩

def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeDedup a b :: mergePairs rest

/-- Forward membership preservation for `mergePairs`. -/
theorem mem_mergePairs {z : Nat} :
    ∀ {ls : List (List Nat)}, (∃ l ∈ ls, z ∈ l) → ∃ l ∈ mergePairs ls, z ∈ l
  | [], ⟨_, h, _⟩ => by cases h
  | [a], ⟨l, hl, hz⟩ => ⟨l, hl, hz⟩
  | a :: b :: rest, ⟨l, hl, hz⟩ => by
    rcases List.mem_cons.mp hl with h1 | hl'
    · subst h1
      exact ⟨mergeDedup l b, List.mem_cons_self, mem_mergeDedup (Or.inl hz)⟩
    · rcases List.mem_cons.mp hl' with h2 | hl''
      · subst h2
        exact ⟨mergeDedup a l, List.mem_cons_self, mem_mergeDedup (Or.inr hz)⟩
      · obtain ⟨l', hl'm, hz'⟩ := mem_mergePairs ⟨l, hl'', hz⟩
        exact ⟨l', List.mem_cons_of_mem _ hl'm, hz'⟩

/-- Exact membership characterization for `mergePairs`. -/
theorem mem_mergePairs_iff {z : Nat} :
    ∀ {ls : List (List Nat)}, (∃ l ∈ mergePairs ls, z ∈ l) ↔ (∃ l ∈ ls, z ∈ l)
  | [] => ⟨fun ⟨_, h, _⟩ => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | [a] => Iff.rfl
  | a :: b :: rest => by
    constructor
    · rintro ⟨l, hl, hz⟩
      rcases List.mem_cons.mp hl with rfl | hl'
      · rcases mem_mergeDedup_iff.mp hz with ha | hb
        · exact ⟨a, List.mem_cons_self, ha⟩
        · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hb⟩
      · obtain ⟨l', hl'm, hz'⟩ := mem_mergePairs_iff.mp ⟨l, hl', hz⟩
        exact ⟨l', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl'm), hz'⟩
    · exact mem_mergePairs

def flattenLists : List (List Nat) → List Nat
  | [] => []
  | a :: rest => a ++ flattenLists rest

/-- Forward membership preservation for `flattenLists`. -/
theorem mem_flattenLists {z : Nat} :
    ∀ {ls : List (List Nat)}, (∃ l ∈ ls, z ∈ l) → z ∈ flattenLists ls
  | [], ⟨_, h, _⟩ => by cases h
  | a :: rest, ⟨l, hl, hz⟩ => by
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact List.mem_append_left _ hz
    · exact List.mem_append_right _ (mem_flattenLists ⟨l, hl', hz⟩)

/-- Exact membership characterization for `flattenLists`. -/
theorem mem_flattenLists_iff {z : Nat} :
    ∀ {ls : List (List Nat)}, z ∈ flattenLists ls ↔ ∃ l ∈ ls, z ∈ l
  | [] => ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | a :: rest => by
    constructor
    · intro h
      rcases List.mem_append.mp h with ha | hrest
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨l, hl, hz⟩ := mem_flattenLists_iff.mp hrest
        exact ⟨l, List.mem_cons_of_mem _ hl, hz⟩
    · exact mem_flattenLists

def mergeAllAux : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [a] => a
  | 0, ls => flattenLists ls
  | fuel + 1, ls => mergeAllAux fuel (mergePairs ls)

/-- Forward membership preservation for `mergeAllAux`. -/
theorem mem_mergeAllAux {z : Nat} :
    ∀ (fuel : Nat) (ls : List (List Nat)), (∃ l ∈ ls, z ∈ l) → z ∈ mergeAllAux fuel ls
  | _, [], ⟨_, h, _⟩ => by cases h
  | _, [a], ⟨l, hl, hz⟩ => by
    rcases List.mem_cons.mp hl with rfl | h'
    · simpa [mergeAllAux] using hz
    · cases h'
  | 0, a :: b :: rest, h => mem_flattenLists h
  | fuel + 1, a :: b :: rest, h =>
    mem_mergeAllAux fuel (mergePairs (a :: b :: rest)) (mem_mergePairs h)

/-- Exact membership characterization for `mergeAllAux`. -/
theorem mem_mergeAllAux_iff {z : Nat} :
    ∀ (fuel : Nat) (ls : List (List Nat)), z ∈ mergeAllAux fuel ls ↔ ∃ l ∈ ls, z ∈ l
  | _, [] => ⟨fun h => (by simp [mergeAllAux] at h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | _, [a] =>
    ⟨fun hz => ⟨a, List.mem_cons_self, by simpa [mergeAllAux] using hz⟩, mem_mergeAllAux _ [a]⟩
  | 0, a :: b :: rest => mem_flattenLists_iff
  | fuel + 1, a :: b :: rest =>
    (mem_mergeAllAux_iff fuel (mergePairs (a :: b :: rest))).trans mem_mergePairs_iff

def stepPairsSparse (K : Nat) (a : Bool) : List Nat → List (List Nat)
  | [] => []
  | r :: rs =>
    let y0 := stripStep K a false r
    let y1 := stripStep K a true r
    let pair := if y0 == y1 then [y0] else if y0 < y1 then [y0, y1] else [y1, y0]
    pair :: stepPairsSparse K a rs

private theorem mem_stepPairsSparse {K : Nat} {a : Bool} {r : Nat} (z : Bool) :
    ∀ {rs : List Nat}, r ∈ rs → ∃ l ∈ stepPairsSparse K a rs, stripStep K a z r ∈ l
  | [], h => by cases h
  | r0 :: rs, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · refine ⟨_, List.mem_cons_self, ?_⟩
      split
      · rename_i heq
        cases z
        · exact List.mem_cons_self
        · rw [← beq_iff_eq.mp heq]; exact List.mem_cons_self
      · split <;> cases z <;> simp
    · obtain ⟨l, hl, hm⟩ := mem_stepPairsSparse z h'
      exact ⟨l, List.mem_cons_of_mem _ hl, hm⟩

def imageSparse (K : Nat) (a : Bool) (rs : List Nat) : List Nat :=
  mergeAllAux 12 (stepPairsSparse K a rs)

private theorem mem_imageSparse {K : Nat} {a : Bool} {rs : List Nat} {r : Nat}
    (hr : r ∈ rs) (z : Bool) : stripStep K a z r ∈ imageSparse K a rs :=
  mem_mergeAllAux 12 _ (mem_stepPairsSparse z hr)

def applyWordSparse (K : Nat) : List Bool → List Nat → List Nat
  | [], rs => rs
  | a :: u, rs => applyWordSparse K u (imageSparse K a rs)

private theorem enc_applyWordSparse {x : Int → Bool} {K : Nat} {j : Int} :
    ∀ (u : List Bool) (t r : Nat) (rs : List Nat),
      Rule30FiniteStrips.Enc x K t j r → r ∈ rs →
      (∀ s, s < u.length → evol x (t + s) j = u.getD s false) →
      ∃ r', Rule30FiniteStrips.Enc x K (t + u.length) j r' ∧ r' ∈ applyWordSparse K u rs
  | [], t, r, rs, he, hr, _ => ⟨r, by simpa using he, hr⟩
  | a :: u, t, r, rs, he, hr, hu => by
    have ha : evol x t j = a := by simpa using hu 0 (by simp)
    have he1 := Rule30FiniteStrips.enc_step he
    rw [ha] at he1
    have hr1 : stripStep K a (evol x t (j + 1 + K)) r ∈ imageSparse K a rs :=
      mem_imageSparse hr _
    obtain ⟨r', he', hr'⟩ := enc_applyWordSparse u (t + 1) _ _ he1 hr1 (fun s hs => by
      have := hu (s + 1) (by simp; omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      simpa using this)
    refine ⟨r', ?_, hr'⟩
    rwa [show t + (a :: u).length = t + 1 + u.length by simp; omega]

/-! ### Pruned bitmask quantifier (reusing bitmask primitives from `Rule30StratifiedSemigroupLadders`) -/

/-- Pruned binary-tree universal quantifier over set bits of a bitmask `S` below `2 ^ d`. -/
def allMaskChunk (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, S => if S &&& 1 == 1 then p lo else true
  | d + 1, lo, S =>
    if S == 0 then true
    else
      let half := 2 ^ d
      allMaskChunk p d lo (S % (2 ^ half)) && allMaskChunk p d (lo + half) (S >>> half)

private theorem allMaskChunk_spec (p : Nat → Bool) :
    ∀ (d lo S r : Nat), r < 2 ^ d → S.testBit r = true →
      allMaskChunk p d lo S = true → p (lo + r) = true
  | 0, lo, S, r, hr, hS, hall => by
    have hr0 : r = 0 := by omega
    subst hr0
    unfold allMaskChunk at hall
    have hand : (S &&& 1) = 1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero => rw [Nat.testBit_and, hS]; decide
      | succ k' =>
        rw [Nat.testBit_and]
        have h1 : (1 : Nat).testBit (k' + 1) = false :=
          Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k' + 1) := Nat.le_self_pow (by omega) 2; omega)
        rw [h1, Bool.and_false]
    rw [hand, beq_self_eq_true, ite_eq_left rfl] at hall
    simpa using hall
  | d + 1, lo, S, r, hr, hS, hall => by
    unfold allMaskChunk at hall
    have hne : (S == 0) = false := by
      cases h0 : (S == 0)
      · rfl
      · have hS0 := beq_iff_eq.mp h0
        rw [hS0, Nat.zero_testBit] at hS
        exact Bool.noConfusion hS
    rw [hne, ite_eq_right (by decide)] at hall
    simp only [Bool.and_eq_true] at hall
    by_cases hlt : r < 2 ^ d
    · have hSm : (S % 2 ^ (2 ^ d)).testBit r = true := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]; exact hS
      exact allMaskChunk_spec p d lo (S % 2 ^ (2 ^ d)) r hlt hSm hall.1
    · have hge : 2 ^ d ≤ r := by omega
      have hlt' : r - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      have hSr : (S >>> (2 ^ d)).testBit (r - 2 ^ d) = true := by
        rw [Nat.testBit_shiftRight, show 2 ^ d + (r - 2 ^ d) = r by omega]; exact hS
      have hm := allMaskChunk_spec p d (lo + 2 ^ d) (S >>> (2 ^ d)) (r - 2 ^ d) hlt' hSr hall.2
      rwa [show lo + 2 ^ d + (r - 2 ^ d) = lo + r by omega] at hm

/-! ### Layered strip sets (`LSet`), prefix projection, and 4-child collapse -/

/-- A multi-layer strip set: dense bitmask at width `K0`, sparse `NatTree`s at `K0 + 2, K0 + 4, ...`. -/
structure LSet where
  base : Nat
  hi : List NatTree

def LSet.CovAt (x : Int → Bool) (K0 t : Nat) (j : Int) (S : LSet) : Prop :=
  S.base.testBit (Rule30FiniteStrips.encRow x t j K0) = true ∨
    ∃ (idx : Nat) (t_i : NatTree), S.hi[idx]? = some t_i ∧
      t_i.mem (Rule30FiniteStrips.encRow x t j (K0 + 2 * (idx + 1))) = true

private theorem encRow_mod_two_pow {x : Int → Bool} {t : Nat} {j : Int} {K' K : Nat}
    (hle : K' ≤ K) :
    Rule30FiniteStrips.encRow x t j K % 2 ^ K' = Rule30FiniteStrips.encRow x t j K' := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Rule30FiniteStrips.testBit_encRow, Rule30FiniteStrips.testBit_encRow]
  by_cases hk : k < K'
  · have hkK : k < K := by omega
    simp [hk, hkK]
  · simp [hk]

private theorem encRow_ext2 {x : Int → Bool} (t : Nat) (j : Int) (w : Nat) :
    let r := Rule30FiniteStrips.encRow x t j w
    Rule30FiniteStrips.encRow x t j (w + 2) = r ∨
    Rule30FiniteStrips.encRow x t j (w + 2) = (r ||| (1 <<< w)) ∨
    Rule30FiniteStrips.encRow x t j (w + 2) = (r ||| (2 <<< w)) ∨
    Rule30FiniteStrips.encRow x t j (w + 2) = (r ||| (3 <<< w)) := by
  dsimp only
  have hbit : ∀ (c : Nat),
      (∀ k, k < 2 → c.testBit k = evol x t (j + 1 + (w + k : Nat))) →
      c < 4 →
      Rule30FiniteStrips.encRow x t j (w + 2) = Rule30FiniteStrips.encRow x t j w ||| (c <<< w) := by
    intro c hc hclt
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Rule30FiniteStrips.testBit_encRow, Nat.testBit_or, Rule30FiniteStrips.testBit_encRow,
      Nat.testBit_shiftLeft]
    by_cases hkw : k < w
    · have hk2 : k < w + 2 := by omega
      have hge : ¬ (w ≤ k) := by omega
      simp [hkw, hk2, hge]
    · by_cases hk0 : k = w
      · subst hk0
        have := hc 0 (by omega)
        rw [show (k + 0 : Nat) = k by omega] at this
        simp [this]
      · by_cases hk1 : k = w + 1
        · subst hk1
          have := hc 1 (by omega)
          have hsub : w + 1 - w = 1 := by omega
          have hge : w ≤ w + 1 := by omega
          have hlt2 : w + 1 < w + 2 := by omega
          have hnw : ¬ (w + 1 < w) := by omega
          simp [hlt2, hnw, hge, hsub, this]
        · have hnw : ¬ (k < w) := by omega
          have hnw2 : ¬ (k < w + 2) := by omega
          have hge2 : 2 ≤ k - w := by omega
          have hpow4 : 2 ^ 2 ≤ 2 ^ (k - w) := Nat.pow_le_pow_right (by omega) hge2
          have hc0 : c.testBit (k - w) = false :=
            Nat.testBit_lt_two_pow (by omega)
          simp [hnw, hnw2, hc0]
  cases hb0 : evol x t (j + 1 + (w : Int)) <;> cases hb1 : evol x t (j + 1 + ((w + 1 : Nat) : Int))
  · left
    have := hbit 0 (fun k hk => by
      cases k with
      | zero => rw [Nat.add_zero, hb0]; decide
      | succ k' =>
        have hk' : k' = 0 := by omega
        subst hk'
        rw [show (w + (0 + 1) : Nat) = w + 1 by omega, hb1]; decide) (by omega)
    simpa using this
  · right; right; left
    exact hbit 2 (fun k hk => by
      cases k with
      | zero => rw [Nat.add_zero, hb0]; decide
      | succ k' =>
        have hk' : k' = 0 := by omega
        subst hk'
        rw [show (w + (0 + 1) : Nat) = w + 1 by omega, hb1]; decide) (by omega)
  · right; left
    exact hbit 1 (fun k hk => by
      cases k with
      | zero => rw [Nat.add_zero, hb0]; decide
      | succ k' =>
        have hk' : k' = 0 := by omega
        subst hk'
        rw [show (w + (0 + 1) : Nat) = w + 1 by omega, hb1]; decide) (by omega)
  · right; right; right
    exact hbit 3 (fun k hk => by
      cases k with
      | zero => rw [Nat.add_zero, hb0]; decide
      | succ k' =>
        have hk' : k' = 0 := by omega
        subst hk'
        rw [show (w + (0 + 1) : Nat) = w + 1 by omega, hb1]; decide) (by omega)

def covHi (K0 : Nat) (r : Nat) : Nat → List NatTree → Nat → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | rem + 1, t :: ts, idx =>
    t.mem (r % 2 ^ (K0 + 2 * (idx + 1))) || covHi K0 r rem ts (idx + 1)

def LSet.cov (K0 : Nat) (S : LSet) (layer : Nat) (r : Nat) : Bool :=
  S.base.testBit (r % 2 ^ K0) || covHi K0 r layer S.hi 0

private theorem covHi_sound {x : Int → Bool} {K0 t : Nat} {j : Int} {layer : Nat} :
    ∀ (rem : Nat) (ts : List NatTree) (idx : Nat),
      idx + rem ≤ layer →
      covHi K0 (Rule30FiniteStrips.encRow x t j (K0 + 2 * layer)) rem ts idx = true →
      ∃ (off : Nat) (t_i : NatTree), ts[off]? = some t_i ∧
        t_i.mem (Rule30FiniteStrips.encRow x t j (K0 + 2 * (idx + off + 1))) = true
  | 0, _, _, _, h => Bool.noConfusion h
  | _ + 1, [], _, _, h => Bool.noConfusion h
  | rem + 1, ti :: ts, idx, hle, h => by
    unfold covHi at h
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · rw [encRow_mod_two_pow (by omega)] at h1
      exact ⟨0, ti, rfl, by simpa using h1⟩
    · obtain ⟨off, t_i, hget, hmem⟩ := covHi_sound rem ts (idx + 1) (by omega) h2
      refine ⟨off + 1, t_i, hget, ?_⟩
      rwa [show idx + (off + 1) + 1 = idx + 1 + off + 1 by omega]

private theorem LSet.cov_sound {x : Int → Bool} {K0 t : Nat} {j : Int} {S : LSet} {layer : Nat}
    (h : S.cov K0 layer (Rule30FiniteStrips.encRow x t j (K0 + 2 * layer)) = true) :
    LSet.CovAt x K0 t j S := by
  unfold LSet.cov at h
  rcases Bool.or_eq_true_iff.mp h with h0 | hhi
  · rw [encRow_mod_two_pow (by omega)] at h0
    exact Or.inl h0
  · obtain ⟨off, t_i, hget, hmem⟩ := covHi_sound layer S.hi 0 (by omega) hhi
    simp only [Nat.zero_add] at hmem
    exact Or.inr ⟨off, t_i, hget, hmem⟩

def coveredBy2 (K0 : Nat) (A B : LSet) : Nat → Nat → Nat → Bool
  | 0, layer, r => A.cov K0 layer r || B.cov K0 layer r
  | fuel + 1, layer, r =>
    A.cov K0 layer r || B.cov K0 layer r ||
      (let w := K0 + 2 * layer
       coveredBy2 K0 A B fuel (layer + 1) r &&
       coveredBy2 K0 A B fuel (layer + 1) (r ||| (1 <<< w)) &&
       coveredBy2 K0 A B fuel (layer + 1) (r ||| (2 <<< w)) &&
       coveredBy2 K0 A B fuel (layer + 1) (r ||| (3 <<< w)))

private theorem coveredBy2_sound {x : Int → Bool} {K0 t : Nat} {j : Int} {A B : LSet} :
    ∀ (fuel layer : Nat),
      coveredBy2 K0 A B fuel layer (Rule30FiniteStrips.encRow x t j (K0 + 2 * layer)) = true →
      LSet.CovAt x K0 t j A ∨ LSet.CovAt x K0 t j B
  | 0, layer, h => by
    unfold coveredBy2 at h
    rcases Bool.or_eq_true_iff.mp h with hA | hB
    · exact Or.inl (LSet.cov_sound hA)
    · exact Or.inr (LSet.cov_sound hB)
  | fuel + 1, layer, h => by
    unfold coveredBy2 at h
    rcases Bool.or_eq_true_iff.mp h with hAB | h4
    · rcases Bool.or_eq_true_iff.mp hAB with hA | hB
      · exact Or.inl (LSet.cov_sound hA)
      · exact Or.inr (LSet.cov_sound hB)
    · dsimp only at h4
      simp only [Bool.and_eq_true] at h4
      obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := h4
      have hext := encRow_ext2 (x := x) t j (K0 + 2 * layer)
      have hw : K0 + 2 * layer + 2 = K0 + 2 * (layer + 1) := by omega
      rw [hw] at hext
      rcases hext with h0 | h1 | h2 | h3
      · rw [← h0] at hc0; exact coveredBy2_sound fuel (layer + 1) hc0
      · rw [← h1] at hc1; exact coveredBy2_sound fuel (layer + 1) hc1
      · rw [← h2] at hc2; exact coveredBy2_sound fuel (layer + 1) hc2
      · rw [← h3] at hc3; exact coveredBy2_sound fuel (layer + 1) hc3

/-! ### Self-latching, sparse/bitmask latch walks, and multi-layer `T_0`-closure -/

def latchWalkFast (K : Nat) : List Bool → List Bool → Nat → Bool
  | [], [], S => colConstFast K S true
  | c :: cs, m :: ms, S =>
    (if c then m == true else colConstFast K S m) && latchWalkFast K cs ms (imageFast K c S)
  | _, _, _ => false

private theorem latchWalkFast_sound {x : Int → Bool} {K : Nat} {j : Int} (hK : 1 ≤ K) :
    ∀ (cs ms : List Bool) (t r S : Nat),
      latchWalkFast K cs ms S = true →
      Rule30FiniteStrips.Enc x K t j r → S.testBit r = true →
      (∀ s, s < cs.length → evol x (t + s) j = cs.getD s false) →
      (∀ s, s < cs.length → Rule30FiniteMaskedJen.orCol x j (t + s) = ms.getD s false) ∧
        evol x (t + cs.length) (j + 1) = true
  | [], [], t, r, S, hchk, he, hS, _ => by
    refine ⟨fun _ hs => absurd hs (Nat.not_lt_zero _), ?_⟩
    have hb : r.testBit 0 = true := colConstFast_spec hK hchk he.1 hS
    have h0 := he.2 0 (by omega)
    rw [show (j + 1 + ((0 : Nat) : Int)) = j + 1 by omega] at h0
    simpa [← h0] using hb
  | c :: cs, m :: ms, t, r, S, hchk, he, hS, hdrv => by
    simp only [latchWalkFast, Bool.and_eq_true] at hchk
    have hc0 : evol x t j = c := by simpa using hdrv 0 (by simp)
    have hor0 : Rule30FiniteMaskedJen.orCol x j t = m := by
      unfold Rule30FiniteMaskedJen.orCol
      rw [hc0]
      cases c
      · have hb : r.testBit 0 = m := colConstFast_spec hK hchk.1 he.1 hS
        have h0 := he.2 0 (by omega)
        rw [show (j + 1 + ((0 : Nat) : Int)) = j + 1 by omega] at h0
        simp [← h0, hb]
      · simp [beq_iff_eq.mp hchk.1]
    have he1 := Rule30FiniteStrips.enc_step he
    rw [hc0] at he1
    have hS1 : (imageFast K c S).testBit (stripStep K c (evol x t (j + 1 + K)) r) = true :=
      mem_imageFast he.1 hS _
    have ih := latchWalkFast_sound hK cs ms (t + 1) _ _ hchk.2 he1 hS1 (fun s hs => by
      have := hdrv (s + 1) (by simp; omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      simpa using this)
    refine ⟨fun s hs => ?_, ?_⟩
    · cases s with
      | zero => simpa using hor0
      | succ s' =>
        have := ih.1 s' (by simp at hs; omega)
        rw [show t + 1 + s' = t + (s' + 1) by omega] at this
        simpa using this
    · have := ih.2
      rwa [show t + (c :: cs).length = t + 1 + cs.length by simp; omega]
  | [], _ :: _, _, _, _, hchk, _, _, _ => by simp [latchWalkFast] at hchk
  | _ :: _, [], _, _, _, hchk, _, _, _ => by simp [latchWalkFast] at hchk

def latchWalkSparse (K : Nat) : List Bool → List Bool → List Nat → Bool
  | [], [], rs => rs.all (fun r => r.testBit 0 == true)
  | c :: cs, m :: ms, rs =>
    (if c then m == true else rs.all (fun r => r.testBit 0 == m)) &&
      latchWalkSparse K cs ms (imageSparse K c rs)
  | _, _, _ => false

private theorem latchWalkSparse_sound {x : Int → Bool} {K : Nat} {j : Int} (hK : 1 ≤ K) :
    ∀ (cs ms : List Bool) (t r : Nat) (rs : List Nat),
      latchWalkSparse K cs ms rs = true →
      Rule30FiniteStrips.Enc x K t j r → r ∈ rs →
      (∀ s, s < cs.length → evol x (t + s) j = cs.getD s false) →
      (∀ s, s < cs.length → Rule30FiniteMaskedJen.orCol x j (t + s) = ms.getD s false) ∧
        evol x (t + cs.length) (j + 1) = true
  | [], [], t, r, rs, hchk, he, hr, _ => by
    refine ⟨fun _ hs => absurd hs (Nat.not_lt_zero _), ?_⟩
    have hb : r.testBit 0 = true := beq_iff_eq.mp (List.all_eq_true.mp hchk r hr)
    have h0 := he.2 0 (by omega)
    rw [show (j + 1 + ((0 : Nat) : Int)) = j + 1 by omega] at h0
    simpa [← h0] using hb
  | c :: cs, m :: ms, t, r, rs, hchk, he, hr, hdrv => by
    simp only [latchWalkSparse, Bool.and_eq_true] at hchk
    have hc0 : evol x t j = c := by simpa using hdrv 0 (by simp)
    have hor0 : Rule30FiniteMaskedJen.orCol x j t = m := by
      unfold Rule30FiniteMaskedJen.orCol
      rw [hc0]
      cases c
      · have hb : r.testBit 0 = m := beq_iff_eq.mp (List.all_eq_true.mp hchk.1 r hr)
        have h0 := he.2 0 (by omega)
        rw [show (j + 1 + ((0 : Nat) : Int)) = j + 1 by omega] at h0
        simp [← h0, hb]
      · simp [beq_iff_eq.mp hchk.1]
    have he1 := Rule30FiniteStrips.enc_step he
    rw [hc0] at he1
    have hr1 : stripStep K c (evol x t (j + 1 + K)) r ∈ imageSparse K c rs :=
      mem_imageSparse hr _
    have ih := latchWalkSparse_sound hK cs ms (t + 1) _ _ hchk.2 he1 hr1 (fun s hs => by
      have := hdrv (s + 1) (by simp; omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      simpa using this)
    refine ⟨fun s hs => ?_, ?_⟩
    · cases s with
      | zero => simpa using hor0
      | succ s' =>
        have := ih.1 s' (by simp at hs; omega)
        rw [show t + 1 + s' = t + (s' + 1) by omega] at this
        simpa using this
    · have := ih.2
      rwa [show t + (c :: cs).length = t + 1 + cs.length by simp; omega]
  | [], _ :: _, _, _, _, hchk, _, _, _ => by simp [latchWalkSparse] at hchk
  | _ :: _, [], _, _, _, hchk, _, _, _ => by simp [latchWalkSparse] at hchk

/-! ### Multi-layer `LSet` checks and soundness -/

def allHiAux (f : Nat → NatTree → Bool) : Nat → List NatTree → Bool
  | _, [] => true
  | idx, t :: ts => f idx t && allHiAux f (idx + 1) ts

private theorem allHiAux_spec {f : Nat → NatTree → Bool} :
    ∀ (idx : Nat) (ts : List NatTree) (off : Nat) (ti : NatTree),
      allHiAux f idx ts = true → ts[off]? = some ti → f (idx + off) ti = true
  | _, [], _, _, _, hget => by cases hget
  | idx, t :: ts, 0, ti, hall, hget => by
    simp only [allHiAux, Bool.and_eq_true] at hall
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simpa using hall.1
  | idx, _ :: ts, off + 1, ti, hall, hget => by
    simp only [allHiAux, Bool.and_eq_true] at hall
    simp only [List.getElem?_cons_succ] at hget
    have := allHiAux_spec (idx + 1) ts off ti hall.2 hget
    rwa [show idx + 1 + off = idx + (off + 1) by omega] at this

def lsetT0Closed (K0 : Nat) (Z : LSet) : Bool :=
  maskSub (imageFast K0 false Z.base) Z.base &&
    allHiAux (fun idx t =>
      let K := K0 + 2 * (idx + 1)
      t.all (fun r =>
        Z.cov K0 (idx + 1) (stripStep K false false r) &&
        Z.cov K0 (idx + 1) (stripStep K false true r))) 0 Z.hi

private theorem enc_unique {x : Int → Bool} {K t : Nat} {j : Int} {r1 r2 : Nat}
    (h1 : Rule30FiniteStrips.Enc x K t j r1) (h2 : Rule30FiniteStrips.Enc x K t j r2) : r1 = r2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < K
  · rw [h1.2 k hk, h2.2 k hk]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1.1 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2.1 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))]

private theorem lsetT0Closed_step {x : Int → Bool} {K0 t : Nat} {j : Int} {Z : LSet}
    (hZ : lsetT0Closed K0 Z = true)
    (hcov : LSet.CovAt x K0 t j Z) (h0 : evol x t j = false) :
    LSet.CovAt x K0 (t + 1) j Z := by
  simp only [lsetT0Closed, Bool.and_eq_true] at hZ
  rcases hcov with hbase | ⟨idx, ti, hget, hmem⟩
  · have he := Rule30FiniteStrips.enc_encRow (x := x) K0 t j
    have he1 := Rule30FiniteStrips.enc_step he
    rw [h0] at he1
    have heq := enc_unique he1 (Rule30FiniteStrips.enc_encRow (x := x) K0 (t + 1) j)
    have him := mem_imageFast (a := false) he.1 hbase (evol x t (j + 1 + K0))
    rw [heq] at him
    exact Or.inl (maskSub_spec hZ.1 him)
  · have hall := allHiAux_spec 0 Z.hi idx ti hZ.2 hget
    simp only [Nat.zero_add] at hall
    have hp := NatTree.all_spec hall hmem
    simp only [Bool.and_eq_true] at hp
    let K := K0 + 2 * (idx + 1)
    have he := Rule30FiniteStrips.enc_encRow (x := x) K t j
    have he1 := Rule30FiniteStrips.enc_step he
    rw [h0] at he1
    have heq := enc_unique he1 (Rule30FiniteStrips.enc_encRow (x := x) K (t + 1) j)
    cases hb : evol x t (j + 1 + K)
    · rw [hb] at heq
      have hcov1 := hp.1
      rw [heq] at hcov1
      exact LSet.cov_sound hcov1
    · rw [hb] at heq
      have hcov1 := hp.2
      rw [heq] at hcov1
      exact LSet.cov_sound hcov1

private theorem lsetT0Closed_iter {x : Int → Bool} {K0 : Nat} {j : Int} {Z : LSet}
    (hZ : lsetT0Closed K0 Z = true) :
    ∀ (m t : Nat), LSet.CovAt x K0 t j Z →
      (∀ s, s < m → evol x (t + s) j = false) →
      LSet.CovAt x K0 (t + m) j Z
  | 0, t, hcov, _ => by simpa using hcov
  | m + 1, t, hcov, h0 => by
    have h00 : evol x t j = false := by simpa using h0 0 (by omega)
    have hcov1 := lsetT0Closed_step hZ hcov h00
    have ih := lsetT0Closed_iter hZ m (t + 1) hcov1 (fun s hs => by
      have := h0 (s + 1) (by omega)
      rwa [show t + (s + 1) = t + 1 + s by omega] at this)
    rwa [show t + 1 + m = t + (m + 1) by omega] at ih

def lsetSub (K0 : Nat) (A B : LSet) : Bool :=
  maskSub A.base B.base &&
    allHiAux (fun idx t => t.all (fun r => B.cov K0 (idx + 1) r)) 0 A.hi

private theorem lsetSub_sound {x : Int → Bool} {K0 t : Nat} {j : Int} {A B : LSet}
    (h : lsetSub K0 A B = true) (hA : LSet.CovAt x K0 t j A) : LSet.CovAt x K0 t j B := by
  simp only [lsetSub, Bool.and_eq_true] at h
  rcases hA with hb | ⟨idx, ti, hget, hmem⟩
  · exact Or.inl (maskSub_spec h.1 hb)
  · have hall := allHiAux_spec 0 A.hi idx ti h.2 hget
    simp only [Nat.zero_add] at hall
    exact LSet.cov_sound (NatTree.all_spec hall hmem)

def lsetCoveredBy2 (K0 maxLayer : Nat) (Target A B : LSet) : Bool :=
  allMaskChunk (fun r => coveredBy2 K0 A B maxLayer 0 r) K0 0
      (maskDiff K0 Target.base (A.base ||| B.base)) &&
    allHiAux (fun idx t =>
      t.all (fun r => coveredBy2 K0 A B (maxLayer - (idx + 1)) (idx + 1) r)) 0 Target.hi

private theorem lsetCoveredBy2_sound {x : Int → Bool} {K0 maxLayer t : Nat} {j : Int}
    {Target A B : LSet} (h : lsetCoveredBy2 K0 maxLayer Target A B = true)
    (hT : LSet.CovAt x K0 t j Target) :
    LSet.CovAt x K0 t j A ∨ LSet.CovAt x K0 t j B := by
  simp only [lsetCoveredBy2, Bool.and_eq_true] at h
  rcases hT with hb | ⟨idx, ti, hget, hmem⟩
  · cases hA : A.base.testBit (Rule30FiniteStrips.encRow x t j K0)
    · cases hB : B.base.testBit (Rule30FiniteStrips.encRow x t j K0)
      · have hAB : (A.base ||| B.base).testBit (Rule30FiniteStrips.encRow x t j K0) = false := by
          rw [Nat.testBit_or, hA, hB]; rfl
        have he := Rule30FiniteStrips.enc_encRow (x := x) K0 t j
        have hdiff := maskDiff_testBit he.1 hb hAB
        have hcb := allMaskChunk_spec _ K0 0 _ _ he.1 hdiff h.1
        simp only [Nat.zero_add] at hcb
        exact coveredBy2_sound maxLayer 0 (by simpa using hcb)
      · exact Or.inr (Or.inl hB)
    · exact Or.inl (Or.inl hA)
  · have hall := allHiAux_spec 0 Target.hi idx ti h.2 hget
    simp only [Nat.zero_add] at hall
    exact coveredBy2_sound (maxLayer - (idx + 1)) (idx + 1) (NatTree.all_spec hall hmem)

def lsetApplyWordSub (K0 : Nat) (w : List Bool) (D Zt : LSet) : Bool :=
  maskSub (applyWordFast K0 w D.base) Zt.base &&
    allHiAux (fun idx t =>
      let K := K0 + 2 * (idx + 1)
      (applyWordSparse K w t.toList).all (fun y => Zt.cov K0 (idx + 1) y)) 0 D.hi

private theorem lsetApplyWordSub_sound {x : Int → Bool} {K0 t : Nat} {j : Int}
    {w : List Bool} {D Zt : LSet}
    (h : lsetApplyWordSub K0 w D Zt = true)
    (hD : LSet.CovAt x K0 t j D)
    (hw : ∀ s, s < w.length → evol x (t + s) j = w.getD s false) :
    LSet.CovAt x K0 (t + w.length) j Zt := by
  simp only [lsetApplyWordSub, Bool.and_eq_true] at h
  rcases hD with hb | ⟨idx, ti, hget, hmem⟩
  · have he := Rule30FiniteStrips.enc_encRow (x := x) K0 t j
    obtain ⟨r', he', hS'⟩ := enc_applyWordFast w t _ D.base he hb hw
    have heq := enc_unique he' (Rule30FiniteStrips.enc_encRow (x := x) K0 (t + w.length) j)
    rw [heq] at hS'
    exact Or.inl (maskSub_spec h.1 hS')
  · have hall := allHiAux_spec 0 D.hi idx ti h.2 hget
    simp only [Nat.zero_add] at hall
    let K := K0 + 2 * (idx + 1)
    have he := Rule30FiniteStrips.enc_encRow (x := x) K t j
    obtain ⟨r', he', hr'⟩ := enc_applyWordSparse w t _ ti.toList he (NatTree.mem_toList hmem) hw
    have heq := enc_unique he' (Rule30FiniteStrips.enc_encRow (x := x) K (t + w.length) j)
    have hcov := List.all_eq_true.mp hall r' hr'
    rw [heq] at hcov
    exact LSet.cov_sound hcov

def lsetLatchWalk (K0 : Nat) (cs ms : List Bool) (D : LSet) : Bool :=
  latchWalkFast K0 cs ms D.base &&
    allHiAux (fun idx t =>
      latchWalkSparse (K0 + 2 * (idx + 1)) cs ms t.toList) 0 D.hi

private theorem lsetLatchWalk_sound {x : Int → Bool} {K0 t : Nat} {j : Int} (hK0 : 1 ≤ K0)
    {cs ms : List Bool} {D : LSet}
    (h : lsetLatchWalk K0 cs ms D = true)
    (hD : LSet.CovAt x K0 t j D)
    (hdrv : ∀ s, s < cs.length → evol x (t + s) j = cs.getD s false) :
    (∀ s, s < cs.length → Rule30FiniteMaskedJen.orCol x j (t + s) = ms.getD s false) ∧
      evol x (t + cs.length) (j + 1) = true := by
  simp only [lsetLatchWalk, Bool.and_eq_true] at h
  rcases hD with hb | ⟨idx, ti, hget, hmem⟩
  · exact latchWalkFast_sound hK0 cs ms t _ D.base h.1
      (Rule30FiniteStrips.enc_encRow (x := x) K0 t j) hb hdrv
  · have hwalk := allHiAux_spec 0 D.hi idx ti h.2 hget
    simp only [Nat.zero_add] at hwalk
    exact latchWalkSparse_sound (by omega) cs ms t _ ti.toList hwalk
      (Rule30FiniteStrips.enc_encRow (x := x) (K0 + 2 * (idx + 1)) t j)
      (NatTree.mem_toList hmem) hdrv

/-! ### Multi-Layer Stratified Ladder Checker & Main Soundness Theorem -/

/-- One layer of a multi-layer stratified semigroup ladder. -/
structure MLStep where
  isSink : Bool
  g : Nat
  mask : List Bool
  D : LSet
  R : LSet
  Z : LSet

def mlStepOk (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat)
    (Rprev Zprev : LSet) (st : MLStep) : Bool :=
  let w := u ++ List.replicate q0 false
  lsetCoveredBy2 K0 maxLayer st.R Rprev st.D &&
  lsetSub K0 st.Z st.R &&
  lsetT0Closed K0 st.Z &&
  if st.isSink then
    decide (st.g ≤ q0) &&
    lsetLatchWalk K0 (u ++ List.replicate st.g false) st.mask st.D &&
    lsetApplyWordSub K0 w st.D st.Z
  else
    lsetApplyWordSub K0 w st.D Zprev

def mlLadderOkAux (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat) :
    LSet → LSet → List MLStep → Bool
  | Rcur, _, [] => Rcur.base == fullSet K0
  | Rcur, Zcur, st :: rest =>
    mlStepOk K0 maxLayer u q0 Rcur Zcur st && mlLadderOkAux K0 maxLayer u q0 st.R st.Z rest

/-- Kernel-decidable verifier for a complete multi-layer stratified semigroup ladder. -/
def mlLadderOk (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat) (steps : List MLStep) : Bool :=
  decide (1 ≤ K0) && decide (1 ≤ q0) &&
    mlLadderOkAux K0 maxLayer u q0 { base := 0, hi := [] } { base := 0, hi := [] } steps

theorem mlLadderOkAux_nil (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat) (Rcur Zcur : LSet)
    (h : (Rcur.base == fullSet K0) = true) :
    mlLadderOkAux K0 maxLayer u q0 Rcur Zcur [] = true := h

theorem mlLadderOkAux_cons (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat)
    (Rcur Zcur : LSet) (st : MLStep) (rest : List MLStep)
    (h1 : mlStepOk K0 maxLayer u q0 Rcur Zcur st = true)
    (h2 : mlLadderOkAux K0 maxLayer u q0 st.R st.Z rest = true) :
    mlLadderOkAux K0 maxLayer u q0 Rcur Zcur (st :: rest) = true := by
  simp [mlLadderOkAux, h1, h2]

theorem mlLadderOk_intro (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat) (steps : List MLStep)
    (hK : 1 ≤ K0) (hq : 1 ≤ q0)
    (haux : mlLadderOkAux K0 maxLayer u q0 { base := 0, hi := [] } { base := 0, hi := [] } steps = true) :
    mlLadderOk K0 maxLayer u q0 steps = true := by
  simp [mlLadderOk, hK, hq, haux]

theorem mlStepOk_trans_intro (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat)
    (Rprev Zprev : LSet) (st : MLStep) (hns : st.isSink = false)
    (h1 : lsetCoveredBy2 K0 maxLayer st.R Rprev st.D = true)
    (h2 : lsetSub K0 st.Z st.R = true)
    (h3 : lsetT0Closed K0 st.Z = true)
    (h4 : lsetApplyWordSub K0 (u ++ List.replicate q0 false) st.D Zprev = true) :
    mlStepOk K0 maxLayer u q0 Rprev Zprev st = true := by
  simp [mlStepOk, hns, h1, h2, h3, h4]

theorem mlStepOk_sink_intro (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat)
    (Rprev Zprev : LSet) (st : MLStep) (hs : st.isSink = true)
    (h1 : lsetCoveredBy2 K0 maxLayer st.R Rprev st.D = true)
    (h2 : lsetSub K0 st.Z st.R = true)
    (h3 : lsetT0Closed K0 st.Z = true)
    (h4 : st.g ≤ q0)
    (h5 : lsetLatchWalk K0 (u ++ List.replicate st.g false) st.mask st.D = true)
    (h6 : lsetApplyWordSub K0 (u ++ List.replicate q0 false) st.D st.Z = true) :
    mlStepOk K0 maxLayer u q0 Rprev Zprev st = true := by
  simp [mlStepOk, hs, h1, h2, h3, h4, h5, h6]

private theorem getD_append_rep {u : List Bool} {q s : Nat} (hs : s < u.length + q) :
    (u ++ List.replicate q false).getD s false =
      if s < u.length then u.getD s false else false := by
  by_cases hsu : s < u.length
  · simp [hsu, List.getD_eq_getElem?_getD, List.getElem?_append_left hsu]
  · simp only [hsu, ite_false, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_of_not_lt hsu)]
    have hlt : s - u.length < q := by omega
    rw [List.getElem?_replicate]
    simp [hlt]

private theorem getD_rep_append {u : List Bool} {q s : Nat} (_hs : s < q + u.length) :
    (List.replicate q false ++ u).getD s false =
      if s < q then false else u.getD (s - q) false := by
  by_cases hsq : s < q
  · simp only [hsq, ite_true, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [hsq]
  · simp only [hsq, ite_false, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega)]
    simp

private theorem eventuallyWord_zeroPrefix_to_suffix {x : Int → Bool} {j : Int}
    {u : List Bool} {q : Nat}
    (h : Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ u)) :
    Rule30FiniteStrips.EventuallyWord x j (u ++ List.replicate q false) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T + q, fun t ht => ?_⟩
  have h1 := hT t (by omega)
  have hlen1 : (List.replicate q false ++ u).length = q + u.length := by simp
  have hlen2 : (u ++ List.replicate q false).length = u.length + q := by simp
  rw [hlen1] at h1
  rw [hlen2]
  by_cases hP : u.length + q = 0
  · have hq0 : q = 0 := by omega
    have hu0 : u.length = 0 := by omega
    subst hq0
    have : u = [] := List.eq_nil_of_length_eq_zero hu0
    subst this
    simpa using h1
  · have hPpos : 0 < u.length + q := by omega
    let P := u.length + q
    let r := (t - (T + q)) % P
    have hr : r < P := Nat.mod_lt _ hPpos
    have hmod : (t - T) % (q + u.length) = (r + q) % P := by
      have hsub : t - T = (t - (T + q)) + q := by omega
      rw [show q + u.length = P by omega, hsub]
      change ((t - (T + q)) + q) % P = ((t - (T + q)) % P + q) % P
      rw [Nat.add_mod (t - (T + q)) q P, Nat.add_mod ((t - (T + q)) % P) q P, Nat.mod_mod]
    have hlt_rq : (r + q) % P < q + u.length := by
      have hlt : (r + q) % P < P := Nat.mod_lt (r + q) hPpos
      omega
    change evol x t j = (u ++ List.replicate q false).getD r false
    rw [h1, hmod, getD_append_rep hr, getD_rep_append hlt_rq]
    by_cases hru : r < u.length
    · have hlt : r + q < P := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hnq : ¬ (r + q < q) := by omega
      simp [hru, hnq]
    · have hwrap : (r + q) % P = r - u.length := by
        have heq : r + q = (r - u.length) + P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hwrap]
      have hltq : r - u.length < q := by omega
      simp [hru, hltq]

private theorem mlLadder_aux_sound {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    {j : Int} {K0 maxLayer : Nat} (hK0 : 1 ≤ K0) {u : List Bool} {q0 q : Nat}
    (hq0 : 1 ≤ q0) (hq : q0 ≤ q) {T : Nat}
    (hper : ∀ t, T ≤ t → evol x t j = (u ++ List.replicate q false).getD ((t - T) % (u.length + q)) false) :
    ∀ (steps : List MLStep) (Rcur Zcur : LSet),
      lsetT0Closed K0 Zcur = true →
      lsetSub K0 Zcur Rcur = true →
      mlLadderOkAux K0 maxLayer u q0 Rcur Zcur steps = true →
      (∀ n, ¬ LSet.CovAt x K0 (T + n * (u.length + q)) j Rcur) →
      False
  | [], Rcur, _, _, _, hok, hR => by
    have heq : Rcur.base = fullSet K0 := beq_iff_eq.mp hok
    have h0 := hR 0
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    apply h0
    left
    rw [heq, fullSet_testBit (Rule30FiniteStrips.enc_encRow (x := x) K0 T j).1]
  | st :: rest, Rcur, Zcur, hZcur_closed, hZcur_sub, hok, hR => by
    simp only [mlLadderOkAux, Bool.and_eq_true] at hok
    obtain ⟨hst, hrest⟩ := hok
    simp only [mlStepOk, Bool.and_eq_true] at hst
    obtain ⟨⟨⟨hcov2, hZsub⟩, hZclosed⟩, hbranch⟩ := hst
    let P := u.length + q
    have hPpos : 0 < P := by omega
    have hblock : ∀ (n s : Nat), s < P →
        evol x (T + n * P + s) j = (u ++ List.replicate q false).getD s false := by
      intro n s hs
      rw [hper (T + n * P + s) (by omega)]
      have hsub : T + n * P + s - T = s + n * P := by omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    have hD_of_R : ∀ (n : Nat), LSet.CovAt x K0 (T + n * P) j st.R →
        LSet.CovAt x K0 (T + n * P) j st.D := by
      intro n hstR
      rcases lsetCoveredBy2_sound hcov2 hstR with hprev | hD
      · exact False.elim (hR n hprev)
      · exact hD
    have hstep_drop : ∀ (n : Nat),
        LSet.CovAt x K0 (T + n * P) j st.R →
        LSet.CovAt x K0 (T + (n + 1) * P) j (if st.isSink then st.Z else Zcur) := by
      intro n hnR
      have hDn := hD_of_R n hnR
      have hwlen : (u ++ List.replicate q0 false).length = u.length + q0 := by simp
      have hdrv_w : ∀ s, s < (u ++ List.replicate q0 false).length →
          evol x (T + n * P + s) j = (u ++ List.replicate q0 false).getD s false := by
        intro s hs
        rw [hwlen] at hs
        rw [hblock n s (by omega), getD_append_rep (by omega), getD_append_rep (by omega)]
      have hrem : ∀ s, s < q - q0 → evol x (T + n * P + (u.length + q0) + s) j = false := by
        intro s hs
        rw [show T + n * P + (u.length + q0) + s = T + n * P + (u.length + q0 + s) by omega,
          hblock n (u.length + q0 + s) (by omega), getD_append_rep (by omega)]
        simp [show ¬ (u.length + q0 + s < u.length) by omega]
      have ht2 : T + n * P + (u.length + q0) + (q - q0) = T + (n + 1) * P := by
        rw [Nat.succ_mul]; omega
      cases hsink : st.isSink
      · rw [hsink] at hbranch
        simp only [Bool.false_eq_true, ite_false] at hbranch ⊢
        have h1 := lsetApplyWordSub_sound hbranch hDn hdrv_w
        rw [hwlen] at h1
        have h2 := lsetT0Closed_iter hZcur_closed (q - q0) _ h1 hrem
        rwa [ht2] at h2
      · rw [hsink] at hbranch
        simp only [ite_true, Bool.and_eq_true] at hbranch ⊢
        have h1 := lsetApplyWordSub_sound hbranch.2 hDn hdrv_w
        rw [hwlen] at h1
        have h2 := lsetT0Closed_iter hZclosed (q - q0) _ h1 hrem
        rwa [ht2] at h2
    have hnot_stR : ∀ n, ¬ LSet.CovAt x K0 (T + n * P) j st.R := by
      intro n hn
      cases hsink : st.isSink
      · have hnext := hstep_drop n hn
        rw [hsink] at hnext
        simp only [Bool.false_eq_true, ite_false] at hnext
        exact hR (n + 1) (lsetSub_sound hZcur_sub hnext)
      · rw [hsink] at hbranch
        simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at hbranch
        obtain ⟨⟨hg, hlatch⟩, _⟩ := hbranch
        have hstay : ∀ k, LSet.CovAt x K0 (T + (n + k) * P) j st.R := by
          intro k
          induction k with
          | zero => simpa using hn
          | succ k ih =>
            have hnext := hstep_drop (n + k) ih
            rw [hsink] at hnext
            simp only [ite_true] at hnext
            rw [show n + (k + 1) = (n + k) + 1 by omega]
            exact lsetSub_sound hZsub hnext
        let f : Nat → Bool := fun s =>
          if s < u.length + st.g then st.mask.getD s false else true
        have hblock_or : ∀ (k s : Nat), s < P →
            Rule30FiniteMaskedJen.orCol x j (T + (n + k) * P + s) = f s := by
          intro k s hs
          have hDk := hD_of_R (n + k) (hstay k)
          have hglen : (u ++ List.replicate st.g false).length = u.length + st.g := by simp
          have hlw := lsetLatchWalk_sound hK0 hlatch hDk (fun s' hs' => by
            rw [hglen] at hs'
            rw [hblock (n + k) s' (by omega), getD_append_rep (by omega),
              getD_append_rep (by omega)])
          rw [hglen] at hlw
          dsimp only [f]
          by_cases hsg : s < u.length + st.g
          · simp only [hsg, ite_true]
            exact hlw.1 s hsg
          · simp only [hsg, ite_false]
            have hlat := latch_zero_iter (q - st.g) (T + (n + k) * P + (u.length + st.g)) hlw.2
              (fun s' hs' => by
                rw [show T + (n + k) * P + (u.length + st.g) + s' =
                  T + (n + k) * P + (u.length + st.g + s') by omega,
                  hblock (n + k) (u.length + st.g + s') (by omega), getD_append_rep (by omega)]
                simp [show ¬ (u.length + st.g + s' < u.length) by omega])
            have h1 := hlat.1 (s - (u.length + st.g)) (by omega)
            rwa [show T + (n + k) * P + (u.length + st.g) + (s - (u.length + st.g)) =
              T + (n + k) * P + s by omega] at h1
        have hor_form : ∀ t, T + n * P ≤ t →
            Rule30FiniteMaskedJen.orCol x j t = f ((t - (T + n * P)) % P) := by
          intro t ht
          let k := (t - (T + n * P)) / P
          let s := (t - (T + n * P)) % P
          have hs : s < P := Nat.mod_lt _ hPpos
          have ht_eq : T + (n + k) * P + s = t := by
            have hd : P * k + s = t - (T + n * P) := Nat.div_add_mod (t - (T + n * P)) P
            rw [Nat.add_mul, Nat.mul_comm k P]
            omega
          have := hblock_or k s hs
          rwa [ht_eq] at this
        have hcper : EventuallyPeriodic (fun t => evol x t j) := by
          refine ⟨T, P, hPpos, fun t ht => ?_⟩
          show evol x (t + P) j = evol x t j
          rw [hper t ht, hper (t + P) (by omega),
            show t + P - T = (t - T) + P by omega, Nat.add_mod_right]
        have horper : EventuallyPeriodic (Rule30FiniteMaskedJen.orCol x j) := by
          refine ⟨T + n * P, P, hPpos, fun t ht => ?_⟩
          show Rule30FiniteMaskedJen.orCol x j (t + P) = Rule30FiniteMaskedJen.orCol x j t
          rw [hor_form t ht, hor_form (t + P) (by omega),
            show t + P - (T + n * P) = (t - (T + n * P)) + P by omega, Nat.add_mod_right]
        exact Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero j hcper horper
    exact mlLadder_aux_sound hlo hzero hK0 hq0 hq hper rest st.R st.Z hZclosed hZsub hrest hnot_stR

/-- **Soundness of Multi-Layer Stratified Semigroup Ladders.**
If `mlLadderOk K0 maxLayer u q0 steps = true`, then for EVERY `q ≥ q0`, EVERY left-finite
Rule 30 configuration `x` (with a leftmost black cell `lo`), and EVERY column `j`,
column `j` cannot eventually read `0^q ++ u` from any transient. -/
theorem mlLadder_sound {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat) (steps : List MLStep)
    (hok : mlLadderOk K0 maxLayer u q0 steps = true)
    (q : Nat) (hq : q0 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ u) := by
  intro hev
  obtain ⟨T, hT⟩ := eventuallyWord_zeroPrefix_to_suffix hev
  simp only [mlLadderOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hK0, hq0⟩, hladder⟩ := hok
  have hlen : (u ++ List.replicate q false).length = u.length + q := by simp
  rw [hlen] at hT
  have hZ0 : lsetT0Closed K0 { base := 0, hi := [] } = true := by
    simp [lsetT0Closed, imageFast_zero, maskSub, allHiAux]
  have hSub0 : lsetSub K0 { base := 0, hi := [] } { base := 0, hi := [] } = true := by
    simp [lsetSub, maskSub, allHiAux]
  refine mlLadder_aux_sound hlo hzero hK0 hq0 hq hT steps
    { base := 0, hi := [] } { base := 0, hi := [] } hZ0 hSub0 hladder (fun _ hcov => ?_)
  rcases hcov with hb | ⟨_, _, hget, _⟩
  · rw [Nat.zero_testBit] at hb; exact Bool.noConfusion hb
  · cases hget

private theorem evol_singleSeed : ∀ (t : Nat) (p : Int),
    evol (fun i => decide (i = 0)) t p = cell t p
  | 0, p => by
    show decide (p = 0) = cell 0 p
    rfl
  | t + 1, p => by
    show rule (evol _ t (p - 1)) (evol _ t p) (evol _ t (p + 1)) =
      rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
    rw [evol_singleSeed t (p - 1), evol_singleSeed t p, evol_singleSeed t (p + 1)]

/-- Single-seed center-column corollary of `mlLadder_sound`. -/
theorem mlLadder_sound_center (K0 maxLayer : Nat) (u : List Bool) (q0 : Nat) (steps : List MLStep)
    (hok : mlLadderOk K0 maxLayer u q0 steps = true) (q : Nat) (hq : q0 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ u) := by
  rintro ⟨T, hT⟩
  refine mlLadder_sound (x := fun i => decide (i = 0)) (lo := 0)
    rfl (fun p hp => decide_eq_false (by omega)) 0 K0 maxLayer u q0 steps hok q hq ⟨T, fun t ht => ?_⟩
  rw [evol_singleSeed]
  exact hT t ht

/-! ### Seven Multi-Layer Holdout Infinite-Family Certificates & Headline Theorems -/

/-! #### `0^q 10101` for `q >= 24 (kit: 69 -> 24)` (`widths = [11, 13, 15, 17, 19, 21]`, `13` multi-layer steps) -/

end Ruliology.CellularAutomata.Rule30LayeredSemigroupLadders
