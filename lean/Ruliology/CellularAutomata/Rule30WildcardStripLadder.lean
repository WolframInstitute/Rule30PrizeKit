module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30StratifiedStripCertificates

/-!
# Wildcard-NFA Multi-Width Layered Strip-Ladder Certificate Engine for Rule 30

A general certificate engine and soundness proof for excluding periodic column behaviors generated
by partial nondeterministic finite automata (`NFA`) with binary slot witnesses across all columns
of every left-edged Rule 30 configuration (`x lo = true`, `∀ i < lo, x i = false`).

## Relation to existing catalog modules

- `Rule30StripCertificates` checks strips at one fixed width `K` for a single deterministic
  periodic word with constant `col 1` on white phases (`stripStep`, `antitone_eventually_const`).
- `Rule30StratifiedStripCertificates` stratifies ranks at one fixed width `K` (`EncAt`, `encRowAt`,
  `encAt_step`, `encAt_encRowAt`, `testBit_encRowAt`, reused directly here).
- `Rule30LayeredStripCertificates` checks multi-width binary tries with multi-phase periodic
  leaves, still for a single fixed repeating word `w`.
- `Rule30StratifiedSemigroupLadders` and `Rule30LayeredSemigroupLadders` exclude white-padded
  words `0^q ++ u` (`q ≥ q0`) with a fixed tail `u` using stratified/layered semigroup ladders.

This module generalizes layered strip-ladder verification to arbitrary partial binary-slot NFAs
over sparse binary-search-tree layers, supporting arbitrary wildcard interior bits, rotations,
and multiple unbounded runs simultaneously inside one finite certificate:

1. **Partial-transition soundness (`output_periodic`, `eventually_kept`):** any bounded
   rank-and-class certificate whose discarded ranks follow a partial deterministic class table
   driven by a periodic slot sequence forces `Rule30FiniteMaskedJen.orCol x j` to be eventually
   periodic, contradicting `Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic`.
2. **Wildcard-NFA strip-ladder engine (`excludes_drive`):** a verified multi-width `CheckedChain`
   of layers (`Valid`, `Lift`) with full base-width coverage excludes every periodic phase-and-slot
   `Drive m x j` at every column `j` of every left-edged configuration `x`.
3. **Sparse BST certificate checker (`lookup_key_mem`, `sound_rows`, `sound_lift`, `sound_last`,
   `sound_base`, `sound_chunks`):** implements sparse binary-search-tree `Certificate` tables with
   paged chunk checks discharging `Valid`, `Lift`, empty top-layer retention, and base coverage.
4. **Constructive NFA layouts and infinite-family drive constructors (`paddedNFA_layout`,
   `admits_padded`, `admits_padded_rotations`, `twoGapNFA_layout`, `admits_twoGap`):** explicitly
   constructs `paddedNFA pad m L` (size `m + 2*(L - 2) + 2`) satisfying `PaddedLayout pad m L`,
   admitting every periodic padded-wildcard word `pad^R · (!pad) · u · (!pad)` across all `R ≥ m`,
   all `2^(L - 2)` interiors `u`, and all rotations, and explicitly constructs `twoGapNFA m n`
   (size `m + n + 2`) satisfying `TwoGapLayout m n`, admitting every two-gap word `1^r 0 1^s 0`
   with `r ≥ m, s ≥ n`.
5. **Nontrivial 2-layer infinite-family wildcard exclusion (`excludes_black9_wildcard3`):** a
   compact 2-layer (width 4 → width 5, `208 + 320 = 528` nodes, `17` classes) certificate on
   `paddedNFA true 9 3` exercising `paddedNFA_layout`, `admits_padded_rotations`, `sound_base`,
   `sound_rows`, `sound_lift`, `sound_last`, `sound_chunks`, `CheckedChain.step`,
   `CheckedChain.last`, and `excludes_drive` end-to-end to exclude `1^R 0 u_0 0` (both `1^R 000`
   and `1^R 010`) for every `R ≥ 9`, every interior `u`, and every rotation at every column of
   every left-edged Rule 30 configuration. Relative to existing catalog results, `1^R 000`
   (`R ≥ 9`) and `1^R 010` (`R ≥ 27`) at arbitrary left-edged columns are already covered by
   `Rule30MultiGapCrystalBridge.single_shield_multi_gap`, and `1^R 010` (`R ≥ 9`) at the
   single-seed center by `Rule30BlackRuns.no_black_run_ge9_len_le4`; this instance adds
   `1^R 010` for `9 ≤ R ≤ 26` at every column of every left-edged configuration and handles both
   interiors uniformly.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WildcardStripLadder

open Rule30Jen (EventuallyPeriodic)
open Rule30Realization (evol)
open Rule30FiniteMaskedJen (orCol orCol_not_eventuallyPeriodic)
open Rule30StripCertificates (stripStep antitone_eventually_const)
open Rule30StratifiedStripCertificates (EncAt encAt_step encRowAt encAt_encRowAt testBit_encRowAt)

-- ============================================================================
-- Part 1: Partial-Transition Rank-and-Class Soundness
-- ============================================================================

/-- A finite class driven by a fixed periodic slot sequence has an eventually periodic output,
    even when its transition table is partial. -/
theorem output_periodic {K P : Nat} (hP : 0 < P) (T : Nat)
    (slot : Fin P → Bool) (cls : Nat → Fin K)
    (next : Bool → Fin K → Option (Fin K)) (out : Fin K → Bool)
    (step : ∀ n, next (slot ⟨n % P, Nat.mod_lt n hP⟩) (cls n) = some (cls (n + 1)))
    (f : Nat → Bool) (observe : ∀ n, f (T + n) = out (cls n)) :
    EventuallyPeriodic f := by
  let address (n : Nat) : Fin K × Fin P := (cls n, ⟨n % P, Nat.mod_lt n hP⟩)
  obtain ⟨a, b, lt, _, same⟩ := Rule30ZeroBoundaryBarriers.pigeonhole_gen
    ((List.finRange K).flatMap fun c => (List.finRange P).map fun p => (c, p))
    address (by intro n; simp [address])
  have stay (k : Nat) : address (a + k) = address (b + k) := by
    induction k with
    | zero => simpa using same
    | succ k ih =>
      have hc : cls (a + k) = cls (b + k) := congrArg Prod.fst ih
      have hp : (⟨(a + k) % P, Nat.mod_lt (a + k) hP⟩ : Fin P) =
          ⟨(b + k) % P, Nat.mod_lt (b + k) hP⟩ := congrArg Prod.snd ih
      have eq := step (a + k)
      rw [hc, hp, step (b + k)] at eq
      simp only [address, Nat.add_succ, Prod.mk.injEq]
      refine ⟨Option.some.inj eq.symm, Fin.ext ?_⟩
      have residue := congrArg Fin.val hp
      change (a + k) % P = (b + k) % P at residue
      change (a + k + 1) % P = (b + k + 1) % P
      rw [Nat.add_mod (a + k) 1 P, Nat.add_mod (b + k) 1 P, residue]
  refine ⟨T + a, b - a, by omega, ?_⟩
  intro t ht
  let k := t - (T + a)
  have ha : t = T + (a + k) := by dsimp [k]; omega
  have hb : t + (b - a) = T + (b + k) := by dsimp [k]; omega
  rw [hb, ha, observe, observe]
  exact congrArg out (congrArg Prod.fst (stay k)).symm

/-- A rank certificate keeps precisely the states marked to be lifted. Within any stable
    discarded rank, a bounded class must follow the partial transition table driven by the
    periodic slot witness, forcing `orCol x j` to be eventually periodic against masked Jen. -/
theorem eventually_kept {State : Type} {K P : Nat}
    {x : Int → Bool} {lo : Int} (edge : x lo = true)
    (white : ∀ i < lo, x i = false) (j : Int)
    (clock : EventuallyPeriodic (fun t => evol x t j))
    (hP : 0 < P) (slot : Fin P → Bool) (A N : Nat)
    (state : Nat → State) (rank : State → Nat) (keep : State → Bool)
    (cls : State → Fin K) (next : Nat → Bool → Fin K → Option (Fin K))
    (out : Nat → Fin K → Bool)
    (checked : ∀ n ≥ N, rank (state (n + 1)) < rank (state n) ∨
      (rank (state (n + 1)) = rank (state n) ∧
        ((keep (state n) = true ∧ keep (state (n + 1)) = true) ∨
        (keep (state n) = false ∧ keep (state (n + 1)) = false ∧
          next (rank (state n)) (slot ⟨n % P, Nat.mod_lt n hP⟩) (cls (state n)) =
            some (cls (state (n + 1))) ∧
          orCol x j (A + n) = out (rank (state n)) (cls (state n)))))) :
    ∃ S ≥ N, ∀ n ≥ S, keep (state n) = true := by
  have anti : ∀ n ≥ N, rank (state (n + 1)) ≤ rank (state n) := by
    intro n hn
    rcases checked n hn with lt | ⟨eq, _⟩
    · exact Nat.le_of_lt lt
    · exact Nat.le_of_eq eq
  obtain ⟨S, hS, stable⟩ := antitone_eventually_const (fun n => rank (state n)) N anti
  have same (n : Nat) (hn : S ≤ n) := stable n hn
  have transitions : ∀ n ≥ S,
      (keep (state n) = true ∧ keep (state (n + 1)) = true) ∨
        (keep (state n) = false ∧ keep (state (n + 1)) = false ∧
          next (rank (state S)) (slot ⟨n % P, Nat.mod_lt n hP⟩) (cls (state n)) =
            some (cls (state (n + 1))) ∧
          orCol x j (A + n) = out (rank (state S)) (cls (state n))) := by
    intro n hn
    rcases checked n (by omega) with lt | ⟨_, pass⟩
    · have e := same n hn
      have en := same (n + 1) (by omega)
      omega
    · simpa only [same n hn] using pass
  have invariant (k : Nat) : keep (state (S + k)) = keep (state S) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ]
      rcases transitions (S + k) (by omega) with live | dead
      · exact live.2.trans (ih.symm.trans live.1).symm
      · exact dead.2.1.trans (ih.symm.trans dead.1).symm
  cases h : keep (state S) with
  | true =>
    refine ⟨S, hS, fun n hn => ?_⟩
    simpa only [show S + (n - S) = n by omega, h] using invariant (n - S)
  | false =>
    exfalso
    apply orCol_not_eventuallyPeriodic edge white j clock
    let shifted (i : Fin P) : Bool :=
      slot ⟨(S + i.val) % P, Nat.mod_lt _ hP⟩
    have phase (k : Nat) :
        shifted ⟨k % P, Nat.mod_lt k hP⟩ = slot ⟨(S + k) % P, Nat.mod_lt _ hP⟩ := by
      apply congrArg slot
      apply Fin.ext
      exact Nat.add_mod_mod S k P
    have dead (k : Nat) := (transitions (S + k) (by omega)).resolve_left
      (fun live => Bool.false_ne_true ((h.symm.trans (invariant k).symm).trans live.1))
    refine output_periodic hP (A + S) shifted (fun k => cls (state (S + k)))
      (next (rank (state S))) (out (rank (state S))) ?_ (orCol x j) ?_
    · intro k
      rw [phase, Nat.add_succ]
      exact (dead k).2.2.1
    · intro k
      rw [Nat.add_assoc]
      exact (dead k).2.2.2

-- ============================================================================
-- Part 2: Wildcard-NFA Multi-Width Strip-Ladder Engine
-- ============================================================================

/-- Partial binary-slot finite automaton driving the column bit at each phase. -/
structure NFA where
  count : Nat
  bit : Nat → Bool
  target : Nat → Bool → Option Nat

/-- Periodic witness of both phases and binary transition slots matching `evol x (onset + n) j`. -/
structure Drive (m : NFA) (x : Int → Bool) (j : Int) where
  onset : Nat
  period : Nat
  positive : 0 < period
  phase : Fin period → Nat
  slot : Fin period → Bool
  bounded : ∀ p, phase p < m.count
  walks : ∀ n, m.target (phase ⟨n % period, Nat.mod_lt n positive⟩)
    (slot ⟨n % period, Nat.mod_lt n positive⟩) = some (phase ⟨(n + 1) % period, Nat.mod_lt _ positive⟩)
  fits : ∀ n, evol x (onset + n) j = m.bit (phase ⟨n % period, Nat.mod_lt n positive⟩)

/-- A layer vertex `(phase, stripCode)`. -/
abbrev Vertex := Nat × Nat

/-- Abstract layer of a multi-width wildcard strip ladder. -/
structure Layer where
  width : Nat
  positive : 0 < width
  inside : Vertex → Bool
  rank : Vertex → Nat
  keep : Vertex → Bool
  classes : Nat
  cls : Vertex → Fin classes
  next : Nat → Bool → Fin classes → Option (Fin classes)
  out : Nat → Fin classes → Bool

/-- Each edge inside the layer must drop rank, stay among retained vertices, or respect the
    partial deterministic class transition and `orCol` observation of its rank. -/
def Valid (m : NFA) (c : Layer) : Prop :=
  ∀ v w : Vertex, ∀ sl r : Bool, c.inside v = true → c.inside w = true →
    m.target v.1 sl = some w.1 → w.2 = stripStep c.width (m.bit v.1) r v.2 →
    c.rank w < c.rank v ∨ (c.rank w = c.rank v ∧
      ((c.keep v = true ∧ c.keep w = true) ∨
       (c.keep v = false ∧ c.keep w = false ∧
        c.next (c.rank v) sl (c.cls v) = some (c.cls w) ∧
        (m.bit v.1 || v.2.testBit 0) = c.out (c.rank v) (c.cls v))))

/-- Both possible 1-bit halo extensions of every retained vertex are covered in the next layer. -/
def Lift (c d : Layer) : Prop :=
  d.width = c.width + 1 ∧ ∀ v : Vertex, c.inside v = true → c.keep v = true →
    d.inside v = true ∧ d.inside (v.1, v.2 + 2 ^ c.width) = true

/-- Verified multi-width ladder chain terminating in a layer with no retained vertices. -/
inductive CheckedChain (m : NFA) : Layer → Prop
  | last (c) (ok : Valid m c)
      (empty : ∀ v, c.inside v = true → c.keep v = false) : CheckedChain m c
  | step (c d) (ok : Valid m c) (lift : Lift c d)
      (rest : CheckedChain m d) : CheckedChain m c

private def actual {m x j} (d : Drive m x j) (width n : Nat) : Vertex :=
  (d.phase ⟨n % d.period, Nat.mod_lt n d.positive⟩, encRowAt x (d.onset + n) j width)

private theorem periodic {m x j} (d : Drive m x j) : EventuallyPeriodic (fun t => evol x t j) := by
  refine ⟨d.onset, d.period, d.positive, fun t ht => ?_⟩
  change evol x (t + d.period) j = evol x t j
  rw [show t = d.onset + (t - d.onset) by omega,
    show d.onset + (t - d.onset) + d.period = d.onset + (t - d.onset + d.period) by omega, d.fits, d.fits]
  exact congrArg (fun p => m.bit (d.phase p)) (Fin.ext (Nat.add_mod_right _ _))

private theorem physical {m x j} (d : Drive m x j) (width n : Nat) :
    ∃ r : Bool, (actual d width (n + 1)).2 =
      stripStep width (m.bit (actual d width n).1) r (actual d width n).2 := by
  let b := m.bit (actual d width n).1
  let r := evol x (d.onset + n) (j + 1 + width)
  have next : EncAt x width (d.onset + n + 1) j
      (stripStep width b r (encRowAt x (d.onset + n) j width)) := by
    have step := encAt_step (encAt_encRowAt x width (d.onset + n) j)
    rw [d.fits n] at step
    exact step
  refine ⟨r, Nat.eq_of_testBit_eq fun i => ?_⟩
  change (encRowAt x (d.onset + n + 1) j width).testBit i =
    (stripStep width b r (encRowAt x (d.onset + n) j width)).testBit i
  rw [testBit_encRowAt]
  by_cases hi : i < width
  · simpa only [hi, decide_true, Bool.true_and] using (next.2 i hi).symm
  · have pow : 2 ^ width ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [hi, decide_false, Bool.false_and,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le next.1 pow)]

private theorem eventual {m x j lo} (d : Drive m x j) (edge : x lo = true)
    (white : ∀ i < lo, x i = false) {c : Layer} (ok : Valid m c) (N : Nat)
    (cover : ∀ n ≥ N, c.inside (actual d c.width n) = true) :
    ∃ S ≥ N, ∀ n ≥ S, c.keep (actual d c.width n) = true := by
  apply eventually_kept edge white j (periodic d) d.positive d.slot
    d.onset N (actual d c.width) c.rank c.keep c.cls c.next c.out
  intro n hn
  obtain ⟨r, move⟩ := physical d c.width n
  have obs : (m.bit (actual d c.width n).1 || (actual d c.width n).2.testBit 0) =
      orCol x j (d.onset + n) := by
    unfold actual orCol
    rw [testBit_encRowAt, d.fits]
    simp [c.positive]
  have cert := ok _ _ _ r (cover n hn) (cover (n + 1) (by omega)) (d.walks n) move
  simpa only [obs] using cert

private theorem lift_actual {m x j} (d : Drive m x j) {c e : Layer}
    (step : Lift c e) (n : Nat) (covered : c.inside (actual d c.width n) = true)
    (stay : c.keep (actual d c.width n) = true) :
    e.inside (actual d e.width n) = true := by
  have width := step.1
  let y := (actual d e.width n).2
  have bound : y < 2 ^ e.width := (encAt_encRowAt x _ _ _).1
  have pref : y % 2 ^ c.width = (actual d c.width n).2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [y, actual, Nat.testBit_mod_two_pow, testBit_encRowAt]
    by_cases hi : i < c.width
    · simp [hi, show i < e.width by omega]
    · simp [hi]
  let h := y / 2 ^ c.width
  have top : h < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
    simpa only [width, Nat.pow_succ, Nat.mul_comm] using bound)
  have decomp := Nat.mod_add_div y (2 ^ c.width)
  rw [pref] at decomp
  change (actual d c.width n).2 + 2 ^ c.width * h = y at decomp
  rcases step.2 (actual d c.width n) covered stay with ⟨lower, upper⟩
  by_cases zero : h = 0
  · simp only [zero, Nat.mul_zero, Nat.add_zero] at decomp
    rw [show actual d e.width n = actual d c.width n from Prod.ext rfl decomp.symm]
    exact lower
  · have one : h = 1 := Nat.le_antisymm (Nat.le_of_lt_succ top) (Nat.pos_of_ne_zero zero)
    simp only [one, Nat.mul_one] at decomp
    rw [show actual d e.width n = ((actual d c.width n).1, (actual d c.width n).2 + 2 ^ c.width)
      from Prod.ext rfl decomp.symm]
    exact upper

private theorem no_chain {m x j lo} (d : Drive m x j) (edge : x lo = true)
    (white : ∀ i < lo, x i = false) {c : Layer} (chain : CheckedChain m c) (N : Nat)
    (covered : ∀ n ≥ N, c.inside (actual d c.width n) = true) : False := by
  induction chain generalizing N with
  | last _ ok empty =>
    obtain ⟨S, hS, stay⟩ := eventual d edge white ok N covered
    have bad := empty _ (covered S hS)
    rw [stay S (Nat.le_refl _)] at bad
    contradiction
  | step _ _ ok link _ ih =>
    obtain ⟨S, hS, stay⟩ := eventual d edge white ok N covered
    exact ih S (fun n hn => lift_actual d link n (covered n (by omega)) (stay n hn))

/-- **Main Engine Soundness (`excludes_drive`):** a verified wildcard strip ladder excludes every
    periodic drive `Drive m x j` at every column `j` of every Rule 30 configuration `x` with a
    leftmost black cell. -/
theorem excludes_drive {m x j lo} (edge : x lo = true) (white : ∀ i < lo, x i = false)
    {c : Layer} (chain : CheckedChain m c)
    (base : ∀ v : Vertex, v.1 < m.count → v.2 < 2 ^ c.width → c.inside v = true)
    (d : Drive m x j) : False :=
  no_chain d edge white chain 0 (fun n _ =>
    base _ (d.bounded _) (encAt_encRowAt x c.width (d.onset + n) j).1)

-- ============================================================================
-- Part 3: Sparse Binary-Search Certificate Checker with Paged Verification
-- ============================================================================

/-- Entry of a sparse layer table (`kind = 2` marks vertices retained at the next width). -/
structure Node where
  key : Nat
  rank : Nat
  kind : Nat
  group : Nat
  phase : Nat
  deriving Inhabited, DecidableEq

/-- Binary search tree indexing sparse layer nodes by packed integer key. -/
inductive Index where
  | empty
  | node (left : Index) (root : Node) (right : Index)

/-- In-order member list of a sparse BST `Index`. -/
def Index.members : Index → List Node
  | .empty => []
  | .node left root right => left.members ++ root :: right.members

/-- Sparse strip layer backed by both a flat array for paged checking and a BST for fast lookup. -/
structure SparseLayer where
  width : Nat
  rows : Array Node
  masks : Array (Array Nat)
  index : Index

/-- Member list of a sparse layer's search tree. -/
def SparseLayer.members (c : SparseLayer) : List Node := c.index.members

/-- Binary search in `Index` by integer key. -/
def seek (key : Nat) : Index → Option Node
  | .empty => none
  | .node l a r =>
    if key = a.key then some a
    else if key < a.key then seek key l else seek key r

/-- Lookup a vertex key in a sparse layer. -/
def lookup (c : SparseLayer) (key : Nat) : Option Node := seek key c.index

private theorem seek_valid (key : Nat) (tree : Index) (a : Node) (h : seek key tree = some a) :
    a.key = key ∧ a ∈ tree.members := by
  induction tree with
  | empty => simp [seek] at h
  | node l n r ihl ihr =>
    by_cases same : key = n.key
    · simp only [seek, same, ite_true, Option.some.injEq] at h
      subst n
      exact ⟨same.symm, by simp [Index.members]⟩
    · by_cases lt : key < n.key
      · simp only [seek, same, lt, ite_false, ite_true] at h
        obtain ⟨k, mem⟩ := ihl h
        exact ⟨k, by simp [Index.members, mem]⟩
      · simp only [seek, same, lt, ite_false] at h
        obtain ⟨k, mem⟩ := ihr h
        exact ⟨k, by simp [Index.members, mem]⟩

/-- Every successful sparse BST lookup returns a node with the requested key in `c.members`. -/
theorem lookup_key_mem {c : SparseLayer} {key : Nat} {a : Node}
    (found : lookup c key = some a) : a.key = key ∧ a ∈ c.members :=
  seek_valid key c.index a found

/-- Concrete sparse layer certificate with global class transitions and `orCol` outputs. -/
structure Certificate where
  rows : SparseLayer
  positive : 0 < rows.width
  colorCount : Nat
  outputs : Array Bool
  next0 : Array (Option Nat)
  next1 : Array (Option Nat)

/-- Pack a vertex `(phase, stripCode)` into a single integer key. -/
def certKey (c : Certificate) (v : Vertex) : Nat := v.1 * 2 ^ c.rows.width + v.2

/-- Unpack an integer key back into `(phase, stripCode)`. -/
def certDecode (c : Certificate) (i : Nat) : Vertex :=
  (i / 2 ^ c.rows.width, i % 2 ^ c.rows.width)

/-- Lookup a vertex in a `Certificate`. -/
def certGet (c : Certificate) (v : Vertex) : Option Node :=
  if v.2 < 2 ^ c.rows.width then lookup c.rows (certKey c v) else none

/-- Class index of a certificate node. -/
def certColor (c : Certificate) (n : Node) : Fin (c.colorCount + 1) :=
  ⟨n.phase % (c.colorCount + 1), Nat.mod_lt _ (by omega)⟩

/-- Partial class transition function of a certificate for binary slot `slot`. -/
def certNext (c : Certificate) (slot : Bool) (a : Fin (c.colorCount + 1)) :
    Option (Fin (c.colorCount + 1)) :=
  ((if slot then c.next1 else c.next0)[a.val]?).join.map
    (fun v => ⟨v % (c.colorCount + 1), Nat.mod_lt _ (by omega)⟩)

/-- `orCol` output bit assigned to class `a`. -/
def certOut (c : Certificate) (a : Fin (c.colorCount + 1)) : Bool :=
  c.outputs[a.val]?.getD false

/-- View a concrete `Certificate` as an abstract `Layer`. -/
def asLayer (c : Certificate) : Layer where
  width := c.rows.width
  positive := c.positive
  inside v := (certGet c v).isSome
  rank v := ((certGet c v).getD default).rank
  keep v := ((certGet c v).getD default).kind == 2
  classes := c.colorCount + 1
  cls v := certColor c ((certGet c v).getD default)
  next _ := certNext c
  out _ := certOut c

private theorem decode_key (c : Certificate) (v : Vertex) (h : v.2 < 2 ^ c.rows.width) :
    certDecode c (certKey c v) = v := by
  unfold certDecode certKey
  apply Prod.ext
  · rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private theorem found (c : Certificate) {v : Vertex} {a : Node} (h : certGet c v = some a) :
    certDecode c a.key = v ∧ a ∈ c.rows.members := by
  unfold certGet at h
  split at h
  · rename_i bound
    obtain ⟨eq, mem⟩ := lookup_key_mem h
    exact ⟨eq ▸ decode_key c v bound, mem⟩
  · contradiction

private theorem there {c : Certificate} {v : Vertex} (h : (asLayer c).inside v = true) :
    ∃ a, certGet c v = some a := by
  cases eq : certGet c v with
  | none => simp [asLayer, eq] at h
  | some a => exact ⟨a, rfl⟩

/-- Decidable check of one directed transition edge `(a → b)` under slot `sl`. -/
def edgeTest (m : NFA) (c : Certificate) (v : Vertex) (a b : Node) (sl : Bool) : Bool :=
  decide (b.rank < a.rank ∨ (b.rank = a.rank ∧
    ((a.kind = 2 ∧ b.kind = 2) ∨ (a.kind ≠ 2 ∧ b.kind ≠ 2 ∧
      certNext c sl (certColor c a) = some (certColor c b) ∧
      (m.bit v.1 || v.2.testBit 0) = certOut c (certColor c a)))))

/-- Decidable check of node `a` for a given `(slot, halo)` pair. -/
def nodeTest (m : NFA) (c : Certificate) (a : Node) (sl halo : Bool) : Bool :=
  let v := certDecode c a.key
  match m.target v.1 sl with
  | none => true
  | some q =>
    match certGet c (q, stripStep c.rows.width (m.bit v.1) halo v.2) with
    | none => true
    | some b => edgeTest m c v a b sl

/-- Decidable check of all four `(slot, halo)` outgoing transitions from node `a`. -/
def rowTest (m : NFA) (c : Certificate) (a : Node) : Bool :=
  nodeTest m c a false false && nodeTest m c a false true &&
  nodeTest m c a true false && nodeTest m c a true true

/-- Passing `rowTest` on every member of `c.rows.members` certifies `Valid m (asLayer c)`. -/
theorem sound_rows (m : NFA) (c : Certificate)
    (checked : ∀ a ∈ c.rows.members, rowTest m c a = true) : Valid m (asLayer c) := by
  intro v w sl halo hv hw phase step
  obtain ⟨a, ha⟩ := there hv
  obtain ⟨b, hb⟩ := there hw
  obtain ⟨iv, mem⟩ := found c ha
  have ok : nodeTest m c a sl halo = true := by
    have h := checked a mem
    simp only [rowTest, Bool.and_eq_true] at h
    cases sl <;> cases halo
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have eq : (w.1, stripStep c.rows.width (m.bit v.1) halo v.2) = w :=
    Prod.ext rfl step.symm
  simp only [nodeTest, iv, phase, eq, hb] at ok
  unfold edgeTest at ok
  have pass := of_decide_eq_true ok
  simpa [asLayer, ha, hb] using pass

/-- Decidable check that a retained node (`a.kind = 2`) has both halo extensions present in `d`. -/
def liftTest (c d : Certificate) (a : Node) : Bool :=
  if a.kind = 2 then
    let v := certDecode c a.key
    (certGet d v).isSome && (certGet d (v.1, v.2 + 2 ^ c.rows.width)).isSome
  else true

/-- Passing `liftTest` on every member of `c.rows.members` certifies `Lift (asLayer c) (asLayer d)`. -/
theorem sound_lift (c d : Certificate) (width : d.rows.width = c.rows.width + 1)
    (checked : ∀ a ∈ c.rows.members, liftTest c d a = true) : Lift (asLayer c) (asLayer d) := by
  refine ⟨width, fun v inside keep => ?_⟩
  obtain ⟨a, ha⟩ := there inside
  obtain ⟨ev, mem⟩ := found c ha
  have kind : a.kind = 2 := by simpa [asLayer, ha] using keep
  have pass := checked a mem
  simpa [liftTest, ev, kind, asLayer, Bool.and_eq_true] using pass

/-- Certify that no vertex in `asLayer c` is retained (`kind = 2`). -/
theorem sound_last (c : Certificate) (checked : ∀ a ∈ c.rows.members, a.kind ≠ 2) :
    ∀ v, (asLayer c).inside v = true → (asLayer c).keep v = false := by
  intro v inside
  obtain ⟨a, ha⟩ := there inside
  simpa [asLayer, ha] using checked a (found c ha).2

/-- Decidable check that `c` covers every `(phase, stripCode)` at its base width. -/
def baseTest (m : NFA) (c : Certificate) : Bool :=
  (List.range m.count).all fun p =>
    (List.range (2 ^ c.rows.width)).all fun r => (certGet c (p, r)).isSome

/-- Passing `baseTest m c` certifies full base-width coverage for `excludes_drive`. -/
theorem sound_base (m : NFA) (c : Certificate) (checked : baseTest m c = true) :
    ∀ v : Vertex, v.1 < m.count → v.2 < 2 ^ (asLayer c).width → (asLayer c).inside v = true := by
  intro v p r
  exact List.all_eq_true.mp (List.all_eq_true.mp checked _ (List.mem_range.mpr p))
    _ (List.mem_range.mpr r)

/-- Check `test` on one contiguous page `[start, start + count)` of `c.rows.rows`. -/
def chunk (test : Node → Bool) (c : Certificate) (start count : Nat) : Bool :=
  (List.range count).all fun k => ((c.rows.rows[start + k]?).map test).getD true

/-- Paged chunk verification: checking `chunk test c (size * q) size` for all `q < pages`
    certifies `test a = true` for every `a ∈ c.rows.members`. -/
theorem sound_chunks (test : Node → Bool) (c : Certificate) (pages size : Nat)
    (positive : 0 < size) (fit : c.rows.rows.size ≤ pages * size)
    (data : c.rows.members = c.rows.rows.toList)
    (checked : ∀ q < pages, chunk test c (size * q) size = true) :
    ∀ a ∈ c.rows.members, test a = true := by
  intro a member
  rw [data] at member
  obtain ⟨i, hfound⟩ := List.getElem?_of_mem member
  have bound : i < c.rows.rows.toList.length := by
    by_cases inside : i < c.rows.rows.toList.length
    · exact inside
    · rw [List.getElem?_eq_none (by omega)] at hfound
      contradiction
  have fits : i < c.rows.rows.size := by simpa using bound
  have page := (Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_lt_of_le fits fit)
  have result := List.all_eq_true.mp (checked (i / size) page) (i % size)
    (List.mem_range.mpr (Nat.mod_lt i positive))
  rw [Nat.add_comm, Nat.mod_add_div, show c.rows.rows[i]? = some a by simpa using hfound] at result
  exact result

-- ============================================================================
-- Part 4: Parametric Infinite-Family Drive Constructors
-- ============================================================================

/-- Phase index of interior bit `i` with value `b` in a padded-wildcard NFA. -/
def paddedInner (m i : Nat) (b : Bool) : Nat := m + 1 + 2 * i + b.toNat

/-- Final phase index of a padded-wildcard NFA with minimum padding `m` and tail length `L`. -/
def paddedLast (m L : Nat) : Nat := m + 1 + 2 * (L - 2)

/-- Control-graph specification for a padding run of length `≥ m`, two opposite endpoints,
    and an arbitrary wildcard interior of length `L - 2`. -/
structure PaddedLayout (pad : Bool) (m L : Nat) (a : NFA) : Prop where
  count : a.count = paddedLast m L + 1
  padBit : ∀ i : Fin m, a.bit i.val = pad
  headBit : a.bit m = !pad
  tailBit : a.bit (paddedLast m L) = !pad
  innerBit : ∀ i : Fin (L - 2), ∀ b, a.bit (paddedInner m i.val b) = b
  padStep : ∀ i : Fin (m - 1), a.target i.val false = some (i.val + 1)
  padLoop : a.target (m - 1) false = some (m - 1)
  padExit : a.target (m - 1) true = some m
  headStep : ∀ b, a.target m b = some (paddedInner m 0 b)
  innerStep : ∀ i : Fin (L - 3), ∀ a' b,
    a.target (paddedInner m i.val a') b = some (paddedInner m (i.val + 1) b)
  innerExit : ∀ b, a.target (paddedInner m (L - 3) b) false = some (paddedLast m L)
  tailStep : a.target (paddedLast m L) false = some 0

/-- Padding run `pad^R` followed by exact-length tail `(!pad) · u[0..L-3] · (!pad)`. -/
def paddedWord (pad : Bool) (L R : Nat) (u : Nat → Bool) (i : Nat) : Bool :=
  if i < R then pad else if i = R ∨ i = R + (L - 1) then !pad else u (i - R - 1)

private def paddedPhase (m L R : Nat) (u : Nat → Bool) (i : Nat) : Nat :=
  if i < R then min i (m - 1) else if i = R then m else if i = R + (L - 1) then paddedLast m L
  else paddedInner m (i - R - 1) (u (i - R - 1))

private def paddedSlot (L R : Nat) (u : Nat → Bool) (i : Nat) : Bool :=
  if i + 1 = R then true else if R ≤ i ∧ i < R + (L - 2) then u (i - R) else false

private theorem padded_fits {a pad m L} (model : PaddedLayout pad m L a) (hm : 0 < m) (hL : 3 ≤ L)
    (R : Nat) (u : Nat → Bool) (i : Nat) (hi : i < R + L) :
    a.bit (paddedPhase m L R u i) = paddedWord pad L R u i := by
  by_cases hp : i < R
  · rw [paddedPhase, ite_eq_left hp, paddedWord, ite_eq_left hp]
    exact model.padBit ⟨min i (m - 1), by omega⟩
  · by_cases h0 : i = R
    · simpa [paddedPhase, paddedWord, h0] using model.headBit
    · by_cases he : i = R + (L - 1)
      · subst i
        simpa [paddedPhase, paddedWord, hp, h0, show L - 1 ≠ 0 by omega] using model.tailBit
      · simp only [paddedPhase, paddedWord, hp, h0, he, ite_false, or_self]
        exact model.innerBit ⟨i - R - 1, by omega⟩ _

private theorem padded_bounded {a pad m L} (model : PaddedLayout pad m L a)
    (R : Nat) (u : Nat → Bool) (i : Nat) (hi : i < R + L) :
    paddedPhase m L R u i < a.count := by
  rw [model.count]
  unfold paddedPhase paddedLast
  split
  · omega
  split
  · omega
  split
  · omega
  unfold paddedInner
  cases u (i - R - 1) <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem padded_walks {a pad m L} (model : PaddedLayout pad m L a) (hm : 0 < m) (hL : 3 ≤ L)
    (R : Nat) (hR : m ≤ R) (u : Nat → Bool) (i : Nat) (hi : i < R + L) :
    a.target (paddedPhase m L R u i) (paddedSlot L R u i) =
      some (paddedPhase m L R u ((i + 1) % (R + L))) := by
  by_cases stop : i = R + (L - 1)
  · subst i
    rw [show R + (L - 1) + 1 = R + L by omega, Nat.mod_self]
    simp only [paddedPhase, paddedSlot, show ¬ R + (L - 1) < R by omega,
      show ¬ R + (L - 1) = R by omega, show ¬ R + (L - 1) + 1 = R by omega,
      show ¬ (R ≤ R + (L - 1) ∧ R + (L - 1) < R + (L - 2)) by omega,
      ite_false, ite_true, show 0 < R by omega, Nat.zero_min]
    exact model.tailStep
  rw [Nat.mod_eq_of_lt (by omega : i + 1 < R + L)]
  by_cases early : i < m - 1
  · simp only [paddedPhase, paddedSlot, show i < R by omega, show i + 1 < R by omega,
      show ¬ i + 1 = R by omega, show ¬ (R ≤ i ∧ i < R + (L - 2)) by omega, ite_true, ite_false,
      Nat.min_eq_left (by omega : i ≤ m - 1), Nat.min_eq_left (by omega : i + 1 ≤ m - 1)]
    exact model.padStep ⟨i, early⟩
  by_cases before : i + 1 < R
  · simp only [paddedPhase, paddedSlot, show i < R by omega, before, show ¬ i + 1 = R by omega,
      show ¬ (R ≤ i ∧ i < R + (L - 2)) by omega, ite_true, ite_false,
      Nat.min_eq_right (by omega : m - 1 ≤ i), Nat.min_eq_right (by omega : m - 1 ≤ i + 1)]
    exact model.padLoop
  by_cases join : i + 1 = R
  · simp only [paddedPhase, paddedSlot, show i < R by omega, join, Nat.lt_irrefl,
      ite_true, ite_false, Nat.min_eq_right (by omega : m - 1 ≤ i)]
    exact model.padExit
  by_cases first : i = R
  · subst i
    simpa only [paddedPhase, paddedSlot, Nat.lt_irrefl, show ¬ R + 1 = R by omega,
      show ¬ R + 1 < R by omega, show ¬ R + 1 = R + (L - 1) by omega,
      show R ≤ R ∧ R < R + (L - 2) by omega, true_and, ite_true, ite_false,
      Nat.sub_self, show R + 1 - R - 1 = 0 by omega] using model.headStep (u 0)
  by_cases finalInner : i = R + (L - 2)
  · subst i
    simpa only [paddedPhase, paddedSlot, show ¬ R + (L - 2) < R by omega,
      show ¬ (R ≤ R + (L - 2) ∧ R + (L - 2) < R + (L - 2)) by omega,
      show ¬ R + (L - 2) = R by omega, show ¬ R + (L - 2) = R + (L - 1) by omega,
      show ¬ R + (L - 2) + 1 = R by omega, show ¬ R + (L - 2) + 1 < R by omega,
      show R + (L - 2) + 1 = R + (L - 1) by omega, ite_true, ite_false,
      show ¬ R + (L - 1) = R by omega, show ¬ R + (L - 1) < R by omega,
      show R + (L - 2) - R - 1 = L - 3 by omega] using model.innerExit (u (L - 3))
  · simp only [paddedPhase, paddedSlot, show ¬ i < R by omega, show ¬ i + 1 < R by omega,
      first, join, stop, show ¬ i + 1 = R + (L - 1) by omega,
      show R ≤ i ∧ i < R + (L - 2) by omega, true_and, ite_true, ite_false]
    have next := model.innerStep ⟨i - R - 1, by omega⟩ (u (i - R - 1)) (u (i - R))
    change a.target (paddedInner m (i - R - 1) (u (i - R - 1))) (u (i - R)) =
      some (paddedInner m (i - R - 1 + 1) (u (i - R))) at next
    simpa only [show i + 1 - R - 1 = i - R by omega, show i - R - 1 + 1 = i - R by omega] using next

/-- Every periodically repeated padded-wildcard word `pad^R · (!pad) · u · (!pad)` (`R ≥ m`, `L ≥ 3`)
    supplies a valid periodic `Drive a x j` for any `PaddedLayout pad m L a`. -/
theorem admits_padded {a pad m L} (model : PaddedLayout pad m L a) (hm : 0 < m) (hL : 3 ≤ L)
    {x : Int → Bool} (j : Int) (T R : Nat) (hR : m ≤ R) (u : Nat → Bool)
    (tail : ∀ n, evol x (T + n) j = paddedWord pad L R u (n % (R + L))) :
    Nonempty (Drive a x j) := by
  have positive : 0 < R + L := by omega
  refine ⟨⟨T, R + L, positive, fun i => paddedPhase m L R u i.val, fun i => paddedSlot L R u i.val,
    fun i => padded_bounded model R u _ i.isLt, ?_, ?_⟩⟩
  · intro n
    change a.target (paddedPhase m L R u (n % (R + L))) (paddedSlot L R u (n % (R + L))) =
      some (paddedPhase m L R u ((n + 1) % (R + L)))
    rw [← Nat.mod_add_mod]
    exact padded_walks model hm hL R hR u (n % (R + L)) (Nat.mod_lt _ positive)
  · intro n
    rw [tail]
    exact (padded_fits model hm hL R u _ (Nat.mod_lt _ positive)).symm

/-- Any rotation of a periodically repeated padded-wildcard word aligns to a phase-zero `Drive a x j`
    by shifting the onset along the same orbit. -/
theorem admits_padded_rotations {a pad m L} (model : PaddedLayout pad m L a) (hm : 0 < m) (hL : 3 ≤ L)
    {x : Int → Bool} (j : Int) (T R rotation : Nat) (hR : m ≤ R) (u : Nat → Bool)
    (tail : ∀ n, evol x (T + n) j = paddedWord pad L R u ((n + rotation) % (R + L))) :
    Nonempty (Drive a x j) := by
  let P := R + L
  let d := (P - rotation % P) % P
  have pos : 0 < P := by dsimp [P]; omega
  have residue : rotation % P < P := Nat.mod_lt _ pos
  have align : (d + rotation) % P = 0 := by
    by_cases zero : rotation % P = 0
    · simp [d, zero]
    · have dlt : P - rotation % P < P := by omega
      rw [Nat.add_mod d rotation, show d % P = P - rotation % P by
        simp only [d, Nat.mod_eq_of_lt dlt], Nat.sub_add_cancel (Nat.le_of_lt residue), Nat.mod_self]
  apply admits_padded model hm hL j (T + d) R hR u
  intro n
  have tick : (d + n + rotation) % P = n % P := by
    rw [show d + n + rotation = d + rotation + n by omega, Nat.add_mod (d + rotation) n, align,
      Nat.zero_add, Nat.mod_mod]
  change evol x (T + d + n) j = paddedWord pad L R u (n % P)
  rw [Nat.add_assoc, ← tick]
  exact tail (d + n)

/-- Two-gap chronological word `1^r 0 1^s 0` (with `s = 0` permitted). -/
def twoGapWord (r s i : Nat) : Bool := !(decide (i = r ∨ i = r + s + 1))

/-- Phase index of the `i`-th cell in the second black run of a two-gap NFA. -/
def twoGapSecond (m i : Nat) : Nat := m + 1 + i

/-- Final phase index of a two-gap NFA with run lower bounds `m, n`. -/
def twoGapLast (m n : Nat) : Nat := twoGapSecond m n

/-- Control-graph specification for two positive black runs separated by single whites
    (`1^r 0 1^s 0`, `r ≥ m, s ≥ n`). -/
structure TwoGapLayout (m n : Nat) (a : NFA) : Prop where
  count : a.count = twoGapLast m n + 1
  firstBit : ∀ i : Fin m, a.bit i.val = true
  secondBit : ∀ i : Fin n, a.bit (twoGapSecond m i.val) = true
  headBit : a.bit m = false
  lastBit : a.bit (twoGapLast m n) = false
  firstStep : ∀ i : Fin (m - 1), a.target i.val false = some (i.val + 1)
  firstLoop : a.target (m - 1) false = some (m - 1)
  firstExit : a.target (m - 1) true = some m
  headStep : a.target m false = some (twoGapSecond m 0)
  secondStep : ∀ i : Fin (n - 1), a.target (twoGapSecond m i.val) false = some (twoGapSecond m (i.val + 1))
  secondLoop : a.target (twoGapSecond m (n - 1)) false = some (twoGapSecond m (n - 1))
  secondExit : a.target (twoGapSecond m (n - 1)) true = some (twoGapLast m n)
  restart : a.target (twoGapLast m n) false = some 0

private def twoGapPhase (m n r s i : Nat) : Nat :=
  if i < r then min i (m - 1) else if i = r then m
  else if i < r + s + 1 then twoGapSecond m (min (i - r - 1) (n - 1)) else twoGapLast m n

private def twoGapSlot (r s i : Nat) : Bool := decide (i + 1 = r ∨ i + 1 = r + s + 1)

private theorem twoGap_fit {a m n} (model : TwoGapLayout m n a) (hn : 0 < n)
    (r s i : Nat) : twoGapPhase m n r s i < a.count := by
  rw [model.count]
  unfold twoGapPhase twoGapLast twoGapSecond
  split
  · omega
  split
  · omega
  split <;> omega

private theorem twoGap_color {a m n} (model : TwoGapLayout m n a) (hm : 0 < m) (hn : 0 < n)
    (r s i : Nat) (fit : i < r + s + 2) : a.bit (twoGapPhase m n r s i) = twoGapWord r s i := by
  by_cases before : i < r
  · simpa [twoGapPhase, twoGapWord, before, show i ≠ r by omega, show i ≠ r + s + 1 by omega] using
      model.firstBit ⟨min i (m - 1), by omega⟩
  by_cases head : i = r
  · simpa [twoGapPhase, twoGapWord, head] using model.headBit
  by_cases mid : i < r + s + 1
  · simpa only [twoGapPhase, twoGapWord, before, head, mid, ite_false, ite_true,
      show i ≠ r + s + 1 by omega, or_self, decide_false, Bool.not_false] using
      model.secondBit ⟨min (i - r - 1) (n - 1), by omega⟩
  · rw [show twoGapPhase m n r s i = twoGapLast m n by simp [twoGapPhase, before, head, mid]]
    simpa [twoGapWord, show i = r + s + 1 by omega] using model.lastBit

private theorem twoGap_advances {a m n} (model : TwoGapLayout m n a) (hm : 0 < m) (hn : 0 < n)
    (r s i : Nat) (hr : m ≤ r) (hs : n ≤ s) (fit : i < r + s + 2) :
    a.target (twoGapPhase m n r s i) (twoGapSlot r s i) =
      some (twoGapPhase m n r s ((i + 1) % (r + s + 2))) := by
  by_cases stop : i = r + s + 1
  · subst i
    rw [show r + s + 1 + 1 = r + s + 2 by omega, Nat.mod_self]
    simpa only [twoGapPhase, twoGapSlot, show ¬ r + s + 1 < r by omega, show ¬ r + s + 1 = r by omega,
      Nat.lt_irrefl, show 0 < r by omega, show ¬ r + s + 1 + 1 = r by omega,
      show ¬ r + s + 1 + 1 = r + s + 1 by omega, or_self, decide_false, ite_false, ite_true,
      Nat.zero_min] using model.restart
  rw [Nat.mod_eq_of_lt (by omega : i + 1 < r + s + 2)]
  by_cases early : i < m - 1
  · simpa only [twoGapPhase, twoGapSlot, show i < r by omega, show i + 1 < r by omega,
      show ¬ i + 1 = r by omega, show ¬ i + 1 = r + s + 1 by omega, or_self, decide_false, ite_true,
      Nat.min_eq_left (by omega : i ≤ m - 1), Nat.min_eq_left (by omega : i + 1 ≤ m - 1)] using
      model.firstStep ⟨i, early⟩
  by_cases firstLoop : i + 1 < r
  · simpa only [twoGapPhase, twoGapSlot, show i < r by omega, firstLoop, show ¬ i + 1 = r by omega,
      show ¬ i + 1 = r + s + 1 by omega, or_self, decide_false, ite_true,
      Nat.min_eq_right (by omega : m - 1 ≤ i), Nat.min_eq_right (by omega : m - 1 ≤ i + 1)] using
      model.firstLoop
  by_cases cut : i + 1 = r
  · simpa only [twoGapPhase, twoGapSlot, show i < r by omega, cut, Nat.lt_irrefl, ite_true, ite_false,
      Nat.min_eq_right (by omega : m - 1 ≤ i), true_or, decide_true] using model.firstExit
  have after : ¬ i < r := by omega
  have afterNext : ¬ i + 1 < r := by omega
  by_cases head : i = r
  · simpa only [twoGapPhase, twoGapSlot, after, afterNext, head, Nat.lt_irrefl, Nat.add_one_ne_self,
      show ¬ r + 1 < r by omega, show r + 1 < r + s + 1 by omega, show ¬ r + 1 = r + s + 1 by omega,
      or_self, decide_false, ite_true, ite_false, show r + 1 - r - 1 = 0 by omega,
      Nat.zero_min] using model.headStep
  have reading : i < r + s + 1 := by omega
  by_cases exit : i + 1 = r + s + 1
  · simpa only [twoGapPhase, twoGapSlot, after, afterNext, head, cut, reading, exit,
      show ¬ r + s + 1 = r by omega, show ¬ r + s + 1 < r by omega, Nat.lt_irrefl,
      ite_true, ite_false, false_or, decide_true,
      Nat.min_eq_right (by omega : n - 1 ≤ i - r - 1)] using model.secondExit
  have nextRead : i + 1 < r + s + 1 := by omega
  by_cases earlySecond : i - r - 1 < n - 1
  · simpa only [twoGapPhase, twoGapSlot, after, afterNext, head, cut, reading, nextRead, exit, or_self,
      decide_false, ite_false, ite_true, Nat.min_eq_left (by omega : i - r - 1 ≤ n - 1),
      show i + 1 - r - 1 = i - r - 1 + 1 by omega,
      Nat.min_eq_left (by omega : i - r - 1 + 1 ≤ n - 1)] using
      model.secondStep ⟨i - r - 1, earlySecond⟩
  · simpa only [twoGapPhase, twoGapSlot, after, afterNext, head, cut, reading, nextRead, exit, or_self,
      decide_false, ite_false, ite_true, Nat.min_eq_right (by omega : n - 1 ≤ i - r - 1),
      Nat.min_eq_right (by omega : n - 1 ≤ i + 1 - r - 1)] using model.secondLoop

/-- Every periodic two-gap word `1^r 0 1^s 0` (`r ≥ m, s ≥ n`) supplies a valid periodic
    `Drive a x j` for any `TwoGapLayout m n a`. -/
theorem admits_twoGap {a m n} (model : TwoGapLayout m n a) (hm : 0 < m) (hn : 0 < n)
    {x : Int → Bool} (j : Int) (T r s : Nat) (hr : m ≤ r) (hs : n ≤ s)
    (tail : ∀ k, evol x (T + k) j = twoGapWord r s (k % (r + s + 2))) :
    Nonempty (Drive a x j) := by
  refine ⟨⟨T, r + s + 2, by omega, fun i => twoGapPhase m n r s i.val,
    fun i => twoGapSlot r s i.val, fun i => twoGap_fit model hn r s i.val, ?_, ?_⟩⟩
  · intro k
    change a.target (twoGapPhase m n r s (k % (r + s + 2))) (twoGapSlot r s (k % (r + s + 2))) =
      some (twoGapPhase m n r s ((k + 1) % (r + s + 2)))
    rw [← Nat.mod_add_mod]
    exact twoGap_advances model hm hn r s _ hr hs (Nat.mod_lt _ (by omega))
  · intro k
    rw [tail]
    exact (twoGap_color model hm hn r s _ (Nat.mod_lt _ (by omega))).symm

-- ============================================================================
-- Part 5: Constructive NFA Witnesses and Nontrivial 2-Layer Wildcard Exclusion
-- ============================================================================

/-- Explicit finite NFA of size `m + 2*(L - 2) + 2` implementing `PaddedLayout pad m L`. -/
def paddedNFA (pad : Bool) (m L : Nat) : NFA where
  count := paddedLast m L + 1
  bit p :=
    if p < m then pad
    else if p = m ∨ p = paddedLast m L then !pad
    else decide ((p - (m + 1)) % 2 = 1)
  target p sl :=
    if p + 1 < m then if sl then none else some (p + 1)
    else if p + 1 = m then if sl then some m else some (m - 1)
    else if p = m then some (paddedInner m 0 sl)
    else if p = paddedLast m L then if sl then none else some 0
    else if p < paddedLast m L then
      let i := (p - (m + 1)) / 2
      if i + 1 < L - 2 then some (paddedInner m (i + 1) sl)
      else if sl then none else some (paddedLast m L)
    else none

/-- `paddedNFA pad m L` constructively satisfies `PaddedLayout pad m L` for all `m > 0, L ≥ 3`. -/
theorem paddedNFA_layout (pad : Bool) (m L : Nat) (hm : 0 < m) (hL : 3 ≤ L) :
    PaddedLayout pad m L (paddedNFA pad m L) where
  count := rfl
  padBit i := by
    simp only [paddedNFA, i.isLt, ite_true]
  headBit := by
    simp only [paddedNFA, Nat.lt_irrefl, true_or, ite_false, ite_true]
  tailBit := by
    have hgt : ¬ paddedLast m L < m := by unfold paddedLast; omega
    simp only [paddedNFA, hgt, or_true, ite_false, ite_true]
  innerBit i b := by
    have h1 : ¬ paddedInner m i.val b < m := by unfold paddedInner; omega
    have h2 : ¬ (paddedInner m i.val b = m ∨ paddedInner m i.val b = paddedLast m L) := by
      unfold paddedInner paddedLast
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    simp only [paddedNFA, h1, h2, ite_false]
    unfold paddedInner
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true]
    · exact decide_eq_false (by omega)
    · exact decide_eq_true (by omega)
  padStep i := by
    have h1 : i.val + 1 < m := by omega
    simp only [paddedNFA, h1, ite_true, Bool.false_eq_true, ite_false]
  padLoop := by
    have h1 : ¬ m - 1 + 1 < m := by omega
    have h2 : m - 1 + 1 = m := by omega
    dsimp only [paddedNFA]
    rw [ite_eq_right h1, ite_eq_left h2]; rfl
  padExit := by
    have h1 : ¬ m - 1 + 1 < m := by omega
    have h2 : m - 1 + 1 = m := by omega
    dsimp only [paddedNFA]
    rw [ite_eq_right h1, ite_eq_left h2]; rfl
  headStep b := by
    have h1 : ¬ m + 1 < m := by omega
    have h2 : ¬ m + 1 = m := by omega
    simp only [paddedNFA, h1, h2, ite_false, ite_true]
  innerStep i a' b := by
    have h1 : ¬ paddedInner m i.val a' + 1 < m := by unfold paddedInner; omega
    have h2 : ¬ paddedInner m i.val a' + 1 = m := by unfold paddedInner; omega
    have h3 : ¬ paddedInner m i.val a' = m := by unfold paddedInner; omega
    have h4 : ¬ paddedInner m i.val a' = paddedLast m L := by
      unfold paddedInner paddedLast
      cases a' <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h5 : paddedInner m i.val a' < paddedLast m L := by
      unfold paddedInner paddedLast
      cases a' <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have hdiv : (paddedInner m i.val a' - (m + 1)) / 2 = i.val := by
      unfold paddedInner
      cases a' <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h6 : i.val + 1 < L - 2 := by omega
    simp only [paddedNFA, h1, h2, h3, h4, h5, ite_false, ite_true, hdiv, h6]
  innerExit b := by
    have h1 : ¬ paddedInner m (L - 3) b + 1 < m := by unfold paddedInner; omega
    have h2 : ¬ paddedInner m (L - 3) b + 1 = m := by unfold paddedInner; omega
    have h3 : ¬ paddedInner m (L - 3) b = m := by unfold paddedInner; omega
    have h4 : ¬ paddedInner m (L - 3) b = paddedLast m L := by
      unfold paddedInner paddedLast
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h5 : paddedInner m (L - 3) b < paddedLast m L := by
      unfold paddedInner paddedLast
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have hdiv : (paddedInner m (L - 3) b - (m + 1)) / 2 = L - 3 := by
      unfold paddedInner
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h6 : ¬ L - 3 + 1 < L - 2 := by omega
    simp only [paddedNFA, h1, h2, h3, h4, h5, ite_false, ite_true, hdiv, h6, Bool.false_eq_true]
  tailStep := by
    have h1 : ¬ paddedLast m L + 1 < m := by unfold paddedLast; omega
    have h2 : ¬ paddedLast m L + 1 = m := by unfold paddedLast; omega
    have h3 : ¬ paddedLast m L = m := by unfold paddedLast; omega
    simp only [paddedNFA, h1, h2, h3, ite_false, ite_true, Bool.false_eq_true]

/-- Explicit finite NFA of size `m + n + 2` implementing `TwoGapLayout m n`. -/
def twoGapNFA (m n : Nat) : NFA where
  count := twoGapLast m n + 1
  bit p := !(decide (p = m ∨ p = twoGapLast m n))
  target p sl :=
    if p + 1 < m then if sl then none else some (p + 1)
    else if p + 1 = m then if sl then some m else some (m - 1)
    else if p = m then if sl then none else some (twoGapSecond m 0)
    else if p + 1 < twoGapLast m n then if sl then none else some (p + 1)
    else if p + 1 = twoGapLast m n then
      if sl then some (twoGapLast m n) else some (twoGapSecond m (n - 1))
    else if p = twoGapLast m n then if sl then none else some 0
    else none

/-- `twoGapNFA m n` constructively satisfies `TwoGapLayout m n` for all `m > 0, n > 0`. -/
theorem twoGapNFA_layout (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    TwoGapLayout m n (twoGapNFA m n) where
  count := rfl
  firstBit i := by
    have h1 : i.val ≠ m := by omega
    have h2 : i.val ≠ twoGapLast m n := by unfold twoGapLast twoGapSecond; omega
    simp only [twoGapNFA, h1, h2, or_self, decide_false, Bool.not_false]
  secondBit i := by
    have h1 : twoGapSecond m i.val ≠ m := by unfold twoGapSecond; omega
    have h2 : twoGapSecond m i.val ≠ twoGapLast m n := by unfold twoGapLast twoGapSecond; omega
    simp only [twoGapNFA, h1, h2, or_self, decide_false, Bool.not_false]
  headBit := by simp only [twoGapNFA, true_or, decide_true, Bool.not_true]
  lastBit := by simp only [twoGapNFA, or_true, decide_true, Bool.not_true]
  firstStep i := by
    have h1 : i.val + 1 < m := by omega
    simp only [twoGapNFA, h1, ite_true, Bool.false_eq_true, ite_false]
  firstLoop := by
    have h1 : ¬ m - 1 + 1 < m := by omega
    have h2 : m - 1 + 1 = m := by omega
    dsimp only [twoGapNFA]
    rw [ite_eq_right h1, ite_eq_left h2]; rfl
  firstExit := by
    have h1 : ¬ m - 1 + 1 < m := by omega
    have h2 : m - 1 + 1 = m := by omega
    dsimp only [twoGapNFA]
    rw [ite_eq_right h1, ite_eq_left h2]; rfl
  headStep := by
    have h1 : ¬ m + 1 < m := by omega
    have h2 : ¬ m + 1 = m := by omega
    simp only [twoGapNFA, h1, h2, ite_false, ite_true, Bool.false_eq_true]
  secondStep i := by
    have h1 : ¬ twoGapSecond m i.val + 1 < m := by unfold twoGapSecond; omega
    have h2 : ¬ twoGapSecond m i.val + 1 = m := by unfold twoGapSecond; omega
    have h3 : ¬ twoGapSecond m i.val = m := by unfold twoGapSecond; omega
    have h4 : twoGapSecond m i.val + 1 < twoGapLast m n := by unfold twoGapLast twoGapSecond; omega
    have h5 : twoGapSecond m i.val + 1 = twoGapSecond m (i.val + 1) := by unfold twoGapSecond; omega
    simp only [twoGapNFA, h1, h2, h3, h4, ite_false, ite_true, Bool.false_eq_true]
    rw [h5]
  secondLoop := by
    have h1 : ¬ twoGapSecond m (n - 1) + 1 < m := by unfold twoGapSecond; omega
    have h2 : ¬ twoGapSecond m (n - 1) + 1 = m := by unfold twoGapSecond; omega
    have h3 : ¬ twoGapSecond m (n - 1) = m := by unfold twoGapSecond; omega
    have h4 : ¬ twoGapSecond m (n - 1) + 1 < twoGapLast m n := by unfold twoGapLast twoGapSecond; omega
    have h5 : twoGapSecond m (n - 1) + 1 = twoGapLast m n := by unfold twoGapLast twoGapSecond; omega
    dsimp only [twoGapNFA]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]; rfl
  secondExit := by
    have h1 : ¬ twoGapSecond m (n - 1) + 1 < m := by unfold twoGapSecond; omega
    have h2 : ¬ twoGapSecond m (n - 1) + 1 = m := by unfold twoGapSecond; omega
    have h3 : ¬ twoGapSecond m (n - 1) = m := by unfold twoGapSecond; omega
    have h4 : ¬ twoGapSecond m (n - 1) + 1 < twoGapLast m n := by unfold twoGapLast twoGapSecond; omega
    have h5 : twoGapSecond m (n - 1) + 1 = twoGapLast m n := by unfold twoGapLast twoGapSecond; omega
    dsimp only [twoGapNFA]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]; rfl
  restart := by
    have h1 : ¬ twoGapLast m n + 1 < m := by unfold twoGapLast twoGapSecond; omega
    have h2 : ¬ twoGapLast m n + 1 = m := by unfold twoGapLast twoGapSecond; omega
    have h3 : ¬ twoGapLast m n = m := by unfold twoGapLast twoGapSecond; omega
    have h4 : ¬ twoGapLast m n + 1 < twoGapLast m n := by omega
    have h5 : ¬ twoGapLast m n + 1 = twoGapLast m n := by omega
    simp only [twoGapNFA, h1, h2, h3, h4, h5, ite_false, ite_true, Bool.false_eq_true]

set_option maxRecDepth 2000 in
private def black9W4Rows : Array Node :=
#[
  ⟨0,0,2,0,0⟩, ⟨1,0,2,0,0⟩, ⟨2,2,0,0,0⟩, ⟨3,0,2,0,0⟩, ⟨4,4,0,0,0⟩, ⟨5,0,2,0,0⟩, ⟨6,0,2,0,0⟩, ⟨7,0,2,0,0⟩,
  ⟨8,0,2,0,0⟩, ⟨9,0,2,0,0⟩, ⟨10,5,0,0,0⟩, ⟨11,0,2,0,0⟩, ⟨12,0,2,0,0⟩, ⟨13,0,2,0,0⟩, ⟨14,0,2,0,0⟩, ⟨15,0,2,0,0⟩,
  ⟨16,0,2,0,0⟩, ⟨17,0,2,0,0⟩, ⟨18,0,2,0,0⟩, ⟨19,7,0,0,0⟩, ⟨20,0,2,0,0⟩, ⟨21,8,0,0,0⟩, ⟨22,1,0,0,0⟩, ⟨23,0,2,0,0⟩,
  ⟨24,0,2,0,0⟩, ⟨25,0,2,0,0⟩, ⟨26,0,2,0,0⟩, ⟨27,9,0,0,0⟩, ⟨28,0,2,0,0⟩, ⟨29,0,2,0,0⟩, ⟨30,0,2,0,0⟩, ⟨31,3,0,0,0⟩,
  ⟨32,0,2,0,0⟩, ⟨33,0,2,0,0⟩, ⟨34,0,2,0,0⟩, ⟨35,11,0,0,0⟩, ⟨36,0,2,0,0⟩, ⟨37,12,0,0,0⟩, ⟨38,0,2,0,0⟩, ⟨39,0,2,0,0⟩,
  ⟨40,0,2,0,0⟩, ⟨41,0,2,0,0⟩, ⟨42,0,2,0,0⟩, ⟨43,13,0,0,0⟩, ⟨44,6,0,0,0⟩, ⟨45,0,2,0,0⟩, ⟨46,0,2,0,0⟩, ⟨47,0,2,0,0⟩,
  ⟨48,0,2,0,0⟩, ⟨49,0,2,0,0⟩, ⟨50,0,2,0,0⟩, ⟨51,15,0,0,0⟩, ⟨52,0,2,0,0⟩, ⟨53,16,0,0,0⟩, ⟨54,0,2,0,0⟩, ⟨55,0,2,0,0⟩,
  ⟨56,0,2,0,0⟩, ⟨57,0,2,0,0⟩, ⟨58,0,2,0,0⟩, ⟨59,17,0,0,0⟩, ⟨60,10,0,0,0⟩, ⟨61,0,2,0,0⟩, ⟨62,0,2,0,0⟩, ⟨63,0,2,0,0⟩,
  ⟨64,0,2,0,0⟩, ⟨65,0,2,0,0⟩, ⟨66,0,2,0,0⟩, ⟨67,19,0,0,0⟩, ⟨68,0,2,0,0⟩, ⟨69,20,0,0,0⟩, ⟨70,0,2,0,0⟩, ⟨71,0,2,0,0⟩,
  ⟨72,0,2,0,0⟩, ⟨73,0,2,0,0⟩, ⟨74,0,2,0,0⟩, ⟨75,21,0,0,0⟩, ⟨76,14,0,0,0⟩, ⟨77,0,2,0,0⟩, ⟨78,0,2,0,0⟩, ⟨79,0,2,0,0⟩,
  ⟨80,0,2,0,0⟩, ⟨81,0,2,0,0⟩, ⟨82,0,2,0,0⟩, ⟨83,23,0,0,0⟩, ⟨84,0,2,0,0⟩, ⟨85,24,0,0,0⟩, ⟨86,0,2,0,0⟩, ⟨87,0,2,0,0⟩,
  ⟨88,0,2,0,0⟩, ⟨89,0,2,0,0⟩, ⟨90,0,2,0,0⟩, ⟨91,25,0,0,0⟩, ⟨92,18,0,0,0⟩, ⟨93,0,2,0,0⟩, ⟨94,0,2,0,0⟩, ⟨95,0,2,0,0⟩,
  ⟨96,0,2,0,0⟩, ⟨97,0,2,0,0⟩, ⟨98,0,2,0,0⟩, ⟨99,27,0,0,0⟩, ⟨100,0,2,0,0⟩, ⟨101,28,0,0,0⟩, ⟨102,0,2,0,0⟩, ⟨103,0,2,0,0⟩,
  ⟨104,0,2,0,0⟩, ⟨105,0,2,0,0⟩, ⟨106,0,2,0,0⟩, ⟨107,29,0,0,0⟩, ⟨108,22,0,0,0⟩, ⟨109,0,2,0,0⟩, ⟨110,0,2,0,0⟩, ⟨111,0,2,0,0⟩,
  ⟨112,0,2,0,0⟩, ⟨113,0,2,0,0⟩, ⟨114,0,2,0,0⟩, ⟨115,31,0,0,0⟩, ⟨116,0,2,0,0⟩, ⟨117,32,0,0,0⟩, ⟨118,0,2,0,0⟩, ⟨119,0,2,0,0⟩,
  ⟨120,0,2,0,0⟩, ⟨121,0,2,0,0⟩, ⟨122,0,2,0,0⟩, ⟨123,33,0,0,0⟩, ⟨124,26,0,0,0⟩, ⟨125,0,2,0,0⟩, ⟨126,0,2,0,0⟩, ⟨127,0,2,0,0⟩,
  ⟨128,0,2,0,0⟩, ⟨129,0,2,0,0⟩, ⟨130,0,2,0,0⟩, ⟨131,35,0,0,0⟩, ⟨132,0,2,0,0⟩, ⟨133,36,0,0,0⟩, ⟨134,0,2,0,0⟩, ⟨135,0,2,0,0⟩,
  ⟨136,0,2,0,0⟩, ⟨137,0,2,0,0⟩, ⟨138,0,2,0,0⟩, ⟨139,37,0,0,0⟩, ⟨140,30,0,0,0⟩, ⟨141,0,2,0,0⟩, ⟨142,0,2,0,0⟩, ⟨143,0,2,0,0⟩,
  ⟨144,0,2,0,0⟩, ⟨145,0,2,0,0⟩, ⟨146,0,2,0,0⟩, ⟨147,40,0,0,0⟩, ⟨148,0,2,0,0⟩, ⟨149,41,0,0,0⟩, ⟨150,0,2,0,0⟩, ⟨151,0,2,0,0⟩,
  ⟨152,0,2,0,0⟩, ⟨153,0,2,0,0⟩, ⟨154,0,2,0,0⟩, ⟨155,42,0,0,0⟩, ⟨156,34,0,0,0⟩, ⟨157,0,2,0,0⟩, ⟨158,0,2,0,0⟩, ⟨159,0,2,0,0⟩,
  ⟨160,0,2,0,0⟩, ⟨161,0,2,0,0⟩, ⟨162,43,0,0,0⟩, ⟨163,0,2,0,0⟩, ⟨164,44,0,0,0⟩, ⟨165,0,2,0,0⟩, ⟨166,0,2,0,0⟩, ⟨167,0,2,0,0⟩,
  ⟨168,0,2,0,0⟩, ⟨169,0,2,0,0⟩, ⟨170,45,0,0,0⟩, ⟨171,0,2,0,0⟩, ⟨172,0,2,0,0⟩, ⟨173,38,0,0,0⟩, ⟨174,0,2,0,0⟩, ⟨175,0,2,0,0⟩,
  ⟨176,0,2,0,0⟩, ⟨177,0,2,0,0⟩, ⟨178,46,0,0,0⟩, ⟨179,0,2,0,0⟩, ⟨180,47,0,0,0⟩, ⟨181,0,2,0,0⟩, ⟨182,0,2,0,0⟩, ⟨183,0,2,0,0⟩,
  ⟨184,0,2,0,0⟩, ⟨185,0,2,0,0⟩, ⟨186,48,0,0,0⟩, ⟨187,0,2,0,0⟩, ⟨188,0,2,0,0⟩, ⟨189,39,0,0,0⟩, ⟨190,0,2,0,0⟩, ⟨191,0,2,0,0⟩,
  ⟨192,0,2,0,0⟩, ⟨193,0,2,0,0⟩, ⟨194,0,2,0,0⟩, ⟨195,0,2,0,0⟩, ⟨196,0,2,0,0⟩, ⟨197,0,2,0,0⟩, ⟨198,0,2,0,0⟩, ⟨199,0,2,0,0⟩,
  ⟨200,0,2,0,0⟩, ⟨201,0,2,0,0⟩, ⟨202,0,2,0,0⟩, ⟨203,0,2,0,0⟩, ⟨204,0,2,0,0⟩, ⟨205,0,2,0,0⟩, ⟨206,0,2,0,0⟩, ⟨207,0,2,0,0⟩
]

private def black9W4Index : Index :=
  (.node (.node (.node (.node (.node (.node (.node (.node .empty ⟨0,0,2,0,0⟩ .empty) ⟨1,0,2,0,0⟩ (.node .empty ⟨2,2,0,0,0⟩ .empty)) ⟨3,0,2,0,0⟩ (.node (.node .empty ⟨4,4,0,0,0⟩ .empty) ⟨5,0,2,0,0⟩ .empty)) ⟨6,0,2,0,0⟩ (.node (.node (.node .empty ⟨7,0,2,0,0⟩ .empty) ⟨8,0,2,0,0⟩ (.node .empty ⟨9,0,2,0,0⟩ .empty)) ⟨10,5,0,0,0⟩ (.node (.node .empty ⟨11,0,2,0,0⟩ .empty) ⟨12,0,2,0,0⟩ .empty))) ⟨13,0,2,0,0⟩ (.node (.node (.node (.node .empty ⟨14,0,2,0,0⟩ .empty) ⟨15,0,2,0,0⟩ (.node .empty ⟨16,0,2,0,0⟩ .empty)) ⟨17,0,2,0,0⟩ (.node (.node .empty ⟨18,0,2,0,0⟩ .empty) ⟨19,7,0,0,0⟩ .empty)) ⟨20,0,2,0,0⟩ (.node (.node (.node .empty ⟨21,8,0,0,0⟩ .empty) ⟨22,1,0,0,0⟩ .empty) ⟨23,0,2,0,0⟩ (.node (.node .empty ⟨24,0,2,0,0⟩ .empty) ⟨25,0,2,0,0⟩ .empty)))) ⟨26,0,2,0,0⟩ (.node (.node (.node (.node (.node .empty ⟨27,9,0,0,0⟩ .empty) ⟨28,0,2,0,0⟩ (.node .empty ⟨29,0,2,0,0⟩ .empty)) ⟨30,0,2,0,0⟩ (.node (.node .empty ⟨31,3,0,0,0⟩ .empty) ⟨32,0,2,0,0⟩ .empty)) ⟨33,0,2,0,0⟩ (.node (.node (.node .empty ⟨34,0,2,0,0⟩ .empty) ⟨35,11,0,0,0⟩ .empty) ⟨36,0,2,0,0⟩ (.node (.node .empty ⟨37,12,0,0,0⟩ .empty) ⟨38,0,2,0,0⟩ .empty))) ⟨39,0,2,0,0⟩ (.node (.node (.node (.node .empty ⟨40,0,2,0,0⟩ .empty) ⟨41,0,2,0,0⟩ (.node .empty ⟨42,0,2,0,0⟩ .empty)) ⟨43,13,0,0,0⟩ (.node (.node .empty ⟨44,6,0,0,0⟩ .empty) ⟨45,0,2,0,0⟩ .empty)) ⟨46,0,2,0,0⟩ (.node (.node (.node .empty ⟨47,0,2,0,0⟩ .empty) ⟨48,0,2,0,0⟩ .empty) ⟨49,0,2,0,0⟩ (.node (.node .empty ⟨50,0,2,0,0⟩ .empty) ⟨51,15,0,0,0⟩ .empty))))) ⟨52,0,2,0,0⟩ (.node (.node (.node (.node (.node (.node .empty ⟨53,16,0,0,0⟩ .empty) ⟨54,0,2,0,0⟩ (.node .empty ⟨55,0,2,0,0⟩ .empty)) ⟨56,0,2,0,0⟩ (.node (.node .empty ⟨57,0,2,0,0⟩ .empty) ⟨58,0,2,0,0⟩ .empty)) ⟨59,17,0,0,0⟩ (.node (.node (.node .empty ⟨60,10,0,0,0⟩ .empty) ⟨61,0,2,0,0⟩ .empty) ⟨62,0,2,0,0⟩ (.node (.node .empty ⟨63,0,2,0,0⟩ .empty) ⟨64,0,2,0,0⟩ .empty))) ⟨65,0,2,0,0⟩ (.node (.node (.node (.node .empty ⟨66,0,2,0,0⟩ .empty) ⟨67,19,0,0,0⟩ (.node .empty ⟨68,0,2,0,0⟩ .empty)) ⟨69,20,0,0,0⟩ (.node (.node .empty ⟨70,0,2,0,0⟩ .empty) ⟨71,0,2,0,0⟩ .empty)) ⟨72,0,2,0,0⟩ (.node (.node (.node .empty ⟨73,0,2,0,0⟩ .empty) ⟨74,0,2,0,0⟩ .empty) ⟨75,21,0,0,0⟩ (.node (.node .empty ⟨76,14,0,0,0⟩ .empty) ⟨77,0,2,0,0⟩ .empty)))) ⟨78,0,2,0,0⟩ (.node (.node (.node (.node (.node .empty ⟨79,0,2,0,0⟩ .empty) ⟨80,0,2,0,0⟩ (.node .empty ⟨81,0,2,0,0⟩ .empty)) ⟨82,0,2,0,0⟩ (.node (.node .empty ⟨83,23,0,0,0⟩ .empty) ⟨84,0,2,0,0⟩ .empty)) ⟨85,24,0,0,0⟩ (.node (.node (.node .empty ⟨86,0,2,0,0⟩ .empty) ⟨87,0,2,0,0⟩ .empty) ⟨88,0,2,0,0⟩ (.node (.node .empty ⟨89,0,2,0,0⟩ .empty) ⟨90,0,2,0,0⟩ .empty))) ⟨91,25,0,0,0⟩ (.node (.node (.node (.node .empty ⟨92,18,0,0,0⟩ .empty) ⟨93,0,2,0,0⟩ (.node .empty ⟨94,0,2,0,0⟩ .empty)) ⟨95,0,2,0,0⟩ (.node (.node .empty ⟨96,0,2,0,0⟩ .empty) ⟨97,0,2,0,0⟩ .empty)) ⟨98,0,2,0,0⟩ (.node (.node (.node .empty ⟨99,27,0,0,0⟩ .empty) ⟨100,0,2,0,0⟩ .empty) ⟨101,28,0,0,0⟩ (.node (.node .empty ⟨102,0,2,0,0⟩ .empty) ⟨103,0,2,0,0⟩ .empty)))))) ⟨104,0,2,0,0⟩ (.node (.node (.node (.node (.node (.node (.node .empty ⟨105,0,2,0,0⟩ .empty) ⟨106,0,2,0,0⟩ (.node .empty ⟨107,29,0,0,0⟩ .empty)) ⟨108,22,0,0,0⟩ (.node (.node .empty ⟨109,0,2,0,0⟩ .empty) ⟨110,0,2,0,0⟩ .empty)) ⟨111,0,2,0,0⟩ (.node (.node (.node .empty ⟨112,0,2,0,0⟩ .empty) ⟨113,0,2,0,0⟩ .empty) ⟨114,0,2,0,0⟩ (.node (.node .empty ⟨115,31,0,0,0⟩ .empty) ⟨116,0,2,0,0⟩ .empty))) ⟨117,32,0,0,0⟩ (.node (.node (.node (.node .empty ⟨118,0,2,0,0⟩ .empty) ⟨119,0,2,0,0⟩ (.node .empty ⟨120,0,2,0,0⟩ .empty)) ⟨121,0,2,0,0⟩ (.node (.node .empty ⟨122,0,2,0,0⟩ .empty) ⟨123,33,0,0,0⟩ .empty)) ⟨124,26,0,0,0⟩ (.node (.node (.node .empty ⟨125,0,2,0,0⟩ .empty) ⟨126,0,2,0,0⟩ .empty) ⟨127,0,2,0,0⟩ (.node (.node .empty ⟨128,0,2,0,0⟩ .empty) ⟨129,0,2,0,0⟩ .empty)))) ⟨130,0,2,0,0⟩ (.node (.node (.node (.node (.node .empty ⟨131,35,0,0,0⟩ .empty) ⟨132,0,2,0,0⟩ (.node .empty ⟨133,36,0,0,0⟩ .empty)) ⟨134,0,2,0,0⟩ (.node (.node .empty ⟨135,0,2,0,0⟩ .empty) ⟨136,0,2,0,0⟩ .empty)) ⟨137,0,2,0,0⟩ (.node (.node (.node .empty ⟨138,0,2,0,0⟩ .empty) ⟨139,37,0,0,0⟩ .empty) ⟨140,30,0,0,0⟩ (.node (.node .empty ⟨141,0,2,0,0⟩ .empty) ⟨142,0,2,0,0⟩ .empty))) ⟨143,0,2,0,0⟩ (.node (.node (.node (.node .empty ⟨144,0,2,0,0⟩ .empty) ⟨145,0,2,0,0⟩ (.node .empty ⟨146,0,2,0,0⟩ .empty)) ⟨147,40,0,0,0⟩ (.node (.node .empty ⟨148,0,2,0,0⟩ .empty) ⟨149,41,0,0,0⟩ .empty)) ⟨150,0,2,0,0⟩ (.node (.node (.node .empty ⟨151,0,2,0,0⟩ .empty) ⟨152,0,2,0,0⟩ .empty) ⟨153,0,2,0,0⟩ (.node (.node .empty ⟨154,0,2,0,0⟩ .empty) ⟨155,42,0,0,0⟩ .empty))))) ⟨156,34,0,0,0⟩ (.node (.node (.node (.node (.node (.node .empty ⟨157,0,2,0,0⟩ .empty) ⟨158,0,2,0,0⟩ (.node .empty ⟨159,0,2,0,0⟩ .empty)) ⟨160,0,2,0,0⟩ (.node (.node .empty ⟨161,0,2,0,0⟩ .empty) ⟨162,43,0,0,0⟩ .empty)) ⟨163,0,2,0,0⟩ (.node (.node (.node .empty ⟨164,44,0,0,0⟩ .empty) ⟨165,0,2,0,0⟩ .empty) ⟨166,0,2,0,0⟩ (.node (.node .empty ⟨167,0,2,0,0⟩ .empty) ⟨168,0,2,0,0⟩ .empty))) ⟨169,0,2,0,0⟩ (.node (.node (.node (.node .empty ⟨170,45,0,0,0⟩ .empty) ⟨171,0,2,0,0⟩ (.node .empty ⟨172,0,2,0,0⟩ .empty)) ⟨173,38,0,0,0⟩ (.node (.node .empty ⟨174,0,2,0,0⟩ .empty) ⟨175,0,2,0,0⟩ .empty)) ⟨176,0,2,0,0⟩ (.node (.node (.node .empty ⟨177,0,2,0,0⟩ .empty) ⟨178,46,0,0,0⟩ .empty) ⟨179,0,2,0,0⟩ (.node (.node .empty ⟨180,47,0,0,0⟩ .empty) ⟨181,0,2,0,0⟩ .empty)))) ⟨182,0,2,0,0⟩ (.node (.node (.node (.node (.node .empty ⟨183,0,2,0,0⟩ .empty) ⟨184,0,2,0,0⟩ (.node .empty ⟨185,0,2,0,0⟩ .empty)) ⟨186,48,0,0,0⟩ (.node (.node .empty ⟨187,0,2,0,0⟩ .empty) ⟨188,0,2,0,0⟩ .empty)) ⟨189,39,0,0,0⟩ (.node (.node (.node .empty ⟨190,0,2,0,0⟩ .empty) ⟨191,0,2,0,0⟩ .empty) ⟨192,0,2,0,0⟩ (.node (.node .empty ⟨193,0,2,0,0⟩ .empty) ⟨194,0,2,0,0⟩ .empty))) ⟨195,0,2,0,0⟩ (.node (.node (.node (.node .empty ⟨196,0,2,0,0⟩ .empty) ⟨197,0,2,0,0⟩ (.node .empty ⟨198,0,2,0,0⟩ .empty)) ⟨199,0,2,0,0⟩ (.node (.node .empty ⟨200,0,2,0,0⟩ .empty) ⟨201,0,2,0,0⟩ .empty)) ⟨202,0,2,0,0⟩ (.node (.node (.node .empty ⟨203,0,2,0,0⟩ .empty) ⟨204,0,2,0,0⟩ .empty) ⟨205,0,2,0,0⟩ (.node (.node .empty ⟨206,0,2,0,0⟩ .empty) ⟨207,0,2,0,0⟩ .empty)))))))

set_option maxRecDepth 2000 in
private def black9W5Rows : Array Node :=
#[
  ⟨0,0,1,0,0⟩, ⟨1,1,0,0,0⟩, ⟨3,0,1,0,1⟩, ⟨5,0,1,0,1⟩, ⟨6,0,1,0,0⟩, ⟨7,3,0,0,0⟩, ⟨8,5,0,0,0⟩, ⟨9,8,0,0,0⟩,
  ⟨11,9,0,0,0⟩, ⟨12,0,1,0,0⟩, ⟨13,0,1,0,1⟩, ⟨14,0,1,0,0⟩, ⟨15,0,1,0,1⟩, ⟨16,0,1,0,0⟩, ⟨17,10,0,0,0⟩, ⟨19,0,1,0,1⟩,
  ⟨21,0,1,0,1⟩, ⟨22,0,1,0,0⟩, ⟨23,11,0,0,0⟩, ⟨24,0,1,0,0⟩, ⟨25,12,0,0,0⟩, ⟨27,0,1,0,1⟩, ⟨28,0,1,0,0⟩, ⟨29,0,1,0,1⟩,
  ⟨30,0,1,0,0⟩, ⟨31,0,1,0,1⟩, ⟨32,0,1,0,2⟩, ⟨33,0,1,0,3⟩, ⟨34,0,1,0,3⟩, ⟨36,0,1,0,2⟩, ⟨39,0,1,0,3⟩, ⟨40,0,1,0,2⟩,
  ⟨41,13,0,0,0⟩, ⟨42,0,1,0,3⟩, ⟨44,0,1,0,2⟩, ⟨45,0,1,0,3⟩, ⟨46,7,0,0,0⟩, ⟨48,0,1,0,2⟩, ⟨49,0,1,0,3⟩, ⟨50,0,1,0,3⟩,
  ⟨52,0,1,0,2⟩, ⟨55,0,1,0,3⟩, ⟨56,2,0,0,0⟩, ⟨57,0,1,0,3⟩, ⟨58,0,1,0,3⟩, ⟨60,0,1,0,2⟩, ⟨61,4,0,0,0⟩, ⟨62,6,0,0,0⟩,
  ⟨64,16,0,0,0⟩, ⟨65,0,1,0,5⟩, ⟨66,0,1,0,4⟩, ⟨68,0,1,0,4⟩, ⟨70,0,1,0,4⟩, ⟨71,0,1,0,5⟩, ⟨72,0,1,0,4⟩, ⟨73,17,0,0,0⟩,
  ⟨74,0,1,0,4⟩, ⟨77,0,1,0,5⟩, ⟨78,0,1,0,4⟩, ⟨79,0,1,0,5⟩, ⟨80,0,1,0,4⟩, ⟨81,0,1,0,5⟩, ⟨82,0,1,0,4⟩, ⟨84,0,1,0,4⟩,
  ⟨86,0,1,0,4⟩, ⟨87,0,1,0,5⟩, ⟨88,0,1,0,4⟩, ⟨89,0,1,0,5⟩, ⟨90,0,1,0,4⟩, ⟨93,0,1,0,5⟩, ⟨94,0,1,0,4⟩, ⟨95,0,1,0,5⟩,
  ⟨96,0,1,0,6⟩, ⟨97,14,0,0,0⟩, ⟨98,0,1,0,6⟩, ⟨100,0,1,0,6⟩, ⟨102,0,1,0,6⟩, ⟨103,34,0,0,0⟩, ⟨104,0,1,0,6⟩, ⟨105,35,0,0,0⟩,
  ⟨106,0,1,0,6⟩, ⟨109,0,1,0,6⟩, ⟨110,0,1,0,6⟩, ⟨111,0,1,0,6⟩, ⟨112,0,1,0,6⟩, ⟨113,15,0,0,0⟩, ⟨114,0,1,0,6⟩, ⟨116,0,1,0,6⟩,
  ⟨118,0,1,0,6⟩, ⟨119,0,1,0,6⟩, ⟨120,0,1,0,6⟩, ⟨121,0,1,0,6⟩, ⟨122,0,1,0,6⟩, ⟨125,0,1,0,6⟩, ⟨126,0,1,0,6⟩, ⟨127,0,1,0,6⟩,
  ⟨128,0,1,0,7⟩, ⟨129,0,1,0,7⟩, ⟨130,0,1,0,7⟩, ⟨132,0,1,0,7⟩, ⟨134,0,1,0,7⟩, ⟨135,55,0,0,0⟩, ⟨136,32,0,0,0⟩, ⟨137,56,0,0,0⟩,
  ⟨138,0,1,0,7⟩, ⟨141,0,1,0,7⟩, ⟨142,0,1,0,7⟩, ⟨143,0,1,0,7⟩, ⟨144,0,1,0,7⟩, ⟨145,0,1,0,7⟩, ⟨146,0,1,0,7⟩, ⟨148,0,1,0,7⟩,
  ⟨150,0,1,0,7⟩, ⟨151,0,1,0,7⟩, ⟨152,33,0,0,0⟩, ⟨153,0,1,0,7⟩, ⟨154,0,1,0,7⟩, ⟨157,0,1,0,7⟩, ⟨158,0,1,0,7⟩, ⟨159,0,1,0,7⟩,
  ⟨160,0,1,0,8⟩, ⟨161,0,1,0,8⟩, ⟨162,0,1,0,8⟩, ⟨164,0,1,0,8⟩, ⟨166,0,1,0,8⟩, ⟨167,76,0,0,0⟩, ⟨168,53,0,0,0⟩, ⟨169,77,0,0,0⟩,
  ⟨170,0,1,0,8⟩, ⟨173,31,0,0,0⟩, ⟨174,0,1,0,8⟩, ⟨175,0,1,0,8⟩, ⟨176,0,1,0,8⟩, ⟨177,0,1,0,8⟩, ⟨178,0,1,0,8⟩, ⟨180,0,1,0,8⟩,
  ⟨182,0,1,0,8⟩, ⟨183,0,1,0,8⟩, ⟨184,54,0,0,0⟩, ⟨185,0,1,0,8⟩, ⟨186,0,1,0,8⟩, ⟨189,28,0,0,0⟩, ⟨190,0,1,0,8⟩, ⟨191,0,1,0,8⟩,
  ⟨192,0,1,0,9⟩, ⟨193,0,1,0,9⟩, ⟨194,0,1,0,9⟩, ⟨196,27,0,0,0⟩, ⟨198,0,1,0,9⟩, ⟨199,90,0,0,0⟩, ⟨200,74,0,0,0⟩, ⟨201,91,0,0,0⟩,
  ⟨202,0,1,0,9⟩, ⟨205,52,0,0,0⟩, ⟨206,0,1,0,9⟩, ⟨207,0,1,0,9⟩, ⟨208,0,1,0,9⟩, ⟨209,0,1,0,9⟩, ⟨210,0,1,0,9⟩, ⟨212,30,0,0,0⟩,
  ⟨214,0,1,0,9⟩, ⟨215,0,1,0,9⟩, ⟨216,75,0,0,0⟩, ⟨217,0,1,0,9⟩, ⟨218,0,1,0,9⟩, ⟨221,49,0,0,0⟩, ⟨222,0,1,0,9⟩, ⟨223,0,1,0,9⟩,
  ⟨224,0,1,0,10⟩, ⟨225,0,1,0,10⟩, ⟨226,0,1,0,10⟩, ⟨228,48,0,0,0⟩, ⟨230,0,1,0,10⟩, ⟨231,100,0,0,0⟩, ⟨232,88,0,0,0⟩, ⟨233,101,0,0,0⟩,
  ⟨234,0,1,0,10⟩, ⟨237,73,0,0,0⟩, ⟨238,0,1,0,10⟩, ⟨239,25,0,0,0⟩, ⟨240,0,1,0,10⟩, ⟨241,0,1,0,10⟩, ⟨242,0,1,0,10⟩, ⟨244,51,0,0,0⟩,
  ⟨246,0,1,0,10⟩, ⟨247,29,0,0,0⟩, ⟨248,89,0,0,0⟩, ⟨249,0,1,0,10⟩, ⟨250,0,1,0,10⟩, ⟨253,70,0,0,0⟩, ⟨254,0,1,0,10⟩, ⟨255,26,0,0,0⟩,
  ⟨256,24,0,0,0⟩, ⟨257,0,1,0,11⟩, ⟨258,0,1,0,11⟩, ⟨260,69,0,0,0⟩, ⟨262,0,1,0,11⟩, ⟨263,112,0,0,0⟩, ⟨264,98,0,0,0⟩, ⟨265,113,0,0,0⟩,
  ⟨266,0,1,0,11⟩, ⟨269,87,0,0,0⟩, ⟨270,0,1,0,11⟩, ⟨271,46,0,0,0⟩, ⟨272,21,0,0,0⟩, ⟨273,0,1,0,11⟩, ⟨274,0,1,0,11⟩, ⟨276,72,0,0,0⟩,
  ⟨278,0,1,0,11⟩, ⟨279,50,0,0,0⟩, ⟨280,99,0,0,0⟩, ⟨281,0,1,0,11⟩, ⟨282,0,1,0,11⟩, ⟨285,83,0,0,0⟩, ⟨286,0,1,0,11⟩, ⟨287,47,0,0,0⟩,
  ⟨288,45,0,0,0⟩, ⟨289,22,0,0,0⟩, ⟨290,0,1,0,12⟩, ⟨292,82,0,0,0⟩, ⟨294,0,1,0,12⟩, ⟨295,122,0,0,0⟩, ⟨296,110,0,0,0⟩, ⟨297,123,0,0,0⟩,
  ⟨298,0,1,0,12⟩, ⟨301,97,0,0,0⟩, ⟨302,0,1,0,12⟩, ⟨303,67,0,0,0⟩, ⟨304,40,0,0,0⟩, ⟨305,23,0,0,0⟩, ⟨306,0,1,0,12⟩, ⟨308,86,0,0,0⟩,
  ⟨310,0,1,0,12⟩, ⟨311,71,0,0,0⟩, ⟨312,111,0,0,0⟩, ⟨313,20,0,0,0⟩, ⟨314,0,1,0,12⟩, ⟨317,94,0,0,0⟩, ⟨318,0,1,0,12⟩, ⟨319,68,0,0,0⟩,
  ⟨320,41,0,0,0⟩, ⟨321,61,0,0,0⟩, ⟨323,0,1,0,13⟩, ⟨325,92,0,0,0⟩, ⟨326,125,0,0,0⟩, ⟨327,0,1,0,13⟩, ⟨328,126,0,0,0⟩, ⟨329,116,0,0,0⟩,
  ⟨331,0,1,0,13⟩, ⟨332,105,0,0,0⟩, ⟨334,78,0,0,0⟩, ⟨335,18,0,0,0⟩, ⟨336,42,0,0,0⟩, ⟨337,58,0,0,0⟩, ⟨339,0,1,0,13⟩, ⟨341,95,0,0,0⟩,
  ⟨342,84,0,0,0⟩, ⟨343,0,1,0,13⟩, ⟨344,37,0,0,0⟩, ⟨345,117,0,0,0⟩, ⟨347,0,1,0,13⟩, ⟨348,103,0,0,0⟩, ⟨350,79,0,0,0⟩, ⟨351,0,1,0,13⟩,
  ⟨352,43,0,0,0⟩, ⟨353,66,0,0,0⟩, ⟨355,0,1,0,14⟩, ⟨357,93,0,0,0⟩, ⟨358,128,0,0,0⟩, ⟨359,0,1,0,14⟩, ⟨360,129,0,0,0⟩, ⟨361,120,0,0,0⟩,
  ⟨363,0,1,0,14⟩, ⟨364,109,0,0,0⟩, ⟨366,80,0,0,0⟩, ⟨367,19,0,0,0⟩, ⟨368,44,0,0,0⟩, ⟨369,63,0,0,0⟩, ⟨371,0,1,0,14⟩, ⟨373,96,0,0,0⟩,
  ⟨374,85,0,0,0⟩, ⟨375,0,1,0,14⟩, ⟨376,39,0,0,0⟩, ⟨377,121,0,0,0⟩, ⟨379,0,1,0,14⟩, ⟨380,107,0,0,0⟩, ⟨382,81,0,0,0⟩, ⟨383,0,1,0,14⟩,
  ⟨384,0,1,0,15⟩, ⟨385,0,1,0,16⟩, ⟨386,64,0,0,0⟩, ⟨387,59,0,0,0⟩, ⟨388,0,1,0,15⟩, ⟨389,0,1,0,16⟩, ⟨390,102,0,0,0⟩, ⟨391,106,0,0,0⟩,
  ⟨392,0,1,0,15⟩, ⟨393,0,1,0,16⟩, ⟨394,127,0,0,0⟩, ⟨395,124,0,0,0⟩, ⟨396,36,0,0,0⟩, ⟨397,38,0,0,0⟩, ⟨398,119,0,0,0⟩, ⟨399,115,0,0,0⟩,
  ⟨400,0,1,0,15⟩, ⟨401,0,1,0,16⟩, ⟨402,65,0,0,0⟩, ⟨403,60,0,0,0⟩, ⟨404,0,1,0,15⟩, ⟨405,0,1,0,16⟩, ⟨406,104,0,0,0⟩, ⟨407,108,0,0,0⟩,
  ⟨408,0,1,0,15⟩, ⟨409,0,1,0,16⟩, ⟨410,62,0,0,0⟩, ⟨411,57,0,0,0⟩, ⟨412,0,1,0,15⟩, ⟨413,0,1,0,16⟩, ⟨414,118,0,0,0⟩, ⟨415,114,0,0,0⟩
]

private def black9W5Index : Index :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .empty ⟨0,0,1,0,0⟩ .empty) ⟨1,1,0,0,0⟩ .empty) ⟨3,0,1,0,1⟩ (.node (.node .empty ⟨5,0,1,0,1⟩ .empty) ⟨6,0,1,0,0⟩ .empty)) ⟨7,3,0,0,0⟩ (.node (.node (.node .empty ⟨8,5,0,0,0⟩ .empty) ⟨9,8,0,0,0⟩ .empty) ⟨11,9,0,0,0⟩ (.node .empty ⟨12,0,1,0,0⟩ .empty))) ⟨13,0,1,0,1⟩ (.node (.node (.node (.node .empty ⟨14,0,1,0,0⟩ .empty) ⟨15,0,1,0,1⟩ .empty) ⟨16,0,1,0,0⟩ (.node .empty ⟨17,10,0,0,0⟩ .empty)) ⟨19,0,1,0,1⟩ (.node (.node (.node .empty ⟨21,0,1,0,1⟩ .empty) ⟨22,0,1,0,0⟩ .empty) ⟨23,11,0,0,0⟩ (.node .empty ⟨24,0,1,0,0⟩ .empty)))) ⟨25,12,0,0,0⟩ (.node (.node (.node (.node (.node .empty ⟨27,0,1,0,1⟩ .empty) ⟨28,0,1,0,0⟩ .empty) ⟨29,0,1,0,1⟩ (.node .empty ⟨30,0,1,0,0⟩ .empty)) ⟨31,0,1,0,1⟩ (.node (.node (.node .empty ⟨32,0,1,0,2⟩ .empty) ⟨33,0,1,0,3⟩ .empty) ⟨34,0,1,0,3⟩ (.node .empty ⟨36,0,1,0,2⟩ .empty))) ⟨39,0,1,0,3⟩ (.node (.node (.node (.node .empty ⟨40,0,1,0,2⟩ .empty) ⟨41,13,0,0,0⟩ .empty) ⟨42,0,1,0,3⟩ (.node .empty ⟨44,0,1,0,2⟩ .empty)) ⟨45,0,1,0,3⟩ (.node (.node (.node .empty ⟨46,7,0,0,0⟩ .empty) ⟨48,0,1,0,2⟩ .empty) ⟨49,0,1,0,3⟩ (.node .empty ⟨50,0,1,0,3⟩ .empty))))) ⟨52,0,1,0,2⟩ (.node (.node (.node (.node (.node (.node .empty ⟨55,0,1,0,3⟩ .empty) ⟨56,2,0,0,0⟩ .empty) ⟨57,0,1,0,3⟩ (.node .empty ⟨58,0,1,0,3⟩ .empty)) ⟨60,0,1,0,2⟩ (.node (.node (.node .empty ⟨61,4,0,0,0⟩ .empty) ⟨62,6,0,0,0⟩ .empty) ⟨64,16,0,0,0⟩ (.node .empty ⟨65,0,1,0,5⟩ .empty))) ⟨66,0,1,0,4⟩ (.node (.node (.node (.node .empty ⟨68,0,1,0,4⟩ .empty) ⟨70,0,1,0,4⟩ .empty) ⟨71,0,1,0,5⟩ (.node .empty ⟨72,0,1,0,4⟩ .empty)) ⟨73,17,0,0,0⟩ (.node (.node (.node .empty ⟨74,0,1,0,4⟩ .empty) ⟨77,0,1,0,5⟩ .empty) ⟨78,0,1,0,4⟩ (.node .empty ⟨79,0,1,0,5⟩ .empty)))) ⟨80,0,1,0,4⟩ (.node (.node (.node (.node (.node .empty ⟨81,0,1,0,5⟩ .empty) ⟨82,0,1,0,4⟩ .empty) ⟨84,0,1,0,4⟩ (.node .empty ⟨86,0,1,0,4⟩ .empty)) ⟨87,0,1,0,5⟩ (.node (.node (.node .empty ⟨88,0,1,0,4⟩ .empty) ⟨89,0,1,0,5⟩ .empty) ⟨90,0,1,0,4⟩ (.node .empty ⟨93,0,1,0,5⟩ .empty))) ⟨94,0,1,0,4⟩ (.node (.node (.node (.node .empty ⟨95,0,1,0,5⟩ .empty) ⟨96,0,1,0,6⟩ .empty) ⟨97,14,0,0,0⟩ (.node .empty ⟨98,0,1,0,6⟩ .empty)) ⟨100,0,1,0,6⟩ (.node (.node (.node .empty ⟨102,0,1,0,6⟩ .empty) ⟨103,34,0,0,0⟩ .empty) ⟨104,0,1,0,6⟩ (.node .empty ⟨105,35,0,0,0⟩ .empty)))))) ⟨106,0,1,0,6⟩ (.node (.node (.node (.node (.node (.node (.node .empty ⟨109,0,1,0,6⟩ .empty) ⟨110,0,1,0,6⟩ .empty) ⟨111,0,1,0,6⟩ (.node .empty ⟨112,0,1,0,6⟩ .empty)) ⟨113,15,0,0,0⟩ (.node (.node (.node .empty ⟨114,0,1,0,6⟩ .empty) ⟨116,0,1,0,6⟩ .empty) ⟨118,0,1,0,6⟩ (.node .empty ⟨119,0,1,0,6⟩ .empty))) ⟨120,0,1,0,6⟩ (.node (.node (.node (.node .empty ⟨121,0,1,0,6⟩ .empty) ⟨122,0,1,0,6⟩ .empty) ⟨125,0,1,0,6⟩ (.node .empty ⟨126,0,1,0,6⟩ .empty)) ⟨127,0,1,0,6⟩ (.node (.node (.node .empty ⟨128,0,1,0,7⟩ .empty) ⟨129,0,1,0,7⟩ .empty) ⟨130,0,1,0,7⟩ (.node .empty ⟨132,0,1,0,7⟩ .empty)))) ⟨134,0,1,0,7⟩ (.node (.node (.node (.node (.node .empty ⟨135,55,0,0,0⟩ .empty) ⟨136,32,0,0,0⟩ .empty) ⟨137,56,0,0,0⟩ (.node .empty ⟨138,0,1,0,7⟩ .empty)) ⟨141,0,1,0,7⟩ (.node (.node (.node .empty ⟨142,0,1,0,7⟩ .empty) ⟨143,0,1,0,7⟩ .empty) ⟨144,0,1,0,7⟩ (.node .empty ⟨145,0,1,0,7⟩ .empty))) ⟨146,0,1,0,7⟩ (.node (.node (.node (.node .empty ⟨148,0,1,0,7⟩ .empty) ⟨150,0,1,0,7⟩ .empty) ⟨151,0,1,0,7⟩ (.node .empty ⟨152,33,0,0,0⟩ .empty)) ⟨153,0,1,0,7⟩ (.node (.node (.node .empty ⟨154,0,1,0,7⟩ .empty) ⟨157,0,1,0,7⟩ .empty) ⟨158,0,1,0,7⟩ (.node .empty ⟨159,0,1,0,7⟩ .empty))))) ⟨160,0,1,0,8⟩ (.node (.node (.node (.node (.node (.node .empty ⟨161,0,1,0,8⟩ .empty) ⟨162,0,1,0,8⟩ .empty) ⟨164,0,1,0,8⟩ (.node .empty ⟨166,0,1,0,8⟩ .empty)) ⟨167,76,0,0,0⟩ (.node (.node (.node .empty ⟨168,53,0,0,0⟩ .empty) ⟨169,77,0,0,0⟩ .empty) ⟨170,0,1,0,8⟩ (.node .empty ⟨173,31,0,0,0⟩ .empty))) ⟨174,0,1,0,8⟩ (.node (.node (.node (.node .empty ⟨175,0,1,0,8⟩ .empty) ⟨176,0,1,0,8⟩ .empty) ⟨177,0,1,0,8⟩ (.node .empty ⟨178,0,1,0,8⟩ .empty)) ⟨180,0,1,0,8⟩ (.node (.node (.node .empty ⟨182,0,1,0,8⟩ .empty) ⟨183,0,1,0,8⟩ .empty) ⟨184,54,0,0,0⟩ (.node .empty ⟨185,0,1,0,8⟩ .empty)))) ⟨186,0,1,0,8⟩ (.node (.node (.node (.node (.node .empty ⟨189,28,0,0,0⟩ .empty) ⟨190,0,1,0,8⟩ .empty) ⟨191,0,1,0,8⟩ (.node .empty ⟨192,0,1,0,9⟩ .empty)) ⟨193,0,1,0,9⟩ (.node (.node (.node .empty ⟨194,0,1,0,9⟩ .empty) ⟨196,27,0,0,0⟩ .empty) ⟨198,0,1,0,9⟩ (.node .empty ⟨199,90,0,0,0⟩ .empty))) ⟨200,74,0,0,0⟩ (.node (.node (.node (.node .empty ⟨201,91,0,0,0⟩ .empty) ⟨202,0,1,0,9⟩ .empty) ⟨205,52,0,0,0⟩ (.node .empty ⟨206,0,1,0,9⟩ .empty)) ⟨207,0,1,0,9⟩ (.node (.node (.node .empty ⟨208,0,1,0,9⟩ .empty) ⟨209,0,1,0,9⟩ .empty) ⟨210,0,1,0,9⟩ (.node .empty ⟨212,30,0,0,0⟩ .empty))))))) ⟨214,0,1,0,9⟩ (.node (.node (.node (.node (.node (.node (.node (.node .empty ⟨215,0,1,0,9⟩ .empty) ⟨216,75,0,0,0⟩ .empty) ⟨217,0,1,0,9⟩ (.node .empty ⟨218,0,1,0,9⟩ .empty)) ⟨221,49,0,0,0⟩ (.node (.node (.node .empty ⟨222,0,1,0,9⟩ .empty) ⟨223,0,1,0,9⟩ .empty) ⟨224,0,1,0,10⟩ (.node .empty ⟨225,0,1,0,10⟩ .empty))) ⟨226,0,1,0,10⟩ (.node (.node (.node (.node .empty ⟨228,48,0,0,0⟩ .empty) ⟨230,0,1,0,10⟩ .empty) ⟨231,100,0,0,0⟩ (.node .empty ⟨232,88,0,0,0⟩ .empty)) ⟨233,101,0,0,0⟩ (.node (.node (.node .empty ⟨234,0,1,0,10⟩ .empty) ⟨237,73,0,0,0⟩ .empty) ⟨238,0,1,0,10⟩ (.node .empty ⟨239,25,0,0,0⟩ .empty)))) ⟨240,0,1,0,10⟩ (.node (.node (.node (.node (.node .empty ⟨241,0,1,0,10⟩ .empty) ⟨242,0,1,0,10⟩ .empty) ⟨244,51,0,0,0⟩ (.node .empty ⟨246,0,1,0,10⟩ .empty)) ⟨247,29,0,0,0⟩ (.node (.node (.node .empty ⟨248,89,0,0,0⟩ .empty) ⟨249,0,1,0,10⟩ .empty) ⟨250,0,1,0,10⟩ (.node .empty ⟨253,70,0,0,0⟩ .empty))) ⟨254,0,1,0,10⟩ (.node (.node (.node (.node .empty ⟨255,26,0,0,0⟩ .empty) ⟨256,24,0,0,0⟩ .empty) ⟨257,0,1,0,11⟩ (.node .empty ⟨258,0,1,0,11⟩ .empty)) ⟨260,69,0,0,0⟩ (.node (.node (.node .empty ⟨262,0,1,0,11⟩ .empty) ⟨263,112,0,0,0⟩ .empty) ⟨264,98,0,0,0⟩ (.node .empty ⟨265,113,0,0,0⟩ .empty))))) ⟨266,0,1,0,11⟩ (.node (.node (.node (.node (.node (.node .empty ⟨269,87,0,0,0⟩ .empty) ⟨270,0,1,0,11⟩ .empty) ⟨271,46,0,0,0⟩ (.node .empty ⟨272,21,0,0,0⟩ .empty)) ⟨273,0,1,0,11⟩ (.node (.node (.node .empty ⟨274,0,1,0,11⟩ .empty) ⟨276,72,0,0,0⟩ .empty) ⟨278,0,1,0,11⟩ (.node .empty ⟨279,50,0,0,0⟩ .empty))) ⟨280,99,0,0,0⟩ (.node (.node (.node (.node .empty ⟨281,0,1,0,11⟩ .empty) ⟨282,0,1,0,11⟩ .empty) ⟨285,83,0,0,0⟩ (.node .empty ⟨286,0,1,0,11⟩ .empty)) ⟨287,47,0,0,0⟩ (.node (.node (.node .empty ⟨288,45,0,0,0⟩ .empty) ⟨289,22,0,0,0⟩ .empty) ⟨290,0,1,0,12⟩ (.node .empty ⟨292,82,0,0,0⟩ .empty)))) ⟨294,0,1,0,12⟩ (.node (.node (.node (.node (.node .empty ⟨295,122,0,0,0⟩ .empty) ⟨296,110,0,0,0⟩ .empty) ⟨297,123,0,0,0⟩ (.node .empty ⟨298,0,1,0,12⟩ .empty)) ⟨301,97,0,0,0⟩ (.node (.node (.node .empty ⟨302,0,1,0,12⟩ .empty) ⟨303,67,0,0,0⟩ .empty) ⟨304,40,0,0,0⟩ (.node .empty ⟨305,23,0,0,0⟩ .empty))) ⟨306,0,1,0,12⟩ (.node (.node (.node (.node .empty ⟨308,86,0,0,0⟩ .empty) ⟨310,0,1,0,12⟩ .empty) ⟨311,71,0,0,0⟩ (.node .empty ⟨312,111,0,0,0⟩ .empty)) ⟨313,20,0,0,0⟩ (.node (.node (.node .empty ⟨314,0,1,0,12⟩ .empty) ⟨317,94,0,0,0⟩ .empty) ⟨318,0,1,0,12⟩ (.node .empty ⟨319,68,0,0,0⟩ .empty)))))) ⟨320,41,0,0,0⟩ (.node (.node (.node (.node (.node (.node (.node .empty ⟨321,61,0,0,0⟩ .empty) ⟨323,0,1,0,13⟩ .empty) ⟨325,92,0,0,0⟩ (.node .empty ⟨326,125,0,0,0⟩ .empty)) ⟨327,0,1,0,13⟩ (.node (.node (.node .empty ⟨328,126,0,0,0⟩ .empty) ⟨329,116,0,0,0⟩ .empty) ⟨331,0,1,0,13⟩ (.node .empty ⟨332,105,0,0,0⟩ .empty))) ⟨334,78,0,0,0⟩ (.node (.node (.node (.node .empty ⟨335,18,0,0,0⟩ .empty) ⟨336,42,0,0,0⟩ .empty) ⟨337,58,0,0,0⟩ (.node .empty ⟨339,0,1,0,13⟩ .empty)) ⟨341,95,0,0,0⟩ (.node (.node (.node .empty ⟨342,84,0,0,0⟩ .empty) ⟨343,0,1,0,13⟩ .empty) ⟨344,37,0,0,0⟩ (.node .empty ⟨345,117,0,0,0⟩ .empty)))) ⟨347,0,1,0,13⟩ (.node (.node (.node (.node (.node .empty ⟨348,103,0,0,0⟩ .empty) ⟨350,79,0,0,0⟩ .empty) ⟨351,0,1,0,13⟩ (.node .empty ⟨352,43,0,0,0⟩ .empty)) ⟨353,66,0,0,0⟩ (.node (.node (.node .empty ⟨355,0,1,0,14⟩ .empty) ⟨357,93,0,0,0⟩ .empty) ⟨358,128,0,0,0⟩ (.node .empty ⟨359,0,1,0,14⟩ .empty))) ⟨360,129,0,0,0⟩ (.node (.node (.node (.node .empty ⟨361,120,0,0,0⟩ .empty) ⟨363,0,1,0,14⟩ .empty) ⟨364,109,0,0,0⟩ (.node .empty ⟨366,80,0,0,0⟩ .empty)) ⟨367,19,0,0,0⟩ (.node (.node (.node .empty ⟨368,44,0,0,0⟩ .empty) ⟨369,63,0,0,0⟩ .empty) ⟨371,0,1,0,14⟩ (.node .empty ⟨373,96,0,0,0⟩ .empty))))) ⟨374,85,0,0,0⟩ (.node (.node (.node (.node (.node (.node .empty ⟨375,0,1,0,14⟩ .empty) ⟨376,39,0,0,0⟩ .empty) ⟨377,121,0,0,0⟩ (.node .empty ⟨379,0,1,0,14⟩ .empty)) ⟨380,107,0,0,0⟩ (.node (.node (.node .empty ⟨382,81,0,0,0⟩ .empty) ⟨383,0,1,0,14⟩ .empty) ⟨384,0,1,0,15⟩ (.node .empty ⟨385,0,1,0,16⟩ .empty))) ⟨386,64,0,0,0⟩ (.node (.node (.node (.node .empty ⟨387,59,0,0,0⟩ .empty) ⟨388,0,1,0,15⟩ .empty) ⟨389,0,1,0,16⟩ (.node .empty ⟨390,102,0,0,0⟩ .empty)) ⟨391,106,0,0,0⟩ (.node (.node (.node .empty ⟨392,0,1,0,15⟩ .empty) ⟨393,0,1,0,16⟩ .empty) ⟨394,127,0,0,0⟩ (.node .empty ⟨395,124,0,0,0⟩ .empty)))) ⟨396,36,0,0,0⟩ (.node (.node (.node (.node (.node .empty ⟨397,38,0,0,0⟩ .empty) ⟨398,119,0,0,0⟩ .empty) ⟨399,115,0,0,0⟩ (.node .empty ⟨400,0,1,0,15⟩ .empty)) ⟨401,0,1,0,16⟩ (.node (.node (.node .empty ⟨402,65,0,0,0⟩ .empty) ⟨403,60,0,0,0⟩ .empty) ⟨404,0,1,0,15⟩ (.node .empty ⟨405,0,1,0,16⟩ .empty))) ⟨406,104,0,0,0⟩ (.node (.node (.node (.node .empty ⟨407,108,0,0,0⟩ .empty) ⟨408,0,1,0,15⟩ .empty) ⟨409,0,1,0,16⟩ (.node .empty ⟨410,62,0,0,0⟩ .empty)) ⟨411,57,0,0,0⟩ (.node (.node (.node .empty ⟨412,0,1,0,15⟩ .empty) ⟨413,0,1,0,16⟩ .empty) ⟨414,118,0,0,0⟩ (.node .empty ⟨415,114,0,0,0⟩ .empty))))))))

private def black9CertW4 : Certificate where
  rows := {
    width := 4
    rows := black9W4Rows
    masks := #[]
    index := black9W4Index
  }
  positive := by decide
  colorCount := 0
  outputs := #[false]
  next0 := #[none]
  next1 := #[none]

private def black9CertW5 : Certificate where
  rows := {
    width := 5
    rows := black9W5Rows
    masks := #[]
    index := black9W5Index
  }
  positive := by decide
  colorCount := 16
  outputs := #[true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true]
  next0 := #[some 3, some 2, some 5, some 4, some 6, some 6, some 7, some 8, some 9, some 10, some 11, some 11, some 13, some 16, some 15, some 0, some 1]
  next1 := #[none, none, none, none, none, none, none, none, none, none, none, some 12, some 14, none, none, none, none]

set_option maxRecDepth 2000 in
private theorem black9_w4_data : black9CertW4.rows.members = black9CertW4.rows.rows.toList := rfl

set_option maxRecDepth 2000 in
private theorem black9_w5_data : black9CertW5.rows.members = black9CertW5.rows.rows.toList := rfl

private theorem black9_w4_pages : ∀ q < 7,
    chunk (fun a => rowTest (paddedNFA true 9 3) black9CertW4 a && liftTest black9CertW4 black9CertW5 a)
      black9CertW4 (32 * q) 32 = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | _ + 7, h => by omega

private theorem black9_w5_pages : ∀ q < 10,
    chunk (fun a => rowTest (paddedNFA true 9 3) black9CertW5 a && decide (a.kind ≠ 2))
      black9CertW5 (32 * q) 32 = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | _ + 10, h => by omega

private theorem black9_w4_checked :
    ∀ a ∈ black9CertW4.rows.members,
      (rowTest (paddedNFA true 9 3) black9CertW4 a && liftTest black9CertW4 black9CertW5 a) = true :=
  sound_chunks _ black9CertW4 7 32 (by decide) (by decide +kernel) black9_w4_data black9_w4_pages

private theorem black9_w5_checked :
    ∀ a ∈ black9CertW5.rows.members,
      (rowTest (paddedNFA true 9 3) black9CertW5 a && decide (a.kind ≠ 2)) = true :=
  sound_chunks _ black9CertW5 10 32 (by decide) (by decide +kernel) black9_w5_data black9_w5_pages

private theorem black9_chain : CheckedChain (paddedNFA true 9 3) (asLayer black9CertW4) :=
  .step _ (asLayer black9CertW5)
    (sound_rows (paddedNFA true 9 3) black9CertW4 fun a ha =>
      (Bool.and_eq_true _ _ |>.mp (black9_w4_checked a ha)).1)
    (sound_lift black9CertW4 black9CertW5 rfl fun a ha =>
      (Bool.and_eq_true _ _ |>.mp (black9_w4_checked a ha)).2)
    (.last _
      (sound_rows (paddedNFA true 9 3) black9CertW5 fun a ha =>
        (Bool.and_eq_true _ _ |>.mp (black9_w5_checked a ha)).1)
      (sound_last black9CertW5 fun a ha =>
        of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (black9_w5_checked a ha)).2))

/-- **Nontrivial 2-layer infinite-family wildcard exclusion (`excludes_black9_wildcard3`):**
    no column `j` of any left-edged Rule 30 configuration `x` eventually repeats the padded
    wildcard word `1^R 0 u_0 0` (covering both `1^R 000` and `1^R 010`) for any run length
    `R ≥ 9`, any interior `u : Nat → Bool`, any onset `T`, and any rotation `rotation`.
    Certified by a 2-layer (`width 4 → width 5`, `208 + 320 = 528` nodes, `17` classes)
    wildcard strip ladder exercising `paddedNFA_layout`, `admits_padded_rotations`,
    `sound_base`, `sound_rows`, `sound_lift`, `sound_last`, `sound_chunks`,
    `CheckedChain.step`, `CheckedChain.last`, and `excludes_drive`. In the existing catalog,
    `Rule30MultiGapCrystalBridge.single_shield_multi_gap` covers `1^R 000` (`R ≥ 9`) and
    `1^R 010` (`R ≥ 27`) on arbitrary left-edged rows and `Rule30BlackRuns.no_black_run_ge9_len_le4`
    covers `1^R 010` (`R ≥ 9`) at the single-seed center; this theorem adds `1^R 010` for
    `9 ≤ R ≤ 26` at every column of every left-edged configuration and treats both interiors
    uniformly. -/
theorem excludes_black9_wildcard3 {x : Int → Bool} {lo : Int} (edge : x lo = true)
    (white : ∀ i < lo, x i = false) (j : Int) (T R rotation : Nat)
    (long : 9 ≤ R) (u : Nat → Bool) :
    ¬ ∀ n, evol x (T + n) j = paddedWord true 3 R u ((n + rotation) % (R + 3)) := by
  intro tail
  obtain ⟨drv⟩ := admits_padded_rotations (paddedNFA_layout true 9 3 (by decide) (by decide))
    (by decide) (by decide) j T R rotation long u tail
  exact excludes_drive edge white black9_chain
    (sound_base (paddedNFA true 9 3) black9CertW4 (by decide +kernel)) drv

end Ruliology.CellularAutomata.Rule30WildcardStripLadder
