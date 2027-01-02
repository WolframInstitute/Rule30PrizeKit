module

public import Ruliology.CellularAutomata.Rule30TailWalk
public import Ruliology.CellularAutomata.Rule30PeriodDivisibility

/-!
Author: Jamie McGhee

# RankCert: O(N log N) NatTree-backed, chunkable rank & iterated-pruning walk certificate

Supports:
- `NatTree` (balanced binary tree with small packed-`Nat` leaves) so large `N` (up to 2^19+)
  never shifts multi-megabyte `Nat`s in the kernel.
- Tuple-free `evalLaneFast` (proved equal to `evalLane`).
- Odd-`g` 1-eval functional checker `checkOddAt` (proved sound via `hasEdgeBit_odd_unique`).
- Even-`g` single-pass combined dead+rank checker `checkEvenAt`.
- Chunkable `allRange lo len` with `allRange_append` for parallel leaf modules.

Core Lean 4 only. Zero `sorry`, zero `admit`, zero `native_decide`.
-/

@[expose] public section

set_option autoImplicit false


namespace Ruliology.CellularAutomata
namespace Rule30RankCert
open Rule30TailWalk
open Rule30PeriodDivisibility

open Ruliology.CellularAutomata.Rule30LeftReset

/-- Bounded universal check over `0 .. n - 1`. -/
def allFin : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allFin n p

/-- Bounded existential check over `0 .. n - 1`. -/
def anyFin : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || anyFin n p

/-- Chunkable range universal check over `lo .. lo + len - 1`. -/
def allRange (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | len + 1, p => p lo && allRange (lo + 1) len p

theorem allFin_eq_true : ∀ (n : Nat) (p : Nat → Bool),
    allFin n p = true ↔ ∀ i, i < n → p i = true
  | 0, _ => by simp [allFin]
  | n + 1, p => by
    simp only [allFin, Bool.and_eq_true, allFin_eq_true n p]
    constructor
    · rintro ⟨hn, hlt⟩ i hi
      by_cases heq : i = n
      · subst heq; exact hn
      · exact hlt i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem anyFin_eq_true : ∀ (n : Nat) (p : Nat → Bool),
    anyFin n p = true ↔ ∃ i, i < n ∧ p i = true
  | 0, _ => by simp [anyFin]
  | n + 1, p => by
    simp only [anyFin, Bool.or_eq_true, anyFin_eq_true n p]
    constructor
    · rintro (hn | ⟨i, hi, hp⟩)
      · exact ⟨n, by omega, hn⟩
      · exact ⟨i, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases heq : i = n
      · subst heq; exact Or.inl hp
      · exact Or.inr ⟨i, by omega, hp⟩

theorem allRange_eq_true : ∀ (lo len : Nat) (p : Nat → Bool),
    allRange lo len p = true ↔ ∀ i, lo ≤ i → i < lo + len → p i = true
  | _, 0, _ => by
    simp only [allRange, Nat.add_zero, true_iff]
    intro i h1 h2; omega
  | lo, len + 1, p => by
    simp only [allRange, Bool.and_eq_true, allRange_eq_true (lo + 1) len p]
    constructor
    · rintro ⟨hlo, hrest⟩ i h1 h2
      by_cases heq : i = lo
      · subst heq; exact hlo
      · exact hrest i (by omega) (by omega)
    · intro h
      exact ⟨h lo (Nat.le_refl lo) (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

theorem allRange_append {lo len1 len2 : Nat} {p : Nat → Bool}
    (h1 : allRange lo len1 p = true)
    (h2 : allRange (lo + len1) len2 p = true) :
    allRange lo (len1 + len2) p = true := by
  rw [allRange_eq_true] at h1 h2 ⊢
  intro i hlo hhi
  by_cases hmid : i < lo + len1
  · exact h1 i hlo hmid
  · exact h2 i (by omega) (by omega)

/-- Iterate a function `k` times. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iter f k (f x)

theorem iter_succ (f : Nat → Nat) (k x : Nat) : iter f (k + 1) x = iter f k (f x) := rfl

theorem iter_succ_right (f : Nat → Nat) : ∀ k x, iter f (k + 1) x = f (iter f k x)
  | 0, _ => rfl
  | k + 1, x => iter_succ_right f k (f x)

theorem iter_add (f : Nat → Nat) : ∀ m n x, iter f (m + n) x = iter f n (iter f m x)
  | 0, n, x => by simp [iter]
  | m + 1, n, x => by
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this, iter_succ, iter_add f m n (f x), ← iter_succ]

/-- Balanced binary tree with small bit-packed `Nat` leaves for O(log N) kernel lookup. -/
inductive NatTree where
  | leaf (pack : Nat)
  | node (l r : NatTree)

def NatTree.get (entryBits entryMask leafShift leafMask : Nat) : Nat → NatTree → Nat → Nat
  | _, .leaf pack, u => (pack >>> ((u &&& leafMask) * entryBits)) &&& entryMask
  | 0, .node l _, u => NatTree.get entryBits entryMask leafShift leafMask 0 l u
  | d + 1, .node l r, u =>
    if ((u >>> (leafShift + d)) &&& 1) == 0 then
      NatTree.get entryBits entryMask leafShift leafMask d l u
    else
      NatTree.get entryBits entryMask leafShift leafMask d r u

def NatTree.getBit (leafShift leafMask : Nat) : Nat → NatTree → Nat → Bool
  | _, .leaf pack, u => ((pack >>> (u &&& leafMask)) &&& 1) == 1
  | 0, .node l _, u => NatTree.getBit leafShift leafMask 0 l u
  | d + 1, .node l r, u =>
    if ((u >>> (leafShift + d)) &&& 1) == 0 then
      NatTree.getBit leafShift leafMask d l u
    else
      NatTree.getBit leafShift leafMask d r u

/-- Fast edge-bit test using `evalLaneFast`. -/
def hasEdgeBitFast (g s : Nat) (b : Bool) : Bool :=
  !evalLaneFast g (edgeWin g s b)

theorem hasEdgeBitFast_eq (g s : Nat) (b : Bool) : hasEdgeBitFast g s b = hasEdgeBit g s b := by
  simp [hasEdgeBitFast, hasEdgeBit, evalLaneFast_eq_evalLane]

/-- Fast readout using `evalLaneFast`. -/
def readoutFast (g s s' : Nat) : Bool :=
  evalLaneFast (g - 1) (edgeWin g s (s'.testBit (stateWidth g - 1)))

theorem readoutFast_eq (g s s' : Nat) : readoutFast g s s' = readout g s s' := by
  simp [readoutFast, readout, evalLaneFast_eq_evalLane]

/-- `NatTree`-backed certificate for a gap-`g` lane graph on `0 .. N - 1`. -/
structure TreeCert where
  g          : Nat
  N          : Nat
  leafShift  : Nat
  treeDepth  : Nat
  deadTree   : NatTree
  deltaBits  : Nat
  deltaTree  : NatTree
  rankBits   : Nat
  rankTree   : NatTree
  inCycTree  : NatTree
  cycBitTree : NatTree
  cycles     : List (Nat × Nat × Bool)

def TreeCert.leafMask (c : TreeCert) : Nat := (1 <<< c.leafShift) - 1
def TreeCert.isDead (c : TreeCert) (u : Nat) : Bool :=
  c.deadTree.getBit c.leafShift c.leafMask c.treeDepth u
def TreeCert.delta (c : TreeCert) (u : Nat) : Nat :=
  c.deltaTree.get c.deltaBits ((1 <<< c.deltaBits) - 1) c.leafShift c.leafMask c.treeDepth u
def TreeCert.rank (c : TreeCert) (u : Nat) : Nat :=
  c.rankTree.get c.rankBits ((1 <<< c.rankBits) - 1) c.leafShift c.leafMask c.treeDepth u
def TreeCert.inCyc (c : TreeCert) (u : Nat) : Bool :=
  c.inCycTree.getBit c.leafShift c.leafMask c.treeDepth u
def TreeCert.cycBit (c : TreeCert) (u : Nat) : Bool :=
  c.cycBitTree.getBit c.leafShift c.leafMask c.treeDepth u
def TreeCert.cycNext (c : TreeCert) (u : Nat) : Nat := nextState c.g u (c.cycBit u)

/-- Odd-`g` 1-eval per-state checker (0 dead states, 1 call to `evalLaneFast`). -/
def checkOddAt (c : TreeCert) (u : Nat) : Bool :=
  let b := evalLaneFast c.g u
  let v := nextState c.g u b
  let ru := c.rank u
  let rv := c.rank v
  decide (rv < ru) || (c.inCyc u && (b == c.cycBit u) && (rv == ru))

/-- Even-`g` single-pass per-state checker (dead states check pruning, live states check rank). -/
def checkDeadBitFast (c : TreeCert) (u : Nat) (b : Bool) : Bool :=
  !hasEdgeBitFast c.g u b ||
    let v := nextState c.g u b
    c.isDead v && decide (c.delta v < c.delta u)

def checkRankBitFast (c : TreeCert) (u : Nat) (b : Bool) : Bool :=
  !hasEdgeBitFast c.g u b ||
    let v := nextState c.g u b
    c.isDead v ||
      let ru := c.rank u
      let rv := c.rank v
      decide (rv < ru) || (c.inCyc u && (b == c.cycBit u) && (rv == ru))

def checkEvenAt (c : TreeCert) (u : Nat) : Bool :=
  if c.isDead u then
    checkDeadBitFast c u false && checkDeadBitFast c u true
  else
    checkRankBitFast c u false && checkRankBitFast c u true

/-- Check that every state in `inCycTree` is covered by the listed cycles:
    since the total number of cycle states is tiny (≤ 600), we check `c.inCyc u` against
    a small list/set via `inCycMask` or directly per-state?
    Even simpler: `checkInCycAt` checks that if `c.inCyc u = true`, then `u` is in the
    precomputed `cycStates` list of all states on `c.cycles`! Better: check `checkCyclesCover`
    on `c.cycles` directly by verifying `inCycTree` equals the exact tree of cycle states,
    OR check `allRange 0 c.N (fun u => !c.inCyc u || u ∈ cycStates)` — wait: even faster!
    Store `inCycList : List Nat` (just the ≤ 600 states on cycles) is not needed if we just
    check `!c.inCyc u || ...` INSIDE `checkOddAt`/`checkEvenAt`? No, checking membership
    in a list of 600 states only runs for the ≤ 600 states where `c.inCyc u = true`!
    For the other 99.9% of states, `c.inCyc u = false` short-circuits in O(1)! -/
def cycleStatesGo (nxt : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, cur => cur :: cycleStatesGo nxt k (nxt cur)

def allCycleStates (c : TreeCert) : List (Nat × Nat × Bool) → List Nat
  | [] => []
  | (s0, P, _) :: rest => cycleStatesGo c.cycNext P s0 ++ allCycleStates c rest

def listContains (u : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (x == u) || listContains u xs

theorem listContains_iff (u : Nat) : ∀ xs, listContains u xs = true ↔ u ∈ xs
  | [] => by simp [listContains]
  | x :: xs => by
    simp only [listContains, Bool.or_eq_true, beq_iff_eq, listContains_iff u xs, List.mem_cons]
    constructor
    · rintro (rfl | h); exact Or.inl rfl; exact Or.inr h
    · rintro (rfl | h); exact Or.inl rfl; exact Or.inr h

theorem mem_cycleStatesGo (nxt : Nat → Nat) :
    ∀ k s u, u ∈ cycleStatesGo nxt k s → ∃ i, i < k ∧ iter nxt i s = u
  | 0, _, _, h => nomatch h
  | k + 1, s, u, h => by
    simp only [cycleStatesGo, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨i, hi, heq⟩ := mem_cycleStatesGo nxt k (nxt s) u hrest
      exact ⟨i + 1, by omega, heq⟩

theorem mem_allCycleStates (c : TreeCert) :
    ∀ xs u, u ∈ allCycleStates c xs →
      ∃ cyc, cyc ∈ xs ∧ ∃ i, i < cyc.2.1 ∧ iter c.cycNext i cyc.1 = u
  | [], _, h => nomatch h
  | (s0, P, isW) :: rest, u, h => by
    simp only [allCycleStates, List.mem_append] at h
    rcases h with h1 | h2
    · obtain ⟨i, hi, heq⟩ := mem_cycleStatesGo c.cycNext P s0 u h1
      exact ⟨(s0, P, isW), List.Mem.head _, i, hi, heq⟩
    · obtain ⟨cyc, hmem, i, hi, heq⟩ := mem_allCycleStates c rest u h2
      exact ⟨cyc, List.Mem.tail _ hmem, i, hi, heq⟩

/-- Check that a `NatTree` of `inCyc` bits only has `true` bits at states in `cycStates`. -/
def checkInCycAt (c : TreeCert) (cycStates : List Nat) (u : Nat) : Bool :=
  !c.inCyc u || listContains u cycStates

/-- Check a single listed cycle `(s0, P, isWhite)` using `readoutFast`. -/
def checkOneCycle (c : TreeCert) (cyc : Nat × Nat × Bool) : Bool :=
  let (s0, P, isWhite) := cyc
  decide (0 < P) && (iter c.cycNext P s0 == s0) &&
  if isWhite then
    allFin P fun i => !readoutFast c.g (iter c.cycNext i s0) (c.cycNext (iter c.cycNext i s0))
  else
    decide (1 < stripTwo P) &&
    allFin P fun q =>
      decide (q = 0) ||
      anyFin P fun i =>
        readoutFast c.g (iter c.cycNext i s0) (c.cycNext (iter c.cycNext i s0)) !=
        readoutFast c.g (iter c.cycNext ((i + q) % P) s0) (c.cycNext (iter c.cycNext ((i + q) % P) s0))

def checkCyclesList (c : TreeCert) : List (Nat × Nat × Bool) → Bool
  | [] => true
  | cyc :: rest => checkOneCycle c cyc && checkCyclesList c rest

theorem checkCyclesList_mem (c : TreeCert) :
    ∀ xs, checkCyclesList c xs = true → ∀ cyc, cyc ∈ xs → checkOneCycle c cyc = true
  | [], _, _, h => nomatch h
  | a :: rest, h, cyc, hmem => by
    simp only [checkCyclesList, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ hm => exact checkCyclesList_mem c rest h.2 cyc hm

/-- A non-increasing `Nat`-valued sequence on `t ≥ T` is eventually constant. -/
theorem eventually_const_of_nonincreasing {r : Nat → Nat} {T : Nat}
    (hmono : ∀ t, T ≤ t → r (t + 1) ≤ r t) :
    ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → r t = r T' := by
  have hle : ∀ t s, T ≤ t → t ≤ s → r s ≤ r t := by
    intro t s ht hts
    obtain ⟨k, rfl⟩ : ∃ k, s = t + k := ⟨s - t, by omega⟩
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have : t + (k + 1) = (t + k) + 1 := by omega
      rw [this]
      exact Nat.le_trans (hmono (t + k) (by omega)) (ih (by omega))
  have haux : ∀ m t, T ≤ t → r t = m → ∃ T', T ≤ T' ∧ ∀ s, T' ≤ s → r s = r T' := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro t ht hm
      by_cases hall : ∀ s, t ≤ s → r s = m
      · exact ⟨t, ht, fun s hs => by rw [hall s hs, hm]⟩
      · have hex : ∃ s, t ≤ s ∧ r s ≠ m := by
          apply Classical.byContradiction
          intro hnot
          apply hall
          intro s hs
          apply Classical.byContradiction
          intro hne
          exact hnot ⟨s, hs, hne⟩
        obtain ⟨s, hts, hne⟩ := hex
        have hlt : r s < m := by
          have := hle t s ht hts
          omega
        exact ih (r s) hlt s (by omega) rfl
  exact haux (r T) T (Nat.le_refl T) rfl

/-- Core conclusion from a walk that has a rank descent + designated cycle steps + cycle list check. -/
theorem walk_of_step_sound {c : TreeCert}
    (hcov : ∀ u, u < c.N → c.inCyc u = true → u ∈ allCycleStates c c.cycles)
    (hcyc : checkCyclesList c c.cycles = true)
    {v : Nat → Nat} {f : Nat → Bool} {T : Nat}
    (hlt   : ∀ t, T ≤ t → v t < c.N)
    (hread : ∀ t, T ≤ t → f t = readout c.g (v t) (v (t + 1)))
    (hstep : ∀ t, T ≤ t →
      c.rank (v (t + 1)) < c.rank (v t) ∨
      (c.inCyc (v t) = true ∧ v (t + 1) = c.cycNext (v t) ∧ c.rank (v (t + 1)) = c.rank (v t))) :
    EvWhite f ∨ ∃ p : Nat, 1 < stripTwo p ∧ LeastEvPeriod f p := by
  have hmono : ∀ t, T ≤ t → c.rank (v (t + 1)) ≤ c.rank (v t) := by
    intro t ht
    rcases hstep t ht with hlt_r | ⟨_, _, heq_r⟩ <;> omega
  obtain ⟨T', hTT', hconst⟩ := eventually_const_of_nonincreasing (r := fun t => c.rank (v t)) hmono
  have hcyc_step : ∀ t, T' ≤ t → c.inCyc (v t) = true ∧ v (t + 1) = c.cycNext (v t) := by
    intro t ht
    rcases hstep t (by omega) with hlt_r | ⟨hin, hnxt, _⟩
    · exfalso
      have h1 := hconst t ht
      have h2 := hconst (t + 1) (by omega)
      omega
    · exact ⟨hin, hnxt⟩
  let u0 := v T'
  have hu0_in : c.inCyc u0 = true := (hcyc_step T' (Nat.le_refl T')).1
  have hv_iter : ∀ k, v (T' + k) = iter c.cycNext k u0 := by
    intro k
    induction k with
    | zero => simp [iter, u0]
    | succ k ih =>
      have h1 : T' + (k + 1) = (T' + k) + 1 := by omega
      rw [h1, (hcyc_step (T' + k) (by omega)).2, ih, iter_succ_right]
  have hu0_mem : u0 ∈ allCycleStates c c.cycles := hcov u0 (hlt T' hTT') hu0_in
  obtain ⟨⟨s0, P, isWhite⟩, hmem, φ, _, hφ⟩ := mem_allCycleStates c c.cycles u0 hu0_mem
  have hcs := checkCyclesList_mem c c.cycles hcyc (s0, P, isWhite) hmem
  simp only [checkOneCycle] at hcs
  let w : Nat → Bool := fun k => readout c.g (iter c.cycNext k s0) (c.cycNext (iter c.cycNext k s0))
  have hf_agree : ∀ k, f (T' + k) = w (φ + k) := by
    intro k
    rw [hread (T' + k) (by omega), hv_iter k]
    have h1 : T' + k + 1 = T' + (k + 1) := by omega
    rw [h1, hv_iter (k + 1), iter_succ_right, ← hφ, ← iter_add c.cycNext φ k s0]
  cases isWhite
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
    rcases hcs with ⟨⟨hP, hret⟩, ⟨hnp2, hmin_b⟩⟩
    have hw_per : ∀ i, w (i + P) = w i := by
      intro i; simp only [w]; rw [Nat.add_comm i P, iter_add, hret]
    have hmin_p : ∀ q, 0 < q → q < P → ∃ i, i < P ∧ w i ≠ w ((i + q) % P) := by
      intro q hq hqlt
      have hq_b := (allFin_eq_true P _).mp hmin_b q hqlt
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hq_b
      rcases hq_b with hq0 | hany
      · omega
      · obtain ⟨i, hi, hne⟩ := (anyFin_eq_true P _).mp hany
        simp only [bne_iff_ne, readoutFast_eq] at hne
        exact ⟨i, hi, hne⟩
    exact Or.inr ⟨P, hnp2, leastEvPeriod_of_periodic_tail_shifted hP hw_per hf_agree hmin_p⟩
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
    rcases hcs with ⟨⟨hP, hret⟩, hall_w⟩
    have hw_per : ∀ i, w (i + P) = w i := by
      intro i; simp only [w]; rw [Nat.add_comm i P, iter_add, hret]
    left
    refine ⟨T', fun t ht => ?_⟩
    have ht' : t = T' + (t - T') := by omega
    rw [ht', hf_agree (t - T'), ← periodic_mod hw_per (φ + (t - T'))]
    have hmod : (φ + (t - T')) % P < P := Nat.mod_lt _ hP
    have hwb := (allFin_eq_true P _).mp hall_w ((φ + (t - T')) % P) hmod
    simpa [w, readoutFast_eq] using hwb

/-- **Soundness for odd `g = 2 * r + 1`** using the 1-eval functional checker `checkOddAt`. -/
theorem walk_odd_cert_sound {c : TreeCert} {r : Nat}
    (hg : c.g = 2 * r + 1) (hN : c.N = 2 ^ r)
    (hodd : allRange 0 c.N (checkOddAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allCycleStates c c.cycles)) = true)
    (hcyc : checkCyclesList c c.cycles = true)
    {v : Nat → Nat} {f : Nat → Bool} {T : Nat}
    (hlt   : ∀ t, T ≤ t → v t < c.N)
    (hedge : ∀ t, T ≤ t → isEdgeBool c.g (v t) (v (t + 1)) = true)
    (hread : ∀ t, T ≤ t → f t = readout c.g (v t) (v (t + 1))) :
    EvWhite f ∨ ∃ p : Nat, 1 < stripTwo p ∧ LeastEvPeriod f p := by
  have hcov' : ∀ u, u < c.N → c.inCyc u = true → u ∈ allCycleStates c c.cycles := by
    intro u hu hin
    have h := (allRange_eq_true 0 c.N _).mp hcov u (Nat.zero_le _) (by simpa using hu)
    simp only [checkInCycAt, hin, Bool.not_true, Bool.false_or, listContains_iff] at h
    exact h
  apply walk_of_step_sound hcov' hcyc hlt hread
  intro t ht
  have hco := (allRange_eq_true 0 c.N _).mp hodd (v t) (Nat.zero_le _) (by simpa using hlt t ht)
  obtain ⟨b, hb, hnxt⟩ := (isEdgeBool_iff c.g (v t) (v (t + 1))).mp (hedge t ht)
  have hbeq : b = evalLaneFast c.g (v t) := by
    have hlt2 : v t < 2 ^ r := by rw [← hN]; exact hlt t ht
    rw [hg] at hb ⊢
    exact (hasEdgeBit_odd_unique hlt2 b).mp hb
  simp only [checkOddAt, ← hbeq, hnxt, Bool.or_eq_true, Bool.and_eq_true,
             decide_eq_true_eq, beq_iff_eq] at hco
  rcases hco with hlt_r | ⟨⟨hin, hbc⟩, heq_r⟩
  · exact Or.inl hlt_r
  · right
    refine ⟨hin, ?_, heq_r⟩
    rw [← hnxt, hbc]; rfl

/-- **Soundness for even `g`** using the single-pass combined checker `checkEvenAt`. -/
theorem walk_even_cert_sound {c : TreeCert}
    (heven : allRange 0 c.N (checkEvenAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allCycleStates c c.cycles)) = true)
    (hcyc : checkCyclesList c c.cycles = true)
    {v : Nat → Nat} {f : Nat → Bool} {T : Nat}
    (hlt   : ∀ t, T ≤ t → v t < c.N)
    (hedge : ∀ t, T ≤ t → isEdgeBool c.g (v t) (v (t + 1)) = true)
    (hread : ∀ t, T ≤ t → f t = readout c.g (v t) (v (t + 1))) :
    EvWhite f ∨ ∃ p : Nat, 1 < stripTwo p ∧ LeastEvPeriod f p := by
  have hlive : ∀ t, T ≤ t → c.isDead (v t) = false := by
    have haux : ∀ d t, T ≤ t → c.delta (v t) = d → c.isDead (v t) = false := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro t ht hd
        cases hdu : c.isDead (v t)
        · rfl
        · exfalso
          have hce := (allRange_eq_true 0 c.N _).mp heven (v t) (Nat.zero_le _) (by simpa using hlt t ht)
          simp only [checkEvenAt, hdu, ↓reduceIte, Bool.and_eq_true] at hce
          obtain ⟨b, hb, hnxt⟩ := (isEdgeBool_iff c.g (v t) (v (t + 1))).mp (hedge t ht)
          have hdb : checkDeadBitFast c (v t) b = true := by
            cases b; exact hce.1; exact hce.2
          simp only [checkDeadBitFast, hasEdgeBitFast_eq, hb, Bool.not_true, Bool.false_or,
                     hnxt, Bool.and_eq_true, decide_eq_true_eq] at hdb
          have hnext := ih (c.delta (v (t + 1))) (by omega) (t + 1) (by omega) rfl
          rw [hnext] at hdb
          exact Bool.noConfusion hdb.1
    intro t ht
    exact haux (c.delta (v t)) t ht rfl
  have hcov' : ∀ u, u < c.N → c.inCyc u = true → u ∈ allCycleStates c c.cycles := by
    intro u hu hin
    have h := (allRange_eq_true 0 c.N _).mp hcov u (Nat.zero_le _) (by simpa using hu)
    simp only [checkInCycAt, hin, Bool.not_true, Bool.false_or, listContains_iff] at h
    exact h
  apply walk_of_step_sound hcov' hcyc hlt hread
  intro t ht
  have hce := (allRange_eq_true 0 c.N _).mp heven (v t) (Nat.zero_le _) (by simpa using hlt t ht)
  simp only [checkEvenAt, hlive t ht, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hce
  obtain ⟨b, hb, hnxt⟩ := (isEdgeBool_iff c.g (v t) (v (t + 1))).mp (hedge t ht)
  have hrb : checkRankBitFast c (v t) b = true := by
    cases b; exact hce.1; exact hce.2
  simp only [checkRankBitFast, hasEdgeBitFast_eq, hb, Bool.not_true, Bool.false_or, hnxt,
             hlive (t + 1) (by omega), Bool.or_eq_true, Bool.and_eq_true,
             decide_eq_true_eq, beq_iff_eq] at hrb
  rcases hrb with hlt_r | ⟨⟨hin, hbc⟩, heq_r⟩
  · exact Or.inl hlt_r
  · right
    refine ⟨hin, ?_, heq_r⟩
    rw [← hnxt, hbc]; rfl

theorem allRange_append_eq {lo lo2 m n k : Nat} {f : Nat → Bool}
    (hlo : lo + m = lo2) (hk : m + n = k)
    (h1 : allRange lo m f = true) (h2 : allRange lo2 n f = true) :
    allRange lo k f = true := by
  subst hlo; subst hk; exact allRange_append h1 h2

end Rule30RankCert
end Ruliology.CellularAutomata
