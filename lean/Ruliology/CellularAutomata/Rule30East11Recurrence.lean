module

public import Ruliology.CellularAutomata.Rule30MaskedAnchors

/-!
# General width-`w` masked-observer invariants and east-`11` stride-four example

1. **General observer for any strip width `w`:**
   `Observer w` tracks all alternative width-`w` strips (together with a sticky
   masked-observation mismatch bit) in a single `2 ^ (w + 1)`-bit `Nat` mask
   (`observer_exact`, `safe_iff_no_mismatched_run`). Given any reference strip
   `ref : BitVec w`, stride `d ≥ 1`, list of return blocks `blocks`, and
   invariant observer state `inv` containing `(ref, false)`, excluding
   `(ref, true)`, and closed under every block in `blocks`:
   - every finite concatenation of blocks from `blocks` is diamond-free
     (`concat_observer_le`, `concat_safe`);
   - if every actual `d`-tick return from `ref` to `ref` lies in `blocks`, then
     any run of `n + 1` stride-`d` samples equal to `ref` gives
     `AnchoredStripUnique w s (d * n)` (`anchored_unique_of_returns`), and
     cofinal arbitrarily long runs imply `CofinalDiamondFree` and
     `Rule30Prize.Problem1` (`cofinal_diamond_free_of_returns`,
     `problem1_of_returns`).

2. **Width-4, stride-4 east-`11` example:**
   Every actual four-tick return of the strict-east width-four prefix to decimal
   `11` produces one of two exact switching blocks (`actual_return_switch`,
   `actual_switch_iff_return`). Checking `switchInvariant` by the kernel yields
   `switchWord_safe`, `anchored_unique_of_samples`,
   `cofinal_diamond_free_of_east11_stride4`, and `problem1_of_east11_stride4`
   as instances of the general theorem.

Partial result only; Problem 1 remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30East11Recurrence

set_option autoImplicit false

open Rule30Prize (center Problem1)
open Rule30Jen (cell)
open Rule30MaskedAnchors

/-! ## Part 1: General width-`w` bitset observer -/

abbrev Event (w : Nat) := Bool × BitVec w
abbrev Alt (w : Nat) := BitVec w × Bool

/-- One width-`w` strip update, reusing `Rule30StripCertificates.stripStep`. -/
def stripStep {w : Nat} (c : Bool) (x : BitVec w) (exterior : Bool) : BitVec w :=
  BitVec.ofNat w (Rule30StripCertificates.stripStep w c exterior x.toNat)

theorem stripStep_toNat {w : Nat} (c : Bool) (x : BitVec w) (exterior : Bool) :
    (stripStep c x exterior).toNat =
      Rule30StripCertificates.stripStep w c exterior x.toNat := by
  unfold stripStep
  simp [Nat.mod_eq_of_lt (Rule30StripCertificates.stripStep_lt w c exterior x.toNat)]

def observation {w : Nat} (c : Bool) (x : BitVec w) : Bool :=
  c || x.getLsbD 0

def advanceAlt {w : Nat} (ref : BitVec w) (c : Bool) (x : Alt w) (exterior : Bool) : Alt w :=
  (stripStep c x.1 exterior, x.2 || (observation c x.1 != observation c ref))

def altIdx {w : Nat} (x : Alt w) : Nat := x.1.toNat * 2 + x.2.toNat

theorem altIdx_lt {w : Nat} (x : Alt w) : altIdx x < 2 ^ (w + 1) := by
  obtain ⟨v, b⟩ := x
  have hv : v.toNat < 2 ^ w := v.isLt
  have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ 2 w
  cases b <;> simp [altIdx] <;> omega

def altOf (w : Nat) (k : Fin (2 ^ (w + 1))) : Alt w :=
  (BitVec.ofNat w (k.val / 2), k.val % 2 == 1)

theorem altIdx_altOf (w : Nat) (k : Fin (2 ^ (w + 1))) : altIdx (altOf w k) = k.val := by
  have hk : k.val < 2 ^ (w + 1) := k.isLt
  have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ 2 w
  have hdiv : k.val / 2 < 2 ^ w := by omega
  unfold altIdx altOf
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]
  have hmod : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0]; omega
  · simp [h1]; omega

theorem altOf_altIdx {w : Nat} (x : Alt w) : altOf w ⟨altIdx x, altIdx_lt x⟩ = x := by
  obtain ⟨v, b⟩ := x
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    have hv : v.toNat < 2 ^ w := v.isLt
    cases b
    · simp only [altOf, altIdx, Bool.toNat_false, BitVec.toNat_ofNat]
      rw [show (v.toNat * 2 + 0) / 2 = v.toNat by omega, Nat.mod_eq_of_lt hv]
    · simp only [altOf, altIdx, Bool.toNat_true, BitVec.toNat_ofNat]
      rw [show (v.toNat * 2 + 1) / 2 = v.toNat by omega, Nat.mod_eq_of_lt hv]
  · cases b <;> simp [altOf, altIdx]

theorem altIdx_inj {w : Nat} {x y : Alt w} (h : altIdx x = altIdx y) : x = y := by
  have hx := altOf_altIdx x
  have hy := altOf_altIdx y
  rw [← hx, ← hy]
  congr 1
  exact Fin.ext h

/-- Compact `2 ^ (w + 1)`-bit observer state for width-`w` alternative strips. -/
structure Observer (w : Nat) where
  ref : BitVec w
  mask : Nat
  deriving DecidableEq

def memMask {w : Nat} (m : Nat) (x : Alt w) : Bool := m.testBit (altIdx x)

def initial {w : Nat} (ref : BitVec w) : Observer w := ⟨ref, 1 <<< altIdx (ref, false)⟩

def stepMaskFrom {w : Nat} (ref : BitVec w) (c : Bool) (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := stepMaskFrom ref c m k
    if m.testBit k then
      let x : Alt w := (BitVec.ofNat w (k / 2), k % 2 == 1)
      let y0 := advanceAlt ref c x false
      let y1 := advanceAlt ref c x true
      rest ||| (1 <<< altIdx y0) ||| (1 <<< altIdx y1)
    else rest

def advance {w : Nat} (s : Observer w) (e : Event w) : Observer w :=
  ⟨e.2, stepMaskFrom s.ref e.1 s.mask (2 ^ (w + 1))⟩

def observe {w : Nat} (s : Observer w) (es : List (Event w)) : Observer w :=
  es.foldl advance s

def endpoint {w : Nat} (ref : BitVec w) (es : List (Event w)) : BitVec w :=
  es.foldl (fun _ e => e.2) ref

def subMask (a b : Nat) : Bool := (a &&& b) == a

theorem mem_of_subMask {w : Nat} {a b : Nat} (h : subMask a b = true) (x : Alt w)
    (ha : memMask a x = true) : memMask b x = true := by
  have heq : a &&& b = a := eq_of_beq h
  have := congrArg (fun n => n.testBit (altIdx x)) heq
  unfold memMask at ha ⊢
  simp only [Nat.testBit_and, ha, Bool.true_and] at this
  exact this

private theorem subMask_trans {a b c : Nat} (hab : subMask a b = true)
    (hbc : subMask b c = true) : subMask a c = true := by
  unfold subMask at hab hbc ⊢
  rw [beq_iff_eq] at hab hbc ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun n => n.testBit i) hab
  have h2 := congrArg (fun n => n.testBit i) hbc
  simp only [Nat.testBit_and] at h1 h2 ⊢
  cases ha : a.testBit i
  · simp
  · simp only [ha, Bool.true_and] at h1
    rw [h1, Bool.true_and] at h2
    simp [h2]

private theorem testBit_one_shl (a b : Nat) : (1 <<< a).testBit b = (a == b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : b ≥ a
  · simp only [h, decide_true, Bool.true_and]
    cases d : b - a with
    | zero =>
      have : a = b := by omega
      simp [this]
    | succ k =>
      have : a ≠ b := by omega
      simp [Nat.testBit_succ, this]
  · have : a ≠ b := by omega
    simp [h, this]

private theorem testBit_stepMaskFrom {w : Nat} (ref : BitVec w) (c : Bool) (m : Nat)
    (n idx : Nat) :
    (stepMaskFrom ref c m n).testBit idx = true ↔
      ∃ k < n, m.testBit k = true ∧
        ∃ b : Bool, altIdx (advanceAlt ref c (BitVec.ofNat w (k / 2), k % 2 == 1) b) = idx := by
  induction n with
  | zero => simp [stepMaskFrom]
  | succ n ih =>
    simp only [stepMaskFrom]
    by_cases hn : m.testBit n = true
    · simp only [hn, ↓reduceIte, Nat.testBit_or, testBit_one_shl, Bool.or_eq_true,
        beq_iff_eq, ih]
      constructor
      · rintro ((⟨k, hk, hmk, b, hb⟩ | h0) | h1)
        · exact ⟨k, by omega, hmk, b, hb⟩
        · exact ⟨n, by omega, hn, false, h0⟩
        · exact ⟨n, by omega, hn, true, h1⟩
      · rintro ⟨k, hk, hmk, b, hb⟩
        by_cases heq : k = n
        · subst k
          cases b
          · exact Or.inl (Or.inr hb)
          · exact Or.inr hb
        · exact Or.inl (Or.inl ⟨k, by omega, hmk, b, hb⟩)
    · have hnf : m.testBit n = false := by cases hm : m.testBit n <;> simp_all
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨k, hk, hmk, b, hb⟩
        exact ⟨k, by omega, hmk, b, hb⟩
      · rintro ⟨k, hk, hmk, b, hb⟩
        by_cases heq : k = n
        · subst k; simp [hnf] at hmk
        · exact ⟨k, by omega, hmk, b, hb⟩

theorem mem_advance {w : Nat} {s : Observer w} {e : Event w} {y : Alt w} :
    memMask (advance s e).mask y = true ↔
      ∃ x, memMask s.mask x = true ∧ ∃ b : Bool, advanceAlt s.ref e.1 x b = y := by
  unfold memMask advance
  rw [testBit_stepMaskFrom]
  constructor
  · rintro ⟨k, hk, hmk, b, hb⟩
    let x := altOf w ⟨k, hk⟩
    exact ⟨x, by
      rw [show altIdx x = k from altIdx_altOf w ⟨k, hk⟩]
      exact hmk, b, altIdx_inj hb⟩
  · rintro ⟨x, hx, b, hb⟩
    refine ⟨altIdx x, altIdx_lt x, hx, b, ?_⟩
    have hback := altOf_altIdx x
    change altIdx (advanceAlt s.ref e.1 (altOf w ⟨altIdx x, altIdx_lt x⟩) b) = altIdx y
    rw [hback, hb]

inductive AlternativeRun {w : Nat} : BitVec w → Alt w → List (Event w) → Alt w → Prop
  | nil (ref x) : AlternativeRun ref x [] x
  | cons {ref x e es last} (b : Bool)
      (tail : AlternativeRun e.2 (advanceAlt ref e.1 x b) es last) :
      AlternativeRun ref x (e :: es) last

theorem observer_exact {w : Nat} (es : List (Event w)) (s : Observer w) (y : Alt w) :
    memMask (observe s es).mask y = true ↔
      ∃ x, memMask s.mask x = true ∧ AlternativeRun s.ref x es y := by
  induction es generalizing s with
  | nil =>
    change memMask s.mask y = true ↔ ∃ x, memMask s.mask x = true ∧ AlternativeRun s.ref x [] y
    constructor
    · intro hy; exact ⟨y, hy, .nil _ _⟩
    · rintro ⟨x, hx, h⟩; cases h; exact hx
  | cons e es ih =>
    change memMask (observe (advance s e) es).mask y = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨z, hz, hr⟩
      obtain ⟨x, hx, b, rfl⟩ := mem_advance.mp hz
      exact ⟨x, hx, .cons b hr⟩
    · rintro ⟨x, hx, hr⟩
      cases hr with
      | cons b tail => exact ⟨_, mem_advance.mpr ⟨x, hx, b, rfl⟩, tail⟩

def Safe {w : Nat} (ref : BitVec w) (es : List (Event w)) : Prop :=
  memMask (observe (initial ref) es).mask (endpoint ref es, true) = false

theorem safe_iff_no_mismatched_run {w : Nat} (ref : BitVec w) (es : List (Event w)) :
    Safe ref es ↔ ¬ AlternativeRun ref (ref, false) es (endpoint ref es, true) := by
  unfold Safe
  constructor
  · intro hs hrun
    have hm : memMask (observe (initial ref) es).mask (endpoint ref es, true) = true :=
      (observer_exact es (initial ref) _).mpr
        ⟨(ref, false), by simp [memMask, initial], hrun⟩
    rw [hs] at hm; exact Bool.false_ne_true hm
  · intro hno
    cases hb : memMask (observe (initial ref) es).mask (endpoint ref es, true)
    · rfl
    · obtain ⟨x, hx, hr⟩ := (observer_exact es (initial ref) _).mp hb
      simp only [memMask, initial, testBit_one_shl, beq_iff_eq] at hx
      have heq : x = (ref, false) := altIdx_inj hx.symm
      subst x
      exact absurd hr hno

def ObserverLE {w : Nat} (s t : Observer w) : Prop :=
  s.ref = t.ref ∧ subMask s.mask t.mask = true

instance {w : Nat} (s t : Observer w) : Decidable (ObserverLE s t) := by
  unfold ObserverLE; infer_instance

theorem observerLE_refl {w : Nat} (s : Observer w) : ObserverLE s s :=
  ⟨rfl, by unfold subMask; rw [beq_iff_eq]; exact Nat.and_self s.mask⟩

theorem observerLE_trans {w : Nat} {a b c : Observer w}
    (hab : ObserverLE a b) (hbc : ObserverLE b c) : ObserverLE a c :=
  ⟨hab.1.trans hbc.1, subMask_trans hab.2 hbc.2⟩

theorem advance_mono {w : Nat} {s t : Observer w} (h : ObserverLE s t) (e : Event w) :
    ObserverLE (advance s e) (advance t e) := by
  refine ⟨rfl, ?_⟩
  unfold subMask
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro idx
  rw [Nat.testBit_and]
  cases ha : (advance s e).mask.testBit idx
  · simp
  · simp only [Bool.true_and]
    change (stepMaskFrom s.ref e.1 s.mask (2 ^ (w + 1))).testBit idx = true at ha
    change (stepMaskFrom t.ref e.1 t.mask (2 ^ (w + 1))).testBit idx = true
    rw [testBit_stepMaskFrom] at ha ⊢
    obtain ⟨k, hk, hmk, b, hb⟩ := ha
    have htm := mem_of_subMask h.2 (altOf w ⟨k, hk⟩) (by
      unfold memMask; rw [altIdx_altOf w ⟨k, hk⟩]; exact hmk)
    unfold memMask at htm
    rw [altIdx_altOf w ⟨k, hk⟩] at htm
    exact ⟨k, hk, htm, b, h.1 ▸ hb⟩

theorem observe_mono {w : Nat} {s t : Observer w} (h : ObserverLE s t) (es : List (Event w)) :
    ObserverLE (observe s es) (observe t es) := by
  induction es generalizing s t with
  | nil => exact h
  | cons e es ih => exact ih (advance_mono h e)

theorem observe_append {w : Nat} (s : Observer w) (a b : List (Event w)) :
    observe s (a ++ b) = observe (observe s a) b := by
  simp [observe, List.foldl_append]

theorem observe_ref {w : Nat} (s : Observer w) (es : List (Event w)) :
    (observe s es).ref = endpoint s.ref es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (advance s e)

/-! ## Part 2: General invariant-observer safety and `CofinalDiamondFree` theorem -/

/-- Any finite concatenation of blocks preserving an invariant observer state `inv`
preserves `inv`. -/
theorem concat_observer_le {w : Nat} {inv : Observer w}
    {blocks : List (List (Event w))}
    (hclosed : ∀ blk ∈ blocks, ObserverLE (observe inv blk) inv)
    (ws : List (List (Event w))) (hws : ∀ blk ∈ ws, blk ∈ blocks) :
    ObserverLE (observe inv ws.flatten) inv := by
  induction ws with
  | nil => exact observerLE_refl inv
  | cons blk ws ih =>
    simp only [List.flatten_cons, observe_append]
    have hblk := hclosed blk (hws blk (by simp))
    have htail := ih (fun b hb => hws b (List.mem_cons_of_mem _ hb))
    exact observerLE_trans (observe_mono hblk ws.flatten) htail

/-- If an invariant observer state `inv` contains `(ref, false)`, excludes `(ref, true)`,
and is closed under every block in `blocks`, then every finite concatenation of blocks
from `blocks` is diamond-free (`Safe`). -/
theorem concat_safe {w : Nat} {ref : BitVec w} {inv : Observer w}
    {blocks : List (List (Event w))}
    (hinit : ObserverLE (initial ref) inv)
    (hsafe : memMask inv.mask (ref, true) = false)
    (hclosed : ∀ blk ∈ blocks, ObserverLE (observe inv blk) inv)
    (ws : List (List (Event w))) (hws : ∀ blk ∈ ws, blk ∈ blocks) :
    Safe ref ws.flatten := by
  have hs := observe_mono hinit ws.flatten
  have ht := concat_observer_le hclosed ws hws
  have he : endpoint ref ws.flatten = ref := by
    have hh := (observerLE_trans hs ht).1
    rw [observe_ref] at hh
    exact hh.trans hinit.1.symm
  unfold Safe
  rw [he]
  cases hb : memMask (observe (initial ref) ws.flatten).mask (ref, true)
  · rfl
  · have h1 := mem_of_subMask hs.2 (ref, true) hb
    have h2 := mem_of_subMask ht.2 (ref, true) h1
    rw [hsafe] at h2
    exact absurd h2 Bool.false_ne_true

/-- The actual strict-east strip of width `w`, encoded nearest cell first. -/
def east (w t : Nat) : BitVec w := BitVec.ofFin (actualStrip w t)

private theorem east_bit (w t i : Nat) (hi : i < w) :
    (east w t).getLsbD i = cell t (0 + 1 + i) :=
  (Rule30StripCertificates.enc_encRow w t 0).2 i hi

private theorem east_step (w t : Nat) :
    stripStep (center t) (east w t) (cell t (0 + 1 + w)) = east w (t + 1) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  change (stripStep (center t) (east w t) (cell t (0 + 1 + w))).toNat.testBit i = _
  rw [stripStep_toNat, east_bit w (t + 1) i hi]
  exact (Rule30StripCertificates.enc_step (Rule30StripCertificates.enc_encRow w t 0)).2 i hi

/-- Consecutive actual center inputs and their next width-`w` eastern strips. -/
def events (w s : Nat) : Nat → List (Event w)
  | 0 => []
  | n + 1 => (center s, east w (s + 1)) :: events w (s + 1) n

private theorem events_append (w s m n : Nat) :
    events w s (m + n) = events w s m ++ events w (s + m) n := by
  induction m generalizing s with
  | zero => simp [events]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, events, events, ih]
    simp only [List.cons_append]
    rw [show s + 1 + m = s + (m + 1) by omega]

private theorem events_endpoint (w s n : Nat) :
    endpoint (east w s) (events w s n) = east w (s + n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change endpoint (east w (s + 1)) (events w (s + 1) n) = _
    rw [ih, show s + 1 + n = s + (n + 1) by omega]

private theorem sampled_blocks {w d : Nat} {ref : BitVec w}
    {blocks : List (List (Event w))}
    (hret : ∀ s, east w s = ref → east w (s + d) = ref → events w s d ∈ blocks)
    (s n : Nat) (samples : ∀ j ≤ n, east w (s + d * j) = ref) :
    ∃ ws : List (List (Event w)), (∀ blk ∈ ws, blk ∈ blocks) ∧
      events w s (d * n) = ws.flatten := by
  induction n generalizing s with
  | zero => exact ⟨[], by simp, by simp [events]⟩
  | succ n ih =>
    have start : east w s = ref := by simpa using samples 0 (by omega)
    have next : east w (s + d) = ref := by simpa using samples 1 (by omega)
    have hblk : events w s d ∈ blocks := hret s start next
    obtain ⟨ws, hws, heq⟩ := ih (s + d) (fun j hj => by
      rw [show s + d + d * j = s + d * (j + 1) by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (d * j) d, Nat.add_assoc]]
      exact samples (j + 1) (by omega))
    refine ⟨events w s d :: ws, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hblk
      · exact hws b hb
    · rw [show d * (n + 1) = d + d * n by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm],
        events_append, heq, List.flatten_cons]

private theorem alternative_run (w s n : Nat) (alt : Nat → Fin (2 ^ w)) (flag : Bool)
    (steps : ∀ j < n, StripEdge w (center (s + j)) (alt j) (alt (j + 1))) :
    ∃ last : Bool, AlternativeRun (east w s) (BitVec.ofFin (w := w) (alt 0), flag)
        (events w s n) (BitVec.ofFin (w := w) (alt n), last) ∧
      (flag = true → last = true) ∧
      ∀ j < n, observation (center (s + j)) (BitVec.ofFin (w := w) (alt j)) ≠
        observation (center (s + j)) (east w (s + j)) → last = true := by
  induction n generalizing s alt flag with
  | zero =>
    exact ⟨flag, .nil _ _, id, fun _ hj => by omega⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := steps 0 (by omega)
    let mismatch :=
      observation (center s) (BitVec.ofFin (w := w) (alt 0)) !=
      observation (center s) (east w s)
    obtain ⟨last, tail, sticky, witness⟩ :=
      ih (s + 1) (fun j => alt (j + 1)) (flag || mismatch) (fun j hj => by
        simpa only [show ∀ j : Nat, s + 1 + j = s + (j + 1) by omega] using
          steps (j + 1) (by omega))
    have hstep : stripStep (center s) (BitVec.ofFin (w := w) (alt 0)) e =
        BitVec.ofFin (w := w) (alt 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [stripStep_toNat]
      simpa using he
    refine ⟨last, .cons e ?_, ?_, ?_⟩
    · simpa only [advanceAlt, hstep, mismatch] using tail
    · intro hf
      exact sticky (by simp [hf])
    · intro j hj hm
      cases j with
      | zero =>
        apply sticky
        have : mismatch = true := by simpa [mismatch] using hm
        simp [this]
      | succ j =>
        apply witness j (by omega)
        simpa only [show s + 1 + j = s + (j + 1) by omega] using hm

/-- General anchored-uniqueness theorem: any run of `n + 1` stride-`d` returns to `ref`
whose step blocks preserve a safe invariant observer `inv` is diamond-free in masked
observations. -/
theorem anchored_unique_of_returns {w d : Nat} (hw : 1 ≤ w)
    {ref : BitVec w} {inv : Observer w} {blocks : List (List (Event w))}
    (hinit : ObserverLE (initial ref) inv)
    (hsafe : memMask inv.mask (ref, true) = false)
    (hclosed : ∀ blk ∈ blocks, ObserverLE (observe inv blk) inv)
    (hret : ∀ s, east w s = ref → east w (s + d) = ref → events w s d ∈ blocks)
    (s n : Nat) (samples : ∀ j ≤ n, east w (s + d * j) = ref) :
    AnchoredStripUnique w s (d * n) := by
  obtain ⟨ws, hws, heq⟩ := sampled_blocks hret s n samples
  have start : east w s = ref := by simpa using samples 0 (by omega)
  have safe : Safe (east w s) (events w s (d * n)) := by
    rw [start, heq]
    exact concat_safe hinit hsafe hclosed ws hws
  intro alt steps a₀ aₙ j hj
  apply Classical.byContradiction
  intro hm
  obtain ⟨flag, run, _, hit⟩ := alternative_run w s (d * n) alt false steps
  have obs : observation (center (s + j)) (east w (s + j)) =
      Rule30MaskedJen.orCol 0 (s + j) := by
    unfold observation Rule30MaskedJen.orCol
    rw [east_bit w (s + j) 0 (by omega)]
    rfl
  have bad : flag = true := hit j hj (by rw [obs]; exact hm)
  rw [a₀, aₙ, bad] at run
  exact (safe_iff_no_mismatched_run _ _).mp safe (by
    rw [events_endpoint]
    exact run)

/-- Arbitrarily long, arbitrarily late stride-`d` runs of the width-`w` strict-east
prefix equal to `ref`. -/
def CofinalStrideReturns (w d : Nat) (ref : BitVec w) : Prop :=
  ∀ N T : Nat, ∃ s ≥ T, ∀ j ≤ N, east w (s + d * j) = ref

/-- General `CofinalDiamondFree` theorem: arbitrarily long, arbitrarily late stride-`d`
returns to `ref` with a safe invariant observer imply `CofinalDiamondFree`. -/
theorem cofinal_diamond_free_of_returns {w d : Nat} (hw : 1 ≤ w) (hd : 1 ≤ d)
    {ref : BitVec w} {inv : Observer w} {blocks : List (List (Event w))}
    (hinit : ObserverLE (initial ref) inv)
    (hsafe : memMask inv.mask (ref, true) = false)
    (hclosed : ∀ blk ∈ blocks, ObserverLE (observe inv blk) inv)
    (hret : ∀ s, east w s = ref → east w (s + d) = ref → events w s d ∈ blocks)
    (samples : CofinalStrideReturns w d ref) :
    CofinalDiamondFree := by
  refine ⟨w, hw, fun N T => ?_⟩
  obtain ⟨s, late, hs⟩ := samples N T
  have hlen : N ≤ d * N := by
    calc
      N = 1 * N := (Nat.one_mul N).symm
      _ ≤ d * N := Nat.mul_le_mul_right N hd
  exact ⟨s, late, d * N, hlen,
    anchored_unique_of_returns hw hinit hsafe hclosed hret s N hs⟩

/-- General Problem 1 reduction from cofinal stride-`d` returns with an invariant observer. -/
theorem problem1_of_returns {w d : Nat} (hw : 1 ≤ w) (hd : 1 ≤ d)
    {ref : BitVec w} {inv : Observer w} {blocks : List (List (Event w))}
    (hinit : ObserverLE (initial ref) inv)
    (hsafe : memMask inv.mask (ref, true) = false)
    (hclosed : ∀ blk ∈ blocks, ObserverLE (observe inv blk) inv)
    (hret : ∀ s, east w s = ref → east w (s + d) = ref → events w s d ∈ blocks)
    (samples : CofinalStrideReturns w d ref) :
    Problem1 :=
  problem1_of_cofinal_diamond_free
    (cofinal_diamond_free_of_returns hw hd hinit hsafe hclosed hret samples)

/-! ## Part 3: Example — east-`11` at width `4` and stride `4` -/

/-- The two width-four switching loops returning from `11` to `11`. -/
def switchBlock : Bool → List (Event 4)
  | true => [(true, 8), (false, 12), (false, 6), (false, 11)]
  | false => [(false, 9), (false, 15), (false, 1), (false, 11)]

def switchBlocks : List (List (Event 4)) := [switchBlock false, switchBlock true]

def switchInvariant : Observer 4 :=
  ⟨11,
    (1 <<< altIdx (w := 4) (3, false)) ||| (1 <<< altIdx (w := 4) (5, false)) |||
    (1 <<< altIdx (w := 4) (5, true)) ||| (1 <<< altIdx (w := 4) (9, true)) |||
    (1 <<< altIdx (w := 4) (11, false)) ||| (1 <<< altIdx (w := 4) (13, false)) |||
    (1 <<< altIdx (w := 4) (13, true))⟩

theorem switchBlock_endpoint (mode : Bool) : endpoint 11 (switchBlock mode) = 11 := by
  cases mode <;> rfl

theorem switchInvariant_init : ObserverLE (initial (11 : BitVec 4)) switchInvariant :=
  ⟨rfl, by decide +kernel⟩

theorem switchInvariant_safe : memMask (w := 4) switchInvariant.mask (11, true) = false := by
  decide +kernel

theorem switchBlock_preserves (mode : Bool) :
    ObserverLE (observe switchInvariant (switchBlock mode)) switchInvariant := by
  cases mode <;> refine ⟨rfl, ?_⟩ <;> decide +kernel

theorem switchBlocks_closed :
    ∀ blk ∈ switchBlocks, ObserverLE (observe switchInvariant blk) switchInvariant := by
  intro blk hblk
  simp only [switchBlocks, List.mem_cons, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | rfl
  · exact switchBlock_preserves false
  · exact switchBlock_preserves true

def switchWord (modes : List Bool) : List (Event 4) := modes.flatMap switchBlock

/-- Every finite concatenation of the exact switching loops is diamond-free. -/
theorem switchWord_safe (modes : List Bool) : Safe 11 (switchWord modes) := by
  have hflat : switchWord modes = (modes.map switchBlock).flatten := by
    induction modes with
    | nil => rfl
    | cons m ms ih =>
      simp only [switchWord, List.flatMap_cons, List.map_cons, List.flatten_cons]
      exact congrArg (switchBlock m ++ ·) ih
  rw [hflat]
  exact concat_safe switchInvariant_init switchInvariant_safe switchBlocks_closed
    (modes.map switchBlock) (by
      intro blk hblk
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hblk
      cases m <;> simp [switchBlocks])

/-- The gate depends on the first four bits outside the visible width-four strip. -/
def gate (z : Fin 16) : Bool := decide (z.val % 4 ≠ 0 ∨ z.val < 4)

private theorem east_truncate (t : Nat) : (east 8 t).setWidth 4 = east 4 t := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_setWidth, east_bit 8 t i (by omega), east_bit 4 t i hi]
  simp [hi]

private def block (x : BitVec 8) (a b c d e₀ e₁ e₂ e₃ : Bool) : List (Event 4) :=
  let u := stripStep a x e₀
  let v := stripStep b u e₁
  let y := stripStep c v e₂
  let z := stripStep d y e₃
  [(a, u.setWidth 4), (b, v.setWidth 4), (c, y.setWidth 4), (d, z.setWidth 4)]

/-- All 16 outer prefixes, 16 center words, and 16 exterior histories. -/
private theorem block_return : ∀ (z : Fin 16) (a b c d e₀ e₁ e₂ e₃ : Bool),
    let es := block (BitVec.ofNat 8 (11 + 16 * z.val)) a b c d e₀ e₁ e₂ e₃
    endpoint 11 es = 11 → es = switchBlock (gate z) := by
  decide +kernel

private theorem east_block (s : Nat) :
    block (east 8 s) (center s) (center (s + 1)) (center (s + 2)) (center (s + 3))
      (cell s 9) (cell (s + 1) 9) (cell (s + 2) 9) (cell (s + 3) 9) = events 4 s 4 := by
  have step (t : Nat) : stripStep (center t) (east 8 t) (cell t 9) = east 8 (t + 1) :=
    east_step 8 t
  simp only [block, ← east_truncate, events, step]

/-- Every actual return from `11` to `11` gives the exact center driver and the
intermediate eastern states of a switching block. -/
theorem actual_return_switch (s : Nat) (start : east 4 s = 11)
    (finish : east 4 (s + 4) = 11) : ∃ q, events 4 s 4 = switchBlock q := by
  have low : (east 8 s).toNat % 16 = 11 := congrArg BitVec.toNat
    ((east_truncate s).trans start)
  let z : Fin 16 := ⟨(east 8 s).toNat / 16, by
    have := (east 8 s).isLt
    omega⟩
  have packed : BitVec.ofNat 8 (11 + 16 * z.val) = east 8 s := by
    apply BitVec.eq_of_toNat_eq
    have split := Nat.mod_add_div (east 8 s).toNat 16
    rw [low] at split
    rw [show 11 + 16 * z.val = (east 8 s).toNat from split]
    simp
  refine ⟨gate z, ?_⟩
  have chart := block_return z (center s) (center (s + 1)) (center (s + 2))
    (center (s + 3)) (cell s 9) (cell (s + 1) 9) (cell (s + 2) 9) (cell (s + 3) 9)
  dsimp only at chart
  rw [packed, east_block] at chart
  apply chart
  calc
    endpoint 11 (events 4 s 4) = endpoint (east 4 s) (events 4 s 4) :=
      congrArg (fun x => endpoint x (events 4 s 4)) start.symm
    _ = east 4 (s + 4) := events_endpoint 4 s 4
    _ = 11 := finish

theorem actual_switch_iff_return (s : Nat) (start : east 4 s = 11) :
    (∃ q, events 4 s 4 = switchBlock q) ↔ east 4 (s + 4) = 11 := by
  constructor
  · rintro ⟨q, hq⟩
    rw [← events_endpoint 4 s 4, start, hq, switchBlock_endpoint]
  · exact actual_return_switch s start

private theorem actual_return_mem_switchBlocks (s : Nat)
    (start : east 4 s = 11) (finish : east 4 (s + 4) = 11) :
    events 4 s 4 ∈ switchBlocks := by
  obtain ⟨q, hq⟩ := actual_return_switch s start finish
  rw [hq]
  cases q <;> simp [switchBlocks]

/-- A window of stride-four samples equal to `11` is diamond-free in masked
observations, as an instance of `anchored_unique_of_returns`. -/
theorem anchored_unique_of_samples (s n : Nat)
    (samples : ∀ j ≤ n, east 4 (s + 4 * j) = 11) :
    AnchoredStripUnique 4 s (4 * n) :=
  anchored_unique_of_returns (by decide) switchInvariant_init switchInvariant_safe
    switchBlocks_closed actual_return_mem_switchBlocks s n samples

/-- Arbitrarily long, arbitrarily late stride-four runs of the actual
strict-east prefix `11` (decimal). -/
abbrev CofinalEast11Stride4 : Prop := CofinalStrideReturns 4 4 11

theorem cofinal_diamond_free_of_east11_stride4
    (samples : CofinalEast11Stride4) : CofinalDiamondFree :=
  cofinal_diamond_free_of_returns (by decide) (by decide)
    switchInvariant_init switchInvariant_safe switchBlocks_closed
    actual_return_mem_switchBlocks samples

theorem problem1_of_east11_stride4 (samples : CofinalEast11Stride4) : Problem1 :=
  problem1_of_returns (by decide) (by decide)
    switchInvariant_init switchInvariant_safe switchBlocks_closed
    actual_return_mem_switchBlocks samples

end Ruliology.CellularAutomata.Rule30East11Recurrence
