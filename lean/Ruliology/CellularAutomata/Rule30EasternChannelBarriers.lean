module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30RunEnvelopes
public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30SevenCellChannel
public import Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy
public import Ruliology.CellularAutomata.Rule30EasternRealizability

/-!
# Finite-Width Eastern Strip Barriers, Lookahead Invariance, and Periodic Sub-Eigenvector Obstructions

This module proves exact subset-automaton completeness, lookahead invariance, a periodic
sub-eigenvector barrier engine, a concrete width-9 witness, and a width-32 barrier from
`Rule30EasternRealizability.Switch` for finite-width eastern strip observers of Rule 30 in core
Lean 4.35.0. Building on `Rule30EasternChannelAndEntropy`, `Rule30FastImage`, `Rule30RunEnvelopes`,
`Rule30StripCertificates`, `Rule30Realization`, `Rule30SevenCellChannel`, and
`Rule30EasternRealizability` (complementing forward soundness in `Rule30JointCapacity` and the
`K = 1` lower bound of `Rule30OneColumnCapacity.extremal_count_lower`):

1. Exact `2 ^ K`-bit subset automaton and all-lookahead `StripChannelBound` hierarchy:
   - `stepMask_testBit_iff` characterizes `stepMask K mask c m` bit-by-bit via
     `Rule30FastImage.fimage_eq_image`, `fimage_mem`, and `Rule30RunEnvelopes.imageAux_forall`,
     yielding bidirectional completeness `easternStripObs_iff_runMask_ne_zero`:
     `EasternStripObs K c m ↔ runMask K (fullMask K) c m ≠ 0` for every width `K : Nat`.
   - `StripChannelBound K M C p q` packages a uniform `C * (p / q) ^ |c|` bound at width `K` and
     future lookahead `M`, proved lookahead-invariant (`stripChannelBound_iff_zero_lookahead`),
     sound for `GenuineChannelBound C p q` (`genuineChannelBound_of_stripChannelBound`), and
     monotone in width `K` (`stripChannelBound_mono`).

2. Periodic sub-eigenvector exponential lower-bound and impossibility engine:
   - `PeriodicBarrierCert` and prefix-shared checker `checkCert` certify an exponential lower bound
     `periodic_subeigenvector_obs_lower_bound` on admitted observations along repeated copies of `w`,
     yielding `no_stripChannelBound_of_periodic_barrier` and
     `no_stripChannelBound_for_pairDensity_of_barrier`.

3. Kernel-checked width-9 strip-bound barrier:
   - `certK9` (`w = 000000010101`, `28` SCC states, `pLo / qLo = 16 / 3`, checked inline by
     `decide +kernel`) proves `no_nine_cell_strip_bound_for_one_in_ten`: for every `K ≤ 9`, `M`,
     and `C`, no `StripChannelBound K M C p q` reaches a rate usable with `PairDensity 1 10`
     (`p ^ 10 ≤ 4 * q ^ 10`).

4. Width-32 strip-bound barrier from `Rule30EasternRealizability.Switch.arbitrary_masked_stream`:
   - Using no new certificate, `two_pow_le_easternStripObs_32` bridges `Switch.row` to
     `EasternStripObs 32` to exhibit `2 ^ n` distinct length-`(333 * n)` observations on
     `switchCenterWord n`, proving `no_thirtytwo_cell_strip_bound_below_two_pow_inv_333`
     (`K ≤ 32`, `p ^ 333 < 2 * q ^ 333`) and `no_thirtytwo_cell_strip_bound_for_pairDensity`
     (`K ≤ 32`, `666 * a < b`, `p ^ b ≤ 4 ^ a * q ^ b`).

These barriers bound finite-width `StripChannelBound` observers only; `PairDensity 1 7`,
`PairDensity 1 8`, `PairDensity 1 10`, `PairDensity a b` for `0 < a` with `666 * a < b`, and
Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EasternChannelBarriers

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30FastImage Rule30EasternChannelAndEntropy

/-! ### Section 1: Exact `2 ^ K`-Bit Subset Automaton and All-Lookahead `StripChannelBound` Hierarchy -/

/-- Exact one-step `K`-bit configuration image matching `stripEvol K`: bit `j < K` encodes cell
`j + 1`, driven on the west by center bit `c` and on the east by boundary bit `e`. -/
def stepConfig (K x : Nat) (c e : Bool) : Nat :=
  Rule30StripCertificates.stripStep K c e x

/-- Full `2 ^ K`-bit subset mask representing all `2 ^ K` width-`K` strip states. -/
def fullMask (K : Nat) : Nat :=
  (1 <<< (1 <<< K)) - 1

theorem fullMask_eq_fullSet (K : Nat) : fullMask K = fullSet K := by
  simp [fullMask, fullSet, Nat.shiftLeft_eq]

theorem stepConfig_lt (K x : Nat) (c e : Bool) : stepConfig K x c e < 2 ^ K :=
  Rule30StripCertificates.stripStep_lt K c e x

theorem stepConfig_testBit (K x : Nat) (c e : Bool) (hx : x < 2 ^ K) (j : Nat) (hj : j < K) :
    (stepConfig K x c e).testBit j =
      Rule30Jen.rule (if j = 0 then c else x.testBit (j - 1)) (x.testBit j)
        (if j + 1 < K then x.testBit (j + 1) else e) := by
  rw [stepConfig, Rule30StripCertificates.testBit_stripStep K c e x hx j hj]
  by_cases hlt : j + 1 < K
  · simp [hlt, show j + 1 ≠ K by omega]
  · simp [show j + 1 = K by omega]

/-- One-step exact subset-automaton update on a `2 ^ K`-bit mask under center bit `c` and masked
eastern observation `m`, evaluated bit-parallel via `Rule30FastImage.fimage`. -/
def stepMask (K mask : Nat) (c m : Bool) : Nat :=
  if K == 0 then
    if (mask &&& 1 == 1) && (!c || m) then 1 else 0
  else if c && !m then 0
  else
    let filt :=
      if c then mask
      else if m then mask &&& bm 0 K
      else mask &&& (fullSet K ^^^ bm 0 K)
    fimage K c filt

/-- Multi-step subset-automaton update along center word `c` and masked eastern word `m`. -/
def runMask (K : Nat) : Nat → List Bool → List Bool → Nat
  | mask, [], _ => mask
  | mask, _, [] => mask
  | mask, c :: cs, m :: ms => runMask K (stepMask K mask c m) cs ms

private theorem runMask_append (K mask : Nat) (c₁ c₂ m₁ m₂ : List Bool)
    (h₁ : c₁.length = m₁.length) :
    runMask K mask (c₁ ++ c₂) (m₁ ++ m₂) = runMask K (runMask K mask c₁ m₁) c₂ m₂ := by
  induction c₁ generalizing mask m₁ with
  | nil =>
    cases m₁ with
    | nil => rfl
    | cons _ _ => simp at h₁
  | cons b bs ih =>
    cases m₁ with
    | nil => simp at h₁
    | cons o os =>
      simp only [List.cons_append, runMask]
      exact ih (stepMask K mask b o) os (by simpa using h₁)

/-! #### Reverse Membership of `Rule30FastImage.fimage` via `fimage_eq_image` -/

private theorem testBit_xor_two_pow_eq (s x i : Nat) :
    (x ^^^ 2 ^ s).testBit i = (x.testBit i ^^ decide (i = s)) := by
  simp [Nat.testBit_xor, Nat.testBit_two_pow, eq_comm]

private theorem testBit_lt_of_fullSet_xor_bm {n s x : Nat}
    (h : (fullSet n ^^^ bm s n).testBit x = true) : x < 2 ^ n ∧ x.testBit s = false := by
  rw [Nat.testBit_xor, testBit_fullSet, testBit_bm] at h
  by_cases hx : x < 2 ^ n
  · simp only [hx, decide_true, Bool.true_and] at h
    cases hs : x.testBit s
    · exact ⟨hx, rfl⟩
    · rw [hs] at h; simp at h
  · simp [hx] at h

private theorem testBit_lt_of_bm {n s x : Nat} (h : (bm s n).testBit x = true) :
    x < 2 ^ n ∧ x.testBit s = true := by
  rw [testBit_bm] at h
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h1, h2⟩

private theorem fimage_rev {K : Nat} {a : Bool} {S y : Nat} (hy : (fimage K a S).testBit y = true) :
    y < 2 ^ K ∧ ∃ r < 2 ^ K, S.testBit r = true ∧
      (stripStep K a false r = y ∨ stripStep K a true r = y) := by
  rw [Rule30FastImage.fimage_eq_image] at hy
  exact Rule30RunEnvelopes.imageAux_forall K a S
    (fun y => y < 2 ^ K ∧ ∃ r < 2 ^ K, S.testBit r = true ∧
      (stripStep K a false r = y ∨ stripStep K a true r = y))
    (fun r hr hSr z => ⟨stripStep_lt K a z r, r, hr, hSr, by cases z <;> simp⟩)
    (2 ^ K) (Nat.le_refl _) y hy

/-- Exact bit-level characterization of `stepMask K mask c m` for every `K ≥ 1`. -/
theorem stepMask_testBit_iff {K : Nat} (hK : 1 ≤ K) (mask : Nat) (c m : Bool) (y : Nat) :
    (stepMask K mask c m).testBit y = true ↔
      y < 2 ^ K ∧ ∃ x < 2 ^ K, mask.testBit x = true ∧ (c || x.testBit 0) = m ∧
        (stepConfig K x c false = y ∨ stepConfig K x c true = y) := by
  have hK0 : (K == 0) = false := beq_false_of_ne (by omega)
  unfold stepMask
  simp only [hK0, Bool.false_eq_true, ↓reduceIte]
  by_cases hcm : c = true ∧ m = false
  · rcases hcm with ⟨rfl, rfl⟩
    simp
  · have hcond : (c && !m) = false := by
      cases c <;> cases m <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hy
      obtain ⟨hylt, x, hxlt, hfilt, hstep⟩ := fimage_rev hy
      refine ⟨hylt, x, hxlt, ?_, ?_, hstep⟩
      · cases c
        · cases m
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and] at hfilt
            exact (Bool.and_eq_true_iff.mp hfilt).1
          · simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte, Nat.testBit_and] at hfilt
            exact (Bool.and_eq_true_iff.mp hfilt).1
        · simpa using hfilt
      · cases c
        · cases m
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and] at hfilt
            have h2 := (testBit_lt_of_fullSet_xor_bm (Bool.and_eq_true_iff.mp hfilt).2).2
            simp [h2]
          · simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte, Nat.testBit_and] at hfilt
            have h2 := (testBit_lt_of_bm (Bool.and_eq_true_iff.mp hfilt).2).2
            simp [h2]
        · cases m
          · exact absurd ⟨rfl, rfl⟩ hcm
          · rfl
    · rintro ⟨_, x, hxlt, hmask, hobs, hstep⟩
      have hfilt : (if c then mask else if m then mask &&& bm 0 K else mask &&& (fullSet K ^^^ bm 0 K)).testBit x = true := by
        cases c
        · cases m
          · simp only [Bool.false_or] at hobs
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, hmask, Bool.true_and,
              Nat.testBit_xor, testBit_fullSet, testBit_bm, decide_eq_true hxlt, hobs]
            rfl
          · simp only [Bool.false_or] at hobs
            simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte, Nat.testBit_and, hmask,
              testBit_bm, decide_eq_true hxlt, hobs]
            rfl
        · simpa using hmask
      rcases hstep with rfl | rfl
      · exact fimage_mem hxlt hfilt false
      · exact fimage_mem hxlt hfilt true

private def encodeConfig (K : Nat) (f : Nat → Bool) : Nat :=
  match K with
  | 0 => 0
  | k + 1 => encodeConfig k f + if f (k + 1) then 2 ^ k else 0

private theorem encodeConfig_lt (K : Nat) (f : Nat → Bool) : encodeConfig K f < 2 ^ K := by
  induction K with
  | zero => simp [encodeConfig]
  | succ k ih =>
    simp only [encodeConfig, Nat.pow_succ]
    cases f (k + 1) <;> simp <;> omega

private theorem encodeConfig_testBit (K : Nat) (f : Nat → Bool) (j : Nat) (hj : j < K) :
    (encodeConfig K f).testBit j = f (j + 1) := by
  induction K with
  | zero => omega
  | succ k ih =>
    simp only [encodeConfig]
    cases hfk : f (k + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hjk : j < k
      · exact ih hjk
      · have hjeq : j = k := by omega
        rw [hjeq, Nat.testBit_lt_two_pow (encodeConfig_lt k f), hfk]
    · simp only [↓reduceIte]
      have hbitk : (encodeConfig k f).testBit k = false :=
        Nat.testBit_lt_two_pow (encodeConfig_lt k f)
      rw [← xor_two_pow_eq_add k (encodeConfig k f) hbitk, testBit_xor_two_pow_eq]
      by_cases hjk : j < k
      · simp [show j ≠ k by omega, ih hjk]
      · have hjeq : j = k := by omega
        subst hjeq
        simp [hbitk, hfk]

private theorem stripEvol_step_one (K : Nat) (b : Bool) (cs : List Bool) (e s₀ : Nat → Bool) :
    ∀ t j, j ≤ K + 1 →
      stripEvol K (fun s => cs.getD s false) (fun s => e (s + 1))
        (fun j => stripEvol K (fun s => (b :: cs).getD s false) e s₀ 1 j) t j =
      stripEvol K (fun s => (b :: cs).getD s false) e s₀ (t + 1) j
  | 0, j, hj => by
    simp only [stripEvol]
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK, ite_eq_left hjK]
      · rw [ite_eq_right hjK, ite_eq_right hjK]
  | t + 1, j, hj => by
    show (if j = 0 then cs.getD (t + 1) false
      else if j ≤ K then
        Rule30Jen.rule
          (stripEvol K (fun s => cs.getD s false) (fun s => e (s + 1))
            (fun j => stripEvol K (fun s => (b :: cs).getD s false) e s₀ 1 j) t (j - 1))
          (stripEvol K (fun s => cs.getD s false) (fun s => e (s + 1))
            (fun j => stripEvol K (fun s => (b :: cs).getD s false) e s₀ 1 j) t j)
          (stripEvol K (fun s => cs.getD s false) (fun s => e (s + 1))
            (fun j => stripEvol K (fun s => (b :: cs).getD s false) e s₀ 1 j) t (j + 1))
      else e (t + 1 + 1)) =
      (if j = 0 then (b :: cs).getD (t + 2) false
      else if j ≤ K then
        Rule30Jen.rule
          (stripEvol K (fun s => (b :: cs).getD s false) e s₀ (t + 1) (j - 1))
          (stripEvol K (fun s => (b :: cs).getD s false) e s₀ (t + 1) j)
          (stripEvol K (fun s => (b :: cs).getD s false) e s₀ (t + 1) (j + 1))
      else e (t + 2))
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK, ite_eq_left hjK]
        have ih := stripEvol_step_one K b cs e s₀ t
        rw [ih (j - 1) (by omega), ih j (by omega), ih (j + 1) (by omega)]
      · rw [ite_eq_right hjK, ite_eq_right hjK]

private theorem encodeConfig_stripEvol_one {K : Nat} (_hK : 1 ≤ K) (b : Bool) (cs : List Bool)
    (e s₀ : Nat → Bool) :
    encodeConfig K (fun j => stripEvol K (fun s => (b :: cs).getD s false) e s₀ 1 j) =
      stepConfig K (encodeConfig K s₀) b (e 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < K
  · rw [encodeConfig_testBit K _ j hj, stepConfig_testBit K _ b (e 0) (encodeConfig_lt K s₀) j hj]
    show (if j + 1 = 0 then (b :: cs).getD 1 false
      else if j + 1 ≤ K then
        Rule30Jen.rule
          (stripEvol K (fun s => (b :: cs).getD s false) e s₀ 0 j)
          (stripEvol K (fun s => (b :: cs).getD s false) e s₀ 0 (j + 1))
          (stripEvol K (fun s => (b :: cs).getD s false) e s₀ 0 (j + 2))
      else e 1) = _
    rw [ite_eq_right (by omega : j + 1 ≠ 0), ite_eq_left (by omega : j + 1 ≤ K)]
    have hleft : stripEvol K (fun s => (b :: cs).getD s false) e s₀ 0 j =
        if j = 0 then b else (encodeConfig K s₀).testBit (j - 1) := by
      by_cases hj0 : j = 0
      · subst hj0; simp [stripEvol]
      · simp only [hj0, ↓reduceIte, stripEvol, show j ≤ K by omega]
        rw [encodeConfig_testBit K s₀ (j - 1) (by omega), show j - 1 + 1 = j by omega]
    have hmid : stripEvol K (fun s => (b :: cs).getD s false) e s₀ 0 (j + 1) =
        (encodeConfig K s₀).testBit j := by
      simp only [stripEvol, show j + 1 ≠ 0 by omega, ↓reduceIte, show j + 1 ≤ K by omega]
      rw [encodeConfig_testBit K s₀ j hj]
    have hright : stripEvol K (fun s => (b :: cs).getD s false) e s₀ 0 (j + 2) =
        if j + 1 < K then (encodeConfig K s₀).testBit (j + 1) else e 0 := by
      simp only [stripEvol, show j + 2 ≠ 0 by omega, ↓reduceIte]
      by_cases hlt : j + 1 < K
      · simp only [hlt, ↓reduceIte, show j + 2 ≤ K by omega]
        rw [encodeConfig_testBit K s₀ (j + 1) hlt]
      · simp only [hlt, ↓reduceIte, show ¬ (j + 2 ≤ K) by omega]
    rw [hleft, hmid, hright]
  · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (encodeConfig_lt K (fun j => stripEvol K (fun s => (b :: cs).getD s false) e s₀ 1 j))
      (Nat.pow_le_pow_right (by decide) (by omega : K ≤ j)))
    have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (stepConfig_lt K (encodeConfig K s₀) b (e 0))
      (Nat.pow_le_pow_right (by decide) (by omega : K ≤ j)))
    rw [h1, h2]

private theorem stripEvol_congr_s0 (K : Nat) (cExt e : Nat → Bool) {s₀ s₀' : Nat → Bool}
    (hs : ∀ j, 1 ≤ j → j ≤ K → s₀ j = s₀' j) :
    ∀ t j, j ≤ K + 1 → stripEvol K cExt e s₀ t j = stripEvol K cExt e s₀' t j
  | 0, j, hj => by
    simp only [stripEvol]
    by_cases hj0 : j = 0
    · simp [hj0]
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK, ite_eq_left hjK]; exact hs j (by omega) hjK
      · rw [ite_eq_right hjK, ite_eq_right hjK]
  | t + 1, j, hj => by
    simp only [stripEvol]
    by_cases hj0 : j = 0
    · simp [hj0]
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK, ite_eq_left hjK]
        have ih := stripEvol_congr_s0 K cExt e hs t
        rw [ih (j - 1) (by omega), ih j (by omega), ih (j + 1) (by omega)]
      · rw [ite_eq_right hjK, ite_eq_right hjK]

private theorem runMask_mem_of_stripEvol {K : Nat} (hK : 1 ≤ K) :
    ∀ (c m : List Bool) (_hm : m.length = c.length) (mask : Nat) (e s₀ : Nat → Bool),
      mask.testBit (encodeConfig K s₀) = true →
      (∀ i (hi : i < m.length), (c.getD i false || stripEvol K (fun t => c.getD t false) e s₀ i 1) = m[i]) →
      (runMask K mask c m).testBit (encodeConfig K (stripEvol K (fun t => c.getD t false) e s₀ c.length)) = true
  | [], [], _, mask, e, s₀, hmask, _ => by
    have heq : encodeConfig K (stripEvol K (fun t => ([] : List Bool).getD t false) e s₀ 0) =
        encodeConfig K s₀ := by
      apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < K
      · rw [encodeConfig_testBit K _ j hj, encodeConfig_testBit K _ j hj]
        simp [stripEvol, show j + 1 ≤ K by omega]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encodeConfig_lt K _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encodeConfig_lt K _) (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [runMask, List.length_nil, heq]
    exact hmask
  | b :: cs, o :: ms, hm, mask, e, s₀, hmask, hobs => by
    simp only [runMask]
    let s₁ := fun j => stripEvol K (fun s => (b :: cs).getD s false) e s₀ 1 j
    have h0 : (b || (encodeConfig K s₀).testBit 0) = o := by
      have hi0 := hobs 0 (Nat.zero_lt_succ _)
      rw [encodeConfig_testBit K s₀ 0 (by omega)]
      simpa [stripEvol, hK] using hi0
    have hstep : (stepMask K mask b o).testBit (encodeConfig K s₁) = true := by
      rw [stepMask_testBit_iff hK]
      refine ⟨encodeConfig_lt K s₁, encodeConfig K s₀, encodeConfig_lt K s₀, hmask, h0, ?_⟩
      have hsc := encodeConfig_stripEvol_one hK b cs e s₀
      cases he0 : e 0
      · exact Or.inl (by rw [← he0, ← hsc])
      · exact Or.inr (by rw [← he0, ← hsc])
    have hobs' : ∀ i (hi : i < ms.length),
        (cs.getD i false || stripEvol K (fun s => cs.getD s false) (fun s => e (s + 1)) s₁ i 1) = ms[i] := by
      intro i hi
      rw [stripEvol_step_one K b cs e s₀ i 1 (by omega)]
      simpa using hobs (i + 1) (Nat.succ_lt_succ hi)
    have hih := runMask_mem_of_stripEvol hK cs ms (by simpa using hm) (stepMask K mask b o)
      (fun s => e (s + 1)) s₁ hstep hobs'
    have hfin : encodeConfig K (stripEvol K (fun s => cs.getD s false) (fun s => e (s + 1)) s₁ cs.length) =
        encodeConfig K (stripEvol K (fun s => (b :: cs).getD s false) e s₀ (cs.length + 1)) := by
      apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < K
      · rw [encodeConfig_testBit K _ j hj, encodeConfig_testBit K _ j hj]
        exact stripEvol_step_one K b cs e s₀ cs.length (j + 1) (by omega)
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encodeConfig_lt K _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encodeConfig_lt K _) (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [List.length_cons, ← hfin]
    exact hih
  | [], _ :: _, hm, _, _, _, _, _ => by simp at hm
  | _ :: _, [], hm, _, _, _, _, _ => by simp at hm

private theorem exists_stripEvol_of_runMask_bit {K : Nat} (hK : 1 ≤ K) :
    ∀ (c m : List Bool) (hm : m.length = c.length) (mask : Nat),
      (∀ z, mask.testBit z = true → z < 2 ^ K) →
      ∀ y, (runMask K mask c m).testBit y = true →
        ∃ x < 2 ^ K, mask.testBit x = true ∧
          ∃ e : Nat → Bool,
            ∀ i (hi : i < m.length),
              (c.getD i false || stripEvol K (fun t => c.getD t false) e (fun j => x.testBit (j - 1)) i 1) = m[i]
  | [], [], _, mask, hlt, y, hy =>
    ⟨y, hlt y hy, hy, fun _ => false, fun i hi => by simp at hi⟩
  | b :: cs, o :: ms, hm, mask, _, y, hy => by
    simp only [runMask] at hy
    have hstep_lt : ∀ z, (stepMask K mask b o).testBit z = true → z < 2 ^ K := fun z hz =>
      ((stepMask_testBit_iff hK mask b o z).mp hz).1
    obtain ⟨x₁, hx₁lt, hx₁mask, e₁, hobs₁⟩ :=
      exists_stripEvol_of_runMask_bit hK cs ms (by simpa using hm) (stepMask K mask b o) hstep_lt y hy
    obtain ⟨_, x, hxlt, hmask, h0, hstep⟩ := (stepMask_testBit_iff hK mask b o x₁).mp hx₁mask
    obtain ⟨eb, heb⟩ : ∃ eb : Bool, stepConfig K x b eb = x₁ := by
      rcases hstep with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    let e : Nat → Bool := fun t => match t with | 0 => eb | t + 1 => e₁ t
    let s₀ : Nat → Bool := fun j => x.testBit (j - 1)
    have hstep_agree : ∀ j, 1 ≤ j → j ≤ K →
        stripEvol K (fun s => (b :: cs).getD s false) e s₀ 1 j = x₁.testBit (j - 1) := by
      intro j hj1 hjK
      have henc : encodeConfig K s₀ = x := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < K
        · rw [encodeConfig_testBit K s₀ k hk]; simp [s₀]
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encodeConfig_lt K s₀) (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide) (by omega)))]
      have h1 := encodeConfig_stripEvol_one hK b cs e s₀
      have h2 := congrArg (fun n => n.testBit (j - 1)) h1
      rw [encodeConfig_testBit K _ (j - 1) (by omega), show j - 1 + 1 = j by omega, henc] at h2
      simpa [e, heb] using h2
    refine ⟨x, hxlt, hmask, e, fun i hi => ?_⟩
    cases i with
    | zero =>
      simpa [stripEvol, hK, s₀] using h0
    | succ i =>
      have hi' : i < ms.length := by simpa using hi
      have hshift := stripEvol_step_one K b cs e s₀ i 1 (by omega)
      have hcongr := stripEvol_congr_s0 K (fun s => cs.getD s false) (fun s => e (s + 1)) hstep_agree i 1 (by omega)
      have hspec := hobs₁ i hi'
      change (cs.getD i false || stripEvol K (fun t => (b :: cs).getD t false) e s₀ (i + 1) 1) = ms[i]
      rw [← hshift, hcongr]
      exact hspec
  | [], _ :: _, hm, _, _, _, _ => by simp at hm
  | _ :: _, [], hm, _, _, _, _ => by simp at hm

private theorem runMask_zero_iff :
    ∀ (c m : List Bool) (_hm : m.length = c.length),
      runMask 0 1 c m ≠ 0 ↔
        ∀ i (hc : i < c.length) (hm' : i < m.length), c[i] = true → m[i] = true
  | [], [], _ => by simp [runMask]
  | b :: cs, o :: ms, hm => by
    have hstep0 : stepMask 0 1 b o = if (!b || o) then 1 else 0 := by
      cases b <;> cases o <;> rfl
    have hrun0 : ∀ (cs' ms' : List Bool), runMask 0 0 cs' ms' = 0 := by
      intro cs'
      induction cs' with
      | nil => intro ms'; cases ms' <;> rfl
      | cons b' bs' ih =>
        intro ms'
        cases ms' with
        | nil => rfl
        | cons o' os' =>
          have hs0 : stepMask 0 0 b' o' = 0 := by cases b' <;> cases o' <;> rfl
          simpa [runMask, hs0] using ih os'
    simp only [runMask, hstep0]
    cases hb : b <;> cases ho : o
    · simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
      rw [runMask_zero_iff cs ms (by simpa using hm)]
      constructor
      · intro h i hc hm' hci
        cases i with
        | zero => simp at hci
        | succ i => exact h i (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hm') hci
      · intro h i hc hm' hci
        exact h (i + 1) (Nat.succ_lt_succ hc) (Nat.succ_lt_succ hm') hci
    · simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
      rw [runMask_zero_iff cs ms (by simpa using hm)]
      constructor
      · intro h i hc hm' hci
        cases i with
        | zero => simp at hci
        | succ i => exact h i (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hm') hci
      · intro h i hc hm' hci
        exact h (i + 1) (Nat.succ_lt_succ hc) (Nat.succ_lt_succ hm') hci
    · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hrun0, ne_eq,
        not_true_eq_false, false_iff]
      intro h
      have := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) rfl
      cases this
    · simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
      rw [runMask_zero_iff cs ms (by simpa using hm)]
      constructor
      · intro h i hc hm' hci
        cases i with
        | zero => rfl
        | succ i => exact h i (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hm') hci
      · intro h i hc hm' hci
        exact h (i + 1) (Nat.succ_lt_succ hc) (Nat.succ_lt_succ hm') hci
  | [], _ :: _, hm => by simp at hm
  | _ :: _, [], hm => by simp at hm

/-- Exact bidirectional completeness of the `2 ^ K`-bit subset automaton for every width `K : Nat`:
`m` is admitted by `EasternStripObs K c` iff `runMask K (fullMask K) c m ≠ 0`. -/
theorem easternStripObs_iff_runMask_ne_zero (K : Nat) (c m : List Bool) (hm : m.length = c.length) :
    EasternStripObs K c m ↔ runMask K (fullMask K) c m ≠ 0 := by
  cases K with
  | zero =>
    rw [easternStripObs_zero_width, show fullMask 0 = 1 from rfl, runMask_zero_iff c m hm]
    exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
  | succ k =>
    have hK : 1 ≤ k + 1 := Nat.succ_pos k
    have hfull_bit : ∀ x, (fullMask (k + 1)).testBit x = decide (x < 2 ^ (k + 1)) := by
      intro x; rw [fullMask_eq_fullSet, testBit_fullSet]
    constructor
    · rintro ⟨_, e, s₀, hobs⟩
      have hbit := runMask_mem_of_stripEvol hK c m hm (fullMask (k + 1)) e s₀
        (by rw [hfull_bit, decide_eq_true (encodeConfig_lt (k + 1) s₀)]) hobs
      intro hzero
      rw [hzero, Nat.zero_testBit] at hbit
      cases hbit
    · intro hne
      obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero hne
      have hlt : ∀ z, (fullMask (k + 1)).testBit z = true → z < 2 ^ (k + 1) := fun z hz => by
        rw [hfull_bit] at hz; exact of_decide_eq_true hz
      obtain ⟨x, _, _, e, hobs⟩ := exists_stripEvol_of_runMask_bit hK c m hm (fullMask (k + 1)) hlt y hy
      exact ⟨hm, e, fun j => x.testBit (j - 1), hobs⟩

/-- Width-`K`, lookahead-`M` eastern strip-observer channel bound `C * (p / q) ^ |c|`. -/
def StripChannelBound (K M C p q : Nat) : Prop :=
  ∀ c lookahead : List Bool, lookahead.length = M →
    ∃ candidates : List (List Bool),
      candidates.length * q ^ c.length ≤ C * p ^ c.length ∧
      ∀ m, m.length = c.length → EasternStripObsLookahead K (c ++ lookahead) m → m ∈ candidates

/-- Causal lookahead invariance of strip channel bounds: no finite amount of future center
lookahead `M` can improve the achievable rate `(p, q)` or constant `C` at width `K`. -/
theorem stripChannelBound_iff_zero_lookahead (K M C p q : Nat) :
    StripChannelBound K M C p q ↔ StripChannelBound K 0 C p q := by
  constructor
  · intro h c lookahead hlen
    have hnil : lookahead = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    obtain ⟨cands, hcard, hmem⟩ := h c (List.replicate M false) (List.length_replicate)
    refine ⟨cands, hcard, fun m hm hobs => hmem m hm ?_⟩
    rw [easternStripObs_lookahead_invariant K c (List.replicate M false) m hm]
    exact (easternStripObs_lookahead_invariant K c [] m hm).mp hobs
  · intro h c lookahead _
    obtain ⟨cands, hcard, hmem⟩ := h c [] rfl
    refine ⟨cands, hcard, fun m hm hobs => hmem m hm ?_⟩
    rw [easternStripObs_lookahead_invariant K c [] m hm]
    exact (easternStripObs_lookahead_invariant K c lookahead m hm).mp hobs

private theorem evol_time_shift_bar (x : Int → Bool) (t₁ : Nat) :
    ∀ (t₂ : Nat) (p : Int), Rule30Realization.evol (Rule30Realization.evol x t₁) t₂ p =
      Rule30Realization.evol x (t₁ + t₂) p
  | 0, _ => rfl
  | t₂ + 1, p => by
    show Rule30Jen.rule
      (Rule30Realization.evol (Rule30Realization.evol x t₁) t₂ (p - 1))
      (Rule30Realization.evol (Rule30Realization.evol x t₁) t₂ p)
      (Rule30Realization.evol (Rule30Realization.evol x t₁) t₂ (p + 1)) =
      Rule30Jen.rule
      (Rule30Realization.evol x (t₁ + t₂) (p - 1))
      (Rule30Realization.evol x (t₁ + t₂) p)
      (Rule30Realization.evol x (t₁ + t₂) (p + 1))
    rw [evol_time_shift_bar x t₁ t₂ (p - 1), evol_time_shift_bar x t₁ t₂ p,
      evol_time_shift_bar x t₁ t₂ (p + 1)]

private theorem seg7_shift_bar (f : Nat → Bool) (t₁ : Nat) :
    ∀ (n s : Nat),
      Rule30SevenCellChannel.segment (fun k => f (t₁ + k)) s n =
        Rule30SevenCellChannel.segment f (t₁ + s) n
  | 0, _ => rfl
  | n + 1, s => by
    simp only [Rule30SevenCellChannel.segment, List.cons.injEq, true_and]
    simpa only [show t₁ + (s + 1) = t₁ + s + 1 by omega] using seg7_shift_bar f t₁ n (s + 1)

private theorem seg7_length_bar (f : Nat → Bool) (t n : Nat) :
    (Rule30SevenCellChannel.segment f t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [Rule30SevenCellChannel.segment, ih]

/-- Soundness of width-`K`, lookahead-`M` strip channel bounds for genuine full-line evolutions. -/
theorem genuineChannelBound_of_stripChannelBound {K M C p q : Nat}
    (h : StripChannelBound K M C p q) : GenuineChannelBound C p q := by
  have h0 := (stripChannelBound_iff_zero_lookahead K M C p q).mp h
  intro c
  obtain ⟨cands, hcard, hmem⟩ := h0 c [] rfl
  refine ⟨cands, hcard, fun x t hc => ?_⟩
  let m := Rule30SevenCellChannel.segment
    (fun k => Rule30Realization.evol x k 0 || Rule30Realization.evol x k 1) t c.length
  have hm : m.length = c.length := seg7_length_bar _ t c.length
  have hgen : GenuineEasternObs c m := by
    refine ⟨hm, Rule30Realization.evol x t, ?_, ?_⟩
    · have hf : (fun k => Rule30Realization.evol (Rule30Realization.evol x t) k 0) =
          (fun k => Rule30Realization.evol x (t + k) 0) := by
        funext k; exact evol_time_shift_bar x t k 0
      rw [hf, seg7_shift_bar (fun k => Rule30Realization.evol x k 0) t c.length 0, Nat.add_zero]
      exact hc
    · have hf : (fun k => Rule30Realization.evol (Rule30Realization.evol x t) k 0 ||
            Rule30Realization.evol (Rule30Realization.evol x t) k 1) =
          (fun k => Rule30Realization.evol x (t + k) 0 || Rule30Realization.evol x (t + k) 1) := by
        funext k; rw [evol_time_shift_bar, evol_time_shift_bar]
      rw [hf, seg7_shift_bar (fun k => Rule30Realization.evol x k 0 || Rule30Realization.evol x k 1) t c.length 0, Nat.add_zero]
  have hstrip : EasternStripObs K c m := easternStripObs_of_genuine K c m hgen
  exact hmem m hm ((easternStripObs_lookahead_invariant K c [] m hm).mpr hstrip)

/-- Monotonicity of `StripChannelBound` in observer width `K`: wider strips inherit any bound
achieved by narrower strips. -/
theorem stripChannelBound_mono {K₁ K₂ M C p q : Nat} (hKK : K₁ ≤ K₂)
    (h : StripChannelBound K₁ M C p q) : StripChannelBound K₂ M C p q := by
  intro c lookahead hlen
  obtain ⟨cands, hcard, hmem⟩ := h c lookahead hlen
  refine ⟨cands, hcard, fun m hm hobs => hmem m hm ?_⟩
  rw [easternStripObs_lookahead_invariant K₁ c lookahead m hm]
  exact easternStripObs_anti hKK c m
    ((easternStripObs_lookahead_invariant K₂ c lookahead m hm).mp hobs)

/-! ### Section 2: General Periodic Sub-Eigenvector Exponential Lower-Bound & Impossibility Engine -/

/-- `n`-fold repetition of a center word `w`. -/
def repeatWord (w : List Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => w ++ repeatWord w n

theorem repeatWord_length (w : List Bool) (n : Nat) :
    (repeatWord w n).length = n * w.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

theorem repeatWord_add (w : List Bool) (a b : Nat) :
    repeatWord w (a + b) = repeatWord w a ++ repeatWord w b := by
  induction a with
  | zero => simp [repeatWord]
  | succ a ih =>
    rw [Nat.succ_add, repeatWord, repeatWord, ih, List.append_assoc]

/-- Decode the low `n` bits of `k` (LSB first) into a length-`n` Boolean word. -/
def decBoolList : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: decBoolList n (k / 2)

theorem decBoolList_length (n k : Nat) : (decBoolList n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [decBoolList, ih]

theorem decBoolList_inj : ∀ (n k₁ k₂ : Nat), k₁ < 2 ^ n → k₂ < 2 ^ n →
    decBoolList n k₁ = decBoolList n k₂ → k₁ = k₂
  | 0, k₁, k₂, h₁, h₂, _ => by omega
  | n + 1, k₁, k₂, h₁, h₂, heq => by
    simp only [decBoolList, List.cons.injEq] at heq
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hdiv := decBoolList_inj n (k₁ / 2) (k₂ / 2) (by omega) (by omega) heq.2
    have hmod : k₁ % 2 = k₂ % 2 := by
      have hm1 : k₁ % 2 < 2 := Nat.mod_lt k₁ (by decide)
      have hm2 : k₂ % 2 < 2 := Nat.mod_lt k₂ (by decide)
      have hiff : (k₁ % 2 = 1) ↔ (k₂ % 2 = 1) := by
        simpa [beq_iff_eq] using congrArg (· = true) heq.1
      omega
    omega

/-- Certificate for an exponential periodic sub-eigenvector lower bound on width-`K` eastern strip
observations driven by repeated copies of `w`. -/
structure PeriodicBarrierCert where
  K : Nat
  w : List Bool
  states : Array Nat
  initIdx : Nat
  reachCodes : List Nat
  edges : Array (List (Nat × Nat))
  v : List Nat
  pLo : Nat
  qLo : Nat

/-- Check that every edge code in `row` is strictly increasing and `< bound`. -/
def strictlyIncreasingLt (bound : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a, _) :: rest =>
    a < bound &&
    match rest with
    | [] => true
    | (b, _) :: _ => a < b && strictlyIncreasingLt bound rest

/-- Prefix-shared checker verifying that every `(mc, j) ∈ row` maps `mask` along `w` and
`decBoolList w.length mc` to `states[j]`. -/
def checkEdgesByPrefix (K : Nat) (states : Array Nat) : List Bool → Nat → List (Nat × Nat) → Bool
  | [], mask, row => row.all (fun (_, j) => j < states.size && mask == states.getD j 0)
  | c :: cs, mask, row =>
    let row0 := row.filterMap (fun (mc, j) => if mc % 2 == 0 then some (mc / 2, j) else none)
    let row1 := row.filterMap (fun (mc, j) => if mc % 2 == 1 then some (mc / 2, j) else none)
    (row0.isEmpty || checkEdgesByPrefix K states cs (stepMask K mask c false) row0) &&
    (row1.isEmpty || checkEdgesByPrefix K states cs (stepMask K mask c true) row1)

/-- Follow `reachCodes` from `fullMask K` along repeated copies of `w`. -/
def runReachCodes (K : Nat) (w : List Bool) : Nat → List Nat → Nat
  | mask, [] => mask
  | mask, mc :: rest => runReachCodes K w (runMask K mask w (decBoolList w.length mc)) rest

/-- Boolean verifier for `PeriodicBarrierCert`. -/
def checkCert (cert : PeriodicBarrierCert) : Bool :=
  let n := cert.states.size
  let wLen := cert.w.length
  let bound := 1 <<< wLen
  0 < wLen &&
  0 < cert.pLo &&
  0 < cert.qLo &&
  cert.edges.size == n &&
  cert.v.length == n &&
  cert.initIdx < n &&
  cert.v.all (· > 0) &&
  (List.range n).all (fun i => cert.states.getD i 0 != 0) &&
  runReachCodes cert.K cert.w (fullMask cert.K) cert.reachCodes == cert.states.getD cert.initIdx 0 &&
  (List.range n).all fun i =>
    let row := cert.edges.getD i []
    let vi := cert.v.getD i 0
    let sum := row.foldl (fun acc (_, j) => acc + cert.v.getD j 0) 0
    strictlyIncreasingLt bound row &&
    checkEdgesByPrefix cert.K cert.states cert.w (cert.states.getD i 0) row &&
    cert.pLo * vi <= cert.qLo * sum

/-- Maximum entry of the positive sub-eigenvector `cert.v` (at least `1`). -/
def certVMax (cert : PeriodicBarrierCert) : Nat :=
  cert.v.foldl Nat.max 1

/-- Enumerate certified `n`-block observation paths starting from SCC index `i`. -/
def certPaths (cert : PeriodicBarrierCert) : Nat → Nat → List (List Bool)
  | 0, _ => [[]]
  | n + 1, i =>
    (cert.edges.getD i []).flatMap fun (mc, j) =>
      (certPaths cert n j).map (decBoolList cert.w.length mc ++ ·)

private theorem strictlyIncreasingLt_tail {bound a j : Nat} {rest : List (Nat × Nat)}
    (h : strictlyIncreasingLt bound ((a, j) :: rest) = true) :
    strictlyIncreasingLt bound rest = true := by
  cases rest with
  | nil => rfl
  | cons q qs =>
    unfold strictlyIncreasingLt at h
    simp only [Bool.and_eq_true] at h
    exact h.2.2

private theorem strictlyIncreasingLt_mem_lt {bound : Nat} :
    ∀ {row : List (Nat × Nat)}, strictlyIncreasingLt bound row = true →
      ∀ p ∈ row, p.1 < bound
  | [], _, _, hp => by simp at hp
  | (a, j) :: rest, h, p, hp => by
    have htail := strictlyIncreasingLt_tail h
    unfold strictlyIncreasingLt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact h.1
    · exact strictlyIncreasingLt_mem_lt htail p hmem

private theorem strictlyIncreasingLt_gt_head {bound a : Nat} :
    ∀ {rest : List (Nat × Nat)} {j : Nat},
      strictlyIncreasingLt bound ((a, j) :: rest) = true →
      ∀ p ∈ rest, a < p.1
  | [], _, _, _, hp => by simp at hp
  | (b, j') :: qs, j, h, p, hp => by
    have htail := strictlyIncreasingLt_tail h
    unfold strictlyIncreasingLt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact h.2.1
    · exact Nat.lt_trans h.2.1 (strictlyIncreasingLt_gt_head htail p hmem)

private theorem strictlyIncreasingLt_nodup_fst {bound : Nat} :
    ∀ {row : List (Nat × Nat)}, strictlyIncreasingLt bound row = true →
      (row.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (a, j) :: rest, h => by
    have hgt := strictlyIncreasingLt_gt_head h
    have htail := strictlyIncreasingLt_tail h
    refine List.nodup_cons.mpr ⟨?_, strictlyIncreasingLt_nodup_fst htail⟩
    intro hmem
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
    have := hgt p hp
    omega

private theorem checkEdgesByPrefix_sound (K : Nat) (states : Array Nat) :
    ∀ (w : List Bool) (mask : Nat) (row : List (Nat × Nat)),
      checkEdgesByPrefix K states w mask row = true →
      ∀ mc j, (mc, j) ∈ row →
        j < states.size ∧ runMask K mask w (decBoolList w.length mc) = states.getD j 0
  | [], mask, row, h, mc, j, hmem => by
    simp only [checkEdgesByPrefix, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    simpa [decBoolList, runMask] using h (mc, j) hmem
  | c :: cs, mask, row, h, mc, j, hmem => by
    simp only [checkEdgesByPrefix, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [List.length_cons, decBoolList, runMask]
    have hmodlt : mc % 2 < 2 := Nat.mod_lt mc (by decide)
    by_cases hmod : mc % 2 = 0
    · have hbit : (mc % 2 == 1) = false := beq_false_of_ne (by omega)
      rw [hbit]
      let row0 := row.filterMap (fun (mc, j) => if mc % 2 == 0 then some (mc / 2, j) else none)
      have hmem0 : (mc / 2, j) ∈ row0 :=
        List.mem_filterMap.mpr ⟨(mc, j), hmem, by simp [hmod]⟩
      have hne0 : row0.isEmpty = false := by
        cases hrow : row0 with
        | nil => rw [hrow] at hmem0; simp at hmem0
        | cons _ _ => rfl
      have hchk0 : checkEdgesByPrefix K states cs (stepMask K mask c false) row0 = true := by
        rcases h.1 with hemp | hok
        · rw [hne0] at hemp; cases hemp
        · exact hok
      exact checkEdgesByPrefix_sound K states cs (stepMask K mask c false) row0 hchk0 (mc / 2) j hmem0
    · have hmod1 : mc % 2 = 1 := by omega
      have hbit : (mc % 2 == 1) = true := by simp [hmod1]
      rw [hbit]
      let row1 := row.filterMap (fun (mc, j) => if mc % 2 == 1 then some (mc / 2, j) else none)
      have hmem1 : (mc / 2, j) ∈ row1 :=
        List.mem_filterMap.mpr ⟨(mc, j), hmem, by simp [hmod1]⟩
      have hne1 : row1.isEmpty = false := by
        cases hrow : row1 with
        | nil => rw [hrow] at hmem1; simp at hmem1
        | cons _ _ => rfl
      have hchk1 : checkEdgesByPrefix K states cs (stepMask K mask c true) row1 = true := by
        rcases h.2 with hemp | hok
        · rw [hne1] at hemp; cases hemp
        · exact hok
      exact checkEdgesByPrefix_sound K states cs (stepMask K mask c true) row1 hchk1 (mc / 2) j hmem1

private theorem runReachCodes_eq_runMask (K : Nat) (w : List Bool) :
    ∀ (mask : Nat) (codes : List Nat),
      runReachCodes K w mask codes =
        runMask K mask (repeatWord w codes.length) (codes.flatMap (decBoolList w.length))
  | mask, [] => rfl
  | mask, mc :: rest => by
    simp only [runReachCodes, List.length_cons, List.flatMap_cons,
      show rest.length + 1 = 1 + rest.length by omega, repeatWord_add, repeatWord, List.append_nil]
    rw [runMask_append K mask w (repeatWord w rest.length) (decBoolList w.length mc)
      (rest.flatMap (decBoolList w.length)) (decBoolList_length w.length mc).symm]
    exact runReachCodes_eq_runMask K w (runMask K mask w (decBoolList w.length mc)) rest

private theorem flatMap_decBoolList_length (L : Nat) (codes : List Nat) :
    (codes.flatMap (decBoolList L)).length = codes.length * L := by
  induction codes with
  | nil => simp
  | cons mc rest ih =>
    simp [List.flatMap_cons, decBoolList_length, ih, Nat.succ_mul, Nat.add_comm]

private theorem foldl_max_ge_init (l : List Nat) (acc : Nat) : acc ≤ l.foldl Nat.max acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left acc x) (ih (Nat.max acc x))

private theorem foldl_max_ge_mem (l : List Nat) (acc x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl Nat.max acc := by
  induction l generalizing acc with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right acc x) (foldl_max_ge_init ys (Nat.max acc x))
    · exact ih (Nat.max acc y) hmem

private theorem certVMax_pos (cert : PeriodicBarrierCert) : 0 < certVMax cert :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_one) (foldl_max_ge_init cert.v 1)

private theorem getD_le_certVMax (cert : PeriodicBarrierCert) (i : Nat) (hi : i < cert.v.length) :
    cert.v.getD i 0 ≤ certVMax cert := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact foldl_max_ge_mem cert.v 1 cert.v[i] (List.getElem_mem hi)

private theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (acc : Nat) :
    l.foldl (fun a x => a + f x) acc = acc + l.foldl (fun a x => a + f x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + f x), ih (f x), Nat.add_assoc]

private theorem nodup_append_of_disjoint {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp h₁
    refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact ha h
    · exact hdisj a (List.mem_cons_self ..) h

private theorem nodup_map_append_prefix (p : List Bool) {l : List (List Bool)} (hl : l.Nodup) :
    (l.map (p ++ ·)).Nodup := by
  apply Rule30Jen.nodup_map_of_inj _ hl
  intro a _ b _ h
  exact (List.append_right_inj p).mp h

private theorem nodup_flatMap_edges (L : Nat) (f : Nat → List (List Bool)) :
    ∀ (row : List (Nat × Nat)),
      strictlyIncreasingLt (1 <<< L) row = true →
      (∀ p ∈ row, (f p.2).Nodup) →
      (row.flatMap fun (mc, j) => (f j).map (decBoolList L mc ++ ·)).Nodup
  | [], _, _ => List.nodup_nil
  | (mc, j) :: rest, hinc, hnd => by
    simp only [List.flatMap_cons]
    have htail_inc : strictlyIncreasingLt (1 <<< L) rest = true := strictlyIncreasingLt_tail hinc
    have h1 : ((f j).map (decBoolList L mc ++ ·)).Nodup :=
      nodup_map_append_prefix _ (hnd (mc, j) (List.mem_cons_self ..))
    have h2 : (rest.flatMap fun (mc', j') => (f j').map (decBoolList L mc' ++ ·)).Nodup :=
      nodup_flatMap_edges L f rest htail_inc (fun p hp => hnd p (List.mem_cons_of_mem _ hp))
    refine nodup_append_of_disjoint h1 h2 ?_
    intro x hx1 hx2
    obtain ⟨s₁, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨⟨mc', j'⟩, hmem', hx2'⟩ := List.mem_flatMap.mp hx2
    obtain ⟨s₂, _, heq⟩ := List.mem_map.mp hx2'
    have hpre := (List.append_inj heq.symm (by simp [decBoolList_length])).1
    have hlt1 : mc < 2 ^ L := by
      have := strictlyIncreasingLt_mem_lt hinc (mc, j) (List.mem_cons_self ..)
      simpa [Nat.shiftLeft_eq] using this
    have hlt2 : mc' < 2 ^ L := by
      have := strictlyIncreasingLt_mem_lt hinc (mc', j') (List.mem_cons_of_mem _ hmem')
      simpa [Nat.shiftLeft_eq] using this
    have hmceq : mc = mc' := decBoolList_inj L mc mc' hlt1 hlt2 hpre
    have hgt : mc < mc' := strictlyIncreasingLt_gt_head hinc (mc', j') hmem'
    omega

private structure CertFacts (cert : PeriodicBarrierCert) where
  hwPos : 0 < cert.w.length
  hpPos : 0 < cert.pLo
  hqPos : 0 < cert.qLo
  hEdgesSize : cert.edges.size = cert.states.size
  hVLen : cert.v.length = cert.states.size
  hInitLt : cert.initIdx < cert.states.size
  hVPos : ∀ i, i < cert.states.size → 0 < cert.v.getD i 0
  hStateNeZero : ∀ i, i < cert.states.size → cert.states.getD i 0 ≠ 0
  hReach : runReachCodes cert.K cert.w (fullMask cert.K) cert.reachCodes = cert.states.getD cert.initIdx 0
  hInc : ∀ i, i < cert.states.size → strictlyIncreasingLt (1 <<< cert.w.length) (cert.edges.getD i []) = true
  hEdgeSound : ∀ i, i < cert.states.size → ∀ mc j, (mc, j) ∈ cert.edges.getD i [] →
    j < cert.states.size ∧ runMask cert.K (cert.states.getD i 0) cert.w (decBoolList cert.w.length mc) = cert.states.getD j 0
  hSubEig : ∀ i, i < cert.states.size →
    cert.pLo * cert.v.getD i 0 ≤
      cert.qLo * (cert.edges.getD i []).foldl (fun acc (_, j) => acc + cert.v.getD j 0) 0

private theorem certFacts_of_checkCert {cert : PeriodicBarrierCert} (h : checkCert cert = true) :
    CertFacts cert := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwPos, hpPos⟩, hqPos⟩, hEdgesSize⟩, hVLen⟩, hInitLt⟩, hVAll⟩, hStatesAll⟩, hReach⟩, hRowsAll⟩ := h
  refine ⟨hwPos, hpPos, hqPos, hEdgesSize, hVLen, hInitLt, ?_, ?_, hReach, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < cert.v.length := hVLen ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact hVAll cert.v[i] (List.getElem_mem hi')
  · intro i hi
    exact hStatesAll i (List.mem_range.mpr hi)
  · intro i hi
    exact (hRowsAll i (List.mem_range.mpr hi)).1.1
  · intro i hi mc j hmem
    exact checkEdgesByPrefix_sound cert.K cert.states cert.w (cert.states.getD i 0)
      (cert.edges.getD i []) (hRowsAll i (List.mem_range.mpr hi)).1.2 mc j hmem
  · intro i hi
    exact (hRowsAll i (List.mem_range.mpr hi)).2

private theorem certPaths_spec {cert : PeriodicBarrierCert} (hf : CertFacts cert) :
    ∀ n i, i < cert.states.size →
      (certPaths cert n i).Nodup ∧
      (∀ m ∈ certPaths cert n i,
        m.length = n * cert.w.length ∧
        runMask cert.K (cert.states.getD i 0) (repeatWord cert.w n) m ≠ 0) ∧
      cert.v.getD i 0 * cert.pLo ^ n ≤ (certPaths cert n i).length * (certVMax cert * cert.qLo ^ n)
  | 0, i, hi => by
    refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_, ?_⟩
    · intro m hm
      rw [List.mem_singleton.mp hm]
      exact ⟨by simp, hf.hStateNeZero i hi⟩
    · simp only [certPaths, List.length_singleton, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      exact getD_le_certVMax cert i (hf.hVLen ▸ hi)
  | n + 1, i, hi => by
    have hrow_nd : (certPaths cert (n + 1) i).Nodup := by
      simp only [certPaths]
      exact nodup_flatMap_edges cert.w.length (certPaths cert n) (cert.edges.getD i [])
        (hf.hInc i hi) (fun p hp => (certPaths_spec hf n p.2 (hf.hEdgeSound i hi p.1 p.2 hp).1).1)
    have hrow_mem : ∀ m ∈ certPaths cert (n + 1) i,
        m.length = (n + 1) * cert.w.length ∧
        runMask cert.K (cert.states.getD i 0) (repeatWord cert.w (n + 1)) m ≠ 0 := by
      intro m hm
      simp only [certPaths] at hm
      obtain ⟨⟨mc, j⟩, hedge, hm'⟩ := List.mem_flatMap.mp hm
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hm'
      have ⟨hj, hstep⟩ := hf.hEdgeSound i hi mc j hedge
      have ⟨htlen, htnz⟩ := (certPaths_spec hf n j hj).2.1 tail htail
      refine ⟨?_, ?_⟩
      · simp [decBoolList_length, htlen, Nat.succ_mul, Nat.add_comm]
      · simp only [repeatWord]
        rw [runMask_append cert.K (cert.states.getD i 0) cert.w (repeatWord cert.w n)
          (decBoolList cert.w.length mc) tail (decBoolList_length cert.w.length mc).symm, hstep]
        exact htnz
    have hrow_card : ∀ (row : List (Nat × Nat)),
        (∀ p ∈ row, p.2 < cert.states.size) →
        row.foldl (fun acc (_, j) => acc + cert.v.getD j 0) 0 * cert.pLo ^ n ≤
          (row.flatMap fun (mc, j) => (certPaths cert n j).map (decBoolList cert.w.length mc ++ ·)).length *
            (certVMax cert * cert.qLo ^ n) := by
      intro row
      induction row with
      | nil => intro _; simp
      | cons p rest ih =>
        intro hp
        rcases p with ⟨mc, j⟩
        simp only [List.foldl_cons, Nat.zero_add, List.flatMap_cons, List.length_append, List.length_map]
        rw [foldl_add_shift (fun (_, j') => cert.v.getD j' 0) rest (cert.v.getD j 0),
          Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add
          (certPaths_spec hf n j (hp (mc, j) (List.mem_cons_self ..))).2.2
          (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
    have hsum := hrow_card (cert.edges.getD i []) (fun p hp => (hf.hEdgeSound i hi p.1 p.2 hp).1)
    have hsub := hf.hSubEig i hi
    have hcard : cert.v.getD i 0 * cert.pLo ^ (n + 1) ≤
        (certPaths cert (n + 1) i).length * (certVMax cert * cert.qLo ^ (n + 1)) := by
      calc
        cert.v.getD i 0 * cert.pLo ^ (n + 1)
          = (cert.pLo * cert.v.getD i 0) * cert.pLo ^ n := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (cert.qLo * (cert.edges.getD i []).foldl (fun acc (_, j) => acc + cert.v.getD j 0) 0) * cert.pLo ^ n :=
            Nat.mul_le_mul_right _ hsub
        _ = cert.qLo * ((cert.edges.getD i []).foldl (fun acc (_, j) => acc + cert.v.getD j 0) 0 * cert.pLo ^ n) :=
            Nat.mul_assoc ..
        _ ≤ cert.qLo * ((certPaths cert (n + 1) i).length * (certVMax cert * cert.qLo ^ n)) :=
            Nat.mul_le_mul_left _ hsum
        _ = (certPaths cert (n + 1) i).length * (certVMax cert * cert.qLo ^ (n + 1)) := by
            rw [Nat.pow_succ]; ac_rfl
    exact ⟨hrow_nd, hrow_mem, hcard⟩

/-- Exponential periodic sub-eigenvector lower bound on width-`K` strip observations: any passing
`PeriodicBarrierCert` yields, for every `n : Nat`, a duplicate-free list `obsWords` of admitted
observations on `repeatWord cert.w (r₀ + n)` (and for every future `lookahead`) with cardinality
growing at least at rate `(cert.pLo / cert.qLo) ^ n`. -/
theorem periodic_subeigenvector_obs_lower_bound (cert : PeriodicBarrierCert)
    (hcert : checkCert cert = true) (n : Nat) :
    ∃ obsWords : List (List Bool),
      obsWords.Nodup ∧
      (∀ m ∈ obsWords,
        m.length = (repeatWord cert.w (cert.reachCodes.length + n)).length ∧
        EasternStripObs cert.K (repeatWord cert.w (cert.reachCodes.length + n)) m ∧
        ∀ lookahead : List Bool,
          EasternStripObsLookahead cert.K (repeatWord cert.w (cert.reachCodes.length + n) ++ lookahead) m) ∧
      cert.v.getD cert.initIdx 0 * cert.pLo ^ n ≤
        obsWords.length * (certVMax cert * cert.qLo ^ n) := by
  have hf := certFacts_of_checkCert hcert
  have ⟨hnd, hmem, hcard⟩ := certPaths_spec hf n cert.initIdx hf.hInitLt
  let r₀ := cert.reachCodes.length
  let reachObs := cert.reachCodes.flatMap (decBoolList cert.w.length)
  have hreach_len : reachObs.length = r₀ * cert.w.length := flatMap_decBoolList_length cert.w.length cert.reachCodes
  have hreach_mask : runMask cert.K (fullMask cert.K) (repeatWord cert.w r₀) reachObs =
      cert.states.getD cert.initIdx 0 := by
    rw [← runReachCodes_eq_runMask, hf.hReach]
  let obsWords := (certPaths cert n cert.initIdx).map (reachObs ++ ·)
  refine ⟨obsWords, nodup_map_append_prefix reachObs hnd, ?_, by simpa [obsWords] using hcard⟩
  intro m hm
  obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hm
  have ⟨htlen, htnz⟩ := hmem tail htail
  have hmlen : (reachObs ++ tail).length = (repeatWord cert.w (r₀ + n)).length := by
    simp [repeatWord_length, hreach_len, htlen, Nat.add_mul]
  have hobs : EasternStripObs cert.K (repeatWord cert.w (r₀ + n)) (reachObs ++ tail) := by
    rw [easternStripObs_iff_runMask_ne_zero cert.K _ _ hmlen, repeatWord_add]
    rw [runMask_append cert.K (fullMask cert.K) (repeatWord cert.w r₀) (repeatWord cert.w n)
      reachObs tail (by rw [repeatWord_length, hreach_len]), hreach_mask]
    exact htnz
  refine ⟨hmlen, hobs, fun lookahead => ?_⟩
  exact (easternStripObs_lookahead_invariant cert.K _ lookahead _ hmlen).mpr hobs

private theorem exp_gap_bar (u v K : Nat) (hu : 0 < u) (huv : u < v) :
    ∃ n, K * u ^ n < v ^ n := by
  have hlin (s : Nat) : (s + u) * u ^ s ≤ u * v ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep : (s + 1 + u) * u ≤ (u + 1) * (s + u) := calc
        (s + 1 + u) * u = (s + u) * u + u := by
          rw [show s + 1 + u = (s + u) + 1 by omega, Nat.add_mul, Nat.one_mul]
        _ ≤ (s + u) * u + (s + u) := Nat.add_le_add_left (by omega) _
        _ = (u + 1) * (s + u) := by rw [Nat.add_mul u 1 (s + u), Nat.one_mul, Nat.mul_comm u (s + u)]
      calc
        (s + 1 + u) * u ^ (s + 1) = ((s + 1 + u) * u) * u ^ s := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((u + 1) * (s + u)) * u ^ s := Nat.mul_le_mul_right _ hstep
        _ = (u + 1) * ((s + u) * u ^ s) := Nat.mul_assoc ..
        _ ≤ v * (u * v ^ s) := Nat.mul_le_mul (by omega) ih
        _ = u * v ^ (s + 1) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨u * K + 1, ?_⟩
  apply Nat.lt_of_not_ge
  intro hlow
  have hcmp := Nat.le_trans (hlin (u * K + 1)) (Nat.mul_le_mul_left u hlow)
  rw [← Nat.mul_assoc] at hcmp
  exact Nat.not_lt_of_ge hcmp (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hu))

/-- General impossibility of `StripChannelBound` below a certified periodic sub-eigenvector rate:
if `p ^ |w| * cert.qLo < cert.pLo * q ^ |w|`, then `¬ StripChannelBound cert.K M C p q` for every
lookahead `M` and constant `C`. -/
theorem no_stripChannelBound_of_periodic_barrier (cert : PeriodicBarrierCert)
    (hcert : checkCert cert = true) {M C p q : Nat} (hq : 0 < q)
    (hrate : p ^ cert.w.length * cert.qLo < cert.pLo * q ^ cert.w.length) :
    ¬ StripChannelBound cert.K M C p q := by
  intro hbound
  have hf := certFacts_of_checkCert hcert
  have hbound0 := (stripChannelBound_iff_zero_lookahead cert.K M C p q).mp hbound
  let L := cert.w.length
  let r₀ := cert.reachCodes.length
  let v₀ := cert.v.getD cert.initIdx 0
  have hv₀ : 0 < v₀ := hf.hVPos cert.initIdx hf.hInitLt
  have hstep_ineq : ∀ n, v₀ * q ^ (r₀ * L) * (cert.pLo * q ^ L) ^ n ≤
      (C * certVMax cert * p ^ (r₀ * L)) * (p ^ L * cert.qLo) ^ n := by
    intro n
    obtain ⟨obsWords, hnd, hmem, hcard⟩ := periodic_subeigenvector_obs_lower_bound cert hcert n
    let c := repeatWord cert.w (r₀ + n)
    have hclen : c.length = r₀ * L + n * L := by
      dsimp [c, L]; rw [repeatWord_length, Nat.add_mul]
    obtain ⟨cands, hcands_len, hcands_mem⟩ := hbound0 c [] rfl
    have hsub : ∀ m ∈ obsWords, m ∈ cands := fun m hm => by
      have ⟨hmlen, _, hlook⟩ := hmem m hm
      exact hcands_mem m hmlen (hlook [])
    have hobs_le : obsWords.length ≤ cands.length := Rule30Jen.length_le_of_subset hnd hsub
    have hqsplit : q ^ c.length = q ^ (r₀ * L) * (q ^ L) ^ n := by
      rw [hclen, Nat.pow_add, Nat.mul_comm n L, Nat.pow_mul q L n]
    have hpsplit : p ^ c.length = p ^ (r₀ * L) * (p ^ L) ^ n := by
      rw [hclen, Nat.pow_add, Nat.mul_comm n L, Nat.pow_mul p L n]
    calc
      v₀ * q ^ (r₀ * L) * (cert.pLo * q ^ L) ^ n
        = (v₀ * cert.pLo ^ n) * q ^ c.length := by rw [hqsplit, Nat.mul_pow]; ac_rfl
      _ ≤ (obsWords.length * (certVMax cert * cert.qLo ^ n)) * q ^ c.length :=
          Nat.mul_le_mul_right _ hcard
      _ = (obsWords.length * q ^ c.length) * (certVMax cert * cert.qLo ^ n) := by ac_rfl
      _ ≤ (cands.length * q ^ c.length) * (certVMax cert * cert.qLo ^ n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hobs_le)
      _ ≤ (C * p ^ c.length) * (certVMax cert * cert.qLo ^ n) :=
          Nat.mul_le_mul_right _ hcands_len
      _ = (C * certVMax cert * p ^ (r₀ * L)) * (p ^ L * cert.qLo) ^ n := by
          rw [hpsplit, Nat.mul_pow]; ac_rfl
  by_cases hp0 : p = 0
  · subst hp0
    have h1 := hstep_ineq 1
    have hpow0 : (0 : Nat) ^ L = 0 := Nat.zero_pow hf.hwPos
    rw [hpow0, Nat.zero_mul, Nat.pow_one, Nat.mul_zero] at h1
    have hpos : 0 < v₀ * q ^ (r₀ * L) * (cert.pLo * q ^ L) :=
      Nat.mul_pos (Nat.mul_pos hv₀ (Nat.pow_pos hq))
        (Nat.mul_pos hf.hpPos (Nat.pow_pos hq))
    exact Nat.not_lt_of_ge h1 hpos
  · have hu : 0 < p ^ L * cert.qLo := Nat.mul_pos (Nat.pow_pos (by omega : 0 < p)) hf.hqPos
    obtain ⟨n, hn⟩ := exp_gap_bar (p ^ L * cert.qLo) (cert.pLo * q ^ L)
      (C * certVMax cert * p ^ (r₀ * L)) hu hrate
    have hge1 : 1 ≤ v₀ * q ^ (r₀ * L) := Nat.mul_pos hv₀ (Nat.pow_pos hq)
    have hlt : (C * certVMax cert * p ^ (r₀ * L)) * (p ^ L * cert.qLo) ^ n <
        v₀ * q ^ (r₀ * L) * (cert.pLo * q ^ L) ^ n :=
      Nat.lt_of_lt_of_le hn (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ hge1)
    exact Nat.not_lt_of_ge (hstep_ineq n) hlt

/-- Pair-density barrier theorem: if a certified periodic block `w` at width `K` satisfies
`4 ^ (a * |w|) * qLo ^ b < pLo ^ b`, then no strip observer of width `K' ≤ K` at any lookahead `M`
and constant `C` can reach any rate `(p, q)` usable with `PairDensity a b` (`p ^ b ≤ 4 ^ a * q ^ b`). -/
theorem no_stripChannelBound_for_pairDensity_of_barrier (cert : PeriodicBarrierCert)
    (hcert : checkCert cert = true) {a b : Nat}
    (hgap : 4 ^ (a * cert.w.length) * cert.qLo ^ b < cert.pLo ^ b)
    {K' M C p q : Nat} (hKK : K' ≤ cert.K) (hq : 0 < q) (hpq : p ^ b ≤ 4 ^ a * q ^ b) :
    ¬ StripChannelBound K' M C p q := by
  intro hbound
  have hK := stripChannelBound_mono hKK hbound
  have hpow : (p ^ cert.w.length * cert.qLo) ^ b < (cert.pLo * q ^ cert.w.length) ^ b := by
    calc
      (p ^ cert.w.length * cert.qLo) ^ b
        = (p ^ b) ^ cert.w.length * cert.qLo ^ b := by rw [Nat.mul_pow, Nat.pow_right_comm]
      _ ≤ (4 ^ a * q ^ b) ^ cert.w.length * cert.qLo ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpq _)
      _ = (4 ^ (a * cert.w.length) * cert.qLo ^ b) * (q ^ cert.w.length) ^ b := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_right_comm q b cert.w.length]; ac_rfl
      _ < cert.pLo ^ b * (q ^ cert.w.length) ^ b :=
          Nat.mul_lt_mul_of_pos_right hgap (Nat.pow_pos (Nat.pow_pos hq))
      _ = (cert.pLo * q ^ cert.w.length) ^ b := (Nat.mul_pow ..).symm
  have hrate : p ^ cert.w.length * cert.qLo < cert.pLo * q ^ cert.w.length :=
    Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge b) hpow
  exact no_stripChannelBound_of_periodic_barrier cert hcert hq hrate hK

/-! ### Section 3: Kernel-Checked Width-9 Strip-Bound Barrier -/

/-- Width-9 periodic barrier certificate on `w = 000000010101` (`28` SCC states, `pLo / qLo = 16 / 3`). -/
def certK9 : PeriodicBarrierCert where
  K := 9
  w := [false, false, false, false, false, false, false, true, false, true, false, true]
  states := #[
    0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000,
    0x40000000000000004000000000000000400000004000000040000000000000000000000000000000400000000000000040000000400000004000,
    0x40000000000000004000400000000000400000000000000040000000000040000000000000000000400040000000000040000000000000004000,
    0x1000000010000000100000000000000000000000100000001000000010000000100000001000000000000000100000000000000010000000100000001,
    0x1000000010000000100010100000001000000000100000000000101010000000100000101000000000001000100000100000000010000000000010101,
    0x1000000010000000100010100000001000000000100000001000101010000000100000101000000000001000100000100000000010000000100010101,
    0x1000000010000010100000100000000000000010100000101000001010000010100000001000000000000010100000000000001010000010100000001,
    0x1010000010000000101000000000000000000000100000001010000010000000101000001000000000000000100000000000000010000000101000001,
    0x1010000010000010101000100000000000000010100000101010001010000010101000001000000000000010100000000000001010000010101000001,
    0x1010000010100010100000100000001000000000101000001010001010000000101000101010001000000010100000100000000010100000101000101,
    0x80028020000002008002000080000000000200208000020080020000800000008000802000000200800200008000800000020020800002008002000000,
    0x81038000010002018103010100000001000200010100020101030101010000010101800101000200800201010100800100020001010002010103010101,
    0x181038020010002018103010180000001000200218100020181030001810000018101802001000201800201018100800100020021810002018103000101,
    0x10001000001000000000000000000000100010000010000000001000000000001000000000100000000010000000000010001000001000000000100000000,
    0x10001100000000010000010000000000100010000000000100001000000000001000000000000001000011000000000010001000000000000000100000000,
    0x10001100001000010000010000010000100110000010000100001000000100001000000000110001000011000000000010011000001000000000100000010,
    0x40000000400000104000400010100000401000004000001040004000101000004000000040100010000040001000000040100000400000104000000010100,
    0x40001000400050004000100010000000000000004000500040000000100010004000100040001000000000001000100000000000400050004000000010001,
    0x800180000000000002010000000100008001820000000000020080000001000080000000000000000201800000010000000182000000000002008000000000,
    0x1000001010000010100000101010000010001000000000100000000010000010100000101000001010000000001000101000100000000010000000001010001,
    0x1000100010000000000010001000000010001000000000000000000010000000100000001000000000001000000000001000100000000000000000001000000,
    0x1000101010000010100010101010000010001000000000100000000010000010100000101000001010001000001000101000100000000010000000001010001,
    0x1000101010000010100010101010100010001000000010100000100010001010100010101000001010001000001010101000100000001010000010001010001,
    0x1000101010000010100010101010100010001000000010100000101010001010100010101000001010001000001010101000100000001010000010101010001,
    0x1000101010000010100010101010100010001000000010100000101010001010100010101000001010001000001010101000100000001010000010101010101,
    0x1000181038000010100018103010100010001000200010101000101030101010100010101800101010001800201010101800100020001010100010103010101,
    0x1000181038020010102018103010180010001000200218101020181030101810100018101802101010201800201018101800100020021810102018103010101,
    0x1040480010404041000200402040404010400801004000014002004020404801104040001040400000000040204000401040080100400001400200002040480
  ]
  initIdx := 1
  reachCodes := [3712]
  edges := #[
    [(2814, 3)],
    [(2814, 6)],
    [(2814, 6)],
    [(2688, 18), (2752, 17), (2784, 7), (2944, 27), (3712, 1), (3808, 15)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 21), (2944, 27), (3712, 1), (3808, 13), (3832, 2)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 21), (2944, 27), (3712, 1), (3808, 15), (3832, 2)],
    [(2688, 18), (2752, 17), (2784, 7), (2808, 21), (2944, 27), (3712, 1), (3808, 15), (3832, 0)],
    [(2688, 18), (2752, 17), (2784, 7), (2808, 22), (2944, 27), (3712, 1), (3808, 15)],
    [(2688, 18), (2752, 17), (2784, 7), (2808, 22), (2944, 27), (3712, 1), (3808, 15), (3832, 0)],
    [(2688, 18), (2752, 17), (2784, 7), (2808, 23), (2944, 27), (3712, 1), (3808, 15), (3832, 2)],
    [(2815, 26)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 22), (2815, 25), (2944, 27), (3712, 1), (3808, 15), (3832, 2)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 4), (2808, 22), (2815, 26), (2944, 27), (3712, 1), (3808, 15), (3832, 0)],
    [(2784, 7), (2800, 10), (2808, 20), (3808, 15), (3832, 2)],
    [(2784, 7), (2800, 10), (2812, 9), (3808, 15)],
    [(2784, 7), (2800, 10), (2808, 20), (2812, 9), (3808, 15), (3832, 2)],
    [(2800, 5), (2808, 23), (2814, 23), (3832, 2)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2814, 8), (2944, 27), (3712, 1), (3808, 13), (3838, 14)],
    [(2808, 19), (2815, 12)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 23), (2944, 27), (3712, 1), (3808, 13)],
    [(2808, 23)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 23), (2944, 27), (3712, 1), (3808, 13)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 23), (2944, 27), (3712, 1), (3808, 13), (3832, 0)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 23), (2944, 27), (3712, 1), (3808, 15), (3832, 0)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 23), (2944, 27), (3712, 1), (3808, 15), (3832, 0)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 23), (2815, 25), (2944, 27), (3712, 1), (3808, 15), (3832, 2)],
    [(2688, 18), (2752, 17), (2784, 7), (2800, 5), (2808, 23), (2815, 26), (2944, 27), (3712, 1), (3808, 15), (3832, 2)],
    [(2808, 8), (2812, 16), (2814, 24), (2815, 11), (3838, 15)]
  ]
  v := [9, 12, 12, 51, 79, 82, 67, 65, 67, 68, 18, 100, 99, 26, 34, 38, 46, 81, 31, 78, 15, 78, 80, 82, 82, 100, 100, 59]
  pLo := 16
  qLo := 3

private theorem certK9_ok : checkCert certK9 = true := by decide +kernel

/-- Width-9 strip-bound barrier for `PairDensity 1 10`: no strip observer of width `K ≤ 9` at any
future lookahead `M` and constant `C` achieves a rate `p / q` with `p ^ 10 ≤ 4 * q ^ 10`. -/
theorem no_nine_cell_strip_bound_for_one_in_ten {K M C p q : Nat}
    (hK : K ≤ 9) (hq : 0 < q) (hpq : p ^ 10 ≤ 4 * q ^ 10) :
    ¬ StripChannelBound K M C p q :=
  no_stripChannelBound_for_pairDensity_of_barrier certK9 certK9_ok (a := 1) (b := 10)
    (by decide +kernel) hK hq (by simpa only [Nat.pow_one] using hpq)

/-! ### Section 4: Width-32 Strip-Bound Barrier from `Rule30EasternRealizability.Switch` -/

/-- Length-`(333 * n)` center prefix of `Rule30EasternRealizability.Switch.driver`. -/
def switchCenterWord (n : Nat) : List Bool :=
  List.ofFn (fun t : Fin (333 * n) => Rule30EasternRealizability.Switch.driver t.1)

theorem switchCenterWord_length (n : Nat) : (switchCenterWord n).length = 333 * n := by
  simp [switchCenterWord]

/-- Length-`(333 * n)` masked eastern observation generated by `Switch.row` for choice bits `bs`. -/
def switchObsWord (n : Nat) (bs : List Bool) : List Bool :=
  List.ofFn (fun t : Fin (333 * n) =>
    Rule30EasternRealizability.Switch.driver t.1 ||
      (Rule30EasternRealizability.Switch.row (fun i => bs.getD i false) t.1).testBit 0)

theorem switchObsWord_length (n : Nat) (bs : List Bool) : (switchObsWord n bs).length = 333 * n := by
  simp [switchObsWord]

private theorem switch_row_lt (bits : Nat → Bool) :
    ∀ t, Rule30EasternRealizability.Switch.row bits t < 2 ^ 32
  | 0 => by
    rw [(Rule30EasternRealizability.Switch.arbitrary_masked_stream bits).1]
    unfold Rule30EasternRealizability.Switch.startRow
    omega
  | t + 1 => by
    rw [(Rule30EasternRealizability.Switch.arbitrary_masked_stream bits).2.1 t]
    exact Rule30StripCertificates.stripStep_lt 32 _ _ _

private theorem stripEvol_eq_switch_row (n : Nat) (bits : Nat → Bool) :
    ∀ t, t < 333 * n → ∀ j, j < 32 →
      stripEvol 32
        (fun s => (switchCenterWord n).getD s false)
        (Rule30EasternRealizability.Switch.exterior bits)
        (fun k => Rule30EasternRealizability.Switch.startRow.testBit (k - 1))
        t (j + 1) =
      (Rule30EasternRealizability.Switch.row bits t).testBit j
  | 0, _, j, hj => by
    rw [(Rule30EasternRealizability.Switch.arbitrary_masked_stream bits).1]
    simp [stripEvol, show j + 1 ≤ 32 by omega]
  | t + 1, ht, j, hj => by
    have hstream := Rule30EasternRealizability.Switch.arbitrary_masked_stream bits
    have ht' : t < 333 * n := by omega
    have hcd : (switchCenterWord n).getD t false = Rule30EasternRealizability.Switch.driver t := by
      simp [switchCenterWord, List.getD_eq_getElem?_getD, ht']
    have hleft :
        stripEvol 32
          (fun s => (switchCenterWord n).getD s false)
          (Rule30EasternRealizability.Switch.exterior bits)
          (fun k => Rule30EasternRealizability.Switch.startRow.testBit (k - 1))
          t j =
        if j = 0 then Rule30EasternRealizability.Switch.driver t
        else (Rule30EasternRealizability.Switch.row bits t).testBit (j - 1) := by
      by_cases hj0 : j = 0
      · subst hj0
        cases t <;> simpa [stripEvol] using hcd
      · simp only [hj0, ↓reduceIte]
        have hih := stripEvol_eq_switch_row n bits t ht' (j - 1) (by omega)
        simpa only [show j - 1 + 1 = j by omega] using hih
    have hmid :
        stripEvol 32
          (fun s => (switchCenterWord n).getD s false)
          (Rule30EasternRealizability.Switch.exterior bits)
          (fun k => Rule30EasternRealizability.Switch.startRow.testBit (k - 1))
          t (j + 1) =
        (Rule30EasternRealizability.Switch.row bits t).testBit j :=
      stripEvol_eq_switch_row n bits t ht' j hj
    have hright :
        stripEvol 32
          (fun s => (switchCenterWord n).getD s false)
          (Rule30EasternRealizability.Switch.exterior bits)
          (fun k => Rule30EasternRealizability.Switch.startRow.testBit (k - 1))
          t (j + 2) =
        if j + 1 = 32 then Rule30EasternRealizability.Switch.exterior bits t
        else (Rule30EasternRealizability.Switch.row bits t).testBit (j + 1) := by
      by_cases hj31 : j + 1 = 32
      · simp only [hj31, ↓reduceIte, show j + 2 = 33 by omega]
        cases t <;> simp [stripEvol]
      · simp only [hj31, ↓reduceIte]
        exact stripEvol_eq_switch_row n bits t ht' (j + 1) (by omega)
    rw [hstream.2.1 t,
      Rule30StripCertificates.testBit_stripStep 32 _ _ _ (switch_row_lt bits t) j hj]
    show (if j + 1 = 0 then (switchCenterWord n).getD (t + 1) false
      else if j + 1 ≤ 32 then
        Rule30Jen.rule
          (stripEvol 32 (fun s => (switchCenterWord n).getD s false)
            (Rule30EasternRealizability.Switch.exterior bits)
            (fun k => Rule30EasternRealizability.Switch.startRow.testBit (k - 1)) t j)
          (stripEvol 32 (fun s => (switchCenterWord n).getD s false)
            (Rule30EasternRealizability.Switch.exterior bits)
            (fun k => Rule30EasternRealizability.Switch.startRow.testBit (k - 1)) t (j + 1))
          (stripEvol 32 (fun s => (switchCenterWord n).getD s false)
            (Rule30EasternRealizability.Switch.exterior bits)
            (fun k => Rule30EasternRealizability.Switch.startRow.testBit (k - 1)) t (j + 2))
      else Rule30EasternRealizability.Switch.exterior bits (t + 1)) = _
    rw [ite_eq_right (by omega : j + 1 ≠ 0), ite_eq_left (by omega : j + 1 ≤ 32),
      hleft, hmid, hright]

private theorem switchObsWord_easternStripObs_32 (n : Nat) (bs : List Bool) :
    EasternStripObs 32 (switchCenterWord n) (switchObsWord n bs) := by
  let bits : Nat → Bool := fun i => bs.getD i false
  refine ⟨by rw [switchObsWord_length, switchCenterWord_length],
    Rule30EasternRealizability.Switch.exterior bits,
    fun k => Rule30EasternRealizability.Switch.startRow.testBit (k - 1),
    fun i hi => ?_⟩
  have hi' : i < 333 * n := by simpa [switchObsWord_length] using hi
  have hcd : (switchCenterWord n).getD i false = Rule30EasternRealizability.Switch.driver i := by
    simp [switchCenterWord, List.getD_eq_getElem?_getD, hi']
  have hrow := stripEvol_eq_switch_row n bits i hi' 0 (by decide)
  rw [hcd, hrow]
  simp [switchObsWord, bits]

/-- Width-32 exponential observation lower bound from `Rule30EasternRealizability.Switch`: on the
length-`(333 * n)` center prefix `switchCenterWord n`, there are `2 ^ n` distinct admitted
observations in `EasternStripObs 32` (and `EasternStripObsLookahead 32` for every lookahead). -/
theorem two_pow_le_easternStripObs_32 (n : Nat) :
    ∃ obsWords : List (List Bool),
      obsWords.Nodup ∧
      (∀ m ∈ obsWords,
        m.length = (switchCenterWord n).length ∧
        EasternStripObs 32 (switchCenterWord n) m ∧
        ∀ lookahead : List Bool,
          EasternStripObsLookahead 32 (switchCenterWord n ++ lookahead) m) ∧
      2 ^ n ≤ obsWords.length := by
  let obsWords := (List.range (2 ^ n)).map (fun k => switchObsWord n (decBoolList n k))
  have hnd : obsWords.Nodup := by
    apply Rule30Jen.nodup_map_of_inj _ List.nodup_range
    intro k₁ hk₁ k₂ hk₂ heq
    have hlt₁ : k₁ < 2 ^ n := List.mem_range.mp hk₁
    have hlt₂ : k₂ < 2 ^ n := List.mem_range.mp hk₂
    apply decBoolList_inj n k₁ k₂ hlt₁ hlt₂
    apply List.ext_getElem (by rw [decBoolList_length, decBoolList_length])
    intro i hi₁ hi₂
    have hin : i < n := by rwa [decBoolList_length] at hi₁
    have ht : 333 * i + 127 < 333 * n := by omega
    have hget := congrArg (fun l => l.getD (333 * i + 127) false) heq
    simp only [switchObsWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ht, ↓reduceDIte,
      Option.getD_some] at hget
    rw [(Rule30EasternRealizability.Switch.arbitrary_masked_stream _).2.2 i,
      (Rule30EasternRealizability.Switch.arbitrary_masked_stream _).2.2 i] at hget
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂, Option.getD_some] using hget
  refine ⟨obsWords, hnd, ?_, by simp [obsWords]⟩
  intro m hm
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
  have hmlen : (switchObsWord n (decBoolList n k)).length = (switchCenterWord n).length := by
    rw [switchObsWord_length, switchCenterWord_length]
  have hobs : EasternStripObs 32 (switchCenterWord n) (switchObsWord n (decBoolList n k)) :=
    switchObsWord_easternStripObs_32 n (decBoolList n k)
  refine ⟨hmlen, hobs, fun lookahead => ?_⟩
  exact (easternStripObs_lookahead_invariant 32 _ lookahead _ hmlen).mpr hobs

private theorem exp_contradiction_of_bound {P C p q : Nat} (hP : 0 < P) (hq : 0 < q)
    (hrate : p ^ P < 2 * q ^ P) (hstep : ∀ n, (2 * q ^ P) ^ n ≤ C * (p ^ P) ^ n) : False := by
  by_cases hp0 : p = 0
  · subst hp0
    have h1 := hstep 1
    rw [Nat.zero_pow hP, Nat.pow_one, Nat.pow_one, Nat.mul_zero] at h1
    exact Nat.not_lt_of_ge h1 (Nat.mul_pos (by decide) (Nat.pow_pos hq))
  · obtain ⟨n, hn⟩ := exp_gap_bar (p ^ P) (2 * q ^ P) C (Nat.pow_pos (by omega : 0 < p)) hrate
    exact Nat.not_lt_of_ge (hstep n) hn

private theorem pow_rate_lt_of_pairDensity {P a b p q : Nat}
    (hab : 2 * P * a < b) (hq : 0 < q) (hpq : p ^ b ≤ 4 ^ a * q ^ b) :
    p ^ P < 2 * q ^ P := by
  have h4 : (4 ^ a) ^ P = 2 ^ (2 * P * a) := by
    calc
      (4 ^ a) ^ P = 4 ^ (a * P) := (Nat.pow_mul 4 a P).symm
      _ = (2 ^ 2) ^ (a * P) := rfl
      _ = 2 ^ (2 * (a * P)) := (Nat.pow_mul 2 2 (a * P)).symm
      _ = 2 ^ (2 * P * a) := by congr 1; ac_rfl
  have h2lt : 2 ^ (2 * P * a) < 2 ^ b := Nat.pow_lt_pow_right (by decide : 1 < 2) hab
  have hpow : (p ^ P) ^ b < (2 * q ^ P) ^ b := calc
    (p ^ P) ^ b = (p ^ b) ^ P := Nat.pow_right_comm p P b
    _ ≤ (4 ^ a * q ^ b) ^ P := Nat.pow_le_pow_left hpq P
    _ = (4 ^ a) ^ P * (q ^ b) ^ P := Nat.mul_pow (4 ^ a) (q ^ b) P
    _ = 2 ^ (2 * P * a) * (q ^ P) ^ b := by rw [h4, Nat.pow_right_comm q b P]
    _ < 2 ^ b * (q ^ P) ^ b := Nat.mul_lt_mul_of_pos_right h2lt (Nat.pow_pos (Nat.pow_pos hq))
    _ = (2 * q ^ P) ^ b := (Nat.mul_pow 2 (q ^ P) b).symm
  exact Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge b) hpow

/-- Width-32 strip-bound barrier at rate `2 ^ (1 / 333)` from `Switch.arbitrary_masked_stream`:
for every width `K ≤ 32`, finite lookahead `M`, constant `C`, and rate `(p, q)` with `0 < q` and
`p ^ 333 < 2 * q ^ 333`, `¬ StripChannelBound K M C p q`. -/
theorem no_thirtytwo_cell_strip_bound_below_two_pow_inv_333 {K M C p q : Nat}
    (hK : K ≤ 32) (hq : 0 < q) (hrate : p ^ 333 < 2 * q ^ 333) :
    ¬ StripChannelBound K M C p q := by
  intro hbound
  have h32 := (stripChannelBound_iff_zero_lookahead 32 M C p q).mp
    (stripChannelBound_mono hK hbound)
  refine exp_contradiction_of_bound (P := 333) (C := C) (p := p) (q := q) (by decide) hq hrate
    fun n => ?_
  obtain ⟨obsWords, hnd, hmem, hcard⟩ := two_pow_le_easternStripObs_32 n
  obtain ⟨cands, hcands_len, hcands_mem⟩ := h32 (switchCenterWord n) [] rfl
  have hsub : ∀ m ∈ obsWords, m ∈ cands := fun m hm => by
    have ⟨hmlen, _, hlook⟩ := hmem m hm
    exact hcands_mem m hmlen (hlook [])
  have hobs_le : obsWords.length ≤ cands.length := Rule30Jen.length_le_of_subset hnd hsub
  have hclen : (switchCenterWord n).length = 333 * n := switchCenterWord_length n
  have hmul : (2 * q ^ 333) ^ n = 2 ^ n * q ^ (333 * n) := by
    let P : Nat := 333
    change (2 * q ^ P) ^ n = 2 ^ n * q ^ (P * n)
    rw [Nat.mul_pow, Nat.pow_mul]
  calc
    (2 * q ^ 333) ^ n
      = 2 ^ n * q ^ (switchCenterWord n).length := by rw [hclen, hmul]
    _ ≤ cands.length * q ^ (switchCenterWord n).length :=
        Nat.mul_le_mul_right _ (Nat.le_trans hcard hobs_le)
    _ ≤ C * p ^ (switchCenterWord n).length := hcands_len
    _ = C * (p ^ 333) ^ n := by rw [hclen, Nat.pow_mul]

/-- Width-32 pair-density barrier from `Switch.arbitrary_masked_stream`: whenever `666 * a < b`,
no strip observer of width `K ≤ 32` at any finite lookahead `M` and constant `C` reaches any rate
`(p, q)` usable with `PairDensity a b` (`p ^ b ≤ 4 ^ a * q ^ b`). -/
theorem no_thirtytwo_cell_strip_bound_for_pairDensity {K M a b C p q : Nat}
    (hK : K ≤ 32) (hab : 666 * a < b) (hq : 0 < q) (hpq : p ^ b ≤ 4 ^ a * q ^ b) :
    ¬ StripChannelBound K M C p q :=
  no_thirtytwo_cell_strip_bound_below_two_pow_inv_333 hK hq
    (pow_rate_lt_of_pairDensity (P := 333) (a := a) (b := b) (p := p) (q := q) (by omega) hq hpq)

end Ruliology.CellularAutomata.Rule30EasternChannelBarriers
