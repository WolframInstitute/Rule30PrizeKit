module

public import Ruliology.CellularAutomata.Rule30PreimageResetLanguage
public import Ruliology.CellularAutomata.Rule30HorizontalVocabulary
public import Ruliology.CellularAutomata.Rule30FirstBitForgetting

/-!
# Sideways synchronization bounds for Rule 30

A five-state automaton covers the successor words that can retain a
disagreement between two preimages. An integer potential bounds its
word count by `243 · (17/10)^n`.

The first twenty left-edge diagonals of the singleton have explicit
period-four values from age twenty. They give a reset in every such
row. Using the physical reset from `Rule30AlternatingPreimageSync`
and `FiniteCarpet.backwards`, a repeated early edge forces a black
slab at least two generations earlier.

For the catalog's `011` inverse, a chain of resets in successive
rows transports agreement backward in time. The chain is a hypothesis.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SidewaysSynchronization

open Rule30Jen Rule30Realization
open Rule30HorizontalDiversity (row)
open Rule30HorizontalVocabulary.FiniteCarpet (Visible Solid backwards)

/-- One update of an arbitrary spatial row. -/
abbrev step30 (x : Int → Bool) : Int → Bool := evol x 1

private theorem step30_west (x : Int → Bool) (p : Int) :
    x (p - 1) = xor (step30 x p) (x p || x (p + 1)) :=
  rule_left (x (p - 1)) (x p) (x (p + 1))

/-- The catalog's physical reset in spatial coordinates increasing eastward. -/
private theorem reset_at (x : Int → Bool) (p : Int)
    (h0 : step30 x p = false) (h1 : step30 x (p - 1) = true)
    (h2 : step30 x (p - 2) = false) :
    x (p - 3) = true ∧ x (p - 4) = !(step30 x (p - 3)) := by
  have h := Rule30AlternatingPreimageSync.physical_010_reset x 0 (-p)
    (by simpa only [Rule30AlternatingPreimageSync.west, Int.neg_neg] using h0)
    (by simpa only [Rule30AlternatingPreimageSync.west,
      show -(-p + 1) = p - 1 by omega] using h1)
    (by simpa only [Rule30AlternatingPreimageSync.west,
      show -(-p + 2) = p - 2 by omega] using h2)
  simpa only [Rule30AlternatingPreimageSync.west, evol,
    show -(-p + 3) = p - 3 by omega, show -(-p + 4) = p - 4 by omega] using h

/-- Apply the reset to a shared finite window and propagate the agreeing
predecessor bits westward as long as the successor is known. -/
private theorem sync_010 (x y : Int → Bool) {q p : Int}
    (hsame : ∀ j : Int, q ≤ j → j ≤ p → step30 x j = step30 y j)
    (hq : q ≤ p - 2)
    (h0 : step30 x p = false) (h1 : step30 x (p - 1) = true)
    (h2 : step30 x (p - 2) = false) :
    ∀ j : Int, q - 1 ≤ j → j ≤ p - 3 → x j = y j := by
  have hx := reset_at x p h0 h1 h2
  have hy := reset_at y p ((hsame p (by omega) (by omega)).symm.trans h0)
    ((hsame (p - 1) (by omega) (by omega)).symm.trans h1)
    ((hsame (p - 2) hq (by omega)).symm.trans h2)
  have extend (k : Nat) (inside : q - 1 ≤ p - 3 - (k : Int)) :
      x (p - 3 - (k : Int)) = y (p - 3 - (k : Int)) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simpa using hx.1.trans hy.1.symm
      | 1 =>
        rw [show p - 3 - (1 : Nat) = p - 4 by omega, hx.2, hy.2,
          hsame (p - 3) (by omega) (by omega)]
      | k + 2 =>
        rw [show p - 3 - ((k + 2 : Nat) : Int) =
          (p - 3 - ((k + 1 : Nat) : Int)) - 1 by omega,
          step30_west x, step30_west y,
          hsame _ (by omega) (by omega), ih (k + 1) (by omega) (by omega),
          show p - 3 - ((k + 1 : Nat) : Int) + 1 = p - 3 - (k : Int) by omega,
          ih k (by omega) (by omega)]
  intro j hj1 hj2
  simpa only [show p - 3 - ((p - 3 - j).toNat : Int) = j by omega]
    using extend (p - 3 - j).toNat (by omega)

/-! ============================================================================
    Five-state cover and `17/10` counting bound
    ============================================================================ -/

/-- Five-state quotient covering non-synchronizing Rule 30 successor words,
plus `dead` (synchronized: all 4 eastern boundary pairs have collapsed to a single unique state).
Each state encodes a 4-bit subset mask of reachable pairs `(x_{i+1}, x_i) ∈ {00, 01, 10, 11}`:
- `q0` covers `{00, 01, 10, 11}` and `{00, 01, 10}`
- `q1` covers `{00, 10, 11}`, `{00, 11}`, and `{00, 10}`
- `q2` covers `{01, 10}`
- `q3` covers `{10, 11}` (collapses on the very next bit!)
- `q4` covers `{00, 01}` -/
inductive NonSyncState : Type
  | q0 | q1 | q2 | q3 | q4 | dead
  deriving DecidableEq

/-- Transition function of the 5-state non-synchronizing quotient automaton. -/
def nonSyncStep : NonSyncState → Bool → NonSyncState
  | .q0, false => .q1
  | .q0, true  => .q0
  | .q1, false => .q1
  | .q1, true  => .q2
  | .q2, false => .q3
  | .q2, true  => .q4
  | .q3, _     => .dead
  | .q4, _     => .q1
  | .dead, _   => .dead

/-- Run the non-synchronizing automaton along a successor word `w` (read east-to-west). -/
def nonSyncRun : NonSyncState → List Bool → NonSyncState
  | q, [] => q
  | q, b :: bs => nonSyncRun (nonSyncStep q b) bs

/-- Exact 4-bit pair-subset step under shared successor bit `s`:
bit `c = 2 * x_west + x_east` (`c ∈ {0,1,2,3}`), with `x_new = s xor (x_west || x_east)`. -/
def pairStep (a b s : Bool) : Bool × Bool :=
  (xor s (a || b), a)

/-- Subset membership invariant relating the 5 quotient states to pairs `(x_west, x_east)`
(where `x_west = x (p - 1)`, `x_east = x p`). -/
def PairInState (q : NonSyncState) (a b : Bool) : Prop :=
  match q with
  | .q0 => True
  | .q1 => b = false ∨ (a = true ∧ b = true)
  | .q2 => a ≠ b
  | .q3 => a = true
  | .q4 => a = false
  | .dead => False

private theorem pairStep_q0 (a b s : Bool) :
    PairInState (nonSyncStep .q0 s) (pairStep a b s).1 (pairStep a b s).2 := by
  cases a <;> cases b <;> cases s <;> simp [nonSyncStep, pairStep, PairInState]

private theorem pairStep_q1 (a b s : Bool) (h : PairInState .q1 a b) :
    PairInState (nonSyncStep .q1 s) (pairStep a b s).1 (pairStep a b s).2 := by
  cases a <;> cases b <;> cases s <;> simp [nonSyncStep, pairStep, PairInState] at h ⊢

private theorem pairStep_q2 (a b s : Bool) (h : PairInState .q2 a b) :
    PairInState (nonSyncStep .q2 s) (pairStep a b s).1 (pairStep a b s).2 := by
  cases a <;> cases b <;> cases s <;> simp [nonSyncStep, pairStep, PairInState] at h ⊢

private theorem pairStep_q4 (a b s : Bool) (h : PairInState .q4 a b) :
    PairInState (nonSyncStep .q4 s) (pairStep a b s).1 (pairStep a b s).2 := by
  cases a <;> cases b <;> cases s <;> simp [nonSyncStep, pairStep, PairInState] at h ⊢

private theorem pairStep_q3_collapses (a1 b1 a2 b2 s : Bool)
    (h1 : PairInState .q3 a1 b1) (h2 : PairInState .q3 a2 b2) :
    pairStep a1 b1 s = pairStep a2 b2 s := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases s <;>
    simp [pairStep, PairInState] at h1 h2 ⊢

/-- A word `w` read east-to-west from `p` along `s` (`w[k] = s (p - k)`). -/
def westWord (s : Int → Bool) (p : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => s p :: westWord s (p - 1) n

/--
If two Rule 30 rows `x, y` have identical successors `step30 x = step30 y` on `[p - (n - 1), p]`
and STILL disagree at `(x (p - n), x (p - n + 1)) ≠ (y (p - n), y (p - n + 1))`, then the
length-`n` successor word `westWord (step30 x) p n` is accepted by the 5-state non-synchronizing
automaton (`nonSyncRun .q0 w ≠ .dead`)! -/
theorem nonSync_subshift_sound (x y : Int → Bool) (p : Int) (n : Nat)
    (hsame : ∀ k < n, step30 x (p - (k : Int)) = step30 y (p - (k : Int)))
    (hdiff : (x (p - (n : Int)), x (p - (n : Int) + 1)) ≠
             (y (p - (n : Int)), y (p - (n : Int) + 1))) :
    nonSyncRun .q0 (westWord (step30 x) p n) ≠ .dead := by
  have gen : ∀ (m : Nat) (r : Int) (q : NonSyncState),
      q ≠ .dead →
      PairInState q (x r) (x (r + 1)) →
      PairInState q (y r) (y (r + 1)) →
      (∀ k < m, step30 x (r - (k : Int)) = step30 y (r - (k : Int))) →
      (x (r - (m : Int)), x (r - (m : Int) + 1)) ≠ (y (r - (m : Int)), y (r - (m : Int) + 1)) →
      nonSyncRun q (westWord (step30 x) r m) ≠ .dead := by
    intro m
    induction m with
    | zero => intro r q hq _ _ _ _; simpa [westWord, nonSyncRun] using hq
    | succ m ih =>
      intro r q hq hx hy hsm hdf
      simp only [westWord, nonSyncRun]
      have hs0 : step30 x r = step30 y r := by simpa using hsm 0 (by omega)
      have hxstep : (x (r - 1), x r) = pairStep (x r) (x (r + 1)) (step30 x r) := by
        simp [pairStep, step30_west x r]
      have hystep : (y (r - 1), y r) = pairStep (y r) (y (r + 1)) (step30 x r) := by
        simp [pairStep, hs0, step30_west y r]
      cases q with
      | dead => exact False.elim (hq rfl)
      | q3 =>
        have heq := pairStep_q3_collapses (x r) (x (r + 1)) (y r) (y (r + 1)) (step30 x r) hx hy
        rw [← hxstep, ← hystep] at heq
        -- Once `(x (r-1), x r) = (y (r-1), y r)`, induction along equal successors keeps them equal!
        have hagree : ∀ j ≤ m, x (r - 1 - (j : Int)) = y (r - 1 - (j : Int)) ∧
            x (r - 1 - (j : Int) + 1) = y (r - 1 - (j : Int) + 1) := by
          intro j
          induction j with
          | zero =>
            intro _; simpa using ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          | succ j ihj =>
            intro hjm
            have prev := ihj (by omega)
            have hstep := hsm (j + 1) (by omega)
            have hwx := step30_west x (r - 1 - (j : Int))
            have hwy := step30_west y (r - 1 - (j : Int))
            rw [show r - ((j + 1 : Nat) : Int) = r - 1 - (j : Int) by omega] at hstep
            refine ⟨?_, ?_⟩
            · rw [show r - 1 - ((j + 1 : Nat) : Int) = r - 1 - (j : Int) - 1 by omega,
                  hwx, hwy, hstep, prev.1, prev.2]
            · simpa only [show r - 1 - ((j + 1 : Nat) : Int) + 1 = r - 1 - (j : Int) by omega] using prev.1
        have hlast := hagree m (Nat.le_refl m)
        rw [show r - 1 - (m : Int) = r - ((m + 1 : Nat) : Int) by omega] at hlast
        exact False.elim (hdf (Prod.ext hlast.1 hlast.2))
      | q0 =>
        apply ih (r - 1) (nonSyncStep .q0 (step30 x r)) (by cases step30 x r <;> decide)
        · rw [show r - 1 + 1 = r by omega, step30_west x r]; exact pairStep_q0 ..
        · rw [show r - 1 + 1 = r by omega, step30_west y r, ← hs0]; exact pairStep_q0 ..
        · intro k hk; simpa [show r - 1 - (k : Int) = r - ((k + 1 : Nat) : Int) by omega] using hsm (k + 1) (by omega)
        · simpa [show r - 1 - (m : Int) = r - ((m + 1 : Nat) : Int) by omega] using hdf
      | q1 =>
        apply ih (r - 1) (nonSyncStep .q1 (step30 x r)) (by cases step30 x r <;> decide)
        · rw [show r - 1 + 1 = r by omega, step30_west x r]; exact pairStep_q1 _ _ _ hx
        · rw [show r - 1 + 1 = r by omega, step30_west y r, ← hs0]; exact pairStep_q1 _ _ _ hy
        · intro k hk; simpa [show r - 1 - (k : Int) = r - ((k + 1 : Nat) : Int) by omega] using hsm (k + 1) (by omega)
        · simpa [show r - 1 - (m : Int) = r - ((m + 1 : Nat) : Int) by omega] using hdf
      | q2 =>
        apply ih (r - 1) (nonSyncStep .q2 (step30 x r)) (by cases step30 x r <;> decide)
        · rw [show r - 1 + 1 = r by omega, step30_west x r]; exact pairStep_q2 _ _ _ hx
        · rw [show r - 1 + 1 = r by omega, step30_west y r, ← hs0]; exact pairStep_q2 _ _ _ hy
        · intro k hk; simpa [show r - 1 - (k : Int) = r - ((k + 1 : Nat) : Int) by omega] using hsm (k + 1) (by omega)
        · simpa [show r - 1 - (m : Int) = r - ((m + 1 : Nat) : Int) by omega] using hdf
      | q4 =>
        apply ih (r - 1) (nonSyncStep .q4 (step30 x r)) (by cases step30 x r <;> decide)
        · rw [show r - 1 + 1 = r by omega, step30_west x r]; exact pairStep_q4 _ _ _ hx
        · rw [show r - 1 + 1 = r by omega, step30_west y r, ← hs0]; exact pairStep_q4 _ _ _ hy
        · intro k hk; simpa [show r - 1 - (k : Int) = r - ((k + 1 : Nat) : Int) by omega] using hsm (k + 1) (by omega)
        · simpa [show r - 1 - (m : Int) = r - ((m + 1 : Nat) : Int) by omega] using hdf
  exact gen n p .q0 (by decide) trivial trivial hsame hdiff

/-- Exact integer super-eigenvector `(243, 170, 119, 1, 200)` proving spectral radius `≤ 17/10`. -/
def nonSyncWeight : NonSyncState → Nat
  | .q0 => 243
  | .q1 => 170
  | .q2 => 119
  | .q3 => 1
  | .q4 => 200
  | .dead => 0

private theorem nonSyncWeight_step (q : NonSyncState) :
    10 * (nonSyncWeight (nonSyncStep q false) + nonSyncWeight (nonSyncStep q true)) ≤
      17 * nonSyncWeight q := by
  cases q <;> decide

/-- Exact count of length-`n` words accepted from state `q` (`nonSyncRun q w ≠ .dead`). -/
def nonSyncCount : NonSyncState → Nat → Nat
  | .dead, _ => 0
  | _, 0 => 1
  | q, n + 1 => nonSyncCount (nonSyncStep q false) n + nonSyncCount (nonSyncStep q true) n

/-- All binary words of length `n`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

private theorem nonSyncCount_succ_ne_dead {q : NonSyncState} (hq : q ≠ .dead) (n : Nat) :
    nonSyncCount q (n + 1) = nonSyncCount (nonSyncStep q false) n + nonSyncCount (nonSyncStep q true) n := by
  cases q <;> simp_all [nonSyncCount]

private theorem nonSyncCount_eq_filter (q : NonSyncState) (n : Nat) :
    ((allWords n).filter (fun w => decide (nonSyncRun q w ≠ .dead))).length = nonSyncCount q n := by
  induction n generalizing q with
  | zero =>
    cases q <;> simp [allWords, nonSyncRun, nonSyncCount]
  | succ n ih =>
    by_cases hq : q = .dead
    · subst hq
      have hdead : ∀ w : List Bool, nonSyncRun .dead w = .dead := by
        intro w; induction w with | nil => rfl | cons b bs ihw => exact ihw
      have hf : ((allWords (n + 1)).filter (fun w => decide (nonSyncRun .dead w ≠ .dead))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro w _; simp [hdead]
      rw [hf]; rfl
    · rw [nonSyncCount_succ_ne_dead hq]
      simp only [allWords, List.filter_append, List.length_append, List.filter_map, List.length_map]
      have h0 : (allWords n).filter ((fun w => decide (nonSyncRun q w ≠ .dead)) ∘ (false :: ·)) =
          (allWords n).filter (fun w => decide (nonSyncRun (nonSyncStep q false) w ≠ .dead)) :=
        List.filter_congr fun _ _ => rfl
      have h1 : (allWords n).filter ((fun w => decide (nonSyncRun q w ≠ .dead)) ∘ (true :: ·)) =
          (allWords n).filter (fun w => decide (nonSyncRun (nonSyncStep q true) w ≠ .dead)) :=
        List.filter_congr fun _ _ => rfl
      rw [h0, h1, ih (nonSyncStep q false), ih (nonSyncStep q true)]

private theorem nonSyncCount_le_weight (q : NonSyncState) (n : Nat) :
    10 ^ n * nonSyncCount q n ≤ nonSyncWeight q * 17 ^ n := by
  induction n generalizing q with
  | zero => cases q <;> simp [nonSyncCount, nonSyncWeight]
  | succ n ih =>
    by_cases hq : q = .dead
    · subst hq; simp [nonSyncCount, nonSyncWeight]
    · rw [nonSyncCount_succ_ne_dead hq]
      have h0 := ih (nonSyncStep q false)
      have h1 := ih (nonSyncStep q true)
      have hstep := nonSyncWeight_step q
      calc
        10 ^ (n + 1) * (nonSyncCount (nonSyncStep q false) n + nonSyncCount (nonSyncStep q true) n)
          = 10 * (10 ^ n * nonSyncCount (nonSyncStep q false) n +
                  10 ^ n * nonSyncCount (nonSyncStep q true) n) := by
              rw [Nat.pow_succ, Nat.mul_add, Nat.mul_add]; ac_rfl
        _ ≤ 10 * (nonSyncWeight (nonSyncStep q false) * 17 ^ n +
                  nonSyncWeight (nonSyncStep q true) * 17 ^ n) :=
              Nat.mul_le_mul_left 10 (Nat.add_le_add h0 h1)
        _ = (10 * (nonSyncWeight (nonSyncStep q false) + nonSyncWeight (nonSyncStep q true))) * 17 ^ n := by
              rw [← Nat.add_mul]; ac_rfl
        _ ≤ (17 * nonSyncWeight q) * 17 ^ n := Nat.mul_le_mul_right _ hstep
        _ = nonSyncWeight q * 17 ^ (n + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Exponential Sparsity `≤ 243 · (17/10)^n`.
Out of all `2^n` binary length-`n` successor words, at most `243 · (17/10)^n` are non-synchronizing
for Rule 30 sideways inversion! -/
theorem nonSync_word_count_bound (n : Nat) :
    10 ^ n * ((allWords n).filter (fun w => decide (nonSyncRun .q0 w ≠ .dead))).length ≤
      243 * 17 ^ n := by
  rw [nonSyncCount_eq_filter]
  exact nonSyncCount_le_weight .q0 n

/-! ### Sharp Contrast: Linear Rule 90 NEVER Synchronizes -/

/-- One-step Rule 90 successor of `x : Int → Bool`. -/
def step90 (x : Int → Bool) (p : Int) : Bool :=
  xor (x (p - 1)) (x (p + 1))

/--
For EVERY successor word `s` of ANY length `n`, Rule 90 preserves all differences between eastern
pairs `(x p, x (p + 1))` all the way to the west end: if `step90 x = step90 y` on `[p - (n - 1), p]`
and `(x p, x (p + 1)) ≠ (y p, y (p + 1))`, then `(x (p - n), x (p - n + 1)) ≠ (y (p - n), y (p - n + 1))`. -/
theorem rule90_never_synchronizes (x y : Int → Bool) (p : Int) (n : Nat)
    (hsame : ∀ k < n, step90 x (p - (k : Int)) = step90 y (p - (k : Int)))
    (hinit : (x p, x (p + 1)) ≠ (y p, y (p + 1))) :
    (x (p - (n : Int)), x (p - (n : Int) + 1)) ≠ (y (p - (n : Int)), y (p - (n : Int) + 1)) := by
  induction n with
  | zero => simpa using hinit
  | succ n ih =>
    intro heq
    have hs := hsame n (by omega)
    have hxn : x (p - (n : Int) + 1) = xor (step90 x (p - (n : Int))) (x (p - (n : Int) - 1)) := by
      unfold step90; cases x (p - (n : Int) - 1) <;> cases x (p - (n : Int) + 1) <;> decide
    have hyn : y (p - (n : Int) + 1) = xor (step90 y (p - (n : Int))) (y (p - (n : Int) - 1)) := by
      unfold step90; cases y (p - (n : Int) - 1) <;> cases y (p - (n : Int) + 1) <;> decide
    have hf : x (p - ((n + 1 : Nat) : Int)) = y (p - ((n + 1 : Nat) : Int)) := congrArg Prod.fst heq
    have hsd : x (p - ((n + 1 : Nat) : Int) + 1) = y (p - ((n + 1 : Nat) : Int) + 1) := congrArg Prod.snd heq
    have hprev1 : x (p - (n : Int)) = y (p - (n : Int)) := by
      rw [show p - ((n + 1 : Nat) : Int) + 1 = p - (n : Int) by omega] at hsd
      exact hsd
    have hprev2 : x (p - (n : Int) + 1) = y (p - (n : Int) + 1) := by
      rw [hxn, hyn, hs, show p - (n : Int) - 1 = p - ((n + 1 : Nat) : Int) by omega, hf]
    exact ih (fun k hk => hsame k (by omega)) (Prod.ext hprev1 hprev2)

/-! ============================================================================
    Singleton left-edge crystal and delayed `FiniteCarpet` certificate
    ============================================================================ -/

/-- Exact 20-bit triangular step for single-seed left diagonals `L_d(t) = cell t (-t + d)`. -/
def step20 (m : Nat) : Nat :=
  ((m <<< 2) ^^^ ((m <<< 1) ||| m)) &&& 1048575

/-- Iterated 20-bit triangular state from initial single seed `1`. -/
def diag20 : Nat → Nat
  | 0 => 1
  | t + 1 => step20 (diag20 t)

/-- Exact period-4 masks of `L_0 .. L_19` for all `t ≥ 20`. -/
def crystalMask : Nat → Nat
  | 0 => 124691
  | 1 => 291707
  | 2 => 866835
  | _ => 759419

private theorem testBit_1048575 (d : Nat) : (1048575 : Nat).testBit d = decide (d < 20) := by
  have h : (1048575 : Nat) = 2 ^ 20 - 1 := rfl
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem diag20_sound (t : Nat) :
    ∀ (d : Nat), d < 20 → cell t (-(t : Int) + (d : Int)) = (diag20 t).testBit d := by
  induction t with
  | zero =>
    intro d hd
    cases d with
    | zero => decide
    | succ d' =>
      simp only [Int.natCast_zero, Int.neg_zero, Int.zero_add, diag20, cell,
        show ((d' + 1 : Nat) : Int) ≠ 0 by omega, decide_false]
      rw [Nat.testBit_succ]; simp
  | succ t ih =>
    intro d hd
    have hstep : cell (t + 1) (-((t + 1 : Nat) : Int) + (d : Int)) =
        rule (cell t (-(t : Int) + ((d : Int) - 2)))
             (cell t (-(t : Int) + ((d : Int) - 1)))
             (cell t (-(t : Int) + (d : Int))) := by
      show rule _ _ _ = _
      congr 1 <;> congr 1 <;> omega
    rw [hstep, diag20, step20, Nat.testBit_and, testBit_1048575, decide_eq_true hd, Bool.and_true,
        Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have hr : cell t (-(t : Int) + (d : Int)) = (diag20 t).testBit d := ih d hd
    have hc : cell t (-(t : Int) + ((d : Int) - 1)) = (decide (1 ≤ d) && (diag20 t).testBit (d - 1)) := by
      cases d with
      | zero =>
        simp only [show ¬(1 ≤ 0) by decide, decide_false, Bool.false_and]
        exact cell_eq_false_of_lt t _ (by omega)
      | succ d' =>
        simp [ih d' (by omega)]
    have hl : cell t (-(t : Int) + ((d : Int) - 2)) = (decide (2 ≤ d) && (diag20 t).testBit (d - 2)) := by
      match d with
      | 0 =>
        simp only [show ¬(2 ≤ 0) by decide, decide_false, Bool.false_and]
        exact cell_eq_false_of_lt t _ (by omega)
      | 1 =>
        simp only [show ¬(2 ≤ 1) by decide, decide_false, Bool.false_and]
        exact cell_eq_false_of_lt t _ (by omega)
      | d' + 2 =>
        simp [ih d' (by omega)]
    rw [hl, hc, hr]; rfl

private theorem diag20_period4 : ∀ k : Nat, diag20 (20 + k) = crystalMask ((20 + k) % 4)
  | 0 => by decide +kernel
  | k + 1 => by
    rw [show 20 + (k + 1) = (20 + k) + 1 by omega, diag20, diag20_period4 k]
    have h4 : (20 + k) % 4 = 0 ∨ (20 + k) % 4 = 1 ∨ (20 + k) % 4 = 2 ∨ (20 + k) % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · rw [h, show (20 + k + 1) % 4 = 1 by omega]; decide
    · rw [h, show (20 + k + 1) % 4 = 2 by omega]; decide
    · rw [h, show (20 + k + 1) % 4 = 3 by omega]; decide
    · rw [h, show (20 + k + 1) % 4 = 0 by omega]; decide

/-- Exact Period-4 Left Crystal `L_0..L_19`.
For EVERY age `t ≥ 20` and EVERY diagonal `d < 20` of single-seed Rule 30,
`cell t (-t + d) = (crystalMask (t % 4)).testBit d`. -/
theorem singleton_left_crystal_20 {t d : Nat} (ht : 20 ≤ t) (hd : d < 20) :
    cell t (-(t : Int) + (d : Int)) = (crystalMask (t % 4)).testBit d := by
  rw [diag20_sound t d hd, show t = 20 + (t - 20) by omega, diag20_period4 (t - 20)]

/-- Exact `010` diagonal offset inside `L_0..L_19` for each residue `t % 4`. -/
def crystal010Offset : Nat → Nat
  | 0 => 3
  | 1 => 17
  | 2 => 3
  | _ => 11

/-- Every Age `a ≥ 20` Has a Crystal `010`.
At EVERY age `a ≥ 20` of single-seed Rule 30, `d = crystal010Offset (a % 4) ∈ {3, 11, 17}`
satisfies `d + 2 ≤ 19 < a` and `(L_{d+2}(a), L_{d+1}(a), L_d(a)) = (false, true, false)`! -/
theorem singleton_crystal_has_010 {a : Nat} (ha : 20 ≤ a) :
    let d := crystal010Offset (a % 4)
    d + 2 < 20 ∧
    cell a (-(a : Int) + ((d + 2 : Nat) : Int)) = false ∧
    cell a (-(a : Int) + ((d + 1 : Nat) : Int)) = true ∧
    cell a (-(a : Int) + (d : Int)) = false := by
  have h4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · refine ⟨by simp [crystal010Offset, h], ?_, ?_, ?_⟩
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
  · refine ⟨by simp [crystal010Offset, h], ?_, ?_, ?_⟩
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
  · refine ⟨by simp [crystal010Offset, h], ?_, ?_, ?_⟩
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
  · refine ⟨by simp [crystal010Offset, h], ?_, ?_, ?_⟩
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide
    · rw [singleton_left_crystal_20 ha (by simp [crystal010Offset, h]), h]; decide

/-- `010`-Synchronized Predecessor Locking.
Whenever a late age `t > a` repeats an early edge row `row w t = row w a` (`20 ≤ a < w`),
`t - 1` is **synchronization-locked** to `a - 1` on `[-(w) - 1, -(a - d + 1)]`, inheriting the
exact shifted visible edge `Visible (t - 1) (-(w : Int) - 1) (-(a - 1 : Nat))`! -/
theorem edge_return_locks_predecessor {w a t : Nat} (ha20 : 20 ≤ a) (haw : a < w) (hat : a < t)
    (heq : row w t = row w a) :
    let d := crystal010Offset (a % 4)
    (∀ j : Int, -(w : Int) - 1 ≤ j → j ≤ -(a : Int) + (d : Int) - 1 →
      cell (t - 1) j = cell (a - 1) j) ∧
    Visible (t - 1) (-(w : Int) - 1) (-((a - 1 : Nat) : Int)) := by
  have hbits := Rule30HorizontalVocabulary.readRow heq
  have hcryst := singleton_crystal_has_010 ha20
  let d := crystal010Offset (a % 4)
  let p : Int := -(a : Int) + ((d + 2 : Nat) : Int)
  have hstep_t : ∀ r, step30 (cell (t - 1)) r = cell t r := fun r => by
    have : t - 1 + 1 = t := by omega
    rw [← this]; rfl
  have hstep_a : ∀ r, step30 (cell (a - 1)) r = cell a r := fun r => by
    have : a - 1 + 1 = a := by omega
    rw [← this]; rfl
  have hlock : ∀ j : Int, -(w : Int) - 1 ≤ j → j ≤ p - 3 → cell (t - 1) j = cell (a - 1) j := by
    apply sync_010 (cell (t - 1)) (cell (a - 1)) (q := -(w : Int)) (p := p)
    · intro j hj1 hj2
      rw [hstep_t, hstep_a]
      exact hbits j hj1 (by dsimp [p, d] at *; omega)
    · dsimp [p, d]; omega
    · rw [hstep_t, hbits p (by dsimp [p, d]; omega) (by dsimp [p, d]; omega)]; exact hcryst.2.1
    · rw [hstep_t, hbits (p - 1) (by dsimp [p, d]; omega) (by dsimp [p, d]; omega),
          show p - 1 = -(a : Int) + ((d + 1 : Nat) : Int) by dsimp [p]; omega]
      exact hcryst.2.2.1
    · rw [hstep_t, hbits (p - 2) (by dsimp [p, d]; omega) (by dsimp [p, d]; omega),
          show p - 2 = -(a : Int) + (d : Int) by dsimp [p]; omega]
      exact hcryst.2.2.2
  refine ⟨fun j h1 h2 => hlock j h1 (by dsimp [p, d] at *; omega), ?_⟩
  have hd1 : 3 ≤ d := by
    have h4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [d, crystal010Offset, h]
  refine ⟨?_, fun j h1 h2 => ?_⟩
  · rw [hlock (-((a - 1 : Nat) : Int)) (by omega) (by dsimp [p]; omega)]
    exact cell_left_edge (a - 1)
  · rw [hlock j h1 (by dsimp [p]; omega)]
    exact cell_eq_false_of_lt (a - 1) j (by omega)

/-- Strict Upgrade to `#464` `FiniteCarpet`.
For every early edge return `row w t = row w a` with `20 ≤ a < w` and `a < t`:
1. `t - 1` is NEVER a solid black slab on `[-(w) - 1, -(a) - 2]` (it is all white there!), AND
2. There exists **`k ≥ 2`** with `w + 2 * k ≤ t` and a solid black slab
   `Solid (t - k) (-(w : Int) - k) (-(a : Int) + k - 3)` (strictly wider than `#464`'s `k = 1` slab!). -/
theorem edge_return_solid_slab_delay {w a t : Nat} (ha20 : 20 ≤ a) (haw : a < w) (hat : a < t)
    (heq : row w t = row w a) :
    (¬ Solid (t - 1) (-(w : Int) - 1) (-(a : Int) - 2)) ∧
    ∃ k : Nat, 2 ≤ k ∧ w + 2 * k ≤ t ∧ Solid (t - k) (-(w : Int) - (k : Int)) (-(a : Int) + (k : Int) - 3) := by
  have hvis := (edge_return_locks_predecessor ha20 haw hat heq).2
  constructor
  · intro hsol
    have h1 := hsol (-(w : Int) - 1) (by omega) (by omega)
    have h0 := hvis.2 (-(w : Int) - 1) (by omega) (by omega)
    rw [h1] at h0; exact Bool.noConfusion h0
  · rcases backwards (by omega : -(w : Int) - 1 < -((a - 1 : Nat) : Int))
        hvis (t - 1) (Nat.le_refl _) with hzero | ⟨m, hm1, hm2, hsol⟩
    · have hbad := hzero.2 0 (by omega) (by omega)
      rw [show t - 1 - (t - 1) = 0 by omega] at hbad
      simp [cell] at hbad
    · refine ⟨m + 1, by omega, ?_, ?_⟩
      · have hhit := hsol (-(w : Int) - 1 - (m : Int)) (by omega) (by omega)
        rw [show t - 1 - m = t - (m + 1) by omega] at hhit
        apply Classical.byContradiction; intro hlt
        rw [cell_eq_false_of_lt (t - (m + 1)) _ (by omega)] at hhit
        exact Bool.noConfusion hhit
      · intro j hj1 hj2
        rw [show t - (m + 1) = t - 1 - m by omega]
        exact hsol j (by omega) (by omega)

/-! ============================================================================
    Conditional backward agreement for the `011` inverse
    ============================================================================ -/

/-- The catalog's left inverse of the periodic `011` driver. -/
abbrev inv011 := Rule30FirstBitForgetting.inverse

private def row011 (u : Nat → Bool) (t : Nat) (p : Int) : Bool :=
  if p ≤ 0 then inv011 u (-p).toNat t else false

private theorem step30_row011 (u : Nat → Bool) (t i : Nat) :
    step30 (row011 u t) (-((i + 1 : Nat) : Int)) = inv011 u (i + 1) (t + 1) := by
  have h1 : (-((i + 1 : Nat) : Int) - 1) ≤ 0 := by omega
  have h2 : (-((i + 1 : Nat) : Int)) ≤ 0 := by omega
  have h3 : (-((i + 1 : Nat) : Int) + 1) ≤ 0 := by omega
  simp only [step30, evol, row011, h1, h2, h3, ite_true,
    show (-(-((i + 1 : Nat) : Int) - 1)).toNat = i + 2 by omega,
    show (-(-((i + 1 : Nat) : Int))).toNat = i + 1 by omega,
    show (-(-((i + 1 : Nat) : Int) + 1)).toNat = i by omega]
  change rule (inv011 u (i + 2) t) (inv011 u (i + 1) t) (inv011 u i t) =
    inv011 u (i + 1) (t + 1)
  rw [show inv011 u (i + 2) t =
    xor (inv011 u (i + 1) (t + 1)) (inv011 u (i + 1) t || inv011 u i t) from rfl, rule]
  cases inv011 u (i + 1) (t + 1) <;> cases inv011 u (i + 1) t <;> cases inv011 u i t <;> rfl

/-- `010` Forgetting Descent for Period-3 `011`.
If two `011` free-bit streams `u, v` produce identical `inv011` rows at `t + 1` for all depths `≥ D`
(with `1 ≤ D`) and row `t + 1` contains `0, 1, 0` at depths `(i, i + 1, i + 2)` (`D ≤ i`), then
`inv011 u` and `inv011 v` agree on row `t` for **ALL** depths `j ≥ i + 3`! -/
theorem inv011_forgetting_step_of_010 {u v : Nat → Bool} {t D i : Nat}
    (hD : 1 ≤ D) (hDi : D ≤ i)
    (hnext : ∀ j ≥ D, inv011 u j (t + 1) = inv011 v j (t + 1))
    (h0 : inv011 u i (t + 1) = false)
    (h1 : inv011 u (i + 1) (t + 1) = true)
    (h2 : inv011 u (i + 2) (t + 1) = false) :
    ∀ j ≥ i + 3, inv011 u j t = inv011 v j t := by
  intro j hj
  have hsync := sync_010 (row011 u t) (row011 v t) (q := -(j : Int)) (p := -(i : Int))
    (fun r hr1 hr2 => by
      obtain ⟨m, hm⟩ : ∃ m : Nat, r = -((m + 1 : Nat) : Int) := ⟨(-r - 1).toNat, by omega⟩
      subst hm
      rw [step30_row011, step30_row011]
      exact hnext (m + 1) (by omega))
    (by omega)
    (by
      obtain ⟨m, hm⟩ : ∃ m : Nat, i = m + 1 := ⟨i - 1, by omega⟩
      subst hm
      rw [show -((m + 1 : Nat) : Int) = -((m + 1 : Nat) : Int) from rfl, step30_row011]
      exact h0)
    (by
      rw [show -(i : Int) - 1 = -((i + 1 : Nat) : Int) by omega, step30_row011]
      exact h1)
    (by
      rw [show -(i : Int) - 2 = -((i + 2 : Nat) : Int) by omega, step30_row011]
      exact h2)
    (-(j : Int)) (by omega) (by omega)
  simpa [row011, show -(j : Int) ≤ 0 by omega] using hsync

/-- Multi-Row `010` Forgetting Cascade.
Given a chain of `010` occurrences at depths `ds 0 ≤ ds 1 ≤ …` descending from row `t + m` down to
row `t`, forgetting on row `t + m` from depth `D ≥ 1` cascades all the way down to row `t`! -/
theorem inv011_multi_bit_forgetting_of_010 {u v : Nat → Bool} {t m D : Nat}
    (hD : 1 ≤ D)
    (htop : ∀ j ≥ D, inv011 u j (t + m) = inv011 v j (t + m))
    (ds : Nat → Nat)
    (hchain : ∀ r < m,
      (if r = 0 then D else ds (r - 1) + 3) ≤ ds r ∧
      inv011 u (ds r) (t + m - r) = false ∧
      inv011 u (ds r + 1) (t + m - r) = true ∧
      inv011 u (ds r + 2) (t + m - r) = false) :
    ∀ j ≥ (if m = 0 then D else ds (m - 1) + 3), inv011 u j t = inv011 v j t := by
  have go : ∀ r ≤ m,
      ∀ j ≥ (if r = 0 then D else ds (r - 1) + 3), inv011 u j (t + m - r) = inv011 v j (t + m - r) := by
    intro r
    induction r with
    | zero =>
      intro _ j hj
      simpa using htop j hj
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hc := hchain r (by omega)
      have hpos : 1 ≤ (if r = 0 then D else ds (r - 1) + 3) := by
        split <;> omega
      have hstep := inv011_forgetting_step_of_010 (u := u) (v := v) (t := t + m - (r + 1)) hpos hc.1
        (fun j hj => by
          rw [show t + m - (r + 1) + 1 = t + m - r by omega]
          exact hprev j hj)
        (by rw [show t + m - (r + 1) + 1 = t + m - r by omega]; exact hc.2.1)
        (by rw [show t + m - (r + 1) + 1 = t + m - r by omega]; exact hc.2.2.1)
        (by rw [show t + m - (r + 1) + 1 = t + m - r by omega]; exact hc.2.2.2)
      exact hstep
  simpa using go m (Nat.le_refl m)

/-- Converse Obstruction to Multi-Bit Forgetting.
If two `011` streams `u, v` agree on row `t + 1` from depth `D ≥ 1` onward yet STILL disagree at
arbitrarily large depths on row `t`, then row `t + 1` MUST avoid `0, 1, 0` at every depth `i ≥ D`. -/
theorem inv011_persistent_diff_avoids_010 {u v : Nat → Bool} {t D : Nat} (hD : 1 ≤ D)
    (hnext : ∀ j ≥ D, inv011 u j (t + 1) = inv011 v j (t + 1))
    (hpersist : ∀ M : Nat, ∃ j ≥ M, inv011 u j t ≠ inv011 v j t) :
    ∀ i ≥ D, ¬ (inv011 u i (t + 1) = false ∧ inv011 u (i + 1) (t + 1) = true ∧
      inv011 u (i + 2) (t + 1) = false) := by
  intro i hi ⟨h0, h1, h2⟩
  obtain ⟨j, hj, hne⟩ := hpersist (i + 3)
  exact hne (inv011_forgetting_step_of_010 hD hi hnext h0 h1 h2 j hj)

end Ruliology.CellularAutomata.Rule30SidewaysSynchronization
