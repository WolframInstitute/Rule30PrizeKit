module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30SidewaysSynchronization

/-!
# Exact zero-terminal and black-terminal vacuum history images

Westward column transfers with newest bits first (`scan`, `transfer`), built on
`Rule30SidewaysSynchronization.pairStep` and connected directly to `Rule30Realization.evol`:

- `scan_colPair`, `transfer_colPair`: for any initial row `x`, site `i`, and time span
  `[t0, t0 + h)`, `scan` maps adjacent columns `i, i + 1` of `Rule30Realization.evol x`
  to columns `i - 1, i` using the terminal bit at `(t0 + h, i)`; iterating `r` times,
  `transfer z r` maps columns `i, i + 1` to `i - r, i - r + 1` whenever the terminal row
  at time `t0 + h` has constant value `z` across the `r` sites `i, i - 1, ..., i - (r - 1)`.
- `quotient_scan`, `quotient_surjects_on_legal_words`, `quotient_firstWeight`:
  the ternary quotient retains the first column and intertwines the transfer.
- `conditional_zero_image`, `upper_zero_image`: exact decomposition of
  zero-terminal white-birth images as a union of two black-terminal images.
- `white_birth_image_bounds`, `white_birth_word_weight_bound`, `white_birth_weight_bound`:
  sandwiching by neighboring black images yields a `+1` floor on the number of black cells
  `colBlackCount` in column `i - (r + 1)` over `[t0, t0 + h + 1)` for any Rule 30 history
  with `r + 1` consecutive white cells on the terminal row at time `t0 + h + 1` and a black
  cell at `(t0 + h, i - (r + 1))`.

Partial structural result; no prize problem is claimed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30VacuumHistoryImages

set_option autoImplicit false

abbrev Word := List (Bool × Bool)

/-- One westward transfer, with the terminal bit serving as initial carry,
reusing `Rule30SidewaysSynchronization.pairStep`. -/
def scan (carry : Bool) : Word → Word
  | [] => []
  | (a, b) :: tail => Rule30SidewaysSynchronization.pairStep a b carry :: scan a tail

def transfer (z : Bool) : Nat → Word → Word
  | 0, w => w
  | k + 1, w => transfer z k (scan z w)

/-- Adjacent columns `i` and `i + 1` of `Rule30Realization.evol x` over the `h` ticks
`t0, ..., t0 + h - 1`, listed newest bits first. -/
def colPair (x : Int → Bool) (t0 : Nat) (i : Int) : Nat → Word
  | 0 => []
  | h + 1 =>
      (Rule30Realization.evol x (t0 + h) i,
       Rule30Realization.evol x (t0 + h) (i + 1)) :: colPair x t0 i h

/-- Number of black cells in column `j` of `Rule30Realization.evol x` over the `h` ticks
`t0, ..., t0 + h - 1`. -/
def colBlackCount (x : Int → Bool) (t0 : Nat) (j : Int) : Nat → Nat
  | 0 => 0
  | h + 1 => (Rule30Realization.evol x (t0 + h) j).toNat + colBlackCount x t0 j h

theorem colPair_length (x : Int → Bool) (t0 : Nat) (i : Int) (h : Nat) :
    (colPair x t0 i h).length = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [colPair, ih]

/-- One westward `scan` of columns `i` and `i + 1` of `Rule30Realization.evol x` over
`[t0, t0 + h)`, initialized with the terminal bit at `(t0 + h, i)`, produces columns
`i - 1` and `i` over the same time span. -/
theorem scan_colPair (x : Int → Bool) (t0 : Nat) (i : Int) (h : Nat) :
    scan (Rule30Realization.evol x (t0 + h) i) (colPair x t0 i h) =
      colPair x t0 (i - 1) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [colPair, scan, Rule30SidewaysSynchronization.pairStep]
    rw [ih]
    have hleft :
        xor (Rule30Realization.evol x (t0 + (h + 1)) i)
            (Rule30Realization.evol x (t0 + h) i ||
             Rule30Realization.evol x (t0 + h) (i + 1)) =
          Rule30Realization.evol x (t0 + h) (i - 1) := by
      change xor (Rule30Jen.rule
          (Rule30Realization.evol x (t0 + h) (i - 1))
          (Rule30Realization.evol x (t0 + h) i)
          (Rule30Realization.evol x (t0 + h) (i + 1)))
        (Rule30Realization.evol x (t0 + h) i ||
         Rule30Realization.evol x (t0 + h) (i + 1)) = _
      cases Rule30Realization.evol x (t0 + h) (i - 1) <;>
        cases Rule30Realization.evol x (t0 + h) i <;>
        cases Rule30Realization.evol x (t0 + h) (i + 1) <;> rfl
    rw [hleft, show i - 1 + 1 = i by omega]

/-- Iterating `transfer z r` on columns `i` and `i + 1` of `Rule30Realization.evol x`
over `[t0, t0 + h)` produces columns `i - r` and `i - r + 1` whenever the terminal row
at time `t0 + h` is constantly `z` across the `r` sites `i, i - 1, ..., i - (r - 1)`. -/
theorem transfer_colPair (x : Int → Bool) (t0 : Nat) (i : Int) (h r : Nat) (z : Bool)
    (hterm : ∀ k < r, Rule30Realization.evol x (t0 + h) (i - (k : Int)) = z) :
    transfer z r (colPair x t0 i h) = colPair x t0 (i - (r : Int)) h := by
  induction r generalizing i with
  | zero => simp [transfer]
  | succ r ih =>
    have h0 : Rule30Realization.evol x (t0 + h) i = z := by
      simpa using hterm 0 (Nat.zero_lt_succ r)
    have hscan : scan z (colPair x t0 i h) = colPair x t0 (i - 1) h := by
      rw [← h0, scan_colPair]
    rw [transfer, hscan]
    have hrest : ∀ k < r, Rule30Realization.evol x (t0 + h) (i - 1 - (k : Int)) = z := by
      intro k hk
      rw [show i - 1 - (k : Int) = i - ((k + 1 : Nat) : Int) by omega]
      exact hterm (k + 1) (Nat.succ_lt_succ hk)
    rw [ih (i - 1) hrest, show i - 1 - (r : Int) = i - ((r + 1 : Nat) : Int) by omega]

def quotient : Word → Word := List.map fun (a, b) => (a, a || b)

def quotientScan (carry : Bool) : Word → Word
  | [] => []
  | (a, v) :: tail => let a' := carry ^^ v; (a', a' || a) :: quotientScan a tail

/-- The ternary quotient retains the first column and intertwines the transfer. -/
theorem quotient_scan (z : Bool) (w : Word) :
    quotient (scan z w) = quotientScan z (quotient w) := by
  induction w generalizing z with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a, b⟩ := head
    let x := z ^^ (a || b)
    change (x, x || a) :: quotient (scan a tail) =
      (x, x || a) :: quotientScan a (quotient tail)
    rw [ih]

theorem quotient_surjects_on_legal_words (w : Word)
    (legal : ∀ p ∈ w, p.1 = true → p.2 = true) :
    ∃ raw : Word, quotient raw = w ∧ raw.length = w.length := by
  induction w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons head tail ih =>
    obtain ⟨r, hr, len⟩ := ih (fun p hp => legal p (List.mem_cons_of_mem _ hp))
    refine ⟨head :: r, ?_, by simp [len]⟩
    cases head with
    | mk a v =>
      have h := legal (a, v) (by simp)
      cases a <;> cases v <;> simp_all [quotient]

def firstWeight : Word → Nat
  | [] => 0
  | (a, _) :: w => a.toNat + firstWeight w

theorem firstWeight_colPair (x : Int → Bool) (t0 : Nat) (i : Int) (h : Nat) :
    firstWeight (colPair x t0 i h) = colBlackCount x t0 i h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [colPair, firstWeight, colBlackCount, ih]

theorem quotient_firstWeight (w : Word) : firstWeight (quotient w) = firstWeight w := by
  induction w with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a, b⟩ := head
    change a.toNat + firstWeight (quotient tail) = a.toNat + firstWeight tail
    rw [ih]

private theorem scan_length (carry : Bool) (w : Word) : (scan carry w).length = w.length := by
  induction w generalizing carry with
  | nil => rfl
  | cons head tail ih => cases head; simp [scan, ih]

theorem transfer_length (z : Bool) (r : Nat) (w : Word) :
    (transfer z r w).length = w.length := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => simp [transfer, ih, scan_length]

private theorem zero_true (r : Nat) (b : Bool) (w : Word) :
    transfer false (r + 1) ((true, b) :: w) = (true, true) :: transfer true (r + 1) w := by
  induction r generalizing b w with
  | zero => cases b <;> rfl
  | succ r ih =>
    change transfer false (r + 1) ((true, true) :: scan true w) =
      (true, true) :: transfer true (r + 1) (scan true w)
    exact ih true (scan true w)

private theorem zero_empty (r : Nat) (w : Word) :
    transfer false r ((false, false) :: w) = (false, false) :: transfer false r w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    simp [transfer, scan, Rule30SidewaysSynchronization.pairStep, ih]

/-- At height `h + 1` and after `r + 1` zero-terminal transfers, condition on
the newest first-column bit being black. The exact possible higher words
are the union of the two indicated black-terminal images at height `h`.
The raw boundary words are unrestricted. -/
theorem conditional_zero_image (h r : Nat) (b : Bool) (tail : Word) :
    (∃ start : Word, start.length = h + 1 ∧
        transfer false (r + 1) start = (true, b) :: tail) ↔
      (∃ w : Word, w.length = h ∧ transfer true (r + 1) w = tail ∧ b = true) ∨
      (∃ w : Word, w.length = h ∧
        transfer true r (scan false w) = tail ∧ b = decide (r ≠ 0)) := by
  constructor
  · rintro ⟨start, len, result⟩
    cases start with
    | nil => simp at len
    | cons hd w =>
      have hw : w.length = h := by simpa using len
      obtain ⟨a, d⟩ := hd
      cases a
      · cases d
        · rw [zero_empty] at result
          simp at result
        · cases r with
          | zero =>
            change (true, false) :: scan false w = (true, b) :: tail at result
            simp only [List.cons.injEq, Prod.mk.injEq, true_and] at result
            exact Or.inr ⟨w, hw, result.2, result.1.symm⟩
          | succ r =>
            change transfer false (r + 1) ((true, false) :: scan false w) = _ at result
            rw [zero_true] at result
            simp only [List.cons.injEq, Prod.mk.injEq, true_and] at result
            exact Or.inr ⟨w, hw, result.2, result.1.symm⟩
      · rw [zero_true] at result
        simp only [List.cons.injEq, Prod.mk.injEq, true_and] at result
        exact Or.inl ⟨w, hw, result.2, result.1.symm⟩
  · rintro (⟨w, len, result, rfl⟩ | ⟨w, len, result, rfl⟩)
    · exact ⟨(true, true) :: w, by simp [len], (zero_true r true w).trans (congrArg _ result)⟩
    · refine ⟨(false, true) :: w, by simp [len], ?_⟩
      cases r with
      | zero => exact congrArg (List.cons (true, false)) result
      | succ r =>
        change transfer false (r + 1) ((true, false) :: scan false w) = _
        rw [zero_true]
        exact congrArg (List.cons (true, true)) result

/-- Erasing the newest second-column bit gives the union used by the
compressed image compiler. -/
theorem upper_zero_image (h r : Nat) (tail : Word) :
    (∃ b start, List.length start = h + 1 ∧
        transfer false (r + 1) start = (true, b) :: tail) ↔
      (∃ w, List.length w = h ∧ transfer true (r + 1) w = tail) ∨
      (∃ w, List.length w = h ∧ transfer true r (scan false w) = tail) := by
  constructor
  · rintro ⟨b, start, len, res⟩
    rcases (conditional_zero_image h r b tail).mp ⟨start, len, res⟩ with
      ⟨w, hw, eq, _⟩ | ⟨w, hw, eq, _⟩
    · exact Or.inl ⟨w, hw, eq⟩
    · exact Or.inr ⟨w, hw, eq⟩
  · rintro (⟨w, hw, eq⟩ | ⟨w, hw, eq⟩)
    · obtain ⟨start, len, res⟩ := (conditional_zero_image h r true tail).mpr (Or.inl ⟨w, hw, eq, rfl⟩)
      exact ⟨true, start, len, res⟩
    · obtain ⟨start, len, res⟩ := (conditional_zero_image h r _ tail).mpr (Or.inr ⟨w, hw, eq, rfl⟩)
      exact ⟨_, start, len, res⟩

def BlackImage (h r : Nat) (tail : Word) : Prop :=
  ∃ w : Word, w.length = h ∧ transfer true r w = tail

def WhiteBirthImage (h r : Nat) (tail : Word) : Prop :=
  ∃ b start, List.length start = h + 1 ∧ transfer false (r + 1) start = (true, b) :: tail

/-- The two neighboring black images sandwich the higher part of the
white-birth image. Removing the newest black tick costs one transfer. -/
theorem white_birth_image_bounds (h r : Nat) (tail : Word) :
    (BlackImage h (r + 1) tail → WhiteBirthImage h r tail) ∧
      (WhiteBirthImage h r tail → BlackImage h r tail) := by
  constructor
  · intro hb
    exact (upper_zero_image h r tail).mpr (Or.inl hb)
  · intro hv
    rcases (upper_zero_image h r tail).mp hv with ⟨w, hw, eq⟩ | ⟨w, hw, eq⟩
    · exact ⟨scan true w, (scan_length true w).trans hw, eq⟩
    · exact ⟨scan false w, (scan_length false w).trans hw, eq⟩

/-- Word-level weight floor: a lower bound on black mass in the larger black image
gives a one-tick larger bound for every compatible zero-terminal birth word. -/
theorem white_birth_word_weight_bound (h r q : Nat)
    (floor : ∀ tail, BlackImage h r tail → q ≤ firstWeight tail)
    {w : Word} (len : w.length = h + 1)
    {b : Bool} {tail : Word} (out : transfer false (r + 1) w = (true, b) :: tail) :
    q + 1 ≤ firstWeight (transfer false (r + 1) w) := by
  have hw := (white_birth_image_bounds h r tail).2 ⟨b, w, len, out⟩
  rw [out]
  have := floor tail hw
  change q + 1 ≤ 1 + firstWeight tail
  omega

/-- Actual-history black-cell floor: in any Rule 30 evolution `Rule30Realization.evol x`,
if the terminal row at time `t0 + h + 1` is white across the `r + 1` sites
`i, i - 1, ..., i - r` and site `i - (r + 1)` is black at time `t0 + h`, then any lower
bound `q` on `firstWeight` across `BlackImage h r` forces at least `q + 1` black cells in
column `i - (r + 1)` over the `h + 1` ticks `t0, ..., t0 + h`. -/
theorem white_birth_weight_bound (x : Int → Bool) (t0 : Nat) (i : Int) (h r q : Nat)
    (floor : ∀ tail, BlackImage h r tail → q ≤ firstWeight tail)
    (hzero : ∀ k < r + 1, Rule30Realization.evol x (t0 + h + 1) (i - (k : Int)) = false)
    (hbirth : Rule30Realization.evol x (t0 + h) (i - ((r + 1 : Nat) : Int)) = true) :
    q + 1 ≤ colBlackCount x t0 (i - ((r + 1 : Nat) : Int)) (h + 1) := by
  have htr : transfer false (r + 1) (colPair x t0 i (h + 1)) =
      colPair x t0 (i - ((r + 1 : Nat) : Int)) (h + 1) :=
    transfer_colPair x t0 i (h + 1) (r + 1) false hzero
  have hout : transfer false (r + 1) (colPair x t0 i (h + 1)) =
      (true, Rule30Realization.evol x (t0 + h) (i - ((r + 1 : Nat) : Int) + 1)) ::
        colPair x t0 (i - ((r + 1 : Nat) : Int)) h := by
    rw [htr, colPair, hbirth]
  have hbd := white_birth_word_weight_bound h r q floor
    (colPair_length x t0 i (h + 1)) hout
  rw [htr, firstWeight_colPair] at hbd
  exact hbd

end Ruliology.CellularAutomata.Rule30VacuumHistoryImages
