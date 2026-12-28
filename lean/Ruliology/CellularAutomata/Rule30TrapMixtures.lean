module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Certificates.TrapPatterns
public import Ruliology.CellularAutomata.Rule30Certificates.TrapBlocks

/-!
# 148 patterns in any order after one entry word, and 698 patterns between black runs

For every column of every configuration with a leftmost black cell, so also for the center column of the single black cell:

* `mixtures_never_periodic`: the column reads one of three `entries` once and then blocks `word^n joint` of `family`, in any
  order and with any numbers `n ≥ low` of copies. Then it is not eventually periodic. The `family` has 148 blocks. The entries
  are 44 black cells, the word `calm` of 293 cells with no run longer than five, and the word `brief` of 175 cells with no run
  longer than seven. Each of them forces the ten nearest cells to the right from every right side.
* `mixtures_have_short_runs`: no sequence of these blocks has six equal cells in a row. So a long run is needed neither at the
  beginning nor later.
* `pieces_never_periodic`: from some time on, every white cell of the column lies in a piece that begins right after a run of
  `wait m ≤ 62` black cells and copies one of 698 patterns. Then the column is not eventually periodic. The pattern can change
  at every such run, and the pieces can have any lengths. `no_0011_after_black`: 44 black cells are never followed by
  `0011` for ever.

The method is in `Rule30PrefixTraps`: the possible first cells to the right are followed tick by tick, without a fixed strip width.

Compare `Rule30ShieldDiodeMixtures` and `Rule30LongRunTails`, where long runs come back in every block, `Rule30CrystalReset`, where
a reset word forces one cell and long white runs follow, and `Rule30TwoBlockMixtures`, with two blocks and no entry word.
The numbers 148 and 698 are what a search found. The patterns `0011`, `0001` and `0111` are only in the statement about pieces.
Whether the center column ever reads such a tail is not known.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TrapMixtures

open Rule30Jen (EventuallyPeriodic)
open Rule30Realization (evol)
open Rule30PrefixTraps

/-- Three words that force the ten nearest cells to the right from every right side. -/
def entries : List (List Bool) := [List.replicate 44 true, calm, brief]

theorem black_hub : leads false hub [1] (List.replicate 44 true) blackPath = true := by decide +kernel

theorem entries_open : ∀ u ∈ entries, ∃ path, leads false hub [1] u path = true :=
  List.forall_mem_cons.mpr ⟨⟨blackPath, black_hub⟩, List.forall_mem_cons.mpr ⟨⟨calmPath, calm_opens⟩,
    List.forall_mem_cons.mpr ⟨⟨briefPath, brief_opens⟩, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

/-- From tick `T` on, `f` reads blocks of `family` in some order: every beginning of it is a beginning of such a sequence. -/
def ReadsBlocks (f : Nat → Bool) (T : Nat) : Prop :=
  ∀ N, ∃ l : List (Block × Nat), (∀ b ∈ l, b.1 ∈ family ∧ b.1.low ≤ b.2) ∧ N ≤ (mix l).length ∧
    ∀ j, j < N → f (T+j) = (mix l).getD j false

/-- **One entry word, then 148 blocks in any order.** -/
theorem mixtures_never_periodic {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    {u : List Bool} (hu : u ∈ entries) (q : Nat) (first : ∀ j, j < u.length → evol x (q+j) i = u.getD j false)
    (blocks : ReadsBlocks (fun t => evol x t i) (q+u.length)) : ¬ EventuallyPeriodic fun t => evol x t i := by
  rintro ⟨T, P, hP, per⟩
  obtain ⟨path, start⟩ := entries_open u hu
  exact no_period_of_blocks family_good start hlo hzero i q first blocks ⟨P, T, hP, per⟩

/-- The same for the center column of the single black cell. -/
theorem mixtures_center {u : List Bool} (hu : u ∈ entries) (q : Nat) (first : ∀ j, j < u.length → Rule30Prize.center (q+j) = u.getD j false)
    (blocks : ReadsBlocks Rule30Prize.center (q+u.length)) : ¬ EventuallyPeriodic Rule30Prize.center := by
  have e : (fun t => evol Rule30Realization.seed t 0) = Rule30Prize.center := funext fun t => Rule30Realization.evol_seed t 0
  rw [← e]
  refine mixtures_never_periodic (lo := 0) (by decide) (fun p hp => ?_) 0 hu q (fun j hj => ?_) (by rw [e]; exact blocks)
  · simp [Rule30Realization.seed]; omega
  · rw [← first j hj]; exact Rule30Realization.evol_seed _ _

theorem family_short : ∀ B ∈ family, B.short 5 = true := by decide +kernel

/-- **No long runs.** No sequence of the blocks has six equal cells in a row. -/
theorem mixtures_have_short_runs {l : List (Block × Nat)} (all : ∀ b ∈ l, b.1 ∈ family ∧ b.1.low ≤ b.2) (k : Nat)
    (hk : k + 6 ≤ (mix l).length) (c : Bool) : ¬ ∀ j, j < 6 → (mix l).getD (k+j) false = c := by
  obtain ⟨r, h⟩ := short_mix family_short 0 all
  exact lim_spec (by decide) h k hk c

/-- `calm` has no six equal cells in a row, and `brief` no eight. -/
theorem entries_have_short_runs : (∀ k c, k + 6 ≤ calm.length → ¬ ∀ j, j < 6 → calm.getD (k+j) false = c) ∧
    ∀ k c, k + 8 ≤ brief.length → ¬ ∀ j, j < 8 → brief.getD (k+j) false = c := by
  have a : (lim 5 (true, 0) calm).isSome = true := by decide +kernel
  have b : (lim 7 (true, 0) brief).isSome = true := by decide +kernel
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.mp a
  obtain ⟨_, b⟩ := Option.isSome_iff_exists.mp b
  exact ⟨fun k c hk => lim_spec (by decide) a k hk c, fun k c hk => lim_spec (by decide) b k hk c⟩

/-- From tick `T` on, every white cell of `f` lies in a piece that begins right after a run of `wait m` black cells and copies a
pattern of `patterns`, repeated, from one of its entries `(s, m)`. -/
def ReadsPieces (f : Nat → Bool) (T : Nat) : Prop :=
  ∀ t, T ≤ t → f t = false → ∃ C ∈ patterns, ∃ s m, (s, m) ∈ C.starts ∧ ∃ q k, t = q+wait m+k ∧
    (∀ j, j < wait m → f (q+j) = true) ∧ ∀ j, j ≤ k → f (q+wait m+j) = C.color (s+j)

/-- **Pieces of 698 patterns between black runs.** -/
theorem pieces_never_periodic {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) (T : Nat)
    (pieces : ReadsPieces (fun t => evol x t i) T) : ¬ EventuallyPeriodic fun t => evol x t i := by
  rintro ⟨U, P, hP, per⟩
  exact no_period_of_pieces patterns_good hlo hzero i T pieces ⟨P, U, hP, per⟩

/-- No black run in `pieces_never_periodic` has to be longer than 62 cells. -/
theorem wait_le {C : Cert} (hC : C ∈ patterns) {s m : Nat} (h : (s, m) ∈ C.starts) : wait m ≤ 62 := by
  have seven := ((Cert.good_spec (patterns_good C hC)).2.2.2.2 _ h).2.1
  have all : ∀ m, m < 8 → wait m ≤ 62 := by decide
  exact all m (Nat.lt_succ_of_le seven)

/-- Example: no column reads 44 black cells and then `0011` for ever. -/
theorem no_0011_after_black {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) (q : Nat)
    (black : ∀ j, j < 44 → evol x (q+j) i = true) : ¬ ∀ j, evol x (q+44+j) i = [false, false, true, true].getD (j % 4) false := by
  intro h
  refine pieces_never_periodic hlo hzero i (q+44) (fun t ht _ => ?_) ⟨q+44, 4, by decide, fun t ht => ?_⟩
  · have mem : ∃ C ∈ patterns, C.word = [false, false, true, true] ∧ (0, 5) ∈ C.starts := by decide +kernel
    obtain ⟨C, hC, w, s⟩ := mem
    refine ⟨C, hC, 0, 5, s, q, t-(q+44), ?_, black, fun j _ => ?_⟩
    · have : wait 5 = 44 := rfl
      omega
    · rw [Cert.color, w, Nat.zero_add]; exact h j
  · obtain ⟨j, rfl⟩ : ∃ j, t = q+44+j := ⟨t-(q+44), by omega⟩
    show evol x (q+44+j+4) i = evol x (q+44+j) i
    rw [Nat.add_assoc (q+44), h, h, Nat.add_mod_right]

end Ruliology.CellularAutomata.Rule30TrapMixtures
