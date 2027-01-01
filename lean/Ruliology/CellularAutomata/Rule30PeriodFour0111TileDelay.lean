module

public import Ruliology.CellularAutomata.Rule30PeriodFour0111TiledBlocks
public import Ruliology.CellularAutomata.Rule30QuantitativeMaskedJen

/-!
# Copies of `0100110` beside `0111` delay the first black reading

Drive a right half `x` by `0111` and read column `1` at the white ticks `4 m`. Let the row start with
`r ≥ 1` copies of the block `0100110` (`Repeat x false r`), and let `y` be the rest of the row.

* `delay`: if the reading of `y` alone is white for its first `n` blocks, then the reading of `x` is
  white for its first `n + 11 r - 3` blocks. This holds for every `r`, every `n` and every rest `y`.
* `delay_never`: if `y` never reads black, then `x` never reads black.
* `first_black_second_white`: when `x` reads black for the first time, site `2` is white.
* `delay_sharp`: the bound is attained for `r = 1, 2, 3, 4`.
* `tiles_bounded`: if the center column of the single black cell repeats `0111` from tick `T` on, the
  row at `T` starts with at most `r` copies, where `44 r < T + 20`.

`Rule30PeriodFour0111TiledBlocks` shows that a copy passes unchanged in front of another copy while
the rest reads white. Here the rest is arbitrary (`pass`). A closed set of 529 windows of 13 sites,
checked by the kernel, bounds the wait once the rest turns black: at least 8 blocks behind any row,
and at least 11 blocks behind a row that starts with one of five six-cell patterns. The first black
reading behind a copy always starts with one of these five patterns, so the 11 blocks add up.

The bound on `r` does not exclude `0111`. Prize Problem 1 remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFour0111TileDelay

open Rule30Jen (rule)
open Rule30Jen (cell)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30Ether (wordAt w0111 drv drv_init drv_col0)
open Rule30Certificates.PeriodFour0111TileCheck (tile)
open Rule30PeriodFour0111TiledBlocks (Block Repeat drop)

set_option autoImplicit false

/-- Column `1` at block `m`, that is at tick `4 m`. -/
def read (x : Nat → Bool) (m : Nat) : Bool := drv (wordAt w0111) x (4 * m) 1

/-- Block `m` is the first one with a black reading. -/
def First (x : Nat → Bool) (m : Nat) : Prop := read x m = true ∧ ∀ i, i < m → read x i = false

theorem exists_first {x : Nat → Bool} {m : Nat} (h : read x m = true) : ∃ n, n ≤ m ∧ First x n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases g : ∃ i, i < m ∧ read x i = true
    · obtain ⟨i, hi, e⟩ := g
      obtain ⟨n, hn, f⟩ := ih i hi e
      exact ⟨n, by omega, f⟩
    · exact ⟨m, Nat.le_refl m, h, fun i hi => by
        cases e : read x i with
        | false => rfl
        | true => exact absurd ⟨i, hi, e⟩ g⟩

/-! ### A copy passes while the rest reads white -/

/-- The seven sites of the block at tick `s` of a period, first site in the lowest bit. -/
def face (s : Nat) : Nat := if s = 0 then 50 else if s = 1 then 95 else if s = 2 then 64 else 97

private theorem face_step (s i : Nat) (hs : s < 4) (hi : i < 7) (q : Bool) (hq : s = 0 → q = false) :
    rule (if i = 0 then wordAt w0111 s else (face s).testBit (i - 1)) ((face s).testBit i)
      (if i = 6 then q else (face s).testBit (i + 1)) = (face ((s + 1) % 4)).testBit i := by
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  · rw [hq rfl]; revert i; decide
  all_goals revert i; cases q <;> decide

private theorem word_mod (t : Nat) : wordAt w0111 t = wordAt w0111 (t % 4) := by
  unfold wordAt; rw [Nat.mod_mod]

private theorem face_last (t : Nat) : (face (t % 4)).testBit 6 = wordAt w0111 t := by
  rw [word_mod]
  have h : t % 4 < 4 := Nat.mod_lt _ (by decide)
  revert h
  generalize t % 4 = s
  revert s
  decide

/-- While the rest `drop x` reads white, the leading block keeps its shape and the rest evolves as if
it stood at the center. -/
theorem pass {x : Nat → Bool} (h : Block x 0 false) {n : Nat}
    (hw : ∀ m, m < n → read (drop x) m = false) (t : Nat) (ht : t ≤ 4 * n) :
    (∀ i, i < 7 → drv (wordAt w0111) x t (i + 1) = (face (t % 4)).testBit i) ∧
    (∀ p, drv (wordAt w0111) x t (7 + p) = drv (wordAt w0111) (drop x) t p) := by
  induction t with
  | zero =>
    constructor
    · intro i hi
      rw [drv_init _ _ _ (by omega)]
      simpa [face, tile] using h i hi
    · intro p
      cases p with
      | zero =>
        rw [drv_col0, drv_init _ _ _ (by omega)]
        exact h 6 (by decide)
      | succ p => rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]; rfl
  | succ t ih =>
    obtain ⟨front, back⟩ := ih (by omega)
    have new : ∀ i, i < 7 → drv (wordAt w0111) x (t + 1) (i + 1) = (face ((t + 1) % 4)).testBit i := by
      intro i hi
      have a : drv (wordAt w0111) x t i =
          if i = 0 then wordAt w0111 (t % 4) else (face (t % 4)).testBit (i - 1) := by
        split
        · next e => rw [e, drv_col0, word_mod]
        · next e =>
          have := front (i - 1) (by omega)
          rwa [show i - 1 + 1 = i by omega] at this
      have b : drv (wordAt w0111) x t (i + 2) =
          if i = 6 then drv (wordAt w0111) (drop x) t 1 else (face (t % 4)).testBit (i + 1) := by
        split
        · next e => rw [e]; exact back 1
        · exact front (i + 1) (by omega)
      rw [show (t + 1) % 4 = (t % 4 + 1) % 4 by omega,
        ← face_step (t % 4) i (Nat.mod_lt _ (by decide)) hi (drv (wordAt w0111) (drop x) t 1) ?_,
        ← a, ← b, ← front i hi]
      · rfl
      · intro z
        have := hw (t / 4) (by omega)
        rwa [read, show 4 * (t / 4) = t by omega] at this
    refine ⟨new, fun p => ?_⟩
    cases p with
    | zero => rw [drv_col0, ← face_last]; exact new 6 (by decide)
    | succ p =>
      change rule (drv (wordAt w0111) x t (7 + p)) (drv (wordAt w0111) x t (7 + (p + 1)))
        (drv (wordAt w0111) x t (7 + (p + 2))) = _
      rw [back, back, back]
      rfl

/-! ### The finite check -/

/-- One tick on 13 sites with boundary cell `b` and outer cell `e`. -/
def tick (b e : Bool) (p : Nat) : Nat :=
  (((p <<< 1) ||| b.toNat) ^^^ (p ||| ((p >>> 1) ||| (e.toNat <<< 12)))) % 8192

/-- One block, four ticks, with the four outer cells. -/
def block (a b c d : Bool) (p : Nat) : Nat :=
  tick true d (tick true c (tick true b (tick false a p)))

/-- The six-cell patterns seen at the first black reading behind a copy. -/
def Late (k : Nat) : Bool := k == 13 || k == 25 || k == 45 || k == 57 || k == 61

/-- Four bits for each window of 13 sites: `0` outside the closed set, otherwise a lower bound on the
number of blocks until a black reading. -/
def table : Nat := 0x600000000000000080300000000000006000000000001000007000000070000000c0000000000000f000000000000000a00000000000000000000000000000000000000000b000008000000000f000000000002000000000c05000000070100000a0000000000000003000000000000090000020000010000000000000000000800000000000000080300000000000006000000000001000009000000070100000c0000000000000f000000000000000000000000000000000f00000000000004000000000f00000f000000000700000000000000000000090700000000010000000000000000000003000000000000080d000200000000000b0000000000000000000000000000000300000000000008000002000000000007000000000000000a00000000000008000000000000000f0000000000000000090000000000000000000000000000000000000000000000000002000000000005000000000100000d0000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000006000000000000000005000000050100000b0000000000000f000000000000000000000200000000000d00000000000004000000000000000f0000000007000000000002000000000005000000070000000c0000000000000003000000000000060b000000000000000000000000000008000000000000000a0000000009000000000000000000000007000000000000000800000000000000030000000000000a060000000001000000000000000000000000000000000000000000000b000000000002000000000005000000070000000d00000000000000030000000000000b0000000000010000000000000000000000000000000000000000000000000006000000000000000009000000000100000c0000000000000f000000000000000000000000000000000f00000000000004000000000f0000000000000000000000000002000000000007000000090100000c00000000000000000000000000000009000200000000000a0000000001000000000000000000000300000000000008000002000000000007000000000000000c0000000000000f030000000000000800000000000100000f0000000000000400000000070100000000000000000000000002000000000005000000070100000c000000000000000000000000000000000002000000000600000000000000040000000000000000000000000000000600000000000000000500000005000000080000000000000f0000000000000000080000000000000000000000000100000000000009000000000000000b0000000000000000000000050000000a000000090000000000000003000000000000060000000000000000000000000000000800000000000000000300000000000006000000000001000007000000070000000f0000000000000f000000000000000000000000000000000000000000000000000000000f010006000000000b000000000002000000000e05000000070100000a00000000000000030000000000000b0000020000010000000000000000000600000000000000000300000000000006000000000001000007000000090000000c0000000000000f00000000000000000a000000000000000000000000010000000000000f00000a0000000007000000000000000000000700000000000100000000000000000000030000000000000800000200000000000d000000000000000000000000000000000000000a000000000002000000000007000000000000000c00000000000000030000000000000f00000000000100000b0000000000000400000000000000000000000000000000000002000000000005000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000005000000000100000c0000000000000f000000000000000000000200000000000900000000000004000000000f0000000000000000000000000002000000000000000000090000000d0000000000000000000000000000000e000000000000000000000000000006000000000000000b000000000c000000000000000000000007000000000000000800000000000000030000000000000f08000000000100000000000000000000000000000000000a000000000f000000000002000000000005000000070000000d0000000000000003000000000000000000000000010000070000000000000000000000000000000300000000000008000000000001000007000000000100000c0000000000000f000000000000000000000000000000000f00000000000004000000000f00000000000000000000000000020000000009050000000f0000000e0000000000000000000000000000000900020000000000080000000001000000000000000000000300000007000006000002000000000009000000000000000c0000000000000f030000000000000800000000000100000f0000000000000400000000090100000000000000000000000002000000000005000000070100000b0000000000000000000000000000000000020000000006000000000000000400000000000000000000000000000006000000000000000005000000070100000c0000000000000f00000000000000000a000000000000000f00000000010004000000000f000000000000000f000000000000000000000000000000000000000c000000000000000000000000000006000000000000000000000000000000000000000000000008030000000b000006000000000001000000000000000000000c0000000000000f030000000000000a00000000000100000000000000000004000000000b0000000000000000000000000002000000000c05000000070100000a0000000000000000000000000000000000020000000000000000000000000600000000000000080000000000000006000000000000000007000000070100000c0000000000000f000000000000000000000000000000000f00000000000004000000000f00000a000000000700000000000000000000000700000000000000000000000000000003000000000000080d00000000000000000000000000000000000000000000000300000000000008000000000000000000000000000000000a00000000000008000000000000000f0000000000000000000000000000000000000000000100000000000000000000000002000000000005000000070100000d0000000000000000000000000000000000020000000000000000000000000400000000000000000000000000000000000000000000000005000000050100000b0000000000000000000000000000000a000200000000000900000000000004000000000000000f000000000700000000000000000000000000000000000000000000000000000003000000000000060b000000000000000900000000000008000000000000000000000000000000000000000000000000070000000700000008000000000000000000000000000000060000000000000000000000000000000000000000000006000000000b000000000002000000000000000000000000000000000000000000030000000000000b0000000000010000000000000000000000000000000000000300000000000006000000000001000000000000000000000c0000000000000f000000000000000000000000000000000000000000000000000000000f0000000000000000000000000002000000000b07000000090100000c00000000000000000000000000000000000200000000000a0000000001000000000000000000000000000000000000000002000000000007000000000000000c00000000000000030000000000000800000000000100000f0000000000000400000000000000000000000000000000000000000000000005000000000000000c000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000600000000000000000000000000010000080000000000000f000000000000000000000000000000000f00000000000004000000000900000000000000000000000000000000000000050000000a00000009000000000000000000000000000000000000000000000000000000000000080000000000000000030000000000000600000000000100000700000007000000080000000000000c0000000000000000000000000000000000000000000000000000000000010006000000000b000000000002000000000a05000000070100000d00000000000000030000000000000b0000020000010000000000000000000800000000000000000300000000000006000000000001000009000000090000000c0000000000000f00000000000000000f000000000000000000000000010000000000000f00000f0000000000000000000000000000000b00000000000100000000000000000000000000000000000800000200000000000a000000000000000000000000000000000000000a000000000002000000000007000000000000000800000000000000030000000000000f0000000000010000090000000000000400000000000000000000000000000000000002000000000005000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000006000000000000000000000000000100000a0000000000000f000000000000000000000200000000000900000000000004000000000f0000000000000000000000000002000000000000000000090000000d0000000000000000000000000000000e0000000000000000000000000000060000000000000008000000000a000000000000000000000007000000000000000a00000000000000030000000000000f080000000001000000000000000000000000000000000008000000000f000000000002000000000005000000070000000d0000000000000003000000000000000000000000010000070000000000000000000000000000000300000000000006000000000001000007000000000100000c0000000000000f000000000000000000000000000000000f00000000000004000000000f0000000000000000000000000000000000000b05000000000000000c00000000000000000000000000000009000200000000000a0000000001000000000000000000000300000007000006000002000000000007000000000000000c0000000000000f030000000000000800000000000100000f00000000000004000000000b0100000000000000000000000002000000000005000000070100000d0000000000000000000000000000000000020000000006000000000000000400000000000000000000000000000006000000000000000005000000070100000c0000000000000f00000000000000000f000000000000000f00000000010004000000000f0000000000000009000000000000000000000000000000000000000b00000000000000000000000000000600000000000000000000

def rank (p : Nat) : Nat := (table >>> (4 * p)) % 16

def bools : List Bool := [false, true]

/-- A step from a window of rank `d` reads black only for `d = 1`, with a pattern in `Late`, and
otherwise lands in the set with rank at least `d - 1`. -/
def good (d q : Nat) : Bool :=
  if q % 2 = 1 then d == 1 && Late (q % 64) else 0 < rank q && d ≤ rank q + 1

def closed (p : Nat) : Bool :=
  rank p == 0 || bools.all fun a => bools.all fun b => bools.all fun c => bools.all fun d =>
    good (rank p) (block a b c d p)

/-- The block followed by a six-cell pattern `k`. -/
def start (k : Nat) : Bool :=
  k % 2 == 0 || (8 ≤ rank (50 + 128 * k) && (!Late k || 11 ≤ rank (50 + 128 * k)))

theorem closed_check : ((List.range 128).all fun i => (List.range 64).all fun j =>
    closed (64 * i + j)) = true := by decide +kernel

theorem start_check : ((List.range 64).all start) = true := by decide +kernel

private theorem closed_all (p : Nat) (hp : p < 8192) : closed p = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp closed_check (p / 64)
    (List.mem_range.mpr (by omega))) (p % 64) (List.mem_range.mpr (by omega))
  rwa [show 64 * (p / 64) + p % 64 = p by omega] at h

/-- `p` holds the first 13 sites at tick `t`. -/
def Window (x : Nat → Bool) (t p : Nat) : Prop :=
  p < 8192 ∧ ∀ i, i < 13 → p.testBit i = drv (wordAt w0111) x t (i + 1)

theorem tick_sound {x : Nat → Bool} {t p : Nat} (h : Window x t p) :
    Window x (t + 1) (tick (wordAt w0111 t) (drv (wordAt w0111) x t 14) p) := by
  refine ⟨Nat.mod_lt _ (by decide), fun i hi => ?_⟩
  have top : i + 1 = 13 → p.testBit (i + 1) = false := fun e =>
    Nat.testBit_lt_two_pow (by rw [e]; exact h.1)
  have r : (p.testBit (i + 1) || ((drv (wordAt w0111) x t 14).toNat <<< 12).testBit i) =
      drv (wordAt w0111) x t (i + 2) := by
    rw [Nat.testBit_shiftLeft]
    by_cases e : i = 12
    · subst e; rw [top rfl]; cases drv (wordAt w0111) x t 14 <;> simp
    · rw [h.2 (i + 1) (by omega)]; simp [show ¬ 12 ≤ i by omega]
  rw [tick, show (8192 : Nat) = 2 ^ 13 by decide, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.add_comm 1 i, r, h.2 i hi]
  change _ = rule (drv (wordAt w0111) x t i) _ _
  cases i with
  | zero => rw [drv_col0]; cases wordAt w0111 t <;> simp [rule]
  | succ i =>
    rw [← h.2 i (by omega)]
    simp [rule, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]

theorem block_sound {x : Nat → Bool} {n p : Nat} (h : Window x (4 * n) p) :
    ∃ a b c d, Window x (4 * (n + 1)) (block a b c d p) := by
  have w (i : Nat) : wordAt w0111 (4 * n + i) = wordAt w0111 i := by
    unfold wordAt; rw [show (4 * n + i) % 4 = i % 4 by omega]
  have h1 := tick_sound h
  have h2 := tick_sound h1
  have h3 := tick_sound h2
  have h4 := tick_sound h3
  rw [show wordAt w0111 (4 * n) = false from w 0] at h1 h2 h3 h4
  rw [show wordAt w0111 (4 * n + 1) = true from w 1] at h2 h3 h4
  rw [show wordAt w0111 (4 * n + 1 + 1) = true from w 2] at h3 h4
  rw [show wordAt w0111 (4 * n + 1 + 1 + 1) = true from w 3] at h4
  exact ⟨_, _, _, _, h4⟩

theorem mem_bools (a : Bool) : a ∈ bools := by cases a <;> decide

private theorem window_read {x : Nat → Bool} {n p : Nat} (h : Window x (4 * n) p) :
    read x n = decide (p % 2 = 1) := by
  rw [read, ← h.2 0 (by decide), Nat.testBit_zero]

/-- From a window of positive rank `d`, the next black reading comes after at least `d` blocks and
shows a pattern in `Late`. -/
theorem wait {x : Nat → Bool} (m : Nat) : ∀ {n p : Nat}, Window x (4 * n) p → 0 < rank p →
    read x (n + m + 1) = true → (∀ i, i < m → read x (n + i + 1) = false) →
    rank p ≤ m + 1 ∧ ∃ q, Window x (4 * (n + m + 1)) q ∧ Late (q % 64) = true := by
  induction m with
  | zero =>
    intro n p h pos hit _
    obtain ⟨a, b, c, d, g⟩ := block_sound h
    have e := closed_all p h.1
    rw [window_read g, decide_eq_true_eq] at hit
    rw [closed, Bool.or_eq_true, beq_iff_eq] at e
    have e := e.resolve_left (by omega)
    have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e a
      (mem_bools a)) b (mem_bools b)) c (mem_bools c)) d (mem_bools d)
    rw [good, ite_eq_left hit, Bool.and_eq_true, beq_iff_eq] at e
    exact ⟨by omega, _, g, e.2⟩
  | succ m ih =>
    intro n p h pos hit white
    obtain ⟨a, b, c, d, g⟩ := block_sound h
    have e := closed_all p h.1
    have w := white 0 (by omega)
    rw [Nat.add_zero, window_read g, decide_eq_false_iff_not] at w
    rw [closed, Bool.or_eq_true, beq_iff_eq] at e
    have e := e.resolve_left (by omega)
    have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e a
      (mem_bools a)) b (mem_bools b)) c (mem_bools c)) d (mem_bools d)
    rw [good, ite_eq_right w, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
    have k := ih g e.1 (by rwa [show n + 1 + m + 1 = n + (m + 1) + 1 by omega])
      (fun i hi => by
        rw [show n + 1 + i + 1 = n + (i + 1) + 1 by omega]; exact white (i + 1) (by omega))
    rw [show n + 1 + m + 1 = n + (m + 1) + 1 by omega] at k
    exact ⟨by omega, k.2⟩

/-! ### The delay -/

/-- The first six sites at block `m` form a pattern in `Late`. -/
def LateAt (x : Nat → Bool) (m : Nat) : Prop :=
  ∃ q, Late q = true ∧ q < 64 ∧ ∀ i, i < 6 → q.testBit i = drv (wordAt w0111) x (4 * m) (i + 1)

/-- A number below `2 ^ n` with prescribed bits. -/
theorem exists_bits (f : Nat → Bool) (n : Nat) :
    ∃ q, q < 2 ^ n ∧ ∀ i, i < n → q.testBit i = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨q, hq, h⟩ := ih
    refine ⟨2 ^ n * (f n).toNat + q, ?_, fun i hi => ?_⟩
    · rw [Nat.pow_succ]; cases f n <;> simp <;> omega
    · rw [Nat.testBit_two_pow_mul_add _ hq]
      split
      · next g => exact h i g
      · rw [show i = n by omega, Nat.sub_self]; cases f n <;> rfl

private theorem eq_of_bits {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i, i < n → a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i < n
  · exact h i g
  · have le : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb le)]

/-- One leading copy: the first black reading needs one of the rest, at least 8 blocks earlier, and
at least 11 blocks earlier if the rest then shows a pattern in `Late`. -/
theorem one {x : Nat → Bool} (h : Block x 0 false) {m : Nat} (hm : First x m) :
    ∃ n, First (drop x) n ∧ n + 8 ≤ m ∧ LateAt x m ∧ (LateAt (drop x) n → n + 11 ≤ m) := by
  have hit : ∃ i, i ≤ m ∧ read (drop x) i = true := by
    apply Classical.byContradiction
    intro none
    have w : ∀ i, i < m → read (drop x) i = false := fun i hi => by
      cases e : read (drop x) i with
      | false => rfl
      | true => exact absurd ⟨i, by omega, e⟩ none
    have a := (pass h w (4 * m) (Nat.le_refl _)).1 0 (by decide)
    rw [show 4 * m % 4 = 0 by omega] at a
    have b := hm.1
    rw [read] at b
    rw [b] at a
    exact absurd a (by decide)
  obtain ⟨i, hi, e⟩ := hit
  obtain ⟨n, hn, f⟩ := exists_first e
  obtain ⟨front, back⟩ := pass h f.2 (4 * n) (Nat.le_refl _)
  rw [show 4 * n % 4 = 0 by omega] at front
  obtain ⟨k, hk, bits⟩ := exists_bits (fun i => drv (wordAt w0111) (drop x) (4 * n) (i + 1)) 6
  have win : Window x (4 * n) (50 + 128 * k) := by
    refine ⟨by omega, fun i hi => ?_⟩
    rw [Nat.add_comm, show (128 : Nat) = 2 ^ 7 by decide,
      Nat.testBit_two_pow_mul_add _ (show 50 < 2 ^ 7 by decide)]
    split
    · next g => exact (front i g).symm
    · rw [bits (i - 7) (by omega), ← back]
      congr 1; omega
  have odd : k % 2 = 1 := by
    have a := bits 0 (by decide)
    have b := f.1
    rw [read] at b
    rw [Nat.testBit_zero, b] at a
    exact of_decide_eq_true a
  have s := List.all_eq_true.mp start_check k (List.mem_range.mpr hk)
  rw [start, Bool.or_eq_true, beq_iff_eq] at s
  have s := s.resolve_left (by omega)
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq] at s
  have lt : n < m := by
    apply Nat.lt_of_le_of_ne (by omega)
    intro e
    have a := front 0 (by decide)
    have b := hm.1
    rw [read, ← e] at b
    rw [b] at a
    exact absurd a (by decide)
  obtain ⟨d, q, hq, late⟩ := wait (m - n - 1) win (by omega)
    (by rw [show n + (m - n - 1) + 1 = m by omega]; exact hm.1)
    (fun i hi => hm.2 _ (by omega))
  rw [show n + (m - n - 1) + 1 = m by omega] at hq
  refine ⟨n, f, by omega, ⟨q % 64, late, Nat.mod_lt _ (by decide), fun i hi => ?_⟩, ?_⟩
  · rw [show (64 : Nat) = 2 ^ 6 by decide, Nat.testBit_mod_two_pow, ← hq.2 i (by omega)]
    simp [hi]
  · rintro ⟨c, lc, hc, bc⟩
    have e : c = k := eq_of_bits (n := 6) hc hk fun i hi => by rw [bc i hi, bits i hi]
    rw [e] at lc
    have := s.2.resolve_left (by rw [lc]; decide)
    omega

/-- What follows `r` blocks of seven sites. -/
def rest (x : Nat → Bool) (r p : Nat) : Bool := x (7 * r + p)

private theorem Repeat.tail {x : Nat → Bool} {r : Nat} (h : Repeat x false (r + 1)) :
    Repeat (drop x) false r := by
  intro j hj i hi
  have := h (j + 1) (by omega) i hi
  rw [← this, drop]
  congr 1; omega

private theorem chain (r : Nat) : ∀ {x : Nat → Bool}, Repeat x false (r + 1) → ∀ {m : Nat},
    First x m → LateAt x m ∧ ∃ n, First (rest x (r + 1)) n ∧ n + 11 * r + 8 ≤ m := by
  induction r with
  | zero =>
    intro x h m hm
    obtain ⟨n, f, d, l, _⟩ := one (h 0 (by decide)) hm
    exact ⟨l, n, f, by omega⟩
  | succ r ih =>
    intro x h m hm
    obtain ⟨n, f, _, l, d⟩ := one (h 0 (by omega)) hm
    obtain ⟨l', k, g, e⟩ := ih (Repeat.tail h) f
    refine ⟨l, k, ?_, by have := d l'; omega⟩
    have same : rest (drop x) (r + 1) = rest x (r + 1 + 1) := by
      funext p; unfold rest drop; congr 1; omega
    rwa [same] at g

/-- **The delay.** Behind `r ≥ 1` copies, a rest that reads white for `n` blocks gives a row that
reads white for `n + 11 r - 3` blocks. -/
theorem delay {x : Nat → Bool} {r n : Nat} (hr : 0 < r) (h : Repeat x false r)
    (hw : ∀ m, m < n → read (rest x r) m = false) :
    ∀ m, m < n + 11 * r - 3 → read x m = false := by
  intro m hm
  cases e : read x m with
  | false => rfl
  | true =>
    obtain ⟨k, hk, f⟩ := exists_first e
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨_, j, g, d⟩ := chain s h f
    have := hw j (by omega)
    rw [g.1] at this
    exact absurd this (by decide)

/-- A rest that never reads black keeps the whole row white at every reading. -/
theorem delay_never {x : Nat → Bool} {r : Nat} (hr : 0 < r) (h : Repeat x false r)
    (hw : ∀ m, read (rest x r) m = false) (m : Nat) : read x m = false :=
  delay (n := m + 1) hr h (fun i _ => hw i) m (by omega)

/-- At the first black reading behind a copy, site `2` is white. -/
theorem first_black_second_white {x : Nat → Bool} (h : Block x 0 false) {m : Nat} (hm : First x m) :
    drv (wordAt w0111) x (4 * m) 2 = false := by
  obtain ⟨_, _, _, ⟨q, l, hq, b⟩, _⟩ := one h hm
  rw [← b 1 (by decide)]
  clear b
  revert l
  revert q
  decide

/-- The packed row of `r` copies followed by `z`. -/
def copies (r z : Nat) : Nat := r.rec z fun _ a => 50 + 128 * a

/-- Packed rows whose first black reading comes at block `m`. -/
def firstAt (m a : Nat) : Bool :=
  (List.range m).all (fun i => (Rule30DrivenPrefix.packed (wordAt w0111) a (4 * i)).testBit 0 == false) &&
    (Rule30DrivenPrefix.packed (wordAt w0111) a (4 * m)).testBit 0

/-- The bound `11 r - 3` is attained for one to four copies, by rests that start black. -/
theorem delay_sharp : ∀ e ∈ [(1, 17), (2, 17), (3, 2169231), (4, 467249)],
    First (rowOfNat (copies e.1 e.2)) (11 * e.1 - 3) := by
  have key : ∀ e ∈ [(1, 17), (2, 17), (3, 2169231), (4, 467249)],
      firstAt (11 * e.1 - 3) (copies e.1 e.2) = true := by decide +kernel
  intro e he
  have k := key e he
  have s (t : Nat) := Rule30DrivenPrefix.packed_sound (wordAt w0111) (rowOfNat (copies e.1 e.2))
    (copies e.1 e.2) (fun _ => rfl) t 0
  rw [firstAt, Bool.and_eq_true, List.all_eq_true] at k
  refine ⟨by rw [read, ← s]; exact k.2, fun i hi => ?_⟩
  rw [read, ← s]
  exact beq_iff_eq.mp (k.1 i (List.mem_range.mpr hi))

/-! ### The single black cell -/

/-- Beside a center that repeats `0111` from tick `T` on, the right half is the driven one. -/
theorem driven (T : Nat) (tail : ∀ s, cell (T + s) 0 = decide (s % 4 ≠ 0)) : ∀ t p : Nat,
    drv (wordAt w0111) (fun p => cell T (p : Int)) t p = cell (T + t) (p : Int) := by
  have w (t : Nat) : wordAt w0111 t = cell (T + t) 0 := by
    rw [tail, word_mod]
    have h : t % 4 < 4 := Nat.mod_lt _ (by decide)
    revert h
    generalize t % 4 = s
    revert s
    decide
  intro t
  induction t with
  | zero =>
    intro p
    cases p with
    | zero => rw [drv_col0]; exact w 0
    | succ p => exact drv_init _ _ _ (by omega)
  | succ t ih =>
    intro p
    cases p with
    | zero => rw [drv_col0]; exact w (t + 1)
    | succ p =>
      change rule (drv _ _ t p) (drv _ _ t (p + 1)) (drv _ _ t (p + 2)) =
        rule (cell (T + t) (((p + 1 : Nat) : Int) - 1)) (cell (T + t) ((p + 1 : Nat) : Int))
          (cell (T + t) (((p + 1 : Nat) : Int) + 1))
      rw [ih, ih, ih, show ((p + 1 : Nat) : Int) - 1 = (p : Int) by omega,
        show ((p + 1 : Nat) : Int) + 1 = ((p + 2 : Nat) : Int) by omega]

/-- **At most `(T + 20) / 44` copies.** If the center column of the single black cell repeats `0111`
from tick `T` on and the row at `T` starts, right of the center, with `r` copies of `0100110`, then
`44 r < T + 20`. -/
theorem tiles_bounded (T : Nat) (tail : ∀ s, cell (T + s) 0 = decide (s % 4 ≠ 0)) {r : Nat}
    (h : Repeat (fun p => cell T (p : Int)) false r) : 44 * r < T + 20 := by
  apply Classical.byContradiction
  intro big
  have white := delay (n := 0) (by omega) h (fun m hm => absurd hm (Nat.not_lt_zero m))
  have mask : Rule30QuantitativeMaskedJen.AlignedMask T 0 (fun i => decide (i ≠ 0)) (fun _ => true)
      (fun n => cell (T + 4 * n) 1) := by
    have center (n i : Nat) (fit : i < 4) : cell (T + 4 * n + i) 0 = decide (i ≠ 0) := by
      rw [Nat.add_assoc, tail, show (4 * n + i) % 4 = i by omega]
    refine ⟨center, fun n i fit => ?_⟩
    rw [Rule30MaskedJen.orCol, center n i fit]
    by_cases zero : i = 0
    · subst i; simp
    · simp [zero]
  obtain ⟨j, _, hj, ne⟩ := Rule30QuantitativeMaskedJen.defect_window mask 0 1 (by decide)
  unfold Rule30QuantitativeMaskedJen.allowance at hj
  have at0 (m : Nat) (hm : m < 0 + 11 * r - 3) : cell (T + 4 * m) 1 = false := by
    have := white m hm
    rw [read, driven T tail] at this
    exact this
  apply ne
  change cell (T + 4 * j) 1 = cell (T + 4 * (j + 1)) 1
  rw [at0 j (by omega), at0 (j + 1) (by omega)]

end Ruliology.CellularAutomata.Rule30PeriodFour0111TileDelay
