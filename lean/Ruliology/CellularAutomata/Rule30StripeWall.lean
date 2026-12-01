module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30DrivenLeft

/-!
# Rule 30: columns made of long black runs and short blocks, periodic or not

Say `c` is in `Stripe k` if every white cell of `c` comes less than `2 k` cells after the end of a
black run of at least `9 k` cells (`blackBefore`). So `c` is made of black runs of length at
least `9 k` and blocks of length at most `2 k` between them; the blocks are arbitrary words, and
can contain short black runs. Nothing is periodic. This is the aperiodic form of Theorem V of
the notes (long black runs and short blocks), with the threshold for the masked law.

* `right_of_law`: **the law**, for every right half. If column `i` of any configuration is in
  `Stripe k` from time `t0`, then at every white cell `t` of it, column `i + 1` is `U k c t`: the
  stripes `(white black)^k`, driven by the cells of `c` from the start of the current block up to
  `t`, read at their first cell (`drive`, `stripes`). The kit's
  `Rule30FiniteBlackRuns.black_shield` puts the stripes right of the column after `9 k` black
  cells, whatever the right half was (`stripes_of_black`), and the light cone carries them through
  the block (`drive_rowAt`): the column right of a white cell `t` of the block reads only the
  `2 k` cells right of the column at the start of the block.
* `law_of_evol`: so `c (t + 1) = left t xor (c t || U k c t)`, where `left` is column `i - 1`.
* `evol_of_law`: **conversely**, a `c` in `Stripe k` and a left start whose driven left half
  `Rule30DrivenLeft.L c s` returns `c` through that law give, with any right half, a
  configuration whose column `0` is `c` for ever.
* `stripe_column_iff`: **the equivalence.** Some configuration that is white far to the left has
  a column that is in `Stripe k` from some time on, if and only if some left start that is white
  far to the left, driven by such a wall, satisfies the law at every step.

So for every `k`, "every column of every configuration that is white far to the left has
infinitely many white cells that do not come within `2 k` cells after the end of a black run of
at least `9 k` cells" is equivalent to a statement about a half line beside a prescribed wall. Whether
the classes are empty is open, and nothing here decides it. No certificate is needed: the proof
is the shield and the light cone, for every `k` at once.

The mechanism is the kit's Theorem B′ (`Rule30BlackRunBlocks`, `Rule30FiniteBlackRunBlocks`):
stripes after a long black run, then the trace of column `i + 1` under the block. There it
excludes periodic words `1^r u`, one block `u` at a time, with a finite check for each block.
Here it is used without a period and for every sequence of blocks at once; bounding the blocks
by `2 k` makes the check unnecessary.

Not covered: the classes with long white runs between the blocks (Theorem U of the notes, and
the mixed classes). There the column right of the wall latches black during each white run, and
the start needs an argument about all right halves (in the notes, ancestors of all-white rows)
that has no finite certificate for every block length. The reduction is from Trevor Cappallo's
and Claude's (Anthropic) notes of November 2026 (ledger R22).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30StripeWall

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30FiniteBlackRuns
open Rule30BlackRuns (stepRow)

/-! ### The class -/

/-- The `9 k` cells of `c` before `s` are black (and `s ≥ 9 k`). -/
def blackBefore (k : Nat) (c : Nat → Bool) (s : Nat) : Bool :=
  decide (9 * k ≤ s) && (List.range (9 * k)).all fun j => c (s - 1 - j)

/-- Every white cell of `c` comes less than `2 k` cells after the end of a black run of at least
`9 k` cells. So `c` is made of black runs of length at least `9 k` and blocks of length at most
`2 k` between them, the blocks arbitrary, and nothing is periodic. -/
def Stripe (k : Nat) (c : Nat → Bool) : Prop :=
  ∀ t, c t = false → ∃ s, s ≤ t ∧ t < s + 2 * k ∧ blackBefore k c s = true

/-- The latest `s ≤ t` with `blackBefore k c s` (or `0`). -/
def start (k : Nat) (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if blackBefore k c (t + 1) then t + 1 else start k c t

theorem start_le (k : Nat) (c : Nat → Bool) : ∀ t, start k c t ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    unfold start
    split
    · exact Nat.le_refl _
    · have := start_le k c t; omega

theorem start_max (k : Nat) (c : Nat → Bool) : ∀ t s, s ≤ t → blackBefore k c s = true →
    s ≤ start k c t ∧ blackBefore k c (start k c t) = true
  | 0, s, hs, hb => by
    have : s = 0 := by omega
    subst this; exact ⟨Nat.le_refl _, hb⟩
  | t + 1, s, hs, hb => by
    unfold start
    split
    · rename_i h; exact ⟨hs, h⟩
    · rename_i h
      rcases Nat.lt_or_ge s (t + 1) with hlt | hge
      · exact start_max k c t s (by omega) hb
      · have : s = t + 1 := by omega
        subst this; rw [hb] at h; exact absurd h (by decide)

/-- The stripes: `2 k` cells, white, black, white, black, … . -/
def stripes (k : Nat) : List Bool := (List.range (2 * k)).map fun j => decide (j % 2 = 1)

/-- Drive a row with a word on its left: one step of rule 30 per letter, the row losing its last
cell each time. -/
def drive : List Bool → List Bool → List Bool
  | [], row => row
  | a :: w, row => drive w (stepRow a row)

/-- **The law** for the column right of the wall, at a white cell `t`: the stripes, driven by the
cells of `c` from the start `s` of the current block to `t`, read at their first cell. -/
def U (k : Nat) (c : Nat → Bool) (t : Nat) : Bool :=
  (drive ((List.range (t - start k c t)).map fun j => c (start k c t + j)) (stripes k)).headD false

/-! ### Rows and the light cone -/

theorem rowAt_eq (x : Int → Bool) (t : Nat) : ∀ (n : Nat) (p : Int),
    rowAt x t p n = (List.range n).map fun j : Nat => evol x t (p + (j : Int))
  | 0, p => rfl
  | n + 1, p => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show evol x t p :: rowAt x t (p + 1) n = _
    rw [rowAt_eq x t n (p + 1)]
    congr 1
    · simp
    · apply List.map_congr_left
      intro j _
      show evol x t (p + 1 + (j : Int)) = evol x t (p + ((j + 1 : Nat) : Int))
      congr 1; omega

/-- **The light cone.** `m` steps of the cells right of column `i` are the row `m` cells longer,
driven by column `i`. -/
theorem drive_rowAt (x : Int → Bool) (i : Int) : ∀ (m n s : Nat),
    rowAt x (s + m) (i + 1) n =
      drive ((List.range m).map fun j => evol x (s + j) i) (rowAt x s (i + 1) (n + m))
  | 0, n, s => rfl
  | m + 1, n, s => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show _ = drive ((List.range m).map _) (stepRow (evol x s i) (rowAt x s (i + 1) (n + m + 1)))
    have h := stepRow_rowAt x s (n + m) (i + 1)
    rw [show i + 1 - 1 = i by omega] at h
    rw [h, show s + (m + 1) = s + 1 + m by omega, drive_rowAt x i m n (s + 1)]
    congr 2
    funext j
    show evol x (s + 1 + j) i = evol x (s + (j + 1)) i
    rw [show s + 1 + j = s + (j + 1) by omega]

/-- The `9 k` shield in the form of a row: after `9 k` black cells of column `i`, the `2 k` cells
right of it are the stripes. -/
theorem stripes_of_black (x : Int → Bool) (i : Int) (k s : Nat)
    (h : ∀ j, j < 9 * k → evol x (s + j) i = true) :
    rowAt x (s + 9 * k) (i + 1) (2 * k) = stripes k := by
  have hs := black_shield x i k s h
  rw [rowAt_eq]
  unfold stripes
  apply List.map_congr_left
  intro j hj
  have hj' : j < 2 * k := List.mem_range.mp hj
  by_cases hpar : j % 2 = 1
  · have := (hs (j / 2 + 1) (by omega) (by omega)).2
    rw [decide_eq_true hpar, ← this]
    congr 1; omega
  · have := (hs (j / 2 + 1) (by omega) (by omega)).1
    rw [decide_eq_false hpar, ← this]
    congr 1; omega

theorem length_stepRow (a : Bool) : ∀ row : List Bool, (stepRow a row).length = row.length - 1
  | [] => rfl
  | [_] => rfl
  | b :: c :: rest => by
    show (rule a b c :: stepRow b (c :: rest)).length = _
    rw [List.length_cons, length_stepRow b (c :: rest)]
    simp

theorem blackBefore_spec {k : Nat} {c : Nat → Bool} {s : Nat} (h : blackBefore k c s = true) :
    9 * k ≤ s ∧ ∀ j, j < 9 * k → c (s - 1 - j) = true := by
  unfold blackBefore at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun j hj => h.2 j hj⟩

/-! ### The law of column `i + 1` -/

/-- **The law of column `i + 1`**, for every right half: if column `i` of any configuration is
in `Stripe k` from time `t0`, then at every white cell `t` of it, column `i + 1` is
`U k c t`. -/
theorem right_of_law (k : Nat) (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool)
    (h : Stripe k c) (t : Nat) (hcol : ∀ j, j ≤ t → evol x (t0 + j) i = c j) (ht : c t = false) :
    evol x (t0 + t) (i + 1) = U k c t := by
  obtain ⟨s₀, hs₀t, hs₀k, hb₀⟩ := h t ht
  obtain ⟨hs₀s, hb⟩ := start_max k c t s₀ hs₀t hb₀
  have hst := start_le k c t
  obtain ⟨h9, hblk⟩ := blackBefore_spec hb
  obtain ⟨s, hs⟩ : ∃ s, s = start k c t := ⟨_, rfl⟩
  rw [← hs] at hs₀s hst h9 hblk
  have hstripes := stripes_of_black x i k (t0 + (s - 9 * k)) (fun j hj => by
    rw [Nat.add_assoc, hcol (s - 9 * k + j) (by omega),
      show s - 9 * k + j = s - 1 - (9 * k - 1 - j) by omega]
    exact hblk _ (by omega))
  rw [show t0 + (s - 9 * k) + 9 * k = t0 + s by omega] at hstripes
  have hd := drive_rowAt x i (t - s) (2 * k - (t - s)) (t0 + s)
  rw [show 2 * k - (t - s) + (t - s) = 2 * k by omega, hstripes,
    show t0 + s + (t - s) = t0 + t by omega] at hd
  have hw : ((List.range (t - s)).map fun j => evol x (t0 + s + j) i) =
      (List.range (t - s)).map fun j => c (s + j) := by
    apply List.map_congr_left
    intro j hj
    have := List.mem_range.mp hj
    rw [Nat.add_assoc, hcol (s + j) (by omega)]
  rw [hw] at hd
  unfold U
  rw [← hs, ← hd, show 2 * k - (t - s) = (2 * k - (t - s) - 1) + 1 by omega]
  rfl

/-- **The law.** If column `i` is in `Stripe k` from time `t0`, its next cell is its left
neighbour `xor` (itself or `U`). -/
theorem law_of_evol (k : Nat) (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Stripe k (fun j => evol x (t0 + j) i)) (t : Nat) :
    evol x (t0 + (t + 1)) i = xor (evol x (t0 + t) (i - 1))
      (evol x (t0 + t) i || U k (fun j => evol x (t0 + j) i) t) := by
  show rule (evol x (t0 + t) (i - 1)) (evol x (t0 + t) i) (evol x (t0 + t) (i + 1)) = _
  cases hc : evol x (t0 + t) i with
  | true => cases evol x (t0 + t) (i - 1) <;> cases evol x (t0 + t) (i + 1) <;> rfl
  | false =>
    rw [right_of_law k x i t0 (fun j => evol x (t0 + j) i) h t (fun _ _ => rfl) hc]
    rfl

/-- From time `t0` on, the cells at and left of column `i` are the left half driven by column
`i`. -/
theorem evol_eq_L (x : Int → Bool) (i : Int) (t0 : Nat) : ∀ (k : Nat) (p : Int), p ≤ 0 →
    evol x (t0 + k) (i + p) =
      L (fun k => evol x (t0 + k) i) (fun p => evol x t0 (i + p)) k p
  | 0, p, hp => by
    rcases Int.lt_or_eq_of_le hp with h | h
    · rw [L_zero h]; rfl
    · subst h; rw [L_col0, Int.add_zero]
  | k + 1, p, hp => by
    rcases Int.lt_or_eq_of_le hp with h | h
    · rw [L_succ h, ← evol_eq_L x i t0 k (p - 1) (by omega), ← evol_eq_L x i t0 k p hp,
        ← evol_eq_L x i t0 k (p + 1) (by omega)]
      show rule (evol x (t0 + k) (i + p - 1)) (evol x (t0 + k) (i + p))
        (evol x (t0 + k) (i + p + 1)) = _
      rw [show i + p - 1 = i + (p - 1) by omega, show i + p + 1 = i + (p + 1) by omega]
    · subst h; rw [L_col0, Int.add_zero]

/-- A configuration that is white left of `lo` is white left of `lo - t` after `t` steps. -/
theorem evol_white_left (x : Int → Bool) (lo : Int) (h : ∀ p, p < lo → x p = false) :
    ∀ (t : Nat) (p : Int), p < lo - t → evol x t p = false
  | 0, p, hp => h p (by omega)
  | t + 1, p, hp => by
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = false
    rw [evol_white_left x lo h t (p - 1) (by omega), evol_white_left x lo h t p (by omega),
      evol_white_left x lo h t (p + 1) (by omega)]
    rfl

/-- The configuration with left half `s`, centre cell `c0` and right half `r`. -/
def glue (s : Int → Bool) (c0 : Bool) (r : Int → Bool) (p : Int) : Bool :=
  if p < 0 then s p else if p = 0 then c0 else r p

/-- **The converse.** Let `c` be in `Stripe k` and let the left half driven by `c` from the start
`s` return `c` through the law. Then for every right half `r` the configuration `s`, `c 0`, `r`
evolves, at and left of column `0`, as that driven left half. -/
theorem evol_of_law (k : Nat) (c : Nat → Bool) (s r : Int → Bool) (h : Stripe k c)
    (hlaw : ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || U k c t)) :
    ∀ (t t' : Nat), t' ≤ t → ∀ p : Int, p ≤ 0 → evol (glue s (c 0) r) t' p = L c s t' p
  | 0, t', ht', p, hp => by
    have : t' = 0 := by omega
    subst this
    rcases Int.lt_or_eq_of_le hp with hlt | heq
    · rw [L_zero hlt]; show glue s (c 0) r p = s p; simp [glue, hlt]
    · subst heq; rw [L_col0]; show glue s (c 0) r 0 = c 0; simp [glue]
  | t + 1, t', ht', p, hp => by
    have ih := evol_of_law k c s r h hlaw t
    rcases Nat.lt_or_ge t' (t + 1) with hlt | hge
    · exact ih t' (by omega) p hp
    · have : t' = t + 1 := by omega
      subst this
      show rule (evol (glue s (c 0) r) t (p - 1)) (evol (glue s (c 0) r) t p)
        (evol (glue s (c 0) r) t (p + 1)) = _
      rcases Int.lt_or_eq_of_le hp with hneg | hzero
      · rw [ih t (Nat.le_refl t) (p - 1) (by omega), ih t (Nat.le_refl t) p hp,
          ih t (Nat.le_refl t) (p + 1) (by omega), L_succ hneg]
      · subst hzero
        rw [ih t (Nat.le_refl t) (0 - 1) (by omega), ih t (Nat.le_refl t) 0 (by omega), L_col0,
          L_col0, hlaw t, show (0 : Int) - 1 = -1 by omega]
        cases hc : c t with
        | true => cases L c s t (-1) <;> cases evol (glue s (c 0) r) t (0 + 1) <;> rfl
        | false =>
          have hcol : ∀ j, j ≤ t → evol (glue s (c 0) r) (0 + j) 0 = c j := fun j hj => by
            rw [Nat.zero_add, ih j hj 0 (by omega), L_col0]
          have key := right_of_law k (glue s (c 0) r) 0 0 c h t hcol hc
          rw [Nat.zero_add] at key
          rw [key]
          cases L c s t (-1) <;> rfl

/-! ### The equivalence -/

/-- White left of some position. -/
def LeftFinite (x : Int → Bool) : Prop := ∃ lo : Int, ∀ p, p < lo → x p = false

/-- Some column of some configuration that is white far to the left is in `Stripe k` from some
time on. -/
def StripeColumn (k : Nat) : Prop :=
  ∃ (x : Int → Bool) (i : Int) (t0 : Nat), LeftFinite x ∧ Stripe k (fun j => evol x (t0 + j) i)

/-- Some left start that is white far to the left, driven by a wall `c` in `Stripe k`, returns
`c` through the law: column `-1` of the driven left half is `c (t + 1) xor (c t || U k c t)`. -/
def StripeLaw (k : Nat) : Prop :=
  ∃ (c : Nat → Bool) (s : Int → Bool), LeftFinite s ∧ Stripe k c ∧
    ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || U k c t)

/-- **The equivalence**, for every `k`. -/
theorem stripe_column_iff (k : Nat) : StripeColumn k ↔ StripeLaw k := by
  constructor
  · rintro ⟨x, i, t0, ⟨lo, hlo⟩, hT⟩
    refine ⟨fun j => evol x (t0 + j) i, fun p => evol x t0 (i + p),
      ⟨lo - t0 - i, fun p hp => ?_⟩, hT, fun t => ?_⟩
    · exact evol_white_left x lo hlo t0 (i + p) (by omega)
    · have := law_of_evol k x i t0 hT t
      rw [← evol_eq_L x i t0 t (-1) (by omega), show i + (-1 : Int) = i - 1 by omega]
      exact this
  · rintro ⟨c, s, ⟨lo, hlo⟩, hT, hlaw⟩
    have hcol : ∀ j, evol (glue s (c 0) (fun _ => false)) (0 + j) 0 = c j := fun j => by
      rw [Nat.zero_add, evol_of_law k c s (fun _ => false) hT hlaw j j (Nat.le_refl j) 0 (by omega),
        L_col0]
    refine ⟨glue s (c 0) (fun _ => false), 0, 0, ⟨min lo 0, fun p hp => ?_⟩, ?_⟩
    · have hp0 : p < 0 := by omega
      show glue s (c 0) (fun _ => false) p = false
      simp only [glue, hp0, ↓reduceIte]
      exact hlo p (by omega)
    · have e : (fun j => evol (glue s (c 0) (fun _ => false)) (0 + j) 0) = c := funext hcol
      rw [e]; exact hT

end Rule30StripeWall
end Ruliology.CellularAutomata
