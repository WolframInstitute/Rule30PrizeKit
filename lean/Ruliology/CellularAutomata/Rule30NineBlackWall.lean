module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30DrivenLeft

/-!
# Rule 30: columns whose black runs all have length at least nine, periodic or not

`Rule30BlackRuns` and `Rule30FiniteBlackRuns` show that nine black cells in a column fix the two
cells to their right (`nine_black`), and use this to exclude eventually periodic columns whose
black runs have length at least 9. This module drops the period. It turns the class of all such
columns into a statement about the left half alone, for every configuration that is white far to
the left.

Say a sequence `c` is *nine-black* (`Nine c`) if it starts with nine black cells and every black
run of `c` that ends has length at least 9. White runs are arbitrary, and nothing is periodic.

* `law_of_evol`: **the right half drops out.** If column `i` of any configuration is nine-black
  from time `t0`, then at every later step
  `c (k + 1) = left k xor (c k || !c (k - 1))`, where `left` is column `i - 1`. At a white cell of
  column `i`, column `i + 1` is white if the cell before was black and black otherwise
  (`right_of_evol`), whatever the right half is.
* `left_of_evol`: so column `i - 1` is a function of column `i`:
  `left k = c (k + 1) xor (c k || !c (k - 1))`.
* `evol_of_law`: **conversely**, let `c` be nine-black, let `s` be any start of the left half,
  and suppose the driven left half `Rule30DrivenLeft.L c s` returns `c` through that law. Then for
  every right half `r`, the configuration `s`, `c 0`, `r` has column `0` equal to `c` for ever.
* `nine_black_column_iff`: **the equivalence.** Some configuration that is white far to the left
  has a column that is nine-black from some time on, if and only if some left start that is white
  far to the left, driven by some nine-black wall `c`, satisfies the law at every step.

So "every column of every configuration with a leftmost black cell has infinitely many black runs
of length at most 8, or no block of nine black cells after some time" is equivalent to a statement
about a half line beside a wall: the wall is black during the black runs and white during the
white runs, and column `-1` must read `0^(r-1) 1` on a black run of length `r`, then `1` on a
white run of length 1 and `0 1^(w-2) 0` on a white run of length `w ≥ 2`. The eventually periodic
members of the class are excluded by `Rule30FiniteBlackRuns`; whether the class is empty is open,
and nothing here decides it.

**Proof.** `Rule30FiniteBlackRuns.col_in_white_run'` gives column `i + 1` on a white run that
follows nine black cells. A black cell of column `i` masks column `i + 1`, so only white cells
need it. For the converse, the law keeps column `0` equal to `c` through each black run for any
right half, the nine black cells then fix column `1` on the white run after it, and so on by
induction on time.

The reduction is from Trevor Cappallo's and Claude's (Anthropic) notes of November 2026, where it
is the black-run case of a family of such reductions; the right-half step is the kit's.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30NineBlackWall

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30FiniteBlackRuns

/-! ### Nine-black sequences -/

/-- `c` starts with nine black cells, and every black run of `c` that ends has length at least 9:
a black cell followed by a white one has eight black cells before it. -/
def Nine (c : Nat → Bool) : Prop :=
  (∀ s, s < 9 → c s = true) ∧
    ∀ u, c (u + 8) = true → c (u + 9) = false → ∀ s, s < 9 → c (u + s) = true

/-- Every white cell of a nine-black sequence lies in a white run that starts right after nine
black cells. -/
theorem white_run_start {c : Nat → Bool} (h : Nine c) : ∀ t, c t = false →
    ∃ u, u + 9 ≤ t ∧ (∀ s, s < 9 → c (u + s) = true) ∧ ∀ j, j ≤ t - (u + 9) → c (u + 9 + j) = false
  | 0, h0 => by rw [h.1 0 (by omega)] at h0; exact absurd h0 (by decide)
  | t + 1, ht => by
    cases hc : c t with
    | true =>
      have h8 : 8 ≤ t := by
        rcases Nat.lt_or_ge t 8 with hlt | hge
        · rw [h.1 (t + 1) (by omega)] at ht; exact absurd ht (by decide)
        · exact hge
      refine ⟨t - 8, by omega, h.2 (t - 8) (by rw [show t - 8 + 8 = t by omega]; exact hc)
        (by rw [show t - 8 + 9 = t + 1 by omega]; exact ht), fun j hj => ?_⟩
      rw [show t - 8 + 9 + j = t + 1 by omega]; exact ht
    | false =>
      obtain ⟨u, hu, h9, hw⟩ := white_run_start h t hc
      refine ⟨u, by omega, h9, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (t + 1 - (u + 9)) with hlt | hge
      · exact hw j (by omega)
      · rw [show u + 9 + j = t + 1 by omega]; exact ht

/-- In that run, the cell before `t` is black exactly at the first white cell. -/
theorem white_run_prev {c : Nat → Bool} (h : Nine c) (t : Nat) (ht : c t = false) :
    ∃ u, u + 9 ≤ t ∧ (∀ s, s < 9 → c (u + s) = true) ∧
      (∀ j, j ≤ t - (u + 9) → c (u + 9 + j) = false) ∧ decide (t - (u + 9) ≠ 0) = !c (t - 1) := by
  obtain ⟨u, hu, h9, hw⟩ := white_run_start h t ht
  refine ⟨u, hu, h9, hw, ?_⟩
  rcases Nat.eq_zero_or_pos (t - (u + 9)) with h0 | hpos
  · have := h9 8 (by omega)
    rw [h0, show t - 1 = u + 8 by omega, this]; rfl
  · have := hw (t - (u + 9) - 1) (by omega)
    rw [show t - 1 = u + 9 + (t - (u + 9) - 1) by omega, this]
    have hne : t - (u + 9) ≠ 0 := by omega
    simp [hne]

/-! ### From a configuration to the law -/

/-- **The right half drops out.** If column `i` is nine-black from time `t0`, then at each of its
white cells column `i + 1` is white if the cell before was black, and black otherwise. -/
theorem right_of_evol (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Nine (fun k => evol x (t0 + k) i)) (k : Nat) (hk : evol x (t0 + k) i = false) :
    evol x (t0 + k) (i + 1) = !evol x (t0 + (k - 1)) i := by
  obtain ⟨u, hu, h9, hw, hprev⟩ := white_run_prev h k hk
  have key := (col_in_white_run' x i (k - (u + 9)) (t0 + u)
    (fun s hs => by rw [Nat.add_assoc]; exact h9 s hs)
    (fun j hj => by
      rw [show t0 + u + 9 + j = t0 + (u + 9 + j) by omega]; exact hw j hj)).1
  rw [show t0 + u + 9 + (k - (u + 9)) = t0 + k by omega] at key
  rw [key]; exact hprev

/-- **The law.** If column `i` is nine-black from time `t0`, its next cell is its left neighbour
`xor` (itself or the negation of its previous cell). -/
theorem law_of_evol (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Nine (fun k => evol x (t0 + k) i)) (k : Nat) :
    evol x (t0 + (k + 1)) i =
      xor (evol x (t0 + k) (i - 1)) (evol x (t0 + k) i || !evol x (t0 + (k - 1)) i) := by
  show rule (evol x (t0 + k) (i - 1)) (evol x (t0 + k) i) (evol x (t0 + k) (i + 1)) = _
  cases hc : evol x (t0 + k) i with
  | true => cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + k) (i + 1) <;> rfl
  | false =>
    rw [right_of_evol x i t0 h k hc]
    cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + (k - 1)) i <;> rfl

/-- **Column `i - 1` is a function of a nine-black column `i`.** -/
theorem left_of_evol (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Nine (fun k => evol x (t0 + k) i)) (k : Nat) :
    evol x (t0 + k) (i - 1) =
      xor (evol x (t0 + (k + 1)) i) (evol x (t0 + k) i || !evol x (t0 + (k - 1)) i) := by
  rw [law_of_evol x i t0 h k]
  cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + k) i <;> cases evol x (t0 + (k - 1)) i <;> rfl

/-! ### The left half of a configuration is a driven left half -/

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

/-! ### From the law to a configuration -/

/-- The configuration with left half `s`, centre cell `c0` and right half `r`. -/
def glue (s : Int → Bool) (c0 : Bool) (r : Int → Bool) (p : Int) : Bool :=
  if p < 0 then s p else if p = 0 then c0 else r p

/-- **The converse.** Let `c` be nine-black and let the left half driven by `c` from the start
`s` return `c` through the law. Then for every right half `r` the configuration `s`, `c 0`, `r`
evolves, at and left of column `0`, as that driven left half. -/
theorem evol_of_law (c : Nat → Bool) (s r : Int → Bool) (h : Nine c)
    (hlaw : ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || !c (t - 1))) :
    ∀ (t t' : Nat), t' ≤ t → ∀ p : Int, p ≤ 0 → evol (glue s (c 0) r) t' p = L c s t' p
  | 0, t', ht', p, hp => by
    have : t' = 0 := by omega
    subst this
    rcases Int.lt_or_eq_of_le hp with hlt | heq
    · rw [L_zero hlt]; show glue s (c 0) r p = s p; simp [glue, hlt]
    · subst heq; rw [L_col0]; show glue s (c 0) r 0 = c 0; simp [glue]
  | t + 1, t', ht', p, hp => by
    have ih := evol_of_law c s r h hlaw t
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
          obtain ⟨u, hu, h9, hw, hprev⟩ := white_run_prev h t hc
          have hcol : ∀ k, k ≤ t → evol (glue s (c 0) r) k 0 = c k := fun k hk => by
            rw [ih k hk 0 (by omega), L_col0]
          have key := (col_in_white_run' (glue s (c 0) r) 0 (t - (u + 9)) u
            (fun j hj => by rw [hcol (u + j) (by omega)]; exact h9 j hj)
            (fun j hj => by rw [hcol (u + 9 + j) (by omega)]; exact hw j hj)).1
          rw [show u + 9 + (t - (u + 9)) = t by omega] at key
          rw [key, hprev]
          cases L c s t (-1) <;> cases c (t - 1) <;> rfl

/-! ### The equivalence -/

/-- White left of some position. -/
def LeftFinite (x : Int → Bool) : Prop := ∃ lo : Int, ∀ p, p < lo → x p = false

/-- Some column of some configuration that is white far to the left is nine-black from some
time on. -/
def NineBlackColumn : Prop :=
  ∃ (x : Int → Bool) (i : Int) (t0 : Nat), LeftFinite x ∧ Nine (fun k => evol x (t0 + k) i)

/-- Some left start that is white far to the left, driven by a nine-black wall `c`, returns `c`
through the law: column `-1` of the driven left half is `c (t + 1) xor (c t || !c (t - 1))`. -/
def NineBlackWall : Prop :=
  ∃ (c : Nat → Bool) (s : Int → Bool), LeftFinite s ∧ Nine c ∧
    ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || !c (t - 1))

/-- **The equivalence.** A nine-black column exists if and only if a nine-black wall with a
left half that follows it exists. -/
theorem nine_black_column_iff : NineBlackColumn ↔ NineBlackWall := by
  constructor
  · rintro ⟨x, i, t0, ⟨lo, hlo⟩, hN⟩
    refine ⟨fun k => evol x (t0 + k) i, fun p => evol x t0 (i + p), ⟨lo - t0 - i, fun p hp => ?_⟩,
      hN, fun t => ?_⟩
    · exact evol_white_left x lo hlo t0 (i + p) (by omega)
    · have := law_of_evol x i t0 hN t
      rw [← evol_eq_L x i t0 t (-1) (by omega), show i + (-1 : Int) = i - 1 by omega]
      exact this
  · rintro ⟨c, s, ⟨lo, hlo⟩, hN, hlaw⟩
    have hcol : ∀ k, evol (glue s (c 0) (fun _ => false)) (0 + k) 0 = c k := fun k => by
      rw [Nat.zero_add, evol_of_law c s (fun _ => false) hN hlaw k k (Nat.le_refl k) 0 (by omega),
        L_col0]
    refine ⟨glue s (c 0) (fun _ => false), 0, 0, ⟨min lo 0, fun p hp => ?_⟩, ?_⟩
    · have hp0 : p < 0 := by omega
      show glue s (c 0) (fun _ => false) p = false
      simp only [glue, hp0, ↓reduceIte]
      exact hlo p (by omega)
    · have e : (fun k => evol (glue s (c 0) (fun _ => false)) (0 + k) 0) = c := funext hcol
      rw [e]; exact hN

end Rule30NineBlackWall
end Ruliology.CellularAutomata
