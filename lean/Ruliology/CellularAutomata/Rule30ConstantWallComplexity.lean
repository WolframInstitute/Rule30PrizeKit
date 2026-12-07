module

public import Ruliology.CellularAutomata.Rule30DrivenLeft
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# Rule 30: factor complexity of column `-1` next to an eventually constant wall

Take the driven left half `Rule30DrivenLeft.L c s` from a finite nonzero start `s`: the leftmost
black cell is at `-m`, `m ≥ 1`, and every cell further left is white. Its column `-1` is the
**head** `head c s t = L c s t (-1)`. For a constant driver `c ≡ b` the half is a left half of
rule 30 next to a constant wall: a white wall for `b = false`, a black wall for `b = true`.
Whereas `Rule30CABarriers` handles the pure white wall `zrow` (`c ≡ false` from time `0`),
this module gives driver-independent `TailLeft` diagonals for every `c` and extends
bounded lag, unbounded additive excess (`factorCount (head c s) n - n → ∞`), and
non-Sturmianity to every eventually constant wall (white or black, after any finite
transient).

**Edge-measured diagonals, for every driver.** `D c s m j t = L c s t (-(m + t - j))`, natural
subtraction, is the cell `j` places inside the left edge (the edge is at `-(m + t)` by the kit's
`Rule30DrivenLeft.edge`).
* `D_zero`, `D_one`: the diagonal `0` is always black, and the diagonal `1` is black from time
  `1`.
* `D_step`: for `j + 2 ≤ m + t` the left-diagonal recurrence
  `D (j + 2) (t + 1) = xor (D j t) (D (j + 1) t || D (j + 2) t)` holds. The updated cell has
  depth at least `1`, so the driver is read only as a right input.
* `D_tailLeft`: so `D c s m` is a `Rule30ZeroWallDiagonals.TailLeft` array, **whatever the
  driver**, and `D_black_unbounded` gives eventually black diagonals at arbitrarily large index.

**Bounded lag.**
* `rows_agree`: if the wall agrees at the times `i + r` and `j + r` for `r ≤ n` and the
  length-`n` blocks of the head at `i` and `j` agree, the rows at times `i` and `j` agree at the
  columns `0, -1, …, -n`. Each column is recovered from the columns to its right by left
  permutivity (`sideways`, the kit's `L_left`).
* `bounded_lag_of_wall`: for every driver and every slack `K` there is a bound `B` such that
  whenever the wall words agree as above, the length-`n` blocks of the head at `i < j` agree and
  `j ≤ n + K`, the lag `j - i` is at most `B`. A long lag would put the black cell of an
  eventually black diagonal at time `j` beyond the left edge at time `i`, inside the columns
  where the two rows agree.
* `head_bounded_lag`: for a constant driver the wall words always agree, so every bounded-slack
  repeat of the head has bounded lag.

**Factor complexity.** The head is not eventually periodic (the kit's
`Rule30DrivenLeft.col_neg_one_not_periodic`), so the kit's
`Rule30ZeroWallDiagonals.complexity_of_bounded_lag` applies.
* `head_complexity`: for a constant driver and every `K`, eventually
  `n + K < factorCount (head c s) n`. So `factorCount (head c s) n - n` tends to infinity.
* `factorCount_shift_le`, `head_complexity_of_eventually_const`: the same for every driver that
  is constant from some time on (the half restarts at that time from a finite nonzero row).
* `head_not_bounded_excess`, `head_not_sturmian`: so the head of an eventually constant wall never
  has `factorCount (head c s) n ≤ n + K` at infinitely many `n`; in particular it is not a
  Sturmian word (`factorCount = n + 1`) and not quasi-Sturmian (`factorCount ≤ n + K`).

For the white wall this extends `Rule30ZeroWallDiagonals.freeWord_complexity`, which covers the
free word of a constrained row, to column `-1` of every finite nonzero start. For drivers of
period at least `2`, `bounded_lag_of_wall` covers only the repeats whose wall words agree, and
this argument does not apply.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30ConstantWallComplexity

open Rule30Jen (rule EventuallyPeriodic)
open Rule30DrivenLeft (L L_col0 L_succ L_left L_add edge col_neg_one_not_periodic)
open Rule30ZeroWallDiagonals (TailLeft tail_black_unbounded factorCount complexity_of_bounded_lag
  code_congr blk Occurs countBelow countBelow_le_of_imp)

/-- The head of the driven left half: its column `-1`. -/
def head (c : Nat → Bool) (s : Int → Bool) (t : Nat) : Bool := L c s t (-1)

/-- The edge-measured left diagonals of the driven left half: `D c s m j t` is the cell `j`
places inside the column `-(m + t)` at time `t` (natural subtraction). -/
def D (c : Nat → Bool) (s : Int → Bool) (m j t : Nat) : Bool := L c s t (-((m + t - j : Nat) : Int))

section Diagonals

variable {c : Nat → Bool} {s : Int → Bool} {m : Nat}

/-- **The edge diagonal is always black.** -/
theorem D_zero (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (t : Nat) : D c s m 0 t = true := by
  unfold D
  rw [Nat.sub_zero]
  exact (edge hs0 hs1 hm t).2

/-- **The diagonal next to the edge is black from time `1`**: the edge cell is black, the cell
left of it is white, so the updated cell is `xor false (true || _) = true`. -/
theorem D_one (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (t : Nat) : D c s m 1 (t + 1) = true := by
  have hE := edge (c := c) hs0 hs1 hm t
  unfold D
  rw [show m + (t + 1) - 1 = m + t by omega, L_succ (by omega),
    hE.1 _ (by omega), hE.2]
  rfl

/-- **The left-diagonal recurrence.** For `j + 2 ≤ m + t` the updated cell has depth at least
`1`, so it follows rule 30; the driver enters only as a right input. -/
theorem D_step (j t : Nat) (h : j + 2 ≤ m + t) :
    D c s m (j + 2) (t + 1) = xor (D c s m j t) (D c s m (j + 1) t || D c s m (j + 2) t) := by
  obtain ⟨k, hk⟩ : ∃ k, m + t = j + 2 + k := ⟨m + t - (j + 2), by omega⟩
  unfold D
  rw [show m + (t + 1) - (j + 2) = k + 1 by omega, show m + t - j = k + 2 by omega,
    show m + t - (j + 1) = k + 1 by omega, show m + t - (j + 2) = k by omega,
    L_succ (by omega), show -(((k + 1 : Nat)) : Int) - 1 = -((k + 2 : Nat) : Int) by omega,
    show -(((k + 1 : Nat)) : Int) + 1 = -((k : Nat) : Int) by omega]
  rfl

/-- **The edge-measured diagonals of every driven left half form a tail-left array.** The
recurrence for index `j + 2` holds from time `j + 2 - m`. -/
theorem D_tailLeft (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) : TailLeft (D c s m) where
  zero_black := ⟨0, fun t _ => D_zero hs0 hs1 hm t⟩
  one_black := ⟨1, fun t ht => by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    exact D_one hs0 hs1 hm u⟩
  step j := ⟨j + 2 - m, fun t ht => D_step j t (by omega)⟩

/-- **Eventually black diagonals occur at arbitrarily large index**, for every driver: for each
`N` there are `b > N` and `T` with `L c s t (-(m + t - b))` black for all `t ≥ T`. -/
theorem D_black_unbounded (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) (N : Nat) :
    ∃ b, N < b ∧ ∃ T, ∀ t, T ≤ t → D c s m b t = true :=
  tail_black_unbounded (D_tailLeft hs0 hs1 hm) N

end Diagonals

/-! ### Bounded lag when the wall words agree -/

section Lag

variable {c : Nat → Bool} {s : Int → Bool} {m : Nat}

/-- **The column `-(d + 2)` from the columns to its right** (the kit's `L_left`). -/
theorem sideways (d t : Nat) :
    L c s t (-((d + 2 : Nat) : Int)) = xor (L c s (t + 1) (-((d + 1 : Nat) : Int)))
      (L c s t (-((d + 1 : Nat) : Int)) || L c s t (-(d : Int))) := by
  have h := L_left (c := c) (s := s) t (p := -((d + 1 : Nat) : Int)) (by omega)
  rw [show -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) by omega,
    show -((d + 1 : Nat) : Int) + 1 = -(d : Int) by omega] at h
  exact h

/-- **Agreeing head blocks and wall words give agreeing rows.** If the wall agrees at the times
`i + r` and `j + r` for `r ≤ n`, and the length-`n` blocks of the head at `i` and `j` agree, then
the rows at times `i` and `j` agree at the columns `0, -1, …, -n`. -/
theorem rows_agree {i j n : Nat} (hwall : ∀ r, r ≤ n → c (i + r) = c (j + r))
    (hhead : ∀ r, r < n → head c s (i + r) = head c s (j + r)) :
    ∀ d, d ≤ n → L c s i (-(d : Int)) = L c s j (-(d : Int)) := by
  have pair : ∀ d,
      (∀ r, d + r ≤ n → L c s (i + r) (-(d : Int)) = L c s (j + r) (-(d : Int))) ∧
      (∀ r, d + 1 + r ≤ n →
        L c s (i + r) (-((d + 1 : Nat) : Int)) = L c s (j + r) (-((d + 1 : Nat) : Int))) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun r hr => ?_, fun r hr => hhead r (by omega)⟩
      rw [show -((0 : Nat) : Int) = 0 by omega, L_col0, L_col0]
      exact hwall r (by omega)
    | succ d ih =>
      refine ⟨ih.2, fun r hr => ?_⟩
      rw [sideways, sideways, show i + r + 1 = i + (r + 1) by omega,
        show j + r + 1 = j + (r + 1) by omega, ih.2 (r + 1) (by omega), ih.2 r (by omega),
        ih.1 r (by omega)]
  intro d hd
  simpa using (pair d).1 0 (by omega)

/-- **Bounded lag when the wall words agree**, for every driver. For every slack `K` there is
`B` such that whenever the wall agrees at the times `i + r` and `j + r` for `r ≤ n`, the
length-`n` blocks of the head at `i < j` agree and `j ≤ n + K`, the lag `j - i` is at most `B`.
A longer lag would put the black cell of an eventually black diagonal at time `j` beyond the left
edge at time `i`, inside the columns where the two rows agree. -/
theorem bounded_lag_of_wall (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) :
    ∀ K, ∃ B, ∀ i j n, i < j → j ≤ n + K → (∀ r, r ≤ n → c (i + r) = c (j + r)) →
      (∀ r, r < n → head c s (i + r) = head c s (j + r)) → j - i ≤ B := by
  intro K
  obtain ⟨a, ha, T, hT⟩ := D_black_unbounded (c := c) hs0 hs1 hm (m + K)
  refine ⟨max a T, fun i j n hij hjn hwall h => Nat.le_of_not_lt fun hlag => ?_⟩
  have h1 := Nat.le_max_left a T
  have h2 := Nat.le_max_right a T
  have hblack := hT j (by omega)
  unfold D at hblack
  obtain ⟨d, hd⟩ : ∃ d, m + j - a = d := ⟨_, rfl⟩
  rw [hd, ← rows_agree hwall h d (by omega)] at hblack
  have hwhite := (edge (c := c) hs0 hs1 hm i).1 (-(d : Int)) (by omega)
  rw [hblack] at hwhite
  exact Bool.noConfusion hwhite

end Lag

section Constant

variable {b : Bool} {s : Int → Bool} {m : Nat}

/-- **Bounded lag of the head next to a constant wall.** For every slack `K` there is `B` such
that whenever the length-`n` blocks of the head at `i < j` agree and `j ≤ n + K`, the lag
`j - i` is at most `B`. -/
theorem head_bounded_lag (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) :
    ∀ K, ∃ B, ∀ i j n, i < j → j ≤ n + K →
      (∀ r, r < n → head (fun _ => b) s (i + r) = head (fun _ => b) s (j + r)) → j - i ≤ B := by
  intro K
  obtain ⟨B, hB⟩ := bounded_lag_of_wall (c := fun _ => b) hs0 hs1 hm K
  exact ⟨B, fun i j n hij hjn h => hB i j n hij hjn (fun _ _ => rfl) h⟩

/-- **The head next to a constant wall is not eventually periodic** (the kit's
`col_neg_one_not_periodic`, with the constant driver). -/
theorem head_not_eventuallyPeriodic (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) :
    ¬ EventuallyPeriodic (head (fun _ => b) s) :=
  col_neg_one_not_periodic hs0 hs1 hm ⟨0, 1, by decide, fun _ _ => rfl⟩

/-- **Head complexity next to a constant wall.** For a constant driver (white or black wall) and
a finite nonzero start, `factorCount (head c s) n - n` tends to infinity: for every `K`,
eventually `n + K < factorCount (head c s) n`. -/
theorem head_complexity (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (head (fun _ => b) s) n :=
  complexity_of_bounded_lag (head_not_eventuallyPeriodic hs0 hs1 hm) (head_bounded_lag hs0 hs1 hm)

end Constant

/-! ### Eventually constant drivers -/

/-- **A suffix has no more factors than the word.** -/
theorem factorCount_shift_le (f : Nat → Bool) (T n : Nat) :
    factorCount (fun t => f (T + t)) n ≤ factorCount f n := by
  unfold factorCount
  refine countBelow_le_of_imp _ fun x _ ⟨i, hi⟩ => ⟨T + i, ?_⟩
  rw [← hi]
  exact code_congr n fun r _ => by rw [Nat.add_assoc]

/-- **Head complexity next to an eventually constant wall.** If the driver is constant from
time `T` on and the start is finite and nonzero, then for every `K`, eventually
`n + K < factorCount (head c s) n`. -/
theorem head_complexity_of_eventually_const {c : Nat → Bool} {s : Int → Bool} {m T : Nat}
    {b : Bool} (hc : ∀ t, T ≤ t → c t = b) (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (head c s) n := by
  have hE := edge (c := c) hs0 hs1 hm T
  have hdrv : (fun k => c (T + k)) = fun _ => b := funext fun k => hc (T + k) (by omega)
  have hhead : (fun t => head c s (T + t)) = head (fun _ => b) (L c s T) := by
    funext t
    unfold head
    rw [L_add c s T t (-1) (by omega), hdrv]
  have hs0' : ∀ p : Int, p < -((m + T : Nat) : Int) → L c s T p = false := hE.1
  intro K
  obtain ⟨N, hN⟩ := head_complexity (b := b) hs0' hE.2 (by omega) K
  refine ⟨N, fun n hn => ?_⟩
  have e := factorCount_shift_le (head c s) T n
  rw [hhead] at e
  exact Nat.lt_of_lt_of_le (hN n hn) e

/-- **No bounded excess at infinitely many lengths.** Next to an eventually constant wall, for
no `K` does `factorCount (head c s) n ≤ n + K` hold at infinitely many `n`. -/
theorem head_not_bounded_excess {c : Nat → Bool} {s : Int → Bool} {m T : Nat} {b : Bool}
    (hc : ∀ t, T ≤ t → c t = b) (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) (K : Nat) :
    ¬ ∀ N, ∃ n, N ≤ n ∧ factorCount (head c s) n ≤ n + K := by
  intro h
  obtain ⟨N, hN⟩ := head_complexity_of_eventually_const hc hs0 hs1 hm K
  obtain ⟨n, hn, hle⟩ := h N
  have := hN n hn
  omega

/-- **The head of an eventually constant wall is not Sturmian**: its factor count is not `n + 1`
at every length. -/
theorem head_not_sturmian {c : Nat → Bool} {s : Int → Bool} {m T : Nat} {b : Bool}
    (hc : ∀ t, T ≤ t → c t = b) (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) :
    ¬ ∀ n, factorCount (head c s) n = n + 1 :=
  fun h => head_not_bounded_excess hc hs0 hs1 hm 1 fun N => ⟨N, Nat.le_refl N, Nat.le_of_eq (h N)⟩

end Rule30ConstantWallComplexity
end Ruliology.CellularAutomata
