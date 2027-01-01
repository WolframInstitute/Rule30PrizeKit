module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Rule 30: rows with the same repeating column must merge again and again

Take two rows with the same left part, a leftmost black cell, and different right parts, and suppose that they show the same eventually
periodic column `k`. Then everything at or left of `k` is the same for both for ever, and their first difference stays hidden right of `k`.
This module shows what has to happen at the first difference `d` (`First`).

* `first_step`: if the cell left of `d` is white, the first difference moves one cell to the left. If it is black, it stays, or it moves one
  cell to the right and then back. The only other case is a merge (`Merge`): left of `d` both rows are black, and from `d` on one reads
  `1 0 0` and the other `0 1`. Then both read `0 1` at the next tick, and the first difference jumps to the right.
* `merges`: **two rows with the same left part that show the same eventually periodic column merge at infinitely many ticks**, or they
  become equal. In `merges_of_period` only the period is assumed to be the same.

**How it works.** Without a merge the first difference never gets further right than one cell beyond its start (`Base.step`). So from some
tick on it is held at one place `m`, which means that the cell `m` never matters for the cell `m - 1` (`Base.masked`). Then the cells
between column `k` and `m` are a finite system that only column `k` drives, so they repeat too, against Jen's theorem.

**Why this is about the OR.** When the first difference moves one cell to the right, it leaves a white cell behind, because a black cell
left of two cells that are not both white makes the middle one white. So it falls back at once. Rule 210 has the same one-column theorem,
but it leaves a black cell behind, and the first difference can run away with speed one without any merge (`Rule30Rule210Coins`).

**What this does not show.** It does not exclude such pairs. For random right parts it is open whether two of them can show the same
eventually periodic column with positive probability.

**Related work.** `Rule30FiniteMaskedJen` has the masked form of Jen's theorem used here, `Rule30HealingBound` the bound in the other
direction (how fast a difference can move to the left).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MergingPairs
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30FiniteMaskedJen

/-- The row after `a`. -/
def next (a : Int → Bool) (p : Int) : Bool := rule (a (p - 1)) (a p) (a (p + 1))

/-- `d` is the first place where the rows `a` and `b` differ. -/
def First (a b : Int → Bool) (d : Int) : Prop := (∀ p, p < d → a p = b p) ∧ a d ≠ b d

/-- The rows merge at their first difference `d`: the cell left of it is black, and from `d` on one row reads `1 0 0`, the other `0 1`. -/
def Merge (a b : Int → Bool) (d : Int) : Prop := a (d - 1) = true ∧
  ((a d = true ∧ a (d + 1) = false ∧ a (d + 2) = false ∧ b d = false ∧ b (d + 1) = true) ∨
   (b d = true ∧ b (d + 1) = false ∧ b (d + 2) = false ∧ a d = false ∧ a (d + 1) = true))

/-- The first difference is held at the place `m`: it is at `m` behind a black cell, or at `m + 1` behind a white cell. -/
def Base (a b : Int → Bool) (m : Int) : Prop := (First a b m ∧ a (m - 1) = true) ∨ (First a b (m + 1) ∧ a m = false)

variable {a b : Int → Bool} {d m : Int}

/-- One step of the first difference without a merge. -/
theorem first_step (h : First a b d) (no : ¬ Merge a b d) :
    (a (d - 1) = false ∧ First (next a) (next b) (d - 1)) ∨ (a (d - 1) = true ∧ First (next a) (next b) d) ∨
      (a (d - 1) = true ∧ First (next a) (next b) (d + 1) ∧ next a d = false) := by
  have far : ∀ p, p < d - 1 → next a p = next b p := fun p hp => by
    unfold next
    rw [h.1 (p - 1) (by omega), h.1 p (by omega), h.1 (p + 1) (by omega)]
  have e0 : next a (d - 1) = rule (a (d - 1 - 1)) (a (d - 1)) (a d) := by unfold next; rw [show d - 1 + 1 = d by omega]
  have f0 : next b (d - 1) = rule (a (d - 1 - 1)) (a (d - 1)) (b d) := by
    unfold next; rw [show d - 1 + 1 = d by omega, h.1 (d - 1 - 1) (by omega), h.1 (d - 1) (by omega)]
  have e1 : next a d = rule (a (d - 1)) (a d) (a (d + 1)) := rfl
  have f1 : next b d = rule (a (d - 1)) (b d) (b (d + 1)) := by unfold next; rw [h.1 (d - 1) (by omega)]
  have e2 : next a (d + 1) = rule (a d) (a (d + 1)) (a (d + 2)) := by
    unfold next; rw [show d + 1 - 1 = d by omega, show d + 1 + 1 = d + 2 by omega]
  have f2 : next b (d + 1) = rule (b d) (b (d + 1)) (b (d + 2)) := by
    unfold next; rw [show d + 1 - 1 = d by omega, show d + 1 + 1 = d + 2 by omega]
  have ne := h.2
  cases c : a (d - 1)
  · refine .inl ⟨rfl, far, ?_⟩
    rw [e0, f0, c]
    revert ne
    cases a (d - 1 - 1) <;> cases a d <;> cases b d <;> simp [rule]
  · have near : ∀ p, p < d → next a p = next b p := fun p hp => by
      by_cases e : p = d - 1
      · rw [e, e0, f0, c]; cases a (d - 1 - 1) <;> cases a d <;> cases b d <;> rfl
      · exact far p (by omega)
    by_cases same : next a d = next b d
    · have both : next a (d + 1) ≠ next b (d + 1) ∧ next a d = false := by
        unfold Merge at no
        rw [e1, f1, c] at same
        rw [e2, f2, e1, c]
        rw [c] at no
        revert ne no same
        cases a d <;> cases b d <;> cases a (d + 1) <;> cases b (d + 1) <;> cases a (d + 2) <;> cases b (d + 2) <;> simp [rule]
      refine .inr (.inr ⟨rfl, ⟨fun p hp => ?_, both.1⟩, both.2⟩)
      by_cases e : p = d
      · rw [e, same]
      · exact near p (by omega)
    · exact .inr (.inl ⟨rfl, near, same⟩)

theorem First.base (h : First a b d) : Base a b d ∨ Base a b (d - 1) := by
  cases c : a (d - 1)
  · exact .inr (.inr ⟨by rwa [show d - 1 + 1 = d by omega], c⟩)
  · exact .inl (.inl ⟨h, c⟩)

/-- The cell `m` does not matter for the cell `m - 1`. -/
theorem Base.masked (h : Base a b m) : (a (m - 1) || a m) = a (m - 1) := by
  rcases h with h | h
  · rw [h.2]; rfl
  · rw [h.2]; cases a (m - 1) <;> rfl

/-- Without a merge the place that holds the first difference never moves to the right. -/
theorem Base.step (h : Base a b m) (no : ∀ d, First a b d → ¬ Merge a b d) : ∃ n, n ≤ m ∧ Base (next a) (next b) n := by
  have back : ∀ {d : Int}, First (next a) (next b) d → d ≤ m → ∃ n, n ≤ m ∧ Base (next a) (next b) n := fun h le =>
    h.base.elim (fun h => ⟨_, le, h⟩) fun h => ⟨_, by omega, h⟩
  rcases h with ⟨f, c⟩ | ⟨f, c⟩
  · rcases first_step f (no _ f) with s | s | s
    · rw [c] at s; exact absurd s.1 (by decide)
    · exact back s.2 (Int.le_refl _)
    · exact ⟨m, Int.le_refl _, .inr s.2⟩
  · rcases first_step f (no _ f) with s | s | s
    · exact back s.2 (by omega)
    · rw [show m + 1 - 1 = m by omega, c] at s; exact absurd s.1 (by decide)
    · rw [show m + 1 - 1 = m by omega, c] at s; exact absurd s.1 (by decide)

/-- Two rows that differ, but not at or left of `k`, have a first difference. -/
theorem exists_first {k : Int} (same : ∀ p, p ≤ k → a p = b p) (ne : a ≠ b) : ∃ d, k < d ∧ First a b d := by
  obtain ⟨p, hp⟩ : ∃ p, a p ≠ b p := Classical.byContradiction fun no =>
    ne (funext fun p => Classical.byContradiction fun h => no ⟨p, h⟩)
  have key : ∀ n : Nat, ∀ p, p ≤ k + n → a p ≠ b p → ∃ d, k < d ∧ First a b d := by
    intro n
    induction n with
    | zero => intro p le h; exact absurd (same p (by omega)) h
    | succ n ih =>
      intro p le h
      by_cases all : ∀ q, q < p → a q = b q
      · refine ⟨p, ?_, all, h⟩
        exact Int.lt_of_not_ge fun le => h (same p le)
      · obtain ⟨q, hq⟩ := Classical.not_forall.1 all
        obtain ⟨lt, hq⟩ := Classical.not_imp.1 hq
        exact ih q (by omega) hq
  exact key (p - k).toNat p (by omega) hp

/-! ### Two rows with the same repeating column -/

section
variable {x y : Int → Bool} {k : Int} {S : Nat}

/-- Rows that agree at and left of `n` agree at and left of `n - t` at tick `t`. -/
theorem cone {n : Int} (agree : ∀ p, p ≤ n → x p = y p) : ∀ (t : Nat) (p : Int), p ≤ n - t → evol x t p = evol y t p
  | 0, p, hp => agree p (by omega)
  | t + 1, p, hp => by
    show rule _ _ _ = rule _ _ _
    rw [cone agree t (p - 1) (by omega), cone agree t p (by omega), cone agree t (p + 1) (by omega)]

/-- If two rows agree at and left of `k` at tick `T`, and column `k` is the same from then on, they agree at and left of `k` from then on. -/
theorem left_same {T : Nat} (now : ∀ p, p ≤ k → evol x T p = evol y T p) (col : ∀ t, T ≤ t → evol x t k = evol y t k) :
    ∀ t, T ≤ t → ∀ p, p ≤ k → evol x t p = evol y t p := by
  have key : ∀ r p, p ≤ k → evol x (T + r) p = evol y (T + r) p := by
    intro r
    induction r with
    | zero => exact now
    | succ r ih =>
      intro p hp
      by_cases e : p = k
      · rw [e]; exact col _ (by omega)
      · show rule (evol x (T + r) (p - 1)) (evol x (T + r) p) (evol x (T + r) (p + 1)) =
          rule (evol y (T + r) (p - 1)) (evol y (T + r) p) (evol y (T + r) (p + 1))
        rw [ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]
  intro t ht p hp
  have := key (t - T) p hp
  rwa [show T + (t - T) = t by omega] at this

/-- If two rows agree at and left of `n ≥ k + T + P` and column `k` of both has period `P` from tick `T` on, then both columns are the same
from tick `T` on. -/
theorem same_column {n : Int} {T P : Nat} (hP : 0 < P) (agree : ∀ p, p ≤ n → x p = y p) (hn : k + T + P ≤ n)
    (hx : ∀ t, T ≤ t → evol x (t + P) k = evol x t k) (hy : ∀ t, T ≤ t → evol y (t + P) k = evol y t k) :
    ∀ t, T ≤ t → evol x t k = evol y t k := by
  have key : ∀ r, ∀ t, T ≤ t → t ≤ T + r → evol x t k = evol y t k := by
    intro r
    induction r with
    | zero => intro t h1 h2; exact cone agree t k (by omega)
    | succ r ih =>
      intro t h1 h2
      by_cases e : t < T + P
      · exact cone agree t k (by omega)
      · have a := hx (t - P) (by omega)
        have b := hy (t - P) (by omega)
        rw [show t - P + P = t by omega] at a b
        rw [a, b]
        exact ih (t - P) (by omega) (by omega)
  exact fun t ht => key (t - T) t ht (by omega)

/-- Without a merge the first difference is held at one place from some tick on. -/
theorem held (same : ∀ t, S ≤ t → ∀ p, p ≤ k → evol x t p = evol y t p) (ne : evol x S ≠ evol y S)
    (no : ∀ t, S ≤ t → ∀ d, First (evol x t) (evol y t) d → ¬ Merge (evol x t) (evol y t) d) :
    ∃ m T, S ≤ T ∧ k ≤ m ∧ ∀ t, T ≤ t → Base (evol x t) (evol y t) m := by
  have right : ∀ {t d}, S ≤ t → First (evol x t) (evol y t) d → k < d := fun ht f =>
    Int.lt_of_not_ge fun le => f.2 (same _ ht _ le)
  have low : ∀ {t m}, S ≤ t → Base (evol x t) (evol y t) m → k ≤ m := by
    intro t m ht h
    rcases h with h | h
    · have := right ht h.1; omega
    · have := right ht h.1; omega
  have down : ∀ {t m}, S ≤ t → Base (evol x t) (evol y t) m → ∀ r, ∃ n, n ≤ m ∧ Base (evol x (t + r)) (evol y (t + r)) n := by
    intro t m ht h r
    induction r with
    | zero => exact ⟨m, Int.le_refl _, h⟩
    | succ r ih =>
      obtain ⟨n, le, h⟩ := ih
      obtain ⟨n', le', h⟩ := h.step (no (t + r) (by omega))
      exact ⟨n', by omega, h⟩
  have key : ∀ n : Nat, ∀ t m, S ≤ t → m ≤ k + n → Base (evol x t) (evol y t) m →
      ∃ m T, S ≤ T ∧ k ≤ m ∧ ∀ t, T ≤ t → Base (evol x t) (evol y t) m := by
    intro n
    induction n with
    | zero =>
      intro t m ht le h
      refine ⟨m, t, ht, low ht h, fun s hs => ?_⟩
      obtain ⟨m', le', h'⟩ := down ht h (s - t)
      rw [show t + (s - t) = s by omega] at h'
      have := low (by omega) h'
      have := low ht h
      rwa [show m = m' by omega]
    | succ n ih =>
      intro t m ht le h
      by_cases all : ∀ s, t ≤ s → Base (evol x s) (evol y s) m
      · exact ⟨m, t, ht, low ht h, all⟩
      · obtain ⟨s, hs⟩ := Classical.not_forall.1 all
        obtain ⟨hs, out⟩ := Classical.not_imp.1 hs
        obtain ⟨m', le', h'⟩ := down ht h (s - t)
        rw [show t + (s - t) = s by omega] at h'
        refine ih s m' (by omega) ?_ h'
        have : m' ≠ m := fun e => out (e ▸ h')
        omega
  obtain ⟨d, -, f⟩ := exists_first (same S (Nat.le_refl _)) ne
  rcases f.base with h | h
  · exact key (d - k).toNat S d (Nat.le_refl _) (by omega) h
  · exact key (d - k).toNat S (d - 1) (Nat.le_refl _) (by omega) h

/-- If the cell `i + 1` never matters for the cell `i` from some tick on, and column `k ≤ i` is eventually periodic, then so is column `i`. -/
theorem periodic_of_masked {i : Int} {T : Nat} (hi : k ≤ i) (hk : EventuallyPeriodic fun t => evol x t k)
    (mask : ∀ t, T ≤ t → orCol x i t = evol x t i) : EventuallyPeriodic fun t => evol x t i := by
  obtain ⟨T₀, P, hP, per⟩ := hk
  obtain ⟨n₁, n₂, lt, -, e⟩ := pigeonhole (i - k).toNat
    (fun n => (List.range (i - k).toNat).map fun r : Nat => evol x (max T T₀ + n * P) (k + 1 + r))
    (fun n => by simp only [List.length_map, List.length_range])
  have sub : (n₂ - n₁) * P = n₂ * P - n₁ * P := Nat.sub_mul ..
  have le : n₁ * P ≤ n₂ * P := Nat.mul_le_mul_right _ (by omega)
  have wall : ∀ r, evol x (max T T₀ + n₁ * P + r) k = evol x (max T T₀ + n₂ * P + r) k := fun r => by
    rw [show max T T₀ + n₂ * P + r = (max T T₀ + n₁ * P + r) + (n₂ - n₁) * P by omega]
    exact (periodic_mul (f := fun t => evol x t k) per (n₂ - n₁) _ (by omega)).symm
  have agree : ∀ r p, k ≤ p → p ≤ i → evol x (max T T₀ + n₁ * P + r) p = evol x (max T T₀ + n₂ * P + r) p := by
    intro r
    induction r with
    | zero =>
      intro p h1 h2
      by_cases h : p = k
      · rw [h]; exact wall 0
      · have := List.map_inj_left.1 e (p - k - 1).toNat (List.mem_range.2 (by omega))
        rwa [show k + 1 + (((p - k - 1).toNat : Nat) : Int) = p by omega] at this
    | succ r ih =>
      intro p h1 h2
      by_cases h : p = k
      · rw [h]; exact wall (r + 1)
      · have step : ∀ t, evol x (t + 1) p = xor (evol x t (p - 1)) (orCol x p t) := fun _ => rfl
        have or : orCol x p (max T T₀ + n₁ * P + r) = orCol x p (max T T₀ + n₂ * P + r) := by
          by_cases h' : p = i
          · rw [h', mask _ (by omega), mask _ (by omega)]; exact ih i hi (Int.le_refl _)
          · unfold orCol; rw [ih p h1 h2, ih (p + 1) (by omega) (by omega)]
        rw [← Nat.add_assoc, ← Nat.add_assoc, step, step, ih (p - 1) (by omega) (by omega), or]
  refine ⟨max T T₀ + n₁ * P, (n₂ - n₁) * P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩
  have := agree (t - (max T T₀ + n₁ * P)) i hi (Int.le_refl _)
  rw [show max T T₀ + n₁ * P + (t - (max T T₀ + n₁ * P)) = t by omega,
    show max T T₀ + n₂ * P + (t - (max T T₀ + n₁ * P)) = t + (n₂ - n₁) * P by omega] at this
  exact this.symm

variable {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (hk : EventuallyPeriodic fun t => evol x t k)
include hlo hzero hk

/-- **The rows merge again.** Let `x` have a leftmost black cell and an eventually periodic column `k`. If `y` has the same cells at or left
of `k` at all ticks from `S` on, but is a different row at tick `S`, then the two rows merge at some tick `t ≥ S`. -/
theorem merge_again (same : ∀ t, S ≤ t → ∀ p, p ≤ k → evol x t p = evol y t p) (ne : evol x S ≠ evol y S) :
    ∃ t d, S ≤ t ∧ k < d ∧ First (evol x t) (evol y t) d ∧ Merge (evol x t) (evol y t) d := by
  refine Classical.byContradiction fun none => ?_
  obtain ⟨m, T, hT, hm, base⟩ := held same ne fun t ht d f g =>
    none ⟨t, d, ht, Int.lt_of_not_ge fun le => f.2 (same _ ht _ le), f, g⟩
  rcases (by omega : m = k ∨ k ≤ m - 1) with e | e
  · refine no_column_eventually_constant hlo hzero k ⟨T, false, fun t ht => ?_⟩
    rcases base t ht with h | h
    · exact absurd (same t (by omega) m (by omega)) h.1.2
    · rw [← e]; exact h.2
  · have mask : ∀ t, T ≤ t → orCol x (m - 1) t = evol x t (m - 1) := fun t ht => by
      have := (base t ht).masked
      unfold orCol
      rwa [show m - 1 + 1 = m by omega]
    have col := periodic_of_masked e hk mask
    refine orCol_not_eventuallyPeriodic hlo hzero (m - 1) col ?_
    obtain ⟨T₁, P, hP, per⟩ := col
    refine ⟨max T T₁, P, hP, fun t ht => ?_⟩
    rw [mask t (by omega), mask (t + P) (by omega)]
    exact per t (by omega)

/-- **Two right parts that show the same repeating column merge at infinitely many ticks.** Let the rows `x` and `y` agree at and left of `n`
and have a leftmost black cell there, and let column `k` be the same for both from tick `T ≤ n - k` on, and eventually periodic. Then for
every later tick `S` the rows are equal at tick `S`, or they merge at some tick `t ≥ S`. -/
theorem merges {n : Int} {T : Nat} (agree : ∀ p, p ≤ n → x p = y p) (hT : k + T ≤ n) (col : ∀ t, T ≤ t → evol x t k = evol y t k)
    (hS : T ≤ S) : evol x S = evol y S ∨
      ∃ t d, S ≤ t ∧ k < d ∧ First (evol x t) (evol y t) d ∧ Merge (evol x t) (evol y t) d := by
  exact Classical.or_iff_not_imp_left.2 fun ne => merge_again hlo hzero hk
    (fun t ht => left_same (fun p _ => cone agree T p (by omega)) col t (by omega)) ne

/-- **The same for two rows with the same beginning whose column `k` has the same period from the same tick on.** Nothing has to be assumed
about the colors: if the rows agree at and left of `n ≥ k + T + P`, and column `k` of both has period `P` from tick `T` on, then both columns
are the same from tick `T` on. So among the right parts behind a long enough beginning any two that keep the period merge again and again. -/
theorem merges_of_period {n : Int} {T P : Nat} (hP : 0 < P) (agree : ∀ p, p ≤ n → x p = y p) (hT : k + T + P ≤ n)
    (hx : ∀ t, T ≤ t → evol x (t + P) k = evol x t k) (hy : ∀ t, T ≤ t → evol y (t + P) k = evol y t k) (hS : T ≤ S) :
    evol x S = evol y S ∨ ∃ t d, S ≤ t ∧ k < d ∧ First (evol x t) (evol y t) d ∧ Merge (evol x t) (evol y t) d := by
  exact merges hlo hzero hk agree (by omega) (same_column hP agree hT hx hy) hS

end

end Ruliology.CellularAutomata.Rule30MergingPairs
