module

public import Ruliology.CellularAutomata.Rule30ManyColors
public import Ruliology.CellularAutomata.Rule30MaskedAnchors

/-!
# Rule 30's recipe with `q` colors: a repeating column shows every color

`Rule30ManyColors` studies `x' = l + [c ≠ 0 or r ≠ 0]` modulo `q`; for `q = 2` this is Rule 30.
Start from any row with a leftmost nonzero cell; nothing is assumed about its right side.

* `shows_every_color`: for every `q ≥ 2`, an eventually periodic column shows each of the `q` colors
  after every time.
* `long_gap`: such a column also pauses in every nonzero color: each color `k ≥ 1` is absent, after every
  time, from `2 (q - k) - 1` consecutive ticks. `staircase` gives these pauses at one common place.
* `period_ge`: every eventual period of a column is at least `2 q - 2`.

So, for every `q ≥ 4`, no column has an eventual period `4` or `5`. For `q = 3` the bound is the known
`Rule30ManyColors.period_ge_four`. For `q = 2` the first theorem only says that no column is eventually
constant, which is `Rule30FiniteConfigs.no_column_eventually_constant`.

**Method.** Number the cells to the right of the column `0, 1, 2, ...`, the column being cell `0`.
Along a diagonal to the right the color grows by one per step, except where the next two cells are
both `0`. So without such stops the color `q - m` in the column becomes `0` at cell `m`. Suppose that
the column does not show `q - m` any more, with `1 ≤ m < q`.
* Suppose that at some time cell `m` is `0` only beside a nonzero cell `m + 1`. If cell `m` is `0` one
  tick later, its diagonal was stopped earlier, beside two cells that were `0`. The neighboring
  diagonal passed through the first of them, so its color at cell `m` is still less than `m`
  (`on_course`). If it is `0` there, the assumption says that it is not stopped; otherwise it is between
  `1` and `m - 1`. Either way it is not `0` at cell `m + 1`. So the condition stays true
  (`screen_step`).
* If the condition never holds after the first `m` ticks, cells `m` and `m + 1` are `0` from then on,
  and so are all cells down to the column (`screen`). Then `Rule30ManyColors.key` applies with
  period 1.
* Otherwise the cells `1, ..., m` finally do not depend on anything further right. They have finitely
  many states, so they repeat with a multiple of the period of the column (`strip_repeats`), which
  contradicts `key`.
If the color `0` is missing, the right side has no influence at all, and `key` applies directly.

For the pauses, look at the diagonal to the right that starts where the column shows `k ≥ 1`. It is not
`0` at the cells `0, ..., q - 1 - k` (`color_wall`), so it hides everything beyond it: behind it, two
right sides with the same column agree (`wipe`). News from the right needs one tick per cell to come
back (`shrink`). If always some color `k` returned before that, the right side would have no influence
on the zeros of the next column at the ticks where the column shows `0` (`same_zeros`), so they would
repeat, against `key`. A pause in the
color `1` and one tick that shows `1` give `period_ge`.

**What this does not show.** It does not exclude a repeating column for any single `q`, and it gives
nothing new about Rule 30: for `q = 2`, `period_ge` says only `p ≥ 2`. We know of no repeating column.

**In the kit already.** `Rule30StripCertificates` uses the same scheme for Rule 30 with finite tables:
a strip with an unknown cell beyond it makes the zeros of the next column repeat. Here the screen from
a missing color replaces the tables, for all `q` and all periods at once.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EveryColor
open Rule30ManyColors

/-- The columns `0, 1, 2, ...` to the right of a fixed one. -/
structure HalfPlane (q : Nat) (X : Nat → Nat → Nat) : Prop where
  lt : ∀ t j, X t j < q
  rule : ∀ t j, X (t + 1) (j + 1) = f q (X t j) (X t (j + 1)) (X t (j + 2))

theorem halfPlane {q : Nat} {x : Int → Nat} (h : LeftStart q x) (i : Int) :
    HalfPlane q (fun t j => run q x t (i + j)) where
  lt t j := run_lt h.colors t _
  rule t j := by
    show f q (run q x t (i + (j + 1 : Nat) - 1)) (run q x t (i + (j + 1 : Nat)))
      (run q x t (i + (j + 1 : Nat) + 1)) = _
    rw [show i + ((j + 1 : Nat) : Int) - 1 = i + j by omega,
      show i + ((j + 1 : Nat) : Int) + 1 = i + (j + 2 : Nat) by omega]

/-- Follow a diagonal from column `0` at time `s`. If the color there is not `q - m`, then whenever the
diagonal is on course to be `0` at column `m`, the cell to its right is small. -/
theorem on_course {q : Nat} {X : Nat → Nat → Nat} (hX : HalfPlane q X) {m s : Nat}
    (hm : m < q) (h0 : X s 0 + m ≠ q) : ∀ i, i < m → X (s + i) i + (m - i) = q →
        X (s + i) (i + 1) ≤ i := by
  intro i
  induction i with
  | zero => intro _ h; exact absurd h h0
  | succ i ih =>
    intro hi h
    have ih := ih (by omega)
    have a := f_spec (hX.lt (s + i) i) (X (s + i) (i + 1)) (X (s + i) (i + 2))
    have b := f_spec (hX.lt (s + i) (i + 1)) (X (s + i) (i + 2)) (X (s + i) (i + 3))
    rw [← hX.rule] at a b
    have e : s + (i + 1) = s + i + 1 := rfl
    rw [e] at h ⊢
    omega

/-- One step of the screen: if column `n + 1` is `0` only beside a nonzero cell, this stays so. -/
theorem screen_step {q : Nat} {X : Nat → Nat → Nat} (hX : HalfPlane q X) {n T t : Nat}
    (hn : n + 1 < q) (miss : ∀ s, T ≤ s → X s 0 + (n + 1) ≠ q) (ht : T + n ≤ t)
    (hp : X t (n + 1) = 0 → X t (n + 2) ≠ 0) : X (t + 1) (n + 1) = 0 → X (t + 1) (n + 2) ≠ 0 := by
  intro z
  show X (t + 1) (n + 1 + 1) ≠ 0
  have a := f_spec (hX.lt t n) (X t (n + 1)) (X t (n + 2))
  have b := f_spec (hX.lt t (n + 1)) (X t (n + 2)) (X t (n + 3))
  rw [← hX.rule] at a b
  have c := on_course hX hn (miss (t - n) (by omega)) n (by omega)
  rw [show t - n + n = t by omega] at c
  omega

/-- If a color `q - (n + 1)` is missing from some time on, then column `n + 1` is finally `0` only
beside a nonzero cell, or the first two columns are finally `0`. -/
theorem screen {q : Nat} {X : Nat → Nat → Nat} (hX : HalfPlane q X) {n T : Nat}
    (hn : n + 1 < q) (miss : ∀ s, T ≤ s → X s 0 + (n + 1) ≠ q) :
    (∃ S, ∀ t, S ≤ t → X t (n + 1) = 0 → X t (n + 2) ≠ 0) ∨
      ∀ t, T + n ≤ t → X t 0 = 0 ∧ X t 1 = 0 := by
  by_cases h : ∃ S, T + n ≤ S ∧ (X S (n + 1) = 0 → X S (n + 2) ≠ 0)
  · obtain ⟨S, hS, h⟩ := h
    refine Or.inl ⟨S, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, t = S + k := ⟨t - S, by omega⟩
    clear ht
    induction k with
    | zero => exact h
    | succ k ih => exact screen_step (t := S + k) hX hn miss (by omega) ih
  · right
    have z : ∀ t, T + n ≤ t → X t (n + 1) = 0 ∧ X t (n + 2) = 0 := by
      intro t ht
      have : ¬ (X t (n + 1) = 0 → X t (n + 2) ≠ 0) := fun e => h ⟨t, ht, e⟩
      omega
    have down : ∀ k, k ≤ n + 1 → ∀ t, T + n ≤ t →
        X t (n + 1 - k) = 0 ∧ X t (n + 1 - k + 1) = 0 := by
      intro k
      induction k with
      | zero => intro _ t ht; exact z t ht
      | succ k ih =>
        intro hk t ht
        have a := ih (by omega) t ht
        have b := (ih (by omega) (t + 1) (by omega)).1
        rw [show n + 1 - k = n + 1 - (k + 1) + 1 by omega] at a b
        refine ⟨?_, a.1⟩
        have c := f_spec (hX.lt t (n + 1 - (k + 1))) (X t (n + 1 - (k + 1) + 1))
          (X t (n + 1 - (k + 1) + 2))
        rw [← hX.rule] at c
        have a2 : X t (n + 1 - (k + 1) + 2) = 0 := a.2
        omega
    intro t ht
    have := down (n + 1) (Nat.le_refl _) t ht
    rwa [Nat.sub_self] at this

theorem HalfPlane.shift {q : Nat} {X : Nat → Nat → Nat} (hX : HalfPlane q X) (p : Nat) :
    HalfPlane q (fun t j => X (t + p) j) where
  lt _ j := hX.lt _ j
  rule t j := by
    show X (t + 1 + p) (j + 1) = _
    rw [show t + 1 + p = t + p + 1 by omega]; exact hX.rule _ j

/-- The next color depends only on the left cell and on whether the other two are both `0`. -/
theorem next_eq {q : Nat} {X Y : Nat → Nat → Nat}
    (hX : HalfPlane q X) (hY : HalfPlane q Y) {t j : Nat}
    (h0 : X t j = Y t j) (h : (X t (j + 1) = 0 ∧ X t (j + 2) = 0) ↔ (Y t (j + 1) = 0 ∧
        Y t (j + 2) = 0)) :
    X (t + 1) (j + 1) = Y (t + 1) (j + 1) := by
  have s := f_spec (hX.lt t j) (X t (j + 1)) (X t (j + 2))
  have s' := f_spec (hY.lt t j) (Y t (j + 1)) (Y t (j + 2))
  rw [← hX.rule] at s
  rw [← hY.rule] at s'
  omega

/-- Behind the screen the strip runs by itself: if it returns to a state after `K` steps, and the
column has period `K`, then it repeats. -/
theorem strip_repeats {q : Nat} {X : Nat → Nat → Nat} (hX : HalfPlane q X) {n S K : Nat}
    (scr : ∀ t, S ≤ t → X t (n + 1) = 0 → X t (n + 2) ≠ 0)
    (per : ∀ t, S ≤ t → X (t + K) 0 = X t 0)
    (ret : ∀ j, j ≤ n + 1 → X (S + K) j = X S j) :
    ∀ t, S ≤ t → ∀ j, j ≤ n + 1 → X (t + K) j = X t j := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = S + k := ⟨t - S, by omega⟩
  clear ht
  induction k with
  | zero => exact ret
  | succ k ih =>
    intro j hj
    match j with
    | 0 => exact per _ (by omega)
    | j + 1 =>
      refine next_eq (t := S + k) (hX.shift K) hX (ih j (by omega)) ?_
      show (X (S + k + K) (j + 1) = 0 ∧ X (S + k + K) (j + 2) = 0) ↔ _
      rw [ih (j + 1) hj]
      rcases Nat.lt_or_ge j n with g | g
      · rw [ih (j + 2) (by omega)]
      · obtain rfl : j = n := by omega
        have a := scr (S + k) (by omega)
        have b := scr (S + k + K) (by omega)
        rw [ih (j + 1) hj] at b
        exact ⟨fun h => absurd h.2 (b h.1), fun h => absurd h.2 (a h.1)⟩

/-- Two of the states of a strip of `n` cells agree (`Rule30Jen.pigeonhole`, one bit per cell and
color). -/
theorem strip_returns {q n : Nat} (g : Nat → Nat → Nat) (h : ∀ a j, g a j < q) :
    ∃ a b, a < b ∧ ∀ j, j < n → g a j = g b j := by
  obtain ⟨a, b, ab, _, e⟩ := Rule30Jen.pigeonhole (n * q)
    (fun a => (List.range (n * q)).map fun r => decide (g a (r / q) = r % q)) (fun _ => by simp)
  refine ⟨a, b, ab, fun j hj => ?_⟩
  have l := h a j
  have r : j * q + g a j < n * q := by
    have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  have := List.map_inj_left.1 e _ (List.mem_range.2 r)
  rw [Nat.mul_comm j, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt l,
    Nat.mod_eq_of_lt l] at this
  simpa [eq_comm] using this

/-- **A repeating column shows every color.** Let `q ≥ 2` and start from any row with a leftmost
nonzero cell. If a column is eventually periodic, then it shows each of the `q` colors after every
time. -/
theorem shows_every_color {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    (hc : EventuallyPeriodic (fun t => run q x t i)) {k : Nat} (hk : k < q) (T : Nat) :
    ∃ t, T ≤ t ∧ run q x t i = k := by
  apply Classical.byContradiction
  intro no
  obtain ⟨T1, p, p0, hc⟩ := hc
  have hc : ∀ t, T1 ≤ t → run q x (t + p) i = run q x t i := hc
  rcases Nat.eq_zero_or_pos k with k0 | k0
  · -- the color `0` is missing: nothing from the right reaches the column
    exact key hq h i (T + T1) p p0 (fun t ht => hc t (by omega))
      (fun t ht z => absurd ⟨t, by omega, by omega⟩ no)
  · have hX := halfPlane h i
    have x0 : ∀ t, run q x t (i + (0 : Nat)) = run q x t i := fun t => by
      rw [show i + ((0 : Nat) : Int) = i by omega]
    obtain ⟨n, hn⟩ : ∃ n, k + (n + 1) = q := ⟨q - k - 1, by omega⟩
    rcases screen hX (n := n) (T := T) (by omega) (fun s hs e => no ⟨s, hs, by
        have : run q x s (i + (0 : Nat)) + (n + 1) = q := e
        rw [x0] at this; omega⟩) with ⟨S, scr⟩ | zero
    · -- pigeonhole on the states of the strip at the times `S + T1 + a p`
      obtain ⟨a, b, ab, e⟩ := strip_returns (n := n + 2)
        (fun a j => run q x (S + T1 + a * p) (i + j)) (fun a j => run_lt h.colors _ _)
      obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
      have K0 : 0 < (d + 1) * p := Nat.mul_pos (Nat.succ_pos d) p0
      have per : ∀ t, T1 ≤ t → run q x (t + (d + 1) * p) i = run q x t i :=
        Rule30MaskedAnchors.output_period_mul (f := fun t => run q x t i) hc (d + 1)
      have r := strip_repeats hX (n := n) (S := S + T1 + a * p) (K := (d + 1) * p)
        (fun t ht => scr t (by omega))
        (fun t ht => by
          show run q x (t + (d + 1) * p) (i + (0 : Nat)) = run q x t (i + (0 : Nat))
          rw [x0, x0]; exact per t (by omega))
        (fun j hj => by
          have := e j (by omega)
          rw [Nat.add_mul a (d + 1) p, ← Nat.add_assoc] at this
          exact this.symm)
      refine key hq h i (S + T1 + a * p) ((d + 1) * p) K0 (fun t ht => per t (by omega)) ?_
      intro t ht _
      have := r t ht 1 (by omega)
      have : run q x (t + (d + 1) * p) (i + 1) = run q x t (i + 1) := this
      rw [this]
    · -- the column and its right neighbor are finally `0`
      refine key hq h i (T + n) 1 Nat.one_pos (fun t ht => ?_) (fun t ht _ => ?_)
      · have a := (zero t ht).1
        have b := (zero (t + 1) (by omega)).1
        simp only [x0] at a b
        rw [a, b]
      · have a : run q x t (i + 1) = 0 := (zero t ht).2
        have b : run q x (t + 1) (i + 1) = 0 := (zero (t + 1) (by omega)).2
        rw [a, b]

/-! ### Pauses and the length of a period -/

/-- The wall: a diagonal starting with color `k ≥ 1` is not `0` before cell `q - k`. -/
theorem color_wall {q : Nat} {X : Nat → Nat → Nat}
    (hX : HalfPlane q X) {a k K : Nat} (hk : 1 ≤ k) (hK : k + K < q)
    (h : X a 0 = k) : ∀ j, j ≤ K → 1 ≤ X (a + j) j ∧ X (a + j) j ≤ k + j := by
  intro j
  induction j with
  | zero => intro _; rw [Nat.add_zero, h]; omega
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    have s := f_spec (hX.lt (a + j) j) (X (a + j) (j + 1)) (X (a + j) (j + 2))
    rw [← hX.rule] at s
    show 1 ≤ X (a + j + 1) (j + 1) ∧ X (a + j + 1) (j + 1) ≤ k + (j + 1)
    omega

/-- Behind the wall two right sides with the same column agree. -/
theorem wipe {q : Nat} {X Y : Nat → Nat → Nat}
    (hX : HalfPlane q X) (hY : HalfPlane q Y) {a k K : Nat}
    (col : ∀ t, a ≤ t → X t 0 = Y t 0) (hk : 1 ≤ k) (hK : k + K < q) (h : X a 0 = k) :
    ∀ i, i ≤ K + 1 → ∀ j, j < i → X (a + i) j = Y (a + i) j := by
  have wX := color_wall hX hk hK h
  have wY := color_wall hY hk hK ((col a (Nat.le_refl a)).symm.trans h)
  intro i
  induction i with
  | zero => intro _ j hj; omega
  | succ i ih =>
    intro hi j hj
    have ih := ih (by omega)
    have a1 := (wX i (by omega)).1
    have a2 := (wY i (by omega)).1
    cases j with
    | zero => exact col _ (by omega)
    | succ j =>
      refine next_eq (t := a + i) hX hY (ih j (by omega)) ?_
      rcases Nat.lt_or_ge (j + 2) i with g | g
      · rw [ih (j + 1) (by omega), ih (j + 2) g]
      · rcases Nat.lt_or_ge (j + 1) i with g' | g'
        · obtain rfl : i = j + 2 := by omega
          omega
        · obtain rfl : i = j + 1 := by omega
          omega

/-- News travels at most one cell per tick. -/
theorem shrink {q : Nat} {X Y : Nat → Nat → Nat}
    (hX : HalfPlane q X) (hY : HalfPlane q Y) {u K : Nat}
    (col : ∀ t, u ≤ t → X t 0 = Y t 0) (h : ∀ j, j ≤ K → X u j = Y u j) : ∀ i j, i + j ≤ K →
        X (u + i) j = Y (u + i) j := by
  intro i
  induction i with
  | zero => intro j hj; exact h j (by omega)
  | succ i ih =>
    intro j hj
    cases j with
    | zero => exact col _ (by omega)
    | succ j =>
      refine next_eq (t := u + i) hX hY (ih j (by omega)) ?_
      rw [ih (j + 1) (by omega), ih (j + 2) (by omega)]

/-- **No influence from the right.** If the column showed `k` at one of the last `2 K + 1` ticks,
`K = q - 1 - k`, and shows `0` now, then the zero of the next cell does not depend on the right side. -/
theorem same_zeros {q : Nat} {X Y : Nat → Nat → Nat}
    (hX : HalfPlane q X) (hY : HalfPlane q Y) {a k K t : Nat}
    (col : ∀ t, a ≤ t → X t 0 = Y t 0) (hk : 1 ≤ k) (hK : k + K < q) (h : X a 0 = k) (h1 : a ≤ t)
        (h2 : t ≤ a + 2 * K) (h0 : X t 0 = 0) :
    X t 1 = 0 ↔ Y t 1 = 0 := by
  have ta : t ≠ a := by rintro rfl; omega
  rcases Nat.lt_or_ge (a + 1) t with g | g
  · suffices X t 1 = Y t 1 by rw [this]
    rcases Nat.lt_or_ge (a + (K + 1)) t with g' | g'
    · have := shrink hX hY (fun t ht => col t (by omega)) (u := a + (K + 1)) (K := K)
        (fun j hj => wipe hX hY col hk hK h (K + 1) (Nat.le_refl _) j (by omega))
        (t - (a + (K + 1))) 1 (by omega)
      rwa [show a + (K + 1) + (t - (a + (K + 1))) = t by omega] at this
    · have := wipe hX hY col hk hK h (t - a) (by omega) 1 (by omega)
      rwa [show a + (t - a) = t by omega] at this
  · obtain rfl : t = a + 1 := by omega
    have := (color_wall hX hk hK h 1 (by omega)).1
    have := (color_wall hY hk hK ((col a (Nat.le_refl a)).symm.trans h) 1 (by omega)).1
    omega

/-- **The staircase.** Start from any row with a leftmost nonzero cell. If a column is eventually
periodic, then after every time there is a tick `t` where it shows `0` and where each color `k ≥ 1` was
not shown at the ticks `t - 2 (q - 1 - k), ..., t`: one tick back only `0` and `q - 1` are possible,
three ticks back also `q - 2`, and so on. -/
theorem staircase {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    (hc : EventuallyPeriodic (fun t => run q x t i)) (T : Nat) :
    ∃ t, T + 2 * q ≤ t ∧ run q x t i = 0 ∧
      ∀ k, 1 ≤ k → k < q → ∀ s, s ≤ t → t ≤ s + 2 * (q - 1 - k) → run q x s i ≠ k := by
  apply Classical.byContradiction
  intro no
  obtain ⟨T1, p, p0, hc⟩ := hc
  have hc : ∀ t, T1 ≤ t → run q x (t + p) i = run q x t i := hc
  have hX := halfPlane h i
  have i0 : i + ((0 : Nat) : Int) = i := by omega
  refine key hq h i (T + T1 + 2 * q) p p0 (fun t ht => hc t (by omega)) (fun t ht z => ?_)
  apply Classical.byContradiction
  intro ne
  refine no ⟨t, by omega, z, fun k k1 kq s s1 s2 e => ne ?_⟩
  exact (same_zeros hX (hX.shift p) (a := s) (K := q - 1 - k)
    (fun u hu => by simp only [i0]; exact (hc u (by omega)).symm)
    k1 (by omega) (by simp only [i0]; exact e) s1 s2 (by simp only [i0]; exact z)).symm

/-- **A repeating column pauses in every nonzero color**: each color `k ≥ 1` is absent, after every time, from
`2 (q - k) - 1` consecutive ticks. -/
theorem long_gap {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    (hc : EventuallyPeriodic (fun t => run q x t i)) {k : Nat} (hk : 1 ≤ k) (hkq : k < q)
        (T : Nat) :
    ∃ t, T ≤ t ∧ ∀ s, t ≤ s → s + 1 < t + 2 * (q - k) → run q x s i ≠ k := by
  obtain ⟨t, ht, _, st⟩ := staircase hq h i hc T
  exact ⟨t - 2 * (q - 1 - k), by omega, fun s s1 s2 => st k hk hkq s (by omega) (by omega)⟩

/-- **The period is at least `2 q - 2`.** -/
theorem period_ge {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int) {T p : Nat}
    (hp : 0 < p) (hc : ∀ t, T ≤ t → run q x (t + p) i = run q x t i) : 2 * q - 2 ≤ p := by
  have ep : EventuallyPeriodic (fun t => run q x t i) := ⟨T, p, hp, hc⟩
  obtain ⟨t, ht, gap⟩ := long_gap hq h i ep (Nat.le_refl 1) (by omega) T
  obtain ⟨u, hu, e⟩ := shows_every_color hq h i ep (k := 1) (by omega) t
  apply Classical.byContradiction
  intro small
  refine gap (t + (u - t) % p) (by omega) ?_ ?_
  · have := Nat.mod_lt (u - t) hp
    omega
  · have m := Rule30MaskedAnchors.output_period_mul (f := fun t => run q x t i) hc
      ((u - t) / p) (t + (u - t) % p) (by omega)
    have d : t + (u - t) % p + (u - t) / p * p = u := by
      have := Nat.mod_add_div (u - t) p
      rw [Nat.mul_comm] at this
      omega
    simp only [d] at m
    rw [← m, e]

end Rule30EveryColor
end Ruliology.CellularAutomata
