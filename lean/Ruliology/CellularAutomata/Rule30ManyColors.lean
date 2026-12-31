module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-!
# Rule 30's recipe with any number of colors: a word that every repeating column must show

Rule 30 is `x' = l + [c or r is black]` modulo 2. For `q` colors `0, ..., q - 1` take

  `x' = l + [c ≠ 0 or r ≠ 0]` modulo `q`   (`f`; for `q = 2` this is Rule 30, `run_two`).

Start from any row with a leftmost nonzero cell; nothing is assumed about its right side.
Consider the words `q - 2, q - 1, w, 0`, where `w` is nonempty with letters `0` and `q - 1` only.

* `avoiding_not_periodic`: for every `q ≥ 2`, a column that shows no such word from some time on is
  not eventually periodic, with any period.
* `periodic_shows_all`: equivalently, an eventually periodic column shows such words for ever.
* `period_ge_four`: for every `q ≥ 3`, no column has eventual period 1, 2 or 3.

For `q = 2` the condition only says that the column is not eventually constant, which is known
(`Rule30FiniteConfigs.no_column_eventually_constant`), and `shows_two` derives it from there. For
`q ≥ 3` it also excludes the periods 2 and 3, which are open for the center column of Rule 30.

**Method for `q ≥ 3`** (`periodic_shows`). Beside a nonzero cell the right neighbor has no
influence. So if a column repeats, and the zeros of the next column repeat at the times when the
first column is `0`, then all columns further left repeat with the same period; this contradicts the
left edge, which moves one cell per step (`key`). It remains to predict those zeros.
* The column shows an inner color, one of `1, ..., q - 2`, at some late time (`predict`). One step
  later the next column is nonzero, whatever stands to the right, because `a + 0` and `a + 1` are
  both nonzero. From then on the next column is `0` beside a `0` exactly when the previous color was
  `q - 1`, until the stated word occurs.
* The column finally has only the colors `0` and `q - 1`. Then either the same prediction starts at
  some late time (`H_run`), or the next column is `0` beside every late `0`.

For `q = 2` there is no inner color, since `1 + 1 = 0`, and this proof stops.

**What this does not show.** It does not exclude a repeating column for any single `q`, and it gives
nothing new about Rule 30. We know of no repeating column, so the word may never be needed.

**Related work.** That two adjacent columns are not both eventually periodic is due to E. Jen for
Rule 30 (Physica D 45 (1990), 3-18). J. Kopra, arXiv:2202.13809, Theorem 3.5, proves it for all
rapidly left expansive automata, from any row with a leftmost nonzero cell; the rule `f` is one of
them, with width 2, for every `q ≥ 2`. `key` follows from that theorem, because its hypothesis makes
the column on the left repeat too. It is proved here directly, as the `q`-color form of masked Jen
(`Rule30MaskedJen`, `Rule30FiniteMaskedJen`). The new step is the prediction of the zeros. For single
columns, J. Kopra, arXiv:2005.05112, Proposition 2.8, proves aperiodicity for the automata
multiplying by `a / b` in base `a b`, with `a > b > 1` coprime, from any row that represents a
positive real number.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30ManyColors

/-- New color of a cell from its left neighbour `l`, its own color `c` and its right neighbour `r`;
the colors are `0, …, q-1`. -/
def f (q l c r : Nat) : Nat := (l + if c = 0 ∧ r = 0 then 0 else 1) % q

/-- With two colors the rule is Rule 30. -/
theorem two_colors (l c r : Bool) :
    f 2 l.toNat c.toNat r.toNat = (Rule30Jen.rule l c r).toNat := by
  cases l <;> cases c <;> cases r <;> rfl

def step (q : Nat) (x : Int → Nat) : Int → Nat := fun i => f q (x (i - 1)) (x i) (x (i + 1))

/-- `run q x t i` is the color of cell `i` after `t` ticks from the row `x`. -/
def run (q : Nat) (x : Int → Nat) : Nat → Int → Nat
  | 0 => x
  | t + 1 => step q (run q x t)

def EventuallyPeriodic (u : Nat → Nat) : Prop := ∃ T p, 0 < p ∧ ∀ t, T ≤ t → u (t + p) = u t

/-- A row of colors `0, …, q-1` with a leftmost nonzero cell. Nothing is assumed about the right side. -/
structure LeftStart (q : Nat) (x : Int → Nat) : Prop where
  colors : ∀ i, x i < q
  left : ∃ a, x a ≠ 0 ∧ ∀ i, i < a → x i = 0

/-- A row of colors `0, …, q-1` with finitely many nonzero cells, at least one. -/
structure FiniteNonzero (q : Nat) (x : Int → Nat) : Prop where
  colors : ∀ i, x i < q
  nonzero : ∃ i, x i ≠ 0
  finite : ∃ N : Nat, ∀ i : Int, (i < -(N : Int) ∨ (N : Int) < i) → x i = 0

theorem least (p : Nat → Prop) (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, m < n → ¬ p m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ m, m < n ∧ p m
    · obtain ⟨m, hm, pm⟩ := c
      exact ih m hm pm
    · exact ⟨n, hn, fun m hm pm => c ⟨m, hm, pm⟩⟩

theorem FiniteNonzero.leftStart {q : Nat} {x : Int → Nat} (h : FiniteNonzero q x) : LeftStart q x := by
  refine ⟨h.colors, ?_⟩
  obtain ⟨i, hi⟩ := h.nonzero
  obtain ⟨N, hN⟩ := h.finite
  have hiN : -(N : Int) ≤ i := by
    apply Int.not_lt.mp
    intro hlt
    exact hi (hN i (Or.inl hlt))
  have ex : ∃ n : Nat, x ((n : Int) - N) ≠ 0 := by
    refine ⟨(i + N).toNat, ?_⟩
    have e : (((i + N).toNat : Nat) : Int) - N = i := by omega
    rw [e]; exact hi
  obtain ⟨n, hn, hmin⟩ := least _ ex
  refine ⟨(n : Int) - N, hn, ?_⟩
  intro j hj
  by_cases c : j < -(N : Int)
  · exact hN j (Or.inl c)
  · have e : (((j + N).toNat : Nat) : Int) - N = j := by omega
    have := hmin (j + N).toNat (by omega)
    rw [e] at this
    exact Classical.byContradiction this

/-! ### The rule in linear arithmetic -/

theorem f_spec {q l : Nat} (hl : l < q) (c r : Nat) :
    (c = 0 ∧ r = 0 ∧ f q l c r = l) ∨
    ((c ≠ 0 ∨ r ≠ 0) ∧ ((l + 1 < q ∧ f q l c r = l + 1) ∨ (l + 1 = q ∧ f q l c r = 0))) := by
  by_cases h : c = 0 ∧ r = 0
  · left
    refine ⟨h.1, h.2, ?_⟩
    unfold f
    split
    · rw [Nat.add_zero, Nat.mod_eq_of_lt hl]
    · next g => exact absurd h g
  · right
    refine ⟨by omega, ?_⟩
    have e : f q l c r = (l + 1) % q := by
      unfold f
      split
      · next g => exact absurd g h
      · rfl
    rcases Nat.lt_or_ge (l + 1) q with g | g
    · exact Or.inl ⟨g, by rw [e, Nat.mod_eq_of_lt g]⟩
    · have g' : l + 1 = q := by omega
      exact Or.inr ⟨g', by rw [e, g', Nat.mod_self]⟩

theorem run_lt {q : Nat} {x : Int → Nat} (hx : ∀ i, x i < q) (t : Nat) (i : Int) : run q x t i < q := by
  cases t with
  | zero => exact hx i
  | succ t => exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (hx i))

/-- The left edge moves left by one cell per tick. -/
theorem edge {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} {a : Int} (h0 : x a ≠ 0) (hl : ∀ i, i < a → x i = 0) (t : Nat) :
    run q x t (a - t) ≠ 0 ∧ ∀ i, i < a - t → run q x t i = 0 := by
  induction t with
  | zero => simpa [run] using ⟨h0, hl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · show f q (run q x t (a - ((t + 1 : Nat) : Int) - 1)) (run q x t (a - ((t + 1 : Nat) : Int)))
        (run q x t (a - ((t + 1 : Nat) : Int) + 1)) ≠ 0
      rw [h2 _ (by omega), h2 (a - ((t + 1 : Nat) : Int)) (by omega),
        show a - ((t + 1 : Nat) : Int) + 1 = a - t by omega]
      have := f_spec (show 0 < q by omega) 0 (run q x t (a - t))
      omega
    · intro i hi
      show f q (run q x t (i - 1)) (run q x t i) (run q x t (i + 1)) = 0
      rw [h2 _ (by omega), h2 i (by omega), h2 _ (by omega)]
      have := f_spec (show 0 < q by omega) 0 0
      omega

/-- The rule can be solved for the left neighbour, and the right neighbour matters only beside a `0`. -/
theorem left_unique {q l l' c r r' : Nat} (hl : l < q) (hl' : l' < q) (hr : c = 0 → (r = 0 ↔ r' = 0))
    (e : f q l c r = f q l' c r') : l = l' := by
  have h1 := f_spec hl c r
  have h2 := f_spec hl' c r'
  by_cases hc : c = 0
  · have := hr hc
    omega
  · omega

/-- **Key lemma** (any number `q ≥ 2` of colors). A column cannot repeat from some tick on if, at the ticks where it
shows `0`, the zeros of the next column repeat with the same period. -/
theorem key {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int) (T p : Nat) (hp : 0 < p)
    (hc : ∀ t, T ≤ t → run q x (t + p) i = run q x t i)
    (hb : ∀ t, T ≤ t → run q x t i = 0 → (run q x (t + p) (i + 1) = 0 ↔ run q x t (i + 1) = 0)) : False := by
  obtain ⟨hx, a, h0, hl⟩ := h
  have all : ∀ n : Nat, (∀ t, T ≤ t → run q x (t + p) (i - n) = run q x t (i - n)) ∧
      (∀ t, T ≤ t → run q x t (i - n) = 0 → (run q x (t + p) (i - n + 1) = 0 ↔ run q x t (i - n + 1) = 0)) := by
    intro n
    induction n with
    | zero => simpa using ⟨hc, hb⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have e : i - ((n + 1 : Nat) : Int) + 1 = i - n := by omega
      have e' : i - (n : Int) - 1 = i - ((n + 1 : Nat) : Int) := by omega
      constructor
      · intro t ht
        have r1 : run q x (t + p + 1) (i - n) = run q x (t + 1) (i - n) := by
          rw [show t + p + 1 = t + 1 + p by omega]; exact h1 (t + 1) (by omega)
        have r2 : f q (run q x (t + p) (i - n - 1)) (run q x (t + p) (i - n)) (run q x (t + p) (i - n + 1))
            = f q (run q x t (i - n - 1)) (run q x t (i - n)) (run q x t (i - n + 1)) := r1
        rw [h1 t ht, e'] at r2
        exact left_unique (run_lt hx _ _) (run_lt hx _ _) (h2 t ht) r2
      · intro t ht _
        rw [e, h1 t ht]
  have iter : ∀ (j : Nat) (m : Nat), run q x (T + m * p) (i - j) = run q x T (i - j) := by
    intro j m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.succ_mul, ← Nat.add_assoc, (all j).1 _ (by omega), ihm]
  let m := (a - T - i).natAbs + 1
  have hm : m ≤ m * p := Nat.le_mul_of_pos_right m hp
  have hj : i - (((i - (a - ((T + m * p : Nat) : Int))).toNat : Nat) : Int) = a - ((T + m * p : Nat) : Int) := by
    have : a - ((T + m * p : Nat) : Int) ≤ i := by
      have : (m : Int) ≤ ((m * p : Nat) : Int) := by exact_mod_cast hm
      omega
    omega
  have e := iter (i - (a - ((T + m * p : Nat) : Int))).toNat m
  rw [hj] at e
  apply (edge hq h0 hl (T + m * p)).1
  rw [e]
  apply (edge hq h0 hl T).2
  have : (1 : Int) ≤ ((m * p : Nat) : Int) := by
    have : 1 ≤ m * p := Nat.le_trans (Nat.le_add_left 1 _) hm
    exact_mod_cast this
  omega

/-! ### Which words a repeating column must show (`q ≥ 3`) -/

/-- From tick `T` on the word `q-2, q-1, w, 0` occurs, where `w` is nonempty and has only letters `0` and `q-1`. -/
def Shows (q : Nat) (c : Nat → Nat) (T : Nat) : Prop :=
  ∃ t n, T ≤ t ∧ 0 < n ∧ c t + 2 = q ∧ c (t + 1) + 1 = q ∧ (∀ j, j < n → c (t + 2 + j) = 0 ∨ c (t + 2 + j) + 1 = q) ∧
    c (t + 2 + n) = 0

/-- An inner color, one of `1, …, q-2`. For `q = 2` there is none. -/
def Inner (q c : Nat) : Prop := c ≠ 0 ∧ c + 1 ≠ q

/-- The state in which the next column is predictable: `y` is not `q-1`, and `y`, `z` are not both `0`. -/
def H (q y z : Nat) : Prop := y + 1 ≠ q ∧ (y ≠ 0 ∨ z ≠ 0)

theorem H_step {q c y z w : Nat} (hq : 3 ≤ q) (hc : c < q) (hy : y < q) (o : c = 0 ∨ c + 1 = q) (h : H q y z) :
    H q (f q c y z) (f q y z w) := by
  unfold H at *
  have a := f_spec hc y z
  have b := f_spec hy z w
  omega

theorem H_val {q c y z : Nat} (hc : c < q) (h : H q y z) : f q c y z = 0 ↔ c + 1 = q := by
  unfold H at h
  have a := f_spec hc y z
  omega

/-- The right half: columns `c, y, z` and an unrestricted fourth column. -/
structure Half (q : Nat) (c y z w : Nat → Nat) : Prop where
  hc : ∀ t, c t < q
  hy : ∀ t, y t < q
  sy : ∀ t, y (t + 1) = f q (c t) (y t) (z t)
  sz : ∀ t, z (t + 1) = f q (y t) (z t) (w t)

theorem H_run {q : Nat} (hq : 3 ≤ q) {c y z w : Nat → Nat} (h : Half q c y z w) {t : Nat} (h0 : H q (y t) (z t)) (n : Nat)
    (hn : ∀ j, j < n → c (t + j) = 0 ∨ c (t + j) + 1 = q) : H q (y (t + n)) (z (t + n)) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have := ih (fun j hj => hn j (by omega))
    rw [← Nat.add_assoc, h.sy, h.sz]
    exact H_step hq (h.hc _) (h.hy _) (hn n (by omega)) this

theorem last_of {p : Nat → Prop} {v t : Nat} (hv : p v) (hvt : v ≤ t) :
    ∃ s, v ≤ s ∧ s ≤ t ∧ p s ∧ ∀ j, s < j → j ≤ t → ¬ p j := by
  induction t with
  | zero => exact ⟨0, hvt, Nat.le_refl _, by rw [show v = 0 by omega] at hv; exact hv, fun j h1 h2 => by omega⟩
  | succ t ih =>
    by_cases e : p (t + 1)
    · exact ⟨t + 1, hvt, Nat.le_refl _, e, fun j h1 h2 => by omega⟩
    · have hvt' : v ≤ t := by
        rcases Nat.lt_or_ge t v with h | h
        · exact absurd (show p (t + 1) by rw [show t + 1 = v by omega]; exact hv) e
        · exact h
      obtain ⟨s, a1, a2, a3, a4⟩ := ih hvt'
      refine ⟨s, a1, by omega, a3, fun j h1 h2 => ?_⟩
      rcases Nat.lt_or_ge t j with h | h
      · rw [show j = t + 1 by omega]; exact e
      · exact a4 j h1 h

/-- If the column `c` has an inner color at a tick `v ≥ T` and `q-2, q-1, w, 0` does not occur from `T` on, the next
column is `0` beside a later `0` exactly if the previous color of `c` was `q-1`. -/
theorem predict {q : Nat} (hq : 3 ≤ q) {c y z w : Nat → Nat} (h : Half q c y z w) {T v : Nat} (hT : T ≤ v)
    (hv : Inner q (c v)) (hn : ¬ Shows q c T) (t : Nat) (ht : v ≤ t) (h0 : c (t + 1) = 0) :
    y (t + 1) = 0 ↔ c t + 1 = q := by
  obtain ⟨s, s1, s2, s3, s4⟩ := last_of (p := fun t => Inner q (c t)) hv ht
  have outer : ∀ j, s < j → j ≤ t → c j = 0 ∨ c j + 1 = q := by
    intro j h1 h2
    have := s4 j h1 h2
    unfold Inner at this
    omega
  -- an inner color makes the next column nonzero one tick later, whatever stands to the right
  have ys := f_spec (h.hc s) (y s) (z s)
  rw [← h.sy] at ys
  unfold Inner at s3
  rcases Nat.eq_or_lt_of_le s2 with e | lt
  · subst e; omega
  · by_cases c2 : c s + 2 = q
    · have y2 := f_spec (h.hc (s + 1)) (y (s + 1)) (z (s + 1))
      rw [← h.sy] at y2
      rcases outer (s + 1) (by omega) (by omega) with c1 | c1
      · have h2 : H q (y (s + 2)) (z (s + 2)) := by
          show H q (y (s + 1 + 1)) (z (s + 2))
          unfold H
          omega
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt lt) with e | lt2
        · rw [← e]
          show y (s + 1 + 1) = 0 ↔ c (s + 1) + 1 = q
          omega
        · have := H_run hq h h2 (t - (s + 2)) (fun j hj => outer _ (by omega) (by omega))
          rw [show s + 2 + (t - (s + 2)) = t by omega] at this
          rw [h.sy]
          exact H_val (h.hc _) this
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt lt) with e | lt2
        · rw [← e]
          show y (s + 1 + 1) = 0 ↔ c (s + 1) + 1 = q
          omega
        · exfalso
          refine hn ⟨s, t - s - 1, by omega, by omega, c2, c1, ?_, ?_⟩
          · intro j hj; exact outer _ (by omega) (by omega)
          · rw [show s + 2 + (t - s - 1) = t + 1 by omega]; exact h0
    · have h1 : H q (y (s + 1)) (z (s + 1)) := by
        unfold H
        omega
      have := H_run hq h h1 (t - (s + 1)) (fun j hj => outer _ (by omega) (by omega))
      rw [show s + 1 + (t - (s + 1)) = t by omega] at this
      rw [h.sy]
      exact H_val (h.hc _) this

theorem right_half {q : Nat} {x : Int → Nat} (hx : ∀ i, x i < q) (i : Int) :
    Half q (fun t => run q x t i) (fun t => run q x t (i + 1)) (fun t => run q x t (i + 2))
      (fun t => run q x t (i + 3)) where
  hc t := run_lt hx _ _
  hy t := run_lt hx _ _
  sy t := by
    show f q (run q x t (i + 1 - 1)) (run q x t (i + 1)) (run q x t (i + 1 + 1)) = _
    rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
  sz t := by
    show f q (run q x t (i + 2 - 1)) (run q x t (i + 2)) (run q x t (i + 2 + 1)) = _
    rw [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega]

/-- If beside every later `0` the next column is `0` exactly after a `q-1`, the column does not repeat. -/
theorem no_repeat_of_predict {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    (hc : EventuallyPeriodic (fun t => run q x t i)) (v : Nat)
    (hp : ∀ t, v ≤ t → run q x (t + 1) i = 0 → (run q x (t + 1) (i + 1) = 0 ↔ run q x t i + 1 = q)) : False := by
  obtain ⟨T, p, p0, hc⟩ := hc
  refine key hq h i (T + v + 1) p p0 (fun t ht => hc t (by omega)) ?_
  intro t ht h0
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have e1 := hc (s + 1) (by omega)
  have e2 := hc s (by omega)
  simp only at e1 e2
  rw [hp s (by omega) h0, show s + 1 + p = s + p + 1 by omega,
    hp (s + p) (by omega) (by rw [show s + p + 1 = s + 1 + p by omega, e1]; exact h0), e2]

/-- **All periods at once, every number `q ≥ 3` of colors.** Let there be a leftmost nonzero cell and nothing else be
assumed. An eventually periodic column shows, again and again, the word `q-2, q-1, w, 0` with a nonempty `w` of
letters `0` and `q-1`. -/
theorem periodic_shows {q : Nat} (hq : 3 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    (hc : EventuallyPeriodic (fun t => run q x t i)) (T : Nat) : Shows q (fun t => run q x t i) T := by
  apply Classical.byContradiction
  intro hn
  have R := right_half h.colors i
  by_cases c1 : ∃ v, T ≤ v ∧ Inner q (run q x v i)
  · obtain ⟨v, hv, h1⟩ := c1
    exact no_repeat_of_predict (by omega) h i hc v (fun t ht h0 => predict hq R hv h1 hn t ht h0)
  · have outer : ∀ t, T ≤ t → run q x t i = 0 ∨ run q x t i + 1 = q := by
      intro t ht
      have : ¬ Inner q (run q x t i) := fun e => c1 ⟨t, ht, e⟩
      unfold Inner at this
      omega
    by_cases c2 : ∃ v, T ≤ v ∧ H q (run q x v (i + 1)) (run q x v (i + 2))
    · obtain ⟨v, hv, h1⟩ := c2
      refine no_repeat_of_predict (by omega) h i hc v (fun t ht _ => ?_)
      have := H_run hq R h1 (t - v) (fun j _ => outer _ (by omega))
      rw [show v + (t - v) = t by omega] at this
      have e := R.sy t
      rw [e]
      exact H_val (R.hc _) this
    · have noH : ∀ t, T ≤ t → ¬ H q (run q x t (i + 1)) (run q x t (i + 2)) := fun t ht e => c2 ⟨t, ht, e⟩
      have zero : ∀ t, T ≤ t → run q x t i = 0 → run q x t (i + 1) = 0 := by
        intro t ht h0
        apply Classical.byContradiction
        intro ne
        apply noH (t + 1) (by omega)
        have e : run q x (t + 1) (i + 1) = f q (run q x t i) (run q x t (i + 1)) (run q x t (i + 2)) := R.sy t
        have a := f_spec (run_lt h.colors t i) (run q x t (i + 1)) (run q x t (i + 2))
        rw [← e, h0] at a
        unfold H
        omega
      obtain ⟨T1, p, p0, hc⟩ := hc
      refine key (by omega) h i (T + T1) p p0 (fun t ht => hc t (by omega)) ?_
      intro t ht h0
      have e1 := hc t (by omega)
      simp only at e1
      constructor
      · intro _; exact zero t (by omega) h0
      · intro _; exact zero (t + p) (by omega) (by rw [e1]; exact h0)

/-- For every number `q ≥ 3` of colors, no column is eventually periodic with a period `p ≤ 3`. -/
theorem period_ge_four {q : Nat} (hq : 3 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int) (p : Nat) (hp : 0 < p)
    (h3 : p ≤ 3) (T : Nat) : ¬ ∀ t, T ≤ t → run q x (t + p) i = run q x t i := by
  intro hc
  obtain ⟨t, n, ht, hn, c1, c2, c3, c4⟩ := periodic_shows hq h i ⟨T, p, hp, hc⟩ T
  simp only at c1 c2 c3 c4
  have e := hc t ht
  have c5 := c3 0 hn
  rw [Nat.add_zero] at c5
  match p, hp, h3 with
  | 1, _, _ => omega
  | 2, _, _ => omega
  | 3, _, _ =>
    rcases Nat.lt_or_ge 1 n with g | g
    · have := c3 1 g
      rw [show t + 2 + 1 = t + 3 by omega] at this
      omega
    · rw [show t + 2 + n = t + 3 by omega] at c4
      omega

/-! ### Two colors, and all numbers of colors together -/

/-- With two colors the whole evolution, not only the local rule, is the kit's Rule 30. -/
theorem run_two (x : Int → Bool) : ∀ (t : Nat) (i : Int),
    run 2 (fun j => (x j).toNat) t i = (Rule30Realization.evol x t i).toNat
  | 0, _ => rfl
  | t + 1, i => by
    show f 2 (run 2 _ t (i - 1)) (run 2 _ t i) (run 2 _ t (i + 1)) = _
    rw [run_two x t, run_two x t, run_two x t, two_colors]
    rfl

/-- For two colors the word occurs in every column, periodic or not: it follows from
`Rule30FiniteConfigs.no_column_eventually_constant`. -/
theorem shows_two {x : Int → Nat} (h : LeftStart 2 x) (i : Int) (T : Nat) :
    Shows 2 (fun t => run 2 x t i) T := by
  obtain ⟨hx, a, h0, hl⟩ := h
  have ex : x = fun j => (decide (x j = 1)).toNat := by
    funext j
    have := hx j
    by_cases e : x j = 1
    · simp [e]
    · have : x j = 0 := by omega
      simp [this]
  have lo : (fun j => decide (x j = 1)) a = true := by
    have := hx a
    exact decide_eq_true (by omega)
  have zero : ∀ p, p < a → (fun j => decide (x j = 1)) p = false := by
    intro p hp
    exact decide_eq_false (by rw [hl p hp]; omega)
  have nc := Rule30FiniteConfigs.no_column_eventually_constant lo zero i
  have lt : ∀ t, run 2 x t i < 2 := fun t => run_lt hx t i
  have val : ∀ t, run 2 x t i = (Rule30Realization.evol (fun j => decide (x j = 1)) t i).toNat := by
    intro t
    have := run_two (fun j => decide (x j = 1)) t i
    rw [← ex] at this
    exact this
  have often : ∀ (b : Bool) (S : Nat), ∃ t, S ≤ t ∧ run 2 x t i = b.toNat := by
    intro b S
    apply Classical.byContradiction
    intro no
    apply nc
    refine ⟨S, !b, fun t ht => ?_⟩
    have ne : run 2 x t i ≠ b.toNat := fun e => no ⟨t, ht, e⟩
    rw [val] at ne
    revert ne
    cases Rule30Realization.evol (fun j => decide (x j = 1)) t i <;> cases b <;> simp
  obtain ⟨u, hu, u0⟩ := often false T
  obtain ⟨v, hv, v1⟩ := often true u
  obtain ⟨s, s1, s2, s3, s4⟩ := last_of (p := fun t => run 2 x t i = 0) u0 hv
  have v1' : run 2 x v i = 1 := v1
  have sv : s ≠ v := by intro e; subst e; omega
  have s5 := s4 (s + 1) (by omega) (by omega)
  have l5 := lt (s + 1)
  obtain ⟨m, hm, m0⟩ := often false (s + 3)
  refine ⟨s, m - (s + 2), by omega, by omega, ?_, ?_, ?_, ?_⟩
  · show run 2 x s i + 2 = 2; omega
  · show run 2 x (s + 1) i + 1 = 2; omega
  · intro j _
    show run 2 x (s + 2 + j) i = 0 ∨ run 2 x (s + 2 + j) i + 1 = 2
    have := lt (s + 2 + j)
    omega
  · show run 2 x (s + 2 + (m - (s + 2))) i = 0
    rw [show s + 2 + (m - (s + 2)) = m by omega]; exact m0

/-- One statement for Rule 30 and all its relatives. -/
theorem periodic_shows_all {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    (hc : EventuallyPeriodic (fun t => run q x t i)) (T : Nat) : Shows q (fun t => run q x t i) T := by
  rcases Nat.eq_or_lt_of_le hq with e | g
  · subst e; exact shows_two h i T
  · exact periodic_shows g h i hc T

/-- **The contrapositive.** A column that shows no word `q - 2, q - 1, w, 0` from some time on is not
eventually periodic. -/
theorem avoiding_not_periodic {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    {T : Nat} (hn : ¬ Shows q (fun t => run q x t i) T) : ¬ EventuallyPeriodic (fun t => run q x t i) :=
  fun hc => hn (periodic_shows_all hq h i hc T)

/-- Every finite nonzero row has a leftmost nonzero cell, so the theorems apply to it. -/
theorem periodic_shows_finite {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : FiniteNonzero q x) (i : Int)
    (hc : EventuallyPeriodic (fun t => run q x t i)) (T : Nat) : Shows q (fun t => run q x t i) T :=
  periodic_shows_all hq h.leftStart i hc T

end Rule30ManyColors
end Ruliology.CellularAutomata
