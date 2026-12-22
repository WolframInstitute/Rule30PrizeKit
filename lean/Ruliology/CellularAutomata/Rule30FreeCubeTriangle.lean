module

public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Free-cube spacetime triangle independence for Rule 30

On the free Boolean cube, let `U i j v` be the cell at depth `j` after `i` Rule 30 ticks
from the row `v`, in the kit's left-half depth convention
`U (i + 1) j v = rule (U i (j + 1) v) (U i j v) (U i (j - 1) v)`.

For every `w` and `h`, the spacetime triangle cells `U i j` with `i ≤ h`, `i ≤ j` and
`j + i ≤ w` are linearly independent over `F_2` (`free_cube_triangle_indep`), together with
the constant function (`free_cube_triangle_affine_indep`). Independence already holds on the
sparse witness set of single-black rows and odd-distance two-black rows
(`sparse_witness_indep`), one witness per cell: `w + 1 + w * w / 4` cells at `h = w / 2`
(`length_triangle_half`).

Mechanism: the quadratic term of Rule 30.
* `diff1_U_high`: `Δ_{j+i} U i j = 1` (left-permutivity at the far boundary).
* `diff1_U_low`: `Δ_a U (m + 1) (a + m + 1) = ∏_{k ≤ m} (1 + U k (a + k + 1))`.
* `diff2_U`: `Δ_{a + 2m + 1} Δ_a U (m + 1) (a + m + 1) = ∏_{k < m} (1 + U k (a + k + 1))`.
At the white row the pivot derivative is `1`, and every later cell in the order
(`j - i` increasing, `i` decreasing) has derivative `0`.

For rule 90 every second derivative vanishes and the triangle spans only `w + 1` dimensions.
The statement concerns the local rule on free rows, not the orbit of the single seed.

Contributed by Katip Kurtuluş with Claude (Anthropic), ChatGPT (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30FreeCubeTriangle

open Rule30Jen

private theorem rule_eq (l c r : Bool) : rule l c r = xor l (c || r) := by
  unfold rule
  cases l <;> cases c <;> cases r <;> rfl

/-! ## Section 1: Spacetime triangle evolution and light cone -/

/-- Cell at depth `j` after `i` Rule 30 ticks from free row `v : Nat → Bool`. -/
def U : Nat → Nat → (Nat → Bool) → Bool
  | 0, j, v => v j
  | i + 1, j, v => rule (U i (j + 1) v) (U i j v) (U i (j - 1) v)

theorem U_succ (i j : Nat) (v : Nat → Bool) :
    U (i + 1) j v = rule (U i (j + 1) v) (U i j v) (U i (j - 1) v) := rfl

/-- The all-white row. -/
def zeroRow : Nat → Bool := fun _ => false

theorem U_zero (i j : Nat) : U i j zeroRow = false := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [U, ih (j + 1), ih j, ih (j - 1), rule_eq]
    rfl

/-- Light-cone locality: for `i ≤ j`, `U i j v` depends only on `v k` for `j - i ≤ k ≤ j + i`. -/
theorem U_congr {i j : Nat} {v v' : Nat → Bool} (hij : i ≤ j)
    (h : ∀ k, j - i ≤ k → k ≤ j + i → v k = v' k) :
    U i j v = U i j v' := by
  induction i generalizing j with
  | zero => exact h j (by omega) (by omega)
  | succ i ih =>
    rw [U, U,
      ih (j := j + 1) (by omega) (fun k h1 h2 => h k (by omega) (by omega)),
      ih (j := j) (by omega) (fun k h1 h2 => h k (by omega) (by omega)),
      ih (j := j - 1) (by omega) (fun k h1 h2 => h k (by omega) (by omega))]

/-! ## Section 2: Boolean differences and the second-derivative formula -/

/-- Flip bit `p` of a row `v`. -/
def flip (p : Nat) (v : Nat → Bool) (k : Nat) : Bool :=
  if k = p then !v k else v k

theorem flip_self (p : Nat) (v : Nat → Bool) : flip p v p = !v p := by
  simp [flip]

theorem flip_ne (p : Nat) (v : Nat → Bool) {k : Nat} (h : k ≠ p) : flip p v k = v k := by
  simp [flip, h]

/-- First Boolean derivative `Δ_p f(v) = f(v ⊕ e_p) ⊕ f(v)`. -/
def diff1 (p : Nat) (f : (Nat → Bool) → Bool) (v : Nat → Bool) : Bool :=
  xor (f (flip p v)) (f v)

/-- Second Boolean derivative `Δ_b Δ_a f(v)`. -/
def diff2 (a b : Nat) (f : (Nat → Bool) → Bool) (v : Nat → Bool) : Bool :=
  diff1 b (diff1 a f) v

/-- Finite Boolean product `∏_{k < n} g k`. -/
def prodBool : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, g => prodBool n g && g n

theorem prodBool_congr : ∀ n {g₁ g₂ : Nat → Bool},
    (∀ k, k < n → g₁ k = g₂ k) → prodBool n g₁ = prodBool n g₂
  | 0, _, _, _ => rfl
  | n + 1, g₁, g₂, h => by
    rw [prodBool, prodBool, prodBool_congr n (fun k hk => h k (by omega)), h n (by omega)]

theorem prodBool_true : ∀ n {g : Nat → Bool},
    (∀ k, k < n → g k = true) → prodBool n g = true
  | 0, _, _ => rfl
  | n + 1, g, h => by
    rw [prodBool, prodBool_true n (fun k hk => h k (by omega)), h n (by omega)]
    rfl

/-- **High-boundary derivative (left-permutivity):** `Δ_{j+i} U i j v = true` for all `i ≤ j`. -/
theorem diff1_U_high : ∀ (i j : Nat) (v : Nat → Bool), i ≤ j →
    diff1 (j + i) (U i j) v = true
  | 0, j, v, _ => by
    unfold diff1 U
    rw [Nat.add_zero, flip_self]
    cases v j <;> rfl
  | i + 1, j, v, hij => by
    unfold diff1
    rw [U, U, rule_eq, rule_eq]
    have hc : U i j (flip (j + (i + 1)) v) = U i j v :=
      U_congr (by omega) fun k _ h2 => by
        exact flip_ne _ _ (by omega)
    have hr : U i (j - 1) (flip (j + (i + 1)) v) = U i (j - 1) v :=
      U_congr (by omega) fun k _ h2 => by
        exact flip_ne _ _ (by omega)
    rw [hc, hr]
    have hih := diff1_U_high i (j + 1) v (by omega)
    unfold diff1 at hih
    rw [show j + 1 + i = j + (i + 1) by omega] at hih
    generalize U i (j + 1) (flip (j + (i + 1)) v) = x at hih ⊢
    generalize U i (j + 1) v = y at hih ⊢
    generalize (U i j v || U i (j - 1) v) = z
    cases x <;> cases y <;> cases z <;> first | rfl | exact Bool.noConfusion hih

/-- **Low-boundary derivative (quadratic AND cascade):**
`Δ_a U (m + 1) (a + m + 1) v = ∏_{k ≤ m} ¬ U k (a + k + 1) v`. -/
theorem diff1_U_low : ∀ (m a : Nat) (v : Nat → Bool),
    diff1 a (U (m + 1) (a + (m + 1))) v =
      prodBool (m + 1) (fun k => !(U k (a + k + 1) v))
  | 0, a, v => by
    unfold diff1
    simp only [U, rule_eq, prodBool, Bool.true_and, show a + 1 - 1 = a by omega, Nat.add_zero]
    rw [flip_ne _ _ (show a + 1 + 1 ≠ a by omega), flip_ne _ _ (show a + 1 ≠ a by omega),
      flip_self]
    cases v (a + 1 + 1) <;> cases v (a + 1) <;> cases v a <;> rfl
  | m + 1, a, v => by
    unfold diff1
    rw [U_succ (m + 1) (a + (m + 1 + 1)) (flip a v), U_succ (m + 1) (a + (m + 1 + 1)) v,
      rule_eq, rule_eq, show a + (m + 1 + 1) - 1 = a + (m + 1) by omega]
    have hl : U (m + 1) (a + (m + 1 + 1) + 1) (flip a v) = U (m + 1) (a + (m + 1 + 1) + 1) v :=
      U_congr (by omega) fun k h1 _ => by
        exact flip_ne _ _ (by omega)
    have hc : U (m + 1) (a + (m + 1 + 1)) (flip a v) = U (m + 1) (a + (m + 1 + 1)) v :=
      U_congr (by omega) fun k h1 _ => by
        exact flip_ne _ _ (by omega)
    rw [hl, hc]
    have hih := diff1_U_low m a v
    unfold diff1 at hih
    rw [prodBool, ← hih, show a + (m + 1) + 1 = a + (m + 1 + 1) by omega]
    generalize U (m + 1) (a + (m + 1 + 1) + 1) v = x
    generalize U (m + 1) (a + (m + 1 + 1)) v = y
    generalize U (m + 1) (a + (m + 1)) (flip a v) = z1
    generalize U (m + 1) (a + (m + 1)) v = z0
    cases x <;> cases y <;> cases z1 <;> cases z0 <;> rfl

/-- **Exact second-derivative formula:**
`Δ_{a + 2m + 1} Δ_a U (m + 1) (a + m + 1) v = ∏_{k < m} ¬ U k (a + k + 1) v`. -/
theorem diff2_U (a m : Nat) (v : Nat → Bool) :
    diff2 a (a + 2 * m + 1) (U (m + 1) (a + (m + 1))) v =
      prodBool m (fun k => !(U k (a + k + 1) v)) := by
  change xor (diff1 a (U (m + 1) (a + (m + 1))) (flip (a + 2 * m + 1) v))
             (diff1 a (U (m + 1) (a + (m + 1))) v) = _
  rw [diff1_U_low, diff1_U_low, prodBool, prodBool]
  have hprod :
      prodBool m (fun k => !(U k (a + k + 1) (flip (a + 2 * m + 1) v))) =
      prodBool m (fun k => !(U k (a + k + 1) v)) := by
    apply prodBool_congr m
    intro k hk
    congr 1
    exact U_congr (by omega) fun r _ h2 => by
      exact flip_ne _ _ (by omega)
  rw [hprod]
  have hhigh := diff1_U_high m (a + m + 1) v (by omega)
  unfold diff1 at hhigh
  rw [show a + m + 1 + m = a + 2 * m + 1 by omega] at hhigh
  generalize prodBool m (fun k => !(U k (a + k + 1) v)) = P
  generalize U m (a + m + 1) (flip (a + 2 * m + 1) v) = z1 at hhigh ⊢
  generalize U m (a + m + 1) v = z0 at hhigh ⊢
  cases P <;> cases z1 <;> cases z0 <;> first | rfl | exact Bool.noConfusion hhigh

/-- At `zeroRow`, the pivot second derivative equals `true`. -/
theorem diff2_U_zero (a m : Nat) :
    diff2 a (a + 2 * m + 1) (U (m + 1) (a + (m + 1))) zeroRow = true := by
  rw [diff2_U]
  apply prodBool_true m
  intro k _
  rw [U_zero]
  rfl

/-- Any row-0 cell vanishes under every distinct-index second derivative. -/
theorem diff2_U_zero_of_row0 {a b : Nat} (hab : a ≠ b) (j : Nat) (v : Nat → Bool) :
    diff2 a b (U 0 j) v = false := by
  unfold diff2 diff1 U
  by_cases ha : j = a <;> by_cases hb : j = b
  · exact absurd (ha.symm.trans hb) hab
  · subst ha
    simp only [flip_self, flip_ne _ _ hb]
    cases v j <;> rfl
  · subst hb
    simp only [flip_self, flip_ne _ _ ha]
    cases v j <;> rfl
  · simp only [flip_ne _ _ ha, flip_ne _ _ hb]
    cases v j <;> rfl

/-- Any cell whose light cone starts strictly above `a` vanishes under `diff2 a b`. -/
theorem diff2_U_zero_of_lt_low {a b i j : Nat} (hij : i ≤ j) (ha : a < j - i) (v : Nat → Bool) :
    diff2 a b (U i j) v = false := by
  have h0 : ∀ u, U i j (flip a u) = U i j u := fun u =>
    U_congr hij fun k h1 _ => by exact flip_ne _ _ (by omega)
  unfold diff2 diff1
  rw [h0, h0]
  cases U i j (flip b v) <;> cases U i j v <;> rfl

/-- Any cell whose light cone ends strictly below `b` vanishes under `diff2 a b`. -/
theorem diff2_U_zero_of_gt_high {a b i j : Nat} (hij : i ≤ j) (hb : j + i < b) (v : Nat → Bool) :
    diff2 a b (U i j) v = false := by
  have h0 : ∀ u, U i j (flip b u) = U i j u := fun u =>
    U_congr hij fun k _ h2 => by exact flip_ne _ _ (by omega)
  have hcomm : flip a (flip b v) = flip b (flip a v) := by
    funext k; unfold flip
    by_cases ha : k = a <;> by_cases hb' : k = b
    · subst ha; subst hb'; rfl
    · subst ha; simp [hb']
    · subst hb'; simp [ha]
    · simp [ha, hb']
  unfold diff2 diff1
  rw [hcomm, h0, h0]
  cases U i j (flip a v) <;> cases U i j v <;> rfl

/-! ## Section 3: Triangle cells and sparse witness set -/

/-- Cells on row `i` inside the spacetime triangle of base width `w + 1`. -/
def rowCells (w i : Nat) : List (Nat × Nat) :=
  (List.range (w + 1 - 2 * i)).map fun k => (i, i + k)

/-- All cells `(i, j)` in the truncated triangle `i ≤ h`, `i ≤ j`, `j + i ≤ w`. -/
def triangle (w : Nat) : Nat → List (Nat × Nat)
  | 0 => rowCells w 0
  | h + 1 => triangle w h ++ rowCells w (h + 1)

theorem mem_rowCells {w i : Nat} {p : Nat × Nat} :
    p ∈ rowCells w i ↔ p.1 = i ∧ i ≤ p.2 ∧ p.2 + i ≤ w := by
  unfold rowCells
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hlt := List.mem_range.mp hk
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨p.2 - i, List.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext h1.symm (by omega)

theorem mem_triangle {w h : Nat} {p : Nat × Nat} :
    p ∈ triangle w h ↔ p.1 ≤ h ∧ p.1 ≤ p.2 ∧ p.2 + p.1 ≤ w := by
  induction h with
  | zero =>
    rw [triangle, mem_rowCells]
    constructor
    · rintro ⟨h1, h2, h3⟩; omega
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩
  | succ h ih =>
    rw [triangle, List.mem_append, ih, mem_rowCells]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, h2, h3⟩
      · exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases heq : p.1 = h + 1
      · exact Or.inr ⟨heq, by omega, by omega⟩
      · exact Or.inl ⟨by omega, h2, h3⟩

private theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨hna, hnd⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
    have heq := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hbeq
    subst heq; exact hna hb

theorem nodup_rowCells (w i : Nat) : (rowCells w i).Nodup := by
  apply nodup_map_inj List.nodup_range
  intro a _ b _ heq
  have h2 := congrArg Prod.snd heq
  dsimp only at h2
  omega

theorem nodup_triangle (w : Nat) : ∀ h, (triangle w h).Nodup
  | 0 => nodup_rowCells w 0
  | h + 1 => by
    rw [triangle, List.nodup_append]
    refine ⟨nodup_triangle w h, nodup_rowCells w (h + 1), fun x hx y hy heq => ?_⟩
    subst heq
    have h1 := (mem_triangle.mp hx).1
    have h2 := (mem_rowCells.mp hy).1
    omega

theorem length_triangle (w : Nat) : ∀ h, 2 * h ≤ w →
    (triangle w h).length = (h + 1) * (w + 1 - h)
  | 0, _ => by simp [triangle, rowCells]
  | h + 1, hh => by
    rw [triangle, List.length_append, length_triangle w h (by omega), rowCells, List.length_map,
      List.length_range]
    obtain ⟨s, hs⟩ : ∃ s, w + 1 - (h + 1) = s := ⟨_, rfl⟩
    have h1 : w + 1 - h = s + 1 := by omega
    have h2 : w + 1 - 2 * (h + 1) = s - (h + 1) := by omega
    have h3 : h + 1 ≤ s := by omega
    rw [hs, h1, h2, Nat.mul_add, Nat.add_mul (h + 1) 1 s, Nat.mul_one, Nat.one_mul]
    generalize (h + 1) * s = P
    omega

theorem length_triangle_half (w : Nat) :
    (triangle w (w / 2)).length = w + 1 + w * w / 4 := by
  rw [length_triangle w (w / 2) (by omega)]
  obtain ⟨m, hm | hm⟩ : ∃ m, w = 2 * m ∨ w = 2 * m + 1 := ⟨w / 2, by omega⟩
  · subst hm
    rw [show 2 * m / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega,
      show 2 * m * (2 * m) = 4 * (m * m) by
        rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc],
      Nat.mul_div_cancel_left _ (by decide : 0 < 4),
      Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    generalize m * m = Q
    omega
  · subst hm
    rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 + 1 - m = m + 2 by omega,
      show (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one,
          Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
        generalize m * m = Q
        omega,
      show (4 * (m * m + m) + 1) / 4 = m * m + m by omega,
      Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    generalize m * m = Q
    omega

/-- Single-black row with its only black cell at `m`. -/
def oneCell (m : Nat) : Nat → Bool := fun k => decide (k = m)

/-- Two-black row with black cells at `a` and `b`. -/
def twoCells (a b : Nat) : Nat → Bool := fun k => decide (k = a ∨ k = b)

theorem flip_zeroRow (p : Nat) : flip p zeroRow = oneCell p := by
  funext k; unfold flip zeroRow oneCell
  by_cases h : k = p <;> simp [h]

theorem flip_flip_zeroRow {a b : Nat} (hab : a ≠ b) :
    flip a (flip b zeroRow) = twoCells a b := by
  funext k; unfold flip zeroRow twoCells
  by_cases ha : k = a <;> by_cases hb : k = b
  · exact absurd (ha.symm.trans hb) hab
  · subst ha; simp [hab]
  · subst hb; simp [Ne.symm hab]
  · simp [ha, hb]

/-- The sparse witnesses: single-black rows (`m ≤ w`) and odd-distance two-black rows
(`a < b < w`, `b - a` odd). There are `w + 1 + w * w / 4` of them, one per triangle cell
(`(0, m) ↦ oneCell m`, `(i + 1, j) ↦ twoCells (j - i - 1) (j + i)`). -/
def IsSparseWitness (w : Nat) (v : Nat → Bool) : Prop :=
  (∃ m, m ≤ w ∧ v = oneCell m) ∨
  (∃ a b, a < b ∧ b < w ∧ (b - a) % 2 = 1 ∧ v = twoCells a b)

/-! ## Section 4: Linear combinations over `F_2` and triangular elimination -/

/-- XOR of `g` over a list of cells. -/
def sumB : List (Nat × Nat) → (Nat × Nat → Bool) → Bool
  | [], _ => false
  | q :: rest, g => xor (g q) (sumB rest g)

theorem sumB_false : ∀ (cells : List (Nat × Nat)) (g : Nat × Nat → Bool),
    (∀ q ∈ cells, g q = false) → sumB cells g = false
  | [], _, _ => rfl
  | q :: rest, g, h => by
    rw [sumB, h q (List.mem_cons_self ..), sumB_false rest g (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    rfl

theorem sumB_single : ∀ (cells : List (Nat × Nat)) (g : Nat × Nat → Bool) (p : Nat × Nat),
    cells.Nodup → p ∈ cells → (∀ q ∈ cells, q ≠ p → g q = false) → sumB cells g = g p
  | [], _, _, _, hp, _ => by cases hp
  | q :: rest, g, p, hnd, hp, h => by
    have ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
    rw [sumB]
    rcases List.mem_cons.mp hp with heq | hrest
    · subst heq
      rw [sumB_false rest g (fun r hr => h r (List.mem_cons_of_mem _ hr)
        (fun e => hq (e ▸ hr))), Bool.xor_false]
    · have hne : q ≠ p := fun e => hq (e ▸ hrest)
      rw [h q (List.mem_cons_self ..) hne, Bool.false_xor]
      exact sumB_single rest g p hnd' hrest (fun r hr hrp => h r (List.mem_cons_of_mem _ hr) hrp)

theorem sumB_congr : ∀ (cells : List (Nat × Nat)) (g₁ g₂ : Nat × Nat → Bool),
    (∀ q ∈ cells, g₁ q = g₂ q) → sumB cells g₁ = sumB cells g₂
  | [], _, _, _ => rfl
  | q :: rest, g₁, g₂, h => by
    rw [sumB, sumB, h q (List.mem_cons_self ..),
      sumB_congr rest g₁ g₂ (fun r hr => h r (List.mem_cons_of_mem _ hr))]

/-- `F_2`-linear combination of triangle cells with Boolean coefficients `c`. -/
def linComb (c : Nat → Nat → Bool) (cells : List (Nat × Nat)) (v : Nat → Bool) : Bool :=
  sumB cells (fun q => c q.1 q.2 && U q.1 q.2 v)

theorem linComb_zero (c : Nat → Nat → Bool) (cells : List (Nat × Nat)) :
    linComb c cells zeroRow = false :=
  sumB_false cells _ (fun q _ => by rw [U_zero]; cases c q.1 q.2 <;> rfl)

theorem diff1_xor (p : Nat) (f g : (Nat → Bool) → Bool) (v : Nat → Bool) :
    diff1 p (fun u => xor (f u) (g u)) v = xor (diff1 p f v) (diff1 p g v) := by
  show xor (xor (f (flip p v)) (g (flip p v))) (xor (f v) (g v)) =
    xor (xor (f (flip p v)) (f v)) (xor (g (flip p v)) (g v))
  cases f (flip p v) <;> cases g (flip p v) <;> cases f v <;> cases g v <;> rfl

theorem diff2_xor (a b : Nat) (f g : (Nat → Bool) → Bool) (v : Nat → Bool) :
    diff2 a b (fun u => xor (f u) (g u)) v = xor (diff2 a b f v) (diff2 a b g v) := by
  unfold diff2
  have h : diff1 a (fun u => xor (f u) (g u)) = fun u => xor (diff1 a f u) (diff1 a g u) :=
    funext fun u => diff1_xor a f g u
  rw [h, diff1_xor]

theorem diff2_sumB (a b : Nat) (v : Nat → Bool) :
    ∀ (cells : List (Nat × Nat)) (G : Nat × Nat → (Nat → Bool) → Bool),
      diff2 a b (fun u => sumB cells (fun q => G q u)) v = sumB cells (fun q => diff2 a b (G q) v)
  | [], _ => rfl
  | q :: rest, G => by
    show diff2 a b (fun u => xor (G q u) (sumB rest (fun q => G q u))) v = _
    rw [diff2_xor, diff2_sumB a b v rest G]
    rfl

theorem diff2_and (a b : Nat) (c : Bool) (f : (Nat → Bool) → Bool) (v : Nat → Bool) :
    diff2 a b (fun u => c && f u) v = (c && diff2 a b f v) := by
  cases c <;> rfl

theorem diff2_linComb (a b : Nat) (c : Nat → Nat → Bool) (cells : List (Nat × Nat))
    (v : Nat → Bool) :
    diff2 a b (linComb c cells) v = sumB cells (fun q => c q.1 q.2 && diff2 a b (U q.1 q.2) v) := by
  unfold linComb
  rw [diff2_sumB a b v cells (fun q u => c q.1 q.2 && U q.1 q.2 u)]
  exact sumB_congr cells _ _ (fun q _ => diff2_and a b _ _ v)

private theorem kill_pos_rows {w : Nat} {c : Nat → Nat → Bool} {cells : List (Nat × Nat)}
    (hnd : cells.Nodup)
    (hin : ∀ p ∈ cells, p.1 ≤ p.2 ∧ p.2 + p.1 ≤ w)
    (hzero : ∀ v, IsSparseWitness w v → linComb c cells v = false) :
    ∀ a d i j, (i, j) ∈ cells → 1 ≤ i → j - i = a → w - i = d → c i j = false := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a iha =>
    intro d
    induction d using Nat.strongRecOn with
    | ind d ihd =>
      intro i j hmem hi ha hd
      have hbounds := hin (i, j) hmem
      have hab : a ≠ a + 2 * i - 1 := by omega
      have hdiff0 : diff2 a (a + 2 * i - 1) (linComb c cells) zeroRow = false := by
        show xor (xor (linComb c cells (flip a (flip (a + 2 * i - 1) zeroRow)))
            (linComb c cells (flip (a + 2 * i - 1) zeroRow)))
          (xor (linComb c cells (flip a zeroRow)) (linComb c cells zeroRow)) = false
        rw [flip_flip_zeroRow hab, flip_zeroRow a, flip_zeroRow (a + 2 * i - 1), linComb_zero,
          hzero (oneCell a) (Or.inl ⟨a, by omega, rfl⟩),
          hzero (oneCell (a + 2 * i - 1)) (Or.inl ⟨a + 2 * i - 1, by omega, rfl⟩),
          hzero (twoCells a (a + 2 * i - 1))
            (Or.inr ⟨a, a + 2 * i - 1, by omega, by omega, by omega, rfl⟩)]
        rfl
      have hpivot : diff2 a (a + 2 * i - 1) (U i j) zeroRow = true := by
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        rw [show j = a + (m + 1) by omega, show a + 2 * (m + 1) - 1 = a + 2 * m + 1 by omega]
        exact diff2_U_zero a m
      rw [diff2_linComb, sumB_single cells _ (i, j) hnd hmem ?_] at hdiff0
      · simpa [hpivot] using hdiff0
      · intro q hq hne
        rcases q with ⟨i', j'⟩
        have hqb := hin (i', j') hq
        show (c i' j' && diff2 a (a + 2 * i - 1) (U i' j') zeroRow) = false
        by_cases hi0 : i' = 0
        · subst hi0
          rw [diff2_U_zero_of_row0 hab j' zeroRow, Bool.and_false]
        · by_cases hlt : j' - i' < a
          · rw [iha (j' - i') hlt (w - i') i' j' hq (by omega) rfl rfl, Bool.false_and]
          · by_cases hgt : a < j' - i'
            · rw [diff2_U_zero_of_lt_low hqb.1 hgt zeroRow, Bool.and_false]
            · by_cases higt : i < i'
              · rw [ihd (w - i') (by omega) i' j' hq (by omega) (by omega) rfl, Bool.false_and]
              · by_cases hilt : i' < i
                · rw [diff2_U_zero_of_gt_high hqb.1 (by omega) zeroRow, Bool.and_false]
                · exact absurd (Prod.ext (by omega) (by omega)) hne

/-! ## Section 5: Main theorems -/

/-- **Sparse-witness linear independence of the Rule 30 spacetime triangle:**
for every `w` and `h`, any `F_2`-linear combination of the cells `U i j`, `(i, j) ∈ triangle w h`,
that vanishes on the sparse witnesses has all coefficients zero. -/
theorem sparse_witness_indep (w h : Nat) (c : Nat → Nat → Bool)
    (hzero : ∀ v, IsSparseWitness w v → linComb c (triangle w h) v = false) :
    ∀ i j, i ≤ h → i ≤ j → j + i ≤ w → c i j = false := by
  have hnd := nodup_triangle w h
  have hin : ∀ p ∈ triangle w h, p.1 ≤ p.2 ∧ p.2 + p.1 ≤ w := fun p hp =>
    let hm := mem_triangle.mp hp; ⟨hm.2.1, hm.2.2⟩
  have hpos : ∀ i j, (i, j) ∈ triangle w h → 1 ≤ i → c i j = false := fun i j hm hi =>
    kill_pos_rows hnd hin hzero (j - i) (w - i) i j hm hi rfl rfl
  intro i j hih hij hjiw
  have hmem : (i, j) ∈ triangle w h := mem_triangle.mpr ⟨hih, hij, hjiw⟩
  by_cases hi : 1 ≤ i
  · exact hpos i j hmem hi
  · obtain rfl : i = 0 := by omega
    have hev := hzero (oneCell j) (Or.inl ⟨j, by omega, rfl⟩)
    unfold linComb at hev
    rw [sumB_single _ _ (0, j) hnd hmem ?_] at hev
    · simpa [U, oneCell] using hev
    · intro q hq hne
      rcases q with ⟨i', j'⟩
      show (c i' j' && U i' j' (oneCell j)) = false
      by_cases hi' : 1 ≤ i'
      · rw [hpos i' j' hq hi', Bool.false_and]
      · obtain rfl : i' = 0 := by omega
        have hjne : j' ≠ j := fun heq => hne (Prod.ext rfl heq)
        simp [U, oneCell, hjne]

/-- **Free-cube triangle linear independence.** -/
theorem free_cube_triangle_indep (w h : Nat) (c : Nat → Nat → Bool)
    (hzero : ∀ v : Nat → Bool, linComb c (triangle w h) v = false) :
    ∀ i j, i ≤ h → i ≤ j → j + i ≤ w → c i j = false :=
  sparse_witness_indep w h c (fun v _ => hzero v)

/-- **Free-cube triangle affine independence** (including the constant function). -/
theorem free_cube_triangle_affine_indep (w h : Nat) (c0 : Bool) (c : Nat → Nat → Bool)
    (hzero : ∀ v : Nat → Bool, xor c0 (linComb c (triangle w h) v) = false) :
    c0 = false ∧ ∀ i j, i ≤ h → i ≤ j → j + i ≤ w → c i j = false := by
  have hc0 : c0 = false := by
    have h0 := hzero zeroRow
    rw [linComb_zero, Bool.xor_false] at h0
    exact h0
  refine ⟨hc0, free_cube_triangle_indep w h c fun v => ?_⟩
  have hv := hzero v
  rwa [hc0, Bool.false_xor] at hv

end Rule30FreeCubeTriangle
end Ruliology.CellularAutomata
