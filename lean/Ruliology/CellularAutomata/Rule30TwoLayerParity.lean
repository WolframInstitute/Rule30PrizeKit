module

public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Two-layer relations of the Rule 30 singleton carry a parity

Write `x j t = cell t (-j)` for the cell at depth `j` and age `t`, and `E d t = cell t (d - t)`
for the `d`-th left diagonal, counted from the moving left edge. A two-layer relation at
offset `a` with coefficients `A` (on depths `0..w`) and `B` (on depths `1..w-1`) is

`L a t = ⊕_j A j · x (a + j) t ⊕ ⊕_j B j · x (a + j) (t + 1)`.

* `E_small`: the first seven left diagonals of the singleton are explicit:
  `E 0 = E 1 = 1`, `E 2 = 0`, `E 4 = 1` and `E 3 = E 5 = E 6 = t mod 2` (for `t ≥ d`).
* `opposite_parity`: if one nonzero coefficient pair `(A, B)` gives a relation at two offsets
  `a`, `a'` of opposite parity, on the ages `a + n`, `a' + n` with `n ≤ w + 4`, then `A = B = 0`.
  The same two-layer relation therefore never holds at two offsets of opposite parity.

Mechanism: the first age at which some term is nonzero is forced to be shared by the two layers
(`A p = B (p + 1) = 1`), and the next six ages see only the diagonals `E 0 .. E 6`. On those
ages the relation becomes seven Boolean equations whose only age dependence is the parity of
`a + p`. No coefficient vector solves them for both parities (`core`). For rule 90 the relation
`x a t + x (a + 2) t + x (a + 1) (t + 1) = 0` holds at every offset.

Contributed by Katip Kurtuluş with Claude (Anthropic), ChatGPT (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30TwoLayerParity

open Rule30Jen

/-- The cell at depth `j` (west of the centre) and age `t`. -/
def x (j t : Nat) : Bool := cell t (-(j : Int))

/-- The `d`-th left diagonal: the cell `d` sites east of the left edge at age `t`. -/
def E (d t : Nat) : Bool := cell t ((d : Int) - t)

theorem x_eq_E {j t : Nat} (h : j ≤ t) : x j t = E (t - j) t := by
  unfold x E; congr 1; omega

theorem x_beyond {j t : Nat} (h : t < j) : x j t = false :=
  cell_eq_false_of_lt t _ (by omega)

/-! ## The first seven diagonals -/

theorem E_zero (t : Nat) : E 0 t = true := by
  unfold E; rw [show ((0 : Nat) : Int) - t = -(t : Int) by omega]; exact cell_left_edge t

theorem E_succ0 (t : Nat) : E 0 (t + 1) = rule false false (E 0 t) := by
  unfold E
  show rule (cell t _) (cell t _) (cell t _) = _
  rw [cell_eq_false_of_lt t _ (by omega), cell_eq_false_of_lt t _ (by omega)]
  congr 2; omega

theorem E_succ1 (t : Nat) : E 1 (t + 1) = rule false (E 0 t) (E 1 t) := by
  unfold E
  show rule (cell t _) (cell t _) (cell t _) = _
  rw [cell_eq_false_of_lt t _ (by omega)]
  congr 2 <;> omega

theorem E_succ (d t : Nat) : E (d + 2) (t + 1) = rule (E d t) (E (d + 1) t) (E (d + 2) t) := by
  unfold E
  show rule (cell t _) (cell t _) (cell t _) = _
  congr 2 <;> omega

/-- The parity bit of an age. -/
def q (t : Nat) : Bool := decide (t % 2 = 1)

theorem q_succ (t : Nat) : q (t + 1) = !q t := by
  unfold q
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [h, show (t + 1) % 2 = 1 by omega]; rfl
  · rw [h, show (t + 1) % 2 = 0 by omega]; rfl

/-- Values of the first seven diagonals, as a function of the parity of the age. -/
def g : Nat → Bool → Bool
  | 0, _ => true
  | 1, _ => true
  | 2, _ => false
  | 3, b => b
  | 4, _ => true
  | 5, b => b
  | 6, b => b
  | _, _ => false

/-- The seven-diagonal pattern at a fixed age. -/
def Pat (t : Nat) : Prop := ∀ d, d ≤ 6 → E d t = g d (q t)

theorem pat_six : Pat 6 := by
  intro d hd
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pat_step {t : Nat} (h : Pat t) : Pat (t + 1) := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  intro d hd
  rw [q_succ]
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [E_succ0, h0]; rfl
  · rw [E_succ1, h0, h1]; rfl
  · rw [E_succ 0, h0, h1, h2]; rfl
  · rw [E_succ 1, h1, h2, h3]; cases q t <;> rfl
  · rw [E_succ 2, h2, h3, h4]; cases q t <;> rfl
  · rw [E_succ 3, h3, h4, h5]; cases q t <;> rfl
  · rw [E_succ 4, h4, h5, h6]; cases q t <;> rfl

theorem pat_ge : ∀ n, Pat (6 + n)
  | 0 => pat_six
  | n + 1 => pat_step (pat_ge n)

/-- **The first seven left diagonals of the singleton.** -/
theorem E_small {d t : Nat} (hd : d ≤ 6) (ht : d ≤ t) : E d t = g d (q t) := by
  by_cases h6 : 6 ≤ t
  · obtain ⟨n, rfl⟩ : ∃ n, t = 6 + n := ⟨t - 6, by omega⟩
    exact pat_ge n d hd
  · have : t < 6 := by omega
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | decide

/-! ## Exclusive sums -/

/-- `xsum n f = f 0 ⊕ ⋯ ⊕ f (n - 1)`. -/
def xsum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xsum n f) (f n)

theorem xsum_false : ∀ (n : Nat) (f : Nat → Bool), (∀ j, j < n → f j = false) → xsum n f = false
  | 0, _, _ => rfl
  | n + 1, f, h => by
    rw [xsum, xsum_false n f (fun j hj => h j (by omega)), h n (by omega)]; rfl

theorem xsum_congr : ∀ (n : Nat) (f g : Nat → Bool), (∀ j, j < n → f j = g j) → xsum n f = xsum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [xsum, xsum, xsum_congr n f g (fun j hj => h j (by omega)), h n (by omega)]

theorem xsum_add (n : Nat) (f : Nat → Bool) :
    ∀ m, xsum (n + m) f = xor (xsum n f) (xsum m (fun k => f (n + k)))
  | 0 => by simp [xsum]
  | m + 1 => by
    rw [show n + (m + 1) = (n + m) + 1 by omega, xsum, xsum_add n f m, xsum, Bool.xor_assoc]

/-- A sum whose terms vanish outside `[p, p + m)` is the sum over that window. -/
theorem xsum_window (N p m : Nat) (f : Nat → Bool) (hN : p + m ≤ N)
    (hlo : ∀ j, j < p → f j = false) (hhi : ∀ j, p + m ≤ j → f j = false) :
    xsum N f = xsum m (fun k => f (p + k)) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = (p + m) + r := ⟨N - (p + m), by omega⟩
  rw [xsum_add (p + m) f r, xsum_false r _ (fun j _ => hhi _ (by omega)), Bool.xor_false,
    xsum_add p f m, xsum_false p f hlo, Bool.false_xor]

/-! ## Two-layer relations -/

/-- The two-layer observable at offset `a`, age `t`, with coefficients `A`, `B` on depths `< N`. -/
def L (N a : Nat) (A B : Nat → Bool) (t : Nat) : Bool :=
  xor (xsum N (fun j => A j && x (a + j) t)) (xsum N (fun j => B j && x (a + j) (t + 1)))

/-- Coefficients supported below `N` give the same observable on any longer range. -/
theorem L_ext (N r a : Nat) (A B : Nat → Bool) (hA : ∀ j, N ≤ j → A j = false)
    (hB : ∀ j, N ≤ j → B j = false) (t : Nat) : L N a A B t = L (N + r) a A B t := by
  unfold L
  rw [xsum_add N _ r, xsum_add N _ r,
    xsum_false r _ (fun j _ => by simp [hA (N + j) (by omega)]),
    xsum_false r _ (fun j _ => by simp [hB (N + j) (by omega)]), Bool.xor_false, Bool.xor_false]

/-- Parity of `a + p + e` from the parity of `a + p`. -/
def qq (π : Bool) (e : Nat) : Bool := if e % 2 = 0 then π else !π

theorem q_add (s : Nat) : ∀ e, q (s + e) = qq (q s) e
  | 0 => by simp [qq]
  | e + 1 => by
    rw [show s + (e + 1) = (s + e) + 1 by omega, q_succ, q_add s e]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · simp [qq, h, show (e + 1) % 2 = 1 by omega]
    · simp [qq, h, show (e + 1) % 2 = 0 by omega]

/-- The relation at birth-relative age `e`, written with the diagonal values. -/
def Φ (α β : Nat → Bool) (π : Bool) (e : Nat) : Bool :=
  xor (xsum (e + 1) (fun k => α k && g (e - k) (qq π e)))
    (xsum (e + 1) (fun k => β k && g (e - k) (qq π (e + 1))))

/-- Near the first birth the relation only reads the diagonals `E 0 .. E 6`. -/
theorem L_birth (N a p e : Nat) (A B : Nat → Bool) (he : e ≤ 6) (hN : p + e + 2 ≤ N)
    (hA : ∀ j, j < p → A j = false) (hB : ∀ j, j ≤ p → B j = false) :
    L N a A B (a + p + e) = Φ (fun k => A (p + k)) (fun k => B (p + 1 + k)) (q (a + p)) e := by
  unfold L Φ
  rw [xsum_window N p (e + 1) _ (by omega)
        (fun j hj => by rw [hA j hj, Bool.false_and])
        (fun j hj => by rw [x_beyond (by omega), Bool.and_false]),
      xsum_window N (p + 1) (e + 1) _ (by omega)
        (fun j hj => by rw [hB j (by omega), Bool.false_and])
        (fun j hj => by rw [x_beyond (by omega), Bool.and_false])]
  congr 1
  · apply xsum_congr
    intro k hk
    rw [x_eq_E (by omega), E_small (by omega) (by omega),
      show a + p + e - (a + (p + k)) = e - k by omega, q_add (a + p) e]
  · apply xsum_congr
    intro k hk
    rw [x_eq_E (by omega), E_small (by omega) (by omega),
      show a + p + e + 1 - (a + (p + 1 + k)) = e - k by omega,
      show a + p + e + 1 = a + p + (e + 1) by omega, q_add (a + p) (e + 1)]

/-- The finite core: no coefficients solve the seven birth equations for both parities. -/
theorem core (α β : Nat → Bool) (π : Bool) (ha : α 0 = true) (hb : β 0 = true)
    (h : ∀ e, e ≤ 6 → Φ α β π e = false) (h' : ∀ e, e ≤ 6 → Φ α β (!π) e = false) : False := by
  have e1 := h 1 (by omega); have e2 := h 2 (by omega); have e3 := h 3 (by omega)
  have e4 := h 4 (by omega); have e5 := h 5 (by omega); have e6 := h 6 (by omega)
  have f1 := h' 1 (by omega); have f2 := h' 2 (by omega); have f3 := h' 3 (by omega)
  have f4 := h' 4 (by omega); have f5 := h' 5 (by omega); have f6 := h' 6 (by omega)
  simp only [Φ, xsum, g, qq, ha, hb] at e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6
  generalize α 1 = a1 at *; generalize α 2 = a2 at *; generalize α 3 = a3 at *
  generalize α 4 = a4 at *; generalize α 5 = a5 at *; generalize α 6 = a6 at *
  generalize β 1 = b1 at *; generalize β 2 = b2 at *; generalize β 3 = b3 at *
  generalize β 4 = b4 at *; generalize β 5 = b5 at *; generalize β 6 = b6 at *
  clear h h' ha hb
  revert e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6
  revert a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 π
  decide

/-- **Opposite parity.** A two-layer relation with coefficients `A` on depths `0..w` and `B` on
depths `1..w-1` that vanishes at the ages `a + n` and `a' + n`, `n ≤ w + 4`, for two offsets of
opposite parity, is trivial. -/
theorem opposite_parity (w a a' : Nat) (A B : Nat → Bool)
    (hA : ∀ j, w < j → A j = false) (hB : ∀ j, w ≤ j → B j = false) (hB0 : B 0 = false)
    (hpar : a % 2 ≠ a' % 2)
    (h : ∀ n, n ≤ w + 4 → L (w + 1) a A B (a + n) = false)
    (h' : ∀ n, n ≤ w + 4 → L (w + 1) a' A B (a' + n) = false) :
    ∀ j, A j = false ∧ B j = false := by
  have hA' : ∀ j, w + 1 ≤ j → A j = false := fun j hj => hA j (by omega)
  have hB' : ∀ j, w + 1 ≤ j → B j = false := fun j hj => hB j (by omega)
  replace h : ∀ n, n ≤ w + 4 → L (w + 1 + 8) a A B (a + n) = false := fun n hn => by
    rw [← L_ext (w + 1) 8 a A B hA' hB']; exact h n hn
  replace h' : ∀ n, n ≤ w + 4 → L (w + 1 + 8) a' A B (a' + n) = false := fun n hn => by
    rw [← L_ext (w + 1) 8 a' A B hA' hB']; exact h' n hn
  refine Classical.byContradiction fun hne => ?_
  -- the first birth: least p with A p or B (p + 1)
  have hex : ∃ p, A p = true ∨ B (p + 1) = true := by
    refine Classical.byContradiction fun hno => hne fun j => ?_
    refine ⟨?_, ?_⟩
    · cases hj : A j
      · rfl
      · exact absurd ⟨j, Or.inl hj⟩ hno
    · cases j with
      | zero => exact hB0
      | succ j =>
        cases hj : B (j + 1)
        · rfl
        · exact absurd ⟨j, Or.inr hj⟩ hno
  obtain ⟨p, hp, hmin⟩ : ∃ p, (A p = true ∨ B (p + 1) = true) ∧
      ∀ k, k < p → ¬ (A k = true ∨ B (k + 1) = true) := by
    obtain ⟨p0, hp0⟩ := hex
    induction p0 using Nat.strongRecOn with
    | ind n ih =>
      rcases Classical.em (∃ k, k < n ∧ (A k = true ∨ B (k + 1) = true)) with ⟨k, hk, hk'⟩ | hno
      · exact ih k hk hk'
      · exact ⟨n, hp0, fun k hk hk' => hno ⟨k, hk, hk'⟩⟩
  have hAlo : ∀ j, j < p → A j = false := fun j hj => by
    cases hc : A j
    · rfl
    · exact absurd (Or.inl hc) (hmin j hj)
  have hBlo : ∀ j, j ≤ p → B j = false := fun j hj => by
    cases j with
    | zero => exact hB0
    | succ j =>
      cases hc : B (j + 1)
      · rfl
      · exact absurd (Or.inr hc) (hmin j (by omega))
  have hpw : p ≤ w := by
    rcases hp with hp | hp
    · exact Nat.le_of_not_lt fun hlt => by rw [hA p hlt] at hp; cases hp
    · exact Nat.le_of_not_lt fun hlt => by rw [hB (p + 1) (by omega)] at hp; cases hp
  -- birth equation at e = 0 forces both layers to be born together
  have b0 := h p (by omega)
  rw [show a + p = a + p + 0 by omega, L_birth (w + 1 + 8) a p 0 A B (by omega) (by omega) hAlo hBlo]
    at b0
  have hboth : A p = true ∧ B (p + 1) = true := by
    simp only [Φ, xsum, g, qq] at b0
    rcases hp with hp | hp <;> simp_all
  have hpw2 : p + 2 ≤ w := by
    have := hboth.2
    exact Nat.le_of_not_lt fun hlt => by rw [hB (p + 1) (by omega)] at this; cases this
  have hq : q (a' + p) = !q (a + p) := by
    unfold q
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one p with hp' | hp' <;>
    simp [Nat.add_mod, ha, hp', show a' % 2 = 1 - a % 2 by omega]
  apply core (fun k => A (p + k)) (fun k => B (p + 1 + k)) (q (a + p))
    (by simpa using hboth.1) (by simpa using hboth.2)
  · intro e he
    rw [← L_birth (w + 1 + 8) a p e A B he (by omega) hAlo hBlo, show a + p + e = a + (p + e) by omega]
    exact h (p + e) (by omega)
  · intro e he
    rw [← hq, ← L_birth (w + 1 + 8) a' p e A B he (by omega) hAlo hBlo,
      show a' + p + e = a' + (p + e) by omega]
    exact h' (p + e) (by omega)

end Rule30TwoLayerParity
end Ruliology.CellularAutomata
