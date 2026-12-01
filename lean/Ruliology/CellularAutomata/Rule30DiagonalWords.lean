module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Rule 30: six forbidden words on right diagonals

Read a configuration of rule 30 down and to the right at one cell per step, the direction in which
the rule carries information at full speed: `diag x p t = evol x t (p + t)`. These are the *right
diagonals* of `Rule30Diagonals` (for the single cell `Rule30Diagonals.R j t = cell t (t - j)`), read
for every configuration `x` of the line and from every time. Along a vertical column every finite
word occurs for a suitable start (rule 30 is left-permutive). Along a right diagonal it does not.

* `diag_succ`: the flip law. A diagonal changes exactly when one of the next two diagonals to its
  right is black: `diag x p (t + 1) = diag x p t xor (diag x (p + 1) t || diag x (p + 2) t)`.
* `run_triangle`, `diag_run_white`: **the white triangle, for every `k`.** If a diagonal is constant
  on `k` consecutive readings, white or black, the cells to its right at the first of those times
  are white at the offsets `1, …, 2 k - 2`, and so is the triangle below them.
* `no_00100`, `no_11011`, `no_000111`, `no_111000`, `no_000001101`, `no_111110010`
  (`not_reads_mfw`): no right diagonal of any configuration reads one of these six words, anywhere,
  at any time. These six are minimal forbidden words: every proper factor of each of them is read
  on some right diagonal. So a word read on a right diagonal has none of them as a factor
  (`avoids_of_realizable`), at every length.
* `center_forced_black`, `center_forced_white`: for the single cell, the four cells up and to the
  left of the centre cell `center (T + 4)` force it when they read `0010` (black) or `1101` (white).

**Proof.** A diagonal and the diagonals to its right form a triangular array (`Tri`), and `L`
readings depend on `2 L - 1` cells of one row (`reads_spec`). The words of length 5 and 6 are
excluded by `decide` over those cells. A constant run of length 5 whitens nine cells by
`run_triangle`, which leaves `2 ^ 8` rows for the words of length 9.

The words `00100` and `000111`, and the question whether longer forbidden words all stem from
shorter ones, are from Trevor Cappallo's earlier notes. The list does not stop at six: outside
Lean, 2, 14, 11, 13 and 19 further minimal forbidden words are found, up to complement, at
lengths 10 to 14, and nothing here bounds them. Formalized with Claude (Anthropic), November
2026. The words read on right diagonals are the one-bit traces of the T-function
`x ↦ x xor (2 x or 4 x)`. Nothing here decides a prize problem.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30DiagonalWords

open Rule30Jen Rule30Realization

/-! ### Diagonals and triangular arrays -/

/-- The right diagonal of `x` through position `p` at time `0`. -/
def diag (x : Int → Bool) (p : Int) (t : Nat) : Bool := evol x t (p + t)

/-- **The flip law.** -/
theorem diag_succ (x : Int → Bool) (p : Int) (t : Nat) :
    diag x p (t + 1) = xor (diag x p t) (diag x (p + 1) t || diag x (p + 2) t) := by
  show rule (evol x t (p + ((t + 1 : Nat) : Int) - 1)) (evol x t (p + ((t + 1 : Nat) : Int)))
    (evol x t (p + ((t + 1 : Nat) : Int) + 1)) = _
  rw [show p + ((t + 1 : Nat) : Int) - 1 = p + t by omega,
    show p + ((t + 1 : Nat) : Int) = p + 1 + t by omega,
    show p + 1 + (t : Int) + 1 = p + 2 + t by omega]
  rfl

/-- A triangular array: column `j` flips exactly when column `j + 1` or `j + 2` is black. -/
def Tri (D : Nat → Nat → Bool) : Prop :=
  ∀ j t, D j (t + 1) = xor (D j t) (D (j + 1) t || D (j + 2) t)

/-- The diagonals to the right of `p`, from time `s` on, form a triangular array. -/
theorem tri_diag (x : Int → Bool) (p : Int) (s : Nat) :
    Tri (fun j t => diag x (p + j) (s + t)) := by
  intro j t
  show diag x (p + j) (s + t + 1) = xor (diag x (p + j) (s + t))
    (diag x (p + ((j + 1 : Nat) : Int)) (s + t) || diag x (p + ((j + 2 : Nat) : Int)) (s + t))
  rw [diag_succ, show p + (j : Int) + 1 = p + ((j + 1 : Nat) : Int) by omega,
    show p + (j : Int) + 2 = p + ((j + 2 : Nat) : Int) by omega]

theorem Tri.shift {D : Nat → Nat → Bool} (h : Tri D) (k : Nat) : Tri (fun j t => D (j + k) t) := by
  intro j t
  show D (j + k) (t + 1) = xor (D (j + k) t) (D (j + 1 + k) t || D (j + 2 + k) t)
  rw [h, show j + k + 1 = j + 1 + k by omega, show j + k + 2 = j + 2 + k by omega]

/-- **The white triangle.** If column `0` is constant on the `k` times `0, …, k - 1`, then
`D j t` is white whenever `1 ≤ j` and `j + 2 t ≤ 2 k - 2`. -/
theorem run_triangle : ∀ (k : Nat) (D : Nat → Nat → Bool), Tri D →
    (∀ t, t + 1 < k → D 0 (t + 1) = D 0 t) →
    ∀ j t, 1 ≤ j → j + 2 * t + 2 ≤ 2 * k → D j t = false
  | 0, _, _, _ => fun j t hj h => by omega
  | k + 1, D, hD, hc => by
    have h12 : ∀ t, t < k → D 1 t = false ∧ D 2 t = false := by
      intro t ht
      have e := hD 0 t
      rw [hc t (by omega)] at e
      revert e
      cases D 0 t <;> cases D 1 t <;> cases D 2 t <;> simp
    have t2 := run_triangle k (fun j t => D (j + 2) t) (hD.shift 2) (fun t ht => by
      show D 2 (t + 1) = D 2 t
      rw [(h12 (t + 1) (by omega)).2, (h12 t (by omega)).2])
    intro j t hj h
    match j, hj with
    | 1, _ => exact (h12 t (by omega)).1
    | 2, _ => exact (h12 t (by omega)).2
    | j + 3, _ => exact t2 (j + 1) t (by omega) (by omega)

/-- **The white triangle, for configurations.** If the diagonal through `p` is constant on the `k`
times `s, …, s + k - 1`, the cells `p + s + t + j` at time `s + t` are white for `1 ≤ j` and
`j + 2 t ≤ 2 k - 2`. -/
theorem diag_run_white (x : Int → Bool) (p : Int) (s k : Nat)
    (h : ∀ t, t + 1 < k → diag x p (s + (t + 1)) = diag x p (s + t)) (j t : Nat) (hj : 1 ≤ j)
    (hjt : j + 2 * t + 2 ≤ 2 * k) : evol x (s + t) (p + s + t + j) = false := by
  have := run_triangle k _ (tri_diag x p s) (fun t ht => by
    show diag x (p + ((0 : Nat) : Int)) (s + (t + 1)) = diag x (p + ((0 : Nat) : Int)) (s + t)
    rw [show p + ((0 : Nat) : Int) = p by omega]; exact h t ht) j t hj hjt
  have e : diag x (p + j) (s + t) = false := this
  unfold diag at e
  rwa [show p + (j : Int) + ((s + t : Nat) : Int) = p + s + t + j by omega] at e

/-! ### Rows as lists -/

/-- One step on a row of cells: `n` cells give `n - 2`, and cell `j` of the result is the cell one
place to the right of cell `j`, one step later. -/
def stepRow : List Bool → List Bool
  | a :: b :: c :: l => xor a (b || c) :: stepRow (b :: c :: l)
  | _ => []

def iter : Nat → List Bool → List Bool
  | 0, l => l
  | t + 1, l => stepRow (iter t l)

theorem length_stepRow : ∀ l : List Bool, (stepRow l).length = l.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: l => by
    have := length_stepRow (b :: c :: l)
    simp only [stepRow, List.length_cons] at this ⊢
    omega

theorem length_iter : ∀ (t : Nat) (l : List Bool), (iter t l).length = l.length - 2 * t
  | 0, _ => rfl
  | t + 1, l => by
    show (stepRow (iter t l)).length = _
    rw [length_stepRow, length_iter t l]; omega

/-- The array `D` at time `t` reads the row `l` on its first `l.length` columns. -/
def Agrees (D : Nat → Nat → Bool) (t : Nat) (l : List Bool) : Prop :=
  ∀ j, j < l.length → D j t = l.getD j false

theorem agrees_step : ∀ (l : List Bool) (D : Nat → Nat → Bool) (t : Nat), Tri D →
    Agrees D t l → Agrees D (t + 1) (stepRow l)
  | [], _, _, _, _ => fun j hj => by simp [stepRow] at hj
  | [_], _, _, _, _ => fun j hj => by simp [stepRow] at hj
  | [_, _], _, _, _, _ => fun j hj => by simp [stepRow] at hj
  | a :: b :: c :: l, D, t, hD, h => by
    intro j hj
    cases j with
    | zero =>
      have h0 : D 0 t = a := h 0 (by simp)
      have h1 : D 1 t = b := h 1 (by simp)
      have h2 : D 2 t = c := h 2 (by simp)
      show D 0 (t + 1) = xor a (b || c)
      rw [hD, h0, h1, h2]
    | succ j =>
      have ih := agrees_step (b :: c :: l) (fun j t => D (j + 1) t) t (hD.shift 1)
        (fun i hi => h (i + 1) (by simpa using hi)) j (by simpa [stepRow] using hj)
      exact ih

theorem agrees_iter {D : Nat → Nat → Bool} (hD : Tri D) {l : List Bool} (h : Agrees D 0 l) :
    ∀ t, Agrees D t (iter t l)
  | 0 => h
  | t + 1 => agrees_step _ D t hD (agrees_iter hD h t)

/-- The first `L` readings of the diagonal from cell `0` of the row `l`. -/
def reads (l : List Bool) (L : Nat) : List Bool :=
  (List.range L).map (fun t => (iter t l).getD 0 false)

/-- The first `L` readings of column `0` of an array. -/
def word (D : Nat → Nat → Bool) (L : Nat) : List Bool := (List.range L).map (fun t => D 0 t)

/-- `L` readings depend on `2 L - 1` cells of the row. -/
theorem reads_spec {D : Nat → Nat → Bool} (hD : Tri D) {l : List Bool} (h : Agrees D 0 l) (L : Nat)
    (hL : 2 * L ≤ l.length + 1) : reads l L = word D L := by
  unfold reads word
  apply List.map_congr_left
  intro t ht
  have ht' : t < L := List.mem_range.mp ht
  exact (agrees_iter hD h t 0 (by rw [length_iter]; omega)).symm

theorem agrees_row (D : Nat → Nat → Bool) (n : Nat) :
    Agrees D 0 ((List.range n).map (fun j => D j 0)) := by
  intro j hj
  have hj' : j < n := by simpa using hj
  simp [List.getD_eq_getElem?_getD, hj']

/-- Column `0` reads the word `w` from time `0`. -/
def TReads (D : Nat → Nat → Bool) (w : List Bool) : Prop :=
  ∀ t, t < w.length → D 0 t = w.getD t false

theorem word_of_treads {D : Nat → Nat → Bool} {w : List Bool} (h : TReads D w) :
    word D w.length = w := by
  apply List.ext_getElem
  · simp [word]
  · intro t h1 h2
    have := h t h2
    simp [word, this, List.getD_eq_getElem?_getD, h2]

/-! ### The six forbidden words -/

theorem check5 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool,
    reads [a0, a1, a2, a3, a4, a5, a6, a7, a8] 5 ≠ [false, false, true, false, false] ∧
    reads [a0, a1, a2, a3, a4, a5, a6, a7, a8] 5 ≠ [true, true, false, true, true] := by
  decide +kernel

theorem check6 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bool,
    reads [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] 6 ≠ [false, false, false, true, true, true] ∧
    reads [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] 6 ≠ [true, true, true, false, false, false] := by
  decide +kernel

theorem check9 : ∀ a0 b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    reads [a0, false, false, false, false, false, false, false, false, b0, b1, b2, b3, b4, b5, b6, b7] 9
      ≠ [false, false, false, false, false, true, true, false, true] ∧
    reads [a0, false, false, false, false, false, false, false, false, b0, b1, b2, b3, b4, b5, b6, b7] 9
      ≠ [true, true, true, true, true, false, false, true, false] := by
  decide +kernel

theorem tri_no5 {D : Nat → Nat → Bool} (hD : Tri D) :
    ¬ TReads D [false, false, true, false, false] ∧ ¬ TReads D [true, true, false, true, true] := by
  have hr := reads_spec hD (agrees_row D 9) 5 (by simp)
  have hc := check5 (D 0 0) (D 1 0) (D 2 0) (D 3 0) (D 4 0) (D 5 0) (D 6 0) (D 7 0) (D 8 0)
  have e : (List.range 9).map (fun j => D j 0) =
      [D 0 0, D 1 0, D 2 0, D 3 0, D 4 0, D 5 0, D 6 0, D 7 0, D 8 0] := rfl
  rw [e] at hr
  exact ⟨fun h => hc.1 (by rw [hr]; exact word_of_treads h),
    fun h => hc.2 (by rw [hr]; exact word_of_treads h)⟩

theorem tri_no6 {D : Nat → Nat → Bool} (hD : Tri D) :
    ¬ TReads D [false, false, false, true, true, true] ∧
    ¬ TReads D [true, true, true, false, false, false] := by
  have hr := reads_spec hD (agrees_row D 11) 6 (by simp)
  have hc := check6 (D 0 0) (D 1 0) (D 2 0) (D 3 0) (D 4 0) (D 5 0) (D 6 0) (D 7 0) (D 8 0)
    (D 9 0) (D 10 0)
  have e : (List.range 11).map (fun j => D j 0) =
      [D 0 0, D 1 0, D 2 0, D 3 0, D 4 0, D 5 0, D 6 0, D 7 0, D 8 0, D 9 0, D 10 0] := rfl
  rw [e] at hr
  exact ⟨fun h => hc.1 (by rw [hr]; exact word_of_treads h),
    fun h => hc.2 (by rw [hr]; exact word_of_treads h)⟩

/-- A word of length 9 that begins with a constant run of five is not `0^5 1101` or `1^5 0010`. -/
theorem tri_no9_aux {D : Nat → Nat → Bool} (hD : Tri D) (w : List Bool) (hw : w.length = 9)
    (h : TReads D w) (hrun : ∀ t, t + 1 < 5 → D 0 (t + 1) = D 0 t) :
    w ≠ [false, false, false, false, false, true, true, false, true] ∧
    w ≠ [true, true, true, true, true, false, false, true, false] := by
  have tr := run_triangle 5 D hD hrun
  have hr := reads_spec hD (agrees_row D 17) 9 (by simp)
  have e : (List.range 17).map (fun j => D j 0) =
      [D 0 0, D 1 0, D 2 0, D 3 0, D 4 0, D 5 0, D 6 0, D 7 0, D 8 0, D 9 0, D 10 0, D 11 0,
        D 12 0, D 13 0, D 14 0, D 15 0, D 16 0] := rfl
  rw [e, tr 1 0 (by omega) (by omega), tr 2 0 (by omega) (by omega), tr 3 0 (by omega) (by omega),
    tr 4 0 (by omega) (by omega), tr 5 0 (by omega) (by omega), tr 6 0 (by omega) (by omega),
    tr 7 0 (by omega) (by omega), tr 8 0 (by omega) (by omega)] at hr
  have hc := check9 (D 0 0) (D 9 0) (D 10 0) (D 11 0) (D 12 0) (D 13 0) (D 14 0) (D 15 0) (D 16 0)
  have hw' : word D 9 = w := by rw [← hw]; exact word_of_treads h
  rw [hr, hw'] at hc
  exact hc

theorem tri_no9 {D : Nat → Nat → Bool} (hD : Tri D) :
    ¬ TReads D [false, false, false, false, false, true, true, false, true] ∧
    ¬ TReads D [true, true, true, true, true, false, false, true, false] := by
  constructor
  · intro h
    refine (tri_no9_aux hD _ rfl h (fun t ht => ?_)).1 rfl
    rw [h (t + 1) (by simp; omega), h t (by simp; omega)]
    match t, ht with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  · intro h
    refine (tri_no9_aux hD _ rfl h (fun t ht => ?_)).2 rfl
    rw [h (t + 1) (by simp; omega), h t (by simp; omega)]
    match t, ht with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

/-- The six shortest minimal forbidden words. -/
def mfws : List (List Bool) :=
  [[false, false, true, false, false], [true, true, false, true, true],
   [false, false, false, true, true, true], [true, true, true, false, false, false],
   [false, false, false, false, false, true, true, false, true],
   [true, true, true, true, true, false, false, true, false]]

theorem tri_forbidden {D : Nat → Nat → Bool} (hD : Tri D) (f : List Bool) (hf : f ∈ mfws) :
    ¬ TReads D f := by
  simp only [mfws, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (tri_no5 hD).1
  · exact (tri_no5 hD).2
  · exact (tri_no6 hD).1
  · exact (tri_no6 hD).2
  · exact (tri_no9 hD).1
  · exact (tri_no9 hD).2

/-! ### Words on the diagonals of a configuration -/

/-- The diagonal of `x` through `p` reads the word `w` from time `s`. -/
def Reads (x : Int → Bool) (p : Int) (s : Nat) (w : List Bool) : Prop :=
  ∀ t, t < w.length → diag x p (s + t) = w.getD t false

/-- Some right diagonal of some configuration reads `w`. -/
def Realizable (w : List Bool) : Prop := ∃ (x : Int → Bool) (p : Int) (s : Nat), Reads x p s w

theorem treads_of_reads {x : Int → Bool} {p : Int} {s : Nat} {w : List Bool} (h : Reads x p s w) :
    TReads (fun j t => diag x (p + j) (s + t)) w := by
  intro t ht
  show diag x (p + ((0 : Nat) : Int)) (s + t) = _
  rw [show p + ((0 : Nat) : Int) = p by omega]; exact h t ht

/-- **No right diagonal reads one of the six words.** -/
theorem not_reads_mfw (x : Int → Bool) (p : Int) (s : Nat) (f : List Bool) (hf : f ∈ mfws) :
    ¬ Reads x p s f :=
  fun h => tri_forbidden (tri_diag x p s) f hf (treads_of_reads h)

theorem no_00100 (x : Int → Bool) (p : Int) (s : Nat) :
    ¬ (diag x p s = false ∧ diag x p (s + 1) = false ∧ diag x p (s + 2) = true ∧
      diag x p (s + 3) = false ∧ diag x p (s + 4) = false) := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  refine not_reads_mfw x p s [false, false, true, false, false] (by simp [mfws]) ?_
  intro t ht
  match t, ht with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

theorem no_11011 (x : Int → Bool) (p : Int) (s : Nat) :
    ¬ (diag x p s = true ∧ diag x p (s + 1) = true ∧ diag x p (s + 2) = false ∧
      diag x p (s + 3) = true ∧ diag x p (s + 4) = true) := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  refine not_reads_mfw x p s [true, true, false, true, true] (by simp [mfws]) ?_
  intro t ht
  match t, ht with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

theorem no_000111 (x : Int → Bool) (p : Int) (s : Nat) :
    ¬ (diag x p s = false ∧ diag x p (s + 1) = false ∧ diag x p (s + 2) = false ∧
      diag x p (s + 3) = true ∧ diag x p (s + 4) = true ∧ diag x p (s + 5) = true) := by
  rintro ⟨h0, h1, h2, h3, h4, h5⟩
  refine not_reads_mfw x p s [false, false, false, true, true, true] (by simp [mfws]) ?_
  intro t ht
  match t, ht with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

theorem no_111000 (x : Int → Bool) (p : Int) (s : Nat) :
    ¬ (diag x p s = true ∧ diag x p (s + 1) = true ∧ diag x p (s + 2) = true ∧
      diag x p (s + 3) = false ∧ diag x p (s + 4) = false ∧ diag x p (s + 5) = false) := by
  rintro ⟨h0, h1, h2, h3, h4, h5⟩
  refine not_reads_mfw x p s [true, true, true, false, false, false] (by simp [mfws]) ?_
  intro t ht
  match t, ht with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

/-- After five white readings and then two black ones, a white reading is followed by a white
one: no right diagonal reads `0^5 1101`. -/
theorem no_000001101 (x : Int → Bool) (p : Int) (s : Nat) :
    ¬ Reads x p s [false, false, false, false, false, true, true, false, true] :=
  not_reads_mfw x p s _ (by simp [mfws])

theorem no_111110010 (x : Int → Bool) (p : Int) (s : Nat) :
    ¬ Reads x p s [true, true, true, true, true, false, false, true, false] :=
  not_reads_mfw x p s _ (by simp [mfws])

/-! ### Factors -/

/-- `f` occurs in `w` as a block of consecutive letters. -/
def hasFactor (f : List Bool) : List Bool → Bool
  | [] => false
  | a :: w => f.isPrefixOf (a :: w) || hasFactor f w

/-- No forbidden factor among the six. -/
def avoids (w : List Bool) : Bool := mfws.all (fun f => !hasFactor f w)

theorem getD_of_prefix {f w : List Bool} (h : f.isPrefixOf w = true) :
    f.length ≤ w.length ∧ ∀ t, t < f.length → w.getD t false = f.getD t false := by
  obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.mp h
  refine ⟨by simp, fun t ht => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ht]

theorem hasFactor_spec (f : List Bool) : ∀ w : List Bool, hasFactor f w = true →
    ∃ i, i + f.length ≤ w.length ∧ ∀ t, t < f.length → w.getD (i + t) false = f.getD t false
  | [], h => by simp [hasFactor] at h
  | a :: w, h => by
    simp only [hasFactor, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := getD_of_prefix h
      exact ⟨0, by omega, fun t ht => by rw [Nat.zero_add]; exact h2 t ht⟩
    · obtain ⟨i, h1, h2⟩ := hasFactor_spec f w h
      refine ⟨i + 1, by simp only [List.length_cons]; omega, fun t ht => ?_⟩
      rw [show i + 1 + t = (i + t) + 1 by omega, List.getD_cons_succ]; exact h2 t ht

/-- A realizable word has none of the six words as a factor. -/
theorem avoids_of_realizable {w : List Bool} (h : Realizable w) : avoids w = true := by
  obtain ⟨x, p, s, hr⟩ := h
  simp only [avoids, List.all_eq_true, Bool.not_eq_true']
  intro f hf
  cases hfw : hasFactor f w with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨i, h1, h2⟩ := hasFactor_spec f w hfw
    refine not_reads_mfw x p (s + i) f hf (fun t ht => ?_)
    rw [← h2 t ht, ← hr (i + t) (by omega), Nat.add_assoc]

/-! ### The centre column of the single cell -/

theorem diag_seed (p : Int) (t : Nat) : diag seed p t = cell t (p + t) := evol_seed t _

/-- If the four cells up and to the left of `center (T + 4)` read `0010`, it is black. -/
theorem center_forced_black (T : Nat) (h0 : cell T (-4) = false) (h1 : cell (T + 1) (-3) = false)
    (h2 : cell (T + 2) (-2) = true) (h3 : cell (T + 3) (-1) = false) :
    Rule30Prize.center (T + 4) = true := by
  have hn := no_00100 seed (-4 - T) T
  rw [diag_seed, diag_seed, diag_seed, diag_seed, diag_seed,
    show (-4 - (T : Int)) + (T : Int) = -4 by omega,
    show (-4 - (T : Int)) + ((T + 1 : Nat) : Int) = -3 by omega,
    show (-4 - (T : Int)) + ((T + 2 : Nat) : Int) = -2 by omega,
    show (-4 - (T : Int)) + ((T + 3 : Nat) : Int) = -1 by omega,
    show (-4 - (T : Int)) + ((T + 4 : Nat) : Int) = 0 by omega] at hn
  show cell (T + 4) 0 = true
  cases hc : cell (T + 4) 0 with
  | true => rfl
  | false => exact absurd ⟨h0, h1, h2, h3, hc⟩ hn

/-- If the four cells up and to the left of `center (T + 4)` read `1101`, it is white. -/
theorem center_forced_white (T : Nat) (h0 : cell T (-4) = true) (h1 : cell (T + 1) (-3) = true)
    (h2 : cell (T + 2) (-2) = false) (h3 : cell (T + 3) (-1) = true) :
    Rule30Prize.center (T + 4) = false := by
  have hn := no_11011 seed (-4 - T) T
  rw [diag_seed, diag_seed, diag_seed, diag_seed, diag_seed,
    show (-4 - (T : Int)) + (T : Int) = -4 by omega,
    show (-4 - (T : Int)) + ((T + 1 : Nat) : Int) = -3 by omega,
    show (-4 - (T : Int)) + ((T + 2 : Nat) : Int) = -2 by omega,
    show (-4 - (T : Int)) + ((T + 3 : Nat) : Int) = -1 by omega,
    show (-4 - (T : Int)) + ((T + 4 : Nat) : Int) = 0 by omega] at hn
  show cell (T + 4) 0 = false
  cases hc : cell (T + 4) 0 with
  | false => rfl
  | true => exact absurd ⟨h0, h1, h2, h3, hc⟩ hn

end Rule30DiagonalWords
end Ruliology.CellularAutomata
