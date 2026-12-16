module

public import Ruliology.CellularAutomata.Rule30DiagonalWords

/-!
# Rule 30 at light speed: less than one bit per step

Read rule 30 along its right diagonals, down and to the right at one cell per step
(`Rule30DiagonalWords.diag x p t = evol x t (p + t)`), the direction in which it carries
information at full speed. In the frame that moves with it, one step of rule 30 is the one-sided
map `y ↦ (j ↦ y j xor (y (j + 1) || y (j + 2)))`, and the columns of that frame are the right
diagonals (`Rule30DiagonalWords.diag_succ`).

A column of rule 30 reads every word, and so does a left diagonal: rule 30 is left-permutive. A
right diagonal does not: it never reads `00100` (`Rule30DiagonalWords`). This module counts what
right diagonals read, at every length.

* `realizable_count`: the words of length `n + 5` read on right diagonals number at most
  `50 · (9/5)^n`. Such a word avoids `00100`, `11011`, `000111` and `111000`
  (`Rule30DiagonalWords.avoids_of_realizable`), and the words that avoid these four grow like
  `1.7975^n`.
* `pairReading_count`: the readings of two adjacent right diagonals over `n + 6` steps take at most
  `439 · (199/100)^n` values. By the flip law a diagonal is fixed by its first cell and the two
  diagonals to its right, so two adjacent columns of the moving frame and the initial cells to
  their left fix every column to their left. The growth rate of the pair readings is therefore the
  topological entropy of the moving frame `σ ∘ F` (`F` one step of rule 30, `σ` the shift), the
  directional entropy of rule 30 at the velocity of light. So that entropy is at most
  `log₂ 1.99 < 1` bit per step. This identification is the standard one and is not formalized
  here; the theorem is the count. In the rest frame the entropy of `F` is at least one bit (its
  columns read every word), and in the frame moving left at light speed it is two bits. Whether
  the entropy at light speed is positive is open.

**Proof.** A pair reading of `L` steps is two free initial cells and the pair reading of `L - 1`
steps two diagonals further right (`pr_stepPair`, from the flip law). Stored bit sets `mask L` are
closed under this step for `L = 1, …, 6` (`recClosed_ok`, one kernel evaluation). So every pair
reading of `L ≤ 7` steps lies in `mask L` (`inT_pr`): 208 readings of length 6, 406 of length 7.
Readings are grown one step at a time into the past. A new step is allowed when the window of 7
steps it opens lies in `mask 7`. Integer weights on the 208 windows of 6 steps satisfy
`100 · Σ (weights one step earlier) ≤ 199 · (weight)` (`certP_ok`). So the weighted count grows by a
factor of at most `1.99` per step (`grow_bound`). The same argument on one diagonal uses the four
words, 30 windows of 5 steps, and the factor `9/5`.

Outside Lean, longer windows and exact integer arithmetic give sharper rates: the pair readings grow
at most like `2^(0.7748 n)` (certificate on the readings of 28 and 29 steps), and the words of one
right diagonal at most like `2^(0.7548 n)` (words of 20 and 21 letters). The same count for the
other left-permutive elementary rules `l xor g(c, r)` with `g` not affine also falls below one bit
for rules 45, 75, 120, 135 and 225, and is exactly one bit for rules 180 and 210. The moving frames
of rules 180 and 210 are `y j + [y (j+1) y (j+2) = B]` with the aperiodic blocks `B = 10, 01`, maps
of E. M. Coven, Proc. Amer. Math. Soc. 78 (1980) 590-594, who showed that their entropy is `log 2`.
Rules 225 and 120 give the periodic blocks `00` and `11`, which his theorem leaves out, and the
moving frame of rule 30 is the complement of the map for `00`. Nothing here decides a prize problem.
Formalized with Claude (Anthropic), December 2026.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30LightSpeedEntropy

open Rule30DiagonalWords

/-! ### Counting words grown into the past -/

/-- Codes `c = l₀ + B l₁ + B² l₂ + ⋯` (first letter lowest) of the words grown `n` letters to the
left of a window: start from the window codes `c < M` with `vert c`, and put a letter `p < B` in
front of `c` when `edge` accepts `p + B (c % M)`, the code of the new letter and the old window. -/
def grow (B M : Nat) (vert edge : Nat → Bool) : Nat → List Nat
  | 0 => (List.range M).filter vert
  | n + 1 => (grow B M vert edge n).flatMap fun c =>
      ((List.range B).filter fun p => edge (p + B * (c % M))).map fun p => p + B * c

/-- The total weight of the windows of a list of codes. -/
def wsum (M : Nat) (q : Nat → Nat) (l : List Nat) : Nat := (l.map fun c => q (c % M)).sum

theorem sum_flatMap_map {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sum_map_mul {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    (l.map fun a => k * f a).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem mul_length_le_sum {α : Type} (l : List α) (f : α → Nat) (m : Nat)
    (h : ∀ a ∈ l, m ≤ f a) : m * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [Nat.add_comm (f a)]
    exact Nat.add_le_add h2 h1

section Grow

variable (B M : Nat) (vert edge : Nat → Bool) (q : Nat → Nat)

theorem grow_vert (hM : 0 < M) (hmod : ∀ p c, (p + B * c) % M = (p + B * (c % M)) % M)
    (h2 : ∀ p c, p < B → c < M → edge (p + B * c) = true → vert ((p + B * c) % M) = true) :
    ∀ n c, c ∈ grow B M vert edge n → vert (c % M) = true
  | 0, c, hc => by
    simp only [grow, List.mem_filter, List.mem_range] at hc
    rw [Nat.mod_eq_of_lt hc.1]
    exact hc.2
  | n + 1, c, hc => by
    simp only [grow, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hc
    obtain ⟨c0, _, p, ⟨hp, he⟩, rfl⟩ := hc
    rw [hmod]
    exact h2 p (c0 % M) hp (Nat.mod_lt _ hM) he

theorem wsum_grow_succ (n : Nat) :
    wsum M q (grow B M vert edge (n + 1)) =
      ((grow B M vert edge n).map fun c =>
        ((((List.range B).filter fun p => edge (p + B * (c % M))).map
          fun p => q ((p + B * c) % M)).sum)).sum := by
  simp only [wsum, grow, sum_flatMap_map, List.map_map]
  rfl

theorem grow_step (hM : 0 < M) (D N : Nat)
    (hmod : ∀ p c, (p + B * c) % M = (p + B * (c % M)) % M)
    (h2 : ∀ p c, p < B → c < M → edge (p + B * c) = true → vert ((p + B * c) % M) = true)
    (h3 : ∀ c, c < M → vert c = true →
      D * (((List.range B).filter fun p => edge (p + B * c)).map
        fun p => q ((p + B * c) % M)).sum ≤ N * q c)
    (n : Nat) :
    D * wsum M q (grow B M vert edge (n + 1)) ≤ N * wsum M q (grow B M vert edge n) := by
  rw [wsum_grow_succ, wsum, ← sum_map_mul, ← sum_map_mul]
  apply sum_map_le
  intro c hc
  have key := h3 (c % M) (Nat.mod_lt _ hM) (grow_vert B M vert edge hM hmod h2 n c hc)
  refine Nat.le_trans (Nat.le_of_eq ?_) key
  congr 2
  apply List.map_congr_left
  intro p _
  rw [hmod]

/-- **Weighted counting.** If every window has weight at least `m`, and the windows one letter
earlier than a window weigh at most `N / D` times as much as it, then `D ^ n` times the number of
codes grown `n` letters is at most `N ^ n` times the total weight of the windows, divided by `m`. -/
theorem grow_bound (hM : 0 < M) (D N m : Nat)
    (hmod : ∀ p c, (p + B * c) % M = (p + B * (c % M)) % M)
    (h1 : ∀ c, c < M → vert c = true → m ≤ q c)
    (h2 : ∀ p c, p < B → c < M → edge (p + B * c) = true → vert ((p + B * c) % M) = true)
    (h3 : ∀ c, c < M → vert c = true →
      D * (((List.range B).filter fun p => edge (p + B * c)).map
        fun p => q ((p + B * c) % M)).sum ≤ N * q c)
    (n : Nat) :
    m * (D ^ n * (grow B M vert edge n).length) ≤
      N ^ n * wsum M q (grow B M vert edge 0) := by
  have hw : ∀ n, D ^ n * wsum M q (grow B M vert edge n) ≤
      N ^ n * wsum M q (grow B M vert edge 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc D ^ (n + 1) * wsum M q (grow B M vert edge (n + 1))
          = D ^ n * (D * wsum M q (grow B M vert edge (n + 1))) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ D ^ n * (N * wsum M q (grow B M vert edge n)) :=
            Nat.mul_le_mul_left _ (grow_step B M vert edge q hM D N hmod h2 h3 n)
        _ = N * (D ^ n * wsum M q (grow B M vert edge n)) := Nat.mul_left_comm _ _ _
        _ ≤ N * (N ^ n * wsum M q (grow B M vert edge 0)) := Nat.mul_le_mul_left _ ih
        _ = N ^ (n + 1) * wsum M q (grow B M vert edge 0) := by
            rw [Nat.pow_succ, Nat.mul_comm (N ^ n) N, Nat.mul_assoc]
  have hl : m * (grow B M vert edge n).length ≤ wsum M q (grow B M vert edge n) :=
    mul_length_le_sum _ _ m fun c hc =>
      h1 (c % M) (Nat.mod_lt _ hM) (grow_vert B M vert edge hM hmod h2 n c hc)
  calc m * (D ^ n * (grow B M vert edge n).length)
      = D ^ n * (m * (grow B M vert edge n).length) := Nat.mul_left_comm _ _ _
    _ ≤ D ^ n * wsum M q (grow B M vert edge n) := Nat.mul_le_mul_left _ hl
    _ ≤ N ^ n * wsum M q (grow B M vert edge 0) := hw n

end Grow

/-! ### Codes -/

/-- `1` for black, `0` for white. -/
def bv (b : Bool) : Nat := if b then 1 else 0

theorem bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

/-- The code of a reading of two columns, first step lowest: `Σ 4^t (a_t + 2 b_t)`. -/
def pcode : List (Bool × Bool) → Nat
  | [] => 0
  | (a, b) :: w => bv a + 2 * bv b + 4 * pcode w

/-- The reading of two columns of length `L` with code `c`. -/
def pdecode : Nat → Nat → List (Bool × Bool)
  | 0, _ => []
  | L + 1, c => (c % 2 == 1, c / 2 % 2 == 1) :: pdecode L (c / 4)

theorem pcode_lt : ∀ w : List (Bool × Bool), pcode w < 4 ^ w.length
  | [] => by simp [pcode]
  | (a, b) :: w => by
    have ih := pcode_lt w
    have ha := bv_le a
    have hb := bv_le b
    simp only [pcode, List.length_cons, Nat.pow_succ]
    generalize 4 ^ w.length = P at ih ⊢
    omega

theorem pdecode_pcode : ∀ w : List (Bool × Bool), pdecode w.length (pcode w) = w
  | [] => rfl
  | (a, b) :: w => by
    have ha := bv_le a
    have hb := bv_le b
    have e0 : (bv a + 2 * bv b + 4 * pcode w) % 2 = bv a := by omega
    have e1 : (bv a + 2 * bv b + 4 * pcode w) / 2 % 2 = bv b := by omega
    have e2 : (bv a + 2 * bv b + 4 * pcode w) / 4 = pcode w := by omega
    simp only [List.length_cons, pcode, pdecode, e0, e1, e2, pdecode_pcode w]
    cases a <;> cases b <;> simp [bv]

/-- The code of a word, first letter lowest. -/
def bcode : List Bool → Nat
  | [] => 0
  | a :: w => bv a + 2 * bcode w

/-- The word of length `L` with code `c`. -/
def bdecode : Nat → Nat → List Bool
  | 0, _ => []
  | L + 1, c => (c % 2 == 1) :: bdecode L (c / 2)

theorem bcode_lt : ∀ w : List Bool, bcode w < 2 ^ w.length
  | [] => by simp [bcode]
  | a :: w => by
    have ih := bcode_lt w
    have ha := bv_le a
    simp only [bcode, List.length_cons, Nat.pow_succ]
    generalize 2 ^ w.length = P at ih ⊢
    omega

theorem bdecode_bcode : ∀ w : List Bool, bdecode w.length (bcode w) = w
  | [] => rfl
  | a :: w => by
    have ha := bv_le a
    have e0 : (bv a + 2 * bcode w) % 2 = bv a := by omega
    have e1 : (bv a + 2 * bcode w) / 2 = bcode w := by omega
    simp only [List.length_cons, bcode, bdecode, e0, e1, bdecode_bcode w]
    cases a <;> simp [bv]

theorem bcode_append : ∀ u v : List Bool, bcode (u ++ v) = bcode u + 2 ^ u.length * bcode v
  | [], v => by simp [bcode]
  | a :: u, v => by
    simp only [List.cons_append, bcode, List.length_cons, Nat.pow_succ]
    rw [bcode_append u v]
    generalize bcode u = A
    generalize bcode v = C
    generalize 2 ^ u.length = P
    rw [Nat.mul_comm P 2, Nat.mul_assoc, Nat.mul_add]
    generalize P * C = X
    omega

/-! ### Pair readings -/

/-- The readings `(D j t, D (j + 1) t)` of two adjacent columns of an array, for
`t = s, …, s + L - 1`. -/
def pr (D : Nat → Nat → Bool) (j s : Nat) : Nat → List (Bool × Bool)
  | 0 => []
  | L + 1 => (D j s, D (j + 1) s) :: pr D j (s + 1) L

theorem length_pr (D : Nat → Nat → Bool) (j : Nat) : ∀ s L, (pr D j s L).length = L
  | _, 0 => rfl
  | s, L + 1 => by simp [pr, length_pr D j (s + 1) L]

theorem pr_shift (D : Nat → Nat → Bool) (k j : Nat) :
    ∀ s L, pr (fun i t => D (i + k) t) j s L = pr D (j + k) s L
  | _, 0 => rfl
  | s, L + 1 => by
    simp only [pr]
    rw [pr_shift D k j (s + 1) L, Nat.add_right_comm j 1 k]

theorem pcode_pr_add (D : Nat → Nat → Bool) (j : Nat) : ∀ L s m,
    pcode (pr D j s (L + m)) = pcode (pr D j s L) + 4 ^ L * pcode (pr D j (s + L) m)
  | 0, s, m => by simp [pr, pcode]
  | L + 1, s, m => by
    rw [show L + 1 + m = (L + m) + 1 by omega]
    simp only [pr, pcode]
    rw [pcode_pr_add D j L (s + 1) m, show s + 1 + L = s + (L + 1) by omega, Nat.pow_succ]
    generalize pcode (pr D j (s + 1) L) = A
    generalize pcode (pr D j (s + (L + 1)) m) = C
    generalize 4 ^ L = P
    rw [Nat.mul_comm P 4, Nat.mul_assoc, Nat.mul_add]
    generalize P * C = X
    omega

/-- **One step of the flip law on pair readings.** The initial cells `d0`, `d1` of two adjacent
columns and the reading `e` of the two columns to their right give the reading of the pair. -/
def stepPair : Bool → Bool → List (Bool × Bool) → List (Bool × Bool)
  | d0, d1, [] => [(d0, d1)]
  | d0, d1, (a, b) :: e => (d0, d1) :: stepPair (xor d0 (d1 || a)) (xor d1 (a || b)) e

theorem pr_stepPair {D : Nat → Nat → Bool} (hD : Tri D) :
    ∀ L s, pr D 0 s (L + 1) = stepPair (D 0 s) (D 1 s) (pr D 2 s L)
  | 0, _ => rfl
  | L + 1, s => by
    have h0 : D 0 (s + 1) = xor (D 0 s) (D 1 s || D 2 s) := hD 0 s
    have h1 : D 1 (s + 1) = xor (D 1 s) (D 2 s || D 3 s) := hD 1 s
    show (D 0 s, D 1 s) :: pr D 0 (s + 1) (L + 1) =
      (D 0 s, D 1 s) :: stepPair (xor (D 0 s) (D 1 s || D 2 s)) (xor (D 1 s) (D 2 s || D 3 s))
        (pr D 2 (s + 1) L)
    rw [pr_stepPair hD L (s + 1), h0, h1]

/-! ### The certificate data -/

/-- The realizable pair readings of length `L = 1, …, 7`: bit `c` of `mask L` is set when the
reading with code `c` occurs (4, 10, 22, 50, 104, 208, 406 readings). -/
def mask : Nat → Nat
  | 1 => 0xf
  | 2 => 0x7b69
  | 3 => 0xa6950690b607009
  | 4 => 0x50600b6070090a0900000b607009000050690b6000000a69000000007009
  | 5 => 0xa09000003600000000050490b6000000a6900000000700900005060000030090000000000000000000050690b6000000a6800000000700900000000000000000a0900000b607009000050480b6000000000000000000000000050600b607009000000000000000000000000000000000a48000000007009
  | 6 => 0x5060000030080000000000000000000000690b600000000000000000000000000000000000000a0900000b007009000010480b60000000000000000000000000506009607009000000000000000000000000000000000a4800000000700900000000000000000a0900000340000000000000000000000069000000007009000000000000000000000000000000000000000000000000000000000000000000000000000000000a0900000b606009000050480b6000000000000000000000000050600b607000000000000000000000000000000000000248000000007009000000000000000000000000000000000000000000000000000000000000000000005060000030090000000000000000000050690a6000000a6800000000700900000000000000000a0900000b007000000010480b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a09000003600000000050490b6000000a6900000000500900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050600b007000000000000000000000000000000000000248000000007009
  | 7 => 0xa090000034000000000000000000000006900000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b60600900005048096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000506000003009000000000000000000001069000000000a680000000030090000000000000000000900000b007000000010480b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a09000003400000000050090b6000000a6900000000500900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050600b007000000000000000000000000000000000000248000000007009000000000000000000000000000000000000000000000000000000000000000000005060000030080000000000000000000000690b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009607009000000000000000000000000000000000a480000000060090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005060000030080000000000000000000050690a6000000a6000000000700900000000000000000a0900000b007000000010480b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a090000036000000000504903600000026900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600b007000000000000000000000000000000000000248000000007009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0900000340000000000000000000000069000000007009000000000000000000000000000000000000000000000000000000000000000000000000000000000a0900000b606008000050400b6000000000000000000000000050600b60700000000000000000000000000000000000024800000000700900000000000000000000000000000000000000000000000000000000000000000000506000003009000000000000000000005069000000000a680000000000000000000000000000000900000a007000000010480b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005060000030080000000000000000000000690b600000000000000000000000000000000000000a0900000b007009000010480b60000000000000000000000000506009407009000000000000000000000000000000000a080000000070090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0900000360000000005049000000000a6900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600b005000000000000000000000000000000000000248000000007009
  | _ => 0

/-- The weights of the 208 windows of length 6, one byte each at the window code. -/
def qdata : Nat :=
  0x82007f0000000000a25a000000000000000000000000000000000000000000000095ac0000000000000000b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d283009a00008c0000000090006a65005b8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a200009300000000000000000000000000000000000000004000ac7300000000000000000090a15a000000000000000069000084000000000000000000000000000000000000009c0000000000d20000c7000000000000004f004d6500828400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a25a000000000000000000900000a10090840000000000008273ac00000000000000007f00008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082009c0000c70000d20000000000000000000000000000000000000000000000000000000000000000000000004f654d000000000000000082000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a200005a00000000000000000000000000000000000000000000ac9500b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a8c00d200008300000000000000000000000000000000000000000000000000000000000000000090656a00000000000000005b00008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a200005a00000000000000000000000000000000000000008200ac73007f8400000000000090a100000000000000000090000084000000000000000000000000000000000082009c0000000000d20000c7000000000000004f004d6500828400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a29300000000000000000090005aa10069840000000000004073ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c0000c70000d20000000000000000000000000000000000000000000000000000000000000000000000004f654d00000000000000008200008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a25a000000000000000000000000000000000000000000000095ac0000000000000000b100007100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000d283009a0000490000000090006a000082840000000000000000000000000000000000000000000000000082009c0000c77800b10000000000000000000000000000000000000000000000000000000000000000000000004f656a000000000000000082000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a200009300000000000000000000000000000000000000008200ac7300000000000000000090a15a000000000000000000000000000000000000000000000000000000000000009c0000000000990000c7000000000000004f004d650082840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a200005a00000000000000000000000000000000000000000000ac9500b171000000000000000000000000000000000000000000000000000000000000000000000000000082009c0000000000b10000c7000078000000004f006a650082840000000000000000000000000000000000000000000000000082007f00009a4900d200008300000000000000000000000000000000000000000000000000000000000000000090006a0000000000000000820000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082007f0000000000a29300000000000000000090005aa10000000000000000008273ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c0000c70000990000000000000000000000000000000000000000000000000000000000000000000000004f654d000000000000000082000084

/-- The weights of the 30 windows of length 5 on one diagonal, by window code. -/
def qS (c : Nat) : Nat :=
  [832, 664, 680, 512, 0, 1222, 921, 832, 832, 921, 1222, 975, 975, 680, 664, 832, 832, 664, 680, 975, 975, 1222, 921, 832, 832, 921, 1222, 0, 512, 680, 664, 832].getD c 0

/-- `inT L w`: the pair reading `w` is among the stored readings of length `L`. -/
def inT (L : Nat) (w : List (Bool × Bool)) : Bool := (mask L).testBit (pcode w)

/-- The four pairs of initial cells. -/
def pairs4 : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

theorem mem_pairs4 (a b : Bool) : (a, b) ∈ pairs4 := by
  cases a <;> cases b <;> simp [pairs4]

/-- The stored readings of length `L + 1` contain every step of the flip law from a stored reading
of length `L`. -/
def recClosed (L : Nat) : Bool :=
  (List.range (4 ^ L)).all fun c =>
    !(mask L).testBit c || pairs4.all fun d =>
      (mask (L + 1)).testBit (pcode (stepPair d.1 d.2 (pdecode L c)))

theorem recClosed_ok : (List.range 6).all (fun i => recClosed (i + 1)) = true := by
  decide +kernel

/-- **Every pair reading of `L ≤ 7` steps is stored.** -/
theorem inT_pr : ∀ L, 1 ≤ L → L ≤ 7 → ∀ D : Nat → Nat → Bool, Tri D → ∀ s,
    inT L (pr D 0 s L) = true
  | 0, h, _, _, _, _ => absurd h (by decide)
  | 1, _, _, D, _, s => by
    show (mask 1).testBit (pcode [(D 0 s, D 1 s)]) = true
    generalize D 0 s = a
    generalize D 1 s = b
    cases a <;> cases b <;> decide
  | L + 2, _, hL, D, hD, s => by
    have ih := inT_pr (L + 1) (by omega) (by omega) (fun i t => D (i + 2) t) (hD.shift 2) s
    rw [pr_shift D 2 0 s (L + 1), Nat.zero_add] at ih
    rw [pr_stepPair hD (L + 1) s]
    have hc : recClosed (L + 1) = true :=
      List.all_eq_true.mp recClosed_ok L (List.mem_range.mpr (by omega))
    have hlt : pcode (pr D 2 s (L + 1)) < 4 ^ (L + 1) := by
      have := pcode_lt (pr D 2 s (L + 1))
      rwa [length_pr] at this
    unfold recClosed at hc
    have hc2 := List.all_eq_true.mp hc _ (List.mem_range.mpr hlt)
    simp only [inT] at ih
    simp only [ih, Bool.not_true, Bool.false_or] at hc2
    have hd := List.all_eq_true.mp hc2 _ (mem_pairs4 (D 0 s) (D 1 s))
    have hdec : pdecode (L + 1) (pcode (pr D 2 s (L + 1))) = pr D 2 s (L + 1) := by
      have := pdecode_pcode (pr D 2 s (L + 1))
      rwa [length_pr] at this
    rw [hdec] at hd
    exact hd

def vertP (c : Nat) : Bool := (mask 6).testBit c

def edgeP (e : Nat) : Bool := (mask 7).testBit e

/-- The weight of a window of 6 steps. -/
def qP (c : Nat) : Nat := (qdata >>> (8 * c)) % 256

/-- Every stored window weighs at least 64, and the windows one step earlier weigh at most
`199 / 100` times as much. -/
def certP : Bool :=
  (List.range 4096).all fun c => !vertP c ||
    (decide (64 ≤ qP c) && decide (100 * (((List.range 4).filter fun p => edgeP (p + 4 * c)).map
      fun p => qP ((p + 4 * c) % 4096)).sum ≤ 199 * qP c))

/-- The first 6 steps of a stored reading of 7 steps are stored. -/
def closedP : Bool := (List.range 16384).all fun e => !edgeP e || vertP (e % 4096)

theorem certP_ok : certP = true := by decide +kernel

theorem closedP_ok : closedP = true := by decide +kernel

theorem wsumP : wsum 4096 qP (grow 4 4096 vertP edgeP 0) = 28042 := by decide +kernel

theorem hmodP : ∀ p c, (p + 4 * c) % 4096 = (p + 4 * (c % 4096)) % 4096 := by
  intro p c
  omega

theorem certP_at (c : Nat) (hc : c < 4096) (hv : vertP c = true) :
    64 ≤ qP c ∧ 100 * (((List.range 4).filter fun p => edgeP (p + 4 * c)).map
      fun p => qP ((p + 4 * c) % 4096)).sum ≤ 199 * qP c := by
  have h := List.all_eq_true.mp certP_ok c (List.mem_range.mpr hc)
  simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem closedP_at (p c : Nat) (hp : p < 4) (hc : c < 4096) (he : edgeP (p + 4 * c) = true) :
    vertP ((p + 4 * c) % 4096) = true := by
  have h := List.all_eq_true.mp closedP_ok (p + 4 * c) (List.mem_range.mpr (by omega))
  simp only [he, Bool.not_true, Bool.false_or] at h
  exact h

/-! ### Right diagonals -/

/-- What the right diagonals of `x` through `p` and `p + 1` read together from time `s`, for `L`
steps: the pairs `(diag x p t, diag x (p + 1) t)` for `t = s, …, s + L - 1`. -/
def pairReading (x : Int → Bool) (p : Int) (s L : Nat) : List (Bool × Bool) :=
  pr (fun j t => diag x (p + j) t) 0 s L

theorem pairReading_succ (x : Int → Bool) (p : Int) (s L : Nat) :
    pairReading x p s (L + 1) = (diag x p s, diag x (p + 1) s) :: pairReading x p (s + 1) L := by
  simp [pairReading, pr]

theorem tri_diag_right (x : Int → Bool) (p : Int) : Tri (fun j t => diag x (p + j) t) := by
  intro j t
  show diag x (p + j) (t + 1) = xor (diag x (p + j) t)
    (diag x (p + ((j + 1 : Nat) : Int)) t || diag x (p + ((j + 2 : Nat) : Int)) t)
  rw [diag_succ, show p + (j : Int) + 1 = p + ((j + 1 : Nat) : Int) by omega,
    show p + (j : Int) + 2 = p + ((j + 2 : Nat) : Int) by omega]

theorem pair_mem_grow (x : Int → Bool) (p : Int) :
    ∀ n s, pcode (pairReading x p s (6 + n)) ∈ grow 4 4096 vertP edgeP n
  | 0, s => by
    simp only [grow, List.mem_filter, List.mem_range]
    refine ⟨?_, inT_pr 6 (by omega) (by omega) _ (tri_diag_right x p) s⟩
    have := pcode_lt (pairReading x p s 6)
    rw [pairReading, length_pr] at this
    exact this
  | n + 1, s => by
    have ih := pair_mem_grow x p n (s + 1)
    simp only [grow, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨pcode (pairReading x p (s + 1) (6 + n)), ih,
      bv (diag x (p + ((0 : Nat) : Int)) s) + 2 * bv (diag x (p + ((1 : Nat) : Int)) s),
      ⟨?_, ?_⟩, rfl⟩
    · have := bv_le (diag x (p + ((0 : Nat) : Int)) s)
      have := bv_le (diag x (p + ((1 : Nat) : Int)) s)
      omega
    · have hmod : pcode (pairReading x p (s + 1) (6 + n)) % 4096 =
          pcode (pairReading x p (s + 1) 6) := by
        unfold pairReading
        rw [pcode_pr_add, show (4 : Nat) ^ 6 = 4096 from rfl, Nat.add_mul_mod_self_left]
        apply Nat.mod_eq_of_lt
        have := pcode_lt (pr (fun j t => diag x (p + j) t) 0 (s + 1) 6)
        rw [length_pr] at this
        exact this
      rw [hmod]
      exact inT_pr 7 (by omega) (by omega) _ (tri_diag_right x p) s

theorem h1P : ∀ c, c < 4096 → vertP c = true → 64 ≤ qP c :=
  fun c hc hv => (certP_at c hc hv).1

theorem h3P : ∀ c, c < 4096 → vertP c = true →
    100 * (((List.range 4).filter fun p => edgeP (p + 4 * c)).map
      fun p => qP ((p + 4 * c) % 4096)).sum ≤ 199 * qP c :=
  fun c hc hv => (certP_at c hc hv).2

/-- **Two adjacent right diagonals read at most `439 · 1.99^n` pairs of words in `n + 6` steps.**
So rule 30 has directional entropy at most `log₂ 1.99 < 1` bit per step at the velocity of light. -/
theorem pairReading_count (n : Nat) :
    ∃ l : List (List (Bool × Bool)), 100 ^ n * l.length ≤ 439 * 199 ^ n ∧
      ∀ (x : Int → Bool) (p : Int) (s : Nat), pairReading x p s (n + 6) ∈ l := by
  refine ⟨(grow 4 4096 vertP edgeP n).map (pdecode (n + 6)), ?_, ?_⟩
  · rw [List.length_map]
    have hb := grow_bound 4 4096 vertP edgeP qP (by decide) 100 199 64 hmodP h1P closedP_at h3P n
    rw [wsumP] at hb
    have h64 : 64 * (100 ^ n * (grow 4 4096 vertP edgeP n).length) ≤ 64 * (439 * 199 ^ n) := by
      refine Nat.le_trans hb ?_
      generalize 199 ^ n = Y
      omega
    exact Nat.le_of_mul_le_mul_left h64 (by decide)
  · intro x p s
    have hm := pair_mem_grow x p n s
    rw [Nat.add_comm 6 n] at hm
    refine List.mem_map.mpr ⟨_, hm, ?_⟩
    have hl : (pairReading x p s (n + 6)).length = n + 6 := length_pr _ _ _ _
    have := pdecode_pcode (pairReading x p s (n + 6))
    rw [hl] at this
    exact this

/-! ### One right diagonal -/

def vertS (c : Nat) : Bool := avoids (bdecode 5 c)

def edgeS (e : Nat) : Bool := avoids (bdecode 6 e)

/-- Every window of 5 letters without a forbidden factor weighs at least 512, and the windows one
letter earlier weigh at most `9 / 5` times as much. -/
def certS : Bool :=
  (List.range 32).all fun c => !vertS c ||
    (decide (512 ≤ qS c) && decide (5 * (((List.range 2).filter fun p => edgeS (p + 2 * c)).map
      fun p => qS ((p + 2 * c) % 32)).sum ≤ 9 * qS c))

/-- The first 5 letters of a 6-letter word without a forbidden factor have none. -/
def closedS : Bool := (List.range 64).all fun e => !edgeS e || vertS (e % 32)

theorem certS_ok : certS = true := by decide +kernel

theorem closedS_ok : closedS = true := by decide +kernel

theorem wsumS : wsum 32 qS (grow 2 32 vertS edgeS 0) = 25528 := by decide +kernel

theorem hmodS : ∀ p c, (p + 2 * c) % 32 = (p + 2 * (c % 32)) % 32 := by
  intro p c
  omega

theorem certS_at (c : Nat) (hc : c < 32) (hv : vertS c = true) :
    512 ≤ qS c ∧ 5 * (((List.range 2).filter fun p => edgeS (p + 2 * c)).map
      fun p => qS ((p + 2 * c) % 32)).sum ≤ 9 * qS c := by
  have h := List.all_eq_true.mp certS_ok c (List.mem_range.mpr hc)
  simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem closedS_at (p c : Nat) (hp : p < 2) (hc : c < 32) (he : edgeS (p + 2 * c) = true) :
    vertS ((p + 2 * c) % 32) = true := by
  have h := List.all_eq_true.mp closedS_ok (p + 2 * c) (List.mem_range.mpr (by omega))
  simp only [he, Bool.not_true, Bool.false_or] at h
  exact h

theorem realizable_tail {a : Bool} {w : List Bool} (h : Realizable (a :: w)) : Realizable w := by
  obtain ⟨x, p, s, hr⟩ := h
  refine ⟨x, p, s + 1, fun t ht => ?_⟩
  have := hr (t + 1) (by simp; omega)
  rw [show s + 1 + t = s + (t + 1) by omega]
  simpa using this

theorem realizable_take {w : List Bool} (h : Realizable w) (k : Nat) :
    Realizable (w.take k) := by
  obtain ⟨x, p, s, hr⟩ := h
  refine ⟨x, p, s, fun t ht => ?_⟩
  simp only [List.length_take, Nat.lt_min] at ht
  rw [hr t ht.2]
  simp [List.getD_eq_getElem?_getD, ht.1]

theorem word_mem_grow : ∀ n (w : List Bool), Realizable w → w.length = 5 + n →
    bcode w ∈ grow 2 32 vertS edgeS n
  | 0, w, hw, hl => by
    simp only [grow, List.mem_filter, List.mem_range]
    have hlt := bcode_lt w
    have hdec := bdecode_bcode w
    rw [hl] at hlt hdec
    refine ⟨hlt, ?_⟩
    show avoids (bdecode 5 (bcode w)) = true
    rw [hdec]
    exact avoids_of_realizable hw
  | n + 1, a :: w', hw, hl => by
    have hl' : w'.length = 5 + n := by simp at hl; omega
    have ih := word_mem_grow n w' (realizable_tail hw) hl'
    simp only [grow, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨bcode w', ih, bv a, ⟨?_, ?_⟩, rfl⟩
    · have := bv_le a
      omega
    · have h5 : (w'.take 5).length = 5 := by simp; omega
      have hsplit := bcode_append (w'.take 5) (w'.drop 5)
      rw [List.take_append_drop, h5] at hsplit
      have hlt := bcode_lt (w'.take 5)
      rw [h5] at hlt
      have hmod : bcode w' % 32 = bcode (w'.take 5) := by
        rw [hsplit, show (2 : Nat) ^ 5 = 32 from rfl, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hlt
      rw [hmod]
      have h6 : (a :: w'.take 5).length = 6 := by simp [h5]
      have hdec := bdecode_bcode (a :: w'.take 5)
      rw [h6] at hdec
      show avoids (bdecode 6 (bcode (a :: w'.take 5))) = true
      rw [hdec]
      exact avoids_of_realizable (realizable_take hw 6)

theorem h1S : ∀ c, c < 32 → vertS c = true → 512 ≤ qS c :=
  fun c hc hv => (certS_at c hc hv).1

theorem h3S : ∀ c, c < 32 → vertS c = true →
    5 * (((List.range 2).filter fun p => edgeS (p + 2 * c)).map
      fun p => qS ((p + 2 * c) % 32)).sum ≤ 9 * qS c :=
  fun c hc hv => (certS_at c hc hv).2

/-- **The words read on right diagonals, `n + 5` letters long, number at most `50 · (9/5)^n`.** So
the words of one right diagonal carry at most `log₂ 1.8 < 0.85` bits per letter. -/
theorem realizable_count (n : Nat) :
    ∃ l : List (List Bool), 5 ^ n * l.length ≤ 50 * 9 ^ n ∧
      ∀ w, Realizable w → w.length = n + 5 → w ∈ l := by
  refine ⟨(grow 2 32 vertS edgeS n).map (bdecode (n + 5)), ?_, ?_⟩
  · rw [List.length_map]
    have hb := grow_bound 2 32 vertS edgeS qS (by decide) 5 9 512 hmodS h1S closedS_at h3S n
    rw [wsumS] at hb
    have h512 : 512 * (5 ^ n * (grow 2 32 vertS edgeS n).length) ≤ 512 * (50 * 9 ^ n) := by
      refine Nat.le_trans hb ?_
      generalize 9 ^ n = Y
      omega
    exact Nat.le_of_mul_le_mul_left h512 (by decide)
  · intro w hw hl
    have hm := word_mem_grow n w hw (by omega)
    refine List.mem_map.mpr ⟨_, hm, ?_⟩
    have := bdecode_bcode w
    rw [hl] at this
    exact this

end Rule30LightSpeedEntropy
end Ruliology.CellularAutomata
