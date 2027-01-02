module

public import Ruliology.CellularAutomata.Rule30NinetyWest
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# A block of special cells in a Rule 90 world: which words repeat

The cells `0, …, m` follow any joint rule `F` of their own colors and the two neighbors of the block (`Block m F`). Every other cell follows Rule 90. The first row has finitely
many black cells. It is not Rule 30, and nothing here decides Problem 1.

* `reach_iff`: **the law.** A repeating word `w` is what the block shows from some tick on, from some such row, if and only if `w` fits: for every late `k`, one step of the rule
  turns `w a` into `w (a+1)`, when both neighbors are the echoes of the word itself at the delays `1, 3, 7, …, 2^k - 1` (`Fits`).
* `reach`: then a start exists from which the block shows the word from the first tick on.
* `reach_pow_iff`, `fits_iff_turn`: for a word with a power of two as period, this is a finite check: two values of `k`, and one turn of the word.
* `thirty_white`: **a block of Rule 30 never repeats.** With Rule 30 at the cells `0, …, m` with `m ≥ 1`, a block that repeats is white from some tick on, for every width.
* `own_rules`: if every cell of the block has its own rule of itself and its two neighbors, then a block that repeats with a power of two as period does not remember more than its
  states: its colors determine its next colors.
* `unlimited`: **one fixed pair of special cells has unlimited periods.** For every `e` the machine `Pair` has a start with finitely many black cells from which the cell `0` has
  the period `16 * 2^e`, and no smaller one. The pair has only four states: the echoes work as a memory.

One special cell is different: there only the periods `1` and `2` occur (`Rule30SpecialCell.periodic_iff_two_run`).

**Method.**
1. What repeats in the end fits (`fits_of_repeat`): in the silence between two powers of two the neighbors of the block are the echoes of the word (`Rule30NinetyWest.left_echo`),
   and the silence becomes longer than a period.
2. What fits is reached (`reach`): begin with white half lines `2^k` ticks earlier and force the block to show the word (`driven`). The row after `2^k` ticks has finitely many black
   cells. From then on the echoes are long enough, and the block makes every next step of the word by itself.
3. Rule 30 at the cell `0` passes on every change of the left neighbor. The newest echo copy must not change anything, so the column `0` is white (`thirty_white`). Then the column
   `1` is white, and so on.
4. The words of `unlimited` have an explicit form (`X`, `Y`, `word`). With `q = 2^e`, the places `0, …, 2q - 1` of `8q` places belong to the cell `1`, the places `3q, …, 6q - 1` to
   the cell `0`, and in between a place `2q + r` belongs to the cell `0` if the number of powers of two `> r` and `≤ 2q` is odd. The ticks of one parity show this pattern, those of
   the other parity the same pattern, `4q + 1` places later. One place is left out at the odd ticks (`X1`). Each zone is checked by hand (`support`, `support_odd`, `support_even`).

**Limits.** The joint rule of `Pair` is not a pair of elementary rules: the cell `0` sees the cell `2`. By `own_rules` this is necessary. About periods that are not powers of two there are only `reach_iff`
and `thirty_white`, and `thirty_white` needs all cells of the block to repeat, not only one.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SpecialBlock

open Rule30NinetyWest (echo left_echo outside echo_word L L_shift L_white per_mul pick exists_word)
open Rule30PeriodTwoSideways (FinConfig)

/-- The cells `0, …, m` follow a joint rule `F` of the left neighbor of the block, the colors of the block and its right neighbor. Every other cell follows Rule 90. -/
structure Block (m : Nat) (F : Bool → (Nat → Bool) → Bool → Nat → Bool) (x : Nat → Int → Bool) : Prop where
  ninety : ∀ t p, p < 0 ∨ (m:Int) < p → x (t+1) p = xor (x t (p-1)) (x t (p+1))
  inside : ∀ t i, i ≤ m → x (t+1) (i:Int) = F (x t (-1)) (fun j => decide (j ≤ m) && x t (j:Int)) (x t (m+1)) i

/-- The word `w` makes its next step by the rule `F`, if both neighbors are the echoes of the word itself up to the delay `2^k - 1`. -/
def Fits (m : Nat) (F : Bool → (Nat → Bool) → Bool → Nat → Bool) (w : Int → Nat → Bool) (k : Nat) : Prop :=
  ∀ a i, i ≤ m → w (a+1) i = F (L (fun b => w b 0) k a) (fun j => decide (j ≤ m) && w a j) (L (fun b => w b m) k a) i

variable {m : Nat} {F : Bool → (Nat → Bool) → Bool → Nat → Bool} {w : Int → Nat → Bool} {x : Nat → Int → Bool} {M P : Nat}

/-- the echo from the right of the block -/
theorem east_echo (east : ∀ t p, (m:Int) < p → x (t+1) p = xor (x t (p-1)) (x t (p+1))) (white : ∀ p : Int, (m:Int) + M < p → x 0 p = false) {k t : Nat}
    (lo : 2^k ≤ t+1) (hi : t+1+M < 2^(k+1)) : x t (m+1) = echo (fun s => x s m) k t := by
  have h := left_echo (x := fun t p => x t (m-p)) (M := M) (fun t p h => by
    show x (t+1) (m-p) = xor (x t (m-(p-1))) (x t (m-(p+1)))
    rw [east t _ (by omega), Bool.xor_comm, show (m:Int) - p - 1 = m - (p+1) by omega, show (m:Int) - p + 1 = m - (p-1) by omega])
    (fun p h => white _ (by omega)) lo hi
  simpa using h

/-- **What repeats in the end fits.** -/
theorem fits_of_repeat (b : Block m F x) (fin : ∀ p : Int, M < p.natAbs → x 0 p = false) (hP : 0 < P) (per : ∀ a i, w (a+P) i = w a i) {T : Nat}
    (h : ∀ t : Nat, T ≤ t → ∀ i, i ≤ m → x t (i:Int) = w t i) {k : Nat} (hk : T + P + M + 2 ≤ k) : Fits m F w k := by
  intro a i hi
  obtain ⟨t, q, lo, up, e⟩ := pick hP hk a
  have t0 : T ≤ t := by have := @Nat.lt_two_pow_self k; omega
  have left : x t (-1) = L (fun b => w b 0) k a := by
    rw [left_echo (x := x) (M := M) (fun t p h => b.ninety t p (Or.inl h)) (fun p h => fin p (by omega)) (k := k) (by omega) (by omega),
      echo_word (x := x) (w := fun b => w b 0) (T := T) (fun t ht => h t ht 0 (Nat.zero_le _)) (by omega), e]
    exact L_shift (fun c => per_mul (f := fun b => w b 0) (fun a => per a 0) c q) k a
  have right : x t (m+1) = L (fun b => w b m) k a := by
    rw [east_echo (x := x) (M := M) (fun t p h => b.ninety t p (Or.inr h)) (fun p h => fin p (by omega)) (k := k) (by omega) (by omega),
      echo_word (x := fun t _ => x t m) (w := fun b => w b m) (T := T) (fun t ht => h t ht m (Nat.le_refl _)) (by omega), e]
    exact L_shift (fun c => per_mul (f := fun b => w b m) (fun a => per a m) c q) k a
  have state : (fun j => decide (j ≤ m) && x t (j:Int)) = fun j => decide (j ≤ m) && w a j := by
    funext j
    by_cases hj : j ≤ m
    · rw [h t t0 j hj, e, per_mul (f := fun b => w b j) (fun a => per a j)]
    · simp [hj]
  have z := b.inside t i hi
  rw [left, right, state, h (t+1) (by omega) i hi, Int.natCast_succ, e, show a + P*q + 1 = a + 1 + P*q by omega,
    per_mul (f := fun b => w b i) (fun a => per a i)] at z
  exact z

/-- White half lines, and a block that is forced to show the word `w`, which started `H` ticks earlier. -/
def driven (m : Nat) (w : Int → Nat → Bool) (H : Nat) : Nat → Int → Bool
  | 0, p => if 0 ≤ p ∧ p ≤ m then w (-(H:Int)) p.toNat else false
  | t+1, p => if 0 ≤ p ∧ p ≤ m then w ((t+1:Nat) - (H:Int)) p.toNat else xor (driven m w H t (p-1)) (driven m w H t (p+1))

theorem driven_in (H t i : Nat) (h : i ≤ m) : driven m w H t (i:Int) = w ((t:Int) - H) i := by
  have c : (0:Int) ≤ i ∧ (i:Int) ≤ m := by omega
  cases t with
  | zero => rw [driven, ite_eq_left c]; simp
  | succ t => rw [driven, ite_eq_left c]; simp

theorem driven_zero (H t : Nat) : driven m w H t 0 = w ((t:Int) - H) 0 := driven_in H t 0 (Nat.zero_le _)

theorem driven_out (H t : Nat) (p : Int) (h : p < 0 ∨ (m:Int) < p) : driven m w H (t+1) p = xor (driven m w H t (p-1)) (driven m w H t (p+1)) := by
  rw [driven, ite_eq_right (by omega)]

theorem driven_white (H : Nat) (p : Int) (h : p < 0 ∨ (m:Int) < p) : driven m w H 0 p = false := by rw [driven, ite_eq_right (by omega)]

theorem echo_history {f : Nat → Bool} {v : Int → Bool} {H : Nat} (h : ∀ s : Nat, f s = v ((s:Int) - H)) {k n : Nat} (hk : 2^k ≤ n+1) :
    echo f k n = L v k ((n:Int) - H) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    rw [echo, L, ih (by omega), h]; congr 2
    rw [Int.ofNat_sub (by omega), Int.natCast_pow, Int.natCast_succ]; show (n:Int) + 1 - 2^(k+1) - H = _; omega

/-- **What fits is reached,** from a start with finitely many black cells, and from the first tick on: force the block to show the word for a while, then set it free. -/
theorem reach {k0 : Nat} (fits : ∀ k, k0 ≤ k → Fits m F w k) :
    ∃ x : Nat → Int → Bool, Block m F x ∧ (∀ p : Int, 2^k0 + m < p.natAbs → x 0 p = false) ∧ ∀ t i : Nat, i ≤ m → x t (i:Int) = w t i := by
  have back : ∀ t : Nat, ((2^k0 + t : Nat) : Int) - ((2^k0 : Nat) : Int) = t := fun t => by omega
  have col : ∀ t i : Nat, i ≤ m → driven m w (2^k0) (2^k0 + t) (i:Int) = w t i := fun t i h => by
    rw [driven_in _ _ _ h, back]
  refine ⟨fun t p => driven m w (2^k0) (2^k0 + t) p, ⟨fun t p h => driven_out _ _ p h, fun t i hi => ?_⟩, fun p h => ?_, col⟩
  · have n0 : 2^k0 + t + 1 ≠ 0 := Nat.succ_ne_zero _
    obtain ⟨lo, up⟩ := (Nat.log2_eq_iff n0).1 rfl
    have big : k0 ≤ (2^k0 + t + 1).log2 := (Nat.le_log2 n0).2 (by omega)
    have left : driven m w (2^k0) (2^k0 + t) (-1) = L (fun b => w b 0) (2^k0 + t + 1).log2 t := by
      rw [left_echo (x := driven m w (2^k0)) (M := 0) (fun t p h => driven_out _ t p (Or.inl h)) (fun p h => driven_white _ p (Or.inl (by omega))) lo (by omega),
        echo_history (v := fun b => w b 0) (H := 2^k0) (fun s => driven_zero _ s) lo, back]
    have right : driven m w (2^k0) (2^k0 + t) (m+1) = L (fun b => w b m) (2^k0 + t + 1).log2 t := by
      rw [east_echo (x := driven m w (2^k0)) (M := 0) (fun t p h => driven_out _ t p (Or.inr h)) (fun p h => driven_white _ p (Or.inr (by omega))) lo (by omega),
        echo_history (v := fun b => w b m) (H := 2^k0) (fun s => driven_in _ s m (Nat.le_refl _)) lo, back]
    have state : (fun j => decide (j ≤ m) && driven m w (2^k0) (2^k0 + t) (j:Int)) = fun j => decide (j ≤ m) && w t j := by
      funext j
      by_cases hj : j ≤ m
      · rw [col t j hj]
      · simp [hj]
    show driven m w (2^k0) (2^k0 + (t+1)) (i:Int) = _
    rw [col (t+1) i hi, left, right, state, Int.natCast_succ]
    exact fits _ big t i hi
  · show driven m w (2^k0) (2^k0 + 0) p = false
    have pos := Nat.two_pow_pos k0
    rcases Int.lt_or_le p 0 with n | n
    · have := outside (x := driven m w (2^k0)) (M := 0) (fun t p h => driven_out _ t p (Or.inl h)) (fun p h => driven_white _ p (Or.inl (by omega))) (2^k0 + 0) p.natAbs (by omega)
      rwa [show -((p.natAbs:Nat):Int) = p by omega] at this
    · have := outside (x := fun t p => driven m w (2^k0) t (m-p)) (M := 0) (fun t p h => by
        show driven m w (2^k0) (t+1) (m-p) = xor (driven m w (2^k0) t (m-(p-1))) (driven m w (2^k0) t (m-(p+1)))
        rw [driven_out _ t _ (Or.inr (by omega)), Bool.xor_comm, show (m:Int) - p - 1 = m - (p+1) by omega, show (m:Int) - p + 1 = m - (p-1) by omega])
        (fun p h => driven_white _ _ (Or.inr (by omega))) (2^k0 + 0) (p.natAbs - m) (by omega)
      have gt : m < p.natAbs := by omega
      rwa [show (m:Int) - -((p.natAbs - m : Nat):Int) = p by omega] at this

/-- **The law.** A repeating word is what the block shows in the end, from some start with finitely many black cells, if and only if it fits the rule for all long echoes. -/
theorem reach_iff (hP : 0 < P) (per : ∀ a i, w (a+P) i = w a i) :
    (∃ x, Block m F x ∧ FinConfig (x 0) ∧ ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ i, i ≤ m → x t (i:Int) = w t i) ↔ ∃ k0, ∀ k, k0 ≤ k → Fits m F w k := by
  constructor
  · rintro ⟨x, b, ⟨M, fin⟩, T, h⟩
    exact ⟨T + P + M + 2, fun k hk => fits_of_repeat b fin hP per h hk⟩
  · rintro ⟨k0, fits⟩
    obtain ⟨x, b, fin, h⟩ := reach fits
    exact ⟨x, b, ⟨2^k0 + m, fin⟩, 0, fun t _ => h t⟩

theorem L_far {v : Int → Bool} {n : Nat} (per : ∀ a, v (a + (2^(n+1) : Nat)) = v a) {k : Nat} (hk : n ≤ k) (a : Int) : L v (k+1) a = xor (L v k a) (v (a+1)) := by
  rw [L]; congr 1
  have e : (2:Int)^(k+1) = ((2^(n+1) : Nat) : Int) * 2^(k-n) := by
    rw [Int.natCast_pow, show k+1 = n+1+(k-n) by omega, Int.pow_add]; rfl
  rw [show a + 1 - 2^(k+1) = a + 1 + ((2^(n+1) : Nat) : Int) * -(2^(k-n)) by rw [Int.mul_neg, ← e]; omega]
  exact per_mul per _ _

/-- **For a power of two as period the condition is a finite check:** two levels are enough. -/
theorem reach_pow_iff {n : Nat} (per : ∀ a i, w (a + (2^(n+1) : Nat)) i = w a i) :
    (∃ x, Block m F x ∧ FinConfig (x 0) ∧ ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ i, i ≤ m → x t (i:Int) = w t i) ↔ Fits m F w n ∧ Fits m F w (n+1) := by
  have two : ∀ k, n ≤ k → (Fits m F w (k+2) ↔ Fits m F w k) := fun k hk => by
    have l : ∀ i a, L (fun b => w b i) (k+2) a = L (fun b => w b i) k a := fun i a => by
      rw [L_far (n := n) (fun a => per a i) (by omega), L_far (n := n) (fun a => per a i) hk]; simp
    unfold Fits; simp only [l]
  have add : ∀ j, (Fits m F w (n+2*j) ↔ Fits m F w n) ∧ (Fits m F w (n+1+2*j) ↔ Fits m F w (n+1)) := fun j => by
    induction j with
    | zero => exact ⟨Iff.rfl, Iff.rfl⟩
    | succ j ih => exact ⟨(two (n+2*j) (by omega)).trans ih.1, (two (n+1+2*j) (by omega)).trans ih.2⟩
  rw [reach_iff (Nat.two_pow_pos _) per]
  constructor
  · rintro ⟨k0, h⟩
    exact ⟨(add k0).1.1 (h _ (by omega)), (add k0).2.1 (h _ (by omega))⟩
  · rintro ⟨a, b⟩
    refine ⟨n, fun k hk => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (k-n) with c | c
    · rw [show k = n + 2*((k-n)/2) by omega]; exact (add _).1.2 a
    · rw [show k = n + 1 + 2*((k-n)/2) by omega]; exact (add _).2.2 b

/-- One turn of the word is enough to check that it fits. -/
theorem fits_iff_turn (hP : 0 < P) (per : ∀ a i, w (a+P) i = w a i) {k : Nat} : Fits m F w k ↔ ∀ a : Nat, a < P → ∀ i, i ≤ m →
    w (a+1) i = F (L (fun b => w b 0) k a) (fun j => decide (j ≤ m) && w a j) (L (fun b => w b m) k a) i := by
  refine ⟨fun h a _ i hi => h a i hi, fun h a i hi => ?_⟩
  have n := Int.emod_nonneg a (show (P:Int) ≠ 0 by omega)
  have u := Int.emod_lt_of_pos a (show (0:Int) < P by omega)
  have e : a = ((a % P).toNat : Int) + P*(a / P) := by rw [Int.toNat_of_nonneg n]; have := Int.mul_ediv_add_emod a P; omega
  have s := h (a % P).toNat (by omega) i hi
  generalize (a % P).toNat = b at e s
  generalize a / (P:Int) = z at e
  subst e
  have c : ∀ i a, w (a + P*z) i = w a i := fun i a => per_mul (f := fun a => w a i) (fun a => per a i) a z
  rw [show (b:Int) + P*z + 1 = b + 1 + P*z by omega, c, L_shift (c 0), L_shift (c m), s]
  congr 1; funext j; rw [c]

/-- the word of a block that repeats, cell by cell -/
theorem word_of_repeat {T : Nat} (hP : 0 < P) (rep : ∀ t, T ≤ t → ∀ i : Nat, i ≤ m → x (t+P) i = x t i) :
    ∃ v : Nat → Int → Bool, ∀ i, (∀ a, v i (a+P) = v i a) ∧ (i ≤ m → ∀ t : Nat, T ≤ t → x t i = v i t) :=
  Classical.axiomOfChoice (r := fun (i : Nat) (v : Int → Bool) => (∀ a, v (a+P) = v a) ∧ (i ≤ m → ∀ t : Nat, T ≤ t → x t i = v t)) fun i => by
    by_cases hi : i ≤ m
    · obtain ⟨v, per, h⟩ := exists_word (x := fun t _ => x t i) (T := T) hP (fun t ht => rep t ht i hi)
      exact ⟨v, per, fun _ => h⟩
    · exact ⟨fun _ => false, fun _ => rfl, fun h => absurd h hi⟩

/-! ### Cells with their own nearest-neighbor rules -/

/-- every cell `i` of the block follows its own rule `g i` of itself and its two neighbors -/
def own (m : Nat) (g : Nat → Bool → Bool → Bool → Bool) (l : Bool) (s : Nat → Bool) (r : Bool) (i : Nat) : Bool :=
  g i (if i = 0 then l else s (i-1)) (s i) (if i = m then r else s (i+1))

/-- if a new copy of the result does not change the result, the result does not depend on the echo -/
theorem forced (h : Bool → Bool) (p q u v : Bool) (a : u = h p) (b : u = h (xor p u)) (c : v = h q) (d : v = h (xor q v)) : u = v := by
  generalize e0 : h false = y at *
  generalize e1 : h true = z at *
  revert a b c d
  cases p <;> cases q <;> cases u <;> cases v <;> simp [e0, e1] <;> cases y <;> cases z <;> simp

/-- **Nearest-neighbor rules do not remember more than their states.** Let every cell of a block of at least two cells follow its own rule of itself and its two neighbors. If the block
repeats with a power of two as period, from a start with finitely many black cells, then from some tick on its colors determine its next colors. So the least period is at most the
number of states, `2^(m+1)`. -/
theorem own_rules {g : Nat → Bool → Bool → Bool → Bool} (wide : 1 ≤ m) (b : Block m (own m g) x) (fin : FinConfig (x 0)) {T n : Nat}
    (rep : ∀ t, T ≤ t → ∀ i : Nat, i ≤ m → x (t + 2^(n+1)) i = x t i) {t u : Nat} (ht : T ≤ t) (hu : T ≤ u) (same : ∀ i : Nat, i ≤ m → x t i = x u i) :
    ∀ i : Nat, i ≤ m → x (t+1) i = x (u+1) i := by
  have hP := Nat.two_pow_pos (n+1)
  obtain ⟨M, fin⟩ := fin
  obtain ⟨v, hv⟩ := word_of_repeat hP rep
  obtain ⟨one, two⟩ := (reach_pow_iff (m := m) (F := own m g) (w := fun a i => v i a) (n := n) (fun a i => (hv i).1 a)).1
    ⟨x, b, ⟨M, fin⟩, T, fun t ht i hi => (hv i).2 hi t ht⟩
  have sv : ∀ i, i ≤ m → v i t = v i u := fun i hi => by rw [← (hv i).2 hi t ht, ← (hv i).2 hi u hu]; exact same i hi
  have far : ∀ i (a : Int), L (v i) (n+1) a = xor (L (v i) n a) (v i (a+1)) := fun i a => L_far (n := n) (hv i).1 (Nat.le_refl _) a
  intro i hi
  rw [(hv i).2 hi _ (by omega), (hv i).2 hi _ (by omega), Int.natCast_succ, Int.natCast_succ]
  have t1 := one t i hi
  have t2 := two t i hi
  have u1 := one u i hi
  have u2 := two u i hi
  simp only [own, far, decide_eq_true hi, Bool.true_and] at t1 t2 u1 u2
  by_cases z : i = 0
  · subst z
    simp only [ite_true, ite_eq_right (show ¬ 0 = m by omega), decide_eq_true (show 0+1 ≤ m by omega), Bool.true_and, sv 0 hi, sv (0+1) (by omega)] at t1 t2 u1 u2
    exact forced (fun l => g 0 l (v 0 u) (v (0+1) u)) _ _ _ _ t1 t2 u1 u2
  · by_cases e : i = m
    · subst e
      simp only [ite_true, ite_eq_right z, decide_eq_true (show i-1 ≤ i by omega), Bool.true_and, sv i hi, sv (i-1) (by omega)] at t1 t2 u1 u2
      exact forced (fun r => g i (v (i-1) u) (v i u) r) _ _ _ _ t1 t2 u1 u2
    · simp only [ite_eq_right z, ite_eq_right e, decide_eq_true (show i-1 ≤ m by omega), decide_eq_true (show i+1 ≤ m by omega), Bool.true_and, sv i hi, sv (i-1) (by omega),
        sv (i+1) (by omega)] at t1 u1
      rw [t1, u1]

/-! ### A block of Rule 30 never repeats -/

/-- Rule 30 at all cells of the block -/
def thirty (m : Nat) (l : Bool) (s : Nat → Bool) (r : Bool) (i : Nat) : Bool := xor (if i = 0 then l else s (i-1)) (s i || if i = m then r else s (i+1))

/-- **Rule 30 at the cells `0, …, m`, Rule 90 everywhere else,** for every width with `m ≥ 1`. If the block repeats, from a start with finitely many black cells, then it is white from
some tick on. (For `m = 0` see `Rule30SpecialCell.white_of_mirror`.) -/
theorem thirty_white (wide : 1 ≤ m) (b : Block m (thirty m) x) (fin : FinConfig (x 0)) {T : Nat} (hP : 0 < P) (rep : ∀ t, T ≤ t → ∀ i : Nat, i ≤ m → x (t+P) i = x t i) :
    ∀ t : Nat, T ≤ t → ∀ i : Nat, i ≤ m → x t i = false := by
  obtain ⟨M, fin⟩ := fin
  obtain ⟨v, hv⟩ := word_of_repeat hP rep
  have fits := fun k hk => fits_of_repeat (w := fun a i => v i a) (k := k) b fin hP (fun a i => (hv i).1 a) (fun t ht i hi => (hv i).2 hi t ht) hk
  -- the newest echo copy would change the cell `0`
  have zero : ∀ a, v 0 a = false := fun a => by
    have one := fits (T + P + M + 2) (Nat.le_refl _) (a - 1 + 2^(T + P + M + 2 + 1)) 0 (Nat.zero_le _)
    have two := fits (T + P + M + 2 + 1) (by omega) (a - 1 + 2^(T + P + M + 2 + 1)) 0 (Nat.zero_le _)
    simp only [thirty, ite_true, L, show a - 1 + 2^(T + P + M + 2 + 1) + 1 - 2^(T + P + M + 2 + 1) = a by omega, ite_eq_right (show ¬ 0 = m by omega)] at one two
    rw [one] at two
    revert two
    cases v 0 a
    · exact fun _ => rfl
    · cases L (fun b => v 0 b) (T + P + M + 2) (a - 1 + 2^(T + P + M + 2 + 1)) <;>
      cases (decide (0 ≤ m) && v 0 (a - 1 + 2^(T + P + M + 2 + 1)) || decide (0 + 1 ≤ m) && v (0 + 1) (a - 1 + 2^(T + P + M + 2 + 1))) <;> simp
  -- so every cell of the block is white, from the left to the right
  have all : ∀ i, i ≤ m → ∀ a, v i a = false := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi a
      cases i with
      | zero => exact zero a
      | succ i =>
        have s := fits (T + P + M + 2) (Nat.le_refl _) a i (by omega)
        have z := ih i (by omega) (by omega)
        cases i with
        | zero =>
          simp only [thirty, ite_true, z, ite_eq_right (show ¬ 0 = m by omega), decide_eq_true hi] at s
          rw [L_white (fun _ => rfl)] at s
          simpa using s.symm
        | succ i =>
          simp only [thirty, ite_eq_right (Nat.succ_ne_zero i), z, ite_eq_right (show ¬ i + 1 = m by omega), Nat.add_sub_cancel, ih i (by omega) (by omega), decide_eq_true hi] at s
          simpa using s.symm
  exact fun t ht i hi => by rw [(hv i).2 hi t ht]; exact all i hi t

/-! ### One pair of cells with unlimited periods -/

/-- the xor of `f (n - 2^j)` for `j < i` -/
def D (f : Int → Bool) : Nat → Int → Bool
  | 0, _ => false
  | i+1, n => xor (D f i n) (f (n - 2^i))

/-- is the number of powers `2^j > r` with `j < i` odd? -/
def odd (r : Int) : Nat → Bool
  | 0 => false
  | i+1 => xor (odd r i) (decide (r < 2^i))

theorem D_white {f : Int → Bool} {i : Nat} {n : Int} (h : ∀ j, j < i → f (n - 2^j) = false) : D f i n = false := by
  induction i with
  | zero => rfl
  | succ i ih => rw [D, ih (fun j hj => h j (by omega)), h i (by omega)]; rfl

theorem D_odd {f : Int → Bool} {i : Nat} {n r : Int} (h : ∀ j, j < i → f (n - 2^j) = decide (r < 2^j)) : D f i n = odd r i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [D, odd, ih (fun j hj => h j (by omega)), h i (by omega)]

theorem odd_white {r : Int} {i : Nat} (h : ∀ j, j < i → (2:Int)^j ≤ r) : odd r i = false := by
  induction i with
  | zero => rfl
  | succ i ih => rw [odd, ih (fun j hj => h j (by omega)), decide_eq_false (by have := h i (by omega); omega)]; rfl

/-- The ticks of the first word, read at every other tick: of `8q` places the places from `3q` to `6q`, and some of the places from `2q` to `3q`. Here `q = 2^e`. -/
def X (e : Nat) (n : Int) : Bool :=
  let r := n % (8*2^e)
  decide (3*2^e ≤ r ∧ r < 6*2^e) || (decide (2*2^e ≤ r ∧ r < 3*2^e) && odd (r - 2*2^e) (e+2))

/-- The same without the place `2q`. -/
def X1 (e : Nat) (n : Int) : Bool := X e n && decide (n % (8*2^e) ≠ 2*2^e)

/-- The ticks of the second word: the places from `0` to `2q`. -/
def Y (e : Nat) (n : Int) : Bool := decide (n % (8*2^e) < 2*2^e)

theorem mod_at {Q n r : Int} (h0 : 0 ≤ r) (h1 : r < Q) (h : n = r ∨ n = r - Q ∨ n = r + Q) : n % Q = r := by
  rcases h with rfl | rfl | rfl
  · exact Int.emod_eq_of_lt h0 h1
  · rw [Int.sub_emod_right]; exact Int.emod_eq_of_lt h0 h1
  · rw [Int.add_emod_right]; exact Int.emod_eq_of_lt h0 h1

section zones
variable {e : Nat} {n : Int}

theorem q_pos (e : Nat) : (0:Int) < 2^e := Int.pow_pos (by decide)

theorem X_black (h : (3*2^e ≤ n ∧ n < 6*2^e) ∨ (-5*2^e ≤ n ∧ n < -2*2^e)) : X e n = true := by
  have q := q_pos e
  unfold X
  rcases h with h | h
  · rw [mod_at (r := n) (by omega) (by omega) (Or.inl rfl)]; simp [h]
  · rw [mod_at (r := n + 8*2^e) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
    simp [show 3*2^e ≤ n + 8*2^e ∧ n + 8*2^e < 6*2^e by omega]

theorem X_white (h : (0 ≤ n ∧ n < 2*2^e) ∨ (6*2^e ≤ n ∧ n < 8*2^e) ∨ (-2*2^e ≤ n ∧ n < 0)) : X e n = false := by
  have q := q_pos e
  unfold X
  rcases h with h | h | h
  · rw [mod_at (r := n) (by omega) (by omega) (Or.inl rfl)]
    simp only [decide_eq_false (show ¬ (3*2^e ≤ n ∧ n < 6*2^e) by omega), decide_eq_false (show ¬ (2*2^e ≤ n ∧ n < 3*2^e) by omega)]; rfl
  · rw [mod_at (r := n) (by omega) (by omega) (Or.inl rfl)]
    simp only [decide_eq_false (show ¬ (3*2^e ≤ n ∧ n < 6*2^e) by omega), decide_eq_false (show ¬ (2*2^e ≤ n ∧ n < 3*2^e) by omega)]; rfl
  · rw [mod_at (r := n + 8*2^e) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
    simp only [decide_eq_false (show ¬ (3*2^e ≤ n + 8*2^e ∧ n + 8*2^e < 6*2^e) by omega), decide_eq_false (show ¬ (2*2^e ≤ n + 8*2^e ∧ n + 8*2^e < 3*2^e) by omega)]; rfl

theorem X_gap {r : Int} (h0 : 0 ≤ r) (h1 : r < 2^e) : X e (2*2^e + r) = odd r (e+2) := by
  unfold X
  rw [mod_at (r := 2*2^e + r) (by omega) (by omega) (Or.inl rfl)]
  simp only [decide_eq_false (show ¬ (3*2^e ≤ 2*2^e + r ∧ 2*2^e + r < 6*2^e) by omega), decide_eq_true (show 2*2^e ≤ 2*2^e + r ∧ 2*2^e + r < 3*2^e by omega),
    show 2*2^e + r - 2*2^e = r by omega, Bool.false_or, Bool.true_and]

theorem Y_black (h : (0 ≤ n ∧ n < 2*2^e) ∨ (-8*2^e ≤ n ∧ n < -6*2^e)) : Y e n = true := by
  have q := q_pos e
  unfold Y
  rcases h with h | h
  · rw [mod_at (r := n) (by omega) (by omega) (Or.inl rfl)]; exact decide_eq_true (by omega)
  · rw [mod_at (r := n + 8*2^e) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]; exact decide_eq_true (by omega)

theorem Y_white (h : (2*2^e ≤ n ∧ n < 8*2^e) ∨ (-6*2^e ≤ n ∧ n < 0)) : Y e n = false := by
  have q := q_pos e
  unfold Y
  rcases h with h | h
  · rw [mod_at (r := n) (by omega) (by omega) (Or.inl rfl)]; exact decide_eq_false (by omega)
  · rw [mod_at (r := n + 8*2^e) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]; exact decide_eq_false (by omega)

theorem X_per (z : Int) : X e (n + 8*2^e*z) = X e n := by unfold X; rw [Int.add_mul_emod_self_left]
theorem Y_per (z : Int) : Y e (n + 8*2^e*z) = Y e n := by unfold Y; rw [Int.add_mul_emod_self_left]

theorem D_per {f : Int → Bool} {c : Int} (h : ∀ n, f (n + c) = f n) (i : Nat) (n : Int) : D f i (n + c) = D f i n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [D, D, ih, show n + c - 2^i = n - 2^i + c by omega, h]

theorem two_mul_pow (e : Nat) : (2:Int)^(e+1) = 2*2^e ∧ (2:Int)^(e+2) = 4*2^e := by
  have a : (2:Int)^(e+1) = 2*2^e := by rw [Int.pow_succ]; omega
  have b : (2:Int)^(e+2) = 2*2^(e+1) := by rw [Int.pow_succ]; omega
  exact ⟨a, by omega⟩

theorem small {j e : Nat} (h : j ≤ e) : (0:Int) < 2^j ∧ (2:Int)^j ≤ 2^e := by
  refine ⟨q_pos j, ?_⟩
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have c : ((2^j : Nat) : Int) ≤ ((2^e : Nat) : Int) := Int.ofNat_le.2 this
  rwa [Int.natCast_pow, Int.natCast_pow] at c

theorem below {j e : Nat} (h : j < e) : 2*(2:Int)^j ≤ 2^e := by
  have := (small (show j+1 ≤ e from h)).2
  rwa [(two_mul_pow j).1] at this

theorem D_top (f : Int → Bool) (e : Nat) (n : Int) : D f (e+3) n = xor (D f (e+2) n) (f (n - 4*2^e)) := by rw [D, (two_mul_pow e).2]
theorem D_mid (f : Int → Bool) (e : Nat) (n : Int) : D f (e+2) n = xor (D f (e+1) n) (f (n - 2*2^e)) := by rw [D, (two_mul_pow e).1]

/-- powers up to `2q` -/
theorem upto {j e : Nat} (h : j < e+2) : (0:Int) < 2^j ∧ (2:Int)^j ≤ 2*2^e := by
  have := small (show j ≤ e+1 by omega); rwa [(two_mul_pow e).1] at this

/-- The two words support each other, except at one place: `d` is `4q` or `4q + 1`. -/
theorem support {d : Int} (hd : d = 4*2^e ∨ d = 4*2^e + 1) (h0 : 0 ≤ n) (h8 : n < 8*2^e) (ne : ¬ (n = 2*2^e ∧ d = 4*2^e + 1)) :
    X e n = (!X e (n-d) && D (Y e) (e+3) n) ∧ Y e n = (X e (n-d) && D (X e) (e+3) n) := by
    have q := q_pos e
    rcases (show n < 2*2^e ∨ (2*2^e ≤ n ∧ n < 3*2^e) ∨ (3*2^e ≤ n ∧ n < 6*2^e) ∨ 6*2^e ≤ n by omega) with a | a | a | a
    · have s : D (X e) (e+2) n = false := D_white fun j hj => by have := upto hj; exact X_white (by omega)
      rw [X_white (Or.inl ⟨h0, a⟩), Y_black (Or.inl ⟨h0, a⟩), X_black (n := n-d) (by omega), D_top (X e), s, X_black (n := n-4*2^e) (by omega)]; simp
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2*2^e + r := ⟨n - 2*2^e, by omega⟩
      have s : D (Y e) (e+2) (2*2^e+r) = odd r (e+2) := D_odd fun j hj => by
        have := upto hj
        by_cases c : r < 2^j
        · rw [decide_eq_true c]; exact Y_black (by omega)
        · rw [decide_eq_false c]; exact Y_white (by omega)
      rw [X_gap (by omega) (by omega), Y_white (n := 2*2^e+r) (by omega), D_top (Y e), s, Y_white (n := 2*2^e+r-4*2^e) (by omega)]
      rw [X_white (n := 2*2^e+r-d) (by omega)]; simp
    · have s : D (Y e) (e+1) n = false := D_white fun j hj => by have := small (show j ≤ e by omega); exact Y_white (by omega)
      rw [X_black (Or.inl a), Y_white (n := n) (by omega), X_white (n := n-d) (by omega), D_top (Y e), D_mid, s]
      by_cases c : n < 4*2^e
      · rw [Y_black (n := n-2*2^e) (by omega), Y_white (n := n-4*2^e) (by omega)]; simp
      · rw [Y_white (n := n-2*2^e) (by omega), Y_black (n := n-4*2^e) (by omega)]; simp
    · obtain ⟨r, rfl⟩ : ∃ r, n = 6*2^e + r := ⟨n - 6*2^e, by omega⟩
      have s : D (Y e) (e+3) (6*2^e+r) = false := by
        rw [D_top, D_white (i := e+2) fun j hj => by have := upto hj; exact Y_white (by omega), Y_white (n := 6*2^e+r-4*2^e) (by omega)]; rfl
      have s' : D (X e) (e+2) (6*2^e+r) = odd r (e+2) := D_odd fun j hj => by
        have := upto hj
        by_cases c : r < 2^j
        · rw [decide_eq_true c]; exact X_black (by omega)
        · rw [decide_eq_false c]; exact X_white (by omega)
      have s'' : D (X e) (e+3) (6*2^e+r) = false := by
        rw [D_top, s']
        by_cases c : r < 2^e
        · rw [show 6*2^e + r - 4*2^e = 2*2^e + r by omega, X_gap (by omega) c, Bool.xor_self]
        · rw [X_black (n := 6*2^e+r-4*2^e) (by omega), odd, odd_white (i := e+1) fun j hj => by have := small (show j ≤ e by omega); omega,
            (two_mul_pow e).1, decide_eq_true (by omega)]; rfl
      rw [X_white (n := 6*2^e+r) (by omega), Y_white (n := 6*2^e+r) (by omega), s, s'']; simp

theorem X1_at {r : Int} (h0 : 0 ≤ r) (h1 : r < 8*2^e) (h : n = r ∨ n = r - 8*2^e ∨ n = r + 8*2^e) (ne : r ≠ 2*2^e) : X1 e n = X e n := by
  unfold X1; rw [mod_at h0 h1 h, decide_eq_true ne, Bool.and_true]
theorem X1_hole (h : n = 2*2^e ∨ n = 2*2^e - 8*2^e ∨ n = 2*2^e + 8*2^e) : X1 e n = false := by
  have q := q_pos e
  unfold X1; rw [mod_at (r := 2*2^e) (by omega) (by omega) h]; simp
theorem X1_white (h : X e n = false) : X1 e n = false := by unfold X1; rw [h]; rfl
theorem X1_per (z : Int) : X1 e (n + 8*2^e*z) = X1 e n := by unfold X1; rw [X_per, Int.add_mul_emod_self_left]

theorem D_congr {f g : Int → Bool} {i : Nat} (h : ∀ j, j < i → f (n - 2^j) = g (n - 2^j)) : D f i n = D g i n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [D, D, ih (fun j hj => h j (by omega)), h i (by omega)]

/-- powers up to `4q` -/
theorem all_upto {j : Nat} (h : j < e+3) : (0:Int) < 2^j ∧ (2:Int)^j ≤ 4*2^e := by
  have := small (show j ≤ e+2 by omega); rwa [(two_mul_pow e).2] at this

/-- from one turn to all ticks -/
theorem one_turn {p : Int → Prop} (per : ∀ n z, p (n + 8*2^e*z) ↔ p n) (h : ∀ n, 0 ≤ n → n < 8*2^e → p n) (n : Int) : p n := by
  have q := q_pos e
  have t : n = n % (8*2^e) + 8*2^e*(n / (8*2^e)) := by have := Int.mul_ediv_add_emod n (8*2^e); omega
  rw [t, per]
  exact h _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))

/-- **The odd ticks.** -/
theorem support_odd (e : Nat) (n : Int) : X1 e n = (!X e (n - (4*2^e+1)) && D (Y e) (e+3) n) ∧ Y e n = (X e (n - (4*2^e+1)) && D (X1 e) (e+3) n) := by
  refine one_turn (e := e) (p := fun n => X1 e n = (!X e (n - (4*2^e+1)) && D (Y e) (e+3) n) ∧ Y e n = (X e (n - (4*2^e+1)) && D (X1 e) (e+3) n))
    (fun n z => by
      rw [show n + 8*2^e*z - (4*2^e+1) = n - (4*2^e+1) + 8*2^e*z by omega, X1_per, X_per, Y_per, D_per (fun n => X1_per z), D_per (fun n => Y_per z)]) (fun n h0 h8 => ?_) n
  have q := q_pos e
  by_cases c : n = 2*2^e
  · subst c
    have z : D (X1 e) (e+3) (2*2^e) = false := D_white fun j hj => by
      have a := all_upto hj
      by_cases u : (2:Int)^j ≤ 2^e
      · exact X1_white (X_white (by omega))
      · exact X1_white (X_white (by omega))
    rw [X1_hole (Or.inl rfl), z, X_black (n := 2*2^e-(4*2^e+1)) (by omega), Y_white (n := 2*2^e) (by omega)]; simp
  · have s := support (e := e) (d := 4*2^e+1) (Or.inr rfl) h0 h8 (fun h => c h.1)
    rw [X1_at h0 h8 (Or.inl rfl) c]
    refine ⟨s.1, ?_⟩
    rw [s.2]
    by_cases b : ∃ j, j < e+3 ∧ n = 2*2^e + 2^j
    · obtain ⟨j, hj, rfl⟩ := b
      have a := all_upto hj
      rw [X_white (n := 2*2^e + 2^j - (4*2^e+1)) (by omega)]; rfl
    · congr 1
      refine D_congr fun j hj => ?_
      have a := all_upto hj
      by_cases neg : n - 2^j < 0
      · exact (X1_at (r := n - 2^j + 8*2^e) (by omega) (by omega) (Or.inr (Or.inl (by omega))) (by omega)).symm
      · exact (X1_at (r := n - 2^j) (by omega) (by omega) (Or.inl rfl) (fun h => b ⟨j, hj, by omega⟩)).symm

/-- **The even ticks.** -/
theorem support_even (e : Nat) (n : Int) : X e n = (!X1 e (n - 4*2^e) && D (Y e) (e+3) n) ∧ Y e n = (X1 e (n - 4*2^e) && D (X e) (e+3) n) := by
  refine one_turn (e := e) (p := fun n => X e n = (!X1 e (n - 4*2^e) && D (Y e) (e+3) n) ∧ Y e n = (X1 e (n - 4*2^e) && D (X e) (e+3) n))
    (fun n z => by
      rw [show n + 8*2^e*z - 4*2^e = n - 4*2^e + 8*2^e*z by omega, X1_per, X_per, Y_per, D_per (fun n => X_per z), D_per (fun n => Y_per z)]) (fun n h0 h8 => ?_) n
  have q := q_pos e
  have s := support (e := e) (d := 4*2^e) (Or.inl rfl) h0 h8 (fun h => by omega)
  by_cases c : n = 6*2^e
  · subst c
    have z : D (Y e) (e+3) (6*2^e) = false := D_white fun j hj => by have a := all_upto hj; exact Y_white (by omega)
    rw [X1_hole (n := 6*2^e - 4*2^e) (Or.inl (by omega)), z, X_white (n := 6*2^e) (by omega), Y_white (n := 6*2^e) (by omega)]; simp
  · have t : X1 e (n - 4*2^e) = X e (n - 4*2^e) := by
      by_cases neg : n - 4*2^e < 0
      · exact X1_at (r := n - 4*2^e + 8*2^e) (by omega) (by omega) (Or.inr (Or.inl (by omega))) (by omega)
      · exact X1_at (r := n - 4*2^e) (by omega) (by omega) (Or.inl rfl) (by omega)
    rw [t]; exact s

end zones

/-- a word that shows `f` at the odd ticks, and `g`, `c` places later, at the even ticks -/
def weave (f g : Int → Bool) (c a : Int) : Bool := if a % 2 = 1 then f (a/2) else g (a/2 - c)

theorem weave_odd (f g : Int → Bool) (c n : Int) : weave f g c (2*n+1) = f n := by
  unfold weave; rw [ite_eq_left (by omega), show (2*n+1)/2 = n by omega]
theorem weave_even (f g : Int → Bool) (c n : Int) : weave f g c (2*n) = g (n-c) := by
  unfold weave; rw [ite_eq_right (by omega), show 2*n/2 = n by omega]

theorem L_weave_odd (f g : Int → Bool) (c n : Int) (k : Nat) : L (weave f g c) k (2*n) = D f k n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [L, D, ih, Int.pow_succ, show 2*n + 1 - 2^k*2 = 2*(n - 2^k) + 1 by omega, weave_odd]
theorem L_weave_even (f g : Int → Bool) (c n : Int) (k : Nat) : L (weave f g c) k (2*n-1) = D g k (n-c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [L, D, ih, Int.pow_succ, show 2*n - 1 + 1 - 2^k*2 = 2*(n - 2^k) by omega, weave_even, show n - 2^k - c = n - c - 2^k by omega]

/-- the joint rule of the pair: the cell `0` becomes black if it is white and the right neighbor of the pair is black, the cell `1` if the cell `0` is black and the left neighbor
of the pair is black -/
def hop (l : Bool) (s : Nat → Bool) (r : Bool) (i : Nat) : Bool := if i = 0 then !s 0 && r else s 0 && l

/-- the word of the pair, with the period `16 * 2^e` -/
def word (e : Nat) (a : Int) (i : Nat) : Bool := if i = 0 then weave (X1 e) (X e) (4*2^e+1) a else weave (Y e) (Y e) (4*2^e+1) a

theorem word_zero (e : Nat) (a : Int) : word e a 0 = weave (X1 e) (X e) (4*2^e+1) a := rfl
theorem word_one (e : Nat) (a : Int) : word e a 1 = weave (Y e) (Y e) (4*2^e+1) a := rfl

theorem weave_per {f g : Int → Bool} {c q : Int} (h : ∀ n, f (n+q) = f n) (h' : ∀ n, g (n+q) = g n) (a : Int) : weave f g c (a + 2*q) = weave f g c a := by
  unfold weave
  by_cases u : a % 2 = 1
  · rw [ite_eq_left u, ite_eq_left (by omega), show (a + 2*q)/2 = a/2 + q by omega, h]
  · rw [ite_eq_right u, ite_eq_right (by omega), show (a + 2*q)/2 - c = a/2 - c + q by omega, h']

theorem word_per (e : Nat) (a : Int) (i : Nat) : word e (a + 16*2^e) i = word e a i := by
  have x : ∀ n, X e (n + 8*2^e) = X e n := fun n => by simpa using X_per (e := e) (n := n) 1
  have x1 : ∀ n, X1 e (n + 8*2^e) = X1 e n := fun n => by simpa using X1_per (e := e) (n := n) 1
  have y : ∀ n, Y e (n + 8*2^e) = Y e n := fun n => by simpa using Y_per (e := e) (n := n) 1
  unfold word
  rw [show a + 16*2^e = a + 2*(8*2^e) by omega, weave_per x1 x, weave_per y y]

theorem turn (e : Nat) : ((2^(e+3+1) : Nat) : Int) = 16*2^e := by
  rw [Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]; show (2:Int)^e * 8 * 2 = _; omega

/-- one step of the word, with the echoes up to the delay `8q - 1` -/
theorem word_step (e : Nat) (a : Int) :
    word e (a+1) 0 = (!word e a 0 && L (fun b => word e b 1) (e+3) a) ∧ word e (a+1) 1 = (word e a 0 && L (fun b => word e b 0) (e+3) a) := by
  show weave (X1 e) (X e) (4*2^e+1) (a+1) = (!weave (X1 e) (X e) (4*2^e+1) a && L (weave (Y e) (Y e) (4*2^e+1)) (e+3) a) ∧
    weave (Y e) (Y e) (4*2^e+1) (a+1) = (weave (X1 e) (X e) (4*2^e+1) a && L (weave (X1 e) (X e) (4*2^e+1)) (e+3) a)
  rcases (show (∃ n, a = 2*n) ∨ ∃ n, a = 2*n - 1 by
    rcases Int.emod_two_eq a with u | u
    · exact Or.inl ⟨a/2, by omega⟩
    · exact Or.inr ⟨a/2+1, by omega⟩) with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [weave_odd, weave_odd, weave_even, L_weave_odd, L_weave_odd]
    exact support_odd e n
  · rw [show 2*n - 1 + 1 = 2*n by omega, weave_even, weave_even, show 2*n - 1 = 2*(n-1) + 1 by omega, weave_odd, show 2*(n-1) + 1 = 2*n - 1 by omega,
      L_weave_even, L_weave_even]
    have s := support_even e (n - (4*2^e+1))
    have p := X1_per (e := e) (n := n - (4*2^e+1) - 4*2^e) 1
    rw [show n - (4*2^e+1) - 4*2^e + 8*2^e*1 = n-1 by omega] at p
    rw [← p] at s
    exact s

theorem word_fits (e : Nat) : Fits 1 hop (word e) (e+3) ∧ Fits 1 hop (word e) (e+4) := by
  have far : ∀ i a, L (fun b => word e b i) (e+4) a = xor (L (fun b => word e b i) (e+3) a) (word e (a+1) i) := fun i a =>
    L_far (n := e+3) (fun a => by
      rw [turn]; exact word_per e a i) (Nat.le_refl _) a
  constructor <;> intro a i hi <;> have s := word_step e a <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simpa [hop] using s.1
  · simpa [hop] using s.2
  · rw [far, far]; revert s; simp only [hop]
    cases word e (a+1) 0 <;> cases word e (a+1) 1 <;> cases word e a 0 <;> cases L (fun b => word e b 0) (e+3) a <;> cases L (fun b => word e b 1) (e+3) a <;> simp
  · rw [far, far]; revert s; simp only [hop]
    cases word e (a+1) 0 <;> cases word e (a+1) 1 <;> cases word e a 0 <;> cases L (fun b => word e b 0) (e+3) a <;> cases L (fun b => word e b 1) (e+3) a <;> simp

/-- some multiple of `d` is half a turn -/
theorem half_turn (n : Nat) : ∀ d : Nat, 0 < d → d < 2^(n+1) → ∃ c z : Nat, c*d = 2^n + 2^(n+1)*z := by
  induction n with
  | zero => intro d h0 h1; exact ⟨1, 0, by have : d < 2 := h1; omega⟩
  | succ n ih =>
    intro d h0 h1
    have p : 2^(n+1+1) = 2*2^(n+1) := by rw [Nat.pow_succ]; omega
    have p' : 2^(n+1) = 2*2^n := by rw [Nat.pow_succ]; omega
    rcases Nat.mod_two_eq_zero_or_one d with u | u
    · obtain ⟨c, z, h⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨c, z, ?_⟩
      have a : c*d = 2*(c*(d/2)) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 c, Nat.mul_assoc]; congr 1; omega
      rw [a, h, p, Nat.mul_add, Nat.mul_assoc]; omega
    · refine ⟨2^(n+1), d/2, ?_⟩
      have a : 2^(n+1)*d = 2^(n+1)*(1 + 2*(d/2)) := by congr 1; omega
      rw [a, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, p, Nat.mul_comm (2^(n+1)) 2]

/-- No smaller period, from no tick on. -/
theorem word_least (e : Nat) {d : Nat} (h0 : 0 < d) (h1 : d < 16*2^e) (T : Nat) : ∃ t : Nat, T ≤ t ∧ word e ((t+d : Nat) : Int) 0 ≠ word e t 0 := by
  apply Classical.byContradiction
  intro no
  have q := q_pos e
  have q' := Nat.two_pow_pos e
  have big : ∀ z a, word e (a + (16*2^e : Nat)*z) 0 = word e a 0 := fun z a => per_mul (P := 16*2^e) (f := fun a => word e a 0) (fun a => by
    have := word_per e a 0
    rwa [show (16:Int)*2^e = ((16*2^e : Nat) : Int) by rw [Int.natCast_mul, Int.natCast_pow]; rfl] at this) a z
  have per : ∀ a, word e (a + d) 0 = word e a 0 := fun a => by
    obtain ⟨n, z, h⟩ := Rule30NinetyWest.reach (P := 16*2^e) (by omega) (T:Int) a
    have c : word e ((T+n+d : Nat) : Int) 0 = word e ((T+n : Nat) : Int) 0 :=
      Classical.byContradiction fun ne => no ⟨T+n, by omega, ne⟩
    rw [show ((T+n+d : Nat) : Int) = a + d + ((16*2^e : Nat) : Int)*z by omega, show ((T+n : Nat) : Int) = a + ((16*2^e : Nat) : Int)*z by omega, big, big] at c
    exact c
  have four : (2:Nat)^(e+3+1) = 16*2^e ∧ (2:Nat)^(e+3) = 8*2^e := by
    constructor <;> rw [Nat.pow_add] <;> first | omega | (rw [Nat.pow_add]; omega)
  obtain ⟨c, z, h⟩ := half_turn (e+3) d h0 (by omega)
  have half := per_mul (P := d) (f := fun a => word e a 0) per (2*(3*2^e)+1) c
  have v : (d:Int)*c = 2*(4*2^e) + ((16*2^e : Nat) : Int)*z := by
    have := congrArg (fun n : Nat => (n:Int)) h
    simp only [Int.natCast_mul, Int.natCast_add] at this
    rw [four.1, four.2] at this
    rw [Int.mul_comm, this, Int.natCast_mul, Int.natCast_pow]
    show (8:Int)*2^e + _ = _
    omega
  simp only [v] at half
  rw [← Int.add_assoc, big, word_zero, word_zero, show 2*(3*2^e) + 1 + 2*(4*2^e) = 2*(7*(2:Int)^e) + 1 by omega, weave_odd, weave_odd,
    X1_white (X_white (by omega)), X1_at (r := 3*2^e) (by omega) (by omega) (Or.inl rfl) (by omega), X_black (by omega)] at half
  exact absurd half (by decide)

/-- The cells `0` and `1` are special: the cell `0` becomes black if it is white and the cell `2` is black, the cell `1` if the cell `0` and the cell `-1` are black. Every other cell
follows Rule 90. -/
structure Pair (x : Nat → Int → Bool) : Prop where
  ninety : ∀ t p, p ≠ 0 → p ≠ 1 → x (t+1) p = xor (x t (p-1)) (x t (p+1))
  zero : ∀ t, x (t+1) 0 = (!x t 0 && x t 2)
  one : ∀ t, x (t+1) 1 = (x t 0 && x t (-1))

/-- **Two cells, unlimited periods.** For every `e` the machine `Pair` has a start with finitely many black cells from which the cell `0` has period `16 * 2^e` from the first tick on,
and no smaller period from any tick on. -/
theorem unlimited (e : Nat) : ∃ x : Nat → Int → Bool, Pair x ∧ FinConfig (x 0) ∧ (∀ t, x (t + 16*2^e) 0 = x t 0 ∧ x (t + 16*2^e) 1 = x t 1) ∧
    ∀ d, 0 < d → d < 16*2^e → ∀ T, ∃ t, T ≤ t ∧ x (t+d) 0 ≠ x t 0 := by
  have per : ∀ (c : Int) (i : Nat), word e (c + (2^(e+3+1) : Nat)) i = word e c i := fun c i => by rw [turn]; exact word_per _ c i
  obtain ⟨k0, fits⟩ := (reach_iff (Nat.two_pow_pos _) per).1 ((reach_pow_iff (n := e+3) per).2 (word_fits e))
  obtain ⟨x, m, fin, col⟩ := reach fits
  have c0 : ∀ t : Nat, x t 0 = word e t 0 := fun t => col t 0 (by decide)
  have c1 : ∀ t : Nat, x t 1 = word e t 1 := fun t => col t 1 (by decide)
  refine ⟨x, ⟨fun t p h h' => m.ninety t p (by omega), fun t => ?_, fun t => ?_⟩, ⟨2^k0 + 1, fin⟩, fun t => ?_, fun d h0 h1 T => ?_⟩
  · simpa [hop] using m.inside t 0 (by decide)
  · simpa [hop] using m.inside t 1 (by decide)
  · have z : ((t + 16*2^e : Nat) : Int) = t + 16*2^e := by rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; rfl
    rw [c0, c0, c1, c1, z, word_per, word_per]; exact ⟨rfl, rfl⟩
  · obtain ⟨t, ht, ne⟩ := word_least e h0 h1 T
    exact ⟨t, ht, by rw [c0, c0]; exact ne⟩

end Ruliology.CellularAutomata.Rule30SpecialBlock
