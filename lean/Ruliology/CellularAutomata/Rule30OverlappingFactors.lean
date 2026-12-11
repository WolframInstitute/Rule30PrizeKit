module

public import Ruliology.CellularAutomata.Rule30CoarseGraining
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Local factors of Rule 30 are constant or left-closing

Read a window of width `w` every `s > 0` sites through any table `P`. Suppose equality of the
resulting rows is preserved after `t > 0` ticks, allowing any fixed displacement `d` of the grid.
This is the kernel condition for an autonomous deterministic update on the observed rows.

* `left_closing`: unless the table is constant on words of length `w`, distinct rows that agree
  sufficiently far to the right have distinct observations.
* `overlap_decodes_past`: in a fiber the `w - s` overlap bits at a grid cut determine the
  whole past (all sites strictly to the left of the cut).
* `fiber_bound`: a nonconstant observation has at most `2 ^ (w - s)` preimages per row.
* `payload_injective`: `n` consecutive observations distinguish at least `2^(n*s - (w-s))`
  words, giving exactly `s` bits of spatial topological entropy per reading.
* `alphabet_bound`: a nonconstant factor needs at least `2^s` output symbols, regardless of `w`.
* `block_injective`: in the disjoint case `w = s`, the table is injective at every positive
  time scale. This includes time scales shorter than a block.

The new step is to put a buffer of agreement after the last discrepancy. One can replace the
common tail beyond the buffer, evolve in the frame moving right at speed one, and repeat.
Thus the relation of passing all such experiments is invariant under every left-slot map of
`Rule30CoarseGraining`. Its lemma `below` frees every bit to the left of the discrepancy, including
a whole observation window. This concerns arbitrary rows, not a prize claim about the single seed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OverlappingFactors
set_option autoImplicit false

open Rule30Realization (evol)
open Rule30CoarseGraining

abbrev Row := Int → Bool

/-- The word at sites `a, ..., a+n-1` in spatial order. -/
def strip (x : Row) (a : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => x a :: strip x (a + 1) n

variable {β : Type} {s w t : Nat} {d : Int} {P : List Bool → β} {x y : Row}

/-- Equality of the entire observed rows, with one reading per `s` cells. -/
def Same (s w : Nat) (P : List Bool → β) (x y : Row) : Prop :=
  ∀ k : Int, P (strip x (k * s) w) = P (strip y (k * s) w)

/-- Read the row after `t` ticks with the grid translated by `d` sites. -/
def jump (t : Nat) (d : Int) (x : Row) : Row := fun i => evol x t (i + d)

/-- Exactly the requirement that a deterministic update on the image be well defined. -/
def Exact (s w t : Nat) (d : Int) (P : List Bool → β) : Prop :=
  ∀ x y, Same s w P x y → Same s w P (jump t d x) (jump t d y)

/-- Only the values on words of the specified length matter. -/
def Nonconstant (w : Nat) (P : List Bool → β) : Prop :=
  ∃ u v : List Bool, u.length = w ∧ v.length = w ∧ P u ≠ P v

/-! ### Finite windows and the sampling grid -/

theorem length_strip (x : Row) (a : Int) (n : Nat) : (strip x a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [strip, ih]

private theorem get_strip (x : Row) (a : Int) (n i : Nat) (h : i < (strip x a n).length) :
    (strip x a n)[i] = x (a + i) := by
  induction n generalizing a i with
  | zero => simp [strip] at h
  | succ n ih =>
    cases i with
    | zero => simp [strip]
    | succ i =>
      simp only [strip, List.getElem_cons_succ]
      rw [ih]
      congr 1
      omega

private theorem strip_eq (a : Int) (n : Nat) (h : ∀ i : Int, a ≤ i → i < a + n → x i = y i) :
    strip x a n = strip y a n := by
  apply List.ext_getElem
  · rw [length_strip, length_strip]
  intro i hx hy
  rw [get_strip, get_strip]
  rw [length_strip] at hx
  exact h _ (by omega) (by omega)

private theorem strip_add (x : Row) (a : Int) (m n : Nat) :
    strip x a (m + n) = strip x a m ++ strip x (a + m) n := by
  induction m generalizing a with
  | zero => simp [strip]
  | succ m ih =>
    rw [Nat.succ_add, strip, ih, strip, List.cons_append]
    rw [show a + 1 + (m : Int) = a + (↑(m + 1 : Nat) : Int) by omega]

/-- Keep the sites below `b`, append `E`, then fill with white. -/
def replaceTail (x : Row) (b : Int) (E : List Bool) : Row :=
  fun i => if i < b then x i else E[(i - b).toNat]?.getD false

private theorem read_tail (x : Row) (b : Int) (E : List Bool) (n : Nat) (h : n ≤ E.length) :
    strip (replaceTail x b E) b n = E.take n := by
  apply List.ext_getElem
  · simp [length_strip, Nat.min_eq_left h]
  intro i hi hj
  rw [get_strip, List.getElem_take]
  simp [replaceTail, show ¬ b + (i : Int) < b by omega, show b + (i : Int) - b = (i : Int) by omega,
    List.getElem?_eq_getElem (show i < E.length by rw [length_strip] at hi; omega)]

private theorem evo_add (x : Row) (m : Nat) : ∀ (n : Nat) (i : Int),
    evol (evol x m) n i = evol x (m + n) i
  | 0, _ => rfl
  | n + 1, i => by
    simp only [evol, evo_add x m n]
    rfl

private theorem evo_shift (x : Row) (a : Int) : ∀ (n : Nat) (i : Int),
    evol (fun j => x (j + a)) n i = evol x n (i + a)
  | 0, _ => rfl
  | n + 1, i => by
    simp only [evol, evo_shift x a n, show i - 1 + a = i + a - 1 by omega,
      show i + 1 + a = i + a + 1 by omega]

private theorem jump_add (x : Row) (m n : Nat) (a b : Int) :
    jump n b (jump m a x) = jump (m + n) (a + b) x := by
  funext i
  unfold jump
  rw [evo_shift, evo_add, show i + b + a = i + (a + b) by omega]

private theorem strip_shift (x : Row) (a b : Int) (n : Nat) :
    strip (fun j => x (j + b)) a n = strip x (a + b) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [strip, strip, ih, show a + 1 + b = a + b + 1 by omega]

/-- After `s` coarse updates the desired frame and the given one differ by whole grid cells. -/
private theorem align (h : Exact s w t d P) : Exact s w (s * t) (↑(s * t : Nat)) P := by
  have it : ∀ n : Nat, Exact s w (n * t) (n * d) P := by
    intro n
    induction n with
    | zero =>
      intro x y e
      simp only [Nat.zero_mul, Int.natCast_zero, Int.zero_mul]
      have e0 : ∀ z : Row, jump 0 0 z = z := fun z => funext fun i => by simp [jump, evol]
      rwa [e0, e0]
    | succ n ih =>
      intro x y e
      have z := h _ _ (ih x y e)
      rw [jump_add, jump_add] at z
      simpa only [Nat.succ_mul, Int.natCast_succ, Int.add_mul, Int.one_mul] using z
  intro x y e k
  have z := it s x y e (k + (t : Int) - d)
  unfold jump at z ⊢
  rw [strip_shift, strip_shift] at z ⊢
  rw [show (k + (t : Int) - d) * s + s * d = k * s + ↑(s * t : Nat) by
    rw [Int.sub_mul, Int.add_mul, Int.mul_comm d, Int.mul_comm (t : Int), Int.natCast_mul]
    omega] at z
  exact z


/-! ### A common buffer permits a fresh right environment at each step -/

private theorem one_tick (x : Row) (a : Int) (n : Nat) :
    stepRow (strip x a (n + 2)) = strip (evol x 1) (a + 1) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change Rule30Jen.rule (x a) (x (a+1)) (x (a+1+1)) :: stepRow (strip x (a+1) (n+2)) =
      evol x 1 (a+1) :: strip (evol x 1) (a+1+1) n
    rw [ih]
    simp [evol]

private theorem ticks (x : Row) (a : Int) (n t : Nat) :
    stepsRow t (strip x a (n + 2*t)) = strip (jump t t x) a n := by
  unfold jump
  rw [strip_shift]
  induction t generalizing x a with
  | zero => simp [stepsRow, evol]
  | succ t ih =>
    rw [show n + 2*(t+1) = (n + 2*t) + 2 by omega, stepsRow, one_tick, ih]
    rw [show a + 1 + (t : Int) = a + ↑(t + 1 : Nat) by omega]
    have e : evol (evol x 1) t = evol x (t+1) := by
      funext i
      rw [evo_add, Nat.add_comm]
    rw [e]

private theorem slot_read (x : Row) (a : Int) (n t : Nat) (E : List Bool) (he : 2*t ≤ E.length) :
    G t E (strip x a n).reverse =
      (strip (jump t t (replaceTail x (a + n) E)) a n).reverse := by
  let z := replaceTail x (a + n) E
  have pref : strip z a n = strip x a n := by
    apply strip_eq
    intro i _ hi
    exact ite_eq_left hi
  have tr := ticks z a n t
  rw [strip_add, pref, read_tail x _ E _ he, stepsRow_eq_G _ _ _ (by simp [Nat.min_eq_left he])] at tr
  have gl := G_local t (strip x a n).reverse (E.take (2*t)) (E.drop (2*t)) []
    (by simp [Nat.min_eq_left he])
  rw [List.take_append_drop, List.append_nil] at gl
  rw [gl, ← show (G t (E.take (2*t)) (strip x a n).reverse).reverse =
      strip (jump t t (replaceTail x (a+n) E)) a n from tr, List.reverse_reverse]

private theorem right_fixed (b : Int) (h : ∀ i, b ≤ i → x i = y i) (t : Nat) :
    ∀ i, b ≤ i → jump t t x i = jump t t y i := by
  induction t with
  | zero =>
    intro i hi
    simpa [jump, evol] using h i hi
  | succ t ih =>
    intro i hi
    have e (z : Row) : jump (t+1) (↑(t+1 : Nat)) z i =
        Rule30Jen.rule (jump t t z i) (jump t t z (i+1)) (jump t t z (i+2)) := by
      unfold jump
      rw [evol]
      congr 2 <;> omega
    rw [e, e, ih i hi, ih (i+1) (by omega), ih (i+2) (by omega)]

/-- A represented pair agrees from site `b` on. No window can see both a difference and
a change at or beyond site `b + w`. -/
private theorem graft (b : Int) (h : Same s w P x y) (r : ∀ i, b ≤ i → x i = y i)
    (E : List Bool) :
    Same s w P (replaceTail x (b+w) E) (replaceTail y (b+w) E) := by
  intro k
  by_cases hk : k * (s : Int) < b
  · have f (z : Row) : strip (replaceTail z (b+w) E) (k*s) w = strip z (k*s) w :=
      strip_eq _ _ fun i _ hi => ite_eq_left (by omega)
    rw [f, f]
    exact h k
  · apply congrArg P
    apply strip_eq
    intro i hi _
    unfold replaceTail
    rw [r i (by omega)]

/-! ### Experiments on reversed rows -/

private def run (t : Nat) : List (List Bool) → List Bool → List Bool
  | [], u => u
  | E :: Es, u => run t Es (G t E u)

/-- All sequences of fresh environments give the same final reading. -/
private def Tests (t w : Nat) (P : List Bool → β) (u v : List Bool) : Prop :=
  ∀ Es, AdmF t Es →
    P ((run t Es u).reverse.take w) = P ((run t Es v).reverse.take w)

private theorem invariant (m n w : Nat) (P : List Bool → β) :
    SlotInv m n (Tests (m+1) w P) where
  refl _ _ := fun _ _ => rfl
  symm _ _ h := fun Es he => (h Es he).symm
  trans _ _ _ h g := fun Es he => (h Es he).trans (g Es he)
  slot E he _ _ _ _ h := fun Es hs => h (E :: Es) ⟨he, hs⟩

private theorem passes (e : Exact s w t t P) (k : Int) (m : Nat)
    (h : Same s w P x y) (r : ∀ i, k * (s : Int) + m ≤ i → x i = y i) :
    Tests t w P (strip x (k*s) (m+w)).reverse (strip y (k*s) (m+w)).reverse := by
  intro Es
  induction Es generalizing x y with
  | nil =>
    intro _
    have f (z : Row) : (strip z (k*s) (m+w)).take w = strip z (k*s) w := by
      rw [Nat.add_comm, strip_add]
      exact List.take_left' (length_strip _ _ _)
    simp only [run, List.reverse_reverse, f]
    exact h k
  | cons E Es ih =>
    intro he
    obtain ⟨hl, hr⟩ := he
    rw [run, run, slot_read _ _ _ _ _ hl, slot_read _ _ _ _ _ hl]
    rw [Int.natCast_add, ← Int.add_assoc]
    apply ih (e _ _ (graft _ h r E)) _ hr
    apply right_fixed
    intro i hi
    unfold replaceTail
    rw [r i hi]


/-! ### A last difference would make the table constant -/

private theorem grid_left (hs : 0 < s) (b : Int) : ∃ k : Int, k * (s : Int) ≤ b :=
  ⟨b / (s : Int), Int.ediv_mul_le b (by omega)⟩

private theorem grid_right (hs : 0 < s) (b : Int) : ∃ k : Int, b ≤ k * (s : Int) := by
  obtain ⟨k, hk⟩ := grid_left hs (-b)
  exact ⟨-k, by rw [Int.neg_mul]; omega⟩

private theorem last_bit (hs : 0 < s) (ht : 0 < t) (e : Exact s w t d P)
    (nc : Nonconstant w P) (h : Same s w P x y) (j : Int) (r : ∀ i, j < i → x i = y i) :
    x j = y j := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨k, hk⟩ := grid_left hs (j - w)
  let a := k * (s : Int)
  let m := (j - a).toNat
  have hj : a + m = j := by unfold m a; omega
  have hw : w ≤ m := by unfold m a; omega
  let pre := (strip x (j+1) w).reverse
  let u := (strip x a m).reverse
  let v := (strip y a m).reverse
  have hu : u.length = m := by simp [u, length_strip]
  have hv : v.length = m := by simp [v, length_strip]
  have hp : pre.length = w := by simp [pre, length_strip]
  have q := passes (align e) k (m+1) h (by intro i hi; apply r; change a + ↑(m+1 : Nat) ≤ i at hi; omega)
  have split (z : Row) (rz : ∀ i, j < i → z i = x i) :
      (strip z (k*s) (m+1+w)).reverse = pre ++ z j :: (strip z a m).reverse := by
    have hz : strip z (j+1) w = strip x (j+1) w := strip_eq _ _ fun i hi _ => rz i (by omega)
    change (strip z a (m+1+w)).reverse = _
    rw [strip_add, show a + ↑(m+1 : Nat) = j+1 by omega, hz, strip_add z a, hj,
      List.reverse_append, List.reverse_append]
    rfl
  rw [split x (fun _ _ => rfl), split y (fun i hi => (r i hi).symm)] at q
  obtain ⟨l, hl⟩ : ∃ l, s*t = l+1 := ⟨s*t-1, by have := Nat.mul_pos hs ht; omega⟩
  rw [hl] at q
  have free := below (invariant l (m+1+w) w P) pre (x j) (y j) u v diff
    (by omega) (by omega) q
  have const (z : List Bool) (hz : z.length = w) :
      P ((pre ++ x j :: u).reverse.take w) = P z := by
    let pad := List.replicate (m+1-w) false
    have f := free (pad ++ z.reverse) (by
      simp only [pad, List.length_append, List.length_replicate, List.length_reverse]
      omega) [] trivial
    simp only [run, List.reverse_append, List.reverse_reverse, List.append_assoc] at f
    rw [List.take_left' hz] at f
    simpa only [List.reverse_append] using f
  obtain ⟨p, q', h₁, h₂, ne⟩ := nc
  exact ne ((const p h₁).symm.trans (const q' h₂))

/-- **Left-closing.** Every nonconstant exact observation separates any distinct rows
that agree from some site on. No finiteness assumption on the output type is needed. -/
theorem left_closing (hs : 0 < s) (ht : 0 < t) (e : Exact s w t d P)
    (nc : Nonconstant w P) (h : Same s w P x y) (b : Int) (r : ∀ i, b ≤ i → x i = y i) :
    x = y := by
  have back (n : Nat) : ∀ i, b - n ≤ i → x i = y i := by
    induction n with
    | zero => simpa using r
    | succ n ih =>
      intro i hi
      exact last_bit hs ht e nc h i fun j hj => ih j (by omega)
  exact funext fun i => back (b-i).toNat i (by omega)

/-! ### The price of overlap -/

/-- In one fiber the overlap at a grid cut determines every bit before that cut. -/
theorem overlap_decodes_past (hs : 0 < s) (ht : 0 < t) (e : Exact s w t d P)
    (nc : Nonconstant w P) (h : Same s w P x y) (k : Int)
    (same : strip x (k*s) (w-s) = strip y (k*s) (w-s)) :
    ∀ i, i < k * (s : Int) → x i = y i := by
  let b := k * (s : Int)
  let z : Row := fun i => if i < b then x i else y i
  have past : ∀ i, i < b + ↑(w-s : Nat) → z i = x i := by
    intro i hi
    by_cases hi' : i < b
    · exact ite_eq_left hi'
    have hx : (i-b).toNat < (strip x b (w-s)).length := by rw [length_strip]; omega
    have hy : (i-b).toNat < (strip y b (w-s)).length := by rw [length_strip]; omega
    have q : (strip x b (w-s))[(i-b).toNat] = (strip y b (w-s))[(i-b).toNat] :=
      List.getElem_of_eq same hx
    rw [get_strip, get_strip, show b + ↑(i-b).toNat = i by omega] at q
    exact (ite_eq_right hi').trans q.symm
  have future : ∀ i, b ≤ i → z i = y i := fun i hi => ite_eq_right (by omega)
  have hz : Same s w P z y := by
    intro l
    by_cases hl : l < k
    · have bound : l * (s : Int) ≤ b - s := by
        have := Int.mul_le_mul_of_nonneg_right (show l ≤ k - 1 by omega) (show (0 : Int) ≤ s by omega)
        rwa [Int.sub_mul, Int.one_mul] at this
      exact (congrArg P (strip_eq _ _ fun i _ hi => past i (by omega))).trans (h l)
    · have bound : b ≤ l * (s : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      exact congrArg P (strip_eq _ _ fun i hi _ => future i (by omega))
  have eq := left_closing hs ht e nc hz b future
  intro i hi
  exact (past i (by change i < b at hi; omega)).symm.trans (congrFun eq i)


private theorem common_bound (N : Nat) (p : Nat → Int → Prop)
    (h : ∀ n, ∃ b, ∀ c, b ≤ c → p n c) :
    ∃ b : Int, ∀ c, b ≤ c → ∀ n, n ≤ N → p n c := by
  induction N with
  | zero =>
    obtain ⟨b, hb⟩ := h 0
    exact ⟨b, fun c hc n hn => by rw [show n = 0 by omega]; exact hb c hc⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := h (N+1)
    refine ⟨max a b, ?_⟩
    intro c hc n hn
    by_cases le : n ≤ N
    · exact ha c (by omega) n le
    · rw [show n = N+1 by omega]
      exact hb c (by omega)

/-- **Uniform fiber bound.** Among `2^(w-s)+1` rows with identical readings two coincide.
The subtraction is in the naturals. The bound is one for nonoverlapping windows. -/
theorem fiber_bound (hs : 0 < s) (ht : 0 < t) (e : Exact s w t d P)
    (nc : Nonconstant w P) (X : Nat → Row)
    (same : ∀ i j, i < j → j ≤ 2^(w-s) → Same s w P (X i) (X j)) :
    ∃ i j, i < j ∧ j ≤ 2^(w-s) ∧ X i = X j := by
  let N := 2^(w-s)
  let p := fun (i j : Nat) (c : Int) => (∀ l, l < c → X i l = X j l) → X i = X j
  have ev (i j : Nat) : ∃ b : Int, ∀ c, b ≤ c → p i j c := by
    by_cases h : X i = X j
    · exact ⟨0, fun _ _ _ => h⟩
    obtain ⟨l, hl⟩ : ∃ l, X i l ≠ X j l := by
      apply Classical.byContradiction
      intro H
      exact h (funext fun l => Classical.byContradiction fun g => H ⟨l, g⟩)
    exact ⟨l+1, fun c hc H => absurd (H l (by omega)) hl⟩
  have rows (i : Nat) := common_bound N (p i) (ev i)
  obtain ⟨b, hb⟩ := common_bound N (fun i c => ∀ j, j ≤ N → p i j c) rows
  obtain ⟨k, hk⟩ := grid_right hs b
  obtain ⟨i, j, hij, hj, h⟩ := Rule30Jen.pigeonhole (w-s)
    (fun n => strip (X n) (k*s) (w-s)) (fun n => length_strip _ _ _)
  exact ⟨i, j, hij, hj, hb _ hk i (Nat.le_trans (Nat.le_of_lt hij) hj) j hj
    (overlap_decodes_past hs ht e nc (same i j hij hj) k h)⟩

/-! ### Finite observation words -/

/-- Place a word starting at position `b`, with white everywhere else. -/
def place (b : Nat) (u : List Bool) : Row := replaceTail (fun _ => false) b u

private theorem place_white (b : Nat) (u : List Bool) (i : Int)
    (h : i < b ∨ ↑b + (u.length : Int) ≤ i) : place b u i = false := by
  unfold place replaceTail
  split
  · rfl
  · rw [List.getElem?_eq_none (show u.length ≤ (i - ↑b).toNat by omega)]
    rfl

private theorem read_place (b : Nat) (u : List Bool) : strip (place b u) b u.length = u := by
  unfold place
  rw [read_tail _ _ _ _ (Nat.le_refl _), List.take_length]

/-- **No loss of spatial information rate.** In `n` observed symbols, one can transmit an
arbitrary word of length `L` whenever `L + (w - s) ≤ n*s`. Put it just past the initial overlap.
All readings outside the observed interval are independent of the word. -/
theorem payload_injective (hs : 0 < s) (ht : 0 < t) (e : Exact s w t d P)
    (nc : Nonconstant w P) (n : Nat) (u v : List Bool) (len : u.length = v.length)
    (fit : (w-s) + u.length ≤ n*s)
    (obs : ∀ k : Int, 0 ≤ k → k < n →
      P (strip (place (w-s) u) (k*s) w) = P (strip (place (w-s) v) (k*s) w)) :
    u = v := by
  let b := w-s
  have right : ∀ i : Int, ↑(n*s : Nat) ≤ i → place b u i = place b v i := by
    intro i hi
    unfold b
    rw [place_white _ _ _ (Or.inr (by omega)), place_white _ _ _ (Or.inr (by omega))]
  have all : Same s w P (place b u) (place b v) := by
    intro k
    by_cases hk : k < 0
    · have hk' := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show (0 : Int) ≤ s by omega)
      rw [Int.neg_mul, Int.one_mul] at hk'
      apply congrArg P
      apply strip_eq
      intro i _ hi
      have low : i < b := by unfold b; omega
      rw [place_white _ _ _ (Or.inl low), place_white _ _ _ (Or.inl low)]
    by_cases hn : k < n
    · exact obs k (by omega) hn
    · have hk' := Int.mul_le_mul_of_nonneg_right (show (n : Int) ≤ k by omega) (show (0 : Int) ≤ s by omega)
      exact congrArg P (strip_eq _ _ fun i hi _ => right i (by rw [Int.natCast_mul]; omega))
  have eq := left_closing hs ht e nc all _ right
  calc
    u = strip (place b u) b u.length := (read_place b u).symm
    _ = strip (place b v) b v.length := by rw [eq, len]
    _ = v := read_place b v

/-- **Disjoint blocks, arbitrary time and displacement.** The local table itself is injective.
In particular, taking fewer ticks per coarse step than the block width gives no compression. -/
theorem block_injective (hs : 0 < s) (ht : 0 < t) (e : Exact s s t d P)
    (nc : Nonconstant s P) (u v : List Bool) (hu : u.length = s) (hv : v.length = s)
    (h : P u = P v) : u = v := by
  apply payload_injective hs ht e nc 1 u v (hu.trans hv.symm) (by simp [hu])
  intro k hk hk'
  have f (z : List Bool) (hz : z.length = s) : strip (place (s-s) z) (k*s) s = z := by
    rw [show k = 0 by omega, Int.zero_mul, Nat.sub_self]
    simpa only [hz, Int.natCast_zero] using read_place 0 z
  rwa [f u hu, f v hv]


/-! ### Exact alphabet threshold -/

private def words (A : List β) : Nat → List (List β)
  | 0 => [[]]
  | n + 1 => A.flatMap fun a => (words A n).map (a :: ·)

private theorem word_count (A : List β) (n : Nat) : (words A n).length = A.length^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, Nat.pow_succ, Nat.mul_comm, ← ih]
    generalize words A n = W
    clear ih
    induction A with
    | nil => simp
    | cons a A h =>
      rw [List.flatMap_cons, List.length_append, List.length_map, h, List.length_cons, Nat.succ_mul,
        Nat.add_comm]

private theorem in_words (A B : List β) (h : ∀ a ∈ B, a ∈ A) : B ∈ words A B.length := by
  induction B with
  | nil => simp [words]
  | cons a B ih =>
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨a, h a (by simp), List.mem_map.mpr ⟨B, ih (fun b hb =>
      h b (by simp [hb])), rfl⟩⟩

private theorem binary_words (n : Nat) :
    (Rule30Jen.allLists n).Nodup ∧ ∀ z ∈ Rule30Jen.allLists n, z.length = n := by
  induction n with
  | zero => simp [Rule30Jen.allLists]
  | succ n ih =>
    rw [Rule30Jen.allLists, List.nodup_append]
    have no (a : Bool) := Rule30Jen.nodup_map_of_inj (a :: ·) ih.1
      (fun x _ y _ he => (List.cons.inj he).2)
    refine ⟨⟨no false, no true, ?_⟩, ?_⟩
    · intro u hu v hv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      simp
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz <;>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz <;> simp [ih.2 _ hu]

/-- A fixed multiplicative loss cannot compensate for a smaller exponential base. -/
private theorem bases (a b C : Nat) (ha : 0 < a) (h : ∀ n : Nat, b^n ≤ C * a^n) : b ≤ a := by
  apply Classical.byContradiction
  intro bad
  have grow (n : Nat) : (a+n) * a^n ≤ a * b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (a+(n+1)) * a^(n+1) = ((a+n)*a + a) * a^n := by
          rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm (a^n), ← Nat.mul_assoc, Nat.succ_mul]
        _ ≤ ((a+n)*a + (a+n)) * a^n := Nat.mul_le_mul_right _ (by omega)
        _ = (a+n) * a^n * (a+1) := by rw [← Nat.mul_succ, Nat.mul_assoc, Nat.mul_comm (a+1), Nat.mul_assoc]
        _ ≤ a * b^n * b := Nat.mul_le_mul ih (by omega)
        _ = a * b^(n+1) := by rw [Nat.pow_succ, Nat.mul_assoc]
  let n := a*C+1
  have le := Nat.le_trans (grow n) (Nat.mul_le_mul_left a (h n))
  rw [← Nat.mul_assoc] at le
  have := Nat.le_of_mul_le_mul_right le (Nat.pow_pos ha)
  unfold n at this
  omega

/-- **Sharp alphabet bound.** Every list covering the output alphabet has length at least
`2^s`. The identity table on disjoint `s`-bit blocks attains this. -/
theorem alphabet_bound (hs : 0 < s) (ht : 0 < t) (e : Exact s w t d P)
    (nc : Nonconstant w P) (A : List β) (cover : ∀ u : List Bool, u.length = w → P u ∈ A) :
    2^s ≤ A.length := by
  classical
  have pos := List.length_pos_of_mem (cover _ (length_strip (fun _ => false) 0 w))
  apply bases A.length (2^s) (2^(w-s)) pos
  intro n
  let L := n*s - (w-s)
  let output := fun u : List Bool => (List.range n).map fun (k : Nat) =>
    P (strip (place (w-s) u) ((k : Int)*s) w)
  have inject : ∀ u ∈ Rule30Jen.allLists L, ∀ v ∈ Rule30Jen.allLists L,
      output u = output v → u = v := by
    intro u hu v hv eq
    have h₁ := (binary_words L).2 u hu
    have h₂ := (binary_words L).2 v hv
    by_cases small : n*s < w-s
    · have zero : L = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [List.eq_nil_of_length_eq_zero (h₁.trans zero), List.eq_nil_of_length_eq_zero (h₂.trans zero)]
    apply payload_injective hs ht e nc n u v (h₁.trans h₂.symm) (by rw [h₁]; unfold L; omega)
    intro k hk hk'
    have z := List.map_inj_left.mp eq k.toNat (List.mem_range.mpr (by omega))
    rwa [Int.toNat_of_nonneg hk] at z
  have nd := Rule30Jen.nodup_map_of_inj output (binary_words L).1 inject
  have count : 2^L ≤ A.length^n := by
    have sub : ∀ z ∈ (Rule30Jen.allLists L).map output, z ∈ words A n := by
      intro z hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      have hn : (output u).length = n := by simp [output]
      rw [← hn]
      apply in_words
      intro a ha
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
      exact cover _ (length_strip _ _ _)
    simpa only [List.length_map, Rule30Jen.length_allLists, word_count] using
      Rule30Jen.length_le_of_subset nd sub
  rw [← Nat.pow_mul]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ count)
  rw [← Nat.pow_add, Nat.mul_comm s]
  exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)

end Ruliology.CellularAutomata.Rule30OverlappingFactors
