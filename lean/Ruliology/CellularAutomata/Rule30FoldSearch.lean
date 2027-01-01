module

public import Ruliology.CellularAutomata.Rule30FoldPairs

/-!
# A search for folds that cannot repeat together

The fold of column `i` at distance `d` is the XOR of the cells `i - d` and `i + d`. `Rule30FoldPairs` shows for some sets of distances up to 4 that
the folds do not all repeat. This module has the same argument for every list of distances, with a search that the kernel runs by itself.

Take two rows, each with its next row, that agree on the cells `-m, …, m` at two ticks and have the same data (the column, if it is given, and the
folds) in between. `check` goes back in time from all pairs of rows that agree one tick later. If it succeeds, such a pair was never in agreement
before, so the two rows agree at all ticks between (`between`). One lag agrees at infinitely many ticks, because there are finitely many strips, so
it agrees from some tick on. Then the columns `i` and `i + 1` repeat, against Jen's theorem (`not_all`). `two` is the case of a repeating column and
two folds, `triple` the case of three folds around any column.

**The search.** The strip has `L` more cells on the right. The earlier row follows from the later one from right to left, because the rule is an XOR
in its left cell; only the start at the right end is free. One more cell on the right also follows the rule, but it is not stored: two Booleans say
which colors it can have (`three`). This leaves few repeated pairs. For some lists of distances every chain back ends. For others there are loops of
pairs that never agree; then a list `H` names pairs that are checked one by one, and a chain may end there.

**In the kit already.** The argument (`between`, `often` and the pigeonhole step) is the one of `Rule30FoldPairs`, which also treats columns with
short white runs. There the possible pairs are stored as automata.

**Limits.** A failed search says nothing about the folds. For Rule 90 the statements are false.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FoldSearch
open Rule30Jen Rule30Realization
open Rule30FoldPairs (Step Edge mirror often)
open Rule30StripTrees (force force_eq)

/-! ### Rows as numbers -/

/-- The cells `0, …, n - 1` of a row as a number, cell `j` at the binary digit `j`. -/
def enc : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, g => enc n g ||| (g n).toNat <<< n

theorem enc_testBit (n : Nat) (g : Nat → Bool) (j : Nat) : (enc n g).testBit j = (decide (j < n) && g j) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have : ((g n).toNat).testBit (j - n) = (decide (j - n = 0) && g n) := by
      cases g n <;> cases h : j - n <;> simp [Nat.testBit_succ]
    rw [enc, Nat.testBit_or, ih, Nat.testBit_shiftLeft, this]
    rcases Nat.lt_trichotomy j n with h | h | h
    · simp [h, Nat.lt_succ_of_lt h, Nat.not_le.2 h]
    · subst h; simp
    · simp [Nat.not_lt.2 (Nat.le_of_lt h), show ¬ j < n + 1 by omega, show ¬ j - n = 0 by omega]

/-! ### The search

The strip has the cells `-m, …, m` around the column and `L` more cells on the right. The digit `s` is the cell `m + L - s`. One more cell on the
right, `m + L + 1`, also follows the rule, but only the set of its possible colors is kept, as two Booleans: white possible, black possible. -/

/-- The data of a search: `col` says whether the column itself is given, `D` lists the distances of the given folds. -/
structure Mode where
  col : Bool
  D : List Nat
  m : Nat
  L : Nat

/-- The difference `e` of two rows does not touch the given data. -/
def ok (M : Mode) (e : Nat) : Bool :=
  (!M.col || !e.testBit (M.L + M.m)) && M.D.all fun d => e.testBit (M.L + M.m - d) == e.testBit (M.L + M.m + d)

/-- The earlier row from the later row `u`, from right to left: `c` is the last cell found, `o` its OR with the cell right of it. -/
def back (T u : Nat) : Nat → Nat → Bool → Bool → Nat
  | 0, X, _, _ => X
  | k + 1, X, c, o =>
    bif xor (u.testBit (T - (k + 1))) o then back T u k (X ||| 1 <<< (T - k)) true true else back T u k X false c

/-- The three ways to start the earlier row, with the possible colors of the cell beyond. -/
def three (x₁ x₂ x₃ : Nat) (p q : Bool) (G : Nat → Bool → Bool → Bool) : Bool :=
  G x₁ true false && (G x₂ true p && (!q || G x₃ false true))

/-- One tick back for a pair of rows: every earlier pair with the same data is still unequal and satisfies `F`. -/
def step (M : Mode) (F : Nat → Bool → Bool → Nat → Bool → Bool → Bool) (u : Nat) (p q : Bool) (v : Nat) (r s : Bool) : Bool :=
  let T := 2 * M.m + M.L
  force (back T u T 0 false false) fun x₁ => force (back T u T 1 true true) fun x₂ => force (back T u T 0 false true) fun x₃ =>
  force (back T v T 0 false false) fun y₁ => force (back T v T 1 true true) fun y₂ => force (back T v T 0 false true) fun y₃ =>
    three x₁ x₂ x₃ p q fun x p' q' => three y₁ y₂ y₃ r s fun y r' s' =>
      force (x ^^^ y) fun e => !ok M e || (!Nat.beq (e >>> M.L) 0 && F x p' q' y r' s')

/-- A search tree of pairs that are checked one by one. -/
inductive Tree where
  | nil
  | node (l : Tree) (u : Nat) (p q : Bool) (v : Nat) (r s : Bool) (t : Tree)

def Tree.mem (u : Nat) (p q : Bool) (v : Nat) (r s : Bool) : Tree → Bool
  | nil => false
  | node l u' p' q' v' r' s' t =>
    bif Nat.beq u u' && Nat.beq v v' && p == p' && q == q' && r == r' && s == s' then true
    else bif Nat.blt u u' || (Nat.beq u u' && Nat.blt v v') then l.mem u p q v r s else t.mem u p q v r s

def Tree.all (F : Nat → Bool → Bool → Nat → Bool → Bool → Bool) : Tree → Bool
  | nil => true
  | node l u p q v r s t => F u p q v r s && (l.all F && t.all F)

theorem Tree.mem_all {F : Nat → Bool → Bool → Nat → Bool → Bool → Bool} {u v : Nat} {p q r s : Bool} :
    ∀ {H : Tree}, H.mem u p q v r s = true → H.all F = true → F u p q v r s = true
  | nil, h, _ => by cases h
  | node l u' p' q' v' r' s' t, h, a => by
    rw [all, Bool.and_eq_true, Bool.and_eq_true] at a
    rw [mem] at h
    cases c : Nat.beq u u' && Nat.beq v v' && p == p' && q == q' && r == r' && s == s' with
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at c
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := c
      exact a.1
    | false =>
      rw [c, Bool.cond_false] at h
      cases d : Nat.blt u u' || (Nat.beq u u' && Nat.blt v v') with
      | true => rw [d, Bool.cond_true] at h; exact mem_all h a.2.1
      | false => rw [d, Bool.cond_false] at h; exact mem_all h a.2.2

/-- No pair before this one is equal: each chain back ends within `n` ticks or meets a pair of the list `H`. -/
def search (M : Mode) (H : Tree) : Nat → Nat → Bool → Bool → Nat → Bool → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, u, p, q, v, r, s => H.mem u p q v r s || step M (search M H n) u p q v r s

/-- All pairs of rows that are equal one tick later, from right to left. Cut where the data already differ. -/
def top (M : Mode) (F : Nat → Nat → Bool) (T : Nat) : Nat → Nat → Nat → Bool → Bool → Bool → Bool → Bool
  | 0, X, Y, _, _, _, _ => !ok M (X ^^^ Y) || (Nat.beq ((X ^^^ Y) >>> M.L) 0 || F X Y)
  | k + 1, X, Y, c, o, c', o' =>
    (Nat.ble M.L (T - (k + 1)) && c == c' && o == o' && !ok M (X ^^^ Y)) ||
    ((M.col && Nat.beq (T - (k + 1)) (M.L + M.m) && c != c') ||
    ((M.D.any fun d => Nat.beq (T - (k + 1)) (M.L + M.m + d) && (X ^^^ Y).testBit (M.L + M.m - d) != (c != c')) ||
    (let go := fun b b' => force (bif xor b o then X ||| 1 <<< (T - k) else X) fun X' =>
        force (bif xor b' o' then Y ||| 1 <<< (T - k) else Y) fun Y' =>
        top M F T k X' Y' (xor b o) (xor b o || c) (xor b' o') (xor b' o' || c')
     go false false && (go true true && (Nat.ble M.L (T - (k + 1)) || (go false true && go true false))))))

/-- The whole check. -/
def check (M : Mode) (n : Nat) (H : Tree) : Bool :=
  let T := 2 * M.m + M.L
  H.all (step M (search M H n)) &&
  three 0 1 2 true true fun x p q => three 0 1 2 true true fun y r s =>
    top M (fun X Y => search M H n X p q Y r s) T T (bif Nat.beq x 1 then 1 else 0) (bif Nat.beq y 1 then 1 else 0)
      (Nat.beq x 1) (!Nat.beq x 0) (Nat.beq y 1) (!Nat.beq y 0)

/-- One of the nine starts of `check`. -/
def part (M : Mode) (n : Nat) (H : Tree) (x : Nat) (p q : Bool) (y : Nat) (r s : Bool) : Bool :=
  let T := 2 * M.m + M.L
  top M (fun X Y => search M H n X p q Y r s) T T (bif Nat.beq x 1 then 1 else 0) (bif Nat.beq y 1 then 1 else 0)
    (Nat.beq x 1) (!Nat.beq x 0) (Nat.beq y 1) (!Nat.beq y 0)

/-- The check in ten parts. -/
theorem check_of {M : Mode} {n : Nat} {H : Tree} (h : H.all (step M (search M H n)) = true)
    (h00 : part M n H 0 true false 0 true false = true) (h01 : part M n H 0 true false 1 true true = true)
    (h02 : part M n H 0 true false 2 false true = true) (h10 : part M n H 1 true true 0 true false = true)
    (h11 : part M n H 1 true true 1 true true = true) (h12 : part M n H 1 true true 2 false true = true)
    (h20 : part M n H 2 false true 0 true false = true) (h21 : part M n H 2 false true 1 true true = true)
    (h22 : part M n H 2 false true 2 false true = true) : check M n H = true := by
  simp only [part] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [check, three, h, h00, h01, h02, h10, h11, h12, h20, h21, h22, Bool.and_self, Bool.or_true]

/-! ### The search is sound

`r` and `r'` are a row and the next one, read from the right: place 0 is the cell whose color is not stored, place `s + 1` is the digit `s`. -/

/-- The stored part of a row. -/
def row (r : Nat → Bool) (s : Nat) : Bool := r (s + 1)

theorem enc_up (s : Nat) (r : Nat → Bool) :
    (bif r (s + 2) then enc (s + 1) (row r) ||| 1 <<< (s + 1) else enc (s + 1) (row r)) = enc (s + 1 + 1) (row r) := by
  rw [enc.eq_def (s + 1 + 1)]
  show _ = enc (s + 1) (row r) ||| (r (s + 2)).toNat <<< (s + 1)
  cases r (s + 2) <;> simp

theorem back_eq {T u : Nat} {r r' : Nat → Bool} (h : Step r r') (hu : u = enc (T + 1) (row r')) :
    ∀ k X c o, k ≤ T → X = enc (T - k + 1) (row r) → c = r (T - k + 1) → o = (r (T - k + 1) || r (T - k)) →
      back T u k X c o = enc (T + 1) (row r)
  | 0, X, _, _, _, hX, _, _ => hX
  | k + 1, X, c, o, hk, hX, hc, ho => by
    obtain ⟨s, hs⟩ : ∃ s, s = T - (k + 1) := ⟨_, rfl⟩
    have e : T - k = s + 1 := by omega
    rw [← hs] at hX hc ho
    have b : xor (u.testBit s) o = r (s + 2) := by
      rw [hu, enc_testBit, show decide (s < T + 1) = true from decide_eq_true (by omega), Bool.true_and, ho]
      exact Rule30FoldPairs.solve h s
    rw [back, ← hs, b, e]
    cases d : r (s + 2) with
    | true =>
      refine back_eq h hu k _ _ _ (by omega) ?_ (by rw [e]; exact d.symm) (by rw [e, d]; rfl)
      rw [e, hX, ← enc_up, d]; rfl
    | false =>
      refine back_eq h hu k _ _ _ (by omega) ?_ (by rw [e]; exact d.symm) (by rw [e, d, hc]; rfl)
      rw [e, hX, ← enc_up, d]; rfl

/-- The number `u` and the two Booleans describe the row `r`. -/
def Cov (T : Nat) (r : Nat → Bool) (u : Nat) (p q : Bool) : Prop :=
  u = enc (T + 1) (row r) ∧ (r 0 = false → p = true) ∧ (r 0 = true → q = true)

theorem three_back {T u : Nat} {p q : Bool} {r r' : Nat → Bool} (h : Step r r') (h' : Edge r r') (c : Cov T r' u p q)
    {G : Nat → Bool → Bool → Bool} (g : three (back T u T 0 false false) (back T u T 1 true true) (back T u T 0 false true) p q G = true) :
    ∃ x p' q', Cov T r x p' q' ∧ G x p' q' = true := by
  simp only [three, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at g
  have b := fun X c' o => back_eq h c.1 T X c' o (Nat.le_refl T)
  rw [Nat.sub_self] at b
  have one : enc (0 + 1) (row r) = (r 1).toNat := by simp [enc, row]
  cases h1 : r 1 with
  | true =>
    refine ⟨_, _, _, ⟨b 1 true true (by rw [one, h1]; rfl) h1.symm (by rw [h1]; rfl), fun _ => rfl, fun e => ?_⟩, g.2.1⟩
    exact c.2.1 (by rw [h' e, h1]; rfl)
  | false =>
    cases h0 : r 0 with
    | false =>
      exact ⟨_, _, _, ⟨b 0 false false (by rw [one, h1]; rfl) h1.symm (by rw [h1, h0]; rfl), fun _ => rfl,
        fun e => absurd (h0.symm.trans e) (by decide)⟩, g.1⟩
    | true =>
      refine ⟨_, false, true, ⟨b 0 false true (by rw [one, h1]; rfl) h1.symm (by rw [h1, h0]; rfl), fun e => absurd (h0.symm.trans e) (by decide),
        fun _ => rfl⟩, ?_⟩
      rcases g.2.2 with e | e
      · rw [c.2.2 (by rw [h' h0, h1]; rfl)] at e; cases e
      · exact e

/-- Two rows have the same data. Place `L + m + 1` is the column. -/
def Same (M : Mode) (r t : Nat → Bool) : Prop :=
  (M.col = true → r (M.L + M.m + 1) = t (M.L + M.m + 1)) ∧
    ∀ d ∈ M.D, xor (r (M.L + M.m + 1 + d)) (r (M.L + M.m + 1 - d)) = xor (t (M.L + M.m + 1 + d)) (t (M.L + M.m + 1 - d))

/-- Two rows agree on the cells `-m, …, m`. -/
def Core (M : Mode) (r t : Nat → Bool) : Prop := ∀ s, M.L ≤ s → s ≤ 2 * M.m + M.L → r (s + 1) = t (s + 1)

theorem bit {n s : Nat} (h : s < n) (r t : Nat → Bool) : (enc n (row r) ^^^ enc n (row t)).testBit s = xor (r (s + 1)) (t (s + 1)) := by
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, decide_eq_true h]; rfl

theorem bit_ge {n s : Nat} (h : n ≤ s) (r t : Nat → Bool) : (enc n (row r) ^^^ enc n (row t)).testBit s = false := by
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, decide_eq_false (Nat.not_lt.2 h)]; rfl

theorem ok_of_same {M : Mode} (hD : ∀ d ∈ M.D, d ≤ M.m) {r t : Nat → Bool} (h : Same M r t) :
    ok M (enc (2 * M.m + M.L + 1) (row r) ^^^ enc (2 * M.m + M.L + 1) (row t)) = true := by
  rw [ok, Bool.and_eq_true]
  constructor
  · cases c : M.col with
    | false => rfl
    | true => rw [bit (by omega), h.1 c, Bool.xor_self]; rfl
  · refine List.all_eq_true.2 fun d hd => ?_
    have a := h.2 d hd
    have b := hD d hd
    rw [bit (by omega), bit (by omega), show M.L + M.m - d + 1 = M.L + M.m + 1 - d by omega, show M.L + M.m + d + 1 = M.L + M.m + 1 + d by omega]
    revert a
    cases r (M.L + M.m + 1 + d) <;> cases r (M.L + M.m + 1 - d) <;> cases t (M.L + M.m + 1 + d) <;> cases t (M.L + M.m + 1 - d) <;> decide

theorem shift_of_core {M : Mode} {r t : Nat → Bool} (h : Core M r t) :
    (enc (2 * M.m + M.L + 1) (row r) ^^^ enc (2 * M.m + M.L + 1) (row t)) >>> M.L = 0 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_shiftRight, Nat.zero_testBit]
  by_cases c : M.L + j < 2 * M.m + M.L + 1
  · rw [bit c, h _ (by omega) (by omega), Bool.xor_self]
  · exact bit_ge (by omega) _ _

theorem core_of_shift {M : Mode} {r t : Nat → Bool}
    (h : (enc (2 * M.m + M.L + 1) (row r) ^^^ enc (2 * M.m + M.L + 1) (row t)) >>> M.L = 0) : Core M r t := by
  intro s h1 h2
  have := congrArg (fun n => n.testBit (s - M.L)) h
  simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
  rw [show M.L + (s - M.L) = s by omega, bit (by omega)] at this
  revert this; cases r (s + 1) <;> cases t (s + 1) <;> decide

theorem step_sound {M : Mode} (hD : ∀ d ∈ M.D, d ≤ M.m) {F : Nat → Bool → Bool → Nat → Bool → Bool → Bool} {u v : Nat} {p q a b : Bool}
    {r r' t t' : Nat → Bool} (h : Step r r') (h' : Edge r r') (k : Step t t') (k' : Edge t t') (e : Same M r t)
    (c : Cov (2 * M.m + M.L) r' u p q) (d : Cov (2 * M.m + M.L) t' v a b) (g : step M F u p q v a b = true) :
    ¬ Core M r t ∧ ∃ x p' q' y a' b', Cov (2 * M.m + M.L) r x p' q' ∧ Cov (2 * M.m + M.L) t y a' b' ∧ F x p' q' y a' b' = true := by
  simp only [step, force_eq] at g
  obtain ⟨x, p', q', hx, g⟩ := three_back h h' c g
  obtain ⟨y, a', b', hy, g⟩ := three_back k k' d g
  rw [hx.1, hy.1, ok_of_same hD e, Bool.not_true, Bool.false_or, Bool.and_eq_true, ← hx.1, ← hy.1] at g
  refine ⟨fun f => ?_, x, p', q', y, a', b', hx, hy, g.2⟩
  have := shift_of_core f
  rw [← hx.1, ← hy.1] at this
  rw [this] at g
  cases g.1

theorem rest {M : Mode} {r r' t t' : Nat → Bool} (h : Step r r') (k : Step t t') (e : Core M r' t') {s : Nat} (hs : M.L ≤ s)
    (h1 : r (s + 1) = t (s + 1)) (h2 : (r (s + 1) || r s) = (t (s + 1) || t s)) :
    ∀ j, s + j ≤ 2 * M.m + M.L → r (s + j + 1) = t (s + j + 1) ∧ (r (s + j + 1) || r (s + j)) = (t (s + j + 1) || t (s + j))
  | 0, _ => ⟨h1, h2⟩
  | j + 1, l => by
    have a := rest h k e hs h1 h2 j (by omega)
    have b : r (s + j + 2) = t (s + j + 2) := by
      rw [← Rule30FoldPairs.solve h, ← Rule30FoldPairs.solve k, a.2, e (s + j) (by omega) (by omega)]
    exact ⟨b, by rw [show s + (j + 1) + 1 = s + j + 2 by omega, show s + (j + 1) = s + j + 1 by omega, b, a.1]⟩

theorem top_sound {M : Mode} (hD : ∀ d ∈ M.D, d ≤ M.m) {F : Nat → Nat → Bool} {r r' t t' : Nat → Bool} (h : Step r r') (k : Step t t')
    (e : Core M r' t') (f : Same M r t) (n : ¬ Core M r t) {T : Nat} (hT : T = 2 * M.m + M.L) :
    ∀ j X Y c o c' o', j ≤ T → X = enc (T - j + 1) (row r) → Y = enc (T - j + 1) (row t) → c = r (T - j + 1) → o = (r (T - j + 1) || r (T - j)) →
      c' = t (T - j + 1) → o' = (t (T - j + 1) || t (T - j)) → top M F T j X Y c o c' o' = true → F (enc (T + 1) (row r)) (enc (T + 1) (row t)) = true
  | 0, X, Y, c, o, c', o', _, hX, hY, _, _, _, _, g => by
    rw [Nat.sub_zero] at hX hY
    rw [top, hX, hY, hT, ok_of_same hD f, Bool.not_true, Bool.false_or, Bool.or_eq_true] at g
    rcases g with g | g
    · exact absurd (core_of_shift (Nat.eq_of_beq_eq_true g)) n
    · rw [hT]; exact g
  | j + 1, X, Y, c, o, c', o', hj, hX, hY, hc, ho, hc', ho', g => by
    obtain ⟨s, hs⟩ : ∃ s, s = T - (j + 1) := ⟨_, rfl⟩
    have z : T - j = s + 1 := by omega
    rw [← hs] at hX hY hc ho hc' ho'
    rw [top, ← hs, z, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at g
    rcases g with g | g | g | g
    · simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, Bool.not_eq_true'] at g
      obtain ⟨⟨⟨hL, h1⟩, h2⟩, g⟩ := g
      have w := rest h k e hL (by rw [← hc, ← hc', h1]) (by rw [← ho, ← ho', h2])
      have : X ^^^ Y = enc (2 * M.m + M.L + 1) (row r) ^^^ enc (2 * M.m + M.L + 1) (row t) := by
        refine Nat.eq_of_testBit_eq fun i => ?_
        rw [hX, hY]
        by_cases c1 : i < s + 1
        · rw [bit c1, bit (by omega)]
        · rw [bit_ge (by omega)]
          by_cases c2 : i < 2 * M.m + M.L + 1
          · have := (w (i - s) (by omega)).1
            rw [show s + (i - s) + 1 = i + 1 by omega] at this
            rw [bit c2, this, Bool.xor_self]
          · rw [bit_ge (by omega)]
      rw [this, ok_of_same hD f] at g
      cases g
    · simp only [Bool.and_eq_true, Nat.beq_eq, bne_iff_ne, ne_eq] at g
      exact absurd (by rw [hc, hc', g.1.2]; exact f.1 g.1.1) g.2
    · obtain ⟨d, hd, g⟩ := List.any_eq_true.1 g
      simp only [Bool.and_eq_true, Nat.beq_eq, bne_iff_ne, ne_eq] at g
      refine absurd ?_ g.2
      have a := f.2 d hd
      have b := hD d hd
      rw [hX, hY, bit (by omega), hc, hc', g.1, show M.L + M.m - d + 1 = M.L + M.m + 1 - d by omega, show M.L + M.m + d + 1 = M.L + M.m + 1 + d by omega]
      revert a
      cases r (M.L + M.m + 1 + d) <;> cases r (M.L + M.m + 1 - d) <;> cases t (M.L + M.m + 1 + d) <;> cases t (M.L + M.m + 1 - d) <;> decide
    · have a : xor (r' (s + 1)) o = r (s + 2) := by rw [ho]; exact Rule30FoldPairs.solve h s
      have b : xor (t' (s + 1)) o' = t (s + 2) := by rw [ho']; exact Rule30FoldPairs.solve k s
      have up {r : Nat → Bool} {X : Nat} (hX : X = enc (s + 1) (row r)) :
          (bif r (s + 2) then X ||| 1 <<< (s + 1) else X) = enc (T - j + 1) (row r) := by
        rw [z, hX]; exact enc_up s r
      have fin : ∀ p q, p = r' (s + 1) → q = t' (s + 1) →
          force (bif xor p o then X ||| 1 <<< (s + 1) else X) (fun X' => force (bif xor q o' then Y ||| 1 <<< (s + 1) else Y) fun Y' =>
            top M F T j X' Y' (xor p o) (xor p o || c) (xor q o') (xor q o' || c')) = true → F (enc (T + 1) (row r)) (enc (T + 1) (row t)) = true := by
        rintro _ _ rfl rfl g
        rw [force_eq, force_eq, a, b] at g
        exact top_sound hD h k e f n hT j _ _ _ _ _ _ (by omega) (up hX) (up hY) (by rw [z]) (by rw [z, hc]) (by rw [z]) (by rw [z, hc']) g
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at g
      cases c1 : r' (s + 1) <;> cases c2 : t' (s + 1)
      · exact fin _ _ c1.symm c2.symm g.1
      · rcases g.2.2 with l | g
        · rw [e s l (by omega), c2] at c1; cases c1
        · exact fin _ _ c1.symm c2.symm g.1
      · rcases g.2.2 with l | g
        · rw [e s l (by omega), c2] at c1; cases c1
        · exact fin _ _ c1.symm c2.symm g.2
      · exact fin _ _ c1.symm c2.symm g.2.1

/-- A pair that the search accepts. -/
def Seen (M : Mode) (H : Tree) (r t : Nat → Bool) : Prop :=
  ∃ n u p q v a b, Cov (2 * M.m + M.L) r u p q ∧ Cov (2 * M.m + M.L) t v a b ∧ search M H n u p q v a b = true

theorem seen_back {M : Mode} (hD : ∀ d ∈ M.D, d ≤ M.m) {N : Nat} {H : Tree} (hH : H.all (step M (search M H N)) = true) {r r' t t' : Nat → Bool}
    (h : Step r r') (h' : Edge r r') (k : Step t t') (k' : Edge t t') (e : Same M r t) (c : Seen M H r' t') : ¬ Core M r t ∧ Seen M H r t := by
  obtain ⟨n, u, p, q, v, a, b, c, d, g⟩ := c
  have : ∃ n, step M (search M H n) u p q v a b = true := by
    cases n with
    | zero => cases g
    | succ n =>
      rw [search, Bool.or_eq_true] at g
      exact g.elim (fun g => ⟨N, Tree.mem_all g hH⟩) fun g => ⟨n, g⟩
  obtain ⟨n, g⟩ := this
  obtain ⟨y, x, p, q, v, a, b, z⟩ := step_sound hD h h' k k' e c d g
  exact ⟨y, n, x, p, q, v, a, b, z⟩

theorem three_start {G : Nat → Bool → Bool → Bool} (g : three 0 1 2 true true G = true) (r : Nat → Bool) :
    ∃ x p q, G x p q = true ∧ (r 0 = false → p = true) ∧ (r 0 = true → q = true) ∧ Nat.beq x 1 = r 1 ∧ (!Nat.beq x 0) = (r 1 || r 0) := by
  simp only [three, Bool.and_eq_true, Bool.not_true, Bool.false_or] at g
  cases h1 : r 1 <;> cases h0 : r 0
  · exact ⟨_, _, _, g.1, by simp, by simp, rfl, rfl⟩
  · exact ⟨_, _, _, g.2.2, by simp, by simp, rfl, rfl⟩
  · exact ⟨_, _, _, g.2.1, by simp, by simp, rfl, rfl⟩
  · exact ⟨_, _, _, g.2.1, by simp, by simp, rfl, rfl⟩

theorem seen_top {M : Mode} (hD : ∀ d ∈ M.D, d ≤ M.m) {N : Nat} {H : Tree} (hH : check M N H = true) {r r' t t' : Nat → Bool}
    (h : Step r r') (k : Step t t') (e : Same M r t) (c : Core M r' t') (n : ¬ Core M r t) : Seen M H r t := by
  rw [check, Bool.and_eq_true] at hH
  obtain ⟨x, p, q, g, hp, hq, h1, h2⟩ := three_start hH.2 r
  obtain ⟨y, a, b, g, ha, hb, k1, k2⟩ := three_start g t
  rw [h1, h2, k1, k2] at g
  have one (r : Nat → Bool) : (bif r 1 then 1 else 0) = enc (0 + 1) (row r) := by
    simp only [enc, row]; cases r 1 <;> rfl
  have := top_sound hD h k c e n rfl (2 * M.m + M.L) _ _ _ _ _ _ (Nat.le_refl _) (by rw [Nat.sub_self]; exact one r) (by rw [Nat.sub_self]; exact one t)
    (by rw [Nat.sub_self]) (by rw [Nat.sub_self]) (by rw [Nat.sub_self]) (by rw [Nat.sub_self]) g
  exact ⟨N, _, p, q, _, a, b, ⟨rfl, hp, hq⟩, ⟨rfl, ha, hb⟩, this⟩

/-- Two histories with the same data that agree at the ticks `a` and `b` agree between them. -/
theorem between {M : Mode} (hD : ∀ d ∈ M.D, d ≤ M.m) {N : Nat} {H : Tree} (hH : check M N H = true) {f g : Nat → Nat → Bool}
    (hf : ∀ t, Step (f t) (f (t + 1)) ∧ Edge (f t) (f (t + 1))) (hg : ∀ t, Step (g t) (g (t + 1)) ∧ Edge (g t) (g (t + 1))) {a b : Nat}
    (e : ∀ t, a ≤ t → Same M (f t) (g t)) (ha : Core M (f a) (g a)) (hb : Core M (f b) (g b)) : ∀ t, a ≤ t → t ≤ b → Core M (f t) (g t) := by
  have hA : H.all (step M (search M H N)) = true := by rw [check, Bool.and_eq_true] at hH; exact hH.1
  have down : ∀ i t, a + i = t → ¬ Core M (f t) (g t) → Seen M H (f t) (g t) → False := by
    intro i
    induction i with
    | zero => rintro t rfl n _; exact n ha
    | succ i ih =>
      rintro t rfl _ c
      have := seen_back hD hA (hf (a + i)).1 (hf (a + i)).2 (hg (a + i)).1 (hg (a + i)).2 (e (a + i) (by omega)) c
      exact ih (a + i) rfl this.1 this.2
  have up : ∀ j t, a ≤ t → t + j = b → Core M (f t) (g t) := by
    intro j
    induction j with
    | zero => rintro t _ rfl; exact hb
    | succ j ih =>
      intro t ht hj
      refine Classical.byContradiction fun n => ?_
      exact down (t - a) t (by omega) n (seen_top hD hH (hf t).1 (hg t).1 (e t ht) (ih (t + 1) (by omega) (by omega)) n)
  exact fun t h1 h2 => up (b - t) t h1 (by omega)

/-! ### The theorem -/

/-- **A search proves a theorem.** If the search succeeds, then the column `i`, if it is part of the data, and the folds at the distances in `D`
do not all have a common period, in a row with a leftmost black cell. -/
theorem not_all {M : Mode} {N : Nat} {H : Tree} (hH : check M N H = true) (hm : 1 ≤ M.m) (hD : ∀ d ∈ M.D, d ≤ M.m)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) {R P : Nat} (hP : 0 < P)
    (hc : M.col = true → ∀ t, R ≤ t → evol x (t + P) i = evol x t i)
    (hF : ∀ d ∈ M.D, ∀ t, R ≤ t → mirror x i d (t + P) = mirror x i d t) : False := by
  let f : Nat → Nat → Bool := fun t n => evol x t (i + (M.L + M.m + 1 : Nat) - n)
  have hf : ∀ t, Step (f t) (f (t + 1)) ∧ Edge (f t) (f (t + 1)) := by
    intro t
    constructor
    · intro n
      show rule (evol x t (i + (M.L + M.m + 1 : Nat) - ((n + 1 : Nat) : Int) - 1)) (evol x t (i + (M.L + M.m + 1 : Nat) - ((n + 1 : Nat) : Int)))
        (evol x t (i + (M.L + M.m + 1 : Nat) - ((n + 1 : Nat) : Int) + 1)) = _
      rw [show i + (M.L + M.m + 1 : Nat) - ((n + 1 : Nat) : Int) - 1 = i + (M.L + M.m + 1 : Nat) - ((n + 2 : Nat) : Int) by omega,
        show i + (M.L + M.m + 1 : Nat) - ((n + 1 : Nat) : Int) + 1 = i + (M.L + M.m + 1 : Nat) - (n : Int) by omega]
    · intro e
      show rule (evol x t (i + (M.L + M.m + 1 : Nat) - ((0 : Nat) : Int) - 1)) (evol x t (i + (M.L + M.m + 1 : Nat) - ((0 : Nat) : Int))) _ = _
      have e : evol x t (i + (M.L + M.m + 1 : Nat) - ((0 : Nat) : Int)) = true := e
      rw [e, show i + (M.L + M.m + 1 : Nat) - ((0 : Nat) : Int) - 1 = i + (M.L + M.m + 1 : Nat) - ((1 : Nat) : Int) by omega]
      show xor (f t 1) (true || _) = !f t 1
      simp
  have fc : ∀ t, f t (M.L + M.m + 1) = evol x t i := fun t => by
    show evol x t _ = _
    congr 1; omega
  have fd : ∀ t, ∀ d ∈ M.D, xor (f t (M.L + M.m + 1 + d)) (f t (M.L + M.m + 1 - d)) = mirror x i d t := by
    intro t d hd
    have := hD d hd
    show xor (evol x t _) (evol x t _) = _
    rw [mirror, show i + (M.L + M.m + 1 : Nat) - ((M.L + M.m + 1 + d : Nat) : Int) = i - d by omega,
      show i + (M.L + M.m + 1 : Nat) - ((M.L + M.m + 1 - d : Nat) : Int) = i + d by omega]
  have good : ∀ l t, R ≤ t → Same M (f t) (f (t + l * P)) := by
    intro l t ht
    refine ⟨fun e => ?_, fun d hd => ?_⟩
    · rw [fc, fc]; exact (periodic_mul (f := fun t => evol x t i) (hc e) l t ht).symm
    · rw [fd t d hd, fd _ d hd]; exact (periodic_mul (f := mirror x i d) (hF d hd) l t ht).symm
  let w := 2 * M.m + M.L + 1
  obtain ⟨l, hl⟩ := often (Q := fun l t => R ≤ t ∧ 0 < l ∧ Core M (f t) (f (t + l * P))) (2 ^ w + 1) fun N => by
    obtain ⟨a, b, hab, hb, e⟩ := pigeonhole w (fun n => (List.range w).map fun j => f (max N R + n * P) (j + 1)) fun _ => by simp
    refine ⟨max N R + a * P, b - a, by omega, by omega, by omega, by omega, fun s _ h2 => ?_⟩
    rw [show max N R + a * P + (b - a) * P = max N R + b * P by rw [Nat.add_assoc, ← Nat.add_mul]; congr 2; omega]
    have := congrArg (fun l => l.getD s false) e
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show s < w by omega), Option.map_some, Option.getD_some] using this
  obtain ⟨t₀, -, h₀, pos, e₀⟩ := hl 0
  have all : ∀ t, t₀ ≤ t → Core M (f t) (f (t + l * P)) := by
    intro t ht
    obtain ⟨u, hu, _, _, e⟩ := hl t
    exact between hD hH (f := f) (g := fun t => f (t + l * P)) hf
      (fun t => by rw [show t + 1 + l * P = t + l * P + 1 by omega]; exact hf _) (fun t ht => good l t (by omega)) e₀ e t ht hu
  have hL : 0 < l * P := Nat.mul_pos pos hP
  refine Rule30FiniteConfigs.not_adjacent hlo hzero i ⟨t₀, l * P, hL, fun t ht => ?_⟩ ⟨t₀, l * P, hL, fun t ht => ?_⟩
  · have := all t ht (M.L + M.m) (by omega) (by omega)
    rw [fc, fc] at this
    exact this.symm
  · have := all t ht (M.L + M.m - 1) (by omega) (by omega)
    have f5 : ∀ t, f t (M.L + M.m - 1 + 1) = evol x t (i + 1) := fun t => by
      show evol x t _ = _
      congr 1; omega
    rw [f5, f5] at this
    exact this.symm

/-- **Two folds.** If the search for the column and the distances `a ≤ m` succeeds, the folds at `a` and `m` beside an eventually periodic column
are not both eventually periodic. -/
theorem two {a m L N : Nat} {H : Tree} (hH : check ⟨true, [a, m], m, L⟩ N H = true) (h1 : 1 ≤ m) (h2 : a ≤ m)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) :
    ¬ (EventuallyPeriodic (mirror x i a) ∧ EventuallyPeriodic (mirror x i m)) := by
  rintro ⟨g, g'⟩
  obtain ⟨R, P, hP, a', b', c'⟩ := Rule30FoldPairs.common_three hc g g'
  refine not_all hH h1 (by simpa using h2) hlo hzero i (R := R) hP (fun _ => a') fun d hd => ?_
  have : d = a ∨ d = m := by simpa using hd
  rcases this with rfl | rfl
  · exact b'
  · exact c'

/-- **Three folds, every column.** If the search for the distances `a, b ≤ m` without the column succeeds, the folds at `a`, `b`, `m` are not all
eventually periodic. -/
theorem triple {a b m L N : Nat} {H : Tree} (hH : check ⟨false, [a, b, m], m, L⟩ N H = true) (h1 : 1 ≤ m) (h2 : a ≤ m ∧ b ≤ m)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) :
    ¬ (EventuallyPeriodic (mirror x i a) ∧ EventuallyPeriodic (mirror x i b) ∧ EventuallyPeriodic (mirror x i m)) := by
  rintro ⟨g, g', g''⟩
  obtain ⟨R, P, hP, a', b', c'⟩ := Rule30FoldPairs.common_three g g' g''
  refine not_all hH h1 (by simpa using h2) hlo hzero i (R := R) hP (fun h => by cases h) fun d hd => ?_
  have : d = a ∨ d = b ∨ d = m := by simpa using hd
  rcases this with rfl | rfl | rfl
  · exact a'
  · exact b'
  · exact c'

end Ruliology.CellularAutomata.Rule30FoldSearch
