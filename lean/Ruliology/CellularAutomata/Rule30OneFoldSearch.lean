module

public import Ruliology.CellularAutomata.Rule30FoldPairs
public import Ruliology.CellularAutomata.Rule30EtherCutEdge
public import Ruliology.CellularAutomata.Rule30FarFolds

/-!
# A search for one fold beside a repeating column

Let a column of a row with a leftmost black cell repeat a word `w` of length `P` from some tick on. The fold at distance `b` is the XOR of the cells `b` places
to its left and to its right. `not_periodic`: **if a finite search for `w` and `b` succeeds (`Cert`), this fold is not eventually periodic.**

**Proof.** Suppose it is, and take late ticks `u < v` at the same place of both periods with the same cells `1, …, b` right of the column. Only the right half is
needed: the column and the cells `1, …, b` give the cells to the left (`west_testBit`, `fold_eq`). Suppose the two rows first differ one tick later. Then cell `b`
was white and cell `b + 1` differs, and since the folds agree, the cells `-b` differ as well. So a white diagonal goes from cell `b` inward to a white tick of the
column (`white`, by `Rule30FarFolds.west_agree`).

* If beside `w` no white diagonal of a length `d ≤ b` ends at a white tick (`none`), this is impossible.
* Otherwise `check` lists the rows at the start of such a diagonal, adds `K` more cells on the right, and drops those that have no `m` rows before them. From each
  pair that is left it follows all pairs of next rows with equal folds. They must lie in a given table, which must be closed under this step, and no pair in it
  may agree on the cells `1, …, b`. Then the two rows never agree again (`apart`).

By the pigeonhole principle there is a fixed distance in time at which the rows agree again and again. So they agree from some tick on, two neighboring columns repeat,
and this is impossible by `Rule30FiniteConfigs.not_adjacent`.

**Limits.** The search can fail for a word and a distance although the fold does not repeat. This gives no new exclusion of center words.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OneFoldSearch
open Rule30WhiteDiagonalSearch (force force_eq ite0 ite0_dec)
open Rule30WhiteInflow (fill)

/-! ### The search. Bit `i` of a row of `n` cells is the cell `n - i` right of the column. -/

/-- Letter of the word `w` of length `P` at the place `q`. -/
def letter (P w q : Nat) : Nat := Nat.land (Nat.shiftRight w (Nat.mod q P)) 1
/-- The place before `q`. -/
def prev (P q : Nat) : Nat := Nat.mod (Nat.add q (Nat.pred P)) P
/-- One row back, from the cells `n` (`z`) and `n + 1` (`a`): goes on with the cells left of them if the letter of the column fits. -/
def pull (P w n x q z a : Nat) (go : Nat → Bool) : Bool :=
  force (fill (Nat.succ (Nat.div n 6)) (Nat.add (Nat.mul 4 x) (Nat.add (Nat.mul 2 z) a))) fun f =>
    ite0 (Nat.xor (Nat.land (Nat.shiftRight f (Nat.pred n)) 1) (letter P w q)) (go (Nat.mod f (Nat.pow 2 (Nat.pred n)))) true
/-- `true`: a row `x` of `n` cells at the place `q` has no `m` rows before it. -/
def old (P w n : Nat) : Nat → Nat → Nat → Bool := Nat.rec (fun _ _ => false) fun _ go q x =>
  force (prev P q) fun q => force x fun x =>
  and (pull P w n x q 0 0 fun f => go q (Nat.mul 2 f)) <| and (pull P w n x q 0 1 fun f => go q (Nat.mul 2 f)) <|
  and (pull P w n x q 1 0 fun f => go q (Nat.succ (Nat.mul 2 f))) (pull P w n x q 1 1 fun f => go q (Nat.succ (Nat.mul 2 f)))
/-- Cell 1 at the ticks `0, …, k - 1`, from `k` cells. -/
def first : Nat → Nat → Nat → Nat := Nat.rec (fun _ _ => 0) fun k rec W x =>
  force (Nat.add x (Nat.mul (Nat.land W 1) (Nat.pow 2 (Nat.succ k)))) fun y =>
    Nat.add (Nat.land (Nat.shiftRight x k) 1) (Nat.mul 2 (rec (Nat.shiftRight W 1)
      (Nat.mod (Nat.xor (Nat.shiftRight y 2) (Nat.lor (Nat.shiftRight y 1) y)) (Nat.pow 2 k))))
/-- The column `k` places further left, from a column `c` and its right neighbor `e`. -/
def west : Nat → Nat → Nat → Nat := Nat.rec (fun c _ => c) fun _ rec c e =>
  force (Nat.xor (Nat.shiftRight c 1) (Nat.lor c e)) fun l => force c fun c => rec l c
/-- The fold at distance `b` beside the column `W`, from the cells `1, …, b`. -/
def fold (b W x : Nat) : Nat := Nat.land (Nat.xor (west b W (first b W x)) x) 1
/-- The next row of `n` cells with the outer cell `o`. -/
def push (n c x o : Nat) : Nat :=
  Nat.xor (Nat.add (Nat.shiftRight x 1) (Nat.mul c (Nat.pow 2 (Nat.pred n)))) (Nat.lor x (Nat.add (Nat.mod (Nat.mul 2 x) (Nat.pow 2 n)) o))

inductive Tree where
  | leaf
  | node (l : Tree) (k : Nat) (r : Tree)
def Tree.mem (k : Nat) : Tree → Bool
  | leaf => false
  | node l a r => ite0 (Nat.sub k a) (ite0 (Nat.sub a k) true (l.mem k)) (r.mem k)
def Tree.all (p : Nat → Bool) : Tree → Bool
  | leaf => true
  | node l a r => and (p a) (and (l.all p) (r.all p))

/-- The setting: word `w` of length `P`, `W` its repetition, distance `b`, `K` more cells, table `T`. -/
structure Case where
  P : Nat
  w : Nat
  W : Nat
  b : Nat
  K : Nat
  T : Tree

def code (n P q x y : Nat) : Nat := Nat.add (Nat.mul (Nat.add (Nat.mul x (Nat.pow 2 n)) y) P) q
/-- Two rows at the place `q`: equal folds only if the pair is in the table and its cells `1, …, b` differ. -/
def pairOk (C : Case) (n q x fx y fy : Nat) : Bool :=
  ite0 (Nat.xor fx fy) (ite0 (Nat.xor (Nat.shiftRight x C.K) (Nat.shiftRight y C.K)) false (Tree.mem (code n C.P q x y) C.T)) true
def withFold (C : Case) (W x : Nat) (go : Nat → Nat → Bool) : Bool := force x fun x => force (fold C.b W (Nat.shiftRight x C.K)) (go x)
/-- All pairs of next rows. -/
def next (C : Case) (q x y : Nat) : Bool :=
  force (Nat.add C.b C.K) fun n => force (letter C.P C.w q) fun c => force (Nat.mod (Nat.succ q) C.P) fun q => force (Nat.shiftRight C.W q) fun W =>
  withFold C W (push n c x 0) fun x0 f0 => withFold C W (push n c x 1) fun x1 f1 =>
  withFold C W (push n c y 0) fun y0 g0 => withFold C W (push n c y 1) fun y1 g1 =>
  and (and (pairOk C n q x0 f0 y0 g0) (pairOk C n q x0 f0 y1 g1)) (and (pairOk C n q x1 f1 y0 g0) (pairOk C n q x1 f1 y1 g1))
def closed (C : Case) : Bool := force (Nat.add C.b C.K) fun n =>
  Tree.all (fun k => force (Nat.div k C.P) fun r => force (Nat.mod k C.P) fun q =>
    force (Nat.div r (Nat.pow 2 n)) fun x => force (Nat.mod r (Nat.pow 2 n)) fun y => next C q x y) C.T
def below (p : Nat → Bool) : Nat → Bool := Nat.rec true fun k r => and (p k) r
/-- The cells `1, …, b` in common, cell `b + 1` white in one row and black in the other, both with `m` rows before them. -/
def start (C : Case) (m q x : Nat) : Bool :=
  force (Nat.pow 2 (Nat.pred C.K)) fun h => force (Nat.mul x (Nat.mul 2 h)) fun x => force (Nat.add C.b C.K) fun n =>
  below (fun e => force (Nat.add x e) fun u => cond (old C.P C.w n m q u) true
    (below (fun e' => force (Nat.add x (Nat.add h e')) fun v => cond (old C.P C.w n m q v) true (next C q u v)) h)) h
/-- All rows `k + 1, …` back from a white tick at the end of a white diagonal. `x` has `k` cells and is at the place `q`. -/
def diag (P w : Nat) (fin : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool := Nat.rec (fun _ q x => fin q x) fun _ go k q x =>
  force (prev P q) fun q => force x fun x => force (Nat.succ k) fun k' =>
  and (pull P w k x q 0 0 fun f => go k' q (Nat.mul 4 f)) (pull P w k x q 1 0 fun f => go k' q (Nat.add 2 (Nat.mul 4 f)))
/-- From every white place of the word. -/
def from0 (P w : Nat) (fin : Nat → Nat → Bool) (b : Nat) : Bool :=
  below (fun q => ite0 (letter P w q) (force (prev P q) fun q => diag P w fin (Nat.pred b) 1 q 0) true) P
/-- `W` repeats the word at the first `P + b + 2` places. -/
def wide (C : Case) : Bool := below (fun s => ite0 (Nat.xor (Nat.land (Nat.shiftRight C.W s) 1) (letter C.P C.w s)) true false) (Nat.add (Nat.add C.P C.b) 2)
def check (C : Case) (m : Nat) : Bool := and (wide C) (and (closed C) (from0 C.P C.w (start C m) C.b))
def none (P w d : Nat) : Bool := from0 P w (fun _ _ => false) d

/-! ### Rows as numbers -/

open Rule30WhiteInflow (back fill_spec)

/-- The digit `k < n` of `x` is the cell `n - k` of `r`. -/
def Row (n x : Nat) (r : Nat → Bool) : Prop := ∀ k, x.testBit k = (decide (k < n) && r (n - k))

theorem bit_land (x n : Nat) : Nat.land (Nat.shiftRight x n) 1 = (x.testBit n).toNat := Rule30WhiteInflow.bit_land x n
theorem letter_eq (P w q : Nat) : letter P w q = (w.testBit (q % P)).toNat := bit_land w (q % P)
theorem xor_zero {a b : Bool} (h : a = b) : Nat.xor a.toNat b.toNat = 0 := by subst h; cases a <;> rfl
theorem xor_ne {a b : Bool} (h : a ≠ b) : Nat.xor a.toNat b.toNat = 1 := by revert h; cases a <;> cases b <;> decide

theorem below_get {p : Nat → Bool} : ∀ {n : Nat}, below p n = true → ∀ k, k < n → p k = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    have h : (p n && below p n) = true := h
    rw [Bool.and_eq_true] at h
    by_cases e : k = n
    · rw [e]; exact h.1
    · exact below_get h.2 k (by omega)

theorem Row.eq {n x y : Nat} {r : Nat → Bool} (h : Row n x r) (k : Row n y r) : x = y :=
  Nat.eq_of_testBit_eq fun j => by rw [h j, k j]
theorem Row.lt {n x : Nat} {r : Nat → Bool} (h : Row n x r) : x < 2 ^ n :=
  Nat.lt_pow_two_of_testBit x fun j hj => by rw [h j]; simp [Nat.not_lt.2 hj]
theorem exists_row (n : Nat) (r : Nat → Bool) : ∃ x, Row n x r :=
  ⟨Rule30EtherCutEdge.enc n fun k => r (n - k), fun k => by rw [Rule30EtherCutEdge.testBit_enc]⟩

/-- The first cells of a row. -/
theorem Row.shift {b K x : Nat} {r : Nat → Bool} (h : Row (b + K) x r) : Row b (x >>> K) r := fun k => by
  rw [Nat.testBit_shiftRight, h]
  by_cases e : k < b
  · simp [e, show K + k < b + K by omega, show b + K - (K + k) = b - k by omega]
  · simp [e, show ¬ K + k < b + K by omega]

/-- The digits `z` and then `f`. -/
theorem row_cons {r : Nat → Bool} {n f : Nat} (hn : 1 ≤ n) (hf : Row (n - 1) f r) : Row n ((r n).toNat + 2 * f) r := fun k => by
  cases k with
  | zero => cases e : r n <;> simp [show 0 < n by omega, Nat.testBit_zero, Nat.add_mod]
  | succ k =>
    rw [Nat.testBit_succ, show ((r n).toNat + 2 * f) / 2 = f by cases r n <;> simp <;> omega, hf k]
    simp only [show n - 1 - k = n - (k + 1) by omega, show (k < n - 1) = (k + 1 < n) by simp; omega]

theorem prev_mod {P q s : Nat} (hP : 0 < P) (e : q % P = (s + 1) % P) : prev P q % P = s % P := by
  show (q + (P - 1)) % P % P = _
  rw [Nat.mod_mod, Nat.add_mod, e, ← Nat.add_mod, show s + 1 + (P - 1) = s + P by omega, Nat.add_mod_right]

theorem old_succ (P w n m q x : Nat) : old P w n (m + 1) q x = force (prev P q) fun q => force x fun x =>
  and (pull P w n x q 0 0 fun f => old P w n m q (Nat.mul 2 f)) <| and (pull P w n x q 0 1 fun f => old P w n m q (Nat.mul 2 f)) <|
  and (pull P w n x q 1 0 fun f => old P w n m q (Nat.succ (Nat.mul 2 f))) (pull P w n x q 1 1 fun f => old P w n m q (Nat.succ (Nat.mul 2 f))) := rfl
theorem diag_succ (P w : Nat) (fin : Nat → Nat → Bool) (f k q x : Nat) : diag P w fin (f + 1) k q x =
  force (prev P q) fun q => force x fun x => force (Nat.succ k) fun k' =>
  and (pull P w k x q 0 0 fun v => diag P w fin f k' q (Nat.mul 4 v)) (pull P w k x q 1 0 fun v => diag P w fin f k' q (Nat.add 2 (Nat.mul 4 v))) := rfl

/-- A right half: the cells `j ≥ 1` at the ticks `t`, beside a column `j = 0`. -/
def Right (h : Nat → Nat → Bool) : Prop := ∀ t j, h (t + 1) (j + 1) = (h t j ^^ (h t (j + 1) || h t (j + 2)))

/-! ### One row back -/

section
variable {h : Nat → Nat → Bool} (hs : Right h)
include hs

theorem back_row {n x t : Nat} (hx : Row n x (h (t + 1))) : ∀ i, i ≤ n + 1 → back x (h t (n + 1)) (h t n) i = h t (n + 1 - i)
  | 0, _ => rfl
  | 1, _ => rfl
  | i + 2, hi => by
    have s := hs t (n - 1 - i)
    rw [show n - 1 - i + 1 = n - i by omega, show n - 1 - i + 2 = n + 1 - i by omega] at s
    rw [back, back_row hx (i + 1) (by omega), back_row hx i (by omega), hx i, show n + 1 - (i + 2) = n - 1 - i by omega,
      show n + 1 - (i + 1) = n - i by omega, s]
    simp [show i < n by omega]

theorem pull_sound {P w n x q t : Nat} (hn : 1 ≤ n) (hx : Row n x (h (t + 1))) (hq : h t 0 = w.testBit (q % P)) {go : Nat → Bool}
    (g : pull P w n x q (h t n).toNat (h t (n + 1)).toNat go = true) : ∃ f, Row (n - 1) f (h t) ∧ go f = true := by
  have bits : ∀ i, i < n → (fill (n / 6 + 1) (4 * x + (2 * (h t n).toNat + (h t (n + 1)).toNat))).testBit i = h t (n - 1 - i) := fun i hi => by
    rw [fill_spec _ _ _ _ _ (by omega), back_row hs hx _ (by omega), show n + 1 - (i + 2) = n - 1 - i by omega]
  simp only [pull, force_eq] at g
  have e : Nat.land (Nat.shiftRight (fill (Nat.succ (Nat.div n 6)) (Nat.add (Nat.mul 4 x) (Nat.add (Nat.mul 2 (h t n).toNat) (h t (n + 1)).toNat)))
      (Nat.pred n)) 1 = (h t 0).toNat := by
    rw [bit_land]; congr 1
    have := bits (n - 1) (by omega)
    rw [show n - 1 - (n - 1) = 0 by omega] at this
    exact this
  rw [e, letter_eq, xor_zero hq] at g
  refine ⟨_, fun k => ?_, g⟩
  show (fill (n / 6 + 1) (4 * x + (2 * (h t n).toNat + (h t (n + 1)).toNat)) % 2 ^ (n - 1)).testBit k = _
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < n - 1
  · rw [bits k (by omega)]
  · simp [hk]

variable {P w T σ : Nat} (hP : 0 < P) (hc : ∀ t, T ≤ t → h t 0 = w.testBit ((t + σ) % P))
include hP hc

theorem old_sound {n : Nat} (hn : 1 ≤ n) : ∀ m q x t, T ≤ t → q % P = (t + m + σ) % P → Row n x (h (t + m)) → old P w n m q x = true → False
  | 0, _, _, _, _, _, _, g => by exact Bool.noConfusion (show false = true from g)
  | m + 1, q, x, t, ht, hq, hx, g => by
    have hp : prev P q % P = (t + m + σ) % P := prev_mod hP (by rw [hq]; congr 1; omega)
    have col : h (t + m) 0 = w.testBit (prev P q % P) := by rw [hc _ (by omega), hp]
    have hx : Row n x (h (t + m + 1)) := hx
    have rest : ∀ f, Row (n - 1) f (h (t + m)) → old P w n m (prev P q) ((h (t + m) n).toNat + 2 * f) = true → False := fun f hf =>
      old_sound hn m _ _ t ht hp (row_cons hn hf)
    simp only [old_succ, force_eq, Bool.and_eq_true] at g
    obtain ⟨g1, g2, g3, g4⟩ := g
    have s := @pull_sound h hs P w n x (prev P q) (t + m) hn hx col
    cases z : h (t + m) n <;> cases a : h (t + m) (n + 1) <;> simp only [z, a, Bool.toNat_false, Bool.toNat_true] at s rest
    · obtain ⟨f, hf, k⟩ := s g1; exact rest f hf (by rw [Nat.zero_add]; exact k)
    · obtain ⟨f, hf, k⟩ := s g2; exact rest f hf (by rw [Nat.zero_add]; exact k)
    · obtain ⟨f, hf, k⟩ := s g3; exact rest f hf (by rw [Nat.add_comm]; exact k)
    · obtain ⟨f, hf, k⟩ := s g4; exact rest f hf (by rw [Nat.add_comm]; exact k)

/-- Back along a white diagonal. -/
theorem diag_sound {fin : Nat → Nat → Bool} : ∀ f k q x t, 1 ≤ k → T ≤ t → q % P = (t + f + σ) % P → Row k x (h (t + f)) →
    (∀ s, s < f → h (t + s) (k + f - s) = false) → diag P w fin f k q x = true → ∃ q' x', q' % P = (t + σ) % P ∧ Row (k + f) x' (h t) ∧ fin q' x' = true
  | 0, _, q, x, _, _, _, hq, hx, _, g => ⟨q, x, hq, hx, g⟩
  | f + 1, k, q, x, t, hk, ht, hq, hx, white, g => by
    have hp : prev P q % P = (t + f + σ) % P := prev_mod hP (by rw [hq]; congr 1; omega)
    have col : h (t + f) 0 = w.testBit (prev P q % P) := by rw [hc _ (by omega), hp]
    have hx : Row k x (h (t + f + 1)) := hx
    have a : h (t + f) (k + 1) = false := by
      have := white f (by omega)
      rwa [show k + (f + 1) - f = k + 1 by omega] at this
    have rest : ∀ v, Row (k - 1) v (h (t + f)) → diag P w fin f (k + 1) (prev P q) (2 * ((h (t + f) k).toNat + 2 * v)) = true →
        ∃ q' x', q' % P = (t + σ) % P ∧ Row (k + (f + 1)) x' (h t) ∧ fin q' x' = true := fun v hv g => by
      have r : Row (k + 1) (2 * ((h (t + f) k).toNat + 2 * v)) (h (t + f)) := by
        have := row_cons (n := k + 1) (by omega) (row_cons hk hv)
        rwa [a, Bool.toNat_false, Nat.zero_add] at this
      have := diag_sound f (k + 1) _ _ t (by omega) ht hp r (fun s hs => by
        have := white s (by omega)
        rwa [show k + (f + 1) - s = k + 1 + f - s by omega] at this) g
      rwa [show k + 1 + f = k + (f + 1) by omega] at this
    simp only [diag_succ, force_eq, Bool.and_eq_true] at g
    have s := @pull_sound h hs P w k x (prev P q) (t + f) hk hx col
    cases z : h (t + f) k <;> simp only [z, a, Bool.toNat_false, Bool.toNat_true] at s rest
    · obtain ⟨v, hv, e⟩ := s g.1; refine rest v hv ?_; rw [show 2 * (0 + 2 * v) = 4 * v by omega]; exact e
    · obtain ⟨v, hv, e⟩ := s g.2; refine rest v hv ?_; rw [show 2 * (1 + 2 * v) = 2 + 4 * v by omega]; exact e

/-- If a white diagonal of length `b` from cell `b` at tick `t` ends at a white tick of the column, the search meets the row of tick `t`. -/
theorem from0_sound {fin : Nat → Nat → Bool} {b t : Nat} (hb : 1 ≤ b) (ht : T ≤ t) (white : ∀ s, s ≤ b → h (t + s) (b - s) = false)
    (g : from0 P w fin b = true) : ∃ q' x', q' % P = (t + σ) % P ∧ Row b x' (h t) ∧ fin q' x' = true := by
  have lt : (t + b + σ) % P < P := Nat.mod_lt _ hP
  have := below_get g _ lt
  have l : letter P w ((t + b + σ) % P) = 0 := by
    rw [letter_eq, Nat.mod_mod, ← hc _ (by omega)]
    have := white b (Nat.le_refl b)
    rw [Nat.sub_self] at this; rw [this]; rfl
  simp only [l, force_eq] at this
  have r : Row 1 0 (h (t + (b - 1))) := fun k => by
    rw [Nat.zero_testBit]
    by_cases e : k = 0
    · subst e
      have := white (b - 1) (by omega)
      rw [show b - (b - 1) = 1 by omega] at this
      simp [this]
    · simp [show ¬ k < 1 by omega]
  have := diag_sound hs hP hc (b - 1) 1 _ 0 t (by omega) ht (prev_mod hP (by rw [Nat.mod_mod]; congr 1; omega)) r
    (fun s hs => by have := white s (by omega); rwa [show 1 + (b - 1) - s = b - s by omega]) this
  rwa [show 1 + (b - 1) = b by omega] at this
end

/-! ### The fold -/

theorem and_one (x : Nat) : Nat.land x 1 = (x.testBit 0).toNat := bit_land x 0

theorem first_succ (k W x : Nat) : first (k + 1) W x = Nat.land (Nat.shiftRight x k) 1 + 2 * first k (W >>> 1)
    ((((x + Nat.land W 1 * 2 ^ (k + 1)) >>> 2) ^^^ ((x + Nat.land W 1 * 2 ^ (k + 1)) >>> 1 ||| (x + Nat.land W 1 * 2 ^ (k + 1)))) % 2 ^ k) :=
  force_eq (Nat.add x (Nat.mul (Nat.land W 1) (Nat.pow 2 (Nat.succ k)))) fun y =>
    Nat.add (Nat.land (Nat.shiftRight x k) 1) (Nat.mul 2 (first k (Nat.shiftRight W 1)
      (Nat.mod (Nat.xor (Nat.shiftRight y 2) (Nat.lor (Nat.shiftRight y 1) y)) (Nat.pow 2 k))))

theorem first_testBit {h : Nat → Nat → Bool} (hs : Right h) : ∀ k W x t, (∀ s, s < k → W.testBit s = h (t + s) 0) → Row k x (h t) →
    ∀ s, s < k → (first k W x).testBit s = h (t + s) 1
  | 0, _, _, _, _, _, s, hs => absurd hs (Nat.not_lt_zero s)
  | k + 1, W, x, t, hW, hx, s, hk => by
    have top : ∀ j, j ≤ k + 1 → (x + Nat.land W 1 * 2 ^ (k + 1)).testBit j = h t (k + 1 - j) := fun j hj => by
      have w0 := hW 0 (by omega)
      rw [and_one, w0, Nat.add_zero, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hx.lt]
      by_cases c : j < k + 1
      · simp [c, hx j]
      · rw [show j = k + 1 by omega, show k + 1 - (k + 1) = 0 by omega]; cases h t 0 <;> simp
    rw [first_succ, bit_land, hx k]
    cases s with
    | zero =>
      rw [Nat.testBit_zero]
      cases z : h t 1 <;> simp [show k + 1 - k = 1 by omega, z] <;> omega
    | succ s =>
      rw [Nat.testBit_succ, show ∀ (a : Bool) (m : Nat), (a.toNat + 2 * m) / 2 = m from fun a m => by cases a <;> simp <;> omega]
      have next : Row k ((((x + Nat.land W 1 * 2 ^ (k + 1)) >>> 2) ^^^
          ((x + Nat.land W 1 * 2 ^ (k + 1)) >>> 1 ||| (x + Nat.land W 1 * 2 ^ (k + 1)))) % 2 ^ k) (h (t + 1)) := fun j => by
        rw [Nat.testBit_mod_two_pow]
        by_cases c : j < k
        · rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight, top _ (by omega), top _ (by omega), top _ (by omega)]
          have := hs t (k - 1 - j)
          rw [show k - 1 - j + 1 = k - j by omega, show k - 1 - j + 2 = k + 1 - j by omega] at this
          rw [this, show k + 1 - (2 + j) = k - 1 - j by omega, show k + 1 - (1 + j) = k - j by omega]
        · simp [c]
      have := first_testBit hs k (W >>> 1) _ (t + 1) (fun s h' => by
        rw [Nat.testBit_shiftRight, hW _ (by omega)]; congr 1; omega) next s (by omega)
      rw [this]; congr 1; omega

/-- The columns from a column to its left, the first one at `1` and its right neighbor at `0`. -/
def Left (A : Nat → Nat → Bool) : Prop := ∀ d t, A (d + 2) t = (A (d + 1) (t + 1) ^^ (A (d + 1) t || A d t))

theorem west_succ (k c e : Nat) : west (k + 1) c e = west k ((c >>> 1) ^^^ (c ||| e)) c :=
  (force_eq (Nat.xor (Nat.shiftRight c 1) (Nat.lor c e)) fun l => force c fun c => west k l c).trans (force_eq c fun c' => west k _ c')

theorem west_testBit {A : Nat → Nat → Bool} (ha : Left A) : ∀ k d c e t, (∀ s, s ≤ k → c.testBit s = A (d + 1) (t + s)) →
    (∀ s, s < k → e.testBit s = A d (t + s)) → (west k c e).testBit 0 = A (d + 1 + k) t
  | 0, _, _, _, _, hc, _ => hc 0 (Nat.le_refl 0)
  | k + 1, d, c, e, t, hc, he => by
    rw [west_succ, west_testBit ha k (d + 1) _ _ t (fun s hs => ?_) (fun s hs => hc s (by omega)), show d + 1 + 1 + k = d + 1 + (k + 1) by omega]
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, hc _ (by omega), hc _ (by omega), he _ (by omega), ha, show t + (1 + s) = t + s + 1 by omega]

theorem fold_eq {h A : Nat → Nat → Bool} (hs : Right h) (ha : Left A) (h1 : ∀ t, A 0 t = h t 1) (h0 : ∀ t, A 1 t = h t 0) {b W x t : Nat} (hb : 1 ≤ b)
    (hW : ∀ s, s ≤ b → W.testBit s = h (t + s) 0) (hx : Row b x (h t)) : fold b W x = (A (b + 1) t ^^ h t b).toNat := by
  show Nat.land (Nat.xor _ _) 1 = _
  rw [and_one]; congr 1
  refine (Nat.testBit_xor _ _ _).trans ?_
  rw [west_testBit ha b 0 W _ t (fun s hs => (hW s hs).trans (h0 _).symm)
    (fun s hk => (first_testBit hs b W x t (fun s h' => hW s (by omega)) hx s hk).trans (h1 _).symm), hx 0]
  simp [show 0 < b by omega, show 0 + 1 + b = b + 1 by omega]

theorem push_row {h : Nat → Nat → Bool} (hs : Right h) {n x t : Nat} (hn : 1 ≤ n) (hx : Row n x (h t)) :
    Row n (push n (h t 0).toNat x (h t (n + 1)).toNat) (h (t + 1)) := fun k => by
  have hi : (x / 2 + (h t 0).toNat * 2 ^ (n - 1)).testBit k = (decide (k < n) && h t (n - 1 - k)) := by
    have l : x / 2 < 2 ^ (n - 1) := by
      have := hx.lt; rw [show n = n - 1 + 1 by omega, Nat.pow_succ] at this; omega
    rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ l]
    by_cases c : k < n - 1
    · rw [ite_eq_left c, ← Nat.testBit_succ, hx]; simp [show k + 1 < n by omega, show k < n by omega, show n - (k + 1) = n - 1 - k by omega]
    · rw [ite_eq_right c]
      by_cases d : k = n - 1
      · subst d; simp [show n - 1 < n by omega]; cases h t 0 <;> rfl
      · have : ¬ k < n := by omega
        obtain ⟨j, hj⟩ : ∃ j, k - (n - 1) = j + 1 := ⟨k - (n - 1) - 1, by omega⟩
        rw [hj]; cases h t 0 <;> simp [this, Nat.testBit_succ]
  have lo : (2 * x % 2 ^ n + (h t (n + 1)).toNat).testBit k = (decide (k < n) && h t (n + 1 - k)) := by
    cases k with
    | zero =>
      have : 2 * x % 2 ^ n % 2 = 0 := by rw [show 2 ^ n = 2 * 2 ^ (n - 1) by rw [← Nat.pow_succ']; congr 1; omega, Nat.mul_mod_mul_left]; omega
      rw [Nat.testBit_zero, Nat.add_mod, this]; cases h t (n + 1) <;> simp [show 0 < n by omega]
    | succ k =>
      have e : (2 * x % 2 ^ n + (h t (n + 1)).toNat) / 2 = x % 2 ^ (n - 1) := by
        rw [show 2 ^ n = 2 * 2 ^ (n - 1) by rw [← Nat.pow_succ']; congr 1; omega, Nat.mul_mod_mul_left]; cases h t (n + 1) <;> simp <;> omega
      rw [Nat.testBit_succ, e, Nat.testBit_mod_two_pow, hx]
      by_cases c : k < n - 1
      · simp [c, show k < n by omega, show k + 1 < n by omega, show n + 1 - (k + 1) = n - k by omega]
      · simp [c, show ¬ k + 1 < n by omega]
  show ((x / 2 + (h t 0).toNat * 2 ^ (n - 1)) ^^^ (x ||| (2 * x % 2 ^ n + (h t (n + 1)).toNat))).testBit k = _
  rw [Nat.testBit_xor, Nat.testBit_or, hi, lo, hx]
  by_cases c : k < n
  · have := hs t (n - 1 - k)
    rw [show n - 1 - k + 1 = n - k by omega, show n - 1 - k + 2 = n + 1 - k by omega] at this
    simp [c, this]
  · simp [c]

/-! ### Pairs of rows -/

theorem Tree.mem_all {p : Nat → Bool} {k : Nat} : ∀ {T : Tree}, T.all p = true → T.mem k = true → p k = true
  | leaf, _, h => by exact Bool.noConfusion (show false = true from h)
  | node l a r, g, h => by
    have g : (p a && (l.all p && r.all p)) = true := g
    have h : ite0 (k - a) (ite0 (a - k) true (l.mem k)) (r.mem k) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at g
    rw [ite0_dec, ite0_dec] at h
    split at h
    · split at h
      · rw [show k = a by omega]; exact g.1
      · exact Tree.mem_all g.2.1 h
    · exact Tree.mem_all g.2.2 h

theorem Row.congr {n x : Nat} {r s : Nat → Bool} (h : Row n x r) (e : ∀ j, 1 ≤ j → j ≤ n → r j = s j) : Row n x s := fun k => by
  rw [h k]
  by_cases c : k < n
  · rw [e _ (by omega) (by omega)]
  · simp [c]

theorem code_eq {n P q x y : Nat} (hq : q < P) (hy : y < 2 ^ n) :
    code n P q x y % P = q ∧ code n P q x y / P / 2 ^ n = x ∧ code n P q x y / P % 2 ^ n = y := by
  show ((x * 2 ^ n + y) * P + q) % P = q ∧ ((x * 2 ^ n + y) * P + q) / P / 2 ^ n = x ∧ ((x * 2 ^ n + y) * P + q) / P % 2 ^ n = y
  have a : ((x * 2 ^ n + y) * P + q) / P = x * 2 ^ n + y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, Nat.zero_add]
  have hn : 0 < 2 ^ n := Nat.two_pow_pos n
  refine ⟨by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq], ?_, ?_⟩
  · rw [a, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hy, Nat.zero_add]
  · rw [a, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

/-- What the theorem is about: a right half `h`, the columns `A` to the left, a column with the word of `C` from tick `T` on, and two ticks `u`, `v` at
the same place of the word from which on the fold at distance `C.b` is the same. -/
structure Two (C : Case) (h A : Nat → Nat → Bool) (T σ u v : Nat) : Prop where
  right : Right h
  left : Left A
  one : ∀ t, A 0 t = h t 1
  zero : ∀ t, A 1 t = h t 0
  pos : 0 < C.P
  word : ∀ t, T ≤ t → h t 0 = C.w.testBit ((t + σ) % C.P)
  hu : T ≤ u
  hv : T ≤ v
  place : (u + σ) % C.P = (v + σ) % C.P
  same : ∀ s, (A (C.b + 1) (u + s) ^^ h (u + s) C.b) = (A (C.b + 1) (v + s) ^^ h (v + s) C.b)

theorem wide_get {C : Case} (g : wide C = true) {s : Nat} (hs : s < C.P + C.b + 2) : C.W.testBit s = C.w.testBit (s % C.P) := by
  have := below_get g s hs
  simp only [bit_land, letter_eq, ite0_dec] at this
  revert this
  cases C.W.testBit s <;> cases C.w.testBit (s % C.P) <;> decide

theorem add_place {P a b : Nat} (s : Nat) (h : a % P = b % P) : (a + s) % P = (b + s) % P := by rw [Nat.add_mod, h, ← Nat.add_mod]

theorem next_sound {C : Case} {h A : Nat → Nat → Bool} {T σ u v : Nat} (H : Two C h A T σ u v) (hb : 1 ≤ C.b) (hW : wide C = true) {s q x y : Nat}
    (hq : q % C.P = (u + s + σ) % C.P) (hx : Row (C.b + C.K) x (h (u + s))) (hy : Row (C.b + C.K) y (h (v + s))) (g : next C q x y = true) :
    ∃ q' x' y', q' < C.P ∧ q' % C.P = (u + (s + 1) + σ) % C.P ∧ Row (C.b + C.K) x' (h (u + (s + 1))) ∧ Row (C.b + C.K) y' (h (v + (s + 1))) ∧
      x' >>> C.K ≠ y' >>> C.K ∧ C.T.mem (code (C.b + C.K) C.P q' x' y') = true := by
  have hq' : (q + 1) % C.P % C.P = (u + (s + 1) + σ) % C.P := by
    rw [Nat.mod_mod, add_place 1 hq]; congr 1; omega
  have pl (r : Nat) : (u + r + σ) % C.P = (v + r + σ) % C.P := by
    have := add_place r H.place; rwa [show u + σ + r = u + r + σ by omega, show v + σ + r = v + r + σ by omega] at this
  have cu : letter C.P C.w q = (h (u + s) 0).toNat := by rw [letter_eq, hq, H.word _ (by have := H.hu; omega)]
  have cv : h (v + s) 0 = h (u + s) 0 := by
    have := H.hu; have := H.hv; rw [H.word _ (by omega), H.word _ (by omega), pl]
  have bits (a : Nat) (ha : T ≤ a) (ea : (u + (s + 1) + σ) % C.P = (a + σ) % C.P) : ∀ r, r ≤ C.b → (C.W >>> ((q + 1) % C.P)).testBit r = h (a + r) 0 := fun r hr => by
    have lt := Nat.mod_lt (q + 1) H.pos
    rw [Nat.testBit_shiftRight, wide_get hW (by omega), H.word _ (by omega)]; congr 1
    rw [add_place r (hq'.trans ea)]; congr 1; omega
  have fu : ∀ x', Row (C.b + C.K) x' (h (u + (s + 1))) → fold C.b (C.W >>> ((q + 1) % C.P)) (x' >>> C.K) =
      (A (C.b + 1) (u + (s + 1)) ^^ h (u + (s + 1)) C.b).toNat := fun x' hx' =>
    fold_eq H.right H.left H.one H.zero hb (bits _ (by have := H.hu; omega) rfl) hx'.shift
  have fv : ∀ y', Row (C.b + C.K) y' (h (v + (s + 1))) → fold C.b (C.W >>> ((q + 1) % C.P)) (y' >>> C.K) =
      (A (C.b + 1) (v + (s + 1)) ^^ h (v + (s + 1)) C.b).toNat := fun y' hy' =>
    fold_eq H.right H.left H.one H.zero hb (bits _ (by have := H.hv; omega) (pl _)) hy'.shift
  have rx := push_row H.right (by omega) hx
  have ry := push_row H.right (by omega) hy
  rw [cv, ← cu] at ry; rw [← cu] at rx
  have key : pairOk C (C.b + C.K) ((q + 1) % C.P) (push (C.b + C.K) (letter C.P C.w q) x (h (u + s) (C.b + C.K + 1)).toNat)
      (fold C.b (C.W >>> ((q + 1) % C.P)) (push (C.b + C.K) (letter C.P C.w q) x (h (u + s) (C.b + C.K + 1)).toNat >>> C.K))
      (push (C.b + C.K) (letter C.P C.w q) y (h (v + s) (C.b + C.K + 1)).toNat)
      (fold C.b (C.W >>> ((q + 1) % C.P)) (push (C.b + C.K) (letter C.P C.w q) y (h (v + s) (C.b + C.K + 1)).toNat >>> C.K)) = true := by
    simp only [next, withFold, force_eq, Bool.and_eq_true] at g
    cases h (u + s) (C.b + C.K + 1) <;> cases h (v + s) (C.b + C.K + 1)
    · exact g.1.1
    · exact g.1.2
    · exact g.2.1
    · exact g.2.2
  rw [fu _ rx, fv _ ry] at key
  simp only [pairOk, xor_zero (H.same (s + 1)), ite0_dec] at key
  refine ⟨_, _, _, Nat.mod_lt _ H.pos, hq', rx, ry, fun e => ?_, ?_⟩
  · have e : Nat.shiftRight _ C.K = Nat.shiftRight _ C.K := e
    rw [e] at key
    simp at key
  · simp only [ite_true] at key
    split at key
    · exact absurd key (by decide)
    · exact key

/-- After a split the rows never agree again on the cells `1, …, b`. -/
theorem apart {C : Case} {h A : Nat → Nat → Bool} {T σ u v : Nat} (H : Two C h A T σ u v) (hb : 1 ≤ C.b) (hW : wide C = true) (hT : closed C = true)
    {q x y : Nat} (hq : q % C.P = (u + σ) % C.P) (hx : Row (C.b + C.K) x (h u)) (hy : Row (C.b + C.K) y (h v)) (g : next C q x y = true) :
    ∀ s, ¬ ∀ j, 1 ≤ j → j ≤ C.b → h (u + (s + 1)) j = h (v + (s + 1)) j := by
  rw [closed, force_eq] at hT
  have all : ∀ s, ∃ q' x' y', q' < C.P ∧ q' % C.P = (u + (s + 1) + σ) % C.P ∧ Row (C.b + C.K) x' (h (u + (s + 1))) ∧
      Row (C.b + C.K) y' (h (v + (s + 1))) ∧ x' >>> C.K ≠ y' >>> C.K ∧ C.T.mem (code (C.b + C.K) C.P q' x' y') = true := by
    intro s
    induction s with
    | zero => exact next_sound H hb hW (s := 0) hq hx hy g
    | succ s ih =>
      obtain ⟨q', x', y', lt, hq', hx', hy', _, m⟩ := ih
      have t := Tree.mem_all hT m
      obtain ⟨c1, c2, c3⟩ := code_eq (x := x') lt hy'.lt
      simp only [force_eq] at t
      have t : next C (code (C.b + C.K) C.P q' x' y' % C.P) (code (C.b + C.K) C.P q' x' y' / C.P / 2 ^ (C.b + C.K))
        (code (C.b + C.K) C.P q' x' y' / C.P % 2 ^ (C.b + C.K)) = true := t
      rw [c1, c2, c3] at t
      exact next_sound H hb hW hq' hx' hy' t
  intro s e
  obtain ⟨_, x', y', _, _, hx', hy', d, _⟩ := all s
  exact d (Row.eq (hx'.shift.congr e) hy'.shift)


/-- The digits of a row below the cells `1, …, b`, with the color of cell `b + 1`. -/
theorem row_split {b K x X : Nat} {r : Nat → Bool} (hK : 1 ≤ K) (hx : Row b x r) (hX : Row (b + K) X r) :
    ∃ e, e < 2 ^ (K - 1) ∧ X = x * (2 * 2 ^ (K - 1)) + ((r (b + 1)).toNat * 2 ^ (K - 1) + e) := by
  have hp : 2 * 2 ^ (K - 1) = 2 ^ K := by rw [← Nat.pow_succ']; congr 1; omega
  have hd : X / 2 ^ K = x := by rw [← Nat.shiftRight_eq_div_pow]; exact hX.shift.eq hx
  have bit := hX (K - 1)
  rw [show b + K - (K - 1) = b + 1 by omega] at bit
  simp only [show K - 1 < b + K by omega, decide_true, Bool.true_and] at bit
  refine ⟨X % 2 ^ (K - 1), Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  rw [hp, ← bit, Nat.toNat_testBit]
  have a := Nat.div_add_mod X (2 ^ (K - 1))
  have c : X / 2 ^ (K - 1) / 2 = x := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm, hp, hd]
  have d := Nat.div_add_mod (X / 2 ^ (K - 1)) 2
  rw [c] at d
  rw [← hp]
  generalize 2 ^ (K - 1) = h at *
  generalize X / h = z at *
  have f : x * (2 * h) + z % 2 * h = h * z := by
    generalize z % 2 = t at *
    rw [← d, Nat.mul_add, Nat.mul_comm t, Nat.mul_comm x, Nat.mul_comm 2 h, Nat.mul_assoc]
  rw [← Nat.add_assoc, f]
  exact a.symm
theorem start_sound {C : Case} {h A : Nat → Nat → Bool} {T σ u v m : Nat} (H : Two C h A T σ u v) (hb : 1 ≤ C.b) (hK : 1 ≤ C.K) {q x : Nat}
    (hq : q % C.P = (u + σ) % C.P) (hu : T + m ≤ u) (hv : T + m ≤ v) (hx : Row C.b x (h u)) (hy : Row C.b x (h v))
    (eu : h u (C.b + 1) = false) (ev : h v (C.b + 1) = true) (g : start C m q x = true) :
    ∃ X Y, Row (C.b + C.K) X (h u) ∧ Row (C.b + C.K) Y (h v) ∧ next C q X Y = true := by
  obtain ⟨X, hX⟩ := exists_row (C.b + C.K) (h u)
  obtain ⟨Y, hY⟩ := exists_row (C.b + C.K) (h v)
  obtain ⟨e, he, rfl⟩ := row_split hK hx hX
  obtain ⟨e', he', rfl⟩ := row_split hK hy hY
  rw [eu, Bool.toNat_false, Nat.zero_mul, Nat.zero_add] at hX
  rw [ev, Bool.toNat_true, Nat.one_mul] at hY
  have young : ∀ a Z, T + m ≤ a → q % C.P = (a + σ) % C.P → Row (C.b + C.K) Z (h a) → old C.P C.w (C.b + C.K) m q Z = false := fun a Z ha hp hZ => by
    cases o : old C.P C.w (C.b + C.K) m q Z
    · rfl
    · exact (old_sound H.right H.pos H.word (by omega) m q Z (a - m) (by omega) (by rw [show a - m + m = a by omega]; exact hp)
        (by rw [show a - m + m = a by omega]; exact hZ) o).elim
  simp only [start, force_eq] at g
  have g1 := below_get g e he
  have y1 : old C.P C.w (Nat.add C.b C.K) m q (Nat.add (Nat.mul x (Nat.mul 2 (Nat.pow 2 (Nat.pred C.K)))) e) = false := young u _ hu hq hX
  rw [y1, Bool.cond_false] at g1
  have g2 := below_get g1 e' he'
  have y2 : old C.P C.w (Nat.add C.b C.K) m q (Nat.add (Nat.mul x (Nat.mul 2 (Nat.pow 2 (Nat.pred C.K)))) (Nat.add (Nat.pow 2 (Nat.pred C.K)) e')) = false :=
    young v _ hv (hq.trans H.place) hY
  rw [y2, Bool.cond_false] at g2
  exact ⟨_, _, hX, hY, g2⟩

theorem Two.swap {C : Case} {h A : Nat → Nat → Bool} {T σ u v : Nat} (H : Two C h A T σ u v) : Two C h A T σ v u :=
  ⟨H.right, H.left, H.one, H.zero, H.pos, H.word, H.hv, H.hu, H.place.symm, fun s => (H.same s).symm⟩

theorem Two.add {C : Case} {h A : Nat → Nat → Bool} {T σ u v : Nat} (H : Two C h A T σ u v) (r : Nat) : Two C h A T σ (u + r) (v + r) :=
  ⟨H.right, H.left, H.one, H.zero, H.pos, H.word, by have := H.hu; omega, by have := H.hv; omega,
    by have := add_place r H.place; rwa [show u + σ + r = u + r + σ by omega, show v + σ + r = v + r + σ by omega] at this,
    fun s => by rw [Nat.add_assoc, Nat.add_assoc]; exact H.same (r + s)⟩

/-- Equal cells on the right and an equal column give equal cells on the left. -/
theorem left_agree {h A : Nat → Nat → Bool} (hs : Right h) (ha : Left A) (h1 : ∀ t, A 0 t = h t 1) (h0 : ∀ t, A 1 t = h t 0) {u v b : Nat}
    (col : ∀ s, h (u + s) 0 = h (v + s) 0) (e : ∀ j, 1 ≤ j → j ≤ b → h u j = h v j) : ∀ j, j ≤ b → A (j + 1) u = A (j + 1) v := by
  intro j hj
  by_cases z : j = 0
  · subst z; rw [h0, h0]; exact col 0
  obtain ⟨x, hx⟩ := exists_row j (h u)
  have hy : Row j x (h v) := hx.congr fun k a c => e k a (by omega)
  have bits : ∀ s, s ≤ j → (Rule30EtherCutEdge.enc (j + 1) fun s => h (u + s) 0).testBit s = h (u + s) 0 := fun s hs' => by
    rw [Rule30EtherCutEdge.testBit_enc]; simp [show s < j + 1 by omega]
  have a := fold_eq hs ha h1 h0 (by omega) bits hx
  have c := fold_eq hs ha h1 h0 (by omega) (fun s hs' => (bits s hs').trans (col s)) hy
  rw [a, e j (by omega) hj] at c
  revert c
  cases A (j + 1) u <;> cases A (j + 1) v <;> cases h v j <;> decide

section
open Rule30Jen Rule30Realization
variable {x : Int → Bool} {i : Int}
theorem right_evol : Right fun t j => evol x t (i + (j : Nat)) := fun t j => by
  show rule (evol x t (i + (j + 1 : Nat) - 1)) (evol x t (i + (j + 1 : Nat))) (evol x t (i + (j + 1 : Nat) + 1)) = _
  rw [show i + ((j + 1 : Nat) : Int) - 1 = i + j by omega, show i + ((j + 1 : Nat) : Int) + 1 = i + (j + 2 : Nat) by omega]; rfl
theorem left_evol : Left fun d t => evol x t (i + 1 - (d : Nat)) := fun d t => by
  have := Rule30FiniteConfigs.evol_left x t (i + 1 - (d + 1 : Nat))
  rw [show i + 1 - ((d + 1 : Nat) : Int) - 1 = i + 1 - (d + 2 : Nat) by omega, show i + 1 - ((d + 1 : Nat) : Int) + 1 = i + 1 - d by omega] at this
  exact this

/-- If two rows with the same column and fold agree on the cells `1, …, b` and do not one tick later, a white diagonal goes from cell `b` to the column. -/
theorem white {C : Case} {T σ u v : Nat} (H : Two C (fun t j => evol x t (i + (j : Nat))) (fun d t => evol x t (i + 1 - (d : Nat))) T σ u v) (hb : 1 ≤ C.b)
    (e : ∀ j : Nat, 1 ≤ j → j ≤ C.b → evol x u (i + j) = evol x v (i + j)) (n : ¬ ∀ j : Nat, 1 ≤ j → j ≤ C.b → evol x (u + 1) (i + j) = evol x (v + 1) (i + j)) :
    (∀ s, s ≤ C.b → evol x (u + s) (i + (C.b - s : Nat)) = false) ∧ evol x u (i + (C.b + 1 : Nat)) ≠ evol x v (i + (C.b + 1 : Nat)) := by
  have col : ∀ s, evol x (u + s) i = evol x (v + s) i := fun s => by
    have a := H.word (u + s) (by have := H.hu; omega)
    have b := H.word (v + s) (by have := H.hv; omega)
    have p := add_place s H.place
    rw [show u + σ + s = u + s + σ by omega, show v + σ + s = v + s + σ by omega] at p
    simp only [Int.natCast_zero, Int.add_zero] at a b
    rw [a, b, p]
  have all : ∀ j : Nat, j ≤ C.b → evol x u (i + j) = evol x v (i + j) := fun j hj => by
    by_cases z : j = 0
    · subst z; simpa using col 0
    · exact e j (by omega) hj
  have step := fun (t j : Nat) => right_evol (x := x) (i := i) t j
  simp only at step
  have low : ∀ j : Nat, 1 ≤ j → j ≤ C.b - 1 → evol x (u + 1) (i + j) = evol x (v + 1) (i + j) := fun j h1 h2 => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [step, step, all k (by omega), all (k + 1) (by omega), all (k + 2) (by omega)]
  have d : evol x (u + 1) (i + C.b) ≠ evol x (v + 1) (i + C.b) := fun d => n fun j h1 h2 => by
    by_cases z : j = C.b
    · rw [z]; exact d
    · exact low j h1 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, C.b = k + 1 := ⟨C.b - 1, by omega⟩
  have top : evol x u (i + C.b) = false ∧ evol x u (i + (C.b + 1 : Nat)) ≠ evol x v (i + (C.b + 1 : Nat)) := by
    rw [hk] at d ⊢
    rw [step, step, all k (by omega), all (k + 1) (by omega)] at d
    rw [all (k + 1) (by omega)]
    revert d
    cases evol x v (i + (k : Nat)) <;> cases evol x v (i + ((k + 1 : Nat) : Int)) <;> cases evol x u (i + ((k + 1 + 1 : Nat) : Int)) <;>
      cases evol x v (i + ((k + 1 + 1 : Nat) : Int)) <;> simp_all
  refine ⟨?_, top.2⟩
  have left := left_agree (u := u + 1) (v := v + 1) (b := C.b - 1) H.right H.left H.one H.zero
    (fun s => by simpa [Nat.add_assoc] using col (1 + s)) low
  have live : Rule30FarFolds.hist x i (u + 1) k 0 = false ∧ Rule30CoincidentForks.liveDiag (Rule30FarFolds.hist x i (u + 1)) k :=
    Classical.byContradiction fun dark => by
    have := Rule30FarFolds.west_agree (x := x) (i := i) (u := u + 1) (v := v + 1) (n := k) (fun r => by simpa [Nat.add_assoc] using col (1 + r))
      (fun p h1 h2 => by
        by_cases s : i ≤ p
        · obtain ⟨j, rfl⟩ : ∃ j : Nat, p = i + j := ⟨(p - i).toNat, by omega⟩
          by_cases z : j = 0
          · subst z; simpa using col 1
          · exact low j (by omega) (by omega)
        · obtain ⟨j, rfl⟩ : ∃ j : Nat, p = i - j := ⟨(i - p).toNat, by omega⟩
          have := left j (by omega)
          rwa [show i + 1 - ((j + 1 : Nat) : Int) = i - j by omega] at this) dark
    have same := H.same 1
    simp only [hk] at same
    rw [show i + 1 - ((k + 1 + 1 : Nat) : Int) = i - (k + 1 : Nat) by omega, this] at same
    exact d (by rw [hk]; exact Bool.xor_right_inj.1 same)
  intro s hs
  by_cases z : s = 0
  · subst z; exact top.1
  by_cases y : s = C.b
  · subst y
    have := live.1
    simp only [Rule30FarFolds.hist] at this
    rw [show u + 1 + k = u + C.b by omega] at this
    simpa using this
  · have := live.2 (s - 1) (by omega)
    simp only [Rule30FarFolds.hist] at this
    rwa [show u + 1 + (s - 1) = u + s by omega, show k - (s - 1) = C.b - s by omega] at this
end
/-- A certificate for the word `w` of length `P` and the distance `b`: a search that succeeds, or no white diagonal of a length `d ≤ b`. -/
def Cert (P w b : Nat) : Prop :=
  (∃ K m W t, 1 ≤ K ∧ check ⟨P, w, W, b, K, t⟩ m = true) ∨ ∃ d, 1 ≤ d ∧ d ≤ b ∧ none P w d = true

section
open Rule30Jen Rule30Realization Rule30FoldPairs
variable {x : Int → Bool} {i : Int}

/-- Rows that agree on the cells `1, …, b` and separate never agree again. -/
theorem stay {C : Case} {T σ u v m : Nat} (H : Two C (fun t j => evol x t (i + (j : Nat))) (fun d t => evol x t (i + 1 - (d : Nat))) T σ u v) (hb : 1 ≤ C.b)
    (c : (1 ≤ C.K ∧ check C m = true) ∨ ∃ d, 1 ≤ d ∧ d ≤ C.b ∧ none C.P C.w d = true) (hu : T + m ≤ u) (hv : T + m ≤ v)
    (e : ∀ j : Nat, 1 ≤ j → j ≤ C.b → evol x u (i + j) = evol x v (i + j)) (n : ¬ ∀ j : Nat, 1 ≤ j → j ≤ C.b → evol x (u + 1) (i + j) = evol x (v + 1) (i + j)) :
    ∀ s, ¬ ∀ j : Nat, 1 ≤ j → j ≤ C.b → evol x (u + (s + 1)) (i + j) = evol x (v + (s + 1)) (i + j) := by
  obtain ⟨wu, d⟩ := white H hb e n
  rcases c with ⟨hK, c⟩ | ⟨k, k1, k2, c⟩
  · have c : (wide C && (closed C && from0 C.P C.w (start C m) C.b)) = true := c
    rw [Bool.and_eq_true, Bool.and_eq_true] at c
    obtain ⟨hW, hT, c⟩ := c
    cases eu : evol x u (i + (C.b + 1 : Nat))
    · have ev : evol x v (i + (C.b + 1 : Nat)) = true := by rw [eu] at d; revert d; cases evol x v (i + (C.b + 1 : Nat)) <;> simp
      obtain ⟨q, z, hq, hz, g⟩ := from0_sound H.right H.pos H.word hb H.hu wu c
      obtain ⟨X, Y, hX, hY, g⟩ := start_sound H hb hK hq hu hv hz (hz.congr e) eu ev g
      exact apart H hb hW hT hq hX hY g
    · have ev : evol x v (i + (C.b + 1 : Nat)) = false := by rw [eu] at d; revert d; cases evol x v (i + (C.b + 1 : Nat)) <;> simp
      have wv := (white H.swap hb (fun j a b => (e j a b).symm) fun f => n fun j a b => (f j a b).symm).1
      obtain ⟨q, z, hq, hz, g⟩ := from0_sound H.right H.pos H.word hb H.hv wv c
      obtain ⟨X, Y, hX, hY, g⟩ := start_sound H.swap hb hK hq hv hu hz (hz.congr fun j a b => (e j a b).symm) ev eu g
      exact fun s f => apart H.swap hb hW hT hq hX hY g s fun j a b => (f j a b).symm
  · obtain ⟨_, _, _, _, g⟩ := from0_sound (b := k) (t := u + (C.b - k)) H.right H.pos H.word k1 (by have := H.hu; omega) (fun s hs => by
      have := wu (C.b - k + s) (by omega)
      rw [show u + (C.b - k + s) = u + (C.b - k) + s by omega, show C.b - (C.b - k + s) = k - s by omega] at this
      exact this) c
    exact Bool.noConfusion g

/-- **One fold.** Let column `i` of a row with a leftmost black cell follow the word `w` of length `P` from some tick on, and let there be a certificate for
`w` and `b ≥ 1`. Then the fold of column `i` at the distance `b` is not eventually periodic. -/
theorem not_periodic {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {P w b T σ : Nat} (hP : 0 < P) (hb : 1 ≤ b)
    (hc : ∀ t, T ≤ t → evol x t i = w.testBit ((t + σ) % P)) (cert : Cert P w b) : ¬ EventuallyPeriodic (mirror x i b) := by
  rintro ⟨R, Q, hQ, hF⟩
  obtain ⟨C, m, hC, good⟩ : ∃ (C : Case) (m : Nat), (C.P = P ∧ C.w = w ∧ C.b = b) ∧
      ((1 ≤ C.K ∧ check C m = true) ∨ ∃ d, 1 ≤ d ∧ d ≤ C.b ∧ none C.P C.w d = true) := by
    rcases cert with ⟨K, m, W, t, hK, c⟩ | c
    · exact ⟨⟨P, w, W, b, K, t⟩, m, ⟨rfl, rfl, rfl⟩, .inl ⟨hK, c⟩⟩
    · exact ⟨⟨P, w, 0, b, 1, .leaf⟩, 0, ⟨rfl, rfl, rfl⟩, .inr c⟩
  obtain ⟨rfl, rfl, rfl⟩ := hC
  have hL : 0 < C.P * Q := Nat.mul_pos hP hQ
  have pl (t l : Nat) : (t + l * (C.P * Q) + σ) % C.P = (t + σ) % C.P := by
    rw [show t + l * (C.P * Q) + σ = t + σ + C.P * (l * Q) by rw [Nat.mul_left_comm]; omega, Nat.add_mul_mod_self_left]
  have two : ∀ l t, max T R ≤ t → Two C (fun t j => evol x t (i + (j : Nat))) (fun d t => evol x t (i + 1 - (d : Nat))) T σ t (t + l * (C.P * Q)) := fun l t ht =>
    ⟨right_evol, left_evol, fun t => by simp, fun t => by simp, hP, fun t ht => by simpa using hc t ht, by omega, by omega, (pl t l).symm, fun s => by
      have := (periodic_mul (f := mirror x i C.b) hF (l * C.P) (t + s) (by omega)).symm
      rw [show t + s + l * C.P * Q = t + l * (C.P * Q) + s by rw [Nat.mul_assoc]; omega] at this
      simp only [mirror] at this
      rw [show i + 1 - ((C.b + 1 : Nat) : Int) = i - C.b by omega]; exact this⟩
  obtain ⟨l, hl⟩ := often (Q := fun l t => max T R + m ≤ t ∧ 0 < l ∧ ∀ j : Nat, 1 ≤ j → j ≤ C.b → evol x t (i + j) = evol x (t + l * (C.P * Q)) (i + j)) (2 ^ C.b + 1) fun N => by
    obtain ⟨a, c, hac, hc', e⟩ := pigeonhole C.b (fun n => (List.range C.b).map fun j => evol x (max N (max T R + m) + n * (C.P * Q)) (i + (j + 1 : Nat))) fun _ => by simp
    refine ⟨max N (max T R + m) + a * (C.P * Q), c - a, by omega, by omega, by omega, by omega, fun j h1 h2 => ?_⟩
    rw [show max N (max T R + m) + a * (C.P * Q) + (c - a) * (C.P * Q) = max N (max T R + m) + c * (C.P * Q) by rw [Nat.add_assoc, ← Nat.add_mul]; congr 2; omega]
    have := congrArg (fun l => l.getD (j - 1) false) e
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show j - 1 < C.b by omega), Option.map_some, Option.getD_some,
      show j - 1 + 1 = j by omega] using this
  obtain ⟨t₀, -, h₀, pos, e₀⟩ := hl 0
  have all : ∀ k, ∀ j : Nat, 1 ≤ j → j ≤ C.b → evol x (t₀ + k) (i + j) = evol x (t₀ + k + l * (C.P * Q)) (i + j) := by
    intro k
    induction k with
    | zero => exact e₀
    | succ k ih =>
      refine Classical.byContradiction fun n => ?_
      obtain ⟨t, ht, _, _, e⟩ := hl (t₀ + k + 1)
      refine stay (two l (t₀ + k) (by omega)) hb good (by omega) (by omega) ih (fun f => n fun j a b => ?_) (t - (t₀ + k + 1)) fun j a b => ?_
      · have := f j a b
        rwa [show t₀ + k + l * (C.P * Q) + 1 = t₀ + (k + 1) + l * (C.P * Q) by omega] at this
      · have := e j a b
        rwa [show t₀ + k + (t - (t₀ + k + 1) + 1) = t by omega, show t₀ + k + l * (C.P * Q) + (t - (t₀ + k + 1) + 1) = t + l * (C.P * Q) by omega]
  have hl0 : 0 < l * (C.P * Q) := Nat.mul_pos pos hL
  refine Rule30FiniteConfigs.not_adjacent hlo hzero i ⟨t₀ + T, l * (C.P * Q), hl0, fun t ht => ?_⟩ ⟨t₀, l * (C.P * Q), hl0, fun t ht => ?_⟩
  · show evol x (t + _) i = evol x t i
    rw [hc _ (by omega), hc _ (by omega), pl]
  · have := all (t - t₀) 1 (Nat.le_refl 1) hb
    rw [show t₀ + (t - t₀) = t by omega] at this
    exact this.symm
end

/-- Searches for the distances `b, b + 1, …` beside one word, each with its number of extra cells, its number of earlier rows and its table; after the last one
there is no white diagonal. -/
def run (P w W : Nat) : Nat → List (Nat × Nat × Tree) → Bool
  | b, [] => none P w b
  | b, (K, m, t) :: L => and (and (Nat.ble 1 K) (check ⟨P, w, W, b, K, t⟩ m)) (run P w W (Nat.succ b) L)

theorem run_sound {P w W : Nat} : ∀ {L : List (Nat × Nat × Tree)} {a : Nat}, 1 ≤ a → run P w W a L = true → ∀ b, a ≤ b → Cert P w b
  | [], a, ha, g, b, hb => .inr ⟨a, ha, hb, g⟩
  | (K, m, t) :: L, a, ha, g, b, hb => by
    have g : ((Nat.ble 1 K && check ⟨P, w, W, a, K, t⟩ m) && run P w W (a + 1) L) = true := g
    rw [Bool.and_eq_true, Bool.and_eq_true] at g
    by_cases e : b = a
    · subst e; exact .inl ⟨K, m, W, t, Nat.le_of_ble_eq_true g.1.1, g.1.2⟩
    · exact run_sound (by omega) g.2 b (by omega)

/-- The first part of the list of `run`, without the end. -/
def steps (P w W : Nat) : Nat → List (Nat × Nat × Tree) → Bool
  | _, [] => true
  | b, (K, m, t) :: L => and (and (Nat.ble 1 K) (check ⟨P, w, W, b, K, t⟩ m)) (steps P w W (Nat.succ b) L)

theorem steps_sound {P w W : Nat} : ∀ {L : List (Nat × Nat × Tree)} {a : Nat}, steps P w W a L = true → (∀ b, a + L.length ≤ b → Cert P w b) → ∀ b, a ≤ b → Cert P w b
  | [], _, _, k, b, hb => k b hb
  | (K, m, t) :: L, a, g, k, b, hb => by
    have g : ((Nat.ble 1 K && check ⟨P, w, W, a, K, t⟩ m) && steps P w W (a + 1) L) = true := g
    rw [Bool.and_eq_true, Bool.and_eq_true] at g
    by_cases e : b = a
    · subst e; exact .inl ⟨K, m, W, t, Nat.le_of_ble_eq_true g.1.1, g.1.2⟩
    · exact steps_sound g.2 (fun b h => k b (by rw [List.length_cons]; omega)) b (by omega)

end Ruliology.CellularAutomata.Rule30OneFoldSearch
