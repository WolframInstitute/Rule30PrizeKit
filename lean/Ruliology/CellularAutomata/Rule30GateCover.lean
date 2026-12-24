module

public import Std
public import Ruliology.CellularAutomata.Rule30DrivenRightCode

@[expose] public section

/-!
# Right halves beside an alternating wall, followed as numbered sets

A finite check that bounds, over all right halves of Rule 30, the words a column shows beside a wall
that alternates between white and black. The rows are infinite. No strip is cut out, so there is no far
edge with unknown inputs.

* A set of rows is a node of one shared binary decision diagram, read one cell at a time from the wall
  (`Node`, `look`, `sat`). The diagram is a table of numbers.
* `leads` checks that every row of one set goes, in a white and a black tick of the wall, to a row of
  another. It reads two rows of the space-time diagram at once and carries four cells (`Carry`). The
  proof is `leads_sound`.
* A state has a set, a next state for each colour of the first cell, and a weight (`good`). If state 0
  is the set of all rows and the weights pay for the exits at rate `p/q`, then at most
  `(weight 0 / lo) (p/q)^m` words of length `m` are read (`gates_count`).

`gates_count` holds for every table that passes. `Rule30Certificates.GateCover` holds one table, for
the rate `1371/1250`, and `Rule30WesternGateCount` its consequences. Bounding words beside a wall by
finite weights goes back to `Rule30HorizontalDiversity`.
-/

namespace Ruliology.CellularAutomata.Rule30GateCover

/-! ## Rows beside the alternating wall -/

open Rule30DrivenRightCode (step)

/-- From one white tick of the wall to the next: a white step, then a black one. -/
def round (r : Nat → Bool) : Nat → Bool := step true (step false r)

/-! ## Numbered sets of rows -/

/-- What a set does with the next cell of a row: refuse every row, accept every row, or go on to one of
two numbered sets. -/
inductive Node where
  | none | all | node (a b : Nat)

/-- A table of numbers, stored in blocks at the leaves of a search tree. -/
inductive Table where
  | leaf (v : Nat) | fork (m : Nat) (a b : Table)

noncomputable def Table.get (t : Table) : Nat → Nat :=
  Table.rec (fun v _ => v) (fun m _ _ f g i => Bool.rec (g i) (f i) (Nat.ble i m)) t

/-- Evaluate a number before passing it on, so that equal numbers become equal terms. -/
noncomputable def pass {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (Nat.succ m)) x

theorem pass_eq {α : Type} (x : Nat) (k : Nat → α) : pass x k = k x := by cases x <;> rfl

/-- Entry `i` of a table with 256 entries of `b` bits to a block. -/
noncomputable def entry (t : Table) (b i : Nat) : Nat :=
  Nat.land (Nat.shiftRight (t.get (Nat.shiftRight i 8)) (Nat.mul b (Nat.land i 255)))
    (Nat.sub (Nat.pow 2 b) 1)

/-- Set `0` is empty, set `1` is everything, and set `i + 2` is entry `i`. -/
noncomputable def look (t : Table) (i : Nat) : Node :=
  Nat.rec Node.none (fun m _ => Nat.rec Node.all (fun k _ =>
    pass (Nat.land (entry t 32 k) 0xffff) (fun a =>
      pass (Nat.shiftRight (entry t 32 k) 16) (fun b => Node.node a b))) m) i

/-- Membership of a row in set `i`, read to depth `f`. -/
def sat (t : Table) : Nat → Nat → (Nat → Bool) → Prop
  | 0, i, _ => look t i = .all
  | f + 1, i, r => match look t i with
    | .none => False
    | .all => True
    | .node a b => sat t f (bif r 0 then b else a) (fun j => r (j + 1))

theorem sat_succ {t : Table} : ∀ {f i : Nat} {r : Nat → Bool}, sat t f i r → sat t (f + 1) i r
  | 0, i, r, h => by simp only [sat] at h; simp [sat, h]
  | f + 1, i, r, h => by
    unfold sat at h ⊢
    cases e : look t i with
    | none => simp [e] at h
    | all => trivial
    | node a b => simp only [e] at h; exact sat_succ h

/-! ## Two ticks, read from the wall outwards -/

/-- What the reader carries: the last two cells read and the last two cells after one tick. -/
inductive Carry where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15

def Carry.of : Bool → Bool → Bool → Bool → Carry
  | false, false, false, false => .c0
  | false, false, false, true => .c1
  | false, false, true, false => .c2
  | false, false, true, true => .c3
  | false, true, false, false => .c4
  | false, true, false, true => .c5
  | false, true, true, false => .c6
  | false, true, true, true => .c7
  | true, false, false, false => .c8
  | true, false, false, true => .c9
  | true, false, true, false => .c10
  | true, false, true, true => .c11
  | true, true, false, false => .c12
  | true, true, false, true => .c13
  | true, true, true, false => .c14
  | true, true, true, true => .c15

abbrev Step := Nat → Nat → Carry → Bool

/-- One more cell of the old row. The sets after a white and after a black cell are `al`, `ah` for the
old row and `bl`, `bh` for the row two ticks later. -/
noncomputable def branch (c : Carry) : Step → Nat → Nat → Nat → Nat → Bool :=
  Carry.rec (motive := fun _ => Step → Nat → Nat → Nat → Nat → Bool)
    (fun ih al ah bl bh => Bool.rec false (ih ah bh .c10) (ih al bl .c0))
    (fun ih al ah bl bh => Bool.rec false (ih ah bl .c10) (ih al bh .c0))
    (fun ih al ah _ bh => Bool.rec false (ih ah bh .c11) (ih al bh .c1))
    (fun ih al ah bl _ => Bool.rec false (ih ah bl .c11) (ih al bl .c1))
    (fun ih al ah bl bh => Bool.rec false (ih ah bl .c8) (ih al bh .c2))
    (fun ih al ah bl bh => Bool.rec false (ih ah bh .c8) (ih al bl .c2))
    (fun ih al ah _ bh => Bool.rec false (ih ah bh .c9) (ih al bh .c3))
    (fun ih al ah bl _ => Bool.rec false (ih ah bl .c9) (ih al bl .c3))
    (fun ih al ah _ bh => Bool.rec false (ih ah bh .c14) (ih al bh .c6))
    (fun ih al ah bl _ => Bool.rec false (ih ah bl .c14) (ih al bl .c6))
    (fun ih al ah _ bh => Bool.rec false (ih ah bh .c15) (ih al bh .c7))
    (fun ih al ah bl _ => Bool.rec false (ih ah bl .c15) (ih al bl .c7))
    (fun ih al ah bl _ => Bool.rec false (ih ah bl .c12) (ih al bl .c4))
    (fun ih al ah _ bh => Bool.rec false (ih ah bh .c12) (ih al bh .c4))
    (fun ih al ah _ bh => Bool.rec false (ih ah bh .c13) (ih al bh .c5))
    (fun ih al ah bl _ => Bool.rec false (ih ah bl .c13) (ih al bl .c5)) c

noncomputable def inner (t : Table) : Nat → Nat → Step → Nat → Carry → Bool :=
  fun al ah ih b c =>
  Node.rec (motive := fun _ => Nat → Nat → Step → Carry → Bool)
    (fun _ _ _ _ => false) (fun _ _ _ _ => true)
    (fun bl bh al ah ih c => branch c ih al ah bl bh) (look t b) al ah ih c

noncomputable def last (t : Table) : Nat → Bool := fun b =>
  Node.rec (motive := fun _ => Bool) false true (fun _ _ => false) (look t b)

/-- Every row of set `a` goes to set `b` in two ticks, given what the reader carries. -/
noncomputable def leads (t : Table) (f : Nat) : Step :=
  Nat.rec (motive := fun _ => Step)
    (fun a b _ => Node.rec (motive := fun _ => Nat → Bool) (fun _ => true) (last t)
      (fun _ _ => last t) (look t a) b)
    (fun _ ih a b c => Node.rec (motive := fun _ => Step → Nat → Carry → Bool) (fun _ _ _ => true)
      (inner t (Nat.succ 0) (Nat.succ 0)) (inner t) (look t a) ih b c) f

/-- The cells two ticks later, from what the reader carries and the cells still to be read. -/
def out : (q p r s : Bool) → (Nat → Bool) → Nat → Bool
  | q, p, r, s, x, 0 => s ^^ (r || (p ^^ (q || x 0)))
  | q, p, r, _, x, j + 1 => out (x 0) q (p ^^ (q || x 0)) r (fun i => x (i + 1)) j

private theorem rec_and (a b : Bool) : (Bool.rec false a b : Bool) = (b && a) := by cases b <;> rfl

private theorem branch_eq (q p r s : Bool) (ih : Step) (al ah bl bh : Nat) :
    branch (.of q p r s) ih al ah bl bh =
      (ih al (bif s ^^ (r || (p ^^ (q || false))) then bh else bl)
          (.of false q (p ^^ (q || false)) r) &&
        ih ah (bif s ^^ (r || (p ^^ (q || true))) then bh else bl)
          (.of true q (p ^^ (q || true)) r)) := by
  cases q <;> cases p <;> cases r <;> cases s <;> exact rec_and _ _

theorem sat_one (t : Table) (f : Nat) (r : Nat → Bool) : sat t f 1 r := by
  have h : look t 1 = .all := rfl
  cases f <;> simp [sat, h]

private theorem last_all {t : Table} {b : Nat} (h : last t b = true) : look t b = .all := by
  unfold last at h
  cases e : look t b <;> simp [e] at h ⊢

private theorem inner_sound {t : Table} {f : Nat}
    (ih : ∀ {a b : Nat} {q p r s : Bool}, leads t f a b (.of q p r s) = true →
      ∀ x, sat t f a x → sat t f b (out q p r s x))
    {al ah b : Nat} {q p r s : Bool} (h : inner t al ah (leads t f) b (.of q p r s) = true)
    (x : Nat → Bool) (hx : sat t f (bif x 0 then ah else al) (fun i => x (i + 1))) :
    sat t (f + 1) b (out q p r s x) := by
  unfold inner at h
  unfold sat
  cases e : look t b with
  | none => simp [e] at h
  | all => trivial
  | node bl bh =>
    simp only [e, branch_eq, Bool.and_eq_true] at h
    cases c : x 0 with
    | false =>
      have k := ih h.1 _ (by simpa [c] using hx)
      simpa [out, c] using k
    | true =>
      have k := ih h.2 _ (by simpa [c] using hx)
      simpa [out, c] using k

/-- The check is sound: a row of set `a` goes to set `b`. -/
theorem leads_sound {t : Table} : ∀ {f a b : Nat} {q p r s : Bool},
    leads t f a b (.of q p r s) = true → ∀ x, sat t f a x → sat t f b (out q p r s x)
  | 0, a, b, q, p, r, s, h, x, hx => by
    unfold sat at hx ⊢
    have k : Node.rec (motive := fun _ => Nat → Bool) (fun _ => true) (last t)
        (fun _ _ => last t) (look t a) b = true := h
    rw [hx] at k
    exact last_all k
  | f + 1, a, b, q, p, r, s, h, x, hx => by
    have k : Node.rec (motive := fun _ => Step → Nat → Carry → Bool) (fun _ _ _ => true)
        (inner t (Nat.succ 0) (Nat.succ 0)) (inner t) (look t a) (leads t f) b (.of q p r s) = true := h
    unfold sat at hx
    cases e : look t a with
    | none => simp [e] at hx
    | all =>
      simp only [e] at k
      exact inner_sound leads_sound k x (by cases x 0 <;> exact sat_one t f _)
    | node al ah =>
      simp only [e] at k hx
      exact inner_sound leads_sound k x hx

private theorem out_round (r : Nat → Bool) : ∀ j k : Nat,
    out (r (k + 1)) (r k) (step false r k) (match k with | 0 => true | i + 1 => step false r i)
      (fun i => r (k + 2 + i)) j = round r (k + j)
  | 0, k => by cases k <;> rfl
  | j + 1, k => by
    have h := out_round r j (k + 1)
    rw [show k + (j + 1) = k + 1 + j by omega, ← h]
    simp only [out, step, show ∀ i, k + 2 + (i + 1) = k + 1 + 2 + i by omega, Nat.add_zero]

/-! ## The finite check -/

noncomputable def both (a b : Bool) : Bool := Bool.rec false b a

theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-- The second cell of a row, then the rest of it. -/
noncomputable def second (t : Table) (f b : Nat) (c d : Carry) (a : Nat) : Bool :=
  Node.rec true (both (leads t f 1 b c) (leads t f 1 b d))
    (fun l h => both (leads t f l b c) (leads t f h b d)) (look t a)

/-- Rows of set `a` go to set `b` if their first cell is white, to set `d` if it is black. -/
noncomputable def first (t : Table) (f a b d : Nat) : Bool :=
  Node.rec true (both (second t f b .c1 .c11 1) (second t f d .c7 .c15 1))
    (fun l h => both (second t f b .c1 .c11 l) (second t f d .c7 .c15 h)) (look t a)

private theorem second_sound {t : Table} {f a b : Nat} {c : Bool}
    (h : second t f b (.of false c c true) (.of true c true true) a = true) (x : Nat → Bool)
    (hx : sat t (f + 1) a x) : sat t f b (out (x 0) c (c || x 0) true (fun i => x (i + 1))) := by
  unfold second at h
  unfold sat at hx
  cases e : look t a with
  | none => simp [e] at hx
  | all =>
    simp only [e, both_iff] at h
    cases c0 : x 0 with
    | false => simpa using leads_sound h.1 _ (sat_one t f _)
    | true => simpa using leads_sound h.2 _ (sat_one t f _)
  | node l u =>
    simp only [e, both_iff] at h hx
    cases c0 : x 0 with
    | false => simpa using leads_sound h.1 _ (by simpa [c0] using hx)
    | true => simpa using leads_sound h.2 _ (by simpa [c0] using hx)

theorem first_sound {t : Table} {f a b d : Nat} (h : first t f a b d = true) (r : Nat → Bool)
    (hr : sat t (f + 2) a r) : sat t (f + 2) (bif r 0 then d else b) (round r) := by
  have e : round r = out (r 1) (r 0) (r 0 || r 1) true (fun i => r (i + 2)) := by
    funext j
    have k := out_round r j 0
    simp only [Nat.zero_add] at k
    rw [← k]
    simp [step, Nat.add_comm]
  rw [e]
  apply sat_succ
  apply sat_succ
  unfold first at h
  unfold sat at hr
  cases e : look t a with
  | none => simp [e] at hr
  | all =>
    simp only [e, both_iff] at h
    cases c0 : r 0 with
    | false => exact second_sound (c := false) h.1 (fun i => r (i + 1)) (sat_one t _ _)
    | true => exact second_sound (c := true) h.2 (fun i => r (i + 1)) (sat_one t _ _)
  | node l u =>
    simp only [e, both_iff] at h hr
    cases c0 : r 0 with
    | false => exact second_sound (c := false) h.1 (fun i => r (i + 1)) (by simpa [c0] using hr)
    | true => exact second_sound (c := true) h.2 (fun i => r (i + 1)) (by simpa [c0] using hr)

/-! ## States, words and weights -/

/-- The word of first cells of a row over `m` rounds. -/
def gates : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | m + 1, r => r 0 :: gates m (round r)

/-- A state is an entry of 96 bits: its set of rows, its next state after a white and after a black
first cell (`0` for none, `j + 1` for state `j`), and its weight. -/
noncomputable def root (s : Table) (j : Nat) : Nat := Nat.land (entry s 96 j) 0xffff
noncomputable def white (s : Table) (j : Nat) : Nat := Nat.land (Nat.shiftRight (entry s 96 j) 16) 0xfff
noncomputable def black (s : Table) (j : Nat) : Nat := Nat.land (Nat.shiftRight (entry s 96 j) 28) 0xfff
noncomputable def weight (s : Table) (j : Nat) : Nat := Nat.shiftRight (entry s 96 j) 40

noncomputable def rootAt (s : Table) (d : Nat) : Nat := Nat.rec 0 (fun j _ => root s j) d
noncomputable def weightAt (s : Table) (d : Nat) : Nat := Nat.rec 0 (fun j _ => weight s j) d

/-- State `j` is right: in one round its rows go where it says, and its weight pays for its two exits at
rate `p / q`. -/
noncomputable def good (t s : Table) (f n p q lo j : Nat) : Bool :=
  both (both (Nat.ble (white s j) n) (Nat.ble (black s j) n))
    (both (both (Nat.ble lo (weight s j))
      (Nat.ble (Nat.mul q (Nat.add (weightAt s (white s j)) (weightAt s (black s j))))
        (Nat.mul p (weight s j))))
    (pass (root s j) fun a => pass (rootAt s (white s j)) fun b => pass (rootAt s (black s j)) fun d =>
      first t f a b d))

/-- States `j` with `i ≤ j < i + 2 ^ k` are right, those from `n` on aside. -/
noncomputable def block (t s : Table) (f n p q lo : Nat) (k : Nat) : Nat → Bool :=
  Nat.rec (fun j => Bool.rec (good t s f n p q lo j) true (Nat.ble n j))
    (fun k ih j => both (ih j) (ih (Nat.add j (Nat.pow 2 k)))) k

theorem block_sound {t s : Table} {f n p q lo : Nat} : ∀ {k i : Nat},
    block t s f n p q lo k i = true →
      ∀ j, i ≤ j → j < i + 2 ^ k → j < n → good t s f n p q lo j = true
  | 0, i, h, j, h1, h2, h3 => by
    obtain rfl : j = i := by omega
    have k : (Bool.rec (good t s f n p q lo j) true (Nat.ble n j) : Bool) = true := h
    rw [show Nat.ble n j = false from Bool.eq_false_iff.mpr
      (fun e => by have := Nat.le_of_ble_eq_true e; omega)] at k
    exact k
  | k + 1, i, h, j, h1, h2, h3 => by
    have h' : both (block t s f n p q lo k i) (block t s f n p q lo k (i + 2 ^ k)) = true := h
    rw [both_iff] at h'
    rw [Nat.pow_succ] at h2
    by_cases c : j < i + 2 ^ k
    · exact block_sound h'.1 j h1 c h3
    · exact block_sound h'.2 j (by omega) (by omega) h3

/-- Everything `good` says, in words. -/
structure Right (t s : Table) (f n p q lo j : Nat) : Prop where
  white_le : white s j ≤ n
  black_le : black s j ≤ n
  least : lo ≤ weight s j
  pays : q * (weightAt s (white s j) + weightAt s (black s j)) ≤ p * weight s j
  goes : ∀ r, sat t (f + 2) (root s j) r →
    sat t (f + 2) (rootAt s (bif r 0 then black s j else white s j)) (round r)

theorem right_of_good {t s : Table} {f n p q lo j : Nat} (h : good t s f n p q lo j = true) :
    Right t s f n p q lo j := by
  unfold good at h
  simp only [both_iff, pass_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3,
    Nat.le_of_ble_eq_true h4, fun r hr => ?_⟩
  have k := first_sound h5 r hr
  cases c : r 0 <;> simpa [c] using k

/-- The words of length `m` that the states allow from state `j`, for `d = j + 1`. None for `d = 0`. -/
noncomputable def wordsFrom (s : Table) : Nat → Nat → List (List Bool)
  | _, 0 => []
  | 0, _ + 1 => [[]]
  | m + 1, j + 1 =>
    (wordsFrom s m (white s j)).map (false :: ·) ++ (wordsFrom s m (black s j)).map (true :: ·)

variable {t s : Table} {f n p q lo : Nat}

private theorem alive {d : Nat} {r : Nat → Bool} (h : sat t (f + 2) (rootAt s d) r) :
    ∃ j, d = j + 1 := by
  cases d with
  | zero => exact absurd h (by simp [sat, rootAt, look])
  | succ j => exact ⟨j, rfl⟩

theorem gates_mem (ok : ∀ j < n, Right t s f n p q lo j) : ∀ {m d : Nat} {r : Nat → Bool},
    d ≤ n → sat t (f + 2) (rootAt s d) r → gates m r ∈ wordsFrom s m d
  | 0, d, r, _, h => by
    obtain ⟨j, rfl⟩ := alive h
    simp [gates, wordsFrom]
  | m + 1, d, r, hd, h => by
    obtain ⟨j, rfl⟩ := alive h
    have R := ok j (by omega)
    have g := R.goes r h
    simp only [gates, wordsFrom, List.mem_append, List.mem_map, List.cons.injEq]
    cases c : r 0 with
    | false => exact Or.inl ⟨_, gates_mem ok R.white_le (by simpa [c] using g), rfl, rfl⟩
    | true => exact Or.inr ⟨_, gates_mem ok R.black_le (by simpa [c] using g), rfl, rfl⟩

theorem words_weight (ok : ∀ j < n, Right t s f n p q lo j) : ∀ {m d : Nat}, d ≤ n →
    q ^ m * (lo * (wordsFrom s m d).length) ≤ p ^ m * weightAt s d
  | _, 0, _ => by simp [wordsFrom]
  | 0, j + 1, hd => by
    show 1 * (lo * 1) ≤ 1 * weight s j
    simpa using (ok j (by omega)).least
  | m + 1, j + 1, hd => by
    have R := ok j (by omega)
    have a := words_weight ok (m := m) R.white_le
    have b := words_weight ok (m := m) R.black_le
    simp only [wordsFrom, List.length_append, List.length_map]
    calc q ^ (m + 1) * (lo * ((wordsFrom s m (white s j)).length + (wordsFrom s m (black s j)).length))
        = q * (q ^ m * (lo * (wordsFrom s m (white s j)).length) +
            q ^ m * (lo * (wordsFrom s m (black s j)).length)) := by
          rw [Nat.pow_succ]; simp only [Nat.mul_add]; ac_rfl
      _ ≤ q * (p ^ m * weightAt s (white s j) + p ^ m * weightAt s (black s j)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add a b)
      _ = p ^ m * (q * (weightAt s (white s j) + weightAt s (black s j))) := by
          simp only [Nat.mul_add]; ac_rfl
      _ ≤ p ^ m * (p * weight s j) := Nat.mul_le_mul_left _ R.pays
      _ = p ^ (m + 1) * weightAt s (j + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]; rfl

/-- Any table that passes the check bounds the words of first cells of all rows. -/
theorem gates_count (hn : 0 < n) (ok : ∀ j < n, good t s f n p q lo j = true)
    (start : root s 0 = 1) (m : Nat) :
    ∃ L : List (List Bool),
      (∀ r, gates m r ∈ L) ∧ q ^ m * (lo * L.length) ≤ p ^ m * weight s 0 := by
  have R : ∀ j < n, Right t s f n p q lo j := fun j hj => right_of_good (ok j hj)
  refine ⟨wordsFrom s m 1, fun r => gates_mem R (by omega) ?_, words_weight R (by omega)⟩
  show sat t (f + 2) (root s 0) r
  rw [start]
  exact sat_one t _ r

end Ruliology.CellularAutomata.Rule30GateCover
