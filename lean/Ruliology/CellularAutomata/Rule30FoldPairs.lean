module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Which folds can repeat beside a repeating column of Rule 30

Take a first row with a leftmost black cell; the right half is arbitrary. The fold of column `i` at
distance `d` is the XOR of the cells `i - d` and `i + d`.

One fold, for a column `i` that is eventually periodic, with any period:
* `three_white`: if from some tick on the column has no two white ticks in a row, the fold at distance 3
  is not eventually periodic. The black runs are free.
* `four_white`: if from some tick on every white run has at most four ticks, the fold at distance 4 is
  not eventually periodic. The black runs are free.

Several folds:
* `one_four`, `two_four`, `three_four`: beside every eventually periodic column, the fold at distance 4
  and a fold at distance 1, 2 or 3 are not both eventually periodic.
* `one_three_four`, `two_three_four`: for every column, without any assumption on it, the folds at the
  distances 1, 3, 4 are not all eventually periodic, and neither are those at 2, 3, 4.

**Proof.** Read two rows on the cells `i - 4, …, i + 6`. Say that they agree if the cells
`i - 4, …, i + 4` are equal (`i - 3, …, i + 3` for `three_white`). Let two rows run with the same column
and the same folds. If they agree at two ticks, they agree at all ticks between (`between`). For this,
one closed set of pairs of rows is listed: the pairs that do not agree now but can still come to agree.
One tick back, a listed pair comes from listed pairs only (`closed`), and an agreeing pair comes from an agreeing or a listed pair
(`open'`). So a listed pair was never in agreement before. The earlier row is solved from the later one
from right to left, because the rule is an XOR in its left cell; its two last cells are free.

Now let the data have period `P`. There are finitely many rows on nine cells, so for one lag `l * P` the
rows at `t` and `t + l * P` agree for infinitely many `t`. Hence they agree at all late ticks, and the
columns `i` and `i + 1` repeat, against Jen's theorem.

The set of pairs is stored as an automaton that reads both rows from the right. The checks visit a few
ten thousand states and are run by the kernel.

**In the kit already.** `Rule30MirrorPairs` shows for the center column of one black cell that the folds at
1, 2, 3, 4 are not all eventually periodic; three of them suffice here, for every column of every such
row. For the folds at 3 and 4 beside the center of one black cell see also `Rule30Orbit.MirrorRanks`.
`Rule30EvenRunsFold` and `Rule30SourceArrivals.shell_aperiodic` treat the fold at distance 2 beside
special columns. For Rule 90 the statements about several folds are false: from one black cell the center
and all its folds are finally white.

The theorems do not exclude any column. With white runs of five ticks for `four_white`, or of two ticks for
`three_white`, agreeing rows can separate and meet again on these cells; those columns are open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30FoldPairs

open Rule30Jen Rule30Realization

set_option autoImplicit false

/-! ### Automata that read two rows from the right -/

/-- Tables of an automaton: entry `4 * state + letter` of table `n`, with 12 binary digits. State `0`
is dead, state `1` is the start. The state after the last cell is a set of numbers. -/
def look (A : List Nat) (n s : Nat) (a b : Bool) : Nat :=
  match s with
  | 0 => 0
  | s + 1 => Nat.mod (Nat.shiftRight (A.getD n 0)
      (Nat.mul 12 (Nat.add (Nat.mul 4 (s + 1)) (Nat.add (bif a then 2 else 0) (bif b then 1 else 0))))) 4096

/-- The state after the places `0, …, n - 1` of two rows. -/
def state (A : List Nat) (r s : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => look A n (state A r s n) (r n) (s n)

/-- Pass a number on in normal form, so that the kernel meets the same term again. -/
def evalN (n : Nat) (f : Nat → Bool) : Bool := match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

def evalB (b : Bool) (f : Bool → Bool) : Bool := match b with
  | true => f true
  | false => f false

theorem evalN_eq (n : Nat) (f : Nat → Bool) : evalN n f = f n := by cases n <;> rfl
theorem evalB_eq (b : Bool) (f : Bool → Bool) : evalB b f = f b := by cases b <;> rfl

def all4 (f : Bool → Bool → Bool) : Bool :=
  f false false && (f false true && (f true false && (f true true && true)))

theorem all4_get {f : Bool → Bool → Bool} (h : all4 f = true) (a b : Bool) : f a b = true := by
  simp only [all4, Bool.and_eq_true] at h
  cases a <;> cases b
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

/-- What two compared rows share: the column (`col`) and the folds at the distances `folds`. The white
runs of the column have at most `run` ticks (`run = 0`: no condition). Two rows agree if they are equal
up to distance `4 - edge` from the column. -/
structure Mode where
  col : Bool
  folds : List Nat
  run : Nat
  edge : Nat

/-- The rows cannot belong to the mode, seen at place `n`: `u` is the cell there, `D` lists the
differences at the places `n, …, 0`. Place `6` is the column, whose color is `c`. -/
def cut (m : Mode) (c : Bool) (n : Nat) (u : Bool) (D : List Bool) : Bool :=
  (Nat.beq n 6 && (xor c u || (m.col && D.getD 0 false))) ||
    m.folds.any fun k => Nat.beq n (6 + k) && xor (D.getD 0 false) (D.getD (2 * k) false)

/-- The rows agree. -/
def near (m : Mode) (D : List Bool) : Bool := !((D.drop m.edge).take (9 - 2 * m.edge)).any id

/-- The distance to the next black tick one tick earlier. -/
def tag (m : Mode) (c : Bool) (a : Nat) : Nat := bif Nat.beq m.run 0 || c then 0 else a + 1

/-- Every number `a` of the set `i` is carried to the set `s`. -/
def carry (m : Mode) (same : Bool) (c : Bool) (D : List Bool) (i s : Nat) : Bool :=
  [0, 1, 2, 3, 4, 5, 6, 7].all fun a => !i.testBit a || (Nat.blt m.run (tag m c a) ||
    bif near m D then same else s.testBit (tag m c a))

/-- `I` reads the later rows and `S` the earlier rows, one place ahead. The earlier cells are solved
from the later ones. `a, b` and `a', b'` are the last two earlier cells of each row. -/
def go (I S : List Nat) (m : Mode) (same c : Bool) :
    Nat → Nat → Nat → Nat → Bool → Bool → Bool → Bool → List Bool → Bool
  | 0, n, i, s, _, _, _, _, D => all4 fun z w => evalN (look I n i z w) fun j => carry m same c D j s
  | k + 1, n, i, s, a, b, a', b', D => Nat.beq i 0 || all4 fun z w =>
      evalB (xor z (a || b)) fun u => evalB (xor w (a' || b')) fun v => evalB (xor u v) fun d =>
        cut m c (n + 1) u (d :: D) || evalN (look I n i z w) fun j =>
          evalN (look S (n + 1) s u v) fun q => go I S m same c k (n + 1) j q u a v a' (d :: D)

def start (I S : List Nat) (m : Mode) (same c : Bool) : Bool :=
  all4 fun b b' => all4 fun a a' => all4 fun z w =>
    ((b && !xor z a) || (b' && !xor w a')) || evalN (look I 0 1 z w) fun i =>
      evalN (look S 1 (look S 0 1 b b') a a') fun s =>
        evalB (xor a a') fun d => evalB (xor b b') fun e => go I S m same c 9 1 i s a b a' b' [d, e]

/-! ### One tick back -/

/-- `r'` is the row after `r`. Places are counted from the right, so place `n + 1` is the left
neighbor of place `n`. -/
def Step (r r' : Nat → Bool) : Prop := ∀ n, r' (n + 1) = rule (r (n + 2)) (r (n + 1)) (r n)

/-- The first place: its right neighbor is not seen. -/
def Edge (r r' : Nat → Bool) : Prop := r 0 = true → r' 0 = !r 1

theorem solve {r r' : Nat → Bool} (h : Step r r') (n : Nat) :
    xor (r' (n + 1)) (r (n + 1) || r n) = r (n + 2) := by
  rw [h n, rule]; cases r (n + 2) <;> cases r (n + 1) <;> cases r n <;> rfl

/-- The differences at the places `n, …, 0`. -/
def diff (r s : Nat → Bool) : Nat → List Bool
  | 0 => [xor (r 0) (s 0)]
  | n + 1 => xor (r (n + 1)) (s (n + 1)) :: diff r s n

theorem state_dead (A : List Nat) (r s : Nat → Bool) {n : Nat} (h : state A r s n = 0) :
    ∀ k, state A r s (n + k) = 0
  | 0 => h
  | k + 1 => by rw [← Nat.add_assoc, state, state_dead A r s h k]; rfl

theorem go_sound {I S : List Nat} {m : Mode} {same c : Bool} {r r' s s' : Nat → Bool}
    (hr : Step r r') (hs : Step s s')
    (free : ∀ n, 1 ≤ n → n < 10 → cut m c (n + 1) (r (n + 1)) (diff r s (n + 1)) = false)
    (live : state I r' s' 11 ≠ 0) :
    ∀ k n, n + 1 + k = 10 → go I S m same c k (n + 1) (state I r' s' (n + 1)) (state S r s (n + 2))
      (r (n + 1)) (r n) (s (n + 1)) (s n) (diff r s (n + 1)) = true →
      carry m same c (diff r s 10) (state I r' s' 11) (state S r s 11) = true
  | 0, n, hn, h => by
    have hn : n = 9 := by omega
    subst hn
    have := all4_get h (r' 10) (s' 10)
    rwa [evalN_eq] at this
  | k + 1, n, hn, h => by
    have alive : Nat.beq (state I r' s' (n + 1)) 0 = false := by
      cases e : Nat.beq (state I r' s' (n + 1)) 0
      · rfl
      · have := state_dead I r' s' (Nat.eq_of_beq_eq_true e) (11 - (n + 1))
        rw [show n + 1 + (11 - (n + 1)) = 11 by omega] at this
        exact absurd this live
    rw [go, alive, Bool.false_or] at h
    have h := all4_get h (r' (n + 1)) (s' (n + 1))
    rw [evalB_eq, evalB_eq, evalB_eq, solve hr, solve hs] at h
    have f := free (n + 1) (by omega) (by omega)
    rw [diff] at f
    rw [f, Bool.false_or, evalN_eq, evalN_eq] at h
    exact go_sound hr hs free live k (n + 1) (by omega) h

theorem start_sound {I S : List Nat} {m : Mode} {same c : Bool} {r r' s s' : Nat → Bool}
    (h : start I S m same c = true) (hr : Step r r') (hs : Step s s') (er : Edge r r')
    (es : Edge s s')
    (free : ∀ n, 1 ≤ n → n < 10 → cut m c (n + 1) (r (n + 1)) (diff r s (n + 1)) = false)
    (live : state I r' s' 11 ≠ 0) :
    carry m same c (diff r s 10) (state I r' s' 11) (state S r s 11) = true := by
  have h := all4_get (all4_get (all4_get h (r 0) (s 0)) (r 1) (s 1)) (r' 0) (s' 0)
  have z1 : (r 0 && !xor (r' 0) (r 1)) = false := by
    cases e : r 0
    · rfl
    · rw [er e]; cases r 1 <;> rfl
  have z2 : (s 0 && !xor (s' 0) (s 1)) = false := by
    cases e : s 0
    · rfl
    · rw [es e]; cases s 1 <;> rfl
  simp only [z1, z2, Bool.false_or, evalN_eq, evalB_eq] at h
  exact go_sound hr hs free live 9 0 rfl h

/-! ### The distance to the next black tick -/

/-- The next black tick of `c` from `t` on is `t + a`, and `a ≤ w`. For `w = 0` only `a = 0`. -/
def Gap (w : Nat) (c : Nat → Bool) (t a : Nat) : Prop :=
  a ≤ w ∧ (0 < w → c (t + a) = true ∧ ∀ k, k < a → c (t + k) = false)

theorem gap_exists {w : Nat} {c : Nat → Bool} {t : Nat}
    (h : 0 < w → ∃ k, k ≤ w ∧ c (t + k) = true) : ∃ a, Gap w c t a := by
  rcases Nat.eq_zero_or_pos w with e | e
  · exact ⟨0, by omega, fun h => by omega⟩
  · obtain ⟨k, hk, hc⟩ := h e
    have least : ∀ n, (∃ k, k ≤ n ∧ c (t + k) = true) →
        ∃ a, a ≤ n ∧ c (t + a) = true ∧ ∀ k, k < a → c (t + k) = false := by
      intro n
      induction n with
      | zero =>
        rintro ⟨k, hk, hc⟩
        have : k = 0 := by omega
        subst this
        exact ⟨0, Nat.le_refl 0, hc, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | succ n ih =>
        rintro ⟨k, hk, hc⟩
        by_cases e : ∃ k, k ≤ n ∧ c (t + k) = true
        · obtain ⟨a, ha, h⟩ := ih e
          exact ⟨a, by omega, h⟩
        · refine ⟨k, hk, hc, fun j hj => ?_⟩
          cases f : c (t + j)
          · rfl
          · exact absurd ⟨j, by omega, f⟩ e
    obtain ⟨a, ha, h⟩ := least w ⟨k, hk, hc⟩
    exact ⟨a, ha, fun _ => h⟩

theorem gap_back {w : Nat} {c : Nat → Bool} {t a : Nat} (g : Gap w c (t + 1) a)
    (h : 0 < w → ∃ k, k ≤ w ∧ c (t + k) = true) :
    Gap w c t (if w = 0 ∨ c t = true then 0 else a + 1) := by
  obtain ⟨hw, g⟩ := g
  by_cases e : w = 0 ∨ c t = true
  · rw [ite_eq_left e]
    refine ⟨Nat.zero_le _, fun hp => ⟨?_, fun k hk => absurd hk (Nat.not_lt_zero k)⟩⟩
    rcases e with e | e
    · omega
    · exact e
  · rw [ite_eq_right e]
    have hp : 0 < w := by
      rcases Nat.eq_zero_or_pos w with z | z
      · exact absurd (Or.inl z) e
      · exact z
    have b : c t = false := by
      cases f : c t
      · rfl
      · exact absurd (Or.inr f) e
    obtain ⟨g1, g2⟩ := g hp
    have low : ∀ k, k < a + 1 → c (t + k) = false := by
      intro k hk
      cases k with
      | zero => exact b
      | succ k =>
        have := g2 k (by omega)
        rwa [show t + 1 + k = t + (k + 1) by omega] at this
    refine ⟨?_, fun _ => ⟨by rwa [show t + (a + 1) = t + 1 + a by omega], low⟩⟩
    obtain ⟨k, hk, hc⟩ := h hp
    by_cases l : k < a + 1
    · rw [low k l] at hc; cases hc
    · omega

/-! ### Between two ticks of agreement -/

/-- The rows agree up to distance `4 - edge` from the column. -/
def Agree (m : Mode) (r s : Nat → Bool) : Prop := ∀ n, 2 + m.edge ≤ n → n ≤ 10 - m.edge → r n = s n

theorem near_iff {m : Mode} (he : m.edge ≤ 1) (r s : Nat → Bool) :
    near m (diff r s 10) = true ↔ Agree m r s := by
  have z : m.edge = 0 ∨ m.edge = 1 := by omega
  constructor
  · intro h n h1 h2
    have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases z with z | z <;> rw [z] at h1 h2 <;> simp [near, diff, z] at h <;>
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | simp [h]
  · intro h
    rcases z with z | z <;> rw [Agree, z] at h
    · simp [near, diff, z, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10]
    · simp [near, diff, z, h 3, h 4, h 5, h 6, h 7, h 8, h 9]

/-- What two rows of a mode share. -/
def Ok (m : Mode) (r s : Nat → Bool) : Prop :=
  (m.col = true → r 6 = s 6) ∧
    ∀ k, k ∈ m.folds → xor (r (6 + k)) (r (6 - k)) = xor (s (6 + k)) (s (6 - k))

theorem diff_getD (r s : Nat → Bool) : ∀ n j, j ≤ n →
    (diff r s n).getD j false = xor (r (n - j)) (s (n - j))
  | 0, 0, _ => rfl
  | n + 1, 0, _ => rfl
  | n + 1, j + 1, h => by
    rw [diff, List.getD_cons_succ, diff_getD r s n j (by omega), show n + 1 - (j + 1) = n - j by omega]

theorem not_cut {m : Mode} (hk : ∀ k, k ∈ m.folds → k ≤ 4) {r s : Nat → Bool} (o : Ok m r s)
    (n : Nat) : cut m (r 6) (n + 1) (r (n + 1)) (diff r s (n + 1)) = false := by
  have swap : ∀ a b c d : Bool, xor a b = xor c d → xor (xor a c) (xor b d) = false := by decide
  rw [cut, Bool.or_eq_false_iff]
  constructor
  · cases e : Nat.beq (n + 1) 6
    · rfl
    · have e := Nat.eq_of_beq_eq_true e
      rw [e, diff_getD r s 6 0 (by omega)]
      cases c : m.col
      · simp
      · simp [o.1 c]
  · rw [List.any_eq_false]
    intro k hkm
    have h4 := hk k hkm
    cases e : Nat.beq (n + 1) (6 + k)
    · simp
    · have e := Nat.eq_of_beq_eq_true e
      rw [e, diff_getD r s _ 0 (by omega), diff_getD r s _ (2 * k) (by omega),
        show 6 + k - 2 * k = 6 - k by omega, Nat.sub_zero, swap _ _ _ _ (o.2 k hkm)]
      simp

/-- The finite checks for one mode: `S` reads the pairs of rows that do not agree but can still come
to agree, `I` reads the pairs that agree. -/
structure Checked (m : Mode) (I S : List Nat) : Prop where
  closed : (start S S m false false && (start S S m false true && true)) = true
  open' : (start I S m true false && (start I S m true true && true)) = true
  agree : ∀ r s, Agree m r s → ∀ a, a ≤ m.run → (0 < m.run → (r 6 = true ↔ a = 0)) →
    (state I r s 11).testBit a = true
  folds : ∀ k, k ∈ m.folds → k ≤ 4
  run : m.run < 8
  edge : m.edge ≤ 1

section
variable {m : Mode} {I S : List Nat}

theorem carry_get {same c : Bool} {D : List Bool} {i s a : Nat} (h : carry m same c D i s = true)
    (ha : a < 8) (hi : i.testBit a = true) (ht : tag m c a ≤ m.run) :
    (bif near m D then same else s.testBit (tag m c a)) = true := by
  rw [carry, List.all_eq_true] at h
  have := h a (by
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have b : Nat.blt m.run (tag m c a) = false := by
    cases e : Nat.blt m.run (tag m c a)
    · rfl
    · have := Nat.le_of_ble_eq_true e
      omega
  rwa [hi, b, Bool.not_true, Bool.false_or, Bool.false_or] at this

theorem tag_eq (c : Bool) (a : Nat) :
    tag m c a = if m.run = 0 ∨ c = true then 0 else a + 1 := by
  rw [tag]
  cases e : Nat.beq m.run 0
  · have : ¬ m.run = 0 := fun h => by rw [h] at e; cases e
    cases c <;> simp [this]
  · simp [Nat.eq_of_beq_eq_true e]

/-- Two rows with the same data that agree at `t₀` and at `u` agree at all ticks between. -/
theorem between (h : Checked m I S) {f g : Nat → Nat → Bool}
    (hf : ∀ t, Step (f t) (f (t + 1)) ∧ Edge (f t) (f (t + 1)))
    (hg : ∀ t, Step (g t) (g (t + 1)) ∧ Edge (g t) (g (t + 1))) {t₀ u : Nat}
    (o : ∀ t, t₀ ≤ t → Ok m (f t) (g t))
    (w : 0 < m.run → ∀ t, t₀ ≤ t → ∃ k, k ≤ m.run ∧ f (t + k) 6 = true)
    (h₀ : Agree m (f t₀) (g t₀)) (hu : Agree m (f u) (g u)) :
    ∀ t, t₀ ≤ t → t ≤ u → Agree m (f t) (g t) := by
  let P : Nat → Prop := fun t => near m (diff (f t) (g t) 10) = false ∧
    ∃ a, Gap m.run (fun t => f t 6) t a ∧ (state S (f t) (g t) 11).testBit a = true
  -- one tick back from a pair that `J` reads
  have back : ∀ {J : List Nat} {same : Bool}, start J S m same false = true →
      start J S m same true = true → ∀ t, t₀ ≤ t → ∀ a, Gap m.run (fun t => f t 6) (t + 1) a →
      (state J (f (t + 1)) (g (t + 1)) 11).testBit a = true →
      ∃ b, Gap m.run (fun t => f t 6) t b ∧ (bif near m (diff (f t) (g t) 10) then same
        else (state S (f t) (g t) 11).testBit b) = true := by
    intro J same h0 h1 t ht a ga l
    have gb := gap_back ga fun hp => w hp t ht
    have hs : start J S m same (f t 6) = true := by
      cases f t 6
      · exact h0
      · exact h1
    have live : state J (f (t + 1)) (g (t + 1)) 11 ≠ 0 := by
      intro z
      rw [z, Nat.zero_testBit] at l
      cases l
    have c := start_sound hs (hf t).1 (hg t).1 (hf t).2 (hg t).2
      (fun n _ _ => not_cut h.folds (o t ht) n) live
    have a8 : a < 8 := Nat.lt_of_le_of_lt ga.1 h.run
    have c := carry_get c a8 l (by rw [tag_eq]; exact gb.1)
    rw [tag_eq] at c
    exact ⟨_, gb, c⟩
  have hc := h.closed
  have ho := h.open'
  simp only [Bool.and_true, Bool.and_eq_true] at hc ho
  have down : ∀ t, t₀ ≤ t → P (t + 1) → P t := by
    rintro t ht ⟨-, a, ga, l⟩
    obtain ⟨b, gb, c⟩ := back hc.1 hc.2 t ht a ga l
    cases n : near m (diff (f t) (g t) 10)
    · rw [n] at c; exact ⟨n, b, gb, c⟩
    · rw [n] at c; cases c
  have first : ∀ t, t₀ ≤ t → Agree m (f (t + 1)) (g (t + 1)) → ¬ Agree m (f t) (g t) → P t := by
    intro t ht n d
    have d : near m (diff (f t) (g t) 10) = false := by
      cases e : near m (diff (f t) (g t) 10)
      · rfl
      · exact absurd ((near_iff h.edge _ _).1 e) d
    obtain ⟨a, ga⟩ := gap_exists (c := fun t => f t 6) (t := t + 1) fun hp => w hp (t + 1) (by omega)
    have l := h.agree _ _ n a ga.1 fun hp => by
      obtain ⟨g1, g2⟩ := ga.2 hp
      constructor
      · intro e
        by_cases z : 0 < a
        · have k : f (t + 1 + 0) 6 = false := g2 0 z
          rw [Nat.add_zero, e] at k
          cases k
        · omega
      · rintro rfl
        exact g1
    obtain ⟨b, gb, c⟩ := back ho.1 ho.2 t ht a ga l
    rw [d] at c
    exact ⟨d, b, gb, c⟩
  have no : ∀ n, ¬ P (t₀ + n) := by
    intro n
    induction n with
    | zero =>
      rintro ⟨d, -⟩
      rw [Nat.add_zero, (near_iff h.edge _ _).2 h₀] at d
      cases d
    | succ n ih => exact fun p => ih (down _ (by omega) p)
  have all : ∀ n t, t₀ ≤ t → t + n = u → Agree m (f t) (g t) := by
    intro n
    induction n with
    | zero => intro t _ e; rw [Nat.add_zero] at e; rw [e]; exact hu
    | succ n ih =>
      intro t ht e
      by_cases d : Agree m (f t) (g t)
      · exact d
      · have := no (t - t₀)
        rw [show t₀ + (t - t₀) = t by omega] at this
        exact absurd (first t ht (ih (t + 1) (by omega) (by omega)) d) this
  exact fun t ht hu => all (u - t) t ht (by omega)

end

/-- One of finitely many lags occurs from every tick on. -/
theorem often {Q : Nat → Nat → Prop} : ∀ K, (∀ N, ∃ t l, N ≤ t ∧ l < K ∧ Q l t) →
    ∃ l, ∀ N, ∃ t, N ≤ t ∧ Q l t
  | 0, h => by obtain ⟨_, l, _, hl, _⟩ := h 0; omega
  | K + 1, h => by
    by_cases e : ∀ N, ∃ t, N ≤ t ∧ Q K t
    · exact ⟨K, e⟩
    · obtain ⟨M, hM⟩ := Classical.not_forall.1 e
      refine often K fun N => ?_
      obtain ⟨t, l, ht, hl, q⟩ := h (max N M)
      refine ⟨t, l, by omega, ?_, q⟩
      by_cases k : l = K
      · subst k; exact absurd ⟨t, by omega, q⟩ hM
      · omega

/-! ### The theorem behind all statements -/

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

theorem not_all {m : Mode} {I S : List Nat} (h : Checked m I S) (i : Int) {R P : Nat} (hP : 0 < P)
    (hc : m.col = true → ∀ t, R ≤ t → evol x (t + P) i = evol x t i)
    (hF : ∀ k : Nat, k ∈ m.folds → ∀ t, R ≤ t →
      xor (evol x (t + P) (i - k)) (evol x (t + P) (i + k)) =
        xor (evol x t (i - k)) (evol x t (i + k)))
    (hw : 0 < m.run → ∀ t, R ≤ t → ∃ k, k ≤ m.run ∧ evol x (t + k) i = true) : False := by
  let f : Nat → Nat → Bool := fun t n => evol x t (i + 6 - n)
  have step : ∀ t, Step (f t) (f (t + 1)) ∧ Edge (f t) (f (t + 1)) := by
    intro t
    constructor
    · intro n
      show rule (evol x t (i + 6 - ((n + 1 : Nat) : Int) - 1)) (evol x t (i + 6 - ((n + 1 : Nat) : Int)))
        (evol x t (i + 6 - ((n + 1 : Nat) : Int) + 1)) = _
      rw [show i + 6 - ((n + 1 : Nat) : Int) - 1 = i + 6 - ((n + 2 : Nat) : Int) by omega,
        show i + 6 - ((n + 1 : Nat) : Int) + 1 = i + 6 - (n : Int) by omega]
    · intro e
      show rule (evol x t (i + 6 - ((0 : Nat) : Int) - 1)) (evol x t (i + 6 - ((0 : Nat) : Int)))
        (evol x t (i + 6 - ((0 : Nat) : Int) + 1)) = _
      have e : evol x t (i + 6 - ((0 : Nat) : Int)) = true := e
      rw [e, show i + 6 - ((0 : Nat) : Int) - 1 = i + 6 - ((1 : Nat) : Int) by omega]
      show xor (f t 1) (true || _) = !f t 1
      simp
  have f6 : ∀ t, f t 6 = evol x t i := fun t => by
    show evol x t (i + 6 - 6) = _
    rw [show i + 6 - 6 = i by omega]
  have good : ∀ l t, R ≤ t → Ok m (f t) (f (t + l * P)) := by
    intro l t ht
    constructor
    · intro e
      rw [f6, f6]
      exact (periodic_mul (f := fun t => evol x t i) (hc e) l t ht).symm
    · intro k hkm
      have h4 := h.folds k hkm
      have cells : ∀ t, xor (f t (6 + k)) (f t (6 - k)) =
          xor (evol x t (i - k)) (evol x t (i + k)) := by
        intro t
        show xor (evol x t (i + 6 - ((6 + k : Nat) : Int))) (evol x t (i + 6 - ((6 - k : Nat) : Int))) = _
        rw [show i + 6 - ((6 + k : Nat) : Int) = i - k by omega,
          show i + 6 - ((6 - k : Nat) : Int) = i + k by omega]
      rw [cells, cells]
      exact (periodic_mul (f := fun t => xor (evol x t (i - k)) (evol x t (i + k)))
        (hF k hkm) l t ht).symm
  obtain ⟨l, hl⟩ := often (Q := fun l t => R ≤ t ∧ 0 < l ∧ Agree m (f t) (f (t + l * P)))
    (2 ^ 9 + 1) fun N => by
      obtain ⟨a, b, hab, hb, e⟩ := pigeonhole 9 (fun n =>
        (List.range 9).map fun j => f (max N R + n * P) (j + 2)) fun _ => by simp
      refine ⟨max N R + a * P, b - a, by omega, by omega, by omega, by omega, fun n h1 h2 => ?_⟩
      rw [show max N R + a * P + (b - a) * P = max N R + b * P by
        rw [Nat.add_assoc, ← Nat.add_mul]; congr 2; omega]
      have := congrArg (fun l => l.getD (n - 2) false) e
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show n - 2 < 9 by omega), Option.map_some, Option.getD_some] at this
      rwa [show n - 2 + 2 = n by omega] at this
  obtain ⟨t₀, -, h₀, pos, e₀⟩ := hl 0
  have all : ∀ t, t₀ ≤ t → Agree m (f t) (f (t + l * P)) := by
    intro t ht
    obtain ⟨u, hu, _, _, e⟩ := hl t
    exact between h (f := f) (g := fun t => f (t + l * P)) step
      (fun t => by rw [show t + 1 + l * P = t + l * P + 1 by omega]; exact step _)
      (fun t ht => good l t (by omega))
      (fun hp t ht => by
        obtain ⟨k, hk, h⟩ := hw hp t (by omega)
        exact ⟨k, hk, (f6 _).trans h⟩) e₀ e t ht hu
  have hL : 0 < l * P := Nat.mul_pos pos hP
  refine Rule30FiniteConfigs.not_adjacent hlo hzero i ⟨t₀, l * P, hL, fun t ht => ?_⟩
    ⟨t₀, l * P, hL, fun t ht => ?_⟩
  · have := all t ht 6 (by have := h.edge; omega) (by have := h.edge; omega)
    rw [f6, f6] at this
    exact this.symm
  · have := all t ht 5 (by have := h.edge; omega) (by have := h.edge; omega)
    have f5 : ∀ t, f t 5 = evol x t (i + 1) := fun t => by
      show evol x t (i + 6 - 5) = _
      rw [show i + 6 - 5 = i + 1 by omega]
    rw [f5, f5] at this
    exact this.symm

end

/-! ### The statements -/

theorem common_three {f g h : Nat → Bool} (hf : EventuallyPeriodic f) (hg : EventuallyPeriodic g)
    (hh : EventuallyPeriodic h) : ∃ R P : Nat, 0 < P ∧ (∀ t, R ≤ t → f (t + P) = f t) ∧
      (∀ t, R ≤ t → g (t + P) = g t) ∧ ∀ t, R ≤ t → h (t + P) = h t := by
  obtain ⟨S, P, hP, a, b⟩ := common_period hf hg
  obtain ⟨R, Q, hQ, c⟩ := hh
  refine ⟨max S R, P * Q, Nat.mul_pos hP hQ, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Nat.mul_comm]; exact periodic_mul a Q t (by omega)
  · rw [Nat.mul_comm]; exact periodic_mul b Q t (by omega)
  · exact periodic_mul c P t (by omega)

/-- The XOR of the cells at distance `d` to the left and to the right of column `i`. -/
def mirror (x : Int → Bool) (i : Int) (d : Nat) (t : Nat) : Bool :=
  xor (evol x t (i - d)) (evol x t (i + d))

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

theorem pair {I S : List Nat} {d : Nat} (h : Checked ⟨true, [d, 4], 0, 0⟩ I S) (i : Int)
    (hc : EventuallyPeriodic fun t => evol x t i) (h4 : EventuallyPeriodic (mirror x i 4)) :
    ¬ EventuallyPeriodic (mirror x i d) := by
  intro g
  obtain ⟨R, P, hP, a, b, c⟩ := common_three hc h4 g
  refine not_all hlo hzero h i (R := R) hP (fun _ => a) (fun k hk => ?_) (fun h => absurd h (Nat.lt_irrefl 0))
  have : k = d ∨ k = 4 := by simpa using hk
  rcases this with rfl | rfl
  · exact c
  · exact b

theorem triple {I S : List Nat} {d : Nat} (h : Checked ⟨false, [d, 3, 4], 0, 0⟩ I S) (i : Int) :
    ¬ (EventuallyPeriodic (mirror x i d) ∧ EventuallyPeriodic (mirror x i 3) ∧
      EventuallyPeriodic (mirror x i 4)) := by
  rintro ⟨g, h3, h4⟩
  obtain ⟨R, P, hP, a, b, c⟩ := common_three g h3 h4
  refine not_all hlo hzero h i (R := R) hP (fun h => by cases h) (fun k hk => ?_)
    (fun h => absurd h (Nat.lt_irrefl 0))
  have : k = d ∨ k = 3 ∨ k = 4 := by simpa using hk
  rcases this with rfl | rfl | rfl
  · exact a
  · exact b
  · exact c

theorem single {I S : List Nat} {d w e : Nat} (h : Checked ⟨true, [d], w, e⟩ I S) (i : Int)
    (hc : EventuallyPeriodic fun t => evol x t i)
    (hw : ∃ R, ∀ t, R ≤ t → ∃ k, k ≤ w ∧ evol x (t + k) i = true) :
    ¬ EventuallyPeriodic (mirror x i d) := by
  intro g
  obtain ⟨S, P, hP, a, b⟩ := common_period hc g
  obtain ⟨R, hR⟩ := hw
  refine not_all hlo hzero h i (R := max S R) hP (fun _ t ht => a t (by omega)) (fun k hk => ?_)
    (fun _ t ht => hR t (by omega))
  have : k = d := by simpa using hk
  subst this
  exact fun t ht => b t (by omega)

end

/-! ### The tables -/

/-- Pairs of rows that agree, with the distances to the next black tick; white runs of at most 4 ticks. -/
def same4 : List Nat :=
  [0x1001001001000000000000,
    0x1001001001000000000000,
    0x1000000001000000000000,
    0x1000000001000000000000,
    0x1000000001000000000000,
    0x1000000001000000000000,
    0x2000000001000000000000,
    0x2000000002001000000001000000000000,
    0x2000000002001000000001000000000000,
    0x2000000002001000000001000000000000,
    0x100000000101e00000001e000000000000]

theorem same4_agree (r s : Nat → Bool) (h : Agree ⟨true, [], 0, 0⟩ r s) (a : Nat) (ha : a ≤ 4)
    (hb : 0 < 4 → (r 6 = true ↔ a = 0)) : (state same4 r s 11).testBit a = true := by
  have e2 : ∀ a b c d : Bool, look same4 1 (look same4 0 1 a b) c d = 1 := by decide +kernel
  have e6 : ∀ a b c d e : Bool, look same4 6 (look same4 5 (look same4 4 (look same4 3
      (look same4 2 1 a a) b b) c c) d d) e e = bif e then 2 else 1 := by decide +kernel
  have e11 : ∀ a b c d e : Bool, look same4 10 (look same4 9 (look same4 8 (look same4 7
      (bif e then 2 else 1) a a) b b) c c) d d = bif e then 1 else 30 := by decide +kernel
  have h : ∀ n, 2 ≤ n → n ≤ 10 → r n = s n := h
  simp only [state]
  rw [e2, ← h 2 (by omega) (by omega), ← h 3 (by omega) (by omega), ← h 4 (by omega) (by omega),
    ← h 5 (by omega) (by omega), ← h 6 (by omega) (by omega), e6, ← h 7 (by omega) (by omega),
    ← h 8 (by omega) (by omega), ← h 9 (by omega) (by omega), ← h 10 (by omega) (by omega), e11]
  have hb := hb (by omega)
  cases e : r 6
  · have : a ≠ 0 := fun z => by rw [hb.2 z] at e; cases e
    have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  · have : a = 0 := hb.1 e
    subst this
    rfl

/-- Pairs of rows that agree up to distance three, with the distances to the next black tick; white runs of one tick -/
def same1 : List Nat :=
  [0x1001001001000000000000,
    0x1001001001000000000000,
    0x1001001001000000000000,
    0x1000000001000000000000,
    0x1000000001000000000000,
    0x1000000001000000000000,
    0x2000000001000000000000,
    0x2000000002001000000001000000000000,
    0x2000000002001000000001000000000000,
    0x2000000002001000000001000000000000,
    0x1001001001002002002002000000000000]

theorem same1_agree (r s : Nat → Bool) (h : Agree ⟨true, [], 1, 1⟩ r s) (a : Nat) (ha : a ≤ 1)
    (hb : 0 < 1 → (r 6 = true ↔ a = 0)) : (state same1 r s 11).testBit a = true := by
  have e3 : ∀ a b c d e f : Bool, look same1 2 (look same1 1 (look same1 0 1 a b) c d) e f = 1 := by
    decide +kernel
  have e6 : ∀ b c d e : Bool, look same1 6 (look same1 5 (look same1 4 (look same1 3 1 b b) c c) d d)
      e e = bif e then 2 else 1 := by decide +kernel
  have e11 : ∀ a b c d d' e : Bool, look same1 10 (look same1 9 (look same1 8 (look same1 7
      (bif e then 2 else 1) a a) b b) c c) d d' = bif e then 1 else 2 := by decide +kernel
  have h : ∀ n, 3 ≤ n → n ≤ 9 → r n = s n := h
  simp only [state]
  rw [e3, ← h 3 (by omega) (by omega), ← h 4 (by omega) (by omega), ← h 5 (by omega) (by omega),
    ← h 6 (by omega) (by omega), e6, ← h 7 (by omega) (by omega), ← h 8 (by omega) (by omega),
    ← h 9 (by omega) (by omega), e11]
  have hb := hb (by omega)
  cases e : r 6
  · have : a ≠ 0 := fun z => by rw [hb.2 z] at e; cases e
    have : a = 1 := by omega
    subst this
    rfl
  · have : a = 0 := hb.1 e
    subst this
    rfl

/-- Pairs of rows that agree. -/
def same0 : List Nat :=
  [0x1001001001000000000000,
    0x1001001001000000000000,
    0x1000000001000000000000,
    0x1000000001000000000000,
    0x1000000001000000000000,
    0x1000000001000000000000,
    0x2000000001000000000000,
    0x2000000002001000000001000000000000,
    0x2000000002001000000001000000000000,
    0x2000000002001000000001000000000000,
    0x1000000001001000000001000000000000]

theorem same0_agree (r s : Nat → Bool) (h : Agree ⟨true, [], 0, 0⟩ r s) (a : Nat) (ha : a ≤ 0)
    (hb : 0 < 0 → (r 6 = true ↔ a = 0)) : (state same0 r s 11).testBit a = true := by
  have e2 : ∀ a b c d : Bool, look same0 1 (look same0 0 1 a b) c d = 1 := by decide +kernel
  have e6 : ∀ a b c d e : Bool, look same0 6 (look same0 5 (look same0 4 (look same0 3
      (look same0 2 1 a a) b b) c c) d d) e e = bif e then 2 else 1 := by decide +kernel
  have e11 : ∀ a b c d e : Bool, look same0 10 (look same0 9 (look same0 8 (look same0 7
      (bif e then 2 else 1) a a) b b) c c) d d = bif e then 1 else 1 := by decide +kernel
  have h : ∀ n, 2 ≤ n → n ≤ 10 → r n = s n := h
  simp only [state]
  rw [e2, ← h 2 (by omega) (by omega), ← h 3 (by omega) (by omega), ← h 4 (by omega) (by omega),
    ← h 5 (by omega) (by omega), ← h 6 (by omega) (by omega), e6, ← h 7 (by omega) (by omega),
    ← h 8 (by omega) (by omega), ← h 9 (by omega) (by omega), ← h 10 (by omega) (by omega), e11]
  have : a = 0 := by omega
  subst this
  cases r 6 <;> rfl

/-- Pairs that do not agree but can come to agree: the column with white runs of at most four ticks and the fold at 4. -/
def apart4w4 : List Nat :=
  [0x4003002001000000000000,
    0x1000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x3102701b00d03002f01801702e02302d02102c02b02a02902802700e00d02602500a00902402302202102001f01e01d01c00f01b00d01a01901801701600701500501401301201101000f00e00d00c00b00a009008007006005004003002001000000000000,
    0xc00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af0ae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c09b09a09909809703809609509409309209109008f08e08d08c08b08a08908808708608508408308208108007f07e07d07c07b07a07907807707607507407307207107006f06e06d06c06b06a06903506806706606506406306206106005f05e05d05c05b05a05905805705605505405305205105004f04e04d04c04b04a04904804704604504404304204104003f03e03d03c03b03a03903803703603503403301003203103002f02e02d02c02b02a02902801c02702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x1ff14c14b1de1bb1fe1b91491481471fd1b60101441b51fc13f1fb1fa1ec1ac1f91f81f71391381f61f51351341f41f319209800012e1f21f100012b01b0001f01ef0001280201271a11ee1ed1ec19e1eb19c1ea10b1e91e81e71971e61951e512400005618a01b1e40001e31e20001e11850000131841830371e01df1de1731dd1711dc0fc0fb1db1da0001d91d80f51311d712f12e1d61d50001d401b00012a1d30001d20eb00018c12f1d118a01b1890001d01cf0001ce1cd00015d1cc00002e1cb1ca1c91c81c71c61c51c41c31c21c11c01bf1be1bd1bc14c14b0d31bb1ba1b91b80ce0cd1b71b60100ca1b51b40c71b30c50000c41b20c200005c0bf1b10001b01af1ae1ad1ac1ab0a11aa04a0491a91a809d09c1a71a60000980000550001a50940930540920001a409008f1a31a21a11a019f0d319e19d19c19b06d19a1991981971961951940001930c500019219119000004d05e18f00005c18e18d05918c12f18b18a01b18900018818700018618500015d18418303203118211e18118017f17e17d17c17b17a11517911417817717617517417317217117000007916f0fd16e16d16c0f509916b09700009616a16909316802500016709016602001f05f05e00016505416416316216116015f00015e15d15c00015b15a15915807915715615500815415315215115014f14e14d14c14b0d30d214a0d01491481471461450101440c91430bd0bc1420000b80b71410000871400b400013f13e13d0d30a313c13b13a13913813713613513413313213113012f12e12d12c00012b01b00012a1290001280eb1270000bc12600009012508b00012412312200008712112008403611f03411e11d11c11b11a11911811711611511411311211111010f10e07110d06f10c10b06c10a10906910806710700000005605505400005310600005010504e04d10404b1031021011000ff0000fe03e0fd0fc0fb0fa0f90f80f70f60f508d00008b0f40f30f20f10000540f00ef0ee0ed0ec0eb0000580570ea0000e90000190e80510e70e604e04d0130e50110e40e30e20e100c0e00df0de03e0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf0ce0cd0cc0cb0100ca0c90c80c70c60c50000c40c30c200001e01d0c10c005c0bf0be0590bd0bc0bb00002a0ba0290b90b80b70b60000870b50b40840b30b20b10b00af0ae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a004a04909f09e09d09c09b09a09909809705509609509409305409200009109008f08e01f08d08c08b00000008a08908808708608508407108306f08208108007f07e07d07c07b07a07907807707607507407307207107006f06e06d06c06b06a06906806706606506406300000006206106005f05e05d00005c05b05a05905805705605505400005305205105004f04e04d04c04b01104a04904804704604504404304204104003f03e03d03c03b03a03903803703603503403303203103002f02e02d02c02b02a00002901c02802700002601b02502402302202102001f01e01d00001c01b01a01901801700001601501401301201101000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x25325200000014f0d900000007614b00000009809800024c0001c824b24d0000001d51110000001c70000150000d600000010d0001c40000001c300010b2512471bf00000009a00023325000003424f0540001020ac0521bb0000000000f200024e0381b724d0000001d624c1c800024b00024a2490001d40000001d30002480c62470000000150720c10000001c70000bd00000022100000009a0002461cf0000000000000ad00004e24521b0560332440000a20310f12182430001c81542431c800015200024224100000011006a00001509a1fb0bb0000630c000001517d09a0bb0001470000000000001440000002400000371b423f0540000001bc0520000001ba1b200000017023e00000000000016f00000023d04d00023c1f20001b403323b0000000312190000001b22170000000000001ea1a502319c1681a520d01f1e70001a220f00000023a0120000690000000d800012a0ef0980120002132380000122390000000971270980690000000740121af0002380001aa20b00006d1a805c00006d05c2050000002372360000002351550000c422b01009211114f0d91c700001514e1c600014d10d1d21c407614b1c300010b14a1d21450002341430002332320000341420541ce23100000000000003123013900022f0d500019411722e11508722d11406c00006322c0000c422b0100001110000000bf18f10e10d00001000000022a18f10b0000bb2290000c809a0001072280002271000520ff0000fb2260000000000f90000002250000420001562240001c90001c81541ca1c80001520002230100001d411006a1d30000000c810f01514d1fb1c200000001517f0c10630c01c70150bd09a0bb00022202400022114700009a1c00001440000002200b60001b421f0541b20000a200000010500000000000004b00021e03b00000000000021d0520ad0000310480000000000ab0000a90000a804d0000000a600003b1f40000ad00021c03521b05603321a0000a20312192180001b22172160000000002150002140000000000120002131a52120931a319f21108f19d08321020f20e20d11f20c19a06e06d1ae05c08306320b20a20907e20820706d2062051a60120150002040002032020000000821180001851172011831892001ff1fe0000821fd0000001fc01000017e1100d90000000000001c60be09a1fb0bb17e0000000720000001fa00017a14700009a1f900005b0000001040000001011f80520ff0001f700000000000003c0000001f604800004600000000000003f1f500003b1f40390ad0000001f30000000361f20000a30001f10000000001f01ef1ee0311ed1ec0000000f80000000000001eb0f80000001ea0001e90240001670000de1e81690e40001e70001e61e50000101e40000d60000000190980000da1e300b0000f012700009a0001e207405c0980151e10000ea1e00000e80e71df1de1dd1dc1db1da0001d91d80000001561d70001530000051d61530080001d51d414f0d91d300014d0c61d20c401019009200014c01517f0c107614b1c70000bd14a1d21481d10001460001d01cf0000560331361ce1cd0000000000001cc05212f0001cb1550001ca0001c81541c91c800015211111006a1c70000150001c601509a10d0bb0000101c50000000990000c21c40630c01c301517d14a1c20000251c10001c01470000001bf00014409a0001071be0000001050000000a310400003702c0000000000000a70000000341bd0540001021bc0521bb0001ba1b21b904c0001710f20000491b81b70000000001b60000001b50001b40331b31b204c0000000000000001020000000000391b10ab0000000000000360520000000311b00f20000000121af0000970ef00006e1ae06d05c1ad1ac08f1ab0831aa06a1a906d1a81a71a61a50e41a41a30831a21a11a019f07e19e19d19c19b11d19a00012a1270000120000000000120000151990001981970000000731960000870d219506f1941930ce0cd00019206a00001000000019118f0000c60bb0c40101900000c10000000bf18f0bd0bc00018e09900009a00018d0b600000018c0a400018b03109f09e00009c00000000000018a0260000d40cb0001891881871861851840ce1830001820cb00017e0000000d618100000006200001018000000000000017f17e0760c00000be17d09a0bb00017c00000017b05f00000017a00014409a00009a09a00000017903e0000a917800000017717605217500017400017300017200000004c04b1710f20001700480000000b10000000b100000016f00000000016e0000000a800000003d00000000003616d00000000016c0000a003116b09e02900000000000002516a00016900009316816708b00016600016516400009a1630000d800012a09600005c01509816200001300009801000016107200016007500b00015f08100015e15d15c15b07b15a0791590001581570000001561550001530000051541530080001520001511500000c411201009211114f0d90bf00001514e10f01514d10d1490c40100c309200014c0150c20c107614b0bf0150bd14a1491481470001461450001441430001070b60000001020000000341420541350340331411400a313f00000013e00000000000004b0a605713d00013c13b00003700000012e13a0520ad0000310481390000000a200005613805413705603313613513413300013200000004d0000a90001310000000a703904013000000000000003605212f12e03112d0f200012c01209212512b00012300012a0ef1260120150681290000121280920000971271261250001241230120670151220001211200000e411f05c11e09305c11d11c00011b11a0000001191180000d011711611508708611406c0000821130000c41120100001111100d90bf00001500010f0be10e10d0bb0ca00000010c0c710b0000c500002510a00005d10900009a10800005b09a0001071060000001050290000a31040000000000001030000a91020000001011000520ff0000fe0000000000000000fd0000fc00004d0000fb0480000000470000000460000390fa0000000f90440000580f800004c00003900000000000004d00003f0f700002b0000000f60000370000370000000f50000000360520a70f40310f30f20000000f100001500005c0980000f00ef0000870ee0d10840ed0ec08f0eb0830ea0cb0e90e80e70e60e50950e40e309208301d0e20e109107e0e00df0de0dd0dc0db0000000150000000da0d90d80150000d70000000d60d50000000d40d30000870d20d106f0d00cf0ce0cd0000cc0cb00000006309a0000ca0000000c90000150c80680c70000c60c50c40100c30000000000150c20c10760c00bf0be0bd0bc0bb0000ba0240000b905f00009a05d0000b809a0000b70b60000000b50b40000a904e0000000a30000380000470000000b30000b203e00000000004d04d0000b104100000000000003703b04b0000000000b00000000af0ae0520ad0000310480a60000ac0000000000460ab0000000aa0000000a90000a80000000a70a60000000550320000000000a50370000360a40000a30000a20000000000a10000a003109f09e00000000009d00000002b00000009c00002a02904b00009b00009a06a00000009901506701505c00009800009709600009509409309209109008f08e08308d01c08c08b08a08908808708608508408308208108007f07e07d07c07b07a07907800001500000001507700000000007607507400007307200000007107000006e00006d06f06e06d00006c00006306a00000000006900006600000006b00001206706806400006a06200006900000000006801206706600000006506406300006200006106000005d05f05c05e05d05c05b05a00005905900000005800000000000000005705605505400000005305200000005105004f00004e00004d04c04b04a00000004904800002c04700000004604500000000000000004400004300004200000004100000000000004000003f03e00000003d03c00003b03a03900000000003803700003603500003403303200000003103000000002f02e02d02c00002b00000000000002a02900002800000000002702600002502400002102302201e02102001f01e00001d01c00000001b01500001001a00000000001201901800e01701600b00001501400000001301201101000000f00000e00d00c00b00000a009000008007000006005000004003000002001000000000000000,
    0x22a00000000022922800000010d2250000001390e50000001cf03e0000000dc2270000000fd17b00000000000000000008500000000017800000000017722600000009b0000000001d42250000000e804b0000001260e40000002122240000000900ff00000022314700000022200000000013606f0000001cf0000000000600000000000d800000000004c04600000021201800000022101800000022021f0000000000ca0000001860ca0000001e41dd00000021e00000000002b1de00000013a1df00000013904600000006506100000012614a00000000000e00000010721d0000000b221c0000000ee00000000014508900000008521b0000001ac1ab00000013913500000021a0ce0000001260000000002191dd0000002181460000002170000000002162150000001d11d00000000e805d0000001670000000000710df00000021406700000004c0000000002130d300000021221100000021000000000020f00000000020e00000000020d00000000020c0000000000cd0230000000001a000000013e20b0000000c120a0000001530000000002092080000002072060000000000b800000020520400000020320200000020109400000009002c0000002000ca0000001ff0920000000ac0ab0000000ee0000000001fe09900000009b0990000001fd1fc0000001071fb0000000b21fa00000010208600000008d1030000000fe1460000000000000000001400340000001f91bd00000019f1340000001f80000000001f70660000000dc1f60000000541f50000000001f40000000d604100000004a0000000001f30000000001f203e0000001f10e40000000480430000001260000000001f00000000001ef0000000001ee0340000001ed0ba00000018e0b80000001910290000001ec1eb0000001ea0000000001e908900000001f0000000001e80ca0000001551e70000000ee18300000015118200000007b1080000000a10af0000001e61e50000001e41820000001e31200000001e20000000000061dd0000001e102c0000000850320000000851460000001d61e00000000000000000001740000000000311df0000000e81de0000000e600000000016306f00000005204d0000000dc1dd0000001dc17b0000000901db0000000901da0000000001d900000000008c0000001d80f60000001d70f60000001d61d50000000000ed0000001d40000000001d30000000001d11d20000001d11d00000001391350000001cf1ce0000001cd0000000001cc0000000001cb0000000001ca04f0000000600000000001c90000000001c800000000012e0490000000000380000001640410000000000000000000581290000001c701a0000000001c60000000000960000000900320000001c50ca0000001c41c30000001c21c10000001c010300000009708e0000000fe0180000001bf1be0000000001bd0000000f90780000000c40000000001bc1bb0000001511ba0000001b907f0000001b81b70000001160000000001b61b50000000000ba0000001b40b60000001b30000000001b20990000001b109900000010d10b0000000001b00000001071af0000001050100000000b21ae0000000970880000000850000000000f50000000000f01ad0000001ac1ab0000000e80d70000000dc0d30000001aa0000000001a91a80000000001a70000001091a600000010708c00000008d1a50000000fd1a40000000b21a30000000190ab0000000ac0750000000fd0f60000000000860000001a20000000000fd0000000000ef0340000001a11a000000019f19e00000007919d00000005600000000019c0e500000007006d0000000dc00000000019b00000000019a04b00000019919800000013019700000000004100000006200000000019600000000019504e0000001260000000001940d100000019303400000019200000000018f0ba00000019119000000018f0b800000018e18d00000018c02700000018b00000000018a0ca00000015a0000000001890880000000151880000000970b30000000a11870000001860af00000018518200000018418300000015318200000007400000000000a0a400000018118000000017f17e00000017d17c00000008d17b00000017a17900000008d0ff0000001781470000001771430000001760880000000fb02200000009b0890000000cb0f100000017501400000010d0ed00000017417300000017103400000007c07300000007b17200000017103400000007607300000007417000000016716f00000016404100000016e04600000007213800000006503b00000005200000000016d00000000016c0df00000016b16a00000016916800000016704100000016616500000016404100000016305f00000006500000000016200000000016106f0000000590db00000005216000000015f00000000015e12900000015d00000000015c15b00000000008400000009a15600000015a0000000001590840000001100000000000190000000001581570000000000990000000851560000001551540000001531520000001511500000000b912000000014f14e0000001120a400000014d00000000014c00000000014b14a0000000ac0a90000000fe0ab0000001090a20000001070a00000001491480000001021470000000fe1460000001451440000000831430000000971420000001410750000000970ca00000014013f00000008500000000013e03400000013d13c00000007c13b0000000790e700000013a0e900000013913800000000013700000013605500000000006f0000000001350000000d213400000013300000000013200000000013100000000006806700000013003e00000004c00000000012f0d700000012e12d00000000000000000005900000000012c00000000012b04600000012a12900000012800000000012700000000012612500000001512400000001f0b100000012310c00000009012200000012112000000011f10300000000011e00000002a1040000000a111d00000000310100000002609e00000011c11b00000000007a00000011a0be00000000d1190000001181170000001160000000001151140000000000ba0000001130b80000001120b600000011107500000002100000000011009900000010f10e00000010d08c0000000000000000000ee10c0000000ac10b0000000fe10a0000001091080000001071060000001051040000000b21030000001021010000001000ff0000000ac0000000000fe0180000000fd0fc0000000850000000000fb0750000000fa0000000000f90f80000000810f70000000000f60000000f50f40000000f30f20000000830f10000000ee09900000000001e0000000f00ca0000000ef0750000000ee0ed0000000000340000000ec0eb0000000790ea0000000760e90000000e80e70000000e60e50000000000e40000000000000000000e30000000000720e20000000000000000000e106f0000000e00df0000000de0000000000dd0000000000dc0db0000000000570000000000da0000000000d90000000d80ce0000000000d700000000004f0000000d604b0000000600d50000000000460000000000000000000d40d30000000d20d10000000d00000000000cf00000000003d0ce0000000cd0000000000cc0750000000000000000000cb0ca0000000000c90000000150c800000001f01e0000000c707a0000000c60c50000000000000000000c40340000000c30c20000000c10a80000000c00000000000bf0be00000000f0bd0000000bc0bb0000000000ba0000000b90b80000000b70b60000000b50b40000000900b30000000b20b10000000b00af0000000ae0a80000000ad0000000000ac0ab0000000000aa00000002a0a90000000900a80000000a70a60000000a50a40000000a30a20000000a10a000000002809f00000000109e00000009d09c00000009b00000000009a07500000001309900000009800000000009708600000000009600000009509400000009309200000008d09100000009008f00000000008e00000008d08c00000008500000000008b08a00000000008900000000008800000000000000000008708600000008508400000008300000000008201200000008107f00000008007f00000007e07d00000007c07500000007b07a00000007907800000000007700000007607500000007407300000000005f00000007206600000007104900000007006f00000005300000000006e06d00000006c00000000006b00000000006a04100000006904b00000006806700000000006600000000000000000006500000000006400000000006303e00000006206100000006005f00000000005e00000000005d00000000000000000005c00000000005b00000000005a03b00000005904e00000005805700000005605500000005400000000005300000000004500000000005200000000005100000000005004f00000000004e00000000004d00000004c04b00000004a04900000004800000000004704600000004500000000004404300000004204100000004000000000003f03e00000003d03c00000000003b00000000000000000003a03900000000003800000000000000000003700000000003603400000003503400000003303200000003103000000000002f00000002e02d00000000002c00000002b00000000002a02900000002802700000002600000000002500000000002102400000000002300000001902200000002102000000001f01e00000000000000000001d01c00000000001b00000000001a00000001901800000000000000000001301700000000001600000001501400000001301200000001101000000000f00e00000000d00c00000000000b00000000a000000000009008000000000007000000006000000000005004000000003002000000001000000000000,
    0x1d80000001d700000001e0000000000440000001020270000000000f80000000000000000001ae0000001d60000001d500000000002d1d00000001ac02800004400000001a00017c1d40001d30000000bc14d0000000000ab00000009d0000000001d200012d0000000001d11790000000001d000000008e04500000000000001800016c07b0000000000001cf0000001bc0001ce0000000000000520700001cd0000000000000001a80000000000001cc0da0000001cb1ca0000000a90ab00000010d0001c90000000c800000019e0360000000c603a0000000140001c800000001500000009d0000001240001c70000000000000000001c60000000070001c50000001c40000000001190000a61170001c30000000390bd0000001940380000001c20001c10000000000471c00000000631bf0000000000000e807c0000001be05300000005f0000001bd0000000e41bc0001bb0000000000000000001ba1b90000001610da0000001b80000d50fc0000000331b70000310000000000001b602e00000015300000000000011700000000000000b0000000160001b50000000140001b40000001b300000015400000e1520000001b21790001b10000000000f800000001a0f80000001b000000000017a00017c1af0000440000001ae0000000001021ad00000000000000000008e0001ac0000000930000000001ab00000000009200000000000004308b0000000000000140190000000000f800000001d00018d0000001aa00000000000005107b0001a90000000000001a80000000000000001a70000000001a61360000001a500005215d0000ab00000008700000e0000001a40000001a30150000000a00000d50000001a20000000000000000001a11a000000009508100000000000000000014500000019f0000ab0000000b512300000019e03600000012219d00000008519c0000000a90af00000000004000000001800000019b00019a0000000000000000000a30000a71180001990000000bc1120000001981090000000000ab0000000a00190000000850f80000001970000000001960000000eb0000000000000be0420000001951140000001940440000000ab19300000003f0000000000ab00000000008b0000001920000000000000fb19100000000000000000019000000000014000018f00000000000000018e00018d13800018c00000000007c00000007605300000018b13600000018a18900000016d00018805600000018706b00000014612400018600000000001a00000002509500000000018500000000003500000000000003318400000018302e0000000a700000000000015000000000000001118200000001800000018100000001300000018000000015517f00000017e0f80000000b300015100700017d00000017a00017c03200017b00000017a00002f1790001780000000ab04400000017700000000003b1760000000ab0000001750000001740000000000a70a20000000fd11700009200000015a0ab0000000180ab00000001417300000000017200000004c17100000017016f00000000000016e00000006c00000016d00016c0ed00000000000016b04a00000016a16900000016800016705400016600000000016500000004c00007a16400016300000000000000016200004a00000016100000000016006c00000015f00000000015e00013015d00000002d14c00015c00000000000000000015b00010102800015a0000000001590000000000440000000000000000001580150000001570000d50a20000150000001560000fd1240000c40000001020000000001550c20000001020000000001540001531520000001511500000a100000008710b00000014f03800000014e14d00000010d04000000000000000014c00014b00000000014a00000000009700000001a02300000008e0001490000001480000000000000001470000001460120000420000000440ab0000001450000fa1440000001430f500014200000000014100000014000013f00000013e00000000013d00000000000004f13c00013b00000013a00013913800000013700000013600000000000000013500013400000000006c00000013300000013200000000000006813100000000000013012f00000000000012e00000012d0000d80000000000d600000012c00001712b00008a00000008700000e04300012a0000000000af00000000d1290000000001280000000a91270000000950c500000012600012512400012300000003e0c70000001221210000000bc00012011f00011e0000000000d300000000900000011d00000011c00700011b00000009500009602800011a00000011901e0000000210001181170000a100000000009e0000000870420000001160001150b10001140000000bc0000cc11300011200000011111000000010f10e00000003f00000000010d0000cc10c0000050000000ab10b00000010a1090000000b500010800000000000000009210700000000000000010600000000000010500010400000001b00000010310200000000003a00000000000010100000009400000001a02300000008b1000000000000ff0000000000000000000900000000fe0000000fd00000000000000000c0000170fc0000ab0000000fb0380000000440f80000000c00000fa0f90000f80000000f70000f60f50000f40000000000f300000000004a0000000f20f10000000000000f000000000000000007f0ef0000000000000ee0ed0000000000000ec0000eb0000000ea0000000000e60000000000e90000000e80000000e70000000000000e60000000e50000dc0000000000000e40e30000e20000000000000000000e10e00000000000000df04f0000de0000000dd0000000000dc0000db0000000da0000000000000d900000000000000001a0d80000000d70d60000000000950000000230000d50d40000d30000000d20d10000000000d00000000000cf0000000bc0000ce0cd0000000cc0cb0000ca0000000000c90000000a90c800000003e0c70000000c60c500000000f0c400000000000000e0c30000c20000000000000c10000000c00000000ab0bf0000000950440000000be0bd0000000bc0000bb0b10000ab0000000000000ba01200002600000001a0b90000000b80b70000000ac0000000b60000000000000b50b400000000009e0000000000b30000000b30000b20b10000840000000870000450070000b00000000000af0000000060ae0000000390ad0000000ac0030000000ab0aa0000000a90210000000000a80000000950270000000210000a70a600000002d0910000a50000000000a40000000a30000000a20000a10000000a000000009f00009e00000009d00009c00000009b00000000004400000002600000000009a00c00000000009900000000009800000000009700000000000009600000001a00000002102c00000000002400000000009500000009209400000000009000000000002200000001d09300000009200000009100009000000008f00008e08d00000000000001b00008c08b00008a00000004400008900000008800000000000000000008708600000008502600000000008400000004400000008300000000000001d08200000000000000000008100008000000007f00000000000000000007e05e00000000000007a07d00007c00000000000007007b00000007a07900000004f00000000000007800000000000007700000000007600000000005700000000007500000007400000007300000000007200000000000000007100000007000006f00000000006e00000000006d00000000006c00000000000006b00000000000000006a00000006900006800000000000000000006700006600000000000000006500000006400000006300000000000000006200000006100000006000000000000000005f00000000005e00000000005d00005100000000000000005c00000005b00005a00000000000000000005900005805400005700000000000000005600000005505400005300000000000005205100000000000004c00005000000000000004f00000000000004e00000000004d04c00000000004b00000000004a00000000004900000000004800000000000000004700000000000004600001704500000000000004400004301200004200000000000004100000004000000003f03e00000003d03c00000003b03a00000003903800000000000000003700003600000000003500000003400003303200003100000003000002f02e00000002d00000001e00000001402c00000001a02700000001d00002b00000002a00000001a00000002900000000000002500000002800002700000001802600000002502400000001a02300000000001a00000000002200000002102000000001a00001f00000001e00000001d00000001c00001b00000001a00000000001901500000001800001701600001500000001400001301200000c00000001101000000000f00000e00800000000000000d00c00000000b00a000000009000008007000000000000006005000000002000000004000003000000002000001000000000000000000,
    0x2105f00000005d02100000005901500000001705900000009900700006c00000001e04100000003c00001709900000006500000000000000009b00003002f00000000000003a03500000000000005009a00000001e01600000006102100000000001400000000005500000000006400005900000001500005b00000000c00000000001e00000000500001700000000004604600000004500000000000000003000003700000000000005100007400000004100005000000003100000008b00005003400000009500100000005d02700000000600000000001501500002600000005300000209900000001902000001b00000002b00009901500000d00000000d00001601900000000006500000002001600000002e04d00000000000003b09800000000005000000000000000000009700009603500005900000001700000005b00000005500000000006400000000000000000100002106100002b00000000000000000007000001901e00000001400000000000000006108400000001e00000000002a00000000002b04500000003c01e00000000801b00000005501100000000000000001500000000000002800000000002000000003f00000000003500000003800000007400000004500000000004d00004f03500004c00000007100000004100000004e04e00000000000001406500000001400002705f00000000109500000000000600000001701700002600000005601c00000008300d00000001b01600000001e00005709400001900000001e00300000005500009405400000000801900000d00000002a00001600500000007d06100000006107d00001a00000009300002f04400000004303300003300000004404c00000004100007100000000000009200004900000000002e00000002f00000009100000003304400003300000004303800000007503100000004500004302e00005100000008c07400000003c00000008b00000009000000002f00000002e00008f00000000000000003c04700000000000001b00000001a00000001008e00000000000000001b00001a00000000900d00000006000d00000005e00001005b00000005b00900000000000007b00000005600000005300000000000000007900007f08000002b00000000500000001e00000005c00000000500000001b00002b00000000000007d00000001601600000005900000000000a01400000000000008d00005607a00000005600000004800000002e00000004800000000000003204900000008c04400000002f00002f04d00000004603b00007400000003b00000007300000003803700000004508b00000000000003700000000008b00000000008a03000000000000000003400000007800000000004302f00000004e03a00008900000000000000008800005100000000001e00000001600000000a00000000800800000000500000000000e05500001400000005f00d00000001600000006a00000000001200000000605500000006906400000000c01e00000005300b00000000000008706500000005300001405600000005300a00000000000008600000000001700000001a00000006100000000000000008502b00000000801800000008108400000000e00006b05400001b00000001b00000000008306400000008202700000000001100000000e00000000000501200000008102600000002700008007f00000001e00000000001502100000001901900002200000000007d00000000000000005900000000000007e00d00000000000000005c00000800000001b00000002b00000007d00000000001500000000001400b00000000000007c01800000007b00000005300000000600600002b00000002b00007a05300001200000007904400000000004300000000000004f00000004d00000000000000007800000002e04400007700000000000003b04600000007600000003800000000003200000002f00003200000000000000004804700000007502f00000000000000000003f00007104100000003f05100004300000002e03c00000003c00003002e00000003a04e00007400000003a00007300000002e00000000000000000007200000000007101f00000000000001c02000001e00000001900002001c00000001800000000006a00000000500000000f00d00000001900000000006501a00000007000001e01100000000000006f00000a05600000000b02700000006606e00006500000005605500000000e00005500600002600000000000006406900000800000000f00000000c00000000b05600000001100000000005301400001e00000002b00000000006d00d00000000406c00000000e01c00000005500005706b00000000b00000005900000006a06900000005b06800000006800002101700000000000000800000000800000300000000300006706600000002700a00000000500500006500000000000c00000000e06400000006302500000002500000000001e00005500e00000d00000005501400000005d00000000006200000006100000002002000000000000001500001a00000000000001700001600000000000000000006000005c05f00001900000000000000000005e00005d05c00000000800c00002100000002100001100500005900000002100000001900000000002100005b00000000000001600000005a00000000002100000000000002100000005900000000005800000000000000001300000001401500000001701400000001300000000000001100005700000000000000000005600000000005501a00000002801400000000000000c00000005400000000000000000005301e00000001b00004900000000000000004104500000004500004004200000002e00000000003b00000000003a03c00000003d05200005100000003f05000000004f00000000004304500000000000004100000000004e00000003900000003702e00000004404200000000004800000000004d00000002e00002f00000004c00000000004b00000000000000000004a00000004700000000000004502e00000003204900000003f02f00000004804700000003700000003700004100000000000000004600000000004500000000000004400000000002f02f00000004303300000002f04200000003f00000000003304100000004100003904000000000000002e00003f00000000003e03d00000003c03b00000000002f00000000003a00003900000000003800000003703600000000003300000002e03500000003403300000000003200000000003100000000003000000002f00000002e00002d00000000000000000002c00000000b00001b00000000000000a00000000000000500001800000000000500000000000000000000c02b00000001e02a00000002a02900000002802700000002700800000000000000000001100000800000001200000000002600000001400000e00600001b00000000801800000002400002500100000000600e00001b00000000500000102500001200000002400001f00000000000001600000000000002300000002000002200000001300000002200000001c00000000000000000d00f00000000000001900000000000000002100000000001c00e00000000000002000000001f00000001300000001c00001e00000000000000000001d01c00000000000000000001b01a00000000000000000001900001801300000001401700000000000000e00000000001600001501400000001301200000d00000000500000e00000000d00000001100000000001000001000000000000000000f00d00000000800000000e00000d00000000c00000b00a000000000000009000000009000000008006000000001007000000006005000004000000003000002001000000000000000,
    0xd02100000002100000000100000000200000e01400000002101b00000000002100000800000000102300000000000000000001f00001301b00000001600d00000000d01600000001b01300000a00000000000000400300000000000002400000001200000000001b00000001401500000001600000000001f00600000000800100000001c00000000000300500000300000000402300000000902200000000000700000000a00b00000001c00400000000500200000000200000300400000000001f00000000800800000001f00000000000000002100001500e00000000001300000000000002001700000000001500000000000000d00000000001a00000000600000001f00000601f00000001e00000000000100800000000500300001d00000000000800000000200000000001c01e00000001e00000001e00001e00000000000000000000800c00000000c01d00000001d00000001c00000000200200000000500400000000200800000000400500000000800200000200000000800000000000a00a00000000a00000000000200a00000000700000000c00000000800000000000300300000000c00000000000000800000000001800000000001400000e00000000000000001600000001200000000001100000001a00000000000001401400000000000001b00001400000000000f00000000000000e00000000001a00000000000001200001000000000000000f00000000001500000000000001a00000000001900000000001300001800000000000000001800000000001700000001700000001700000000001500000000000e00000000000000001600001501500001400000000000001300000001100000000000000001000001200000000000000001100001000000000000f00000000000000e00e00000000000000d00000000000300300000000000000000000c00000000000900100000000000000000000100100000000100b00000000000000000900000000a00000000200000000000000500500000000000a000000000000004000009000000005000000005000000000005000000000007000005000000000000007000000002000000000000005000000000002000008000000000006000000000000007000000000000003000000006000000004000000000004000000004005000000000000003000000000000001000000001000000000000006000000004000000000002001000000004004000000000004000005000000004003000000003000001002000000001001000000000000000,
    0x1800000001000000001000000000001800000800800000000001800000000000000801c00000001c01800000001800800000000000000001000000000000200000001801800000001c01c000000002002000000000008000000004004000000004000000000008000000000002000000000001001000000001000000000000001000000000004000000010000000004000000004000000000010004000000000008000000008002000000000000000000004010000000000001000000000000000000001001000000001000000000002002000000002000000000000]

theorem checked4w4 : Checked ⟨true, [4], 4, 0⟩ same4 apart4w4 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same4_agree
  folds := by decide
  run := by decide
  edge := by decide

/-- Pairs that do not agree but can come to agree: the column with white runs of one tick and the fold at 3. -/
def apart3w1 : List Nat :=
  [0x4003002001000000000000,
    0x1000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x2d02301900d02c02b00e01602a00f02901e02802702602502402300e00d02202100a00902000f01f01e01d00b01c01b01a00f01900d01801700e01601500701400501301200601101000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x2f03a02303b03903a01d01c02d02804003002f02c01401103503703f02403602a00003e02d02802703d03503703300002603203c03b03903a02300002200b02e00003900b01d01c01b00803802403601501401103503703300000f03400e01f03600b00000003503403300000203203103002f02c02300000c02102e02401e02a01d01c02d02802700002901801700000c02c01401100501002b01600c02a00000002902802700002600102502401e01502301f02200b01201600c02101900d01301a02001f01e00b01d01c01b00800700d00c01a01900a00901801701600c01501400d01300b01201100501000300600f00400e00d00c00b00000a009008007006005004003000002001000000000000000,
    0x2f03c00000003203800002400000000001700000000003e00000000000000002a00001d00000000002803d00002600000b03c00000000000703b02803a00002600000003900000800001503600000603800003700000203603500000000000002b00000002800000000000001902000000000700003401d00003301b00003200500001d00003101b00c01300002d00003000000000002f00a00002e00400002d02c00000000000002b02a00000001a02500000000400000000000000200002900000000000002300000002802700002600000002500002402300000000c01300002200800000200000002102000000000001501f01e00000001000000001600001d00001c01b00001a00000000c00400000000001901800001700001600000800001501400001300001201100000001000000d00900000000f00000000000000e00000000d00000000000700000000000c00000000000b00a000000000009000000000008000000000007000000006005000000004000003000000002001000000000000,
    0x2802800000003200000002800800000000000003100000003000000000000002f00000000800000700000002e00000000000001200000002800000002d00000000000002c00002800000a00000000002b00000002a00000000000000a00700002900000000000000001e00002800000002100000000001500000000000002702600000000002500000002400000000000002300002200000000000001600000002100000000f00002001f01e01700000a00000000800000000000001d00000000001c00000001b00000000000001a00000001900000001800000000000000000a00001700800000000000001600001500000000d00000300000000001401301200000000600000001100000000001000000000000700700000e00000000000c00000000000000000000f00000e00000000900000a00700b00800000000000000000d00000000c00000000300600000b00000a000009008000007000000006005000004000000000003000002000000001000000000000000,
    0x1600000002600000000001b02e00000000002d00000000000000000002c00000000002602100000001b02b00000000002a00000000000000000002900d00000000000000000001200000000001e00000000002802700000002600000000002500000000002402300000000000000000002202100000000000000000002001f00000000000d00000001e00000000001d01c00000001b00000000001a00000000001900000000000c01800000000001700000000001600000000000000000001500000000001401300000000000d00000001201100000000001000000000000f00000000000e00000000000d00000000c00900000000b00000000000a009000000008007000000000000000000006005000000000004000000000000000000003002000000000001000000000000000000000,
    0x2700000000002800000000100002900000002800000000002700000000400000002600000002500000002400000000000000001400000002300000000000000002202100000000000000001a00002000000000001f00000000001e00000000000001d00000000000001c00001b00000000000001a00000000000001900000000000001800000000001701600000000001500000000000001400000001300000000001200000000000000001100000000000001000000000000f00000000000e00000000000d00000000000c00000000000b00000a000000000000000009007000000007000000008000000000000007000006000000005000000000000000000004000000003000002000000000000000000001000000000000,
    0x1600000000001b00000000000001a00000000001000000001400000000000001900000001800000000000000001700000000000f00000e00000000000000001600000400000000000000a00000000001100000001500000000000001400000000001300000000000001200700000000000000000000d00000000c00000001100000000000000001000000000100000000a00000000f00000000000000000000e00d00000000000000000000c00b00000000000a000000000000000008000000000000009000008000000007000000007000006000000000000005000000000000004000000003000000002000000000000000001000000000000,
    0x800000000900000000000900700000000000400000000000000b00000600000000000700800000000000500000000400000000000000000a000005000000000000006000009000000000000007000000008000000000000000007000000000000001006000000000005000000000004000000003002000000002000003004000000002000000000001000000000004003000000000002000000000001000000000000000,
    0x2000000000000002000000001000000000000001000001000000000000000000002002000000000002000000002000002002000001000000001000000000001000000000000]

theorem checked3w1 : Checked ⟨true, [3], 1, 1⟩ same1 apart3w1 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same1_agree
  folds := by decide
  run := by decide
  edge := by decide

/-- Pairs that do not agree but can come to agree: the column and the folds at 1 and 4. -/
def apart14 : List Nat :=
  [0x4003002001000000000000,
    0x1000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x3102701b00d03002f01801702e02302d02102c02b02a02902802700e00d02602500a00902402302202102001f01e01d01c00f01b00d01a01901801701600701500501401301201101000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x9005c07a08f08e08d08c05602808b08608a08908808707101608608508408306904700005508204303506f06408103208007f07e07d07c07b07a03807903603503407807707602902807500002607407307207107000000001706f06e06d06c02206b06a04e04906904806802806700006606506406306206106005f05e05d05c05b03805a03203103005905805705605505405305205100000002301305004f04e04d04c04b01b01600004a01404904804704604504404304201600004104003f03e03d03c03b03a03903803703603503403303203103000f02f02e02d02c02b02a02902802700002601a02502402302202102001f01e01d01c01b01a01901801701600001501401301201101000f00e00d00c00800b00a009008007006005004003002001000000000000,
    0xba07207200000c06b06b0000910b80000000530b70000000390000000930b90170000000000000000490a80000b80000530000000940390000b70000000000000b60b500001000000000000002a0000900900000b40170000000b300001000000c0b20b100000007805d0b000005a0780b00000000000010af07207200007107000009406e0000ae0930000ad0690000000ac0ab0000530aa0000000000060510810000a904b0000a809007200005309e00006f0390000a70370a60000000330000a50a400000000e02d0000000000000a30a200001000000006200002a0870260a10a000002209f08800009e00003700001900000000004c00000000001400000002f00000001300000000009d09c00009b00000006200d00003609a05100900003b00009900009807800000007409700009607207200007109500009406e00006d09300006409200009107209000005308f00003703900007d06c08e00000003300004d00e00008d01700000000000000008c00000006704900008b08a00000008902208808708604108508400000000000008308200000003b00808103900008000000002c07f00000003d05400000000000007e00000007d03700000001900004800000001307c07b00000000000000007a00001406700000000002b00000000000d00005003b07900900007807700000000005107600007507400007307207200007107000006f06e00006d06c00c06b06b03300006a06900004806800000000000006700002e06606500000006406300000006200000002f00006100004606005f00005e05905d05c05b05a05905800005705600000005505400005305200003700000605103a05004f04e03300004d00000000004c04b00000004a04900004800000000000004700000004601701000000000000802804504402204302704204104000003f00003e00003d03c00000003b00803a03900003803703603503403300003203100000000003000002f00000000002e01701000000000002d00000002c02b00000002a02900000000600002802702602502402302202102000000001f01e00001d01c00000001b00001a00000001b01a00c01901900001801700001600000000001500e01400000000000000001300000000001201100001000f00e00000d00000c00b00a009000000008007000006000005004003002001000000000000,
    0x9809700009400001700004400000000004600000000000000000008808b01700000008700001700008701700000000001000004800000000e05c00000000009600009507500000002807100009401601700008100d02c05f00002c00c00004600000005d09300001700000007609200004602800000000000001100008701601700000001701f00000000008f08806b01700000002d00000009100003100008205802c00009000000004b00000000008f00003c00003600008e01700000007b00000004800000000a07a00000800000007900600108d00007608c00000007304b00000007300000000000007100008b01701f00000008a07500008900000000004600004b00000001200000006f00001700000007c00008800001601700008701701f00004100002c08600000000008500000000008402d00000008300000004d08200002804b00000000d02c00008102c00c04908000000004404600000004507f01700000007e00000000000002800000003d05300000007d00001700000007c00000007b00000005c00000000002700000000a00000000800007a07900200507802a00000007700007607500007400000000000005e00007204607304b00000007300004400000004707204602807100000000007104407000000000006f01601700001801701f00006e00000000000000000006d06700001700000001700006c02001601700006b01701f00000000000006a06900000000000000001706806701700000000006600000000002800a00000000000006500000006400000000804b00006300000002700000000006200003100006100000004d06004a00d02c05f02f02c00c00000005e00000004600004b05d00000000005c00005b05a00005900000000005800000000000001b00000005700001700000005600000001c00005300000000005500000005400000000001b05300000000005200002f04b02c02e00000002c05102a00000c05002d00d04f04e03402c04d00000300004d04c00000004b02700000000100002f00d02c00004a02c00c04900000000004802300000004400000004700004602800004500000000004400004304200004100000000004000000000000003f03e00003d00000000003c00000000000003601a00000000003b00000003a00000000000001a00000000003900003801700000000003700000001303600000000000800a00003500000000003403102c00002d03300c03200403100003002f02c02802e02d00000000000002c00002b02a00d00002900002800002700000200000000000000002600000000002502400000000002300000002202100000000002000001700000000001700000000001f01e00001d00000001c00000000000001b01a00000000001900001801700000000001700000000001600001501400000000001300000000000001201100000f01000000000f00000e00000000d00c00000000000000b00000000a007000000000009000008000007000006005000004000000000003000000000000002001000000000000000,
    0x9100000000009002700000000000000000008f08e00000000000000000002200000000008d08c00000008b00000000008900000000008a03d00000000007b00000008900000000008808700000000000000000008608500000000000000000008408300000000000000000007c07600000008203800000000008100000008002400000000000000000004f00000000007f00000000001900000000003905c00000000000000000007e03900000002706700000000007d00000002d07b00000007c07b00000000000000000007a00000000007907800000000000000000007700000000007600000000007500000000007407300000000000000000007200000000007100000000007006f00000000000000000006e00000000006d00000000006c00000000006b00000000006a00000000006900000000006800000000006700000000006604e00000006502e00000006402e00000004d00000000006306200000000006100000000000000000006000000000005f05e00000002405d00000000005c00000003c00000000005b00000000005a00000000005900000000005800000000005704e00000000000000000005600000000005505400000005300000000005200000000005100000000005003200000004f04e00000004d04c00000000000000000004b00000000000704a00000000004900000000000000000004800000000004704600000000004500000002400000000004400000000004304200000000004100000000000000000004000000000003f00000000003e03d00000003c00000000003b00000000003a03900000000000000000003800000000003703600000003500000000003400000000003303200000000003100000003002d00000002d00000000002f02e00000000000000000002d00000000002c00000000002b02a00000000002900000000002800000000000000000002700000000002602500000000000000000002402300000002200000000002102000000000000000000001f01e00000000000000000001d00000000001c00000000001b01a00000001900000000001800000000001701600000000001500000000001400000000000000000001300000000001200000000001101000000000f00000000000e00000000000d00000000000c00b00000000000000000000a009000000000000000000008007000000000000000000006000000000005004000000000003000000000000000000002000000000001000000000000,
    0x900000000700000000002c00900006f00000000000000002b00006e00000000000000000006d00000006c00000000000002600000702b00006b00000000000002c00000000000000003300000000006a06900000000006400000000006800000000000000000006700000000002d00006600000006500000006400000000002706300000000000002c06200000006102b00000000000006000004500000002200000000000000002f00002e00000000005f00000000000000000005e00000000005d00000000005c05b00000000000000000005a00000000005900000000005800000000005700005200000000000000005600000004200002300000000000000000005500000000000700000000000900000005400005300000000005200000000000001105100000002700000000000000005000000000004504f00000000000004e04d00000000004c00000004b00000000004a00000000000004900000200000000200000004800004700000000000000000004600000004500000100000000000004400000002a00000000000400000000000000000004304200000000000004100000004000000000000000000003f00000002600000003e01000000000000002f00000000003d00000100000000000000200001400000000001e00000000000000003c00000003b00000000003a03900003800000000000000000003700003600000000000003500000000000003403300000000000003200000003100000000000000000003000002f00000000200000000000000000002e00000000002202d00000000000002c02b00000300000000002a00000002a00100000000100000002900002800000000002700000000002600000000002500000000000000000002402300000002202100000000002000000000000000000001a00000001f00000000000001e00001800000001d00000000000001c00000000000001b00000000001a00001900000000000000000001800001701600000001500000000000000001401300000000001200000000000001100000000000001000000000f00000000000000000e00d00000000000000000c00000000b00000000000000a000009000000000000000008000007000000000000006000000005000000000000000004000000003000000000000000001000000000002000002000000000000001000000000000000,
    0xc00000000c00000601e00000002401d00001300000001201100000001100000000002500000000000b00001e00500000001d02400001400000000d02300000000000000000002300001e01e00000000801b00000001a00800000000000000900c00000000b01200000000000000002200000000002100001100000000b00002200000000d00000000000002100000000000000000f00000000001a00000000001b00001600000000000500500000000500000000000001b00000000000002001400000000000000000d00000000001500000000000001300001400000000000001200000000f00000000000900000000001e01800000001d00000000000000000500000000700000001d01d00000000000600000000001600000000600600000000000000700001a00000000000000001f00000001300000000000f00000000e00000000001200000001300000000000f00000000f00000000001400000d00000000700000000000000000000400000000900000001801e00000000001d00000000000000600000000001c01c00000000000001b00900000000901a00001900000001900000700000000001801800000000200000000000000100001600000000001700000000000400000000000000000001600000000000800000000000c01500000001201100000000001000000000001400000001201300000000d00000000001200000000001100000000000d00001000f00000000f00a00000e00000000d00c00000000000b00000000000a000000000000000004000000004000000001000000000009000000007008000000000002000000000001000000007002000000007000000005000006000000004000006000000005000000004003000000000000000002000000001000000000000000002000000000001000000000000,
    0x4004000002000000001000003003000000005006000000006005000000001002000000002001000000001001000001000000002000000000001000000003000000003000000003000000003000002002000001000000001000000000002000000005000000005000000000000006000000000000005006000000000000004000000000000000004000006000000000000000006005000000000004000000000000000004000003000000000000000000003001000000000000002000000000000002000002000000000002000000002000001000000000000001000000000000000,
    0x1000000001000000000001001000001000000001001000000000000000000001000000000000]

theorem checked14 : Checked ⟨true, [1, 4], 0, 0⟩ same0 apart14 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

/-- Pairs that do not agree but can come to agree: the column and the folds at 2 and 4. -/
def apart24 : List Nat :=
  [0x4003002001000000000000,
    0xf00e00d00c00800b00a009008007006005004003002001000000000000,
    0x2700e00e00d02502600e01602500e02401e02301701f02202102000a00901800e01f01e01d01c01b01a01900e00e00d01801700e01601500701400501301201101000f00e00e00d00c00b00a009008007006005004003002001000000000000,
    0x2702600000003102200002800000000000002903000002f01700f00002e01b01a00001800000000000001602d00000002902c00000000b02b00000001700000000001602a00000002900c00000000001a02002802702600001f01700f00000002502200000002401200001000000000000002300c00000000000f00000001602200000002100c00000001b00002001f01e01d00000000000001c00801b01a01901801700000000001601500000000000001400001301201101000000f00000000000000e00000d00c00000000b00a009008000000000000007006000000005004000000003002001000000000000,
    0x2f00a00000002e00000600000000000002300002d02c00000000000002b02900000600001400001702800000000002a00000000000902400000000000000d00000000000001500002900a00000001d01000002800000000002700000000000500000000002600002502500002400000002300002200000000000002100000000a00600000002000000000000002000000001f01e00001d00000000000001c00000000000a00000000000000001b00000a00601a00001900001800000001700000001601500001400000000000000001300000000a00601200000000001100000000600000001000000000000000f00e00000d00c00000b00000000000000a000009000000000008000000000007000000006005000000000004000000000003000002001000000000000000,
    0x2300000000002200000000000002100000000000002000000001800000000000000700001f00000000000000000001e00000001000000000600000000000000001d00001201200000001c01b00000000c01400000000b01300000000000000a00000000001a00000000001900001200000000000001400000001800700000000001700000000000f01600000000001500000f00000000000001400a00000001300000000001200000000b00000000001100000000000601000000000000f00000000f00000e00000000000d00000c00000000000b00000a000009008000000000005000000000004000000004007000000006004000000005000000000004000000000003000000000000003000000002000000000000001000000000000000,
    0x2300000000002200000000002100000000002000000000001f00000000000000000001e01d00000000001c00000000001b00000000001600000001a00e00000001901800000000000000000001701600000000000000000001500000000001400000000001301200000000000000000001101000000000000000000000f00e00000000000000000000d00000000000c00000000000b00a000000000009000000000008000000000007000000000006000000000000000000005004000000000003000000000000000000002000000000001000000000000,
    0x2200000000002100000000002000000000001f00000000001e00000000001600000000001d00000000000000000001800000000001000000000001c00000000001b00000000001a00000001900000f00000000001800000000000001700000000001100000000000000001600001500000000000000001400001301200001100000000001000000000000000000f00000000000e00000d00000000000c00000000b00a000000009000000000008000000000007000006005000000000000004000000000003000000002000000001000000000000000000,
    0x800000000000900000000d00000000c00000000000000000400001501500000000001400000001400000000800000000901300000000000000000000c00000000b00000000000001201100000000000900000000800001000f00000000f00e00000000d00000000000000000d00000000c00000000b00000000000a00a000001000000000000000000002002000000000000000000001009000000000008000000000000007006000000006005000004000000000003000000000000000002000000001000000000000000000,
    0x2002000000000000001000000004000000006006000000005000000000000006000006000000000000006000000000000002000000002000000002000000000000001001000005000000000004000000000000003000000000000000003000000003000003000000000000000000002000001000000000000001000000000000000,
    0x1000000001000000001000000001000000000001001000000000000001001000000000000000000000]

theorem checked24 : Checked ⟨true, [2, 4], 0, 0⟩ same0 apart24 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

/-- Pairs that do not agree but can come to agree: the column and the folds at 3 and 4. -/
def apart34 : List Nat :=
  [0x4003002001000000000000,
    0xc00600900b00a003009008007006002005004003002001000000000000,
    0xc00c00700000600400700000c00800700000900400e00000600100d00000900c00700000600800b00000200400a000009008007000006005003000005004003000002001000000000000000,
    0x500401101000000000900000f00000000700500e00300d00000a00000000c00000000700b00000000700000a009000008002000000000000000007006000001000005004003000000002000000000000001000000000000000,
    0x1300000301001200000000000000c00d00001100400001000f00000000000000e00d00000000c00b00000000a00000000000000a000000009000000000008007000000000006000000000000005000004000000000000003000000002000000000000001000000000000000,
    0xf00000001000000000000f00000000000000000e00000000d00000b00c00000900000000a00000000c00000000b00000a009000000000008000007000000000000006000000006000000000000005000000004003000000000002000000002000000000000001000000001000000000000000000,
    0xe00000001101000000000000000000000f00e00000000d00000000000c00b00000000000000000000a009000000000008000000000000000000007000000000006000000000005004000000000003000000000000000000002000000000001000000000000,
    0x1200000000000001101000000000000000000000f00000e00000000000700000000d00000000000000000a00000000000000c00b00000000000000a000000000009008000000000007000006000000000005000000000000004003000000002001000000000000000,
    0xc00000000000000000f00000000000e00d00000000000000000c00000000000000b00b00000000000000a009000000000000008000000007000000007000000000000000006000005000000000000005000000004000000000000003000000002000000000000001000000000000000,
    0x3003000000006006000000000000006006000000000001000000000000000003000000003000000000000000005000000000001000000000004003000000000000000002000000002000000000001000000000000001000000000000000,
    0x1000001000000000000001000001000000000001000000001000001001000000000000000]

theorem checked34 : Checked ⟨true, [3, 4], 0, 0⟩ same0 apart34 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

/-- Pairs that do not agree but can come to agree: the folds at 1, 3 and 4. -/
def apart134 : List Nat :=
  [0x4003002001000000000000,
    0x1000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x1e01b01500d01c00b00e01401600f00601901000b00601d01c01b00e00d01a00b00a00901000f00601901800b00201701600f01500d01000b00e01401300700600501200300601101000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x2a02f00000002001f00100001d02f00002e02300002800001d02d00000000e02c02b00001d00a00000000301f00000002a01400002900002102800002701702600002501400000000b01400000002000200000001d01400002402300001102200002101900002001f01e00001d01c00001b00800700001300001a01900f01801701600001501400001301200001101000500400000f00e00d00c00000b00a000009008007000006005004000000003002001000000000000,
    0x1c00003902c02f00000000002300000000003803303700000003600002500000003502c02f00000001701600000003400003303200000003100001d00000002d03002f00000000002e00002d02c02b00000002a00000000002900000000000002800000002702600000002500002400000002300c00002200000000002100000000001701602000001201101f00000001000001e00000000000001d00000d00000001c01b00001a01900000000001800000001701601500000001400000000000001300001200000000001101000f00e00000000000000000000d00000000000c00000b00000000000a000000000009000006000000008000000000007006000000005000000000000004000000000003000002001000000000000000,
    0x3c00001101003b00003a02200000000000003900000000003800001301103700000000003600000e03500000000000003403103200000000000003000000001c00000000000000003300003200000003100003000000000002600002f00000002d02e00000002d00000000002c00000000002b02a00000000002900000000000000000002800002700000000000002602500000002400000000000002300000002200000000000002102000000000001f00000000000001e00000000000001d00000001c00001b00001a01900000001901800000001700000000000001600000001501400000001301100001200000000000001101000000000000000f00000e00000000d00000000000c00000000000000000b00000000700600000000a000000000009000000000000008000000007005000000006005000000000000004000000000003000000000002000000000001000000000000,
    0x3200000000003a00000000e00003900000003800000003300000000003700000000000000003600000002203500003400000000003303200003100000003002f00000000002e00000002d00000002c00000002c00000002c00000000000000002b00000002a00000000000002000000001f00000000000002900002800000002700000002600000002500000000002400000000002300000000000002200000002100000000002000000000000001f00000001e00000000000001d00000001c00000000000001b00000001a00000000000000001900000001800000000001700001600000001501400000000001300000000000001200000000000c00d00000000000001100000001000000000000f00000000e00000000000d00000000000000c00000000b00000000000000a000000000009000000008000000000007000000000000000006000000005000000004000000000000003000000000002000000001000000000000000000,
    0x3100000000000000003000001200000000002f00000000002e00000000000002d00000001300000000002c00000000002b00000000000002a00000000001400000002900000000000000002800000000002200002700000000000000000002600000000002500000000002400002300000000002200000000002100000002000000000000000001b00000000000001f00000000e00000000000001e01d00000000000000000001c00000001600000001b00000000000001a00001900000000000001800000000001801700000000001700000001600000000000001500000000001400000001300000000000001200000001100000000001101000000000001000000000000000f00000e00000000000000000d00000000000c00000b00000000000000a000000000009000000008000000000007006000000007005000000006005000000000000004000000000003000000000002000000000001000000000000,
    0x1700000000000001b00000000c00000000000000000001600000001b00000001000000000000001900000000800000000000000001100000000a00000000c01700000001a00000000000001a00000001700000000000a01100000000000001900000001800000000000000700000000001700000000c00000001700c00001600000000000000000001500001400000000000000000900000001300000001300000000000000001200001100800000000000001000000000f00000000f00000000000e00000000000000d00000000000000c00b00000000000300000000000200000000000000000000a000009000000000000000008000000007000000006000000000000000005000000004000000000000003000000000002000001000000000000001000000000000000,
    0x2000000000000000000002000000000004000000004000000001000000000002002000005000000005000005000000000000000003004000000004003000000000000000000005006000000000000000006000000006000000000000001000001000000000004000000000000000005000005000000000000004000000000003000000000003003000000000003000000002000000000000002000000000000001000000000000,
    0x1000000001000000001000000001000000000001001000000000000001001000000000000000000000]

theorem checked134 : Checked ⟨false, [1, 3, 4], 0, 0⟩ same0 apart134 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

/-- Pairs that do not agree but can come to agree: the folds at 2, 3 and 4. -/
def apart234 : List Nat :=
  [0x4003002001000000000000,
    0x1000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x3102701b00d03002f01801702e02302d02102c02b02a02902802700e00d02602500a00902402302202102001f01e01d01c00f01b00d01a01901801701600701500501401301201101000f00e00d00c00b00a009008007006005004003002001000000000000,
    0x4505902f00002505f02404204105e03700005d01901805205c05104800002501900004e05b03803703604a05a04800002902800100003105902f02c02e05805702602505602402305505405300002501901802c01701602d05204a05104801101005004f00002500c00004e04d00904c04b04a04904804700302804600004503002f02c04402b04300002501902404204103803702c02001f02a01104001c03f01a03e01901801403d03c03b00000d01900003a03903803703600703503403302900203200003103002f02c02e01602d02c02002b02a00002902802702602500c02402302200902100002001f01e01101d01c01b01a00d01901800001701601501400701301201101000f00e00000d00c00b00000a009008000007006005004003002001000000000000,
    0x3600000001600000f00004a00000000000001000f00005f00e01700000e06d00c05600003600000003303200003002f02e06a00001c00000000007704404300001607600f01400000007500002c05c00000000e07400c07302302206600007200007100006900000004604507004301400000001200000006f00000006e01000f02a00e06d02700000006c00000000800000000005a05906b05704a00000000004104000003d02f02e06a00006904700000006800e01706702402306600000006506400000001d00000006301000f00002906202700b00000006100006000000004605f00e04300001605e00f00005d00000000000005c00002a05b02802700b00000000900000000700000005a05905805704a00001b05600003601b00003504900000005503400003002f02e05400005305200000003e05100003d02f02e05000004f00000000000004e00000004d04c00004b00000000000004a00001b00000004900000004804700004604504404301400000004200004104003f00003e00000003d02f02e03c00002402303b00002302200000003a03903803700000000000000003601b00003500000000000003400000003303203103002f02e02d00002c02b00002a02902802700b00000002600000000002500002402300000002302202100002001f01e00000001d01b00001c00001b00001a01900000001800e01700001601500f01400001301200001101000f00000e00d00c00b00a000009000008007000006000000005004000000003000002001000000000000000,
    0x6708001600000000002400002008f00000003f01608308e00000008600000000000003508d00000000000000006401800000008c00001e00000000000001608300000000008b00000000008a08900000000004600008804400006708001608700008600000000000000008500000000005708400000000000001d00000003f01608300000f00008200000008100000000008001600002500000000000007f00000000004407e00000004100001800000000007d00000000007c00007b00007a00000007900000007800000000007700000000004700004600006807600000007604500000000007500000000005a04607407300007007200007107000000000006f00000000006e06d00000000006c00000006b00000000006a00006904400000000006800000004200000006706601600000006506401800000000006302006200000000000000006100006005f00005e00000000000000005d00000000005c00005b00005a04600000000000b00005900005805700000000000000000005605500000000005400000005300000000005200005100000000005004f00000000000004e04d00000000000004c00000000004b04a00000004a04900004804700004600004500000000004404300000000004200000004104001803f01603e00000000000003d00f00003c00000003b03a00000003903700000000000003800003703600000000000000503500000000000000003403300000000003203103000000002f00002e00002d00000000000000002c00000002b00000002a02901602800000000002701c02600000002500002400000002302200002100000000002001f00000001e01d00000001c00001b00000001a01900000000000001801701601501400000000001300001201100001000000000000f00000e00000000000d00000000c00000000700b00a000009000000008007006005000004000000003000000000002000000000001000000000000,
    0x4800000000003d00000000006e00000007500000000000000007400000007300000007200000000007100000000000000003c00007000000000000000000006f00000006e00000001601800000000003900006d00000000000001901600000006c00000006b00000000000000000003200000000005100000006a00006900000000000000000006800000000006706600000000006500000000006400000000000000006100000006300000000006100000000000006200006100000000000000006000000005f00000005e00000000000000004e00000005d00000000b00000000005c00000000005b00000000003d00000000005a01901600000000002600000000000003c00005900000000004800002001c00000000000005800000000000005700000000005600000000005500003900000000000000005400000005300000000005200000000000000000c00000005100000005000000004f00000000000004e00000000000004d00000c00000000000004c00000000004b00000000000004a00001f00000000000004900000004800000000000004700000000000000004600000004500000004400000000000004300004200000000004100000000004000000000003f00000000000000000003e00000000003d00001400000003c00000000003b01601800000000003a00000000003900d00000000003800000000003700003603400000003603300000000000003500003403300000003200000000000003100000000000000b00000003000000000000002f00000002e00000000000002d00002c00000000002b02a00000000002900000002800000002600000000000002701600000000000002600001202500000000001f00000000000001c00002400000000000000002300000000002200000002100000000000e00000000000002000000000001f00000001e00000000000001d00001c00000000001b00000000000001a00000001901800001400000000000000000001700001601500000000000001400001301200000000000001100000000001000000f00000000000e00000000000000000d00000c00000000000000b00000000a00000000000000a000000009000000003004000000000008007000000006000000000000006000000000005000004000003000000000002000000001000000000000000000,
    0x2b00004400000000003f00000000003e00000000002a00000000000000004304200000000000000000004100000000002a00000004000000000002b00000000003f00000000003e00003d00000000003c00000000000003300000000003802c00000000003600000000003b00000003a00000003900000000000000000000900000000000a00002600000002400000000000002a00002b00003800000000000001300000000000001101900000000000001900000000000000003700003600000000b00000000000000003500000200000000000000200000000002600002500000002600003400000000002200000000000000003300000000001a00001a00000000000000000003200000e00000000003100000000003103000000000003000000f00000000000002f00000000002e02d00000000002c00000002a02b00000000002b02a00000000001001300000000001200000000000001200000000000000001e00000001d00000000002500000002500000000002900000000002902700000000000002800000002700000000000100000100000000000000002602500002400000000000002300000000002200000002100000000000000002000000000001f00000000900000000a00000000001600001200001300000000000001e00000001a00000000001d00000000000000b00000000000001c00000000f00000000001b00000000001900000001a01900000001800000000000001700000001700000000001600000000000001400000001601400000000000001500000001401300000001200000001100000001000000000000000f00000000000000e00000000000000d00c00000000000000b00000000000000a000000009000000000000000005006000000000000008000000000000007000000000000006005000000000000000000004000000000003000000000002000000000001000000000000,
    0xb00000000000001b00000000001a01900000000000000900000000000000000800800000000000500000000000400000000000000000400000000500000000000500400000001500000000000000001400000001400000000000001800000400500000000e00000000000000000e00000000a00000000a00000000000000001700900000000000b00000000000000000c00000000001500000000c00000000000600000000000600700000000000700001600000000000000000000100000400000000000300000000000000500000000000200000300000000000200000000001400000000000000000001500000000900000001000000000001400000000000000e00000000000f00000000000001300001200000000001201100000000001100000000001000000000f00000000e00000000000d00000000000000000000b00000000000c00000b00000000a000000000000000000009000000008000000008000000000000000007000000000006000000000005000000000004000000000003000000000002000001000000000000001000000000000000,
    0x1001000000002002000002000000000006000000006004000000004001000000000006000000000000000004000000005005000000005000000000000005000000000006000000004000000000006000000000006004000004000000000000000000006000000000005000000000004000000000002000003000000000000003000000000001000000001000000000002000000000000002000000000000001000000000000,
    0x1000000001001000000001000000001000000001000000000001001000000000000000000000]

theorem checked234 : Checked ⟨false, [2, 3, 4], 0, 0⟩ same0 apart234 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

/-! ### The theorems -/

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **Isolated white ticks.** If column `i` is eventually periodic and from some tick on has no two white
ticks in a row, the fold at distance 3 is not eventually periodic. -/
theorem three_white (i : Int) (hc : EventuallyPeriodic fun t => evol x t i)
    (hw : ∃ R, ∀ t, R ≤ t → ∃ k, k ≤ 1 ∧ evol x (t + k) i = true) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - 3)) (evol x t (i + 3)) :=
  single hlo hzero checked3w1 i hc hw

/-- **One fold.** If column `i` is eventually periodic and from some tick on has no five white ticks in
a row, the fold at distance 4 is not eventually periodic. -/
theorem four_white (i : Int) (hc : EventuallyPeriodic fun t => evol x t i)
    (hw : ∃ R, ∀ t, R ≤ t → ∃ k, k ≤ 4 ∧ evol x (t + k) i = true) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - 4)) (evol x t (i + 4)) :=
  single hlo hzero checked4w4 i hc hw

/-- Beside a repeating column the folds at distances 1 and 4 do not both repeat. -/
theorem one_four (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) :
    ¬ ((EventuallyPeriodic fun t => xor (evol x t (i - 1)) (evol x t (i + 1))) ∧
      EventuallyPeriodic fun t => xor (evol x t (i - 4)) (evol x t (i + 4))) :=
  fun h => pair hlo hzero checked14 i hc h.2 h.1

/-- Beside a repeating column the folds at distances 2 and 4 do not both repeat. -/
theorem two_four (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) :
    ¬ ((EventuallyPeriodic fun t => xor (evol x t (i - 2)) (evol x t (i + 2))) ∧
      EventuallyPeriodic fun t => xor (evol x t (i - 4)) (evol x t (i + 4))) :=
  fun h => pair hlo hzero checked24 i hc h.2 h.1

/-- Beside a repeating column the folds at distances 3 and 4 do not both repeat. -/
theorem three_four (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) :
    ¬ ((EventuallyPeriodic fun t => xor (evol x t (i - 3)) (evol x t (i + 3))) ∧
      EventuallyPeriodic fun t => xor (evol x t (i - 4)) (evol x t (i + 4))) :=
  fun h => pair hlo hzero checked34 i hc h.2 h.1

/-- No assumption on column `i`: the folds at distances 1, 3 and 4 do not all repeat. -/
theorem one_three_four (i : Int) :
    ¬ ((EventuallyPeriodic fun t => xor (evol x t (i - 1)) (evol x t (i + 1))) ∧
      (EventuallyPeriodic fun t => xor (evol x t (i - 3)) (evol x t (i + 3))) ∧
      EventuallyPeriodic fun t => xor (evol x t (i - 4)) (evol x t (i + 4))) :=
  triple hlo hzero checked134 i

/-- No assumption on column `i`: the folds at distances 2, 3 and 4 do not all repeat. -/
theorem two_three_four (i : Int) :
    ¬ ((EventuallyPeriodic fun t => xor (evol x t (i - 2)) (evol x t (i + 2))) ∧
      (EventuallyPeriodic fun t => xor (evol x t (i - 3)) (evol x t (i + 3))) ∧
      EventuallyPeriodic fun t => xor (evol x t (i - 4)) (evol x t (i + 4))) :=
  triple hlo hzero checked234 i

end

/-! ### The center column of the single black cell -/

/-- If the center column is eventually periodic and from some tick on has no five white ticks in a row,
the XOR of the cells at `-4` and `4` is not eventually periodic. -/
theorem center_four_white (hc : EventuallyPeriodic fun t => cell t 0)
    (hw : ∃ R, ∀ t, R ≤ t → ∃ k, k ≤ 4 ∧ cell (t + k) 0 = true) :
    ¬ EventuallyPeriodic fun t => xor (cell t (-4)) (cell t 4) := by
  have h := four_white (x := seed) (lo := 0) (by decide) (fun p hp => by simp [seed]; omega) 0
    (by simpa only [evol_seed] using hc) (by simpa only [evol_seed] using hw)
  simpa only [evol_seed, Int.zero_sub, Int.zero_add] using h

/-- For one black cell the folds of the center at distances 2, 3 and 4 do not all repeat. -/
theorem center_two_three_four :
    ¬ ((EventuallyPeriodic fun t => xor (cell t (-2)) (cell t 2)) ∧
      (EventuallyPeriodic fun t => xor (cell t (-3)) (cell t 3)) ∧
      EventuallyPeriodic fun t => xor (cell t (-4)) (cell t 4)) := by
  have h := two_three_four (x := seed) (lo := 0) (by decide) (fun p hp => by simp [seed]; omega) 0
  simpa only [evol_seed, Int.zero_sub, Int.zero_add] using h

end Rule30FoldPairs
end Ruliology.CellularAutomata
