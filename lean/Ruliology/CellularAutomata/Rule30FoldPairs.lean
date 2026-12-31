module

public import Ruliology.CellularAutomata.Rule30Certificates.FoldPairs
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
* `pair`: beside every eventually periodic column, for `d = 1, 2, 3`, the folds at the distances `d` and
  `4` are not both eventually periodic.
* `triple`: for every column, without any assumption on it, for `d = 1, 2`, the folds at the distances
  `d`, `3`, `4` are not all eventually periodic.

**Proof.** Read two rows on the cells `i - 4, …, i + 6`. Say that they agree if the cells
`i - 4, …, i + 4` are equal (`i - 3, …, i + 3` for `three_white`). Let two rows run with the same column
and the same folds. If they agree at two ticks, they agree at all ticks between (`between`). For this,
one closed set of pairs of rows is listed: the pairs that do not agree now but can still come to agree.
One tick back, a listed pair comes from listed pairs only (`closed`), and an agreeing pair comes from an
agreeing or a listed pair (`open'`). So a listed pair was never in agreement before. The earlier row is solved from the later one
from right to left, because the rule is an XOR in its left cell; its two last cells are free.

Now let the data have period `P`. There are finitely many rows on nine cells, so for one lag `l * P` the
rows at `t` and `t + l * P` agree for infinitely many `t`. Hence they agree at all late ticks, and the
columns `i` and `i + 1` repeat, against Jen's theorem.

The set of pairs is stored as an automaton that reads both rows from the right. The checks visit a few
ten thousand states and are run by the kernel.

**In the kit already.** `Rule30MirrorPairs` shows for the center column of one black cell that the folds at
1, 2, 3, 4 are not all eventually periodic; three of them suffice here, for every column of every such
row. `Rule30MirrorSums` adds the two cells instead of taking the XOR and needs the distances 1 and 3 only;
the sum also tells two white cells from two black ones. For the folds at 3 and 4 beside the center of one black cell see also `Rule30Orbit.MirrorRanks`.
`Rule30EvenRunsFold` and `Rule30SourceArrivals.shell_aperiodic` treat the fold at distance 2 beside
special columns. For Rule 90 the statements about several folds are false: from one black cell the center
and all its folds are finally white.

**Limits.** The theorems do not exclude any column. For this method on these cells the list is complete:
the maintainer of the kit tried every set of distances from `1` to `4`, and the finite step holds exactly
for the sets that contain one of those above. Beside a repeating column it fails without the distance `4`
and for `4` alone, also with up to three more cells on the right. It fails with white runs of five ticks in
`four_white` and of two ticks in `three_white`, also with up to two more cells on the right. These
computations are not part of this file, and they do not say that the statements themselves fail there.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30FoldPairs

open Rule30Jen Rule30Realization Rule30Certificates.FoldPairs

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

theorem pair_of {I S : List Nat} {d : Nat} (h : Checked ⟨true, [d, 4], 0, 0⟩ I S) (i : Int)
    (hc : EventuallyPeriodic fun t => evol x t i) (h4 : EventuallyPeriodic (mirror x i 4)) :
    ¬ EventuallyPeriodic (mirror x i d) := by
  intro g
  obtain ⟨R, P, hP, a, b, c⟩ := common_three hc h4 g
  refine not_all hlo hzero h i (R := R) hP (fun _ => a) (fun k hk => ?_) (fun h => absurd h (Nat.lt_irrefl 0))
  have : k = d ∨ k = 4 := by simpa using hk
  rcases this with rfl | rfl
  · exact c
  · exact b

theorem triple_of {I S : List Nat} {d : Nat} (h : Checked ⟨false, [d, 3, 4], 0, 0⟩ I S) (i : Int) :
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

/-! ### The kernel checks -/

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

theorem checked4w4 : Checked ⟨true, [4], 4, 0⟩ same4 apart4w4 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same4_agree
  folds := by decide
  run := by decide
  edge := by decide

theorem checked3w1 : Checked ⟨true, [3], 1, 1⟩ same1 apart3w1 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same1_agree
  folds := by decide
  run := by decide
  edge := by decide

theorem checked14 : Checked ⟨true, [1, 4], 0, 0⟩ same0 apart14 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

theorem checked24 : Checked ⟨true, [2, 4], 0, 0⟩ same0 apart24 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

theorem checked34 : Checked ⟨true, [3, 4], 0, 0⟩ same0 apart34 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

theorem checked134 : Checked ⟨false, [1, 3, 4], 0, 0⟩ same0 apart134 where
  closed := by decide +kernel
  open' := by decide +kernel
  agree := same0_agree
  folds := by decide
  run := by decide
  edge := by decide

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
    ¬ EventuallyPeriodic (mirror x i 3) :=
  single hlo hzero checked3w1 i hc hw

/-- **One fold.** If column `i` is eventually periodic and from some tick on has no five white ticks in
a row, the fold at distance 4 is not eventually periodic. -/
theorem four_white (i : Int) (hc : EventuallyPeriodic fun t => evol x t i)
    (hw : ∃ R, ∀ t, R ≤ t → ∃ k, k ≤ 4 ∧ evol x (t + k) i = true) :
    ¬ EventuallyPeriodic (mirror x i 4) :=
  single hlo hzero checked4w4 i hc hw

/-- **Two folds.** Beside an eventually periodic column, for `d = 1, 2, 3`, the folds at the distances `d`
and `4` are not both eventually periodic. -/
theorem pair {d : Nat} (h1 : 1 ≤ d) (h3 : d ≤ 3) (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) :
    ¬ (EventuallyPeriodic (mirror x i d) ∧ EventuallyPeriodic (mirror x i 4)) := by
  have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact fun h => pair_of hlo hzero checked14 i hc h.2 h.1
  · exact fun h => pair_of hlo hzero checked24 i hc h.2 h.1
  · exact fun h => pair_of hlo hzero checked34 i hc h.2 h.1

/-- **Three folds.** For every column, with no assumption on it, and for `d = 1, 2`, the folds at the
distances `d`, `3` and `4` are not all eventually periodic. -/
theorem triple {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 2) (i : Int) :
    ¬ (EventuallyPeriodic (mirror x i d) ∧ EventuallyPeriodic (mirror x i 3) ∧
      EventuallyPeriodic (mirror x i 4)) := by
  have : d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl
  · exact triple_of hlo hzero checked134 i
  · exact triple_of hlo hzero checked234 i

end

end Rule30FoldPairs
end Ruliology.CellularAutomata
