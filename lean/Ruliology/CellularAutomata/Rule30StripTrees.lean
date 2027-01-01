module

public import Ruliology.CellularAutomata.Rule30FiniteStrips

/-!
# Strip trees

A test for one repeating word on strips of many cells. For each tick of the word there is a binary
tree. The cells east of the column, nearest first, lead to a leaf, and the leaf carries a rank.
`walk` reads two trees side by side: the cells at one tick lead down the first tree, and the cells
they force at the next tick lead down the second. It checks that the rank never rises, whatever the
cells beyond the leaf are, and that at an unchanged rank and a white tick the nearest cell is a bit
of a table. The rank is then eventually constant, the east neighbor at white ticks is eventually
periodic, and masked Jen excludes the word (`not_repeats_of_ticks`). The strips themselves are not stored: a tree is one number.

The trees see the cells right of the column only. So the rules left of it do not have to be Rule 30: each cell there may have its own rule, for example Rule 90,
as long as a white cell lets its right neighbor through (`Row`). Masked Jen holds beside all these mixtures (`Row.masked`), and `Excluded` is stated for all of
them. Rule 30 at every cell is one case (`Excluded.rule30`): there the word is excluded from every column of every row with a leftmost black cell.

The trees may also sit on the nodes of a graph (`excluded_of_path`). If a white tick may be followed by
itself, one finite check excludes every repeating list of blocks `0^r u` with `r ≥ R`, where the white
runs of the blocks may differ (`excluded_blocks`).

`Rule30LayeredStripCertificates` also ranks strips of different widths in one tree. It evolves a leaf
over a whole period of one fixed word, computes the set of strips that can follow, and needs leaves at
least as deep as the word is long. Here each tick has its own tree, two consecutive trees are read
together, and leaves may be shallower. `Rule30WildcardStripLadder` excludes the words read by an
automaton with layers of strips; the closed paths here use the tick trees instead.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30StripTrees
open Rule30Jen Rule30Realization Rule30FiniteStrips

/-- `f n`, with `n` evaluated first by the kernel. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun m _ => f (m + 1)) n

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- Widths in a tree: a leaf takes `leaf` binary digits next to a sibling, a size takes `size`. -/
structure Form where
  leaf : Nat
  size : Nat

/-- The subtree for one more cell. The last two digits of a tree are `0` for a leaf, `1` or `2` if
its white or black side is a leaf, stored first, and `3` if a size and the white side are first. -/
def child (F : Form) (t : Nat) (b : Bool) : Nat :=
  bif Nat.beq (t % 4) 0 then t
  else bif Nat.beq (t % 4) 1 then
    bif b then t >>> (2 + F.leaf) else (t >>> 2) % 2 ^ F.leaf
  else bif Nat.beq (t % 4) 2 then
    bif b then (t >>> 2) % 2 ^ F.leaf else t >>> (2 + F.leaf)
  else bif b then t >>> (2 + F.size + (t >>> 2) % 2 ^ F.size)
    else (t >>> (2 + F.size)) % 2 ^ ((t >>> 2) % 2 ^ F.size)

/-- What the leaf at the end of a tick has to satisfy: `r` is the rank before the tick, and every
leaf below a branching at this depth has a rank under `m`. -/
def target (r m : Nat) (same : Bool) (t : Nat) : Bool :=
  force t fun t => bif Nat.beq (t % 4) 0 then
    Nat.blt (t >>> 2) r || (Nat.beq (t >>> 2) r && same) else Nat.ble m r

/-- `d` is reached by the cells before the tick, the last two of them `l` and `c`, and `e` by the
cells they force after it. The list holds the bounds `m` for the depths that follow. -/
def walk (F : Form) (table : Nat) (black near : Bool) :
    List Nat → Nat → Nat → Nat → Bool → Bool → Bool
  | [], _, _, _, _, _ => false
  | m :: ms, m', d, e, l, c =>
    force d fun d => force e fun e =>
      bif Nat.beq (d % 4) 0 then
        force (d >>> 2) fun r =>
          Nat.blt r m' &&
          bif c then target r m (black || (table.testBit r == near)) (child F e (!l))
          else target r m (black || (table.testBit r == near)) (child F e false) &&
            target r m (black || (table.testBit r == near)) (child F e true)
      else walk F table black near ms m (child F d false) (child F e (xor l c)) c false &&
        walk F table black near ms m (child F d true) (child F e (!l)) c true

/-- The bounds do not rise with the depth. -/
def falling : List Nat → Nat → Bool
  | [], _ => true
  | m :: ms, m' => Nat.ble m m' && falling ms m

/-- The test for one tick: the trees before and after it. -/
def tickOK (F : Form) (ms : List Nat) (top table : Nat) (black : Bool) (d e : Nat) : Bool :=
  falling ms top &&
  walk F table black false ms top (child F d false) e black false &&
  walk F table black true ms top (child F d true) e black true

/-- The leaf reached by the cells `X n, X (n + 1), …` within `k` steps. -/
def down (F : Form) (X : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, t => t
  | k + 1, n, t => down F X k (n + 1) (child F t (X n))

theorem child_leaf {F : Form} {t : Nat} (h : t % 4 = 0) (b : Bool) : child F t b = t := by
  simp [child, h]

theorem down_leaf {F : Form} {X : Nat → Bool} {t : Nat} (h : t % 4 = 0) :
    ∀ k n, down F X k n t = t
  | 0, _ => rfl
  | k + 1, n => by rw [down, child_leaf h, down_leaf h k]

/-- One number from pieces of `b` binary digits, lowest first. Long literals are slow to read. -/
def join (b : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a ||| (join b l <<< b)

/-- The cells after a tick beside a column of color `a`. -/
def next (a : Bool) (X : Nat → Bool) : Nat → Bool
  | 0 => xor a (X 0 || X 1)
  | n + 1 => xor (X n) (X (n + 1) || X (n + 2))

/-- The cell left of cell `n`. -/
def before (a : Bool) (X : Nat → Bool) : Nat → Bool
  | 0 => a
  | n + 1 => X n

theorem next_eq (a : Bool) (X : Nat → Bool) (n : Nat) :
    next a X n = xor (before a X n) (X n || X (n + 1)) := by cases n <;> rfl

theorem beq_zero {n : Nat} (h : n = 0) : Nat.beq n 0 = true := by rw [h]; rfl

theorem beq_ne_zero {n : Nat} (h : n ≠ 0) : Nat.beq n 0 = false := by
  cases hc : Nat.beq n 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

/-- Along `X`, from depth `n + 1`, a walk ends in a rank under the bound. -/
theorem walk_under {F : Form} {table : Nat} {black near a : Bool} {X : Nat → Bool} :
    ∀ (ms : List Nat) (m' d e n : Nat), falling ms m' = true →
      walk F table black near ms m' d e (before a X n) (X n) = true →
      down F X ms.length (n + 1) d >>> 2 < m'
  | [], _, _, _, _, _, h => by simp [walk] at h
  | m :: ms, m', d, e, n, hf, h => by
    simp only [walk, force_eq] at h
    simp only [falling, Bool.and_eq_true] at hf
    by_cases hd : d % 4 = 0
    · rw [down_leaf hd]
      rw [beq_zero hd, Bool.cond_true, Bool.and_eq_true] at h
      exact Nat.blt_eq.mp h.1
    · rw [beq_ne_zero hd, Bool.cond_false, Bool.and_eq_true] at h
      refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_ble_eq_true hf.1)
      show down F X ms.length (n + 1 + 1) (child F d (X (n + 1))) >>> 2 < m
      cases hx : X (n + 1)
      · exact walk_under (a := a) ms m _ _ (n + 1) hf.2 (by rw [hx]; exact h.1)
      · exact walk_under (a := a) ms m _ _ (n + 1) hf.2 (by rw [hx]; exact h.2)

/-- Whenever the cells `Y n, …` lead from `t` to a branching, the rank at the end is under the bound
of that depth. -/
def Bounded (F : Form) (Y : Nat → Bool) : List Nat → Nat → Nat → Prop
  | [], _, _ => True
  | m :: ms, t, n =>
    (child F t (Y n) % 4 ≠ 0 → down F Y (ms.length + 1) (n + 1) (child F t (Y n)) >>> 2 < m) ∧
      Bounded F Y ms (child F t (Y n)) (n + 1)

theorem bounded_leaf {F : Form} {Y : Nat → Bool} {t : Nat} (h : t % 4 = 0) :
    ∀ ms n, Bounded F Y ms t n
  | [], _ => trivial
  | m :: ms, n => by
    refine ⟨fun hc => absurd h (by rwa [child_leaf h] at hc), ?_⟩
    rw [child_leaf h]; exact bounded_leaf h ms (n + 1)

theorem walk_bounded {F : Form} {table : Nat} {black near a : Bool} {X : Nat → Bool} :
    ∀ (ms : List Nat) (m' t e n : Nat), falling ms m' = true →
      walk F table black near ms m' (child F t (X n)) e (before a X n) (X n) = true →
      Bounded F X ms t n
  | [], _, _, _, _, _, _ => trivial
  | m :: ms, m', t, e, n, hf, h => by
    have hf' := hf
    simp only [falling, Bool.and_eq_true] at hf'
    simp only [walk, force_eq] at h
    by_cases hd : child F t (X n) % 4 = 0
    · exact ⟨fun hc => absurd hd hc, bounded_leaf hd ms (n + 1)⟩
    · rw [beq_ne_zero hd, Bool.cond_false, Bool.and_eq_true] at h
      have h' : ∃ e', walk F table black near ms m (child F (child F t (X n)) (X (n + 1))) e'
          (before a X (n + 1)) (X (n + 1)) = true := by
        cases hx : X (n + 1)
        · exact ⟨_, h.1⟩
        · exact ⟨_, h.2⟩
      obtain ⟨e', h'⟩ := h'
      exact ⟨fun _ => walk_under ms m _ e' (n + 1) hf'.2 h', walk_bounded ms m _ e' (n + 1) hf'.2 h'⟩

theorem target_spec {F : Form} {Y : Nat → Bool} {r m t k n : Nat} {same : Bool}
    (h : target r m same t = true) (hb : t % 4 ≠ 0 → down F Y k n t >>> 2 < m) :
    down F Y k n t >>> 2 < r ∨ (down F Y k n t >>> 2 = r ∧ same = true) := by
  rw [target, force_eq] at h
  by_cases ht : t % 4 = 0
  · rw [beq_zero ht, Bool.cond_true, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [down_leaf ht]
    rcases h with h | h
    · exact Or.inl (Nat.blt_eq.mp h)
    · exact Or.inr ⟨Nat.eq_of_beq_eq_true h.1, h.2⟩
  · rw [beq_ne_zero ht, Bool.cond_false] at h
    exact Or.inl (Nat.lt_of_lt_of_le (hb ht) (Nat.le_of_ble_eq_true h))

/-- The rank does not rise, and at an unchanged rank the table gives the nearest cell. -/
theorem walk_sound {F : Form} {table : Nat} {black near a : Bool} {X : Nat → Bool} :
    ∀ (ms : List Nat) (m' d e n : Nat),
      walk F table black near ms m' d e (before a X n) (X n) = true → Bounded F (next a X) ms e n →
      down F (next a X) (ms.length + 1) n e >>> 2 < down F X ms.length (n + 1) d >>> 2 ∨
        (down F (next a X) (ms.length + 1) n e >>> 2 = down F X ms.length (n + 1) d >>> 2 ∧
          (black || (table.testBit (down F X ms.length (n + 1) d >>> 2) == near)) = true)
  | [], _, _, _, _, h, _ => by simp [walk] at h
  | m :: ms, m', d, e, n, h, hb => by
    simp only [walk, force_eq] at h
    by_cases hd : d % 4 = 0
    · rw [beq_zero hd, Bool.cond_true, Bool.and_eq_true] at h
      rw [down_leaf hd]
      refine target_spec (t := child F e (next a X n)) (k := ms.length + 1) (n := n + 1) ?_ hb.1
      have h2 := h.2
      rw [next_eq]
      cases hc : X n
      · rw [hc, Bool.cond_false, Bool.and_eq_true] at h2
        cases xor (before a X n) (false || X (n + 1))
        · exact h2.1
        · exact h2.2
      · rw [hc, Bool.cond_true] at h2
        simpa using h2
    · rw [beq_ne_zero hd, Bool.cond_false, Bool.and_eq_true] at h
      refine walk_sound ms m (child F d (X (n + 1))) (child F e (next a X n)) (n + 1) ?_ hb.2
      rw [next_eq]
      show walk F table black near ms m _ _ (X n) (X (n + 1)) = true
      cases hx : X (n + 1)
      · simpa using h.1
      · simpa using h.2

/-- The rank of a row of cells in a tree. -/
def rank (F : Form) (ms : List Nat) (t : Nat) (X : Nat → Bool) : Nat :=
  down F X (ms.length + 1) 0 t >>> 2

theorem tick_walk {F : Form} {ms : List Nat} {top table d e : Nat} {black : Bool}
    (ok : tickOK F ms top table black d e = true) (X : Nat → Bool) : falling ms top = true ∧
      walk F table black (X 0) ms top (child F d (X 0)) e (before black X 0) (X 0) = true := by
  simp only [tickOK, Bool.and_eq_true] at ok
  refine ⟨ok.1.1, ?_⟩
  cases X 0
  · exact ok.1.2
  · exact ok.2

theorem tick_sound {F : Form} {ms : List Nat} {top table table' d e e' : Nat} {black black' : Bool}
    (ok : tickOK F ms top table black d e = true)
    (ok' : tickOK F ms top table' black' e e' = true) (X : Nat → Bool) :
    rank F ms e (next black X) < rank F ms d X ∨ (rank F ms e (next black X) = rank F ms d X ∧
      (black || (table.testBit (rank F ms d X) == X 0)) = true) := by
  have h' := tick_walk ok' (next black X)
  exact walk_sound ms top _ e 0 (tick_walk ok X).2 (walk_bounded ms top e e' 0 h'.1 h'.2)

/-- A sequence of numbers that never rises is eventually constant. -/
theorem eventually_const (f : Nat → Nat) (T : Nat) (h : ∀ t, T ≤ t → f (t + 1) ≤ f t) :
    ∃ N, T ≤ N ∧ ∀ t, N ≤ t → f t = f N := by
  have mono : ∀ N, T ≤ N → ∀ d, f (N + d) ≤ f N := by
    intro N hN d
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (h (N + d) (by omega)) ih
  have key : ∀ v N, T ≤ N → f N ≤ v → ∃ M, T ≤ M ∧ ∀ t, M ≤ t → f t = f M := by
    intro v
    induction v with
    | zero =>
      intro N hN hv
      refine ⟨N, hN, fun t ht => ?_⟩
      have := mono N hN (t - N)
      rw [show N + (t - N) = t by omega] at this
      omega
    | succ v ih =>
      intro N hN hv
      by_cases hc : ∃ t, N ≤ t ∧ f t < f N
      · obtain ⟨t, ht, hlt⟩ := hc
        exact ih t (by omega) (by omega)
      · refine ⟨N, hN, fun t ht => ?_⟩
        have h1 := mono N hN (t - N)
        rw [show N + (t - N) = t by omega] at h1
        have h2 : ¬ f t < f N := fun hlt => hc ⟨t, ht, hlt⟩
        omega
  exact key (f T) T (Nat.le_refl _) (Nat.le_refl _)

/-! ### Rows with any mixture of rules on the left -/

/-- A history with a leftmost black cell `lo` at the start and Rule 30 at every cell from `i` on. Each cell `p < i` has its own rule
`xor left (G p self right)`, and a white cell lets its right neighbor through: `G p false r = r`. Rule 30 is `G p = or`, Rule 90 is `G p a b = b`. -/
structure Row (x : Nat → Int → Bool) (i lo : Int) (G : Int → Bool → Bool → Bool) : Prop where
  lead : x 0 lo = true
  white : ∀ p, p < lo → x 0 p = false
  west : ∀ t p, p < i → x (t+1) p = xor (x t (p-1)) (G p (x t p) (x t (p+1)))
  open_ : ∀ p r, G p false r = r
  east : ∀ t p, i ≤ p → x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))

section
variable {x : Nat → Int → Bool} {i lo : Int} {G : Int → Bool → Bool → Bool}

/-- the leftmost black cell moves left by one cell in a tick -/
theorem Row.front (h : Row x i lo G) : ∀ t : Nat, x t (lo-t) = true ∧ ∀ p, p < lo-t → x t p = false
  | 0 => ⟨by simpa using h.lead, fun p hp => h.white p (by omega)⟩
  | t+1 => by
    obtain ⟨b, w⟩ := h.front t
    have thru : ∀ p, x t (p-1) = false → x t p = false → x (t+1) p = x t (p+1) := fun p a c => by
      by_cases l : p < i
      · rw [h.west t p l, a, c, h.open_, Bool.false_xor]
      · rw [h.east t p (by omega), a, c, Bool.false_or, Bool.false_xor]
    refine ⟨?_, fun p hp => ?_⟩
    · rw [thru _ (w _ (by omega)) (w _ (by omega)), show lo - ((t+1 : Nat) : Int) + 1 = lo - t by omega, b]
    · rw [thru _ (w _ (by omega)) (w _ (by omega)), w _ (by omega)]

/-- **Masked Jen beside every mixture.** Column `i` and, at the white ticks of column `i`, column `i+1` do not both have the period `P` from tick `T` on.
For Rule 30 alone this is `Rule30FiniteMaskedJen.masked_jen`. -/
theorem Row.masked (h : Row x i lo G) {T P : Nat} (hP : 0 < P) (h0 : ∀ t, T ≤ t → x (t+P) i = x t i)
    (h1 : ∀ t, T ≤ t → x t i = false → x (t+P) (i+1) = x t (i+1)) : False := by
  have left : ∀ t, T ≤ t → x (t+P) (i-1) = x t (i-1) := fun t ht => by
    have a := h.east t i (Int.le_refl _)
    have b := h.east (t+P) i (Int.le_refl _)
    rw [show t+P+1 = t+1+P by omega, h0 _ (by omega), a, h0 t ht] at b
    cases c : x t i
    · rw [h1 t ht c, c] at b; revert b; cases x (t+P) (i-1) <;> cases x t (i-1) <;> cases x t (i+1) <;> simp
    · rw [c] at b; revert b; cases x (t+P) (i-1) <;> cases x t (i-1) <;> simp
  have cols : ∀ d : Nat, (∀ t, T ≤ t → x (t+P) (i-d) = x t (i-d)) ∧ ∀ t, T ≤ t → x (t+P) (i-d-1) = x t (i-d-1) := by
    intro d
    induction d with
    | zero => exact ⟨by simpa using h0, by simpa using left⟩
    | succ d ih =>
      rw [show i - ((d+1 : Nat) : Int) = i-d-1 by omega]
      refine ⟨ih.2, fun t ht => ?_⟩
      have a := h.west t (i-d-1) (by omega)
      have b := h.west (t+P) (i-d-1) (by omega)
      rw [show t+P+1 = t+1+P by omega, ih.2 _ (by omega), a, ih.2 t ht, show i-d-1+1 = i-(d:Int) by omega, ih.1 t ht] at b
      revert b; cases x (t+P) (i-d-1-1) <;> cases x t (i-d-1-1) <;> simp
  have many : ∀ (n : Nat) (d : Nat), x (T+P*n) (i-d) = x T (i-d) := fun n d => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, (cols d).1 _ (by omega), ih]
  have le := Nat.le_mul_of_pos_left ((lo-i).toNat+1) hP
  have e := many ((lo-i).toNat+1) (i - (lo - ((T+P*((lo-i).toNat+1) : Nat) : Int))).toNat
  rw [show i - (((i - (lo - ((T+P*((lo-i).toNat+1) : Nat) : Int))).toNat : Nat) : Int) = lo - ((T+P*((lo-i).toNat+1) : Nat) : Int) by omega,
    (h.front _).1, (h.front T).2 _ (by omega)] at e
  cases e

/-- The cells right of column `i` at tick `t`. -/
def right (x : Nat → Int → Bool) (i : Int) (t k : Nat) : Bool := x t (i+1+k)

theorem Row.right_succ (h : Row x i lo G) (t : Nat) : right x i (t+1) = next (x t i) (right x i t) := by
  funext k
  show x (t+1) (i+1+k) = _
  rw [h.east t _ (by omega)]
  cases k with
  | zero => simp [next, right, Int.add_assoc]
  | succ k =>
    show _ = xor (x t (i+1+(k:Nat))) (x t (i+1+(k+1:Nat)) || x t (i+1+(k+2:Nat)))
    rw [show i+1+((k+1:Nat):Int)-1 = i+1+(k:Int) by omega, show i+1+((k+1:Nat):Int)+1 = i+1+((k+2:Nat):Int) by omega]

/-- Column `i` repeats the word `w` from some tick on. -/
def Repeats (x : Nat → Int → Bool) (i : Int) (w : List Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → x t i = w.getD ((t-T) % w.length) false

/-- **If every tick passes, the word is excluded** beside every mixture of rules on the left, whatever the start of the repetition. -/
theorem not_repeats_of_ticks (h : Row x i lo G) {w : List Bool} (hw : 0 < w.length)
    {F : Form} {ms : List Nat} {top : Nat} {table tree : Nat → Nat}
    (ok : ∀ p, p < w.length → tickOK F ms top (table p) (w.getD p false) (tree p)
      (tree ((p + 1) % w.length)) = true) : ¬ Repeats x i w := by
  rintro ⟨T, hT⟩
  let r : Nat → Nat := fun t => rank F ms (tree ((t - T) % w.length)) (right x i t)
  have edge : ∀ t, T ≤ t → r (t + 1) < r t ∨ (r (t + 1) = r t ∧
      (w.getD ((t - T) % w.length) false ||
        ((table ((t - T) % w.length)).testBit (r t) == x t (i + 1))) = true) := by
    intro t ht
    have h' := tick_sound (ok _ (Nat.mod_lt (t - T) hw)) (ok _ (Nat.mod_lt _ hw)) (right x i t)
    have hs : r (t + 1) = rank F ms (tree (((t - T) % w.length + 1) % w.length))
        (next (w.getD ((t - T) % w.length) false) (right x i t)) := by
      show rank F ms (tree ((t + 1 - T) % w.length)) (right x i (t + 1)) = _
      rw [h.right_succ, hT t ht, show t + 1 - T = (t - T) + 1 by omega, Nat.mod_add_mod]
    have h0 : right x i t 0 = x t (i + 1) := by
      show x t (i + 1 + ((0 : Nat) : Int)) = _
      congr 1; omega
    rw [hs, ← h0]; exact h'
  obtain ⟨N, hN, hconst⟩ := eventually_const r T fun t ht => by
    rcases edge t ht with h | h
    · exact Nat.le_of_lt h
    · exact Nat.le_of_eq h.1
  have hphase : ∀ t, T ≤ t → (t + w.length - T) % w.length = (t - T) % w.length := by
    intro t ht
    rw [show t + w.length - T = (t - T) + w.length by omega, Nat.add_mod_right]
  have hper : ∀ t, N ≤ t → x (t + w.length) i = x t i := by
    intro t ht
    rw [hT t (by omega), hT (t + w.length) (by omega), hphase t (by omega)]
  have near : ∀ t, N ≤ t → x t i = false →
      x t (i + 1) = (table ((t - T) % w.length)).testBit (r N) := by
    intro t ht hwhite
    rcases edge t (by omega) with h | h
    · rw [hconst t ht, hconst (t + 1) (by omega)] at h; omega
    · have h2 := h.2
      rw [← hT t (by omega), hwhite, hconst t ht, Bool.false_or, beq_iff_eq] at h2
      exact h2.symm
  refine h.masked hw hper fun t ht hwhite => ?_
  rw [near t ht hwhite, near (t + w.length) (by omega) (by rw [hper t ht]; exact hwhite),
    hphase t (by omega)]
end

/-- The trees of one word with their widths, bounds and tables. -/
structure Cert where
  form : Form
  top : Nat
  bounds : List Nat
  tables : List Nat
  trees : List Nat

/-- The test for tick `p` of the word. -/
def tick (w : List Bool) (c : Cert) (p : Nat) : Bool :=
  tickOK c.form c.bounds c.top (c.tables.getD p 0) (w.getD p false) (c.trees.getD p 0)
    (c.trees.getD ((p + 1) % w.length) 0)

/-- The test for `n` ticks from tick `s` on. -/
def ticks (w : List Bool) (c : Cert) (s : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => ticks w c s n && tick w c (s + n)

theorem tick_of_ticks {w : List Bool} {c : Cert} {s : Nat} :
    ∀ {n : Nat}, ticks w c s n = true → ∀ p, s ≤ p → p < s + n → tick w c p = true
  | 0, _, p, h1, h2 => absurd h2 (by omega)
  | n + 1, h, p, h1, h2 => by
    simp only [ticks, Bool.and_eq_true] at h
    by_cases e : p = s + n
    · rw [e]; exact h.2
    · exact tick_of_ticks h.1 p h1 (by omega)

/-- `0^q u` as a word. -/
def padded (q : Nat) (u : List Bool) : List Bool := List.replicate q false ++ u

/-- **The word is excluded beside every mixture**: it does not repeat in a column of a row with a leftmost black cell, with Rule 30 at the column and right of it,
and any rules of the kind `Row` left of it. -/
def Excluded (w : List Bool) : Prop :=
  ∀ ⦃x : Nat → Int → Bool⦄ ⦃i lo : Int⦄ ⦃G : Int → Bool → Bool → Bool⦄, Row x i lo G → ¬ Repeats x i w

/-- Reading a position in a block of copies reads the corresponding position in one word. -/
theorem getD_copies (w : List Bool) : ∀ d n : Nat, n < d * w.length →
    (List.replicate d w).flatten.getD n false = w.getD (n % w.length) false
  | 0, _, h => by simp at h
  | d + 1, n, h => by
    rw [List.replicate_succ, List.flatten_cons, List.getD_eq_getElem?_getD]
    by_cases l : n < w.length
    · rw [List.getElem?_append_left l, Nat.mod_eq_of_lt l, List.getD_eq_getElem?_getD]
    · rw [Nat.succ_mul] at h
      rw [List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
        getD_copies w d _ (by omega),
        ← Nat.mod_eq_sub_mod (by omega)]

/-- A column repeating a word also repeats any positive number of copies of it. -/
theorem excluded_of_copies {w : List Bool} {d : Nat} (hd : 0 < d) (hw : 0 < w.length)
    (h : Excluded (List.replicate d w).flatten) : Excluded w := fun _ _ _ _ row ⟨T, rep⟩ =>
  h row ⟨T, fun t ht => by
    have e : (List.replicate d w).flatten.length = d * w.length := by simp
    rw [rep t ht, e, getD_copies w d _ (Nat.mod_lt _ (Nat.mul_pos hd hw)),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)]⟩

/-- The word is excluded from every column of every Rule 30 row with a leftmost black cell. -/
def Excluded30 (w : List Bool) : Prop :=
  ∀ ⦃x : Int → Bool⦄ ⦃lo : Int⦄, x lo = true → (∀ p, p < lo → x p = false) →
    ∀ i : Int, ¬ EventuallyWord x i w

/-- Rule 30 at every cell is one of the mixtures. -/
theorem row_rule30 {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) :
    Row (evol x) i lo fun _ a b => a || b :=
  ⟨hlo, hzero, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Excluded.rule30 {w : List Bool} (h : Excluded w) : Excluded30 w := fun _ _ hlo hzero i => h (row_rule30 hlo hzero i)

theorem excluded_of_ticks {w : List Bool} (c : Cert) (hw : 0 < w.length)
    (ok : ∀ p, p < w.length → tick w c p = true) : Excluded w := fun _ _ _ _ h =>
  not_repeats_of_ticks h hw (table := fun p => c.tables.getD p 0)
    (tree := fun p => c.trees.getD p 0) ok

/-- **One word, one check.** -/
theorem excluded_of_check {w : List Bool} (c : Cert) (hw : 0 < w.length)
    (ok : ticks w c 0 w.length = true) : Excluded w :=
  excluded_of_ticks c hw fun p hp => tick_of_ticks ok p (Nat.zero_le _) (by omega)

/-! ### A tick that may repeat

The trees may sit on a graph instead of one word: a word is excluded as soon as its ticks follow the
edges of the graph. With one extra edge, from a tick to itself, a finite check settles a white run of
every length, and rows of blocks with different white runs. -/

/-- The nodes of `l`, in order, lead from `a` to `b` along the edges `E`. -/
def Path (E : Nat → Nat → Prop) : Nat → List Nat → Nat → Prop
  | a, [], b => a = b
  | a, p :: l, b => p = a ∧ ∃ q, E p q ∧ Path E q l b

theorem Path.append {E : Nat → Nat → Prop} : ∀ {l l' : List Nat} {a b c : Nat},
    Path E a l b → Path E b l' c → Path E a (l ++ l') c
  | [], _, _, _, _, h, h' => by have h : _ = _ := h; subst h; exact h'
  | _ :: _, _, _, _, _, ⟨h, q, hq, hl⟩, h' => ⟨h, q, hq, hl.append h'⟩

theorem Path.edge {E : Nat → Nat → Prop} : ∀ {l : List Nat} {a b : Nat}, Path E a l b →
    ∀ i, i < l.length → E ((l ++ [b]).getD i 0) ((l ++ [b]).getD (i + 1) 0)
  | [], _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | p :: l, a, b, ⟨h, q, hq, hl⟩, 0, _ => by
    have hh : (l ++ [b]).getD 0 0 = q := by
      cases l with
      | nil => exact Eq.symm hl
      | cons p' l => exact hl.1
    show E p ((l ++ [b]).getD 0 0)
    rw [hh]; exact hq
  | p :: l, a, b, ⟨h, q, hq, hl⟩, i + 1, hi => by
    simpa using hl.edge i (by simpa using hi)

theorem Path.run {E : Nat → Nat → Prop} : ∀ (n a : Nat),
    (∀ p, a ≤ p → p < a + n → E p (p + 1)) → Path E a (List.range' a n) (a + n)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    refine ⟨rfl, a + 1, h a (Nat.le_refl _) (by omega), ?_⟩
    rw [show a + (n + 1) = a + 1 + n by omega]
    exact Path.run n (a + 1) fun p h1 h2 => h p (by omega) (by omega)

theorem Path.stay {E : Nat → Nat → Prop} {a : Nat} (h : E a a) :
    ∀ n, Path E a (List.replicate n a) a
  | 0 => rfl
  | n + 1 => ⟨rfl, a, h, Path.stay h n⟩

/-- The test for the step from tick `p` of the word to tick `q`. -/
def step (w : List Bool) (c : Cert) (p q : Nat) : Bool :=
  tickOK c.form c.bounds c.top (c.tables.getD p 0) (w.getD p false) (c.trees.getD p 0)
    (c.trees.getD q 0)

/-- **A closed path excludes the colors it reads.** -/
theorem excluded_of_path {v : List Bool} (c : Cert) {l : List Nat} (hl : 0 < l.length)
    (h : Path (fun p q => step v c p q = true) (l.getD 0 0) l (l.getD 0 0)) :
    Excluded (l.map fun p => v.getD p false) := fun _ _ _ _ h' =>
  not_repeats_of_ticks h' (by simpa using hl)
    (table := fun i => c.tables.getD (l.getD i 0) 0) (tree := fun i => c.trees.getD (l.getD i 0) 0)
    fun i hi => by
      have hi : i < l.length := by simpa using hi
      have e := h.edge i hi
      have e1 : (l ++ [l.getD 0 0]).getD i 0 = l.getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have e2 : (l ++ [l.getD 0 0]).getD (i + 1) 0 = l.getD ((i + 1) % l.length) 0 := by
        by_cases hc : i + 1 < l.length
        · rw [Nat.mod_eq_of_lt hc]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hc]
        · obtain hc : i + 1 = l.length := by omega
          rw [hc, Nat.mod_self]
          simp [List.getD_eq_getElem?_getD]
      have e3 : (l.map fun p => v.getD p false).getD i false = v.getD (l.getD i 0) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [e1, e2] at e
      rw [e3, List.length_map]
      exact e

private theorem read_from (v : List Bool) (h : Nat) :
    (List.range' h (v.length - h)).map (fun p => v.getD p false) = v.drop h := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have : h + n < v.length := by simp at h2; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

private theorem read_to (R h : Nat) (u : List Bool) (hh : h ≤ R) :
    (List.range' 0 h).map (fun p => (padded R u).getD p false) = List.replicate h false := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have : n < R := by simp at h2; omega
    simp [padded, List.getD_eq_getElem?_getD, List.getElem?_append_left, this]

/-- The nodes of the block `0^(R + n) u`: tick `h` is passed `n` more times. -/
private def nodes (P h n : Nat) : List Nat :=
  List.range' 0 h ++ (List.replicate n h ++ List.range' h (P - h))

private theorem nodes_read {R h r : Nat} {u : List Bool} (hh : h < R) (hr : R ≤ r) :
    (nodes (padded R u).length h (r - R)).map (fun p => (padded R u).getD p false) =
      padded r u := by
  have hd : (padded R u).drop h = List.replicate (R - h) false ++ u := by
    simp [padded, List.drop_append, show h - R = 0 by omega]
  have hc : (padded R u).getD h false = false := by
    simp [padded, List.getD_eq_getElem?_getD, List.getElem?_append_left, hh]
  rw [nodes, List.map_append, List.map_append, read_to R h u (by omega), read_from, hd,
    List.map_replicate, hc, ← List.append_assoc, ← List.append_assoc,
    List.replicate_append_replicate, List.replicate_append_replicate,
    show h + (r - R) + (R - h) = r by omega]
  rfl

private theorem nodes_path {v : List Bool} {c : Cert} {h : Nat} (hh : h < v.length)
    (ok : ∀ p, p < v.length → tick v c p = true) (loop : step v c h h = true) (n : Nat) :
    Path (fun p q => step v c p q = true) 0 (nodes v.length h n) 0 := by
  have fwd : ∀ p, p + 1 < v.length → step v c p (p + 1) = true := fun p hp => by
    have := ok p (by omega)
    rwa [tick, Nat.mod_eq_of_lt hp] at this
  have back : step v c (v.length - 1) 0 = true := by
    have := ok (v.length - 1) (by omega)
    rwa [tick, show v.length - 1 + 1 = v.length by omega, Nat.mod_self] at this
  have h1 := Path.run (E := fun p q => step v c p q = true) h 0 fun p _ hp => fwd p (by omega)
  have h2 := Path.run (E := fun p q => step v c p q = true) (v.length - 1 - h) h
    fun p _ hp => fwd p (by omega)
  rw [Nat.zero_add] at h1
  rw [show h + (v.length - 1 - h) = v.length - 1 by omega] at h2
  have h3 : Path (fun p q => step v c p q = true) (v.length - 1) [v.length - 1] 0 :=
    ⟨rfl, 0, back, rfl⟩
  have e : List.range' h (v.length - h) =
      List.range' h (v.length - 1 - h) ++ [v.length - 1] := by
    rw [show v.length - h = v.length - 1 - h + 1 by omega, List.range'_concat]
    simp; omega
  rw [nodes, e]
  exact h1.append ((Path.stay loop n).append (h2.append h3))

/-- Blocks `0^r u`, one for each entry `r` of the list. -/
def blocks (u : List Bool) (rs : List Nat) : List Bool := rs.flatMap fun r => padded r u

/-- **One check for all long white runs.** If the ticks of `0^R u` pass and a white tick `h` may
repeat, then every nonempty list of blocks `0^r u` with `r ≥ R` is excluded. The white runs of the
blocks may differ. -/
theorem excluded_blocks {R h : Nat} {u : List Bool} (c : Cert) (hh : h < R)
    (ok : ∀ p, p < (padded R u).length → tick (padded R u) c p = true)
    (loop : step (padded R u) c h h = true) (rs : List Nat) (hne : rs ≠ [])
    (hrs : ∀ r, r ∈ rs → R ≤ r) : Excluded (blocks u rs) := by
  have hv : h < (padded R u).length := by simp [padded]; omega
  let l := rs.flatMap fun r => nodes (padded R u).length h (r - R)
  have hpath : ∀ rs : List Nat, Path (fun p q => step (padded R u) c p q = true) 0
      (rs.flatMap fun r => nodes (padded R u).length h (r - R)) 0 := by
    intro rs
    induction rs with
    | nil => exact rfl
    | cons r rs ih => rw [List.flatMap_cons]; exact (nodes_path hv ok loop _).append ih
  have hread : ∀ rs : List Nat, (∀ r, r ∈ rs → R ≤ r) →
      (rs.flatMap fun r => nodes (padded R u).length h (r - R)).map
        (fun p => (padded R u).getD p false) = blocks u rs := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro hr
      rw [List.flatMap_cons, List.map_append, nodes_read hh (hr r (by simp)),
        ih fun q hq => hr q (by simp [hq])]
      rfl
  have hlen : 0 < l.length := by
    cases rs with
    | nil => exact absurd rfl hne
    | cons r rs => simp only [l, List.flatMap_cons, nodes, List.length_append, List.length_range']; omega
  have h0 : l.getD 0 0 = 0 := by
    have := hpath rs
    cases hl : l with
    | nil => rfl
    | cons a t =>
      have h' : Path (fun p q => step (padded R u) c p q = true) 0 (a :: t) 0 := hl ▸ this
      exact h'.1
  rw [← hread rs hrs]
  exact excluded_of_path c hlen (by rw [h0]; exact hpath rs)

/-- One block: `0^r u` for every `r ≥ R`. -/
theorem excluded_long {R h : Nat} {u : List Bool} (c : Cert) (hh : h < R)
    (ok : ∀ p, p < (padded R u).length → tick (padded R u) c p = true)
    (loop : step (padded R u) c h h = true) (r : Nat) (hr : R ≤ r) : Excluded (padded r u) := by
  have := excluded_blocks c hh ok loop [r] (by simp) (by simpa using hr)
  simpa [blocks] using this

/-- An excluded word is not the end of the center column of the single black cell. -/
theorem Excluded30.center {w : List Bool} (h : Excluded30 w) :
    ¬ Rule30StripCertificates.EventuallyWord w := fun hc =>
  h (x := seed) (lo := 0) (by decide) (fun p hp => by simp [seed]; omega) 0
    ((eventuallyWord_periodic_and_seed_iff seed 0 w).2.mpr hc)

end Ruliology.CellularAutomata.Rule30StripTrees
