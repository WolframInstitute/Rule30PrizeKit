module

public import Ruliology.CellularAutomata.Rule30StripTrees

/-!
# Strip trees whose values fall beside `0111`

Drive a right half by `0111` and look at it at the white ticks, once per block of four ticks. A tree
gives a value to every row by reading its first cells. `check` tests, for all rows that start with
given cells and a white one, that the value falls in one block (`fourth`), or stays at `1` or at one
other value `stay`. Large trees can be checked in independent parts, and `split` joins the parts.

After one block the last four cells of a strip are unknown, so the walk may stop above the leaves.
Therefore each branching with two branchings below it stores a bound on the values below it.
`Fine` says that a row respects the bounds on its own way down. The check of a row proves this for
that row, and uses it for the next row, so the bounds need no check of their own.

`Rule30PeriodFour0111TileStacks` uses this module.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FallingTrees
open Rule30StripTrees (force force_eq next)

set_option autoImplicit false

/-! ### One block on a strip, read cell by cell -/

/-- The row one block later, right of a column that reads `0111`. -/
def fourth (X : Nat → Bool) : Nat → Bool := next true (next true (next true (next false X)))

def pack (a b c d e f g h : Bool) : Nat :=
  a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat + 64 * g.toNat +
    128 * h.toNat

/-- The two newest cells of each of the four rows of a block, after `m + 5` cells of the first. -/
def state (X : Nat → Bool) (m : Nat) : Nat :=
  pack (X (m + 3)) (X (m + 4)) (next false X (m + 2)) (next false X (m + 3))
    (next true (next false X) (m + 1)) (next true (next false X) (m + 2))
    (next true (next true (next false X)) m) (next true (next true (next false X)) (m + 1))

/-- Nine bits for each state and next cell: the new state and the next cell of the last row. -/
def table : Nat := 0x2b954be5d2b170bc543b9d4fe7d3b1f0fc74399c4b65939160b47029944f679291e0f4506bb55bedd6b371bcd47bbd5fefd7b3f1fcf479bc5b6d979361b4f069b45f6f9693e1f4d063b159ecd633319cc433994de6d331b0dc643198596c931321946061b04d669611a0d4c0239149e4d231309c4473b95deed733b1dce471b8496497112094e021905d6e9213a1d440abd56bf5dab572bd54bbdd6ff7dbb5f2fd74b9dc6b759b9562b570a9d46f779a95e2f550ebf57bfddeb773bdd4fbfd7fffdfb7f3fdf4f9fc7b7d9f9763b5f0e9f47f7f9e97e3f5d0e3f179fcde37339dc4b3d96df6db35b2dd64b1d8797c9b17239560e1f06d769e15a2d5c0a3d169f4da35329d44f3f97dfedf37b3dde4f1f869749f152295e0a1d07d7e9a17a3d5408bc563f1d8b4723d149bcd67f3d9b4f27d3499cc6371999462353089c467739894e275104ba553e9d4b2713c945bad57ebd5b2f17cb459ac536995926134b049a4576b9492e1749043a151e8d432311c8493c965f2d934b25d2491c85168991221152041a065729414a2548083c161f0d834321d0453a955ead532b15ca451a8617095142214a081c0556a9812a155000b8543e1d0b0703c141b8d47e3d1b0f07c34198c43619190603430098447639090e07410cbe573f9dcb6733d94dbed77fbddb6f37db4d9ec73799d966335b0c9e4777b9c96e37590c3e171f8dc36331d84138945e2d130b05c24118871789116231420c1e045629c10a05580038141e0d030301c04d3e975fadd36b35da4d1e841609d102015a00180757a9016a35400

def read (s : Nat) (b : Bool) : Nat := (table >>> (9 * (2 * s + b.toNat))) % 512

def out (t : Nat) : Bool := Nat.ble 256 t

private theorem read_pack : ∀ a b c d e f g h x : Bool,
    let p := xor a (b || x); let q := xor c (d || p); let r := xor e (f || q)
    read (pack a b c d e f g h) x % 256 = pack b x d p f q h r ∧
      out (read (pack a b c d e f g h) x) = xor g (h || r) := by decide +kernel

theorem read_state (X : Nat → Bool) (m : Nat) :
    read (state X m) (X (m + 5)) % 256 = state X (m + 1) ∧
      out (read (state X m) (X (m + 5))) = fourth X (m + 1) :=
  read_pack _ _ _ _ _ _ _ _ _

def first (a b c d e : Bool) : Nat :=
  let p0 := xor false (a || b); let p1 := xor a (b || c); let p2 := xor b (c || d)
  let p3 := xor c (d || e)
  let q0 := xor true (p0 || p1); let q1 := xor p0 (p1 || p2); let q2 := xor p1 (p2 || p3)
  pack d e p2 p3 q1 q2 (xor true (q0 || q1)) (xor q0 (q1 || q2))

def head (a b c d e : Bool) : Bool :=
  let p0 := xor false (a || b); let p1 := xor a (b || c); let p2 := xor b (c || d)
  let p3 := xor c (d || e)
  let q0 := xor true (p0 || p1); let q1 := xor p0 (p1 || p2); let q2 := xor p1 (p2 || p3)
  xor true (xor true (q0 || q1) || xor q0 (q1 || q2))

/-! ### Trees -/

/-- Widths in a tree, and the second value that may stay. -/
structure Form where
  leaf : Nat
  size : Nat
  cap : Nat
  stay : Nat

/-- The subtree for one more cell. The last two digits of a tree are `0` for a leaf, `1` or `2` if
its white or black side is a leaf, stored first, and `3` if a size, a bound and the white side are
first. -/
def child (F : Form) (t : Nat) (b : Bool) : Nat :=
  bif Nat.beq (t % 4) 0 then t
  else bif Nat.beq (t % 4) 1 then
    bif b then t >>> (2 + F.leaf) else (t >>> 2) % 2 ^ F.leaf
  else bif Nat.beq (t % 4) 2 then
    bif b then (t >>> 2) % 2 ^ F.leaf else t >>> (2 + F.leaf)
  else bif b then t >>> (2 + F.size + F.cap + (t >>> 2) % 2 ^ F.size)
    else (t >>> (2 + F.size + F.cap)) % 2 ^ ((t >>> 2) % 2 ^ F.size)

/-- The bound stored at a branching. -/
def cap (F : Form) (t : Nat) : Nat := (t >>> (2 + F.size)) % 2 ^ F.cap

/-- Follow `k` cells of the row, from cell `n` on. -/
def down (F : Form) (X : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, t => t
  | k + 1, n, t => down F X k (n + 1) (child F t (X n))

/-- All values that may follow the value `u` are smaller than this. -/
def lim (F : Form) (u : Nat) : Nat := bif Nat.beq u 1 || Nat.beq u F.stay then u + 1 else u

/-- All values below `t` are smaller than `l`, by the stored bounds. -/
def under (F : Form) (l : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, t => force t fun t => bif Nat.beq (t % 4) 0 then Nat.blt (t >>> 2) l
    else bif Nat.beq (t % 4) 3 then Nat.blt (cap F t) l
    else under F l f (child F t false) && under F l f (child F t true)

def free (F : Form) (l : Nat) : Nat → Nat → Nat → Bool
  | 0, _, e => under F l 64 e
  | j + 1, s, e => force s fun s => force e fun e =>
    bif Nat.beq (e % 4) 0 then Nat.blt (e >>> 2) l
    else (force (read s false) fun t => free F l j (t % 256) (child F e (out t))) &&
      force (read s true) fun t => free F l j (t % 256) (child F e (out t))

/-- `d` is reached by the row, `s` holds the newest cells of the four rows of the block, and `e` is
reached by the row one block later. No value below `d` may exceed `m`. -/
def go (F : Form) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | f + 1, m, d, s, e => force d fun d => force s fun s => force e fun e =>
    bif Nat.beq (d % 4) 0 then force (d >>> 2) fun u =>
      Nat.ble u m && force (lim F u) fun l => free F l 4 s e
    else force (bif Nat.beq (d % 4) 3 then cap F d else m) fun m' => Nat.ble m' m &&
      ((force (read s false) fun t => go F f m' (child F d false) (t % 256) (child F e (out t))) &&
      force (read s true) fun t => go F f m' (child F d true) (t % 256) (child F e (out t)))

/-- Follow the cells `l`, then check all strips below. -/
def follow (F : Form) (m : Nat) : List Bool → Nat → Nat → Nat → Bool
  | [], d, s, e => go F 64 m d s e
  | x :: l, d, s, e => force d fun d => force e fun e => force (read s x) fun t =>
    follow F m l (child F d x) (t % 256) (child F e (out t))

/-- The least bound on the way along the cells `l`, and `m`. -/
def along (F : Form) : List Bool → Nat → Nat → Nat
  | [], m, _ => m
  | b :: l, m, d => force d fun d => force (bif Nat.beq (d % 4) 3 then min m (cap F d) else m) fun m =>
    along F l m (child F d b)

def path (F : Form) (t : Nat) : List Bool → Nat
  | [] => t
  | b :: l => path F (child F t b) l

/-- The check of the strips in tree `d` that start with the cells `l`. No value exceeds `m`. -/
def check (F : Form) (m d : Nat) : List Bool → Bool
  | x0 :: x1 :: x2 :: x3 :: x4 :: l => Nat.ble l.length 59 &&
    follow F (along F (x0 :: x1 :: x2 :: x3 :: x4 :: l) m d) l (path F d [x0, x1, x2, x3, x4])
      (first x0 x1 x2 x3 x4) (path F d [head x0 x1 x2 x3 x4])
  | _ => false

/-! ### Soundness -/

theorem child_leaf {F : Form} {t : Nat} (h : t % 4 = 0) (b : Bool) : child F t b = t := by
  rw [child, show Nat.beq (t % 4) 0 = true from Nat.beq_eq.mpr h, Bool.cond_true]

theorem down_leaf {F : Form} {X : Nat → Bool} {t : Nat} (h : t % 4 = 0) : ∀ k n, down F X k n t = t
  | 0, _ => rfl
  | k + 1, n => by rw [down, child_leaf h, down_leaf h k]

theorem down_end (F : Form) (X : Nat → Bool) : ∀ k n t,
    down F X (k + 1) n t = child F (down F X k n t) (X (n + k))
  | 0, _, _ => rfl
  | k + 1, n, t => by
    rw [down, down_end F X k (n + 1), down, show n + 1 + k = n + (k + 1) by omega]

theorem down_succ (F : Form) (X : Nat → Bool) (k t : Nat) :
    down F X (k + 1) 0 t = child F (down F X k 0 t) (X k) := by rw [down_end, Nat.zero_add]

theorem down_stay {F : Form} {X : Nat → Bool} {t k : Nat} (h : down F X k 0 t % 4 = 0) :
    ∀ j, down F X (k + j) 0 t = down F X k 0 t
  | 0 => rfl
  | j + 1 => by rw [← Nat.add_assoc, down_succ, down_stay h j, child_leaf h]

private theorem beq_zero {n : Nat} (h : n % 4 = 0) : Nat.beq (n % 4) 0 = true := Nat.beq_eq.mpr h

private theorem beq_no {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp e) h

/-- The value of a row in a tree. -/
def value (F : Form) (D : Nat) (X : Nat → Bool) : Nat := down F X 128 0 D >>> 2

/-- The row reaches a leaf, and its value respects the bounds it meets. -/
def Fine (F : Form) (D : Nat) (X : Nat → Bool) : Prop :=
  (∃ k, k ≤ 128 ∧ down F X k 0 D % 4 = 0) ∧
    ∀ n, down F X n 0 D % 4 = 3 → value F D X ≤ cap F (down F X n 0 D)

theorem value_of {F : Form} {D k : Nat} {X : Nat → Bool} (h : down F X k 0 D % 4 = 0) (hk : k ≤ 128) :
    value F D X = down F X k 0 D >>> 2 := by
  rw [value, ← down_stay h (128 - k), show k + (128 - k) = 128 by omega]

theorem value_leaf {F : Form} {D k : Nat} {X : Nat → Bool} (fine : Fine F D X)
    (h : down F X k 0 D % 4 = 0) : value F D X = down F X k 0 D >>> 2 := by
  obtain ⟨⟨j, hj, a⟩, _⟩ := fine
  rw [value_of a hj, ← down_stay a k, Nat.add_comm, down_stay h]

theorem under_sound {F : Form} {D l : Nat} {X : Nat → Bool} (fine : Fine F D X) : ∀ (f k : Nat),
    under F l f (down F X k 0 D) = true → value F D X < l
  | 0, _, h => by simp [under] at h
  | f + 1, k, h => by
    rw [under, force_eq] at h
    by_cases g : down F X k 0 D % 4 = 0
    · rw [beq_zero g, Bool.cond_true] at h
      rw [value_leaf fine g]
      exact Nat.blt_eq.mp h
    · rw [beq_no g, Bool.cond_false] at h
      by_cases g' : down F X k 0 D % 4 = 3
      · rw [show Nat.beq (down F X k 0 D % 4) 3 = true from Nat.beq_eq.mpr g', Bool.cond_true] at h
        exact Nat.lt_of_le_of_lt (fine.2 k g') (Nat.blt_eq.mp h)
      · rw [beq_no g', Bool.cond_false, Bool.and_eq_true] at h
        apply under_sound fine f (k + 1)
        rw [down_succ]
        cases X k
        · exact h.1
        · exact h.2

theorem free_sound {F : Form} {X : Nat → Bool} {l D : Nat} (fine : Fine F D (fourth X)) : ∀ (j r : Nat),
    free F l j (state X r) (down F (fourth X) (r + 1) 0 D) = true → value F D (fourth X) < l
  | 0, r, h => under_sound fine 64 (r + 1) h
  | j + 1, r, h => by
    rw [free, force_eq, force_eq] at h
    by_cases g : down F (fourth X) (r + 1) 0 D % 4 = 0
    · rw [beq_zero g, Bool.cond_true] at h
      rw [value_leaf fine g]
      exact Nat.blt_eq.mp h
    · rw [beq_no g, Bool.cond_false, Bool.and_eq_true, force_eq, force_eq] at h
      have a : free F l j (read (state X r) (X (r + 5)) % 256)
          (child F (down F (fourth X) (r + 1) 0 D) (out (read (state X r) (X (r + 5))))) = true := by
        cases X (r + 5)
        · exact h.1
        · exact h.2
      rw [(read_state X r).1, (read_state X r).2, ← down_succ] at a
      exact free_sound fine j (r + 1) a

/-- What a passed check says about a row. -/
def Step (F : Form) (M D : Nat) (X : Nat → Bool) : Prop :=
  Fine F D X ∧ value F D X ≤ M ∧
    (Fine F D (fourth X) → value F D (fourth X) < lim F (value F D X))

theorem go_sound {F : Form} {X : Nat → Bool} {D : Nat} : ∀ (f m r : Nat), r + 5 + f ≤ 128 →
    go F f m (down F X (r + 5) 0 D) (state X r) (down F (fourth X) (r + 1) 0 D) = true →
    (∃ k, k ≤ 128 ∧ down F X k 0 D % 4 = 0) ∧ value F D X ≤ m ∧
      (∀ n, r + 5 ≤ n → down F X n 0 D % 4 = 3 → value F D X ≤ cap F (down F X n 0 D)) ∧
      (Fine F D (fourth X) → value F D (fourth X) < lim F (value F D X))
  | 0, _, _, _, h => by simp [go] at h
  | f + 1, m, r, hr, h => by
    rw [go, force_eq, force_eq, force_eq] at h
    by_cases g : down F X (r + 5) 0 D % 4 = 0
    · rw [beq_zero g, Bool.cond_true, force_eq, Bool.and_eq_true, force_eq] at h
      have v := value_of g (by omega)
      rw [← v] at h
      refine ⟨⟨r + 5, by omega, g⟩, Nat.le_of_ble_eq_true h.1, fun n hn e => ?_,
        fun fine => free_sound fine 4 r h.2⟩
      rw [show n = r + 5 + (n - (r + 5)) by omega, down_stay g, g] at e
      exact absurd e (by decide)
    · rw [beq_no g, Bool.cond_false, force_eq, Bool.and_eq_true, Bool.and_eq_true, force_eq,
        force_eq] at h
      have le := Nat.le_of_ble_eq_true h.1
      have a : go F f (bif Nat.beq (down F X (r + 5) 0 D % 4) 3 then cap F (down F X (r + 5) 0 D) else m)
          (child F (down F X (r + 5) 0 D) (X (r + 5))) (read (state X r) (X (r + 5)) % 256)
          (child F (down F (fourth X) (r + 1) 0 D) (out (read (state X r) (X (r + 5))))) = true := by
        cases X (r + 5)
        · exact h.2.1
        · exact h.2.2
      rw [(read_state X r).1, (read_state X r).2, ← down_succ, ← down_succ] at a
      obtain ⟨leaf, small, caps, nx⟩ := go_sound f _ (r + 1) (by omega) a
      refine ⟨leaf, Nat.le_trans small le, fun n hn e => ?_, nx⟩
      by_cases i : n = r + 5
      · subst i
        rwa [show Nat.beq (down F X (r + 5) 0 D % 4) 3 = true from Nat.beq_eq.mpr e,
          Bool.cond_true] at small
      · exact caps n (by omega) e

/-- The row starts with the cells `l` from site `n` on. -/
def Starts (X : Nat → Bool) : Nat → List Bool → Prop
  | _, [] => True
  | n, b :: l => X n = b ∧ Starts X (n + 1) l

theorem starts_append {X : Nat → Bool} : ∀ {l : List Bool} {n : Nat}, Starts X n l →
    Starts X n (l ++ [X (n + l.length)])
  | [], _, _ => ⟨rfl, trivial⟩
  | b :: l, n, h => ⟨h.1, by
      have := starts_append h.2
      rwa [show n + 1 + l.length = n + (b :: l).length by simp only [List.length_cons]; omega] at this⟩

theorem follow_sound {F : Form} {X : Nat → Bool} {D m : Nat} : ∀ (l : List Bool) (r : Nat),
    r + l.length ≤ 59 → Starts X (r + 5) l →
    follow F m l (down F X (r + 5) 0 D) (state X r) (down F (fourth X) (r + 1) 0 D) = true →
    go F 64 m (down F X (r + l.length + 5) 0 D) (state X (r + l.length))
      (down F (fourth X) (r + l.length + 1) 0 D) = true
  | [], _, _, _, h => h
  | x :: l, r, hr, hx, h => by
    rw [follow, force_eq, force_eq, force_eq, ← hx.1, (read_state X r).1, (read_state X r).2,
      ← down_succ, ← down_succ] at h
    rw [List.length_cons] at hr ⊢
    have := follow_sound l (r + 1) (by omega) (by
      have := hx.2
      rwa [show r + 5 + 1 = r + 1 + 5 by omega] at this) h
    rwa [show r + 1 + l.length = r + (l.length + 1) by omega] at this

theorem along_sound {F : Form} {X : Nat → Bool} {D : Nat} : ∀ (l : List Bool) (m n : Nat),
    Starts X n l → along F l m (down F X n 0 D) ≤ m ∧ ∀ i, n ≤ i → i < n + l.length →
      down F X i 0 D % 4 = 3 → along F l m (down F X n 0 D) ≤ cap F (down F X i 0 D)
  | [], _, _, _ => ⟨Nat.le_refl _, fun i a b _ => by simp only [List.length_nil] at b; omega⟩
  | b :: l, m, n, hx => by
    rw [along, force_eq, force_eq, ← hx.1, ← down_succ]
    have h := along_sound (F := F) (D := D) l
      (bif Nat.beq (down F X n 0 D % 4) 3 then min m (cap F (down F X n 0 D)) else m) (n + 1) hx.2
    refine ⟨Nat.le_trans h.1 ?_, fun i lo hi e => ?_⟩
    · cases Nat.beq (down F X n 0 D % 4) 3
      · exact Nat.le_refl _
      · exact Nat.min_le_left _ _
    · by_cases g : i = n
      · subst g
        refine Nat.le_trans h.1 ?_
        rw [show Nat.beq (down F X i 0 D % 4) 3 = true from Nat.beq_eq.mpr e]
        exact Nat.min_le_right _ _
      · rw [List.length_cons] at hi
        exact h.2 i (by omega) (by omega) e

/-- Every row that starts with `l` passes the check. -/
def Passes (F : Form) (M D : Nat) (l : List Bool) : Prop := ∀ X, Starts X 0 l → Step F M D X

theorem of_check {F : Form} {M D : Nat} : ∀ {l : List Bool}, check F M D l = true → Passes F M D l
  | x0 :: x1 :: x2 :: x3 :: x4 :: l, h => fun X hx => by
    have al := along_sound (F := F) (D := D) _ M 0 hx
    obtain ⟨rfl, rfl, rfl, rfl, rfl, hx⟩ := hx
    rw [check, Bool.and_eq_true] at h
    have len := Nat.le_of_ble_eq_true h.1
    have g := follow_sound (D := D) l 0 (by omega) hx h.2
    obtain ⟨leaf, small, caps, nx⟩ := go_sound 64 _ (0 + l.length) (by omega) g
    refine ⟨⟨leaf, fun n e => ?_⟩, Nat.le_trans small al.1, nx⟩
    by_cases i : n < l.length + 5
    · exact Nat.le_trans small (al.2 n (Nat.zero_le _) (by simp only [List.length_cons]; omega) e)
    · exact caps n (by omega) e
  | [], h => by simp [check] at h
  | [_], h => by simp [check] at h
  | [_, _], h => by simp [check] at h
  | [_, _, _], h => by simp [check] at h
  | [_, _, _, _], h => by simp [check] at h

theorem split {F : Form} {M D : Nat} {l : List Bool} (h0 : Passes F M D (l ++ [false]))
    (h1 : Passes F M D (l ++ [true])) : Passes F M D l := fun X hx => by
  have := starts_append hx
  cases e : X (0 + l.length)
  · rw [e] at this; exact h0 X this
  · rw [e] at this; exact h1 X this

end Ruliology.CellularAutomata.Rule30FallingTrees
