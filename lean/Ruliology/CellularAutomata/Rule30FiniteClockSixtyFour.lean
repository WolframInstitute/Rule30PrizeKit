module

public import Ruliology.CellularAutomata.Rule30FiniteClockCertificate

/-!
# Finite clocks 32 and 64 at every spatial width, from pools reduced by time rotation

`Rule30FiniteClockCertificate` (Troy Lowry with OpenAI Codex) proves that a pool of temporal
profile pairs closed under adjoining a column on the left covers every finite spatial width at
its clock, and `Rule30FiniteClockSixteen` checks a 68-node pool at clock 16. That checker finds
each left extension by scanning the pool and compares profiles tick by tick, and the pools grow
fast: 2116 pairs at clock 32 and 171780 at clock 64.

Shifting time by one tick is a symmetry of the right-diagonal recurrence, so one profile pair per
rotation class is enough: 75 classes at clock 32 and 2726 at clock 64. Here each node names its
two left extensions by an index and a shift, and every comparison is one operation on a whole
word, so the check is linear in the number of classes.

Each node also carries a rank, a lower bound for the number of columns on its left. The check on
the ranks gives a second statement at every width: if the full clock of a finite right half
divides `P`, every cell with `D` or more cells on its left has period one or two. `D` is
1, 3, 4, 14, 103 for `P` = 4, 8, 16, 32, 64. These are `T(m) - 3` for the table
`T(1..7) = 3, 4, 6, 7, 17, 106, 2035` computed by Trevor Cappallo in 2024, where `T(m)` is the
largest `n` such that some seed that leaves the checkerboard at its third cell has its first `n`
right diagonals of period dividing `2^m`. The table shows that the depths cannot be lowered; this
module does not reprove that.

* `accum_complement`: the two left extensions of a column are complements, and their next return
  parities differ by the parity of the white ticks of that column. So when that number is odd
  exactly one extension can be extended again, and when it is even both or neither can. This is
  why the pools stay thin. It is the parity identity `forcing_parity` of
  `Rule30RightEdgeDoublingParity` (Mateo Molina, pull request 598), read for the two extensions,
  and is not claimed as new.
* `covers_finite_family`, `rank_lower`, `deep_period_two`: soundness of a rotation-reduced pool,
  for any clock.
* `finite_state_clock_detected`: every head clock from the checked ones (`genCheck`).
* `period_detected32`, `period_detected64`: a period of the head cell of a finite right half
  whose full clock divides 32 or 64 is a period of the whole state.
* `deep_cells_blink4`, …, `deep_cells_blink64`: the depth statement.

No clock above 64 and no arbitrary-clock statement is proved, and nothing here is about the
center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FiniteClockSixtyFour

open Rule30ControlledResponse Rule30FiniteClockCertificate

/-! ## Why the pools stay thin -/

/-- The return parities of a column `u` and of its complement, each read through the same right
neighbor `v`, differ by the parity of the white ticks of `v`. The same identity, for a column
that is the complement of itself half a clock later, is `forcing_parity` of
`Rule30RightEdgeDoublingParity` (Mateo Molina). -/
theorem accum_complement (u v : Nat → Bool) (n : Nat) :
    xor (accum (fun t => u t || v t) n) (accum (fun t => !u t || v t) n) =
      accum (fun t => !v t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [accum]
      rw [← ih]
      cases accum (fun t => u t || v t) n <;> cases accum (fun t => !u t || v t) n <;>
        cases u n <;> cases v n <;> rfl

/-! ## Rotation of a profile -/

/-- Rotate a `P`-tick profile by `s` ticks: bit `t` of `rot P s a` is bit `(t + s) % P` of `a`. -/
def rot (P s a : Nat) : Nat := (a >>> s) ||| ((a % 2 ^ s) <<< (P - s))

theorem pat_rot (P s a t : Nat) (hs : s < P) (ha : a < 2 ^ P) :
    pat P (rot P s a) t = pat P a (t + s) := by
  have ht : t % P < P := Nat.mod_lt _ (by omega)
  unfold pat rot
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases h : t % P + s < P
  · have h1 : (t + s) % P = t % P + s := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hs]
      exact Nat.mod_eq_of_lt h
    have h2 : ¬ (t % P ≥ P - s) := by omega
    rw [h1, Nat.add_comm s (t % P)]
    simp [h2]
  · have h1 : (t + s) % P = t % P + s - P := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : t % P ≥ P - s := by omega
    have h3 : a.testBit (s + t % P) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h5 : t % P - (P - s) = t % P + s - P := by omega
    rw [h1, h3]
    simp [h2, h5]
    intro _
    omega

theorem pat_add_clock (P a t : Nat) : pat P a (t + P) = pat P a t := by
  simp [pat]

theorem pat_add_mod (P a t s : Nat) : pat P a (t + s % P) = pat P a (t + s) := by
  simp [pat, Nat.add_mod]

/-- A profile fixed by a rotation has that period. -/
theorem periodic_of_rot_eq (P H a : Nat) (hP : 0 < P) (ha : a < 2 ^ P)
    (h : rot P (H % P) a = a) : ∀ t, pat P a (t + H) = pat P a t := by
  intro t
  rw [← pat_add_mod, ← pat_rot P (H % P) a t (Nat.mod_lt _ hP) ha, h]

/-- A profile with a period is fixed by that rotation. -/
theorem rot_eq_of_periodic (P H a : Nat) (hP : 0 < P) (ha : a < 2 ^ P)
    (h : ∀ t, pat P a (t + H) = pat P a t) : rot P (H % P) a = a := by
  have hs : H % P < P := Nat.mod_lt _ hP
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < P
  · have e1 : (rot P (H % P) a).testBit i = pat P (rot P (H % P) a) i := by
      simp [pat, Nat.mod_eq_of_lt hi]
    have e2 : a.testBit i = pat P a i := by simp [pat, Nat.mod_eq_of_lt hi]
    rw [e1, e2, pat_rot P (H % P) a i hs ha, pat_add_mod, h i]
  · have h3 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h4 : a.testBit (H % P + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h5 : ¬ (i - (P - H % P) < H % P) := by omega
    rw [h3]
    unfold rot
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, h4]
    simp [h5]

/-! ## Pools reduced by rotation -/

/-- What stands on the left of a profile pair. `dead A`: nothing with the clock; `A` is the word of
partial sums that shows the return parity is odd. `live s0 i0 s1 i1`: the two left extensions are
`rot s0` of node `i0`, which begins white, and `rot s1` of node `i1`, which begins black. -/
inductive Kids where
  | dead (A : Nat)
  | live (s0 i0 s1 i1 : Nat)
deriving DecidableEq, Repr

/-- A profile pair `(b, c)` (a column and its right neighbor), a rank `r`, and its left side. -/
structure RNode where
  b : Nat
  c : Nat
  r : Nat
  kids : Kids
deriving DecidableEq, Repr

/-- The element of a list at an index, by recursion on the index. -/
def nth {α : Type} : Nat → List α → Option α
  | 0, l => l.head?
  | n + 1, l => nth n l.tail

theorem nth_mem {α : Type} (n : Nat) : ∀ (l : List α) (a : α), nth n l = some a → a ∈ l := by
  induction n with
  | zero =>
      intro l a h
      cases l with
      | nil => simp [nth] at h
      | cons b l =>
          simp [nth] at h
          subst h
          simp
  | succ n ih =>
      intro l a h
      cases l with
      | nil => exact ih [] a (by simpa [nth] using h)
      | cons b l => exact List.mem_cons_of_mem b (ih l a (by simpa [nth] using h))

/-- A pool is stored in blocks of 14 rows of 14 nodes, so that a lookup is short. -/
abbrev Pool := List (List (List RNode))

def lookup (pool : Pool) (i : Nat) : Option RNode :=
  match nth (i / 196) pool with
  | none => none
  | some block =>
      match nth (i / 14 % 14) block with
      | none => none
      | some row => nth (i % 14) row

def Mem (pool : Pool) (e : RNode) : Prop :=
  ∃ block, block ∈ pool ∧ ∃ row, row ∈ block ∧ e ∈ row

theorem lookup_mem (pool : Pool) (i : Nat) (e : RNode)
    (h : lookup pool i = some e) : Mem pool e := by
  unfold lookup at h
  cases hblock : nth (i / 196) pool with
  | none => rw [hblock] at h; exact absurd h (by simp)
  | some block =>
      rw [hblock] at h
      dsimp only at h
      cases hrow : nth (i / 14 % 14) block with
      | none => rw [hrow] at h; exact absurd h (by simp)
      | some row =>
          rw [hrow] at h
          exact ⟨block, nth_mem _ pool block hblock, row, nth_mem _ block row hrow,
            nth_mem _ row e h⟩

/-- `A` obeys the recurrence forced by `(b, c)` on the ticks `0, …, P - 2`, as one comparison of
words. -/
def stepCheck (P A b c : Nat) : Bool :=
  (A >>> 1) ^^^ (A % 2 ^ (P - 1)) == (b ||| c) % 2 ^ (P - 1)

theorem stepCheck_tick (P A b c : Nat) (h : stepCheck P A b c = true) (t : Nat)
    (ht : t + 1 < P) :
    A.testBit (t + 1) = xor (A.testBit t) (b.testBit t || c.testBit t) := by
  have heq : (A >>> 1) ^^^ (A % 2 ^ (P - 1)) = (b ||| c) % 2 ^ (P - 1) := by
    simpa [stepCheck] using h
  have hbit := congrArg (fun n => Nat.testBit n t) heq
  have hlt : t < P - 1 := by omega
  have e1 : 1 + t = t + 1 := by omega
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_or,
    hlt, decide_true, Bool.true_and, e1] at hbit
  rw [← hbit]
  cases A.testBit (t + 1) <;> cases A.testBit t <;> rfl

theorem stepCheck_solution (P A b c : Nat) (h : stepCheck P A b c = true) :
    ∀ t, t < P → A.testBit t = xor (A.testBit 0) (accum (forcing P b c) t) := by
  intro t
  induction t with
  | zero => intro _; simp [accum]
  | succ t ih =>
      intro ht
      rw [stepCheck_tick P A b c h t ht, ih (by omega), accum]
      have hf : forcing P b c t = (b.testBit t || c.testBit t) := by
        simp [forcing, pat, Nat.mod_eq_of_lt (show t < P by omega)]
      rw [hf]
      cases A.testBit 0 <;> cases accum (forcing P b c) t <;> cases b.testBit t <;>
        cases c.testBit t <;> rfl

/-- `A` is the word of partial sums of the forcing of `(b, c)`, and the sum over a full clock is
odd. -/
def deadCheck (P A b c : Nat) : Bool :=
  !A.testBit 0 && stepCheck P A b c && xor (A.testBit (P - 1)) ((b ||| c).testBit (P - 1))

theorem deadCheck_odd (P A b c : Nat) (hP : 0 < P) (h : deadCheck P A b c = true) :
    accum (forcing P b c) P = true := by
  simp only [deadCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h0, hstep⟩, hlast⟩ := h
  have hsol := stepCheck_solution P A b c hstep (P - 1) (by omega)
  have hP1 : P = (P - 1) + 1 := by omega
  have hf : forcing P b c (P - 1) = (b ||| c).testBit (P - 1) := by
    simp [forcing, pat, Nat.mod_eq_of_lt (show P - 1 < P by omega), Nat.testBit_or]
  rw [hsol, h0] at hlast
  rw [hP1, accum, ← hP1, hf]
  simpa using hlast

def childCheck (P D : Nat) (pool : Pool) (e : RNode) (init : Bool) (s i : Nat) :
    Bool :=
  match lookup pool i with
  | none => false
  | some e' =>
      decide (s < P) && decide (rot P s e'.c = e.b) &&
      ((rot P s e'.b).testBit 0 == init) && stepCheck P (rot P s e'.b) e.b e.c &&
      decide (min D (e'.r + 1) ≤ e.r)

def kidsCheck (P D : Nat) (pool : Pool) (e : RNode) : Bool :=
  match e.kids with
  | .dead A => deadCheck P A e.b e.c
  | .live s0 i0 s1 i1 => childCheck P D pool e false s0 i0 && childCheck P D pool e true s1 i1

def nodeCheck (P D : Nat) (pool : Pool) (e : RNode) : Bool :=
  decide (e.b < 2 ^ P) && decide (e.c < 2 ^ P) &&
  (decide (e.r < D) || rot P (2 % P) e.b == e.b) && kidsCheck P D pool e

def poolCheck (P D : Nat) (pool : Pool) : Bool :=
  (match lookup pool 0 with
   | none => false
   | some e => decide (e.b = 0) && decide (e.c = 0)) &&
  pool.all fun block => block.all fun row => row.all (nodeCheck P D pool)

/-- Node `e`, rotated by `s` ticks, is the pair of temporal profiles `(f, g)`. -/
def Covers (P : Nat) (e : RNode) (s : Nat) (f g : Nat → Bool) : Prop :=
  s < P ∧ (∀ t, f t = pat P e.b (t + s)) ∧ (∀ t, g t = pat P e.c (t + s))

def Covered (P : Nat) (pool : Pool) (f g : Nat → Bool) : Prop :=
  ∃ e, Mem pool e ∧ ∃ s, Covers P e s f g

theorem pool_all (P D : Nat) (pool : Pool) (hcheck : poolCheck P D pool = true) :
    ∀ e, Mem pool e → nodeCheck P D pool e = true := by
  have h : (pool.all fun block => block.all fun row => row.all (nodeCheck P D pool)) = true := by
    simp only [poolCheck, Bool.and_eq_true] at hcheck
    exact hcheck.2
  intro e ⟨block, hblock, row, hrow, he⟩
  exact List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h block hblock) row hrow) e he

theorem node_bounds (P D : Nat) (pool : Pool) (hcheck : poolCheck P D pool = true)
    (e : RNode) (he : Mem pool e) : e.b < 2 ^ P ∧ e.c < 2 ^ P := by
  have h := pool_all P D pool hcheck e he
  simp only [nodeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

/-- Adjoining a `P`-periodic column on the left of a covered pair gives a covered pair, and the
rank of the old node is at least one more than the rank of the new one, up to the cap `D`. -/
theorem covers_predecessor (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (f g h : Nat → Bool)
    (hf : ∀ t, f (t + 1) = xor (f t) (g t || h t)) (hp : ∀ t, f (t + P) = f t)
    (e : RNode) (he : Mem pool e) (s : Nat) (hc : Covers P e s g h) :
    ∃ e', Mem pool e' ∧ (∃ s', Covers P e' s' f g) ∧ min D (e'.r + 1) ≤ e.r := by
  obtain ⟨hs, hg, hh⟩ := hc
  -- the column read from tick `P - s` on
  have hforce : ∀ t, (fun u => f (u + (P - s))) (t + 1) =
      xor ((fun u => f (u + (P - s))) t) (forcing P e.b e.c t) := by
    intro t
    have e1 : t + 1 + (P - s) = t + (P - s) + 1 := by omega
    have e2 : t + (P - s) + s = t + P := by omega
    change f (t + 1 + (P - s)) = xor (f (t + (P - s))) (forcing P e.b e.c t)
    rw [e1, hf, hg, hh, e2, pat_add_clock, pat_add_clock]
    rfl
  have hper : ∀ v, (fun w => f (w + (P - s))) (v + P) = (fun w => f (w + (P - s))) v := by
    intro v
    have e2 : v + P + (P - s) = v + (P - s) + P := by omega
    change f (v + P + (P - s)) = f (v + (P - s))
    rw [e2, hp]
  have hret : accum (forcing P e.b e.c) P = false := by
    apply accum_return_false P (fun u => f (u + (P - s))) _ hforce
    have h0 := hper 0
    simpa using h0
  have hsol := accum_solution (fun u => f (u + (P - s))) _ hforce
  have hnode := pool_all P D pool hcheck e he
  simp only [nodeCheck, Bool.and_eq_true] at hnode
  have hkids := hnode.2
  -- the child selected by the value of the column at tick `P - s`
  have key : ∀ (init : Bool) (si ii : Nat), f (0 + (P - s)) = init →
      childCheck P D pool e init si ii = true →
      ∃ e', Mem pool e' ∧ (∃ s', Covers P e' s' f g) ∧ min D (e'.r + 1) ≤ e.r := by
    intro init si ii hinit hchild
    unfold childCheck at hchild
    cases hget : lookup pool ii with
    | none => rw [hget] at hchild; exact absurd hchild (by simp)
    | some e' =>
        rw [hget] at hchild
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchild
        obtain ⟨⟨⟨⟨hsi, hrotc⟩, hbit0⟩, hstep⟩, hrank⟩ := hchild
        have hmem : Mem pool e' := lookup_mem pool ii e' hget
        have hb := node_bounds P D pool hcheck e' hmem
        refine ⟨e', hmem, ⟨(s + si) % P, Nat.mod_lt _ hP, ?_, ?_⟩, hrank⟩
        · intro t
          have e1 : t + P = (t + s) + (P - s) := by omega
          have hA := stepCheck_solution P (rot P si e'.b) e.b e.c hstep
          have hphi : ∀ u, f (u + (P - s)) = pat P (rot P si e'.b) u := by
            intro u
            have hmod := periodic_mod (P := P) (f := fun w => f (w + (P - s))) hper u
            change f (u + (P - s)) = f (u % P + (P - s)) at hmod
            rw [hmod]
            have hsolu := hsol (u % P)
            change f (u % P + (P - s)) =
              xor (f (0 + (P - s))) (accum (forcing P e.b e.c) (u % P)) at hsolu
            rw [hsolu, hinit, ← hbit0, ← hA (u % P) (Nat.mod_lt _ hP)]
            rfl
          rw [← hp t, e1, hphi (t + s), pat_rot P si e'.b (t + s) hsi hb.1, pat_add_mod]
          congr 1
          omega
        · intro t
          rw [hg t, ← hrotc, pat_rot P si e'.c (t + s) hsi hb.2, pat_add_mod]
          congr 1
          omega
  unfold kidsCheck at hkids
  cases hk : e.kids with
  | dead A =>
      rw [hk] at hkids
      have hodd := deadCheck_odd P A e.b e.c hP hkids
      rw [hret] at hodd
      exact absurd hodd (by simp)
  | live s0 i0 s1 i1 =>
      rw [hk] at hkids
      simp only [Bool.and_eq_true] at hkids
      cases hinit : f (0 + (P - s)) with
      | false => exact key false s0 i0 hinit hkids.1
      | true => exact key true s1 i1 hinit hkids.2

theorem covered_zero (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) :
    Covered P pool (fun _ => false) (fun _ => false) := by
  simp only [poolCheck, Bool.and_eq_true] at hcheck
  have h0 := hcheck.1
  cases hget : lookup pool 0 with
  | none => rw [hget] at h0; exact absurd h0 (by simp)
  | some e =>
      rw [hget] at h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      refine ⟨e, lookup_mem pool 0 e hget, 0, hP, ?_, ?_⟩ <;> intro t
      · rw [h0.1]; simp [pat]
      · rw [h0.2]; simp [pat]

/-- A checked pool covers every column pair of every finite family at its clock. -/
theorem covers_finite_family (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (x : Nat → Nat → Bool) (W : Nat)
    (hstep : ∀ k t, x k (t + 1) = xor (x k t) (x (k + 1) t || x (k + 2) t))
    (hper : ∀ k t, x k (t + P) = x k t)
    (hzero : ∀ k, W ≤ k → ∀ t, x k t = false) :
    ∀ k, Covered P pool (x k) (x (k + 1)) := by
  have descend : ∀ n k, W ≤ k + n → Covered P pool (x k) (x (k + 1)) := by
    intro n
    induction n with
    | zero =>
        intro k hk
        have h0 : x k = (fun _ => false) := funext (hzero k (by omega))
        have h1 : x (k + 1) = (fun _ => false) := funext (hzero (k + 1) (by omega))
        rw [h0, h1]
        exact covered_zero P D hP pool hcheck
    | succ n ih =>
        intro k hk
        obtain ⟨e, he, s, hc⟩ := ih (k + 1) (by omega)
        obtain ⟨e', he', hc', _⟩ := covers_predecessor P D hP pool hcheck (x k) (x (k + 1))
          (x (k + 2)) (hstep k) (hper k) e he s hc
        exact ⟨e', he', hc'⟩
  intro k
  exact descend W k (by omega)

/-- Every node that covers the column pair at depth `k` has rank at least `min D k`. -/
theorem rank_lower (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (x : Nat → Nat → Bool)
    (hstep : ∀ k t, x k (t + 1) = xor (x k t) (x (k + 1) t || x (k + 2) t))
    (hper : ∀ k t, x k (t + P) = x k t) :
    ∀ k e, Mem pool e → ∀ s, Covers P e s (x k) (x (k + 1)) → min D k ≤ e.r := by
  intro k
  induction k with
  | zero => intro e _ s _; simp
  | succ k ih =>
      intro e he s hc
      obtain ⟨e', he', ⟨s', hc'⟩, hrank⟩ := covers_predecessor P D hP pool hcheck (x k)
        (x (k + 1)) (x (k + 2)) (hstep k) (hper k) e he s hc
      have := ih e' he' s' hc'
      omega

/-- At depth `D` or more from the head every column has period two. -/
theorem deep_period_two (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (x : Nat → Nat → Bool) (W : Nat)
    (hstep : ∀ k t, x k (t + 1) = xor (x k t) (x (k + 1) t || x (k + 2) t))
    (hper : ∀ k t, x k (t + P) = x k t)
    (hzero : ∀ k, W ≤ k → ∀ t, x k t = false) :
    ∀ k, D ≤ k → ∀ t, x k (t + 2) = x k t := by
  intro k hk t
  obtain ⟨e, he, s, hc⟩ := covers_finite_family P D hP pool hcheck x W hstep hper hzero k
  have hr := rank_lower P D hP pool hcheck x hstep hper k e he s hc
  have hDr : ¬ (e.r < D) := by omega
  have hb := node_bounds P D pool hcheck e he
  have hnode := pool_all P D pool hcheck e he
  simp only [nodeCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hnode
  have h2 : rot P (2 % P) e.b = e.b := hnode.1.2.resolve_left hDr
  have hp2 := periodic_of_rot_eq P 2 e.b hP hb.1 h2
  rw [hc.2.1, hc.2.1]
  have e1 : t + 2 + s = (t + s) + 2 := by omega
  rw [e1, hp2]

/-- Every node whose column has head clock `H` has a right neighbor with that clock. -/
def detectionCheck (P H : Nat) (pool : Pool) : Bool :=
  pool.all fun block => block.all fun row => row.all fun e =>
    !(rot P (H % P) e.b == e.b) || rot P (H % P) e.c == e.c

theorem covered_period_propagates (P D H : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true)
    (hdetect : detectionCheck P H pool = true) {f g : Nat → Bool}
    (hcover : Covered P pool f g) (hf : ∀ t, f (t + H) = f t) :
    ∀ t, g (t + H) = g t := by
  obtain ⟨e, he, s, hs, hfc, hgc⟩ := hcover
  have hbd := node_bounds P D pool hcheck e he
  have hbper : ∀ t, pat P e.b (t + H) = pat P e.b t := by
    intro t
    have e1 : t + H + P = (t + (P - s) + H) + s := by omega
    have e2 : t + P = (t + (P - s)) + s := by omega
    rw [← pat_add_clock P e.b (t + H), ← pat_add_clock P e.b t, e1, e2, ← hfc, ← hfc, hf]
  have hb : rot P (H % P) e.b = e.b := rot_eq_of_periodic P H e.b hP hbd.1 hbper
  obtain ⟨block, hblock, row, hrow, herow⟩ := he
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hdetect block hblock) row hrow) e herow
  simp only [hb, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
  have hcp := periodic_of_rot_eq P H e.c hP hbd.2 hc
  intro t
  have e1 : t + H + s = (t + s) + H := by omega
  rw [hgc, hgc, e1, hcp]

/-- A head clock of a finite family at clock `P` is a clock of every column. -/
theorem finite_family_clock_detected (P D H : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (hdetect : detectionCheck P H pool = true)
    (x : Nat → Nat → Bool) (W : Nat)
    (hstep : ∀ k t, x k (t + 1) = xor (x k t) (x (k + 1) t || x (k + 2) t))
    (hper : ∀ k t, x k (t + P) = x k t)
    (hzero : ∀ k, W ≤ k → ∀ t, x k t = false)
    (hhead : ∀ t, x 0 (t + H) = x 0 t) : ∀ k t, x k (t + H) = x k t := by
  have covered := covers_finite_family P D hP pool hcheck x W hstep hper hzero
  intro k
  induction k with
  | zero => exact hhead
  | succ k ih => exact covered_period_propagates P D H hP pool hcheck hdetect (covered k) ih

/-- The triangular map itself, for one head clock `G` that has been checked. -/
theorem checked_clock_detected (P D G : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (hdetect : detectionCheck P G pool = true)
    (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x P = x)
    (hhead : ∀ t, iterate x (t + G) 0 = iterate x t 0) : iterate x G = x := by
  have hper := iterate_period_of_return x P hfull
  have hfin := iterate_zero_tail x W hx
  have hall := finite_family_clock_detected P D G hP pool hcheck hdetect
    (fun k t => iterate x t k) W (fun _ _ => rfl)
    (fun k t => congrFun (hper t) k) (fun k hk t => hfin t k hk) hhead
  funext k
  simpa only [Nat.zero_add, iterate] using hall k 0

/-! ## Every head clock from a few checked ones

A sequence with the periods `H` and `P` has the period `gcd H P`. The table `genCheck` gives, for
every residue `h` of `H`, a checked clock `G` that divides `P` and `h`, and a multiplier `m` with
`h * m = G` modulo `P`. -/

def genCheck (P : Nat) (gens : List Nat) : Bool :=
  (List.range P).all fun h => gens.any fun G =>
    decide (P % G = 0) && decide (h % G = 0) &&
    (List.range P).any fun m => (h * m) % P == G % P

theorem generator_of_check (P : Nat) (hP : 0 < P) (gens : List Nat)
    (hgen : genCheck P gens = true) (H : Nat) :
    ∃ G m, G ∈ gens ∧ G ∣ H ∧ (H * m) % P = G % P := by
  have h := List.all_eq_true.mp hgen (H % P) (List.mem_range.mpr (Nat.mod_lt _ hP))
  obtain ⟨G, hG, hrest⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  obtain ⟨⟨hGP, hGh⟩, hm⟩ := hrest
  obtain ⟨m, _, hmeq⟩ := List.any_eq_true.mp hm
  have hmeq' : (H % P * m) % P = G % P := by simpa using hmeq
  refine ⟨G, m, hG, ?_, ?_⟩
  · have h1 : G ∣ P * (H / P) :=
      Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hGP) (Nat.dvd_mul_right P (H / P))
    have h2 : G ∣ H % P := Nat.dvd_of_mod_eq_zero hGh
    have h3 : P * (H / P) + H % P = H := Nat.div_add_mod H P
    rw [← h3]
    exact Nat.dvd_add h1 h2
  · rw [← hmeq', Nat.mul_mod H m P, Nat.mul_mod (H % P) m P, Nat.mod_mod]

theorem period_generator {f : Nat → Bool} (P H G m : Nat) (hp : ∀ t, f (t + P) = f t)
    (hH : ∀ t, f (t + H) = f t) (hgen : (H * m) % P = G % P) : ∀ t, f (t + G) = f t := by
  intro t
  have shift : ∀ n, f (t + n) = f (t + n % P) := by
    intro n
    have h1 := periodic_add_mul hp (n / P) (t + n % P)
    have h2 : t + n % P + P * (n / P) = t + n := by
      have := Nat.div_add_mod n P
      omega
    rw [h2] at h1
    exact h1
  rw [shift G, ← hgen, ← shift (H * m), periodic_add_mul hH m t]

/-- The triangular map itself: a head clock of a finite right half whose full clock divides `P`
is a clock of the whole state. -/
theorem finite_state_clock_detected (P D H : Nat) (hP : 0 < P) (pool : Pool)
    (gens : List Nat) (hcheck : poolCheck P D pool = true) (hgen : genCheck P gens = true)
    (hdetect : gens.all (fun G => detectionCheck P G pool) = true)
    (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x P = x)
    (hhead : ∀ t, iterate x (t + H) 0 = iterate x t 0) : iterate x H = x := by
  obtain ⟨G, m, hG, hdiv, hmod⟩ := generator_of_check P hP gens hgen H
  have hdG := List.all_eq_true.mp hdetect G hG
  have hper := iterate_period_of_return x P hfull
  have hheadG : ∀ t, iterate x (t + G) 0 = iterate x t 0 :=
    period_generator (f := fun t => iterate x t 0) P H G m (fun t => congrFun (hper t) 0)
      hhead hmod
  have hretG := checked_clock_detected P D G hP pool hcheck hdG x W hx hfull hheadG
  have hperG := iterate_period_of_return x G hretG
  obtain ⟨q, hq⟩ := hdiv
  funext k
  have h1 : iterate x (0 + G * q) k = iterate x 0 k :=
    periodic_add_mul (f := fun t => iterate x t k) (fun t => congrFun (hperG t) k) q 0
  rw [hq]
  simpa only [Nat.zero_add, iterate] using h1

/-- The same from a head clock that holds only from some time on. -/
theorem finite_state_eventual_clock_detected (P D H : Nat) (hP : 0 < P)
    (pool : Pool) (gens : List Nat) (hcheck : poolCheck P D pool = true)
    (hgen : genCheck P gens = true)
    (hdetect : gens.all (fun G => detectionCheck P G pool) = true)
    (x : State) (W T : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x P = x)
    (hhead : ∀ t, T ≤ t → iterate x (t + H) 0 = iterate x t 0) : iterate x H = x := by
  apply finite_state_clock_detected P D H hP pool gens hcheck hgen hdetect x W hx hfull
  exact eventual_period_is_period P H T hP (fun t => iterate x t 0)
    (fun t => congrFun (iterate_period_of_return x P hfull t) 0) hhead

/-- The triangular map itself: in a finite right half whose full clock divides `P`, every cell at
depth `D` or more has period two. -/
theorem finite_state_deep_period_two (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true)
    (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x P = x) :
    ∀ k, D ≤ k → ∀ t, iterate x (t + 2) k = iterate x t k := by
  have hper := iterate_period_of_return x P hfull
  have hfin := iterate_zero_tail x W hx
  exact deep_period_two P D hP pool hcheck (fun k t => iterate x t k) W (fun _ _ => rfl)
    (fun k t => congrFun (hper t) k) (fun k hk t => hfin t k hk)

/-! ## Clock 4: 6 rotation classes, depth 1 -/

def pool4 : List (List (List RNode)) := [
  [[⟨0, 0, 1, .live 0 0 0 1⟩, ⟨15, 0, 1, .live 3 2 0 2⟩, ⟨5, 15, 1, .live 3 3 0 4⟩,
    ⟨5, 10, 1, .live 3 3 0 4⟩, ⟨5, 5, 1, .live 3 5 1 5⟩, ⟨3, 10, 0, .dead 2⟩]]
]

theorem pool4_checked : poolCheck 4 1 pool4 = true := by decide +kernel

/-- In a finite right half whose full clock divides 4, every cell from depth 1 on has period
two. -/
theorem deep_cells_blink4 (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 4 = x) :
    ∀ k, 1 ≤ k → ∀ t, iterate x (t + 2) k = iterate x t k :=
  finite_state_deep_period_two 4 1 (by decide) pool4 pool4_checked x W hx hfull

/-! ## Clock 8: 9 rotation classes, depth 3 -/

def pool8 : List (List (List RNode)) := [
  [[⟨0, 0, 3, .live 0 0 0 1⟩, ⟨255, 0, 3, .live 7 2 0 2⟩, ⟨85, 255, 3, .live 7 3 0 4⟩,
    ⟨85, 170, 3, .live 7 3 0 4⟩, ⟨85, 85, 3, .live 7 5 5 5⟩, ⟨51, 170, 2, .live 4 6 0 6⟩,
    ⟨45, 51, 1, .live 7 7 2 8⟩, ⟨21, 150, 0, .dead 26⟩, ⟨87, 180, 0, .dead 90⟩]]
]

theorem pool8_checked : poolCheck 8 3 pool8 = true := by decide +kernel

/-- In a finite right half whose full clock divides 8, every cell from depth 3 on has period
two. -/
theorem deep_cells_blink8 (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 8 = x) :
    ∀ k, 3 ≤ k → ∀ t, iterate x (t + 2) k = iterate x t k :=
  finite_state_deep_period_two 8 3 (by decide) pool8 pool8_checked x W hx hfull

/-! ## Clock 16: 11 rotation classes, depth 4 -/

def pool16 : List (List (List RNode)) := [
  [[⟨0, 0, 4, .live 0 0 0 1⟩, ⟨65535, 0, 4, .live 15 2 0 2⟩, ⟨21845, 65535, 4, .live 15 3 0 4⟩,
    ⟨21845, 43690, 4, .live 15 3 0 4⟩, ⟨21845, 21845, 4, .live 15 5 13 5⟩,
    ⟨13107, 43690, 3, .live 12 6 0 6⟩, ⟨11565, 13107, 2, .live 15 7 10 8⟩,
    ⟨5397, 38550, 1, .live 8 9 0 9⟩, ⟨22359, 46260, 1, .live 3 10 11 10⟩,
    ⟨6885, 5397, 0, .dead 60070⟩, ⟨10965, 47802, 0, .dead 11434⟩]]
]

theorem pool16_checked : poolCheck 16 4 pool16 = true := by decide +kernel

/-- In a finite right half whose full clock divides 16, every cell from depth 4 on has period
two. -/
theorem deep_cells_blink16 (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 16 = x) :
    ∀ k, 4 ≤ k → ∀ t, iterate x (t + 2) k = iterate x t k :=
  finite_state_deep_period_two 16 4 (by decide) pool16 pool16_checked x W hx hfull

/-! ## Clock 32: 75 rotation classes, depth 14 -/

set_option maxRecDepth 1000000 in
def pool32 : List (List (List RNode)) := [
  [[⟨0, 0, 14, .live 0 0 0 1⟩, ⟨4294967295, 0, 14, .live 31 2 0 2⟩,
    ⟨1431655765, 4294967295, 14, .live 31 3 0 4⟩, ⟨1431655765, 2863311530, 14, .live 31 3 0 4⟩,
    ⟨1431655765, 1431655765, 14, .live 31 5 29 5⟩, ⟨858993459, 2863311530, 13, .live 28 6 0 6⟩,
    ⟨757935405, 858993459, 12, .live 31 7 26 8⟩, ⟨353703189, 2526451350, 3, .live 24 9 0 9⟩,
    ⟨1465341783, 3031741620, 11, .live 19 10 27 10⟩,
    ⟨451222245, 353703189, 2, .live 31 11 15 11⟩, ⟨718613205, 3132799674, 10, .live 22 12 6 12⟩,
    ⟨179107155, 2373094770, 1, .live 27 13 0 14⟩, ⟨716494155, 3041572170, 9, .live 14 15 25 16⟩,
    ⟨397059405, 2555733930, 0, .dead 357909834⟩],
   [⟨179000925, 179107155, 0, .dead 4080360042⟩, ⟨698135893, 894618285, 6, .live 31 17 9 18⟩,
    ⟨441800371, 2522180010, 8, .live 28 19 0 20⟩, ⟨347450027, 2496551594, 5, .live 28 21 5 22⟩,
    ⟨693457837, 963291731, 1, .live 31 23 4 24⟩, ⟨783915693, 832918891, 1, .live 31 25 8 26⟩,
    ⟨342250797, 441800371, 7, .live 31 27 11 28⟩, ⟨779441459, 2974505642, 4, .live 28 29 0 30⟩,
    ⟨357931427, 2528466274, 4, .live 26 31 0 32⟩, ⟨388671829, 2494212566, 0, .dead 449629850⟩,
    ⟨447403357, 2505390802, 0, .dead 357913962⟩, ⟨359352997, 2539441494, 0, .dead 441808218⟩,
    ⟨694859221, 3113921838, 0, .dead 783079082⟩, ⟨170734229, 2318609046, 6, .live 24 33 6 34⟩],
   [⟨752267101, 849963171, 6, .live 31 35 6 36⟩, ⟨760915629, 854021459, 0, .dead 3579140778⟩,
    ⟨710251821, 779441459, 3, .live 23 37 2 38⟩, ⟨194340261, 2354402918, 3, .live 15 39 0 40⟩,
    ⟨447125181, 357931427, 0, .dead 3936687402⟩, ⟨452187603, 2500472114, 5, .live 27 41 0 42⟩,
    ⟨176896323, 2337056066, 0, .dead 225782146⟩, ⟨363504981, 2523617198, 5, .live 3 43 0 44⟩,
    ⟨716002677, 900454219, 0, .dead 3577046442⟩, ⟨354036915, 2526358218, 2, .live 8 45 15 46⟩,
    ⟨781870935, 2841007284, 0, .dead 896247130⟩, ⟨761100979, 3000141258, 0, .dead 714429778⟩,
    ⟨177841477, 194340261, 2, .live 31 47 18 48⟩, ⟨391473845, 2564267694, 4, .live 24 49 0 50⟩],
   [⟨357738845, 452187603, 0, .dead 3936528746⟩, ⟨711644503, 2908039848, 0, .dead 900377258⟩,
    ⟨447915349, 363504981, 4, .live 31 51 21 52⟩, ⟨365646565, 439137045, 1, .live 31 53 29 54⟩,
    ⟨441879925, 374966925, 1, .live 31 55 16 56⟩, ⟨109796515, 2236404386, 1, .live 26 57 0 58⟩,
    ⟨451398565, 2501126758, 0, .dead 358265530⟩, ⟨720018091, 3038205290, 3, .live 28 59 17 60⟩,
    ⟨358962389, 391473845, 0, .dead 3852883110⟩, ⟨177627955, 2371441322, 0, .dead 177578706⟩,
    ⟨859658855, 2862831188, 3, .live 22 61 27 62⟩, ⟨178606419, 2330306930, 0, .dead 213471650⟩,
    ⟨1029090219, 2730060380, 0, .dead 715829930⟩, ⟨171276971, 2368423610, 0, .dead 170546386⟩],
   [⟨178908053, 2373261910, 0, .dead 178868890⟩, ⟨199895635, 2350525810, 0, .dead 179058082⟩,
    ⟨91581245, 109796515, 0, .dead 4205466922⟩, ⟨760567467, 2997791146, 2, .live 28 63 0 64⟩,
    ⟨714757461, 894850517, 0, .dead 3580598630⟩, ⟨380941669, 2580336470, 2, .live 13 65 0 66⟩,
    ⟨694768477, 966388435, 1, .live 31 67 4 68⟩, ⟨760567123, 3000325482, 1, .live 23 69 0 70⟩,
    ⟨715827917, 760567467, 0, .dead 3400182602⟩, ⟨357260629, 2527896278, 1, .live 3 71 0 72⟩,
    ⟨358045093, 380941669, 1, .live 31 73 3 74⟩, ⟨391599797, 2494867886, 0, .dead 447042858⟩,
    ⟨353708381, 2526361042, 0, .dead 451291498⟩, ⟨694858547, 2845223594, 0, .dead 827642578⟩],
   [⟨714709421, 760567123, 0, .dead 3398866602⟩, ⟨710235351, 2858085032, 0, .dead 865424554⟩,
    ⟨448091493, 357260629, 0, .dead 3937036710⟩, ⟨223521955, 2326506194, 0, .dead 179123362⟩,
    ⟨718616015, 2864360744, 0, .dead 861219146⟩]]
]

set_option maxRecDepth 1000000 in
theorem pool32_checked : poolCheck 32 14 pool32 = true := by decide +kernel

/-- In a finite right half whose full clock divides 32, every cell from depth 14 on has period
two. -/
theorem deep_cells_blink32 (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 32 = x) :
    ∀ k, 14 ≤ k → ∀ t, iterate x (t + 2) k = iterate x t k :=
  finite_state_deep_period_two 32 14 (by decide) pool32 pool32_checked x W hx hfull

def gens32 : List Nat := [1, 2, 4, 8, 16, 32]

theorem gens32_checked : genCheck 32 gens32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem detection32_checked :
    gens32.all (fun G => detectionCheck 32 G pool32) = true := by decide +kernel

/-- No finite right half whose full clock divides 32 can hide a shorter head clock. -/
theorem period_detected32 (x : State) (W H : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 32 = x)
    (hhead : ∀ t, iterate x (t + H) 0 = iterate x t 0) : iterate x H = x :=
  finite_state_clock_detected 32 14 H (by decide) pool32 gens32 pool32_checked
    gens32_checked detection32_checked x W hx hfull hhead

theorem eventual_period_detected32 (x : State) (W H T : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 32 = x)
    (hhead : ∀ t, T ≤ t → iterate x (t + H) 0 = iterate x t 0) : iterate x H = x :=
  finite_state_eventual_clock_detected 32 14 H (by decide) pool32 gens32 pool32_checked
    gens32_checked detection32_checked x W T hx hfull hhead

/-- A state of full clock 32 whose head has a shorter clock has black cells arbitrarily far
out. -/
theorem period_loss_requires_infinite_tail32 (x : State) (H T : Nat)
    (hfull : iterate x 32 = x)
    (hhead : ∀ t, T ≤ t → iterate x (t + H) 0 = iterate x t 0)
    (hloss : iterate x H ≠ x) : ∀ W, ∃ k, W ≤ k ∧ x k = true := by
  intro W
  apply Classical.byContradiction
  intro hnone
  have hfin : ∀ k, W ≤ k → x k = false := by
    intro k hk
    cases hb : x k with
    | false => rfl
    | true => exact False.elim (hnone ⟨k, hk, hb⟩)
  exact hloss (eventual_period_detected32 x W H T hfin hfull hhead)

theorem head_period_iff_full_period_of_period32 (x : State) (W H : Nat)
    (hx : ∀ k, W ≤ k → x k = false) (hfull : iterate x 32 = x) :
    ((∃ T, ∀ t, T ≤ t → iterate x (t + H) 0 = iterate x t 0) ↔ iterate x H = x) ∧
    (iterate x H = x ↔ ∀ k t, iterate x (t + H) k = iterate x t k) := by
  refine ⟨⟨fun ⟨T, hT⟩ => eventual_period_detected32 x W H T hx hfull hT,
           fun hret => ⟨0, fun t _ => congrFun (iterate_period_of_return x H hret t) 0⟩⟩,
          ⟨fun hret k t => congrFun (iterate_period_of_return x H hret t) k,
           fun hall => funext fun k => by simpa only [Nat.zero_add, iterate] using hall k 0⟩⟩

/-! ## Clock 64: 2726 rotation classes, depth 103 -/

set_option maxRecDepth 1000000 in
def pool64 : List (List (List RNode)) := [
  [[⟨0, 0, 103, .live 0 0 0 1⟩, ⟨18446744073709551615, 0, 103, .live 63 2 0 2⟩,
    ⟨6148914691236517205, 18446744073709551615, 103, .live 63 3 0 4⟩,
    ⟨6148914691236517205, 12297829382473034410, 103, .live 63 3 0 4⟩,
    ⟨6148914691236517205, 6148914691236517205, 103, .live 63 5 61 5⟩,
    ⟨3689348814741910323, 12297829382473034410, 102, .live 60 6 0 6⟩,
    ⟨3255307777713450285, 3689348814741910323, 101, .live 63 7 58 8⟩,
    ⟨1519143629599610133, 10851025925711500950, 15, .live 56 9 0 9⟩,
    ⟨6293595036912670551, 13021231110853801140, 100, .live 51 10 59 10⟩,
    ⟨1937984785953921765, 1519143629599610133, 14, .live 63 11 47 11⟩,
    ⟨3086420214667356885, 13455272147882261178, 99, .live 54 12 38 12⟩,
    ⟨769259373383710035, 10192364429831736690, 13, .live 59 13 0 14⟩,
    ⟨3077318964216649035, 13063453001615324490, 98, .live 46 15 57 16⟩,
    ⟨1705357159441278285, 10976793649183287210, 3, .live 50 17 18 17⟩],
   [⟨768803119007749725, 769259373383710035, 12, .live 63 18 31 18⟩,
    ⟨2998470829296891221, 3842356277373225645, 97, .live 63 19 41 20⟩,
    ⟨1897518145247467187, 10832680660097132970, 72, .live 60 21 0 22⟩,
    ⟨1525500549855991125, 10751322297180905130, 2, .live 45 23 0 24⟩,
    ⟨460865568599878965, 9607773596358650670, 11, .live 55 25 0 26⟩,
    ⟨1492286503306767019, 10722607451503221418, 96, .live 60 27 37 28⟩,
    ⟨2978378731763356589, 4137306482115521107, 2, .live 63 29 36 30⟩,
    ⟨3366892265040091821, 3577359397898507627, 2, .live 63 31 40 32⟩,
    ⟨1469955980487185709, 1897518145247467187, 71, .live 63 33 43 34⟩,
    ⟨960776098124556971, 9991977554796698970, 1, .live 47 35 0 36⟩,
    ⟨1861487259000739157, 1525500549855991125, 1, .live 63 37 5 38⟩,
    ⟨1548442952761914725, 11133798406923537750, 1, .live 15 39 45 40⟩,
    ⟨407203355410380245, 460865568599878965, 10, .live 63 41 40 42⟩,
    ⟨3347675576330966323, 12775404457131989674, 15, .live 60 43 0 44⟩],
   [⟨1537303773533542819, 10859679958397441378, 95, .live 58 45 0 46⟩,
    ⟨1669332794820176213, 10712561402736454102, 1, .live 20 47 52 47⟩,
    ⟨1921582786883016029, 10760571560794602194, 1, .live 32 48 0 48⟩,
    ⟨1543409370193939109, 10906818169374821718, 1, .live 17 49 49 49⟩,
    ⟨2984397630213895637, 13374192459624131886, 1, .live 4 50 36 50⟩,
    ⟨733297930033509013, 9958350027098368662, 13, .live 56 51 38 52⟩,
    ⟨3230962597403995997, 3650564023099418787, 70, .live 63 53 38 54⟩,
    ⟨3074123094078313261, 3843125924658850483, 0, .dead 15372662614485413162⟩,
    ⟨768615005060180653, 960776098124556971, 0, .dead 17678129896553270474⟩,
    ⟨816653077386015539, 10154115666355145386, 0, .dead 768614405039280850⟩,
    ⟨3074435268423660349, 4227360066894998179, 0, .dead 15218530768660540714⟩,
    ⟨1556228054788699477, 10832473401154767550, 0, .dead 1916094942123043498⟩,
    ⟨1528025027744221877, 10857231676964416330, 0, .dead 1934081406835012266⟩,
    ⟨189901847282412371, 9426973714559965930, 9, .live 11 55 0 56⟩],
   [⟨1524848882250059093, 10751733905664854870, 4, .live 7 57 49 58⟩,
    ⟨3268107742331184813, 3667994237341226323, 1, .live 63 59 31 59⟩,
    ⟨3050508343829697837, 3347675576330966323, 14, .live 55 60 34 61⟩,
    ⟨834685065485444517, 10112083536771372646, 94, .live 47 62 0 63⟩,
    ⟨1920388030060205757, 1537303773533542819, 1, .live 63 64 31 64⟩,
    ⟨1608256538041799475, 10759507061739975338, 0, .dead 1900893652638868178⟩,
    ⟨1537228765508840085, 1921582786883016029, 0, .dead 16909496709238532758⟩,
    ⟨1534096531759942485, 10757457761043884758, 0, .dead 1840893990328251034⟩,
    ⟨1527447406991207085, 10856873936003226962, 0, .dead 1932772543462484650⟩,
    ⟨1942130966993819091, 10739445956690455858, 12, .live 59 65 0 66⟩,
    ⟨759763922244548931, 10037579374725473602, 1, .live 57 67 25 67⟩,
    ⟨1561242005691606357, 10838853335556773806, 69, .live 35 68 0 69⟩,
    ⟨3075208082279454069, 3867421423050676043, 1, .live 63 70 31 70⟩,
    ⟨1538342856046581733, 1537357686479951893, 0, .dead 16602928174185900710⟩],
   [⟨242443235905327789, 189901847282412371, 8, .live 63 71 22 72⟩,
    ⟨1492004936089259379, 10713216190912047754, 3, .live 13 73 0 74⟩,
    ⟨1498066644937058709, 1921394725721830741, 0, .dead 16954976540954110310⟩,
    ⟨1537225741851864405, 10857425908020368214, 0, .dead 1921239703025440154⟩,
    ⟨1520576971855768755, 10850625926817196746, 13, .live 40 75 47 76⟩,
    ⟨3358110096299812695, 12202033375318791348, 2, .live 14 77 46 77⟩,
    ⟨3268903814519683763, 12885508589490439626, 1, .live 32 78 0 78⟩,
    ⟨763823327765177669, 834685065485444517, 93, .live 63 79 50 80⟩,
    ⟨769400213593033365, 10183566051884878686, 0, .dead 768520880797158762⟩,
    ⟨1681367361905846965, 11013445886483603118, 11, .live 56 81 0 82⟩,
    ⟨1536476640141551965, 1942130966993819091, 1, .live 63 83 31 83⟩,
    ⟨424769572531006035, 9661653256724878962, 0, .dead 385591394941184930⟩,
    ⟨3056489867474818391, 12489936045532850856, 1, .live 2 84 34 84⟩,
    ⟨1923781775779341653, 1561242005691606357, 68, .live 63 85 53 86⟩],
   [⟨1541723294164234965, 10760976077994502842, 0, .dead 1847965493637098666⟩,
    ⟨96077158557100373, 9344593654807439702, 7, .live 52 87 0 88⟩,
    ⟨3074435083373860181, 3867067420933936981, 0, .dead 15362651707702680166⟩,
    ⟨1536522053000781029, 10759859647489663638, 2, .live 11 89 46 90⟩,
    ⟨1789993288152599213, 1492004936089259379, 0, .dead 16763899018711567018⟩,
    ⟨1570440038935384805, 1886079247176217365, 2, .live 63 91 61 92⟩,
    ⟨1897859827075812725, 1610470680331651725, 12, .live 63 93 48 94⟩,
    ⟨1632921392755684005, 11084989974248278950, 1, .live 30 95 58 96⟩,
    ⟨3068452535379077805, 3268903814519683763, 0, .dead 14597949101536793386⟩,
    ⟨471572441249569955, 9605283700737364642, 2, .live 58 97 0 98⟩,
    ⟨1938742074587728805, 10742257631261633126, 92, .live 26 99 58 99⟩,
    ⟨3092454154093370027, 13048992362122401130, 10, .live 60 100 49 101⟩,
    ⟨1541731721607992533, 1681367361905846965, 1, .live 63 102 31 102⟩,
    ⟨769740924758611125, 9991610356925551790, 0, .dead 921736766685079338⟩],
   [⟨2978380551442573995, 12225959469899273564, 0, .dead 3554916356127369898⟩,
    ⟨762906257757987635, 10185262924744446634, 2, .live 32 103 0 103⟩,
    ⟨3692206668801464935, 12295766329291658836, 67, .live 54 104 59 105⟩,
    ⟨1850955990609603283, 10759122966125653298, 6, .live 59 106 0 107⟩,
    ⟨96076757690666597, 96077158557100373, 0, .dead 18331452262265828774⟩,
    ⟨1939550976958191411, 10850672014975772842, 1, .live 60 108 0 109⟩,
    ⟨1524827357719471437, 10896817003510277546, 0, .dead 1886579824490920266⟩,
    ⟨767108728639279443, 10008592056322468210, 1, .live 32 110 0 110⟩,
    ⟨4419908836267568043, 11725520050935392860, 1, .live 32 111 0 111⟩,
    ⟨735628989174217387, 10172301950392682170, 2, .live 32 112 0 112⟩,
    ⟨768404236804942741, 10193082290665757270, 11, .live 32 113 0 113⟩,
    ⟨3145389744392396117, 13426827707093242710, 0, .dead 3268147359778051482⟩,
    ⟨1465176393121109323, 10690038314375142090, 0, .dead 1759405704848250226⟩,
    ⟨858545215138048595, 10095431484704435570, 1, .live 32 114 0 114⟩],
   [⟨393338452293544765, 471572441249569955, 1, .live 63 115 31 115⟩,
    ⟨1465194673548727605, 10694816762528767790, 91, .live 55 116 5 117⟩,
    ⟨3266612397927126699, 12875414935306152362, 9, .live 60 118 0 119⟩,
    ⟨3069859920281752917, 3843353706218542549, 1, .live 63 120 31 120⟩,
    ⟨949368560253348435, 9994237897658772074, 0, .dead 780436328409123922⟩,
    ⟨762694738853387565, 762906257757987635, 1, .live 63 121 46 122⟩,
    ⟨1636132010419598693, 11082460753906421590, 6, .live 45 123 0 124⟩,
    ⟨2984007887701496669, 4150606724524010195, 66, .live 63 125 36 126⟩,
    ⟨1678341461132076629, 11010596668471596374, 5, .live 9 127 0 128⟩,
    ⟨1633305464902202717, 1850955990609603283, 0, .dead 16918531982698403178⟩,
    ⟨3365690122886097581, 3579986449880427891, 0, .dead 15360277112173546154⟩,
    ⟨1489190254951093549, 1939550976958191411, 0, .dead 16955152486097394218⟩,
    ⟨916853759454654045, 767108728639279443, 0, .dead 17642395643718314602⟩,
    ⟨3074466142427106645, 4419908836267568043, 0, .dead 15372143207481952938⟩],
   [⟨732491154445413165, 735628989174217387, 1, .live 63 129 28 130⟩,
    ⟨768236036937919845, 768404236804942741, 10, .live 63 131 12 132⟩,
    ⟨769048610390395485, 858545215138048595, 0, .dead 17488650131123031146⟩,
    ⟨192200589610134165, 9420041263001548190, 0, .dead 228740935890316010⟩,
    ⟨1545813659682691445, 11135759987206640970, 12, .live 39 133 0 134⟩,
    ⟨768612961997732515, 9992741406140180130, 90, .live 58 135 0 136⟩,
    ⟨3266610920458376531, 12886299825545762154, 8, .live 55 137 0 138⟩,
    ⟨3074457493794630349, 3266612397927126699, 5, .live 63 139 31 139⟩,
    ⟨1534095028521389235, 10758301996995652266, 0, .dead 1840333199311811794⟩,
    ⟨464611082268693781, 9604719406281469590, 0, .dead 408879436312171802⟩,
    ⟨1546279239858738517, 10901880601174130010, 0, .dead 1897611132099974762⟩,
    ⟨1534422718060649813, 10857231844218020566, 5, .live 35 140 0 141⟩,
    ⟨1537791965286323621, 1636132010419598693, 3, .live 63 142 35 143⟩,
    ⟨1681908321626838709, 10715375980705524142, 2, .live 32 144 0 144⟩],
   [⟨1519165929069816157, 10850638055804843474, 65, .live 47 145 15 145⟩,
    ⟨1537228672103822805, 10760600708983859758, 4, .live 31 146 41 147⟩,
    ⟨1546235872065247845, 1678341461132076629, 0, .dead 16549227430710848422⟩,
    ⟨438303090457487717, 9589617614077482390, 0, .dead 425084022968068442⟩,
    ⟨3074387151702284981, 3412983816667702605, 0, .dead 14603576402391684438⟩,
    ⟨461432640397550931, 9607490055323735730, 6, .live 25 148 0 149⟩,
    ⟨1526344973720854323, 10748314767095910570, 9, .live 7 150 0 151⟩,
    ⟨3221434333418663125, 3075037750574623405, 1, .live 63 152 13 153⟩,
    ⟨1536478054265034325, 1545813659682691445, 11, .live 63 154 43 155⟩,
    ⟨850288929153577811, 10100072742841125610, 9, .live 26 156 0 157⟩,
    ⟨921740755299674941, 768612961997732515, 89, .live 63 158 42 159⟩,
    ⟨2984394735405937459, 12220142288882805418, 7, .live 36 160 4 160⟩,
    ⟨3069653590052805037, 3266610920458376531, 2, .live 63 161 31 161⟩,
    ⟨1921535498398291365, 10760600783752090982, 4, .live 30 162 58 163⟩],
   [⟨3050437605718316247, 12275381744485198504, 4, .live 6 164 38 164⟩,
    ⟨1924538308498904421, 1534422718060649813, 2, .live 63 165 31 165⟩,
    ⟨960019486886505635, 9992268019497937618, 2, .live 32 166 0 166⟩,
    ⟨3086432283525461455, 12302335722290588968, 2, .live 48 167 16 167⟩,
    ⟨1920034458868296405, 1681908321626838709, 1, .live 63 168 11 169⟩,
    ⟨1492224801111706995, 10713652891365575306, 64, .live 8 170 48 171⟩,
    ⟨1926015984891802419, 10783195214947986090, 2, .live 16 172 0 173⟩,
    ⟨1561247357716345749, 10838944028425890390, 3, .live 52 174 22 175⟩,
    ⟨1538430851077158229, 1537228626918690477, 5, .live 63 176 45 177⟩,
    ⟨406825303742260573, 461432640397550931, 4, .live 63 178 19 179⟩,
    ⟨1917032224339093875, 10904715899173837194, 4, .live 52 180 0 181⟩,
    ⟨1858520630733477165, 1526344973720854323, 8, .live 63 182 48 183⟩,
    ⟨1903802917478360491, 10834089203564107370, 0, .dead 1464429833854016178⟩,
    ⟨1537228677393496421, 11146033961029510550, 0, .dead 1537228742866577754⟩],
   [⟨923613212663696083, 9991611063987292970, 1, .live 27 184 0 185⟩,
    ⟨3121785309313553237, 3797282886430044845, 10, .live 63 186 51 187⟩,
    ⟨1498830840389774677, 1921512900005933909, 8, .live 63 188 10 189⟩,
    ⟨771429155463320237, 850288929153577811, 8, .live 63 190 13 191⟩,
    ⟨407124050249160341, 9684242414504613278, 88, .live 23 192 0 193⟩,
    ⟨813840720561875627, 10136745361901442394, 1, .live 10 194 0 195⟩,
    ⟨1534932718942606035, 10856827619075896114, 6, .live 15 196 0 197⟩,
    ⟨1924361586878401365, 10758198831881178326, 1, .live 41 198 0 199⟩,
    ⟨2997596002726881941, 13354674180682590870, 3, .live 4 200 59 201⟩,
    ⟨1465171084543682149, 10694547909775807830, 3, .live 47 202 5 203⟩,
    ⟨1921582717268732595, 10760566028876723658, 3, .live 25 204 0 205⟩,
    ⟨768650080375092435, 10185641191104228018, 1, .live 59 206 0 207⟩,
    ⟨769328985855413085, 960019486886505635, 1, .live 63 208 26 209⟩,
    ⟨2975415537950339925, 3877364899408456405, 1, .live 63 210 9 211⟩],
   [⟨769326728270752339, 10183389266288924010, 0, .dead 768658793487313490⟩,
    ⟨3230957607331745621, 3074084062136543445, 0, .dead 14651710775972115814⟩,
    ⟨3075101659604800231, 13074667610405958420, 32, .live 21 212 51 213⟩,
    ⟨769298415850575179, 10192513151213038410, 63, .live 40 214 0 215⟩,
    ⟨1537225913250540245, 10760633548411181754, 0, .dead 1844684341781900458⟩,
    ⟨1525289442589093165, 1926015984891802419, 1, .live 63 216 12 217⟩,
    ⟨3003431267743903021, 4130182022204437299, 0, .dead 15084125998405003818⟩,
    ⟨813826944662940851, 10145709240950811306, 2, .live 60 218 0 219⟩,
    ⟨921912645461453483, 9992587462393354922, 4, .live 38 220 0 221⟩,
    ⟨1537201699743422293, 10856668707914426558, 0, .dead 1921582068464790186⟩,
    ⟨189939900711592757, 9426784688725906094, 3, .live 11 222 0 223⟩,
    ⟨3074435282942023123, 12369868192475524394, 0, .dead 3660558884856834386⟩,
    ⟨1526343507699905877, 10894675524054625110, 0, .dead 1885546626411779482⟩,
    ⟨1543233448723525293, 1917032224339093875, 3, .live 63 224 26 225⟩],
   [⟨818064798514509077, 10152632352221514390, 0, .dead 768521891170637082⟩,
    ⟨1573420154456167061, 10749276244377514650, 7, .live 33 226 56 227⟩,
    ⟨1556746195020641075, 10832681398866184874, 0, .dead 1915520414684369618⟩,
    ⟨815601908405924525, 923613212663696083, 0, .dead 17681529518356278442⟩,
    ⟨1536190821163511467, 10784264691511552426, 9, .live 60 228 12 229⟩,
    ⟨1535352426346141013, 11144538355236558166, 1, .live 43 230 0 231⟩,
    ⟨746002510859539763, 9972787457049663146, 0, .dead 888433521798224594⟩,
    ⟨3266615877555349421, 3723022441236485203, 7, .live 63 232 51 233⟩,
    ⟨480665433882284373, 9609086614586435926, 7, .live 52 234 0 235⟩,
    ⟨1537250746631372373, 10761168346852729174, 0, .dead 1844876404398413210⟩,
    ⟨1844587493806923053, 10760594069462897458, 15, .live 25 236 0 237⟩,
    ⟨379892042620921109, 407124050249160341, 87, .live 63 238 10 239⟩,
    ⟨3068487558688492501, 3269414538430819373, 0, .dead 14597760866346251606⟩,
    ⟨771622566026193581, 813840720561875627, 0, .dead 17485905752996760778⟩]],
  [[⟨1519307818619990693, 10850989379076852390, 1, .live 44 240 58 241⟩,
    ⟨1924679525152415069, 1534932718942606035, 5, .live 63 242 29 243⟩,
    ⟨1519179639616001715, 10851047498574288330, 0, .dead 1938002108476187986⟩,
    ⟨1537793818851898725, 1924361586878401365, 0, .dead 16908020067687093670⟩,
    ⟨1627651776212840877, 11068047896211007826, 2, .live 32 244 16 245⟩,
    ⟨2987211145198593639, 12199350673457108308, 0, .dead 3578295349180783194⟩,
    ⟨3255385465755622061, 3689162960626472627, 0, .dead 15408312593079233322⟩,
    ⟨768614330667414691, 9991986557978725538, 2, .live 58 246 0 247⟩,
    ⟨1635707897685300557, 11081857116862240170, 2, .live 34 248 0 249⟩,
    ⟨1537233205359684269, 1921582717268732595, 2, .live 63 250 34 251⟩,
    ⟨1705345186197100197, 10976774608776767910, 0, .dead 1537253244314408250⟩,
    ⟨769186262821448541, 768650080375092435, 0, .dead 17524822640632124778⟩,
    ⟨384331672431207765, 9608036529782482350, 0, .dead 460865338168395434⟩,
    ⟨767427047140447395, 10076042399905920210, 0, .dead 962172358973806754⟩],
   [⟨1493688378897798835, 10711079805829945770, 0, .dead 1789412659572697810⟩,
    ⟨1542858126546777005, 10779741386390809170, 0, .dead 1824407870166979242⟩,
    ⟨1609309864840571541, 10760962814188541342, 0, .dead 1902019543978126058⟩,
    ⟨1524843797004592461, 10896834677043472298, 31, .live 50 252 7 253⟩,
    ⟨768553084453955165, 816641416663455059, 62, .live 63 254 44 255⟩,
    ⟨768452360173606285, 769298415850575179, 0, .dead 17525171457677223562⟩,
    ⟨762891011873903893, 9986016758149322390, 0, .dead 929331856835011866⟩,
    ⟨3843071716517306029, 12586059931097157970, 0, .dead 3074457254348810922⟩,
    ⟨3411291275363068749, 3509628697861974731, 1, .live 57 256 43 257⟩,
    ⟨759571815319554861, 813826944662940851, 0, .dead 17477751680177714474⟩,
    ⟨3122345554556572879, 12315843886346054312, 0, .dead 3651094754938760010⟩,
    ⟨813615157309779149, 921912645461453483, 3, .live 63 258 34 259⟩,
    ⟨1897516651548071909, 1615291109441382421, 2, .live 63 260 44 261⟩,
    ⟨242267858075493077, 189939900711592757, 0, .dead 18254401666833269414⟩],
   [⟨768314112817669461, 9994988761216538454, 2, .live 8 262 0 263⟩,
    ⟨1489753410028352307, 10714814182333983402, 2, .live 8 264 0 265⟩,
    ⟨1627692643264930533, 11068059159779594902, 6, .live 51 266 0 267⟩,
    ⟨1520341656911787171, 10742727684129606866, 3, .live 7 268 33 269⟩,
    ⟨3344744792590035795, 12778148476998036202, 8, .live 30 270 0 271⟩,
    ⟨1465100710015979925, 1897874350785868117, 4, .live 63 272 42 273⟩,
    ⟨3228191795852268917, 3074455145700339019, 0, .dead 14648896037946304938⟩,
    ⟨1534228449107535461, 1535352426346141013, 0, .dead 16606121230454859174⟩,
    ⟨1537217677111405909, 10856679975632450518, 6, .live 47 274 0 275⟩,
    ⟨3075583248209597741, 4425185390712502963, 2, .live 63 276 33 277⟩,
    ⟨1850885805109328565, 1535844822892783053, 0, .dead 16813429079749088598⟩,
    ⟨383556566815911525, 480665433882284373, 6, .live 63 278 45 279⟩,
    ⟨1489190455749038869, 1939638267820585621, 14, .live 63 280 56 281⟩,
    ⟨1627617463575942613, 1844587493806923053, 1, .live 63 282 15 283⟩],
   [⟨242451821461089651, 9413318058165236362, 3, .live 26 284 0 285⟩,
    ⟨1520759637846288357, 1627826095922631701, 86, .live 45 286 8 287⟩,
    ⟨1527756364387261157, 1669236021749257493, 0, .dead 16560486114779654822⟩,
    ⟨1471433902974745267, 10688263102279271882, 0, .dead 1753419046373905746⟩,
    ⟨768801257607744181, 10185711799430983342, 3, .live 43 288 0 289⟩,
    ⟨1610790387613772501, 10765199237967166138, 4, .live 43 290 0 291⟩,
    ⟨3255309417279318861, 12912719176079414442, 1, .live 38 292 7 293⟩,
    ⟨1491486229510034709, 10712571696112277142, 0, .dead 1788876132597753114⟩,
    ⟨850279612027151011, 10100072764226589394, 1, .live 59 294 0 295⟩,
    ⟨922337051390990141, 768614330667414691, 0, .dead 17632917239619036458⟩,
    ⟨1542031160642942293, 10904715756097556138, 1, .live 45 296 0 297⟩,
    ⟨1536522053604501173, 1635707897685300557, 0, .dead 16527468681859802454⟩,
    ⟨768625510609394069, 9991988639534617942, 0, .dead 922348781262476954⟩,
    ⟨1627826241936185693, 11067783775765489106, 1, .live 20 298 0 299⟩],
   [⟨1525479227421054635, 10751311279519623594, 0, .dead 1861505370788025650⟩,
    ⟨1671726706838035085, 10712565279492318858, 30, .live 56 300 31 301⟩,
    ⟨480432338775813429, 9607648579081753390, 61, .live 55 302 0 303⟩,
    ⟨745731850070829717, 9972606381249746270, 0, .dead 889062023704696170⟩,
    ⟨1465159396281726309, 11123520194929676118, 0, .dead 1471187056472140378⟩,
    ⟨3056728820845040949, 4420961960057289387, 0, .dead 15397044806510400810⟩,
    ⟨380195291223647653, 9630179615509665382, 0, .dead 484886189787994810⟩,
    ⟨771473260633797421, 957774907447061171, 2, .live 63 304 19 305⟩,
    ⟨732585550771869011, 10172130362628811762, 1, .live 59 306 0 307⟩,
    ⟨1537309372381287893, 10772137129259922734, 1, .live 7 308 0 309⟩,
    ⟨2984033513644595955, 12220972144227865866, 0, .dead 3553715371460957522⟩,
    ⟨925092341580388965, 768314112817669461, 1, .live 63 310 6 311⟩,
    ⟨3112925615344505575, 12441991493067158292, 1, .live 12 312 43 313⟩,
    ⟨1789279985263258925, 1489753410028352307, 0, .dead 16764848257897933354⟩],
   [⟨1934110594900011669, 1668782354890386069, 5, .live 63 314 56 315⟩,
    ⟨1519165895609244837, 1627692643264930533, 0, .dead 16508737622423284550⟩,
    ⟨814406866096640371, 10136291347613241738, 0, .dead 771687102052327762⟩,
    ⟨1490320641462815381, 1939196864636300637, 2, .live 63 316 30 317⟩,
    ⟨3112888206357080917, 13450751068021111530, 3, .live 29 318 0 319⟩,
    ⟨3050435218402128557, 3344744792590035795, 7, .live 6 320 28 321⟩,
    ⟨734802154821931187, 9955922391862765770, 3, .live 16 322 52 323⟩,
    ⟨3277045677693774509, 12918105289442809170, 2, .live 19 324 14 325⟩,
    ⟨1535009125247052133, 10856642317258496342, 5, .live 34 326 52 327⟩,
    ⟨1921547568462288229, 1537217677111405909, 0, .dead 16909515106698045862⟩,
    ⟨1538725182844545685, 10761163660959574678, 1, .live 56 328 0 329⟩,
    ⟨1614916137178719845, 10761820089534469462, 0, .dead 1896390731637348954⟩,
    ⟨191797048315194067, 9415150320262731570, 5, .live 31 330 0 331⟩,
    ⟨1534389735146287757, 10794179060336773770, 3, .live 56 332 0 333⟩],
   [⟨745813761810583923, 9967967264729295242, 13, .live 30 334 0 335⟩,
    ⟨1867670774971981149, 1519026625014256339, 2, .live 63 336 30 337⟩,
    ⟨759654046782633131, 10037180768642747114, 0, .dead 969024522685863090⟩,
    ⟨3074644995434935669, 4231929362173823819, 0, .dead 15216931306151302570⟩,
    ⟨1519231866328405421, 10850674216031581554, 0, .dead 1938336360967022250⟩,
    ⟨192129463832980141, 242451821461089651, 2, .live 63 338 21 339⟩,
    ⟨816492238075123107, 10159173681920256594, 85, .live 18 340 0 341⟩,
    ⟨1539484860239141349, 1932841740749235477, 0, .dead 16903532897913624230⟩,
    ⟨3051566612682009303, 12273901444014628148, 2, .live 6 342 59 343⟩,
    ⟨769364237601125589, 768801257607744181, 0, .dead 17525081555999216806⟩,
    ⟨2982886180436404563, 12202125726445114858, 3, .live 53 344 4 345⟩,
    ⟨1897481447893816149, 1610790387613772501, 0, .dead 16975520123276930406⟩,
    ⟨3086464058945523029, 13455299157062036154, 0, .dead 3218557874965138090⟩,
    ⟨1519231867911756437, 10851235790142678678, 0, .dead 1938138117272152858⟩],
   [⟨1705274752938351333, 1755953494786118933, 0, .dead 16909797979682630310⟩,
    ⟨771440127101412189, 850279612027151011, 0, .dead 17485410999574250154⟩,
    ⟨1537236779013592469, 10856668714781472086, 0, .dead 1921536382144718490⟩,
    ⟨1898928965651223893, 1542031160642942293, 0, .dead 16885216193971660390⟩,
    ⟨3050438170176827053, 3853580059328735603, 0, .dead 15396305927088196266⟩,
    ⟨1519170316741006997, 1627826241936185693, 0, .dead 16508554022270823062⟩,
    ⟨785083417478130347, 10166650941796425050, 29, .live 15 346 0 347⟩,
    ⟨1534226066408301899, 10758727078336107850, 0, .dead 1840623881445877362⟩,
    ⟨1548487671895469397, 11133836623271537622, 60, .live 50 348 0 349⟩,
    ⟨384307159030388181, 480432338775813429, 4, .live 63 350 53 351⟩,
    ⟨384405402682791573, 9609108667171674518, 1, .live 47 352 0 353⟩,
    ⟨1525231116555889317, 10862311016753550758, 0, .dead 1933404795229787450⟩,
    ⟨1706413898526283093, 10975647592226667178, 0, .dead 1537316978768521898⟩,
    ⟨734987468287595869, 732585550771869011, 0, .dead 17569336914523874922⟩],
   [⟨3077483201620563315, 12308158927709334154, 0, .dead 3699050318939379026⟩,
    ⟨1849454607473465685, 1537309372381287893, 0, .dead 16813368066016307558⟩,
    ⟨408291046542977747, 9685918207644970290, 0, .dead 382087494181374626⟩,
    ⟨3078978263627503229, 3865677640016238915, 0, .dead 15360324408084993450⟩,
    ⟨2997518517677698221, 3843165517794669235, 0, .dead 15462736763682466602⟩,
    ⟨1519166256932148837, 10851204884182259030, 0, .dead 1938185361864956506⟩,
    ⟨768617256982324851, 10190427334304781642, 0, .dead 770901332007803474⟩,
    ⟨1867492622665951923, 10744136631162590634, 4, .live 5 354 0 355⟩,
    ⟨746090476688483659, 9968532357586183498, 1, .live 44 356 0 357⟩,
    ⟨817171724021968213, 10156939482527148974, 0, .dead 767066222600833706⟩,
    ⟨1537304539195660883, 10857428193189979754, 2, .live 54 358 0 359⟩,
    ⟨3255308027495132501, 3112888206357080917, 0, .dead 14567502513509157478⟩,
    ⟨1537050549230545549, 10760413240640711498, 6, .live 57 360 29 361⟩,
    ⟨3085760508527815379, 13056836003692893482, 0, .dead 3072196749345248594⟩],
   [⟨922336786579125203, 9991986028152556082, 0, .dead 813827365504111266⟩,
    ⟨779336930708109637, 806323728356648357, 2, .live 63 362 11 363⟩,
    ⟨3075207945556241757, 4427985479721905107, 1, .live 63 364 50 365⟩,
    ⟨1633282008611637909, 11091128840006355806, 0, .dead 1534906504251280746⟩,
    ⟨1921552062742180659, 10760688941174999722, 4, .live 52 366 0 367⟩,
    ⟨1896485300519277909, 10831531861913261398, 0, .dead 1468548849316567450⟩,
    ⟨1938353949302741683, 10742592156896748970, 0, .dead 1538633734408088274⟩,
    ⟨1843478968656022757, 1538725182844545685, 0, .dead 16819444510726993062⟩,
    ⟨1538354556225137965, 1938189863770960691, 0, .dead 16909158775454509610⟩,
    ⟨230147187639407965, 191797048315194067, 4, .live 63 368 41 369⟩,
    ⟨785467833887382099, 10166114469250754162, 0, .dead 767145387729071010⟩,
    ⟨1834419335635250421, 1534389735146287757, 2, .live 63 370 34 371⟩,
    ⟨768871253064133203, 10183857414769896042, 12, .live 54 372 0 373⟩,
    ⟨894341331387788973, 745813761810583923, 0, .dead 17604946071633439402⟩],
   [⟨816658300139686581, 10157207424340766382, 1, .live 22 374 0 375⟩,
    ⟨3073243462495457997, 3090972751615939371, 0, .dead 14752220789187714378⟩,
    ⟨96066072170292565, 9319436768771265878, 0, .dead 115278750449031578⟩,
    ⟨1920033890949376685, 10905278297942283602, 1, .live 21 376 0 377⟩,
    ⟨768336881515222365, 969770713144372563, 1, .live 63 378 40 379⟩,
    ⟨768071911726601565, 816492238075123107, 84, .live 63 380 13 381⟩,
    ⟨1897516665903863475, 10832822474553079242, 1, .live 51 382 0 383⟩,
    ⟨2998470830019226965, 13353958759625053014, 1, .live 4 384 37 385⟩,
    ⟨3051693789974148437, 3054897034749987501, 2, .live 63 386 6 387⟩,
    ⟨1897513706583321299, 10832690739563369778, 2, .live 59 388 0 389⟩,
    ⟨1519213541291817645, 10852185172260259186, 0, .dead 1939546537974999722⟩,
    ⟨767254423795313325, 785083417478130347, 28, .live 63 390 10 391⟩,
    ⟨3056724417499785579, 13066162931095656858, 36, .live 52 392 0 393⟩,
    ⟨1537303804945708389, 1548487671895469397, 59, .live 63 394 7 395⟩],
   [⟨192162374802910035, 9415525616369969898, 3, .live 28 396 0 397⟩,
    ⟨3116303283571239765, 13447936137308296362, 3, .live 28 398 42 399⟩,
    ⟨760401121894902365, 813606352962628179, 0, .dead 17476969649648487530⟩,
    ⟨462381244064590565, 384405402682791573, 0, .dead 18038370840810443942⟩,
    ⟨3056443646025226845, 4419531704181806691, 0, .dead 15396305973276994474⟩,
    ⟨1633868392971982125, 1867492622665951923, 3, .live 63 400 26 401⟩,
    ⟨1470195726656378133, 1897335568603635349, 0, .dead 16980025071544658662⟩,
    ⟨894709542580828557, 746090476688483659, 0, .dead 17605478475528590986⟩,
    ⟨1493318920397559061, 10720068387105838742, 0, .dead 1777120051037791514⟩,
    ⟨1921183630792305581, 1537304539195660883, 1, .live 63 402 13 403⟩,
    ⟨1570857259455393381, 1885505652401989973, 2, .live 63 404 50 405⟩,
    ⟨1519148687160449619, 10851024530049767018, 5, .live 48 406 34 407⟩,
    ⟨481781095597511843, 9613040502208830626, 1, .live 18 408 0 409⟩,
    ⟨426248319513513877, 9662043751187097686, 0, .dead 384025417273920154⟩],
   [⟨1537192902031399605, 10760976009632896686, 0, .dead 1845020869951908650⟩,
    ⟨3051001101925587285, 13075263313960850778, 0, .dead 3051939325669709418⟩,
    ⟨3255727242431012181, 3688917223738004139, 0, .dead 15408278004267313834⟩,
    ⟨1537180294579924269, 1921552062742180659, 3, .live 63 410 20 411⟩,
    ⟨101509811182152373, 9338445630674479790, 3, .live 27 412 0 413⟩,
    ⟨1537183202126689613, 11144924764480162730, 0, .dead 1537184688054621514⟩,
    ⟨804713501944534443, 10140581704672401018, 0, .dead 780060985813984594⟩,
    ⟨1519211329316498091, 10851058077018663594, 1, .live 19 414 45 415⟩,
    ⟨1494444495953275219, 10719317963974850922, 11, .live 47 416 5 417⟩,
    ⟨768594261738959789, 768871253064133203, 0, .dead 17524324561127658154⟩,
    ⟨1633306186952300117, 11054838256184251734, 0, .dead 1534824347432478106⟩,
    ⟨767489513102685397, 816658300139686581, 0, .dead 17484472084290426022⟩,
    ⟨1489184412722353331, 10724574798868075690, 0, .dead 1777414807194278098⟩,
    ⟨1538655861811270997, 1920033890949376685, 0, .dead 16909427442263086422⟩],
   [⟨384119672833485621, 9607540477612386990, 0, .dead 461431266002423082⟩,
    ⟨768310092396913323, 10076062041689182890, 0, .dead 961121230244258610⟩,
    ⟨480665575378039637, 9607407992718076590, 83, .live 38 418 0 419⟩,
    ⟨1534932480177126997, 1705371729362919765, 4, .live 63 420 3 421⟩,
    ⟨3069023696592742229, 13085440347777356970, 0, .dead 3092447591524555434⟩,
    ⟨1470049978374511277, 1897516665903863475, 0, .dead 16980071785894931242⟩,
    ⟨1636307938126944685, 11082045132888528210, 0, .dead 1537303784670795434⟩,
    ⟨1843463897564402995, 10760694511183506090, 0, .dead 1628415450018392786⟩,
    ⟨1861294331934386859, 10749218931841850026, 1, .live 18 422 0 423⟩,
    ⟨1561998470622653043, 10840961821249983818, 0, .dead 1921517080780909138⟩,
    ⟨1683445875332666709, 11012051597095775062, 0, .dead 1543409669027616154⟩,
    ⟨1469964210483320157, 1897513706583321299, 1, .live 63 424 17 425⟩,
    ⟨458429635771410021, 9606999248752432470, 27, .live 28 426 0 427⟩,
    ⟨1920053699339409357, 10905278870599676970, 0, .dead 1538641920915711306⟩]],
  [[⟨1525975537801402789, 10858924972200007014, 0, .dead 1933544881097348794⟩,
    ⟨3050438152992173741, 3056724417499785579, 35, .live 63 428 6 429⟩,
    ⟨924562469289104595, 9992023939327630002, 58, .live 48 430 0 431⟩,
    ⟨3119680820213394675, 12307446295955157642, 0, .dead 3641892390579284818⟩,
    ⟨1520471565216304435, 10850625834904628010, 2, .live 31 432 55 433⟩,
    ⟨230577272126649005, 192162374802910035, 0, .dead 18243285265422668458⟩,
    ⟨3074738820637087061, 3844484966737245525, 0, .dead 15371538510425794150⟩,
    ⟨1537227982751053141, 10857427378621467990, 2, .live 29 434 0 435⟩,
    ⟨767188209878346389, 10040306233340766870, 0, .dead 962247035660219162⟩,
    ⟨1896766045963342643, 10832095351047631530, 2, .live 51 436 0 437⟩,
    ⟨768802939334994261, 10183963852250928598, 0, .dead 768609011361994394⟩,
    ⟨3058844279077780821, 3263608576319791957, 0, .dead 14578947122592557670⟩,
    ⟨767200912864533203, 10008800666582472498, 1, .live 10 438 0 439⟩,
    ⟨2983541100677769941, 13372409071088122554, 0, .dead 3361186556253187242⟩],
   [⟨1464484732595420461, 1896883048422482739, 4, .live 63 440 9 441⟩,
    ⟨813936247592737451, 10145599837112133306, 0, .dead 759618875294242002⟩,
    ⟨480666538908314325, 9613595698554215102, 0, .dead 382052447940160682⟩,
    ⟨381326391101429565, 481781095597511843, 0, .dead 18065392118865257770⟩,
    ⟨768592895968646421, 9991962184144737942, 2, .live 16 442 39 443⟩,
    ⟨1921450228131474093, 10760896845469275474, 2, .live 26 444 14 445⟩,
    ⟨1898647233053948645, 1541873011312510229, 1, .live 63 446 47 447⟩,
    ⟨94755210740944085, 101509811182152373, 2, .live 63 448 18 449⟩,
    ⟨1525078400452470997, 10753810057131501738, 0, .dead 1861628588857831594⟩,
    ⟨1844685140797380437, 1537243298598810837, 0, .dead 16819047586448713062⟩,
    ⟨1668992313762468693, 10712245327872455402, 0, .dead 1931671869913211562⟩,
    ⟨1537228491705693603, 10928735723085703778, 10, .live 58 450 47 451⟩,
    ⟨771429172071027549, 769224114390610643, 0, .dead 17521442000840383850⟩,
    ⟨384306469036961109, 480665575378039637, 82, .live 63 452 33 453⟩],
   [⟨962246032763557171, 9990838276943339306, 0, .dead 768737492556486098⟩,
    ⟨3050807549492636879, 12279459841417015976, 3, .live 18 454 36 455⟩,
    ⟨1921531351195690333, 10760600990268548946, 0, .dead 1537234788674091626⟩,
    ⟨1632758641093946573, 1861294331934386859, 0, .dead 16909000536243227466⟩,
    ⟨733301244014308021, 9958354142096435886, 0, .dead 876559906534929194⟩,
    ⟨2998681240475522891, 13353890647182551244, 0, .dead 3356685109839440522⟩,
    ⟨3230582477813101781, 3650917804349442741, 5, .live 42 456 6 457⟩,
    ⟨402142723691947429, 458429635771410021, 26, .live 63 458 16 459⟩,
    ⟨1861487846514055845, 10748591113350862678, 34, .live 39 460 0 461⟩,
    ⟨1537228604425022835, 10760601054403603274, 0, .dead 1844674051236350546⟩,
    ⟨1487019843727482019, 10723929245402976930, 57, .live 58 462 5 463⟩,
    ⟨816462883299584861, 924562469289104595, 0, .dead 17683147321261118826⟩,
    ⟨1538642181396060755, 10945548754011088490, 1, .live 54 464 40 465⟩,
    ⟨1625083295470101925, 11063810355847751270, 0, .dead 1516209744412064442⟩],
   [⟨1537228526903282917, 10760602175545191062, 0, .dead 1844675751991003994⟩,
    ⟨1921234766667273829, 1537227982751053141, 1, .live 63 466 21 467⟩,
    ⟨1627871953273148773, 11067827623086964054, 0, .dead 1519238463555327578⟩,
    ⟨1468924078371069229, 1896766045963342643, 1, .live 63 468 11 469⟩,
    ⟨1519728846082575309, 10850483677480832042, 0, .dead 1938009823707493706⟩,
    ⟨917250213782328669, 767200912864533203, 0, .dead 17642053478069474666⟩,
    ⟨734459519482631445, 9955614403152486038, 3, .live 48 470 24 471⟩,
    ⟨4229959071877016535, 11946420140473211432, 0, .dead 3075212435228807850⟩,
    ⟨1931153538635461427, 10892708974135937706, 0, .dead 1534415406160499410⟩,
    ⟨814433029193898389, 10145073415871763798, 1, .live 24 472 0 473⟩,
    ⟨3050531972614631085, 3852119929875245427, 0, .dead 15395182371964504746⟩,
    ⟨1525975514896221525, 10895147957576484522, 1, .live 17 474 49 475⟩,
    ⟨780447323492373843, 10172695653381750130, 0, .dead 768100505978972578⟩,
    ⟨3075102211882833237, 13651128643530566650, 0, .dead 3074645957494352554⟩],
   [⟨60691574780746323, 9270749642225247850, 1, .live 54 476 0 477⟩,
    ⟨769168501048342851, 10192441260989744450, 1, .live 57 478 0 479⟩,
    ⟨834667139518650197, 10112082360492812502, 0, .dead 763810501352401562⟩,
    ⟨1539823520246491541, 1932478180729656669, 9, .live 63 480 16 481⟩,
    ⟨192153223592318259, 9415525271373256362, 69, .live 22 482 0 483⟩,
    ⟨1537323087464584869, 1705275095283050853, 81, .live 63 484 3 485⟩,
    ⟨1525236391152922965, 10751682593901291866, 0, .dead 1861442042309455466⟩,
    ⟨1609275262693518165, 11054873577863664854, 2, .live 44 486 17 487⟩,
    ⟨1536458293115163989, 11156353831134467774, 0, .dead 1540960230876453546⟩,
    ⟨3074461743731889781, 3843093769233446219, 4, .live 63 488 18 489⟩,
    ⟨194896498052719267, 9424443398700749522, 0, .dead 239906405956082850⟩,
    ⟨3266749321709222551, 12875002618227000724, 25, .live 19 490 59 491⟩,
    ⟨1534229339664198357, 10857425041846086330, 0, .dead 1924538249209760938⟩,
    ⟨1633305463436438181, 1861487846514055845, 33, .live 63 492 47 493⟩],
   [⟨836954149486242387, 10111297850368152946, 7, .live 59 494 0 495⟩,
    ⟨1465100707163891619, 10691146851860321378, 56, .live 58 496 5 497⟩,
    ⟨1493318300865346901, 10720069693397050070, 0, .dead 1777121837073115802⟩,
    ⟨768898491457687891, 10041429670351268210, 0, .dead 960016679141462434⟩,
    ⟨768791369229882067, 10183989420188412722, 0, .dead 768579197845459618⟩,
    ⟨1489190279477810477, 1939550240090838323, 0, .dead 16955151879949149738⟩,
    ⟨733636380488807701, 9957834076040310422, 0, .dead 876612422933861658⟩,
    ⟨1844669532500569949, 1537228489292867747, 0, .dead 16819086652968618666⟩,
    ⟨1520795905898665779, 10742503693125068970, 0, .dead 1867495617466116818⟩,
    ⟨768089045703863901, 768051293746508115, 2, .live 63 498 39 499⟩,
    ⟨406921653947561299, 9684554052662938994, 0, .dead 379803292623284642⟩,
    ⟨759609678422534501, 814433029193898389, 0, .dead 17476969682645593766⟩,
    ⟨3077459743759256491, 13063441318589114970, 0, .dead 3074457348481568082⟩,
    ⟨768484225380428459, 9991845292351859370, 0, .dead 922159941151830834⟩],
   [⟨1495148186835833621, 10718626382257777302, 0, .dead 1777416255571143962⟩,
    ⟨48014797999156141, 60691574780746323, 0, .dead 18398635130025235114⟩,
    ⟨426339229972608339, 9661726729996783602, 0, .dead 384302980982418082⟩,
    ⟨768810784634787453, 769168501048342851, 0, .dead 17525007355677595050⟩,
    ⟨771657784588282699, 9993283796978021578, 8, .live 8 500 40 501⟩,
    ⟨768614594081581717, 10184139682822296926, 0, .dead 768614313386136938⟩,
    ⟨1921538160462869299, 10785745784532937386, 68, .live 37 502 0 503⟩,
    ⟨230584722400273709, 192153223592318259, 1, .live 63 504 27 505⟩,
    ⟨960769300621863587, 9992033580587068242, 80, .live 24 506 0 507⟩,
    ⟨3074435263759734223, 12298584699716678952, 3, .live 24 508 0 509⟩,
    ⟨3074180245815153323, 13453748957493932970, 1, .live 26 510 51 511⟩,
    ⟨1532818829456583509, 10855492969799756970, 0, .dead 1926039349002226346⟩,
    ⟨1537234519602844373, 10760602908720720698, 0, .dead 1844669738943664810⟩,
    ⟨3083510907948979541, 13450768482204691114, 3, .live 14 512 36 513⟩],
   [⟨1627674453466327733, 11068112647843572398, 0, .dead 1519215602842645290⟩,
    ⟨2978369094930576727, 13360683219282153428, 24, .live 4 514 28 515⟩,
    ⟨768614337086805603, 10040024768572994898, 2, .live 59 516 0 517⟩,
    ⟨2998541198774578347, 13065658667575356138, 32, .live 47 518 0 519⟩,
    ⟨1705550706019314349, 10978909110936491346, 6, .live 44 520 0 521⟩,
    ⟨762609628510595677, 836954149486242387, 4, .live 63 522 23 523⟩,
    ⟨837199380706699925, 10110955363859346846, 3, .live 27 524 0 525⟩,
    ⟨962867167666853795, 9989734481825428578, 55, .live 58 526 0 527⟩,
    ⟨461519639293859125, 9607416559706707758, 1, .live 46 528 0 529⟩,
    ⟨426376288091657555, 9662242675728217458, 1, .live 37 530 0 531⟩,
    ⟨3050288028289692403, 13076952117504854794, 4, .live 18 532 37 533⟩,
    ⟨804610569702945587, 10136277895693904554, 7, .live 23 534 0 535⟩,
    ⟨1538641579678799701, 10945548521190037718, 9, .live 14 536 48 537⟩,
    ⟨1528069672263822637, 1921538160462869299, 67, .live 63 538 35 539⟩],
   [⟨101728247457927957, 9338664398054912662, 0, .dead 94946631536106778⟩,
    ⟨3074369539394857323, 12297755160026388892, 0, .dead 3689480215365332650⟩,
    ⟨1536628190438839653, 10856677501586724182, 79, .live 3 540 34 541⟩,
    ⟨768597019132218717, 960769300621863587, 0, .dead 17678153924244884138⟩,
    ⟨1537228689812277909, 10760600711707929238, 0, .dead 1844674394236171034⟩,
    ⟨3689973025818191541, 3074435263759734223, 2, .live 63 542 22 543⟩,
    ⟨1843491174779495765, 10762854662721414842, 0, .dead 1627587635206372010⟩,
    ⟨1614934870403634485, 10761726575745088174, 0, .dead 1896478708383569194⟩,
    ⟨3086491483204400339, 13057442019328477874, 0, .dead 3073234665781679266⟩,
    ⟨1609286255939766949, 10769607897499127126, 2, .live 27 544 49 545⟩,
    ⟨1921712038806727085, 10760417371470124402, 0, .dead 1537217674806646442⟩,
    ⟨1519495753530430645, 10850696891957859502, 23, .live 8 546 53 547⟩,
    ⟨1699358259395863853, 1753401454944233139, 0, .dead 16904711561315927338⟩,
    ⟨960767920461011549, 768614337086805603, 1, .live 63 548 35 549⟩],
   [⟨1898666684914545459, 10832728093251775146, 31, .live 25 550 0 551⟩,
    ⟨2984573296258435917, 2998541198774578347, 0, .dead 14891898283555730762⟩,
    ⟨3074461743664772301, 3074500020592265899, 5, .live 63 552 14 553⟩,
    ⟨1537228670088598869, 1705550706019314349, 0, .dead 16525283289357178198⟩,
    ⟨471519880750196277, 9604676851110073646, 3, .live 55 554 0 555⟩,
    ⟨3074649687680709843, 13066302980738075306, 0, .dead 3074435269654063954⟩,
    ⟨3074104044510991165, 3848775945445765795, 0, .dead 15370414328508669226⟩,
    ⟨762683227089589525, 837199380706699925, 2, .live 63 556 56 557⟩,
    ⟨852678742352013973, 10103107964804705630, 0, .dead 767403366147765610⟩,
    ⟨768792710599760573, 962867167666853795, 54, .live 63 558 34 559⟩,
    ⟨471398665398430421, 9605405709553019710, 0, .dead 393314092400718506⟩,
    ⟨406807574141986261, 461519639293859125, 0, .dead 18066956631338559142⟩,
    ⟨759758546200335661, 813650015164129075, 0, .dead 17477673740884339242⟩,
    ⟨384296178493924957, 426376288091657555, 0, .dead 17966392366871698026⟩],
   [⟨3255360732648920749, 3689524885191436627, 3, .live 63 560 27 561⟩,
    ⟨1534132791482422933, 11145949916924844446, 2, .live 33 562 40 563⟩,
    ⟨408887936390175045, 9685788804296054086, 1, .live 28 564 0 565⟩,
    ⟨778408004233801005, 804610569702945587, 6, .live 63 566 29 567⟩,
    ⟨1519232147358398805, 10851236770206795094, 0, .dead 1938137092917471642⟩,
    ⟨1541667772066064805, 10904645550554831206, 8, .live 15 568 52 569⟩,
    ⟨762697417703626005, 9987406872986687126, 66, .live 8 570 26 571⟩,
    ⟨3075587663636835285, 13450397660362463786, 0, .dead 3227591415261647530⟩,
    ⟨3068805783911346903, 12293025523510717224, 0, .dead 3680871457544655530⟩,
    ⟨767413574144668851, 10076053836885970122, 78, .live 29 572 0 573⟩,
    ⟨1627301031860415829, 11068358549763871578, 1, .live 19 574 0 575⟩,
    ⟨3074457339893691733, 13450750882829094234, 1, .live 28 576 45 577⟩,
    ⟨1897901839319118643, 10833877661348178602, 1, .live 9 578 0 579⟩,
    ⟨1534096567336266323, 10757459771446892138, 1, .live 54 580 14 581⟩],
   [⟨1897592540725979877, 1609287355889661205, 1, .live 63 582 25 583⟩,
    ⟨1919479799935691571, 10854417043248798890, 22, .live 22 584 10 585⟩,
    ⟨384307168090437077, 9703755997085281582, 0, .dead 384307168023336618⟩,
    ⟨1537032248206469803, 10762146155219036842, 0, .dead 1843277688730759986⟩,
    ⟨1681432166763277653, 10712487253641573078, 0, .dead 1921553502185007770⟩,
    ⟨1470800711446768941, 1898666684914545459, 30, .live 63 586 15 587⟩,
    ⟨1844693167716521381, 10760602908687161958, 0, .dead 1627675959885195962⟩,
    ⟨3074609811228029747, 12369886976553470634, 4, .live 39 588 16 589⟩,
    ⟨1548471475520122157, 1910447179272180531, 2, .live 17 590 40 591⟩,
    ⟨392599703208175061, 471519880750196277, 0, .dead 18063175691095685798⟩,
    ⟨471387205195093363, 9604713650399570570, 0, .dead 392754119110972754⟩,
    ⟨1869814732445539669, 1516188706152305365, 1, .live 63 592 24 593⟩,
    ⟨384289954108983957, 9607768392154656094, 53, .live 18 594 0 595⟩,
    ⟨1488909545552335509, 10724595684573262742, 0, .dead 1777036579779992858⟩],
   [⟨1519202695066768725, 10851052403179236182, 0, .dead 1938037997643060634⟩,
    ⟨3074738820662340435, 13090375002109864682, 2, .live 12 596 24 597⟩,
    ⟨1861629135372735859, 10749297544729504586, 0, .dead 1632931630906124882⟩,
    ⟨1519143630513981043, 10851024270869767498, 1, .live 23 598 50 599⟩,
    ⟨1519209955078130325, 10851328281640880790, 0, .dead 1938044664505266970⟩,
    ⟨381493901697673605, 408887936390175045, 0, .dead 17963357759339277958⟩,
    ⟨478882031710049557, 9612576038971676310, 5, .live 56 600 0 601⟩,
    ⟨1488082038112561877, 10724660218447900350, 3, .live 41 602 5 603⟩,
    ⟨768240503201034963, 10184281244059208370, 1, .live 59 604 0 605⟩,
    ⟨1464133454761634469, 11119763863711169190, 7, .live 38 606 11 607⟩,
    ⟨1533120301802789619, 10783098195032741130, 65, .live 47 608 10 609⟩,
    ⟨924738119519152869, 771615632329954965, 0, .dead 17628891773783594150⟩,
    ⟨768684978745947299, 10184493179967163602, 77, .live 53 610 0 611⟩,
    ⟨962181421444147373, 767413574144668851, 1, .live 63 612 14 613⟩],
   [⟨3843071681989400405, 12489982966931961002, 0, .dead 2997595912308873898⟩,
    ⟨1519218672346158485, 1627301031860415829, 0, .dead 16508391568855181670⟩,
    ⟨1541767531297190707, 10761152664456309418, 0, .dead 1848070528495178450⟩,
    ⟨1527465302757594421, 10856671637652449966, 0, .dead 1932951789974934826⟩,
    ⟨3051939346055013847, 12495049898492061236, 0, .dead 3867091021410420058⟩,
    ⟨1471219858742258989, 1897901839319118643, 0, .dead 16981769294987012650⟩,
    ⟨1493397330941659733, 10720065254320819802, 0, .dead 1777069548130104426⟩,
    ⟨735411331517859427, 10172730844978136402, 0, .dead 732020390442468770⟩,
    ⟨735012758416954707, 10172168307217765746, 0, .dead 733371873586125218⟩,
    ⟨2987212197619774167, 13352273863106669364, 0, .dead 3339231473665650010⟩,
    ⟨3075161308106772309, 3266003747901712599, 21, .live 37 614 15 615⟩,
    ⟨769364764476617811, 10192443320935697514, 3, .live 53 616 0 617⟩,
    ⟨732069316670067989, 9958772392578160278, 2, .live 30 618 6 619⟩,
    ⟨3086598428968023511, 12302192158375840308, 29, .live 6 620 59 621⟩]],
  [[⟨1524865838223108779, 10860880843046038186, 3, .live 3 622 12 623⟩,
    ⟨3074456430832333517, 3843071510725208747, 0, .dead 15372288188388594506⟩,
    ⟨732017068950694571, 10174940420964494074, 1, .live 46 624 0 625⟩,
    ⟨3266752308586408877, 3723682037224610387, 0, .dead 15372660562050372266⟩,
    ⟨816934344866482867, 10158279403077545642, 0, .dead 768525275698476242⟩,
    ⟨1536525076712215381, 10928887595720635114, 0, .dead 1922291205164409514⟩,
    ⟨1537322532882605669, 1636343417629054293, 52, .live 63 626 13 627⟩,
    ⟨461261253664524949, 384289954108983957, 0, .dead 18039919044468051174⟩,
    ⟨3084214414658055507, 13450751163032220330, 0, .dead 3221574234809161042⟩,
    ⟨3077448051647499603, 12298959683253349290, 1, .live 18 628 39 629⟩,
    ⟨920620386552548723, 9990614150785174154, 0, .dead 812146198691247442⟩,
    ⟨1636050849779796581, 1858953467366026837, 0, .dead 16908858704607660966⟩,
    ⟨1944071434152860389, 1515080107732854037, 0, .dead 16909656138431441574⟩,
    ⟨379802847025634021, 478882031710049557, 4, .live 63 630 47 631⟩],
   [⟨3056068168447055275, 12490076235951863164, 0, .dead 3866715534231185066⟩,
    ⟨1487694917929626275, 10725137072182876834, 2, .live 58 632 5 633⟩,
    ⟨1705374237263091045, 10976761809490078614, 0, .dead 1537227921455666522⟩,
    ⟨768256628709741405, 768240503201034963, 0, .dead 17523969411354353002⟩,
    ⟨3077311747546766003, 13063439783301834666, 6, .live 44 634 35 635⟩,
    ⟨780435117174040739, 10172775410880030882, 2, .live 58 636 0 637⟩,
    ⟨768272056149431635, 10194331665797830002, 64, .live 12 638 0 639⟩,
    ⟨1536524985674937445, 1941942780744682581, 0, .dead 16907263600996734886⟩,
    ⟨1467798087283684117, 10691920849839835798, 3, .live 56 640 5 641⟩,
    ⟨768801257671841629, 768684978745947299, 76, .live 63 642 38 643⟩,
    ⟨384448283719003029, 9704462747576849494, 0, .dead 384681002492471962⟩,
    ⟨1524841439332498773, 10860969992953480022, 0, .dead 1932416791178007962⟩,
    ⟨1542855910328194453, 10906005968481770838, 20, .live 26 644 12 645⟩,
    ⟨1921255464204690773, 10769613441144100182, 0, .dead 1537606906243406234⟩],
   [⟨747222247211783445, 9971345241387182742, 2, .live 34 646 0 647⟩,
    ⟨768595828160288685, 769364764476617811, 0, .dead 17525029344653957802⟩,
    ⟨812540496256030027, 10143589899493324106, 1, .live 25 648 0 649⟩,
    ⟨732596852574566723, 9958948119465248066, 0, .dead 876701469078366594⟩,
    ⟨3075161215598941875, 13074858716857988554, 28, .live 38 650 15 651⟩,
    ⟨2997895808266446165, 13355053503883990958, 0, .dead 3356531556080769706⟩,
    ⟨2987422756625815959, 12198926705784870232, 2, .live 23 652 4 653⟩,
    ⟨1519306725475013037, 10850976448025112914, 0, .dead 1938041712262471338⟩,
    ⟨924572137194167013, 768640585076135189, 0, .dead 17630278991085922982⟩,
    ⟨732051842081213613, 732017068950694571, 0, .dead 17568338433517728970⟩,
    ⟨960205056451629779, 9992033303296078642, 51, .live 51 654 0 655⟩,
    ⟨3073049970745228459, 13066731104391439018, 2, .live 48 656 41 657⟩,
    ⟨3221576984291914581, 3083475542315150037, 0, .dead 14651716823502105958⟩,
    ⟨1847978439741172053, 10765478418211756374, 0, .dead 1637809333996245402⟩],
   [⟨190052348672669011, 9413273460367592818, 0, .dead 233392694126487970⟩,
    ⟨769268211381523619, 10192352541846973138, 3, .live 59 658 0 659⟩,
    ⟨836941287139944115, 10111308398402561450, 1, .live 21 660 0 661⟩,
    ⟨1491442792382752675, 10712749226328937570, 1, .live 58 662 0 663⟩,
    ⟨1922242460316423595, 10784769443980095098, 2, .live 15 664 0 665⟩,
    ⟨3058693366806631765, 4416577239133877719, 5, .live 63 666 46 667⟩,
    ⟨852690346981288131, 10100257464015755426, 1, .live 58 668 0 669⟩,
    ⟨768050014326214461, 780435117174040739, 1, .live 63 670 36 671⟩,
    ⟨1525214679764971349, 10895849457448202410, 63, .live 47 672 7 673⟩,
    ⟨769743169415177821, 768272056149431635, 4, .live 63 674 42 675⟩,
    ⟨1938705814249632429, 1518943061074938547, 2, .live 63 676 11 677⟩,
    ⟨768617130935082147, 10076050645658788514, 1, .live 35 678 0 679⟩,
    ⟨461243312520736085, 9607772665690696622, 6, .live 43 680 0 681⟩,
    ⟨1632930334396568405, 11085002739176254186, 75, .live 52 682 0 683⟩],
   [⟨1537036280122489525, 1921600349971785037, 19, .live 63 684 30 685⟩,
    ⟨1525500560522236325, 10751335495617827158, 0, .dead 1861478454229885274⟩,
    ⟨1924537237776280365, 1535538718406519475, 1, .live 21 686 52 687⟩,
    ⟨888710186411404005, 747222247211783445, 0, .dead 17612077134629743270⟩,
    ⟨768239000206636371, 10194438349424856434, 0, .dead 769740279171557794⟩,
    ⟨758107197142292877, 812540496256030027, 0, .dead 17475468122724406922⟩,
    ⟨3056066959947126091, 13066539880342533450, 0, .dead 3050811248545670770⟩,
    ⟨1609308625775793493, 10766582144556438870, 27, .live 48 688 0 689⟩,
    ⟨1533111411396782805, 10783109325281082042, 1, .live 21 690 10 691⟩,
    ⟨1920043445081696595, 10905275958593952114, 0, .dead 1538659480430006690⟩,
    ⟨1519870955339557685, 10851540514680515242, 0, .dead 1939559491065138474⟩,
    ⟨769383612290784605, 960205056451629779, 50, .live 63 692 57 693⟩,
    ⟨3112784877889869173, 4371634754314480459, 1, .live 63 694 38 695⟩,
    ⟨1560948436975899989, 10842792502207272278, 0, .dead 1922637258664810906⟩],
   [⟨1705357194920012453, 1753421888515943077, 1, .live 63 696 47 697⟩,
    ⟨768801983688256349, 769268211381523619, 2, .live 63 698 37 699⟩,
    ⟨2998505473321119061, 3842338717954044845, 0, .dead 15462171826193782102⟩,
    ⟨762611039133582637, 836941287139944115, 0, .dead 17503709249587987754⟩,
    ⟨836743008623449749, 10111366958940891550, 0, .dead 762421882014313194⟩,
    ⟨1788679669227870909, 1491442792382752675, 0, .dead 16763297946590270762⟩,
    ⟨1537199352498976101, 10856672004159147350, 1, .live 38 700 0 701⟩,
    ⟨1528362211937528493, 1922242460316423595, 0, .dead 16921899126410095306⟩,
    ⟨1524938339853390669, 10752718720258091690, 4, .live 7 702 12 703⟩,
    ⟨1610447444893787733, 10760588921405068630, 0, .dead 1903239968091514266⟩,
    ⟨852682628892678845, 878014415126717859, 0, .dead 17678205622282442026⟩,
    ⟨768543971997208765, 852690346981288131, 0, .dead 17485882316750213290⟩,
    ⟨456103083875588757, 9607397044017883038, 0, .dead 403171831725075178⟩,
    ⟨1464986403232486701, 1899661220383463091, 0, .dead 16976131237730247978⟩],
   [⟨1537261200072946869, 1705327782866046157, 1, .live 63 704 53 705⟩,
    ⟨1536476563731294861, 10760038272820816522, 62, .live 56 706 25 707⟩,
    ⟨460868221711232309, 9608243621562364718, 3, .live 47 708 0 709⟩,
    ⟨1627584852605164133, 1844633249254823509, 3, .live 63 710 54 711⟩,
    ⟨769365229336963477, 10192724943979592022, 1, .live 33 712 0 713⟩,
    ⟨3073257240130924373, 4419531735693617367, 1, .live 63 714 15 715⟩,
    ⟨766357506826262195, 10183453600111749546, 0, .dead 766533235484764882⟩,
    ⟨960767732757539645, 768617130935082147, 0, .dead 17678130648198239530⟩,
    ⟨1609289004906400565, 10766602797074008750, 5, .live 43 716 0 717⟩,
    ⟨406788063258031445, 461243312520736085, 0, .dead 18066984394310735462⟩,
    ⟨3075583158284236117, 3841969146779454125, 0, .dead 15372277452035806550⟩,
    ⟨1537586011392617813, 1632930334396568405, 74, .live 63 718 3 719⟩,
    ⟨768529172213361323, 9991890176916020570, 18, .live 41 720 0 721⟩,
    ⟨1538342843786645861, 11161519310723426710, 0, .dead 1537615103901651290⟩],
   [⟨768239329834347187, 10194413794283968170, 0, .dead 769721263764362450⟩,
    ⟨3269238011516900659, 12885268391631055530, 0, .dead 3068414408245553874⟩,
    ⟨1845039518509249941, 10760531440772525398, 4, .live 19 722 36 723⟩,
    ⟨1897518143906702949, 1609308625775793493, 26, .live 63 724 28 725⟩,
    ⟨1519213519459637077, 10851050453263886550, 0, .dead 1938051175317547674⟩,
    ⟨1539489269084410981, 1932839004993705045, 0, .dead 16903533983198504870⟩,
    ⟨384262995895962293, 9608063843000168110, 23, .live 56 726 0 727⟩,
    ⟨3164530028357954773, 13408723300525617850, 49, .live 4 728 25 729⟩,
    ⟨1542858172617370325, 10779764475799710394, 0, .dead 1824426969661230250⟩,
    ⟨3074434026641380685, 3843080432873985707, 0, .dead 15372309084290573642⟩,
    ⟨768605540303169123, 10076050634314782034, 0, .dead 960776130149000610⟩,
    ⟨1845619694301959637, 10759816208072748334, 0, .dead 1627112941999707818⟩,
    ⟨460867770613323093, 9607773028698903982, 1, .live 13 730 0 731⟩,
    ⟨768614421163068693, 10040049284959349398, 1, .live 56 732 0 733⟩],
   [⟨3050510045357454131, 12276066313600674474, 0, .dead 3717322740759581394⟩,
    ⟨1921582606908303781, 1537199352498976101, 0, .dead 16909515573370202438⟩,
    ⟨1681340842965902707, 10724666764138489482, 3, .live 24 734 0 735⟩,
    ⟨1537325246219768221, 11147943125659734354, 0, .dead 1538355122815721834⟩,
    ⟨960769020015061931, 9992002636891249242, 0, .dead 768613988246400338⟩,
    ⟨1530285622309860181, 10854425717783243478, 0, .dead 1933395315162534554⟩,
    ⟨785423664982349107, 10166122620924914346, 1, .live 31 736 0 737⟩,
    ⟨1519214568854993581, 10850813438707017042, 61, .live 38 738 0 739⟩,
    ⟨1519258082383079765, 10852130505736477102, 2, .live 8 740 40 741⟩,
    ⟨406901579578725845, 460868221711232309, 0, .dead 18066588646377084582⟩,
    ⟨759651096140264915, 10037164463157357874, 2, .live 59 742 0 743⟩,
    ⟨1619812172306229605, 11044415724645078422, 0, .dead 1561294531338086746⟩,
    ⟨1469964814534757677, 1897514258218527539, 0, .dead 16980142713562417706⟩,
    ⟨768595364647063909, 769365229336963477, 0, .dead 17525029323050102438⟩],
   [⟨1536521961710200141, 10760000656920237994, 0, .dead 1845733791405090122⟩,
    ⟨3272615740765825709, 3717346229687588179, 0, .dead 15372136645825178282⟩,
    ⟨1470802605529961773, 1898734203235636915, 4, .live 63 744 48 745⟩,
    ⟨1897516677442925269, 1609289004906400565, 0, .dead 16976770236896924326⟩,
    ⟨960756371322983731, 9992165042551084714, 0, .dead 768555691863808722⟩,
    ⟨3074642132541811919, 12300688091140942504, 73, .live 19 746 32 747⟩,
    ⟨1489185035791347021, 11156918301496077226, 0, .dead 1489184434288768330⟩,
    ⟨922228749531196077, 768529172213361323, 17, .live 63 748 14 749⟩,
    ⟨3074399088852552533, 3266598922455928023, 2, .live 49 750 15 751⟩,
    ⟨1486916103389424299, 10724013344704846506, 3, .live 27 752 5 753⟩,
    ⟨734977990695998163, 10172131108808127282, 1, .live 51 754 0 755⟩,
    ⟨3124009014472055469, 3217450738282485099, 25, .live 26 756 40 757⟩,
    ⟨3096676461891114827, 13043925548192675018, 0, .dead 3074105495991788914⟩,
    ⟨460820925385323733, 384262995895962293, 22, .live 63 758 45 759⟩],
   [⟨3074506457209457325, 13738992306308173138, 48, .live 49 760 41 761⟩,
    ⟨1537078045437504165, 10861180753444066646, 0, .dead 1921712770191283546⟩,
    ⟨3068734388168908619, 12292985827594248396, 0, .dead 3681031531140917898⟩,
    ⟨407201164911286613, 460867770613323093, 0, .dead 18066940367740507750⟩,
    ⟨1941802074415385781, 1516211874879154893, 0, .dead 16910115908910140246⟩,
    ⟨960758939819133669, 768614421163068693, 0, .dead 17678118188129356454⟩,
    ⟨1527470988108064429, 10856866595307214162, 0, .dead 1932795508797627050⟩,
    ⟨1916654284843596461, 1681340842965902707, 2, .live 63 762 19 763⟩,
    ⟨3086467031150440039, 13455254413068415316, 0, .dead 3218572550873950810⟩,
    ⟨767198745242981677, 785423664982349107, 0, .dead 17529490591462090282⟩,
    ⟨813650395419747755, 10146235324516623994, 60, .live 50 764 0 765⟩,
    ⟨1938405367286519125, 1519214568854993581, 6, .live 63 766 28 767⟩,
    ⟨1537369236709485285, 1548443542167835925, 0, .dead 16597640207584111270⟩,
    ⟨1536102522004581075, 10784244331758562610, 1, .live 23 768 0 769⟩],
   [⟨1699100151191809717, 10976493390519429550, 0, .dead 1542389522712933674⟩,
    ⟨969027382990743901, 759651096140264915, 1, .live 63 770 26 771⟩,
    ⟨732022497806217877, 9958773339619756694, 1, .live 56 772 6 773⟩,
    ⟨1933710750448440661, 1525898291415176533, 3, .live 63 774 13 775⟩,
    ⟨1825845342698366635, 10796760898609960282, 0, .dead 1628799664760661330⟩,
    ⟨2984396393426885845, 13374192049204187834, 72, .live 4 776 36 777⟩,
    ⟨406965626256795237, 9684486411620373846, 0, .dead 379808592937310810⟩,
    ⟨1546324109339491629, 1912435950993752883, 16, .live 63 778 42 779⟩,
    ⟨1527963457690423637, 10856583674944383406, 1, .live 3 780 52 781⟩,
    ⟨3072980701771130197, 4239956992580031829, 0, .dead 15229576017940883046⟩,
    ⟨759607063809289043, 10037025301619610802, 2, .live 59 782 0 783⟩,
    ⟨1464430559837395363, 10687827161042474338, 0, .dead 1757339166839499074⟩,
    ⟨1519875360329944749, 10851513021142214994, 0, .dead 1939550512967404202⟩,
    ⟨733297931039956317, 734977990695998163, 0, .dead 17570181633002411370⟩],
   [⟨1561441017617797973, 10843232398820076246, 2, .live 47 784 37 785⟩,
    ⟨2984397585146100373, 13374192445147162014, 24, .live 4 786 56 787⟩,
    ⟨203535993614871123, 9453782499547437674, 0, .dead 189972174422584402⟩,
    ⟨1543396889620506213, 1628791016054461781, 21, .live 63 788 41 789⟩,
    ⟨1537321323665216213, 10762008086046225210, 47, .live 51 790 0 791⟩,
    ⟨3092471382210333997, 4221379548285938355, 4, .live 63 792 50 793⟩,
    ⟨771468303426295125, 10181699179276574038, 1, .live 34 794 0 795⟩,
    ⟨1920130854129980595, 10905020825386669258, 0, .dead 1538740867801900882⟩,
    ⟨1534555201159686565, 10857102462962440550, 59, .live 3 796 52 797⟩,
    ⟨759756665814170285, 813650395419747755, 0, .dead 17477675007111146186⟩,
    ⟨769353949838748331, 10192574720498035370, 5, .live 17 798 0 799⟩,
    ⟨1525078336113104533, 10753801329696467350, 0, .dead 1861616854984054042⟩,
    ⟨768614588310837043, 10193146882076354730, 0, .dead 768614317725756114⟩,
    ⟨1824408557226440029, 1536102522004581075, 0, .dead 16834058125642552682⟩],
   [⟨384588674591167669, 9707885728350147758, 0, .dead 384383403425392426⟩,
    ⟨1932843973115989333, 1527609389693127349, 0, .dead 16907263599744289446⟩,
    ⟨1942132477922727251, 10739440974533318002, 0, .dead 1536478247604820386⟩,
    ⟨735008863013255491, 9955951712178840898, 0, .dead 877433735213296002⟩,
    ⟨768802009295565619, 10190227412078996138, 1, .live 44 800 0 801⟩,
    ⟨3074082045076651349, 13652052430830609242, 2, .live 25 802 57 803⟩,
    ⟨1527435655564053165, 10856854147411070290, 71, .live 27 804 44 805⟩,
    ⟨3230969150416188765, 3650674727559318355, 2, .live 63 806 42 807⟩,
    ⟨768617225570145557, 9996534091524521622, 15, .live 25 808 0 809⟩,
    ⟨2978946069046863149, 3887930659092977331, 0, .dead 15466868184335426858⟩,
    ⟨2980632353336816983, 12223707661523389096, 0, .dead 3554916347494967978⟩,
    ⟨1536199461206055589, 1536100510886876837, 0, .dead 16600643732615304390⟩,
    ⟨1699095473419801941, 10976492014509086554, 1, .live 13 810 29 811⟩,
    ⟨969177071694992733, 759607063809289043, 1, .live 63 812 28 813⟩]],
  [[⟨2976161000376855467, 12225736788788548714, 0, .dead 3551841099438533298⟩,
    ⟨1528317466079038117, 1921465438087891621, 1, .live 63 814 37 815⟩,
    ⟨1527446866941357741, 10856873214918502738, 23, .live 21 816 0 817⟩,
    ⟨1526347361845848789, 10748239314718239418, 0, .dead 1858496418402389162⟩,
    ⟨961119695874642643, 9995070481665028914, 1, .live 51 818 0 819⟩,
    ⟨771439119131404883, 10073648751857014386, 20, .live 13 820 0 821⟩,
    ⟨1537754239198714213, 10856114563070973334, 0, .dead 1921579816642701658⟩,
    ⟨1843474827756920149, 1537321323665216213, 46, .live 63 822 5 823⟩,
    ⟨1609287218136177301, 10769607727959942806, 0, .dead 1898718237544852250⟩,
    ⟨3123049895387818837, 3797849135254182613, 3, .live 63 824 44 825⟩,
    ⟨1491718883661130085, 10721475682892986710, 0, .dead 1778176750432955994⟩,
    ⟨768063464170264165, 771468303426295125, 0, .dead 17521441976646559142⟩,
    ⟨3050426333582947799, 12276441609277492520, 58, .live 6 826 24 827⟩,
    ⟨1464139737224882837, 11119762127243662750, 1, .live 43 828 11 829⟩],
   [⟨1534226181717879467, 10857806368012113242, 3, .live 3 830 0 831⟩,
    ⟨768555718691605709, 769353949838748331, 4, .live 63 832 40 833⟩,
    ⟨3255310147065916075, 12912718066346207914, 0, .dead 3038287814042399538⟩,
    ⟨770861646545235245, 768802009295565619, 0, .dead 17522761322596018730⟩,
    ⟨3051851017905417523, 12278614111101997738, 1, .live 6 834 56 835⟩,
    ⟨3050435362324587947, 12273807252424910458, 1, .live 42 836 30 837⟩,
    ⟨1519529834167495573, 1628414470959764565, 2, .live 63 838 8 839⟩,
    ⟨1681339840049042899, 10712604818748878130, 70, .live 19 840 36 841⟩,
    ⟨1561248450637124917, 10838856612062870190, 1, .live 28 842 0 843⟩,
    ⟨2978664216114131629, 3879134967721446315, 1, .live 63 844 27 845⟩,
    ⟨1934109854027635029, 10859504343952217434, 0, .dead 1487695084851140202⟩,
    ⟨924176299144293093, 768617225570145557, 14, .live 63 846 38 847⟩,
    ⟨814283905460690259, 10145086678015582962, 0, .dead 759794036990716578⟩,
    ⟨1520576969936008371, 10850625789585689802, 0, .dead 1939420671397025618⟩],
   [⟨384659020513105205, 9707960572702272174, 0, .dead 384236822291895594⟩,
    ⟨1537228690156760405, 10857428103724479318, 0, .dead 1921235588080850330⟩,
    ⟨762615085965854307, 9987530769894294866, 0, .dead 930719407362639266⟩,
    ⟨3003451514714417067, 13065317051536872554, 0, .dead 2978468331254274738⟩,
    ⟨1538729523361392045, 11143500138631308882, 22, .live 22 848 50 849⟩,
    ⟨1932773582139372885, 1527446866941357741, 0, .dead 16907386673911485782⟩,
    ⟨1519871241094867285, 10851540626330835434, 0, .dead 1939559791528685226⟩,
    ⟨767042704794541405, 961119695874642643, 0, .dead 17679696701854160234⟩,
    ⟨1560942206233370197, 10842790715802149206, 3, .live 46 850 21 851⟩,
    ⟨961327975740691549, 771439119131404883, 19, .live 63 852 19 853⟩,
    ⟨814213145186880179, 10145109450733235882, 0, .dead 759756544717796562⟩,
    ⟨3230590929168323389, 3650962267092789923, 45, .live 63 854 27 855⟩,
    ⟨1536472208901625523, 10784896984548685226, 2, .live 43 856 18 857⟩,
    ⟨1524922940113900709, 10859677015776515302, 2, .live 53 858 58 859⟩],
   [⟨1922257157145078451, 10759844612213142986, 57, .live 45 860 0 861⟩,
    ⟨1527658884376008011, 10856689369455678794, 3, .live 39 862 57 863⟩,
    ⟨1537793854534929749, 10760410825804655446, 0, .dead 1844974650227602842⟩,
    ⟨768623133571197091, 10185641895612688546, 0, .dead 769221269686530242⟩,
    ⟨3051658570478824087, 12273809453743035736, 1, .live 31 864 57 865⟩,
    ⟨1924385687903840941, 1534226181717879467, 2, .live 63 866 27 867⟩,
    ⟨460821586806220197, 9607649896200578662, 3, .live 39 868 0 869⟩,
    ⟨3077284501582932651, 13064042064788150954, 3, .live 47 870 13 871⟩,
    ⟨1519143722303534259, 10851024408851205322, 0, .dead 1937983618560120658⟩,
    ⟨3257135709321254229, 3686858588973017773, 0, .dead 15407567845748987222⟩,
    ⟨1519203125709057365, 10851050195476230998, 0, .dead 1938037477930816922⟩,
    ⟨3075587646293436205, 3848723263951033523, 0, .dead 15369296022629360938⟩,
    ⟨969727694014556851, 9983136953938523594, 0, .dead 768475259059361106⟩,
    ⟨1561510654704785893, 1618011998978282773, 1, .live 63 872 21 873⟩],
   [⟨769687459928156843, 10189753347969956522, 69, .live 10 874 0 875⟩,
    ⟨768591414164056739, 10186400399185222354, 0, .dead 768592306085735586⟩,
    ⟨1538741589417186605, 1920131389502171827, 0, .dead 16909563470170248490⟩,
    ⟨1923790406778399445, 1561248450637124917, 0, .dead 16920927414770772646⟩,
    ⟨1491486074225895781, 10712704144911841622, 0, .dead 1788682446618373722⟩,
    ⟨1541688379370164949, 10760563601481315002, 0, .dead 1848211603672751274⟩,
    ⟨407950522403411283, 9685460186426922354, 13, .live 12 876 0 877⟩,
    ⟨1933546710623425701, 1525235122118679717, 6, .live 63 878 23 879⟩,
    ⟨1898736522517719731, 10832660314114578090, 21, .live 9 880 0 881⟩,
    ⟨1536947195567826259, 10859398518093993330, 1, .live 13 882 0 883⟩,
    ⟨1542123694355817877, 1699340757668373853, 0, .dead 16526708337334339222⟩,
    ⟨1922251393870288339, 10759854375164884274, 2, .live 42 884 0 885⟩,
    ⟨383560960585411125, 9704036024725121582, 18, .live 54 886 0 887⟩,
    ⟨1543232281298053845, 10780163243321617082, 0, .dead 1824897473386466474⟩],
   [⟨1561259564608083605, 10838667501438937502, 1, .live 3 888 56 889⟩,
    ⟨3068546285274748075, 12348142962598128362, 44, .live 42 890 24 891⟩,
    ⟨3086820850273703253, 13453827320253688534, 1, .live 57 892 16 893⟩,
    ⟨1537228764066637131, 10760624933371139402, 0, .dead 1844692806234777202⟩,
    ⟨1683401974845100851, 10710304505166391978, 0, .dead 1921693254414652114⟩,
    ⟨1471369026085427613, 10688350838552614226, 1, .live 45 894 5 895⟩,
    ⟨3074372316808193709, 13066740588392899922, 56, .live 14 896 50 897⟩,
    ⟨1537181932647262893, 1922257157145078451, 0, .dead 16909278673614746410⟩,
    ⟨1635714253982575437, 11081851847800706218, 0, .dead 1536526461048673610⟩,
    ⟨1888597370271933747, 10820573940723377962, 2, .live 18 898 6 899⟩,
    ⟨1520715520271493797, 10850672660332729766, 0, .dead 1939550239439934778⟩,
    ⟨3055460717096047957, 3338490408326550869, 0, .dead 14674181575523788390⟩,
    ⟨768525149252789861, 10185564880806696278, 1, .live 39 900 0 901⟩,
    ⟨3268863023100811879, 12885596046668179028, 1, .live 54 902 59 903⟩],
   [⟨2998655719104423253, 3842364893031654741, 2, .live 63 904 31 905⟩,
    ⟨407061973661697349, 460821586806220197, 0, .dead 18066810762763221318⟩,
    ⟨2997544312538305877, 3843142072336489173, 2, .live 63 906 36 907⟩,
    ⟨1525131113056019797, 10862232280136770902, 0, .dead 1933263415306271130⟩,
    ⟨960756925478636371, 10004127364207168754, 0, .dead 763770694195120802⟩,
    ⟨3074083178814417581, 3844338310413727091, 0, .dead 15371178697393121962⟩,
    ⟨2977772894446996437, 13396707870631439402, 68, .live 4 908 22 909⟩,
    ⟨771711154565491917, 769687459928156843, 0, .dead 17522007701941766986⟩,
    ⟨1534226275455610795, 10758373130512969818, 0, .dead 1840479844548597074⟩,
    ⟨382431401364711005, 407950522403411283, 12, .live 63 910 41 911⟩,
    ⟨768614518582195299, 10190145392166488658, 0, .dead 771015670806916002⟩,
    ⟨3092481231480509781, 4509698387826535083, 5, .live 63 912 25 913⟩,
    ⟨3266634317247915479, 12922407696175818292, 20, .live 50 914 59 915⟩,
    ⟨1470800532626647853, 1898736522517719731, 8, .live 63 916 25 917⟩],
   [⟨921714779145657515, 9991967821718512298, 0, .dead 814283650478353202⟩,
    ⟨1920672727062390365, 1536947195567826259, 0, .dead 16908036191778683498⟩,
    ⟨764076651927918035, 10184693103505823026, 1, .live 17 918 0 919⟩,
    ⟨1537181759785752925, 1922251393870288339, 0, .dead 16909280838953888106⟩,
    ⟨774244534570030771, 10178509729107892650, 17, .live 26 920 0 921⟩,
    ⟨383591769799209941, 383560960585411125, 8, .live 63 922 42 923⟩,
    ⟨3055316679985026903, 12490076516864668840, 0, .dead 3865552663984036522⟩,
    ⟨1520724820203578709, 10742680181825512790, 0, .dead 1867536809218226586⟩,
    ⟨1536513854152092373, 10759852307339958970, 14, .live 11 924 0 925⟩,
    ⟨1534243867970410163, 10857797534704375210, 43, .live 48 926 39 927⟩,
    ⟨3865977259440297301, 12273906774340512426, 0, .dead 3072907767085443754⟩,
    ⟨1525217607788342437, 10895731238473378518, 0, .dead 1885514447369915226⟩,
    ⟨3255360314429197141, 12912843284875488426, 0, .dead 3038429285907647146⟩,
    ⟨768579744740594339, 10190320687314580386, 0, .dead 770833692605194946⟩],
   [⟨1542013753206945109, 10904717358369819306, 55, .live 44 928 0 929⟩,
    ⟨1537041039986698901, 11147722622443547286, 0, .dead 1538204443544826650⟩,
    ⟨1524905208005242709, 10751582348853930198, 0, .dead 1861827412807207578⟩,
    ⟨769743244969806661, 10189767255146450118, 1, .live 10 930 57 931⟩,
    ⟨1922242620815620837, 1536627446104508053, 0, .dead 16909374663389828262⟩,
    ⟨769084787981460901, 768525149252789861, 0, .dead 17524749654083552582⟩,
    ⟨1636313710145480277, 11082047332377417046, 0, .dead 1537299063011190170⟩,
    ⟨2978193496473285981, 4137377235595864787, 0, .dead 15108254211979269482⟩,
    ⟨1492180949479498547, 10722699896406987434, 1, .live 45 932 5 933⟩,
    ⟨1561443731004634453, 10841521833070472894, 0, .dead 1921511694703209130⟩,
    ⟨1492005020846688947, 10722144193123928746, 1, .live 49 934 5 935⟩,
    ⟨3075582089084185301, 13072073206672042682, 0, .dead 3077461119692229802⟩,
    ⟨1525793751869729453, 10750878163732839762, 0, .dead 1861300195939527338⟩,
    ⟨3074460105849940813, 3092516309960381643, 67, .live 57 936 41 937⟩],
   [⟨241693214396525877, 9414587737537131310, 0, .dead 192153758217808426⟩,
    ⟨1678483607013111117, 11010379743766162090, 11, .live 9 938 0 939⟩,
    ⟨1561225943397487957, 10769612652595030698, 4, .live 38 940 33 941⟩,
    ⟨1933922939026625957, 10896998792122717542, 0, .dead 1537217531082270394⟩,
    ⟨1543422290533460645, 10906791777120463526, 19, .live 19 942 58 943⟩,
    ⟨2977782416378869205, 13360679625392737582, 1, .live 4 944 29 945⟩,
    ⟨732022657059808917, 9958772303168099734, 7, .live 36 946 6 947⟩,
    ⟨1610501297366588757, 10765104313667211946, 3, .live 13 948 0 949⟩,
    ⟨1542013599101610709, 1681345326916965685, 0, .dead 16547802638125279910⟩,
    ⟨762644684767402333, 764076651927918035, 0, .dead 17516000107775224170⟩,
    ⟨3075507381926712661, 3841946905096157869, 16, .live 63 950 33 951⟩,
    ⟨768614382201902381, 774244534570030771, 0, .dead 17522154479202002218⟩,
    ⟨230147139691178323, 9415167921754380778, 7, .live 52 952 0 953⟩,
    ⟨1492213091009768101, 10722881688224578214, 0, .dead 1777332670575072058⟩],
   [⟨1897892131589412659, 10833880772861405354, 3, .live 32 954 0 955⟩,
    ⟨1845549142079525717, 1536513854152092373, 13, .live 63 956 52 957⟩,
    ⟨1932859301096502739, 10859046537223949618, 7, .live 59 958 0 959⟩,
    ⟨1617520750030924453, 11046020963070989734, 42, .live 24 960 58 961⟩,
    ⟨3074461398708431699, 12345863385015216874, 0, .dead 3650917827316370770⟩,
    ⟨1898941609891681621, 1542013753206945109, 54, .live 63 962 14 963⟩,
    ⟨3074106224176131029, 13453831753280853034, 0, .dead 3230957401173043882⟩,
    ⟨726604198809343253, 9949961596335381782, 0, .dead 871915664832108058⟩,
    ⟨1466586791596616331, 10693342764463381834, 0, .dead 1753119249203090802⟩,
    ⟨1537586289496008099, 10856302235924850274, 0, .dead 1921512472105534786⟩,
    ⟨1848110470256577125, 1541965454800760149, 0, .dead 16808923328056964518⟩,
    ⟨1520715648910386595, 10850672519674943074, 0, .dead 1939550251309704514⟩,
    ⟨1470030915870451029, 11120888701417854806, 66, .live 30 964 0 965⟩,
    ⟨1921607235111987891, 10905073239019117226, 0, .dead 1537044042097011922⟩],
   [⟨1559751609627088341, 10833379400073517614, 10, .live 21 966 48 967⟩,
    ⟨1546191881952897717, 1678483607013111117, 0, .dead 16549098454716634454⟩,
    ⟨1525219138226965085, 10751593442047274578, 3, .live 7 968 0 969⟩,
    ⟨1681719158840677805, 10712280836525600114, 0, .dead 1921573368332900010⟩,
    ⟨3257604023671795029, 12910321863823502170, 18, .live 50 970 7 971⟩,
    ⟨1470800664473187123, 10688639890902919850, 1, .live 28 972 5 973⟩,
    ⟨1932790212968409773, 10751030514642804050, 0, .dead 1539485970180975274⟩,
    ⟨1537228489475381939, 10760602244306593450, 0, .dead 1844675754375009490⟩,
    ⟨1610689629830460069, 11053638130472758182, 6, .live 14 974 58 975⟩,
    ⟨734989900664191299, 9955961904408667458, 0, .dead 877404426083838338⟩,
    ⟨3119681358425054389, 3804615324765692619, 2, .live 63 976 21 977⟩,
    ⟨1897886422458340693, 1610501297366588757, 0, .dead 16975538938073224806⟩,
    ⟨1537184698339076779, 10761125727818132138, 15, .live 27 978 15 979⟩,
    ⟨1537228665650891429, 10928735094321236822, 2, .live 49 980 0 981⟩],
   [⟨1526670707988801877, 10750148498799900118, 6, .live 7 982 0 983⟩,
    ⟨203021065405509293, 230147139691178323, 0, .dead 18257235456449399466⟩,
    ⟨1610787639610651989, 10765106361295874774, 2, .live 27 984 0 985⟩,
    ⟨1471211063703065901, 1897892131589412659, 0, .dead 16981751118708709930⟩,
    ⟨813556233038812851, 10146146607894538666, 12, .live 40 986 0 987⟩,
    ⟨2999000107574336853, 3842021055668048597, 0, .dead 15462288352968086886⟩,
    ⟨1682915574438849205, 11013156146924311982, 0, .dead 1543421080840590634⟩,
    ⟨1486933839085480285, 1932859301096502739, 6, .live 63 988 23 989⟩,
    ⟨768520510969107093, 10185570788398494358, 0, .dead 769083460649984794⟩,
    ⟨1465558478378937003, 10689797679332567722, 41, .live 28 990 5 991⟩,
    ⟨780762324899550003, 10172842841800616618, 53, .live 42 992 0 993⟩,
    ⟨1614167926693591701, 11048828191007655574, 0, .dead 1559746486536088346⟩,
    ⟨1922238137156328037, 1536634936257783381, 0, .dead 16909378717861456806⟩,
    ⟨1466650017472928357, 1470030915870451029, 65, .live 5 994 41 995⟩],
   [⟨3051938190704028501, 4208250268747478187, 0, .dead 15252330101126933162⟩,
    ⟨1537164145243007667, 10796559481611433386, 9, .live 47 996 15 997⟩,
    ⟨1537227921425053043, 10760608955956014730, 0, .dead 1844671936753685842⟩,
    ⟨1861487851849993109, 1525219138226965085, 2, .live 63 998 49 999⟩,
    ⟨3002589600672275115, 13066267247279236956, 17, .live 19 1000 38 1001⟩,
    ⟨1537052060889565845, 11144945408379628182, 1, .live 40 1002 21 1003⟩,
    ⟨1556465555798136165, 10832655958044742998, 0, .dead 1915905789568280154⟩,
    ⟨780589298501395875, 10172133115722884706, 0, .dead 768662706495767874⟩,
    ⟨1465159353342278293, 10694869737598961046, 5, .live 17 1004 5 1005⟩,
    ⟨1465550845517318987, 10689690943079435466, 0, .dead 1759417980402890098⟩,
    ⟨1532722878542948949, 10783212716067303002, 1, .live 54 1006 0 1007⟩,
    ⟨3056067647498792619, 13066537547828914538, 1, .live 13 1008 0 1009⟩,
    ⟨2978455613521211051, 13102472515952486762, 14, .live 50 1010 0 1011⟩,
    ⟨1535000310918319309, 10856873947791985322, 0, .dead 1924632044196137802⟩]],
  [[⟨1924667250126968149, 10757457572423750998, 0, .dead 1537219290309433754⟩,
    ⟨1921535852464665253, 1537228665650891429, 1, .live 63 1012 47 1013⟩,
    ⟨1536104285017427315, 10946409885471124106, 5, .live 12 1014 0 1015⟩,
    ⟨1861496630259427685, 1526670707988801877, 5, .live 63 1016 32 1017⟩,
    ⟨1543372741668590933, 10906778948024325462, 1, .live 40 1018 20 1019⟩,
    ⟨1897516677312730469, 1610787639610651989, 0, .dead 16975568287101704614⟩,
    ⟨1921580142688921181, 1537613183866705251, 0, .dead 16909711848426349994⟩,
    ⟨759864899481720109, 813556233038812851, 11, .live 63 1020 23 1021⟩,
    ⟨743554456341812405, 9966838956397515950, 5, .live 36 1022 11 1023⟩,
    ⟨2978733591115443805, 4137006321701114195, 4, .live 16 1024 4 1025⟩,
    ⟨3054939401528890709, 13642927927539886938, 1, .live 15 1026 57 1027⟩,
    ⟨960768289336301987, 10004383160706880866, 40, .live 58 1028 0 1029⟩,
    ⟨1534403477768981733, 10758198096401582742, 0, .dead 1840435862270806874⟩,
    ⟨768247658337447213, 780762324899550003, 52, .live 63 1030 17 1031⟩],
   [⟨764849617784976579, 10039312411714604194, 64, .live 58 1032 0 1033⟩,
    ⟨1537051075925464371, 10859526877684225834, 0, .dead 1920594704952813010⟩,
    ⟨1542891121722733909, 10761785249698589526, 8, .live 12 1034 0 1035⟩,
    ⟨764708872175127731, 10183390095799323306, 0, .dead 762430685874681042⟩,
    ⟨816652732766828875, 10154115962779772362, 0, .dead 768614334905788786⟩,
    ⟨1933120295521638995, 10892575456849913458, 1, .live 59 1036 0 1037⟩,
    ⟨3112934422888232277, 13450795040059772250, 2, .live 12 1038 57 1039⟩,
    ⟨1519214227055093349, 10851048138548303190, 16, .live 30 1040 0 1041⟩,
    ⟨1491565496789063501, 11153891345984435370, 0, .dead 1489870507977909578⟩,
    ⟨1519504632464976533, 10850670520322665110, 0, .dead 1938119791705535258⟩,
    ⟨1537158395683262293, 10760953962668107946, 0, .dead 1845039152036661930⟩,
    ⟨769740253468908707, 9991611159533802146, 4, .live 58 1042 0 1043⟩,
    ⟨1925761994273246413, 10756092709846821546, 0, .dead 1537603683677326154⟩,
    ⟨1821333751117695893, 1532722878542948949, 0, .dead 16826949751697788262⟩],
   [⟨3074457276876479157, 3074460286247593293, 0, .dead 14757392821738165590⟩,
    ⟨3050813447582954829, 3056067647498792619, 0, .dead 14723768381613069642⟩,
    ⟨3083657762482531147, 13451307977552583884, 13, .live 57 1044 34 1045⟩,
    ⟨2983237376671561037, 2978455613521211051, 0, .dead 14869455414316356938⟩,
    ⟨768614336404575843, 10184139963087108434, 0, .dead 768614338695222690⟩,
    ⟨2998541198774588757, 13353891242750421674, 0, .dead 3356494099470002858⟩,
    ⟨1897522163474574933, 1543422296425181525, 4, .live 63 1046 22 1047⟩,
    ⟨1922573778640259757, 1536104285017427315, 0, .dead 16909445580463639210⟩,
    ⟨816640999070013651, 10154120351984489650, 4, .live 53 1048 0 1049⟩,
    ⟨1932834075657464493, 10750982249665355090, 0, .dead 1539468383787526826⟩,
    ⟨3069654932233562965, 3266610655207707863, 0, .dead 14598019452949408410⟩,
    ⟨1534229209668494675, 10758381345442977458, 0, .dead 1840470977652284066⟩,
    ⟨484503048481354389, 9603304486595635862, 10, .live 35 1050 0 1051⟩,
    ⟨819282180491003571, 10147017512437761482, 0, .dead 762608849695376722⟩],
   [⟨1519528021200612011, 10851787586865343850, 4, .live 8 1052 46 1053⟩,
    ⟨786628506376644707, 10166512543848573010, 0, .dead 768754708788203426⟩,
    ⟨1561258865933823573, 10838839347250014550, 3, .live 47 1054 38 1055⟩,
    ⟨1922655874171885917, 10766249310427997650, 0, .dead 1534243850207013226⟩,
    ⟨2984033690452323027, 12220965350663689522, 0, .dead 3553715414551407266⟩,
    ⟨3050260048280595627, 12273657700522193578, 0, .dead 3717912070099348274⟩,
    ⟨852751966744716709, 10103075169830790758, 7, .live 13 1056 0 1057⟩,
    ⟨764106349466785469, 960768289336301987, 39, .live 63 1058 19 1059⟩,
    ⟨456188566797899029, 9607495866023499414, 2, .live 34 1060 0 1061⟩,
    ⟨3146175190580061869, 13427919299148387666, 51, .live 21 1062 12 1063⟩,
    ⟨849585854418859357, 876641903733025491, 63, .live 63 1064 14 1065⟩,
    ⟨966737538321655997, 764849617784976579, 0, .dead 17678162585743206570⟩,
    ⟨1525394924841315941, 10895561367651438934, 7, .live 41 1066 30 1067⟩,
    ⟨1850607035978951269, 1542891121722733909, 0, .dead 16810435980117267878⟩],
   [⟨1681367587429657949, 11013164303000097490, 0, .dead 1541731534038979946⟩,
    ⟨1536469423379600477, 1933120295521638995, 0, .dead 16905770507414246506⟩,
    ⟨2978754679580044589, 3879241216899240627, 1, .live 63 1068 21 1069⟩,
    ⟨3051851569089533267, 12274110786626563434, 0, .dead 3716688685153605202⟩,
    ⟨1538355953077234339, 10760693360428930386, 15, .live 24 1070 41 1071⟩,
    ⟨1938049169924728229, 1519214227055093349, 0, .dead 16908314356244333894⟩,
    ⟨850288991432709715, 10100090356770362738, 3, .live 59 1072 0 1073⟩,
    ⟨921736769435233085, 769740253468908707, 2, .live 63 1074 34 1075⟩,
    ⟨1560098511984620885, 10832730181958585174, 0, .dead 1919970122142471578⟩,
    ⟨1519214821329163925, 10851050759557835158, 12, .live 8 1076 29 1077⟩,
    ⟨780589301867812147, 10172133118592063274, 3, .live 16 1078 0 1079⟩,
    ⟨1528226009327506789, 10856724372333696342, 2, .live 3 1080 48 1081⟩,
    ⟨1467798173110345053, 1900917793238176467, 3, .live 63 1082 28 1083⟩,
    ⟨768625484670244701, 816640999070013651, 2, .live 63 1084 40 1085⟩],
   [⟨943109224744592709, 763805061993883557, 9, .live 63 1086 8 1087⟩,
    ⟨384648025548336357, 484503048481354389, 0, .dead 18062401698232915110⟩,
    ⟨1561998281755243237, 1617547879456090901, 3, .live 63 1088 28 1089⟩,
    ⟨960188912732124587, 9992015626046787194, 0, .dead 769405985819022674⟩,
    ⟨1931325875359671765, 1669299260842399029, 2, .live 63 1090 38 1091⟩,
    ⟨1545466150965138765, 11136158628978698922, 0, .dead 1536547181588469066⟩,
    ⟨3227768858288283307, 12874851710508769658, 3, .live 43 1092 30 1093⟩,
    ⟨767469721713460549, 852751966744716709, 6, .live 63 1094 16 1095⟩,
    ⟨381307768126737045, 9605425211588168542, 11, .live 9 1096 0 1097⟩,
    ⟨3003526393107557205, 3848700491687548117, 38, .live 63 1098 35 1099⟩,
    ⟨745790404508298133, 9967966070433305686, 0, .dead 894359983780833946⟩,
    ⟨403306477473340133, 456188566797899029, 1, .live 63 1100 49 1101⟩,
    ⟨3074363889993536981, 13066479072906147118, 50, .live 37 1102 53 1103⟩,
    ⟨1543233654842806997, 10906217166666388154, 0, .dead 1896916308950949034⟩],
   [⟨385571606507121333, 9648164964064205486, 0, .dead 480005728314413866⟩,
    ⟨1609288465691016531, 10769607221589787378, 62, .live 33 1104 0 1105⟩,
    ⟨3266435516100958123, 12924427313836536922, 6, .live 51 1106 13 1107⟩,
    ⟨764016997436138149, 10040330725305799334, 0, .dead 967054211358171962⟩,
    ⟨1491442765942401685, 10712749376644798102, 0, .dead 1788679515134929690⟩,
    ⟨3257592735438918485, 3686949278563248853, 0, .dead 15408303722537332070⟩,
    ⟨1537551196089641301, 10860789675075131734, 14, .live 52 1108 34 1109⟩,
    ⟨768631415386789203, 10184123281568509298, 0, .dead 768615608430799266⟩,
    ⟨1705275097946114861, 10979325824747318450, 0, .dead 1536946611452294442⟩,
    ⟨771429086852979293, 850288991432709715, 2, .live 63 1110 13 1111⟩,
    ⟨406900208097897109, 9684240421572392350, 0, .dead 380156786685389546⟩,
    ⟨3050814191277650773, 4209085491584871125, 1, .live 6 1112 52 1113⟩,
    ⟨1921162568283790053, 1537368712365380885, 11, .live 63 1114 48 1115⟩,
    ⟨1897481490000554709, 10834159675241573050, 0, .dead 1471222884857072810⟩],
   [⟨2978736750514599253, 3879170812350237397, 2, .live 63 1116 25 1117⟩,
    ⟨768662709481052717, 780589301867812147, 0, .dead 17534020407653952042⟩,
    ⟨2978201700347097815, 12225808074620054312, 1, .live 52 1118 35 1119⟩,
    ⟨1847912726008604075, 10765033803177354874, 0, .dead 1637597939575899474⟩,
    ⟨732580851469339317, 9957271123409948334, 0, .dead 879708648403274538⟩,
    ⟨1899769903258970931, 10836603903257471658, 2, .live 52 1120 0 1121⟩,
    ⟨480383617306102453, 9607684779189898158, 1, .live 48 1122 0 1123⟩,
    ⟨1939527459014396509, 1519785699655863891, 0, .dead 16909493419831030890⟩,
    ⟨393348452282966691, 9694926649227072162, 8, .live 58 1124 0 1125⟩,
    ⟨1519777241926121973, 1628288576391562509, 0, .dead 16507211513747646806⟩,
    ⟨960767654239824211, 10004371177732397426, 2, .live 59 1126 0 1127⟩,
    ⟨1525368791860860253, 10753658225675654482, 2, .live 7 1128 0 1129⟩,
    ⟨767114224572617555, 10189034974534611690, 0, .dead 773117626771266898⟩,
    ⟨1843756182348813995, 10761761731095865770, 1, .live 23 1130 45 1131⟩],
   [⟨3074435333910846165, 13471772156492080826, 0, .dead 3218549008690205866⟩,
    ⟨2978755856223611565, 3879243782603068843, 2, .live 63 1132 43 1133⟩,
    ⟨481168979588242595, 9607106897711506082, 0, .dead 384398760546227394⟩,
    ⟨1637495422823559845, 11071337281112836774, 5, .live 17 1134 33 1135⟩,
    ⟨1537053264461878771, 10762136543793850890, 0, .dead 1843285840358626642⟩,
    ⟨465372304089379477, 381307768126737045, 10, .live 63 1136 56 1137⟩,
    ⟨1487689065499896499, 10725135233408554410, 0, .dead 1775994208929884882⟩,
    ⟨3050437569401236181, 13077708576149297850, 37, .live 17 1138 0 1139⟩,
    ⟨194871988803908947, 9425025275591445874, 0, .dead 240851366054504866⟩,
    ⟨3077072551358605997, 3875922737242667731, 0, .dead 15371535579068411050⟩,
    ⟨3077319030788642131, 12342882948025595242, 0, .dead 3651105747906111058⟩,
    ⟨3072956102077109579, 13449249641571461962, 49, .live 25 1140 10 1141⟩,
    ⟨1534413856301697715, 10757686251548749482, 0, .dead 1841221578758862034⟩,
    ⟨1898718757637477725, 1609288465691016531, 61, .live 63 1142 31 1143⟩],
   [⟨3068830113822582101, 13644053805923129174, 0, .dead 3068441368300529050⟩,
    ⟨1537510239423014221, 10860841020199101866, 5, .live 53 1144 0 1145⟩,
    ⟨1850510344937788837, 10759474888498097766, 1, .live 44 1146 58 1147⟩,
    ⟨763001233981657907, 10059253024336505514, 13, .live 29 1148 0 1149⟩,
    ⟨480665435205962293, 9609086580281265454, 0, .dead 383556568375003690⟩,
    ⟨1537229059492331093, 10760606290939715926, 1, .live 39 1150 0 1151⟩,
    ⟨1534978330431543691, 10784667504674133322, 0, .dead 1822439049151211890⟩,
    ⟨2998617440165156141, 3842315309830450483, 0, .dead 15462311851813590570⟩,
    ⟨768793282058483027, 10183953320996670834, 2, .live 59 1152 0 1153⟩,
    ⟨1538518760991398501, 1937984529267250773, 10, .live 63 1154 54 1155⟩,
    ⟨1491407510734547635, 10712740412112075434, 1, .live 24 1156 17 1157⟩,
    ⟨1534959280244733395, 10793903359222000946, 0, .dead 1834450122716141218⟩,
    ⟨3075090709449397677, 3274844029122849395, 0, .dead 14603860043651001002⟩,
    ⟨1524867225249737109, 10752791307889251670, 0, .dead 1860361379638761114⟩],
   [⟨3255744805624785579, 12912283942682749866, 1, .live 27 1158 7 1159⟩,
    ⟨1465241452884086061, 1899769903258970931, 0, .dead 16975925902860175914⟩,
    ⟨948846282457567571, 9994902278090969458, 0, .dead 780623348984275362⟩,
    ⟨384305335750161109, 480383617306102453, 0, .dead 18062439828948298918⟩,
    ⟨858684903023514995, 10094209234876832394, 7, .live 47 1160 0 1161⟩,
    ⟨384398427623695165, 393348452282966691, 0, .dead 17989250919273545002⟩,
    ⟨1705503788511908493, 10982778282960040778, 0, .dead 1534939332117701258⟩,
    ⟨764110988747583069, 960767654239824211, 1, .live 63 1162 57 1163⟩,
    ⟨1542858127067788659, 10779764621094596234, 1, .live 15 1164 25 1165⟩,
    ⟨1861443865868409237, 1525368791860860253, 0, .dead 16813579420801078934⟩,
    ⟨3056479230703744301, 4419907462284233515, 0, .dead 15396484745971324362⟩,
    ⟨1538439773582353741, 11156932721682372010, 0, .dead 1542837616618658122⟩,
    ⟨1491442001905603941, 10712749964966581590, 1, .live 34 1166 0 1167⟩,
    ⟨1921258807746784149, 10760622654262434390, 1, .live 47 1168 0 1169⟩],
   [⟨1539374907982730669, 1932762719002963315, 0, .dead 16903321817804265130⟩,
    ⟨769369561300658851, 10192742488422423250, 4, .live 30 1170 0 1171⟩,
    ⟨204162417360721523, 9456058188899465546, 1, .live 27 1172 0 1173⟩,
    ⟨1871902426100495699, 10738399372214111602, 9, .live 14 1174 44 1175⟩,
    ⟨2984388285168986963, 12222042978007012522, 0, .dead 3554829284593194322⟩,
    ⟨3050743766002783061, 3050437569401236181, 36, .live 63 1176 25 1177⟩,
    ⟨1897538631357592371, 10832663067911080618, 0, .dead 1469951752376308434⟩,
    ⟨1844729089078211763, 10760555996336434346, 48, .live 47 1178 0 1179⟩,
    ⟨735412006539307829, 10172731415673514670, 60, .live 27 1180 0 1181⟩,
    ⟨3074503663806007981, 4228082554351963475, 0, .dead 15219163650679540394⟩,
    ⟨2980444746883421399, 12223520126105119412, 1, .live 30 1182 4 1183⟩,
    ⟨1921446780614559413, 1537510239423014221, 4, .live 63 1184 17 1185⟩,
    ⟨3074743127087164717, 4420935709931973427, 0, .dead 15371536403010341418⟩,
    ⟨1466671104678737237, 10693438141752987478, 0, .dead 1753256406730364314⟩],
   [⟨768473254038690515, 10184092751576094514, 7, .live 22 1186 0 1187⟩,
    ⟨942705222225931565, 763001233981657907, 12, .live 63 1188 20 1189⟩,
    ⟨2984423597750442677, 13357441794861356974, 0, .dead 3338656806412653866⟩,
    ⟨1844669669956201061, 1537229059492331093, 0, .dead 16819087212734131110⟩,
    ⟨1705362692462237005, 10976779083829373866, 0, .dead 1537226839193572682⟩,
    ⟨768626062337070685, 768793282058483027, 1, .live 63 1190 38 1191⟩,
    ⟨768803162535146963, 9992631417350475058, 9, .live 40 1192 0 1193⟩,
    ⟨1619794297176552101, 11044328746039986854, 0, .dead 1561248973034771258⟩,
    ⟨3074633276743691637, 4227946198366204555, 0, .dead 15219153205207575210⟩,
    ⟨1561246496359854501, 1618297898509150565, 0, .dead 16525204201071694150⟩,
    ⟨3055457505182132565, 3842895760230806997, 0, .dead 15394757452596160870⟩,
    ⟨1543236422462957205, 10906965498362418582, 0, .dead 1897516923062166810⟩,
    ⟨768280084880206507, 9996168136659785050, 1, .live 8 1194 0 1195⟩,
    ⟨768612962014980781, 858684903023514995, 6, .live 63 1196 20 1197⟩],
   [⟨381304779321812277, 9605427531228567342, 0, .dead 465371960814295594⟩,
    ⟨3164576250491925867, 13408682108154186588, 0, .dead 3266615620318614954⟩,
    ⟨3078956266952422231, 12296345793127353012, 0, .dead 3686964103406857562⟩,
    ⟨1542019245052961621, 10778633892495282858, 0, .dead 1826865324313322154⟩,
    ⟨1524918636311303589, 1925664411210132069, 0, .dead 16920421090601555270⟩,
    ⟨1788679566373788069, 1491442001905603941, 0, .dead 16763298404713720134⟩,
    ⟨2976163935173323981, 3876065824835529387, 0, .dead 15459355143980796746⟩,
    ⟨1537615697967164773, 1921258807746784149, 0, .dead 16909562327628860070⟩,
    ⟨966210311534499235, 9985811507770512994, 3, .live 28 1198 0 1199⟩,
    ⟨768613001201537885, 769369561300658851, 0, .dead 17525002940624229034⟩,
    ⟨1705691434602637989, 1754761955653364389, 0, .dead 16910266034124278982⟩,
    ⟨192154350213485997, 204162417360721523, 0, .dead 18206552090945886890⟩,
    ⟨1614177265361926741, 10760698725246748286, 8, .live 45 1200 54 1201⟩,
    ⟨1541868703768269461, 10904676634490923934, 4, .live 19 1202 56 1203⟩]],
  [[⟨1859189201326921395, 10748743919856167338, 35, .live 15 1204 0 1205⟩,
    ⟨1608535643436665685, 10759850092540505302, 0, .dead 1901419795414731418⟩,
    ⟨1470835072529951437, 1898703529567753899, 47, .live 63 1206 21 1207⟩,
    ⟨1627687692729177901, 1844729089078211763, 8, .live 63 1208 31 1209⟩,
    ⟨1537221062166493875, 10856676054271108522, 2, .live 28 1210 0 1211⟩,
    ⟨732021432654377685, 735412006539307829, 59, .live 63 1212 47 1213⟩,
    ⟨3266634575097023701, 3650894506197723821, 0, .dead 15372286751042521942⟩,
    ⟨1534824450332379731, 10793627802715639154, 0, .dead 1834287386306442658⟩,
    ⟨768484575687254699, 10184095427162055514, 3, .live 31 1214 0 1215⟩,
    ⟨3271420022317372759, 12922334428732732756, 1, .live 24 1216 59 1217⟩,
    ⟨1519231889359852915, 10851308225828137610, 6, .live 8 1218 37 1219⟩,
    ⟨768483498811626845, 768473254038690515, 1, .live 63 1220 38 1221⟩,
    ⟨392542498769425685, 9694724647967741590, 11, .live 56 1222 0 1223⟩,
    ⟨1561398137545773485, 10843166978383860050, 6, .live 3 1224 51 1225⟩],
   [⟨461244210099203381, 9607685068023311150, 0, .dead 406822378838084138⟩,
    ⟨3056085408831662807, 12490055454169060660, 0, .dead 3866721074931193178⟩,
    ⟨1537595488249469653, 1924676458548455213, 0, .dead 16908022986384364886⟩,
    ⟨921731202558896477, 768803162535146963, 8, .live 63 1226 26 1227⟩,
    ⟨3362687721948926707, 12212260992237349642, 0, .dead 3842471199781858642⟩,
    ⟨923613223579200173, 768280084880206507, 0, .dead 17631123416197942474⟩,
    ⟨479183842166134101, 9607678517862266198, 5, .live 19 1228 0 1229⟩,
    ⟨1923937082781150003, 10856677450177358506, 4, .live 41 1230 0 1231⟩,
    ⟨768609566921683667, 10076053587166137010, 2, .live 30 1232 0 1233⟩,
    ⟨768095524398406333, 966210311534499235, 0, .dead 17676438001244607786⟩,
    ⟨1546243978009356981, 1678332811808175437, 7, .live 63 1234 3 1235⟩,
    ⟨1533078428719945173, 10756172255146449454, 0, .dead 1838899291562502826⟩,
    ⟨768236275879062837, 10040163158488296238, 3, .live 19 1236 0 1237⟩,
    ⟨1520626087318889901, 10742604436275357266, 0, .dead 1867400194734865066⟩],
   [⟨1543280384809727141, 10762817691620838630, 5, .live 53 1238 58 1239⟩,
    ⟨1636448417416041773, 1859189201326921395, 34, .live 63 1240 30 1241⟩,
    ⟨732023693115741605, 9958789573119751526, 46, .live 35 1242 6 1243⟩,
    ⟨1519730311422637525, 10850485063752256814, 0, .dead 1938011519171516074⟩,
    ⟨759607284160352917, 10037215883219364758, 0, .dead 969026761719983386⟩,
    ⟨1932797864991610163, 10750914292301388458, 7, .live 11 1244 0 1245⟩,
    ⟨1537225751577056421, 10771180579309573350, 0, .dead 1849481043717494970⟩,
    ⟨1921547952819197229, 1537221062166493875, 1, .live 63 1246 46 1247⟩,
    ⟨438093032339990867, 9589382753181964650, 58, .live 13 1248 0 1249⟩,
    ⟨1633955555036187853, 1831422520848198315, 0, .dead 16912328684954012490⟩,
    ⟨3272884004959480749, 3646316276060854867, 1, .live 63 1250 12 1251⟩,
    ⟨768471378325717677, 768484575687254699, 2, .live 63 1252 50 1253⟩,
    ⟨3074178821018461613, 3275616479737636459, 0, .dead 14603297177974949194⟩,
    ⟨2977673848196076851, 13360829178676158122, 0, .dead 3337909035963574994⟩],
   [⟨1920104468713919205, 1541738128221762325, 5, .live 63 1254 13 1255⟩,
    ⟨1537229007939652965, 1705367147572407125, 1, .live 63 1256 26 1257⟩,
    ⟨461080928397380277, 9607613786260589230, 0, .dead 406989354639455018⟩,
    ⟨1538724178133560149, 11143408796838980330, 0, .dead 1537234167671599786⟩,
    ⟨1944056290277481061, 1514742843932304725, 10, .live 63 1258 55 1259⟩,
    ⟨383679679122741989, 392542498769425685, 0, .dead 17988197848456981158⟩,
    ⟨3068804386983834967, 12491185100366187880, 0, .dead 3849146852999211434⟩,
    ⟨768098385204565163, 10189584757284334330, 5, .live 28 1260 12 1261⟩,
    ⟨407203431714493621, 9684237638134224046, 0, .dead 379803661274539818⟩,
    ⟨1669343812496050837, 10712843766226692758, 7, .live 43 1262 0 1263⟩,
    ⟨2977673934668289325, 4130701747732100403, 4, .live 11 1264 4 1265⟩,
    ⟨385720591747556965, 479183842166134101, 0, .dead 18062718380752938406⟩,
    ⟨3055030262298170709, 13715262094740630186, 0, .dead 3144996169052498602⟩,
    ⟨1500493714448633133, 1923937082781150003, 3, .live 63 1266 24 1267⟩],
   [⟨767488977965590885, 852689635886410133, 1, .live 63 1268 29 1269⟩,
    ⟨960773514701656925, 768609566921683667, 0, .dead 17678128637798669674⟩,
    ⟨948757950655933099, 9996494025859454298, 0, .dead 780024797261944146⟩,
    ⟨3266616863214622031, 12369951824074855848, 6, .live 53 1270 24 1271⟩,
    ⟨1520199440946140491, 10850502707746723146, 0, .dead 1938987288068712050⟩,
    ⟨961128592800298453, 768236275879062837, 2, .live 63 1272 47 1273⟩,
    ⟨1683443197233771989, 10710313468762434862, 1, .live 3 1274 0 1275⟩,
    ⟨1470049909647951197, 10688637673625986514, 4, .live 20 1276 5 1277⟩,
    ⟨768802074433630869, 10041596245562796694, 5, .live 56 1278 0 1279⟩,
    ⟨1542032852054070603, 10760600666451572042, 33, .live 31 1280 0 1281⟩,
    ⟨1537194048014084757, 1921538579700735325, 8, .live 63 1282 33 1283⟩,
    ⟨735401030750458179, 9956028211988359490, 45, .live 57 1284 6 1285⟩,
    ⟨1897522518480557909, 10766795728973568214, 6, .live 17 1286 48 1287⟩,
    ⟨1539304547893482797, 1932797864991610163, 0, .dead 16903370960551896618⟩],
   [⟨768614313499142805, 10184146013264374422, 0, .dead 768616513667511066⟩,
    ⟨3077500793804117325, 13063612842986154666, 0, .dead 3074362934184727882⟩,
    ⟨769722299103993667, 10189770629552169154, 0, .dead 771641295875844738⟩,
    ⟨425496204544922029, 438093032339990867, 57, .live 63 1288 52 1289⟩,
    ⟨1537615698038794581, 10859814039334516182, 0, .dead 1920034931045914266⟩,
    ⟨2978404009818545493, 13396686800898675414, 0, .dead 3362687868346919578⟩,
    ⟨461078425727426149, 9607607726017634646, 1, .live 21 1290 0 1291⟩,
    ⟨925433439437121373, 771288339957847203, 1, .live 63 1292 6 1293⟩,
    ⟨766538091938500947, 10183424271211735410, 4, .live 59 1294 0 1295⟩,
    ⟨3272615875805134167, 12869856903888151380, 1, .live 36 1296 59 1297⟩,
    ⟨960767960587524819, 9991986540824602290, 0, .dead 768614244225209506⟩,
    ⟨769224010181727573, 10192399352326346070, 0, .dead 768802897010465178⟩,
    ⟨768613958984280787, 10195400181993516338, 0, .dead 768615404249926306⟩,
    ⟨3239589333429474773, 3642705483857308973, 9, .live 63 1298 6 1299⟩],
   [⟨1527611656280274277, 10856689184126176598, 0, .dead 1932841751860172378⟩,
    ⟨764181252265398443, 10184493267275133098, 4, .live 30 1300 51 1301⟩,
    ⟨1556230244876505813, 10832468517691511486, 0, .dead 1916093825125358762⟩,
    ⟨1931249661081636069, 1669343812496050837, 6, .live 63 1302 49 1303⟩,
    ⟨1519232210080715123, 10850673876504504650, 0, .dead 1938336447405862482⟩,
    ⟨1861628443344870749, 10749294807273525970, 3, .live 5 1304 29 1305⟩,
    ⟨743464968714364181, 9973618894079092374, 2, .live 50 1306 0 1307⟩,
    ⟨1844693220339703133, 1537252277274071763, 0, .dead 16819058573579031914⟩,
    ⟨481134656107210579, 9607116525837571250, 0, .dead 384381934976522914⟩,
    ⟨1542032258336336549, 1699358084575843685, 0, .dead 16526620966980638022⟩,
    ⟨2979506453564007731, 12242378814958249642, 5, .live 33 1308 50 1309⟩,
    ⟨3074505432248964437, 13462725301610829146, 0, .dead 3218567013237941866⟩,
    ⟨384295487365376851, 9703936333254925034, 1, .live 46 1310 0 1311⟩,
    ⟨1489841187845722829, 11162882696708780714, 1, .live 51 1312 0 1313⟩],
   [⟨3073049883690054999, 13467545577870175912, 0, .dead 3223076043042925226⟩,
    ⟨1921711773752437077, 1683443197233771989, 0, .dead 16909482550885165414⟩,
    ⟨2978380649153329747, 12225771692522292842, 1, .live 54 1314 4 1315⟩,
    ⟨817875389357019811, 10148108961315335074, 3, .live 58 1316 0 1317⟩,
    ⟨1941804971387966163, 10739584644754518834, 0, .dead 1536630831973048994⟩,
    ⟨960017314838555877, 768802074433630869, 4, .live 63 1318 39 1319⟩,
    ⟨3069998339705351509, 13642857536673755994, 0, .dead 3068449803104561770⟩,
    ⟨1848065009461647757, 1542032852054070603, 32, .live 63 1320 10 1321⟩,
    ⟨768590147327677771, 9991969060861818186, 7, .live 16 1322 0 1323⟩,
    ⟨3075020472381189461, 4427835760739773359, 0, .dead 15372099089560062634⟩,
    ⟨425494942496011427, 9661462921635081378, 0, .dead 385816041750341826⟩,
    ⟨780061003779645251, 10172177820610220226, 44, .live 57 1324 0 1325⟩,
    ⟨3056437085192180907, 13067940531511375018, 0, .dead 3049845871612700466⟩,
    ⟨1541662269124554069, 10904651026643374934, 5, .live 15 1326 0 1327⟩],
   [⟨192908518730585941, 9436120139127236822, 56, .live 40 1328 0 1329⟩,
    ⟨1540136878948048213, 1932148121051255509, 2, .live 63 1330 22 1331⟩,
    ⟨834394039571663683, 10111815415926672578, 0, .dead 763453228286904962⟩,
    ⟨406986030174459301, 461078425727426149, 0, .dead 18066934560890262854⟩,
    ⟨409082486611881301, 9686088756573336494, 0, .dead 381305868515715754⟩,
    ⟨2977673934807848317, 3887507902847113027, 0, .dead 15466102924237694378⟩,
    ⟨1705434469887531661, 10976708609138124426, 2, .live 56 1332 46 1333⟩,
    ⟨766329184727641693, 766538091938500947, 3, .live 63 1334 22 1335⟩,
    ⟨3075212721557654347, 13453331201090301132, 0, .dead 3230604123198671498⟩,
    ⟨2978398442191759699, 13360866549097650666, 0, .dead 3338757854765338962⟩,
    ⟨1561389192424281259, 10843166703569513194, 8, .live 40 1336 0 1337⟩,
    ⟨3056368180497066613, 4419532528681317707, 0, .dead 15396217999515538858⟩,
    ⟨2998508726272054573, 3842331527847787187, 3, .live 63 1338 9 1339⟩,
    ⟨461712030967712869, 9608523088839223894, 0, .dead 409713928039609434⟩],
   [⟨767136730259831379, 10188996867395593842, 5, .live 10 1340 0 1341⟩,
    ⟨1635885742332136149, 11081728770160937658, 0, .dead 1536473682352114858⟩,
    ⟨3086473084103994717, 4231877965907209123, 0, .dead 15228170809725078186⟩,
    ⟨1528177481504598693, 10856687401489316518, 2, .live 34 1342 58 1343⟩,
    ⟨1471496998393432917, 10688213193157561514, 0, .dead 1753389721897831082⟩,
    ⟨887682660379048677, 743464968714364181, 1, .live 63 1344 11 1345⟩,
    ⟨3073273149896436395, 13066431697219922602, 4, .live 26 1346 0 1347⟩,
    ⟨1492034369767451315, 10722126667504249514, 0, .dead 1776874195656461522⟩,
    ⟨3122330081665832267, 13462597758320733004, 0, .dead 3271677479660967306⟩,
    ⟨384366358580908717, 384295487365376851, 0, .dead 17985532846929695402⟩,
    ⟨1898085113345518173, 10838094368646474322, 0, .dead 1465171445191199850⟩,
    ⟨1492005610667138229, 1489841187845722829, 0, .dead 16656753629899025238⟩,
    ⟨1491723551573977749, 10721475687994469278, 0, .dead 1778171252838839018⟩,
    ⟨1537228677104450259, 10760602239034172722, 0, .dead 1844675578751691426⟩],
   [⟨852769494960389451, 10100842468268614474, 2, .live 43 1348 0 1349⟩,
    ⟨762984543663729981, 817875389357019811, 1, .live 63 1350 44 1351⟩,
    ⟨384682453713480275, 9703380694274053746, 3, .live 59 1352 0 1353⟩,
    ⟨1519310641890154675, 10850986274887914666, 1, .live 53 1354 36 1355⟩,
    ⟨818913319763692357, 10147404541585599686, 31, .live 28 1356 57 1357⟩,
    ⟨1519231831527249829, 10850674170353038438, 0, .dead 1938336426576140986⟩,
    ⟨1491441793058927411, 10712574039614491306, 6, .live 29 1358 0 1359⟩,
    ⟨922370741085100429, 768590147327677771, 5, .live 63 1360 14 1361⟩,
    ⟨426334752443902677, 9661811827674371902, 0, .dead 384278022688909994⟩,
    ⟨769383908309112189, 780061003779645251, 43, .live 63 1362 55 1363⟩,
    ⟨768662371321082579, 10003960856635411122, 0, .dead 912724026932767906⟩,
    ⟨1898806735176116837, 1541662269124554069, 4, .live 63 1364 30 1365⟩,
    ⟨1921518601011362533, 1537791267756918421, 55, .live 63 1366 34 1367⟩,
    ⟨240214175536993637, 192908518730585941, 0, .dead 18254867727957517734⟩],
   [⟨771617287342213811, 9993440476328799914, 1, .live 40 1368 0 1369⟩,
    ⟨1525230824763073877, 10751723261370128362, 0, .dead 1861488120941599402⟩,
    ⟨786628746725206955, 10166782612745837146, 1, .live 26 1370 0 1371⟩,
    ⟨1530455681170494805, 10854596401353413974, 0, .dead 1933599682601523610⟩,
    ⟨459725382872225077, 9606536629218596654, 2, .live 55 1372 0 1373⟩,
    ⟨1844740634892357469, 1537184513061464227, 0, .dead 16819069574315723434⟩,
    ⟨1537050070846614699, 10760413519249355434, 0, .dead 1844455660721941298⟩,
    ⟨1922248499201223501, 1561389192424281259, 7, .live 63 1374 15 1375⟩,
    ⟨1492289455033526933, 10722626399990803094, 1, .live 56 1376 5 1377⟩,
    ⟨2975356163561204653, 4156709733399157331, 2, .live 16 1378 4 1379⟩,
    ⟨1536516188592311253, 10784760690266164266, 0, .dead 1824720196305849002⟩,
    ⟨773118631817303133, 767136730259831379, 4, .live 63 1380 25 1381⟩,
    ⟨768792736092083531, 10039837023370786122, 1, .live 37 1382 0 1383⟩,
    ⟨1471362795423749299, 10688401690761843882, 0, .dead 1753421062891477202⟩],
   [⟨418647114283324755, 9667213367044300146, 0, .dead 381286877500107170⟩,
    ⟨768618750490103715, 10193169232755632226, 0, .dead 768626017373435202⟩,
    ⟨1561215032049887573, 10841653774866094550, 0, .dead 1921501346518445722⟩,
    ⟨3073050039096757453, 3073273149896436395, 3, .live 32 1384 10 1385⟩,
    ⟨2977890538072911149, 4173245168367612723, 1, .live 55 1386 4 1387⟩,
    ⟨768221465808655757, 852769494960389451, 1, .live 63 1388 18 1389⟩,
    ⟨483403779716655765, 9604864308686640798, 0, .dead 384396043234923754⟩,
    ⟨769375742446951005, 780196586522568291, 0, .dead 17534038158619683754⟩,
    ⟨1717372657182877021, 10964775620443592530, 2, .live 38 1390 0 1391⟩,
    ⟨384307191276590173, 384682453713480275, 2, .live 63 1392 37 1393⟩,
    ⟨1899572730099518669, 1613030517497997995, 0, .dead 16981734273824934730⟩,
    ⟨1844631767283485363, 10760659928606232490, 0, .dead 1627678937438653138⟩,
    ⟨3000922751060322645, 3847653754920097237, 30, .live 63 1394 13 1395⟩,
    ⟨726534010729878165, 9950345737544709014, 0, .dead 872241841296465178⟩],
   [⟨1492286156625517237, 1499239519794648397, 5, .live 63 1396 22 1397⟩,
    ⟨1788820031662107949, 1491441793058927411, 0, .dead 16763185429886052906⟩,
    ⟨406918968390798149, 9684557407397326022, 4, .live 26 1398 0 1399⟩,
    ⟨3075209062332071213, 4238825570162656051, 0, .dead 15228247411669707306⟩,
    ⟨456320735424973525, 9608063991009331902, 42, .live 49 1400 0 1401⟩,
    ⟨3096694040758147445, 13728474367171188042, 0, .dead 3122871808985557418⟩,
    ⟨780436213151144659, 10172775404442834226, 3, .live 59 1402 0 1403⟩,
    ⟨1487087923845507763, 10723821238013557418, 0, .dead 1775213293155822802⟩,
    ⟨768626065692502611, 10184131337360457074, 0, .dead 768613236535055778⟩,
    ⟨3050816458346616147, 12275101282052238322, 54, .live 59 1404 46 1405⟩,
    ⟨1924394882627622221, 10757607518501197226, 0, .dead 1537032237467736394⟩,
    ⟨924758181826349869, 771617287342213811, 0, .dead 17628877481125186858⟩,
    ⟨3074457391271859405, 13090462934095342250, 0, .dead 3084065061294746442⟩,
    ⟨768651765612892845, 786628746725206955, 0, .dead 17531586282094154442⟩]],
  [[⟨1548445787440690637, 11133796179998288426, 0, .dead 1537369227062400330⟩,
    ⟨405751999877113301, 459725382872225077, 1, .live 63 1406 45 1407⟩,
    ⟨764179622331591333, 10184496286455387558, 0, .dead 762425901279696186⟩,
    ⟨1634430998263035237, 11054554181282467158, 6, .live 55 1408 0 1409⟩,
    ⟨1938611943800919731, 10742410767334987178, 0, .dead 1538725520405535442⟩,
    ⟨1537603846789504163, 10859774413653758626, 0, .dead 1919996387296449730⟩,
    ⟨1536617344299314869, 10856676037147568458, 1, .live 3 1410 20 1411⟩,
    ⟨1490316325940811101, 10712210469560171218, 1, .live 22 1412 0 1413⟩,
    ⟨462365231253137973, 9609931352763427374, 3, .live 54 1414 0 1415⟩,
    ⟨1615289608229508453, 11048853434220770646, 3, .live 36 1416 20 1417⟩,
    ⟨1537080277394167123, 10766604094692498802, 0, .dead 1849653803476511138⟩,
    ⟨960756925691419021, 768792736092083531, 0, .dead 17678188377835673226⟩,
    ⟨1615467673401600725, 10762702391064505018, 2, .live 25 1418 0 1419⟩,
    ⟨1537042103682651955, 10856747504455857322, 0, .dead 1921714716512443090⟩],
   [⟨1519778736085707413, 10850484095165328022, 0, .dead 1938049039934468890⟩,
    ⟨1524843739832212829, 10752760461747475154, 0, .dead 1860455818309834090⟩,
    ⟨480579808605678405, 9607482769759103686, 0, .dead 384306482968350074⟩,
    ⟨1850608544845908645, 1542880257079782053, 0, .dead 16810447902951689414⟩,
    ⟨1537586449311439243, 10856304334733661514, 1, .live 3 1420 57 1421⟩,
    ⟨1537233365032936853, 1717372657182877021, 0, .dead 16530015383389521558⟩,
    ⟨230434180950305333, 9415525632493070894, 1, .live 54 1422 0 1423⟩,
    ⟨1609318607380370773, 10766571381356931926, 0, .dead 1897513893548610970⟩,
    ⟨1487126115501561011, 10723833412384937130, 0, .dead 1775164466526525650⟩,
    ⟨3074644992742079191, 12496070505040356660, 29, .live 12 1424 59 1425⟩,
    ⟨888710878376839851, 9969515115167534426, 0, .dead 834686183414265170⟩,
    ⟨1519165918691317077, 10851204940328938858, 4, .live 15 1426 20 1427⟩,
    ⟨1534085721347517099, 10758313552584808106, 0, .dead 1840330304503720754⟩,
    ⟨379803454089284229, 406918968390798149, 3, .live 63 1428 10 1429⟩],
   [⟨1825634373813476021, 1561074146640991565, 4, .live 47 1430 30 1431⟩,
    ⟨403869920093631317, 456320735424973525, 41, .live 63 1432 42 1433⟩,
    ⟨1705380653767936853, 10977142925426019542, 0, .dead 1537087935849335450⟩,
    ⟨768051300554675549, 780436213151144659, 2, .live 63 1434 24 1435⟩,
    ⟨1613227283745185109, 11048092308088378026, 0, .dead 1558991707300260522⟩,
    ⟨1537782345588364083, 10760448153868692138, 53, .live 44 1436 17 1437⟩,
    ⟨189358694531846995, 9426248036793332458, 0, .dead 243006179422068050⟩,
    ⟨804806604813848915, 10140594206749059442, 0, .dead 779920270708068770⟩,
    ⟨3275623920701756843, 12865472783813619066, 3, .live 29 1438 0 1439⟩,
    ⟨1534263308269693349, 1634430998263035237, 5, .live 63 1440 3 1441⟩,
    ⟨3068766869343065431, 12292938754394518952, 0, .dead 3681038669186442922⟩,
    ⟨1843428702500793043, 10760553763892712754, 0, .dead 1628556204561050274⟩,
    ⟨3266610380054056275, 12923829776523013034, 0, .dead 3056443698370229586⟩,
    ⟨1786437335478217365, 1490316325940811101, 0, .dead 16768258805761092246⟩],
   [⟨774220385592173907, 10178586686403466602, 0, .dead 768684705860396626⟩,
    ⟨408320323124638677, 462365231253137973, 2, .live 63 1442 39 1443⟩,
    ⟨3051863498269452973, 13719466747468879218, 2, .live 34 1444 0 1445⟩,
    ⟨1536525330122103467, 10768879001445426858, 0, .dead 1847414033777535794⟩,
    ⟨1466578745720263957, 10693363376025556630, 1, .live 56 1446 5 1447⟩,
    ⟨1897551966915343189, 1615467673401600725, 1, .live 63 1448 35 1449⟩,
    ⟨3074644995602074519, 12300691594491513944, 0, .dead 3686927910040860010⟩,
    ⟨1888509260492090669, 1597279462969660211, 0, .dead 16993583510204361258⟩,
    ⟨774420344196519603, 10178360191237155242, 0, .dead 768579324511169234⟩,
    ⟨203562712274645973, 230434180950305333, 0, .dead 18256798125748048550⟩,
    ⟨3056454674561739947, 13066432001642164906, 28, .live 60 1450 31 1451⟩,
    ⟨3002329520185633109, 13354679959001930198, 2, .live 4 1452 52 1453⟩,
    ⟨1669257848675463821, 10713312808707721866, 3, .live 56 1454 0 1455⟩,
    ⟨1923981063513812573, 10784616551875170642, 0, .dead 1525969403229678186⟩],
   [⟨242256038326909251, 9413273763899417922, 0, .dead 192303580373133698⟩,
    ⟨1921723496647747557, 1537111439526466581, 2, .live 63 1456 39 1457⟩,
    ⟨768720622512097875, 10185608173225060978, 3, .live 38 1458 16 1459⟩,
    ⟨1933867962617648595, 10752703295347064114, 2, .live 59 1460 0 1461⟩,
    ⟨195155319546795699, 9425306996901591466, 1, .live 36 1462 0 1463⟩,
    ⟨1534152879225055923, 10794376337143772618, 40, .live 9 1464 46 1465⟩,
    ⟨456102116405709493, 9607397687132113582, 0, .dead 403171490340369194⟩,
    ⟨1537041297355003699, 10856725788729452714, 1, .live 37 1466 0 1467⟩,
    ⟨1525926865834502869, 10750990978565166378, 52, .live 7 1468 46 1469⟩,
    ⟨1635551435055313717, 11081851607496141486, 0, .dead 1536635211391184170⟩,
    ⟨3051845337895056045, 4208168229151877971, 2, .live 6 1470 42 1471⟩,
    ⟨3074386891016853165, 3275623920701756843, 0, .dead 14603576092801735370⟩,
    ⟨962180652814980259, 9990503690989622482, 0, .dead 768519220025858210⟩,
    ⟨3051853628669867471, 12274106466157546792, 4, .live 6 1472 14 1473⟩],
   [⟨190948433326336339, 9427532198417095146, 1, .live 52 1474 0 1475⟩,
    ⟨3068830400229763421, 3844361604583036371, 1, .live 63 1476 22 1477⟩,
    ⟨1536478075667518805, 10760131627631351482, 0, .dead 1845687680698227370⟩,
    ⟨3146426978994443605, 3051863498269452973, 1, .live 14 1478 32 1479⟩,
    ⟨1938706896586978661, 1518938298021956437, 0, .dead 16908011245013390758⟩,
    ⟨759750623394749603, 10037031715629343394, 0, .dead 969071945505920194⟩,
    ⟨732632268696884915, 10172148020312447402, 0, .dead 735024814700161746⟩,
    ⟨1537579941138443605, 10856378426632940462, 0, .dead 1921606896592276138⟩,
    ⟨3268112129371499187, 12873164967835425482, 0, .dead 3074606878842835794⟩,
    ⟨1537040730406169259, 10856725514793867946, 27, .live 32 1480 39 1481⟩,
    ⟨1538765645182331309, 11143784175551026514, 1, .live 28 1482 0 1483⟩,
    ⟨1608606012201002581, 10759832500393629014, 0, .dead 1901454979865748890⟩,
    ⟨785092697842734419, 10166641297819227506, 2, .live 15 1484 0 1485⟩,
    ⟨1930454163065056501, 1669257848675463821, 0, .dead 16912047210804980566⟩],
   [⟨768614347817266515, 10184233785178649586, 0, .dead 768651856031034018⟩,
    ⟨1536480592585380525, 1942162553168374611, 1, .live 63 1486 11 1487⟩,
    ⟨1561879070658876757, 1617518779988890965, 0, .dead 16525018383701599846⟩,
    ⟨768615430039079597, 816651652060875435, 2, .live 47 1488 33 1489⟩,
    ⟨1681340910197224117, 11013187667596847790, 0, .dead 1541741090227540778⟩,
    ⟨1537323094817483101, 1933867962617648595, 1, .live 63 1490 24 1491⟩,
    ⟨1633308235649430861, 11084883912471956394, 0, .dead 1537216395062105418⟩,
    ⟨240472724308579629, 195155319546795699, 0, .dead 18256017483361576234⟩,
    ⟨1492194873450341837, 10723023067427464746, 4, .live 50 1492 5 1493⟩,
    ⟨768785528409888101, 9992578631789614422, 39, .live 55 1494 17 1495⟩,
    ⟨3050443676658789037, 13721032526180736338, 0, .dead 3146516041456790186⟩,
    ⟨1921722757652763949, 1537041297355003699, 0, .dead 16909516097669405226⟩,
    ⟨1519170121775797619, 10851198089720851082, 51, .live 15 1496 0 1497⟩,
    ⟨1537212318111852893, 11147892642318751186, 9, .live 23 1498 17 1499⟩],
   [⟨1519202454413290123, 10850660888188070730, 0, .dead 1938363248175271282⟩,
    ⟨3221577103902987947, 12306847571452930410, 1, .live 34 1500 19 1501⟩,
    ⟨1939597698909491891, 10851191497776001994, 0, .dead 1489188819349167442⟩,
    ⟨1525079069327969509, 10893412374223768214, 3, .live 49 1502 0 1503⟩,
    ⟨1526661287430990437, 10750138928803229014, 0, .dead 1861477945432066650⟩,
    ⟨241607670201167533, 190948433326336339, 0, .dead 18254308258718763690⟩,
    ⟨1534220775667881141, 10757787236969657518, 0, .dead 1841227513832580906⟩,
    ⟨3073044108016966317, 4563948910095803819, 0, .dead 15373805245191334602⟩,
    ⟨1534941688623369387, 10856681900476812010, 0, .dead 1924491327980532914⟩,
    ⟨3074457341904792267, 13450938536365284010, 0, .dead 3228330338792156338⟩,
    ⟨1861485499048569765, 10748591112447109734, 1, .live 28 1504 58 1505⟩,
    ⟨1537529080007241075, 10760600938723226442, 26, .live 24 1506 0 1507⟩,
    ⟨2984397172887958701, 4150821986535582899, 0, .dead 15083446498079987498⟩,
    ⟨1537052579485493589, 1538765645182331309, 0, .dead 16603458825912365398⟩],
   [⟨1539414501782289069, 11156284159606490482, 0, .dead 1543070452701637290⟩,
    ⟨767253807310923357, 785092697842734419, 1, .live 63 1508 10 1509⟩,
    ⟨769739867514644821, 9991612333147466070, 0, .dead 921737825940091290⟩,
    ⟨1538739264348139349, 10765761084235540650, 0, .dead 1849522410690529962⟩,
    ⟨460781866952735285, 9608013456600245806, 1, .live 54 1510 16 1511⟩,
    ⟨1669681437954364765, 11005132116082382674, 1, .live 12 1512 0 1513⟩,
    ⟨770864761805690037, 9992033584263517358, 0, .dead 924177648118490922⟩,
    ⟨3075229941167200941, 3867353657717904811, 0, .dead 15363275131125590730⟩,
    ⟨1525485889698043221, 10895424474863328938, 3, .live 29 1514 43 1515⟩,
    ⟨1536665817345119907, 10856747802991835554, 2, .live 58 1516 0 1517⟩,
    ⟨3276820341323158899, 12863782070005312138, 38, .live 31 1518 0 1519⟩,
    ⟨804634335327689109, 10140649139282253142, 4, .live 46 1520 0 1521⟩,
    ⟨1520707401784324749, 10851039480966122122, 0, .dead 1939711490346013450⟩,
    ⟨1938190281322637997, 1519170121775797619, 50, .live 63 1522 21 1523⟩],
   [⟨3086469140965577533, 4231893487983438499, 0, .dead 15228177389045067050⟩,
    ⟨816465048127548083, 10154186501059652266, 8, .live 30 1524 0 1525⟩,
    ⟨3074457485249440469, 13451507359806741818, 0, .dead 3227581977068153514⟩,
    ⟨3050531972593591637, 13435774095779784106, 0, .dead 3195679226276693674⟩,
    ⟨1636437877926309205, 11081716374818171738, 0, .dead 1537219955467799146⟩,
    ⟨1888638384366515365, 1525079069327969509, 2, .live 63 1526 7 1527⟩,
    ⟨3055256028667270445, 3338656862858728755, 0, .dead 14674325371069294122⟩,
    ⟨1466672321776739125, 10693609628535968430, 0, .dead 1753401463513177386⟩,
    ⟨768613785176270245, 10184233244549273190, 2, .live 26 1528 0 1529⟩,
    ⟨1844887007106815405, 1537529080007241075, 25, .live 63 1530 53 1531⟩,
    ⟨458431076643450165, 9606998940510237486, 0, .dead 402145017517648426⟩,
    ⟨1917102793401194445, 10904647590584349738, 0, .dead 1543233453965026634⟩,
    ⟨774221931605568053, 10178585140149266990, 0, .dead 768684705721404458⟩,
    ⟨384307176095942053, 480383951923644005, 0, .dead 18062436906178053446⟩],
   [⟨3051986553181482669, 13719862588543979890, 0, .dead 3146702675875900074⟩,
    ⟨1525975159774012821, 1669681437954364765, 0, .dead 16558235740667225750⟩,
    ⟨3257137537658563923, 12874193377618654122, 2, .live 60 1532 12 1533⟩,
    ⟨1489188243821507763, 10712560109015968938, 0, .dead 1787031101496961234⟩,
    ⟨834655402995378859, 10112073568705928538, 0, .dead 763794078161327442⟩,
    ⟨1922286429424407869, 1536665817345119907, 1, .live 63 1534 23 1535⟩,
    ⟨1536478067502566037, 11145189416933051742, 0, .dead 1536515622330266986⟩,
    ⟨3074105687297141421, 3276820341323158899, 37, .live 12 1536 22 1537⟩,
    ⟨407220946828326051, 9684220011910696146, 3, .live 36 1538 0 1539⟩,
    ⟨780069192470882661, 804634335327689109, 0, .dead 17486726060930412198⟩,
    ⟨769178042282759509, 10192467177516094806, 0, .dead 768793190295312794⟩,
    ⟨2978336389851862229, 13355190728060525754, 49, .live 53 1540 23 1541⟩,
    ⟨3077351853241216215, 12342830203370023592, 0, .dead 3651103007718126762⟩,
    ⟨768792425789141805, 816465048127548083, 7, .live 63 1542 26 1543⟩],
   [⟨786624382669368227, 10167691229038033490, 1, .live 18 1544 0 1545⟩,
    ⟨1538342847446801653, 1938040240689795725, 0, .dead 16909198741562747734⟩,
    ⟨2987409835774268623, 12199012887673088680, 1, .live 20 1546 4 1547⟩,
    ⟨768651217154188613, 768613785176270245, 0, .dead 17524433954784590150⟩,
    ⟨813509226393152341, 10145815540408183510, 24, .live 18 1548 0 1549⟩,
    ⟨3079667702517519701, 13088361340872600250, 0, .dead 3086608047174625962⟩,
    ⟨3265907242277098837, 3662335609924201173, 0, .dead 15376039654477616486⟩,
    ⟨3074457379978007213, 4239388957472010963, 1, .live 63 1550 51 1551⟩,
    ⟨768651908820578965, 10184515251566979742, 0, .dead 768790991281138922⟩,
    ⟨2977674083349910835, 12201151523862697642, 0, .dead 3575115613081279186⟩,
    ⟨1528244637744669525, 10857436899177058986, 36, .live 51 1552 0 1553⟩,
    ⟨3050737214770293675, 13075452384158329434, 13, .live 19 1554 39 1555⟩,
    ⟨813614620041980115, 10146410057024918706, 2, .live 53 1556 0 1557⟩,
    ⟨379803695175128925, 407220946828326051, 0, .dead 17961857602068765354⟩],
   [⟨1538598601572918605, 11143359743929964458, 2, .live 26 1558 0 1559⟩,
    ⟨1537252270789833445, 10760610970697247382, 48, .live 40 1560 0 1561⟩,
    ⟨480378411162408597, 9607768249749346710, 6, .live 46 1562 0 1563⟩,
    ⟨767634262131911379, 10183959050634046770, 0, .dead 767066086503664290⟩,
    ⟨1538433144666707277, 11156914553496546218, 0, .dead 1542882315958834506⟩,
    ⟨769194873949334877, 786624382669368227, 0, .dead 17531153431320185514⟩,
    ⟨1534226273225467221, 10857823925697681238, 0, .dead 1924397503308146074⟩,
    ⟨1921606255568571219, 10905069224969194738, 0, .dead 1537041572562569890⟩,
    ⟨2977674518743209431, 12201151524110609704, 23, .live 11 1564 4 1565⟩,
    ⟨759478496982682981, 813509226393152341, 0, .dead 17477391165879924134⟩,
    ⟨1609286272288468565, 10760600726843779414, 0, .dead 1902320500590949786⟩,
    ⟨1922644148730881365, 10766230209202312534, 0, .dead 1534202816805624218⟩,
    ⟨1537743209849316965, 1920971794374022485, 35, .live 63 1566 55 1567⟩,
    ⟨1933827258019175765, 1528244637744669525, 0, .dead 16908108095410055782⟩],
   [⟨3074460351020313901, 3074458353638396595, 0, .dead 14757392891866600746⟩,
    ⟨2997522225699837269, 13354815106688658090, 12, .live 39 1568 31 1569⟩,
    ⟨1467802592974886485, 1900916315514041685, 0, .dead 16981584724494015078⟩,
    ⟨759573602089391965, 813614620041980115, 1, .live 63 1570 22 1571⟩,
    ⟨1489190184458823861, 1939550147341281485, 1, .live 63 1572 52 1573⟩,
    ⟨1537366547701783221, 1538598601572918605, 0, .dead 16603261833009517910⟩,
    ⟨1932988610677879475, 10895022328352787370, 47, .live 11 1574 0 1575⟩,
    ⟨1844693870875847845, 1537252270789833445, 0, .dead 16819059449562540870⟩,
    ⟨380200858888614725, 9630175579444062918, 5, .live 10 1576 0 1577⟩,
    ⟨384277755688905445, 480378411162408597, 2, .live 63 1578 24 1579⟩,
    ⟨1519571604126127731, 10851870061940881738, 3, .live 16 1580 0 1581⟩,
    ⟨1861625791828890963, 10749304152472247666, 22, .live 19 1582 0 1583⟩,
    ⟨768594521684628179, 9992243641779434290, 34, .live 26 1584 0 1585⟩,
    ⟨3239589409356426541, 3641911903622097715, 0, .dead 15324248309149026858⟩]],
  [[⟨1537228756013452517, 10856677407795661462, 0, .dead 1921535832390536026⟩,
    ⟨1939550239195876723, 10851048001813392202, 11, .live 50 1586 0 1587⟩,
    ⟨484565655213484725, 9603158837899471790, 0, .dead 384641438259137834⟩,
    ⟨958513188574110525, 768799789545595555, 0, .dead 17675048172632358186⟩,
    ⟨745796043818051499, 9967967129084187738, 0, .dead 894361950810187090⟩,
    ⟨765247778428463787, 10038887141231213226, 0, .dead 966773409882886962⟩,
    ⟨1537184520633489237, 11157442894453119190, 0, .dead 1541873559676840602⟩,
    ⟨1539480494181494061, 1932988610677879475, 46, .live 63 1588 30 1589⟩,
    ⟨1537078469202406373, 1944053954040894485, 4, .live 63 1590 31 1591⟩,
    ⟨484887706563433093, 380200858888614725, 0, .dead 18062578333210419846⟩,
    ⟨192130265627667027, 9415510914699228530, 0, .dead 230552561623848354⟩,
    ⟨1525966744650951381, 10750914654584001850, 1, .live 7 1592 0 1593⟩,
    ⟨1468924628210738453, 11120138125747361046, 0, .dead 1467273161767822874⟩,
    ⟨1939621650502079917, 1519571604126127731, 2, .live 63 1594 20 1595⟩],
   [⟨1561243475500288693, 10834206413209259694, 0, .dead 1922092926728047402⟩,
    ⟨1632938915179173469, 1861625791828890963, 21, .live 63 1596 25 1597⟩,
    ⟨1493306710361426851, 10720057274797828706, 4, .live 58 1598 5 1599⟩,
    ⟨922419040074161501, 768594521684628179, 33, .live 63 1600 35 1601⟩,
    ⟨2975662551661254101, 3876591760011058477, 3, .live 63 1602 9 1603⟩,
    ⟨1489340396357727661, 1939550239195876723, 10, .live 63 1604 32 1605⟩,
    ⟨771581553939344021, 9993112283945522838, 38, .live 56 1606 0 1607⟩,
    ⟨1520469230009804117, 10850626479504971094, 45, .live 8 1608 0 1609⟩,
    ⟨768526006828619091, 9991911271455978994, 2, .live 59 1610 0 1611⟩,
    ⟨3050250507463796139, 12275394156409022044, 3, .live 6 1612 50 1613⟩,
    ⟨1537599577594877299, 10856302578226260618, 0, .dead 1921529839528334674⟩,
    ⟨1861484948286166357, 1525966744650951381, 0, .dead 16813735305123550566⟩,
    ⟨768522023246548309, 10193182862105815766, 1, .live 50 1614 0 1615⟩,
    ⟨2978368531954838197, 13390694096047287982, 1, .live 4 1616 17 1617⟩],
   [⟨768790321279110453, 10039841494444362542, 20, .live 49 1618 0 1619⟩,
    ⟨1920109914036196053, 10760882010238833338, 16, .live 21 1620 0 1621⟩,
    ⟨836923830782209333, 10111396082659308334, 2, .live 30 1622 0 1623⟩,
    ⟨1527193413023586211, 10892326584146556002, 3, .live 58 1624 27 1625⟩,
    ⟨406860442415483573, 9684581556891856558, 32, .live 43 1626 0 1627⟩,
    ⟨768801274772105557, 10190215390750620118, 7, .live 34 1628 0 1629⟩,
    ⟨1493688017738970283, 10711203312685402858, 2, .live 32 1630 0 1631⟩,
    ⟨1543227953187214253, 10906212406378867282, 0, .dead 1896924441715495594⟩,
    ⟨745743114966575957, 9968042235033639638, 9, .live 41 1632 0 1633⟩,
    ⟨1545483808626519341, 1912540746752930611, 0, .dead 16910126723638110762⟩,
    ⟨1941942960097151915, 10739595502096338026, 1, .live 49 1634 0 1635⟩,
    ⟨924692205287003365, 771581553939344021, 37, .live 63 1636 15 1637⟩,
    ⟨1635556898253675237, 1858497334609270037, 44, .live 63 1638 49 1639⟩,
    ⟨1939166144890250853, 1520469230009804117, 1, .live 63 1640 17 1641⟩],
   [⟨1700563355903366453, 10976770731478440618, 0, .dead 1542881534808855850⟩,
    ⟨922204832220928349, 768526006828619091, 1, .live 63 1642 29 1643⟩,
    ⟨1933545256766057139, 10748591740587436746, 0, .dead 1537229222564246354⟩,
    ⟨1537080227286308181, 10857238974199747926, 2, .live 27 1644 13 1645⟩,
    ⟨3056771339950314797, 3842743288915646131, 0, .dead 15396305925747139882⟩,
    ⟨768526375475000677, 768522023246548309, 0, .dead 17524514219006405030⟩,
    ⟨1614358331188359853, 10760408363858307922, 0, .dead 1899018937823449770⟩,
    ⟨1492051754704592179, 10722132543020880554, 0, .dead 1776857887642774226⟩,
    ⟨1465329408786876973, 1903357254136147251, 0, .dead 16981568299129850410⟩,
    ⟨960756737578202581, 768790321279110453, 19, .live 63 1646 17 1647⟩,
    ⟨2979787783496619181, 4135846704893351091, 0, .dead 15107981553519191850⟩,
    ⟨1538707927594328917, 1920109914036196053, 15, .live 63 1648 51 1649⟩,
    ⟨768579014907046483, 10193136126830007922, 1, .live 25 1650 0 1651⟩,
    ⟨762611042287474133, 836923830782209333, 0, .dead 17503685608967067302⟩],
   [⟨835212493605590677, 10111925562388404574, 2, .live 49 1652 0 1653⟩,
    ⟨961328124154443091, 9994809998274301298, 0, .dead 767121193809389986⟩,
    ⟨3051566798439011755, 12273901271427798394, 0, .dead 3717346186698791250⟩,
    ⟨379803568394908885, 406860442415483573, 31, .live 63 1654 10 1655⟩,
    ⟨1530302945700434645, 10854419832828154558, 6, .live 3 1656 51 1657⟩,
    ⟨770866823681855845, 768801274772105557, 0, .dead 17522755505061056934⟩,
    ⟨1519213576666654037, 10851058999075972438, 1, .live 8 1658 50 1659⟩,
    ⟨1789436117081828173, 1493688017738970283, 1, .live 63 1660 5 1661⟩,
    ⟨767078578551348563, 10184514613221184234, 8, .live 49 1662 0 1663⟩,
    ⟨894335410794835301, 745743114966575957, 0, .dead 17605044084063024550⟩,
    ⟨1541873031399131821, 10904962811120233810, 0, .dead 1899013448831552170⟩,
    ⟨1536525003710362957, 1941942960097151915, 0, .dead 16907263514820629834⟩,
    ⟨408959687641541203, 9685718139498277490, 1, .live 46 1664 0 1665⟩,
    ⟨1537049823934216787, 10760413813442512490, 36, .live 54 1666 0 1667⟩],
   [⟨768309221930612051, 10041150485981613426, 10, .live 45 1668 0 1669⟩,
    ⟨3077037551527482541, 3875960342541153459, 43, .live 63 1670 53 1671⟩,
    ⟨768068987209425619, 10192955109299901234, 0, .dead 768097706262700706⟩,
    ⟨1534981512086410589, 11145095484757652946, 0, .dead 1534154577135098218⟩,
    ⟨406953630241573685, 9684474452965239982, 0, .dead 379793489716884778⟩,
    ⟨1538345628064976245, 1537323051700030093, 0, .dead 16602883059132069206⟩,
    ⟨1844598761144891987, 10760624165878408818, 1, .live 59 1672 0 1673⟩,
    ⟨1635819979268727637, 11081763659522417322, 0, .dead 1536455990465315498⟩,
    ⟨384276465097157459, 9703750405643877098, 18, .live 29 1674 0 1675⟩,
    ⟨1899720098616437419, 10832060708769372842, 0, .dead 1471033766438589234⟩,
    ⟨768579153016204979, 9992726000651940266, 14, .live 47 1676 0 1677⟩,
    ⟨1499511034519595821, 1920973071631084211, 10, .live 63 1678 10 1679⟩,
    ⟨1537228681140415205, 1547748797123482901, 0, .dead 16597270522835413670⟩,
    ⟨768582221502436445, 768579014907046483, 0, .dead 17524362303134585962⟩],
   [⟨3086631277052603607, 12477811206245905064, 0, .dead 3843071639073281194⟩,
    ⟨764069689756510869, 835212493605590677, 1, .live 63 1680 17 1681⟩,
    ⟨242300660086385235, 9413273821052230250, 30, .live 54 1682 0 1683⟩,
    ⟨1830338133240932325, 1537228488486114325, 0, .dead 16835956606841281190⟩,
    ⟨2979503521420600663, 12242423565603477160, 2, .live 36 1684 4 1685⟩,
    ⟨1921021252434482867, 10856113706335381930, 5, .live 12 1686 0 1687⟩,
    ⟨1920553634210880229, 1537050078762849557, 0, .dead 16907967288570374822⟩,
    ⟨1843216436861506739, 10760318135132986538, 0, .dead 1628145163437271250⟩,
    ⟨840671929016412837, 10118090095395689894, 0, .dead 771018603195159866⟩,
    ⟨1537228764078233277, 1921723525489846691, 0, .dead 16909440267946710314⟩,
    ⟨3073120386724244181, 13449460746569013946, 7, .live 36 1688 10 1689⟩,
    ⟨767066200408943277, 767078578551348563, 5, .live 63 1690 26 1691⟩,
    ⟨930202974006455653, 762446903222391637, 0, .dead 17629528439250965926⟩,
    ⟨381492418252098653, 408959687641541203, 0, .dead 17963357712815928426⟩],
   [⟨1493393850027911893, 10720068138360466238, 1, .live 38 1692 5 1693⟩,
    ⟨1844455689311005613, 1537049823934216787, 35, .live 63 1694 13 1695⟩,
    ⟨1527949896294439253, 10856596870279812442, 9, .live 35 1696 14 1697⟩,
    ⟨959660565730907741, 768309221930612051, 9, .live 63 1698 12 1699⟩,
    ⟨1537604525397201813, 10761890812618517078, 1, .live 52 1700 0 1701⟩,
    ⟨1926039073595239083, 10783119967666924202, 42, .live 22 1702 0 1703⟩,
    ⟨1678520336589101405, 11010398005050824146, 0, .dead 1546271052132346218⟩,
    ⟨1627581450277409885, 1844598761144891987, 0, .dead 16927455774216246378⟩,
    ⟨1525283943724964565, 1636237586251556653, 17, .live 63 1704 3 1705⟩,
    ⟨384258798302843565, 384276465097157459, 1, .live 63 1706 44 1707⟩,
    ⟨1542898052792472229, 10905894573936308902, 0, .dead 1896392117499306810⟩,
    ⟨921704462894355757, 768579153016204979, 13, .live 63 1708 16 1709⟩,
    ⟨746096372660872853, 9973127554114573718, 9, .live 44 1710 0 1711⟩,
    ⟨3074386908425181101, 4419541230173336659, 0, .dead 15372380461447076522⟩],
   [⟨471396701132565107, 9605406881733031242, 0, .dead 393313680532712018⟩,
    ⟨921728085138859477, 768799596236903733, 0, .dead 17632334391089997478⟩,
    ⟨1495007245770842795, 10718803734880146090, 29, .live 51 1712 23 1713⟩,
    ⟨192338448549761965, 242300660086385235, 0, .dead 18254605192975962794⟩,
    ⟨1492286511189994163, 10722601713439943338, 1, .live 30 1714 5 1715⟩,
    ⟨1542998873692853587, 10778568195310507378, 0, .dead 1825834391877425570⟩,
    ⟨768895794201570995, 10190074571372835242, 4, .live 47 1716 0 1717⟩,
    ⟨1499510957214618925, 1921021252434482867, 0, .dead 16954533873686308138⟩,
    ⟨3074492540878760619, 12347371898946890586, 0, .dead 3651492775328009554⟩,
    ⟨1537228535369651379, 10928783475002266794, 6, .live 53 1718 0 1719⟩,
    ⟨460235076546123093, 9606905137059247446, 0, .dead 406140263294785946⟩,
    ⟨1669244834974328661, 10712468855309636778, 4, .live 3 1720 14 1721⟩,
    ⟨3075020360717282645, 3074469004369621717, 0, .dead 14756935510778008934⟩,
    ⟨1525921295586929315, 10895115053474077346, 0, .dead 1885370338046815426⟩],
   [⟨813935907771754837, 10145599881510278614, 9, .live 18 1722 0 1723⟩,
    ⟨1470052359574568237, 1897610467635209011, 34, .live 63 1724 11 1725⟩,
    ⟨1636129751579841333, 11082455608801292974, 2, .live 36 1726 0 1727⟩,
    ⟨1542015899276756661, 1699392864231179597, 8, .live 49 1728 25 1729⟩,
    ⟨384867455634418997, 9703202319720229678, 8, .live 19 1730 0 1731⟩,
    ⟨1559040047172902741, 1613189533663613141, 2, .live 63 1732 10 1733⟩,
    ⟨3003450886877451605, 4130176250028578133, 0, .dead 15084144277802542694⟩,
    ⟨1843464514229153125, 1537604525397201813, 0, .dead 16817929929255201446⟩,
    ⟨1534191097846871381, 10758337181728026282, 41, .live 48 1734 9 1735⟩,
    ⟨1525220174038650061, 1926039073595239083, 2, .live 63 1736 20 1737⟩,
    ⟨966774899704769195, 9986014008717258090, 16, .live 22 1738 0 1739⟩,
    ⟨2978345678433244495, 12202271549799716520, 10, .live 51 1740 15 1741⟩,
    ⟨230553477991344469, 9415501436006197590, 0, .dead 203476939491160474⟩,
    ⟨780635223789054547, 10172171773246010730, 0, .dead 768590966417959506⟩],
   [⟨407147684023282325, 9684224268301953686, 12, .live 56 1742 0 1743⟩,
    ⟨769364942071919795, 10183582919426903242, 1, .live 17 1744 0 1745⟩,
    ⟨743568080034933939, 9973591522251844298, 8, .live 50 1746 0 1747⟩,
    ⟨888672770728090341, 746096372660872853, 0, .dead 17612121105738585254⟩,
    ⟨1844007079328327085, 1538161768748705395, 28, .live 63 1748 50 1749⟩,
    ⟨1532812866897073485, 10783419819371421610, 0, .dead 1820938408240584010⟩,
    ⟨3078618490577704277, 4225936300004174507, 0, .dead 15215783900873337514⟩,
    ⟨1537228764311086499, 10859680210660709986, 0, .dead 1920335174177236290⟩,
    ⟨1542899203524700837, 10905894576352089430, 0, .dead 1896390765913658714⟩,
    ⟨770875688226247981, 768895794201570995, 3, .live 63 1750 8 1751⟩,
    ⟨1899580801328305843, 10836411303324199338, 5, .live 34 1752 0 1753⟩,
    ⟨1921518432345024301, 1537228535369651379, 0, .dead 16909491963193304362⟩,
    ⟨2998470829309351255, 13353958679794629288, 3, .live 4 1754 38 1755⟩,
    ⟨1897518119729317555, 10832658981845288394, 2, .live 49 1756 0 1757⟩],
   [⟨2984429929190118869, 13372650394226011438, 8, .live 4 1758 19 1759⟩,
    ⟨759619208701192549, 813935907771754837, 4, .live 63 1760 33 1761⟩,
    ⟨733354097510094101, 9958398216642059926, 13, .live 56 1762 6 1763⟩,
    ⟨3000900613311475549, 3847948394058836131, 33, .live 63 1764 35 1765⟩,
    ⟨1537366495444260179, 10796592106476090738, 0, .dead 1830329152596433314⟩,
    ⟨1537788691335520981, 1636129751579841333, 1, .live 63 1766 19 1767⟩,
    ⟨769048233869093043, 10190004165469844682, 0, .dead 771288211412014930⟩,
    ⟨1681897602402661557, 10715412122141641902, 7, .live 17 1768 53 1769⟩,
    ⟨1546254842867471701, 10901901423191534266, 7, .live 3 1770 36 1771⟩,
    ⟨384315947079251413, 384867455634418997, 6, .live 63 1772 48 1773⟩,
    ⟨963399421195406003, 10002892060441227178, 1, .live 39 1774 0 1775⟩,
    ⟨759601278730528661, 10037017966030967894, 1, .live 18 1776 0 1777⟩,
    ⟨3074523087752180907, 13066373303783705786, 0, .dead 3074451848101931218⟩,
    ⟨1520411923050048051, 10742591001796979242, 40, .live 7 1778 54 1779⟩],
   [⟨762910070113215909, 9985982123874100838, 1, .live 8 1780 0 1781⟩,
    ⟨3074386979570232627, 13451510280820445866, 0, .dead 3227485908494887634⟩,
    ⟨2986646533127886165, 2993392552327207595, 0, .dead 14892509872370903722⟩,
    ⟨768615090348045645, 966774899704769195, 15, .live 63 1782 18 1783⟩,
    ⟨3050752442026863275, 12283931551240727210, 9, .live 6 1784 15 1785⟩,
    ⟨1492192676401551565, 11155040977027568810, 0, .dead 1489190276962785098⟩,
    ⟨1944071062571029683, 10738171932291978410, 11, .live 22 1786 0 1787⟩,
    ⟨379897971974294757, 407147684023282325, 1, .live 63 1788 10 1789⟩,
    ⟨3077459733983390379, 12298580354262242650, 0, .dead 3686646350487049554⟩,
    ⟨768543944753981613, 769364942071919795, 0, .dead 17525101152061183786⟩,
    ⟨3263929656093758167, 12883718017794093876, 7, .live 32 1790 51 1791⟩,
    ⟨887584243856323757, 743568080034933939, 1, .live 63 1792 11 1793⟩,
    ⟨813626881888312661, 10145375576518939350, 27, .live 45 1794 0 1795⟩,
    ⟨1537879953059293877, 10859417150757321390, 0, .dead 1920017048948888362⟩],
   [⟨462016253151980181, 9608809880967899798, 0, .dead 409354048472658714⟩,
    ⟨3255351344410318323, 12876735448823966986, 2, .live 53 1796 30 1797⟩,
    ⟨1534226964614532307, 10758354918846933682, 4, .live 25 1798 9 1799⟩,
    ⟨1465020952037119277, 1899580801328305843, 2, .live 63 1800 26 1801⟩,
    ⟨1636307853426469549, 11082045121530516850, 2, .live 27 1802 0 1803⟩,
    ⟨1537228631198837429, 10859680404276598090, 0, .dead 1920335048067426986⟩,
    ⟨767255926474562867, 10188889114629788330, 0, .dead 773111899437165266⟩,
    ⟨1469973747642825389, 1897518119729317555, 1, .live 63 1804 47 1805⟩,
    ⟨1537366478177004205, 10857390719622798674, 0, .dead 1921169336688028330⟩,
    ⟨1633308396711671125, 11072895037454502742, 7, .live 14 1806 0 1807⟩,
    ⟨484535684214200531, 9603181641205372082, 3, .live 53 1808 0 1809⟩,
    ⟨1559825142410532211, 10837159106227563338, 0, .dead 1925688318395525714⟩,
    ⟨1942130770264238741, 1516074139239885461, 1, .live 63 1810 56 1811⟩,
    ⟨762987139689003331, 10041174093226919234, 12, .live 57 1812 0 1813⟩]],
  [[⟨1486938383062836565, 10723822343510513582, 4, .live 24 1814 5 1815⟩,
    ⟨3050531989965067955, 13075492235580717482, 32, .live 22 1816 0 1817⟩,
    ⟨960021718524842323, 9992266382522536298, 0, .dead 769329751706410578⟩,
    ⟨1537322498877500117, 10760917367961201338, 0, .dead 1844974647356607658⟩,
    ⟨1633862625258752693, 11090861292513799854, 0, .dead 1534384579640904490⟩,
    ⟨1919470974994327957, 10854496341026568534, 6, .live 32 1818 10 1819⟩,
    ⟨3265909270039057751, 12370038742939773608, 0, .dead 3842315034770975402⟩,
    ⟨1537228656971764133, 1548487654731311461, 6, .live 63 1820 27 1821⟩,
    ⟨230469357452749651, 9415530010394401514, 5, .live 40 1822 0 1823⟩,
    ⟨2979687070092382933, 3879012518245520173, 0, .dead 15462732644786478422⟩,
    ⟨1920056791892929203, 10783123317810746794, 0, .dead 1529445598643268306⟩,
    ⟨762597808494261549, 963399421195406003, 0, .dead 17684145681151644970⟩,
    ⟨1537164162754136627, 10762079914805176874, 0, .dead 1843402500353995730⟩,
    ⟨969182849743037797, 759601278730528661, 0, .dead 17677426047738100390⟩],
   [⟨813615151241095539, 10145285413310634378, 39, .live 52 1824 0 1825⟩,
    ⟨812471312884323123, 10143591138106960554, 1, .live 46 1826 0 1827⟩,
    ⟨1899017885967891187, 10837537211887756554, 0, .dead 1465021003350070610⟩,
    ⟨929330683876001093, 762910070113215909, 0, .dead 17628572549039569222⟩,
    ⟨385509298411236005, 9607679582028798630, 0, .dead 462017852955775802⟩,
    ⟨3075770205454456115, 12495471142354823850, 14, .live 2 1828 21 1829⟩,
    ⟨1543412278279064755, 10780715552623733450, 8, .live 17 1830 0 1831⟩,
    ⟨2982908690629564885, 4149884904195593515, 0, .dead 15085460773233039018⟩,
    ⟨1525970021086046901, 10751124086983147182, 10, .live 31 1832 26 1833⟩,
    ⟨1537182862508910381, 1944071062571029683, 8, .live 63 1834 44 1835⟩,
    ⟨242445162340768339, 9413321022841923186, 0, .dead 192136267463830434⟩,
    ⟨1534397516264335333, 1633897753777247253, 0, .dead 16522165168182221478⟩,
    ⟨3074653815320169131, 12345724300149116602, 6, .live 25 1836 49 1837⟩,
    ⟨1524842675753626277, 10860828930317048486, 2, .live 22 1838 58 1839⟩],
   [⟨418646844868586389, 9667164158782937686, 0, .dead 381305021856567962⟩,
    ⟨769722273258450851, 9991612194214996066, 0, .dead 921712263696135490⟩,
    ⟨3266058257754709333, 3146504763402277717, 26, .live 63 1840 44 1841⟩,
    ⟨760288535500985701, 813626881888312661, 0, .dead 17477033801154914726⟩,
    ⟨3051933449396639061, 13719553991994168666, 1, .live 6 1842 36 1843⟩,
    ⟨2978380922756621613, 3867102777642276147, 0, .dead 15468359121603241514⟩,
    ⟨1543232091935533733, 10906972389013886294, 0, .dead 1897512227503297882⟩,
    ⟨1538800149824191027, 10760954786839373354, 3, .live 40 1844 54 1845⟩,
    ⟨735311984267178645, 9955882512873335446, 0, .dead 876983303005721370⟩,
    ⟨3122496935683841325, 3236598657626231603, 1, .live 55 1846 2 1847⟩,
    ⟨1825740523971105587, 10796629507007949482, 0, .dead 1628726804952470226⟩,
    ⟨1537303746687882581, 1636307853426469549, 1, .live 63 1848 40 1849⟩,
    ⟨733292155964151189, 9958358910676188502, 0, .dead 876559992736274074⟩,
    ⟨3056525582950684461, 4419872036808747187, 0, .dead 15396493610573452586⟩],
   [⟨3069956533067889331, 12345864845169870250, 1, .live 28 1850 4 1851⟩,
    ⟨1527658798308764261, 1633308396711671125, 6, .live 63 1852 33 1853⟩,
    ⟨1467985692156666541, 1900755632439907027, 2, .live 63 1854 23 1855⟩,
    ⟨384586477803837277, 484535684214200531, 0, .dead 18062340146370123114⟩,
    ⟨768238272015263347, 10194437421986895178, 0, .dead 769741003662056018⟩,
    ⟨1867495583486007091, 10744167959972607146, 0, .dead 1633868346828348114⟩,
    ⟨424792565826803027, 9661678438111163762, 3, .live 59 1856 0 1857⟩,
    ⟨966783795297867389, 762987139689003331, 11, .live 63 1858 55 1859⟩,
    ⟨1492263068190072013, 10722325953982538410, 3, .live 17 1860 5 1861⟩,
    ⟨1469965035233389219, 10688540110591666850, 0, .dead 1754832303417773250⟩,
    ⟨3266704754880113067, 12370672762288248170, 0, .dead 3843446982741153458⟩,
    ⟨3051561802653848877, 3050531989965067955, 31, .live 63 1862 6 1863⟩,
    ⟨1525223404213195957, 10751686143279060142, 5, .live 7 1864 24 1865⟩,
    ⟨769319126220248147, 10183406580979356778, 0, .dead 768658316602284114⟩],
   [⟨924589014337071267, 9991986365340657874, 0, .dead 816476123608789154⟩,
    ⟨780069921033990963, 10172174212084181674, 5, .live 12 1866 0 1867⟩,
    ⟨1922283863287320405, 10766790607361452246, 4, .live 50 1868 0 1869⟩,
    ⟨203589080559473325, 230469357452749651, 3, .live 63 1870 28 1871⟩,
    ⟨1526534631591417493, 10894406135120763294, 38, .live 3 1872 28 1873⟩,
    ⟨760389989091946157, 813615151241095539, 1, .live 63 1874 9 1875⟩,
    ⟨1492025590492252851, 10722159018426937002, 0, .dead 1776857610278581458⟩,
    ⟨758200862491520301, 812471312884323123, 0, .dead 17475464830634863146⟩,
    ⟨3086546143822916427, 12303080821817824460, 13, .live 57 1876 39 1877⟩,
    ⟨1519213541207746899, 10850678909799060970, 0, .dead 1938354694841346386⟩,
    ⟨1543492870821236053, 11138626294632557270, 7, .live 24 1878 0 1879⟩,
    ⟨1825494185540891821, 1543412278279064755, 0, .dead 16837365212412073770⟩,
    ⟨1465241722892408157, 1899768465180764883, 9, .live 63 1880 40 1881⟩,
    ⟨1683593453069882709, 11012122058301945174, 2, .live 9 1882 37 1883⟩],
   [⟨768592346436031125, 9991963468109230998, 7, .live 16 1884 0 1885⟩,
    ⟨1562008732910135475, 10840957417424598186, 2, .live 53 1886 0 1887⟩,
    ⟨3075020566069684949, 13090533194025227962, 0, .dead 3083642660118156458⟩,
    ⟨1610711233203622741, 10760882190636395242, 5, .live 14 1888 0 1889⟩,
    ⟨1921534372737534869, 1543232372777241173, 1, .live 63 1890 20 1891⟩,
    ⟨1471347417836513971, 10688349584421984938, 0, .dead 1753383863900089554⟩,
    ⟨1921160564484519219, 10856401165732130474, 25, .live 40 1892 0 1893⟩,
    ⟨2979584886019761837, 3879097729735648723, 1, .live 63 1894 50 1895⟩,
    ⟨1535255420247579317, 10856300024289383754, 0, .dead 1924617394193001130⟩,
    ⟨1524918529439853397, 10859679889928901846, 0, .dead 1933898442666125978⟩,
    ⟨1525544785880115605, 10861049618170025302, 0, .dead 1932786022556718746⟩,
    ⟨812448016628366005, 10143609095359669678, 2, .live 56 1896 0 1897⟩,
    ⟨1520715484913030453, 10850766529535661870, 0, .dead 1939587758209800746⟩,
    ⟨3074435355027855191, 12489987742735365300, 0, .dead 3843095275351942490⟩],
   [⟨960193928192764587, 9992023910198717098, 0, .dead 769400253858394930⟩,
    ⟨3074456498146470741, 3843071407149391061, 0, .dead 15372288175830553958⟩,
    ⟨2982977988961151661, 4131608091192568531, 0, .dead 15106565418680765610⟩,
    ⟨2978377810241213139, 12225816381667126066, 0, .dead 3554855965651456674⟩,
    ⟨966396723786722003, 9987201436009157938, 5, .live 44 1898 0 1899⟩,
    ⟨1899767748991036723, 10836598355655043882, 2, .live 28 1900 0 1901⟩,
    ⟨732594613066051157, 9957364882933109078, 0, .dead 879658425711416730⟩,
    ⟨1491770448327071053, 11153777254503952298, 1, .live 12 1902 27 1903⟩,
    ⟨1717333444893780685, 10966029061447133866, 0, .dead 1537365012341011274⟩,
    ⟨385561984527672925, 424792565826803027, 2, .live 63 1904 24 1905⟩,
    ⟨384376437291526869, 9706763934503709502, 10, .live 22 1906 0 1907⟩,
    ⟨3096975073172731221, 4505487876970687147, 0, .dead 15324388691605793450⟩,
    ⟨3074457391452245677, 3077460266743114091, 2, .live 63 1908 40 1909⟩,
    ⟨1525969673729513123, 10858930034663201186, 1, .live 58 1910 48 1911⟩],
   [⟨1858674540384826005, 10749152938181700246, 30, .live 37 1912 0 1913⟩,
    ⟨1897331788966442355, 10832514632750811978, 8, .live 13 1914 0 1915⟩,
    ⟨1541767462175085939, 10761155002193566346, 3, .live 44 1916 32 1917⟩,
    ⟨1536525275273745717, 11163083535392516782, 4, .live 45 1918 39 1919⟩,
    ⟨2978404731949231957, 3879671803474555053, 4, .live 63 1920 39 1921⟩,
    ⟨769388386687593773, 780069921033990963, 0, .dead 17534108369032129066⟩,
    ⟨3056724610169393837, 4419274461253251795, 3, .live 63 1922 51 1923⟩,
    ⟨1534147106084009317, 1922283863287320405, 0, .dead 16912603564527277478⟩,
    ⟨94934684363073877, 9325166577134512470, 0, .dead 121239757028929946⟩,
    ⟨771693152390469421, 769646228696544435, 2, .live 63 1924 8 1925⟩,
    ⟨3362735894126090071, 12212277052731339944, 1, .live 38 1926 51 1927⟩,
    ⟨768516096123906643, 10184162033425118578, 37, .live 59 1928 0 1929⟩,
    ⟨484886385741440341, 9603567031400748886, 0, .dead 384162119508207002⟩,
    ⟨1538430990922984421, 1938048867175848469, 0, .dead 16909163551469687462⟩],
   [⟨1556366221730600277, 10832752747437806934, 12, .live 44 1930 0 1931⟩,
    ⟨3074474864800347477, 13066531955046002346, 0, .dead 3074503989095246506⟩,
    ⟨1519196636036377237, 10851042653510134678, 0, .dead 1938032775677693210⟩,
    ⟨1537252405009888613, 1543492870821236053, 6, .live 63 1932 7 1933⟩,
    ⟨735409772420049589, 9955992898300979886, 0, .dead 876885317214483242⟩,
    ⟨1921513030103427757, 1537237189733487987, 8, .live 63 1934 45 1935⟩,
    ⟨3072962167108220373, 13449620581140572718, 1, .live 33 1936 10 1937⟩,
    ⟨816502431525743187, 10154115926575442538, 0, .dead 768790885509188690⟩,
    ⟨1921583097235305267, 10856694804659899050, 6, .live 40 1938 0 1939⟩,
    ⟨922364177649672933, 768592346436031125, 0, .dead 17632900226296929446⟩,
    ⟨1899580804281227877, 1613051366175253845, 0, .dead 16981713869579310502⟩,
    ⟨1921512384760698669, 1562008732910135475, 1, .live 63 1940 39 1941⟩,
    ⟨1614176349095377253, 11048819403496179094, 0, .dead 1559745916161403226⟩,
    ⟨1903798220965195093, 1610711233203622741, 4, .live 63 1942 18 1943⟩],
   [⟨767414404056925875, 10184139223223543242, 0, .dead 767201097194882386⟩,
    ⟨1534413999618042675, 10758232633878096554, 0, .dead 1840471024162124498⟩,
    ⟨1525263331405174091, 10859642266076928714, 3, .live 19 1944 36 1945⟩,
    ⟨1499323101239498029, 1921160564484519219, 24, .live 63 1946 23 1947⟩,
    ⟨1492017121212390741, 10713164479864656726, 0, .dead 1789993201725314458⟩,
    ⟨1537797141750782637, 11147716837077898578, 0, .dead 1538729502011386538⟩,
    ⟨3095514849396484821, 13045598145929910970, 0, .dead 3074362421072538794⟩,
    ⟨758193724010605269, 812448016628366005, 1, .live 63 1948 9 1949⟩,
    ⟨768478728896041621, 9992696846390866838, 4, .live 32 1950 0 1951⟩,
    ⟨769740958604416349, 966396723786722003, 0, .dead 17675127303194367338⟩,
    ⟨3114999305077433973, 4370086837480707403, 0, .dead 15360321020068799914⟩,
    ⟨1465245123856353837, 1899767748991036723, 1, .live 63 1952 33 1953⟩,
    ⟨3069742685571296949, 4419467949821448523, 0, .dead 15377913844258613930⟩,
    ⟨767113137926531763, 10184801129245023914, 0, .dead 767113136426276050⟩],
   [⟨239999690906185013, 9416153029118612270, 0, .dead 191607849853037098⟩,
    ⟨1944053817326261939, 10738457993013451210, 1, .live 49 1954 0 1955⟩,
    ⟨1922241873506642341, 1536627606630258021, 0, .dead 16909375352754317638⟩,
    ⟨385457532074511701, 384376437291526869, 9, .live 63 1956 33 1957⟩,
    ⟨1843473447472421541, 10760600732580898646, 1, .live 39 1958 0 1959⟩,
    ⟨1534238514430170453, 10794755755617203542, 1, .live 9 1960 0 1961⟩,
    ⟨834479476374162347, 10111906441461934682, 0, .dead 763594704710487378⟩,
    ⟨1530408951942321997, 10854542811342394538, 0, .dead 1933709629169689930⟩,
    ⟨1898939444666652883, 10837440414310126770, 29, .live 53 1962 0 1963⟩,
    ⟨1636307744651554021, 1858674540384826005, 0, .dead 16909438979207976102⟩,
    ⟨1538730562742279539, 10783505149653312330, 0, .dead 1825318449179241042⟩,
    ⟨1470237445015819693, 1897331788966442355, 7, .live 63 1964 34 1965⟩,
    ⟨2978337742676930221, 4131825430037883219, 2, .live 63 1966 15 1967⟩,
    ⟨1525993140440639909, 10751101056976254294, 0, .dead 1861487848461871450⟩],
   [⟨3072964943269784381, 4226244152883616419, 0, .dead 15220665540669517098⟩,
    ⟨816676051216544851, 10154098230198717546, 3, .live 53 1968 0 1969⟩,
    ⟨1491488972007467691, 10712574402829391786, 3, .live 14 1970 0 1971⟩,
    ⟨1519213818896101029, 10851329382668413286, 0, .dead 1938048306813520570⟩,
    ⟨1525214298514828885, 10751734341939472726, 0, .dead 1861493332084864410⟩,
    ⟨1922664674115103445, 10766228044557560506, 2, .live 43 1972 0 1973⟩,
    ⟨462381289688486549, 9609218613050010518, 1, .live 56 1974 0 1975⟩,
    ⟨3068452637719057907, 13086006274864655626, 0, .dead 3092453052409096530⟩,
    ⟨2978755887904757043, 13102613761623432874, 0, .dead 2982884142320642770⟩,
    ⟨3074175801967090389, 13454914376990807738, 0, .dead 3229456326565729450⟩,
    ⟨1705366116415904429, 10976770421768918354, 7, .live 38 1976 47 1977⟩,
    ⟨768516495819713117, 768516096123906643, 36, .live 63 1978 57 1979⟩,
    ⟨2997618713884798259, 13066439339082076842, 0, .dead 2984010326980864722⟩,
    ⟨1915909272828208741, 1556366221730600277, 11, .live 63 1980 42 1981⟩],
   [⟨924739488563156179, 9991998239359720114, 5, .live 59 1982 0 1983⟩,
    ⟨3074363886056189171, 12300867104170226314, 0, .dead 3686857469426740050⟩,
    ⟨768625331653006677, 10184128551906489686, 7, .live 22 1984 0 1985⟩,
    ⟨3074477869793366877, 3266696691582857939, 1, .live 63 1986 51 1987⟩,
    ⟨1610693643091662485, 10765410338595321246, 0, .dead 1897235168105945834⟩,
    ⟨1536525526365459635, 10766766588193887402, 0, .dead 1850230324918065362⟩,
    ⟨1536522330507134357, 1941952053955110237, 5, .live 63 1988 11 1989⟩,
    ⟨1498760493641936173, 1921583097235305267, 2, .live 63 1990 24 1991⟩,
    ⟨764122464893905557, 10184128229235125142, 0, .dead 762609536889867546⟩,
    ⟨1897540420205456043, 10838922461962742442, 0, .dead 1465170341397738290⟩,
    ⟨732218861837702451, 10175271147337373354, 3, .live 30 1992 0 1993⟩,
    ⟨1628282804136029877, 11066666561893067182, 2, .live 13 1994 0 1995⟩,
    ⟨1542891017405409621, 10905900446851311958, 0, .dead 1896388002319774106⟩,
    ⟨1843846715964511533, 1538353868296761011, 2, .live 63 1996 27 1997⟩],
   [⟨746096525820187413, 9973033587474524822, 23, .live 56 1998 0 1999⟩,
    ⟨3002306302760559957, 3844514332566775637, 0, .dead 15468837000188705382⟩,
    ⟨485646476170139219, 9602468898860078442, 0, .dead 384331380679711314⟩,
    ⟨760098391935333349, 813561145529313813, 0, .dead 17477254821246063270⟩,
    ⟨1841230192995325285, 1534270160643960661, 3, .live 63 2000 40 2001⟩,
    ⟨921595918530290405, 768478728896041621, 0, .dead 17632659708899974310⟩,
    ⟨735411009651844373, 9955994598782952726, 0, .dead 876890945140114970⟩,
    ⟨1668983522711121493, 11000486679779422554, 0, .dead 1527095562196363882⟩,
    ⟨3073096887813090643, 12494733544000269298, 0, .dead 3838572502000716450⟩,
    ⟨1537078521088076461, 1944053817326261939, 0, .dead 16909691992753417002⟩,
    ⟨230997167663897267, 9416100802892031658, 0, .dead 204679231304914130⟩,
    ⟨1519565974639826227, 10851874832240531242, 8, .live 8 2002 55 2003⟩,
    ⟨3074460412368074069, 13451498426674621098, 0, .dead 3227579724401027754⟩,
    ⟨1628501606937569957, 1843473447472421541, 0, .dead 16927176562978761926⟩]],
  [[⟨1608513676677166541, 10766868292446104106, 0, .dead 1896836558406997322⟩,
    ⟨1834327019692402277, 1534238514430170453, 0, .dead 16837651312319047078⟩,
    ⟨1467458196099943085, 1901446259276065451, 28, .live 63 2004 29 2005⟩,
    ⟨1464898401973475165, 1898939444666652883, 0, .dead 16975287001130112362⟩,
    ⟨733335680970478421, 9958490759362685654, 0, .dead 876701460825723546⟩,
    ⟨1519231876572993707, 10850674209682445482, 6, .live 8 2006 40 2007⟩,
    ⟨1671656602277291349, 10712540908193240918, 0, .dead 1932982521563489690⟩,
    ⟨1525966916461193421, 10895002114121438378, 1, .live 19 2008 27 2009⟩,
    ⟨747222236948712085, 9971368342601411222, 0, .dead 888700933529580314⟩,
    ⟨768616846930433965, 816676051216544851, 2, .live 63 2010 4 2011⟩,
    ⟨3002657587772307915, 13066163778904311084, 0, .dead 2978397971092384074⟩,
    ⟨1788871684297894605, 1491488972007467691, 2, .live 63 2012 27 2013⟩,
    ⟨1613792066929472677, 10760973994399804630, 1, .live 11 2014 53 2015⟩,
    ⟨1534225992822633301, 1922664674115103445, 1, .live 63 2016 18 2017⟩],
   [⟨1943957819427041965, 10738387688564108114, 0, .dead 1536944244039406250⟩,
    ⟨408888216835150565, 462381289688486549, 0, .dead 18065300033786715302⟩,
    ⟨3060946615455623997, 4415404801461542051, 2, .live 63 2018 20 2019⟩,
    ⟨768579152032400811, 10184481355744233082, 6, .live 49 2020 0 2021⟩,
    ⟨461109522055456309, 9607630284764632366, 35, .live 55 2022 0 2023⟩,
    ⟨3163329301386712679, 13408716526178187604, 2, .live 37 2024 59 2025⟩,
    ⟨759607173383377619, 10181326673268880178, 10, .live 32 2026 0 2027⟩,
    ⟨2984030215110027053, 3862281339956188339, 1, .live 63 2028 40 2029⟩,
    ⟨1703861721540283557, 10981652402782644902, 0, .dead 1532724885400668986⟩,
    ⟨816657131839581021, 924739488563156179, 4, .live 63 2030 21 2031⟩,
    ⟨3074653796282750293, 3075011682729372333, 6, .live 63 2032 10 2033⟩,
    ⟨768615069365479013, 768625331653006677, 3, .live 63 2034 40 2035⟩,
    ⟨1921512238136110773, 10760610971751459246, 0, .dead 1537252301504066858⟩,
    ⟨1490222357460870477, 11162546978912114346, 0, .dead 1492267741278938442⟩],
   [⟨769744628966269771, 9991633202108342986, 4, .live 36 2036 50 2037⟩,
    ⟨1519236358492344149, 10851240347987388586, 0, .dead 1938147273421965994⟩,
    ⟨746002605617337621, 9972752283675743894, 1, .live 56 2038 0 2039⟩,
    ⟨3050435950739671893, 13432806868092505258, 0, .dead 3194550397946202794⟩,
    ⟨2978399655034201461, 4137494470839654219, 0, .dead 15107987580432065962⟩,
    ⟨732233148861670701, 732218861837702451, 2, .live 63 2040 42 2041⟩,
    ⟨1468924768540777821, 1896766190350934739, 1, .live 63 2042 25 2043⟩,
    ⟨1519785562132007637, 1628282804136029877, 0, .dead 16507218023534998694⟩,
    ⟨813651452233034389, 10145295394837031574, 1, .live 56 2044 0 2045⟩,
    ⟨768626070332855621, 10190149149510120774, 1, .live 41 2046 57 2047⟩,
    ⟨1942083514226005421, 1516123914350471763, 1, .live 63 2048 45 2049⟩,
    ⟨888710348300505829, 746096525820187413, 22, .live 63 2050 30 2051⟩,
    ⟨812137267218524883, 10143987133352438450, 2, .live 36 2052 0 2053⟩,
    ⟨3074368554865978029, 3879117814469827315, 2, .live 63 2054 28 2055⟩],
   [⟨1519170283098198757, 1627263959894930197, 6, .live 63 2056 8 2057⟩,
    ⟨1625084187689522509, 11063808587116156586, 7, .live 51 2058 8 2059⟩,
    ⟨732632273641055845, 9957101134904747350, 3, .live 10 2060 0 2061⟩,
    ⟨768099473220258485, 9991439550771867310, 27, .live 12 2062 0 2063⟩,
    ⟨1847982912215397093, 1541734854785805077, 5, .live 63 2064 10 2065⟩,
    ⟨1614765981829866837, 10761539416643426222, 3, .live 23 2066 12 2067⟩,
    ⟨1939737912674823851, 10852220822922766698, 0, .dead 1489959660062165682⟩,
    ⟨1489184345402987749, 11156919611795532438, 0, .dead 1489184618779355994⟩,
    ⟨480378457292451157, 9607680460319992790, 1, .live 36 2068 0 2069⟩,
    ⟨3074633440351114591, 12297869550886943440, 1, .live 40 2070 17 2071⟩,
    ⟨841808982970096037, 10117807879003723110, 0, .dead 771567670715979450⟩,
    ⟨762615104687903923, 10185635297795414730, 1, .live 23 2072 41 2073⟩,
    ⟨3074609812596250413, 3078963877550303411, 0, .dead 14759094665556088106⟩,
    ⟨1487115131802003813, 10710347898294719894, 0, .dead 1784140868046465370⟩],
   [⟨767189549700519603, 9990485033266092458, 0, .dead 920587382635686610⟩,
    ⟨2979893850751347411, 12224367480739747114, 0, .dead 3554792927901603154⟩,
    ⟨1525144306940553877, 10753845344582587806, 0, .dead 1861575806994262762⟩,
    ⟨3074607429000714931, 12369886976664577962, 1, .live 20 2074 32 2075⟩,
    ⟨767277326954485341, 816863837588641107, 5, .live 63 2076 4 2077⟩,
    ⟨768722821543197357, 768579152032400811, 0, .dead 17524338846893779658⟩,
    ⟨1548443426556451373, 1910426846540354867, 34, .live 63 2078 23 2079⟩,
    ⟨406960772607616469, 461109522055456309, 0, .dead 18066929655880006310⟩,
    ⟨1537217699157157197, 10928772731781310378, 0, .dead 1921500655241348426⟩,
    ⟨2984429522549123757, 4134079306792299187, 1, .live 63 2080 19 2081⟩,
    ⟨1464974599588588333, 1899061996746877619, 9, .live 63 2082 19 2083⟩,
    ⟨760357176969223517, 759607173383377619, 1, .live 63 2084 8 2085⟩,
    ⟨1488630276059484821, 10715387144409789334, 0, .dead 1789946203225808154⟩,
    ⟨3051986815526718803, 12278832564934257578, 0, .dead 3722974225766200658⟩],
   [⟨381903635737291445, 9631700602774566318, 3, .live 5 2086 0 2087⟩,
    ⟨3074653104457559245, 3077316225116760747, 0, .dead 14759821372277738314⟩,
    ⟨1844974682376940203, 10760698934996150954, 0, .dead 1627264919641207602⟩,
    ⟨3074385602484545331, 12498994862912525482, 5, .live 20 2088 51 2089⟩,
    ⟨461173293156225747, 9607679571537515314, 0, .dead 406919137891607202⟩,
    ⟨962180371467381411, 9990783919855457618, 2, .live 14 2090 0 2091⟩,
    ⟨1491772499314387605, 10721439796295297686, 0, .dead 1778177299516273434⟩,
    ⟨735268898229369555, 10172552639806809394, 3, .live 59 2092 13 2093⟩,
    ⟨1942084540808190565, 1516123547474679381, 0, .dead 16910262983053700006⟩,
    ⟨888447543261108965, 746002605617337621, 0, .dead 17612352919852903078⟩,
    ⟨439335274176762645, 9589488611285611158, 1, .live 7 2094 0 2095⟩,
    ⟨2983449825688103595, 12219589775633984874, 0, .dead 3556336596610108082⟩,
    ⟨733636741265795765, 9957834421125164718, 0, .dead 876612949250984746⟩,
    ⟨1534238000485451365, 10857416442507740502, 0, .dead 1924538240091912794⟩],
   [⟨1942584891793560755, 10739759837636547754, 0, .dead 1537324844995680466⟩,
    ⟨760357691006340325, 813651452233034389, 0, .dead 17476969000120005798⟩,
    ⟨1534871960975747733, 10856641675962002782, 0, .dead 1924350590443533674⟩,
    ⟨726599431581526707, 9949952868408530602, 0, .dead 871910155282502866⟩,
    ⟨768240208917517653, 10194413793967778518, 0, .dead 769722299331029658⟩,
    ⟨3074477871262493523, 12300917583323157682, 0, .dead 3686994082319936162⟩,
    ⟨417333613431238995, 9667727211005028722, 21, .live 59 2096 0 2097⟩,
    ⟨1534855931678599845, 11144883751297045846, 4, .live 39 2098 0 2099⟩,
    ⟨1528068478268559189, 10856680276425484458, 1, .live 23 2100 0 2101⟩,
    ⟨758094621534106461, 812137267218524883, 0, .dead 17475781792954527082⟩,
    ⟨1537182501902308949, 10760556314287764822, 1, .live 15 2102 0 2103⟩,
    ⟨1541732135131765397, 10905095596426306974, 0, .dead 1899018026484411114⟩,
    ⟨969141783874457939, 9982957178403875186, 5, .live 59 2104 0 2105⟩,
    ⟨1861496646435428837, 1525966925238297877, 0, .dead 16813743469944460966⟩],
   [⟨3051003663130916183, 12279262758560287412, 6, .live 6 2106 59 2107⟩,
    ⟨768520494228616469, 10193182426907626774, 0, .dead 768525291975169562⟩,
    ⟨3266435007818329039, 12345685260059120680, 0, .dead 3862071536316929354⟩,
    ⟨879515649027294629, 732632273641055845, 2, .live 63 2108 6 2109⟩,
    ⟨767209893541359411, 10188949779554980010, 0, .dead 773129734007728850⟩,
    ⟨923050616508036309, 768099473220258485, 26, .live 63 2110 26 2111⟩,
    ⟨818751996469537107, 10147363492962474354, 4, .live 59 2112 0 2113⟩,
    ⟨1849621937957201829, 10766606590192358502, 0, .dead 1635592453016083130⟩,
    ⟨769318035301521317, 10192540214741382246, 2, .live 18 2114 0 2115⟩,
    ⟨819279488609505701, 10147083187115086182, 0, .dead 762573252451737274⟩,
    ⟨769176208321172757, 9992033264638515862, 0, .dead 921925839878329626⟩,
    ⟨384313049522451813, 480378457292451157, 0, .dead 18062437043125168550⟩,
    ⟨3050461750466272595, 12273820996335227626, 0, .dead 3718190660489745746⟩,
    ⟨1532729840592643685, 10783259442427090262, 0, .dead 1821308759072594522⟩],
   [⟨3268132792662930773, 3663575536980282029, 0, .dead 15378338440023463254⟩,
    ⟨732215461381098133, 9955600692376030046, 0, .dead 878672407503211882⟩,
    ⟨3228331798944338733, 3650965561614183091, 0, .dead 15327268323475107114⟩,
    ⟨3068452373737057587, 12492240666957132586, 0, .dead 3848771364936078802⟩,
    ⟨481134557363227957, 9607010700332018478, 0, .dead 384311855453784618⟩,
    ⟨3050438238086256991, 12276437231271765456, 4, .live 6 2116 30 2117⟩,
    ⟨768685025839985941, 9997593750133001494, 33, .live 55 2118 0 2119⟩,
    ⟨768608427608200469, 10076056279669456534, 0, .dead 960773647139951898⟩,
    ⟨1669338659839891861, 10715586798129337686, 0, .dead 1933533746165290650⟩,
    ⟨1537318098614259029, 10859698043409222486, 0, .dead 1920427531949143450⟩,
    ⟨735685778492253845, 9955859336649069974, 1, .live 56 2120 6 2121⟩,
    ⟨1939550166171212965, 1519872057199338149, 8, .live 63 2122 24 2123⟩,
    ⟨466872777709275829, 9603550625339387566, 0, .dead 408477015145532202⟩,
    ⟨768810771074946547, 10183996567025704202, 0, .dead 768590869234542930⟩],
   [⟨2984010046011778399, 12220916343593326240, 2, .live 15 2124 4 2125⟩,
    ⟨483210438365555413, 381903635737291445, 0, .dead 18061873662192372902⟩,
    ⟨1528221475028118181, 10856677500783864486, 4, .live 39 2126 58 2127⟩,
    ⟨2984103890085303637, 4150442347833152853, 3, .live 63 2128 4 2129⟩,
    ⟨1561424488466791765, 10843767173619958614, 1, .live 3 2130 44 2131⟩,
    ⟨768894334585886045, 962180371467381411, 1, .live 63 2132 27 2133⟩,
    ⟨1706510862869244245, 10975731446834714070, 2, .live 24 2134 0 2135⟩,
    ⟨406895535172854085, 9684246265681568070, 0, .dead 380155413369372282⟩,
    ⟨841317045804895613, 894682873496963715, 0, .dead 17675316105124842154⟩,
    ⟨425772774807216869, 439335274176762645, 0, .dead 18063755677363118758⟩,
    ⟨1717447716575719053, 10965795969184772490, 20, .live 56 2136 0 2137⟩,
    ⟨381905290705645149, 417333613431238995, 0, .dead 17975190635020561002⟩,
    ⟨768617405958236885, 10184136887819807550, 3, .live 38 2138 0 2139⟩,
    ⟨1534419785682168485, 1534855931678599845, 0, .dead 16606273021718351046⟩],
   [⟨1536478049966658981, 1705691799987329637, 0, .dead 16524457747292558662⟩,
    ⟨1933370068002583893, 1528068478268559189, 0, .dead 16908577152049523302⟩,
    ⟨1922286816716485427, 10784901107783731882, 0, .dead 1528221430560674514⟩,
    ⟨1844728333823531621, 1537182501902308949, 0, .dead 16819059334068202406⟩,
    ⟨1705341617929120397, 10983039974511123082, 0, .dead 1534906356969722634⟩,
    ⟨769300447396802141, 969141783874457939, 4, .live 63 2140 57 2141⟩,
    ⟨1537606206159673011, 10796793703283119562, 2, .live 51 2142 0 2143⟩,
    ⟨2998646567548398933, 13353941167451581354, 5, .live 4 2144 24 2145⟩,
    ⟨426246945458791075, 9663129861368423122, 1, .live 59 2146 0 2147⟩,
    ⟨780623202403397245, 948769316618201411, 0, .dead 17678133548943062442⟩,
    ⟨406816404963764819, 9684897345108793962, 25, .live 54 2148 0 2149⟩,
    ⟨1489190288547304853, 10712562488281611606, 3, .live 35 2150 43 2151⟩,
    ⟨1705556203619920525, 10978340293654719306, 0, .dead 1536479095076237962⟩,
    ⟨762433705291198045, 818751996469537107, 3, .live 63 2152 4 2153⟩],
   [⟨3074457391793427799, 12300832289185868468, 1, .live 2 2154 59 2155⟩,
    ⟨768485327040062789, 769318035301521317, 0, .dead 17525148092043404614⟩,
    ⟨1921536110499617459, 10760606500424931274, 3, .live 49 2156 28 2157⟩,
    ⟨1627652852533253461, 11068042863044810074, 0, .dead 1519149747236398698⟩,
    ⟨970971753483127467, 9981478112194112858, 32, .live 21 2158 0 2159⟩,
    ⟨924552206796630501, 768685025839985941, 0, .dead 17630270213698934438⟩,
    ⟨1942130428032144805, 10739455284223497830, 0, .dead 1536473674471283386⟩,
    ⟨768594270316050755, 10190401676085142850, 0, .dead 770933939431090562⟩,
    ⟨768595412957964899, 10193147119940382290, 7, .live 29 2160 0 2161⟩,
    ⟨1627288939635845837, 11067225946751429290, 2, .live 11 2162 0 2163⟩,
    ⟨3074082137320023895, 12297597053331018932, 0, .dead 3688841353475302746⟩,
    ⟨1520715657382614355, 10850672588769351154, 1, .live 8 2164 0 2165⟩,
    ⟨1556448261690447189, 10832655233963436758, 3, .live 3 2166 32 2167⟩,
    ⟨1471363528258966323, 10688402378160648874, 0, .dead 1753420219903812306⟩],
   [⟨1681906810125234995, 10715423981897427626, 0, .dead 1920053400869982930⟩,
    ⟨1519214297121135005, 10852174093945754962, 2, .live 8 2168 0 2169⟩,
    ⟨3074739901782731991, 12491395907734334120, 0, .dead 3842323946744231082⟩,
    ⟨767390579929166643, 10076049191332006570, 0, .dead 962188480192402130⟩,
    ⟨384680286394602837, 9607819204147718830, 0, .dead 460870423273974442⟩,
    ⟨1519308099375764853, 10850977634470681930, 0, .dead 1938039656752179626⟩,
    ⟨1543383744363801301, 10852173896356441790, 1, .live 3 2170 0 2171⟩,
    ⟨1537182034824046949, 1706510862869244245, 0, .dead 16525162051430724006⟩,
    ⟨786628648679814613, 10166829539490712878, 0, .dead 768614612356257450⟩,
    ⟨1537250748772526837, 1717447716575719053, 19, .live 63 2172 41 2173⟩,
    ⟨1678904491259549013, 10712573961589972310, 2, .live 3 2174 0 2175⟩,
    ⟨768614336420826453, 768617405958236885, 2, .live 63 2176 43 2177⟩,
    ⟨384225071898645813, 9608022260553176878, 0, .dead 460786265162357290⟩,
    ⟨3164530620920412843, 13408722650799883612, 3, .live 42 2178 37 2179⟩],
   [⟨3068979763303765171, 13085396413395063978, 1, .live 34 2180 22 2181⟩,
    ⟨1829951481674570413, 1537606206159673011, 1, .live 63 2182 49 2183⟩,
    ⟨1633308419430329005, 11084856933355279698, 1, .live 32 2184 0 2185⟩,
    ⟨3050822839233844565, 3056161483582446933, 4, .live 48 2186 6 2187⟩,
    ⟨1717387902174538213, 1742702473955857685, 0, .dead 16909430198055032486⟩,
    ⟨383819351543432029, 426246945458791075, 0, .dead 17965587525576901290⟩,
    ⟨1494824185907292843, 10718964394787252906, 0, .dead 1777432382133187378⟩,
    ⟨379791748824912813, 406816404963764819, 24, .live 63 2188 10 2189⟩,
    ⟨3092482930620603053, 4509981917186446699, 0, .dead 15324386871267988810⟩,
    ⟨1534364930636337877, 10857238229738154814, 2, .live 26 2190 20 2191⟩,
    ⟨483104888770438453, 9604588889500374830, 2, .live 37 2192 0 2193⟩,
    ⟨2987387633055521119, 12198939284659168720, 0, .dead 3578784082063173994⟩,
    ⟨3698956499718329707, 12297829567173711196, 0, .dead 3266610997902023082⟩,
    ⟨2997520851938923861, 13354674096472284842, 0, .dead 3356983163432364714⟩]],
  [[⟨3073096883298458967, 13071193609117815508, 2, .live 10 2194 59 2195⟩,
    ⟨1519198148777825589, 10851042506887047854, 0, .dead 1938031298410272042⟩,
    ⟨3077461125481016019, 13063440145169100594, 31, .live 24 2196 39 2197⟩,
    ⟨768258093204851373, 970971753483127467, 1, .live 63 2198 12 2199⟩,
    ⟨1534981404342529333, 10856865113245569838, 0, .dead 1924609719040387626⟩,
    ⟨768591988262253661, 768595412957964899, 6, .live 63 2200 54 2201⟩,
    ⟨3050439659707062103, 12273815106492983476, 0, .dead 3718167162470552922⟩,
    ⟨1520727201561136309, 1627288939635845837, 1, .live 63 2202 36 2203⟩,
    ⟨1537228661921850085, 1921582742048690965, 0, .dead 16909496649235735206⟩,
    ⟨1939550239563422045, 1520715657382614355, 0, .dead 16910115734251804266⟩,
    ⟨3119681069185848535, 12451586093523577512, 2, .live 9 2204 0 2205⟩,
    ⟨1537228740543026515, 10760600708594638194, 1, .live 59 2206 31 2207⟩,
    ⟨1537252106487556837, 1537234515109977365, 1, .live 63 2208 36 2209⟩,
    ⟨1939550147983087253, 1519214297121135005, 0, .dead 16909515309270242582⟩],
   [⟨3068804386972607831, 12347069954910410408, 0, .dead 3644842943990815402⟩,
    ⟨1922242460842117973, 1543383744363801301, 0, .dead 16912658835958877542⟩,
    ⟨958326263565182379, 9991997411241039226, 0, .dead 771478006120405330⟩,
    ⟨1470798883807124709, 10688706759609209494, 18, .live 34 2210 5 2211⟩,
    ⟨3051564047512325335, 13431235930076392104, 1, .live 21 2212 6 2213⟩,
    ⟨1924397503274653285, 1678904491259549013, 0, .dead 16908952446365689254⟩,
    ⟨461167429052947123, 9607679205065189034, 1, .live 47 2214 0 2215⟩,
    ⟨1897369601644866197, 1615288500823086429, 0, .dead 16981748830563904150⟩,
    ⟨3074458032813729373, 4245395469232985427, 0, .dead 15225767319829109354⟩,
    ⟨1633305443384841421, 11085422902178577066, 2, .live 29 2216 0 2217⟩,
    ⟨1469971503571578213, 11120885893846324054, 0, .dead 1466587387171220058⟩,
    ⟨3003542071694506677, 3848789141807080909, 0, .dead 15471317627100255574⟩,
    ⟨805399505797428629, 10138347777692061014, 0, .dead 780623683439253146⟩,
    ⟨3002725893864598189, 3844441077601446611, 0, .dead 15469123044037676202⟩],
   [⟨1492005027624692395, 10722132473248656730, 0, .dead 1776895223825380690⟩,
    ⟨1537228671030089045, 1633308419430329005, 0, .dead 16525209426701145430⟩,
    ⟨1614034325233624629, 10760553436533839150, 1, .live 55 2218 35 2219⟩,
    ⟨1534401901921724019, 10785220973870536010, 3, .live 55 2220 17 2221⟩,
    ⟨242285406600210773, 9413267911267232214, 0, .dead 192324867969568410⟩,
    ⟨1861577272926230501, 1525125248810136597, 23, .live 63 2222 5 2223⟩,
    ⟨1627656861326322493, 1844669673154882723, 0, .dead 16927598942657852714⟩,
    ⟨839258989996911443, 10116886128952956082, 1, .live 10 2224 43 2225⟩,
    ⟨768784437154589509, 10183947867115924166, 0, .dead 768631928322313594⟩,
    ⟨384049128753767893, 483104888770438453, 1, .live 63 2226 27 2227⟩,
    ⟨1542032460591295317, 10904715966998207658, 1, .live 37 2228 0 2229⟩,
    ⟨2978521144456074411, 13354631580581817066, 0, .dead 3343547595821503666⟩,
    ⟨1537322635108898133, 10856593939510244694, 30, .live 3 2230 35 2231⟩,
    ⟨3069958052411438421, 3410748382995237717, 9, .live 24 2232 2 2233⟩],
   [⟨384867113682421349, 9607501083457201494, 0, .dead 460877243691219546⟩,
    ⟨1561841317937635157, 10838657236447449258, 0, .dead 1924367839275084458⟩,
    ⟨461184849383429589, 9607668030985902638, 0, .dead 406918487341853354⟩,
    ⟨1548337520156498613, 1676089639495361869, 5, .live 63 2234 26 2235⟩,
    ⟨969775118720345515, 9983735637635343962, 0, .dead 768309404195538258⟩,
    ⟨1525394942624879965, 10751441760563189074, 0, .dead 1861520007925229162⟩,
    ⟨1537216944685012373, 10856717084133011030, 1, .live 3 2236 44 2237⟩,
    ⟨3852078904184056661, 3119681069185848535, 1, .live 63 2238 23 2239⟩,
    ⟨1671736180004575053, 11000792691907015850, 0, .dead 1525925521296893258⟩,
    ⟨759572519212338387, 10181313474637507250, 0, .dead 760390128109925538⟩,
    ⟨922347745859556691, 9991998090098554226, 0, .dead 813843514669750690⟩,
    ⟨1519214588118512533, 10851052016543115862, 0, .dead 1938049129923662490⟩,
    ⟨3050535000348117709, 3852112137147469611, 17, .live 63 2240 49 2241⟩,
    ⟨780716575036708003, 10172076134408887458, 0, .dead 768618642288076994⟩],
   [⟨3074456984483427635, 12297829103035566890, 0, .dead 3689349328921056722⟩,
    ⟨1556462796228711755, 10832658303693305290, 0, .dead 1915906341476325746⟩,
    ⟨3056111455126211925, 3267787260550622039, 0, .dead 14578527845660013978⟩,
    ⟨406914300063886125, 461167429052947123, 0, .dead 18066957752381123882⟩,
    ⟨3074469159775851863, 13066431917607703892, 0, .dead 3074457362797009306⟩,
    ⟨1537228609816253621, 1633305443384841421, 1, .live 63 2242 26 2243⟩,
    ⟨1545529521748225325, 1912678652796562227, 0, .dead 16910274780042971690⟩,
    ⟨1525927151374789285, 10859077727151037782, 0, .dead 1933686019889124698⟩,
    ⟨2986830736324465965, 4146308535895547187, 2, .live 55 2244 4 2245⟩,
    ⟨1491999531688669845, 10722197102678911638, 1, .live 33 2246 46 2247⟩,
    ⟨816649800398843219, 10154160673317891058, 22, .live 19 2248 0 2249⟩,
    ⟨3074644995602688829, 4230240512510721187, 0, .dead 15216143176028607786⟩,
    ⟨1519308081306700757, 10850978366197943342, 0, .dead 1938040265017821866⟩,
    ⟨768682141777439411, 10185621033209091754, 0, .dead 769182697994540242⟩],
   [⟨192575807974433619, 9415396601231659754, 0, .dead 230856393443925330⟩,
    ⟨3086542215981645141, 3367941755221222229, 0, .dead 14652064140577024614⟩,
    ⟨3077459777034696011, 13064215340988025674, 0, .dead 3074175872755346034⟩,
    ⟨1898929516804986197, 1542032460591295317, 0, .dead 16885213719933725286⟩,
    ⟨3074451780414393559, 12298581080871185064, 0, .dead 3689955067119318186⟩,
    ⟨1537191098287741541, 1633305456269940309, 29, .live 63 2250 28 2251⟩,
    ⟨1843473812825664181, 10760600847100058286, 0, .dead 1628501333404635946⟩,
    ⟨3050392261606594151, 12279832209645753684, 8, .live 6 2252 20 2253⟩,
    ⟨948670025572362923, 9997540796933025114, 0, .dead 780341358774334802⟩,
    ⟨1920106475843661101, 1559751161317552947, 4, .live 63 2254 10 2255⟩,
    ⟨3074734129346335959, 12297735557480098984, 0, .dead 3689193175637469354⟩,
    ⟨1537506116210209587, 10761722211513051818, 0, .dead 1843554078292103890⟩,
    ⟨1525256640450090317, 11149411488946804138, 0, .dead 1525793014291208522⟩,
    ⟨3074457345756681523, 12489982968004786858, 0, .dead 3843071681340680914⟩],
   [⟨1525782023936096933, 10748639537028834662, 3, .live 7 2256 58 2257⟩,
    ⟨1543515645937003123, 10780021753004899658, 16, .live 47 2258 0 2259⟩,
    ⟨960767955151762347, 9991986341762902618, 0, .dead 768614335057112402⟩,
    ⟨1498799699121231189, 1921534364241712469, 0, .dead 16954726983938762342⟩,
    ⟨1519778689910396235, 10850501556490038090, 1, .live 44 2260 57 2261⟩,
    ⟨1525222007981383005, 10895803633772352210, 1, .live 49 2262 7 2263⟩,
    ⟨1537880547801337173, 10859415833254906710, 0, .dead 1920017598527141274⟩,
    ⟨808754755069631829, 10134582596737880790, 0, .dead 780945956841810586⟩,
    ⟨1537228745819531947, 10760600710020618922, 21, .live 40 2264 0 2265⟩,
    ⟨768599676249388381, 816649800398843219, 0, .dead 17485952696955623018⟩,
    ⟨960789989479364051, 9991967585998646578, 28, .live 20 2266 0 2267⟩,
    ⟨768595210708275923, 10184140305185723186, 9, .live 51 2268 0 2269⟩,
    ⟨1534419420605486771, 10757664005726509514, 7, .live 48 2270 22 2271⟩,
    ⟨2984385265823595181, 13374189602075747666, 2, .live 4 2272 43 2273⟩],
   [⟨764685433510384917, 10183425274776606358, 3, .live 41 2274 0 2275⟩,
    ⟨1897478436043577259, 10834159450696496234, 0, .dead 1471220317226883762⟩,
    ⟨1897587011092831603, 10832658326724891274, 0, .dead 1470031194332173650⟩,
    ⟨1470193639297026901, 10688364261737336042, 2, .live 48 2276 5 2277⟩,
    ⟨1524876764908959053, 10752778098901953194, 0, .dead 1860358991133726026⟩,
    ⟨1824708495910753709, 1543515645937003123, 15, .live 63 2278 20 2279⟩,
    ⟨1920554694387476837, 1537048336260573525, 0, .dead 16907966973563580838⟩,
    ⟨1888638452037278891, 10820512376704115370, 0, .dead 1453172610888280882⟩,
    ⟨3086597052426965845, 4231741345949788845, 0, .dead 15228162745389722966⟩,
    ⟨1541731541576927885, 10760976284521508490, 0, .dead 1847976349031287562⟩,
    ⟨1536627863005321813, 1705363517027477077, 5, .live 63 2280 20 2281⟩,
    ⟨1844674459201088717, 1537228745819531947, 20, .live 63 2282 26 2283⟩,
    ⟨1561397965962040661, 10843166740187239766, 27, .live 39 2284 0 2285⟩,
    ⟨768618711401441629, 960789989479364051, 2, .live 63 2286 18 2287⟩],
   [⟨1519871051921314611, 10851517124806767274, 8, .live 8 2288 38 2289⟩,
    ⟨768592414538046813, 768595210708275923, 2, .live 63 2290 16 2291⟩,
    ⟨1536543803067509413, 10859046539902670246, 6, .live 23 2292 58 2293⟩,
    ⟨1537230207554315093, 10760623044960801494, 3, .live 41 2294 0 2295⟩,
    ⟨1527619284519529133, 10856676105758419666, 1, .live 43 2296 20 2297⟩,
    ⟨1633304136569531741, 11084881830117421778, 1, .live 20 2298 0 2299⟩,
    ⟨1498069108794273109, 11144766498527687514, 0, .dead 1491770464069823082⟩,
    ⟨762421606314515173, 764685433510384917, 2, .live 63 2300 28 2301⟩,
    ⟨768681382991713637, 10039953377667011926, 1, .live 26 2302 0 2303⟩,
    ⟨818153565768821411, 10152708310085757602, 0, .dead 768651353249893570⟩,
    ⟨804286894376703317, 10135726284810152662, 0, .dead 778659486614334106⟩,
    ⟨3068751888156367571, 12346994812368557354, 14, .live 48 2304 4 2305⟩,
    ⟨961121241021622835, 9991685968357436714, 0, .dead 768684702992840146⟩,
    ⟨3051851043204650285, 3343472360120472883, 4, .live 6 2306 41 2307⟩],
   [⟨813827021906208165, 10145709266455320166, 19, .live 47 2308 0 2309⟩,
    ⟨1537228112354715045, 10856959013361706598, 0, .dead 1921536608469433018⟩,
    ⟨1534827465378720469, 1705362922178975413, 0, .dead 16522381763374306470⟩,
    ⟨1922242275808994917, 1561397965962040661, 26, .live 63 2310 15 2311⟩,
    ⟨384312997820306613, 9607681392555496622, 0, .dead 461173261149595434⟩,
    ⟨3092515916518774101, 13444708563791653546, 1, .live 39 2312 19 2313⟩,
    ⟨1537228803626160869, 1705363743955956501, 7, .live 63 2314 3 2315⟩,
    ⟨961319812618431139, 10003845819950344914, 0, .dead 764075392059100322⟩,
    ⟨461185021752593077, 9607668244123799214, 0, .dead 406918712156392234⟩,
    ⟨1537158390320853811, 10861157938360027818, 1, .live 28 2316 0 2317⟩,
    ⟨2978755853314862765, 4131442795616053619, 5, .live 63 2318 4 2319⟩,
    ⟨1471140608181185195, 10688532414536264362, 4, .live 24 2320 5 2321⟩,
    ⟨812114461533558165, 10143982310927463766, 1, .live 34 2322 9 2323⟩,
    ⟨1844693355086896485, 1537230207554315093, 2, .live 63 2324 13 2325⟩],
   [⟨1613791876856793653, 10760621962306595374, 0, .dead 1898736522583690282⟩,
    ⟨1471434437631782189, 1897243780865676083, 0, .dead 16981551015442426410⟩,
    ⟨1920122980045597355, 10905016191123810986, 0, .dead 1538747464602530610⟩,
    ⟨1537220977575144085, 1633304136569531741, 0, .dead 16525196154980649622⟩,
    ⟨465114134599742803, 9604582840012033394, 1, .live 14 2326 0 2327⟩,
    ⟨1541754263908217509, 10761168439837543078, 0, .dead 1848075269775971130⟩,
    ⟨1669333088297724565, 10712574042816818078, 0, .dead 1931154282832409322⟩,
    ⟨960773851318688165, 768681382991713637, 0, .dead 17678129551905483078⟩,
    ⟨1536516279556795029, 11156307527364597086, 0, .dead 1540993396323800426⟩,
    ⟨2979789320043277011, 12206542063082777906, 13, .live 59 2328 4 2329⟩,
    ⟨1519143858399185549, 10851026028002102090, 3, .live 57 2330 30 2331⟩,
    ⟨3113020433936897453, 4371405708171982195, 0, .dead 15361024728183252650⟩,
    ⟨3268903846955797715, 12885508430356196010, 7, .live 32 2332 0 2333⟩,
    ⟨759571861437261125, 813827021906208165, 18, .live 63 2334 9 2335⟩],
   [⟨764181356776968915, 10184493174759273266, 25, .live 51 2336 0 2337⟩,
    ⟨1520762385997821285, 10850626064736226646, 15, .live 8 2338 0 2339⟩,
    ⟨3266611017050664277, 3164529247077886893, 0, .dead 14603672385959408982⟩,
    ⟨1525221822581794133, 10861225167706216278, 0, .dead 1932982309102921114⟩,
    ⟨960767731593990483, 9991986438667856242, 4, .live 59 2340 0 2341⟩,
    ⟨3074460368205703887, 12297830429009286952, 6, .live 18 2342 30 2343⟩,
    ⟨1537580344077013397, 10856313050228937046, 0, .dead 1921512936671125146⟩,
    ⟨1921601828887637293, 1537158390320853811, 0, .dead 16909509491166980650⟩,
    ⟨1671586061871375701, 10712749963512207190, 4, .live 3 2344 0 2345⟩,
    ⟨1849478241244632413, 10766605505618701010, 1, .live 39 2346 28 2347⟩,
    ⟨1537217531086350989, 10859668173348956810, 3, .live 56 2348 0 2349⟩,
    ⟨769655207433443747, 10183011314378823010, 1, .live 58 2350 0 2351⟩,
    ⟨3230939570626057517, 3650543892494079795, 0, .dead 15324223776328686122⟩,
    ⟨744617215586912789, 9974234683571644950, 0, .dead 888705911540763674⟩],
   [⟨813838348805876435, 10145718714398224050, 1, .live 32 2352 0 2353⟩,
    ⟨3068458456526306605, 3844568503733232435, 1, .live 55 2354 24 2355⟩,
    ⟨1537604155309866645, 1924678840141267357, 0, .dead 16908014220167566614⟩,
    ⟨408607818274002525, 465114134599742803, 0, .dead 18062446456384871018⟩,
    ⟨1617534800357906005, 11045872710016398678, 0, .dead 1561802010323690906⟩,
    ⟨1925665533681948115, 10783140973273328946, 12, .live 24 2356 0 2357⟩,
    ⟨1570126564330689253, 1885365756379869973, 2, .live 63 2358 35 2359⟩,
    ⟨1532810869203355309, 10855472405204518226, 0, .dead 1926059965661215402⟩,
    ⟨3086455938772282069, 13453743931722136250, 0, .dead 3217388050416577706⟩,
    ⟨3068452363576194221, 3268903846955797715, 6, .live 53 2360 2 2361⟩,
    ⟨484496177363639459, 9603157967573406370, 0, .dead 384629694609921218⟩,
    ⟨1938004369791087589, 1519167507977112085, 17, .live 63 2362 29 2363⟩,
    ⟨1519871805067729509, 10851516586006238550, 24, .live 8 2364 39 2365⟩,
    ⟨762422639107202397, 764181356776968915, 3, .live 63 2366 8 2367⟩],
   [⟨1537228487420959461, 1933545267541665045, 5, .live 63 2368 31 2369⟩,
    ⟨1939550240245066149, 1520762385997821285, 14, .live 63 2370 14 2371⟩,
    ⟨1705363053707326093, 10982778285377358474, 3, .live 56 2372 0 2373⟩,
    ⟨768614502494219869, 960767731593990483, 2, .live 63 2374 43 2375⟩,
    ⟨3075583256975586099, 13090182545729694378, 4, .live 39 2376 0 2377⟩,
    ⟨1537181771623091541, 11149429108871179098, 5, .live 33 2378 0 2379⟩,
    ⟨2984385353071013079, 13372688494971005608, 2, .live 4 2380 50 2381⟩,
    ⟨1932794840079817317, 1671586061871375701, 3, .live 63 2382 11 2383⟩,
    ⟨1633317327487788877, 11072854553741579434, 0, .dead 1527611602430698826⟩,
    ⟨1611491148372325171, 10760002577423313578, 0, .dead 1903380699488113362⟩,
    ⟨785132172929227443, 10166125515328645034, 1, .live 25 2384 0 2385⟩,
    ⟨1920348540922842357, 1537217531086350989, 2, .live 63 2386 54 2387⟩,
    ⟨852682630034204069, 10100089027926058598, 0, .dead 768613987367172794⟩,
    ⟨768543898939594429, 769655207433443747, 0, .dead 17524725966630622506⟩]],
  [[⟨1525089298325792435, 10748450546589062570, 0, .dead 1858908426066352850⟩,
    ⟨759588042801793885, 813838348805876435, 0, .dead 17477741501169880426⟩,
    ⟨1519202545104673429, 10850660985631057310, 0, .dead 1938363363996904170⟩,
    ⟨3050426604889402027, 13075439819262956890, 0, .dead 3051625625867867474⟩,
    ⟨1635560202301003349, 11073035736899565910, 2, .live 12 2388 0 2389⟩,
    ⟨1524937867842988381, 1925665533681948115, 11, .live 63 2390 12 2391⟩,
    ⟨767324260880568659, 10008435319020120434, 0, .dead 917068935561302434⟩,
    ⟨3083535071104117351, 13451855337981324884, 1, .live 54 2392 59 2393⟩,
    ⟨1533103167828043093, 10783115775680619862, 0, .dead 1820955266075802010⟩,
    ⟨3051563348875631959, 12273809454304776884, 5, .live 21 2394 59 2395⟩,
    ⟨769242161907149139, 10192374221750319602, 0, .dead 768807861725376162⟩,
    ⟨1464045547828856469, 11119860805294400918, 16, .live 50 2396 11 2397⟩,
    ⟨1537252108232448741, 1705556549438170389, 0, .dead 16525304376816020134⟩,
    ⟨1678385316149676717, 11010512234623642962, 23, .live 24 2398 0 2399⟩],
   [⟨465461391389182645, 9604583356408377006, 0, .dead 408320364696914730⟩,
    ⟨1491440566962656755, 10712754874348297482, 2, .live 20 2400 25 2401⟩,
    ⟨771016151820064083, 9991986280565255538, 4, .live 24 2402 0 2403⟩,
    ⟨1922239538295262437, 1561391665789971093, 0, .dead 16918393587928183974⟩,
    ⟨768332861438973091, 10193147156977308882, 13, .live 53 2404 0 2405⟩,
    ⟨3074456981267708587, 12297841247315904186, 0, .dead 3689339082917958866⟩,
    ⟨786638117387537235, 10166782333776383218, 2, .live 49 2406 0 2407⟩,
    ⟨1534826759595535605, 1705363053707326093, 0, .dead 16522382440642685782⟩,
    ⟨384307176252855605, 9607679288101885742, 0, .dead 461168527817742890⟩,
    ⟨769182783916117165, 969092323039677107, 1, .live 63 2408 14 2409⟩,
    ⟨1542880253932299605, 10779816049782380202, 0, .dead 1824328751364070058⟩,
    ⟨3083502523845520685, 3075583256975586099, 3, .live 47 2410 24 2411⟩,
    ⟨1627651961469118037, 11068047614890628442, 4, .live 55 2412 16 2413⟩,
    ⟨1537184143114548629, 1537181771623091541, 0, .dead 16602014979631655270⟩],
   [⟨1537228663637101229, 10856677501717106034, 0, .dead 1921535851781851818⟩,
    ⟨3266440871921005399, 12924387183072815796, 1, .live 16 2414 13 2415⟩,
    ⟨769665176389167827, 10189769456894684466, 2, .live 59 2416 0 2417⟩,
    ⟨1844674114301906773, 10760600709621819606, 0, .dead 1627653681960536730⟩,
    ⟨1464889605146456877, 1898929928038369971, 0, .dead 16975310159795105066⟩,
    ⟨767416741332866349, 785132172929227443, 0, .dead 17529609166936184106⟩,
    ⟨769316540588926379, 10183546307316196986, 1, .live 50 2418 0 2419⟩,
    ⟨3060945175243599533, 4415402975195081043, 1, .live 63 2420 20 2421⟩,
    ⟨3073238169938407085, 3086489868342481259, 1, .live 63 2422 6 2423⟩,
    ⟨1525969971391015525, 1635560202301003349, 0, .dead 16513197261752413094⟩,
    ⟨763172844676928693, 9985840970776269998, 0, .dead 929261773170566954⟩,
    ⟨1534297394138144429, 11146009771051962706, 10, .live 14 2424 0 2425⟩,
    ⟨1636164378299114829, 11081866348049295274, 0, .dead 1537032959873598794⟩,
    ⟨2982972115556980317, 4131585737095968083, 0, .dead 15106579916318399082⟩],
   [⟨1897516631556984115, 10832681764248701738, 4, .live 36 2426 49 2427⟩,
    ⟨2998468511105985365, 13353958657631103722, 0, .dead 3356498015334642346⟩,
    ⟨1471461545139197533, 1897230701278590291, 7, .live 63 2428 42 2429⟩,
    ⟨768612861539199139, 9992742012550686882, 15, .live 58 2430 0 2431⟩,
    ⟨768595232394218147, 10193147110842911442, 22, .live 59 2432 0 2433⟩,
    ⟨1546244255841170773, 1678385316149676717, 2, .live 63 2434 17 2435⟩,
    ⟨1680587402251236053, 10714862486402714410, 1, .live 39 2436 0 2437⟩,
    ⟨1561435349089101149, 10834206238114932050, 1, .live 44 2438 38 2439⟩,
    ⟨1538351636260531501, 1938046290827588403, 3, .live 63 2440 22 2441⟩,
    ⟨924032778824930909, 771016151820064083, 0, .dead 17627830754231360106⟩,
    ⟨1467798361805837683, 10691920677907557002, 0, .dead 1753401473248154962⟩,
    ⟨768239036301338461, 768332861438973091, 12, .live 63 2442 12 2443⟩,
    ⟨1532889265570733397, 1632015921258586965, 0, .dead 16520704634519267942⟩,
    ⟨768658489317094749, 786638117387537235, 1, .live 63 2444 35 2445⟩],
   [⟨384395129132516757, 9607963428812834390, 0, .dead 460874152628812442⟩,
    ⟨3266610929314659669, 3164529338039878315, 0, .dead 14603672392410966698⟩,
    ⟨1519148648542974805, 10851024614941436650, 0, .dead 1937980199640683178⟩,
    ⟨2997521403895133365, 3843212247038610125, 2, .live 63 2446 37 2447⟩,
    ⟨3852114204520262317, 3065626754349181651, 1, .live 63 2448 23 2449⟩,
    ⟨1489190276698543381, 10724712651492234902, 3, .live 56 2450 47 2451⟩,
    ⟨3084065026443236759, 13450750889372888404, 0, .dead 3221398326542161562⟩,
    ⟨1920334880908289357, 10904715898026386858, 0, .dead 1538641566708840778⟩,
    ⟨1705266474344164949, 10976806330527207766, 1, .live 15 2452 19 2453⟩,
    ⟨771705042115376477, 769665176389167827, 0, .dead 17522022611271538026⟩,
    ⟨1534554668875203955, 10857099757038683786, 0, .dead 1924538263937844562⟩,
    ⟨768477614777252525, 769316540588926379, 0, .dead 17525136044372863690⟩,
    ⟨1525145039975310677, 10753844624476575574, 0, .dead 1861575824047252890⟩,
    ⟨1537322122708081331, 10859715212900214698, 0, .dead 1920409608961829586⟩],
   [⟨1850181934048914085, 10759991121823979350, 0, .dead 1633174220334126426⟩,
    ⟨2984385399963168115, 12219802138962537290, 0, .dead 3554841311329831506⟩,
    ⟨3073049969392532141, 13463077166949025106, 0, .dead 3217071326299859626⟩,
    ⟨1534414008941450581, 1534297394138144429, 9, .live 63 2454 28 2455⟩,
    ⟨3069024126340082387, 13085440927505667370, 3, .live 8 2456 32 2457⟩,
    ⟨1466529488163936941, 1902265800222660275, 0, .dead 16981903537912507178⟩,
    ⟨732585722642083125, 9959102809424374574, 0, .dead 876700722877090346⟩,
    ⟨3068736603798721875, 12491142935661374122, 6, .live 44 2458 34 2459⟩,
    ⟨850288923252528323, 10100072741271461026, 0, .dead 771429150059304770⟩,
    ⟨921741132966842173, 768612861539199139, 14, .live 63 2460 33 2461⟩,
    ⟨1705363753535886437, 1753400857922589781, 0, .dead 16909515267671484326⟩,
    ⟨768592107980288861, 768595232394218147, 21, .live 63 2462 16 2463⟩,
    ⟨948770418310949547, 9996494164775361194, 1, .live 28 2464 0 2465⟩,
    ⟨2977808120326376277, 13396707840801516266, 0, .dead 3363427330886382250⟩],
   [⟨1524843899880909493, 10896857921473391434, 0, .dead 1886539107985994410⟩,
    ⟨1919477554894712149, 1680587402251236053, 0, .dead 16907263602943415654⟩,
    ⟨1470054009176631997, 1897653005525898659, 0, .dead 16980072069203711274⟩,
    ⟨841721534561750357, 10117713993521253206, 0, .dead 771704903111898522⟩,
    ⟨768762773270598933, 9992547854985041558, 0, .dead 921779238391702810⟩,
    ⟨3051000410903587431, 12279271965352875604, 2, .live 6 2466 21 2467⟩,
    ⟨461431311912676693, 9607491555005445038, 0, .dead 406825166328572586⟩,
    ⟨1537227921810612019, 10760600159658561706, 11, .live 38 2468 21 2469⟩,
    ⟨457588902443963701, 9607701281513323182, 0, .dead 402708549170713898⟩,
    ⟨768616556629660949, 9992268113092449942, 0, .dead 922451452458886426⟩,
    ⟨1492014552799925675, 10722132738802342490, 1, .live 49 2470 5 2471⟩,
    ⟨2984361782964071125, 13373041779795475130, 1, .live 4 2472 16 2473⟩,
    ⟨1537181943637370453, 11149429139114906966, 0, .dead 1537183959000393114⟩,
    ⟨3073242312259316437, 13462760486107527866, 0, .dead 3217143082689703082⟩],
   [⟨1938611989596772837, 1519026624314840341, 1, .live 63 2474 11 2475⟩,
    ⟨968991167969845939, 9982943623128634058, 2, .live 16 2476 0 2477⟩,
    ⟨3363818019725604181, 2984032043365206997, 0, .dead 14606663063314978150⟩,
    ⟨1519143905518987949, 10851024546424208722, 0, .dead 1937983362305043114⟩,
    ⟨920611015527582379, 9990579041325501098, 0, .dead 812111772481385266⟩,
    ⟨1613791332284181157, 10760622699829310806, 8, .live 15 2478 0 2479⟩,
    ⟨1543092923444581077, 10906925247259923242, 0, .dead 1897646384297108138⟩,
    ⟨2984385363812455893, 13374189867359493422, 2, .live 4 2480 31 2481⟩,
    ⟨1537183953693528909, 10760562587805084330, 0, .dead 1844739505050529098⟩,
    ⟨3223076176992496299, 12296328145368866490, 5, .live 29 2482 44 2483⟩,
    ⟨407124233088752277, 9684242603338196894, 13, .live 27 2484 0 2485⟩,
    ⟨948735237102660267, 9995069195271101786, 8, .live 36 2486 0 2487⟩,
    ⟨461184832595732821, 9607668090844920238, 20, .live 28 2488 0 2489⟩,
    ⟨1561951558308328243, 10841067369134885546, 0, .dead 1921395103518773970⟩],
   [⟨3221715524267461973, 12884001021576260442, 0, .dead 3122871214127925866⟩,
    ⟨780014083866012877, 948770418310949547, 0, .dead 17677425914605783882⟩,
    ⟨1537369501565523635, 10796585560734079434, 0, .dead 1830336848687600978⟩,
    ⟨1534238001706988885, 10857808532534020842, 1, .live 42 2490 37 2491⟩,
    ⟨1610798525977319061, 10761294982537357726, 10, .live 9 2492 56 2493⟩,
    ⟨1492227299614077747, 10722871339957529258, 0, .dead 1777326106119164626⟩,
    ⟨3073089568990913879, 12346100961153472180, 0, .dead 3649405217175348570⟩,
    ⟨1520621736512279971, 10850977542178518370, 0, .dead 1939831708638861634⟩,
    ⟨1535255413796293293, 10856300380006034770, 0, .dead 1924617270129281706⟩,
    ⟨1933554225339772587, 10753138864699025770, 0, .dead 1537252071745112754⟩,
    ⟨769364936343849811, 10192678031653162226, 0, .dead 768614336404556450⟩,
    ⟨3074457339924500309, 4227378846637172951, 0, .dead 15218563853063637658⟩,
    ⟨835868091003106643, 10112082363546799474, 1, .live 34 2494 0 2495⟩,
    ⟨769258357015338157, 968991167969845939, 1, .live 63 2496 21 2497⟩],
   [⟨3074468902301692627, 12345861036473223986, 2, .live 59 2498 23 2499⟩,
    ⟨1898736367545166501, 1613791332284181157, 7, .live 63 2500 47 2501⟩,
    ⟨1527623371262093997, 10856677673580191058, 0, .dead 1932841846895127210⟩,
    ⟨1849489241765471829, 10769596455304123734, 1, .live 32 2502 0 2503⟩,
    ⟨1537357612090479957, 11147866297425417558, 3, .live 31 2504 0 2505⟩,
    ⟨1923832319938229589, 10856686439541460314, 4, .live 19 2506 0 2507⟩,
    ⟨2979497666013418195, 12242378992407884586, 12, .live 13 2508 51 2509⟩,
    ⟨379891827997037845, 407124233088752277, 0, .dead 17961840296066706150⟩,
    ⟨1559746507692747477, 10837537229738957502, 7, .live 10 2510 35 2511⟩,
    ⟨780553555280243373, 948735237102660267, 0, .dead 17678063755331980490⟩,
    ⟨1527620682159334749, 10856677410005739346, 1, .live 3 2512 42 2513⟩,
    ⟨406918458791219541, 461184832595732821, 19, .live 63 2514 52 2515⟩,
    ⟨1633306472063015261, 11084858782609921490, 0, .dead 1537228745275435370⟩,
    ⟨1678341429658301237, 10722695378418182830, 0, .dead 1912678805268016426⟩],
   [⟨3075586005086361035, 13072106057167088172, 9, .live 23 2516 0 2517⟩,
    ⟨1520645096820271445, 10742873693393361366, 0, .dead 1867776510676348570⟩,
    ⟨759602606680417701, 10181465905773831782, 0, .dead 760363463711832762⟩,
    ⟨762962761052149341, 835868091003106643, 0, .dead 17504061196055435882⟩,
    ⟨384402265178559893, 9608001215362444886, 0, .dead 460865395342092954⟩,
    ⟨813826941466356373, 10145709235319690654, 0, .dead 759571825715489514⟩,
    ⟨1615291083530087061, 11048831446961974166, 1, .live 56 2518 0 2519⟩,
    ⟨1537228678601725269, 10859681430814152026, 1, .live 40 2520 0 2521⟩,
    ⟨732773482322126435, 10172740220627359058, 6, .live 59 2522 0 2523⟩,
    ⟨1845620241055774045, 10759817683438750418, 4, .live 29 2524 0 2525⟩,
    ⟨1920122900901614771, 10905016063413105834, 0, .dead 1538747373177886930⟩,
    ⟨1633306161628994149, 1849489241765471829, 0, .dead 16919132419740380070⟩,
    ⟨3121782674529934005, 3220824332970943821, 0, .dead 14601597200928429398⟩,
    ⟨1538342754375591525, 1537357612090479957, 2, .live 63 2526 24 2527⟩],
   [⟨1465171067463489893, 11126893483651552662, 3, .live 53 2528 0 2529⟩,
    ⟨1500645859368741269, 1923832319938229589, 0, .dead 16959828691064891750⟩,
    ⟨2977817602915195349, 3002470464185066795, 11, .live 4 2530 53 2531⟩,
    ⟨1542916860216519349, 10851787010360393390, 0, .dead 1922628755706293034⟩,
    ⟨1537040784454495125, 10760433538351977558, 0, .dead 1844458987166280346⟩,
    ⟨1849460646921721515, 10769609366386157946, 6, .live 28 2532 0 2533⟩,
    ⟨2984027645296366423, 12220965457274677992, 0, .dead 3553720976559133354⟩,
    ⟨1519494744085714261, 10850706784781052606, 0, .dead 1938139565563488938⟩,
    ⟨189902036343084851, 9426831266250385578, 10, .live 11 2534 0 2535⟩,
    ⟨1846383121618220213, 1535826818260192461, 18, .live 34 2536 53 2537⟩,
    ⟨1519213541203813717, 10851048278046627670, 0, .dead 1938048343614334362⟩,
    ⟨3077460297273223861, 3075586005086361035, 8, .live 63 2538 43 2539⟩,
    ⟨1939456413991261517, 10742891242446301866, 0, .dead 1536947197117289802⟩,
    ⟨1561248008394945253, 1615291083530087061, 0, .dead 16522806209925033126⟩],
   [⟨1614095049742265013, 11048830810937710254, 0, .dead 1559840477663636266⟩,
    ⟨1920333708123543957, 1537228678601725269, 0, .dead 16908103330017929574⟩,
    ⟨1706394540943533357, 1752281428232836915, 0, .dead 16909445718812744234⟩,
    ⟨735606910935587421, 732773482322126435, 5, .live 63 2540 32 2541⟩,
    ⟨1534402206502841045, 10758200846454070970, 0, .dead 1840436458923840682⟩,
    ⟨1627111557951761045, 1845620241055774045, 3, .live 63 2542 13 2543⟩,
    ⟨921908018514940627, 9992543414042571570, 1, .live 51 2544 0 2545⟩,
    ⟨1536196252942100851, 10784250178544425290, 1, .live 22 2546 12 2547⟩,
    ⟨3124782725834582701, 3216285549502819051, 2, .live 63 2548 43 2549⟩,
    ⟨1465171067989038757, 1465171067463489893, 0, .dead 16688538792221119814⟩,
    ⟨1525219084541979299, 10751593499224022354, 1, .live 7 2550 0 2551⟩,
    ⟨3078726749268585077, 4225830462974948683, 10, .live 63 2552 42 2553⟩,
    ⟨762609536251287219, 10186391848916527530, 0, .dead 762909702864153298⟩,
    ⟨1633281433108392621, 1849460646921721515, 5, .live 63 2554 26 2555⟩],
   [⟨1921580588978313189, 1537744882737190933, 9, .live 63 2556 48 2557⟩,
    ⟨242256108106044717, 189902036343084851, 2, .live 63 2558 46 2559⟩,
    ⟨769373745404267187, 10183433517132590762, 2, .live 60 2560 29 2561⟩,
    ⟨1530429294330227349, 10854576656221498006, 17, .live 15 2562 0 2563⟩,
    ⟨1843472717316969813, 10762102185491387738, 0, .dead 1627299966718994026⟩,
    ⟨3074461451607689907, 13066536079286251178, 7, .live 27 2564 18 2565⟩,
    ⟨438306521326114261, 9591175492322569518, 2, .live 7 2566 0 2567⟩,
    ⟨809896236136375573, 10134042942163478166, 4, .live 50 2568 0 2569⟩,
    ⟨759889310775072075, 10036927815830656330, 2, .live 9 2570 0 2571⟩,
    ⟨1525782015166463325, 10748661522530214610, 0, .dead 1858663758237980010⟩,
    ⟨1519865549584389717, 10851535839749126486, 0, .dead 1939567838149432730⟩,
    ⟨813667558626778461, 921908018514940627, 0, .dead 17686387417603020138⟩,
    ⟨1519306728829201323, 10850994056084149354, 0, .dead 1938044629821074098⟩,
    ⟨1529740175328596373, 1920122915887984981, 0, .dead 16921478362561159526⟩]],
  [[⟨1921535841011587493, 10785763399772067158, 0, .dead 1528078390443469146⟩,
    ⟨3055039603767858517, 3266632943948966573, 1, .live 63 2572 13 2573⟩,
    ⟨1537228760017097075, 10760602084277834122, 0, .dead 1844675574143279442⟩,
    ⟨1861487845298492765, 1525219084541979299, 0, .dead 16813438612596697770⟩,
    ⟨1615478734660086485, 10762735411489068346, 9, .live 41 2574 0 2575⟩,
    ⟨1921162702753182515, 10856442207244036778, 2, .live 12 2576 0 2577⟩,
    ⟨763793733965228645, 10040012753408972118, 0, .dead 966430772563716698⟩,
    ⟨3056442956453721005, 4421033634364566099, 4, .live 63 2578 48 2579⟩,
    ⟨768612824755041619, 10184162331343932402, 2, .live 59 2580 0 2581⟩,
    ⟨1538518766498518357, 10945183790386732374, 8, .live 30 2582 0 2583⟩,
    ⟨96151893662092565, 9344500090907798166, 1, .live 38 2584 0 2585⟩,
    ⟨1834512427130968805, 1534391390927676693, 1, .live 63 2586 42 2587⟩,
    ⟨3410727578711534413, 3506850372908307627, 0, .dead 15372304326006756682⟩,
    ⟨759605741128864429, 813648871159081899, 1, .live 34 2588 9 2589⟩],
   [⟨1536665551127802517, 10856724270328482462, 0, .dead 1922304949057400042⟩,
    ⟨1933686194691198181, 1530429294330227349, 16, .live 63 2590 42 2591⟩,
    ⟨2997521200972474797, 3843165141652034931, 0, .dead 15462733996627416746⟩,
    ⟨2984535618978359979, 13374189875952921258, 6, .live 4 2592 45 2593⟩,
    ⟨762562809726457213, 763002508613970563, 1, .live 63 2594 35 2595⟩,
    ⟨426388042276579669, 438306521326114261, 0, .dead 18062435440940198246⟩,
    ⟨1471503528506340709, 10688217247800348502, 0, .dead 1753403659668597338⟩,
    ⟨780693290497784549, 809896236136375573, 3, .live 63 2596 4 2597⟩,
    ⟨1921512384049767909, 1681701568936318485, 1, .live 63 2598 16 2599⟩,
    ⟨969024565636929933, 759889310775072075, 1, .live 63 2600 39 2601⟩,
    ⟨1932988491565279915, 10750891838738705066, 0, .dead 1539503965521261362⟩,
    ⟨2976128753753995595, 13099470116144981324, 0, .dead 2987387752822417802⟩,
    ⟨2978381060373818669, 4131395342739092275, 8, .live 55 2602 4 2603⟩,
    ⟨1897516729235101013, 1615478734660086485, 0, .dead 16981497844396807526⟩],
   [⟨1609109264128618163, 10769455076766593450, 0, .dead 1898455906524998354⟩,
    ⟨1499305826972937517, 1921162702753182515, 1, .live 63 2604 10 2605⟩,
    ⟨1524918836932471125, 10751593515081636310, 3, .live 7 2606 30 2607⟩,
    ⟨3266752042874133165, 3723679104523622315, 0, .dead 15372662071178390218⟩,
    ⟨1705362831197252949, 10976773444538641322, 1, .live 50 2608 0 2609⟩,
    ⟨768621622816560477, 768612824755041619, 0, .dead 17524401645769041514⟩,
    ⟨3068458118365424435, 12347363114043734698, 0, .dead 3644913642033730258⟩,
    ⟨1921158195995907685, 1538518766498518357, 7, .live 63 2610 48 2611⟩,
    ⟨769348900365904035, 10192566524282562770, 0, .dead 768561559847481506⟩,
    ⟨96098817154566885, 96151893662092565, 0, .dead 18331531379812502182⟩,
    ⟨804690010507498835, 10140628250420260210, 0, .dead 780060940722416034⟩,
    ⟨2978400694078641995, 13360935884627465420, 0, .dead 3338674456516532874⟩,
    ⟨460857172948731541, 9607667517726827926, 0, .dead 407139087645623578⟩,
    ⟨1845549494940888037, 1536513910078003733, 0, .dead 16819631427525694118⟩],
   [⟨768801393684077139, 10190215134200374898, 15, .live 59 2612 0 2613⟩,
    ⟨1525989831364683093, 10751099924211131734, 0, .dead 1861493744316365210⟩,
    ⟨1525921601784329005, 10859081756234656434, 1, .live 15 2614 0 2615⟩,
    ⟨1844687859411109525, 10760618130337867158, 5, .live 50 2616 0 2617⟩,
    ⟨464599002040063317, 9604653441718004414, 0, .dead 408954190037428906⟩,
    ⟨462369582919097013, 9609181769289520814, 0, .dead 408927386434104106⟩,
    ⟨480561534176761171, 9613718682103668082, 2, .live 17 2618 0 2619⟩,
    ⟨3068774980053194143, 12491092647964552784, 0, .dead 3848982181224732010⟩,
    ⟨768555696125226323, 10184128228879659762, 0, .dead 768520511435745954⟩,
    ⟨1537184002196761259, 10760553944190360234, 0, .dead 1844729098093024050⟩,
    ⟨384663407679589189, 9707884319673240774, 0, .dead 384329430616929658⟩,
    ⟨3077290031147559731, 13064034901032262314, 0, .dead 3073895126463238866⟩,
    ⟨1519739840947726997, 10850485053216696982, 2, .live 8 2620 0 2621⟩,
    ⟨1843472710167780701, 10760608818561995474, 7, .live 21 2622 0 2623⟩],
   [⟨746108062457337109, 9973024950341244566, 0, .dead 888711521899832602⟩,
    ⟨3050446205266384813, 4209408702395233363, 0, .dead 15252166577494514346⟩,
    ⟨1492017310168730995, 10722170390260787850, 0, .dead 1776856236966982994⟩,
    ⟨1489095369210308005, 10712473985935369830, 2, .live 33 2624 58 2625⟩,
    ⟨3074738820572605235, 13066172505995516586, 0, .dead 3074457931994190546⟩,
    ⟨1537229039221290325, 1705362831197252949, 0, .dead 16525208232253380198⟩,
    ⟨768050006323524307, 10183951134852729650, 0, .dead 768090986061124258⟩,
    ⟨1898806753864013491, 10837097392884635050, 6, .live 13 2626 0 2627⟩,
    ⟨1705292668678657373, 10976779337317673682, 14, .live 15 2628 26 2629⟩,
    ⟨770866823411618909, 768801393684077139, 1, .live 63 2630 28 2631⟩,
    ⟨1492286690169287317, 10722607516007959190, 0, .dead 1777422853036397338⟩,
    ⟨1933687549026554581, 1525921601784329005, 0, .dead 16909139833922608470⟩,
    ⟨1471451831801812269, 1897253933841553075, 4, .live 63 2632 48 2633⟩,
    ⟨1627692097491745509, 1844687859411109525, 4, .live 63 2634 45 2635⟩],
   [⟨1705354881961162085, 10977139972030991702, 1, .live 42 2636 18 2637⟩,
    ⟨382089270059505245, 480561534176761171, 1, .live 63 2638 21 2639⟩,
    ⟨1932794840759868133, 1671773734717527317, 0, .dead 16907263609545091750⟩,
    ⟨1938005059177336037, 1519739840947726997, 1, .live 63 2640 33 2641⟩,
    ⟨1933545428609739981, 10751593881224295082, 0, .dead 1538429328590252874⟩,
    ⟨1628498944052259477, 1843472710167780701, 6, .live 63 2642 28 2643⟩,
    ⟨816688056272103635, 10154292566729992370, 0, .dead 768520878100394146⟩,
    ⟨1469072528355448085, 10687791032757245590, 1, .live 20 2644 5 2645⟩,
    ⟨3055317116067143029, 4419673516846506827, 0, .dead 15394804543645832618⟩,
    ⟨1465548715193951533, 1898806753864013491, 5, .live 63 2646 42 2647⟩,
    ⟨2998647925849290069, 3842367996012956629, 13, .live 63 2648 27 2649⟩,
    ⟨1534824405934626483, 10856680434266188202, 1, .live 37 2650 0 2651⟩,
    ⟨461994198782233141, 9608805448560585262, 0, .dead 409377568050596906⟩,
    ⟨3074101167009224023, 12297454015853832884, 0, .dead 3688911361081693530⟩],
   [⟨732576708396151445, 9959097952755681942, 0, .dead 876692697125311258⟩,
    ⟨1933710733535275685, 1525898301321583269, 3, .live 63 2652 13 2653⟩,
    ⟨759582981897300563, 10037218085600648562, 0, .dead 969003091140367778⟩,
    ⟨1543394768469580453, 10906771424021239638, 3, .live 44 2654 0 2655⟩,
    ⟨1538379128514063029, 1717441967220910925, 0, .dead 16530837729917226326⟩,
    ⟨816641279115154771, 10154294549599772330, 0, .dead 768555695877887314⟩,
    ⟨190606828941446453, 9414416671884528430, 0, .dead 232729938306697770⟩,
    ⟨456354073633838773, 9607810036040509870, 0, .dead 403482745438033194⟩,
    ⟨769294421033900627, 10192374566443443826, 0, .dead 768678668572273570⟩,
    ⟨3050791496711908147, 12275011353139894954, 0, .dead 3716900512189993682⟩,
    ⟨759786068350653771, 10037621508880905546, 5, .live 9 2656 0 2657⟩,
    ⟨1537246270520727123, 10760602169887005042, 0, .dead 1844687308665984418⟩,
    ⟨1538706145792653869, 1938129578804463155, 0, .dead 16909586022846321706⟩,
    ⟨839311422966160547, 10116832759955235490, 0, .dead 773113412022260930⟩],
   [⟨735593458434757269, 9956146394451751574, 0, .dead 876631456874144538⟩,
    ⟨2984575584328035543, 12219589950470040232, 4, .live 47 2658 4 2659⟩,
    ⟨1492183708930321075, 10722695999779420842, 12, .live 23 2660 5 2661⟩,
    ⟨2997520849725336365, 3843166606503766707, 1, .live 63 2662 45 2663⟩,
    ⟨960773449539212619, 9992034442515404106, 0, .dead 768589778385790578⟩,
    ⟨1924362320282473773, 1534824405934626483, 0, .dead 16908952450858640682⟩,
    ⟨768802003925423715, 10190227403622413650, 0, .dead 770861650842068386⟩,
    ⟨3074170029481606485, 13651913878183125850, 2, .live 43 2664 57 2665⟩,
    ⟨2978478433053878613, 3866992662877164973, 0, .dead 15468363247410391382⟩,
    ⟨1897469639234775717, 1543394768469580453, 2, .live 63 2666 47 2667⟩,
    ⟨1519202546152695269, 1628841447634146837, 4, .live 63 2668 8 2669⟩,
    ⟨969810327039072653, 759786068350653771, 0, .dead 17678222462785590922⟩,
    ⟨1897536434163337877, 10838920436190227094, 3, .live 56 2670 0 2671⟩,
    ⟨1537322480666719571, 10859721201829465458, 0, .dead 1920412208845859234⟩],
   [⟨1525921574739487397, 10859081767211129510, 11, .live 15 2672 58 2673⟩,
    ⟨1537621608097277347, 10856390538351171170, 2, .live 58 2674 29 2675⟩,
    ⟨1492005025208837781, 10722132461717443990, 0, .dead 1776895230974534938⟩,
    ⟨1610805231423416661, 10765192123476777430, 0, .dead 1897469696142913178⟩,
    ⟨2977819069806062253, 4173334188544152915, 1, .live 63 2676 4 2677⟩,
    ⟨3050435259240068523, 12273807939803074170, 0, .dead 3718175954265658706⟩,
    ⟨780553522984441443, 10172106856472163666, 1, .live 59 2678 0 2679⟩,
    ⟨2998541016597059157, 13065660682988074326, 0, .dead 2984573956538017178⟩,
    ⟨969757820761517395, 9982973309931123442, 3, .live 59 2680 0 2681⟩,
    ⟨1546085760260987365, 1534226267189404949, 3, .live 63 2682 42 2683⟩,
    ⟨1939831691658046131, 10743993763347213002, 2, .live 26 2684 0 2685⟩,
    ⟨1465176925698084069, 1897536434163337877, 0, .dead 16976787897427784870⟩,
    ⟨1491491193825882773, 10721721310638148246, 10, .live 56 2686 5 2687⟩,
    ⟨1471365749091420851, 10688366442218639018, 0, .dead 1753407323347973330⟩],
   [⟨834666400929437333, 10112088502936430998, 1, .live 46 2688 0 2689⟩,
    ⟨1525958688522984101, 10859107464153585494, 0, .dead 1933604057418208602⟩,
    ⟨1681719160861250901, 10712281571757806934, 0, .dead 1921573957374024090⟩,
    ⟨1525219073568626013, 10751616969477892818, 0, .dead 1861478466140329322⟩,
    ⟨1705361004806448429, 1753774554503534259, 0, .dead 16909662776912946474⟩,
    ⟨768680067322305117, 780553522984441443, 0, .dead 17534020035336301482⟩,
    ⟨1705362552260253013, 10983059225663843690, 0, .dead 1534940047979489706⟩,
    ⟨768630548800558429, 969757820761517395, 2, .live 63 2690 42 2691⟩,
    ⟨924827427998051155, 9996414916985269490, 2, .live 59 2692 0 2693⟩,
    ⟨1920054724360590685, 10765736530588941010, 0, .dead 1532730851121255786⟩,
    ⟨1610473155127326037, 10765092581733543594, 1, .live 48 2694 33 2695⟩,
    ⟨1536478140499283117, 1939831691658046131, 0, .dead 16910228432693709610⟩,
    ⟨1938609034661107027, 10742407649127144818, 9, .live 59 2696 0 2697⟩,
    ⟨1561435520135175331, 10834230055009145506, 0, .dead 1922286513247917250⟩],
   [⟨1533120915713514149, 10783098435552335702, 0, .dead 1820955454701999450⟩,
    ⟨763805106547960549, 834666400929437333, 0, .dead 17503634871496299686⟩,
    ⟨384306426565929781, 9607687311255055022, 0, .dead 461171285155958058⟩,
    ⟨1920318864891755197, 1537262574421517731, 1, .live 63 2698 19 2699⟩,
    ⟨1703862410892060245, 10981655150889985370, 1, .live 21 2700 0 2701⟩,
    ⟨816635072582727005, 924827427998051155, 0, .dead 17683024699771398762⟩,
    ⟨3074522211604067661, 13066374467755527082, 0, .dead 3074451464409994570⟩,
    ⟨1541826095449183893, 10904739351874443674, 0, .dead 1898633157655522026⟩,
    ⟨1681297199680804685, 11013335826098205866, 2, .live 15 2702 0 2703⟩,
    ⟨1538721831342904925, 1938609034661107027, 8, .live 63 2704 19 2705⟩,
    ⟨769320955877354133, 10183531469300653406, 0, .dead 768485327040304490⟩,
    ⟨3074457339914310957, 13738981448640681266, 0, .dead 3112888214498928170⟩,
    ⟨3086560686447089493, 13455185123521787050, 0, .dead 3218581582295423658⟩,
    ⟨1532726533425939861, 1703862410892060245, 0, .dead 16521003705736447334⟩],
   [⟨1608658445662516557, 10768835043886795690, 0, .dead 1899696974513657162⟩,
    ⟨1541870830061181621, 1681297199680804685, 1, .live 63 2706 3 2707⟩,
    ⟨768618735131069749, 9992732952526228270, 0, .dead 921736861042543146⟩,
    ⟨1536515647426483541, 1932935569116539605, 7, .live 63 2708 42 2709⟩,
    ⟨949319802483952299, 9994307451885366618, 0, .dead 780443623848457554⟩,
    ⟨3257627233966314831, 12334966640489452968, 0, .dead 3879098279976409418⟩,
    ⟨770496334160112307, 9991629860568017578, 6, .live 22 2710 0 2711⟩,
    ⟨3074383677441791149, 13642903371499396274, 0, .dead 3074369383264786218⟩,
    ⟨1537164204803148693, 10762079919342267478, 5, .live 37 2712 16 2713⟩,
    ⟨923708148099134253, 770496334160112307, 0, .dead 17627461309598870826⟩,
    ⟨1542856005398652325, 10923888414136948326, 2, .live 19 2714 58 2715⟩,
    ⟨1500498384688322965, 1923939451291374933, 4, .live 63 2716 47 2717⟩,
    ⟨1538636036963773069, 11161726284791851850, 0, .dead 1536947186356793994⟩,
    ⟨1471192141841913493, 10688631042697688470, 1, .live 56 2718 5 2719⟩],
   [⟨743466310749189299, 9973621229198937290, 3, .live 15 2720 0 2721⟩,
    ⟨814295763228317011, 10145073295987989170, 0, .dead 759794741500209826⟩,
    ⟨1938706002154969509, 10742328355955332438, 0, .dead 1538739403132070234⟩,
    ⟨767077810413722787, 10184660391522128546, 0, .dead 767253694691579074⟩,
    ⟨2983258263474764247, 12201893332826817832, 0, .dead 3577360701348468394⟩,
    ⟨887681034728286381, 743466310749189299, 2, .live 63 2722 11 2723⟩,
    ⟨418647201534421909, 9667212554218918998, 0, .dead 381287192102873754⟩,
    ⟨768261369996160931, 10189839899994450018, 1, .live 58 2724 41 2725⟩,
    ⟨852652185154611925, 10100067249216101054, 0, .dead 768661135365156010⟩,
    ⟨762649944177603955, 10186937939533187722, 0, .dead 762704717794661714⟩]]
]

set_option maxRecDepth 1000000 in
theorem pool64_checked : poolCheck 64 103 pool64 = true := by decide +kernel

/-- In a finite right half whose full clock divides 64, every cell from depth 103 on has period
two. -/
theorem deep_cells_blink64 (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 64 = x) :
    ∀ k, 103 ≤ k → ∀ t, iterate x (t + 2) k = iterate x t k :=
  finite_state_deep_period_two 64 103 (by decide) pool64 pool64_checked x W hx hfull

def gens64 : List Nat := [1, 2, 4, 8, 16, 32, 64]

theorem gens64_checked : genCheck 64 gens64 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem detection64_checked :
    gens64.all (fun G => detectionCheck 64 G pool64) = true := by decide +kernel

/-- No finite right half whose full clock divides 64 can hide a shorter head clock. -/
theorem period_detected64 (x : State) (W H : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 64 = x)
    (hhead : ∀ t, iterate x (t + H) 0 = iterate x t 0) : iterate x H = x :=
  finite_state_clock_detected 64 103 H (by decide) pool64 gens64 pool64_checked
    gens64_checked detection64_checked x W hx hfull hhead

theorem eventual_period_detected64 (x : State) (W H T : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x 64 = x)
    (hhead : ∀ t, T ≤ t → iterate x (t + H) 0 = iterate x t 0) : iterate x H = x :=
  finite_state_eventual_clock_detected 64 103 H (by decide) pool64 gens64 pool64_checked
    gens64_checked detection64_checked x W T hx hfull hhead

/-- A state of full clock 64 whose head has a shorter clock has black cells arbitrarily far
out. -/
theorem period_loss_requires_infinite_tail64 (x : State) (H T : Nat)
    (hfull : iterate x 64 = x)
    (hhead : ∀ t, T ≤ t → iterate x (t + H) 0 = iterate x t 0)
    (hloss : iterate x H ≠ x) : ∀ W, ∃ k, W ≤ k ∧ x k = true := by
  intro W
  apply Classical.byContradiction
  intro hnone
  have hfin : ∀ k, W ≤ k → x k = false := by
    intro k hk
    cases hb : x k with
    | false => rfl
    | true => exact False.elim (hnone ⟨k, hk, hb⟩)
  exact hloss (eventual_period_detected64 x W H T hfin hfull hhead)

theorem head_period_iff_full_period_of_period64 (x : State) (W H : Nat)
    (hx : ∀ k, W ≤ k → x k = false) (hfull : iterate x 64 = x) :
    ((∃ T, ∀ t, T ≤ t → iterate x (t + H) 0 = iterate x t 0) ↔ iterate x H = x) ∧
    (iterate x H = x ↔ ∀ k t, iterate x (t + H) k = iterate x t k) := by
  refine ⟨⟨fun ⟨T, hT⟩ => eventual_period_detected64 x W H T hx hfull hT,
           fun hret => ⟨0, fun t _ => congrFun (iterate_period_of_return x H hret t) 0⟩⟩,
          ⟨fun hret k t => congrFun (iterate_period_of_return x H hret t) k,
           fun hall => funext fun k => by simpa only [Nat.zero_add, iterate] using hall k 0⟩⟩

end Ruliology.CellularAutomata.Rule30FiniteClockSixtyFour
