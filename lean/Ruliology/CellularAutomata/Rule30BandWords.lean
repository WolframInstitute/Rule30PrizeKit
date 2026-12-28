module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public meta import Lean.Elab.Command

/-!
# Words that some column of every band reads for ever: the certificate checker

Two neighboring columns `b`, `c` of rule 30 determine the column `a` on their left: `a t = xor (b (t+1)) (b t || c t)`.
Take a finite list of words and suppose that every column of a band misses one of them from some tick on; the word may differ from
column to column and is called the type of the column. A window is `m` ticks of two neighboring columns.

A certificate (`Types`) gives a level to each window, for each pair of types. A window of level `v` can not stay unless a window of a lower
level occurs beside it, so the level rises from the ends of the band to its middle. At the top level the next tick is determined after
finitely many changes, the two middle columns repeat, and Jen's theorem (`Rule30FiniteMaskedJen`) forbids that for a configuration with a
leftmost black cell. The result is `Types.column`: one column of the band reads all the words of the list for ever. With a list of one
word this says that the word returns in every band.

The levels are stored as trees that share their common parts, and all conditions are checked by walking through the trees. `trees` reads
them from text. `Rule30ReturningWords` has the results; its data are in `Rule30Certificates.BandWords*`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BandWords

open Rule30Realization (evol)
open Rule30Jen (EventuallyPeriodic)
open Rule30FiniteMaskedJen (orCol orCol_not_eventuallyPeriodic)

theorem none_some {α : Type} {v : α} {P : Prop} (h : none = some v) : P := by cases h
theorem some_none {α : Type} {v : α} {P : Prop} (h : some v = none) : P := by cases h

abbrev Col := Nat → Bool
def tl (a : Col) : Col := fun t => a (t+1)
def from' (t : Nat) (a : Col) : Col := fun k => a (t+k)

/-- `D`: the word occurs. `F v h`: level `v`, step `h`. Level 0: the rule is broken inside.
`B lo hi`: read one tick, the children for `(a,b) = 00, 01, 10, 11`; the levels below are 0 or at least `lo`, and at most `hi`. -/
inductive Tree where
  | D : Tree
  | F : Nat → Nat → Tree
  | B : Nat → Nat → Tree → Tree → Tree → Tree → Tree

def Tree.ch : Tree → Bool → Bool → Tree
  | .B _ _ p q r s, a, b => match a, b with
    | false, false => p
    | false, true => q
    | true, false => r
    | true, true => s
  | .D, _, _ => .D
  | .F v h, _, _ => .F v h

def Tree.find : Tree → Col → Col → Option (Nat × Nat)
  | .D, _, _ => none
  | .F v h, _, _ => some (v, h)
  | .B _ _ p q r s, a, b => match a 0, b 0 with
    | false, false => p.find (tl a) (tl b)
    | false, true => q.find (tl a) (tl b)
    | true, false => r.find (tl a) (tl b)
    | true, true => s.find (tl a) (tl b)

theorem find_ch (T : Tree) (a b : Col) : T.find a b = (T.ch (a 0) (b 0)).find (tl a) (tl b) := by
  cases T with
  | D => rfl
  | F v h => rfl
  | B lo hi p q r s => simp only [Tree.find, Tree.ch]; cases a 0 <;> cases b 0 <;> rfl

/-- Hands the four children of a tree on as they stand, so that equal states of the walk are equal terms
and the kernel computes each of them once. -/
noncomputable def kids (t : Tree) (k : Tree → Tree → Tree → Tree → Bool) : Bool :=
  @Tree.rec (fun _ => Bool) (k .D .D .D .D) (fun v h => k (.F v h) (.F v h) (.F v h) (.F v h)) (fun _ _ p q r s _ _ _ _ => k p q r s) t

theorem kids_eq (t : Tree) (k : Tree → Tree → Tree → Tree → Bool) :
    kids t k = k (t.ch false false) (t.ch false true) (t.ch true false) (t.ch true true) := by cases t <;> rfl

/-! ### The word occurs at a leaf `D` -/

def pre : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: l => (a == b) && pre u l

/-- `a` reads the word whose reverse is `ur`, ending before tick `n`. -/
def Ends (ur : List Bool) (a : Col) (n : Nat) : Prop := ur.length ≤ n ∧ ∀ k, k < ur.length → a (n - 1 - k) = ur.getD k false

/-- `l` lists the last ticks of `a` before tick `n`, latest first. -/
def Lists (a : Col) (n : Nat) (l : List Bool) : Prop := l.length ≤ n ∧ ∀ k, k < l.length → l.getD k false = a (n - 1 - k)

theorem pre_spec (a : Col) : ∀ (ur : List Bool) (n : Nat) (la : List Bool), Lists a n la → pre ur la = true → Ends ur a n
  | [], n, _, _, _ => ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | u :: ur, n, [], _, h => Bool.noConfusion h
  | u :: ur, n, l :: la, ⟨hl, ha⟩, h => by
    simp only [pre, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons] at hl ha
    obtain ⟨i1, i2⟩ := pre_spec a ur (n-1) la ⟨by omega, fun k hk => by
      have := ha (k+1) (by omega)
      simp only [List.getD_cons_succ] at this
      rw [this]; congr 1; omega⟩ h.2
    refine ⟨by simp only [List.length_cons]; omega, fun k hk => ?_⟩
    cases k with
    | zero => have := ha 0 (by omega); simp only [List.getD_cons_zero] at this ⊢; rw [h.1, this]
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [List.getD_cons_succ]
      rw [← i2 k (by omega)]; congr 1; omega

/-- The greatest `j ≤ n` such that the first `j` letters of `u` are read at the end of `l` (latest first). -/
def most (u l : List Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bif pre (u.take (n+1)).reverse l then n + 1 else most u l n

/-- How many letters of `u` are read at the end, if there were `s` of them and `v` comes next. -/
def next (u : List Bool) (s : Nat) (v : Bool) : Nat := most u (v :: (u.take s).reverse) u.length

/-- Hands on `s`, as a numeral if it is at most 5. -/
def hand (s : Nat) (k : Nat → Bool) : Bool :=
  match s with
  | 0 => k 0 | 1 => k 1 | 2 => k 2 | 3 => k 3 | 4 => k 4 | 5 => k 5
  | n + 6 => k (n + 6)

theorem hand_eq (s : Nat) (k : Nat → Bool) : hand s k = k s := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | n + 6 => rfl

/-- `a` reads the first `s` letters of `u`, ending before tick `n`. -/
def At (u : List Bool) (a : Col) (n s : Nat) : Prop := Ends (u.take s).reverse a n

theorem At.next {u : List Bool} {a : Col} {n s : Nat} (h : At u a n s) {v : Bool} (hv : a n = v) : At u a (n+1) (next u s v) := by
  have l : Lists a (n+1) (v :: (u.take s).reverse) := by
    refine ⟨Nat.succ_le_succ h.1, fun k hk => ?_⟩
    cases k with
    | zero => exact hv.symm
    | succ k =>
      rw [List.getD_cons_succ, ← h.2 k (by simp only [List.length_cons] at hk; omega)]
      congr 1; omega
  have z : At u a (n+1) 0 := ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  show At u a (n+1) (most u (v :: (u.take s).reverse) u.length)
  induction u.length with
  | zero => exact z
  | succ m ih =>
    rw [most]
    cases e : pre (u.take (m+1)).reverse (v :: (u.take s).reverse) with
    | true => exact pre_spec a _ _ _ l e
    | false => exact ih

/-- At each `D` one of the two words has just been read. -/
def dead (ua ub : List Bool) (n : Nat) : Tree → Nat → Nat → Bool :=
  Nat.rec (fun T sa sb => match T with
      | .D => Nat.ble ua.length sa || Nat.ble ub.length sb
      | .F _ _ => true
      | .B _ _ _ _ _ _ => false)
    (fun _ ih T sa sb => @Tree.casesOn (fun _ => Bool) T (Nat.ble ua.length sa || Nat.ble ub.length sb) (fun _ _ => true)
      fun _ _ p q r s => hand (next ua sa false) fun a0 => hand (next ua sa true) fun a1 =>
        hand (next ub sb false) fun b0 => hand (next ub sb true) fun b1 => (ih p a0 b0 && ih q a0 b1) && (ih r a1 b0 && ih s a1 b1)) n

theorem dead_succ (ua ub : List Bool) (n lo hi : Nat) (p q r s : Tree) (sa sb : Nat) : dead ua ub (n+1) (.B lo hi p q r s) sa sb =
    ((dead ua ub n p (next ua sa false) (next ub sb false) && dead ua ub n q (next ua sa false) (next ub sb true)) &&
     (dead ua ub n r (next ua sa true) (next ub sb false) && dead ua ub n s (next ua sa true) (next ub sb true))) := by
  change (hand (next ua sa false) fun a0 => hand (next ua sa true) fun a1 => hand (next ub sb false) fun b0 => hand (next ub sb true) fun b1 =>
    (dead ua ub n p a0 b0 && dead ua ub n q a0 b1) && (dead ua ub n r a1 b0 && dead ua ub n s a1 b1)) = _
  rw [hand_eq, hand_eq, hand_eq, hand_eq]

theorem dead_spec (ua ub : List Bool) (a b : Col) : ∀ (f : Nat) (T : Tree) (n sa sb : Nat), At ua a n sa → At ub b n sb →
    dead ua ub f T sa sb = true → T.find (from' n a) (from' n b) = none → ∃ e, Ends ua.reverse a e ∨ Ends ub.reverse b e := by
  have leaf : ∀ (n sa sb : Nat), At ua a n sa → At ub b n sb → (Nat.ble ua.length sa || Nat.ble ub.length sb) = true →
      ∃ e, Ends ua.reverse a e ∨ Ends ub.reverse b e := fun n sa sb h1 h2 h => by
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · refine ⟨n, .inl ?_⟩; rw [At, List.take_of_length_le (Nat.le_of_ble_eq_true h)] at h1; exact h1
    · refine ⟨n, .inr ?_⟩; rw [At, List.take_of_length_le (Nat.le_of_ble_eq_true h)] at h2; exact h2
  intro f
  induction f with
  | zero =>
    intro T n sa sb h1 h2 h e
    cases T with
    | D => exact leaf n sa sb h1 h2 h
    | F v h => exact some_none e
    | B => exact Bool.noConfusion h
  | succ f ih =>
    intro T n sa sb h1 h2 h e
    cases T with
    | D => exact leaf n sa sb h1 h2 h
    | F v h => exact some_none e
    | B lo hi p q r s =>
      rw [dead_succ] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hp, hq⟩, hr, hs⟩ := h
      have shift : ∀ c : Col, tl (from' n c) = from' (n+1) c := fun c => by
        funext k; show c (n + (k+1)) = c (n + 1 + k); congr 1; omega
      rw [find_ch, shift, shift] at e
      have a0 : from' n a 0 = a n := rfl
      have b0 : from' n b 0 = b n := rfl
      rw [a0, b0] at e
      cases ha : a n <;> cases hb : b n <;> rw [ha, hb] at e
      · exact ih p (n+1) _ _ (h1.next ha) (h2.next hb) hp e
      · exact ih q (n+1) _ _ (h1.next ha) (h2.next hb) hq e
      · exact ih r (n+1) _ _ (h1.next ha) (h2.next hb) hr e
      · exact ih s (n+1) _ _ (h1.next ha) (h2.next hb) hs e

/-! ### The level rises to the middle -/

/-- The four windows (pair, pair one tick later, pair on the right, pair on the left) do not occur together with the known levels. -/
def Step (top : Nat) (x y z w : Option (Nat × Nat)) : Prop :=
  ∀ v h, x = some (v, h) → v = 0 ∨ top ≤ v ∨ y = none ∨ z = none ∨ w = none ∨ (∃ v' h', z = some (v', h') ∧ v' < v) ∨
    (∃ v' h', w = some (v', h') ∧ v' < v) ∨ ∃ v' h', y = some (v', h') ∧ (v' < v ∨ (v' = v ∧ h' < h))

def low' : Tree → Nat
  | .D => 0
  | .F v _ => v
  | .B lo _ _ _ _ _ => lo

def high : Tree → Nat
  | .D => 0
  | .F v _ => v
  | .B _ hi _ _ _ _ => hi

def below (l : Nat) : Tree → Bool
  | .D => true
  | .F v _ => Nat.ble l v || Nat.beq v 0
  | .B lo _ _ _ _ _ => Nat.ble l lo

def upto (h : Nat) (T : Tree) : Bool := Nat.ble (high T) h
def any (_ : Nat) (_ : Tree) : Bool := true

/-- The tree has depth at most `n`, and `L`, `H` hold for the two bounds of each node and its children. -/
noncomputable def dep (L H : Nat → Tree → Bool) (n : Nat) : Tree → Bool :=
  Nat.rec (fun T => @Tree.rec (fun _ => Bool) true (fun _ _ => true) (fun _ _ _ _ _ _ _ _ _ _ => false) T)
    (fun _ ih T => @Tree.rec (fun _ => Bool) true (fun _ _ => true) (fun lo hi p q r s _ _ _ _ =>
      Bool.and (Bool.and (Bool.and (L lo p) (Bool.and (H hi p) (ih p))) (Bool.and (L lo q) (Bool.and (H hi q) (ih q))))
       (Bool.and (Bool.and (L lo r) (Bool.and (H hi r) (ih r))) (Bool.and (L lo s) (Bool.and (H hi s) (ih s))))) T) n

/-- The tree has depth at most `n` and its bounds hold. -/
noncomputable abbrev depth (n : Nat) (T : Tree) : Bool := dep below upto n T

variable {L H : Nat → Tree → Bool}

theorem dep_succ {n lo hi : Nat} {p q r s : Tree} (h : dep L H (n+1) (.B lo hi p q r s) = true) (a b : Bool) :
    L lo ((Tree.B lo hi p q r s).ch a b) = true ∧ H hi ((Tree.B lo hi p q r s).ch a b) = true ∧
      dep L H n ((Tree.B lo hi p q r s).ch a b) = true := by
  have h' : Bool.and (Bool.and (Bool.and (L lo p) (Bool.and (H hi p) (dep L H n p))) (Bool.and (L lo q) (Bool.and (H hi q) (dep L H n q))))
       (Bool.and (Bool.and (L lo r) (Bool.and (H hi r) (dep L H n r))) (Bool.and (L lo s) (Bool.and (H hi s) (dep L H n s)))) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h'
  cases a <;> cases b
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem depth_ch {n : Nat} {T : Tree} (h : dep L H (n+1) T = true) (a b : Bool) : dep L H n (T.ch a b) = true := by
  cases T with
  | D => cases n <;> rfl
  | F v s => cases n <;> rfl
  | B lo hi p q r s => exact (dep_succ h a b).2.2

theorem lows : ∀ (n : Nat) (T : Tree), dep below H n T = true → ∀ (a b : Col) (v h : Nat), T.find a b = some (v, h) →
    v = 0 ∨ low' T ≤ v := by
  intro n
  induction n with
  | zero =>
    intro T d a b v h e
    cases T with
    | D => exact none_some e
    | F v' h' => simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1]; exact .inr (Nat.le_refl _)
    | B => exact Bool.noConfusion d
  | succ n ih =>
    intro T d a b v h e
    cases T with
    | D => exact none_some e
    | F v' h' => simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1]; exact .inr (Nat.le_refl _)
    | B lo hi p q r s =>
      obtain ⟨d1, _, d3⟩ := dep_succ d (a 0) (b 0)
      rw [find_ch] at e
      have i1 := ih _ d3 _ _ v h e
      show v = 0 ∨ lo ≤ v
      generalize (Tree.B lo hi p q r s).ch (a 0) (b 0) = U at d1 e i1
      cases U with
      | D => exact none_some e
      | F v' h' =>
        simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e
        simp only [below, Bool.or_eq_true] at d1
        rcases d1 with d1 | d1
        · exact .inr (e.1 ▸ Nat.le_of_ble_eq_true d1)
        · exact .inl (e.1 ▸ Nat.eq_of_beq_eq_true d1)
      | B lo' hi' =>
        rcases i1 with i1 | i1
        · exact .inl i1
        · exact .inr (Nat.le_trans (Nat.le_of_ble_eq_true d1) i1)

theorem highs : ∀ (n : Nat) (T : Tree), dep L upto n T = true → ∀ (a b : Col) (v h : Nat), T.find a b = some (v, h) → v ≤ high T := by
  intro n
  induction n with
  | zero =>
    intro T d a b v h e
    cases T with
    | D => exact none_some e
    | F v' h' => simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1]; exact Nat.le_refl _
    | B => exact Bool.noConfusion d
  | succ n ih =>
    intro T d a b v h e
    cases T with
    | D => exact none_some e
    | F v' h' => simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1]; exact Nat.le_refl _
    | B lo hi p q r s =>
      obtain ⟨_, d2, d3⟩ := dep_succ d (a 0) (b 0)
      rw [find_ch] at e
      exact Nat.le_trans (ih _ d3 _ _ v h e) (Nat.le_of_ble_eq_true d2)

theorem bounds (n : Nat) (T : Tree) (d : depth n T = true) (a b : Col) (v h : Nat) (e : T.find a b = some (v, h)) :
    (v = 0 ∨ low' T ≤ v) ∧ v ≤ high T := ⟨lows n T d a b v h e, highs n T d a b v h e⟩

def zero : Tree → Bool
  | .D => true
  | .F v _ => Nat.beq v 0
  | .B _ _ _ _ _ _ => false

noncomputable def from0 (t : Tree) (k : Tree → Tree → Bool) : Bool :=
  @Tree.rec (fun _ => Bool) (k .D .D) (fun v h => k (.F v h) (.F v h)) (fun _ _ c d _ _ _ _ _ _ => k c d) t

noncomputable def from1 (t : Tree) (k : Tree → Tree → Bool) : Bool :=
  @Tree.rec (fun _ => Bool) (k .D .D) (fun v h => k (.F v h) (.F v h)) (fun _ _ _ _ c d _ _ _ _ => k c d) t

noncomputable def to0 (t : Tree) (k : Tree → Tree → Bool) : Bool :=
  @Tree.rec (fun _ => Bool) (k .D .D) (fun v h => k (.F v h) (.F v h)) (fun _ _ c _ d _ _ _ _ _ => k c d) t

noncomputable def to1 (t : Tree) (k : Tree → Tree → Bool) : Bool :=
  @Tree.rec (fun _ => Bool) (k .D .D) (fun v h => k (.F v h) (.F v h)) (fun _ _ _ c _ d _ _ _ _ => k c d) t

theorem from0_eq (t : Tree) (k : Tree → Tree → Bool) : from0 t k = k (t.ch false false) (t.ch false true) := by cases t <;> rfl
theorem from1_eq (t : Tree) (k : Tree → Tree → Bool) : from1 t k = k (t.ch true false) (t.ch true true) := by cases t <;> rfl
theorem to0_eq (t : Tree) (k : Tree → Tree → Bool) : to0 t k = k (t.ch false false) (t.ch true false) := by cases t <;> rfl
theorem to1_eq (t : Tree) (k : Tree → Tree → Bool) : to1 t k = k (t.ch false true) (t.ch true true) := by cases t <;> rfl

/-- The three columns obey the rule. -/
def Rule (a b c : Col) : Prop := ∀ t, b (t+1) = xor (a t) (b t || c t)

/-- `b` is the color of the right column now. No window that obeys the rule has level 0. -/
def valid (n : Nat) : Bool → Tree → Bool :=
  Nat.rec (fun _ T => match T with
      | .D => true
      | .F v _ => Nat.blt 0 v
      | .B _ _ _ _ _ _ => false)
    (fun _ ih b T => match T with
      | .D => true
      | .F v _ => Nat.blt 0 v
      | .B _ _ p q r s => match b with
        | false => (ih false p && ih true p) && (ih false r && ih true r)
        | true => ih true q && ih false s) n

theorem valid_spec : ∀ (n : Nat) (b0 : Bool) (T : Tree), valid n b0 T = true → ∀ a b c : Col, Rule a b c → b 0 = b0 →
    ∀ h, T.find a b ≠ some (0, h) := by
  have leaf : ∀ (v s : Nat) (a b : Col) (h : Nat), Nat.blt 0 v = true → (Tree.F v s).find a b ≠ some (0, h) := fun v s a b h p e => by
    simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e
    have := Nat.blt_eq.mp p; omega
  intro n
  induction n with
  | zero =>
    intro b0 T g a b c _ _ h e
    cases T with
    | D => exact none_some e
    | F v s => exact leaf v s a b h g e
    | B => exact Bool.noConfusion g
  | succ n ih =>
    intro b0 T g a b c hr hb h e
    cases T with
    | D => exact none_some e
    | F v s => exact leaf v s a b h g e
    | B lo hi p q r s =>
      have b1 : tl b 0 = xor (a 0) (b 0 || c 0) := hr 0
      have go := fun (v : Bool) (U : Tree) (k : valid n v U = true) (bv : tl b 0 = v) => ih v U k (tl a) (tl b) (tl c) (fun t => hr (t+1)) bv h
      rw [find_ch, hb] at e
      cases b0 with
      | false =>
        have g' : ((valid n false p && valid n true p) && (valid n false r && valid n true r)) = true := g
        simp only [Bool.and_eq_true] at g'
        obtain ⟨⟨g1, g2⟩, g3, g4⟩ := g'
        cases ha : a 0 <;> rw [ha] at e <;> cases hv : tl b 0
        · exact go _ _ g1 hv e
        · exact go _ _ g2 hv e
        · exact go _ _ g3 hv e
        · exact go _ _ g4 hv e
      | true =>
        have g' : (valid n true q && valid n false s) = true := g
        simp only [Bool.and_eq_true] at g'
        rw [hb] at b1
        cases ha : a 0 <;> rw [ha] at e b1
        · exact go _ _ g'.1 b1 e
        · exact go _ _ g'.2 b1 e

/-! ### The two sides, each by itself -/

/-- The threshold of the leaf `(v, c)` for the next tick `e`. -/
def limit (v c : Nat) (e : Bool) : Nat := v + @Bool.casesOn (fun _ => Nat) e (c / 128) (c % 128)

/-- If the next tick is `e`, then the window on the side has a level below the threshold. -/
def Claim (x z : Option (Nat × Nat)) (e : Bool) : Prop :=
  ∀ v c, x = some (v, c) → v = 0 ∨ z = none ∨ ∃ v' h', z = some (v', h') ∧ v' < limit v c e

def sdone (X Z : Tree) : Bool := Nat.blt (high Z) (low' X)

def sleaf (e : Bool) (X Z : Tree) : Bool := sdone X Z || match X, Z with
  | .D, _ => true
  | .F v c, .F v' _ => Nat.blt v' (limit v c e)
  | _, _ => false

theorem sdone_spec {n k : Nat} {X Z : Tree} (dx : dep below H n X = true) (dz : dep L upto k Z = true) (h : sdone X Z = true) (a b a' b' : Col) (e : Bool) :
    Claim (X.find a b) (Z.find a' b') e := fun v r f => by
  by_cases nz : v = 0
  · exact .inl nz
  have l := Nat.blt_eq.mp h
  have bx := lows n X dx a b v r f
  cases g : Z.find a' b' with
  | none => exact .inr (.inl rfl)
  | some q =>
    have := highs k Z dz a' b' q.1 q.2 g
    exact .inr (.inr ⟨q.1, q.2, rfl, by unfold limit; omega⟩)

theorem sleaf_spec {n k : Nat} {X Z : Tree} (dx : dep below H n X = true) (dz : dep L upto k Z = true) (e : Bool) (h : sleaf e X Z = true) (a b a' b' : Col) :
    Claim (X.find a b) (Z.find a' b') e := by
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact sdone_spec dx dz h a b a' b' e
  · intro v r f
    cases X with
    | D => exact none_some f
    | B => cases Z <;> exact Bool.noConfusion h
    | F v0 h0 =>
      simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at f
      obtain ⟨rfl, rfl⟩ := f
      cases Z with
      | D => exact Bool.noConfusion h
      | B => exact Bool.noConfusion h
      | F v1 h1 => exact .inr (.inr ⟨v1, h1, rfl, Nat.blt_eq.mp h⟩)

/-- `b` is the color of the middle column now; `X` reads `(a, b)`, `Z` reads `(b, c)`. -/
noncomputable def rwalk (n : Nat) : Bool → Tree → Tree → Bool :=
  Nat.rec (fun b X Z => sleaf b X Z)
    (fun _ ih b X Z => @Bool.casesOn (fun _ => Bool) (sdone X Z)
      (@Bool.casesOn (fun _ => Bool) b
        (to0 X fun x0 x1 => from0 Z fun z0 z1 => Bool.and (Bool.and (ih false x0 z0) (ih true x0 z1)) (Bool.and (ih true x1 z0) (ih false x1 z1)))
        (to1 X fun x0 x1 => from1 Z fun z0 z1 => Bool.and (Bool.and (ih true x0 z0) (ih true x0 z1)) (Bool.and (ih false x1 z0) (ih false x1 z1))))
      true) n

/-- `a` is the color of the middle column now; `X` reads `(a, b)`, `Z` reads `(l, a)`. -/
noncomputable def lwalk (n : Nat) : Bool → Tree → Tree → Bool :=
  Nat.rec (fun a X Z => sleaf a X Z)
    (fun _ ih a X Z => @Bool.casesOn (fun _ => Bool) (sdone X Z)
      (@Bool.casesOn (fun _ => Bool) a
        (from0 X fun x0 x1 => to0 Z fun z0 z1 => Bool.and (Bool.and (ih false x0 z0) (ih true x0 z1)) (Bool.and (ih true x1 z0) (ih false x1 z1)))
        (from1 X fun x0 x1 => to1 Z fun z0 z1 => Bool.and (Bool.and (ih true x0 z0) (ih false x0 z1)) (Bool.and (ih true x1 z0) (ih false x1 z1))))
      true) n

theorem rwalk_succ (n : Nat) (b : Bool) (X Z : Tree) (h : rwalk (n+1) b X Z = true) :
    sdone X Z = true ∨ ∀ a c : Bool, rwalk n (xor a (b || c)) (X.ch a b) (Z.ch b c) = true := by
  change @Bool.casesOn (fun _ => Bool) (sdone X Z)
      (@Bool.casesOn (fun _ => Bool) b
        (to0 X fun x0 x1 => from0 Z fun z0 z1 => Bool.and (Bool.and (rwalk n false x0 z0) (rwalk n true x0 z1)) (Bool.and (rwalk n true x1 z0) (rwalk n false x1 z1)))
        (to1 X fun x0 x1 => from1 Z fun z0 z1 => Bool.and (Bool.and (rwalk n true x0 z0) (rwalk n true x0 z1)) (Bool.and (rwalk n false x1 z0) (rwalk n false x1 z1))))
      true = true at h
  cases e : sdone X Z with
  | true => exact .inl rfl
  | false =>
    rw [e] at h
    refine .inr fun a c => ?_
    cases b <;> simp only [from0_eq, from1_eq, to0_eq, to1_eq, Bool.and_eq_true] at h <;>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h <;> cases a <;> cases c <;> assumption

theorem lwalk_succ (n : Nat) (a : Bool) (X Z : Tree) (h : lwalk (n+1) a X Z = true) :
    sdone X Z = true ∨ ∀ b l : Bool, lwalk n (xor l (a || b)) (X.ch a b) (Z.ch l a) = true := by
  change @Bool.casesOn (fun _ => Bool) (sdone X Z)
      (@Bool.casesOn (fun _ => Bool) a
        (from0 X fun x0 x1 => to0 Z fun z0 z1 => Bool.and (Bool.and (lwalk n false x0 z0) (lwalk n true x0 z1)) (Bool.and (lwalk n true x1 z0) (lwalk n false x1 z1)))
        (from1 X fun x0 x1 => to1 Z fun z0 z1 => Bool.and (Bool.and (lwalk n true x0 z0) (lwalk n false x0 z1)) (Bool.and (lwalk n true x1 z0) (lwalk n false x1 z1))))
      true = true at h
  cases e : sdone X Z with
  | true => exact .inl rfl
  | false =>
    rw [e] at h
    refine .inr fun b l => ?_
    cases a <;> simp only [from0_eq, from1_eq, to0_eq, to1_eq, Bool.and_eq_true] at h <;>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h <;> cases b <;> cases l <;> assumption

theorem rwalk_spec : ∀ (n : Nat) (X Z : Tree), dep below H n X = true → dep L upto n Z = true → ∀ a b c : Col, Rule a b c →
    rwalk n (b 0) X Z = true → Claim (X.find a b) (Z.find b c) (b n) := by
  intro n
  induction n with
  | zero => intro X Z dx dz a b c _ h; exact sleaf_spec dx dz _ h _ _ _ _
  | succ n ih =>
    intro X Z dx dz a b c hr h
    rcases rwalk_succ _ _ _ _ h with d | d
    · exact sdone_spec dx dz d _ _ _ _ _
    · rw [find_ch X, find_ch Z]
      exact ih _ _ (depth_ch dx _ _) (depth_ch dz _ _) (tl a) (tl b) (tl c) (fun t => hr (t+1))
        (by have := d (a 0) (c 0); rw [← hr 0] at this; exact this)

theorem lwalk_spec : ∀ (n : Nat) (X Z : Tree), dep below H n X = true → dep L upto n Z = true → ∀ l a b : Col, Rule l a b →
    lwalk n (a 0) X Z = true → Claim (X.find a b) (Z.find l a) (a n) := by
  intro n
  induction n with
  | zero => intro X Z dx dz l a b _ h; exact sleaf_spec dx dz _ h _ _ _ _
  | succ n ih =>
    intro X Z dx dz l a b hr h
    rcases lwalk_succ _ _ _ _ h with d | d
    · exact sdone_spec dx dz d _ _ _ _ _
    · rw [find_ch X, find_ch Z]
      exact ih _ _ (depth_ch dx _ _) (depth_ch dz _ _) (tl l) (tl a) (tl b) (fun t => hr (t+1))
        (by have := d (b 0) (l 0); rw [← hr 0] at this; exact this)

/-! ### One tick later -/

/-- A side window of level `v` or more excludes the next tick `e`. -/
def excl (v : Nat) (e : Bool) : Tree → Bool
  | .F v' c => Nat.blt 0 v' && Nat.ble (limit v' c e) v
  | _ => false

def lower (v h : Nat) : Tree → Bool
  | .D => true
  | .F v' h' => Nat.blt v' v || (Nat.beq v' v && Nat.blt h' h)
  | .B _ _ _ _ _ _ => false

def ltest (top : Nat) (x y r l : Tree) (na nb : Bool) : Bool := match x with
  | .D => true
  | .F v h => Nat.beq v 0 || (Nat.ble top v || (excl v nb r || (excl v na l || lower v h (y.ch na nb))))
  | .B _ _ _ _ _ _ => false

def lstop (top : Nat) (x y : Tree) : Bool := zero x || (Nat.ble top (low' x) || Nat.blt (high y) (low' x))

/-- `x`, `r`, `l` read the same window, `y` the window one tick later. -/
noncomputable def later (top n : Nat) : Tree → Tree → Tree → Tree → Bool :=
  Nat.rec (fun x y r l => Bool.and (Bool.and (ltest top x y r l false false) (ltest top x y r l false true))
      (Bool.and (ltest top x y r l true false) (ltest top x y r l true true)))
    (fun _ ih x y r l => @Bool.rec (fun _ => Bool)
      (kids x fun x0 x1 x2 x3 => kids y fun y0 y1 y2 y3 => kids r fun r0 r1 r2 r3 => kids l fun l0 l1 l2 l3 =>
        Bool.and (Bool.and (ih x0 y0 r0 l0) (ih x1 y1 r1 l1)) (Bool.and (ih x2 y2 r2 l2) (ih x3 y3 r3 l3))) true (lstop top x y)) n

/-- Either the window `(v, h)` needs no step, or a claim excludes the next tick, or the level or the step falls. -/
def Next (top : Nat) (x y r l : Option (Nat × Nat)) (na nb : Bool) : Prop :=
  ∀ v h, x = some (v, h) → v = 0 ∨ top ≤ v ∨ (∃ u s, r = some (u, s) ∧ 0 < u ∧ limit u s nb ≤ v) ∨ (∃ u s, l = some (u, s) ∧ 0 < u ∧ limit u s na ≤ v) ∨
    y = none ∨ ∃ v' h', y = some (v', h') ∧ (v' < v ∨ (v' = v ∧ h' < h))

theorem excl_spec {v : Nat} {e : Bool} {T : Tree} (h : excl v e T = true) (a b : Col) :
    ∃ u s, T.find a b = some (u, s) ∧ 0 < u ∧ limit u s e ≤ v := by
  cases T with
  | D => exact Bool.noConfusion h
  | B => exact Bool.noConfusion h
  | F v' r =>
    simp only [excl, Bool.and_eq_true] at h
    exact ⟨v', r, rfl, Nat.blt_eq.mp h.1, Nat.le_of_ble_eq_true h.2⟩

theorem ltest_spec {top : Nat} {x y r l : Tree} (a b a' b' a1 b1 a2 b2 : Col) (h : ltest top x y r l (a' 0) (b' 0) = true) :
    Next top (x.find a b) (y.find a' b') (r.find a1 b1) (l.find a2 b2) (a' 0) (b' 0) := by
  intro v s e
  cases x with
  | D => exact none_some e
  | B => exact Bool.noConfusion h
  | F v0 h0 =>
    simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [ltest, Bool.or_eq_true] at h
    rcases h with h | h | h | h | h
    · exact .inl (Nat.eq_of_beq_eq_true h)
    · exact .inr (.inl (Nat.le_of_ble_eq_true h))
    · exact .inr (.inr (.inl (excl_spec h _ _)))
    · exact .inr (.inr (.inr (.inl (excl_spec h _ _))))
    · rw [find_ch y]
      cases g : y.ch (a' 0) (b' 0) with
      | D => exact .inr (.inr (.inr (.inr (.inl rfl))))
      | B => rw [g] at h; exact Bool.noConfusion h
      | F v' h' =>
        rw [g] at h
        simp only [lower, Bool.or_eq_true, Bool.and_eq_true] at h
        refine .inr (.inr (.inr (.inr (.inr ⟨v', h', rfl, ?_⟩))))
        rcases h with h | ⟨h, k⟩
        · exact .inl (Nat.blt_eq.mp h)
        · exact .inr ⟨Nat.eq_of_beq_eq_true h, Nat.blt_eq.mp k⟩

theorem lstop_spec {top n k : Nat} {x y : Tree} (dx : depth n x = true) (dy : depth k y = true) (h : lstop top x y = true) (a b a' b' : Col)
    (r l : Option (Nat × Nat)) (na nb : Bool) : Next top (x.find a b) (y.find a' b') r l na nb := by
  intro v s e
  by_cases nz : v = 0
  · exact .inl nz
  have bx := (bounds n x dx a b v s e).1
  simp only [lstop, Bool.or_eq_true] at h
  rcases h with h | h | h
  · cases x with
    | D => exact none_some e
    | B => exact Bool.noConfusion h
    | F v0 h0 =>
      simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e
      exact absurd (e.1 ▸ Nat.eq_of_beq_eq_true h) nz
  · have := Nat.le_of_ble_eq_true h
    exact .inr (.inl (by omega))
  · have q := Nat.blt_eq.mp h
    cases g : y.find a' b' with
    | none => exact .inr (.inr (.inr (.inr (.inl rfl))))
    | some p =>
      have := (bounds k y dy a' b' p.1 p.2 g).2
      exact .inr (.inr (.inr (.inr (.inr ⟨p.1, p.2, rfl, .inl (by omega)⟩))))

theorem later_spec (top : Nat) : ∀ (n : Nat) (x y r l : Tree), depth n x = true → depth (n+1) y = true → later top n x y r l = true →
    ∀ a b : Col, Next top (x.find a b) (y.find a b) (r.find a b) (l.find a b) (a n) (b n) := by
  intro n
  induction n with
  | zero =>
    intro x y r l _ _ h a b
    have h' : Bool.and (Bool.and (ltest top x y r l false false) (ltest top x y r l false true))
      (Bool.and (ltest top x y r l true false) (ltest top x y r l true true)) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h'
    refine ltest_spec a b a b a b a b ?_
    cases a 0 <;> cases b 0 <;> assumption
  | succ n ih =>
    intro x y r l dx dy h a b
    change @Bool.rec (fun _ => Bool)
      (kids x fun x0 x1 x2 x3 => kids y fun y0 y1 y2 y3 => kids r fun r0 r1 r2 r3 => kids l fun l0 l1 l2 l3 =>
        Bool.and (Bool.and (later top n x0 y0 r0 l0) (later top n x1 y1 r1 l1)) (Bool.and (later top n x2 y2 r2 l2) (later top n x3 y3 r3 l3))) true (lstop top x y) = true at h
    cases e : lstop top x y with
    | true => exact lstop_spec dx dy e _ _ _ _ _ _ _ _
    | false =>
      rw [e] at h
      simp only [kids_eq, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      rw [find_ch x, find_ch y, find_ch r, find_ch l]
      have g : later top n (x.ch (a 0) (b 0)) (y.ch (a 0) (b 0)) (r.ch (a 0) (b 0)) (l.ch (a 0) (b 0)) = true := by
        cases a 0 <;> cases b 0 <;> assumption
      exact ih _ _ _ _ (depth_ch dx _ _) (depth_ch dy _ _) g (tl a) (tl b)

noncomputable def lstart (top m : Nat) (T r l : Tree) : Bool :=
  kids T fun x0 x1 x2 x3 => kids r fun r0 r1 r2 r3 => kids l fun l0 l1 l2 l3 =>
    (later top (m-1) x0 T r0 l0 && later top (m-1) x1 T r1 l1) && (later top (m-1) x2 T r2 l2 && later top (m-1) x3 T r3 l3)

/-- One of the four parts of `lstart`, by the first ticks. Large trees are checked part by part, to save memory. -/
noncomputable def lpart (q top m : Nat) (T r l : Tree) : Bool :=
  kids T fun x0 x1 x2 x3 => kids r fun r0 r1 r2 r3 => kids l fun l0 l1 l2 l3 =>
    match q with
    | 0 => later top (m-1) x0 T r0 l0
    | 1 => later top (m-1) x1 T r1 l1
    | 2 => later top (m-1) x2 T r2 l2
    | _ => later top (m-1) x3 T r3 l3

theorem lstart_of {top m : Nat} {T r l : Tree} (h0 : lpart 0 top m T r l = true) (h1 : lpart 1 top m T r l = true)
    (h2 : lpart 2 top m T r l = true) (h3 : lpart 3 top m T r l = true) : lstart top m T r l = true := by
  simp only [lpart, kids_eq] at h0 h1 h2 h3
  simp only [lstart, kids_eq, h0, h1, h2, h3, Bool.and_self]

theorem step_of {top m : Nat} {T X Y Z W : Tree} (hm : 0 < m) (dT : depth m T = true)
    (cR : ∀ a b c : Col, Rule a b c → Claim (X.find a b) (Z.find b c) (b m))
    (cL : ∀ l a b : Col, Rule l a b → Claim (Y.find a b) (W.find l a) (a m)) (h : lstart top m T X Y = true)
    (l a b c : Col) (hl : Rule l a b) (hr : Rule a b c) :
    Step top (T.find a b) (T.find (tl a) (tl b)) (Z.find b c) (W.find l a) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  intro v s e
  have R := cR a b c hr
  have L := cL l a b hl
  simp only [lstart, kids_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have g : later top m (T.ch (a 0) (b 0)) T (X.ch (a 0) (b 0)) (Y.ch (a 0) (b 0)) = true := by cases a 0 <;> cases b 0 <;> assumption
  have N := later_spec top m _ _ _ _ (depth_ch dT _ _) dT g (tl a) (tl b) v s (by rw [← find_ch]; exact e)
  rw [← find_ch X, ← find_ch Y] at N
  rcases N with n | n | ⟨u, w, n, k, o⟩ | ⟨u, w, n, k, o⟩ | n | n
  · exact .inl n
  · exact .inr (.inl n)
  · rcases R u w n with q | q | ⟨v', h', q, p⟩
    · omega
    · exact .inr (.inr (.inr (.inl q)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨v', h', q, Nat.lt_of_lt_of_le p o⟩)))))
  · rcases L u w n with q | q | ⟨v', h', q, p⟩
    · omega
    · exact .inr (.inr (.inr (.inr (.inl q))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v', h', q, Nat.lt_of_lt_of_le p o⟩))))))
  · exact .inr (.inr (.inl n))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr n))))))

theorem right_of {m : Nat} {X Z : Tree} (dX : dep below H m X = true) (dZ : dep L upto m Z = true) (h0 : rwalk m false X Z = true)
    (h1 : rwalk m true X Z = true) (a b c : Col) (hr : Rule a b c) : Claim (X.find a b) (Z.find b c) (b m) :=
  rwalk_spec _ _ _ dX dZ a b c hr (by cases b 0 <;> assumption)

theorem left_of {m : Nat} {X Z : Tree} (dX : dep below H m X = true) (dZ : dep L upto m Z = true) (h0 : lwalk m false X Z = true)
    (h1 : lwalk m true X Z = true) (l a b : Col) (hl : Rule l a b) : Claim (X.find a b) (Z.find l a) (a m) :=
  lwalk_spec _ _ _ dX dZ l a b hl (by cases a 0 <;> assumption)

/-! ### At the top the pair repeats -/

def num (a b : Bool) : Nat := match a, b with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

theorem num_inj {a b a' b' : Bool} (h : num a b = num a' b') : a = a' ∧ b = b' := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

/-- Rank `h / 4` does not rise, and if it stays then the new tick is `h % 4`. -/
def fits (h : Nat) (n : Nat) : Nat → Bool := fun h' => Nat.blt (h'/4) (h/4) || (Nat.beq (h'/4) (h/4) && Nat.beq n (h%4))

def last (top : Nat) (x y : Tree) (a b : Bool) : Bool := match x, y.ch a b with
  | .D, _ => true
  | .F _ _, .D => true
  | .F v h, .F v' h' => Nat.blt v top || (Nat.blt v' top || fits h (num a b) h')
  | _, _ => false

noncomputable def tour (top n : Nat) : Tree → Tree → Bool :=
  Nat.rec (fun x y => last top x y false false && last top x y false true && last top x y true false && last top x y true true)
    (fun _ ih x y => @Bool.casesOn (fun _ => Bool) (Nat.blt (high x) top || Nat.blt (high y) top)
      (kids x fun x0 x1 x2 x3 => kids y fun y0 y1 y2 y3 => (ih x0 y0 && ih x1 y1) && (ih x2 y2 && ih x3 y3)) true) n

theorem tour_succ (top n : Nat) (x y : Tree) (h : tour top (n+1) x y = true) : (high x < top ∨ high y < top) ∨
    ((tour top n (x.ch false false) (y.ch false false) = true ∧ tour top n (x.ch false true) (y.ch false true) = true) ∧
        tour top n (x.ch true false) (y.ch true false) = true ∧ tour top n (x.ch true true) (y.ch true true) = true) := by
  change @Bool.casesOn (fun _ => Bool) (Nat.blt (high x) top || Nat.blt (high y) top)
      (kids x fun x0 x1 x2 x3 => kids y fun y0 y1 y2 y3 =>
        (tour top n x0 y0 && tour top n x1 y1) && (tour top n x2 y2 && tour top n x3 y3)) true = true at h
  cases e : (Nat.blt (high x) top || Nat.blt (high y) top) with
  | true => rcases Bool.or_eq_true _ _ |>.mp e with e | e
            · exact .inl (.inl (Nat.blt_eq.mp e))
            · exact .inl (.inr (Nat.blt_eq.mp e))
  | false =>
    rw [e] at h
    simp only [kids_eq, Bool.and_eq_true] at h
    exact .inr h

/-- What `tour` proves of a window, the window one tick later, and the new tick. -/
def Turn (top : Nat) (x y : Option (Nat × Nat)) (n : Nat) : Prop :=
  ∀ v h v' h', x = some (v, h) → y = some (v', h') → top ≤ v → top ≤ v' → h'/4 < h/4 ∨ (h'/4 = h/4 ∧ n = h%4)

theorem last_spec {top : Nat} {x y : Tree} (a b a' b' : Col) (h : last top x y (a' 0) (b' 0) = true) :
    Turn top (x.find a b) (y.find a' b') (num (a' 0) (b' 0)) := by
  intro v s v' s' e e' t t'
  rw [find_ch y] at e'
  unfold last at h
  cases x with
  | D => exact none_some e
  | B => exact Bool.noConfusion h
  | F v0 h0 =>
    simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    cases hy : y.ch (a' 0) (b' 0) with
    | D => rw [hy] at e'; exact none_some e'
    | B => rw [hy] at h; exact Bool.noConfusion h
    | F v1 h1 =>
      rw [hy] at h e'
      simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      simp only [fits, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h | h | ⟨h, k⟩
      · have := Nat.blt_eq.mp h; omega
      · have := Nat.blt_eq.mp h; omega
      · exact .inl (Nat.blt_eq.mp h)
      · exact .inr ⟨Nat.eq_of_beq_eq_true h, Nat.eq_of_beq_eq_true k⟩

theorem tour_spec (top : Nat) : ∀ (n : Nat) (x y : Tree), depth n x = true → depth (n+1) y = true → tour top n x y = true → ∀ a b : Col,
    Turn top (x.find a b) (y.find a b) (num (a n) (b n)) := by
  intro n
  induction n with
  | zero =>
    intro x y _ _ h a b
    have h' : (last top x y false false && last top x y false true && last top x y true false && last top x y true true) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    refine last_spec a b a b ?_
    cases a 0 <;> cases b 0 <;> assumption
  | succ n ih =>
    intro x y dx dy h a b
    rcases tour_succ _ _ _ _ h with (e | e) | ⟨⟨h1, h2⟩, h3, h4⟩
    · intro v s v' s' e1 e2 t t'
      have := (bounds _ x dx a b v s e1).2; omega
    · intro v s v' s' e1 e2 t t'
      have := (bounds _ y dy a b v' s' e2).2; omega
    · rw [find_ch x, find_ch y]
      have g : tour top n (x.ch (a 0) (b 0)) (y.ch (a 0) (b 0)) = true := by cases a 0 <;> cases b 0 <;> assumption
      exact ih _ _ (depth_ch dx _ _) (depth_ch dy _ _) g (tl a) (tl b)

noncomputable def finish (top m : Nat) (T : Tree) : Bool :=
  kids T fun t0 t1 t2 t3 => (tour top (m-1) t0 T && tour top (m-1) t1 T) && (tour top (m-1) t2 T && tour top (m-1) t3 T)

theorem depth_spec : ∀ (n : Nat) (T : Tree), depth n T = true → ∀ a b a' b' : Col,
    (∀ k, k < n → a k = a' k ∧ b k = b' k) → T.find a b = T.find a' b' := by
  intro n
  induction n with
  | zero =>
    intro T h a b a' b' _
    cases T with
    | D => rfl
    | F => rfl
    | B => exact Bool.noConfusion h
  | succ n ih =>
    intro T h a b a' b' e
    rw [find_ch, find_ch _ a', (e 0 (by omega)).1, (e 0 (by omega)).2]
    exact ih _ (depth_ch h _ _) _ _ _ _ fun k hk => e (k+1) (by omega)

def code : Nat → Col → Col → Nat
  | 0, _, _ => 0
  | n+1, a, b => num (a 0) (b 0) + 4 * code n (tl a) (tl b)

theorem code_lt : ∀ n a b, code n a b < 4^n
  | 0, _, _ => Nat.one_pos
  | n+1, a, b => by
    have := code_lt n (tl a) (tl b)
    have : num (a 0) (b 0) < 4 := by cases a 0 <;> cases b 0 <;> decide
    rw [code, Nat.pow_succ]; omega

theorem code_inj : ∀ (n : Nat) (a b a' b' : Col), code n a b = code n a' b' → ∀ k, k < n → a k = a' k ∧ b k = b' k
  | 0, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n+1, a, b, a', b', h, k, hk => by
    simp only [code] at h
    have l : num (a 0) (b 0) < 4 := by cases a 0 <;> cases b 0 <;> decide
    have l' : num (a' 0) (b' 0) < 4 := by cases a' 0 <;> cases b' 0 <;> decide
    cases k with
    | zero => exact num_inj (by omega)
    | succ k => exact code_inj n (tl a) (tl b) (tl a') (tl b') (by omega) k (by omega)

theorem repeats : ∀ (n : Nat) (f : Nat → Nat), (∀ m, f m < n) → ∃ p q, p < q ∧ f p = f q := by
  intro n
  induction n with
  | zero => intro f h; exact absurd (h 0) (Nat.not_lt_zero _)
  | succ n ih =>
    intro f h
    by_cases c : ∃ M, ∀ m, M ≤ m → f m ≠ n
    · obtain ⟨M, hM⟩ := c
      obtain ⟨p, q, l, e⟩ := ih (fun m => f (M+m)) fun m => by have := h (M+m); have := hM (M+m) (by omega); omega
      exact ⟨M+p, M+q, by omega, e⟩
    · have c' : ∀ M, ∃ m, M ≤ m ∧ f m = n := fun M => Classical.byContradiction fun hc => c ⟨M, fun m hm e => hc ⟨m, hm, e⟩⟩
      obtain ⟨p, _, hp⟩ := c' 0
      obtain ⟨q, hq, hq'⟩ := c' (p+1)
      exact ⟨p, q, hq, hp.trans hq'.symm⟩

theorem settles (f : Nat → Nat) (down : ∀ n, f (n+1) ≤ f n) : ∃ M, ∀ n, M ≤ n → f (n+1) = f n := by
  have main : ∀ k M, f M ≤ k → ∃ M', ∀ n, M' ≤ n → f (n+1) = f n := by
    intro k
    induction k with
    | zero =>
      intro M h
      have z : ∀ d, f (M+d) = 0 := fun d => by
        induction d with
        | zero => exact Nat.le_zero.mp h
        | succ d ih => have := down (M+d); rw [ih] at this; exact Nat.le_zero.mp this
      refine ⟨M, fun n hn => ?_⟩
      have a := z (n-M); have b := z (n+1-M)
      rw [show M + (n-M) = n by omega] at a; rw [show M + (n+1-M) = n+1 by omega] at b; rw [a, b]
    | succ k ih =>
      intro M h
      by_cases c : ∃ n, M ≤ n ∧ f n ≤ k
      · obtain ⟨n, _, hn⟩ := c; exact ih n hn
      · have e : ∀ n, M ≤ n → f n = k+1 := fun n hn => by
          have low : ¬ f n ≤ k := fun q => c ⟨n, hn, q⟩
          have up : ∀ d, f (M+d) ≤ k+1 := fun d => by
            induction d with
            | zero => exact h
            | succ d ih => exact Nat.le_trans (down _) ih
          have := up (n-M); rw [show M + (n-M) = n by omega] at this; omega
        exact ⟨M, fun n hn => by rw [e n hn, e (n+1) (by omega)]⟩
  exact main (f 0) 0 (Nat.le_refl _)

/-- A pair whose windows all have the top level repeats from some tick on. -/
theorem pair_repeats {top m : Nat} {T : Tree} (hm : 0 < m) (hf : finish top m T = true) (hd : depth m T = true) (a b : Col)
    (all : ∀ t, ∃ v h, T.find (from' t a) (from' t b) = some (v, h) ∧ top ≤ v) :
    ∃ M P, 0 < P ∧ ∀ t, M ≤ t → a (t+P) = a t ∧ b (t+P) = b t := by
  let g : Nat → Nat := fun t => match T.find (from' t a) (from' t b) with
    | some (_, h) => h
    | none => 0
  have gs : ∀ t v h, T.find (from' t a) (from' t b) = some (v, h) → g t = h := fun t v h e => by
    show (match T.find (from' t a) (from' t b) with | some (_, h) => h | none => 0) = h
    rw [e]
  have turn : ∀ t, g (t+1)/4 < g t/4 ∨ (g (t+1)/4 = g t/4 ∧ num (a (t+m)) (b (t+m)) = g t % 4) := fun t => by
    obtain ⟨v, h, e, l⟩ := all t
    obtain ⟨v', h', e', l'⟩ := all (t+1)
    rw [gs t v h e, gs (t+1) v' h' e']
    have sh : ∀ c : Col, tl (from' t c) = from' (t+1) c := fun c => by
      funext k; show c (t + (k+1)) = c (t + 1 + k); congr 1; omega
    rw [finish, kids_eq] at hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hf
    have w : tour top (m-1) (T.ch (from' t a 0) (from' t b 0)) T = true := by
      cases from' t a 0 <;> cases from' t b 0 <;> assumption
    have dd : depth (m-1+1) T = true := by rw [Nat.sub_add_cancel hm]; exact hd
    have r := tour_spec top (m-1) _ _ (depth_ch dd _ _) dd w (tl (from' t a)) (tl (from' t b)) v h v' h' (by rw [← find_ch]; exact e) (by rw [sh, sh]; exact e') l l'
    have p : ∀ c : Col, tl (from' t c) (m-1) = c (t+m) := fun c => by show c (t + (m-1+1)) = c (t+m); congr 1; omega
    rw [p, p] at r
    exact r
  obtain ⟨M, still⟩ := settles (fun t => g t / 4) fun t => by rcases turn t with h | h <;> omega
  have det : ∀ t, M ≤ t → num (a (t+m)) (b (t+m)) = g t % 4 := fun t ht => by
    rcases turn t with h | h
    · have : g (t+1)/4 = g t/4 := still t ht
      omega
    · exact h.2
  obtain ⟨p, q, l, e⟩ := repeats (4^m) (fun k => code m (from' (M+k) a) (from' (M+k) b)) fun k => code_lt m _ _
  have base := code_inj m _ _ _ _ e
  have same : ∀ s, a (M+p+s) = a (M+q+s) ∧ b (M+p+s) = b (M+q+s) := fun s => by
    induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases c : s < m
      · exact base s c
      · have w : T.find (from' (M+p+(s-m)) a) (from' (M+p+(s-m)) b) = T.find (from' (M+q+(s-m)) a) (from' (M+q+(s-m)) b) :=
          depth_spec m T hd _ _ _ _ fun k hk => by
            have := ih (s-m+k) (by omega)
            show a (M+p+(s-m)+k) = a (M+q+(s-m)+k) ∧ b (M+p+(s-m)+k) = b (M+q+(s-m)+k)
            rw [Nat.add_assoc (M+p), Nat.add_assoc (M+q)]; exact this
        have ge : g (M+p+(s-m)) = g (M+q+(s-m)) := by
          show (match T.find _ _ with | some (_, h) => h | none => 0) = (match T.find _ _ with | some (_, h) => h | none => 0)
          rw [w]
        have d1 := det (M+p+(s-m)) (by omega)
        have d2 := det (M+q+(s-m)) (by omega)
        rw [show M+p+(s-m)+m = M+p+s by omega] at d1
        rw [show M+q+(s-m)+m = M+q+s by omega] at d2
        exact num_inj (by rw [d1, d2, ge])
  refine ⟨M+p, q-p, by omega, fun t ht => ?_⟩
  have := same (t-(M+p))
  rw [show M+p+(t-(M+p)) = t by omega, show M+q+(t-(M+p)) = t+(q-p) by omega] at this
  exact ⟨this.1.symm, this.2.symm⟩

/-! ### The greatest level over the types of the next column -/

/-- Wherever `A` has a level, `Z` has one that is not lower. -/
noncomputable def above (n : Nat) : Tree → Tree → Bool :=
  Nat.rec (fun A Z => match A, Z with
      | .D, _ => true
      | .F v _, .F v' _ => Nat.ble v v'
      | _, _ => false)
    (fun _ ih A Z => @Tree.rec (fun _ => Bool) true
      (fun v h => @Tree.rec (fun _ => Bool) false (fun v' _ => Nat.ble v v')
        (fun _ _ z0 z1 z2 z3 _ _ _ _ => Bool.and (Bool.and (ih (.F v h) z0) (ih (.F v h) z1)) (Bool.and (ih (.F v h) z2) (ih (.F v h) z3))) Z)
      (fun _ _ a0 a1 a2 a3 _ _ _ _ => kids Z fun z0 z1 z2 z3 => Bool.and (Bool.and (ih a0 z0) (ih a1 z1)) (Bool.and (ih a2 z2) (ih a3 z3))) A) n

theorem above_spec : ∀ (n : Nat) (A Z : Tree), above n A Z = true → ∀ (a b : Col) (v h : Nat), A.find a b = some (v, h) →
    ∃ v' h', Z.find a b = some (v', h') ∧ v ≤ v' := by
  have leaf : ∀ (v s v' s' : Nat), Nat.ble v v' = true → ∀ (a b : Col) (w h : Nat), (Tree.F v s).find a b = some (w, h) →
      ∃ w' h', (Tree.F v' s').find a b = some (w', h') ∧ w ≤ w' := fun v s v' s' l a b w h e => by
    simp only [Tree.find, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨v', s', rfl, e.1 ▸ Nat.le_of_ble_eq_true l⟩
  intro n
  induction n with
  | zero =>
    intro A Z g a b v h e
    cases A with
    | D => exact none_some e
    | B => cases Z <;> exact Bool.noConfusion g
    | F v0 s0 => cases Z with
      | D => exact Bool.noConfusion g
      | B => exact Bool.noConfusion g
      | F v1 s1 => exact leaf _ _ _ _ g a b v h e
  | succ n ih =>
    have deep : ∀ A Z : Tree, (∀ p q, above n (A.ch p q) (Z.ch p q) = true) → ∀ (a b : Col) (v h : Nat), A.find a b = some (v, h) →
        ∃ v' h', Z.find a b = some (v', h') ∧ v ≤ v' := fun A Z g a b v h e => by
      rw [find_ch] at e ⊢
      exact ih _ _ (g _ _) _ _ v h e
    have four : ∀ {c0 c1 c2 c3 : Bool}, Bool.and (Bool.and c0 c1) (Bool.and c2 c3) = true → (c0 = true ∧ c1 = true) ∧ c2 = true ∧ c3 = true := fun h => by
      simpa only [Bool.and_eq_true] using h
    intro A Z g a b v h e
    cases A with
    | D => exact none_some e
    | F v0 s0 => cases Z with
      | D => exact Bool.noConfusion g
      | F v1 s1 => exact leaf _ _ _ _ g a b v h e
      | B lo hi z0 z1 z2 z3 =>
        obtain ⟨⟨g0, g1⟩, g2, g3⟩ := four g
        exact deep _ _ (fun p q => by cases p <;> cases q <;> assumption) a b v h e
    | B lo hi a0 a1 a2 a3 =>
      have g' : (kids Z fun z0 z1 z2 z3 => Bool.and (Bool.and (above n a0 z0) (above n a1 z1)) (Bool.and (above n a2 z2) (above n a3 z3))) = true := g
      rw [kids_eq] at g'
      obtain ⟨⟨g0, g1⟩, g2, g3⟩ := four g'
      exact deep _ _ (fun p q => by cases p <;> cases q <;> assumption) a b v h e

/-! ### The theorem -/

/-- What is checked for a tree `T` whose columns miss the words `ua` and `ub`. -/
structure Pair (ua ub : List Bool) (top m : Nat) (T Z W : Tree) : Prop where
  dead : dead ua ub m T 0 0 = true
  step : ∀ l a b c : Col, Rule l a b → Rule a b c → Step top (T.find a b) (T.find (tl a) (tl b)) (Z.find b c) (W.find l a)
  finish : finish top m T = true
  depth : depth m T = true
  valid0 : valid m false T = true
  valid1 : valid m true T = true

structure Types (K : Nat) (u : Nat → List Bool) where
  m : Nat
  top : Nat
  pos : 0 < m
  T : Nat → Nat → Tree
  R : Nat → Tree
  L : Nat → Tree
  pair : ∀ p, p < K → ∀ q, q < K → Pair (u p) (u q) top m (T p q) (R q) (L p)
  right : ∀ p, p < K → ∀ q, q < K → above m (T p q) (R p) = true
  left : ∀ p, p < K → ∀ q, q < K → above m (T p q) (L q) = true

/-- **One column reads all the words for ever**, in every band of `2 * top + 2` neighboring columns, whatever the configuration, as
long as it has a leftmost black cell. -/
theorem Types.column {K : Nat} {u : Nat → List Bool} (C : Types K u) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) :
    ∃ j : Nat, j < 2 * C.top + 2 ∧ ∀ p, p < K → ∀ T : Nat, ∃ t, T ≤ t ∧ ∀ k, k < (u p).length → evol x (t+k) (i+j) = (u p).getD k false := by
  refine Classical.byContradiction fun no => ?_
  have miss : ∀ j : Nat, ∃ p T : Nat, j < 2 * C.top + 2 → p < K ∧ ∀ t, T ≤ t → ¬ ∀ k, k < (u p).length → evol x (t+k) (i+j) = (u p).getD k false := fun j => by
    refine Classical.byContradiction fun h => ?_
    by_cases hj : j < 2 * C.top + 2
    · refine no ⟨j, hj, fun p hp T => Classical.byContradiction fun g => h ⟨p, T, fun _ => ⟨hp, fun t ht e => g ⟨t, ht, e⟩⟩⟩⟩
    · exact h ⟨0, 0, fun k => absurd k hj⟩
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice miss
  obtain ⟨S, hS⟩ := Classical.axiomOfChoice hτ
  obtain ⟨T, hT⟩ : ∃ T, ∀ j, j < 2 * C.top + 2 → S j ≤ T := by
    have : ∀ n, ∃ T, ∀ j, j < n → S j ≤ T := fun n => by
      induction n with
      | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | succ n ih =>
        obtain ⟨T, hT⟩ := ih
        refine ⟨T + S n, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · have := hT j h; omega
        · rw [h]; omega
    exact this _
  have lt : ∀ j, j < 2 * C.top + 2 → τ j < K := fun j hj => (hS j hj).1
  let c : Nat → Col := fun j t => evol x (T+t) (i+j)
  have rul : ∀ j t, Rule (from' t (c j)) (from' t (c (j+1))) (from' t (c (j+2))) := fun j t s => by
    show evol x (T+(t+(s+1))) (i+(j+1:Nat)) = xor (evol x (T+(t+s)) (i+j)) (evol x (T+(t+s)) (i+(j+1:Nat)) || evol x (T+(t+s)) (i+(j+2:Nat)))
    have e : i + ((j+1:Nat):Int) - 1 = i + j := by omega
    have e' : i + ((j+1:Nat):Int) + 1 = i + ((j+2:Nat):Int) := by omega
    show xor (evol x (T+(t+s)) (i+(j+1:Nat)-1)) (evol x (T+(t+s)) (i+(j+1:Nat)) || evol x (T+(t+s)) (i+(j+1:Nat)+1)) = _
    rw [e, e']
  have avoid : ∀ j, j < 2 * C.top + 2 → ∀ t e, ¬ Ends (u (τ j)).reverse (from' t (c j)) e := fun j hj t e ⟨h1, h2⟩ => by
    rw [List.length_reverse] at h1 h2
    refine (hS j hj).2 (T + (t + (e - (u (τ j)).length))) (by have := hT j hj; omega) fun k hk => ?_
    have := h2 ((u (τ j)).length - 1 - k) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), ← List.getD_eq_getElem?_getD,
      show (u (τ j)).length - 1 - ((u (τ j)).length - 1 - k) = k by omega] at this
    rw [← this]
    show evol x _ _ = evol x (T + (t + (e - 1 - ((u (τ j)).length - 1 - k)))) (i+j)
    congr 1; omega
  let Y : Nat → Tree := fun j => C.T (τ j) (τ (j+1))
  have P : ∀ j, j + 1 < 2 * C.top + 2 → Pair (u (τ j)) (u (τ (j+1))) C.top C.m (Y j) (C.R (τ (j+1))) (C.L (τ j)) := fun j hj =>
    C.pair _ (lt j (by omega)) _ (lt (j+1) hj)
  have alive : ∀ j, j + 1 < 2 * C.top + 2 → ∀ t, (Y j).find (from' t (c j)) (from' t (c (j+1))) ≠ none := fun j hj t h => by
    have z : ∀ d : Col, from' 0 d = d := fun d => by funext k; show d (0+k) = d k; rw [Nat.zero_add]
    obtain ⟨e, h | h⟩ := dead_spec _ _ (from' t (c j)) (from' t (c (j+1))) C.m (Y j) 0 0 0
      ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩ ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩ (P j hj).dead
      (by rw [z, z]; exact h)
    · exact avoid j (by omega) t e h
    · exact avoid (j+1) hj t e h
  have level : ∀ v, v ≤ C.top → ∀ j, v ≤ j → j + v ≤ 2 * C.top → ∀ t, ∃ v' h, (Y j).find (from' t (c j)) (from' t (c (j+1))) = some (v', h) ∧ v ≤ v' := by
    intro v
    induction v with
    | zero =>
      intro _ j _ hj t
      cases h : (Y j).find (from' t (c j)) (from' t (c (j+1))) with
      | none => exact absurd h (alive j (by omega) t)
      | some q => exact ⟨q.1, q.2, rfl, Nat.zero_le _⟩
    | succ v ih =>
      intro hv j hj0 hj
      have fall : ∀ h t, (Y j).find (from' t (c j)) (from' t (c (j+1))) = some (v, h) → False := by
        intro h
        induction h using Nat.strongRecOn with
        | ind h ihh =>
          intro t e
          obtain ⟨g, rfl⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
          have Q := P (g+1) (by omega)
          have st := Q.step _ _ _ _ (rul g t) (rul (g+1) t) v h e
          have sh : ∀ d : Col, tl (from' t d) = from' (t+1) d := fun d => by
            funext k; show d (t + (k+1)) = d (t + 1 + k); congr 1; omega
          rw [sh, sh] at st
          obtain ⟨v1, h1, e1, l1⟩ := ih (by omega) (g+1) (by omega) (by omega) (t+1)
          obtain ⟨v2, h2, e2, l2⟩ := ih (by omega) (g+1+1) (by omega) (by omega) t
          obtain ⟨v3, h3, e3, l3⟩ := ih (by omega) g (by omega) (by omega) t
          obtain ⟨v4, h4, e4, l4⟩ := above_spec _ _ _ (C.right (τ (g+1+1)) (lt _ (by omega)) (τ (g+1+1+1)) (lt _ (by omega))) _ _ _ _ e2
          obtain ⟨v5, h5, e5, l5⟩ := above_spec _ _ _ (C.left (τ g) (lt _ (by omega)) (τ (g+1)) (lt _ (by omega))) _ _ _ _ e3
          have e4' : (C.R (τ (g+1+1))).find (from' t (c (g+1+1))) (from' t (c (g+1+2))) = some (v4, h4) := e4
          rcases st with s | s | s | s | s | ⟨v', h', s, l⟩ | ⟨v', h', s, l⟩ | ⟨v', h', s, l⟩
          · rw [s] at e
            exact valid_spec C.m _ _ (by cases (from' t (c (g+1+1))) 0; exact Q.valid0; exact Q.valid1) _ _ _ (rul (g+1) t) rfl h e
          · omega
          · rw [e1] at s; exact some_none s
          · rw [e4'] at s; exact some_none s
          · rw [e5] at s; exact some_none s
          · rw [e4'] at s; simp only [Option.some.injEq, Prod.mk.injEq] at s; omega
          · rw [e5] at s; simp only [Option.some.injEq, Prod.mk.injEq] at s; omega
          · rw [e1] at s; simp only [Option.some.injEq, Prod.mk.injEq] at s
            rcases l with l | ⟨l, l'⟩
            · omega
            · exact ihh h1 (by omega) (t+1) (by rw [e1, s.1, l])
      intro t
      obtain ⟨v1, h1, e1, l1⟩ := ih (by omega) j (by omega) (by omega) t
      refine ⟨v1, h1, e1, ?_⟩
      rcases Nat.lt_or_ge v v1 with l | l
      · exact l
      · exact (fall h1 t (by rw [e1, Nat.le_antisymm l l1])).elim
  have Q := P C.top (by omega)
  obtain ⟨M, P, hP, per⟩ := pair_repeats C.pos Q.finish Q.depth (c C.top) (c (C.top+1)) fun t => level C.top (Nat.le_refl _) C.top (Nat.le_refl _) (by omega) t
  have at' : ∀ j, (∀ s, M ≤ s → c j (s+P) = c j s) → ∀ t, T + M ≤ t → evol x (t+P) (i+(j:Nat)) = evol x t (i+(j:Nat)) := fun j h t ht => by
    have e : evol x (T+(t-T+P)) (i+(j:Nat)) = evol x (T+(t-T)) (i+(j:Nat)) := h (t-T) (by omega)
    rw [show T+(t-T+P) = t+P by omega, show T+(t-T) = t by omega] at e
    exact e
  have p0 := at' C.top fun s hs => (per s hs).1
  have p1 : ∀ t, T + M ≤ t → evol x (t+P) (i+(C.top:Nat)+1) = evol x t (i+(C.top:Nat)+1) := fun t ht => by
    have := at' (C.top+1) (fun s hs => (per s hs).2) t ht
    rw [show i + ((C.top+1:Nat):Int) = i + (C.top:Nat) + 1 by omega] at this
    exact this
  refine orCol_not_eventuallyPeriodic hlo hzero (i+(C.top:Nat)) ⟨T+M, P, hP, p0⟩ ⟨T+M, P, hP, fun t ht => ?_⟩
  show (evol x (t+P) (i+(C.top:Nat)) || evol x (t+P) (i+(C.top:Nat)+1)) = (evol x t (i+(C.top:Nat)) || evol x t (i+(C.top:Nat)+1))
  rw [p0 t ht, p1 t ht]

/-! ### Reading the trees -/

section
open Lean Elab Command


/-- The next number. Letters are the characters from `#` on without the backslash and the backquote; the first letter tells how many follow. -/
@[inline] meta def letter (s : String) (p : String.Pos.Raw) : Nat :=
  let c := (p.get s).toNat
  if c < 92 then c - 35 else if c < 96 then c - 36 else c - 37

meta partial def number (a b c : Nat) (s : String) (p : String.Pos.Raw) : Nat × String.Pos.Raw :=
  let p1 : String.Pos.Raw := ⟨p.byteIdx + 1⟩
  let x := letter s p
  if x < a then (x, p1) else
  let y := letter s p1
  let p2 : String.Pos.Raw := ⟨p.byteIdx + 2⟩
  if x < a + b then (a + (x - a) * 90 + y, p2) else
  let z := letter s p2
  let p3 : String.Pos.Raw := ⟨p.byteIdx + 3⟩
  if x < a + b + c then (a + b * 90 + ((x - a - b) * 90 + y) * 90 + z, p3) else
  (a + b * 90 + c * (90 * 90) + (((x - a - b - c) * 90 + y) * 90 + z) * 90 + letter s p3, ⟨p.byteIdx + 4⟩)

/-- Reads one tree: 0 is a node with four trees after it, then come the leaves, then the shared trees, counted backwards. -/
meta partial def readTree (ns : Name) (a b c : Nat) (leaf : Array (Expr × Nat × Nat)) (s : String) (lo hi : Array Nat) (p : String.Pos.Raw) :
    Expr × Nat × Nat × String.Pos.Raw :=
  let (n, p) := number a b c s p
  if n = 0 then
    let (t0, l0, h0, p) := readTree ns a b c leaf s lo hi p
    let (t1, l1, h1, p) := readTree ns a b c leaf s lo hi p
    let (t2, l2, h2, p) := readTree ns a b c leaf s lo hi p
    let (t3, l3, h3, p) := readTree ns a b c leaf s lo hi p
    let l := min (min l0 l1) (min l2 l3)
    let h := max (max h0 h1) (max h2 h3)
    (mkApp6 (mkConst ``Tree.B) (mkRawNatLit l) (mkRawNatLit h) t0 t1 t2 t3, l, h, p)
  else if h : n - 1 < leaf.size then
    let (t, l, h) := leaf[n-1]
    (t, l, h, p)
  else
    let k := lo.size - (n - leaf.size)
    (mkConst (ns.str s!"t{k}"), lo[k]!, hi[k]!, p)

/-- `trees a b c "leaves" "…" "…"` defines the trees `t0`, `t1`, … . The kernel checks each definition as usual. -/
elab "trees " a:num b:num c:num l:str ss:str+ : command => do
  let ns ← getCurrNamespace
  let mut leaf : Array (Expr × Nat × Nat) := #[]
  for w in l.getString.splitOn "," do
    match (w.splitOn " ").map String.toNat? with
    | [some v, some h] => leaf := leaf.push (mkApp2 (mkConst ``Tree.F) (mkRawNatLit v) (mkRawNatLit h), if v = 0 then 9999 else v, v)
    | _ => leaf := leaf.push (mkConst ``Tree.D, 9999, 0)
  let mut lo : Array Nat := #[]
  let mut hi : Array Nat := #[]
  for s in ss do
    let s := s.getString
    let mut p : String.Pos.Raw := 0
    while p.byteIdx < s.utf8ByteSize do
      let (e, l, h, q) := readTree ns a.getNat b.getNat c.getNat leaf s lo hi p
      let v : DefinitionVal :=
        { name := ns.str s!"t{lo.size}", levelParams := [], type := mkConst ``Tree, value := e, hints := .abbrev, safety := .safe }
      liftCoreM (addDecl (.defnDecl v))
      lo := lo.push l
      hi := hi.push h
      p := q

end

/-! ### The statement for a band -/

/-- In every configuration with a leftmost black cell, every band of `n` neighboring columns has a column that reads each of the words
`u 0`, …, `u (K-1)` at arbitrarily late ticks. -/
def ReadsIn (n K : Nat) (u : Nat → List Bool) : Prop :=
  ∀ {x : Int → Bool} {lo : Int}, x lo = true → (∀ p, p < lo → x p = false) → ∀ i : Int,
    ∃ j : Nat, j < n ∧ ∀ p, p < K → ∀ T : Nat, ∃ t, T ≤ t ∧ ∀ k, k < (u p).length → evol x (t+k) (i+j) = (u p).getD k false

theorem Types.readsIn {K : Nat} {u : Nat → List Bool} (C : Types K u) : ReadsIn (2 * C.top + 2) K u :=
  fun hlo hzero i => C.column hlo hzero i

theorem ReadsIn.mono {n n' K : Nat} {u : Nat → List Bool} (h : ReadsIn n K u) (le : n ≤ n') : ReadsIn n' K u := fun hlo hzero i =>
  let ⟨j, hj, r⟩ := h hlo hzero i
  ⟨j, Nat.lt_of_lt_of_le hj le, r⟩

end Ruliology.CellularAutomata.Rule30BandWords
