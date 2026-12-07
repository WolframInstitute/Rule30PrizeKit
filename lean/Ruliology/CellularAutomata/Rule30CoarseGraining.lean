module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 cannot be coarse-grained

Israeli and Goldenfeld (Phys. Rev. Lett. 92 (2004) 074105; Phys. Rev. E 73 (2006) 026203) coarse-grain a cellular
automaton in this way. Group the cells in supercells of `N` cells. The value of a supercell after `N` steps is a
function `f` of its value and the values of its two neighbours: the supercell rule (`superRule`). A projection `P`
of the `2 ^ N` supercell values onto a smaller set of coarse states is a coarse-graining if the coarse state of
`f x1 x2 x3` depends only on the coarse states of `x1`, `x2` and `x3`, so that there is a coarse rule `fB` with
`P (f x1 x2 x3) = fB (P x1) (P x2) (P x3)`. The coarse automaton, run on the projected initial condition, then
gives the projection of every `N`-th row of the original one. They found such projections for 240 of the 256
elementary rules, and none for Rule 30. This module proves that Rule 30 has none, at any supercell size and for any
set of coarse states.

* `rule30_no_coarse_graining`: let `P` send the rows of `N` cells to coarse states of any type, and let `fB` be a
  coarse rule with `P (superRule N x1 x2 x3) = fB (P x1) (P x2) (P x3)` for all rows of `N` cells. Then `P` is
  one-to-one on the rows of `N` cells (nothing is coarse-grained) or `P` is constant on them (everything is lost).
* `rule30_congruence_trivial`: the same for equivalence relations. A congruence of the supercell rule
  (`Congruence`: an equivalence relation on the rows of `N` cells that the rule respects in its three arguments)
  is the equality or joins all rows. In the words of universal algebra, the algebra of the rows of `N` cells with
  the supercell rule as its one operation is simple, for every `N`.

Prior work. Israeli and Goldenfeld scanned all projections onto two coarse states for `N ≤ 4`, and for larger
alphabets joined two supercell values and closed up. The sixteen elementary rules they could not coarse-grain are
30, 45, 106, 154 and their mirror images and complements; of these they write that they do not know whether the
failure comes from limited computing power or from something deeper, and that they suspect the former. Dzwinel
and Magiera (*Irreducible elementary cellular automata found*, J. Comput. Sci. 11 (2015) 300-308) search with any
number of coarse states, by closing a pair of supercell values under the supercell rule, up to `N = 7`. They find
a coarse-graining for every elementary rule except these sixteen, observe that the sixteen are the chain-rules of
Wuensche, and state the hypothesis that they cannot be coarse-grained at any size; to confirm it, they write, one
should compute for larger `N` or prove it theoretically. Song and Grochow (*An improved algorithm for
coarse-graining cellular automata*, arXiv:2012.12153) scan the projections onto two coarse states up to `N = 7`
and list as open whether the sixteen rules can be coarse-grained at all, and how to prove that there is no
coarse-graining whatever the supercell size. Hudcová and Mikolov (*Computational hierarchy of elementary cellular
automata*, arXiv:2108.00415) note that coarse-grainings are the congruences of the algebra of the supercell rule;
Hudcová and Krásenský (*Simulation limitations of affine cellular automata*, arXiv:2311.14477) determine the
sub-automata and the congruences of affine automata. This module proves the hypothesis of Dzwinel and
Magiera for Rule 30. A proof for every `N` we did not find in these papers or elsewhere.

The proof. Fix the second and third rows, `E = x2 ++ x3` (the *environment*), and look at the map
`x1 ↦ superRule N x1 x2 x3` (the *left-slot map*). Rule 30 is `left xor (centre or right)`, so the row of `3 N`
cells loses two cells per step in such a way that cell `c` of the image is the first cell, after `N` steps, of the
row that starts at cell `c` of `x1`. It is the colour of that cell, exclusive-or a function of the cells to its
right and of `E` (`topCell_cons`). Rows are therefore read from right to left: the map `G` takes the reversed row
and passes each cell it has read to the environment (`stepsRow_eq_G`, `superRule_eq`).

1. *A group.* The left-slot map is a bijection (`Ginv`, `Ginv_G`, `G_Ginv`) and, for every `k`, the last `k` cells
   of the image depend only on the last `k` cells of the row: it is an automorphism of the binary tree whose root
   is the right end of the row. Its order is a power of two (`order`), so a relation that the left-slot maps
   respect is respected by their inverses (`slot_back`), and by every word in the maps and their inverses
   (`act_iff`). A congruence is such a relation.
2. *Three environments.* Take the white environment, the environment with one black cell in its last place, and
   the one with one black cell in its last place but one. The left edge of the pattern that grows from a black
   cell moves one cell per step and is black (`edge1`), the cell just inside the edge is black whatever lies right
   of the black cell (`edge2`), and a cell whose right neighbour is black does not see the last cell of the
   environment (`seed_blind`). So the second map after the inverse of the first flips the last cell of the
   row and nothing else (`act_wPi`); the third after the inverse of the first flips the last cell, and the cell
   before it when the last cell is white (`act_wMu`). Together they give a word that flips the last cell but one
   exactly when the last cell has a given colour (`act_wKappa`).
3. *Lifting.* The left-slot map on the row without its last cell `σ`, in the environment `σ :: E`, is what the
   left-slot map in the environment `E` does to the rest of a row that ends in `σ` (`G_cons`). So every word for
   the shorter row lifts to a word that acts in the same way on the rows that end in `σ` and keeps their last cell
   (`act_lift`; the word of step 2 for the last cell corrects it before and after each letter).
4. *The key lemma* (`key`). If two rows have the same last `k` cells and differ in the cell before them, a word
   fixes the first row and flips, in the second, the next cell to the left. For `k = 0` this is step 2, and step 3
   carries it to every `k`. Hence a relation as in step 1 that joins these two rows joins the first to every row
   with the same last `k` cells (`below`); the group acts transitively on the rows (`transitive`), so such a
   relation is *the last `k` cells agree* for some `k`.
5. *The third slot* (`third_slot`, `core`). Suppose the congruence joins the rows whose last `k` cells agree,
   `1 ≤ k < N`. Put white rows in the first two slots, and in the third slot the white row and the row with one
   black cell just left of its last `k` cells; these two are joined. The image of the first triple is white. In the
   image of the second, the cell just inside the left edge of the pattern from the black cell is the `k`-th cell
   from the end, and it is black (`edge2`). So the congruence joins the white row to a row that has a black cell
   among its last `k` cells, and by step 4 it joins all rows whose last `k' < k` cells agree. Induction on `k` ends
   with all rows joined.

Only core Lean is used. The fifteen other rules of Israeli and Goldenfeld have the same form up to reflection and
complement, with another quadratic function of the centre and right cells; the proof on paper covers them, this
module is about Rule 30.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CoarseGraining
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen

/-! ### 1. Rows, the supercell rule, congruences -/

/-- One step of Rule 30 on a finite row. Every cell that has both neighbours gets its new colour; the row loses
its two end cells. Cell `i` of the result is the new colour of cell `i + 1`. -/
def stepRow : List Bool → List Bool
  | a :: b :: c :: rest => rule a b c :: stepRow (b :: c :: rest)
  | _ => []

/-- `t` steps of Rule 30 on a finite row (the row loses `2 t` cells). -/
def stepsRow : Nat → List Bool → List Bool
  | 0, w => w
  | t + 1, w => stepsRow t (stepRow w)

/-- The supercell rule of Israeli and Goldenfeld for supercells of `N` cells: the `N` cells under the middle
supercell after `N` steps. -/
def superRule (N : Nat) (x1 x2 x3 : List Bool) : List Bool := stepsRow N (x1 ++ x2 ++ x3)

/-- `R` is a congruence of the supercell rule on rows of `N` cells: an equivalence relation that the rule
respects in its three arguments. The kernel of a coarse-graining projection is one. -/
def Congruence (N : Nat) (R : List Bool → List Bool → Prop) : Prop :=
  (∀ x, x.length = N → R x x) ∧ (∀ x y, R x y → R y x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
  (∀ x1 x2 x3 y1 y2 y3, x1.length = N → x2.length = N → x3.length = N →
    y1.length = N → y2.length = N → y3.length = N →
    R x1 y1 → R x2 y2 → R x3 y3 → R (superRule N x1 x2 x3) (superRule N y1 y2 y3))

/-! ### 2. Rows: lengths, tails, the first cell -/

private theorem xor_xor_cancel (a b : Bool) : xor (xor a b) b = a := by cases a <;> cases b <;> rfl

private theorem rep_snoc {α : Type} (a : α) : ∀ k : Nat, List.replicate (k + 1) a = List.replicate k a ++ [a]
  | 0 => rfl
  | k + 1 => by
    show a :: List.replicate (k + 1) a = a :: (List.replicate k a ++ [a])
    rw [rep_snoc a k]

private theorem rep_add {α : Type} (a : α) (j : Nat) :
    ∀ k : Nat, List.replicate (k + j) a = List.replicate k a ++ List.replicate j a
  | 0 => by simp
  | k + 1 => by
    have h : k + 1 + j = (k + j) + 1 := by omega
    rw [h]
    show a :: List.replicate (k + j) a = a :: (List.replicate k a ++ List.replicate j a)
    rw [rep_add a j k]

private theorem rev_rep {α : Type} (a : α) : ∀ k : Nat, (List.replicate k a).reverse = List.replicate k a
  | 0 => rfl
  | k + 1 => by
    show (a :: List.replicate k a).reverse = List.replicate (k + 1) a
    rw [List.reverse_cons, rev_rep a k, ← rep_snoc]

theorem stepRow_cons3 (a b c : Bool) (rest : List Bool) :
    stepRow (a :: b :: c :: rest) = rule a b c :: stepRow (b :: c :: rest) := rfl

theorem length_stepRow : ∀ w : List Bool, (stepRow w).length = w.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    rw [stepRow_cons3, List.length_cons, length_stepRow (b :: c :: rest)]
    simp only [List.length_cons]
    omega

theorem length_stepsRow : ∀ (t : Nat) (w : List Bool), (stepsRow t w).length = w.length - 2 * t
  | 0, _ => rfl
  | t + 1, w => by
    show (stepsRow t (stepRow w)).length = _
    rw [length_stepsRow t, length_stepRow]
    omega

theorem length_superRule (N : Nat) (x1 x2 x3 : List Bool) (h1 : x1.length = N) (h2 : x2.length = N)
    (h3 : x3.length = N) : (superRule N x1 x2 x3).length = N := by
  unfold superRule
  rw [length_stepsRow, List.length_append, List.length_append, h1, h2, h3]
  omega

private theorem stepRow_tail : ∀ w : List Bool, (stepRow w).tail = stepRow w.tail
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => rfl

private theorem stepsRow_tail : ∀ (t : Nat) (w : List Bool), (stepsRow t w).tail = stepsRow t w.tail
  | 0, _ => rfl
  | t + 1, w => by
    show (stepsRow t (stepRow w)).tail = stepsRow t (stepRow w.tail)
    rw [stepsRow_tail t, stepRow_tail]

/-- The first cell of the row after `t` steps (white if the row is too short). -/
def topCell (t : Nat) (w : List Bool) : Bool := (stepsRow t w).headD false

private theorem stepsRow_cons (t : Nat) (a : Bool) (w : List Bool) (h : 2 * t ≤ w.length) :
    stepsRow t (a :: w) = topCell t (a :: w) :: stepsRow t w := by
  have hl : (stepsRow t (a :: w)).length = (a :: w).length - 2 * t := length_stepsRow t (a :: w)
  have ht : (stepsRow t (a :: w)).tail = stepsRow t w := stepsRow_tail t (a :: w)
  unfold topCell
  cases hs : stepsRow t (a :: w) with
  | nil =>
    rw [hs] at hl
    simp only [List.length_nil, List.length_cons] at hl
    omega
  | cons p q =>
    rw [hs] at ht
    show p :: q = p :: stepsRow t w
    rw [← ht]
    rfl

/-- Rule 30 is linear in the leftmost cell of the cone. -/
private theorem topCell_cons : ∀ (t : Nat) (a : Bool) (w : List Bool), 2 * t ≤ w.length →
    topCell t (a :: w) = xor a (topCell t (false :: w))
  | 0, a, w, _ => by
    show a = xor a false
    cases a <;> rfl
  | t + 1, a, [], h => by simp only [List.length_nil] at h; omega
  | t + 1, a, [_], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | t + 1, a, b :: c :: rest, h => by
    have h' : 2 * t ≤ (stepRow (b :: c :: rest)).length := by
      rw [length_stepRow]
      simp only [List.length_cons] at h ⊢
      omega
    show topCell t (stepRow (a :: b :: c :: rest)) = xor a (topCell t (stepRow (false :: b :: c :: rest)))
    rw [stepRow_cons3, stepRow_cons3, topCell_cons t (rule a b c) _ h', topCell_cons t (rule false b c) _ h']
    generalize topCell t (false :: stepRow (b :: c :: rest)) = X
    cases a <;> cases b <;> cases c <;> cases X <;> rfl

private theorem stepRow_append : ∀ (M S : List Bool), 2 ≤ M.length → ∃ S', stepRow (M ++ S) = stepRow M ++ S'
  | [], _, h => by simp only [List.length_nil] at h; omega
  | [_], _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [a, b], S, _ => ⟨stepRow ([a, b] ++ S), rfl⟩
  | a :: b :: c :: rest, S, _ => by
    obtain ⟨S', hS⟩ := stepRow_append (b :: c :: rest) S (by simp only [List.length_cons]; omega)
    refine ⟨S', ?_⟩
    show stepRow (a :: b :: c :: (rest ++ S)) = rule a b c :: stepRow (b :: c :: rest) ++ S'
    rw [stepRow_cons3]
    show rule a b c :: stepRow ((b :: c :: rest) ++ S) = rule a b c :: (stepRow (b :: c :: rest) ++ S')
    rw [hS]

private theorem stepsRow_append : ∀ (t : Nat) (M S : List Bool), 2 * t ≤ M.length →
    ∃ S', stepsRow t (M ++ S) = stepsRow t M ++ S'
  | 0, _, S, _ => ⟨S, rfl⟩
  | t + 1, M, S, h => by
    obtain ⟨S1, h1⟩ := stepRow_append M S (by omega)
    obtain ⟨S2, h2⟩ := stepsRow_append t (stepRow M) S1 (by rw [length_stepRow]; omega)
    refine ⟨S2, ?_⟩
    show stepsRow t (stepRow (M ++ S)) = stepsRow t (stepRow M) ++ S2
    rw [h1, h2]

/-- The first cell after `t` steps reads only the first `2 t + 1` cells. -/
private theorem topCell_append (t : Nat) (M S : List Bool) (h : 2 * t + 1 ≤ M.length) :
    topCell t (M ++ S) = topCell t M := by
  obtain ⟨S', hS⟩ := stepsRow_append t M S (by omega)
  have hl : (stepsRow t M).length = M.length - 2 * t := length_stepsRow t M
  unfold topCell
  rw [hS]
  cases hs : stepsRow t M with
  | nil =>
    rw [hs] at hl
    simp only [List.length_nil] at hl
    omega
  | cons p q => rfl

/-! ### 3. The left-slot map, read from the cell next to the environment

A row `x` of `n` cells followed by an environment `E` of `2 t` cells gives, after `t` steps, a row of `n` cells.
Cell `c` of it is the first cell, after `t` steps, of the row `x_c … x_{n-1} E`. The map `G t E` computes this
with the row reversed: its argument lists the cells of `x` from the last cell (next to the environment) to the
first, and each cell, once used, joins the environment of the cells before it. -/

/-- The left-slot map on a reversed row. -/
def G (t : Nat) : List Bool → List Bool → List Bool
  | _, [] => []
  | E, a :: xs => topCell t (a :: E) :: G t (a :: E) xs

/-- The colour that the environment `E` adds to the cell next to it. -/
def cbit (t : Nat) (E : List Bool) : Bool := topCell t (false :: E)

/-- The inverse of the left-slot map. -/
def Ginv (t : Nat) : List Bool → List Bool → List Bool
  | _, [] => []
  | E, b :: ys => xor b (cbit t E) :: Ginv t (xor b (cbit t E) :: E) ys

private theorem G_cons (t : Nat) (E : List Bool) (a : Bool) (xs : List Bool) (h : 2 * t ≤ E.length) :
    G t E (a :: xs) = xor a (cbit t E) :: G t (a :: E) xs := by
  show topCell t (a :: E) :: G t (a :: E) xs = _
  rw [topCell_cons t a E h]
  rfl

private theorem length_G (t : Nat) : ∀ (xs E : List Bool), (G t E xs).length = xs.length
  | [], _ => rfl
  | a :: xs, E => by
    show (topCell t (a :: E) :: G t (a :: E) xs).length = (a :: xs).length
    rw [List.length_cons, length_G t xs, List.length_cons]

private theorem length_Ginv (t : Nat) : ∀ (ys E : List Bool), (Ginv t E ys).length = ys.length
  | [], _ => rfl
  | b :: ys, E => by
    show (xor b (cbit t E) :: Ginv t (xor b (cbit t E) :: E) ys).length = (b :: ys).length
    rw [List.length_cons, length_Ginv t ys, List.length_cons]

private theorem G_append (t : Nat) : ∀ (ys zs E : List Bool),
    G t E (ys ++ zs) = G t E ys ++ G t (ys.reverse ++ E) zs
  | [], _, _ => rfl
  | b :: ys, zs, E => by
    show topCell t (b :: E) :: G t (b :: E) (ys ++ zs) =
      (topCell t (b :: E) :: G t (b :: E) ys) ++ G t ((b :: ys).reverse ++ E) zs
    rw [G_append t ys zs (b :: E), List.reverse_cons, List.append_assoc]
    rfl

private theorem G_local (t : Nat) : ∀ (xs L S S' : List Bool), 2 * t ≤ L.length →
    G t (L ++ S) xs = G t (L ++ S') xs
  | [], _, _, _, _ => rfl
  | a :: xs, L, S, S', h => by
    have hL : 2 * t + 1 ≤ (a :: L).length := by simp only [List.length_cons]; omega
    have hL' : 2 * t ≤ (a :: L).length := by omega
    show topCell t ((a :: L) ++ S) :: G t ((a :: L) ++ S) xs = topCell t ((a :: L) ++ S') :: G t ((a :: L) ++ S') xs
    rw [topCell_append t (a :: L) S hL, topCell_append t (a :: L) S' hL, G_local t xs (a :: L) S S' hL']

private theorem cbit_local (t : Nat) (L S S' : List Bool) (h : 2 * t ≤ L.length) :
    cbit t (L ++ S) = cbit t (L ++ S') := by
  have hL : 2 * t + 1 ≤ (false :: L).length := by simp only [List.length_cons]; omega
  show topCell t ((false :: L) ++ S) = topCell t ((false :: L) ++ S')
  rw [topCell_append t (false :: L) S hL, topCell_append t (false :: L) S' hL]

private theorem Ginv_local (t : Nat) : ∀ (ys L S S' : List Bool), 2 * t ≤ L.length →
    Ginv t (L ++ S) ys = Ginv t (L ++ S') ys
  | [], _, _, _, _ => rfl
  | b :: ys, L, S, S', h => by
    have hc := cbit_local t L S S' h
    show xor b (cbit t (L ++ S)) :: Ginv t (xor b (cbit t (L ++ S)) :: (L ++ S)) ys =
      xor b (cbit t (L ++ S')) :: Ginv t (xor b (cbit t (L ++ S')) :: (L ++ S')) ys
    rw [hc]
    have hL' : 2 * t ≤ (xor b (cbit t (L ++ S')) :: L).length := by simp only [List.length_cons]; omega
    have := Ginv_local t ys (xor b (cbit t (L ++ S')) :: L) S S' hL'
    show _ :: Ginv t ((xor b (cbit t (L ++ S')) :: L) ++ S) ys = _ :: Ginv t ((xor b (cbit t (L ++ S')) :: L) ++ S') ys
    rw [this]

private theorem Ginv_G (t : Nat) : ∀ (xs E : List Bool), 2 * t ≤ E.length → Ginv t E (G t E xs) = xs
  | [], _, _ => rfl
  | a :: xs, E, h => by
    rw [G_cons t E a xs h]
    show xor (xor a (cbit t E)) (cbit t E) :: Ginv t (xor (xor a (cbit t E)) (cbit t E) :: E) (G t (a :: E) xs) = a :: xs
    rw [xor_xor_cancel, Ginv_G t xs (a :: E) (by simp only [List.length_cons]; omega)]

private theorem G_Ginv (t : Nat) : ∀ (ys E : List Bool), 2 * t ≤ E.length → G t E (Ginv t E ys) = ys
  | [], _, _ => rfl
  | b :: ys, E, h => by
    show G t E (xor b (cbit t E) :: Ginv t (xor b (cbit t E) :: E) ys) = b :: ys
    rw [G_cons t E _ _ h, xor_xor_cancel,
      G_Ginv t ys (xor b (cbit t E) :: E) (by simp only [List.length_cons]; omega)]

/-- The row after `t` steps, cell by cell. -/
private theorem stepsRow_eq_G (t : Nat) : ∀ (x E : List Bool), E.length = 2 * t →
    stepsRow t (x ++ E) = (G t E x.reverse).reverse
  | [], E, h => by
    have hl : (stepsRow t E).length = E.length - 2 * t := length_stepsRow t E
    rw [h, Nat.sub_self] at hl
    show stepsRow t E = []
    exact List.eq_nil_of_length_eq_zero hl
  | a :: x, E, h => by
    have h1 : 2 * t ≤ (x ++ E).length := by rw [List.length_append]; omega
    show stepsRow t (a :: (x ++ E)) = _
    rw [stepsRow_cons t a (x ++ E) h1, stepsRow_eq_G t x E h, List.reverse_cons, G_append t x.reverse [a] E,
      List.reverse_append, List.reverse_reverse]
    rfl

/-! ### 4. Words of left-slot maps -/

/-- A word of left-slot maps and inverses, applied from the right: a letter `(false, E)` is `G t E`, a letter
`(true, E)` is its inverse. -/
def act (t : Nat) : List (Bool × List Bool) → List Bool → List Bool
  | [], xs => xs
  | (false, E) :: w, xs => G t E (act t w xs)
  | (true, E) :: w, xs => Ginv t E (act t w xs)

/-- Every environment in the word has at least `2 t` cells. -/
def Adm (t : Nat) : List (Bool × List Bool) → Prop
  | [] => True
  | l :: w => 2 * t ≤ l.2.length ∧ Adm t w

private theorem act_append (t : Nat) : ∀ (w1 w2 : List (Bool × List Bool)) (xs : List Bool),
    act t (w1 ++ w2) xs = act t w1 (act t w2 xs)
  | [], _, _ => rfl
  | (false, E) :: w1, w2, xs => by
    show G t E (act t (w1 ++ w2) xs) = G t E (act t w1 (act t w2 xs))
    rw [act_append t w1 w2 xs]
  | (true, E) :: w1, w2, xs => by
    show Ginv t E (act t (w1 ++ w2) xs) = Ginv t E (act t w1 (act t w2 xs))
    rw [act_append t w1 w2 xs]

private theorem adm_append (t : Nat) : ∀ (w1 w2 : List (Bool × List Bool)), Adm t w1 → Adm t w2 → Adm t (w1 ++ w2)
  | [], _, _, h2 => h2
  | _ :: w1, w2, ⟨h, h1⟩, h2 => ⟨h, adm_append t w1 w2 h1 h2⟩

private theorem length_act (t : Nat) : ∀ (w : List (Bool × List Bool)) (xs : List Bool),
    (act t w xs).length = xs.length
  | [], _ => rfl
  | (false, E) :: w, xs => by
    show (G t E (act t w xs)).length = xs.length
    rw [length_G, length_act t w xs]
  | (true, E) :: w, xs => by
    show (Ginv t E (act t w xs)).length = xs.length
    rw [length_Ginv, length_act t w xs]

private theorem act_inj (t : Nat) : ∀ (w : List (Bool × List Bool)), Adm t w → ∀ x y : List Bool,
    act t w x = act t w y → x = y
  | [], _, _, _, h => h
  | (false, E) :: w, ⟨hE, hw⟩, x, y, h => by
    have h1 : Ginv t E (G t E (act t w x)) = Ginv t E (G t E (act t w y)) := congrArg (Ginv t E) h
    rw [Ginv_G t _ E hE, Ginv_G t _ E hE] at h1
    exact act_inj t w hw x y h1
  | (true, E) :: w, ⟨hE, hw⟩, x, y, h => by
    have h1 : G t E (Ginv t E (act t w x)) = G t E (Ginv t E (act t w y)) := congrArg (G t E) h
    rw [G_Ginv t _ E hE, G_Ginv t _ E hE] at h1
    exact act_inj t w hw x y h1

/-! ### 5. Every left-slot map has order a power of two -/

/-- A composition of left-slot maps. -/
def actF (t : Nat) : List (List Bool) → List Bool → List Bool
  | [], xs => xs
  | E :: Es, xs => G t E (actF t Es xs)

def AdmF (t : Nat) : List (List Bool) → Prop
  | [] => True
  | E :: Es => 2 * t ≤ E.length ∧ AdmF t Es

/-- What the composition adds to the cell next to the environment. -/
def cs (t : Nat) : List (List Bool) → Bool
  | [] => false
  | E :: Es => xor (cs t Es) (cbit t E)

/-- The environments that the composition presents to the cells before the first one, when the first cell
has colour `a`. -/
def sec (t : Nat) (a : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | E :: Es => (xor a (cs t Es) :: E) :: sec t a Es

/-- `k` copies of a list. -/
def rep {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, L => L ++ rep k L

private theorem actF_nil (t : Nat) : ∀ Es : List (List Bool), actF t Es [] = []
  | [] => rfl
  | E :: Es => by
    show G t E (actF t Es []) = []
    rw [actF_nil t Es]
    rfl

private theorem length_actF (t : Nat) : ∀ (Es : List (List Bool)) (xs : List Bool), (actF t Es xs).length = xs.length
  | [], _ => rfl
  | E :: Es, xs => by
    show (G t E (actF t Es xs)).length = xs.length
    rw [length_G, length_actF t Es xs]

private theorem actF_append (t : Nat) : ∀ (L1 L2 : List (List Bool)) (xs : List Bool),
    actF t (L1 ++ L2) xs = actF t L1 (actF t L2 xs)
  | [], _, _ => rfl
  | E :: L1, L2, xs => by
    show G t E (actF t (L1 ++ L2) xs) = G t E (actF t L1 (actF t L2 xs))
    rw [actF_append t L1 L2 xs]

private theorem admF_append (t : Nat) : ∀ (L1 L2 : List (List Bool)), AdmF t L1 → AdmF t L2 → AdmF t (L1 ++ L2)
  | [], _, _, h2 => h2
  | _ :: L1, L2, ⟨h, h1⟩, h2 => ⟨h, admF_append t L1 L2 h1 h2⟩

private theorem admF_rep (t : Nat) (L : List (List Bool)) (h : AdmF t L) : ∀ k : Nat, AdmF t (rep k L)
  | 0 => trivial
  | k + 1 => admF_append t L (rep k L) h (admF_rep t L h k)

private theorem cs_append (t : Nat) : ∀ (L1 L2 : List (List Bool)), cs t (L1 ++ L2) = xor (cs t L1) (cs t L2)
  | [], L2 => by
    show cs t L2 = xor false (cs t L2)
    cases cs t L2 <;> rfl
  | E :: L1, L2 => by
    show xor (cs t (L1 ++ L2)) (cbit t E) = xor (xor (cs t L1) (cbit t E)) (cs t L2)
    rw [cs_append t L1 L2]
    cases cs t L1 <;> cases cs t L2 <;> cases cbit t E <;> rfl

private theorem admF_sec (t : Nat) (a : Bool) : ∀ Es : List (List Bool), AdmF t Es → AdmF t (sec t a Es)
  | [], _ => trivial
  | E :: Es, ⟨hE, hEs⟩ => by
    refine ⟨?_, admF_sec t a Es hEs⟩
    show 2 * t ≤ (xor a (cs t Es) :: E).length
    simp only [List.length_cons]
    omega

private theorem actF_cons (t : Nat) (a : Bool) (xs : List Bool) : ∀ Es : List (List Bool), AdmF t Es →
    actF t Es (a :: xs) = xor a (cs t Es) :: actF t (sec t a Es) xs
  | [], _ => by
    show a :: xs = xor a false :: xs
    cases a <;> rfl
  | E :: Es, ⟨hE, hEs⟩ => by
    show G t E (actF t Es (a :: xs)) = xor a (xor (cs t Es) (cbit t E)) :: G t (xor a (cs t Es) :: E) (actF t (sec t a Es) xs)
    rw [actF_cons t a xs Es hEs, G_cons t E _ _ hE]
    cases a <;> cases cs t Es <;> cases cbit t E <;> rfl

private theorem rep_double {α : Type} (L : List α) : ∀ k : Nat, rep (2 * k) L = rep k (L ++ L)
  | 0 => rfl
  | k + 1 => by
    show L ++ (L ++ rep (2 * k) L) = (L ++ L) ++ rep k (L ++ L)
    rw [rep_double L k, List.append_assoc]

private theorem rep_succ' {α : Type} (L : List α) : ∀ k : Nat, rep (k + 1) L = rep k L ++ L
  | 0 => by
    show L ++ [] = [] ++ L
    simp
  | k + 1 => by
    show L ++ rep (k + 1) L = (L ++ rep k L) ++ L
    rw [rep_succ' L k, List.append_assoc]

private theorem actF_fix (t : Nat) (D : List (List Bool)) (hD : AdmF t D) (hc : cs t D = false) (a : Bool) :
    ∀ (k : Nat) (ys : List Bool), actF t (rep k D) (a :: ys) = a :: actF t (rep k (sec t a D)) ys
  | 0, _ => rfl
  | k + 1, ys => by
    show actF t (D ++ rep k D) (a :: ys) = a :: actF t (sec t a D ++ rep k (sec t a D)) ys
    rw [actF_append, actF_fix t D hD hc a k ys, actF_cons t a _ D hD, hc, actF_append]
    cases a <;> rfl

/-- A composition of left-slot maps on rows of `n` cells, repeated `2 ^ n` times, is the identity. -/
private theorem order (t : Nat) : ∀ (n : Nat) (Es : List (List Bool)), AdmF t Es → ∀ xs : List Bool,
    xs.length = n → actF t (rep (2 ^ n) Es) xs = xs
  | 0, Es, _, xs, h => by
    have : xs = [] := List.eq_nil_of_length_eq_zero h
    rw [this]
    exact actF_nil t _
  | n + 1, Es, hEs, [], h => by simp only [List.length_nil] at h; omega
  | n + 1, Es, hEs, a :: xs, h => by
    have hD : AdmF t (Es ++ Es) := admF_append t Es Es hEs hEs
    have hc : cs t (Es ++ Es) = false := by
      rw [cs_append]
      cases cs t Es <;> rfl
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2, rep_double, actF_fix t (Es ++ Es) hD hc a (2 ^ n) xs,
      order t n (sec t a (Es ++ Es)) (admF_sec t a _ hD) xs (by simp only [List.length_cons] at h; omega)]

/-! ### 6. Relations that the left-slot maps respect -/

/-- `Q` is an equivalence relation on reversed rows of `n` cells that every left-slot map of `s + 1` steps
respects. -/
structure SlotInv (s n : Nat) (Q : List Bool → List Bool → Prop) : Prop where
  refl : ∀ x, x.length = n → Q x x
  symm : ∀ x y, Q x y → Q y x
  trans : ∀ x y z, Q x y → Q y z → Q x z
  slot : ∀ E, 2 * (s + 1) ≤ E.length → ∀ x y, x.length = n → y.length = n → Q x y →
    Q (G (s + 1) E x) (G (s + 1) E y)

private theorem slot_actF {s n : Nat} {Q : List Bool → List Bool → Prop} (hQ : SlotInv s n Q) :
    ∀ Es : List (List Bool), AdmF (s + 1) Es → ∀ x y : List Bool, x.length = n → y.length = n → Q x y →
      Q (actF (s + 1) Es x) (actF (s + 1) Es y)
  | [], _, _, _, _, _, h => h
  | E :: Es, ⟨hE, hEs⟩, x, y, hx, hy, h =>
    hQ.slot E hE _ _ (by rw [length_actF]; exact hx) (by rw [length_actF]; exact hy)
      (slot_actF hQ Es hEs x y hx hy h)

/-- The inverse of a left-slot map respects the relation too. -/
private theorem slot_back {s n : Nat} {Q : List Bool → List Bool → Prop} (hQ : SlotInv s n Q)
    (E : List Bool) (hE : 2 * (s + 1) ≤ E.length) (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (h : Q (G (s + 1) E x) (G (s + 1) E y)) : Q x y := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
  have hadm : AdmF (s + 1) [E] := ⟨hE, trivial⟩
  have key : ∀ z : List Bool, z.length = n → actF (s + 1) (rep m [E]) (G (s + 1) E z) = z := by
    intro z hz
    have h1 := order (s + 1) n [E] hadm z hz
    rw [hm, rep_succ', actF_append] at h1
    exact h1
  have h2 := slot_actF hQ (rep m [E]) (admF_rep (s + 1) [E] hadm m) _ _
    (by rw [length_G]; exact hx) (by rw [length_G]; exact hy) h
  rw [key x hx, key y hy] at h2
  exact h2

private theorem act_iff {s n : Nat} {Q : List Bool → List Bool → Prop} (hQ : SlotInv s n Q) :
    ∀ w : List (Bool × List Bool), Adm (s + 1) w → ∀ x y : List Bool, x.length = n → y.length = n →
      (Q x y ↔ Q (act (s + 1) w x) (act (s + 1) w y))
  | [], _, _, _, _, _ => Iff.rfl
  | (false, E) :: w, ⟨hE, hw⟩, x, y, hx, hy => by
    have ih := act_iff hQ w hw x y hx hy
    have lx : (act (s + 1) w x).length = n := by rw [length_act]; exact hx
    have ly : (act (s + 1) w y).length = n := by rw [length_act]; exact hy
    exact ⟨fun h => hQ.slot E hE _ _ lx ly (ih.mp h), fun h => ih.mpr (slot_back hQ E hE _ _ lx ly h)⟩
  | (true, E) :: w, ⟨hE, hw⟩, x, y, hx, hy => by
    have ih := act_iff hQ w hw x y hx hy
    have lx : (act (s + 1) w x).length = n := by rw [length_act]; exact hx
    have ly : (act (s + 1) w y).length = n := by rw [length_act]; exact hy
    have lx' : (Ginv (s + 1) E (act (s + 1) w x)).length = n := by rw [length_Ginv]; exact lx
    have ly' : (Ginv (s + 1) E (act (s + 1) w y)).length = n := by rw [length_Ginv]; exact ly
    constructor
    · intro h
      have h1 := ih.mp h
      apply slot_back hQ E hE _ _ lx' ly'
      rw [G_Ginv (s + 1) _ E hE, G_Ginv (s + 1) _ E hE]
      exact h1
    · intro h
      apply ih.mpr
      have h1 := hQ.slot E hE _ _ lx' ly' h
      rw [G_Ginv (s + 1) _ E hE, G_Ginv (s + 1) _ E hE] at h1
      exact h1

/-! ### 7. Three environments: all white, a black cell at the end, a black cell one before the end -/

private theorem stepRow_zeros_append : ∀ (k : Nat) (S : List Bool),
    stepRow (List.replicate (k + 2) false ++ S) = List.replicate k false ++ stepRow (false :: false :: S)
  | 0, _ => rfl
  | k + 1, S => by
    show stepRow (false :: false :: false :: (List.replicate k false ++ S)) =
      false :: (List.replicate k false ++ stepRow (false :: false :: S))
    rw [stepRow_cons3]
    show rule false false false :: stepRow (List.replicate (k + 2) false ++ S) = _
    rw [stepRow_zeros_append k S]
    rfl

private theorem stepRow_zeros : ∀ k : Nat, stepRow (List.replicate k false) = List.replicate (k - 2) false
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have h := stepRow_zeros_append k []
    rw [List.append_nil] at h
    rw [h]
    show List.replicate k false ++ [] = List.replicate (k + 2 - 2) false
    rw [List.append_nil, Nat.add_sub_cancel]

private theorem stepsRow_zeros : ∀ (t k : Nat), stepsRow t (List.replicate k false) = List.replicate (k - 2 * t) false
  | 0, _ => rfl
  | t + 1, k => by
    show stepsRow t (stepRow (List.replicate k false)) = _
    rw [stepRow_zeros, stepsRow_zeros t]
    congr 1
    omega

private theorem topCell_zeros (t k : Nat) : topCell t (List.replicate k false) = false := by
  unfold topCell
  rw [stepsRow_zeros]
  generalize k - 2 * t = m
  cases m <;> rfl

private theorem edge1 : ∀ s : Nat, stepsRow (s + 1) (List.replicate (2 * s + 2) false ++ [true]) = [true]
  | 0 => rfl
  | s + 1 => by
    show stepsRow (s + 1) (stepRow (List.replicate (2 * s + 2 + 2) false ++ [true])) = [true]
    rw [stepRow_zeros_append (2 * s + 2) [true]]
    exact edge1 s

private theorem edge2 : ∀ (s : Nat) (q : Bool),
    stepsRow (s + 1) (List.replicate (2 * s + 1) false ++ [true, q]) = [true]
  | 0, q => by cases q <;> rfl
  | s + 1, q => by
    show stepsRow (s + 1) (stepRow (List.replicate (2 * s + 1 + 2) false ++ [true, q])) = [true]
    rw [stepRow_zeros_append (2 * s + 1) [true, q]]
    have h : stepRow [false, false, true, q] = [true, true] := by cases q <;> rfl
    rw [h]
    exact edge2 s true

private theorem stepRow_ptrue (p q : Bool) (k : Nat) :
    stepRow (p :: true :: (List.replicate (k + 2) false ++ [q])) = (!p) :: true :: (List.replicate k false ++ [q]) := by
  show stepRow (p :: true :: false :: (List.replicate (k + 1) false ++ [q])) = _
  rw [stepRow_cons3]
  show rule p true false :: stepRow (true :: false :: false :: (List.replicate k false ++ [q])) = _
  rw [stepRow_cons3]
  show rule p true false :: rule true false false :: stepRow (List.replicate (k + 2) false ++ [q]) = _
  rw [stepRow_zeros_append k [q]]
  cases p <;> cases q <;> rfl

private theorem seed_blind : ∀ (s : Nat) (p : Bool),
    stepsRow (s + 1) (p :: true :: (List.replicate (2 * s) false ++ [true])) =
    stepsRow (s + 1) (p :: true :: (List.replicate (2 * s) false ++ [false]))
  | 0, p => by cases p <;> rfl
  | s + 1, p => by
    show stepsRow (s + 1) (stepRow (p :: true :: (List.replicate (2 * s + 2) false ++ [true]))) =
      stepsRow (s + 1) (stepRow (p :: true :: (List.replicate (2 * s + 2) false ++ [false])))
    rw [stepRow_ptrue, stepRow_ptrue]
    exact seed_blind s (!p)

/-- The white environment. -/
def zeroEnv (s : Nat) : List Bool := List.replicate (2 * s + 2) false

/-- A black cell in the last place of the environment. -/
def seedEnv (s : Nat) : List Bool := List.replicate (2 * s + 1) false ++ [true]

/-- A black cell in the last place but one. -/
def seedEnv2 (s : Nat) : List Bool := List.replicate (2 * s) false ++ [true, false]

private theorem length_zeroEnv (s : Nat) : (zeroEnv s).length = 2 * (s + 1) := by
  unfold zeroEnv
  rw [List.length_replicate]
  omega

private theorem length_seedEnv (s : Nat) : (seedEnv s).length = 2 * (s + 1) := by
  unfold seedEnv
  rw [List.length_append, List.length_replicate]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem length_seedEnv2 (s : Nat) : (seedEnv2 s).length = 2 * (s + 1) := by
  unfold seedEnv2
  rw [List.length_append, List.length_replicate]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem cbit_zeros (t k : Nat) : cbit t (List.replicate k false) = false :=
  topCell_zeros t (k + 1)

private theorem cbit_seed (s : Nat) : cbit (s + 1) (seedEnv s) = true := by
  show topCell (s + 1) (List.replicate (2 * s + 2) false ++ [true]) = true
  unfold topCell
  rw [edge1]
  rfl

private theorem cbit_seed2 (s : Nat) : cbit (s + 1) (seedEnv2 s) = true := by
  show topCell (s + 1) (List.replicate (2 * s + 1) false ++ [true, false]) = true
  unfold topCell
  rw [edge2]
  rfl

private theorem zeroEnv_split (s : Nat) : zeroEnv s = List.replicate (2 * s) false ++ [false, false] := by
  unfold zeroEnv
  exact rep_add false 2 (2 * s)

private theorem zeroEnv_snoc (s : Nat) : zeroEnv s = List.replicate (2 * s + 1) false ++ [false] := by
  unfold zeroEnv
  exact rep_snoc false (2 * s + 1)

/-- With a black cell one before the end, the cell next to the environment sees the change exactly when it is
white. -/
private theorem cbit_cons_seed2 (s : Nat) (a : Bool) :
    cbit (s + 1) (a :: seedEnv2 s) = xor (cbit (s + 1) (a :: zeroEnv s)) (!a) := by
  have e1 : false :: a :: seedEnv2 s = (false :: a :: (List.replicate (2 * s) false ++ [true])) ++ [false] := by
    unfold seedEnv2
    simp
  have e2 : false :: a :: zeroEnv s = (false :: a :: (List.replicate (2 * s) false ++ [false])) ++ [false] := by
    rw [zeroEnv_split]
    simp
  have l1 : 2 * (s + 1) + 1 ≤ (false :: a :: (List.replicate (2 * s) false ++ [true])).length := by
    simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  have l2 : 2 * (s + 1) + 1 ≤ (false :: a :: (List.replicate (2 * s) false ++ [false])).length := by
    simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  have h1 : cbit (s + 1) (a :: seedEnv2 s) = topCell (s + 1) (false :: a :: (List.replicate (2 * s) false ++ [true])) := by
    show topCell (s + 1) (false :: a :: seedEnv2 s) = _
    rw [e1, topCell_append _ _ _ l1]
  have h2 : cbit (s + 1) (a :: zeroEnv s) = topCell (s + 1) (false :: a :: (List.replicate (2 * s) false ++ [false])) := by
    show topCell (s + 1) (false :: a :: zeroEnv s) = _
    rw [e2, topCell_append _ _ _ l2]
  rw [h1, h2]
  cases a with
  | false =>
    have h3 : topCell (s + 1) (false :: false :: (List.replicate (2 * s) false ++ [true])) = true := by
      show topCell (s + 1) (List.replicate (2 * s + 2) false ++ [true]) = true
      unfold topCell
      rw [edge1]
      rfl
    have h4 : topCell (s + 1) (false :: false :: (List.replicate (2 * s) false ++ [false])) = false := by
      have : false :: false :: (List.replicate (2 * s) false ++ [false]) = List.replicate (2 * s + 3) false := by
        exact (rep_snoc false (2 * s + 2)).symm
      rw [this]
      exact topCell_zeros _ _
    rw [h3, h4]
    rfl
  | true =>
    unfold topCell
    rw [seed_blind s false]
    cases (stepsRow (s + 1) (false :: true :: (List.replicate (2 * s) false ++ [false]))).headD false <;> rfl

/-- The word that flips the cell next to the environment and nothing else. -/
def wPi (s : Nat) : List (Bool × List Bool) := [(false, seedEnv s), (true, zeroEnv s)]

private theorem adm_wPi (s : Nat) : Adm (s + 1) (wPi s) :=
  ⟨Nat.le_of_eq (length_seedEnv s).symm, Nat.le_of_eq (length_zeroEnv s).symm, trivial⟩

private theorem act_wPi (s : Nat) (a : Bool) (xs : List Bool) : act (s + 1) (wPi s) (a :: xs) = (!a) :: xs := by
  have hz : 2 * (s + 1) ≤ (zeroEnv s).length := Nat.le_of_eq (length_zeroEnv s).symm
  have hp : 2 * (s + 1) ≤ (seedEnv s).length := Nat.le_of_eq (length_seedEnv s).symm
  have hcz : cbit (s + 1) (zeroEnv s) = false := cbit_zeros _ _
  show G (s + 1) (seedEnv s) (Ginv (s + 1) (zeroEnv s) (a :: xs)) = (!a) :: xs
  have h1 : Ginv (s + 1) (zeroEnv s) (a :: xs) = a :: Ginv (s + 1) (a :: zeroEnv s) xs := by
    show xor a (cbit (s + 1) (zeroEnv s)) :: Ginv (s + 1) (xor a (cbit (s + 1) (zeroEnv s)) :: zeroEnv s) xs = _
    rw [hcz]
    cases a <;> rfl
  rw [h1, G_cons _ _ _ _ hp, cbit_seed]
  have hL : 2 * (s + 1) ≤ (a :: List.replicate (2 * s + 1) false).length := by
    simp only [List.length_cons, List.length_replicate]
    omega
  have h2 : G (s + 1) (a :: seedEnv s) (Ginv (s + 1) (a :: zeroEnv s) xs) =
      G (s + 1) (a :: zeroEnv s) (Ginv (s + 1) (a :: zeroEnv s) xs) := by
    rw [zeroEnv_snoc]
    exact G_local (s + 1) _ (a :: List.replicate (2 * s + 1) false) [true] [false] hL
  rw [h2, G_Ginv _ _ _ (by simp only [List.length_cons]; omega)]
  cases a <;> rfl

/-- The word that flips the cell next to the environment and, when that cell was white, the cell before it. -/
def wMu (s : Nat) : List (Bool × List Bool) := [(false, seedEnv2 s), (true, zeroEnv s)]

private theorem adm_wMu (s : Nat) : Adm (s + 1) (wMu s) :=
  ⟨Nat.le_of_eq (length_seedEnv2 s).symm, Nat.le_of_eq (length_zeroEnv s).symm, trivial⟩

private theorem act_wMu (s : Nat) (a b : Bool) (xs : List Bool) :
    act (s + 1) (wMu s) (a :: b :: xs) = (!a) :: xor b (!a) :: xs := by
  have hz : 2 * (s + 1) ≤ (zeroEnv s).length := Nat.le_of_eq (length_zeroEnv s).symm
  have hk : 2 * (s + 1) ≤ (seedEnv2 s).length := Nat.le_of_eq (length_seedEnv2 s).symm
  have hcz : cbit (s + 1) (zeroEnv s) = false := cbit_zeros _ _
  show G (s + 1) (seedEnv2 s) (Ginv (s + 1) (zeroEnv s) (a :: b :: xs)) = _
  have h1 : Ginv (s + 1) (zeroEnv s) (a :: b :: xs) =
      a :: xor b (cbit (s + 1) (a :: zeroEnv s)) ::
        Ginv (s + 1) (xor b (cbit (s + 1) (a :: zeroEnv s)) :: a :: zeroEnv s) xs := by
    show xor a (cbit (s + 1) (zeroEnv s)) :: Ginv (s + 1) (xor a (cbit (s + 1) (zeroEnv s)) :: zeroEnv s) (b :: xs) = _
    rw [hcz]
    cases a <;> rfl
  rw [h1, G_cons _ _ _ _ hk, cbit_seed2,
    G_cons _ (a :: seedEnv2 s) _ _ (by simp only [List.length_cons]; omega), cbit_cons_seed2]
  generalize cbit (s + 1) (a :: zeroEnv s) = cz
  have hL : 2 * (s + 1) ≤ (xor b cz :: a :: List.replicate (2 * s) false).length := by
    simp only [List.length_cons, List.length_replicate]
    omega
  have h2 : G (s + 1) (xor b cz :: a :: seedEnv2 s) (Ginv (s + 1) (xor b cz :: a :: zeroEnv s) xs) =
      G (s + 1) (xor b cz :: a :: zeroEnv s) (Ginv (s + 1) (xor b cz :: a :: zeroEnv s) xs) := by
    rw [zeroEnv_split]
    exact G_local (s + 1) _ (xor b cz :: a :: List.replicate (2 * s) false) [true, false] [false, false] hL
  rw [h2, G_Ginv _ _ _ (by simp only [List.length_cons]; omega)]
  cases a <;> cases b <;> cases cz <;> rfl

/-- The word that flips the second cell from the environment when the cell next to the environment has
colour `e`, and changes nothing else. -/
def wKappa (s : Nat) (e : Bool) : List (Bool × List Bool) :=
  if e then wPi s ++ ((wPi s ++ wMu s) ++ wPi s) else wPi s ++ wMu s

private theorem adm_wKappa (s : Nat) (e : Bool) : Adm (s + 1) (wKappa s e) := by
  cases e
  · exact adm_append _ _ _ (adm_wPi s) (adm_wMu s)
  · exact adm_append _ _ _ (adm_wPi s) (adm_append _ _ _ (adm_append _ _ _ (adm_wPi s) (adm_wMu s)) (adm_wPi s))

private theorem act_wKappa (s : Nat) (e a b : Bool) (xs : List Bool) :
    act (s + 1) (wKappa s e) (a :: b :: xs) = a :: xor b (a == e) :: xs := by
  cases e
  · show act (s + 1) (wPi s ++ wMu s) (a :: b :: xs) = _
    rw [act_append, act_wMu, act_wPi]
    cases a <;> cases b <;> rfl
  · show act (s + 1) (wPi s ++ ((wPi s ++ wMu s) ++ wPi s)) (a :: b :: xs) = _
    rw [act_append, act_append, act_append, act_wPi, act_wMu, act_wPi, act_wPi]
    cases a <;> cases b <;> rfl

/-! ### 8. Lifting a word one cell down -/

/-- `wPi` or the empty word. -/
def pw (s : Nat) (b : Bool) : List (Bool × List Bool) := if b then wPi s else []

private theorem adm_pw (s : Nat) (b : Bool) : Adm (s + 1) (pw s b) := by
  cases b
  · exact trivial
  · exact adm_wPi s

private theorem act_pw (s : Nat) (b a : Bool) (xs : List Bool) : act (s + 1) (pw s b) (a :: xs) = xor a b :: xs := by
  cases b
  · show a :: xs = xor a false :: xs
    cases a <;> rfl
  · show act (s + 1) (wPi s) (a :: xs) = xor a true :: xs
    rw [act_wPi]
    cases a <;> rfl

/-- The first cell of an environment, padded so that it has one. -/
def hd (E : List Bool) : Bool := (E ++ [false]).headD false

/-- The rest of the padded environment. -/
def tl (E : List Bool) : List Bool := (E ++ [false]).tail

private theorem pad_eq : ∀ E : List Bool, E ++ [false] = hd E :: tl E
  | [] => rfl
  | _ :: _ => rfl

private theorem length_tl (E : List Bool) : (tl E).length = E.length := by
  have h : (E ++ [false]).length = (hd E :: tl E).length := congrArg List.length (pad_eq E)
  rw [List.length_append, List.length_cons] at h
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- A letter for the cells before the first one, turned into a word for the whole row that leaves the first
cell at colour `σ`. -/
def liftL (s : Nat) (σ : Bool) : Bool × List Bool → List (Bool × List Bool)
  | (false, E) => pw s (xor σ (xor (hd E) (cbit (s + 1) (tl E)))) ++ ((false, tl E) :: pw s (xor σ (hd E)))
  | (true, E) => pw s (xor σ (hd E)) ++ ((true, tl E) :: pw s (xor σ (xor (hd E) (cbit (s + 1) (tl E)))))

/-- A word for the cells before the first one, turned into a word for the whole row. -/
def lift (s : Nat) (σ : Bool) : List (Bool × List Bool) → List (Bool × List Bool)
  | [] => []
  | l :: w => liftL s σ l ++ lift s σ w

private theorem adm_lift (s : Nat) (σ : Bool) : ∀ w : List (Bool × List Bool), Adm (s + 1) w → Adm (s + 1) (lift s σ w)
  | [], _ => trivial
  | (false, E) :: w, ⟨hE, hw⟩ => by
    have hE' : 2 * (s + 1) ≤ E.length := hE
    have ht : 2 * (s + 1) ≤ (tl E).length := by rw [length_tl]; exact hE'
    exact adm_append _ _ _ (adm_append _ _ _ (adm_pw s _) ⟨ht, adm_pw s _⟩) (adm_lift s σ w hw)
  | (true, E) :: w, ⟨hE, hw⟩ => by
    have hE' : 2 * (s + 1) ≤ E.length := hE
    have ht : 2 * (s + 1) ≤ (tl E).length := by rw [length_tl]; exact hE'
    exact adm_append _ _ _ (adm_append _ _ _ (adm_pw s _) ⟨ht, adm_pw s _⟩) (adm_lift s σ w hw)

private theorem act_lift (s : Nat) (σ : Bool) : ∀ (w : List (Bool × List Bool)), Adm (s + 1) w →
    ∀ xs : List Bool, act (s + 1) (lift s σ w) (σ :: xs) = σ :: act (s + 1) w xs
  | [], _, _ => rfl
  | (false, E) :: w, ⟨hE, hw⟩, xs => by
    have hE' : 2 * (s + 1) ≤ E.length := hE
    have ht : 2 * (s + 1) ≤ (tl E).length := by rw [length_tl]; exact hE'
    show act (s + 1) ((pw s (xor σ (xor (hd E) (cbit (s + 1) (tl E)))) ++ ((false, tl E) :: pw s (xor σ (hd E)))) ++
      lift s σ w) (σ :: xs) = σ :: G (s + 1) E (act (s + 1) w xs)
    rw [act_append, act_lift s σ w hw xs, act_append]
    show act (s + 1) (pw s _) (G (s + 1) (tl E) (act (s + 1) (pw s (xor σ (hd E))) (σ :: act (s + 1) w xs))) = _
    rw [act_pw, G_cons _ _ _ _ ht, act_pw]
    have h1 : G (s + 1) (xor σ (xor σ (hd E)) :: tl E) (act (s + 1) w xs) = G (s + 1) E (act (s + 1) w xs) := by
      have e : xor σ (xor σ (hd E)) = hd E := by cases σ <;> cases hd E <;> rfl
      rw [e, ← pad_eq E]
      have := G_local (s + 1) (act (s + 1) w xs) E [false] [] hE'
      rw [List.append_nil] at this
      exact this
    rw [h1]
    cases σ <;> cases hd E <;> cases cbit (s + 1) (tl E) <;> rfl
  | (true, E) :: w, ⟨hE, hw⟩, xs => by
    have hE' : 2 * (s + 1) ≤ E.length := hE
    have ht : 2 * (s + 1) ≤ (tl E).length := by rw [length_tl]; exact hE'
    show act (s + 1) ((pw s (xor σ (hd E)) ++ ((true, tl E) :: pw s (xor σ (xor (hd E) (cbit (s + 1) (tl E)))))) ++
      lift s σ w) (σ :: xs) = σ :: Ginv (s + 1) E (act (s + 1) w xs)
    rw [act_append, act_lift s σ w hw xs, act_append]
    show act (s + 1) (pw s _) (Ginv (s + 1) (tl E)
      (act (s + 1) (pw s (xor σ (xor (hd E) (cbit (s + 1) (tl E))))) (σ :: act (s + 1) w xs))) = _
    rw [act_pw]
    show act (s + 1) (pw s (xor σ (hd E)))
      (xor (xor σ (xor σ (xor (hd E) (cbit (s + 1) (tl E))))) (cbit (s + 1) (tl E)) ::
        Ginv (s + 1) (xor (xor σ (xor σ (xor (hd E) (cbit (s + 1) (tl E))))) (cbit (s + 1) (tl E)) :: tl E)
          (act (s + 1) w xs)) = _
    have e : xor (xor σ (xor σ (xor (hd E) (cbit (s + 1) (tl E))))) (cbit (s + 1) (tl E)) = hd E := by
      cases σ <;> cases hd E <;> cases cbit (s + 1) (tl E) <;> rfl
    rw [e, act_pw, ← pad_eq E]
    have h1 := Ginv_local (s + 1) (act (s + 1) w xs) E [false] [] hE'
    rw [List.append_nil] at h1
    rw [h1]
    cases σ <;> cases hd E <;> rfl

/-- Two rows that first differ at some cell, each with at least one more cell before it: some word fixes the
first row and flips, in the second, exactly the cell before the one where they differ. -/
private theorem key (s : Nat) (b1 b2 : Bool) (hb : b1 ≠ b2) (cu c : Bool) (tu tv : List Bool) :
    ∀ pre : List Bool, ∃ w : List (Bool × List Bool), Adm (s + 1) w ∧
      act (s + 1) w (pre ++ b1 :: cu :: tu) = pre ++ b1 :: cu :: tu ∧
      act (s + 1) w (pre ++ b2 :: c :: tv) = pre ++ b2 :: (!c) :: tv
  | [] => by
    refine ⟨wKappa s b2, adm_wKappa s b2, ?_, ?_⟩
    · show act (s + 1) (wKappa s b2) (b1 :: cu :: tu) = b1 :: cu :: tu
      rw [act_wKappa]
      cases b1 <;> cases b2 <;> cases cu <;> first | rfl | exact absurd rfl hb
    · show act (s + 1) (wKappa s b2) (b2 :: c :: tv) = b2 :: (!c) :: tv
      rw [act_wKappa]
      cases b2 <;> cases c <;> rfl
  | σ :: pre => by
    obtain ⟨w, hw, h1, h2⟩ := key s b1 b2 hb cu c tu tv pre
    refine ⟨lift s σ w, adm_lift s σ w hw, ?_, ?_⟩
    · show act (s + 1) (lift s σ w) (σ :: (pre ++ b1 :: cu :: tu)) = σ :: (pre ++ b1 :: cu :: tu)
      rw [act_lift s σ w hw, h1]
    · show act (s + 1) (lift s σ w) (σ :: (pre ++ b2 :: c :: tv)) = σ :: (pre ++ b2 :: (!c) :: tv)
      rw [act_lift s σ w hw, h2]

/-- The words act transitively on rows of each length. -/
private theorem transitive (s : Nat) : ∀ x y : List Bool, x.length = y.length →
    ∃ w : List (Bool × List Bool), Adm (s + 1) w ∧ act (s + 1) w x = y
  | [], [], _ => ⟨[], trivial, rfl⟩
  | [], _ :: _, h => by simp only [List.length_nil, List.length_cons] at h; omega
  | _ :: _, [], h => by simp only [List.length_nil, List.length_cons] at h; omega
  | a :: xs, b :: ys, h => by
    obtain ⟨w, hw, h1⟩ := transitive s xs ys (by simp only [List.length_cons] at h; omega)
    refine ⟨pw s (xor a b) ++ lift s a w, adm_append _ _ _ (adm_pw s _) (adm_lift s a w hw), ?_⟩
    rw [act_append, act_lift s a w hw, h1, act_pw]
    cases a <;> cases b <;> rfl

/-! ### 9. An invariant relation that joins two rows joins everything below the cell where they differ -/

private theorem below_one {s n : Nat} {Q : List Bool → List Bool → Prop} (hQ : SlotInv s n Q) :
    ∀ (m : Nat) (pre : List Bool) (b1 b2 : Bool) (tu tv : List Bool), b1 ≠ b2 → tu.length = m → tv.length = m →
      pre.length + 1 + m = n → Q (pre ++ b1 :: tu) (pre ++ b2 :: tv) →
      ∀ t' : List Bool, t'.length = m → Q (pre ++ b2 :: tv) (pre ++ b2 :: t')
  | 0, pre, b1, b2, tu, tv, _, _, hv, hn, _, t', ht' => by
    have e1 : tv = [] := List.eq_nil_of_length_eq_zero hv
    have e2 : t' = [] := List.eq_nil_of_length_eq_zero ht'
    rw [e1, e2]
    apply hQ.refl
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  | m + 1, pre, b1, b2, cu :: tu, c :: tv, hb, hu, hv, hn, h, t', ht' => by
    have hu' : tu.length = m := by simp only [List.length_cons] at hu; omega
    have hv' : tv.length = m := by simp only [List.length_cons] at hv; omega
    have lenu : (pre ++ b1 :: cu :: tu).length = n := by
      rw [List.length_append]; simp only [List.length_cons]; omega
    have lenv : (pre ++ b2 :: c :: tv).length = n := by
      rw [List.length_append]; simp only [List.length_cons]; omega
    obtain ⟨w, hw, h1, h2⟩ := key s b1 b2 hb cu c tu tv pre
    have h3 := (act_iff hQ w hw _ _ lenu lenv).mp h
    rw [h1, h2] at h3
    -- the second row and the same row with its next cell flipped
    have hvv : Q (pre ++ b2 :: c :: tv) (pre ++ b2 :: (!c) :: tv) := hQ.trans _ _ _ (hQ.symm _ _ h) h3
    have e : ∀ (z : Bool) (r : List Bool), pre ++ b2 :: z :: r = (pre ++ [b2]) ++ z :: r := by
      intro z r
      rw [List.append_assoc]
      rfl
    have hpre : (pre ++ [b2]).length + 1 + m = n := by
      rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
    have hne : c ≠ !c := by cases c <;> exact Bool.noConfusion
    have hvv' : Q ((pre ++ [b2]) ++ c :: tv) ((pre ++ [b2]) ++ (!c) :: tv) := by
      rw [← e, ← e]; exact hvv
    have A := below_one hQ m (pre ++ [b2]) c (!c) tv tv hne hv' hv' hpre hvv'
    have B := below_one hQ m (pre ++ [b2]) (!c) c tv tv (fun h => hne h.symm) hv' hv' hpre (hQ.symm _ _ hvv')
    match t', ht' with
    | c1 :: t1, ht1 =>
      have ht1' : t1.length = m := by simp only [List.length_cons] at ht1; omega
      by_cases hc : c1 = c
      · rw [hc, e c tv, e c t1]
        exact B t1 ht1'
      · have hc' : c1 = !c := by cases c1 <;> cases c <;> first | rfl | exact absurd rfl hc
        rw [hc', e c tv, e (!c) t1]
        exact hQ.trans _ _ _ hvv' (A t1 ht1')
  | m + 1, _, _, _, [], _, _, hu, _, _, _, _, _ => by simp only [List.length_nil] at hu; omega
  | m + 1, _, _, _, _ :: _, [], _, _, hv, _, _, _, _ => by simp only [List.length_nil] at hv; omega

/-- If the relation joins two rows that first differ after the prefix `pre`, it joins the first of them to every
row with that prefix. -/
private theorem below {s n : Nat} {Q : List Bool → List Bool → Prop} (hQ : SlotInv s n Q)
    (pre : List Bool) (b1 b2 : Bool) (tu tv : List Bool) (hb : b1 ≠ b2) (hv : tv.length = tu.length)
    (hn : pre.length + 1 + tu.length = n) (h : Q (pre ++ b1 :: tu) (pre ++ b2 :: tv)) :
    ∀ t' : List Bool, t'.length = tu.length + 1 → Q (pre ++ b1 :: tu) (pre ++ t')
  | [], ht' => by simp only [List.length_nil] at ht'; omega
  | c1 :: t1, ht' => by
    have ht1 : t1.length = tu.length := by simp only [List.length_cons] at ht'; omega
    by_cases hc : c1 = b1
    · rw [hc]
      exact below_one hQ tu.length pre b2 b1 tv tu (fun h => hb h.symm) hv rfl hn (hQ.symm _ _ h) t1 ht1
    · have hc' : c1 = b2 := by
        cases c1 <;> cases b1 <;> cases b2 <;> first | rfl | exact absurd rfl hc | exact absurd rfl hb
      rw [hc']
      exact hQ.trans _ _ _ h (below_one hQ tu.length pre b1 b2 tu tv hb rfl hv hn h t1 ht1)

/-! ### 10. The third slot: a black cell just below the joined cells shows above -/

private theorem G_zeros (t : Nat) : ∀ (j k : Nat),
    G t (List.replicate k false) (List.replicate j false) = List.replicate j false
  | 0, _ => rfl
  | j + 1, k => by
    show topCell t (List.replicate (k + 1) false) :: G t (List.replicate (k + 1) false) (List.replicate j false) =
      false :: List.replicate j false
    rw [topCell_zeros, G_zeros t j (k + 1)]

/-- A row that is black somewhere is white up to its first black cell. -/
private theorem first_black : ∀ (A B : List Bool), ∃ (d : Nat) (r : List Bool), d ≤ A.length ∧
    A ++ true :: B = List.replicate d false ++ true :: r
  | [], B => ⟨0, B, Nat.le_refl _, rfl⟩
  | true :: A, B => ⟨0, A ++ true :: B, Nat.zero_le _, rfl⟩
  | false :: A, B => by
    obtain ⟨d, r, hd, h⟩ := first_black A B
    refine ⟨d + 1, r, by simp only [List.length_cons]; omega, ?_⟩
    show false :: (A ++ true :: B) = false :: (List.replicate d false ++ true :: r)
    rw [h]

private theorem ne_zeros : ∀ (v : List Bool), v ≠ List.replicate v.length false →
    ∃ (d : Nat) (r : List Bool), v = List.replicate d false ++ true :: r
  | [], h => absurd rfl h
  | true :: v, _ => ⟨0, v, rfl⟩
  | false :: v, h => by
    have h' : v ≠ List.replicate v.length false := by
      intro e
      apply h
      show false :: v = false :: List.replicate v.length false
      rw [← e]
    obtain ⟨d, r, hd⟩ := ne_zeros v h'
    exact ⟨d + 1, r, by show false :: v = false :: (List.replicate d false ++ true :: r); rw [← hd]⟩

/-- A row is a shorter row followed by the rest. -/
private theorem split_at : ∀ (k : Nat) (E : List Bool), k ≤ E.length → ∃ A B : List Bool, E = A ++ B ∧ A.length = k
  | 0, E, _ => ⟨[], E, rfl, rfl⟩
  | k + 1, [], h => by simp only [List.length_nil] at h; omega
  | k + 1, a :: E, h => by
    obtain ⟨A, B, hE, hA⟩ := split_at k E (by simp only [List.length_cons] at h; omega)
    exact ⟨a :: A, B, by rw [hE]; rfl, by simp only [List.length_cons]; omega⟩

/-- White rows in the first two slots and one black cell in the third, `d0 + 1` cells before its end: the image
is black somewhere in its last `d0 + 1` cells. In reversed rows: at or before place `d0`. -/
private theorem third_slot (s d0 m : Nat) (hn : s + 1 = d0 + 1 + (m + 1)) :
    ∃ (d' : Nat) (r : List Bool), d' ≤ d0 ∧
      G (s + 1) (List.replicate (s + 1) false ++ (List.replicate m false ++ true :: List.replicate (d0 + 1) false))
        (List.replicate (s + 1) false) = List.replicate d' false ++ true :: r := by
  have hz : List.replicate (s + 1) false = List.replicate d0 false ++ false :: List.replicate (m + 1) false := by
    have e : s + 1 = d0 + (m + 2) := by omega
    rw [e]
    exact rep_add false (m + 2) d0
  have hrow : false :: ((List.replicate d0 false).reverse ++
      (List.replicate (s + 1) false ++ (List.replicate m false ++ true :: List.replicate (d0 + 1) false))) =
      (List.replicate (2 * s + 1) false ++ [true, false]) ++ List.replicate d0 false := by
    have z : List.replicate (2 * s + 1) false =
        false :: (List.replicate d0 false ++ (List.replicate (s + 1) false ++ List.replicate m false)) := by
      have e : 2 * s + 1 = ((d0 + (s + 1)) + m) + 1 := by omega
      rw [e]
      show false :: List.replicate ((d0 + (s + 1)) + m) false = _
      rw [rep_add false m (d0 + (s + 1)), rep_add false (s + 1) d0, List.append_assoc]
    rw [rev_rep, z]
    show _ = (false :: (List.replicate d0 false ++ (List.replicate (s + 1) false ++ List.replicate m false)) ++
      [true, false]) ++ List.replicate d0 false
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have htop : topCell (s + 1) (false :: ((List.replicate d0 false).reverse ++
      (List.replicate (s + 1) false ++ (List.replicate m false ++ true :: List.replicate (d0 + 1) false)))) = true := by
    rw [hrow, topCell_append]
    · unfold topCell
      rw [edge2]
      rfl
    · rw [List.length_append, List.length_replicate]
      simp only [List.length_cons, List.length_nil]
      omega
  rw [hz, G_append]
  show ∃ (d' : Nat) (r : List Bool), d' ≤ d0 ∧ G (s + 1) _ (List.replicate d0 false) ++
      (topCell (s + 1) (false :: ((List.replicate d0 false).reverse ++ _)) :: G (s + 1) _ (List.replicate (m + 1) false)) =
      List.replicate d' false ++ true :: r
  rw [← hz, htop]
  obtain ⟨d', r, hd, h⟩ := first_black (G (s + 1) (List.replicate (s + 1) false ++
      (List.replicate m false ++ true :: List.replicate (d0 + 1) false)) (List.replicate d0 false))
    (G (s + 1) (false :: ((List.replicate d0 false).reverse ++ (List.replicate (s + 1) false ++
      (List.replicate m false ++ true :: List.replicate (d0 + 1) false)))) (List.replicate (m + 1) false))
  rw [length_G, List.length_replicate] at hd
  exact ⟨d', r, hd, h⟩

/-! ### 11. The theorem on reversed rows -/

private theorem zeros_split (d k : Nat) :
    List.replicate (d + 1 + k) false = List.replicate d false ++ false :: List.replicate k false := by
  have e : d + 1 + k = d + (k + 1) := by omega
  rw [e]
  exact rep_add false (k + 1) d

/-- An invariant relation that joins two different rows, and that the third slot also respects, joins all
rows. -/
private theorem core {s : Nat} {Q : List Bool → List Bool → Prop} (hQ : SlotInv s (s + 1) Q)
    (h3 : ∀ d0 m : Nat, s + 1 = d0 + 1 + (m + 1) →
      Q (List.replicate (s + 1) false) (List.replicate (d0 + 1) false ++ true :: List.replicate m false) →
      Q (List.replicate (s + 1) false)
        (G (s + 1) (List.replicate (s + 1) false ++ (List.replicate m false ++ true :: List.replicate (d0 + 1) false))
          (List.replicate (s + 1) false)))
    (u v : List Bool) (hu : u.length = s + 1) (hv : v.length = s + 1) (huv : Q u v) (hne : u ≠ v) :
    ∀ x y : List Bool, x.length = s + 1 → y.length = s + 1 → Q x y := by
  -- from a joined pair of the form (white row, row whose first black cell is at place d): everything
  -- that is white on the first d places is joined to the white row
  have step : ∀ (d : Nat) (r : List Bool), (List.replicate d false ++ true :: r).length = s + 1 →
      Q (List.replicate (s + 1) false) (List.replicate d false ++ true :: r) →
      ∀ t' : List Bool, d + t'.length = s + 1 → Q (List.replicate (s + 1) false) (List.replicate d false ++ t') := by
    intro d r hl hq t' ht'
    rw [List.length_append, List.length_replicate] at hl
    simp only [List.length_cons] at hl
    have e : s + 1 = d + 1 + r.length := by omega
    have hq' : Q (List.replicate d false ++ false :: List.replicate r.length false)
        (List.replicate d false ++ true :: r) := by
      rw [← zeros_split, ← e]; exact hq
    have hb := below hQ (List.replicate d false) false true (List.replicate r.length false) r
      Bool.noConfusion (by rw [List.length_replicate]) (by rw [List.length_replicate, List.length_replicate]; omega)
      hq' t' (by rw [List.length_replicate]; omega)
    rw [← zeros_split, ← e] at hb
    exact hb
  -- move the first row of the pair to the white row
  obtain ⟨w, hw, hwu⟩ := transitive s u (List.replicate (s + 1) false) (by rw [hu, List.length_replicate])
  have hq0 : Q (List.replicate (s + 1) false) (act (s + 1) w v) := by
    have := (act_iff hQ w hw u v hu hv).mp huv
    rw [hwu] at this
    exact this
  have hlen : (act (s + 1) w v).length = s + 1 := by rw [length_act]; exact hv
  have hne0 : act (s + 1) w v ≠ List.replicate (act (s + 1) w v).length false := by
    rw [hlen]
    intro e
    apply hne
    apply act_inj (s + 1) w hw
    rw [hwu, e]
  obtain ⟨d, r, hd⟩ := ne_zeros _ hne0
  rw [hd] at hq0 hlen
  have start := step d r hlen hq0
  -- descend
  have descent : ∀ d : Nat, d ≤ s →
      (∀ t' : List Bool, d + t'.length = s + 1 → Q (List.replicate (s + 1) false) (List.replicate d false ++ t')) →
      ∀ t' : List Bool, t'.length = s + 1 → Q (List.replicate (s + 1) false) t' := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro hds hq t' ht'
      cases d with
      | zero => exact hq t' (by omega)
      | succ d0 =>
        obtain ⟨m, hm⟩ : ∃ m, s + 1 = d0 + 1 + (m + 1) := ⟨s - d0 - 1, by omega⟩
        have h1 := hq (true :: List.replicate m false) (by simp only [List.length_cons, List.length_replicate]; omega)
        have h2 := h3 d0 m hm h1
        obtain ⟨d', r', hd', hG⟩ := third_slot s d0 m hm
        have hl : (List.replicate d' false ++ true :: r').length = s + 1 := by
          rw [← hG, length_G, List.length_replicate]
        rw [hG] at h2
        exact ih d' (by omega) (by omega) (step d' r' hl h2) t' ht'
  have hd_le : d ≤ s := by
    rw [List.length_append, List.length_replicate] at hlen
    simp only [List.length_cons] at hlen
    omega
  have all := descent d hd_le start
  intro x y hx hy
  exact hQ.trans _ _ _ (hQ.symm _ _ (all x hx)) (all y hy)

/-! ### 12. The theorems -/

/-- The supercell rule through the left-slot map: the image is the left-slot map of the first row (reversed),
with the other two rows as environment. -/
theorem superRule_eq (N : Nat) (x1 x2 x3 : List Bool) (h : (x2 ++ x3).length = 2 * N) :
    superRule N x1 x2 x3 = (G N (x2 ++ x3) x1.reverse).reverse := by
  unfold superRule
  rw [List.append_assoc]
  exact stepsRow_eq_G N x1 (x2 ++ x3) h

/-- **Rule 30 has no coarse-graining, at any supercell size and for any set of coarse states.** A congruence of
the `N`-step supercell rule on rows of `N` cells is the equality (it joins no two different rows) or the total
relation (it joins all rows). -/
theorem rule30_congruence_trivial (N : Nat) (R : List Bool → List Bool → Prop) (hR : Congruence N R) :
    (∀ x y : List Bool, x.length = N → y.length = N → R x y → x = y) ∨
    (∀ x y : List Bool, x.length = N → y.length = N → R x y) := by
  obtain ⟨hrefl, hsymm, htrans, hcomp⟩ := hR
  cases N with
  | zero =>
    left
    intro x y hx hy _
    rw [List.eq_nil_of_length_eq_zero hx, List.eq_nil_of_length_eq_zero hy]
  | succ s =>
    by_cases hex : ∃ x y : List Bool, x.length = s + 1 ∧ y.length = s + 1 ∧ R x y ∧ x ≠ y
    · right
      obtain ⟨x0, y0, hx0, hy0, hxy, hne⟩ := hex
      have hzl : (List.replicate (s + 1) false).length = s + 1 := List.length_replicate
      have hQ : SlotInv s (s + 1) (fun a b => R a.reverse b.reverse) := by
        refine ⟨fun x hx => hrefl _ (by rw [List.length_reverse]; exact hx), fun x y h => hsymm _ _ h,
          fun x y z h1 h2 => htrans _ _ _ h1 h2, ?_⟩
        intro E hE x y hx hy hq
        obtain ⟨E0, D, hE0, hl0⟩ := split_at (2 * (s + 1)) E hE
        obtain ⟨x2, x3, hE1, hl2⟩ := split_at (s + 1) E0 (by omega)
        have hl3 : x3.length = s + 1 := by
          have := congrArg List.length hE1
          rw [List.length_append] at this
          omega
        have hl23 : (x2 ++ x3).length = 2 * (s + 1) := by rw [List.length_append]; omega
        have hG : ∀ z : List Bool, G (s + 1) E z = G (s + 1) (x2 ++ x3) z := by
          intro z
          rw [hE0, hE1]
          have := G_local (s + 1) z (x2 ++ x3) D [] (Nat.le_of_eq hl23.symm)
          rw [List.append_nil] at this
          exact this
        have hc := hcomp x.reverse x2 x3 y.reverse x2 x3 (by rw [List.length_reverse]; exact hx) hl2 hl3
          (by rw [List.length_reverse]; exact hy) hl2 hl3 hq (hrefl x2 hl2) (hrefl x3 hl3)
        rw [superRule_eq _ _ _ _ hl23, superRule_eq _ _ _ _ hl23, List.reverse_reverse, List.reverse_reverse] at hc
        show R (G (s + 1) E x).reverse (G (s + 1) E y).reverse
        rw [hG x, hG y]
        exact hc
      have h3 : ∀ d0 m : Nat, s + 1 = d0 + 1 + (m + 1) →
          R (List.replicate (s + 1) false).reverse
            (List.replicate (d0 + 1) false ++ true :: List.replicate m false).reverse →
          R (List.replicate (s + 1) false).reverse
            (G (s + 1) (List.replicate (s + 1) false ++
              (List.replicate m false ++ true :: List.replicate (d0 + 1) false)) (List.replicate (s + 1) false)).reverse := by
        intro d0 m hm hq
        have hrev : (List.replicate (d0 + 1) false ++ true :: List.replicate m false).reverse =
            List.replicate m false ++ true :: List.replicate (d0 + 1) false := by
          rw [List.reverse_append, List.reverse_cons, rev_rep, rev_rep, List.append_assoc]
          rfl
        rw [hrev, rev_rep] at hq
        have hl3 : (List.replicate m false ++ true :: List.replicate (d0 + 1) false).length = s + 1 := by
          rw [List.length_append, List.length_replicate]
          simp only [List.length_cons, List.length_replicate]
          omega
        have hc := hcomp (List.replicate (s + 1) false) (List.replicate (s + 1) false) (List.replicate (s + 1) false)
          (List.replicate (s + 1) false) (List.replicate (s + 1) false)
          (List.replicate m false ++ true :: List.replicate (d0 + 1) false) hzl hzl hzl hzl hzl hl3
          (hrefl _ hzl) (hrefl _ hzl) hq
        rw [superRule_eq _ _ _ _ (by rw [List.length_append, hzl]; omega),
          superRule_eq _ _ _ _ (by rw [List.length_append, hzl, hl3]; omega), rev_rep,
          ← rep_add false (s + 1) (s + 1), G_zeros] at hc
        exact hc
      have hu : x0.reverse.length = s + 1 := by rw [List.length_reverse]; exact hx0
      have hv : y0.reverse.length = s + 1 := by rw [List.length_reverse]; exact hy0
      have huv : R x0.reverse.reverse y0.reverse.reverse := by
        rw [List.reverse_reverse, List.reverse_reverse]; exact hxy
      have hne' : x0.reverse ≠ y0.reverse := by
        intro e
        apply hne
        have := congrArg List.reverse e
        rw [List.reverse_reverse, List.reverse_reverse] at this
        exact this
      have all := core hQ h3 x0.reverse y0.reverse hu hv huv hne'
      intro x y hx hy
      have := all x.reverse y.reverse (by rw [List.length_reverse]; exact hx) (by rw [List.length_reverse]; exact hy)
      rw [List.reverse_reverse, List.reverse_reverse] at this
      exact this
    · left
      intro x y hx hy hxy
      by_cases e : x = y
      · exact e
      · exact absurd ⟨x, y, hx, hy, hxy, e⟩ hex

/-- **No coarse-graining of Rule 30.** Let `P` send rows of `N` cells to coarse states of any type, and suppose
a coarse rule `fB` gives the coarse state under the middle supercell after `N` steps from the coarse states of the
three supercells (the condition of Israeli and Goldenfeld). Then `P` is one-to-one on rows of `N` cells, so
nothing is coarse-grained, or `P` is constant on them. -/
theorem rule30_no_coarse_graining {β : Type} (N : Nat) (P : List Bool → β) (fB : β → β → β → β)
    (h : ∀ x1 x2 x3 : List Bool, x1.length = N → x2.length = N → x3.length = N →
      P (superRule N x1 x2 x3) = fB (P x1) (P x2) (P x3)) :
    (∀ x y : List Bool, x.length = N → y.length = N → P x = P y → x = y) ∨
    (∀ x y : List Bool, x.length = N → y.length = N → P x = P y) := by
  apply rule30_congruence_trivial N (fun x y => P x = P y)
  refine ⟨fun _ _ => rfl, fun _ _ h1 => h1.symm, fun _ _ _ h1 h2 => h1.trans h2, ?_⟩
  intro x1 x2 x3 y1 y2 y3 hx1 hx2 hx3 hy1 hy2 hy3 e1 e2 e3
  show P (superRule N x1 x2 x3) = P (superRule N y1 y2 y3)
  rw [h x1 x2 x3 hx1 hx2 hx3, h y1 y2 y3 hy1 hy2 hy3, e1, e2, e3]

end Ruliology.CellularAutomata.Rule30CoarseGraining
