module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Rule 30 emulates the shift: the hypothesis of Hudcová and Mikolov fails at supercell size 48

Hudcová and Mikolov (*Computational hierarchy of elementary cellular automata*, ALIFE 2021,
arXiv:2108.00415) compare cellular automata by emulation. Group the cells of an elementary rule `r` in
supercells of `N` cells. `N` steps of `r` on three adjacent supercells leave the `N` cells under the
middle one: the supercell rule (`superRule`; their Definition 3). A nearest-neighbour automaton with
states `σ` and local rule `g` is emulated by `r` with supercell size `N` if a one-to-one encoding of
its states as rows of `N` cells turns `g` into the supercell rule (`Emulates`; their Definitions 1 and
5). In the words of universal algebra, the supercell rule has a subalgebra isomorphic to `g`.

They computed every emulation between elementary rules for supercells of 2 to 11 cells. Four rules
and their duals emulate nothing: 30, 45, 86 and 89. For these four they computed all subalgebras of
the supercell rules, not only the two-element ones, and found none with more than one element. They call an automaton
*computationally chaotic* if it cannot emulate any nearest-neighbour automaton with more than one
state with a supercell of more than one cell (Definition 8), state as Hypothesis 9 that rules 30 and
45 are computationally chaotic, and write: *It remains an open problem whether this would hold for
supercells of arbitrary size.*

**The hypothesis fails for both rules.**

* `rule30_emulates_rule240`: Rule 30 emulates elementary rule 240, the shift `fun s _ _ => s`, with
  supercell size 48. `shift_blocks48` is the certificate: on six explicit rows of 48 cells
  (`blocks48`), 48 steps of Rule 30 on three adjacent supercells return the left one, for all 216
  triples, by `decide +kernel`. So the six rows are a subalgebra (`subalgebra_blocks48`), Rule 30
  emulates the shift on six states (`rule30_emulates_shift6`), and each of the 15 pairs of rows
  emulates rule 240.
* `rule45_emulates_rule240`, `rule45_emulates_rule15`: rule 45 emulates rule 240 and rule 15
  (`fun s _ _ => !s`) with supercell size 12, one cell more than the range Hudcová and Mikolov
  computed.
* `rule30_emulates_elementary`, `rule45_emulates_elementary`: so neither rule has the property
  `EmulatesNoElementaryRule`, which every computationally chaotic automaton has.

**What can be emulated at all.** `emulated_left_injective`: an automaton emulated by a left-permutive
rule (`LeftPermutive`: flipping the left cell flips the result; Rule 30 and rule 45 are) is one-to-one
in its left argument, for every supercell size and every set of states. The reason is
`superRule_left_injective`: a change in the left supercell moves one cell right per step and arrives
under the middle supercell. So Rule 30 emulates only elementary rules of the form `s1 xor φ s2 s3`
(`rule30_emulates_only_left_permutive`; sixteen rules, among them 240, 15 and Rule 30 itself). It
never emulates the identity, rule 204 (`not_emulates_identity`), or the shift to the left, rule 170
(`not_emulates_left_shift`). Hudcová and Mikolov say that an automaton has perfect memory if it
emulates rule 204, and add that one could also accept the shifts and the negation; of the four rules
204, 51, 170, 240 only 240 is possible for Rule 30, and it occurs.

**On the line.** `emulation_step`, `emulation_run`: if `enc` turns `g` into the supercell rule of
Rule 30 at size `N`, then for every bi-infinite code `c`, `N * t` steps of `Rule30Realization.evol` on
the configuration made of the rows `enc (c j)` (`tile`) give the configuration made from `c` after `t`
steps of `g` (`run`). For the six rows this is a wave: `rule30_wave48`,
`evol (tile 48 enc48 c) 48 p = tile 48 enc48 c (p - 48)` for every `c : Int → Fin 6`.

**Where the rows come from.** A set of rows of `N` cells is a subalgebra on which the supercell rule
returns its left argument exactly when every concatenation of its rows moves `N` cells to the right
in `N` steps. Such configurations are the light-speed waves of the catalog: `Rule30RingOrbits`
(Gareth Herbert) reads them as closed walks of time profiles, `Rule30MovingWaves` (Emerson
Villafuerte) shows that 12 is the least period with positive entropy and gives two 34-cell tiles that
concatenate freely, `Rule30TernaryWaves` (Gareth Herbert) gives three. Blocks of six such tiles
already give a subalgebra at size 204, the least common multiple of 34 and 12; this is implicit in
those modules and is not stated there. The waves of period 12 are the walks of a graph with 270
vertices, and 48 is the least multiple of 12 at which a vertex has two closed walks; one vertex has
six, the rows of `blocks48`. The rows of rule 45 were found by exhaustive search.

**Computed, not in Lean.** An exhaustive search (one row per necklace, C) finds no two-element
subalgebra of the supercell rule of Rule 30 for `2 ≤ N ≤ 43`. So the least supercell size at which
Rule 30 emulates an elementary rule is between 44 and 48. For rule 45 the same search finds none for
`2 ≤ N ≤ 11`, as Hudcová and Mikolov did, and 831 at `N = 12`, all of them rule 240 or rule 15. The
mirror images and complements (rules 86, 135, 149 and 75, 89, 101) emulate the corresponding shifts
with the mirrored and complemented rows.

**Prior work.** Wolfram, *A New Kind of Science* (2002), p. 702-703, encodes cells as blocks without
tying the number of steps to the block length, finds that rule 45 emulates rule 90, and reports that
*at least with blocks up to length 25, rule 30 for example is not able to emulate any non-trivial
rules at all*. Riedel and Zenil (arXiv:1510.01671) search block encodings up to length 15 and report
that rule 45 emulates rule 15 with a time scale of 10 steps; their sense is looser too, since in the
sense used here rule 45 emulates nothing below size 12. Neither statement is contradicted: 48 is
beyond both ranges, and the shift is among the rules Riedel and Zenil call trivial. In the sense of
Hudcová and Mikolov, where one supercell step is exactly `N` steps and the supercells stay in place,
we found no emulation by Rule 30 or rule 45 in the literature.

**Not claimed.** That Rule 30 emulates any automaton other than shifts: no other emulation is known,
and whether it emulates, say, itself or rule 90 at some size is open. Subalgebras with more than two
elements that contain no two-element subalgebra are not covered by the search. Nothing here concerns
the single-seed center column, and no prize problem is decided.

Core Lean, no Mathlib. Contributed by Trevor Cappallo with Claude (Anthropic).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30Emulation

set_option autoImplicit false

open Rule30Jen (rule)
open Rule30Realization (evol)

/-! ### Supercell rules, subalgebras and emulation -/

/-- Rule 45: `left xor (center or not right)`. -/
def rule45 (a b c : Bool) : Bool := xor a (b || !c)

/-- One step of the nearest-neighbour rule `r` on a finite row. The row loses its two end cells. -/
def stepRow (r : Bool → Bool → Bool → Bool) : List Bool → List Bool
  | a :: b :: c :: rest => r a b c :: stepRow r (b :: c :: rest)
  | _ => []

/-- `t` steps of `r` on a finite row. -/
def stepsRow (r : Bool → Bool → Bool → Bool) : Nat → List Bool → List Bool
  | 0, w => w
  | t + 1, w => stepsRow r t (stepRow r w)

/-- The supercell rule: `N` steps of `r` on three adjacent supercells of `N` cells leave the `N` cells
under the middle one. This is the `N`-th unravelling of `r` in Hudcová and Mikolov, Definition 3. -/
def superRule (r : Bool → Bool → Bool → Bool) (N : Nat) (x1 x2 x3 : List Bool) : List Bool :=
  stepsRow r N (x1 ++ x2 ++ x3)

/-- The nearest-neighbour automaton with states `σ` and local rule `g` is emulated by `r` with supercell
size `N` (Hudcová and Mikolov, Definitions 1 and 5): a one-to-one encoding of the states as rows of `N`
cells turns `g` into the supercell rule of `r`. -/
def Emulates {σ : Type} (r : Bool → Bool → Bool → Bool) (N : Nat) (g : σ → σ → σ → σ) : Prop :=
  ∃ enc : σ → List Bool, (∀ s, (enc s).length = N) ∧ (∀ s t, enc s = enc t → s = t) ∧
    ∀ s1 s2 s3, superRule r N (enc s1) (enc s2) (enc s3) = enc (g s1 s2 s3)

/-- A set of rows of `N` cells, given as a list, that the supercell rule of `r` maps into itself. -/
def Subalgebra (r : Bool → Bool → Bool → Bool) (N : Nat) (S : List (List Bool)) : Prop :=
  (∀ x ∈ S, x.length = N) ∧ ∀ x1 ∈ S, ∀ x2 ∈ S, ∀ x3 ∈ S, superRule r N x1 x2 x3 ∈ S

/-- `r` emulates no elementary rule with a supercell of two or more cells. A computationally chaotic
automaton in the sense of Hudcová and Mikolov (Definition 8) has this property. -/
def EmulatesNoElementaryRule (r : Bool → Bool → Bool → Bool) : Prop :=
  ∀ N : Nat, 2 ≤ N → ∀ g : Bool → Bool → Bool → Bool, ¬ Emulates r N g

/-- A row written with `0` and `1`. -/
def row (l : List Nat) : List Bool := l.map (fun n => n != 0)

/-- Two distinct rows of `N` cells on which the supercell rule returns its first argument give an
emulation of the shift, elementary rule 240. -/
theorem emulates_shift_of_pair (r : Bool → Bool → Bool → Bool) (N : Nat) (a b : List Bool)
    (ha : a.length = N) (hb : b.length = N) (hab : a ≠ b)
    (h : ∀ x1 ∈ [a, b], ∀ x2 ∈ [a, b], ∀ x3 ∈ [a, b], superRule r N x1 x2 x3 = x1) :
    Emulates r N (fun (s _ _ : Bool) => s) := by
  have hm : ∀ s : Bool, (if s then b else a) ∈ [a, b] := by
    intro s; cases s <;> simp
  refine ⟨fun s => if s then b else a, ?_, ?_, ?_⟩
  · intro s; cases s <;> simp [ha, hb]
  · intro s t hst
    cases s <;> cases t <;> simp at hst ⊢
    · exact hab hst
    · exact hab hst.symm
  · intro s1 s2 s3
    exact h _ (hm s1) _ (hm s2) _ (hm s3)

/-- Two distinct rows of `N` cells on which the supercell rule returns the other row than its first
argument give an emulation of the complemented shift, elementary rule 15. -/
theorem emulates_not_shift_of_pair (r : Bool → Bool → Bool → Bool) (N : Nat) (a b : List Bool)
    (ha : a.length = N) (hb : b.length = N) (hab : a ≠ b)
    (h : ∀ x2 ∈ [a, b], ∀ x3 ∈ [a, b], superRule r N a x2 x3 = b ∧ superRule r N b x2 x3 = a) :
    Emulates r N (fun (s _ _ : Bool) => !s) := by
  have hm : ∀ s : Bool, (if s then b else a) ∈ [a, b] := by
    intro s; cases s <;> simp
  refine ⟨fun s => if s then b else a, ?_, ?_, ?_⟩
  · intro s; cases s <;> simp [ha, hb]
  · intro s t hst
    cases s <;> cases t <;> simp at hst ⊢
    · exact hab hst
    · exact hab hst.symm
  · intro s1 s2 s3
    have h2 := h _ (hm s2) _ (hm s3)
    cases s1
    · simpa using h2.1
    · simpa using h2.2

/-! ### What can be emulated: only automata that are one-to-one in the left argument -/

/-- `r` is left-permutive: flipping the left cell flips the result. -/
def LeftPermutive (r : Bool → Bool → Bool → Bool) : Prop := ∀ a b c, r (!a) b c = !(r a b c)

theorem rule_leftPermutive : LeftPermutive rule := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem rule45_leftPermutive : LeftPermutive rule45 := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem length_stepRow (r : Bool → Bool → Bool → Bool) :
    ∀ w : List Bool, (stepRow r w).length = w.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
      show (stepRow r (b :: c :: rest)).length + 1 = _
      rw [length_stepRow r (b :: c :: rest)]
      simp

theorem stepRow_cons (r : Bool → Bool → Bool → Bool) (b : Bool) :
    ∀ w : List Bool, 2 ≤ w.length →
      stepRow r (b :: w) = r b (w.headD false) (w.tail.headD false) :: stepRow r w
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => rfl

/-- One step on a row cut at a cell `a` that has two or more cells after it: the cell after `a`
becomes `r a t0 t1`, and the cells further right evolve on their own. -/
theorem stepRow_split (r : Bool → Bool → Bool → Bool) :
    ∀ (u : List Bool) (a t0 t1 : Bool) (T : List Bool), ∃ U : List Bool, U.length = u.length ∧
      stepRow r (u ++ a :: t0 :: t1 :: T) = U ++ r a t0 t1 :: stepRow r (t0 :: t1 :: T)
  | [], _, _, _, _ => ⟨[], rfl, rfl⟩
  | b :: u, a, t0, t1, T => by
      obtain ⟨U, hU, h⟩ := stepRow_split r u a t0 t1 T
      refine ⟨r b ((u ++ a :: t0 :: t1 :: T).headD false)
        ((u ++ a :: t0 :: t1 :: T).tail.headD false) :: U, by simp [hU], ?_⟩
      rw [List.cons_append, stepRow_cons r b _ (by simp; omega), h]
      rfl

/-- Two rows that agree to the right of a cell where they differ still do after `t` steps of a
left-permutive rule, with the differing cell at the same distance from the left end. -/
theorem stepsRow_diff (r : Bool → Bool → Bool → Bool) (hr : LeftPermutive r) :
    ∀ (t : Nat) (U U' : List Bool) (c : Bool) (T : List Bool), U.length = U'.length →
      2 * t ≤ T.length → ∃ (V V' : List Bool) (e : Bool), V.length = V'.length ∧
        stepsRow r t (U ++ c :: T) = V ++ e :: stepsRow r t T ∧
        stepsRow r t (U' ++ (!c) :: T) = V' ++ (!e) :: stepsRow r t T
  | 0, U, U', c, _, hU, _ => ⟨U, U', c, hU, rfl, rfl⟩
  | t + 1, U, U', c, T, hU, hT => by
      match T, hT with
      | t0 :: t1 :: T', hT =>
        obtain ⟨V, hV, h⟩ := stepRow_split r U c t0 t1 T'
        obtain ⟨V', hV', h'⟩ := stepRow_split r U' (!c) t0 t1 T'
        have hlen : 2 * t ≤ (stepRow r (t0 :: t1 :: T')).length := by
          rw [length_stepRow]; simp at hT ⊢; omega
        obtain ⟨W, W', e, hW, hw, hw'⟩ :=
          stepsRow_diff r hr t V V' (r c t0 t1) (stepRow r (t0 :: t1 :: T')) (by omega) hlen
        refine ⟨W, W', e, hW, ?_, ?_⟩
        · show stepsRow r t (stepRow r (U ++ c :: t0 :: t1 :: T')) = _
          rw [h, hw]; rfl
        · show stepsRow r t (stepRow r (U' ++ (!c) :: t0 :: t1 :: T')) = _
          rw [h', hr, hw']; rfl

/-- Two different rows of the same length agree to the right of a last cell where they differ. -/
theorem last_diff : ∀ (l l' : List Bool), l.length = l'.length → l ≠ l' →
    ∃ (U U' : List Bool) (c : Bool) (v : List Bool), U.length = U'.length ∧
      l = U ++ c :: v ∧ l' = U' ++ (!c) :: v
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h, hne => by
      by_cases hl : l = l'
      · subst hl
        have hab : b = !a := by
          cases a <;> cases b <;> simp at hne ⊢
        exact ⟨[], [], a, l, rfl, rfl, by rw [hab]; rfl⟩
      · obtain ⟨U, U', c, v, hU, h1, h2⟩ := last_diff l l' (by simpa using h) hl
        exact ⟨a :: U, b :: U', c, v, by simp [hU], by rw [h1]; rfl, by rw [h2]; rfl⟩

/-- **The supercell rule of a left-permutive rule is one-to-one in its left supercell.** A change in
the left supercell moves right one cell per step and arrives in the supercell below the middle one. -/
theorem superRule_left_injective (r : Bool → Bool → Bool → Bool) (hr : LeftPermutive r) (N : Nat)
    (x1 x1' x2 x3 : List Bool) (h1 : x1.length = N) (h1' : x1'.length = N)
    (h23 : (x2 ++ x3).length = 2 * N)
    (h : superRule r N x1 x2 x3 = superRule r N x1' x2 x3) : x1 = x1' := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨U, U', c, v, hU, e1, e2⟩ := last_diff x1 x1' (by rw [h1, h1']) hne
  have hT : 2 * N ≤ (v ++ (x2 ++ x3)).length := by
    rw [List.length_append, h23]; omega
  obtain ⟨V, V', e, hV, hv, hv'⟩ := stepsRow_diff r hr N U U' c (v ++ (x2 ++ x3)) hU hT
  have a1 : x1 ++ x2 ++ x3 = U ++ c :: (v ++ (x2 ++ x3)) := by rw [e1]; simp
  have a2 : x1' ++ x2 ++ x3 = U' ++ (!c) :: (v ++ (x2 ++ x3)) := by rw [e2]; simp
  unfold superRule at h
  rw [a1, a2, hv, hv'] at h
  have := (List.append_inj h hV).2
  have he : e = !e := (List.cons.inj this).1
  cases e <;> simp at he

/-- **Every automaton emulated by a left-permutive rule is one-to-one in its left argument**, for any
supercell size and any set of states. -/
theorem emulated_left_injective {σ : Type} (r : Bool → Bool → Bool → Bool) (hr : LeftPermutive r)
    (N : Nat) (g : σ → σ → σ → σ) (h : Emulates r N g) (s s' t u : σ) (hg : g s t u = g s' t u) :
    s = s' := by
  obtain ⟨enc, hlen, hinj, hf⟩ := h
  apply hinj
  apply superRule_left_injective r hr N (enc s) (enc s') (enc t) (enc u) (hlen s) (hlen s')
    (by rw [List.length_append, hlen, hlen]; omega)
  rw [hf, hf, hg]

/-- A left-permutive rule never emulates the identity, elementary rule 204. -/
theorem not_emulates_identity (r : Bool → Bool → Bool → Bool) (hr : LeftPermutive r) (N : Nat) :
    ¬ Emulates r N (fun (_ s _ : Bool) => s) := fun h =>
  absurd (emulated_left_injective r hr N _ h false true false false rfl) (by decide)

/-- A left-permutive rule never emulates the shift to the left, elementary rule 170. -/
theorem not_emulates_left_shift (r : Bool → Bool → Bool → Bool) (hr : LeftPermutive r) (N : Nat) :
    ¬ Emulates r N (fun (_ _ s : Bool) => s) := fun h =>
  absurd (emulated_left_injective r hr N _ h false true false false rfl) (by decide)

/-- **Rule 30 emulates only elementary rules of the form `s1 xor φ s2 s3`**, at every supercell size. -/
theorem rule30_emulates_only_left_permutive (N : Nat) (g : Bool → Bool → Bool → Bool)
    (h : Emulates rule N g) : LeftPermutive g := by
  intro a b c
  have h1 := emulated_left_injective rule rule_leftPermutive N g h (!a) a b c
  cases hx : g (!a) b c <;> cases hy : g a b c <;> simp
  · exact absurd (h1 (by rw [hx, hy])) (by cases a <;> decide)
  · exact absurd (h1 (by rw [hx, hy])) (by cases a <;> decide)

/-! ### Rule 30 at supercell size 48 -/

/-- Six rows of 48 cells. Each is a closed walk of length 48 in the graph of the light-speed waves of
period 12 (`Rule30MovingWaves`, `Rule30TernaryWaves`), all six from the same vertex. -/
def blocks48 : List (List Bool) := [
  row [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0,
       0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0],
  row [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0,
       0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0],
  row [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0,
       0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0],
  row [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0,
       0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0],
  row [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0,
       0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0],
  row [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0,
       0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0]]

/-- The six rows as an encoding of six states. -/
def enc48 (i : Fin 6) : List Bool := blocks48.getD i.val []

theorem length_blocks48 : ∀ x ∈ blocks48, x.length = 48 := by decide +kernel

theorem enc48_mem : ∀ i : Fin 6, enc48 i ∈ blocks48 := by decide +kernel

theorem enc48_injective : ∀ i j : Fin 6, enc48 i = enc48 j → i = j := by decide +kernel

/-- **The certificate.** On the six rows, 48 steps of Rule 30 on three adjacent supercells return the
left one. 216 runs of 48 steps on 144 cells, checked by the kernel. -/
theorem shift_blocks48 : ∀ x1 ∈ blocks48, ∀ x2 ∈ blocks48, ∀ x3 ∈ blocks48,
    superRule rule 48 x1 x2 x3 = x1 := by
  decide +kernel

/-- The six rows are a subalgebra of the supercell rule of Rule 30 at size 48. -/
theorem subalgebra_blocks48 : Subalgebra rule 48 blocks48 :=
  ⟨length_blocks48, fun x1 h1 x2 h2 x3 h3 => by rw [shift_blocks48 x1 h1 x2 h2 x3 h3]; exact h1⟩

/-- **Rule 30 emulates the shift on six states** with supercell size 48. -/
theorem rule30_emulates_shift6 : Emulates rule 48 (fun (s _ _ : Fin 6) => s) :=
  ⟨enc48, fun s => length_blocks48 _ (enc48_mem s), enc48_injective,
    fun s1 s2 s3 => shift_blocks48 _ (enc48_mem s1) _ (enc48_mem s2) _ (enc48_mem s3)⟩

/-- **Rule 30 emulates elementary rule 240** (the shift, `fun s _ _ => s`) with supercell size 48. -/
theorem rule30_emulates_rule240 : Emulates rule 48 (fun (s _ _ : Bool) => s) := by
  refine emulates_shift_of_pair rule 48 (enc48 0) (enc48 1) (length_blocks48 _ (enc48_mem 0))
    (length_blocks48 _ (enc48_mem 1)) (fun h => absurd (enc48_injective 0 1 h) (by decide)) ?_
  have hm : ∀ x ∈ [enc48 0, enc48 1], x ∈ blocks48 := by
    intro x hx
    rcases List.mem_cons.1 hx with h | hx
    · rw [h]; exact enc48_mem 0
    · rcases List.mem_cons.1 hx with h | hx
      · rw [h]; exact enc48_mem 1
      · cases hx
  exact fun x1 h1 x2 h2 x3 h3 => shift_blocks48 x1 (hm x1 h1) x2 (hm x2 h2) x3 (hm x3 h3)

/-- **Rule 30 does emulate an elementary rule non-trivially.** So Rule 30 is not computationally chaotic
in the sense of Hudcová and Mikolov, Definition 8, against their Hypothesis 9. -/
theorem rule30_emulates_elementary : ¬ EmulatesNoElementaryRule rule :=
  fun h => h 48 (by decide) _ rule30_emulates_rule240

/-! ### Rule 45 at supercell size 12 -/

/-- Two rows of 12 cells on which the supercell rule of rule 45 is the shift. -/
def blocks45 : List (List Bool) := [
  row [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  row [1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]]

/-- Two rows of 12 cells on which the supercell rule of rule 45 is the complemented shift. -/
def blocks45c : List (List Bool) := [
  row [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  row [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0]]

/-- **Rule 45 emulates elementary rule 240** with supercell size 12. -/
theorem rule45_emulates_rule240 : Emulates rule45 12 (fun (s _ _ : Bool) => s) :=
  emulates_shift_of_pair rule45 12 (blocks45.getD 0 []) (blocks45.getD 1 []) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Rule 45 emulates elementary rule 15** (`fun s _ _ => !s`) with supercell size 12. -/
theorem rule45_emulates_rule15 : Emulates rule45 12 (fun (s _ _ : Bool) => !s) :=
  emulates_not_shift_of_pair rule45 12 (blocks45c.getD 0 []) (blocks45c.getD 1 []) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Rule 45 is not computationally chaotic either. -/
theorem rule45_emulates_elementary : ¬ EmulatesNoElementaryRule rule45 :=
  fun h => h 12 (by decide) _ rule45_emulates_rule240

/-! ### From supercells to the line -/

/-- The `n` cells of the configuration `x` from position `a` on. -/
def window (x : Int → Bool) : Int → Nat → List Bool
  | _, 0 => []
  | a, n + 1 => x a :: window x (a + 1) n

/-- The configuration made of the rows `enc (c j)`: row `j` is on the cells `N * j, …, N * j + N - 1`. -/
def tile {σ : Type} (N : Nat) (enc : σ → List Bool) (c : Int → σ) (p : Int) : Bool :=
  (enc (c (p / N))).getD (p % N).toNat false

/-- The automaton with local rule `g` on the configurations `Int → σ`. -/
def run {σ : Type} (g : σ → σ → σ → σ) (c : Int → σ) : Nat → Int → σ
  | 0, j => c j
  | t + 1, j => g (run g c t (j - 1)) (run g c t j) (run g c t (j + 1))

theorem stepsRow_succ (r : Bool → Bool → Bool → Bool) :
    ∀ (t : Nat) (w : List Bool), stepsRow r (t + 1) w = stepRow r (stepsRow r t w)
  | 0, _ => rfl
  | t + 1, w => stepsRow_succ r t (stepRow r w)

theorem window_append (x : Int → Bool) :
    ∀ (m n : Nat) (a : Int), window x a (m + n) = window x a m ++ window x (a + m) n
  | 0, n, a => by simp [window]
  | m + 1, n, a => by
      have h : m + 1 + n = (m + n) + 1 := by omega
      have h2 : a + ((m + 1 : Nat) : Int) = a + 1 + (m : Int) := by omega
      rw [h, h2]
      simp [window, window_append x m n (a + 1)]

theorem getD_window (x : Int → Bool) :
    ∀ (n i : Nat) (a : Int), i < n → (window x a n).getD i false = x (a + i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, a, _ => by simp [window]
  | n + 1, i + 1, a, h => by
      have h2 : a + ((i + 1 : Nat) : Int) = a + 1 + (i : Int) := by omega
      rw [h2]
      simpa [window] using getD_window x n i (a + 1) (by omega)

/-- A row whose cells are those of `x` from `a` on is a window of `x`. -/
theorem window_eq (x : Int → Bool) :
    ∀ (l : List Bool) (a : Int), (∀ i : Nat, i < l.length → x (a + i) = l.getD i false) →
      window x a l.length = l
  | [], _, _ => rfl
  | b :: l, a, h => by
      have h0 : x a = b := by simpa using h 0 (by simp)
      have ht : ∀ i : Nat, i < l.length → x (a + 1 + i) = l.getD i false := by
        intro i hi
        have h2 : a + ((i + 1 : Nat) : Int) = a + 1 + (i : Int) := by omega
        have := h (i + 1) (by simpa using hi)
        rw [h2] at this
        simpa using this
      show x a :: window x (a + 1) l.length = b :: l
      rw [h0, window_eq x l (a + 1) ht]

/-- One step of Rule 30 on a window is the window of the next configuration, one cell shorter at
each end. -/
theorem stepRow_window (y : Int → Bool) :
    ∀ (n : Nat) (a : Int), stepRow rule (window y a (n + 2)) =
      window (fun p => rule (y (p - 1)) (y p) (y (p + 1))) (a + 1) n
  | 0, _ => rfl
  | n + 1, a => by
      have ih := stepRow_window y n (a + 1)
      have e1 : a + 1 - 1 = a := by omega
      have e2 : a + 1 + 1 + 1 = a + 1 + 2 := by omega
      show rule (y a) (y (a + 1)) (y (a + 1 + 1)) :: stepRow rule (window y (a + 1) (n + 2)) =
        rule (y (a + 1 - 1)) (y (a + 1)) (y (a + 1 + 1)) ::
          window (fun p => rule (y (p - 1)) (y p) (y (p + 1))) (a + 1 + 1) n
      rw [ih, e1]

/-- `t` steps of Rule 30 on a window of `x` give the window of `evol x t`, `t` cells shorter at each
end. -/
theorem stepsRow_window (x : Int → Bool) :
    ∀ (t n : Nat) (a : Int), stepsRow rule t (window x a (n + 2 * t)) = window (evol x t) (a + t) n
  | 0, n, a => by
      have h : a + ((0 : Nat) : Int) = a := by omega
      rw [h]; rfl
  | t + 1, n, a => by
      have h1 : n + 2 * (t + 1) = (n + 2) + 2 * t := by omega
      have h2 : a + ((t + 1 : Nat) : Int) = a + t + 1 := by omega
      rw [stepsRow_succ, h1, stepsRow_window x t (n + 2) a, stepRow_window, h2]
      rfl

theorem evol_add (x : Int → Bool) (s : Nat) :
    ∀ (t : Nat) (p : Int), evol x (s + t) p = evol (evol x s) t p
  | 0, _ => rfl
  | t + 1, p => by
      show rule (evol x (s + t) (p - 1)) (evol x (s + t) p) (evol x (s + t) (p + 1)) = _
      rw [evol_add x s t, evol_add x s t, evol_add x s t]
      rfl

/-- The window of a tiled configuration on supercell `j` is the row `enc (c j)`. -/
theorem window_tile {σ : Type} {N : Nat} (hN : 0 < N) (enc : σ → List Bool)
    (hlen : ∀ s, (enc s).length = N) (c : Int → σ) (j : Int) :
    window (tile N enc c) (N * j) N = enc (c j) := by
  have hN' : (0 : Int) < N := by omega
  have key : ∀ i : Nat, i < (enc (c j)).length →
      tile N enc c (N * j + i) = (enc (c j)).getD i false := by
    intro i hi
    rw [hlen] at hi
    have hi' : (i : Int) < N := by omega
    have hd : ((N : Int) * j + i) / N = j := by
      rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hi']
      omega
    have hm : ((N : Int) * j + i) % N = i := by
      rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hi']
    show (enc (c (((N : Int) * j + i) / N))).getD (((N : Int) * j + i) % N).toNat false = _
    rw [hd, hm]
    simp
  have := window_eq (tile N enc c) (enc (c j)) (N * j) key
  rwa [hlen] at this

/-- **Emulation on the line, one supercell step.** If `enc` turns `g` into the supercell rule of
Rule 30 at size `N`, then `N` steps of Rule 30 on the tiled configuration of a code `c` give the tiled
configuration of the image of `c` under one step of `g`. -/
theorem emulation_step {σ : Type} {N : Nat} (hN : 0 < N) {g : σ → σ → σ → σ} (enc : σ → List Bool)
    (hlen : ∀ s, (enc s).length = N)
    (hf : ∀ s1 s2 s3, superRule rule N (enc s1) (enc s2) (enc s3) = enc (g s1 s2 s3))
    (c : Int → σ) (p : Int) :
    evol (tile N enc c) N p = tile N enc (run g c 1) p := by
  have hN' : (0 : Int) < N := by omega
  have hr0 : 0 ≤ p % (N : Int) := Int.emod_nonneg _ (by omega)
  have hr1 : p % (N : Int) < N := Int.emod_lt_of_pos _ hN'
  have hi : (p % (N : Int)).toNat < N := by omega
  have hp : (N : Int) * (p / N) + ((p % (N : Int)).toNat : Int) = p := by
    have := Int.mul_ediv_add_emod p N
    omega
  have e1 : (N : Int) * (p / N) - N + N = N * (p / N) := by omega
  have e2 : (N : Int) * (p / N - 1) = N * (p / N) - N := by
    rw [Int.mul_sub, Int.mul_one]
  have e3 : (N : Int) * (p / N + 1) = N * (p / N) - N + ((N + N : Nat) : Int) := by
    rw [Int.mul_add, Int.mul_one]; omega
  have hw : window (evol (tile N enc c) N) (N * (p / N)) N =
      enc (g (c (p / N - 1)) (c (p / N)) (c (p / N + 1))) := by
    have h := stepsRow_window (tile N enc c) N N ((N : Int) * (p / N) - N)
    rw [e1] at h
    rw [← h, ← hf]
    have h3 : N + 2 * N = N + N + N := by omega
    rw [h3, window_append, window_append, ← e3, e1, ← e2]
    rw [window_tile hN enc hlen, window_tile hN enc hlen, window_tile hN enc hlen]
    rfl
  have h := getD_window (evol (tile N enc c) N) N (p % (N : Int)).toNat (N * (p / N)) hi
  rw [hp, hw] at h
  exact h.symm

/-- **Emulation on the line.** `N * t` steps of Rule 30 on the tiled configuration of `c` give the
tiled configuration of `c` after `t` steps of `g`: every space-time diagram of `g` is found, encoded,
in a space-time diagram of Rule 30. -/
theorem emulation_run {σ : Type} {N : Nat} (hN : 0 < N) {g : σ → σ → σ → σ} (enc : σ → List Bool)
    (hlen : ∀ s, (enc s).length = N)
    (hf : ∀ s1 s2 s3, superRule rule N (enc s1) (enc s2) (enc s3) = enc (g s1 s2 s3))
    (c : Int → σ) : ∀ (t : Nat) (p : Int), evol (tile N enc c) (N * t) p = tile N enc (run g c t) p
  | 0, _ => rfl
  | t + 1, p => by
      have h : N * (t + 1) = N * t + N := by rw [Nat.mul_succ]
      have hfun : evol (tile N enc c) (N * t) = tile N enc (run g c t) :=
        funext (emulation_run hN enc hlen hf c t)
      rw [h, evol_add, hfun, emulation_step hN enc hlen hf]
      rfl

/-- **The waves behind the emulation.** For every code `c : Int → Fin 6`, the configuration made of the
six rows moves 48 cells to the right in 48 steps of Rule 30. -/
theorem rule30_wave48 (c : Int → Fin 6) (p : Int) :
    evol (tile 48 enc48 c) 48 p = tile 48 enc48 c (p - 48) := by
  have h := emulation_step (g := fun (s _ _ : Fin 6) => s) (by decide : 0 < 48) enc48
    (fun s => length_blocks48 _ (enc48_mem s))
    (fun s1 s2 s3 => shift_blocks48 _ (enc48_mem s1) _ (enc48_mem s2) _ (enc48_mem s3)) c p
  rw [h]
  have hd : (p - 48) / ((48 : Nat) : Int) = p / ((48 : Nat) : Int) - 1 := by omega
  have hm : (p - 48) % ((48 : Nat) : Int) = p % ((48 : Nat) : Int) := by omega
  show (enc48 (c (p / ((48 : Nat) : Int) - 1))).getD (p % ((48 : Nat) : Int)).toNat false =
    (enc48 (c ((p - 48) / ((48 : Nat) : Int)))).getD ((p - 48) % ((48 : Nat) : Int)).toNat false
  rw [hd, hm]

end Rule30Emulation
end Ruliology.CellularAutomata
