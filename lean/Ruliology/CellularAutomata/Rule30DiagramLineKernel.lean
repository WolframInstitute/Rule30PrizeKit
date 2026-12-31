module

public import Ruliology.CellularAutomata.Rule30DiagramAutomaticity
public import Ruliology.CellularAutomata.Rule30NoGroupCover
public import Ruliology.CellularAutomata.Rule30UniversalRadixAutomaticity

/-!
# Rule 30: a finite kernel of the diagram passes to every line, and to the centre column

`Rule30DiagramAutomaticity` reads the pattern of the single black cell in light-cone coordinates,
`diagram t j = cell t (t - j)`, and leaves open whether this two-dimensional sequence has a finite
`2^v`-kernel. Its header remarks that an automatic diagram would make the centre column automatic.
This module proves that remark, for every line of the diagram, and joins it to the one-dimensional
results of `Rule30UniversalRadixAutomaticity`.

* `line_slices`: let `a : ℕ → ℕ → Bool` have a finite `b`-kernel, `b ≥ 1`. For all `x y p q` the
  sequence `t ↦ a (x + p t) (y + q t)` has only finitely many slices
  `n ↦ a (x + p (b^k n + r)) (y + q (b^k n + r))`, `r < b^k`
  (`Rule30UniversalRadixAutomaticity.FiniteListCoversRadixSlices`).
* `finiteRadixKernel_line`, `isRadixAutomatic_line`: for `b ≥ 2` that sequence has a finite radix
  kernel and is `b`-automatic.
* `finiteRadixKernel_center`, `finiteRadixKernel_west_column`, `finiteRadixKernel_east_column`: a
  finite `b`-kernel of the diagram gives a finite `b`-kernel of the centre column `center`, of every
  column `t ↦ cell t (-c)` and of every column `t ↦ cell (c + t) c`.
* `not_finiteKernel_of_center`: if the centre column has no finite `b`-kernel, the diagram has none.
* `not_finiteKernel_of_problem3Robust`, `not_isAutomatic2D_of_problem3Robust`: the weakest form of
  Prize Problem 3 in the kit, `Rule30Problem3.Problem3Robust` (no machine computes `center n` in
  time `n^o(1)`), implies that the diagram has no finite kernel and is not automatic in any base
  `b ≥ 2`, in particular in the bases `2^v` left open by `Rule30DiagramAutomaticity`.
  `not_finiteKernel_of_problem3` is the same from the prize's formal statement `Problem3`.
* `dilation`, `center_dilation`: a finite `b`-kernel of `a` gives `A < B` with
  `a (b^A m) (b^A n) = a (b^B m) (b^B n)` for all `m n`. For the diagram this gives
  `center (b^A m) = center (b^B m)` for all `m`. These are conditions that do not mention a period.

**Proof.** Let `L` be a finite list that contains the kernel of `a`. Fix `k` and `r < b^k` and
divide: `x + p r = b^k m' + r'` and `y + q r = b^k n' + s'` with `r', s' < b^k`. Then
`m' ≤ x + p` and `n' ≤ y + q`, and

`a (x + p (b^k n + r)) (y + q (b^k n + r)) = a (b^k (p n + m') + r') (b^k (q n + n') + s')
  = g (p n + m') (q n + n')`

for the member `g` of `L` that is the kernel element `(k, r', s')`. So every slice is one of the
functions `n ↦ g (p n + m') (q n + n')` with `g` in `L`, `m' ≤ x + p` and `n' ≤ y + q`. The centre
column is the line `x = y = 0`, `p = q = 1`. The step from Problem 3 is
`Rule30UniversalRadixAutomaticity.problem3_hierarchy_excludes_all_radix_automatic_and_kernels`.
For `dilation`, each kernel element `(e, 0, 0)` is a member of the finite list `L`, so two
exponents share a member (`Rule30NoGroupCover.pigeon_le`).

**Scope.** Nothing here decides whether the diagram has a finite `2^v`-kernel. The hypotheses of
`not_finiteKernel_of_center` and of the three theorems from Problem 3 are open: no proof is known
that the centre column has an infinite kernel in any base, and Problem 3 is open. The converse of
`finiteRadixKernel_center` is not claimed. For a base that is not a power of two
`Rule30DiagramAutomaticity.not_finiteKernel` already holds without any hypothesis. No theorem of
the kit is known to contradict `center_dilation`.

**Relation to Problem 1.** The implications go one way only. Here a centre column without a
finite `b`-kernel gives a diagram without a finite `b`-kernel (`not_finiteKernel_of_center`), and
by `Rule30AutomaticBridge.problem1_of_not_hasFiniteRadixKernel` the same hypothesis gives
`Problem1`. Nothing is proved between the two conclusions: a diagram without a finite kernel does
not give `Problem1` and says nothing about the kernel of the centre column, and `Problem1` gives
nothing about the diagram. So a proof that the diagram is not `2^v`-automatic would not settle
Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30DiagramLineKernel

set_option autoImplicit false

open Rule30Diagonals Rule30Jen Rule30Prize Rule30Problem3 Rule30DiagramAutomaticity
open Rule30UniversalRadixAutomaticity

/-- The index of a point of the line in the block form of the kernel. -/
theorem line_index {x p B t r m' r' : Nat} (hX : B * m' + r' = x + p * r) :
    x + p * (B * t + r) = B * (p * t + m') + r' := by
  rw [Nat.mul_add p, Nat.mul_add B, Nat.mul_left_comm p B t]
  omega

/-- The quotient of `x + p r` by `B` is at most `x + p` when `r < B`. -/
theorem line_quot_le {x p B r : Nat} (hr : r < B) : (x + p * r) / B ≤ x + p := by
  apply Nat.div_le_of_le_mul
  have h1 : p * r ≤ p * B := Nat.mul_le_mul_left p (Nat.le_of_lt hr)
  have h2 : x * 1 ≤ x * B := Nat.mul_le_mul_left x (by omega)
  rw [Nat.mul_add, Nat.mul_comm B x, Nat.mul_comm B p]
  omega

/-- The candidates for the slices of a line: the members of `L` read along the lines of the same
direction that start at `(m', n')` with `m' ≤ M` and `n' ≤ N`. -/
def lineList (L : List (Nat → Nat → Bool)) (p q M N : Nat) : List (Nat → Bool) :=
  L.flatMap fun g => (List.range (M + 1)).flatMap fun m' =>
    (List.range (N + 1)).map fun n' => fun t => g (p * t + m') (q * t + n')

theorem mem_lineList {L : List (Nat → Nat → Bool)} {g : Nat → Nat → Bool} (hg : g ∈ L)
    {p q M N m' n' : Nat} (hm : m' ≤ M) (hn : n' ≤ N) :
    (fun t => g (p * t + m') (q * t + n')) ∈ lineList L p q M N := by
  unfold lineList
  exact List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨m', List.mem_range.2 (by omega),
    List.mem_map.2 ⟨n', List.mem_range.2 (by omega), rfl⟩⟩⟩

/-- **Every line of a sequence with a finite kernel has finitely many slices.** -/
theorem line_slices {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool} (h : FiniteKernel b a)
    (x y p q : Nat) :
    FiniteListCoversRadixSlices b (fun t => a (x + p * t) (y + q * t)) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨lineList L p q (x + p) (y + q), fun k r hr => ?_⟩
  have hB : 0 < b ^ k := Nat.pow_pos hb
  obtain ⟨g, hg, hgE⟩ := hL k ((x + p * r) % b ^ k) ((y + q * r) % b ^ k)
    (Nat.mod_lt _ hB) (Nat.mod_lt _ hB)
  refine ⟨fun t => g (p * t + (x + p * r) / b ^ k) (q * t + (y + q * r) / b ^ k),
    mem_lineList hg (line_quot_le hr) (line_quot_le hr), fun n => ?_⟩
  show a (x + p * (b ^ k * n + r)) (y + q * (b ^ k * n + r)) = _
  rw [line_index (Nat.div_add_mod (x + p * r) (b ^ k)),
    line_index (Nat.div_add_mod (y + q * r) (b ^ k))]
  exact hgE _ _

/-- **Every line of a sequence with a finite `b`-kernel has a finite radix kernel**, `b ≥ 2`. -/
theorem finiteRadixKernel_line {b : Nat} (hb : 2 ≤ b) {a : Nat → Nat → Bool}
    (h : FiniteKernel b a) (x y p q : Nat) :
    HasFiniteRadixKernel b hb (fun t => a (x + p * t) (y + q * t)) :=
  (finite_radix_kernel_characterization_for_all_bases b hb _).2.2
    (line_slices (by omega) h x y p q)

/-- **Every line of a sequence with a finite `b`-kernel is `b`-automatic**, `b ≥ 2`. -/
theorem isRadixAutomatic_line {b : Nat} (hb : 2 ≤ b) {a : Nat → Nat → Bool}
    (h : FiniteKernel b a) (x y p q : Nat) :
    IsRadixAutomatic b hb (fun t => a (x + p * t) (y + q * t)) :=
  (finite_radix_kernel_characterization_for_all_bases b hb _).1.2
    (finiteRadixKernel_line hb h x y p q)

/-- The centre column is the main diagonal of the diagram. -/
theorem center_line : (fun t => diagram (0 + 1 * t) (0 + 1 * t)) = center := by
  funext t
  show diagram (0 + 1 * t) (0 + 1 * t) = cell t 0
  rw [Nat.zero_add, Nat.one_mul]
  exact diagram_center t

/-- **A finite kernel of the diagram gives a finite kernel of the centre column.** -/
theorem finiteRadixKernel_center {b : Nat} (hb : 2 ≤ b) (h : FiniteKernel b diagram) :
    HasFiniteRadixKernel b hb center := by
  have h1 := finiteRadixKernel_line hb h 0 0 1 1
  rw [center_line] at h1
  exact h1

/-- A column west of the centre is a line of the diagram. -/
theorem west_line (c : Nat) :
    (fun t => diagram (0 + 1 * t) (c + 1 * t)) = fun t => cell t (-(c : Int)) := by
  funext t
  rw [Nat.zero_add, Nat.one_mul]
  show cell t ((t : Int) - ((c + t : Nat) : Int)) = cell t (-(c : Int))
  congr 1
  omega

/-- A column east of the centre, read from the time `c` when the pattern reaches it, is a line of
the diagram. -/
theorem east_line (c : Nat) :
    (fun t => diagram (c + 1 * t) (0 + 1 * t)) = fun t => cell (c + t) (c : Int) := by
  funext t
  rw [Nat.zero_add, Nat.one_mul]
  show cell (c + t) (((c + t : Nat) : Int) - (t : Int)) = cell (c + t) (c : Int)
  congr 1
  omega

/-- **A finite kernel of the diagram gives a finite kernel of every western column.** -/
theorem finiteRadixKernel_west_column {b : Nat} (hb : 2 ≤ b) (h : FiniteKernel b diagram)
    (c : Nat) : HasFiniteRadixKernel b hb (fun t => cell t (-(c : Int))) := by
  have h1 := finiteRadixKernel_line hb h 0 c 1 1
  rw [west_line c] at h1
  exact h1

/-- **A finite kernel of the diagram gives a finite kernel of every eastern column**, read from
the time `c`. -/
theorem finiteRadixKernel_east_column {b : Nat} (hb : 2 ≤ b) (h : FiniteKernel b diagram)
    (c : Nat) : HasFiniteRadixKernel b hb (fun t => cell (c + t) (c : Int)) := by
  have h1 := finiteRadixKernel_line hb h c 0 1 1
  rw [east_line c] at h1
  exact h1

/-- **An infinite kernel of the centre column gives an infinite kernel of the diagram.** -/
theorem not_finiteKernel_of_center {b : Nat} (hb : 2 ≤ b)
    (h : ¬ HasFiniteRadixKernel b hb center) : ¬ FiniteKernel b diagram :=
  fun hk => h (finiteRadixKernel_center hb hk)

/-- **Problem 3 in its weakest form excludes a finite kernel of the diagram in every base.** -/
theorem not_finiteKernel_of_problem3Robust (h : Problem3Robust) (b : Nat) (hb : 2 ≤ b) :
    ¬ FiniteKernel b diagram :=
  not_finiteKernel_of_center hb
    (problem3_hierarchy_excludes_all_radix_automatic_and_kernels.1 h b hb).2.2.1

/-- **Problem 3 in its weakest form excludes an automatic diagram in every base.** -/
theorem not_isAutomatic2D_of_problem3Robust (h : Problem3Robust) (b : Nat) (hb : 2 ≤ b) :
    ¬ IsAutomatic2D b diagram :=
  fun ha => not_finiteKernel_of_problem3Robust h b hb (finiteKernel_of_isAutomatic2D hb ha)

/-- **The prize's formal Problem 3 excludes a finite kernel of the diagram in every base.** -/
theorem not_finiteKernel_of_problem3 (h : Problem3) (b : Nat) (hb : 2 ≤ b) :
    ¬ FiniteKernel b diagram :=
  not_finiteKernel_of_center hb
    (problem3_hierarchy_excludes_all_radix_automatic_and_kernels.2.2 h b hb).2.2

/-- **A sequence with a finite kernel agrees with itself at two dyadic scales**: its values at
the points `(b^A m, b^A n)` and `(b^B m, b^B n)` are equal for some `A < B`. -/
theorem dilation {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool} (h : FiniteKernel b a) :
    ∃ A B, A < B ∧ ∀ m n, a (b ^ A * m) (b ^ A * n) = a (b ^ B * m) (b ^ B * n) := by
  obtain ⟨L, hL⟩ := h
  have hex : ∀ e, ∃ g, g ∈ L ∧ ∀ m n, a (b ^ e * m) (b ^ e * n) = g m n := fun e => by
    obtain ⟨g, hg, hgE⟩ := hL e 0 0 (Nat.pow_pos hb) (Nat.pow_pos hb)
    exact ⟨g, hg, fun m n => hgE m n⟩
  obtain ⟨A, B, hAB, _, he⟩ := Rule30NoGroupCover.pigeon_le L
    (fun e => Classical.choose (hex e)) (fun e => (Classical.choose_spec (hex e)).1)
  have he' : Classical.choose (hex A) = Classical.choose (hex B) := he
  refine ⟨A, B, hAB, fun m n => ?_⟩
  rw [(Classical.choose_spec (hex A)).2 m n, (Classical.choose_spec (hex B)).2 m n, he']

/-- **A finite kernel of the diagram makes the centre column agree with itself at two scales.** -/
theorem center_dilation {b : Nat} (hb : 0 < b) (h : FiniteKernel b diagram) :
    ∃ A B, A < B ∧ ∀ m, center (b ^ A * m) = center (b ^ B * m) := by
  obtain ⟨A, B, hAB, hd⟩ := dilation hb h
  refine ⟨A, B, hAB, fun m => ?_⟩
  have h1 := hd m m
  rw [diagram_center, diagram_center] at h1
  exact h1

end Rule30DiagramLineKernel
end Ruliology.CellularAutomata
