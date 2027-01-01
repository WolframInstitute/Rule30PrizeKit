module

public import Ruliology.CellularAutomata.Rule30BackwardKernelTransfer

/-!
# Rule 30: a finite kernel gives the numbers of rows with a given period one linear recurrence

`Rule30DiagramAutomaticity` leaves open whether the space-time diagram of the single black cell,
`diagram t j = cell t (t - j) = R j t`, is automatic in a base `2^v`. The kit bounds two counts
under a finite `2^v`-kernel: the backward rows `back r` with the eventual period `3 * 2^m`
(`Rule30BackwardKernelTransfer`) and the left diagonals `D u` with the eventual period `2^n`
(`Rule30LeftKernelTransfer`). This module shows that a finite `2^v`-kernel makes each of the two
counts satisfy an exact linear recurrence, by one statement about every two-dimensional sequence
with a finite kernel. The recurrence for the doubling depths `d n` of `Rule30ConeCube`
(`Rule30KernelDepthCeiling.doubling_recurrence_of_finiteKernel`) is an instance of the same
statement, `recurrence_of_finiteKernel`: `d n` is the number of right diagonals `R 0, R 1, …` up to
the first one without the eventual period `2^n`.

* `count_recurrence_of_kernel`: **let the list `L` contain the `b`-kernel of a sequence
  `a : ℕ → ℕ → Bool`, `b ≥ 1`, and for each `n` let `c n` be the number of rows `a 0, a 1, …` up
  to the first one without the eventual period `q b^n`. Then there are `P ≥ 1` and `N` such that
  `c (n + 2 P) + b^P c n = (b^P + 1) c (n + P)` for every `n ≥ N`.** So for `b ≥ 2`, on each
  residue class modulo `P` the count has the closed form `c (n0 + j P) = α b^(j P) + β` with
  rational `α` and `β`, for all large `j`.
* `leading_digits_of_kernel`: with the same `L` and `c` there are `e` and `d ≥ 1` such that
  `c (e + k + d) / b^(e + d) = c (e + k) / b^e` for every `k` (division of natural numbers).
* `finiteKernel_of_pow`: a finite `b^v`-kernel, `v ≥ 1`, is a finite `b`-kernel.
* `recurrence_of_finiteKernel`: if `a` has a finite `2^v`-kernel, `v ≥ 1`, and row `i` of `a` has
  the eventual period `q 2^i`, then the counts `c n` for the periods `q 2^n` satisfy the recurrence
  for `b = 2`, and `c n < c (n + P)`, so that `α > 0`.
* `finiteKernel_back`, `finiteKernel_left`, `finiteKernel_right`: a finite `b`-kernel of the diagram
  is a finite `b`-kernel of the backward rows `(r, j) ↦ back r j`, of the left diagonals
  `(u, t) ↦ D u t` and of the right diagonals `(j, t) ↦ R j t`.
* `backward_recurrence_of_finiteKernel`: **let `J m` be the number of backward rows
  `back 0, back 1, …` up to the first one without the eventual period `3 * 2^m`
  (`exists_backward_count`). A finite `2^v`-kernel of the diagram, `v ≥ 1`, gives `P ≥ 1` and `N`
  such that, for every `m ≥ N`, `J (m + 2 P) + 2^P J m = (2^P + 1) J (m + P)` and
  `J m < J (m + P)`.**
* `left_recurrence_of_finiteKernel`: the same for the number `A n` of left diagonals
  `D 0, D 1, …` up to the first one without the eventual period `2^n` (`exists_left_count`).
* `not_finiteKernel_two_pow_of_backward_recurrence`, `not_finiteKernel_two_pow_of_left_recurrence`,
  `not_isAutomatic2D_two_pow_of_backward_recurrence`,
  `not_isAutomatic2D_two_pow_of_left_recurrence`: so the diagram has no finite kernel in any base
  `2^v`, `v ≥ 1`, and is not `2^v`-automatic, if for all `P ≥ 1` and `N` some `m ≥ N` has
  `J (m + 2 P) + 2^P J m ≠ (2^P + 1) J (m + P)`, or if the same holds for `A`.
* `recurrence_hyp_of_periods_hyp`: these two criteria contain
  `Rule30BackwardKernelTransfer.not_finiteKernel_two_pow_of_backward_periods` and
  `Rule30LeftKernelTransfer.not_finiteKernel_two_pow_of_left_periods`. For every sequence whose row
  `i` has the eventual period `q 2^i`, such as `back` with `q = 3` and `D` with `q = 1`, common
  eventual periods of the first `l` rows that are `o(l)` along a subsequence break all the
  recurrences.

**Proof.** Row `b^e m + r` of `a` has the eventual period `b^e Q` exactly when the kernel elements
of the scale `b^e` with the first residue `r` have the eventual period `Q` in their row `m`
(`row_evPer_iff`). Some two scales `e` and `e + d` have the same kernel elements in `L`
(`same_props`), so all rows before `b^e m` have the eventual period `q b^(e + k)` exactly when all
rows before `b^(e + d) m` have the eventual period `q b^(e + k + d)` (`scale_rows`), which gives
`leading_digits_of_kernel`. The remaining digits of `c (e + k)` and `c (e + k + d)`, and the next
block, depend only on which kernel elements in `L` have the eventual period `q b^k` in their row
`c (e + k) / b^e` (`SameRows`, `sameRows_step`, `sameRows_rows`). There are finitely many such
states, so they repeat (`rows_pigeon`, `periodic_of_step`), and with them the error
`c (n + d) - b^d c n`. An error that is eventually periodic in `n` gives the recurrence
(`recurrence_of_same_error`). If row `i` has the eventual period `q 2^i`, then `c n ≥ n + 1`, and
the recurrence gives `c n < c (n + P)` (`strict_of_recurrence`).

For rule 30, a kernel element of the backward rows is a limit of kernel elements of the diagram
(`Rule30BackwardKernelTransfer.back_eq`), a kernel element of the left diagonals is one of the
diagram read along lines of slope `2` (`Rule30KernelLineTransfer.D_eq_diagram`), and the right
diagonals are the transpose of the diagram. The recurrence bounds the count by a multiple of `2^e`
(`linear_of_recurrence`), which gives `recurrence_hyp_of_periods_hyp`.

**Computed values.** `J 0, …, J 5` are `4, 10, 18, 66, 5501, 1711283`. They break the recurrence
for `P = 1` at `m = 0, 1, 2, 3` and for `P = 2` at `m = 0, 1`, which is every case that six values
decide. `A 0, …, A 4` are `3, 8, 29, 400, 87867`. They break the recurrence for `P = 1` at
`n = 0, 1, 2` and for `P = 2` at `n = 0`, which is every case that five values decide. The values
`J 0, …, J 3` and `A 0, …, A 3` are exact, the larger ones are computed on finite windows. None of
them is proved here, and a few values are no evidence about large scales.

**Scope.** This does not prove that the diagram is not `2^v`-automatic, and it does not prove any
of the recurrences without the finite kernel. The hypotheses of the two criteria, that `J` or `A`
breaks every recurrence at arbitrarily large scales, are open, and nothing here proves them. The
closed form is stated only as the recurrence, and `α`, `β`, `P` and `N` are not computed; `P` and
`N` may differ for `J` and `A`. Nothing is claimed about the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30KernelPeriodRecurrence

set_option autoImplicit false

open Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded Rule30DiagramAutomaticity
open Rule30KernelLineTransfer (evPer_of_residues linear_of_pow D_eq_diagram)
open Rule30BackwardKernelTransfer

/-! ### Kernels in the base `b` and in the base `b^v` -/

/-- **A finite `b^v`-kernel, `v ≥ 1`, is a finite `b`-kernel.** -/
theorem finiteKernel_of_pow {b v : Nat} (hb : 0 < b) (hv : 1 ≤ v) {a : Nat → Nat → Bool}
    (h : FiniteKernel (b ^ v) a) : FiniteKernel b a := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.flatMap fun g => (List.range v).flatMap fun i => (List.range (b ^ i)).flatMap fun r =>
    (List.range (b ^ i)).map fun s => fun m n => g (b ^ i * m + r) (b ^ i * n + s), ?_⟩
  intro e r s hr hs
  have he : b ^ e = (b ^ v) ^ (e / v) * b ^ (e % v) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  have hX : 0 < (b ^ v) ^ (e / v) := Nat.pow_pos (Nat.pow_pos hb)
  obtain ⟨g, hg, hga⟩ := hL (e / v) (r % (b ^ v) ^ (e / v)) (s % (b ^ v) ^ (e / v))
    (Nat.mod_lt _ hX) (Nat.mod_lt _ hX)
  have hr1 : r / (b ^ v) ^ (e / v) < b ^ (e % v) :=
    (Nat.div_lt_iff_lt_mul hX).2 (by rw [Nat.mul_comm, ← he]; exact hr)
  have hs1 : s / (b ^ v) ^ (e / v) < b ^ (e % v) :=
    (Nat.div_lt_iff_lt_mul hX).2 (by rw [Nat.mul_comm, ← he]; exact hs)
  refine ⟨fun m n => g (b ^ (e % v) * m + r / (b ^ v) ^ (e / v))
      (b ^ (e % v) * n + s / (b ^ v) ^ (e / v)), ?_, fun m n => ?_⟩
  · exact List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨e % v,
      List.mem_range.2 (Nat.mod_lt _ (by omega)), List.mem_flatMap.2 ⟨_, List.mem_range.2 hr1,
        List.mem_map.2 ⟨_, List.mem_range.2 hs1, rfl⟩⟩⟩⟩
  · have h1 : b ^ e * m + r = (b ^ v) ^ (e / v) * (b ^ (e % v) * m + r / (b ^ v) ^ (e / v)) +
        r % (b ^ v) ^ (e / v) := by
      have := Nat.div_add_mod r ((b ^ v) ^ (e / v))
      rw [he, Nat.mul_add, Nat.mul_assoc]; omega
    have h2 : b ^ e * n + s = (b ^ v) ^ (e / v) * (b ^ (e % v) * n + s / (b ^ v) ^ (e / v)) +
        s % (b ^ v) ^ (e / v) := by
      have := Nat.div_add_mod s ((b ^ v) ^ (e / v))
      rw [he, Nat.mul_add, Nat.mul_assoc]; omega
    show a (b ^ e * m + r) (b ^ e * n + s) = g _ _
    rw [h1, h2]
    exact hga _ _

/-! ### The periods of the rows of a sequence with a finite kernel -/

/-- `g` is an element of the `b`-kernel of `a` at the scale `b^e`. -/
def Scale (b : Nat) (a : Nat → Nat → Bool) (e : Nat) (g : Nat → Nat → Bool) : Prop :=
  ∃ r s, r < b ^ e ∧ s < b ^ e ∧ ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n

/-- Row `m` with the period `Q` and row `m'` with the period `Q'` look the same in the kernel: each
kernel element in `L` has the eventual period `Q` in its row `m` exactly when it has the eventual
period `Q'` in its row `m'`. -/
def SameRows (b : Nat) (a : Nat → Nat → Bool) (L : List (Nat → Nat → Bool))
    (m Q m' Q' : Nat) : Prop :=
  ∀ g, g ∈ L → (∃ e, Scale b a e g) → (EvPer (g m) Q ↔ EvPer (g m') Q')

/-- The residue `t` at the scale `b^d` after the residue `r` at the scale `b^e` is the residue
`b^e t + r` at the scale `b^(e + d)`. -/
theorem scale_add (b e d m t r : Nat) :
    b ^ e * (b ^ d * m + t) + r = b ^ (e + d) * m + (b ^ e * t + r) := by
  rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_add]; omega

/-- The combined residue is less than `b^(e + d)`. -/
theorem scale_lt {b e d t r : Nat} (ht : t < b ^ d) (hr : r < b ^ e) :
    b ^ e * t + r < b ^ (e + d) := by
  have h := Nat.mul_le_mul_left (b ^ e) (Nat.succ_le_of_lt ht)
  rw [Nat.mul_succ] at h
  rw [Nat.pow_add]; omega

/-- A kernel element of a kernel element of `a` is a kernel element of `a`. -/
theorem scale_trans {b e d : Nat} {a g g' : Nat → Nat → Bool} (h : Scale b a e g)
    (h' : Scale b g d g') : Scale b a (e + d) g' := by
  obtain ⟨r, s, hr, hs, hg⟩ := h
  obtain ⟨t, u, ht, hu, hg'⟩ := h'
  exact ⟨_, _, scale_lt ht hr, scale_lt hu hs, fun m n => by
    rw [← scale_add, ← scale_add, hg, hg']⟩

/-- A list that contains the `b`-kernel of `a` contains the `b`-kernel of every kernel element of
`a`. -/
theorem kernel_of_scale {b e : Nat} {a g : Nat → Nat → Bool} {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) (h : Scale b a e g) :
    ∀ d t u, t < b ^ d → u < b ^ d →
      ∃ g' ∈ L, ∀ m n, g (b ^ d * m + t) (b ^ d * n + u) = g' m n := by
  obtain ⟨r, s, hr, hs, hg⟩ := h
  intro d t u ht hu
  obtain ⟨g', hL', hg'⟩ := hL (e + d) _ _ (scale_lt ht hr) (scale_lt hu hs)
  exact ⟨g', hL', fun m n => by rw [← hg, ← hg', scale_add, scale_add]⟩

/-- Row `b^e m + r` of `a` has the eventual period `b^e Q` exactly when the kernel elements of the
scale `b^e` with the first residue `r` have the eventual period `Q` in their row `m`. -/
theorem row_evPer_iff {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) {e r : Nat} (hr : r < b ^ e)
    (m Q : Nat) :
    EvPer (a (b ^ e * m + r)) (b ^ e * Q) ↔ ∀ g, g ∈ L → ∀ s, s < b ^ e →
      (∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) → EvPer (g m) Q := by
  have hX : 0 < b ^ e := Nat.pow_pos hb
  constructor
  · rintro ⟨T, hT⟩ g _ s _ hg
    refine ⟨T, fun n hn => ?_⟩
    have h1 := hT (b ^ e * n + s) (by have := Nat.le_mul_of_pos_left n hX; omega)
    rw [← hg, ← hg, Nat.mul_add, Nat.add_right_comm]
    exact h1
  · intro h
    refine evPer_of_residues hX fun s hs => ?_
    obtain ⟨g, hgL, hg⟩ := hL e r s hr hs
    obtain ⟨T, hT⟩ := h g hgL s hs hg
    exact ⟨T, fun n hn => (hg _ _).trans ((hT n hn).trans (hg _ _).symm)⟩

/-- Rows that look the same in the kernel still do after the same refinement. -/
theorem sameRows_step {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) {m Q m' Q' : Nat}
    (hS : SameRows b a L m Q m' Q') {d t : Nat} (ht : t < b ^ d) :
    SameRows b a L (b ^ d * m + t) (b ^ d * Q) (b ^ d * m' + t) (b ^ d * Q') := by
  rintro g _ ⟨e, he⟩
  have hLg := kernel_of_scale hL he
  rw [row_evPer_iff hb hLg ht, row_evPer_iff hb hLg ht]
  exact forall_congr' fun g' => forall_congr' fun hL' => forall_congr' fun s =>
    forall_congr' fun hs => forall_congr' fun hg' =>
      hS g' hL' ⟨e + d, scale_trans he ⟨t, s, ht, hs, hg'⟩⟩

/-- Rows that look the same in the kernel have the same periods in `a`, at every scale and
residue. -/
theorem sameRows_rows {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) {m Q m' Q' : Nat}
    (hS : SameRows b a L m Q m' Q') {e r : Nat} (hr : r < b ^ e) :
    EvPer (a (b ^ e * m + r)) (b ^ e * Q) ↔ EvPer (a (b ^ e * m' + r)) (b ^ e * Q') := by
  have h0 : ∀ m n, a (b ^ 0 * m + 0) (b ^ 0 * n + 0) = a m n := fun m n => by
    rw [Nat.pow_zero, Nat.one_mul, Nat.one_mul]; rfl
  obtain ⟨g, hg, hga⟩ := hL 0 0 0 (by simp) (by simp)
  obtain rfl : a = g := funext fun m => funext fun n => by rw [← hga, h0]
  exact sameRows_step hb hL hS hr a hg ⟨0, 0, 0, by simp, by simp, h0⟩

/-- The rows of `a` before the row `b^e m` have the eventual period `b^e Q` exactly when the kernel
elements of the scale `b^e` have the eventual period `Q` in their rows before the row `m`. -/
theorem below_iff {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) (e m Q : Nat) :
    (∀ i, i < b ^ e * m → EvPer (a i) (b ^ e * Q)) ↔
      ∀ m', m' < m → ∀ g, g ∈ L → Scale b a e g → EvPer (g m') Q := by
  have hX : 0 < b ^ e := Nat.pow_pos hb
  constructor
  · rintro h m' hm' g hgL ⟨r, s, hr, hs, hg⟩
    have h1 := Nat.mul_le_mul_left (b ^ e) (Nat.succ_le_of_lt hm')
    rw [Nat.mul_succ] at h1
    exact (row_evPer_iff hb hL hr m' Q).1 (h _ (by omega)) g hgL s hs hg
  · intro h i hi
    have e1 := Nat.div_add_mod i (b ^ e)
    have hr := Nat.mod_lt i hX
    have hm' : i / b ^ e < m := (Nat.div_lt_iff_lt_mul hX).2 (by rwa [Nat.mul_comm])
    rw [← e1]
    exact (row_evPer_iff hb hL hr (i / b ^ e) Q).2 fun g hgL s hs hg =>
      h _ hm' g hgL ⟨_, s, hr, hs, hg⟩

/-- Two scales with the same kernel elements give the rows before `b^e1 m` and the rows before
`b^e2 m` the same periods, up to the factor of the scale. -/
theorem scale_rows {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) {e1 e2 : Nat}
    (hsc : ∀ g, g ∈ L → (Scale b a e1 g ↔ Scale b a e2 g)) (m Q : Nat) :
    (∀ i, i < b ^ e1 * m → EvPer (a i) (b ^ e1 * Q)) ↔
      ∀ i, i < b ^ e2 * m → EvPer (a i) (b ^ e2 * Q) := by
  rw [below_iff hb hL, below_iff hb hL]
  exact forall_congr' fun m' => forall_congr' fun _ => forall_congr' fun g =>
    forall_congr' fun hgL => imp_congr_left (hsc g hgL)

/-- A property that depends on a number `j` holds for the same elements of a finite list at two
values of `j` (`Rule30Jen.pigeonhole`). -/
theorem same_props {α : Type} (X : List α) (P : Nat → α → Prop) :
    ∃ j1 j2, j1 < j2 ∧ ∀ x, x ∈ X → (P j1 x ↔ P j2 x) := by
  classical
  obtain ⟨j1, j2, h12, _, h⟩ := Rule30Jen.pigeonhole X.length
    (fun j => X.map fun x => decide (P j x)) (fun j => List.length_map _)
  exact ⟨j1, j2, h12, fun x hx => decide_eq_decide.1 (List.map_inj_left.1 h x hx)⟩

/-- Of the tuples of `d` consecutive rows that start at the multiples of `d`, two look the same in
the kernel. -/
theorem rows_pigeon (b : Nat) (a : Nat → Nat → Bool) (L : List (Nat → Nat → Bool)) (d : Nat)
    (F G : Nat → Nat) :
    ∃ j1 j2, j1 < j2 ∧ ∀ c, c < d →
      SameRows b a L (F (j1 * d + c)) (G (j1 * d + c)) (F (j2 * d + c)) (G (j2 * d + c)) := by
  obtain ⟨j1, j2, h12, h⟩ := same_props ((List.range d).flatMap fun c => L.map fun g => (c, g))
    (fun j x => EvPer (x.2 (F (j * d + x.1))) (G (j * d + x.1)))
  exact ⟨j1, j2, h12, fun c hc g hgL _ => h (c, g)
    (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_map_of_mem hgL⟩)⟩

/-- A relation that is kept by the step `d` and holds on `d` consecutive numbers from `j1 d` on,
with the shift `(j2 - j1) d`, holds with that shift from `j1 d` on. -/
theorem periodic_of_step {S : Nat → Nat → Prop} {d j1 j2 : Nat} (hd : 0 < d) (h12 : j1 < j2)
    (hstep : ∀ k k', S k k' → S (k + d) (k' + d))
    (hbase : ∀ c, c < d → S (j1 * d + c) (j2 * d + c)) :
    ∀ k, j1 * d ≤ k → S k (k + (j2 - j1) * d) := by
  have step : ∀ x c, c < d → S (j1 * d + c + x * d) (j2 * d + c + x * d) := by
    intro x
    induction x with
    | zero => intro c hc; simpa using hbase c hc
    | succ x ih =>
      intro c hc
      have h := hstep _ _ (ih c hc)
      rwa [show j1 * d + c + x * d + d = j1 * d + c + (x + 1) * d by rw [Nat.succ_mul]; omega,
        show j2 * d + c + x * d + d = j2 * d + c + (x + 1) * d by rw [Nat.succ_mul]; omega] at h
  intro k hk
  have e := Nat.div_add_mod (k - j1 * d) d
  have hle : j1 * d ≤ j2 * d := Nat.mul_le_mul_right d (Nat.le_of_lt h12)
  have h := step ((k - j1 * d) / d) ((k - j1 * d) % d) (Nat.mod_lt _ hd)
  rw [Nat.mul_comm] at e
  rwa [show j1 * d + (k - j1 * d) % d + (k - j1 * d) / d * d = k by omega,
    show j2 * d + (k - j1 * d) % d + (k - j1 * d) / d * d = k + (j2 - j1) * d by
      rw [Nat.sub_mul]; omega] at h

/-- If the error of `D` over the step `d` is the same at `k` and at `k + w d`, from `k0` on, then
`D` satisfies the recurrence with `P = w d`. -/
theorem recurrence_of_same_error {D : Nat → Nat} {b d w k0 : Nat}
    (hE : ∀ k, k0 ≤ k → D (k + d) + b ^ d * D (k + w * d) = D (k + w * d + d) + b ^ d * D k) :
    ∀ k, k0 ≤ k →
      D (k + 2 * (w * d)) + b ^ (w * d) * D k = (b ^ (w * d) + 1) * D (k + w * d) := by
  intro k hk
  have C : ∀ j, D (k + j * d) + b ^ (j * d) * D (k + w * d) =
      D (k + w * d + j * d) + b ^ (j * d) * D k := by
    intro j
    induction j with
    | zero => simp only [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.one_mul]; omega
    | succ j ih =>
      have E := hE (k + j * d) (by omega)
      rw [show k + j * d + w * d = k + w * d + j * d by omega] at E
      have h1 : b ^ d * D (k + j * d) + b ^ d * (b ^ (j * d) * D (k + w * d)) =
          b ^ d * D (k + w * d + j * d) + b ^ d * (b ^ (j * d) * D k) := by
        rw [← Nat.mul_add, ← Nat.mul_add, ih]
      have e1 : ∀ x, b ^ ((j + 1) * d) * x = b ^ d * (b ^ (j * d) * x) := fun x => by
        rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm (b ^ (j * d)) (b ^ d), Nat.mul_assoc]
      rw [e1, e1, show k + (j + 1) * d = k + j * d + d by rw [Nat.succ_mul]; omega,
        show k + w * d + (j + 1) * d = k + w * d + j * d + d by rw [Nat.succ_mul]; omega]
      omega
  have h := C w
  rw [Nat.add_mul, Nat.one_mul, show k + 2 * (w * d) = k + w * d + w * d by omega]
  omega

/-- Two numbers in blocks of the length `X` that pass the same offsets `r < X` have the same offset
in their blocks. -/
theorem offset_eq {X c c' M M' : Nat} (h1 : X * M ≤ c ∧ c < X * (M + 1))
    (h2 : X * M' ≤ c' ∧ c' < X * (M' + 1))
    (h : ∀ r, r < X → (X * M + r < c ↔ X * M' + r < c')) : c + X * M' = c' + X * M := by
  rw [Nat.mul_add, Nat.mul_one] at h1 h2
  rcases Nat.lt_trichotomy (c - X * M) (c' - X * M') with hlt | heq | hgt
  · have := h (c - X * M) (by omega)
    omega
  · omega
  · have := h (c' - X * M') (by omega)
    omega

/-- If the first `c` rows are the rows up to which all rows have the period `p`, and the block `M`
of the length `X` starts within them, then the row `X M + r` is among them exactly when the rows
`X M, …, X M + r` have the period `p`. -/
theorem in_block_iff {a : Nat → Nat → Bool} {p c X M : Nat}
    (hc : ∀ i, i < c ↔ ∀ i', i' ≤ i → EvPer (a i') p) (hM : X * M ≤ c) (r : Nat) :
    X * M + r < c ↔ ∀ r', r' ≤ r → EvPer (a (X * M + r')) p := by
  constructor
  · intro h r' hr'
    exact (hc _).1 h _ (by omega)
  · intro h
    refine (hc _).2 fun i' hi' => ?_
    rcases Nat.lt_or_ge i' (X * M) with hlt | hge
    · exact (hc i').1 (by omega) i' (Nat.le_refl _)
    · have := h (i' - X * M) (by omega)
      rwa [show X * M + (i' - X * M) = i' by omega] at this

/-- The block `m` of the length `X` starts within the first `c` rows exactly when all rows before
it have the period `p`. -/
theorem block_le_iff {a : Nat → Nat → Bool} {p c : Nat}
    (hc : ∀ i, i < c ↔ ∀ i', i' ≤ i → EvPer (a i') p) (x : Nat) :
    x ≤ c ↔ ∀ i, i < x → EvPer (a i) p := by
  constructor
  · intro h i hi
    exact (hc i).1 (by omega) i (Nat.le_refl _)
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have := (hc c).2 fun i' hi' => h i' (by omega)
    omega

/-- **The leading digits of the number of first rows with a given period.** Let the list `L` contain
the `b`-kernel of `a`, `b ≥ 1`, and for each `n` let `c n` be the number of rows `a 0, a 1, …` up to
the first one without the eventual period `q b^n`. Then there are `e` and `d ≥ 1` such that, for
every `k`, `c (e + k + d) / b^(e + d) = c (e + k) / b^e` (division of natural numbers): for
`b ≥ 2` the digits of `c (e + k + d)` in the base `b` above the last `e + d` are the digits of
`c (e + k)` above the last `e`. -/
theorem leading_digits_of_kernel {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) {q : Nat} {c : Nat → Nat}
    (hc : ∀ n i, i < c n ↔ ∀ i', i' ≤ i → EvPer (a i') (q * b ^ n)) :
    ∃ e d, 1 ≤ d ∧ ∀ k, c (e + k + d) / b ^ (e + d) = c (e + k) / b ^ e := by
  -- two scales have the same kernel elements
  obtain ⟨e1, e2, h12, hsc⟩ := same_props L (fun e g => Scale b a e g)
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ e2 = e1 + d := ⟨e2 - e1, by omega, by omega⟩
  refine ⟨e1, d, hd, fun k => ?_⟩
  -- so the same blocks start within the two counts
  have key : ∀ m, b ^ e1 * m ≤ c (e1 + k) ↔ b ^ (e1 + d) * m ≤ c (e1 + k + d) := fun m => by
    rw [block_le_iff (hc _), block_le_iff (hc _),
      show q * b ^ (e1 + k) = b ^ e1 * (q * b ^ k) by rw [Nat.pow_add]; ac_rfl,
      show q * b ^ (e1 + k + d) = b ^ (e1 + d) * (q * b ^ k) by
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ac_rfl]
    exact scale_rows hb hL hsc m (q * b ^ k)
  have hX1 : 0 < b ^ e1 := Nat.pow_pos hb
  have hX2 : 0 < b ^ (e1 + d) := Nat.pow_pos hb
  apply Nat.le_antisymm
  · exact (Nat.le_div_iff_mul_le hX1).2 (by
      rw [Nat.mul_comm]; exact (key _).2 (Nat.mul_div_le _ _))
  · exact (Nat.le_div_iff_mul_le hX2).2 (by
      rw [Nat.mul_comm]; exact (key _).1 (Nat.mul_div_le _ _))

/-- **The number of first rows with a given period satisfies a linear recurrence in the scale.**
Let the list `L` contain the `b`-kernel of `a`, `b ≥ 1`, and for each `n` let `c n` be the number
of rows `a 0, a 1, …` up to the first one without the eventual period `q b^n`. Then there are
`P ≥ 1` and `N` with `c (n + 2 P) + b^P c n = (b^P + 1) c (n + P)` for every `n ≥ N`. -/
theorem count_recurrence_of_kernel {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) {q : Nat} {c : Nat → Nat}
    (hc : ∀ n i, i < c n ↔ ∀ i', i' ≤ i → EvPer (a i') (q * b ^ n)) :
    ∃ P N, 1 ≤ P ∧ ∀ n, N ≤ n → c (n + 2 * P) + b ^ P * c n = (b ^ P + 1) * c (n + P) := by
  obtain ⟨e1, d, hd, hlead⟩ := leading_digits_of_kernel hb hL hc
  have hX1 : 0 < b ^ e1 := Nat.pow_pos hb
  have hX2 : b ^ (e1 + d) = b ^ e1 * b ^ d := Nat.pow_add b e1 d
  -- the counts from the scale `e1` on, and their blocks of the length `b^e1`
  obtain ⟨D, hDdef⟩ : ∃ D : Nat → Nat, ∀ k, D k = c (e1 + k) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : Nat → Nat, ∀ k, M k = D k / b ^ e1 := ⟨_, fun _ => rfl⟩
  have hD1 : ∀ k i, i < D k ↔ ∀ i', i' ≤ i → EvPer (a i') (b ^ e1 * (q * b ^ k)) := fun k i => by
    rw [hDdef, hc, show q * b ^ (e1 + k) = b ^ e1 * (q * b ^ k) by rw [Nat.pow_add]; ac_rfl]
  have hD2 : ∀ k i, i < D (k + d) ↔ ∀ i', i' ≤ i → EvPer (a i') (b ^ (e1 + d) * (q * b ^ k)) :=
    fun k i => by
      rw [hDdef, hc, show q * b ^ (e1 + (k + d)) = b ^ (e1 + d) * (q * b ^ k) by
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ac_rfl]
  have hB1 : ∀ k, b ^ e1 * M k ≤ D k ∧ D k < b ^ e1 * (M k + 1) := fun k => by
    rw [hMdef]
    exact ⟨Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ hX1⟩
  have hB2 : ∀ k, b ^ (e1 + d) * M k ≤ D (k + d) ∧ D (k + d) < b ^ (e1 + d) * (M k + 1) := by
    intro k
    rw [hMdef, hDdef, hDdef, ← Nat.add_assoc, ← hlead]
    exact ⟨Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (Nat.pow_pos hb)⟩
  -- the step: rows that look the same give the same offsets and the same next rows
  have det : ∀ k k', SameRows b a L (M k) (q * b ^ k) (M k') (q * b ^ k') →
      SameRows b a L (M (k + d)) (q * b ^ (k + d)) (M (k' + d)) (q * b ^ (k' + d)) ∧
        D (k + d) + b ^ d * D k' = D (k' + d) + b ^ d * D k := by
    intro k k' hS
    have o1 : D k + b ^ e1 * M k' = D k' + b ^ e1 * M k :=
      offset_eq (hB1 k) (hB1 k') fun r hr => by
        rw [in_block_iff (hD1 k) (hB1 k).1, in_block_iff (hD1 k') (hB1 k').1]
        exact forall_congr' fun r' => forall_congr' fun hr' =>
          sameRows_rows hb hL hS (Nat.lt_of_le_of_lt hr' hr)
    have o2 : D (k + d) + b ^ (e1 + d) * M k' = D (k' + d) + b ^ (e1 + d) * M k :=
      offset_eq (hB2 k) (hB2 k') fun r hr => by
        rw [in_block_iff (hD2 k) (hB2 k).1, in_block_iff (hD2 k') (hB2 k').1]
        exact forall_congr' fun r' => forall_congr' fun hr' =>
          sameRows_rows hb hL hS (Nat.lt_of_le_of_lt hr' hr)
    have a1 : ∀ x, b ^ (e1 + d) * x = b ^ e1 * (b ^ d * x) := fun x => by
      rw [hX2, Nat.mul_assoc]
    have a2 : ∀ x, b ^ (e1 + d) * x = b ^ d * (b ^ e1 * x) := fun x => by
      rw [hX2, Nat.mul_comm (b ^ e1) (b ^ d), Nat.mul_assoc]
    constructor
    · have b1 := hB2 k
      have b2 := hB2 k'
      rw [Nat.mul_add, Nat.mul_one] at b1 b2
      have hlt : D (k + d) - b ^ (e1 + d) * M k < b ^ d * b ^ e1 := by
        rw [Nat.mul_comm (b ^ d) (b ^ e1), ← hX2]; omega
      have m1 : M (k + d) = b ^ d * M k + (D (k + d) - b ^ (e1 + d) * M k) / b ^ e1 := by
        rw [hMdef, ← Nat.mul_add_div hX1]
        congr 1
        rw [← a1]; omega
      have m2 : M (k' + d) = b ^ d * M k' + (D (k + d) - b ^ (e1 + d) * M k) / b ^ e1 := by
        rw [hMdef, ← Nat.mul_add_div hX1]
        congr 1
        rw [← a1]; omega
      have q1 : ∀ x, q * b ^ (x + d) = b ^ d * (q * b ^ x) := fun x => by
        rw [Nat.pow_add]; ac_rfl
      rw [m1, m2, q1, q1]
      exact sameRows_step hb hL hS ((Nat.div_lt_iff_lt_mul hX1).2 hlt)
    · have h1 : b ^ d * D k + b ^ d * (b ^ e1 * M k') = b ^ d * D k' + b ^ d * (b ^ e1 * M k) := by
        rw [← Nat.mul_add, ← Nat.mul_add, o1]
      rw [a2, a2] at o2
      omega
  -- two tuples of `d` consecutive states agree
  obtain ⟨j1, j2, hj, hbase⟩ := rows_pigeon b a L d M (fun k => q * b ^ k)
  have per := periodic_of_step
    (S := fun k k' => SameRows b a L (M k) (q * b ^ k) (M k') (q * b ^ k')) hd hj
    (fun k k' h => (det k k' h).1) hbase
  have hE : ∀ k, j1 * d ≤ k →
      D (k + d) + b ^ d * D (k + (j2 - j1) * d) = D (k + (j2 - j1) * d + d) + b ^ d * D k :=
    fun k hk => (det k _ (per k hk)).2
  have hrec := recurrence_of_same_error hE
  refine ⟨(j2 - j1) * d, e1 + j1 * d, Nat.mul_pos (by omega) hd, fun n hn => ?_⟩
  have h := hrec (n - e1) (by omega)
  rw [hDdef, hDdef, hDdef] at h
  rwa [show e1 + (n - e1 + 2 * ((j2 - j1) * d)) = n + 2 * ((j2 - j1) * d) by omega,
    show e1 + (n - e1) = n by omega,
    show e1 + (n - e1 + (j2 - j1) * d) = n + (j2 - j1) * d by omega] at h

/-! ### Rows with the eventual periods `q * 2^i` -/

/-- If some row does not have the eventual period `Q`, there is a number `c` of rows up to the first
such row. -/
theorem exists_count {s : Nat → Nat → Bool} {Q : Nat} (h : ∃ j, ¬ EvPer (s j) Q) :
    ∃ c, ∀ i, i < c ↔ ∀ i', i' ≤ i → EvPer (s i') Q := by
  classical
  obtain ⟨j, hj⟩ := h
  obtain ⟨_, _, h1, h2⟩ := Rule30ConeCube.firstFrom_spec (fun i => decide (¬ EvPer (s i) Q))
    (j + 1) 0 j (Nat.zero_le j) (by omega) (decide_eq_true hj)
  exact ⟨_, fun i => ⟨fun hi i' hi' => Classical.not_not.1
      (of_decide_eq_false (h2 i' (Nat.zero_le _) (Nat.lt_of_le_of_lt hi' hi))),
    fun hi => Nat.lt_of_not_le fun hle => of_decide_eq_true h1 (hi _ hle)⟩⟩

/-- The number of rows up to the first one without the eventual period `q 2^n` does not decrease
in `n`. -/
theorem count_mono {s : Nat → Nat → Bool} {q : Nat} {c : Nat → Nat}
    (hc : ∀ n i, i < c n ↔ ∀ i', i' ≤ i → EvPer (s i') (q * 2 ^ n)) {m n : Nat} (h : m ≤ n) :
    c m ≤ c n :=
  Nat.le_of_not_lt fun hlt => Nat.lt_irrefl _ <| (hc n _).2 fun i' hi' =>
    EvPer.of_dvd ((hc m _).1 hlt i' hi') (Nat.mul_dvd_mul_left q (Nat.pow_dvd_pow 2 h))

/-- A sequence with `m < J m` that satisfies the recurrence and does not decrease over the step
`P` increases over it. -/
theorem strict_of_recurrence {J : Nat → Nat} {P N : Nat} (hP : 1 ≤ P)
    (hmono : ∀ m, J m ≤ J (m + P)) (hgrow : ∀ m, m < J m)
    (hrec : ∀ m, N ≤ m → J (m + 2 * P) + 2 ^ P * J m = (2 ^ P + 1) * J (m + P)) :
    ∀ m, N ≤ m → J m < J (m + P) := by
  intro m hm
  apply Classical.byContradiction
  intro hlt
  have heq : J (m + P) = J m := by have := hmono m; omega
  have all : ∀ k, J (m + k * P) = J m ∧ J (m + k * P + P) = J m := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul, Nat.add_zero]; exact ⟨rfl, heq⟩
    | succ k ih =>
      have h := hrec (m + k * P) (by omega)
      rw [show m + k * P + 2 * P = m + k * P + P + P by omega, ih.1, ih.2, Nat.add_mul,
        Nat.one_mul] at h
      rw [show m + (k + 1) * P = m + k * P + P by rw [Nat.succ_mul]; omega]
      exact ⟨ih.2, by omega⟩
  have h1 := (all (J m)).1
  have h2 := hgrow (m + J m * P)
  have h3 := Nat.le_mul_of_pos_right (J m) hP
  omega

/-- **The recurrence in the base `2^v`.** Let `s` have a finite `2^v`-kernel, `v ≥ 1`, let row `i`
of `s` have the eventual period `q 2^i`, and let `c n` be the number of rows `s 0, s 1, …` up to the
first one without the eventual period `q 2^n`. Then there are `P ≥ 1` and `N` such that, for every
`n ≥ N`, `c (n + 2 P) + 2^P c n = (2^P + 1) c (n + P)` and `c n < c (n + P)`. -/
theorem recurrence_of_finiteKernel {v : Nat} (hv : 1 ≤ v) {s : Nat → Nat → Bool}
    (h : FiniteKernel (2 ^ v) s) {q : Nat} (hs : ∀ i, EvPer (s i) (q * 2 ^ i)) {c : Nat → Nat}
    (hc : ∀ n i, i < c n ↔ ∀ i', i' ≤ i → EvPer (s i') (q * 2 ^ n)) :
    ∃ P N, 1 ≤ P ∧ ∀ n, N ≤ n →
      c (n + 2 * P) + 2 ^ P * c n = (2 ^ P + 1) * c (n + P) ∧ c n < c (n + P) := by
  obtain ⟨L, hL⟩ := finiteKernel_of_pow (by decide) hv h
  obtain ⟨P, N, hP, hrec⟩ := count_recurrence_of_kernel (by decide) hL hc
  exact ⟨P, N, hP, fun n hn => ⟨hrec n hn, strict_of_recurrence hP
    (fun n => count_mono hc (Nat.le_add_right n P))
    (fun n => (hc n n).2 fun i' hi' =>
      EvPer.of_dvd (hs i') (Nat.mul_dvd_mul_left q (Nat.pow_dvd_pow 2 hi'))) hrec n hn⟩⟩

/-- A nondecreasing sequence that satisfies the recurrence from `N` on is at most linear in
`2^e`. -/
theorem linear_of_recurrence {J : Nat → Nat} {P N : Nat} (hP : 1 ≤ P)
    (hmono : ∀ m m', m ≤ m' → J m ≤ J m')
    (hrec : ∀ m, N ≤ m → J (m + 2 * P) + 2 ^ P * J m = (2 ^ P + 1) * J (m + P)) :
    ∀ e, J e ≤ 3 * J (N + 2 * P) * 2 ^ e := by
  have hU : 2 ≤ 2 ^ P := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hP
    rwa [Nat.pow_one] at h
  have I : ∀ m, N ≤ m → ∀ k,
      J (m + k * P + P) + 2 ^ P * J m = J (m + P) + 2 ^ P * J (m + k * P) := by
    intro m hm k
    induction k with
    | zero => simp only [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      have h := hrec (m + k * P) (by omega)
      rw [Nat.add_mul, Nat.one_mul, show m + k * P + 2 * P = m + k * P + P + P by omega] at h
      rw [show m + (k + 1) * P = m + k * P + P by rw [Nat.succ_mul]; omega]
      omega
  have Bd : ∀ m, N ≤ m → ∀ k,
      J (m + k * P) + J (m + P) ≤ 2 ^ (k * P) * (J m + 2 * J (m + P)) := by
    intro m hm k
    induction k with
    | zero => simp only [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.one_mul]; omega
    | succ k ih =>
      have i := I m hm k
      have s2 : 2 * J (m + P) ≤ 2 ^ P * J (m + P) := Nat.mul_le_mul_right _ hU
      have s3 := Nat.mul_le_mul_left (2 ^ P) ih
      rw [Nat.mul_add] at s3
      rw [show m + (k + 1) * P = m + k * P + P by rw [Nat.succ_mul]; omega,
        show (k + 1) * P = P + k * P by rw [Nat.succ_mul]; omega, Nat.pow_add, Nat.mul_assoc]
      omega
  intro e
  have hA : ∀ m, m ≤ N + 2 * P → J m ≤ J (N + 2 * P) := fun m h => hmono _ _ h
  rcases Nat.lt_or_ge e N with he | he
  · have h1 := hA e (by omega)
    have h3 := Nat.mul_le_mul_left (3 * J (N + 2 * P)) (Nat.one_le_two_pow (n := e))
    omega
  · have ed := Nat.div_add_mod (e - N) P
    rw [Nat.mul_comm] at ed
    have hmod := Nat.mod_lt (e - N) (show 0 < P by omega)
    have b := Bd (N + (e - N) % P) (by omega) ((e - N) / P)
    rw [show N + (e - N) % P + (e - N) / P * P = e by omega] at b
    have h1 := hA (N + (e - N) % P) (by omega)
    have h2 := hA (N + (e - N) % P + P) (by omega)
    have h3 : 2 ^ ((e - N) / P * P) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 := Nat.mul_le_mul_left (2 ^ ((e - N) / P * P))
      (show J (N + (e - N) % P) + 2 * J (N + (e - N) % P + P) ≤ 3 * J (N + 2 * P) by omega)
    have h5 := Nat.mul_le_mul_left (3 * J (N + 2 * P)) h3
    rw [Nat.mul_comm (3 * J (N + 2 * P)) (2 ^ ((e - N) / P * P))] at h5
    omega

/-- **Common periods that are sublinear in the number of rows break every recurrence.** If row `i`
of `s` has the eventual period `q 2^i`, and for every `C` there are `Q ≥ 1` and more than `C Q`
first rows with the common eventual period `Q`, then the counts `c n` of
`recurrence_of_finiteKernel` satisfy none of the recurrences. -/
theorem recurrence_hyp_of_periods_hyp {s : Nat → Nat → Bool} {q : Nat}
    (hs : ∀ i, EvPer (s i) (q * 2 ^ i)) {c : Nat → Nat}
    (hc : ∀ n i, i < c n ↔ ∀ i', i' ≤ i → EvPer (s i') (q * 2 ^ n))
    (h : ∀ C, ∃ l Q, 0 < Q ∧ (∀ i, i < l → EvPer (s i) Q) ∧ C * Q < l) :
    ∀ P N, 1 ≤ P → ∃ n, N ≤ n ∧ c (n + 2 * P) + 2 ^ P * c n ≠ (2 ^ P + 1) * c (n + P) := by
  intro P N hP
  apply Classical.byContradiction
  intro hno
  have hlin := linear_of_recurrence hP (fun _ _ => count_mono hc) fun n hn =>
    Classical.byContradiction fun hne => hno ⟨n, hn, hne⟩
  obtain ⟨l, Q, hQ, hPer, hl⟩ := h (3 * c (N + 2 * P) * 2 ^ 1)
  refine absurd (linear_of_pow (v := 1) (Nat.le_refl 1) hs (fun e l hl => ?_) hQ hPer)
    (Nat.not_le.2 hl)
  rw [Nat.pow_one] at hl ⊢
  exact Nat.le_trans ((block_le_iff (hc e) l).2 hl) (hlin e)

/-! ### The backward rows and the left diagonals of rule 30 -/

/-- **A finite kernel of the diagram is a finite kernel of the backward rows.** Let `r < b^e`, and
let `δ ≤ 1` and `r' < b^e` be the numbers with `b^e δ = r' + r`. The kernel element of `back` with
the residues `(r, s)` at the scale `b^e` is the limit, as `N` grows, of the kernel element of the
diagram with the residues `(r', s)` read at the time `2^N - (m + δ)`. -/
theorem finiteKernel_back {b : Nat} (h : FiniteKernel b diagram) : FiniteKernel b back := by
  classical
  obtain ⟨L, hL⟩ := h
  refine ⟨L.flatMap fun g => [0, 1].map fun δ => fun m n =>
    decide (∃ T, ∀ N, T ≤ N → g (2 ^ N - (m + δ)) n = true), fun e r s hr hs => ?_⟩
  obtain ⟨δ, r', hδ, hr', he⟩ : ∃ δ r', δ ∈ [0, 1] ∧ r' < b ^ e ∧ b ^ e * δ = r' + r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact ⟨0, 0, by simp, hr, rfl⟩
    · exact ⟨1, b ^ e - r, by simp, by omega, by omega⟩
  obtain ⟨g, hg, hga⟩ := hL e r' s hr' hs
  refine ⟨_, List.mem_flatMap.2 ⟨g, hg, List.mem_map_of_mem hδ⟩, fun m n => ?_⟩
  have hδ1 : δ ≤ 1 := by simp at hδ; omega
  have key : ∀ N, b ^ e * n + s + m + 1 ≤ N →
      g (2 ^ N - (m + δ)) n = back (b ^ e * m + r) (b ^ e * n + s) := by
    intro N hN
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    obtain ⟨z, hz⟩ : ∃ z, 2 ^ N = m + δ + z := ⟨2 ^ N - (m + δ), by omega⟩
    have h3 : b ^ e * 2 ^ N = b ^ e * m + r + (b ^ e * z + r') := by
      rw [hz, Nat.mul_add, Nat.mul_add, he]; omega
    rw [← hga, back_eq (n := N) (c := b ^ e) (by omega) (by omega), h3, hz,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  show _ = decide _
  cases hx : back (b ^ e * m + r) (b ^ e * n + s) with
  | true => exact (decide_eq_true ⟨_, fun N hN => (key N hN).trans hx⟩).symm
  | false =>
    refine (decide_eq_false fun ⟨T, hT⟩ => ?_).symm
    have h1 := hT (T + (b ^ e * n + s + m + 1)) (Nat.le_add_right _ _)
    rw [key _ (Nat.le_add_left _ _), hx] at h1
    exact absurd h1 (by decide)

/-- **A finite kernel of the diagram is a finite kernel of the left diagonals** `(u, t) ↦ D u t`:
with `2 s + b^e - r = b^e c + s'`, `s' < b^e`, the kernel element with the residues `(r, s)` at
the scale `b^e` is the kernel element of the diagram with the residues `(s, s')` read at
`(t, 2 t + c - (u + 1))`, and white where `2 t + c ≤ u`. -/
theorem finiteKernel_left {b : Nat} (hb : 0 < b) (h : FiniteKernel b diagram) :
    FiniteKernel b (fun u t => D u t) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.flatMap fun g => (List.range 3).map fun c => fun u t =>
    if u + 1 ≤ 2 * t + c then g t (2 * t + c - (u + 1)) else false, ?_⟩
  intro e r s hr hs
  have hX : 0 < b ^ e := Nat.pow_pos hb
  obtain ⟨c, hc⟩ : ∃ c, c = (2 * s + b ^ e - r) / b ^ e := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = (2 * s + b ^ e - r) % b ^ e := ⟨_, rfl⟩
  have e1 : b ^ e * c + s' = 2 * s + b ^ e - r := by
    rw [hc, hs']; exact Nat.div_add_mod _ _
  have hs2 : s' < b ^ e := by rw [hs']; exact Nat.mod_lt _ hX
  have hc3 : c < 3 := by rw [hc]; exact (Nat.div_lt_iff_lt_mul hX).2 (by omega)
  obtain ⟨g, hg, hga⟩ := hL e s s' hs hs2
  refine ⟨_, List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨c, List.mem_range.2 hc3, rfl⟩⟩,
    fun m n => ?_⟩
  show D (b ^ e * m + r) (b ^ e * n + s) =
    if m + 1 ≤ 2 * n + c then g n (2 * n + c - (m + 1)) else false
  have k2 : b ^ e * (2 * n) = 2 * (b ^ e * n) := Nat.mul_left_comm _ _ _
  split
  · rename_i hle
    obtain ⟨w, hw⟩ : ∃ w, 2 * n + c = m + 1 + w := ⟨2 * n + c - (m + 1), by omega⟩
    have k1 : b ^ e * (2 * n) + b ^ e * c = b ^ e * m + b ^ e + b ^ e * w := by
      rw [← Nat.mul_add, hw, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [hw, Nat.add_sub_cancel_left, ← hga, D_eq_diagram (by omega)]
    congr 1
    omega
  · rename_i hnle
    have k1 : b ^ e * (2 * n) + b ^ e * c ≤ b ^ e * m := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hlt : 2 * (b ^ e * n + s) < b ^ e * m + r := by omega
    exact cell_eq_false_of_gt _ _ (by omega)

/-- **A finite kernel of the diagram is a finite kernel of the right diagonals** `(j, t) ↦ R j t`,
its transpose. -/
theorem finiteKernel_right {b : Nat} (h : FiniteKernel b diagram) : FiniteKernel b R := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map fun g m n => g n m, fun e r s hr hs => ?_⟩
  obtain ⟨g, hg, hga⟩ := hL e s r hs hr
  exact ⟨_, List.mem_map_of_mem hg, fun m n => hga n m⟩

/-- For each `Q ≥ 1` there is a number `c` of backward rows `back 0, back 1, …` up to the first one
without the eventual period `Q`. -/
theorem exists_backward_count {Q : Nat} (hQ : 0 < Q) :
    ∃ c, ∀ i, i < c ↔ ∀ i', i' ≤ i → EvPer (back i') Q := by
  refine exists_count (Classical.byContradiction fun hno => ?_)
  -- in the base `1` the kernel is the diagram alone
  obtain ⟨C, hC⟩ := linear_count_of_finiteKernel (by decide) hQ finiteKernel_one
  have h := hC 0 (C + 1) fun i _ => by
    rw [Nat.pow_zero, Nat.mul_one]
    exact Classical.byContradiction fun hi => hno ⟨i, hi⟩
  rw [Nat.pow_zero, Nat.mul_one] at h
  omega

/-- For each `Q ≥ 1` there is a number `c` of left diagonals `D 0, D 1, …` up to the first one
without the eventual period `Q`. -/
theorem exists_left_count {Q : Nat} (hQ : 0 < Q) :
    ∃ c, ∀ i, i < c ↔ ∀ i', i' ≤ i → EvPer (D i') Q :=
  let ⟨j, _, hj⟩ := D_period_unbounded Q hQ
  exists_count ⟨j, hj⟩

/-- **A finite `2^v`-kernel gives the periods of the backward rows one linear recurrence.** Let
`J m` be the number of backward rows `back 0, back 1, …` up to the first one without the eventual
period `3 * 2^m` (`J` exists by `exists_backward_count`). If the diagram has a finite `2^v`-kernel,
`v ≥ 1`, there are `P ≥ 1` and `N` such that, for every `m ≥ N`,
`J (m + 2 P) + 2^P J m = (2^P + 1) J (m + P)` and `J m < J (m + P)`. -/
theorem backward_recurrence_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) {J : Nat → Nat}
    (hJ : ∀ m i, i < J m ↔ ∀ i', i' ≤ i → EvPer (back i') (3 * 2 ^ m)) :
    ∃ P N, 1 ≤ P ∧ ∀ m, N ≤ m →
      J (m + 2 * P) + 2 ^ P * J m = (2 ^ P + 1) * J (m + P) ∧ J m < J (m + P) :=
  recurrence_of_finiteKernel hv (finiteKernel_back h) backward_row_periodic hJ

/-- **A finite `2^v`-kernel gives the periods of the left diagonals one linear recurrence.** Let
`A n` be the number of left diagonals `D 0, D 1, …` up to the first one without the eventual
period `2^n` (`A` exists by `exists_left_count`). If the diagram has a finite `2^v`-kernel,
`v ≥ 1`, there are `P ≥ 1` and `N` such that, for every `n ≥ N`,
`A (n + 2 P) + 2^P A n = (2^P + 1) A (n + P)` and `A n < A (n + P)`. -/
theorem left_recurrence_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) {A : Nat → Nat}
    (hA : ∀ n i, i < A n ↔ ∀ i', i' ≤ i → EvPer (D i') (2 ^ n)) :
    ∃ P N, 1 ≤ P ∧ ∀ n, N ≤ n →
      A (n + 2 * P) + 2 ^ P * A n = (2 ^ P + 1) * A (n + P) ∧ A n < A (n + P) :=
  recurrence_of_finiteKernel hv (finiteKernel_left (Nat.two_pow_pos v) h) (q := 1)
    (fun i => by rw [Nat.one_mul]; exact D_periodic i)
    (fun n i => by rw [Nat.one_mul]; exact hA n i)

/-- **Counts of the backward rows without a linear recurrence exclude a finite kernel in every base
`2^v`.** The hypothesis `h` is open. -/
theorem not_finiteKernel_two_pow_of_backward_recurrence {J : Nat → Nat}
    (hJ : ∀ m i, i < J m ↔ ∀ i', i' ≤ i → EvPer (back i') (3 * 2 ^ m))
    (h : ∀ P N, 1 ≤ P → ∃ m, N ≤ m ∧
      J (m + 2 * P) + 2 ^ P * J m ≠ (2 ^ P + 1) * J (m + P)) {v : Nat} (hv : 1 ≤ v) :
    ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨P, N, hP, hrec⟩ := backward_recurrence_of_finiteKernel hv hK hJ
  obtain ⟨m, hm, hne⟩ := h P N hP
  exact hne (hrec m hm).1

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_backward_recurrence {J : Nat → Nat}
    (hJ : ∀ m i, i < J m ↔ ∀ i', i' ≤ i → EvPer (back i') (3 * 2 ^ m))
    (h : ∀ P N, 1 ≤ P → ∃ m, N ≤ m ∧
      J (m + 2 * P) + 2 ^ P * J m ≠ (2 ^ P + 1) * J (m + P)) {v : Nat} (hv : 1 ≤ v) :
    ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_backward_recurrence hJ h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

/-- **Counts of the left diagonals without a linear recurrence exclude a finite kernel in every
base `2^v`.** The hypothesis `h` is open. -/
theorem not_finiteKernel_two_pow_of_left_recurrence {A : Nat → Nat}
    (hA : ∀ n i, i < A n ↔ ∀ i', i' ≤ i → EvPer (D i') (2 ^ n))
    (h : ∀ P N, 1 ≤ P → ∃ n, N ≤ n ∧
      A (n + 2 * P) + 2 ^ P * A n ≠ (2 ^ P + 1) * A (n + P)) {v : Nat} (hv : 1 ≤ v) :
    ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨P, N, hP, hrec⟩ := left_recurrence_of_finiteKernel hv hK hA
  obtain ⟨n, hn, hne⟩ := h P N hP
  exact hne (hrec n hn).1

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_left_recurrence {A : Nat → Nat}
    (hA : ∀ n i, i < A n ↔ ∀ i', i' ≤ i → EvPer (D i') (2 ^ n))
    (h : ∀ P N, 1 ≤ P → ∃ n, N ≤ n ∧
      A (n + 2 * P) + 2 ^ P * A n ≠ (2 ^ P + 1) * A (n + P)) {v : Nat} (hv : 1 ≤ v) :
    ¬ IsAutomatic2D (2 ^ v) diagram := fun hA' =>
  not_finiteKernel_two_pow_of_left_recurrence hA h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA')

end Rule30KernelPeriodRecurrence
end Ruliology.CellularAutomata
