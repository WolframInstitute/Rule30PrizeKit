module

public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30ConeCube

/-!
# Rule 30: the space-time diagram is not automatic in a base that is not a power of two

Read the pattern that rule 30 grows from one black cell in light-cone coordinates: time `t` and
depth `j` from the right edge. That is the two-dimensional sequence
`diagram t j = R j t = cell t (t - j)` on `ℕ × ℕ`, white for `j > 2 t` (`diagram_white`). Read in
this way, row `t` is the binary expansion of the row as a number, least significant digit at the
right edge.

A two-dimensional sequence is `b`-automatic when a finite automaton that reads the base-`b` digits
of both coordinates computes it (`PairAutomaton`, `IsAutomatic2D`; the digits are read least
significant first, as by `Rule30TwoKernelCartier.LSBAutomaton` in one dimension). By Salon's
theorem (Allouche and Shallit, *Automatic Sequences*, ch. 14) that happens exactly when the
`b`-kernel `{(m, n) ↦ a (b^e m + r) (b^e n + s) : r, s < b^e}` is finite (`FiniteKernel`). The
half used here is proved: an automaton has a finite kernel (`finiteKernel_of_isAutomatic2D`).

* `not_isAutomatic2D`, `not_finiteKernel`: **for every base `b ≥ 2` that is not a power of two
  the diagram is not `b`-automatic**: no finite automaton reading the base-`b` digits of time and
  depth computes it, and its `b`-kernel is infinite. For example it is not `3`-automatic and not
  `10`-automatic (`not_finiteKernel_three`, `not_finiteKernel_ten`).
* `per_of_finiteKernel_two_pow`: in a base `2^v`, `v ≥ 1`, a finite kernel would make the periods
  of the right diagonals linear: one `E` gives `R j` the period `2^(k+E)` whenever `j < 2^k`.
* `white_run_of_finiteKernel_two_pow`, `white_run_of_isAutomatic2D_two_pow`: equivalently
  (`per_iff_gap`), row `2^(k+E)` would end in at least `2^k - 1` white cells left of its right
  edge, for every `k`.
* `not_finiteKernel_two_pow`: so the diagram is not `2^v`-automatic as soon as, for every `E`, some
  row `2^(k+E)` has a black cell at a depth `i` with `1 ≤ i < 2^k`.
* `two_pow_le_d_of_finiteKernel_two_pow`, `two_pow_le_d_of_isAutomatic2D_two_pow`,
  `not_finiteKernel_two_pow_of_d`: the same for the doubling depths `d j` of `Rule30ConeCube`, the
  depth of the first black cell left of the right edge of row `2^j`. A finite `2^v`-kernel needs
  `2^k ≤ d (k + E)` for every `k`; the kit has `d j ≤ 2^(j+1)` (`Rule30ConeCube.d_bounds`).

**Proof.** Two facts from `Rule30RightPeriods`: each right diagonal `R j` has the period `2^j`
(`per_R_periodic`), and no power of two `2^k` with `2^(k+1) ≤ j` is a period of it
(`not_per_small`). If the kernel is a finite list, the slices `m ↦ R s (b^e m + r)`,
`r, s < b^e`, of its elements at `n = 0` are finitely many sequences with power-of-two periods. So
they share one period `2^E` (`common_period`), and then `R s` has the period `b^e 2^E`
(`per_of_finiteKernel`). Write `b = 2^v o` with `o` odd. The periods `2^(v e + E) o^e` and
`2^(v e + E + s)` of `R s` have the greatest common divisor `2^(v e + E)`, which is therefore a
period too (`PerF.gcd`). For `o ≥ 3`, `e = E + 2` and `s = b^e - 1` this power of two is at most
`s / 2`, which `not_per_small` excludes.

The definitions are not empty: constant sequences are automatic and have a finite kernel in every
base (`isAutomatic2D_const`, `finiteKernel_const`), and in base `1` every sequence has a finite
kernel, the diagram included (`finiteKernel_one`).

**The base-two case is open**, and the theorems above say what it needs. The doubling depth `d n`
is the first depth at which the period of the right diagonals exceeds `2^n`. It is the sequence
`a(n)` of Rowland (*Local Nested Structure in Rule 30*, Complex Systems 16 (2006)), whose values
grow roughly linearly (`a(40) = 93`), while a finite `2`-kernel needs `d n ≥ 2^(n - E)` for all
`n ≥ E`. So it is enough to show that `d n / 2^n` is not bounded away from zero.

The center column `c(t) = diagram t t` (`diagram_center`) is the diagonal of the diagram: if the
diagram were `b`-automatic, so would be `c`. Nothing is claimed in the other direction, and this
module does not touch the center-column statements of `Rule30TwoKernelCartier` and
`Rule30Equivalents.Automatic`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30DiagramAutomaticity

open Rule30Diagonals Rule30RightPeriods

/-! ### The diagram and its kernel -/

/-- The single seed's space-time diagram in light-cone coordinates: time `t` and depth `j` from
the right edge. -/
def diagram (t j : Nat) : Bool := R j t

/-- The center column is the diagonal of the diagram. -/
theorem diagram_center (t : Nat) : diagram t t = Rule30Jen.cell t 0 := (center_eq_R t).symm

/-- Outside the light cone the diagram is white. -/
theorem diagram_white {t j : Nat} (h : 2 * t < j) : diagram t j = false := R_lt h

/-- The `b`-kernel of a two-dimensional sequence `a` is finite: one finite list contains, up to
pointwise equality, every kernel element `(m, n) ↦ a (b^e m + r) (b^e n + s)` with
`r, s < b^e`. -/
def FiniteKernel (b : Nat) (a : Nat → Nat → Bool) : Prop :=
  ∃ L : List (Nat → Nat → Bool), ∀ e r s, r < b ^ e → s < b ^ e →
    ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n

/-- A constant sequence has a finite kernel in every base. -/
theorem finiteKernel_const (b : Nat) (x : Bool) : FiniteKernel b (fun _ _ => x) :=
  ⟨[fun _ _ => x], fun _ _ _ _ _ => ⟨fun _ _ => x, List.mem_singleton_self _, fun _ _ => rfl⟩⟩

/-- In base `1` the kernel is the sequence alone, so the excluded base `1 = 2^0` is necessary. -/
theorem finiteKernel_one : FiniteKernel 1 diagram := by
  refine ⟨[diagram], fun e r s hr hs => ⟨diagram, List.mem_singleton_self _, fun m n => ?_⟩⟩
  rw [Nat.one_pow] at hr hs
  rw [Nat.one_pow, Nat.one_mul, Nat.one_mul, show r = 0 by omega, show s = 0 by omega]
  rfl

/-! ### Automata -/

/-- A finite automaton that reads the base-`b` digits of a pair `(m, n)` in parallel, least
significant first, with the states `Fin (q + 1)`, and outputs a bit after the last digits. A pair
of zero digits never changes the output, so it does not matter how many leading zeros it reads.
`Rule30TwoKernelCartier.LSBAutomaton` is the one-dimensional version. -/
structure PairAutomaton (b : Nat) where
  q : Nat
  init : Fin (q + 1)
  step : Fin (q + 1) → Nat → Nat → Fin (q + 1)
  out : Fin (q + 1) → Bool
  trail_zero : ∀ s, out (step s 0 0) = out s

/-- The state reached from `s` on the lowest `d` digit pairs of `(m, n)`. -/
def PairAutomaton.run {b : Nat} (A : PairAutomaton b) :
    Fin (A.q + 1) → Nat → Nat → Nat → Fin (A.q + 1)
  | s, 0, _, _ => s
  | s, d + 1, m, n => A.run (A.step s (m % b) (n % b)) d (m / b) (n / b)

/-- The output on `(m, n)`, after `m + n + 1` digit pairs: in a base `b ≥ 2` that is more digits
than either number has (`lt_pow_digits`). -/
def PairAutomaton.eval {b : Nat} (A : PairAutomaton b) (m n : Nat) : Bool :=
  A.out (A.run A.init (m + n + 1) m n)

/-- The two-dimensional sequence `a` is `b`-automatic: a finite automaton computes it. -/
def IsAutomatic2D (b : Nat) (a : Nat → Nat → Bool) : Prop :=
  ∃ A : PairAutomaton b, ∀ m n, A.eval m n = a m n

/-- A constant sequence is automatic in every base. -/
theorem isAutomatic2D_const (b : Nat) (x : Bool) : IsAutomatic2D b (fun _ _ => x) :=
  ⟨⟨0, 0, fun s _ _ => s, fun _ => x, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- Zero digits do not change the output. -/
theorem PairAutomaton.out_run_zero {b : Nat} (A : PairAutomaton b) :
    ∀ d s, A.out (A.run s d 0 0) = A.out s
  | 0, _ => rfl
  | d + 1, s => by
    show A.out (A.run (A.step s (0 % b) (0 % b)) d (0 / b) (0 / b)) = A.out s
    rw [Nat.zero_mod, Nat.zero_div, A.out_run_zero d, A.trail_zero]

/-- Reading `d₁ + d₂` digit pairs is reading `d₁` of them and then `d₂` of the rest. -/
theorem PairAutomaton.run_add {b : Nat} (A : PairAutomaton b) :
    ∀ d₁ d₂ s m n, A.run s (d₁ + d₂) m n = A.run (A.run s d₁ m n) d₂ (m / b ^ d₁) (n / b ^ d₁)
  | 0, d₂, s, m, n => by simp [PairAutomaton.run]
  | d₁ + 1, d₂, s, m, n => by
    rw [show d₁ + 1 + d₂ = (d₁ + d₂) + 1 by omega]
    show A.run (A.step s (m % b) (n % b)) (d₁ + d₂) (m / b) (n / b) =
      A.run (A.run (A.step s (m % b) (n % b)) d₁ (m / b) (n / b)) d₂
        (m / b ^ (d₁ + 1)) (n / b ^ (d₁ + 1))
    rw [A.run_add d₁ d₂, show b ^ (d₁ + 1) = b * b ^ d₁ by rw [Nat.pow_succ, Nat.mul_comm],
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

/-- The lowest `e` digits of `b^e m + r` are those of `r` when `r < b^e`. -/
theorem PairAutomaton.run_low {b : Nat} (A : PairAutomaton b) (hb : 0 < b) :
    ∀ e s m n r t, r < b ^ e → t < b ^ e →
      A.run s e (b ^ e * m + r) (b ^ e * n + t) = A.run s e r t
  | 0, _, _, _, _, _, _, _ => rfl
  | e + 1, s, m, n, r, t, hr, ht => by
    have hr' : r / b < b ^ e := (Nat.div_lt_iff_lt_mul hb).2 (by rw [← Nat.pow_succ]; exact hr)
    have ht' : t / b < b ^ e := (Nat.div_lt_iff_lt_mul hb).2 (by rw [← Nat.pow_succ]; exact ht)
    show A.run (A.step s ((b ^ (e + 1) * m + r) % b) ((b ^ (e + 1) * n + t) % b)) e
        ((b ^ (e + 1) * m + r) / b) ((b ^ (e + 1) * n + t) / b) =
      A.run (A.step s (r % b) (t % b)) e (r / b) (t / b)
    rw [show b ^ (e + 1) = b * b ^ e by rw [Nat.pow_succ, Nat.mul_comm], Nat.mul_assoc,
      Nat.mul_assoc, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mul_add_div hb, Nat.mul_add_div hb,
      A.run_low hb e _ m n _ _ hr' ht']

/-- Once all digits are read, reading more does not change the output. -/
theorem PairAutomaton.out_run_stable {b : Nat} (A : PairAutomaton b) {s : Fin (A.q + 1)}
    {d m n : Nat} (hm : m < b ^ d) (hn : n < b ^ d) (k : Nat) :
    A.out (A.run s (d + k) m n) = A.out (A.run s d m n) := by
  rw [A.run_add, Nat.div_eq_of_lt hm, Nat.div_eq_of_lt hn, A.out_run_zero]

theorem lt_pow_digits {b m n : Nat} (hb : 2 ≤ b) : m < b ^ (m + n + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))

/-- **An automaton has a finite kernel**, the half of Salon's theorem used here: the kernel
element `(e, r, s)` is computed by the same automaton started in the state that the digits of
`(r, s)` lead to. -/
theorem finiteKernel_of_isAutomatic2D {b : Nat} (hb : 2 ≤ b) {a : Nat → Nat → Bool}
    (h : IsAutomatic2D b a) : FiniteKernel b a := by
  obtain ⟨A, hA⟩ := h
  refine ⟨(List.finRange (A.q + 1)).map (fun q m n => A.out (A.run q (m + n + 1) m n)),
    fun e r s hr hs => ⟨fun m n => A.out (A.run (A.run A.init e r s) (m + n + 1) m n),
      List.mem_map.2 ⟨A.run A.init e r s, List.mem_finRange _, rfl⟩, fun m n => ?_⟩⟩
  show a (b ^ e * m + r) (b ^ e * n + s) = A.out (A.run (A.run A.init e r s) (m + n + 1) m n)
  have hb0 : 0 < b := by omega
  have hB : 0 < b ^ e := Nat.pow_pos hb0
  have hM : b ^ e * m + r < b ^ (b ^ e * m + r + (b ^ e * n + s) + 1) := lt_pow_digits hb
  have hN : b ^ e * n + s < b ^ (b ^ e * m + r + (b ^ e * n + s) + 1) := by
    rw [show b ^ e * m + r + (b ^ e * n + s) + 1 = b ^ e * n + s + (b ^ e * m + r) + 1 by omega]
    exact lt_pow_digits hb
  have hm1 : m < b ^ (m + n + 1) := lt_pow_digits hb
  have hn1 : n < b ^ (m + n + 1) := by
    rw [show m + n + 1 = n + m + 1 by omega]
    exact lt_pow_digits hb
  have hm : (b ^ e * m + r) / b ^ e = m := by
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hn : (b ^ e * n + s) / b ^ e = n := by
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hs, Nat.add_zero]
  rw [← hA, PairAutomaton.eval, ← A.out_run_stable hM hN (e + (m + n + 1)),
    show b ^ e * m + r + (b ^ e * n + s) + 1 + (e + (m + n + 1)) =
      e + (m + n + 1 + (b ^ e * m + r + (b ^ e * n + s) + 1)) by omega,
    A.run_add, A.run_low hb0 e A.init m n r s hr hs, hm, hn, A.out_run_stable hm1 hn1]

/-! ### A finite kernel gives the diagonals a common period -/

theorem perF_pow_mono {f : Nat → Bool} {a c : Nat} (h : PerF f (2 ^ a)) (hac : a ≤ c) :
    PerF f (2 ^ c) := by
  have := h.mul (2 ^ (c - a))
  rwa [← Nat.pow_add, show c - a + a = c by omega] at this

/-- The slice at `n = 0` of the kernel element `(e, r, s)` is `m ↦ R s (b^e m + r)`, which
repeats with period `2^s`. -/
theorem slice_period {b e r s : Nat} {g : Nat → Nat → Bool}
    (hg : ∀ m n, diagram (b ^ e * m + r) (b ^ e * n + s) = g m n) :
    PerF (fun m => g m 0) (2 ^ s) := by
  intro m
  have hP : Per s (b ^ e * 2 ^ s) := (per_R_periodic s).mul (b ^ e)
  have h1 := hg (m + 2 ^ s) 0
  have h2 := hg m 0
  simp only [diagram, Nat.mul_zero, Nat.zero_add, Nat.mul_add] at h1 h2
  show g (m + 2 ^ s) 0 = g m 0
  rw [← h1, ← h2, show b ^ e * m + b ^ e * 2 ^ s + r = b ^ e * m + r + b ^ e * 2 ^ s by omega]
  exact hP _

/-- **Finitely many kernel elements share one period.** The slices at `n = 0` of the members of
a finite list that are kernel elements of the diagram have a common power-of-two period. -/
theorem common_period (b : Nat) (L : List (Nat → Nat → Bool)) :
    ∃ E, ∀ g ∈ L, ∀ e r s, (∀ m n, diagram (b ^ e * m + r) (b ^ e * n + s) = g m n) →
      PerF (fun m => g m 0) (2 ^ E) := by
  induction L with
  | nil => exact ⟨0, fun g hg => by cases hg⟩
  | cons g L ih =>
    obtain ⟨E, hE⟩ := ih
    by_cases hr : ∃ e r s, ∀ m n, diagram (b ^ e * m + r) (b ^ e * n + s) = g m n
    · obtain ⟨e, r, s, hg⟩ := hr
      refine ⟨E + s, fun g' hg' e' r' s' hg'' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hL
      · exact perF_pow_mono (slice_period hg) (by omega)
      · exact perF_pow_mono (hE g' hL e' r' s' hg'') (by omega)
    · refine ⟨E, fun g' hg' e' r' s' hg'' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hL
      · exact absurd ⟨e', r', s', hg''⟩ hr
      · exact hE g' hL e' r' s' hg''

/-- **A finite kernel gives each diagonal `s < b^e` the period `b^e 2^E`**, for one `E`. -/
theorem per_of_finiteKernel {b : Nat} (hb : 0 < b) (h : FiniteKernel b diagram) :
    ∃ E, ∀ e s, s < b ^ e → Per s (b ^ e * 2 ^ E) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨E, hE⟩ := common_period b L
  refine ⟨E, fun e s hs t => ?_⟩
  have hB : 0 < b ^ e := Nat.pow_pos hb
  obtain ⟨g, hgL, hg⟩ := hL e (t % b ^ e) s (Nat.mod_lt t hB) hs
  have hp : g (t / b ^ e + 2 ^ E) 0 = g (t / b ^ e) 0 := hE g hgL e (t % b ^ e) s hg (t / b ^ e)
  have h1 := hg (t / b ^ e + 2 ^ E) 0
  have h2 := hg (t / b ^ e) 0
  simp only [diagram, Nat.mul_zero, Nat.zero_add, Nat.mul_add] at h1 h2
  have hd : b ^ e * (t / b ^ e) + t % b ^ e = t := Nat.div_add_mod t (b ^ e)
  rw [← h1, ← h2] at hp
  rw [show b ^ e * (t / b ^ e) + b ^ e * 2 ^ E + t % b ^ e = t + b ^ e * 2 ^ E by omega, hd] at hp
  exact hp

/-! ### Bases that are not powers of two -/

theorem coprime_two_of_odd {o : Nat} (ho : o % 2 = 1) : Nat.Coprime o 2 := by
  show Nat.gcd o 2 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec, ho, Nat.gcd_one_left]

/-- A period `2^N o^e` of `R s` with `o` odd gives the period `2^N`: the other period `2^s`
of `R s` (`per_R_periodic`) is a power of two. -/
theorem per_two_pow_of_odd {s N o e : Nat} (ho : o % 2 = 1) (h : Per s (2 ^ N * o ^ e)) :
    Per s (2 ^ N) := by
  have h2 : Per s (2 ^ N * 2 ^ s) := (per_R_periodic s).mul (2 ^ N)
  have hg := PerF.gcd (f := R s) (2 ^ N * o ^ e) (2 ^ N * 2 ^ s) h h2
  rw [Nat.gcd_mul_left, ((coprime_two_of_odd ho).pow e s).gcd_eq_one, Nat.mul_one] at hg
  exact hg

/-- For `o ≥ 3` and `e = E + 2` the base `b = 2^v o` outgrows the period:
`2^(v e + E + 1) ≤ b^e - 1`. -/
theorem big_index {v o E : Nat} (ho3 : 3 ≤ o) :
    2 ^ (v * (E + 2) + E + 1) ≤ (2 ^ v * o) ^ (E + 2) - 1 := by
  have h3 : 3 ^ (E + 2) ≤ o ^ (E + 2) := Nat.pow_le_pow_left ho3 _
  have h23 : 2 ^ E ≤ 3 ^ E := Nat.pow_le_pow_left (by decide) _
  have h9 : 3 ^ (E + 2) = 3 ^ E * 3 * 3 := by rw [Nat.pow_succ, Nat.pow_succ]
  have hX : 0 < 2 ^ (v * (E + 2)) * 2 ^ E := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hb : (2 ^ v * o) ^ (E + 2) = 2 ^ (v * (E + 2)) * o ^ (E + 2) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hl : 2 ^ (v * (E + 2) + E + 1) = 2 * (2 ^ (v * (E + 2)) * 2 ^ E) := by
    rw [Nat.pow_succ, Nat.pow_add, Nat.mul_comm]
  have hm : 9 * (2 ^ (v * (E + 2)) * 2 ^ E) ≤ 2 ^ (v * (E + 2)) * o ^ (E + 2) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [hb, hl]
  omega

/-- **For `o` odd and at least `3` the diagram is not `2^v o`-automatic.** -/
theorem not_finiteKernel_of_odd {v o : Nat} (ho : o % 2 = 1) (ho3 : 3 ≤ o) :
    ¬ FiniteKernel (2 ^ v * o) diagram := by
  intro h
  obtain ⟨E, hE⟩ := per_of_finiteKernel (Nat.mul_pos (Nat.two_pow_pos v) (by omega)) h
  have hk := big_index (v := v) (E := E) ho3
  have h1 := Nat.two_pow_pos (v * (E + 2) + E + 1)
  have hP := hE (E + 2) ((2 ^ v * o) ^ (E + 2) - 1) (by omega)
  have hper : (2 ^ v * o) ^ (E + 2) * 2 ^ E = 2 ^ (v * (E + 2) + E) * o ^ (E + 2) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
  rw [hper] at hP
  exact not_per_small (by omega) hk (per_two_pow_of_odd ho hP)

/-- Every positive number is `2^v o` with `o` odd. -/
theorem exists_two_pow_mul_odd (b : Nat) (hb : 0 < b) : ∃ v o, o % 2 = 1 ∧ b = 2 ^ v * o := by
  by_cases h : b % 2 = 1
  · exact ⟨0, b, h, by rw [Nat.pow_zero, Nat.one_mul]⟩
  · obtain ⟨v, o, ho, hbo⟩ := exists_two_pow_mul_odd (b / 2) (by omega)
    refine ⟨v + 1, o, ho, ?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm, ← hbo]
    omega
termination_by b
decreasing_by omega

/-- **The diagram is not `b`-automatic for any base `b ≥ 2` that is not a power of two.** -/
theorem not_finiteKernel {b : Nat} (hb : 0 < b) (hpow : ∀ v, b ≠ 2 ^ v) :
    ¬ FiniteKernel b diagram := by
  obtain ⟨v, o, ho, rfl⟩ := exists_two_pow_mul_odd b hb
  have h1 : o ≠ 1 := fun h1 => hpow v (by rw [h1, Nat.mul_one])
  exact not_finiteKernel_of_odd ho (by omega)

/-- **No finite automaton computes the diagram in a base `b ≥ 2` that is not a power of two**,
reading the base-`b` digits of time and depth. -/
theorem not_isAutomatic2D {b : Nat} (hb : 2 ≤ b) (hpow : ∀ v, b ≠ 2 ^ v) :
    ¬ IsAutomatic2D b diagram :=
  fun h => not_finiteKernel (by omega) hpow (finiteKernel_of_isAutomatic2D hb h)

/-- The diagram is not `3`-automatic. -/
theorem not_finiteKernel_three : ¬ FiniteKernel 3 diagram :=
  not_finiteKernel_of_odd (v := 0) (o := 3) rfl (Nat.le_refl 3)

/-- The diagram is not `10`-automatic: its decimal kernel is infinite. -/
theorem not_finiteKernel_ten : ¬ FiniteKernel 10 diagram :=
  not_finiteKernel_of_odd (v := 1) (o := 5) rfl (by decide)

/-! ### Bases that are powers of two -/

/-- **In a base `2^v` a finite kernel makes the right-diagonal periods linear**: one `E` gives
`R j` the period `2^(k+E)` whenever `j < 2^k`. -/
theorem per_of_finiteKernel_two_pow {v : Nat} (hv : 1 ≤ v) (h : FiniteKernel (2 ^ v) diagram) :
    ∃ E, ∀ k j, j < 2 ^ k → Per j (2 ^ (k + E)) := by
  obtain ⟨E, hE⟩ := per_of_finiteKernel (Nat.two_pow_pos v) h
  refine ⟨v - 1 + E, fun k j hj => ?_⟩
  have hq := Nat.div_add_mod (k + v - 1) v
  have hr := Nat.mod_lt (k + v - 1) (show 0 < v by omega)
  have hle : k ≤ v * ((k + v - 1) / v) := by omega
  have hge : v * ((k + v - 1) / v) ≤ k + v - 1 := by omega
  have hj' : j < (2 ^ v) ^ ((k + v - 1) / v) := by
    rw [← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) hle)
  have hP := hE _ j hj'
  rw [← Nat.pow_mul, ← Nat.pow_add] at hP
  exact Per.pow_mono hP (by omega)

/-- **Equivalently, long white runs at the right edge**: in a base `2^v` a finite kernel makes
row `2^(k+E)` end in at least `2^k - 1` white cells left of its right edge, for every `k`. -/
theorem white_run_of_finiteKernel_two_pow {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) :
    ∃ E, ∀ k i, 1 ≤ i → i < 2 ^ k → R i (2 ^ (k + E)) = false := by
  obtain ⟨E, hE⟩ := per_of_finiteKernel_two_pow hv h
  refine ⟨E, fun k i hi1 hik => ?_⟩
  have hP := hE k (2 ^ k - 1) (by have := Nat.two_pow_pos k; omega)
  exact (per_iff_gap (k + E) (2 ^ k - 1)).1 hP i hi1 (by omega)

/-- **A criterion in base `2^v`.** The diagram is not `2^v`-automatic as soon as, for every `E`,
some row `2^(k+E)` has a black cell at a depth `i` with `1 ≤ i < 2^k` from its right edge. -/
theorem not_finiteKernel_two_pow
    (h : ∀ E, ∃ k i, 1 ≤ i ∧ i < 2 ^ k ∧ R i (2 ^ (k + E)) = true) {v : Nat} (hv : 1 ≤ v) :
    ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨E, hE⟩ := white_run_of_finiteKernel_two_pow hv hK
  obtain ⟨k, i, hi1, hik, hb⟩ := h E
  rw [hE k i hi1 hik] at hb
  exact absurd hb (by decide)

theorem two_le_two_pow {v : Nat} (hv : 1 ≤ v) : 2 ≤ 2 ^ v := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hv
  rwa [Nat.pow_one] at this

/-- **An automaton for the diagram in a base `2^v` would make row `2^(k+E)` end in at least
`2^k - 1` white cells** left of its right edge, for every `k`. -/
theorem white_run_of_isAutomatic2D_two_pow {v : Nat} (hv : 1 ≤ v)
    (h : IsAutomatic2D (2 ^ v) diagram) :
    ∃ E, ∀ k i, 1 ≤ i → i < 2 ^ k → R i (2 ^ (k + E)) = false :=
  white_run_of_finiteKernel_two_pow hv (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) h)

/-! ### The doubling depths of `Rule30ConeCube` -/

/-- **In a base `2^v` a finite kernel makes the doubling depths exponential**: one `E` gives
`2^k ≤ d (k + E)` for every `k`, where `d j` (`Rule30ConeCube.d`) is the depth of the first black
cell left of the right edge of row `2^j`. The kit bounds `d j` by `2^(j+1)` from above. -/
theorem two_pow_le_d_of_finiteKernel_two_pow {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) : ∃ E, ∀ k, 2 ^ k ≤ Rule30ConeCube.d (k + E) := by
  obtain ⟨E, hE⟩ := white_run_of_finiteKernel_two_pow hv h
  refine ⟨E, fun k => Nat.not_lt.mp fun hlt => ?_⟩
  obtain ⟨h1, hb, _⟩ := Rule30ConeCube.d_spec (k + E)
  rw [Rule30ConeCube.f_eq_R, hE k _ h1 hlt] at hb
  exact absurd hb (by decide)

/-- The same for an automaton in a base `2^v`. -/
theorem two_pow_le_d_of_isAutomatic2D_two_pow {v : Nat} (hv : 1 ≤ v)
    (h : IsAutomatic2D (2 ^ v) diagram) : ∃ E, ∀ k, 2 ^ k ≤ Rule30ConeCube.d (k + E) :=
  two_pow_le_d_of_finiteKernel_two_pow hv (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) h)

/-- **The criterion in terms of the doubling depths**: the diagram is not `2^v`-automatic as soon
as, for every `E`, some `d (k + E)` is less than `2^k`. -/
theorem not_finiteKernel_two_pow_of_d (h : ∀ E, ∃ k, Rule30ConeCube.d (k + E) < 2 ^ k)
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨E, hE⟩ := two_pow_le_d_of_finiteKernel_two_pow hv hK
  obtain ⟨k, hk⟩ := h E
  exact absurd (Nat.lt_of_lt_of_le hk (hE k)) (Nat.lt_irrefl _)

end Rule30DiagramAutomaticity
end Ruliology.CellularAutomata
