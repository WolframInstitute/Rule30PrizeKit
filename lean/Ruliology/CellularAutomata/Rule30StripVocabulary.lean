module

public import Ruliology.CellularAutomata.Rule30KernelLineTransfer

/-!
# Rule 30: a finite kernel makes the vocabulary of every strip linear in its width

Let `a : ℕ → ℕ → Bool` be a two-dimensional sequence. Row `t` of `a` shows on the strip
`[J, J + l)` the word `a t J, …, a t (J + l - 1)`, and `HasDistinct a J l N` says that at some `N`
times these words are pairwise distinct. This module bounds the number of distinct words by the
width `l`, uniformly in `J`, for every `a` with a finite `b`-kernel
(`Rule30DiagramAutomaticity.FiniteKernel`), and applies the bound to the space-time diagram of rule
30, `diagram t j = cell t (t - j)`, on the strips between two doubling depths `d k`
(`Rule30ConeCube.d`, the depth of the first black cell left of the right edge of row `2^k`).

* `residue_class_bound`, `strip_bound_of_finiteKernel`: **if `a` has a finite `b`-kernel, there is
  one `K` (`4^|L|` for a list `L` that contains the kernel) such that, for every `J`, a strip of the
  width `l ≤ b^e` shows at most `K` distinct words at the times `t ≡ r (mod b^e)`, for each
  `r < b^e`, and, if `b ≥ 2` and `l ≥ 1`, a strip of the width `l` shows at most `b K l` distinct
  words at all times.**
* `not_finiteKernel_of_strip`, `not_isAutomatic2D_of_strip`: so `a` has no finite `b`-kernel and is
  not `b`-automatic, `b ≥ 2`, if for every `C` some strip of a width `l ≥ 1` shows more than `C l`
  distinct words.
* `hasDistinct_window_d`: the strip of the diagram from depth `d k` to depth `d (k + r)` shows
  `2^(r + 1)` distinct words.
* `strip_bound_window_d`: so a finite `2^v`-kernel of the diagram, `v ≥ 1`, gives one `C` with
  `2^(r + 1) ≤ C (d (k + r) - d k + 1)` for all `k` and `r`.
* `not_finiteKernel_two_pow_of_window_d`: so the diagram has no finite kernel in any base `2^v`,
  `v ≥ 1`, if for every `C` some `k` and `r` have `C (d (k + r) - d k + 1) < 2^(r + 1)`.
* `window_d_hyp_of_d_hyp`: this criterion contains
  `Rule30DiagramAutomaticity.not_finiteKernel_two_pow_of_d`, whose hypothesis is that for every `E`
  some `d (k + E)` is less than `2^k`.

**Proof.** A strip of the width `l ≤ M = b^e` meets at most two blocks `[M n, M (n + 1))`, those of
`n = J / M` and `n + 1`. At the time `t = M m + r` its cells are values `g m n` and `g m (n + 1)` of
kernel elements `g` that depend on `r` and on the cell but not on `m`. So the `2 |L|` bits `g m n`,
`g m (n + 1)`, `g` in `L`, determine the word, and `Rule30Jen.pigeonhole` counts. For all times
together, the rows of `a` are lines of slope `0` in the transpose of `a`, told apart by a window of
`2 M` steps, so `Rule30KernelLineTransfer.line_count` gives at most `4^|L| M` of them; `M` is chosen
with `l ≤ M ≤ b l` (`exists_pow_between`).

For the diagram take the times `2^k i`, `i < 2^(r + 1)`. Two of them differ by an odd multiple of
`2^(k + n)` for some `n ≤ r` (`Rule30ConeCube.two_adic`). The right diagonal `d (k + n)` has the
period `2^(k + n + 1)` and is complemented by a shift by `2^(k + n)`
(`Rule30ConeCube.period_d`, `Rule30ConeCube.fresh_digit`), so the two rows differ at the depth
`d (k + n)`, which lies in the strip because `d` does not decrease (`d_mono`). For
`window_d_hyp_of_d_hyp` take the strip from `d 0` to `d (k + C)`.

`Rule30HorizontalVocabulary` bounds from below, without a hypothesis, the number of words that the
single seed shows on the sites `-w, …, 0`; the strips here have a fixed depth from the moving right
edge.

`strip_bound_window_d` also follows from
`Rule30KernelDepthCeiling.doubling_recurrence_of_finiteKernel` with
`Rule30KernelDepthCeiling.growth_of_recurrence`, with a constant that depends on the `P` and `N` of
the recurrence; so the criterion by the windows is contained in
`Rule30KernelDepthCeiling.not_finiteKernel_two_pow_of_recurrence`. The proof here does not use the
recurrence, and its constant is `2^v 4^|L|`.

**Scope.** This does not prove that the diagram is not `2^v`-automatic. The hypotheses of the
criteria for the diagram are open, and nothing here proves them: it is not proved that the strips of
the diagram have a superlinear vocabulary, nor that the windows of `d` grow slowly. Known values of
`d n` for small `n` are no evidence about large scales. The converse is not claimed: a linear
vocabulary of all strips is not shown to give a finite kernel. Nothing is claimed about the center
column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30StripVocabulary

set_option autoImplicit false

open Rule30Diagonals Rule30DiagramAutomaticity
open Rule30RightPeriods (Per per_mono_le)

/-! ### The words of a strip -/

/-- There are `N` times at which the rows of `a` show pairwise distinct words on the strip
`[J, J + l)`. -/
def HasDistinct (a : Nat → Nat → Bool) (J l N : Nat) : Prop :=
  ∃ ts : Nat → Nat, ∀ i j, i < N → j < N →
    (∀ u, u < l → a (ts i) (J + u) = a (ts j) (J + u)) → i = j

/-- For `b ≥ 2` and `l ≥ 1` some power of `b` lies between `l` and `b * l`. -/
theorem exists_pow_between {b l : Nat} (hb : 2 ≤ b) (hl : 1 ≤ l) :
    ∃ e, l ≤ b ^ e ∧ b ^ e ≤ b * l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact ⟨0, by simp, by simp; omega⟩
    · obtain ⟨e, h1, h2⟩ := ih hpos
      have h3 : b * l ≤ b * (l + 1) := Nat.mul_le_mul_left b (Nat.le_succ l)
      rcases Nat.lt_or_eq_of_le h1 with h | h
      · exact ⟨e, h, Nat.le_trans h2 h3⟩
      · have h4 : 2 * l ≤ b * l := Nat.mul_le_mul_right l hb
        exact ⟨e + 1, by rw [Nat.pow_succ', ← h]; omega, by rw [Nat.pow_succ', ← h]; exact h3⟩

/-- **The words of a strip at one residue of the time.** Let the list `L` contain the kernel of `a`
at the scale `M`. A strip of the width `l ≤ M` shows at most `4^|L|` distinct words at the times
`M m + r`, for each `r < M`. -/
theorem residue_class_bound {a : Nat → Nat → Bool} {L : List (Nat → Nat → Bool)} {M r J l N : Nat}
    (hL : ∀ r s, r < M → s < M → ∃ g ∈ L, ∀ m n, a (M * m + r) (M * n + s) = g m n)
    (hr : r < M) (hl : l ≤ M) (h : HasDistinct (fun m => a (M * m + r)) J l N) :
    N ≤ 4 ^ L.length := by
  obtain ⟨ts, hts⟩ := h
  -- the values of the kernel elements in the two blocks of length `M` that the strip meets
  obtain ⟨i, j, hij, hj, he⟩ := Rule30Jen.pigeonhole (2 * L.length)
    (fun i => L.map (fun g => g (ts i) (J / M)) ++ L.map (fun g => g (ts i) (J / M + 1)))
    (fun i => by simp; omega)
  rw [Nat.pow_mul] at hj
  obtain ⟨h1, h2⟩ := List.append_inj he (by simp)
  apply Nat.le_of_not_lt
  intro hN
  have hN : 4 ^ L.length < N := hN
  have hj : j ≤ 4 ^ L.length := hj
  refine absurd (hts i j (by omega) (by omega) fun u hu => ?_) (by omega)
  show a (M * ts i + r) (J + u) = a (M * ts j + r) (J + u)
  have e1 := Nat.div_add_mod J M
  have e2 := Nat.mod_lt J (show 0 < M by omega)
  rcases Nat.lt_or_ge (J % M + u) M with hlt | hge
  · obtain ⟨g, hg, hga⟩ := hL r (J % M + u) hr hlt
    rw [show J + u = M * (J / M) + (J % M + u) by omega, hga, hga]
    exact List.map_inj_left.1 h1 g hg
  · obtain ⟨g, hg, hga⟩ := hL r (J % M + u - M) hr (by omega)
    rw [show J + u = M * (J / M + 1) + (J % M + u - M) by rw [Nat.mul_add]; omega, hga, hga]
    exact List.map_inj_left.1 h2 g hg

/-- **A finite kernel makes the vocabulary of every strip linear in its width.** If `a` has a
finite `b`-kernel, there is one `K` such that, for every `J`:
1. for `r < b^e` and `l ≤ b^e` the strip `[J, J + l)` shows at most `K` distinct words at the times
`t ≡ r (mod b^e)`;
2. if `b ≥ 2`, then for `l ≥ 1` it shows at most `b K l` distinct words at all times. -/
theorem strip_bound_of_finiteKernel {b : Nat} {a : Nat → Nat → Bool} (h : FiniteKernel b a) :
    ∃ K, (∀ e r J l N, r < b ^ e → l ≤ b ^ e →
        HasDistinct (fun m => a (b ^ e * m + r)) J l N → N ≤ K) ∧
      (2 ≤ b → ∀ J l N, 1 ≤ l → HasDistinct a J l N → N ≤ b * K * l) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨4 ^ L.length, fun e r J l N hr hl hd => residue_class_bound (hL e) hr hl hd,
    fun hb J l N hl ⟨ts, hts⟩ => ?_⟩
  obtain ⟨e, he1, he2⟩ := exists_pow_between hb hl
  have hM : 0 < b ^ e := Nat.pow_pos (by omega)
  have e1 := Nat.div_add_mod J (b ^ e)
  have e2 := Nat.mod_lt J hM
  -- the rows of `a` are the lines of slope `0` in the transpose of `a`
  have hN := Rule30KernelLineTransfer.line_count (a := fun j t => a t j) (p := 0) (q := 2)
    (n₀ := J / b ^ e) (o := ts) (L := L.map fun g n m => g m n) (l := N) hM (Nat.le_refl _)
    (fun s r hs hr => by
      obtain ⟨g, hg, hga⟩ := hL e r s hr hs
      exact ⟨_, List.mem_map_of_mem hg, fun n m => hga m n⟩)
    (fun i j hi hj hw => hts i j hi hj fun u hu => by
      have h1 : a (ts i + 0 + 0 * (J % b ^ e + u)) (b ^ e * (J / b ^ e) + (J % b ^ e + u)) =
          a (ts j + 0 + 0 * (J % b ^ e + u)) (b ^ e * (J / b ^ e) + (J % b ^ e + u)) :=
        hw 0 (J % b ^ e + u) (Nat.le_refl 0) (by omega)
      rwa [Nat.zero_mul, ← Nat.add_assoc, e1] at h1)
  rw [List.length_map, Nat.zero_add, Nat.one_mul, Nat.pow_mul] at hN
  refine Nat.le_trans hN (Nat.le_trans (Nat.mul_le_mul_left _ he2) (Nat.le_of_eq ?_))
  show 4 ^ L.length * (b * l) = b * 4 ^ L.length * l
  ac_rfl

/-- **A superlinear strip vocabulary excludes a finite `b`-kernel**, for every sequence `a` and
every base `b ≥ 2`. -/
theorem not_finiteKernel_of_strip {b : Nat} (hb : 2 ≤ b) {a : Nat → Nat → Bool}
    (h : ∀ C, ∃ J l, 1 ≤ l ∧ HasDistinct a J l (C * l + 1)) : ¬ FiniteKernel b a := by
  intro hK
  obtain ⟨K, _, hlin⟩ := strip_bound_of_finiteKernel hK
  obtain ⟨J, l, hl, hd⟩ := h (b * K)
  exact absurd (hlin hb J l _ hl hd) (Nat.not_succ_le_self _)

/-- Under the same hypothesis `a` is not `b`-automatic. -/
theorem not_isAutomatic2D_of_strip {b : Nat} (hb : 2 ≤ b) {a : Nat → Nat → Bool}
    (h : ∀ C, ∃ J l, 1 ≤ l ∧ HasDistinct a J l (C * l + 1)) : ¬ IsAutomatic2D b a :=
  fun hA => not_finiteKernel_of_strip hb h (finiteKernel_of_isAutomatic2D hb hA)

/-! ### The strips between two doubling depths of rule 30 -/

/-- The doubling depths do not decrease. -/
theorem d_mono {m n : Nat} (h : m ≤ n) : Rule30ConeCube.d m ≤ Rule30ConeCube.d n :=
  Nat.le_of_not_lt fun hlt => Rule30ConeCube.not_per_d n
    ((per_mono_le (by omega) (Rule30ConeCube.per_below_d m)).pow_mono h)

/-- **The strip from `d k` to `d (k + r)` shows `2^(r + 1)` distinct words**, at the times
`2^k i`, `i < 2^(r + 1)`. -/
theorem hasDistinct_window_d (k r : Nat) :
    HasDistinct diagram (Rule30ConeCube.d k)
      (Rule30ConeCube.d (k + r) - Rule30ConeCube.d k + 1) (2 ^ (r + 1)) := by
  have key : ∀ i j, i < j → j < 2 ^ (r + 1) →
      ¬ ∀ u, u < Rule30ConeCube.d (k + r) - Rule30ConeCube.d k + 1 →
        diagram (2 ^ k * i) (Rule30ConeCube.d k + u) =
          diagram (2 ^ k * j) (Rule30ConeCube.d k + u) := by
    intro i j hij hj h
    -- the times differ by an odd multiple of `2^(k + n)`, which flips the diagonal `d (k + n)`
    obtain ⟨n, q, hq⟩ := Rule30ConeCube.two_adic (j - i) (j - i) (by omega) (Nat.le_refl _)
    have hn : n ≤ r := by
      have hle := Nat.le_mul_of_pos_right (2 ^ n) (Nat.succ_pos (2 * q))
      have hlt : 2 ^ n < 2 ^ (r + 1) :=
        Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.le_of_eq hq.symm)) (by omega)
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).1 hlt)
    have h1 := d_mono (Nat.le_add_right k n)
    have h2 := d_mono (Nat.add_le_add_left hn k)
    have h3 := h (Rule30ConeCube.d (k + n) - Rule30ConeCube.d k) (by omega)
    rw [show Rule30ConeCube.d k + (Rule30ConeCube.d (k + n) - Rule30ConeCube.d k) =
      Rule30ConeCube.d (k + n) by omega] at h3
    have ht : 2 ^ k * j = 2 ^ k * i + 2 ^ (k + n) + q * 2 ^ (k + n + 1) := by
      rw [show j = i + 2 ^ n * (2 * q + 1) by omega, Nat.pow_succ, Nat.pow_add]
      simp only [Nat.mul_add, Nat.mul_one]
      ac_rfl
    have hp : Per (Rule30ConeCube.d (k + n)) (2 ^ (k + n + 1)) := Rule30ConeCube.period_d (k + n)
    have h4 := hp.mul q (2 ^ k * i + 2 ^ (k + n))
    have h5 := Rule30ConeCube.fresh_digit (k + n) (2 ^ k * i)
    rw [Rule30ConeCube.f_eq_R, Rule30ConeCube.f_eq_R] at h5
    rw [← ht, h5] at h4
    exact absurd (h3.trans h4) (by simp [diagram])
  refine ⟨fun i => 2 ^ k * i, fun i j hi hj h => ?_⟩
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (key i j hlt hj)
  · exact heq
  · exact absurd (fun u hu => (h u hu).symm) (key j i hgt hi)

/-- **A finite `2^v`-kernel bounds every window of the doubling depths from below**: one `C` gives
`2^(r + 1) ≤ C (d (k + r) - d k + 1)` for all `k` and `r`. -/
theorem strip_bound_window_d {v : Nat} (hv : 1 ≤ v) (h : FiniteKernel (2 ^ v) diagram) :
    ∃ C, ∀ k r,
      2 ^ (r + 1) ≤ C * (Rule30ConeCube.d (k + r) - Rule30ConeCube.d k + 1) := by
  obtain ⟨K, _, hlin⟩ := strip_bound_of_finiteKernel h
  exact ⟨2 ^ v * K, fun k r =>
    hlin (two_le_two_pow hv) _ _ _ (Nat.succ_pos _) (hasDistinct_window_d k r)⟩

/-- **Slow growth of the doubling depths on some windows excludes a finite kernel in every base
`2^v`.** The hypothesis `h` is open. -/
theorem not_finiteKernel_two_pow_of_window_d
    (h : ∀ C, ∃ k r, C * (Rule30ConeCube.d (k + r) - Rule30ConeCube.d k + 1) < 2 ^ (r + 1))
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨C, hC⟩ := strip_bound_window_d hv hK
  obtain ⟨k, r, hkr⟩ := h C
  exact absurd (hC k r) (Nat.not_le.2 hkr)

/-- **The criterion by the windows contains the criterion by the lower bound**: the hypothesis of
`Rule30DiagramAutomaticity.not_finiteKernel_two_pow_of_d` implies the hypothesis of
`not_finiteKernel_two_pow_of_window_d`, with the windows from `d 0` on. -/
theorem window_d_hyp_of_d_hyp (h : ∀ E, ∃ k, Rule30ConeCube.d (k + E) < 2 ^ k) :
    ∀ C, ∃ k r, C * (Rule30ConeCube.d (k + r) - Rule30ConeCube.d k + 1) < 2 ^ (r + 1) := by
  intro C
  obtain ⟨k, hk⟩ := h C
  refine ⟨0, k + C, ?_⟩
  have h0 := (Rule30ConeCube.d_bounds 0).1
  have h1 := (Rule30ConeCube.d_bounds (k + C)).1
  rw [Nat.zero_add]
  calc C * (Rule30ConeCube.d (k + C) - Rule30ConeCube.d 0 + 1)
      ≤ 2 ^ C * 2 ^ k := Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (by omega)
    _ = 2 ^ (k + C) := by rw [← Nat.pow_add, Nat.add_comm]
    _ < 2 ^ (k + C + 1) := Nat.pow_lt_pow_right (by decide) (by omega)

end Rule30StripVocabulary
end Ruliology.CellularAutomata
