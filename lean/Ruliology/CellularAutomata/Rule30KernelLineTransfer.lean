module

public import Ruliology.CellularAutomata.Rule30DiagonalRuns
public import Ruliology.CellularAutomata.Rule30DiagramAutomaticity
public import Ruliology.CellularAutomata.Rule30LeftUnbounded

/-!
# Rule 30: what a finite kernel says about a family of parallel lines

One counting argument for families of parallel lines in a two-dimensional sequence `a` with a
finite `b`-kernel (`Rule30DiagramAutomaticity.FiniteKernel`). The sequence
`ray a p x y n = a (x + n) (y + p * n)` reads `a` along the line of slope `p` from the point
`(x, y)`. `Rule30LeftKernelTransfer` applies this to the left diagonals (lines of slope `2` in
`diagram`) and `Rule30BackwardKernelTransfer` to the rows continued backwards in time (lines of
slope `0` in the transpose of `diagram`).

* `line_count`: let a list of at most `k` functions contain the kernel of `a` at the scale `M`. If
  `l` lines of slope `p` are told apart by a window of `q * M` steps, where line `i` may be observed
  together with the `p` lines above it, then `l ≤ 2^((p + 1) q k) * M`. The lines may start at any
  heights, and nothing need be periodic.
* `line_transfer`: so `l ≤ 2^((p + 1) q k) * M` for `l` bundles of at most `p + 1` adjacent lines
  that have the eventual period `q * M` and are pairwise different at infinity.
* `linear_of_pow`: a bound `l ≤ C * (2^v)^e` for families with the periods `q * (2^v)^e` gives
  `l ≤ C * 2^v * Q` for every common eventual period `Q ≥ 1`.
* `evPer_of_finiteKernel`: in the other direction, if `a` has a finite `b`-kernel and each line of
  slope `p` has some power of two as an eventual period, then one `E` gives the lines of slope
  `p` from the points `(x, y)` with `|y - p x| < b^e` the eventual period `b^e * 2^E`.
  For the right diagonals, which are the lines of slope `0`, this is
  `Rule30DiagramAutomaticity.per_of_finiteKernel`.
* `left_evPer_of_finiteKernel`: so a finite `b`-kernel of the diagram gives one `E` such that the
  left diagonals `D i`, `i < b^e`, have the eventual period `b^e * 2^E`.

**Proof.** For `line_count` let line `i` start at the height `M m + u`, `u < M`, in column `M n₀`.
Step `M c + r`, `r < M`, of the `w`-th line above it is the cell
`(M (n₀ + c) + r, M (m + p c + d) + s)`, where `u + w + p r = M d + s`, `s < M`, so that `d ≤ p`.
This is `g (n₀ + c) (m + p c + d)` for a
kernel element `g` that does not depend on `m`. So `u` and `(p + 1) q k` bits determine the window,
and `Rule30LeftUnbounded.pigeonhole` counts. For `evPer_of_finiteKernel`, the line restricted to a
residue class modulo `b^e` is a line in a kernel element, starting at one of `2 p + 1` places up to
a shift. That is again a line of `a` read at every `b^e'`-th step, so it has a power of two as an
eventual period, and finitely many of these have a common one.

**Scope.** This does not prove that the diagram is not automatic in a base `2^v`; that is open. The
count needs lines that are eventually periodic and pairwise different. The right diagonals are
periodic, but for them the count is weaker than what `Rule30RightPeriods.period_gt` says without a
finite kernel.
Nothing is claimed about the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30KernelLineTransfer

set_option autoImplicit false

open Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded Rule30DiagramAutomaticity

/-! ### Eventual properties and periods -/

/-- **Finitely many eventual properties hold together from one time on.** -/
theorem eventually_all {α : Type} {P : α → Nat → Prop} : ∀ L : List α,
    (∀ x ∈ L, ∃ T, ∀ t, T ≤ t → P x t) → ∃ T, ∀ x ∈ L, ∀ t, T ≤ t → P x t
  | [], _ => ⟨0, fun x hx => by cases hx⟩
  | x :: L, h => by
    obtain ⟨T, hT⟩ := eventually_all L fun y hy => h y (List.mem_cons_of_mem x hy)
    obtain ⟨T', hT'⟩ := h x List.mem_cons_self
    refine ⟨T + T', fun y hy t ht => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hT' t (by omega)
    · exact hT y hy t (by omega)

/-- `eventually_all` for the indices `i < l`. For the periods of the left diagonals this is
`Rule30LeftUnbounded.common_threshold`. -/
theorem eventually_all_lt {l : Nat} {P : Nat → Nat → Prop}
    (h : ∀ i, i < l → ∃ T, ∀ t, T ≤ t → P i t) : ∃ T, ∀ i, i < l → ∀ t, T ≤ t → P i t := by
  obtain ⟨T, hT⟩ := eventually_all (List.range l) fun i hi => h i (List.mem_range.1 hi)
  exact ⟨T, fun i hi => hT i (List.mem_range.2 hi)⟩

/-- `Rule30RightPeriods.PerF.gcd` for eventual periods. -/
theorem evPer_gcd {f : Nat → Bool} {p q : Nat} (hp : EvPer f p) (hq : EvPer f q) :
    EvPer f (Nat.gcd p q) := by
  obtain ⟨T, hT⟩ := hp
  obtain ⟨T', hT'⟩ := hq
  have h := Rule30RightPeriods.PerF.gcd (f := fun t => f (T + T' + t)) p q
    (fun t => by
      show f (T + T' + (t + p)) = f (T + T' + t)
      rw [← Nat.add_assoc]; exact hT _ (by omega))
    (fun t => by
      show f (T + T' + (t + q)) = f (T + T' + t)
      rw [← Nat.add_assoc]; exact hT' _ (by omega))
  refine ⟨T + T', fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = T + T' + s := ⟨t - (T + T'), by omega⟩
  rw [Nat.add_assoc]
  exact h s

/-- **Rounding up to a power of `2^v`**: some power of `2^v` is a multiple of `2^N` and at most
`2^v * 2^N`. -/
theorem exists_pow_ge {v : Nat} (hv : 1 ≤ v) (N : Nat) :
    ∃ e, 2 ^ N ∣ (2 ^ v) ^ e ∧ (2 ^ v) ^ e ≤ 2 ^ v * 2 ^ N := by
  have h1 := Nat.div_add_mod N v
  have h2 := Nat.mod_lt N hv
  refine ⟨N / v + 1, ?_, ?_⟩ <;> rw [← Nat.pow_mul, Nat.mul_add]
  · exact Nat.pow_dvd_pow 2 (by omega)
  · rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **From the periods `q * (2^v)^e` to all periods.** Let `s i` have the eventual period `q * 2^i`.
If `l ≤ C * (2^v)^e` whenever `s 0, …, s (l - 1)` have the eventual period `q * (2^v)^e`, then
`l ≤ C * 2^v * Q` whenever they have a common eventual period `Q ≥ 1`. -/
theorem linear_of_pow {s : Nat → Nat → Bool} {q v C : Nat} (hv : 1 ≤ v)
    (hs : ∀ i, EvPer (s i) (q * 2 ^ i))
    (hC : ∀ e l, (∀ i, i < l → EvPer (s i) (q * (2 ^ v) ^ e)) → l ≤ C * (2 ^ v) ^ e)
    {l Q : Nat} (hQ : 0 < Q) (hP : ∀ i, i < l → EvPer (s i) Q) : l ≤ C * 2 ^ v * Q := by
  obtain ⟨N, _, hN⟩ := Rule30DiagonalRuns.dvd_two_pow l _ (Nat.gcd_dvd_right Q (2 ^ l))
  have hle : 2 ^ N ≤ Q := hN ▸ Nat.gcd_le_left _ hQ
  -- the period `gcd Q (q * 2^l)` divides `q * 2^N`
  have hd : Nat.gcd Q (q * 2 ^ l) ∣ q * 2 ^ N := by
    rw [← hN, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left Q q))
      (Nat.gcd_dvd_right _ _)
  obtain ⟨e, he1, he2⟩ := exists_pow_ge hv N
  refine Nat.le_trans (hC e l fun i hi => ?_) ?_
  · have h2 : EvPer (s i) (q * 2 ^ l) :=
      EvPer.of_dvd (hs i) (Nat.mul_dvd_mul_left q (Nat.pow_dvd_pow 2 (Nat.le_of_lt hi)))
    exact EvPer.of_dvd (evPer_gcd (hP i hi) h2) (Nat.dvd_trans hd (Nat.mul_dvd_mul_left q he1))
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C (Nat.le_trans he2 (Nat.mul_le_mul_left _ hle))

/-! ### Counting parallel lines -/

/-- The sequence `a` read along the line of slope `p` from the point `(x, y)`. -/
def ray (a : Nat → Nat → Bool) (p x y n : Nat) : Bool := a (x + n) (y + p * n)

/-- The `y`-th bit read from the list: `y` encodes the entry, the block `c < q` and the carry
`d ≤ p`. -/
private def bits (L : List (Nat → Nat → Bool)) (p q n m y : Nat) : Bool :=
  L.getD (y / (p + 1) / q) (fun _ _ => false) (n + y / (p + 1) % q)
    (m + p * (y / (p + 1) % q) + y % (p + 1))

/-- Step `r` of the line from height `M m + u + w` is one of `(p + 1) q |L|` bits, whose place `y`
does not depend on `m`. -/
private theorem read_block {a : Nat → Nat → Bool} {L : List (Nat → Nat → Bool)}
    {M p q n u w r : Nat}
    (hL : ∀ r s, r < M → s < M → ∃ g ∈ L, ∀ m n, a (M * m + r) (M * n + s) = g m n)
    (hu : u < M) (hw : w ≤ p) (hr : r < q * M) :
    ∃ y, y < (p + 1) * (q * L.length) ∧
      ∀ m, ray a p (M * n) (M * m + u + w) r = bits L p q n m y := by
  have hM : 0 < M := by omega
  have hc : r / M < q := (Nat.div_lt_iff_lt_mul hM).2 hr
  have e1 := Nat.div_add_mod r M
  have e2 := Nat.mod_lt r hM
  generalize r / M = c at hc e1
  generalize r % M = v at e1 e2
  have e3 := Nat.div_add_mod (u + w + p * v) M
  have e4 := Nat.mod_lt (u + w + p * v) hM
  have hd : (u + w + p * v) / M < p + 1 := by
    rw [Nat.div_lt_iff_lt_mul hM, Nat.add_mul]
    have := Nat.mul_le_mul_left p (show v + 1 ≤ M from e2)
    rw [Nat.mul_add] at this
    omega
  generalize (u + w + p * v) / M = d at e3 hd
  generalize (u + w + p * v) % M = s at e3 e4
  obtain ⟨g, hg, hgg⟩ := hL v s e2 e4
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.1 hg
  have h1 : q * x + c < q * L.length := by
    have := Nat.mul_le_mul_left q (show x + 1 ≤ L.length from hx)
    rw [Nat.mul_add] at this
    omega
  refine ⟨(p + 1) * (q * x + c) + d, ?_, fun m => ?_⟩
  · have := Nat.mul_le_mul_left (p + 1) (show q * x + c + 1 ≤ q * L.length from h1)
    rw [Nat.mul_add] at this
    omega
  · have h2 : M * n + r = M * (n + c) + v := by rw [Nat.mul_add]; omega
    have h3 : M * m + u + w + p * r = M * (m + p * c + d) + s := by
      rw [← e1, Nat.mul_add p, Nat.mul_add M, Nat.mul_add M, Nat.mul_left_comm p M c]
      omega
    unfold ray bits
    rw [h2, h3, hgg, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, Nat.add_zero,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hd, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hx, Option.getD_some]

/-- **Counting lines by a finite window.** Let a list of at most `k` functions contain the kernel
of `a` at the scale `M`. Take `l` lines of slope `p` from the points `(M n₀, o i)`. If the first
`q * M` steps of line `i` and of the `p` lines above it determine `i`, then
`l ≤ 2^((p + 1) q k) * M`. -/
theorem line_count {a : Nat → Nat → Bool} {L : List (Nat → Nat → Bool)} {M p q k l n₀ : Nat}
    {o : Nat → Nat} (hM : 0 < M) (hk : L.length ≤ k)
    (hL : ∀ r s, r < M → s < M → ∃ g ∈ L, ∀ m n, a (M * m + r) (M * n + s) = g m n)
    (hinj : ∀ i j, i < l → j < l →
      (∀ w r, w ≤ p → r < q * M → ray a p (M * n₀) (o i + w) r = ray a p (M * n₀) (o j + w) r) →
      i = j) : l ≤ 2 ^ ((p + 1) * q * k) * M := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left ((p + 1) * q) hk)))
  rw [Nat.mul_assoc (p + 1)]
  -- the code of a line: the residue of its height and the bits of its block
  let cd : Nat → Nat := fun i => code (bits L p q n₀ (o i / M)) ((p + 1) * (q * L.length))
  refine pigeonhole _ l (fun i => M * cd i + o i % M) (fun i _ => ?_) fun i j hi hj hij => ?_
  · have h1 : cd i + 1 ≤ 2 ^ ((p + 1) * (q * L.length)) := code_lt _ _
    have h2 := Nat.mul_le_mul_left M h1
    have h3 := Nat.mod_lt (o i) hM
    rw [Nat.mul_add, Nat.mul_one] at h2
    rw [Nat.mul_comm _ M]
    show M * cd i + o i % M < _
    omega
  · have hij : M * cd i + o i % M = M * cd j + o j % M := hij
    have hmod : o i % M = o j % M := by
      have h := congrArg (· % M) hij
      simpa [Nat.mul_add_mod] using h
    have hcd : cd i = cd j := Nat.eq_of_mul_eq_mul_left hM (by omega)
    refine hinj i j hi hj fun w r hw hr => ?_
    obtain ⟨y, hy, h⟩ := read_block (n := n₀) hL (Nat.mod_lt (o i) hM) hw hr
    have qi := h (o i / M)
    have qj := h (o j / M)
    rw [Nat.div_add_mod] at qi
    rw [hmod, Nat.div_add_mod] at qj
    rw [qi, qj]
    exact code_inj _ _ _ hcd y hy

/-- **The transfer for parallel lines.** Let a list of at most `k` functions contain the kernel of
`a` at the scale `M`, and let `S i w`, `i < l`, `w < W ≤ p + 1`, be sequences that in windows of
`q * M` steps beyond any bound run along lines of slope `p` in `a`, `S i w` at the distance `w`
above `S i 0`. If they have the eventual period `q * M` and the bundles `(S i w)_w` are pairwise
different at infinity, then `l ≤ 2^((p + 1) q k) * M`. -/
theorem line_transfer {a : Nat → Nat → Bool} {L : List (Nat → Nat → Bool)} {M p q k l W : Nat}
    {S : Nat → Nat → Nat → Bool} (hM : 0 < M) (hq : 0 < q) (hW : W ≤ p + 1) (hk : L.length ≤ k)
    (hL : ∀ r s, r < M → s < M → ∃ g ∈ L, ∀ m n, a (M * m + r) (M * n + s) = g m n)
    (hS : ∀ T, ∃ (n₀ : Nat) (o : Nat → Nat), T ≤ n₀ ∧ ∀ i w r, i < l → w < W → r < q * M →
      S i w (M * n₀ + r) = ray a p (M * n₀) (o i + w) r)
    (hP : ∀ i w, i < l → w < W → EvPer (S i w) (q * M))
    (hinj : ∀ i j, i < l → j < l →
      (∃ T, ∀ w t, w < W → T ≤ t → S i w t = S j w t) → i = j) :
    l ≤ 2 ^ ((p + 1) * q * k) * M := by
  obtain ⟨T, hT⟩ := eventually_all_lt (l := l)
    (P := fun i t => ∀ w, w < W → S i w (t + q * M) = S i w t) fun i hi => by
      obtain ⟨T, hT⟩ := eventually_all_lt fun w hw => hP i w hi hw
      exact ⟨T, fun t ht w hw => hT w hw t ht⟩
  obtain ⟨n₀, o, hn, hS⟩ := hS T
  have hMn : n₀ ≤ M * n₀ := Nat.le_mul_of_pos_left n₀ hM
  -- from the first period after `M n₀` to all later times
  have ext : ∀ i w t, i < l → w < W → M * n₀ ≤ t →
      S i w t = S i w (M * n₀ + (t - M * n₀) % (q * M)) := by
    intro i w t hi hw ht
    have e1 := Nat.div_add_mod (t - M * n₀) (q * M)
    rw [Nat.mul_comm] at e1
    rw [← periodic_iter (fun t ht => hT i hi t ht w hw) ((t - M * n₀) / (q * M))
      (M * n₀ + (t - M * n₀) % (q * M)) (by omega)]
    congr 1
    omega
  refine line_count (n₀ := n₀) (o := o) hM hk hL fun i j hi hj h => hinj i j hi hj
    ⟨M * n₀, fun w t hw ht => ?_⟩
  have hr := Nat.mod_lt (t - M * n₀) (Nat.mul_pos hq hM)
  rw [ext i w t hi hw ht, ext j w t hj hw ht, hS i w _ hi hw hr, hS j w _ hj hw hr]
  exact h w _ (by omega) hr

/-! ### A finite kernel bounds the periods from above -/

/-- A sequence with the eventual period `Q` on each residue class modulo `M` has the eventual
period `M * Q`. -/
private theorem evPer_of_residues {f : Nat → Bool} {M Q : Nat} (hM : 0 < M)
    (h : ∀ r, r < M → EvPer (fun n => f (M * n + r)) Q) : EvPer f (M * Q) := by
  obtain ⟨T, hT⟩ := eventually_all_lt h
  refine ⟨M * T, fun t ht => ?_⟩
  have e := Nat.div_add_mod t M
  have h1 := hT (t % M) (Nat.mod_lt t hM) (t / M)
    ((Nat.le_div_iff_mul_le hM).2 (by rwa [Nat.mul_comm]))
  simp only [Nat.mul_add] at h1
  rwa [show M * (t / M) + M * Q + t % M = t + M * Q by omega, e] at h1

/-- **A finite kernel makes the periods of parallel lines linear.** Let `a` have a finite
`b`-kernel, and let each line of slope `p` have a power of two as an eventual period. Then one `E`
gives the lines of slope `p` from the points `(x, y)` with `|y - p x| < b^e` the eventual period
`b^e * 2^E`. -/
theorem evPer_of_finiteKernel {a : Nat → Nat → Bool} {b p : Nat} (hb : 0 < b)
    (h : FiniteKernel b a) (hray : ∀ x y, ∃ E, EvPer (ray a p x y) (2 ^ E)) :
    ∃ E, ∀ e x y, p * x < y + b ^ e → y < p * x + b ^ e →
      EvPer (ray a p x y) (b ^ e * 2 ^ E) := by
  obtain ⟨L, hL⟩ := h
  -- one period for the lines from `(1, c)`, `c ≤ 2 p`, in the kernel elements in the list
  obtain ⟨E, hE⟩ := eventually_all (P := fun g E => ∀ c, c < 2 * p + 1 →
      (∃ e r s, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) →
      EvPer (ray g p 1 c) (2 ^ E)) L fun g _ => by
    by_cases hg : ∃ e r s, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n
    · obtain ⟨T, hT⟩ := eventually_all_lt (l := 2 * p + 1)
        (P := fun c E => EvPer (ray g p 1 c) (2 ^ E)) fun c _ => by
          obtain ⟨e, r, s, hg⟩ := hg
          obtain ⟨E, T, hT⟩ := hray (b ^ e * 1 + r) (b ^ e * c + s)
          refine ⟨E, fun E' hE' => EvPer.of_dvd ⟨T, fun t ht => ?_⟩ (Nat.pow_dvd_pow 2 hE')⟩
          have key : ∀ n, ray g p 1 c n = ray a p (b ^ e * 1 + r) (b ^ e * c + s) (b ^ e * n) := by
            intro n
            unfold ray
            rw [← hg]
            congr 1
            · rw [Nat.mul_add]; omega
            · rw [Nat.mul_add, Nat.mul_left_comm]; omega
          rw [key, key, Nat.mul_add]
          exact periodic_iter hT (b ^ e) (b ^ e * t)
            (Nat.le_trans ht (Nat.le_mul_of_pos_left t (Nat.pow_pos hb)))
      exact ⟨T, fun t ht c hc _ => hT c hc t ht⟩
    · exact ⟨0, fun _ _ _ _ h => absurd h hg⟩
  refine ⟨E, fun e x y h1 h2 => evPer_of_residues (Nat.pow_pos hb) fun r _ => ?_⟩
  have hker := hL e
  have hg' : ∀ (g : Nat → Nat → Bool) (r s : Nat),
      (∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) →
      ∃ e r s, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n := fun _ r s h => ⟨e, r, s, h⟩
  have hM : 0 < b ^ e := Nat.pow_pos hb
  generalize b ^ e = M at h1 h2 hker hg' hM
  have e1 := Nat.div_add_mod (x + r) M
  have e2 := Nat.mod_lt (x + r) hM
  have e3 := Nat.div_add_mod (y + p * r) M
  have e4 := Nat.mod_lt (y + p * r) hM
  generalize (x + r) / M = x₀ at e1
  generalize (x + r) % M = u at e1 e2
  generalize (y + p * r) / M = y₀ at e3
  generalize (y + p * r) % M = s at e3 e4
  obtain ⟨g, hgL, hg⟩ := hker u s e2 e4
  -- in `g` the line starts at `(x₀, y₀)`, which is close to the line through the origin
  have e5 : M * (p * x₀) + p * u = p * x + p * r := by
    rw [← Nat.mul_add, ← e1, Nat.mul_add, Nat.mul_left_comm]
  have e6 := Nat.mul_le_mul_left p (show u + 1 ≤ M from e2)
  have e7 : p * x₀ < y₀ + 2 := by
    refine Nat.lt_of_mul_lt_mul_left (a := M) ?_
    rw [Nat.mul_add]
    omega
  have e8 : y₀ < p * x₀ + p + 1 := by
    refine Nat.lt_of_mul_lt_mul_left (a := M) ?_
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm M p]
    rw [Nat.mul_add] at e6
    omega
  have e9 : p * x₀ ≤ y₀ + p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Nat.zero_mul]; omega
    · omega
  obtain ⟨T, hT⟩ := hE g hgL E (Nat.le_refl E) (y₀ + p - p * x₀) (by omega) (hg' g u s hg)
  -- and it is a shift of the line from `(1, y₀ + p - p x₀)`
  have key : ∀ n, 1 ≤ n →
      ray a p x y (M * n + r) = ray g p 1 (y₀ + p - p * x₀) (x₀ + n - 1) := by
    intro n hn
    obtain ⟨j, hj⟩ : ∃ j, x₀ + n = j + 1 := ⟨x₀ + n - 1, by omega⟩
    have k1 := congrArg (p * ·) hj
    simp only [Nat.mul_add, Nat.mul_one] at k1
    unfold ray
    rw [show x + (M * n + r) = M * (x₀ + n) + u by rw [Nat.mul_add]; omega,
      show y + p * (M * n + r) = M * (y₀ + p * n) + s by
        rw [Nat.mul_add p, Nat.mul_add M, Nat.mul_left_comm p M n]; omega, hg, hj,
      Nat.add_sub_cancel]
    congr 1 <;> omega
  generalize 2 ^ E = Q at hT ⊢
  refine ⟨T + 1, fun n hn => ?_⟩
  show ray a p x y (M * (n + Q) + r) = ray a p x y (M * n + r)
  rw [key n (by omega), key (n + Q) (by omega),
    show x₀ + (n + Q) - 1 = x₀ + n - 1 + Q by omega]
  exact hT _ (by omega)

/-! ### The left diagonals -/

/-- The left diagonal `i` at time `t` is the diagram at depth `2t - i` from the right edge. -/
theorem D_eq_diagram {i t : Nat} (h : i ≤ 2 * t) : D i t = diagram t (2 * t - i) :=
  cell_congr (by omega)

/-- **A finite kernel makes the periods of the left diagonals linear**: one `E` gives `D i` the
eventual period `b^e * 2^E` whenever `i < b^e`. The counterpart for the right diagonals is
`Rule30DiagramAutomaticity.per_of_finiteKernel`. -/
theorem left_evPer_of_finiteKernel {b : Nat} (hb : 0 < b) (h : FiniteKernel b diagram) :
    ∃ E, ∀ e i, i < b ^ e → EvPer (D i) (b ^ e * 2 ^ E) := by
  have hD : ∀ x y n, y ≤ 2 * x → ray diagram 2 x y n = D (2 * x - y) (x + n) := by
    intro x y n hy
    rw [D_eq_diagram (by omega)]
    unfold ray
    congr 1
    omega
  obtain ⟨E, hE⟩ := evPer_of_finiteKernel (p := 2) hb h fun x y => by
    by_cases hy : y ≤ 2 * x
    · obtain ⟨T, hT⟩ := D_periodic (2 * x - y)
      refine ⟨2 * x - y, T, fun t ht => ?_⟩
      rw [hD x y _ hy, hD x y _ hy, ← Nat.add_assoc]
      exact hT _ (by omega)
    · refine ⟨0, 0, fun t _ => ?_⟩
      unfold ray
      rw [diagram_white (by omega), diagram_white (by omega)]
  refine ⟨E, fun e i hi => ?_⟩
  obtain ⟨T, hT⟩ := hE e i i (by omega) (by omega)
  refine ⟨T + i, fun t ht => ?_⟩
  have h1 := hT (t - i) (by omega)
  rw [hD i i _ (by omega), hD i i _ (by omega)] at h1
  rwa [show 2 * i - i = i by omega, show i + (t - i + b ^ e * 2 ^ E) = t + b ^ e * 2 ^ E by omega,
    show i + (t - i) = t by omega] at h1

end Rule30KernelLineTransfer
end Ruliology.CellularAutomata
