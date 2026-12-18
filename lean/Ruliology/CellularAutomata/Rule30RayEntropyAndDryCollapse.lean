module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ResetFreeStrip

/-!
# Three reset-free rows, and two white rays on left diagonals, in Rule 30

Two results about arbitrary bi-infinite Rule 30 configurations (`Rule30Realization.evol`), with no
periodicity, finite-support or single-seed assumption.

## Part I: three reset-free rows fix the tail, two do not

A one-sided row is *reset-free on a tail* when far enough out it contains no word `0 1^(3k+1) 0`
(`Rule30ResetFreeStrip.EventuallyAvoidReset`).

* `three_reset_free_tails_exact`, `three_reset_free_evol_exact`: if three consecutive rows of a
  configuration are reset-free on the leftward tail from some site `j0`, then the tail of the first
  row is eventually `0^∞`, `1^∞` or `(00111)^∞` (the last case is stated in the `evol` form as
  eventual period `5`; the exact shape is the walk in the 7-state graph `h7`). This lowers
  `Rule30ResetFreeStrip.five_reset_free_tails` from five rows to three, in the same setting. The
  proof runs the three rows through a 243-state automaton and trims it, with a checked rank
  certificate, to `h7`, which has out-degree at most one (`ray_trim_and_periodic`, a reusable
  trimming lemma).
* `two_reset_free_rows_not_sufficient`: three is the least number of rows. The two-row automaton
  has return cycles `111`, `0011` and `10011` at one state; every infinite concatenation of them is
  the leftward tail of a configuration whose first two rows are reset-free on the tail. The tail
  `(0011)^∞` is not eventually constant and not eventually `5`-periodic.

## Part II: two white rays on left-moving diagonals

Put `V r t = evol c t (j0 - t - r)` (`leftDiag`): lane `r` is the left-moving diagonal `r` cells
west of the one through `j0`. Every configuration satisfies
`V (r + 2) t = V r (t + 1) ⊕ (V r t ∨ V (r + 1) t)` (`leftDiag_weave_and_black_wall_duality`), so
lanes `0` and `1` determine every lane to their west, and a lane that is black at every time forces
the lane two to the west to be white at every time.

* `odd_two_white_rays_periodic`: if lanes `0` and `2m + 1` are white at every time, lane `1`
  satisfies an `m`-bit feedback recurrence, and every lane is eventually periodic in time with a
  period `p ≤ 2^m`. This holds for every `m`.
* `weave_zero_entropy_sft_sound`, `even_two_white_rays_periodic_le_20`: for even separations `2m`,
  lane `1` walks in a `2^(m-1)`-state graph; a rank certificate showing that no strongly connected
  component branches gives eventual periodicity. Certificates are checked for
  `r ∈ {2, 4, 6, 10, 12, 18, 20}`.
* `two_white_rays_r8_plastic`: at separation `8` this fails. Every concatenation of `10` and
  `010` is read on lane `1` of a configuration whose lanes `0` and `8` are white and whose lane `6`
  is black at every time; their number grows like `ρ^n` with `ρ^3 = ρ + 1`.

Outside Lean, the same search found branching components at `r = 14, 16, 32` as well; they are not
proved here, and even separations above `20` are not classified.

## Relation to other modules

* `Rule30ResetFreeStrip`, `Rule30ResetFreeCore`, `Rule30ResetFreeRuns`: the five-row tail theorem
  that Part I lowers to three rows.
* `Rule30ResetFreeThree`: a different statement. It shows that a nonzero finitely supported row
  with a white wall contains a reset word at time `0`, `1` or `2`, and that the adjacent black pair
  avoids them for two rows. Part I concerns tails of arbitrary rows and says nothing about finite
  rows (their tails are `0^∞`).
* `Rule30NoIsolatedBlackFive`: five rows avoiding `010` everywhere give `0^∞`, `1^∞` or a
  translate of `(11100)^ℤ`; Part I forbids the larger family `0 1^(3k+1) 0`, on tails only.
* `Rule30Diagonals`, `Rule30LeftReset`, `Rule30LeftCoincidence`, `Rule30AgedLeftDiagonals`,
  `Rule30FourLeftSides`, `Rule30SeedLeftSide`: the same left diagonals for the single seed (or a
  configuration with a leftmost black cell), indexed from the white region at the left edge, where
  `Rule30Diagonals.D_step` is the same recurrence solved eastward and
  `Rule30LeftReset.D_evper_pow_half` bounds the eventual period of diagonal `j` by `2^(j/2)`.
  Part II needs only two white lanes, in an arbitrary configuration, and solves westward from them.
* `Rule30DiagonalWords`: right-moving diagonals `evol x t (p + t)`.

No bearing on Problems 1, 2 or 3 is claimed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RayEntropyAndDryCollapse

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30ResetFreeRuns (AvoidReset)
open Ruliology.CellularAutomata.Rule30ResetFreeStrip (EventuallyAvoidReset)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h.2⟩
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
    exact h.1 ((hinj b a heq) ▸ hb)

private theorem nodup_append_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : ∀ x, x ∈ l1 → x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a tl ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h1.2 (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hmem with htl | hl2
    · exact h1.1 htl
    · exact hd a (List.mem_cons_self ..) hl2

set_option maxHeartbeats 2000000

/-! ============================================================================
    Part I: Reusable Ray-Graph Trimming Engine & Sharp 3-Row Reset-Free Collapse
    ============================================================================ -/

/-- A one-sided binary ray `Nat → Bool` (indexed east-to-west). -/
abbrev Row := Nat → Bool

/-- A finite deterministic labeled graph on states `0, ..., n - 1`; transitions `≥ n` are missing. -/
structure Graph where
  n : Nat
  go : Nat → Bool → Nat

/-- An eventual walk in `g` reading the ray `x` from some index `N` onward. -/
def Walk (g : Graph) (x : Row) : Prop :=
  ∃ (f : Nat → Nat) (N : Nat), ∀ i ≥ N, f i < g.n ∧ g.go (f i) (x i) = f (i + 1)

/-- The 3-state automaton accepting rays avoiding `0 1^(3k+1) 0` on a tail. -/
def resetFreeGraph : Graph :=
  ⟨3, fun s b => if b then (s + 1) % 3 else if s = 1 then 3 else 0⟩

/-- Tail avoidance of `0 1^(3k+1) 0` (reset-free tail). -/
def ResetFree (x : Row) : Prop :=
  ∃ N, ∀ i ≥ N, ∀ k : Nat, x i = false →
    (∀ j < 3 * k + 1, x (i + 1 + j) = true) → x (i + 3 * k + 2) ≠ false

/-- Exact equivalence between `Rule30ResetFreeStrip.EventuallyAvoidReset` and `ResetFree`. -/
theorem eventuallyAvoidReset_iff_resetFree (x : Row) :
    EventuallyAvoidReset x ↔ ResetFree x := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun i hi k h0 hones h1 => ?_⟩
    have hmod := hK (i - K) (3 * k + 1)
      (by simpa [show K + (i - K) = i by omega] using h0)
      (by simpa [show K + (i - K + (3 * k + 1) + 1) = i + 3 * k + 2 by omega] using h1)
      (fun j hj => by simpa [show K + (i - K + j + 1) = i + 1 + j by omega] using hones j hj)
    omega
  · rintro ⟨N, hN⟩
    refine ⟨N, fun i n h0 h1 hones hmod => ?_⟩
    have hk : n = 3 * (n / 3) + 1 := by omega
    apply hN (N + i) (by omega) (n / 3) h0
    · intro j hj
      have := hones j (by omega)
      simpa [show N + i + 1 + j = N + (i + j + 1) by omega] using this
    · simpa [show N + i + 3 * (n / 3) + 2 = N + (i + n + 1) by omega] using h1

private def runCount (x : Row) : Nat → Nat
  | 0 => 0
  | i + 1 => if x i then runCount x i + 1 else 0

private theorem runCount_history {x : Row} {N : Nat} (h : x N = false) (i : Nat) (l : N < i) :
    ∃ a ≥ N, x a = false ∧ i = a + 1 + runCount x i ∧
      ∀ j < runCount x i, x (a + 1 + j) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases b : x i with
    | false => exact ⟨i, by omega, b, by simp [runCount, b]⟩
    | true =>
      have ne : i ≠ N := fun e => by subst i; rw [h] at b; contradiction
      obtain ⟨a, u, v, w, r⟩ := ih (by omega)
      simp only [runCount, b, ite_true]
      refine ⟨a, u, v, by omega, fun j m => ?_⟩
      by_cases e : j = runCount x i
      · rw [e, ← w]; exact b
      · exact r j (by omega)

/-- Forward completeness: every reset-free ray admits an eventual walk in `resetFreeGraph`. -/
theorem resetFreeWalk {x : Row} (d : ResetFree x) : Walk resetFreeGraph x := by
  obtain ⟨N, h⟩ := d
  by_cases z : ∃ a ≥ N, x a = false
  · obtain ⟨a, l, p⟩ := z
    refine ⟨fun i => runCount x i % 3, a + 1, fun i m => ⟨by change runCount x i % 3 < 3; omega, ?_⟩⟩
    simp only [resetFreeGraph, runCount]
    cases e : x i with
    | true => simp
    | false =>
      have ne : runCount x i % 3 ≠ 1 := by
        intro u
        obtain ⟨b, r, v, w, y⟩ := runCount_history p i m
        have s : runCount x i = 3 * (runCount x i / 3) + 1 := by omega
        apply h b (by omega) (runCount x i / 3) v (fun j t => y j (by omega))
        rw [show b + 3 * (runCount x i / 3) + 2 = i by omega]; exact e
      simp [ne]
  · refine ⟨fun i => i % 3, N, fun i m => ⟨by change i % 3 < 3; omega, ?_⟩⟩
    have a : x i = true := by
      cases e : x i
      · exact False.elim (z ⟨i, m, e⟩)
      · rfl
    simp [resetFreeGraph, a]

/-- Converse soundness: every walk in `resetFreeGraph` avoids `0 1^(3k+1) 0` on its tail. -/
theorem walk_resetFreeGraph_implies_resetFree {x : Row} (w : Walk resetFreeGraph x) :
    ResetFree x := by
  obtain ⟨f, N, hf⟩ := w
  refine ⟨N, fun i hi k h0 hones h1 => ?_⟩
  have hfi1 : f (i + 1) = 0 := by
    have hgo := (hf i hi).2
    have hlt := (hf (i + 1) (by omega)).1
    simp only [resetFreeGraph, h0, Bool.false_eq_true, ite_false] at hgo
    split at hgo
    · rw [← hgo] at hlt; simp [resetFreeGraph] at hlt
    · exact hgo.symm
  have hrun : ∀ m ≤ 3 * k + 1, f (i + 1 + m) = m % 3 := by
    intro m hm
    induction m with
    | zero => simpa using hfi1
    | succ m ih =>
      have hxm : x (i + 1 + m) = true := hones m (by omega)
      have hgo := (hf (i + 1 + m) (by omega)).2
      simp only [resetFreeGraph, hxm, ite_true] at hgo
      rw [show i + 1 + (m + 1) = i + 1 + m + 1 by omega, ← hgo, ih (by omega)]
      omega
  have hfend : f (i + 3 * k + 2) = 1 := by
    have := hrun (3 * k + 1) (Nat.le_refl _)
    rw [show i + 1 + (3 * k + 1) = i + 3 * k + 2 by omega] at this
    omega
  have hgo := (hf (i + 3 * k + 2) (by omega)).2
  have hlt := (hf (i + 3 * k + 3) (by omega)).1
  simp only [resetFreeGraph, h1, Bool.false_eq_true, ite_false, hfend, ite_true] at hgo
  rw [← hgo] at hlt
  simp [resetFreeGraph] at hlt

/-- East-to-west one-tick Rule 30 relation on a tail. -/
def RayStep (x y : Row) : Prop :=
  ∃ N, ∀ i ≥ N, y (i + 2) = xor (x (i + 2)) (x (i + 1) || x i)

private def stepTrit (x : Row) (i : Nat) : Nat :=
  if x (i - 1) then 2 else (x (i - 2)).toNat

/-- Preimage (`both = false`) and product (`both = true`) lifting on ray graphs. -/
def raw (g : Graph) (both : Bool) : Graph :=
  ⟨3 * g.n, fun s b =>
    let c := s / g.n
    let y := if both then b else xor b (decide (c > 0))
    let q := g.go (s % g.n) y
    let a := if both then resetFreeGraph.go c b else if b then 2 else (decide (c = 2)).toNat
    if q < g.n then g.n * a + q else 3 * g.n⟩

theorem product {x : Row} {g : Graph} (p : Walk g x) (q : Walk resetFreeGraph x) :
    Walk (raw g true) x := by
  obtain ⟨f, N, a⟩ := p
  obtain ⟨r, M, b⟩ := q
  have size (j : Nat) (l : M ≤ j) : r j < 3 := (b j l).1
  refine ⟨fun i => g.n * r i + f i, max N M, fun i m => ?_⟩
  have u := (a i (by omega)).1
  have v := size i (by omega)
  have pos : 0 < g.n := by omega
  constructor
  · change g.n * r i + f i < 3 * g.n
    have := Nat.mul_le_mul_left g.n (show r i ≤ 2 by omega)
    rw [Nat.mul_comm 3]; omega
  · simp only [raw, ite_true, Nat.mul_add_mod, Nat.mod_eq_of_lt u,
      Nat.mul_add_div pos, Nat.div_eq_of_lt u, Nat.add_zero, (a i (by omega)).2,
      (b i (by omega)).2]
    exact ite_eq_left (a (i + 1) (by omega)).1

theorem pre {x y : Row} {g : Graph} (s : RayStep x y) (p : Walk g y) :
    Walk (raw g false) x := by
  obtain ⟨N, a⟩ := s
  obtain ⟨f, M, b⟩ := p
  refine ⟨fun i => g.n * stepTrit x i + f i, max (N + 2) M, fun i m => ?_⟩
  have u := (b i (by omega)).1
  have pos : 0 < g.n := by omega
  have v : stepTrit x i ≤ 2 := by unfold stepTrit; split <;> cases x (i - 2) <;> decide
  have eq : xor (x i) (decide (stepTrit x i > 0)) = y i := by
    have t := a (i - 2) (by omega)
    rw [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega] at t
    rw [t, stepTrit]; cases x (i - 1) <;> cases x (i - 2) <;> simp
  have r : (if x i then 2 else (decide (stepTrit x i = 2)).toNat) = stepTrit x (i + 1) := by
    unfold stepTrit
    rw [show i + 1 - 1 = i by omega, show i + 1 - 2 = i - 1 by omega]
    cases x i <;> cases x (i - 1) <;> cases x (i - 2) <;> decide
  constructor
  · change g.n * stepTrit x i + f i < 3 * g.n
    have := Nat.mul_le_mul_left g.n v
    rw [Nat.mul_comm 3]; omega
  · simp only [raw, Bool.false_eq_true, ite_false, Nat.mul_add_mod, Nat.mod_eq_of_lt u,
      Nat.mul_add_div pos, Nat.div_eq_of_lt u, Nat.add_zero, eq, r, (b i (by omega)).2]
    exact ite_eq_left (b (i + 1) (by omega)).1

/-- Converse soundness of `raw g true`: a walk projects to walks in both `g` and `resetFreeGraph`. -/
theorem walk_raw_true_proj {x : Row} {g : Graph} (hg : 0 < g.n) (w : Walk (raw g true) x) :
    Walk g x ∧ Walk resetFreeGraph x := by
  obtain ⟨f, N, hf⟩ := w
  have hstep : ∀ i ≥ N, f i % g.n < g.n ∧ f i / g.n < 3 ∧
      g.go (f i % g.n) (x i) = f (i + 1) % g.n ∧
      resetFreeGraph.go (f i / g.n) (x i) = f (i + 1) / g.n := by
    intro i hi
    have hlt := (hf i hi).1
    have hgo := (hf i hi).2
    have hlt1 := (hf (i + 1) (by omega)).1
    simp only [raw, ite_true] at hlt hgo hlt1
    have hqlt : g.go (f i % g.n) (x i) < g.n := by
      apply Classical.byContradiction
      intro hge
      simp only [hge, ite_false] at hgo
      omega
    simp only [hqlt, ite_true] at hgo
    have hmod : f (i + 1) % g.n = g.go (f i % g.n) (x i) := by
      rw [← hgo, Nat.mul_add_mod, Nat.mod_eq_of_lt hqlt]
    have hdiv : f (i + 1) / g.n = resetFreeGraph.go (f i / g.n) (x i) := by
      rw [← hgo, Nat.mul_add_div hg, Nat.div_eq_of_lt hqlt, Nat.add_zero]
    exact ⟨Nat.mod_lt _ hg, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt), hmod.symm, hdiv.symm⟩
  exact ⟨⟨fun i => f i % g.n, N, fun i hi => ⟨(hstep i hi).1, (hstep i hi).2.2.1⟩⟩,
         ⟨fun i => f i / g.n, N, fun i hi => ⟨(hstep i hi).2.1, (hstep i hi).2.2.2⟩⟩⟩

/-- Converse soundness of `raw g false`: a walk yields a walk in `g` for the Rule 30 image ray. -/
theorem walk_raw_false_proj {x y : Row} {g : Graph} (hg : 0 < g.n)
    (hs : RayStep x y) (w : Walk (raw g false) x) : Walk g y := by
  obtain ⟨Ns, hstep⟩ := hs
  obtain ⟨f, N, hf⟩ := w
  have htr : ∀ i ≥ N, f i % g.n < g.n ∧ f i / g.n < 3 ∧
      g.go (f i % g.n) (xor (x i) (decide (f i / g.n > 0))) = f (i + 1) % g.n ∧
      (if x i then 2 else (decide (f i / g.n = 2)).toNat) = f (i + 1) / g.n := by
    intro i hi
    have hlt := (hf i hi).1
    have hgo := (hf i hi).2
    have hlt1 := (hf (i + 1) (by omega)).1
    simp only [raw, Bool.false_eq_true, ite_false] at hlt hgo hlt1
    have hqlt : g.go (f i % g.n) (xor (x i) (decide (f i / g.n > 0))) < g.n := by
      apply Classical.byContradiction
      intro hge
      simp only [hge, ite_false] at hgo
      omega
    simp only [hqlt, ite_true] at hgo
    have hmod : f (i + 1) % g.n = g.go (f i % g.n) (xor (x i) (decide (f i / g.n > 0))) := by
      rw [← hgo, Nat.mul_add_mod, Nat.mod_eq_of_lt hqlt]
    have hdiv : f (i + 1) / g.n = (if x i then 2 else (decide (f i / g.n = 2)).toNat) := by
      rw [← hgo, Nat.mul_add_div hg, Nat.div_eq_of_lt hqlt, Nat.add_zero]
    exact ⟨Nat.mod_lt _ hg, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt), hmod.symm, hdiv.symm⟩
  have htrit : ∀ i ≥ N + 2, f i / g.n = stepTrit x i := by
    intro i hi
    have h1 := (htr (i - 1) (by omega)).2.2.2
    have h2 := (htr (i - 2) (by omega)).2.2.2
    rw [show i - 1 + 1 = i by omega] at h1
    rw [show i - 2 + 1 = i - 1 by omega] at h2
    unfold stepTrit
    cases hx1 : x (i - 1)
    · rw [hx1] at h1
      simp only [Bool.false_eq_true, ite_false] at h1
      cases hx2 : x (i - 2)
      · rw [hx2] at h2
        simp only [Bool.false_eq_true, ite_false] at h2
        have hlt2 : f (i - 1) / g.n ≤ 1 := by
          rw [← h2]; cases decide (f (i - 2) / g.n = 2) <;> decide
        have hne2 : f (i - 1) / g.n ≠ 2 := by omega
        rw [← h1]; simp [hne2]
      · rw [hx2] at h2
        simp only [ite_true] at h2
        rw [← h1, ← h2]; decide
    · rw [hx1] at h1
      simp only [ite_true] at h1
      exact h1.symm
  refine ⟨fun i => f i % g.n, max (N + 2) (Ns + 2), fun i hi => ?_⟩
  have hiN : i ≥ N := by omega
  refine ⟨(htr i hiN).1, ?_⟩
  have heq : xor (x i) (decide (f i / g.n > 0)) = y i := by
    rw [htrit i (by omega)]
    have hs' := hstep (i - 2) (by omega)
    rw [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega] at hs'
    rw [hs', stepTrit]
    cases x (i - 1) <;> cases x (i - 2) <;> simp
  rw [← heq]
  exact (htr i hiN).2.2.1

/-- Local check for a decreasing-rank projection `Cert g h`. -/
def test (g h : Graph) (rank proj : Nat → Nat) (s : Nat) (b : Bool) : Bool :=
  let t := g.go s b
  decide (t < g.n) == false || (decide (rank s ≤ rank t) &&
    (rank s != rank t || (decide (proj s < h.n) && (h.go (proj s) b == proj t))))

def good (g h : Graph) (rank proj : Nat → Nat) (s : Nat) : Bool :=
  decide (rank s < g.n) && test g h rank proj s false && test g h rank proj s true

/-- A certified non-decreasing rank and projection trimming `g` into `h`. -/
def Cert (g h : Graph) : Prop :=
  ∃ rank proj : Nat → Nat, ∀ s < g.n, good g h rank proj s = true

private theorem stabilize (f : Nat → Nat) (N B : Nat)
    (a : ∀ i ≥ N, f i < B ∧ f i ≤ f (i + 1)) : ∃ M ≥ N, ∀ i ≥ M, f i = f (i + 1) := by
  suffices aux : ∀ k n, n ≥ N → B ≤ f n + k → ∃ M ≥ N, ∀ i ≥ M, f i = f (i + 1) from
    aux B N (by omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro n l u; have := a n l; omega
  | succ k ih =>
    intro n l u
    by_cases h : ∃ i ≥ n, f i ≠ f (i + 1)
    · obtain ⟨i, m, r⟩ := h
      have e : f n ≤ f i := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m
        clear m r
        induction j with
        | zero => exact Nat.le_refl _
        | succ j ih => exact Nat.le_trans ih (a (n + j) (by omega)).2
      have := a i (by omega)
      exact ih (i + 1) (by omega) (by omega)
    · exact ⟨n, l, fun i m => Classical.byContradiction (fun z => h ⟨i, m, z⟩)⟩

theorem trim {x : Row} {g h : Graph} (c : Cert g h) (p : Walk g x) : Walk h x := by
  obtain ⟨f, N, a⟩ := p
  obtain ⟨r, q, v⟩ := c
  have edge (i : Nat) (l : i ≥ N) : r (f i) < g.n ∧ r (f i) ≤ r (f (i + 1)) ∧
      (r (f i) = r (f (i + 1)) → q (f i) < h.n ∧ h.go (q (f i)) (x i) = q (f (i + 1))) := by
    have b := v (f i) (a i l).1
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at b
    have e : test g h r q (f i) (x i) = true := by cases x i; exact b.1.2; exact b.2
    simp [test, (a i l).2, (a (i + 1) (by omega)).1] at e
    exact ⟨b.1.1, e.1, fun z => e.2.resolve_left (by simp [z])⟩
  obtain ⟨M, l, m⟩ := stabilize (fun i => r (f i)) N g.n (fun i w => ⟨(edge i w).1, (edge i w).2.1⟩)
  exact ⟨fun i => q (f i), M, fun i w => (edge i (by omega)).2.2 (m i w)⟩

/-- State `s` in `g` has out-degree at most `1`. -/
def one (g : Graph) (s : Nat) : Bool :=
  decide (g.n ≤ g.go s false) || decide (g.n ≤ g.go s true)

/-- Eventual periodicity of a one-sided binary sequence. -/
def Periodic (x : Row) : Prop :=
  ∃ N p : Nat, 0 < p ∧ ∀ i ≥ N, x (i + p) = x i

/-- Pigeonhole on a finite sequence bounded by `B`: finds `i ≥ N` and `j > i` with `f j = f i`
    and `j - i ≤ B`. -/
private theorem pigeonhole_bounded (f : Nat → Nat) (N B : Nat) (hb : ∀ i ≥ N, f i < B) :
    ∃ i ≥ N, ∃ j > i, j - i ≤ B ∧ f j = f i := by
  apply Classical.byContradiction
  intro no
  have avoid (k : Nat) : ∀ m ≤ B, k ≤ m →
      ∃ s : Nat, s ≤ B - m ∧ ∀ t, N + s ≤ t → t ≤ N + B → k ≤ f t → True := fun _ _ _ => ⟨0, by omega, fun _ _ _ _ => trivial⟩
  clear avoid
  -- Standard induction: no value in 0..B can appear twice in [N, N+B]
  have distinct : ∀ i j, N ≤ i → i < j → j ≤ N + B → f i ≠ f j := by
    intro i j hi hij hj eq
    exact no ⟨i, hi, j, hij, by omega, eq.symm⟩
  -- Count elements of [N, N+B] mapped into [0, k): at most k by induction on k
  have inj_bound : ∀ k (L : List Nat), L.Nodup → (∀ a ∈ L, f a < k) →
      (∀ a ∈ L, N ≤ a ∧ a ≤ N + B) → L.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro L _ hlt _
      cases L with
      | nil => simp
      | cons a _ => have := hlt a (by simp); omega
    | succ k ih =>
      intro L hnd hlt hrange
      let L' := L.filter (fun a => decide (f a < k))
      let Lk := L.filter (fun a => decide (f a = k))
      have hlen : L.length = L'.length + Lk.length := by
        clear hnd hrange ih
        induction L with
        | nil => simp [L', Lk]
        | cons a tl ihtl =>
          have ha := hlt a (by simp)
          have htl := ihtl (fun x hx => hlt x (by simp [hx]))
          by_cases heq : f a = k
          · simp only [L', Lk, List.filter_cons, List.length_cons] at htl ⊢
            simp [heq]; omega
          · simp only [L', Lk, List.filter_cons, List.length_cons] at htl ⊢
            have hlt' : f a < k := by omega
            simp [heq, hlt']; omega
      have hL' : L'.length ≤ k := ih L' (hnd.filter _)
        (fun a ha => by
          have := (List.mem_filter.mp ha).2
          simpa using this)
        (fun a ha => hrange a (List.mem_filter.mp ha).1)
      have hLk : Lk.length ≤ 1 := by
        cases hLk_eq : Lk with
        | nil => simp
        | cons a tl =>
          cases tl with
          | nil => simp
          | cons b tl' =>
            have hndLk : Lk.Nodup := hnd.filter _
            rw [hLk_eq] at hndLk
            have hab : a ≠ b := by
              intro h; subst h
              exact (List.nodup_cons.mp hndLk).1 (by simp)
            have ha_mem : a ∈ Lk := by rw [hLk_eq]; simp
            have hb_mem : b ∈ Lk := by rw [hLk_eq]; simp
            have ha_f : f a = k := by simpa using (List.mem_filter.mp ha_mem).2
            have hb_f : f b = k := by simpa using (List.mem_filter.mp hb_mem).2
            have ha_r := hrange a (List.mem_filter.mp ha_mem).1
            have hb_r := hrange b (List.mem_filter.mp hb_mem).1
            by_cases hltab : a < b
            · exact absurd (ha_f.trans hb_f.symm) (distinct a b ha_r.1 hltab hb_r.2)
            · exact absurd (hb_f.trans ha_f.symm) (distinct b a hb_r.1 (by omega) ha_r.2)
      omega
  let window := (List.range (B + 1)).map (fun d => N + d)
  have hnd : window.Nodup :=
    nodup_map_inj (fun a b h => by omega) List.nodup_range
  have hlen : window.length = B + 1 := by simp [window]
  have hbound := inj_bound B window hnd
    (fun a ha => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp ha
      exact hb (N + d) (by omega))
    (fun a ha => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp hd
      omega)
  omega

theorem periodic {x : Row} {g : Graph} (v : ∀ s < g.n, one g s = true) (w : Walk g x) :
    Periodic x := by
  obtain ⟨f, N, a⟩ := w
  obtain ⟨i, l, j, m, _, e⟩ := pigeonhole_bounded f N g.n (fun k hk => (a k hk).1)
  have same (u w : Nat) (p : u ≥ N) (q : w ≥ N) (z : f u = f w) : x u = x w := by
    have b := v _ (a w q).1
    have t := (a u p).2
    rw [z] at t
    have d := (a w q).2
    have c := (a (u + 1) (by omega)).1
    have r := (a (w + 1) (by omega)).1
    simp only [one, Bool.or_eq_true, decide_eq_true_eq] at b
    cases h₁ : x u <;> cases h₂ : x w <;> rw [h₁] at t <;> rw [h₂] at d <;> first | rfl | omega
  refine ⟨i, j - i, by omega, fun k u => ?_⟩
  apply same _ _ (by omega) (by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le u
  clear u
  induction n with
  | zero => rwa [show i + 0 + (j - i) = j by omega]
  | succ n ih =>
    rw [show i + n.succ + (j - i) = i + n + (j - i) + 1 by omega,
        ← (a _ (by omega : i + n + (j - i) ≥ N)).2,
        show i + n.succ = i + n + 1 by omega,
        ← (a (i + n) (by omega)).2,
        same _ _ (by omega) (by omega) ih, ih]

/-- **Reusable ray-automaton trimming engine.**
    Certified decreasing-rank graph trims preserve eventual walks, and walks in graphs of
    out-degree at most `1` force eventual periodicity. -/
theorem ray_trim_and_periodic {x : Row} {g h : Graph}
    (c : Cert g h) (v : ∀ s < h.n, one h s = true) (w : Walk g x) :
    Walk h x ∧ Periodic x :=
  let wh := trim c w
  ⟨wh, periodic v wh⟩

/-! ### Sharp 3-Row Reset-Free Collapse (`243` states → `7`-state limit graph `{0^∞, 1^∞, (00111)^∞}`) -/

/-- 2-row reset-free automaton (`27` states). -/
def gD12 : Graph := raw (raw resetFreeGraph false) true

/-- 3-row reset-free automaton (`243` states). -/
def gD13 : Graph := raw (raw (raw (raw resetFreeGraph false) true) false) true

/-- The 7-state, 7-edge, 0-fork limit graph `{0^∞, 1^∞, (00111)^∞}`. -/
def h7 : Graph := ⟨7, fun s b =>
  match s, b with
  | 0, false => 0
  | 1, true  => 1
  | 2, false => 3
  | 3, false => 4
  | 4, true  => 5
  | 5, true  => 6
  | 6, true  => 2
  | _, _     => 7⟩

private def rankPacked : Nat :=
  0x7e807c0001020304058a8c88060708090a0b727470ddded8bbb6df0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f4041d7dcd5424344454647eaece848494a4b4c4dcbcddeb8bab5bec0df4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f717375767778797a7b7d7f81828384858687898b8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4ded9dfa5a6a7a8a9aaabacaddae0deaeafb0b1b2b3b4b7b9bcbdbfc1c2c3c4c5dec6c7c8c9cacccecfd0d1d2d3d4d6dbe1e2e3e4e5e6e7e9eb

private def projPacked : Nat :=
  0x60001000000000000000000000000000000000000000000000000000000000000000000000000005000001000000000000000000000000000000000000000000000000000000000000000000000000000000201000000000003000000000000000004000000000000000000000000

private def rankFn (s : Nat) : Nat := (rankPacked >>> (8 * s)) &&& 255
private def projFn (s : Nat) : Nat := (projPacked >>> (4 * s)) &&& 15

private def checkGoodBlock (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => good gD13 h7 rankFn projFn (base + k) && checkGoodBlock base k

private def checkGoodBlocks : Nat → Nat → Bool
  | 0, _ => true
  | b + 1, sz => checkGoodBlock (b * sz) sz && checkGoodBlocks b sz

private theorem checkGoodBlock_sound (base len : Nat) (h : checkGoodBlock base len = true) :
    ∀ k < len, good gD13 h7 rankFn projFn (base + k) = true := by
  induction len with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    simp only [checkGoodBlock, Bool.and_eq_true] at h
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact ih h.2 k (by omega)

private theorem checkGoodBlocks_sound (nb sz : Nat) (h : checkGoodBlocks nb sz = true) :
    ∀ s < nb * sz, good gD13 h7 rankFn projFn s = true := by
  induction nb with
  | zero => intro s hs; simp at hs
  | succ b ih =>
    intro s hs
    simp only [checkGoodBlocks, Bool.and_eq_true] at h
    by_cases hlt : s < b * sz
    · exact ih h.2 s hlt
    · have hk : s - b * sz < sz := by
        have hmul : (b + 1) * sz = b * sz + sz := Nat.succ_mul b sz
        omega
      have heq : b * sz + (s - b * sz) = s := by omega
      rw [← heq]
      exact checkGoodBlock_sound (b * sz) sz h.1 (s - b * sz) hk

private theorem checkGood_ok : checkGoodBlocks 9 27 = true := by decide

private theorem cert_gD13_h7 : Cert gD13 h7 :=
  ⟨rankFn, projFn, fun s hs =>
    checkGoodBlocks_sound 9 27 checkGood_ok s (by simp [gD13, raw, resetFreeGraph] at hs; omega)⟩

private theorem h7_one : ∀ s < h7.n, one h7 s = true := by
  intro s hs
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
    simp [h7] at hs; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem h7_step0 {b : Bool} (h : h7.go 0 b < 7) :
    h7.go 0 b = 0 ∧ b = false := by
  cases b <;> simp [h7] at h ⊢

private theorem h7_step1 {b : Bool} (h : h7.go 1 b < 7) :
    h7.go 1 b = 1 ∧ b = true := by
  cases b <;> simp [h7] at h ⊢

private theorem h7_step_cyc {s : Nat} {b : Bool} (hs1 : 2 ≤ s) (hs2 : s < 7)
    (h : h7.go s b < 7) :
    h7.go s b = 2 + (s - 2 + 1) % 5 ∧ b = decide (4 ≤ s) := by
  have : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> (cases b <;> simp [h7] at h ⊢)

private theorem walk_h7_exact {x : Row} (w : Walk h7 x) :
    ∃ N, (∀ i ≥ N, x i = false) ∨ (∀ i ≥ N, x i = true) ∨ (∀ i ≥ N, x (i + 5) = x i) := by
  obtain ⟨f, N, hf⟩ := w
  have hNlt : f N < 7 := (hf N (Nat.le_refl N)).1
  by_cases h0 : f N = 0
  · refine ⟨N, Or.inl ?_⟩
    have hstep : ∀ k, f (N + k) = 0 ∧ x (N + k) = false := by
      intro k
      induction k with
      | zero =>
        have hgo := (hf N (Nat.le_refl N)).2
        have hlt := (hf (N + 1) (by omega)).1
        rw [h0] at hgo; rw [← hgo] at hlt
        exact ⟨h0, (h7_step0 hlt).2⟩
      | succ k ih =>
        have hgo1 := (hf (N + k) (by omega)).2
        have hlt1 := (hf (N + k + 1) (by omega)).1
        rw [ih.1] at hgo1; rw [← hgo1] at hlt1
        have hfk1 : f (N + k + 1) = 0 := by rw [← hgo1]; exact (h7_step0 hlt1).1
        have hgo2 := (hf (N + k + 1) (by omega)).2
        have hlt2 := (hf (N + k + 2) (by omega)).1
        rw [hfk1] at hgo2; rw [← hgo2] at hlt2
        exact ⟨hfk1, (h7_step0 hlt2).2⟩
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (hstep k).2
  · by_cases h1 : f N = 1
    · refine ⟨N, Or.inr (Or.inl ?_)⟩
      have hstep : ∀ k, f (N + k) = 1 ∧ x (N + k) = true := by
        intro k
        induction k with
        | zero =>
          have hgo := (hf N (Nat.le_refl N)).2
          have hlt := (hf (N + 1) (by omega)).1
          rw [h1] at hgo; rw [← hgo] at hlt
          exact ⟨h1, (h7_step1 hlt).2⟩
        | succ k ih =>
          have hgo1 := (hf (N + k) (by omega)).2
          have hlt1 := (hf (N + k + 1) (by omega)).1
          rw [ih.1] at hgo1; rw [← hgo1] at hlt1
          have hfk1 : f (N + k + 1) = 1 := by rw [← hgo1]; exact (h7_step1 hlt1).1
          have hgo2 := (hf (N + k + 1) (by omega)).2
          have hlt2 := (hf (N + k + 2) (by omega)).1
          rw [hfk1] at hgo2; rw [← hgo2] at hlt2
          exact ⟨hfk1, (h7_step1 hlt2).2⟩
      intro i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      exact (hstep k).2
    · refine ⟨N, Or.inr (Or.inr ?_)⟩
      have hge2 : 2 ≤ f N := by omega
      have hstep : ∀ k, f (N + k) = 2 + (f N - 2 + k) % 5 ∧ x (N + k) = decide (4 ≤ f (N + k)) := by
        intro k
        induction k with
        | zero =>
          have hfeq : f N = 2 + (f N - 2 + 0) % 5 := by omega
          have hgo := (hf N (Nat.le_refl N)).2
          have hlt := (hf (N + 1) (by omega)).1
          rw [← hgo] at hlt
          exact ⟨hfeq, (h7_step_cyc hge2 hNlt hlt).2⟩
        | succ k ih =>
          have hfk_ge2 : 2 ≤ f (N + k) := by omega
          have hfk_lt7 : f (N + k) < 7 := (hf (N + k) (by omega)).1
          have hgo1 := (hf (N + k) (by omega)).2
          have hlt1 := (hf (N + k + 1) (by omega)).1
          rw [← hgo1] at hlt1
          have hfk1 : f (N + k + 1) = 2 + (f N - 2 + (k + 1)) % 5 := by
            have h1' := (h7_step_cyc hfk_ge2 hfk_lt7 hlt1).1
            rw [hgo1] at h1'; rw [ih.1] at h1'; omega
          have hfk1_ge2 : 2 ≤ f (N + k + 1) := by omega
          have hfk1_lt7 : f (N + k + 1) < 7 := (hf (N + k + 1) (by omega)).1
          have hgo2 := (hf (N + k + 1) (by omega)).2
          have hlt2 := (hf (N + k + 2) (by omega)).1
          rw [← hgo2] at hlt2
          exact ⟨hfk1, (h7_step_cyc hfk1_ge2 hfk1_lt7 hlt2).2⟩
      intro i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      have h5 : N + k + 5 = N + (k + 5) := by omega
      rw [h5, (hstep (k + 5)).2, (hstep k).2, (hstep (k + 5)).1, (hstep k).1]
      have hmod : (f N - 2 + (k + 5)) % 5 = (f N - 2 + k) % 5 := by omega
      rw [hmod]

private theorem three_rayStep_resetFree_exact
    {x0 x1 x2 : Row}
    (s01 : RayStep x0 x1) (s12 : RayStep x1 x2)
    (d0 : ResetFree x0) (d1 : ResetFree x1) (d2 : ResetFree x2) :
    Walk h7 x0 ∧ Periodic x0 ∧
      ∃ N, (∀ i ≥ N, x0 i = false) ∨ (∀ i ≥ N, x0 i = true) ∨ (∀ i ≥ N, x0 (i + 5) = x0 i) := by
  have w2 : Walk resetFreeGraph x2 := resetFreeWalk d2
  have w1 : Walk (raw (raw resetFreeGraph false) true) x1 := product (pre s12 w2) (resetFreeWalk d1)
  have w0 : Walk gD13 x0 := product (pre s01 w1) (resetFreeWalk d0)
  have wh : Walk h7 x0 := trim cert_gD13_h7 w0
  exact ⟨wh, periodic h7_one wh, walk_h7_exact wh⟩

private theorem resetFree_shift_back {x : Row} (d : ResetFree x) (s : Nat) :
    ResetFree (fun i => x (i - s)) := by
  obtain ⟨N, hN⟩ := d
  refine ⟨N + s, fun i hi k h0 hones h1 => ?_⟩
  apply hN (i - s) (by omega) k h0
  · intro j hj
    have := hones j hj
    simpa [show i + 1 + j - s = i - s + 1 + j by omega] using this
  · simpa [show i + 3 * k + 2 - s = i - s + 3 * k + 2 by omega] using h1

/-- **Three reset-free rows (lowers `Rule30ResetFreeStrip.five_reset_free_tails` from five).**
    If three consecutive literal Rule 30 rows (`Fin 3 → Nat → Bool`) satisfy `EventuallyAvoidReset`,
    then the first row admits a walk in the 7-state graph `h7`, whose only cycles read `0^∞`,
    `1^∞` and `(00111)^∞`; in particular its tail is eventually white, eventually black or
    eventually of period `5`. -/
theorem three_reset_free_tails_exact
    (x : Fin 3 → Nat → Bool)
    (recurrence : ∀ t : Fin 2, ∀ p, 1 ≤ p →
      x ⟨t.val + 1, by omega⟩ p = xor (x ⟨t.val, by omega⟩ (p + 1))
        (x ⟨t.val, by omega⟩ p || x ⟨t.val, by omega⟩ (p - 1)))
    (avoid : ∀ t : Fin 3, EventuallyAvoidReset (x t)) :
    Walk h7 (x 0) ∧ Periodic (x 0) ∧
      ∃ M, (∀ p ≥ M, x 0 p = false) ∨ (∀ p ≥ M, x 0 p = true) ∨ (∀ p ≥ M, x 0 (p + 5) = x 0 p) := by
  let x1 : Row := fun i => x 1 (i - 1)
  let x2 : Row := fun i => x 2 (i - 2)
  have s01 : RayStep (x 0) x1 := ⟨0, fun i _ => by
    have h := recurrence ⟨0, by decide⟩ (i + 1) (by omega)
    simpa [x1, show i + 1 + 1 = i + 2 by omega, show i + 1 - 1 = i by omega] using h⟩
  have s12 : RayStep x1 x2 := ⟨1, fun i hi => by
    have h := recurrence ⟨1, by decide⟩ i (by omega)
    simpa [x1, x2, show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega,
      show i + 1 - 1 = i by omega] using h⟩
  have d0 : ResetFree (x 0) := (eventuallyAvoidReset_iff_resetFree (x 0)).mp (avoid 0)
  have d1 : ResetFree x1 := resetFree_shift_back ((eventuallyAvoidReset_iff_resetFree (x 1)).mp (avoid 1)) 1
  have d2 : ResetFree x2 := resetFree_shift_back ((eventuallyAvoidReset_iff_resetFree (x 2)).mp (avoid 2)) 2
  exact three_rayStep_resetFree_exact s01 s12 d0 d1 d2

/-- **Three reset-free rows of `Rule30Realization.evol`.**
    For any bi-infinite Rule 30 configuration `c : Int → Bool` and anchor `j0 : Int`, if the
    three consecutive leftward rays `fun p => evol c t (j0 - p)` for `t ∈ {0, 1, 2}` all avoid
    `0 1^(3k+1) 0` on a tail, then the leftward tail of `c` is eventually white, eventually black
    or eventually of period `5`. -/
theorem three_reset_free_evol_exact (c : Int → Bool) (j0 : Int)
    (avoid : ∀ t : Fin 3, EventuallyAvoidReset (fun p : Nat => evol c t.val (j0 - (p : Int)))) :
    ∃ M : Nat, (∀ p : Nat, p ≥ M → c (j0 - (p : Int)) = false) ∨
         (∀ p : Nat, p ≥ M → c (j0 - (p : Int)) = true) ∨
         (∀ p : Nat, p ≥ M → c (j0 - ((p + 5 : Nat) : Int)) = c (j0 - (p : Int))) := by
  let rows : Fin 3 → Nat → Bool := fun t p => evol c t.val (j0 - (p : Int))
  have hrec : ∀ t : Fin 2, ∀ p, 1 ≤ p →
      rows ⟨t.val + 1, by omega⟩ p = xor (rows ⟨t.val, by omega⟩ (p + 1))
        (rows ⟨t.val, by omega⟩ p || rows ⟨t.val, by omega⟩ (p - 1)) := by
    intro t p hp
    simp only [rows, evol, rule]
    have h1 : j0 - (p : Int) - 1 = j0 - ((p + 1 : Nat) : Int) := by omega
    have h2 : j0 - (p : Int) + 1 = j0 - ((p - 1 : Nat) : Int) := by omega
    rw [h1, h2]
  obtain ⟨_, _, M, hM⟩ := three_reset_free_tails_exact rows hrec avoid
  refine ⟨M, ?_⟩
  simpa [rows, evol] using hM

/-! ### Two reset-free rows do not classify the tail

At two rows the `27`-state automaton `gD12` has three return cycles at state `24`
(`111`, `0011`, `10011`). Every infinite concatenation of them is a leftward ray whose rows `0`
and `1` are eventually reset-free (`code_two_reset_free`). The tail `(0011)^∞` is none of
`0^∞`, `1^∞` or a `5`-periodic tail, so `three_reset_free_evol_exact` fails with two rows
(`two_reset_free_rows_not_sufficient`). -/

/-- Run a finite bit-word through a `Graph`, returning `some s'` iff every state stays `< g.n`. -/
def runWord (g : Graph) (s : Nat) : List Bool → Option Nat
  | [] => if s < g.n then some s else none
  | b :: bs => if s < g.n then runWord g (g.go s b) bs else none

/-- Three prefix-free return cycles at state `24` in `gD12`:
    `111` (len 3), `0011` (len 4), `10011` (len 5). -/
def cyc3 : List Bool := [true, true, true]
def cyc4 : List Bool := [false, false, true, true]
def cyc5 : List Bool := [true, false, false, true, true]

/-- Cycle selector `0 ↦ cyc3`, `1 ↦ cyc4`, `2 ↦ cyc5`. -/
def cycOf (k : Fin 3) : List Bool :=
  match k.val with
  | 0 => cyc3
  | 1 => cyc4
  | _ => cyc5

private theorem runWord_append (g : Graph) (s s1 : Nat) (u v : List Bool)
    (hu : runWord g s u = some s1) :
    runWord g s (u ++ v) = runWord g s1 v := by
  induction u generalizing s with
  | nil =>
    simp only [runWord] at hu
    split at hu
    · cases hu; rfl
    · cases hu
  | cons b bs ih =>
    simp only [runWord] at hu
    split at hu
    · rename_i hs
      simp only [List.cons_append, runWord, hs, ite_true]
      exact ih (g.go s b) hu
    · cases hu

private theorem runWord_trace {g : Graph} {s s' : Nat} {w : List Bool}
    (hr : runWord g s w = some s') :
    ∃ f : Nat → Nat, f 0 = s ∧ f w.length = s' ∧
      ∀ i < w.length, f i < g.n ∧ g.go (f i) (w.getD i true) = f (i + 1) := by
  induction w generalizing s with
  | nil =>
    simp only [runWord] at hr
    split at hr
    · cases hr; exact ⟨fun _ => _, rfl, rfl, fun _ h => by simp at h⟩
    · cases hr
  | cons b bs ih =>
    simp only [runWord] at hr
    split at hr
    · rename_i hs
      obtain ⟨f, hf0, hflen, hstep⟩ := ih hr
      refine ⟨fun i => match i with | 0 => _ | k + 1 => f k, rfl, by simpa using hflen, ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨hs, by simp [List.getD, hf0]⟩
      | succ k => simpa [List.getD] using hstep k (by simp at hi; omega)
    · cases hr

/-- The bi-infinite configuration whose leftward ray from `0` is `x`, white to the right of `0`. -/
def cfgOfRay (x : Row) : Int → Bool :=
  fun j => if j ≤ 0 then x (-j).toNat else false

/-- Position in the concatenation `cycOf (s 0) ++ cycOf (s 1) ++ ⋯`: (word index, offset). -/
def codePos (s : Nat → Fin 3) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 =>
    if (codePos s i).2 + 1 < (cycOf (s (codePos s i).1)).length then
      ((codePos s i).1, (codePos s i).2 + 1)
    else ((codePos s i).1 + 1, 0)

/-- The infinite concatenation `cycOf (s 0) ++ cycOf (s 1) ++ ⋯` as a ray. -/
def codeRay (s : Nat → Fin 3) : Row := fun i =>
  (cycOf (s (codePos s i).1)).getD (codePos s i).2 false

/-- The `gD12` state after reading the first `j` letters of `cycOf k` from state `24`. -/
def cycState (k : Fin 3) (j : Nat) : Nat :=
  (runWord gD12 24 ((cycOf k).take j)).getD 0

private theorem cycOf_len : ∀ k : Fin 3, 3 ≤ (cycOf k).length ∧ (cycOf k).length ≤ 5 := by
  decide

private theorem cycState_zero : ∀ k : Fin 3, cycState k 0 = 24 := by decide

private theorem cyc_step : ∀ k : Fin 3, ∀ j : Fin 5, j.val < (cycOf k).length →
    cycState k j.val < gD12.n ∧
      gD12.go (cycState k j.val) ((cycOf k).getD j.val false) =
        (if j.val + 1 < (cycOf k).length then cycState k (j.val + 1) else 24) := by
  decide

private theorem codePos_lt (s : Nat → Fin 3) :
    ∀ i, (codePos s i).2 < (cycOf (s (codePos s i).1)).length := by
  intro i
  induction i with
  | zero => have := (cycOf_len (s 0)).1; simp only [codePos]; omega
  | succ i ih =>
    by_cases h : (codePos s i).2 + 1 < (cycOf (s (codePos s i).1)).length
    · simp only [codePos, h, ite_true]
    · have := (cycOf_len (s ((codePos s i).1 + 1))).1
      simp only [codePos, h, ite_false]; omega

/-- Every infinite concatenation of the three return cycles walks in `gD12` from index `0`. -/
theorem walk_gD12_codeRay (s : Nat → Fin 3) : Walk gD12 (codeRay s) := by
  refine ⟨fun i => cycState (s (codePos s i).1) (codePos s i).2, 0, fun i _ => ?_⟩
  have hlt := codePos_lt s i
  have hj : (codePos s i).2 < 5 := Nat.lt_of_lt_of_le hlt (cycOf_len _).2
  have hst := cyc_step (s (codePos s i).1) ⟨(codePos s i).2, hj⟩ hlt
  refine ⟨hst.1, ?_⟩
  show gD12.go _ ((cycOf (s (codePos s i).1)).getD (codePos s i).2 false) = _
  rw [hst.2]
  by_cases h : (codePos s i).2 + 1 < (cycOf (s (codePos s i).1)).length
  · simp only [h, ite_true, codePos]
  · simp only [h, ite_false, codePos, cycState_zero]

/-- Any ray walking in `gD12` is the leftward tail of a configuration whose rows `0` and `1`
    are eventually reset-free. -/
theorem ray_two_resetFree {x : Row} (hwalk : Walk gD12 x) :
    EventuallyAvoidReset (fun p => evol (cfgOfRay x) 0 (-(p : Int))) ∧
    EventuallyAvoidReset (fun p => evol (cfgOfRay x) 1 (-(p : Int))) := by
  have hg9 : 0 < (raw resetFreeGraph false).n := by decide
  have hg3 : 0 < resetFreeGraph.n := by decide
  obtain ⟨wPre, w0⟩ := walk_raw_true_proj hg9 hwalk
  have hrf0 : ResetFree (x) := walk_resetFreeGraph_implies_resetFree w0
  let y1 : Row := fun i => evol (cfgOfRay x) 1 (-((i - 1 : Nat) : Int))
  have hs01 : RayStep (x) y1 := ⟨0, fun i _ => by
    simp only [y1, evol, rule, cfgOfRay]
    have hsub : (i + 2 - 1 : Nat) = i + 1 := by omega
    rw [hsub]
    have hl : -((i + 1 : Nat) : Int) - 1 ≤ 0 := by omega
    have hc : -((i + 1 : Nat) : Int) ≤ 0 := by omega
    have hr' : -((i + 1 : Nat) : Int) + 1 ≤ 0 := by omega
    simp only [hl, hc, hr', ite_true]
    have e1 : (-(-((i + 1 : Nat) : Int) - 1)).toNat = i + 2 := by omega
    have e2 : (-(-((i + 1 : Nat) : Int))).toNat = i + 1 := by omega
    have e3 : (-(-((i + 1 : Nat) : Int) + 1)).toNat = i := by omega
    rw [e1, e2, e3]⟩
  have w1 : Walk resetFreeGraph y1 := walk_raw_false_proj hg3 hs01 wPre
  have hrf1_shift : ResetFree y1 := walk_resetFreeGraph_implies_resetFree w1
  have hrf1 : ResetFree (fun p => evol (cfgOfRay x) 1 (-(p : Int))) := by
    obtain ⟨N, hN⟩ := hrf1_shift
    refine ⟨N, fun i hi k h0 hones h1 => ?_⟩
    apply hN (i + 1) (by omega) k (by simpa [y1] using h0)
    · intro j hj
      have := hones j hj
      simpa [y1, show i + 1 + 1 + j - 1 = i + 1 + j by omega] using this
    · simpa [y1, show i + 1 + 3 * k + 2 - 1 = i + 3 * k + 2 by omega] using h1
  have hrow0 : (fun p : Nat => evol (cfgOfRay x) 0 (-(p : Int))) = x := by
    funext p
    simp only [evol, cfgOfRay]
    have hp : -(p : Int) ≤ 0 := by omega
    simp only [hp, ite_true]
    have he : (-(-(p : Int))).toNat = p := by omega
    rw [he]
  rw [hrow0]
  exact ⟨(eventuallyAvoidReset_iff_resetFree _).mpr hrf0,
         (eventuallyAvoidReset_iff_resetFree _).mpr hrf1⟩

theorem code_two_reset_free (s : Nat → Fin 3) :
    EventuallyAvoidReset (fun p => evol (cfgOfRay (codeRay s)) 0 (-(p : Int))) ∧
    EventuallyAvoidReset (fun p => evol (cfgOfRay (codeRay s)) 1 (-(p : Int))) :=
  ray_two_resetFree (walk_gD12_codeRay s)

private theorem codePos_const_one (i : Nat) : codePos (fun _ => (1 : Fin 3)) i = (i / 4, i % 4) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hl : (cycOf (1 : Fin 3)).length = 4 := by decide
    simp only [codePos, ih, hl]
    by_cases h : i % 4 + 1 < 4
    · simp only [h, ite_true, Prod.mk.injEq]; omega
    · simp only [h, ite_false, Prod.mk.injEq]; omega

/-- `codeRay` of the constant code `1` is `(0011)^∞`. -/
theorem codeRay_const_one (p : Nat) : codeRay (fun _ => 1) p = cyc4.getD (p % 4) false := by
  simp only [codeRay, codePos_const_one]
  rfl

private theorem cyc4_at (p : Nat) (r : Nat) (hr : p % 4 = r) :
    cyc4.getD (p % 4) false = cyc4.getD r false := by rw [hr]

/-- **Two reset-free rows do not suffice.** Every infinite concatenation `codeRay s` of the
    return cycles `111`, `0011`, `10011` is the leftward tail of a configuration whose rows `0`
    and `1` are eventually reset-free. For the constant code the tail is `(0011)^∞`, which is
    not eventually `0^∞`, not eventually `1^∞` and not eventually `5`-periodic: the conclusion of
    `three_reset_free_evol_exact` (at `j0 = 0`) fails for it, so its third row is needed. -/
theorem two_reset_free_rows_not_sufficient :
    (∀ s : Nat → Fin 3,
      EventuallyAvoidReset (fun p => evol (cfgOfRay (codeRay s)) 0 (-(p : Int))) ∧
      EventuallyAvoidReset (fun p => evol (cfgOfRay (codeRay s)) 1 (-(p : Int))) ∧
      ∀ p : Nat, cfgOfRay (codeRay s) (0 - (p : Int)) = codeRay s p) ∧
    (∀ p : Nat, codeRay (fun _ => 1) p = cyc4.getD (p % 4) false) ∧
    ¬ ∃ M : Nat,
      (∀ p : Nat, p ≥ M → cfgOfRay (codeRay (fun _ => 1)) (0 - (p : Int)) = false) ∨
      (∀ p : Nat, p ≥ M → cfgOfRay (codeRay (fun _ => 1)) (0 - (p : Int)) = true) ∨
      (∀ p : Nat, p ≥ M → cfgOfRay (codeRay (fun _ => 1)) (0 - ((p + 5 : Nat) : Int)) =
        cfgOfRay (codeRay (fun _ => 1)) (0 - (p : Int))) := by
  have hcfg : ∀ (x : Row) (p : Nat), cfgOfRay x (0 - (p : Int)) = x p := by
    intro x p
    simp only [cfgOfRay, show (0 : Int) - (p : Int) ≤ 0 by omega, ite_true,
      show (-((0 : Int) - (p : Int))).toNat = p by omega]
  refine ⟨fun s => ⟨(code_two_reset_free s).1, (code_two_reset_free s).2, hcfg (codeRay s)⟩,
    codeRay_const_one, ?_⟩
  rintro ⟨M, h | h | h⟩
  · have := h (4 * M + 2) (by omega)
    rw [hcfg, codeRay_const_one, cyc4_at _ 2 (by omega)] at this
    exact absurd this (by decide)
  · have := h (4 * M) (by omega)
    rw [hcfg, codeRay_const_one, cyc4_at _ 0 (by omega)] at this
    exact absurd this (by decide)
  · have := h (4 * M + 1) (by omega)
    rw [hcfg, hcfg, codeRay_const_one, codeRay_const_one, cyc4_at _ 2 (by omega),
      cyc4_at _ 1 (by omega)] at this
    exact absurd this (by decide)


/-! ============================================================================
    Part II: Two White Rays on Left-Moving (Slope `-1`) Diagonals
    ============================================================================ -/

/-- Left-moving (slope `-1`) diagonal `r` anchored at `j0`: `leftDiag c j0 r t = evol c t (j0 - t - r)`. -/
def leftDiag (c : Int → Bool) (j0 : Int) (r t : Nat) : Bool :=
  evol c t (j0 - (t : Int) - (r : Int))

/-- The Rule 30 weave recurrence along left-moving (slope `-1`) diagonals. -/
def IsWeaveStrip (V : Nat → Nat → Bool) : Prop :=
  ∀ r t, V (r + 2) t = xor (V r (t + 1)) (V r t || V (r + 1) t)

/-- Every bi-infinite Rule 30 spacetime unconditionally satisfies `IsWeaveStrip` along left diagonals. -/
theorem leftDiag_isWeaveStrip (c : Int → Bool) (j0 : Int) :
    IsWeaveStrip (leftDiag c j0) := by
  intro r t
  simp only [leftDiag, evol, rule]
  have e1 : j0 - ((t + 1 : Nat) : Int) - (r : Int) - 1 = j0 - (t : Int) - ((r + 2 : Nat) : Int) := by omega
  have e2 : j0 - ((t + 1 : Nat) : Int) - (r : Int) = j0 - (t : Int) - ((r + 1 : Nat) : Int) := by omega
  have e3 : j0 - (t : Int) - ((r + 1 : Nat) : Int) + 1 = j0 - (t : Int) - (r : Int) := by omega
  rw [e1, e2, e3]
  cases evol c t (j0 - (t : Int) - ((r + 2 : Nat) : Int)) <;>
    cases evol c t (j0 - (t : Int) - ((r + 1 : Nat) : Int)) <;>
    cases evol c t (j0 - (t : Int) - (r : Int)) <;> decide

/-- Universal solid-black-wall law: an all-black lane `r` forces an all-white lane `r + 2`. -/
theorem black_wall_forces_white_two_lanes_east (V : Nat → Nat → Bool)
    (hV : IsWeaveStrip V) (r : Nat) (hblack : ∀ t, V r t = true) :
    ∀ t, V (r + 2) t = false := by
  intro t
  rw [hV r t, hblack (t + 1), hblack t]
  simp

/-- **Left-moving weave recurrence and the black-wall law.**
    Every bi-infinite Rule 30 spacetime `evol c` satisfies `IsWeaveStrip (leftDiag c j0)`,
    shifting by `+2` lanes preserves `IsWeaveStrip`, and any all-black diagonal at lane `r`
    unconditionally forces an all-white diagonal at lane `r + 2`. -/
theorem leftDiag_weave_and_black_wall_duality (c : Int → Bool) (j0 : Int)
    (V : Nat → Nat → Bool) (hV : IsWeaveStrip V) :
    IsWeaveStrip (leftDiag c j0) ∧
    IsWeaveStrip (fun r t => V (r + 2) t) ∧
    (∀ r, (∀ t, V r t = true) → ∀ t, V (r + 2) t = false) :=
  ⟨leftDiag_isWeaveStrip c j0, fun r t => hV (r + 2) t, black_wall_forces_white_two_lanes_east V hV⟩

/-- Canonical weave strip generated by all-white lane `0` and arbitrary lane `1`. -/
def weaveOfLane1 (y : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | 1, t => y t
  | r + 2, t => xor (weaveOfLane1 y r (t + 1)) (weaveOfLane1 y r t || weaveOfLane1 y (r + 1) t)

/-- Physical embedding of any `IsWeaveStrip V` into `Rule30Realization.evol` at `j0 = 0`. -/
def cfgOfWeave (V : Nat → Nat → Bool) : Int → Bool :=
  fun j => if j ≤ 0 then V (-j).toNat 0 else false

theorem leftDiag_cfgOfWeave (V : Nat → Nat → Bool) (hV : IsWeaveStrip V) :
    ∀ t r, leftDiag (cfgOfWeave V) 0 r t = V r t := by
  intro t
  induction t with
  | zero =>
    intro r
    simp only [leftDiag, evol, cfgOfWeave]
    have hle : (0 : Int) - (0 : Nat) - (r : Int) ≤ 0 := by omega
    simp only [hle, ite_true]
    have he : (-((0 : Int) - (0 : Nat) - (r : Int))).toNat = r := by omega
    rw [he]
  | succ t ih =>
    intro r
    have hev := leftDiag_isWeaveStrip (cfgOfWeave V) 0 r t
    have hVrt := hV r t
    rw [ih (r + 2), ih r, ih (r + 1)] at hev
    rw [hVrt] at hev
    cases h1 : leftDiag (cfgOfWeave V) 0 r (t + 1) <;>
      cases h2 : V r (t + 1) <;>
      cases h3 : (V r t || V (r + 1) t) <;> simp [h1, h2, h3] at hev ⊢

theorem weaveOfLane1_eq {V : Nat → Nat → Bool} (hV : IsWeaveStrip V)
    (h0 : ∀ t, V 0 t = false) : ∀ r t, V r t = weaveOfLane1 (V 1) r t := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => intro t; exact h0 t
    | 1 => intro t; rfl
    | r + 2 =>
      intro t
      rw [hV r t, weaveOfLane1, ih r (by omega) (t + 1), ih r (by omega) t, ih (r + 1) (by omega) t]

/-- Window of `m` consecutive lane-1 bits starting at `t`. -/
def winBits (y : Nat → Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => winBits y t k ||| ((y (t + k)).toNat <<< k)

private theorem winBits_lt (y : Nat → Bool) (t k : Nat) : winBits y t k < 2 ^ k := by
  induction k with
  | zero => simp [winBits]
  | succ k ih =>
    simp only [winBits]
    have hsh : ((y (t + k)).toNat <<< k) = (y (t + k)).toNat * 2 ^ k := by
      rw [Nat.shiftLeft_eq]
    have hdisj : winBits y t k ||| ((y (t + k)).toNat <<< k) =
        winBits y t k + (y (t + k)).toNat * 2 ^ k := by
      cases y (t + k)
      · simp [Nat.zero_shiftLeft]
      · simp only [Bool.toNat_true, Nat.one_mul]
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hj : j < k
        · have hne : k ≠ j := by omega
          have h1 : (winBits y t k + 2 ^ k).testBit j = (winBits y t k).testBit j := by
            rw [Nat.add_comm, Nat.testBit_two_pow_add_gt (by omega)]
          simp [hne, h1]
        · have hlow : (winBits y t k).testBit j = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega)))
          by_cases heq : j = k
          · subst heq
            have h1 : (winBits y t j + 2 ^ j).testBit j = true := by
              rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hlow]; rfl
            simp [hlow, h1]
          · have hgt : k < j := by omega
            have hlt2 : winBits y t k + 2 ^ k < 2 ^ j := by
              have hle : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.pow_succ] at hle; omega
            have h1 : (winBits y t k + 2 ^ k).testBit j = false := Nat.testBit_lt_two_pow hlt2
            have hne : k ≠ j := by omega
            simp [hlow, hne, h1]
    rw [hdisj, Nat.pow_succ]
    cases y (t + k) <;> simp <;> omega

private theorem testBit_winBits (y : Nat → Bool) (t k j : Nat) (hj : j < k) :
    (winBits y t k).testBit j = y (t + j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [winBits, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hjk : j < k
    · have hge : ¬(k ≤ j) := by omega
      simp [hge, ih hjk]
    · have heq : j = k := by omega
      subst heq
      have hlow : (winBits y t j).testBit j = false := Nat.testBit_lt_two_pow (winBits_lt y t j)
      simp only [hlow, Bool.false_or, Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and]
      cases y (t + j) <;> decide

private theorem winBits_ext {y1 y2 : Nat → Bool} {t1 t2 m : Nat}
    (h : winBits y1 t1 m = winBits y2 t2 m) :
    ∀ k < m, y1 (t1 + k) = y2 (t2 + k) := by
  intro k hk
  have := congrArg (fun n => n.testBit k) h
  rwa [testBit_winBits y1 t1 m k hk, testBit_winBits y2 t2 m k hk] at this

private theorem winBits_eq_of_pointwise {y1 y2 : Nat → Bool} {t1 t2 m : Nat}
    (h : ∀ k < m, y1 (t1 + k) = y2 (t2 + k)) :
    winBits y1 t1 m = winBits y2 t2 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [winBits]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

/-- Exact locality & odd-linearity of `weaveOfLane1`:
    for every `m`, `weaveOfLane1 y (2*m) t` depends only on `winBits y t m`, and
    `weaveOfLane1 y (2*m + 1) t = xor (y (t + m)) (g (winBits y t m))`. -/
private theorem weaveOfLane1_even_odd (m : Nat) :
    (∃ f : Nat → Bool, ∀ y t, weaveOfLane1 y (2 * m) t = f (winBits y t m)) ∧
    (∃ g : Nat → Bool, ∀ y t, weaveOfLane1 y (2 * m + 1) t = xor (y (t + m)) (g (winBits y t m))) := by
  induction m with
  | zero =>
    exact ⟨⟨fun _ => false, fun _ _ => rfl⟩,
           ⟨fun _ => false, fun y t => by simp [weaveOfLane1]⟩⟩
  | succ m ih =>
    obtain ⟨⟨fm, hfm⟩, ⟨gm, hgm⟩⟩ := ih
    let lo (w : Nat) : Nat := w % (2 ^ m)
    let hi (w : Nat) : Nat := w >>> 1
    let topBit (w : Nat) : Bool := w.testBit m
    have hlo : ∀ y t, lo (winBits y t (m + 1)) = winBits y t m := by
      intro y t
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [lo, Nat.testBit_mod_two_pow]
      by_cases hj : j < m
      · simp [hj, testBit_winBits y t (m + 1) j (by omega), testBit_winBits y t m j hj]
      · have hge : m ≤ j := by omega
        have hlt : winBits y t m < 2 ^ j :=
          Nat.lt_of_lt_of_le (winBits_lt y t m) (Nat.pow_le_pow_right (by decide) hge)
        simp [hj, Nat.testBit_lt_two_pow hlt]
    have hhi : ∀ y t, hi (winBits y t (m + 1)) = winBits y (t + 1) m := by
      intro y t
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [hi, Nat.testBit_shiftRight]
      by_cases hj : j < m
      · rw [testBit_winBits y t (m + 1) (1 + j) (by omega),
            testBit_winBits y (t + 1) m j hj, show t + (1 + j) = t + 1 + j by omega]
      · have h1 : (winBits y t (m + 1)).testBit (1 + j) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (winBits_lt y t (m + 1))
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have h2 : (winBits y (t + 1) m).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (winBits_lt y (t + 1) m)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h1, h2]
    have htop : ∀ y t, topBit (winBits y t (m + 1)) = y (t + m) :=
      fun y t => testBit_winBits y t (m + 1) m (by omega)
    let fm1 (w : Nat) : Bool :=
      xor (fm (hi w)) (fm (lo w) || xor (topBit w) (gm (lo w)))
    let gm1 (w : Nat) : Bool :=
      xor (gm (hi w)) (xor (topBit w) (gm (lo w)) || fm1 w)
    have hfm1 : ∀ y t, weaveOfLane1 y (2 * (m + 1)) t = fm1 (winBits y t (m + 1)) := by
      intro y t
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, weaveOfLane1,
          hfm y (t + 1), hfm y t, hgm y t]
      simp only [fm1, hhi, hlo, htop]
    have hgm1 : ∀ y t, weaveOfLane1 y (2 * (m + 1) + 1) t =
        xor (y (t + (m + 1))) (gm1 (winBits y t (m + 1))) := by
      intro y t
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, weaveOfLane1,
          hgm y (t + 1), hgm y t, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hfm1 y t]
      simp only [gm1, hhi, hlo, htop, show t + 1 + m = t + (m + 1) by omega]
      cases y (t + (m + 1)) <;> cases gm (winBits y (t + 1) m) <;>
        cases (xor (y (t + m)) (gm (winBits y t m)) || fm1 (winBits y t (m + 1))) <;> decide
    exact ⟨⟨fm1, hfm1⟩, ⟨gm1, hgm1⟩⟩

/-- Every lane `k` of a weave strip with `V 0 ≡ 0` inherits eventual periodicity from lane `1`. -/
private theorem weave_all_lanes_periodic {V : Nat → Nat → Bool} (hV : IsWeaveStrip V)
    (h0 : ∀ t, V 0 t = false) {N p : Nat} (hper : ∀ t ≥ N, V 1 (t + p) = V 1 t) :
    ∀ k, ∀ t ≥ N, V k (t + p) = V k t := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => intro t _; rw [h0 (t + p), h0 t]
    | 1 => exact hper
    | k + 2 =>
      intro t ht
      rw [hV k (t + p), hV k t,
          show t + p + 1 = (t + 1) + p by omega,
          ih k (by omega) (t + 1) (by omega),
          ih k (by omega) t ht,
          ih (k + 1) (by omega) t ht]

/-- **Every odd separation.**
    For every `m : Nat` (every odd separation `r = 2 * m + 1`), any bi-infinite Rule 30
    configuration `c : Int → Bool` with two all-white left-moving diagonals at separation
    `2 * m + 1` is eventually temporally periodic with positive period `p ≤ 2 ^ m` on every
    intermediate diagonal `k ≤ 2 * m + 1` (indeed every lane `k : Nat`). -/
theorem odd_two_white_rays_periodic (c : Int → Bool) (j0 : Int) (m : Nat)
    (h0 : ∀ t, leftDiag c j0 0 t = false)
    (hodd : ∀ t, leftDiag c j0 (2 * m + 1) t = false) :
    ∃ N p : Nat, 0 < p ∧ p ≤ 2 ^ m ∧ ∀ k t, t ≥ N → leftDiag c j0 k (t + p) = leftDiag c j0 k t := by
  have hV := leftDiag_isWeaveStrip c j0
  let y : Nat → Bool := leftDiag c j0 1
  obtain ⟨g, hg⟩ := (weaveOfLane1_even_odd m).2
  have hrec : ∀ t, y (t + m) = g (winBits y t m) := by
    intro t
    have h1 := hodd t
    rw [weaveOfLane1_eq hV h0 (2 * m + 1) t, hg y t] at h1
    cases hy : y (t + m) <;> cases hg' : g (winBits y t m) <;> simp [hy, hg'] at h1 ⊢
  obtain ⟨t1, _, t2, hlt, hdiff, heq⟩ :=
    pigeonhole_bounded (fun t => winBits y t m) 0 (2 ^ m) (fun t _ => winBits_lt y t m)
  let p := t2 - t1
  have hp_pos : 0 < p := by omega
  have hp_le : p ≤ 2 ^ m := by omega
  have hwin_per : ∀ d, winBits y (t1 + d + p) m = winBits y (t1 + d) m := by
    intro d
    induction d with
    | zero =>
      have h0eq : t1 + 0 + p = t2 := by omega
      rw [h0eq, Nat.add_zero]
      exact heq
    | succ d ih =>
      apply winBits_eq_of_pointwise
      intro k hk
      by_cases hkm : k + 1 < m
      · have := winBits_ext ih (k + 1) hkm
        simpa [show t1 + (d + 1) + p + k = t1 + d + p + (k + 1) by omega,
               show t1 + (d + 1) + k = t1 + d + (k + 1) by omega] using this
      · have hkm_eq : k + 1 = m := by omega
        have e1 : t1 + (d + 1) + p + k = (t1 + d + p) + m := by omega
        have e2 : t1 + (d + 1) + k = (t1 + d) + m := by omega
        rw [e1, e2, hrec, hrec, ih]
  have hy_per : ∀ t ≥ t1, y (t + p) = y t := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    cases m with
    | zero =>
      have h1 := hrec (t1 + d + p)
      have h2 := hrec (t1 + d)
      have h0eq : winBits y (t1 + d + p) 0 = winBits y (t1 + d) 0 := rfl
      rw [Nat.add_zero] at h1 h2
      rw [h1, h2, h0eq]
    | succ m' =>
      have := winBits_ext (hwin_per d) 0 (by omega)
      simpa using this
  exact ⟨t1, p, hp_pos, hp_le, weave_all_lanes_periodic hV h0 hy_per⟩

/-! ### Even separations: SFT soundness and the separations `r ∈ {2, 4, 6, 10, 12, 18, 20}` -/

/-- Exact bit-packed lane evaluator: given `m` bits of lane `1` (with lane `0` all white),
    returns `(V (2*m) t, interMask)` where bit `r` (`2 ≤ r ≤ 2*m`) of `interMask` is `V r t`. -/
def evalVAll (uBits m : Nat) : Bool × Nat :=
  let mask := (1 <<< (m + 1)) - 1
  let rec go (rem r a b inter : Nat) : Bool × Nat :=
    match rem with
    | 0 => ((b &&& 1) == 1, inter)
    | f + 1 =>
      let c := ((a >>> 1) ^^^ (a ||| b)) &&& mask
      let inter' := if (c &&& 1) == 1 then inter ||| (1 <<< (r + 2)) else inter
      go f (r + 1) b c inter'
  go (2 * m - 1) 0 0 uBits 0

private theorem testBit_mask (m k : Nat) (hk : k < m + 1) :
    ((1 <<< (m + 1)) - 1).testBit k = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private theorem evalVAll_go_sound (V : Nat → Nat → Bool) (hV : IsWeaveStrip V)
    (m t : Nat) (rem r a b inter : Nat)
    (hsum : r + rem = 2 * m - 1) (hm : 1 ≤ m)
    (ha : ∀ k, 2 * k + r ≤ 2 * m → a.testBit k = V r (t + k))
    (hb : ∀ k, 2 * k + (r + 1) ≤ 2 * m → b.testBit k = V (r + 1) (t + k))
    (hi : ∀ j, 2 ≤ j → j ≤ r + 1 → inter.testBit j = V j t)
    (hhi : ∀ j, r + 2 ≤ j → inter.testBit j = false) :
    (evalVAll.go ((1 <<< (m + 1)) - 1) rem r a b inter).1 = V (2 * m) t ∧
    (∀ j, 2 ≤ j → j ≤ 2 * m → (evalVAll.go ((1 <<< (m + 1)) - 1) rem r a b inter).2.testBit j = V j t) := by
  induction rem generalizing r a b inter with
  | zero =>
    have hr : r + 1 = 2 * m := by omega
    simp only [evalVAll.go]
    have hbit0 : ((b &&& 1) == 1) = b.testBit 0 := by
      rw [Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one b with
      | inl h =>
        have h1 : b &&& 1 = 0 := by rw [Nat.and_one_is_mod]; exact h
        simp [h, h1]
      | inr h =>
        have h1 : b &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact h
        simp [h, h1]
    rw [hbit0, hb 0 (by omega), hr, Nat.add_zero]
    exact ⟨rfl, fun j hj1 hj2 => hi j hj1 (by omega)⟩
  | succ f ih =>
    simp only [evalVAll.go]
    let mask := (1 <<< (m + 1)) - 1
    let c := ((a >>> 1) ^^^ (a ||| b)) &&& mask
    let inter' := if (c &&& 1) == 1 then inter ||| (1 <<< (r + 2)) else inter
    have hc : ∀ k, 2 * k + (r + 2) ≤ 2 * m → c.testBit k = V (r + 2) (t + k) := by
      intro k hk
      have hkm : k < m + 1 := by omega
      simp only [c, mask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
        testBit_mask m k hkm, Bool.and_true]
      rw [ha (1 + k) (by omega), ha k (by omega), hb k (by omega),
          show t + (1 + k) = (t + k) + 1 by omega]
      exact (hV r (t + k)).symm
    have hc0 : ((c &&& 1) == 1) = V (r + 2) t := by
      have hbit0 : ((c &&& 1) == 1) = c.testBit 0 := by
        rw [Nat.testBit_zero]
        cases Nat.mod_two_eq_zero_or_one c with
        | inl h =>
          have h1 : c &&& 1 = 0 := by rw [Nat.and_one_is_mod]; exact h
          simp [h, h1]
        | inr h =>
          have h1 : c &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact h
          simp [h, h1]
      rw [hbit0, hc 0 (by omega)]; rfl
    have hi' : ∀ j, 2 ≤ j → j ≤ r + 2 → inter'.testBit j = V j t := by
      intro j hj1 hj2
      by_cases hjeq : j = r + 2
      · subst hjeq
        simp only [inter', hc0]
        cases hVt : V (r + 2) t
        · simp only [Bool.false_eq_true, ite_false]
          exact hhi (r + 2) (Nat.le_refl _)
        · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
      · simp only [inter']
        split
        · simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          have hlt : ¬(r + 2 ≤ j) := by omega
          simp [hlt, hi j hj1 (by omega)]
        · exact hi j hj1 (by omega)
    have hhi' : ∀ j, r + 3 ≤ j → inter'.testBit j = false := by
      intro j hj
      simp only [inter']
      split
      · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, hhi j (by omega), Bool.false_or]
        have hge : r + 2 ≤ j := by omega
        simp only [hge, decide_true, Bool.true_and]
        cases hd : j - (r + 2) with
        | zero => omega
        | succ d => simp [Nat.testBit_succ]
      · exact hhi j (by omega)
    exact ih (r + 1) b c inter' (by omega) hb hc hi' hhi'

/-- Exact soundness of `evalVAll` on any `IsWeaveStrip` with all-white lane `0`. -/
theorem evalVAll_sound (V : Nat → Nat → Bool) (hV : IsWeaveStrip V)
    (h0 : ∀ t, V 0 t = false) (m t : Nat) (hm : 1 ≤ m) :
    (evalVAll (winBits (V 1) t m) m).1 = V (2 * m) t ∧
    (∀ j, 2 ≤ j → j ≤ 2 * m → (evalVAll (winBits (V 1) t m) m).2.testBit j = V j t) := by
  unfold evalVAll
  exact evalVAll_go_sound V hV m t (2 * m - 1) 0 0 (winBits (V 1) t m) 0 (by omega) hm
    (fun k _ => by simp [h0])
    (fun k hk => testBit_winBits (V 1) t m k (by omega))
    (fun j hj1 hj2 => by omega)
    (fun j _ => by simp)


/-- One-bit transition of the `(m - 1)`-bit de Bruijn SFT enforcing `V (2 * m) t = false`. -/
def sftStep (m u : Nat) (b : Bool) : Nat :=
  let w := if b then u ||| (1 <<< (m - 1)) else u
  if (evalVAll w m).1 == false then w >>> 1 else (1 <<< (m - 1))

/-- Topological-rank zero-entropy checker for the even-separation SFT `sftStep m`. -/
def checkZeroEntropySFT (m : Nat) (sccPack : Nat) (sccBits : Nat) : Bool :=
  let n := 1 <<< (m - 1)
  let mask := (1 <<< sccBits) - 1
  let getScc (u : Nat) : Nat := (sccPack >>> (sccBits * u)) &&& mask
  (List.range n).all fun u =>
    let su := getScc u
    let v0 := sftStep m u false; let v1 := sftStep m u true
    let ok0 := if v0 < n then getScc v0 ≤ su else true
    let ok1 := if v1 < n then getScc v1 ≤ su else true
    let same0 := v0 < n && getScc v0 == su
    let same1 := v1 < n && getScc v1 == su
    ok0 && ok1 && !(same0 && same1)

/-- Generic decreasing-rank zero-entropy theorem on any finite labeled transition function `step`. -/
private theorem decreasing_rank_forces_periodic
    (n : Nat) (step : Nat → Bool → Nat) (scc : Nat → Nat) (y : Nat → Bool) (f : Nat → Nat)
    (hf : ∀ t, f t < n ∧ step (f t) (y t) = f (t + 1))
    (hok : ∀ u < n,
      (step u false < n → scc (step u false) ≤ scc u) ∧
      (step u true < n → scc (step u true) ≤ scc u) ∧
      ¬(step u false < n ∧ scc (step u false) = scc u ∧
        step u true < n ∧ scc (step u true) = scc u)) :
    Periodic y := by
  -- Decreasing rank scc(f t) stabilizes
  have hstab : ∃ M, ∀ t ≥ M, scc (f (t + 1)) = scc (f t) := by
    suffices aux : ∀ k t, scc (f t) ≤ k → ∃ M ≥ t, ∀ s ≥ M, scc (f (s + 1)) = scc (f s) from
      let ⟨M, _, hM⟩ := aux (scc (f 0)) 0 (Nat.le_refl _); ⟨M, hM⟩
    intro k
    induction k with
    | zero =>
      intro t ht
      refine ⟨t, Nat.le_refl _, fun s hs => ?_⟩
      have hle : ∀ d, scc (f (t + d)) ≤ 0 := by
        intro d
        induction d with
        | zero => simpa using ht
        | succ d ihd =>
          have h1 := (hf (t + d)).1
          have h2 := (hf (t + d)).2
          have h3 := (hf (t + d + 1)).1
          have hok' := hok (f (t + d)) h1
          have hdec : scc (f (t + d + 1)) ≤ scc (f (t + d)) := by
            rw [← h2]
            cases hy : y (t + d)
            · exact hok'.1 (by rw [← hy, h2]; exact h3)
            · exact hok'.2.1 (by rw [← hy, h2]; exact h3)
          rw [show t + (d + 1) = t + d + 1 by omega]
          omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
      have a := hle d
      have b := hle (d + 1)
      rw [show t + d + 1 = t + (d + 1) by omega]; omega
    | succ k ih =>
      intro t ht
      by_cases hdrop : ∃ s ≥ t, scc (f (s + 1)) < scc (f s)
      · obtain ⟨s, hst, hlt⟩ := hdrop
        have hle_s : scc (f s) ≤ k + 1 := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
          have hdec_all : ∀ d, scc (f (t + d)) ≤ k + 1 := by
            intro d
            induction d with
            | zero => simpa using ht
            | succ d ihd =>
              have h1 := (hf (t + d)).1
              have h2 := (hf (t + d)).2
              have h3 := (hf (t + d + 1)).1
              have hok' := hok (f (t + d)) h1
              have hdec : scc (f (t + d + 1)) ≤ scc (f (t + d)) := by
                rw [← h2]
                cases hy : y (t + d)
                · exact hok'.1 (by rw [← hy, h2]; exact h3)
                · exact hok'.2.1 (by rw [← hy, h2]; exact h3)
              rw [show t + (d + 1) = t + d + 1 by omega]
              omega
          exact hdec_all d
        obtain ⟨M, hMs, hM⟩ := ih (s + 1) (by omega)
        exact ⟨M, by omega, hM⟩
      · refine ⟨t, Nat.le_refl _, fun s hs => ?_⟩
        have h1 := (hf s).1
        have h2 := (hf s).2
        have h3 := (hf (s + 1)).1
        have hok' := hok (f s) h1
        have hdec : scc (f (s + 1)) ≤ scc (f s) := by
          rw [← h2]
          cases hy : y s
          · exact hok'.1 (by rw [← hy, h2]; exact h3)
          · exact hok'.2.1 (by rw [← hy, h2]; exact h3)
        apply Classical.byContradiction
        intro hne
        exact hdrop ⟨s, hs, by omega⟩
  obtain ⟨M, hM⟩ := hstab
  let g : Graph := ⟨n, fun u b =>
    let v := step u b
    if v < n && decide (scc v = scc u) then v else n⟩
  have hwalk : Walk g y := by
    refine ⟨f, M, fun t ht => ⟨(hf t).1, ?_⟩⟩
    simp only [g, (hf t).2, (hf (t + 1)).1, hM t ht, decide_true, Bool.and_self, ite_true]
  have hone : ∀ u < g.n, one g u = true := by
    intro u hu
    simp only [one, g, Bool.or_eq_true, decide_eq_true_eq]
    apply Classical.byContradiction
    intro hboth
    have h0 : ¬(n ≤ if step u false < n && decide (scc (step u false) = scc u) then step u false else n) :=
      fun h => hboth (Or.inl h)
    have h1 : ¬(n ≤ if step u true < n && decide (scc (step u true) = scc u) then step u true else n) :=
      fun h => hboth (Or.inr h)
    have hc0 : step u false < n ∧ scc (step u false) = scc u := by
      apply Classical.byContradiction
      intro hc
      have hfl : (decide (step u false < n) && decide (scc (step u false) = scc u)) = false := by
        cases hlt : decide (step u false < n) <;> cases heq : decide (scc (step u false) = scc u)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨of_decide_eq_true hlt, of_decide_eq_true heq⟩ hc
      simp only [hfl, Bool.false_eq_true, ite_false] at h0
      exact h0 (Nat.le_refl n)
    have hc1 : step u true < n ∧ scc (step u true) = scc u := by
      apply Classical.byContradiction
      intro hc
      have hfl : (decide (step u true < n) && decide (scc (step u true) = scc u)) = false := by
        cases hlt : decide (step u true < n) <;> cases heq : decide (scc (step u true) = scc u)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨of_decide_eq_true hlt, of_decide_eq_true heq⟩ hc
      simp only [hfl, Bool.false_eq_true, ite_false] at h1
      exact h1 (Nat.le_refl n)
    exact (hok u hu).2.2 ⟨hc0.1, hc0.2, hc1.1, hc1.2⟩
  exact periodic hone hwalk

private theorem winBits_shift_step (y : Nat → Bool) (m t : Nat) (hm : 1 ≤ m) :
    let u := winBits y t (m - 1)
    let w := if y (t + (m - 1)) then u ||| (1 <<< (m - 1)) else u
    w = winBits y t m ∧ w >>> 1 = winBits y (t + 1) (m - 1) := by
  have hw : (if y (t + (m - 1)) then winBits y t (m - 1) ||| (1 <<< (m - 1)) else winBits y t (m - 1)) =
      winBits y t m := by
    have hm1 : m = (m - 1) + 1 := by omega
    have hwin_eq : winBits y t m = winBits y t ((m - 1) + 1) := by rw [← hm1]
    rw [hwin_eq, winBits]
    cases y (t + (m - 1))
    · simp [Nat.zero_shiftLeft]
    · simp
  refine ⟨hw, ?_⟩
  rw [hw]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight]
  by_cases hj : j < m - 1
  · rw [testBit_winBits y t m (1 + j) (by omega),
        testBit_winBits y (t + 1) (m - 1) j hj,
        show t + (1 + j) = t + 1 + j by omega]
  · have h1 : (winBits y t m).testBit (1 + j) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (winBits_lt y t m)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : (winBits y (t + 1) (m - 1)).testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (winBits_lt y (t + 1) (m - 1))
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

/-- **Reusable even-separation SFT zero-entropy soundness bridge.**
    Whenever `checkZeroEntropySFT m sccPack sccBits = true` (`m ≥ 1`), every bi-infinite Rule 30
    configuration `c` with two all-white left-moving diagonals at separation `2 * m` is
    eventually temporally periodic on every lane `k : Nat`. -/
theorem weave_zero_entropy_sft_sound (m sccPack sccBits : Nat) (hm : 1 ≤ m)
    (hchk : checkZeroEntropySFT m sccPack sccBits = true)
    (c : Int → Bool) (j0 : Int)
    (h0 : ∀ t, leftDiag c j0 0 t = false)
    (h2m : ∀ t, leftDiag c j0 (2 * m) t = false) :
    ∃ N p : Nat, 0 < p ∧ ∀ k t, t ≥ N → leftDiag c j0 k (t + p) = leftDiag c j0 k t := by
  have hV := leftDiag_isWeaveStrip c j0
  let y : Nat → Bool := fun t => leftDiag c j0 1 (t + (m - 1))
  let f : Nat → Nat := fun t => winBits (leftDiag c j0 1) t (m - 1)
  let n : Nat := 1 <<< (m - 1)
  have hn : n = 2 ^ (m - 1) := by simp [n, Nat.shiftLeft_eq]
  have hf : ∀ t, f t < n ∧ sftStep m (f t) (y t) = f (t + 1) := by
    intro t
    refine ⟨by rw [hn]; exact winBits_lt _ t (m - 1), ?_⟩
    simp only [sftStep, f, y]
    have hsh := winBits_shift_step (leftDiag c j0 1) m t hm
    dsimp only at hsh
    rw [hsh.1]
    have hev := (evalVAll_sound (leftDiag c j0) hV h0 m t hm).1
    rw [hev, h2m t]
    simpa [hsh.1] using hsh.2
  let mask := (1 <<< sccBits) - 1
  let scc (u : Nat) : Nat := (sccPack >>> (sccBits * u)) &&& mask
  have hok : ∀ u < n,
      (sftStep m u false < n → scc (sftStep m u false) ≤ scc u) ∧
      (sftStep m u true < n → scc (sftStep m u true) ≤ scc u) ∧
      ¬(sftStep m u false < n ∧ scc (sftStep m u false) = scc u ∧
        sftStep m u true < n ∧ scc (sftStep m u true) = scc u) := by
    intro u hu
    simp only [checkZeroEntropySFT, List.all_eq_true, List.mem_range] at hchk
    have h := hchk u hu
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨fun hlt => ?_, fun hlt => ?_, fun ⟨hlt0, heq0, hlt1, heq1⟩ => ?_⟩
    · have h0' := h.1.1
      have hlt' : sftStep m u false < 1 <<< (m - 1) := hlt
      simp only [hlt', ite_true] at h0'
      exact of_decide_eq_true h0'
    · have h1' := h.1.2
      have hlt' : sftStep m u true < 1 <<< (m - 1) := hlt
      simp only [hlt', ite_true] at h1'
      exact of_decide_eq_true h1'
    · have hnot := h.2
      have hlt0' : sftStep m u false < 1 <<< (m - 1) := hlt0
      have hlt1' : sftStep m u true < 1 <<< (m - 1) := hlt1
      simp only [hlt0', hlt1', decide_true, Bool.true_and] at hnot
      have hb0 : (scc (sftStep m u false) == scc u) = true := beq_iff_eq.mpr heq0
      have hb1 : (scc (sftStep m u true) == scc u) = true := beq_iff_eq.mpr heq1
      simp only [scc, mask] at hb0 hb1
      rw [hb0, hb1] at hnot
      cases hnot
  obtain ⟨N, p, hp, hper⟩ := decreasing_rank_forces_periodic n (sftStep m) scc y f hf hok
  have hper1 : ∀ t ≥ N + (m - 1), leftDiag c j0 1 (t + p) = leftDiag c j0 1 t := by
    intro t ht
    have := hper (t - (m - 1)) (by omega)
    simpa [y, show t - (m - 1) + p + (m - 1) = t + p by omega,
           show t - (m - 1) + (m - 1) = t by omega] using this
  exact ⟨N + (m - 1), p, hp, weave_all_lanes_periodic hV h0 hper1⟩

def sccPack_r2 : Nat := 0
private theorem zero_sft_r2 : checkZeroEntropySFT 1 sccPack_r2 1 = true := by decide +kernel
def sccPack_r4 : Nat := 1
private theorem zero_sft_r4 : checkZeroEntropySFT 2 sccPack_r4 2 = true := by decide +kernel
def sccPack_r6 : Nat := 1672
private theorem zero_sft_r6 : checkZeroEntropySFT 3 sccPack_r6 3 = true := by decide +kernel
def sccPack_r10 : Nat := 16489305973556061968
private theorem zero_sft_r10 : checkZeroEntropySFT 5 sccPack_r10 4 = true := by decide +kernel
def sccPack_r12 : Nat := 1318544122666246667030807768568396266606683233444
private theorem zero_sft_r12 : checkZeroEntropySFT 6 sccPack_r12 5 = true := by decide +kernel
def sccPack_r18 : Nat := 32189775719817482417742093513543498980215042230052210805470509852360475476476703254131753114614277282627258614378919533456128368026494288748690323027190890194432738305068363003778897681898494719602533387940850581528303244810653896588864645001249857447133782006335336859716460879638965203505536462975951767257621841294052558389744568160531561670443093573352871601283940930471628743822497706287461394945796827828599017518098961142994661850455825338942174882654120209906730968284917220507686583950275808037276313112828723655191342159984510024699355420744107878979289102759198657309063815190949308981557933605328208920832
private theorem zero_sft_r18 : checkZeroEntropySFT 9 sccPack_r18 8 = true := by decide +kernel
def sccPack_r20 : Nat := 13920061076145872299269183876270885087219618589544055819329485247712341859347054389056506338189854957698444919486383761679999156065649709203185009359017774621773696091005971678372504361777841125642991315748982524177011525689208660544533155954840036772198738492029100373992467527561907648879458309176251662100474574358751447041639234599115746995771935138959850638535337986788659981964391798966950503851382603055523670315968686058557312522929204442614169845932512754294406554770219333832781651117005805338881082585332708896367122960375936887410003843333260941610197263553866738066264661724952605556905913613526009364301526690702127443354211895313867654438278670804528545582044131335187257004157027710299210789621504520318270784072554844424859621433874389404603007442360941168778848906668640685705201114820733447841701848096394673784195948829215934593202574077373816143638082048359809864431213374572504468634051272629647944087259853445670245914478834099290889307154673678528647135607655327106952945951538716145163975399435857151259189011757806626071370893423208897889418908376618701718907809059442101215581319729123123948869591481540460029475512612022806763314716245263851043658757262964647706731203613839961944564845571698775371536653556329258200536443361769922107692246334427665002693577805030219111039274886143726833471442265325509547948497795949713558220929991679638848594815443674336261
private theorem zero_sft_r20 : checkZeroEntropySFT 10 sccPack_r20 9 = true := by decide +kernel

/-- **Physical zero-entropy even separations `r ∈ {2, 4, 6, 10, 12, 18, 20}`.**
    For every separation `r ∈ {2, 4, 6, 10, 12, 18, 20}`, any bi-infinite Rule 30 configuration
    with two all-white left-moving diagonals at separation `r` is eventually temporally periodic
    on every lane `k : Nat`. -/
theorem even_two_white_rays_periodic_le_20 (c : Int → Bool) (j0 : Int) (r : Nat)
    (hr : r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 10 ∨ r = 12 ∨ r = 18 ∨ r = 20)
    (h0 : ∀ t, leftDiag c j0 0 t = false)
    (hwr : ∀ t, leftDiag c j0 r t = false) :
    ∃ N p : Nat, 0 < p ∧ ∀ k t, t ≥ N → leftDiag c j0 k (t + p) = leftDiag c j0 k t := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact weave_zero_entropy_sft_sound 1 sccPack_r2 1 (by decide) zero_sft_r2 c j0 h0 hwr
  · exact weave_zero_entropy_sft_sound 2 sccPack_r4 2 (by decide) zero_sft_r4 c j0 h0 hwr
  · exact weave_zero_entropy_sft_sound 3 sccPack_r6 3 (by decide) zero_sft_r6 c j0 h0 hwr
  · exact weave_zero_entropy_sft_sound 5 sccPack_r10 4 (by decide) zero_sft_r10 c j0 h0 hwr
  · exact weave_zero_entropy_sft_sound 6 sccPack_r12 5 (by decide) zero_sft_r12 c j0 h0 hwr
  · exact weave_zero_entropy_sft_sound 9 sccPack_r18 8 (by decide) zero_sft_r18 c j0 h0 hwr
  · exact weave_zero_entropy_sft_sound 10 sccPack_r20 9 (by decide) zero_sft_r20 c j0 h0 hwr

/-! ### Separation `8`: a four-state channel with a black lane `6`, and its realization -/

def pos8_n : Nat := 4
def pos8_comp : Nat := 21537
def pos8_t0 : Nat := 16843007
def pos8_t1 : Nat := 4294902530
def pos8_state (i : Nat) : Nat := (pos8_comp >>> (4 * i)) &&& 15
def pos8_step (i : Nat) (b : Bool) : Nat := ((if b then pos8_t1 else pos8_t0) >>> (8 * i)) &&& 255

def checkBlackWall_r8 : Bool :=
  let rec go (i orM andM : Nat) : Bool :=
    match i with
    | 0 =>
      let all0 := (List.range (8 + 1)).filter (fun j => j ≥ 2 && !orM.testBit j)
      let all1 := (List.range (8 + 1)).filter (fun j => j ≥ 2 && andM.testBit j)
      all0 == [8] && all1 == [6]
    | k + 1 =>
      let u := pos8_state k
      let v0 := pos8_step k false; let v1 := pos8_step k true
      let (ok0, o0, a0) := if v0 < 4 then
        let res := evalVAll u 4
        (!res.1 && ((u >>> 1) == pos8_state v0), orM ||| res.2, andM &&& res.2)
      else (true, orM, andM)
      let (ok1, o1, a1) := if v1 < 4 then
        let w := u ||| (1 <<< 3)
        let res := evalVAll w 4
        (!res.1 && ((w >>> 1) == pos8_state v1), o0 ||| res.2, a0 &&& res.2)
      else (true, o0, a0)
      ok0 && ok1 && go k o1 a1
  go 4 0 ((1 <<< (8 + 1)) - 1)

private theorem black_wall_r8_and_plastic :
    checkBlackWall_r8 = true ∧
    (1324 ^ 3 < 1324 * 1000 ^ 2 + 1000 ^ 3 ∧ 1325 ^ 3 > 1325 * 1000 ^ 2 + 1000 ^ 3) := by
  decide +kernel

/-! Physical realization of the `r = 8` plastic-constant channel (`{10, 010}^*`) on `Rule30Realization.evol`. -/

def pos8Graph : Graph := ⟨4, pos8_step⟩
def p8c2 : List Bool := [true, false]
def p8c3 : List Bool := [false, true, false]

/-- Padovan / plastic renewal count `p(n)` of concatenations of `{10, 010}` of total length `n`. -/
def padovanCount : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => padovanCount (n + 1) + padovanCount n

/-- Explicit list of all length-`n` words formed by concatenating `{10, 010}`. -/
def padovanWords : Nat → List (List Bool)
  | 0 => [[]]
  | 1 => []
  | 2 => [p8c2]
  | n + 3 =>
    (padovanWords (n + 1)).map (p8c2 ++ ·) ++
    (padovanWords n).map (p8c3 ++ ·)

private theorem padovanWords_length (n : Nat) : (padovanWords n).length = padovanCount n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | k + 3 =>
      simp only [padovanWords, padovanCount, List.length_append, List.length_map]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private theorem padovanWords_mem_len (n : Nat) : ∀ w ∈ padovanWords n, w.length = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => intro w hw; simp [padovanWords] at hw; subst hw; rfl
    | 1 => intro w hw; simp [padovanWords] at hw
    | 2 => intro w hw; simp [padovanWords] at hw; subst hw; rfl
    | k + 3 =>
      intro w hw
      simp only [padovanWords, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · simp [p8c2, ih (k + 1) (by omega) u hu]
      · simp [p8c3, ih k (by omega) u hu]

private theorem padovanWords_nodup (n : Nat) : (padovanWords n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      simp only [padovanWords]
      have h2 : ((padovanWords (k + 1)).map (p8c2 ++ ·)).Nodup :=
        nodup_map_inj (fun _ _ h => List.append_cancel_left h) (ih (k + 1) (by omega))
      have h3 : ((padovanWords k).map (p8c3 ++ ·)).Nodup :=
        nodup_map_inj (fun _ _ h => List.append_cancel_left h) (ih k (by omega))
      have hd : ∀ w, w ∈ (padovanWords (k + 1)).map (p8c2 ++ ·) →
          w ∉ (padovanWords k).map (p8c3 ++ ·) := by
        intro w h1 h2
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨v, _, heq⟩ := List.mem_map.mp h2
        simp [p8c2, p8c3] at heq
      exact nodup_append_disj h2 h3 hd

private theorem pos8_cycles_ok :
    runWord pos8Graph 1 p8c2 = some 1 ∧ runWord pos8Graph 1 p8c3 = some 1 := by decide

private theorem padovanWords_runWord (n : Nat) :
    ∀ w ∈ padovanWords n, runWord pos8Graph 1 w = some 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => intro w hw; simp [padovanWords] at hw; subst hw; decide
    | 1 => intro w hw; simp [padovanWords] at hw
    | 2 => intro w hw; simp [padovanWords] at hw; subst hw; exact pos8_cycles_ok.1
    | k + 3 =>
      intro w hw
      simp only [padovanWords, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · rw [runWord_append pos8Graph 1 1 p8c2 u pos8_cycles_ok.1]
        exact ih (k + 1) (by omega) u hu
      · rw [runWord_append pos8Graph 1 1 p8c3 u pos8_cycles_ok.2]
        exact ih k (by omega) u hu

/-- Lane-1 sequence for `pos8` starting with the state-1 3-bit prefix `[0, 1, 0]` (`u = 2`),
    followed by `w`, followed by repeating `[1, 0]`. -/
def pos8Lane1 (w : List Bool) (t : Nat) : Bool :=
  match t with
  | 0 => false
  | 1 => true
  | 2 => false
  | k + 3 =>
    if k < w.length then w.getD k false
    else decide ((k - w.length) % 2 = 0)

/-- Bi-infinite Rule 30 configuration realizing the `r = 8` two-white-ray channel for word `w`. -/
def pos8Cfg (w : List Bool) : Int → Bool :=
  cfgOfWeave (weaveOfLane1 (pos8Lane1 w))

private theorem pos8_edge_props :
    ∀ s : Fin 4, ∀ b : Bool,
      pos8_step s.val b < 4 →
      let u := pos8_state s.val
      let w := if b then u ||| (1 <<< 3) else u
      (evalVAll w 4).1 = false ∧
      (evalVAll w 4).2.testBit 6 = true ∧
      w >>> 1 = pos8_state (pos8_step s.val b) := by
  decide +revert

private theorem pos8Cfg_realizes {w : List Bool} (hr : runWord pos8Graph 1 w = some 1) :
    (∀ t, leftDiag (pos8Cfg w) 0 0 t = false) ∧
    (∀ t, leftDiag (pos8Cfg w) 0 8 t = false) ∧
    (∀ t, leftDiag (pos8Cfg w) 0 6 t = true) ∧
    (List.range w.length).map (fun i => leftDiag (pos8Cfg w) 0 1 (i + 3)) = w := by
  let V := weaveOfLane1 (pos8Lane1 w)
  have hV : IsWeaveStrip V := fun _ _ => rfl
  have hdiag : ∀ r t, leftDiag (pos8Cfg w) 0 r t = V r t :=
    fun r t => leftDiag_cfgOfWeave V hV t r
  obtain ⟨f0, hf0_0, hf0_len, hf0_step⟩ := runWord_trace hr
  -- Extend trace f0 by repeating cycle [true, false] (1 -> 3 -> 1)
  let f (t : Nat) : Nat :=
    if t < w.length then f0 t
    else if (t - w.length) % 2 = 0 then 1 else 3
  have hf : ∀ t, f t < 4 ∧ pos8_step (f t) (pos8Lane1 w (t + 3)) = f (t + 1) := by
    intro t
    by_cases hlt : t < w.length
    · have hbit : pos8Lane1 w (t + 3) = w.getD t true := by
        simp only [pos8Lane1, hlt, ite_true, List.getD]
        have hsome : w[t]? = some w[t] := List.getElem?_eq_getElem hlt
        simp [hsome]
      simp only [f, hlt, ite_true]
      refine ⟨(hf0_step t hlt).1, ?_⟩
      rw [hbit]
      by_cases hlt1 : t + 1 < w.length
      · simp only [hlt1, ite_true]; exact (hf0_step t hlt).2
      · simp only [hlt1, ite_false]
        have heq : t + 1 = w.length := by omega
        rw [heq, Nat.sub_self]
        simp only [Nat.zero_mod, ite_true]
        rw [← hf0_len, ← heq]
        exact (hf0_step t hlt).2
    · have hge : ¬(t + 1 < w.length) := by omega
      simp only [f, pos8Lane1, hlt, hge, ite_false]
      by_cases hev : (t - w.length) % 2 = 0
      · have hne : (t + 1 - w.length) % 2 ≠ 0 := by omega
        simp only [hev, ite_true, hne, ite_false]
        decide
      · have hev1 : (t + 1 - w.length) % 2 = 0 := by omega
        simp only [hev, ite_false, hev1, ite_true]
        decide
  have hwin : ∀ t, winBits (pos8Lane1 w) t 3 = pos8_state (f t) := by
    intro t
    induction t with
    | zero =>
      have hwb0 : winBits (pos8Lane1 w) 0 3 = 2 := by
        simp [winBits, pos8Lane1]
      rw [hwb0]
      by_cases h0 : 0 < w.length
      · simp only [f, h0, ite_true, hf0_0]; decide
      · have hz : 0 - w.length = 0 := Nat.zero_sub w.length
        simp only [f, h0, ite_false, hz]; decide
    | succ t ih =>
      have hsh := winBits_shift_step (pos8Lane1 w) 4 t (by decide)
      dsimp only at hsh
      have hft := (hf t).1
      have hst := (hf t).2
      have hprop := pos8_edge_props ⟨f t, hft⟩ (pos8Lane1 w (t + 3)) (by rw [hst]; exact (hf (t + 1)).1)
      dsimp only at hprop
      rw [← hsh.2, ih, hprop.2.2, hst]
  have hlanes : ∀ t, V 8 t = false ∧ V 6 t = true := by
    intro t
    have hsh := winBits_shift_step (pos8Lane1 w) 4 t (by decide)
    dsimp only at hsh
    have hft := (hf t).1
    have hst := (hf t).2
    have hprop := pos8_edge_props ⟨f t, hft⟩ (pos8Lane1 w (t + 3)) (by rw [hst]; exact (hf (t + 1)).1)
    dsimp only at hprop
    have hev := evalVAll_sound V hV (fun _ => rfl) 4 t (by decide)
    have hwb : winBits (pos8Lane1 w) t 4 =
        (if pos8Lane1 w (t + 3) then pos8_state (f t) ||| (1 <<< 3) else pos8_state (f t)) := by
      rw [← hsh.1, hwin t]
    have hV1 : V 1 = pos8Lane1 w := rfl
    rw [hV1, hwb] at hev
    exact ⟨hev.1.symm.trans hprop.1, (hev.2 6 (by decide) (by decide)).symm.trans hprop.2.1⟩
  refine ⟨fun t => by rw [hdiag 0 t]; rfl,
          fun t => by rw [hdiag 8 t]; exact (hlanes t).1,
          fun t => by rw [hdiag 6 t]; exact (hlanes t).2, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [hdiag 1 (i + 3)]
    change pos8Lane1 w (i + 3) = w[i]
    simp only [pos8Lane1, h2, ite_true, List.getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **Two white rays at separation `8` carry a plastic-constant channel.** For every `n` there
    are `padovanCount n` distinct words `w` of length `n` (the concatenations of `10` and `010`),
    and each is read on lane `1` at times `3, …, n + 2` of the configuration `pos8Cfg w`, whose
    left-moving diagonals `0` and `8` are white at every time and whose diagonal `6` is black at
    every time. `padovanCount (n + 3) = padovanCount (n + 1) + padovanCount n`, so the count grows
    like `ρ^n` with `ρ^3 = ρ + 1`, `1.324 < ρ < 1.325`. The lane-`1` words of configurations with
    two white rays at separation `8` therefore have positive entropy, unlike the separations of
    `odd_two_white_rays_periodic` and `even_two_white_rays_periodic_le_20`. -/
theorem two_white_rays_r8_plastic :
    (1324 ^ 3 < 1324 * 1000 ^ 2 + 1000 ^ 3 ∧ 1325 ^ 3 > 1325 * 1000 ^ 2 + 1000 ^ 3) ∧
    (∀ n, padovanCount (n + 3) = padovanCount (n + 1) + padovanCount n) ∧
    (∀ n, (padovanWords n).Nodup ∧ (padovanWords n).length = padovanCount n ∧
      ∀ w ∈ padovanWords n,
        (∀ t, leftDiag (pos8Cfg w) 0 0 t = false) ∧
        (∀ t, leftDiag (pos8Cfg w) 0 8 t = false) ∧
        (∀ t, leftDiag (pos8Cfg w) 0 6 t = true) ∧
        (List.range n).map (fun i => leftDiag (pos8Cfg w) 0 1 (i + 3)) = w) := by
  refine ⟨black_wall_r8_and_plastic.2, fun _ => rfl, fun n => ⟨padovanWords_nodup n, padovanWords_length n, fun w hw => ?_⟩⟩
  have hlen := padovanWords_mem_len n w hw
  have hrun := padovanWords_runWord n w hw
  have hreal := pos8Cfg_realizes hrun
  exact ⟨hreal.1, hreal.2.1, hreal.2.2.1, by rw [← hlen]; exact hreal.2.2.2⟩

end Ruliology.CellularAutomata.Rule30RayEntropyAndDryCollapse
