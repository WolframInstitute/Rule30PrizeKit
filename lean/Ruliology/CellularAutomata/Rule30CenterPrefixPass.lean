module

public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Rule 30: one left-to-right pass over the initial row emits the center prefix

A **single-pass center-prefix transducer**. Read the initial row once, left to right, over the
fixed window `[-T, T]` (`2 T + 1` cells), and emit `evol x 0 0, evol x 1 0, …, evol x T 0` as you
go, holding two diagonals of `T + 1` bits. Both the input window and the output length are indexed
by the same `T`: the pass does not widen its input as it goes, and it does not move its site.

* `sweep`: the pass (`sweepGo`, `step`). It reads the cells at positions `-T, …, T` in that order
  and emits the value at time `t` when it reads position `t`.
* `sweep_eq_center`: **the pass is correct.** For any row with no black cell left of `-T`, the
  emitted list is `[evol x 0 0, …, evol x T 0]`. The seed gives the center column
  (`sweep_seed_eq_center`).
* `sweep_state_size`: the pass holds `2 (T + 1)` bits. `sweep_out_length`: it emits `T + 1` cells
  from `2 T + 1` inputs.
* `sweep_out_after`: after `k` steps the emitted list is the prefix of length `k - T`, so the value
  at time `t` is emitted exactly when the pass reads position `t`.
* `no_prefix_reader`: **the window is necessary.** No function of the cells at `-T, …, t - 1`
  determines the value at time `t` (`center_not_determined_by_prefix`). A one-way pass whose `j`-th
  output depends only on its first `j` inputs therefore cannot emit the value at time `t` before it
  has read position `t`; it needs `t + T + 1` cells in hand for `evol x t 0`, and all `2 T + 1` for
  the last output.
* `pass_beats_per_cell`: the one-pass route costs `2 T + 1` reads for the whole prefix, against
  `(T + 1) ^ 2` for reading one cell at a time from the widening windows `[-t, t]`.

**Method.** `evol x t p` depends only on the initial cells `[p - t, p + t]`
(`Rule30LightCone.evol_window`). The pass keeps the two most recent *diagonals* of the light cone:
after reading position `q`, entry `t` of the newer one is `evol x t (q - t)`. Entry `t + 1` of the
next diagonal is `rule` of entry `t` of both older diagonals and entry `t` of the new one
(`diagNext`), so the new diagonal is one left-to-right scan of the old two, and its entry `t` is
final once position `t` has been read.

**Relation to the catalog.** This is the streaming form of the locality facts of
`Rule30LightCone`: the block tree there evaluates one cell from a row that widens with the time it
asks for (`center_eq_root`); the pass here evaluates the whole prefix from one row of fixed width,
in one pass. `Rule30Diagonals` reads the pattern along the two edges of the cone (`R`, `D`); the
pass carries diagonals *across* the cone, indexed by time.

**What is not claimed.** Nothing here bears on Problems 1, 2 or 3: the pass computes the column, it
does not bound its period, its density or the effort of computing one of its cells. No lower bound
on the state of an arbitrary pass is proved; `no_prefix_reader` bounds the *input* a pass must have
read, not its memory.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30CenterPrefixPass

open Rule30Jen (rule)
open Rule30Realization (evol)

/-! ## 1. The scan that builds the next diagonal -/

/-- The next diagonal from the two previous ones, paired entry by entry: entry `0` is the cell just
read, entry `t + 1` is `rule` of the two older entries `t` and the new entry `t`. -/
def diagNext (b : Bool) : List (Bool × Bool) → List Bool
  | [] => [b]
  | (a, c) :: rest => b :: diagNext (rule a c b) rest

/-- The next diagonal has one entry more than the list it is built from. -/
theorem diagNext_length (b : Bool) (l : List (Bool × Bool)) :
    (diagNext b l).length = l.length + 1 := by
  induction l generalizing b with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, c⟩ := p
    simp only [diagNext, List.length_cons]
    rw [ih (rule a c b)]

/-- Entry `0` of the next diagonal is the cell just read. -/
theorem diagNext_zero (b : Bool) (l : List (Bool × Bool)) : (diagNext b l)[0]? = some b := by
  cases l with
  | nil => rfl
  | cons p rest =>
    obtain ⟨a, c⟩ := p
    rfl

/-- The scan advances by the local rule: entry `t + 1` of the next diagonal is `rule` of entry `t`
of both older diagonals and entry `t` of the next one. -/
theorem diagNext_succ (b : Bool) (l : List (Bool × Bool)) (t : Nat) {a c d : Bool}
    (hl : l[t]? = some (a, c)) (hd : (diagNext b l)[t]? = some d) :
    (diagNext b l)[t + 1]? = some (rule a c d) := by
  induction l generalizing b d t with
  | nil => simp at hl
  | cons p rest ih =>
    obtain ⟨a', c'⟩ := p
    cases t with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      simp only [diagNext, List.getElem?_cons_zero, Option.some.injEq] at hd ⊢
      rw [hd, List.getElem?_cons_succ, diagNext_zero]
    | succ t =>
      rw [List.getElem?_cons_succ] at hl
      simp only [diagNext, List.getElem?_cons_succ] at hd ⊢
      exact ih (rule a' c' b) t (d := d) hl hd

/-! ## 2. The pass -/

/-- The state of the pass: the two most recent diagonals of the light cone, and the emitted cells,
most recent first. -/
structure Sweep where
  /-- Entry `t` is the cell at time `t` on the diagonal just read. -/
  prev1 : List Bool
  /-- Entry `t` is the cell at time `t` on the diagonal read before it. -/
  prev2 : List Bool
  /-- The emitted cells, most recent first. -/
  out : List Bool

/-- The state before reading anything: both diagonals white. -/
def init (T : Nat) : Sweep :=
  { prev1 := List.replicate (T + 1) false, prev2 := List.replicate (T + 1) false, out := [] }

/-- Read the cell at position `p`: build the next diagonal, and emit its entry `p` when `0 ≤ p`,
which is `evol x p 0`. -/
def step (x : Int → Bool) (T : Nat) (p : Int) (s : Sweep) : Sweep :=
  { prev1 := (diagNext (x p) (s.prev2.zip s.prev1)).take (T + 1)
    prev2 := s.prev1
    out := if 0 ≤ p then
      ((diagNext (x p) (s.prev2.zip s.prev1)).take (T + 1)).getD p.toNat false :: s.out
      else s.out }

/-- `n` more steps from step index `k`: step `k` reads position `k - T`. -/
def sweepGo (x : Int → Bool) (T : Nat) : Nat → Nat → Sweep → Sweep
  | 0, _, s => s
  | n + 1, k, s => sweepGo x T n (k + 1) (step x T ((k : Int) - (T : Int)) s)

/-- The pass: `2 T + 1` steps from the initial state, over the window `[-T, T]`. -/
def sweep (T : Nat) (x : Int → Bool) : List Bool :=
  (sweepGo x T (2 * T + 1) 0 (init T)).out.reverse

/-! ## 3. Correctness -/

/-- The cells the pass has emitted after `k` steps, most recent first. -/
def emitted (T : Nat) (x : Int → Bool) (k : Nat) : List Bool :=
  if T ≤ k then ((List.range (k - T)).map (fun t => evol x t 0)).reverse else []

/-- A row with no black cell left of `-T` is white on every cell whose light cone lies there. -/
theorem evol_eq_false_of_left_white {x : Int → Bool} {T : Nat}
    (hx : ∀ p : Int, p < -(T : Int) → x p = false) :
    ∀ (t : Nat) (p : Int), p + (t : Int) < -(T : Int) → evol x t p = false := by
  intro t
  induction t with
  | zero =>
    intro p hp
    exact hx p (by simpa using hp)
  | succ t ih =>
    intro p hp
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = false
    rw [ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]
    rfl

/-- **The state invariant.** After `k` steps the pass holds the two most recent diagonals of the
light cone — entry `t` is `evol x t (q - 1 - t)` and `evol x t (q - 2 - t)` for `q = k - T`, the
position it reads next — and it has emitted the prefix of length `k - T`. -/
def Inv (T : Nat) (x : Int → Bool) (k : Nat) (s : Sweep) : Prop :=
  s.prev1.length = T + 1 ∧
  s.prev2.length = T + 1 ∧
  (∀ t, t ≤ T → s.prev1[t]? = some (evol x t ((k : Int) - (T : Int) - 1 - (t : Int)))) ∧
  (∀ t, t ≤ T → s.prev2[t]? = some (evol x t ((k : Int) - (T : Int) - 2 - (t : Int)))) ∧
  s.out = emitted T x k

/-- The initial state satisfies the invariant. -/
theorem init_inv (T : Nat) (x : Int → Bool) (hx : ∀ p : Int, p < -(T : Int) → x p = false) :
    Inv T x 0 (init T) := by
  refine ⟨by simp [init], by simp [init], ?_, ?_, by simp [init, emitted]⟩
  · intro t ht
    have hp : ((0 : Int) - (T : Int) - 1 - (t : Int)) + (t : Int) < -(T : Int) := by omega
    have h := evol_eq_false_of_left_white hx t ((0 : Int) - (T : Int) - 1 - (t : Int)) hp
    rw [show (init T).prev1 = List.replicate (T + 1) false from rfl, List.getElem?_replicate,
      ite_eq_left (show t < T + 1 by omega), Option.some.injEq]
    exact h.symm
  · intro t ht
    have hp : ((0 : Int) - (T : Int) - 2 - (t : Int)) + (t : Int) < -(T : Int) := by omega
    have h := evol_eq_false_of_left_white hx t ((0 : Int) - (T : Int) - 2 - (t : Int)) hp
    rw [show (init T).prev2 = List.replicate (T + 1) false from rfl, List.getElem?_replicate,
      ite_eq_left (show t < T + 1 by omega), Option.some.injEq]
    exact h.symm

/-- **The next diagonal is the light cone's next diagonal.** -/
theorem diagNext_entry (T : Nat) (x : Int → Bool) {p : Int} {s : Sweep}
    (h1 : ∀ t, t ≤ T → s.prev1[t]? = some (evol x t (p - 1 - (t : Int))))
    (h2 : ∀ t, t ≤ T → s.prev2[t]? = some (evol x t (p - 2 - (t : Int)))) :
    ∀ t, t ≤ T → (diagNext (x p) (s.prev2.zip s.prev1))[t]? = some (evol x t (p - (t : Int))) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [diagNext_zero]
    show some (x p) = some (evol x 0 (p - (0 : Int)))
    rw [show p - (0 : Int) = p by omega]
    rfl
  | succ t ih =>
    intro ht
    have ht' : t ≤ T := by omega
    have hz : (s.prev2.zip s.prev1)[t]? =
        some (evol x t (p - 2 - (t : Int)), evol x t (p - 1 - (t : Int))) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨h2 t ht', h1 t ht'⟩
    have hs := diagNext_succ (x p) (s.prev2.zip s.prev1) t hz (ih ht')
    rw [hs]
    congr 1
    have e1 : p - 2 - (t : Int) = (p - (t : Int)) - 1 - 1 := by omega
    have e2 : p - 1 - (t : Int) = (p - (t : Int)) - 1 := by omega
    have e3 : p - (((t + 1 : Nat)) : Int) = (p - (t : Int)) - 1 := by omega
    rw [e1, e2, e3]
    rw [show evol x (t + 1) ((p - (t : Int)) - 1) =
      rule (evol x t ((p - (t : Int)) - 1 - 1)) (evol x t ((p - (t : Int)) - 1))
        (evol x t ((p - (t : Int)) - 1 + 1)) from rfl]
    rw [show (p - (t : Int)) - 1 + 1 = p - (t : Int) by omega]

/-- One step preserves the invariant. -/
theorem step_inv (T : Nat) (x : Int → Bool) {k : Nat} {s : Sweep} (hk : k ≤ 2 * T)
    (h : Inv T x k s) : Inv T x (k + 1) (step x T ((k : Int) - (T : Int)) s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hzip : (s.prev2.zip s.prev1).length = T + 1 := by
    rw [List.length_zip, h1, h2, Nat.min_self]
  have hentry : ∀ t, t ≤ T →
      ((diagNext (x ((k : Int) - (T : Int))) (s.prev2.zip s.prev1)).take (T + 1))[t]? =
        some (evol x t (((k : Int) - (T : Int)) - (t : Int))) := by
    intro t ht
    rw [List.getElem?_take, ite_eq_left (show t < T + 1 by omega)]
    exact diagNext_entry T x (p := (k : Int) - (T : Int))
      (fun u hu => by rw [h3 u hu]) (fun u hu => by rw [h4 u hu]) t ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((diagNext (x ((k : Int) - (T : Int))) (s.prev2.zip s.prev1)).take (T + 1)).length = T + 1
    rw [List.length_take, diagNext_length, hzip]
    omega
  · show s.prev1.length = T + 1
    exact h1
  · intro t ht
    show ((diagNext (x ((k : Int) - (T : Int))) (s.prev2.zip s.prev1)).take (T + 1))[t]? =
      some (evol x t ((((k + 1 : Nat)) : Int) - (T : Int) - 1 - (t : Int)))
    rw [show (((k + 1 : Nat)) : Int) - (T : Int) - 1 - (t : Int) =
      ((k : Int) - (T : Int)) - (t : Int) by omega]
    exact hentry t ht
  · intro t ht
    show s.prev1[t]? =
      some (evol x t ((((k + 1 : Nat)) : Int) - (T : Int) - 2 - (t : Int)))
    rw [show (((k + 1 : Nat)) : Int) - (T : Int) - 2 - (t : Int) =
      ((k : Int) - (T : Int)) - 1 - (t : Int) by omega]
    exact h3 t ht
  · show (if 0 ≤ (k : Int) - (T : Int) then
        ((diagNext (x ((k : Int) - (T : Int))) (s.prev2.zip s.prev1)).take (T + 1)).getD
          ((k : Int) - (T : Int)).toNat false :: s.out
      else s.out) = emitted T x (k + 1)
    rw [h5]
    by_cases hk' : T ≤ k
    · have hp : (0 : Int) ≤ (k : Int) - (T : Int) := by
        have : (T : Int) ≤ (k : Int) := by exact_mod_cast hk'
        omega
      rw [ite_eq_left hp]
      have hidx : ((k : Int) - (T : Int)).toNat = k - T := by
        have hcast : ((((k : Int) - (T : Int)).toNat) : Int) = (k : Int) - (T : Int) :=
          Int.toNat_of_nonneg hp
        omega
      have hsub : (((k - T : Nat)) : Int) = (k : Int) - (T : Int) := by
        have h' := Int.toNat_of_nonneg hp
        rw [hidx] at h'
        exact h'
      have hval : ((diagNext (x ((k : Int) - (T : Int))) (s.prev2.zip s.prev1)).take (T + 1)).getD
          ((k : Int) - (T : Int)).toNat false = evol x (k - T) 0 := by
        rw [List.getD_eq_getElem?_getD, hidx, hentry (k - T) (by omega), hsub]
        simp
      have hTk : T ≤ k + 1 := by omega
      rw [hval, emitted, ite_eq_left hk', emitted, ite_eq_left hTk]
      have hkT : k + 1 - T = (k - T) + 1 := by omega
      rw [hkT, List.range_succ, List.map_append, List.reverse_append]
      simp
    · have hp : ¬ (0 : Int) ≤ (k : Int) - (T : Int) := by
        have hkt : k < T := by omega
        have : (k : Int) < (T : Int) := by exact_mod_cast hkt
        omega
      rw [ite_eq_right hp, emitted, ite_eq_right hk']
      by_cases hTk : T ≤ k + 1
      · rw [emitted, ite_eq_left hTk]
        rw [show k + 1 - T = 0 by omega]
        simp
      · rw [emitted, ite_eq_right hTk]

/-- The pass satisfies the invariant throughout. -/
theorem sweepGo_inv (T : Nat) (x : Int → Bool) :
    ∀ (n k : Nat) (s : Sweep), k + n ≤ 2 * T + 1 → Inv T x k s →
      Inv T x (k + n) (sweepGo x T n k s) := by
  intro n
  induction n with
  | zero =>
    intro k s _ h
    rw [Nat.add_zero]
    simpa [sweepGo] using h
  | succ n ih =>
    intro k s hk h
    have hk' : k ≤ 2 * T := by omega
    rw [show k + (n + 1) = (k + 1) + n by omega]
    exact ih (k + 1) (step x T ((k : Int) - (T : Int)) s) (by omega) (step_inv T x hk' h)

/-- **The pass is correct.** One left-to-right pass over the cells `-T, …, T` emits
`evol x 0 0, …, evol x T 0`, for any row with no black cell left of `-T`. -/
theorem sweep_eq_center (T : Nat) (x : Int → Bool) (hx : ∀ p : Int, p < -(T : Int) → x p = false) :
    sweep T x = (List.range (T + 1)).map (fun t => evol x t 0) := by
  have h := sweepGo_inv T x (2 * T + 1) 0 (init T) (by omega) (init_inv T x hx)
  have hout : (sweepGo x T (2 * T + 1) 0 (init T)).out =
      ((List.range (T + 1)).map (fun t => evol x t 0)).reverse := by
    have h1 := h.2.2.2.2
    simp only [Nat.zero_add] at h1
    rw [h1, emitted, ite_eq_left (show T ≤ 2 * T + 1 by omega)]
    rw [show 2 * T + 1 - T = T + 1 by omega]
  rw [sweep, hout, List.reverse_reverse]

/-- The seed is white left of `-T`. -/
theorem seed_left_white (T : Nat) :
    ∀ p : Int, p < -(T : Int) → Rule30Realization.seed p = false := by
  intro p hp
  have : p ≠ 0 := by omega
  simp [Rule30Realization.seed, this]

/-- **The seed: the pass emits the center column prefix.** -/
theorem sweep_seed_eq_center (T : Nat) :
    sweep T Rule30Realization.seed = (List.range (T + 1)).map Rule30Prize.center := by
  rw [sweep_eq_center T _ (seed_left_white T)]
  congr 1
  funext t
  rw [Rule30Prize.center, ← Rule30Realization.evol_seed]

/-! ## 4. Cost: `2 T + 1` cells read, `T + 1` emitted, `2 (T + 1)` bits held -/

/-- The pass holds two diagonals of `T + 1` bits after any `k ≤ 2 T + 1` steps. -/
theorem sweep_state_size (T : Nat) (x : Int → Bool)
    (hx : ∀ p : Int, p < -(T : Int) → x p = false) {k : Nat} (hk : k ≤ 2 * T + 1) :
    (sweepGo x T k 0 (init T)).prev1.length + (sweepGo x T k 0 (init T)).prev2.length =
      2 * (T + 1) := by
  have h := sweepGo_inv T x k 0 (init T) (by omega) (init_inv T x hx)
  rw [h.1, h.2.1]
  omega

/-- The pass emits `T + 1` cells from `2 T + 1` inputs. -/
theorem sweep_out_length (T : Nat) (x : Int → Bool)
    (hx : ∀ p : Int, p < -(T : Int) → x p = false) : (sweep T x).length = T + 1 := by
  rw [sweep_eq_center T x hx, List.length_map, List.length_range]

/-- After `k` steps the pass has emitted the prefix of length `k - T`: the value at time `t` is
emitted at step `T + t`, the step that reads position `t`. (Reading each `c(t)` from its own
`[-t, t]` window would read `(T + 1)^2` cells; the pass reads `2 T + 1`.) -/
theorem sweep_out_after (T : Nat) (x : Int → Bool) (hx : ∀ p : Int, p < -(T : Int) → x p = false)
    {k : Nat} (hk : k ≤ 2 * T + 1) :
    (sweepGo x T k 0 (init T)).out = emitted T x k :=
  by simpa using (sweepGo_inv T x k 0 (init T) (by omega) (init_inv T x hx)).2.2.2.2

/-! ## 5. The window is necessary, and `2^T` states are required -/

/-- A single black cell at `s` reproduces the seed pattern, translated. -/
theorem evol_single (t : Nat) (s : Int) :
    evol (fun p => decide (p = s)) t 0 = Rule30Jen.cell t (-s) := by
  have hshift := Rule30ZeroBoundaryBarriers.evol_shift_all
    (x := Rule30Realization.seed) (x' := fun p => decide (p = s)) (d := s)
    (fun p => by
      have hiff : (p + s = s) ↔ (p = 0) := by omega
      simp [Rule30Realization.seed, hiff]) t (-s)
  rw [show -s + s = 0 by omega] at hshift
  rw [hshift, Rule30Realization.evol_seed]

/-- **Two rows agree below `t` yet differ at the center at time `t`.** The all-white row and the
row with one black cell at `t` agree on every position below `t`; their values at time `t` are
`false` and `true`. -/
theorem center_not_determined_by_prefix (T t : Nat) :
    ∃ x x' : Int → Bool,
      (∀ p : Int, p < -(T : Int) → x p = false ∧ x' p = false) ∧
      (∀ p : Int, p < (t : Int) → x p = x' p) ∧
      evol x t 0 ≠ evol x' t 0 := by
  refine ⟨fun _ => false, fun p => decide (p = (t : Int)), ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨rfl, ?_⟩
    have : p ≠ (t : Int) := by omega
    simp [this]
  · intro p hp
    have : p ≠ (t : Int) := by omega
    simp [this]
  · rw [Rule30LightCone.evol_const_false, evol_single, Rule30Jen.cell_left_edge]
    simp

/-- **No function of the cells `-T, …, t - 1` computes the value at time `t`.** A one-way pass
whose `j`-th output depends only on its first `j` inputs therefore cannot emit `evol x t 0` before
it has read position `t`. -/
theorem no_prefix_reader (T t : Nat) (ht : t ≤ T) (F : List Bool → Bool) :
    ¬ ∀ x : Int → Bool, (∀ p : Int, p < -(T : Int) → x p = false) →
        F ((List.range (t + T)).map (fun i : Nat => x ((i : Int) - (T : Int)))) = evol x t 0 := by
  intro hF
  have htT : t ≤ T := ht
  obtain ⟨x, x', hleft, hagree, hdiff⟩ := center_not_determined_by_prefix T t
  have hx : ∀ p : Int, p < -(T : Int) → x p = false := fun p hp => (hleft p hp).1
  have hx' : ∀ p : Int, p < -(T : Int) → x' p = false := fun p hp => (hleft p hp).2
  have hsame : (List.range (t + T)).map (fun i : Nat => x ((i : Int) - (T : Int))) =
      (List.range (t + T)).map (fun i : Nat => x' ((i : Int) - (T : Int))) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    exact hagree _ (by omega)
  have h1 := hF x hx
  rw [hsame, hF x' hx'] at h1
  exact hdiff h1.symm

/-- Left-permutivity of `evol`: if `x` and `x'` agree on `[-m + 1, ∞)` and differ at `-m` (`m ≥ 1`),
then `evol x m 0 ≠ evol x' m 0`. -/
private theorem evol_ne_of_right_agree {x x' : Int → Bool} :
    ∀ (m : Nat) (p : Int), (∀ q : Int, p < q → x q = x' q) → x p ≠ x' p →
      evol x m (p + (m : Int)) ≠ evol x' m (p + (m : Int))
  | 0, p, _, hne => by simpa [evol] using hne
  | m + 1, p, hright, hne => by
    have ih := evol_ne_of_right_agree m p hright hne
    have h1 : evol x m (p + (m : Int) + 1) = evol x' m (p + (m : Int) + 1) := by
      apply Rule30LightCone.evol_window
      intro q hq _
      exact hright q (by omega)
    have h2 : evol x m (p + (m : Int) + 2) = evol x' m (p + (m : Int) + 2) := by
      apply Rule30LightCone.evol_window
      intro q hq _
      exact hright q (by omega)
    rw [show p + ((m + 1 : Nat) : Int) = p + (m : Int) + 1 by omega]
    dsimp only [evol]
    rw [show p + (m : Int) + 1 - 1 = p + (m : Int) by omega,
        show p + (m : Int) + 1 + 1 = p + (m : Int) + 2 by omega, h1, h2]
    intro heq
    apply ih
    revert heq
    cases evol x m (p + (m : Int)) <;> cases evol x' m (p + (m : Int)) <;>
      cases evol x' m (p + (m : Int) + 1) <;> cases evol x' m (p + (m : Int) + 2) <;>
      simp [rule]

private def allFuns : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allFuns n).map (fun f i => if h : i.val < n then f ⟨i.val, h⟩ else false) ++
    (allFuns n).map (fun f i => if h : i.val < n then f ⟨i.val, h⟩ else true)

/-- **Lower bound on arbitrary streaming position-dependent one-way passes:**
any streaming pass with state space `Fin S`, position-dependent transition
`step : Nat → Fin S → Bool → Fin S`, and on-the-fly output `emit : Nat → Fin S → Bool`
that emits `evol x t 0` at step `T + t` (after reading `x(-T..t)`, without storing the
output) must have `2 ^ T ≤ S` (`T` bits of memory). By left-permutivity, fixing the right
half `[0, T]` makes `c(1..T)` injective on the `2^T` left halves `[-T, -1]`, so the
state reached after reading `[-T, -1]` must distinguish all `2^T` left halves. -/
theorem one_way_pass_states_ge {T S : Nat}
    (step : Nat → Fin S → Bool → Fin S) (start : Fin S)
    (emit : Nat → Fin S → Bool)
    (hcorr : ∀ x : Int → Bool, (∀ p : Int, p < -(T : Int) → x p = false) →
      ∀ t : Fin (T + 1),
        emit (T + t.1)
          (List.foldl (fun s i => step i s (x (Int.ofNat i - (T : Int))))
            start (List.range (T + t.1 + 1))) = evol x t.1 0) :
    2 ^ T ≤ S := by
  let enc (f : Fin T → Bool) : Int → Bool := fun p =>
    if h : 0 ≤ -(p + 1) ∧ (-(p + 1)).toNat < T then f ⟨(-(p + 1)).toNat, h.2⟩ else false
  let run (f : Fin T → Bool) (k : Nat) : Fin S :=
    List.foldl (fun s i => step i s (enc f (Int.ofNat i - (T : Int)))) start (List.range k)
  let stateAfterLeft (f : Fin T → Bool) : Fin S := run f T
  have hex_least : ∀ (n : Nat) (f g : Fin n → Bool), f ≠ g →
      ∃ m : Nat, ∃ hm : m < n, f ⟨m, hm⟩ ≠ g ⟨m, hm⟩ ∧
        ∀ k < m, ∀ hk : k < n, f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro n
    induction n with
    | zero =>
      intro f g hne
      exfalso; apply hne; funext i; exact Fin.elim0 i
    | succ n ih =>
      intro f g hne
      let f' : Fin n → Bool := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let g' : Fin n → Bool := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      by_cases h' : f' = g'
      · refine ⟨n, Nat.lt_succ_self n, ?_, fun k hk _ => ?_⟩
        · intro heq
          apply hne; funext i
          by_cases hi : i.val < n
          · exact congrFun h' ⟨i.val, hi⟩
          · have hi2 := i.isLt
            have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
            rw [this, heq]
        · exact congrFun h' ⟨k, hk⟩
      · obtain ⟨m, hm, hm_ne, hm_min⟩ := ih f' g' h'
        exact ⟨m, Nat.lt_succ_of_lt hm, hm_ne, fun k hk _ => hm_min k hk (by omega)⟩
  have hinj : Function.Injective stateAfterLeft := by
    intro f g hfg
    apply Classical.byContradiction
    intro hne
    obtain ⟨m, hm_lt, hm_ne, hm_min⟩ := hex_least T f g hne
    have hagree : ∀ q : Int, -((m + 1 : Nat) : Int) < q → enc f q = enc g q := by
      intro q hq
      dsimp only [enc]
      by_cases hq' : 0 ≤ -(q + 1) ∧ (-(q + 1)).toNat < T
      · rw [dif_pos hq', dif_pos hq']
        have hq0 : 0 ≤ -(q + 1) := hq'.1
        have hq1 : (-(q + 1)).toNat < m := (Int.toNat_lt hq0).mpr (by
          rw [Int.natCast_succ] at hq; omega)
        exact hm_min (-(q + 1)).toNat hq1 hq'.2
      · rw [dif_neg hq', dif_neg hq']
    have hdiff_pt : enc f (-((m + 1 : Nat) : Int)) ≠ enc g (-((m + 1 : Nat) : Int)) := by
      dsimp only [enc]
      have hcond : 0 ≤ -(-((m + 1 : Nat) : Int) + 1) ∧
          (-(-((m + 1 : Nat) : Int) + 1)).toNat < T := by omega
      rw [dif_pos hcond, dif_pos hcond]
      have hid : (⟨(-(-((m + 1 : Nat) : Int) + 1)).toNat, hcond.2⟩ : Fin T) = ⟨m, hm_lt⟩ := by
        apply Fin.ext
        dsimp
        have h1 : -(-((m + 1 : Nat) : Int) + 1) = (m : Int) := by
          rw [Int.natCast_succ]; omega
        simp only [Int.natCast_succ] at h1 ⊢
        rw [h1]; rfl
      rw [hid]
      exact hm_ne
    have hevol_ne := evol_ne_of_right_agree (m + 1) (-((m + 1 : Nat) : Int)) hagree hdiff_pt
    rw [show -((m + 1 : Nat) : Int) + ((m + 1 : Nat) : Int) = 0 by omega] at hevol_ne
    have hsame_step : run f (T + (m + 1) + 1) = run g (T + (m + 1) + 1) := by
      dsimp only [run]
      rw [show T + (m + 1) + 1 = T + (m + 2) by omega, List.range_add,
        List.foldl_append, List.foldl_append]
      change (List.map (fun x => T + x) (List.range (m + 2))).foldl
          (fun s i => step i s (enc f (Int.ofNat i - (T : Int)))) (stateAfterLeft f) =
        (List.map (fun x => T + x) (List.range (m + 2))).foldl
          (fun s i => step i s (enc g (Int.ofNat i - (T : Int)))) (stateAfterLeft g)
      rw [hfg]
      have hfold_eq : ∀ (l : List Nat) (s0 : Fin S),
          (∀ i ∈ l, T ≤ i) →
          l.foldl (fun s i => step i s (enc f (Int.ofNat i - (T : Int)))) s0 =
          l.foldl (fun s i => step i s (enc g (Int.ofNat i - (T : Int)))) s0 := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons a as ihas =>
          intro s0 ha
          have haT : T ≤ a := ha a (by simp)
          have hfa : enc f (Int.ofNat a - (T : Int)) = enc g (Int.ofNat a - (T : Int)) := by
            have hneg : ¬ (0 ≤ -(Int.ofNat a - (T : Int) + 1) ∧
                (-(Int.ofNat a - (T : Int) + 1)).toNat < T) := by
              intro h; rw [Int.ofNat_eq_coe] at h; omega
            dsimp only [enc]
            rw [dif_neg hneg, dif_neg hneg]
          simp only [List.foldl_cons, hfa]
          exact ihas _ (fun i hi => ha i (by simp [hi]))
      exact hfold_eq _ _ (fun i hi => by
        rw [List.mem_map] at hi; obtain ⟨k, _, rfl⟩ := hi; omega)
    have hf_corr := hcorr (enc f) (fun p hp => by
      have hneg : ¬ (0 ≤ -(p + 1) ∧ (-(p + 1)).toNat < T) := by omega
      dsimp only [enc]; rw [dif_neg hneg]) ⟨m + 1, by omega⟩
    have hg_corr := hcorr (enc g) (fun p hp => by
      have hneg : ¬ (0 ≤ -(p + 1) ∧ (-(p + 1)).toNat < T) := by omega
      dsimp only [enc]; rw [dif_neg hneg]) ⟨m + 1, by omega⟩
    change emit (T + (m + 1)) (run f (T + (m + 1) + 1)) = evol (enc f) (m + 1) 0 at hf_corr
    change emit (T + (m + 1)) (run g (T + (m + 1) + 1)) = evol (enc g) (m + 1) 0 at hg_corr
    rw [hsame_step] at hf_corr
    exact hevol_ne (hf_corr.symm.trans hg_corr)
  have hnodup_fin : ∀ (S : Nat) (l : List (Fin S)), l.Nodup → l.length ≤ S := by
    intro S
    induction S with
    | zero =>
      intro l _
      cases l with
      | nil => simp
      | cons x _ => exact Fin.elim0 x
    | succ S ih =>
      intro l hl
      let l' : List (Fin S) := l.filterMap fun x =>
        if h : x.val < S then some ⟨x.val, h⟩ else none
      have hl' : l'.Nodup := by
        -- filterMap of an injective partial map preserves Nodup
        induction l with
        | nil => simp [l']
        | cons a as ihas =>
          simp only [List.nodup_cons] at hl
          have ihas' := ihas hl.2
          dsimp only [l'] at ihas' ⊢
          rw [List.filterMap_cons]
          by_cases ha : a.val < S
          · rw [dif_pos ha]
            rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, ihas'⟩
            rw [List.mem_filterMap] at hmem
            obtain ⟨b, hb, hbeq⟩ := hmem
            by_cases hb' : b.val < S
            · rw [dif_pos hb'] at hbeq
              simp only [Option.some.injEq, Fin.ext_iff] at hbeq
              exact hl.1 (Fin.ext hbeq.symm ▸ hb)
            · rw [dif_neg hb'] at hbeq
              cases hbeq
          · rw [dif_neg ha]
            exact ihas'
      have hsub := ih l' hl'
      -- l.length ≤ l'.length + 1 since at most one element of l has val = S
      have hlen : l.length ≤ l'.length + 1 := by
        clear ih hl' hsub
        induction l with
        | nil => simp [l']
        | cons a as ihas =>
          simp only [List.nodup_cons] at hl
          have ihas' := ihas hl.2
          dsimp only [l'] at ihas' ⊢
          rw [List.filterMap_cons]
          by_cases ha : a.val < S
          · rw [dif_pos ha]; simp; omega
          · rw [dif_neg ha]
            have ha_eq : a.val = S := by omega
            -- no element of as can have val = S, so filterMap on as has length as.length
            have hnone : ∀ b ∈ as, b.val < S := by
              intro b hb
              have hne : b ≠ a := fun h => hl.1 (h ▸ hb)
              have : b.val ≠ a.val := fun h => hne (Fin.ext h)
              omega
            have hlen_as : (as.filterMap fun x =>
                if h : x.val < S then some (⟨x.val, h⟩ : Fin S) else none).length = as.length := by
              clear ihas ihas' hl
              induction as with
              | nil => simp
              | cons c cs ihcs =>
                have hc : c.val < S := hnone c (by simp)
                rw [List.filterMap_cons, dif_pos hc]
                simp [ihcs (fun b hb => hnone b (by simp [hb]))]
            rw [hlen_as]
            simp
      omega
  -- Build a Nodup list of length 2^T in Fin S
  have hall_len : ∀ n, (allFuns n).length = 2 ^ n := by
    intro n; induction n with
    | zero => simp [allFuns]
    | succ n ih =>
      simp [allFuns, ih, Nat.pow_succ]; omega
  have hall_nodup : ∀ n, (allFuns n).Nodup := by
    intro n; induction n with
    | zero => simp [allFuns]
    | succ n ih =>
      rw [allFuns, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.pairwise_map.mpr (ih.imp fun {a b} h heq => by
          apply h; funext (i : Fin n); have := congrFun heq ⟨i.val, by omega⟩; simpa [i.isLt] using this)
      · exact List.pairwise_map.mpr (ih.imp fun {a b} h heq => by
          apply h; funext (i : Fin n); have := congrFun heq ⟨i.val, by omega⟩; simpa [i.isLt] using this)
      · intro x hx0 y hy1 heq
        rw [List.mem_map] at hx0 hy1
        obtain ⟨f, _, rfl⟩ := hx0
        obtain ⟨g, _, rfl⟩ := hy1
        have := congrFun heq (⟨n, by omega⟩ : Fin (n + 1))
        simp at this
  have hmap_nodup : ((allFuns T).map stateAfterLeft).Nodup :=
    List.pairwise_map.mpr ((hall_nodup T).imp fun {a b} h heq => h (hinj heq))
  have hle := hnodup_fin S ((allFuns T).map stateAfterLeft) hmap_nodup
  simpa [hall_len T] using hle

end Rule30CenterPrefixPass
end Ruliology.CellularAutomata
