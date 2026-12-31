module

public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LeftUnbounded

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
/-- The row with the cells `l 0, l 1, …` at the positions `-1, -2, …` and `r 0, r 1, …` at
`0, 1, …`. -/
def join (l r : Nat → Bool) (p : Int) : Bool := if p < 0 then l (-p - 1).toNat else r p.toNat

/-- **The left half must be remembered.** Let `st` map the left halves of the rows to `S` states, and
let the state and the right half determine the center at the times `1, …, T`. Then `2 ^ T ≤ S`. -/
theorem left_half_states_ge {T S : Nat} (st : (Nat → Bool) → Fin S)
    (out : Fin S → (Nat → Bool) → Nat → Bool)
    (h : ∀ l r, (∀ i, T ≤ i → l i = false) → ∀ t, t < T →
      out (st l) r t = evol (join l r) (t + 1) 0) : 2 ^ T ≤ S := by
  refine Rule30LeftUnbounded.pigeonhole S (2 ^ T) (fun n => (st n.testBit).val)
    (fun n _ => (st _).isLt) fun n m hn hm hnm => Nat.eq_of_testBit_eq fun i => ?_
  have hs : st n.testBit = st m.testBit := Fin.ext hnm
  have white : ∀ n, n < 2 ^ T → ∀ i, T ≤ i → n.testBit i = false := fun n hn i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hi))
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < T
    · refine Classical.byContradiction fun hne => ?_
      have key := Rule30LightCone.evol_flip_leftmost (x := join n.testBit fun _ => false)
        (x' := join m.testBit fun _ => false) (i + 1) 0
        (fun q hq _ => by
          unfold join
          split
          · exact (ih _ (by omega)).symm
          · rfl)
        (by
          unfold join
          rw [ite_eq_left (by omega), ite_eq_left (by omega),
            show (-(0 - ((i + 1 : Nat) : Int)) - 1).toNat = i by omega]
          revert hne
          cases n.testBit i <;> cases m.testBit i <;> simp)
      rw [← h _ _ (white n hn) i hi, ← h _ _ (white m hm) i hi, hs] at key
      revert key
      cases out (st m.testBit) (fun _ => false) i <;> simp
    · rw [white n hn i (by omega), white m hm i (by omega)]

/-- **A one-way pass needs `T` bits.** A machine with `S` states reads the cells at `-T, …, T` from
left to right, and its state after the position `t` gives the center at time `t`. Its steps may
depend on the position. Then `2 ^ T ≤ S`. -/
theorem one_way_pass_states_ge {T S : Nat} (step : Nat → Fin S → Bool → Fin S) (start : Fin S)
    (emit : Nat → Fin S → Bool)
    (hcorr : ∀ x : Int → Bool, (∀ p : Int, p < -(T : Int) → x p = false) → ∀ t : Fin (T + 1),
      emit (T + t.1) (List.foldl (fun s i => step i s (x (Int.ofNat i - (T : Int)))) start
        (List.range (T + t.1 + 1))) = evol x t.1 0) : 2 ^ T ≤ S := by
  refine left_half_states_ge
    (fun l => (List.range T).foldl (fun s i => step i s (l (T - 1 - i))) start)
    (fun s r t => emit (T + (t + 1))
      ((List.range (t + 2)).foldl (fun s i => step (T + i) s (r i)) s))
    fun l r hl t ht => ?_
  rw [← hcorr (join l r) (fun p hp => by
    unfold join; rw [ite_eq_left (by omega)]; exact hl _ (by omega)) ⟨t + 1, by omega⟩]
  have fold : ∀ (L : List Nat) (f g : Nat → Fin S → Fin S) (s : Fin S), (∀ i ∈ L, f i = g i) →
      L.foldl (fun s i => f i s) s = L.foldl (fun s i => g i s) s := by
    intro L f g
    induction L with
    | nil => intro _ _; rfl
    | cons a L ih =>
      intro s h
      rw [List.foldl_cons, List.foldl_cons, h a List.mem_cons_self]
      exact ih _ fun i hi => h i (List.mem_cons_of_mem a hi)
  show _ = emit _ ((List.range (T + (t + 2))).foldl _ start)
  rw [show List.range (T + (t + 2)) = List.range T ++ (List.range (t + 2)).map (T + ·) from
    List.range_add, List.foldl_append, List.foldl_map]
  congr 1
  rw [fold (List.range T) (fun i s => step i s (join l r (Int.ofNat i - T)))
    (fun i s => step i s (l (T - 1 - i))) start fun i hi => by
      have := List.mem_range.1 hi
      unfold join
      rw [Int.ofNat_eq_natCast, ite_eq_left (by omega),
        show (-((i : Int) - T) - 1).toNat = T - 1 - i by omega]]
  exact (fold _ (fun i s => step (T + i) s (join l r (Int.ofNat (T + i) - T)))
    (fun i s => step (T + i) s (r i)) _ fun i _ => by
      unfold join
      rw [Int.ofNat_eq_natCast, ite_eq_right (by omega),
        show (((T + i : Nat) : Int) - T).toNat = i by omega]).symm

end Rule30CenterPrefixPass
end Ruliology.CellularAutomata
