module

public import Ruliology.CellularAutomata.Rule30AlgebraicDegree

/-!
# The Rule 30 center cell is evasive for `n ≤ 16`, although `rule30Delta 14 = 0`

A Boolean function of `m` cells is *evasive* if every decision tree that computes it reads all `m` cells on
some input. `Rule30AlgebraicDegree` shows that every decision tree computing the center cell `evol · n 0` from
the `2 n + 1` cells `x (-n), …, x n` of its cone has depth `2 n` or `2 n + 1`
(`evol_dtree_universal_two_mul_bounds`), and that the depth is `2 n + 1` whenever the signed top Fourier
coefficient `rule30Delta n`, the sum of `(-1) ^ |x| * evol x n 0` over the `2 ^ (2 n + 1)` configurations of
the cone, is not zero (`dtree_signed_fourier_evasiveness_criterion`). It evaluates `rule30Delta 1 = -2` and
`rule30Delta 2 = -4`. This module:

* evaluates `rule30Delta n` for every `n ≤ 16` (`rule30Delta_values`):
  `-1, -2, -4, -4, -4, -4, 8, -4, -20, 16, 12, -16, 116, 12, 0, 96, -280`.
  At `n = 14` the coefficient is `0`, and the criterion says nothing. (A computation outside Lean, a transfer
  matrix along the right diagonals of the cone, finds no other zero for `n ≤ 30`.)
* proves that `evol · 14 0` is evasive all the same (`evol_fourteen_evasive`), by a two-level certificate
  (`Cert`, `cert_depth`, `evasive_of_cert`): on a subcube, either the signed sum is not zero, or for every
  first query some answer leads to a certified subcube;
* concludes that the decision-tree complexity of the center cell is exactly `2 n + 1` for every `n ≤ 16`
  (`evol_center_evasive_le_sixteen`, `evol_center_decision_tree_complexity_le_sixteen`).

Why one level of signed sums fails at `n = 14`, for every `n`. The left corner enters linearly: flipping
`x (-n)` flips the cell (`corner_flip`), so the two faces of `x (-n)` have signed sums `± rule30Delta n / 2`
(`corner_halving`). The right corner obeys the eastern OR-collapse of `Rule30ConeNoiseStability`: the cell
reads `x (n - 1)` and `x n` only through `x (n - 1) || x n`. It is restated here for `evol`
(`evol_east_or_collapse`), from two independence facts proved by induction on `n` from the one-step identity
`rule a true c = !a`: if `x n` is black, `evol x n 0` does not read `x (n - 1)` (`right_corner_indep`); if
`x (n - 1)` is black, it does not read `x n` (`right_corner_indep'`). So the black faces of `x n` and of
`x (n - 1)` have signed sum `0`, and their white faces have signed sum `rule30Delta n` (`face_right_corner`,
`face_second_right`). Whenever `rule30Delta n = 0`, all six faces of `x (-n)`,
`x (n - 1)` and `x n` have signed sum `0`. The same facts give the interior formula: `rule30Delta n` is twice
the signed sum over the `2 n - 1` cells `x (-(n - 1)), …, x (n - 1)` with both corners white
(`rule30Delta_eq_interior`).

The certificate for `n = 14`. The left corner is read last (`corner_lift`). At the root every one of the cells
`-13, …, 14` is answered white. The 26 faces `x w = 0`, `-13 ≤ w ≤ 12`, have nonzero signed sums (with
`x (-14)` and `x 14` white: `15, 26, 20, -14, -58, 70, 16, 60, 28, -20, 46, 28, -76, 8, 26, -64, -38, 16, -12,
-40, 44, 62, 18, 52, 16, 16`). The faces `x 13 = 0` and `x 14 = 0` are split once more; there the same 26 sums
come back through the right-corner drops (`drop_right_corner`, `drop_second_right`), and the face
`x 13 = x 14 = 0` has signed sum `-394`.

Evaluation. A signed sum over `K ≤ 24` cells is computed on bit-sliced truth tables. Each cell of the cone
becomes a natural number of `2 ^ K` bits (`cellTab`), Rule 30 acts bitwise along a row (`stepRow`), and the
center's table is counted on the configurations of even and of odd weight by a population count in fields of
doubling width (`popc`). `fastSigned_eq` proves the result equal to `signedSubcubeSum`. Larger sums are split
into chunks of `2 ^ 24` configurations, each checked by `decide +kernel` in its own declaration (279 chunks).
The module builds in about two minutes and under 3 GB of memory, one chunk at a time (`Elab.async false`).

Prior work. The criterion is the parity argument of Rivest and Vuillemin (*On recognizing graph properties
from adjacency matrices*, Theor. Comput. Sci. 3 (1976) 371–384), in the kit through `Rule30AlgebraicDegree`
(G.P.J.W. Quint with Gemini). The eastern OR-collapse, with the influences of the two eastern cells, is
`Rule30ConeNoiseStability.eastern_or_collapse_and_penultimate_influence_law` (G.P.J.W. Quint with Gemini), for
`coneApex`; `evol_east_or_collapse` only restates it for `evol`. Chan-López and Martín-Ruiz (arXiv:2604.00165,
§8.2) note the one-step identity behind it. New here: the values of `rule30Delta` beyond `n = 2`, its zero at
`n = 14`, the multi-level certificates, the verified bit-sliced evaluation, and evasiveness for `n ≤ 16`. No
earlier computation of the decision-tree complexity of a Rule 30 cell was found.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Evasiveness
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30LinearComplexity
open Ruliology.CellularAutomata.Rule30AlgebraicDegree

/-! ### 1. Truth tables of the index bits -/

/-- `proj K k`: the truth table, over `K` index bits, of "index bit `k` is set". -/
def proj : Nat → Nat → Nat
  | 0, _ => 0
  | K + 1, k =>
    if k < K then proj K k ||| (proj K k <<< (2 ^ K))
    else if k = K then (2 ^ (2 ^ K) - 1) <<< (2 ^ K) else 0

theorem testBit_top (K i : Nat) (h : i < 2 ^ (K + 1)) :
    i.testBit K = decide (2 ^ K ≤ i) := by
  by_cases hi : i < 2 ^ K
  · rw [Nat.testBit_lt_two_pow hi]; simp; omega
  · have h2 : i = 2 ^ K + (i - 2 ^ K) := by omega
    have h3 : i - 2 ^ K < 2 ^ K := by rw [Nat.pow_succ] at h; omega
    rw [h2, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h3]; simp

theorem testBit_low (K k i : Nat) (hk : k < K) (h1 : 2 ^ K ≤ i) :
    (i - 2 ^ K).testBit k = i.testBit k := by
  have h2 : i = 2 ^ K + (i - 2 ^ K) := by omega
  conv => rhs; rw [h2]
  rw [Nat.testBit_two_pow_add_gt hk]

theorem testBit_proj (K k i : Nat) :
    (proj K k).testBit i = (decide (i < 2 ^ K) && decide (k < K) && i.testBit k) := by
  induction K generalizing i with
  | zero => simp [proj]
  | succ K ih =>
    have hp : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [Nat.pow_succ]; omega
    by_cases hk : k < K
    · have e : proj (K + 1) k = proj K k ||| (proj K k <<< (2 ^ K)) := by simp [proj, hk]
      rw [e, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
      by_cases hi : i < 2 ^ K
      · have h1 : ¬ (i ≥ 2 ^ K) := by omega
        simp [hi, hk, h1, show i < 2 ^ (K + 1) by omega, show k < K + 1 by omega]
      · have h1 : 2 ^ K ≤ i := by omega
        rw [testBit_low K k i hk h1]
        by_cases hi2 : i < 2 ^ (K + 1)
        · simp [hi, hk, h1, hi2, show i - 2 ^ K < 2 ^ K by omega, show k < K + 1 by omega]
        · simp [hi, hi2, show ¬ (i - 2 ^ K < 2 ^ K) by omega]
    · by_cases hkK : k = K
      · have e : proj (K + 1) k = (2 ^ (2 ^ K) - 1) <<< (2 ^ K) := by simp [proj, hkK]
        rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hkK]
        by_cases hi2 : i < 2 ^ (K + 1)
        · rw [testBit_top K i hi2]
          by_cases h1 : 2 ^ K ≤ i
          · simp [h1, hi2, show i - 2 ^ K < 2 ^ K by omega]
          · simp [h1]
        · have : ¬ (i - 2 ^ K < 2 ^ K) := by omega
          simp [hi2, this]
      · have : ¬ k < K + 1 := by omega
        simp [proj, hk, hkK, this]

/-- All `2 ^ K` table positions set. -/
def allOnes (K : Nat) : Nat := 2 ^ (2 ^ K) - 1

theorem testBit_allOnes (K i : Nat) : (allOnes K).testBit i = decide (i < 2 ^ K) := by
  simp [allOnes, Nat.testBit_two_pow_sub_one]

/-! ### 2. Configurations read off an index, and the signed sum over indices -/

/-- The configuration of index `i` on the cells `vs` (the head of `vs` is the top index bit). -/
def decode (base : Int → Bool) : List Int → Nat → Int → Bool
  | [], _ => base
  | v :: vs, i => setCell (decode base vs i) v (i.testBit vs.length)

theorem setCell_comm' (x : Int → Bool) {p q : Int} (a b : Bool) (hne : p ≠ q) :
    setCell (setCell x p a) q b = setCell (setCell x q b) p a := by
  funext r; unfold setCell
  by_cases hrq : r = q <;> by_cases hrp : r = p <;> simp_all

theorem decode_setCell (base : Int → Bool) (v : Int) (b : Bool) :
    ∀ (vs : List Int) (i : Nat), v ∉ vs →
      decode (setCell base v b) vs i = setCell (decode base vs i) v b
  | [], _, _ => rfl
  | u :: us, i, h => by
    have hu : v ≠ u := fun e => h (e ▸ List.mem_cons_self)
    have hus : v ∉ us := fun e => h (List.mem_cons_of_mem _ e)
    simp only [decode, decode_setCell base v b us i hus]
    exact setCell_comm' _ _ _ hu

theorem decode_congr (base : Int → Bool) :
    ∀ (vs : List Int) (i j : Nat), (∀ k, k < vs.length → i.testBit k = j.testBit k) →
      decode base vs i = decode base vs j
  | [], _, _, _ => rfl
  | u :: us, i, j, h => by
    simp only [decode]
    rw [decode_congr base us i j (fun k hk => h k (by simp; omega)), h us.length (by simp)]

/-- Signed sum over the indices `0 .. 2 ^ K - 1`; splitting on the top index bit. -/
def sgnSum : Nat → (Nat → Bool) → Int
  | 0, g => if g 0 then 1 else 0
  | K + 1, g => sgnSum K g - sgnSum K (fun i => g (2 ^ K + i))

theorem sgnSum_congr : ∀ (K : Nat) (g h : Nat → Bool), (∀ i, i < 2 ^ K → g i = h i) →
    sgnSum K g = sgnSum K h
  | 0, g, h, hgh => by simp [sgnSum, hgh 0 (by decide)]
  | K + 1, g, h, hgh => by
    simp only [sgnSum]
    have hp : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [Nat.pow_succ]; omega
    rw [sgnSum_congr K g h (fun i hi => hgh i (by omega)),
      sgnSum_congr K (fun i => g (2 ^ K + i)) (fun i => h (2 ^ K + i))
        (fun i hi => hgh _ (by omega))]

/-- The kit's signed subcube sum is the signed sum of the decoded truth table. -/
theorem signedSubcubeSum_eq_sgnSum (f : (Int → Bool) → Bool) :
    ∀ (vs : List Int) (base : Int → Bool), DistinctList vs →
      signedSubcubeSum base vs f = sgnSum vs.length (fun i => f (decode base vs i))
  | [], base, _ => by simp [signedSubcubeSum, sgnSum, decode]
  | v :: vs, base, hd => by
    cases hd with
    | cons hv hvs =>
      simp only [signedSubcubeSum, List.length_cons, sgnSum]
      rw [signedSubcubeSum_eq_sgnSum f vs _ hvs, signedSubcubeSum_eq_sgnSum f vs _ hvs]
      congr 1
      · apply sgnSum_congr; intro i hi
        simp only [decode, Nat.testBit_lt_two_pow hi, decode_setCell base v false vs i hv]
      · apply sgnSum_congr; intro i hi
        simp only [decode, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi,
          Bool.not_false, decode_setCell base v true vs i hv]
        rw [decode_congr base vs (2 ^ vs.length + i) i
          (fun k hk => Nat.testBit_two_pow_add_gt hk i)]

/-! ### 3. Truth tables of the initial cells and of the cells of later rows -/

/-- Truth table (over `K` index bits) of the initial cell `c`. -/
def cellTab (K : Nat) (base : Int → Bool) : List Int → Int → Nat
  | [], c => if base c then allOnes K else 0
  | v :: vs, c => if c = v then proj K vs.length else cellTab K base vs c

theorem testBit_cellTab (K : Nat) (base : Int → Bool) (c : Int) (i : Nat) (hi : i < 2 ^ K) :
    ∀ vs : List Int, vs.length ≤ K → (cellTab K base vs c).testBit i = decode base vs i c
  | [], _ => by
    by_cases hb : base c
    · simp [cellTab, decode, hb, testBit_allOnes, hi]
    · simp [cellTab, decode, hb]
  | v :: vs, hl => by
    simp only [cellTab, decode, setCell]
    by_cases hc : c = v
    · simp only [hc, ite_true, testBit_proj]
      simp only [List.length_cons] at hl
      simp [hi, show vs.length < K by omega]
    · simp only [hc, ite_false]
      exact testBit_cellTab K base c i hi vs (by simp at hl; omega)

/-- One Rule 30 step on a row of truth tables; the row shrinks by one cell at each end. -/
def stepRow : List Nat → List Nat
  | a :: b :: c :: rest => (a ^^^ (b ||| c)) :: stepRow (b :: c :: rest)
  | _ => []

def iterRow : Nat → List Nat → List Nat
  | 0, r => r
  | t + 1, r => iterRow t (stepRow r)

/-- The initial row of truth tables for the cells `lo .. lo + m - 1`. -/
def initRow (K : Nat) (base : Int → Bool) (vs : List Int) : Int → Nat → List Nat
  | _, 0 => []
  | lo, m + 1 => cellTab K base vs lo :: initRow K base vs (lo + 1) m

theorem stepRow_length : ∀ L : List Nat, (stepRow L).length = L.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    simp only [stepRow, List.length_cons, stepRow_length (b :: c :: rest)]; omega

theorem stepRow_getD : ∀ (L : List Nat) (k : Nat), k + 2 < L.length →
    (stepRow L).getD k 0 = (L.getD k 0 ^^^ (L.getD (k + 1) 0 ||| L.getD (k + 2) 0))
  | [], _, h => by simp only [List.length_nil] at h; omega
  | [_], _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | a :: b :: c :: rest, 0, _ => by simp [stepRow]
  | a :: b :: c :: rest, k + 1, h => by
    simp only [stepRow, List.getD_cons_succ]
    exact stepRow_getD (b :: c :: rest) k (by simp at h ⊢; omega)

/-- `L` holds the truth tables of the cells `lo, lo + 1, ...` of row `t`. -/
def RowOK (K : Nat) (base : Int → Bool) (vs : List Int) (t : Nat) (lo : Int) (L : List Nat) :
    Prop :=
  ∀ k, k < L.length → ∀ i, i < 2 ^ K →
    (L.getD k 0).testBit i = evol (decode base vs i) t (lo + k)

theorem RowOK_step (K : Nat) (base : Int → Bool) (vs : List Int) (t : Nat) (lo : Int)
    (L : List Nat) (h : RowOK K base vs t lo L) : RowOK K base vs (t + 1) (lo + 1) (stepRow L) := by
  intro k hk i hi
  rw [stepRow_length] at hk
  rw [stepRow_getD L k (by omega), Nat.testBit_xor, Nat.testBit_or,
    h k (by omega) i hi, h (k + 1) (by omega) i hi, h (k + 2) (by omega) i hi]
  simp only [evol, rule]
  have e1 : lo + 1 + (k : Int) - 1 = lo + (k : Int) := by omega
  have e2 : lo + ((k + 1 : Nat) : Int) = lo + 1 + (k : Int) := by omega
  have e3 : lo + ((k + 2 : Nat) : Int) = lo + 1 + (k : Int) + 1 := by omega
  rw [e1, e2, e3]

theorem RowOK_iter (K : Nat) (base : Int → Bool) (vs : List Int) :
    ∀ (s t : Nat) (lo : Int) (L : List Nat), RowOK K base vs t lo L →
      RowOK K base vs (t + s) (lo + s) (iterRow s L) ∧ (iterRow s L).length = L.length - 2 * s
  | 0, t, lo, L, h => by simpa [iterRow] using h
  | s + 1, t, lo, L, h => by
    have h1 := RowOK_step K base vs t lo L h
    obtain ⟨h2, h3⟩ := RowOK_iter K base vs s (t + 1) (lo + 1) (stepRow L) h1
    refine ⟨?_, ?_⟩
    · have e1 : t + 1 + s = t + (s + 1) := by omega
      have e2 : lo + 1 + (s : Int) = lo + ((s + 1 : Nat) : Int) := by omega
      simpa [iterRow, e1, e2] using h2
    · simp only [iterRow, h3, stepRow_length]; omega

theorem initRow_length (K : Nat) (base : Int → Bool) (vs : List Int) :
    ∀ (lo : Int) (m : Nat), (initRow K base vs lo m).length = m
  | _, 0 => rfl
  | lo, m + 1 => by simp [initRow, initRow_length K base vs (lo + 1) m]

theorem initRow_getD (K : Nat) (base : Int → Bool) (vs : List Int) :
    ∀ (lo : Int) (m k : Nat), k < m → (initRow K base vs lo m).getD k 0 = cellTab K base vs (lo + k)
  | _, 0, _, h => by omega
  | lo, m + 1, 0, _ => by simp [initRow]
  | lo, m + 1, k + 1, h => by
    simp only [initRow, List.getD_cons_succ]
    rw [initRow_getD K base vs (lo + 1) m k (by omega)]
    congr 1; omega

theorem RowOK_init (K : Nat) (base : Int → Bool) (vs : List Int) (hl : vs.length ≤ K)
    (lo : Int) (m : Nat) : RowOK K base vs 0 lo (initRow K base vs lo m) := by
  intro k hk i hi
  rw [initRow_length] at hk
  rw [initRow_getD K base vs lo m k hk, testBit_cellTab K base _ i hi vs hl]
  rfl

/-- The truth table of the center cell after `n` steps. -/
def centerTab (n : Nat) (base : Int → Bool) (vs : List Int) : Nat :=
  (iterRow n (initRow vs.length base vs (-(n : Int)) (2 * n + 1))).getD 0 0

theorem testBit_centerTab (n : Nat) (base : Int → Bool) (vs : List Int) (i : Nat)
    (hi : i < 2 ^ vs.length) : (centerTab n base vs).testBit i = evol (decode base vs i) n 0 := by
  have h0 := RowOK_init vs.length base vs (Nat.le_refl _) (-(n : Int)) (2 * n + 1)
  obtain ⟨h1, h2⟩ := RowOK_iter vs.length base vs n 0 _ _ h0
  rw [initRow_length] at h2
  have := h1 0 (by omega) i hi
  have e : -(n : Int) + ((n : Nat) : Int) + ((0 : Nat) : Int) = 0 := by omega
  rw [e, Nat.zero_add] at this
  exact this

/-! ### 4. Signed sums as two counts -/

/-- Parity of the index bits below `K`. -/
def par : Nat → Nat → Bool
  | 0, _ => false
  | K + 1, i => xor (par K i) (i.testBit K)

/-- Truth table, over `K` index bits, of "the index has an odd number of set bits". -/
def parMask : Nat → Nat
  | 0 => 0
  | K + 1 => parMask K ||| ((allOnes K ^^^ parMask K) <<< (2 ^ K))

theorem par_congr : ∀ (K i j : Nat), (∀ k, k < K → i.testBit k = j.testBit k) →
    par K i = par K j
  | 0, _, _, _ => rfl
  | K + 1, i, j, h => by
    simp only [par]; rw [par_congr K i j (fun k hk => h k (by omega)), h K (by omega)]

theorem testBit_parMask : ∀ (K i : Nat), (parMask K).testBit i = (decide (i < 2 ^ K) && par K i)
  | 0, i => by simp [parMask, par]
  | K + 1, i => by
    have hp : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [Nat.pow_succ]; omega
    simp only [parMask, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor, testBit_allOnes,
      testBit_parMask K]
    by_cases hi : i < 2 ^ K
    · have h1 : ¬ (i ≥ 2 ^ K) := by omega
      have hb : i.testBit K = false := Nat.testBit_lt_two_pow hi
      simp [hi, h1, par, hb, show i < 2 ^ (K + 1) by omega]
    · have h1 : 2 ^ K ≤ i := by omega
      have hb : par K (i - 2 ^ K) = par K i :=
        par_congr K _ _ (fun k hk => testBit_low K k i hk h1)
      by_cases hi2 : i < 2 ^ (K + 1)
      · have hbit : i.testBit K = true := by rw [testBit_top K i hi2]; simp [h1]
        simp [hi, h1, hi2, par, hb, hbit, show i - 2 ^ K < 2 ^ K by omega]
      · simp [hi, h1, hi2, show ¬ (i - 2 ^ K < 2 ^ K) by omega]

/-- Number of indices below `2 ^ K` where `g` holds. -/
def cnt : Nat → (Nat → Bool) → Nat
  | 0, g => if g 0 then 1 else 0
  | K + 1, g => cnt K g + cnt K (fun i => g (2 ^ K + i))

theorem cnt_congr : ∀ (K : Nat) (g h : Nat → Bool), (∀ i, i < 2 ^ K → g i = h i) →
    cnt K g = cnt K h
  | 0, g, h, hgh => by simp [cnt, hgh 0 (by decide)]
  | K + 1, g, h, hgh => by
    simp only [cnt]
    have hp : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [Nat.pow_succ]; omega
    rw [cnt_congr K g h (fun i hi => hgh i (by omega)),
      cnt_congr K (fun i => g (2 ^ K + i)) (fun i => h (2 ^ K + i))
        (fun i hi => hgh _ (by omega))]

theorem sgnSum_eq_cnt : ∀ (K : Nat) (g : Nat → Bool),
    sgnSum K g = (cnt K (fun i => g i && !par K i) : Int) - (cnt K (fun i => g i && par K i) : Int)
  | 0, g => by cases h : g 0 <;> simp [sgnSum, cnt, par, h]
  | K + 1, g => by
    simp only [sgnSum, cnt]
    rw [sgnSum_eq_cnt K g, sgnSum_eq_cnt K (fun i => g (2 ^ K + i))]
    have hpar : ∀ i, i < 2 ^ K → par K (2 ^ K + i) = par K i := fun i _ =>
      par_congr K _ _ (fun k hk => Nat.testBit_two_pow_add_gt hk i)
    have e1 : cnt K (fun i => g i && !par (K + 1) i) = cnt K (fun i => g i && !par K i) :=
      cnt_congr _ _ _ (fun i hi => by simp [par, Nat.testBit_lt_two_pow hi])
    have e2 : cnt K (fun i => g (2 ^ K + i) && !par (K + 1) (2 ^ K + i)) =
        cnt K (fun i => g (2 ^ K + i) && par K i) :=
      cnt_congr _ _ _ (fun i hi => by
        simp [par, hpar i hi, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi])
    have e3 : cnt K (fun i => g i && par (K + 1) i) = cnt K (fun i => g i && par K i) :=
      cnt_congr _ _ _ (fun i hi => by simp [par, Nat.testBit_lt_two_pow hi])
    have e4 : cnt K (fun i => g (2 ^ K + i) && par (K + 1) (2 ^ K + i)) =
        cnt K (fun i => g (2 ^ K + i) && !par K i) :=
      cnt_congr _ _ _ (fun i hi => by
        simp [par, hpar i hi, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi])
    rw [e1, e2, e3, e4]; push_cast; omega

/-! ### 5. Population count by fields of doubling width -/

/-- The `j`-th field of width `w` of `y`. -/
def field (w y j : Nat) : Nat := (y >>> (w * j)) % 2 ^ w

/-- `s` rounds of pairwise field addition starting at field width `2 ^ r`. -/
def swar (K : Nat) : Nat → Nat → Nat → Nat
  | 0, _, y => y
  | s + 1, r, y =>
    swar K s (r + 1) ((y &&& (allOnes K ^^^ proj K r)) + ((y >>> (2 ^ r)) &&& (allOnes K ^^^ proj K r)))

/-- Number of set bits among the `2 ^ K` low bits of `z`. -/
def popc (K z : Nat) : Nat := swar K K 0 z % 2 ^ (2 ^ K)

theorem testBit_field (w y j q : Nat) :
    (field w y j).testBit q = (decide (q < w) && y.testBit (w * j + q)) := by
  simp [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem field_shift (w y j : Nat) : field w (y >>> w) j = field w y (j + 1) := by
  simp only [field, ← Nat.shiftRight_add]; congr 2; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

theorem field_add (w : Nat) (hw : 0 < w) :
    ∀ (j A B : Nat), (∀ i, field (2 * w) A i < 2 ^ w) → (∀ i, field (2 * w) B i < 2 ^ w) →
      field (2 * w) (A + B) j = field (2 * w) A j + field (2 * w) B j := by
  have hpw : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
    have : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]
    have : 2 ≤ 2 ^ w := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simpa using this
    have := Nat.mul_le_mul_left (2 ^ w) this; omega
  have hpos : 0 < 2 ^ (2 * w) := Nat.two_pow_pos _
  intro j
  induction j with
  | zero =>
    intro A B hA hB
    have ha := hA 0; have hb := hB 0
    simp only [field, Nat.mul_zero, Nat.shiftRight_zero] at ha hb ⊢
    have eA := Nat.mod_add_div A (2 ^ (2 * w))
    have eB := Nat.mod_add_div B (2 ^ (2 * w))
    have : A + B = (A % 2 ^ (2 * w) + B % 2 ^ (2 * w)) + 2 ^ (2 * w) * (A / 2 ^ (2 * w) + B / 2 ^ (2 * w)) := by
      rw [Nat.mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  | succ j ih =>
    intro A B hA hB
    have ha := hA 0; have hb := hB 0
    simp only [field, Nat.mul_zero, Nat.shiftRight_zero] at ha hb
    have eA := Nat.mod_add_div A (2 ^ (2 * w))
    have eB := Nat.mod_add_div B (2 ^ (2 * w))
    have hsum : (A + B) >>> (2 * w) = (A >>> (2 * w)) + (B >>> (2 * w)) := by
      simp only [Nat.shiftRight_eq_div_pow]
      have : A + B = (A % 2 ^ (2 * w) + B % 2 ^ (2 * w)) + 2 ^ (2 * w) * (A / 2 ^ (2 * w) + B / 2 ^ (2 * w)) := by
        rw [Nat.mul_add]; omega
      rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [← field_shift, hsum, ← field_shift, ← field_shift]
    exact ih _ _ (fun i => by rw [field_shift]; exact hA _) (fun i => by rw [field_shift]; exact hB _)

theorem testBit_mask (K r q : Nat) (hr : r < K) :
    (allOnes K ^^^ proj K r).testBit q = (decide (q < 2 ^ K) && !q.testBit r) := by
  rw [Nat.testBit_xor, testBit_allOnes, testBit_proj]
  by_cases h : q < 2 ^ K <;> simp [h, hr]

theorem testBit_block (r j q : Nat) (hq : q < 2 ^ (r + 1)) :
    (2 ^ (r + 1) * j + q).testBit r = decide (2 ^ r ≤ q) := by
  rw [Nat.testBit_two_pow_mul_add j hq, ite_eq_left (by omega), testBit_top r q hq]

/-- After `r` rounds, the fields of width `2 ^ r` hold the counts of the blocks of `z`. -/
def SW (K z r y : Nat) : Prop :=
  ∀ j, j < 2 ^ (K - r) → field (2 ^ r) y j = cnt r (fun q => z.testBit (2 ^ r * j + q))

theorem SW_zero (K z : Nat) : SW K z 0 z := by
  intro j _
  simp only [field, cnt, Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.add_zero,
    Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq (x := z)]
  rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ j) with h | h <;> simp [h]

theorem mul_two_assoc (a j : Nat) : a * (2 * j) = 2 * a * j := by
  rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem SW_step (K z r y : Nat) (hr : r < K) (h : SW K z r y) :
    SW K z (r + 1) ((y &&& (allOnes K ^^^ proj K r)) + ((y >>> (2 ^ r)) &&& (allOnes K ^^^ proj K r))) := by
  intro j hj
  have hw : 0 < 2 ^ r := Nat.two_pow_pos _
  have h2w : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
  -- the block j of width 2 ^ (r + 1) lies below 2 ^ K
  have hK : 2 ^ K = 2 ^ (r + 1) * 2 ^ (K - (r + 1)) := by rw [← Nat.pow_add]; congr 1; omega
  have hjK : 2 ^ (r + 1) * (j + 1) ≤ 2 ^ K := by rw [hK]; exact Nat.mul_le_mul_left _ hj
  generalize hm : allOnes K ^^^ proj K r = m at *
  have hmb : ∀ q, m.testBit q = (decide (q < 2 ^ K) && !q.testBit r) := by
    intro q; rw [← hm]; exact testBit_mask K r q hr
  -- both summands have fields below 2 ^ (2 ^ r)
  have hlow : ∀ Y i, field (2 * 2 ^ r) (Y &&& m) i < 2 ^ (2 ^ r) := by
    intro Y i
    apply Nat.lt_pow_two_of_testBit; intro q hq
    rw [testBit_field, Nat.testBit_and, hmb]
    by_cases hq2 : q < 2 * 2 ^ r
    · have : (2 * 2 ^ r * i + q).testBit r = true := by
        rw [← h2w, testBit_block r i q (by omega)]; simp; omega
      simp [this]
    · simp [hq2]
  rw [h2w, field_add (2 ^ r) hw j _ _ (hlow y) (hlow _)]
  -- the two fields are the two halves of block j
  have hA : field (2 * 2 ^ r) (y &&& m) j = field (2 ^ r) y (2 * j) := by
    apply Nat.eq_of_testBit_eq; intro q
    rw [testBit_field, testBit_field, Nat.testBit_and, hmb]
    by_cases hq : q < 2 ^ r
    · have hb : (2 * 2 ^ r * j + q).testBit r = false := by
        rw [← h2w, testBit_block r j q (by omega)]; simp; omega
      have hlt : 2 * 2 ^ r * j + q < 2 ^ K := by rw [← h2w]; rw [Nat.mul_add, Nat.mul_one] at hjK; omega
      have e : 2 ^ r * (2 * j) + q = 2 * 2 ^ r * j + q := by rw [mul_two_assoc]
      simp [hq, hb, hlt, e, show q < 2 * 2 ^ r by omega]
    · by_cases hq2 : q < 2 * 2 ^ r
      · have hb : (2 * 2 ^ r * j + q).testBit r = true := by
          rw [← h2w, testBit_block r j q (by omega)]; simp; omega
        simp [hq, hb]
      · simp [hq, hq2]
  have hB : field (2 * 2 ^ r) ((y >>> 2 ^ r) &&& m) j = field (2 ^ r) y (2 * j + 1) := by
    apply Nat.eq_of_testBit_eq; intro q
    rw [testBit_field, testBit_field, Nat.testBit_and, hmb, Nat.testBit_shiftRight]
    by_cases hq : q < 2 ^ r
    · have hb : (2 * 2 ^ r * j + q).testBit r = false := by
        rw [← h2w, testBit_block r j q (by omega)]; simp; omega
      have hlt : 2 * 2 ^ r * j + q < 2 ^ K := by rw [← h2w]; rw [Nat.mul_add, Nat.mul_one] at hjK; omega
      have e : 2 ^ r * (2 * j + 1) + q = 2 ^ r + (2 * 2 ^ r * j + q) := by
        rw [Nat.mul_add, Nat.mul_one, mul_two_assoc]; omega
      simp [hq, hb, hlt, e, show q < 2 * 2 ^ r by omega]
    · by_cases hq2 : q < 2 * 2 ^ r
      · have hb : (2 * 2 ^ r * j + q).testBit r = true := by
          rw [← h2w, testBit_block r j q (by omega)]; simp; omega
        simp [hq, hb]
      · simp [hq, hq2]
  have hj2 : 2 * j + 1 < 2 ^ (K - r) := by
    have : 2 ^ (K - r) = 2 * 2 ^ (K - (r + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    omega
  rw [hA, hB, h (2 * j) (by omega), h (2 * j + 1) hj2]
  simp only [cnt]
  congr 1
  · congr 1; funext q; congr 1; rw [mul_two_assoc]
  · congr 1; funext q; congr 1
    rw [Nat.mul_add, Nat.mul_one, mul_two_assoc]; omega

theorem swar_spec (K z : Nat) : ∀ (s r y : Nat), r + s = K → SW K z r y →
    field (2 ^ K) (swar K s r y) 0 = cnt K (fun q => z.testBit q)
  | 0, r, y, hrs, h => by
    show field (2 ^ K) y 0 = _
    have := h 0 (Nat.two_pow_pos _)
    subst hrs; simpa using this
  | s + 1, r, y, hrs, h => by
    simp only [swar]
    exact swar_spec K z s (r + 1) _ (by omega) (SW_step K z r y (by omega) h)

theorem popc_eq (K z : Nat) : popc K z = cnt K (fun q => z.testBit q) := by
  have := swar_spec K z K 0 z (by omega) (SW_zero K z)
  simpa [field, popc] using this

/-! ### 6. The fast signed sum of the center cell -/

/-- Signed sum of the center cell after `n` steps over the subcube `(base, vs)`, by bit-sliced
truth tables. -/
def fastSigned (n : Nat) (base : Int → Bool) (vs : List Int) : Int :=
  (popc vs.length (centerTab n base vs &&& (allOnes vs.length ^^^ parMask vs.length)) : Int) -
    (popc vs.length (centerTab n base vs &&& parMask vs.length) : Int)

theorem fastSigned_eq (n : Nat) (base : Int → Bool) (vs : List Int) (hd : DistinctList vs) :
    signedSubcubeSum base vs (fun x => evol x n 0) = fastSigned n base vs := by
  rw [signedSubcubeSum_eq_sgnSum _ vs base hd, sgnSum_eq_cnt, fastSigned, popc_eq, popc_eq]
  congr 2
  · apply cnt_congr; intro i hi
    simp [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, testBit_parMask,
      testBit_centerTab n base vs i hi, hi]
  · apply cnt_congr; intro i hi
    simp [Nat.testBit_and, testBit_parMask, testBit_centerTab n base vs i hi, hi]

/-- Boolean duplicate test for lists of cells. -/
def nodupB : List Int → Bool
  | [] => true
  | v :: vs => !vs.contains v && nodupB vs

theorem distinct_of_nodupB : ∀ vs : List Int, nodupB vs = true → DistinctList vs
  | [], _ => .nil
  | v :: vs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine .cons ?_ (distinct_of_nodupB vs h.2)
    intro hv; have := List.contains_iff_mem.mpr hv; simp_all


/-! ### 7. Congruence, the left corner and the halving identity -/

theorem sss_cons (base : Int → Bool) (v : Int) (vs : List Int) (f : (Int → Bool) → Bool) :
    signedSubcubeSum base (v :: vs) f =
      signedSubcubeSum (setCell base v false) vs f - signedSubcubeSum (setCell base v true) vs f :=
  rfl

theorem signedSubcubeSum_congr (f g : (Int → Bool) → Bool) :
    ∀ (vars : List Int) (base : Int → Bool),
      (∀ x, (∀ q, q ∉ vars → x q = base q) → f x = g x) →
      signedSubcubeSum base vars f = signedSubcubeSum base vars g
  | [], base, h => by simp [signedSubcubeSum, h base (fun _ _ => rfl)]
  | v :: vs, base, h => by
    simp only [signedSubcubeSum]
    have sub : ∀ b : Bool, ∀ x : Int → Bool, (∀ q, q ∉ vs → x q = setCell base v b q) →
        ∀ q, q ∉ v :: vs → x q = base q := by
      intro b x hx q hq
      have hqv : q ≠ v := fun e => hq (e ▸ List.mem_cons_self)
      have hqs : q ∉ vs := fun e => hq (List.mem_cons_of_mem _ e)
      rw [hx q hqs]; simp [setCell, hqv]
    rw [signedSubcubeSum_congr f g vs _ (fun x hx => h x (sub false x hx)),
      signedSubcubeSum_congr f g vs _ (fun x hx => h x (sub true x hx))]

/-- The kit's signed sum only reads the base configuration off the summed cells. -/
theorem signedSubcubeSum_base (f : (Int → Bool) → Bool) :
    ∀ (vars : List Int) (b1 b2 : Int → Bool), (∀ q, q ∉ vars → b1 q = b2 q) →
      signedSubcubeSum b1 vars f = signedSubcubeSum b2 vars f
  | [], b1, b2, h => by
    have : b1 = b2 := funext fun q => h q (by simp)
    rw [this]
  | v :: vs, b1, b2, h => by
    simp only [signedSubcubeSum]
    have hb : ∀ b : Bool, ∀ q, q ∉ vs → setCell b1 v b q = setCell b2 v b q := by
      intro b q hq
      by_cases hqv : q = v
      · simp [setCell, hqv]
      · simp only [setCell, hqv, ite_false]
        exact h q (by simp [hqv, hq])
    rw [signedSubcubeSum_base f vs _ _ (hb false), signedSubcubeSum_base f vs _ _ (hb true)]

theorem signedSubcubeSum_setCell (f : (Int → Bool) → Bool) (p : Int) (b : Bool) :
    ∀ (vars : List Int) (base : Int → Bool), p ∉ vars →
      signedSubcubeSum (setCell base p b) vars f =
        signedSubcubeSum base vars (fun x => f (setCell x p b))
  | [], _, _ => rfl
  | v :: vs, base, hp => by
    have hpv : p ≠ v := fun e => hp (e ▸ List.mem_cons_self)
    have hps : p ∉ vs := fun e => hp (List.mem_cons_of_mem _ e)
    simp only [signedSubcubeSum]
    rw [setCell_comm' base b false hpv, setCell_comm' base b true hpv,
      signedSubcubeSum_setCell f p b vs _ hps, signedSubcubeSum_setCell f p b vs _ hps]

theorem signedSubcubeSum_true : ∀ (vars : List Int) (base : Int → Bool),
    signedSubcubeSum base vars (fun _ => true) = if vars = [] then 1 else 0
  | [], _ => rfl
  | v :: vs, base => by
    simp only [signedSubcubeSum, signedSubcubeSum_true vs]; simp

theorem signedSubcubeSum_not_add (f : (Int → Bool) → Bool) : ∀ (vars : List Int) (base : Int → Bool),
    signedSubcubeSum base vars (fun x => !f x) + signedSubcubeSum base vars f =
      signedSubcubeSum base vars (fun _ => true)
  | [], base => by cases h : f base <;> simp [signedSubcubeSum, h]
  | v :: vs, base => by
    simp only [signedSubcubeSum]
    have h1 := signedSubcubeSum_not_add f vs (setCell base v false)
    have h2 := signedSubcubeSum_not_add f vs (setCell base v true)
    omega

theorem signedSubcubeSum_not (f : (Int → Bool) → Bool) (vars : List Int) (base : Int → Bool)
    (h : vars ≠ []) :
    signedSubcubeSum base vars (fun x => !f x) = - signedSubcubeSum base vars f := by
  have := signedSubcubeSum_not_add f vars base
  rw [signedSubcubeSum_true, ite_eq_right h] at this; omega

/-- Flipping the left corner `x(-n)` flips the left edge of the cone, and nothing to its right. -/
theorem corner_flip (n : Nat) (x : Int → Bool) : ∀ (t : Nat) (c : Int),
    (-(n : Int) + t < c →
      evol (setCell x (-(n : Int)) true) t c = evol (setCell x (-(n : Int)) false) t c) ∧
    (c = -(n : Int) + t →
      evol (setCell x (-(n : Int)) true) t c = !evol (setCell x (-(n : Int)) false) t c)
  | 0, c => by
    constructor
    · intro h; simp [evol, setCell, show c ≠ -(n : Int) by omega]
    · intro h; subst h; simp [evol, setCell]
  | t + 1, c => by
    have ih1 := fun c => (corner_flip n x t c).1
    have ih2 := fun c => (corner_flip n x t c).2
    constructor
    · intro h
      simp only [evol]
      rw [ih1 (c - 1) (by omega), ih1 c (by omega), ih1 (c + 1) (by omega)]
    · intro h
      simp only [evol, rule]
      rw [ih2 (c - 1) (by omega), ih1 c (by omega), ih1 (c + 1) (by omega)]
      cases evol (setCell x (-(n : Int)) false) t (c - 1) <;> simp

/-- **Left-corner halving.** Summing out `x(-n)` doubles the signed sum of the rest. -/
theorem corner_halving (n : Nat) (base : Int → Bool) (rest : List Int)
    (hn : -(n : Int) ∉ rest) (hr : rest ≠ []) :
    signedSubcubeSum base (-(n : Int) :: rest) (fun x => evol x n 0) =
      2 * signedSubcubeSum (setCell base (-(n : Int)) false) rest (fun x => evol x n 0) := by
  rw [sss_cons]
  have e : setCell base (-(n : Int)) true =
      setCell (setCell base (-(n : Int)) false) (-(n : Int)) true := by
    funext q; by_cases hq : q = -(n : Int) <;> simp [setCell, hq]
  have h1 : signedSubcubeSum (setCell base (-(n : Int)) true) rest (fun x => evol x n 0) =
      - signedSubcubeSum (setCell base (-(n : Int)) false) rest (fun x => evol x n 0) := by
    rw [e, signedSubcubeSum_setCell _ _ _ rest _ hn,
      ← signedSubcubeSum_not (fun x => evol x n 0) rest _ hr]
    apply signedSubcubeSum_congr; intro x hx
    have hxn : x (-(n : Int)) = false := by rw [hx _ hn]; simp [setCell]
    have hfix : setCell x (-(n : Int)) false = x := by
      funext q; by_cases hq : q = -(n : Int)
      · subst hq; simp [setCell, hxn]
      · simp [setCell, hq]
    have := (corner_flip n x n 0).2 (by omega)
    rw [hfix] at this; exact this
  rw [h1]; omega

/-! ### 8. Multi-level signed certificates of evasiveness -/

/-- A certificate that every decision tree computing `f` on the subcube `(base, vars)` reads all
of `vars` on some input: either the signed sum (top Walsh coefficient) is nonzero, or for every
first query `v` some answer `choose v` leads to a certified subcube. -/
inductive Cert (f : (Int → Bool) → Bool) : (Int → Bool) → List Int → Prop
  | sum {base : Int → Bool} {vars : List Int} :
      DistinctList vars → signedSubcubeSum base vars f ≠ 0 → Cert f base vars
  | split {base : Int → Bool} {vars : List Int} (choose : Int → Bool) :
      DistinctList vars → 2 ≤ vars.length →
      (∀ v, v ∈ vars → Cert f (setCell base v (choose v)) (vars.erase v)) → Cert f base vars

theorem distinct_erase {vs : List Int} (h : DistinctList vs) (v : Int) :
    DistinctList (vs.erase v) := by
  induction h with
  | nil => exact .nil
  | @cons x xs hx hxs ih =>
    by_cases hv : x = v
    · subst hv; simpa using hxs
    · rw [List.erase_cons_tail (by simpa using hv)]
      exact .cons (fun hm => hx (List.mem_of_mem_erase hm)) ih

theorem not_mem_erase_self {vs : List Int} (h : DistinctList vs) (v : Int) : v ∉ vs.erase v := by
  induction h with
  | nil => simp
  | @cons x xs hx hxs ih =>
    by_cases hv : x = v
    · subst hv; simpa using hx
    · rw [List.erase_cons_tail (by simpa using hv)]
      intro hm
      rcases List.mem_cons.mp hm with h' | h'
      · exact hv h'.symm
      · exact ih h'

theorem cert_depth (f : (Int → Bool) → Bool) {base : Int → Bool} {vars : List Int}
    (hc : Cert f base vars) : ∀ T : DTree,
      (∀ x, (∀ q, q ∉ vars → x q = base q) → T.eval x = f x) → vars.length ≤ T.depth := by
  induction hc with
  | @sum base vars hd hs =>
    intro T hT
    have e : signedSubcubeSum base vars T.eval = signedSubcubeSum base vars f :=
      signedSubcubeSum_congr _ _ vars base hT
    exact dtree_signed_fourier_evasiveness_criterion.1 T T.eval (fun _ => rfl) base vars hd
      (by rw [e]; exact hs)
  | @split base vars choose hd hlen _ ih =>
    -- configurations of a sub-subcube lie in the subcube
    have sub : ∀ v, v ∈ vars → ∀ x : Int → Bool,
        (∀ q, q ∉ vars.erase v → x q = setCell base v (choose v) q) →
        ∀ q, q ∉ vars → x q = base q := by
      intro v hv x hx q hq
      have hqv : q ≠ v := fun e => hq (e ▸ hv)
      have hqe : q ∉ vars.erase v := fun hm => hq (List.mem_of_mem_erase hm)
      rw [hx q hqe]; simp [setCell, hqv]
    intro T
    induction T with
    | leaf c =>
      intro hT
      obtain ⟨v, hv⟩ : ∃ v, v ∈ vars := by
        cases vars with
        | nil => simp at hlen
        | cons v _ => exact ⟨v, List.mem_cons_self⟩
      have h1 := ih v hv (DTree.leaf c) (fun x hx => hT x (sub v hv x hx))
      rw [List.length_erase_of_mem hv] at h1
      simp [DTree.depth] at h1; omega
    | branch q lo hi ihlo ihhi =>
      intro hT
      by_cases hq : q ∈ vars
      · have hqe := not_mem_erase_self hd q
        have hsub : ∀ x : Int → Bool, (∀ r, r ∉ vars.erase q → x r = setCell base q (choose q) r) →
            (if choose q then hi else lo).eval x = f x := by
          intro x hx
          have hxq : x q = choose q := by rw [hx q hqe]; simp [setCell]
          have := hT x (sub q hq x hx)
          simp only [DTree.eval, hxq] at this
          cases hc : choose q <;> simp_all
        have h1 := ih q hq _ hsub
        rw [List.length_erase_of_mem hq] at h1
        simp only [DTree.depth]
        cases hc : choose q <;> simp [hc] at h1 <;> omega
      · have hsub : ∀ x : Int → Bool, (∀ r, r ∉ vars → x r = base r) →
            (if base q then hi else lo).eval x = f x := by
          intro x hx
          have := hT x hx
          simp only [DTree.eval, hx q hq] at this
          cases hb : base q <;> simp_all
        simp only [DTree.depth]
        cases hb : base q
        · have := ihlo (by simpa [hb] using hsub); omega
        · have := ihhi (by simpa [hb] using hsub); omega

theorem coneVarsDesc_length' (n : Int) : ∀ K : Nat, (coneVarsDesc n K).length = K
  | 0 => rfl
  | K + 1 => by simp [coneVarsDesc, coneVarsDesc_length' n K]

/-- A certificate on the full cone gives evasiveness: depth `2 n + 1`. -/
theorem evasive_of_cert (n : Nat)
    (h : Cert (fun x => evol x n 0) (fun _ => false) (coneVarsDesc (n : Int) (2 * n + 1))) :
    ∀ T : DTree, (∀ x, T.eval x = evol x n 0) → 2 * n + 1 ≤ T.depth := by
  intro T hT
  have := cert_depth _ h T (fun x _ => hT x)
  rwa [coneVarsDesc_length'] at this

/-! ### 9. Chunked evaluation -/

/-- Split off the first `c` summed cells explicitly, then evaluate each chunk by `fastSigned`. -/
def chunked (n : Nat) : Nat → (Int → Bool) → List Int → Int
  | 0, base, vs => fastSigned n base vs
  | _ + 1, base, [] => fastSigned n base []
  | c + 1, base, v :: vs => chunked n c (setCell base v false) vs - chunked n c (setCell base v true) vs

theorem chunked_eq (n : Nat) : ∀ (c : Nat) (base : Int → Bool) (vs : List Int), DistinctList vs →
    signedSubcubeSum base vs (fun x => evol x n 0) = chunked n c base vs
  | 0, base, vs, hd => fastSigned_eq n base vs hd
  | _ + 1, base, [], hd => fastSigned_eq n base [] hd
  | c + 1, base, v :: vs, hd => by
    cases hd with
    | cons _ hvs =>
      rw [sss_cons, chunked_eq n c _ vs hvs, chunked_eq n c _ vs hvs]; rfl

/-! ### 10. Moving certificates: the base off the summed cells, and the left corner -/

/-- A certificate only depends on the base configuration off the summed cells. -/
theorem cert_base (f : (Int → Bool) → Bool) {b1 : Int → Bool} {vars : List Int}
    (hc : Cert f b1 vars) : ∀ b2 : Int → Bool, (∀ q, q ∉ vars → b1 q = b2 q) → Cert f b2 vars := by
  induction hc with
  | @sum base vars hd hs =>
    intro b2 h
    exact .sum hd (by rw [← signedSubcubeSum_base f vars base b2 h]; exact hs)
  | @split base vars choose hd hlen _ ih =>
    intro b2 h
    refine .split choose hd hlen (fun v hv => ih v hv _ (fun q hq => ?_))
    by_cases hqv : q = v
    · simp [setCell, hqv]
    · simp only [setCell, hqv, ite_false]
      exact h q (fun hm => hq ((List.mem_erase_of_ne hqv).mpr hm))

/-- **Left-corner lift.** A certificate for the cone with `x(-n)` set white gives one for the
full cone: the left corner can always be read last. -/
theorem corner_lift (n : Nat) {B : Int → Bool} {L : List Int}
    (hc : Cert (fun x => evol x n 0) B L) :
    B (-(n : Int)) = false → -(n : Int) ∉ L → L ≠ [] → Cert (fun x => evol x n 0) B (-(n : Int) :: L) := by
  have hfix : ∀ B' : Int → Bool, B' (-(n : Int)) = false → setCell B' (-(n : Int)) false = B' := by
    intro B' hB'; funext q; by_cases hq : q = -(n : Int)
    · subst hq; simp [setCell, hB']
    · simp [setCell, hq]
  induction hc with
  | @sum base vars hd hs =>
    intro hB hn hne
    refine .sum (.cons hn hd) ?_
    rw [corner_halving n base vars hn hne, hfix base hB]
    omega
  | @split base vars choose hd hlen hsub ih =>
    intro hB hn hne
    refine .split (fun v => if v = -(n : Int) then false else choose v) (.cons hn hd)
      (by simp; omega) (fun v hv => ?_)
    by_cases hv0 : v = -(n : Int)
    · subst hv0
      simp only [ite_true, List.erase_cons_head, hfix base hB]
      exact .split choose hd hlen hsub
    · have hvL : v ∈ vars := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h hv0
        · exact h
      simp only [hv0, ite_false]
      rw [List.erase_cons_tail (by simpa using fun h => hv0 h.symm)]
      have hl := List.length_erase_of_mem hvL
      exact ih v hvL (by simp [setCell, Ne.symm hv0, hB])
        (fun hm => hn (List.mem_of_mem_erase hm))
        (by intro h; rw [h] at hl; simp at hl; omega)

/-! ### 11. The right corner: two independence facts and the interior formula -/

theorem evol_cone : ∀ (t : Nat) (x y : Int → Bool) (c : Int),
    (∀ q : Int, c - t ≤ q → q ≤ c + t → x q = y q) → evol x t c = evol y t c
  | 0, x, y, c, h => h c (by omega) (by omega)
  | t + 1, x, y, c, h => by
    show rule (evol x t (c - 1)) (evol x t c) (evol x t (c + 1)) =
      rule (evol y t (c - 1)) (evol y t c) (evol y t (c + 1))
    rw [evol_cone t x y (c - 1) (fun q h1 h2 => h q (by omega) (by omega)),
      evol_cone t x y c (fun q h1 h2 => h q (by omega) (by omega)),
      evol_cone t x y (c + 1) (fun q h1 h2 => h q (by omega) (by omega))]

theorem evol_succ_first (x : Int → Bool) :
    ∀ (t : Nat) (c : Int), evol x (t + 1) c = evol (evol x 1) t c
  | 0, _ => rfl
  | t + 1, c => by
    show rule (evol x (t + 1) (c - 1)) (evol x (t + 1) c) (evol x (t + 1) (c + 1)) =
      rule (evol (evol x 1) t (c - 1)) (evol (evol x 1) t c) (evol (evol x 1) t (c + 1))
    rw [evol_succ_first x t (c - 1), evol_succ_first x t c, evol_succ_first x t (c + 1)]

theorem evol_one (z : Int → Bool) (p : Int) : evol z 1 p = rule (z (p - 1)) (z p) (z (p + 1)) := rfl

/-- **Right-corner independence.** If the right corner `x (c + n)` of the cone of `evol · n c` is
black, the cell does not read the corner's neighbor `x (c + n - 1)`. With `right_corner_indep'` this is
the eastern OR-collapse of `Rule30ConeNoiseStability` (`evol_east_or_collapse`). -/
theorem right_corner_indep : ∀ (n : Nat) (x y : Int → Bool) (c : Int),
    x (c + n) = true →
    (∀ q : Int, c - n ≤ q → q ≤ c + n → q ≠ c + n - 1 → x q = y q) →
    evol x n c = evol y n c
  | 0, _, _, c, _, h => h c (by omega) (by omega) (by omega)
  | n + 1, x, y, c, hx, h => by
    have hx' : x (c + n + 1) = true := by
      have e : c + ((n + 1 : Nat) : Int) = c + n + 1 := by omega
      rw [← e]; exact hx
    have hag : ∀ q : Int, c - n - 1 ≤ q → q ≤ c + n + 1 → q ≠ c + n → x q = y q :=
      fun q h1 h2 h3 => h q (by omega) (by omega) (by omega)
    have hy' : y (c + n + 1) = true := by
      rw [← hag _ (by omega) (by omega) (by omega)]; exact hx'
    rw [evol_succ_first x n c, evol_succ_first y n c]
    cases hb : x (c + n - 1) with
    | true =>
      have hb' : y (c + n - 1) = true := by
        rw [← hag _ (by omega) (by omega) (by omega)]; exact hb
      apply evol_cone; intro q h1 h2
      rw [evol_one, evol_one]
      rcases (show q ≤ c + n - 2 ∨ q = c + n - 1 ∨ q = c + n by omega) with hq | hq | hq
      · rw [hag (q - 1) (by omega) (by omega) (by omega), hag q (by omega) (by omega) (by omega),
          hag (q + 1) (by omega) (by omega) (by omega)]
      · subst hq
        rw [hb, hb', hag (c + n - 1 - 1) (by omega) (by omega) (by omega)]
        simp [rule]
      · subst hq
        rw [hb, hb', hx', hy']
        simp [rule]
    | false =>
      have hb' : y (c + n - 1) = false := by
        rw [← hag _ (by omega) (by omega) (by omega)]; exact hb
      apply right_corner_indep n (evol x 1) (evol y 1) c
      · rw [evol_one, hb, hx']; simp [rule]
      · intro q h1 h2 h3
        rw [evol_one, evol_one]
        rcases (show q ≤ c + n - 2 ∨ q = c + n by omega) with hq | hq
        · rw [hag (q - 1) (by omega) (by omega) (by omega), hag q (by omega) (by omega) (by omega),
            hag (q + 1) (by omega) (by omega) (by omega)]
        · subst hq
          rw [hb, hb', hx', hy']
          simp [rule]

/-- **Right-corner independence, second form.** If `x (c + n)` is black, `evol x (n + 1) c` does
not read the right corner `x (c + n + 1)` of its cone. -/
theorem right_corner_indep' (n : Nat) (x y : Int → Bool) (c : Int) (hx : x (c + n) = true)
    (h : ∀ q : Int, c - n - 1 ≤ q → q ≤ c + n → x q = y q) :
    evol x (n + 1) c = evol y (n + 1) c := by
  rw [evol_succ_first x n c, evol_succ_first y n c]
  apply evol_cone; intro q h1 h2
  rw [evol_one, evol_one]
  rcases (show q ≤ c + n - 1 ∨ q = c + n by omega) with hq | hq
  · rw [h (q - 1) (by omega) (by omega), h q (by omega) (by omega), h (q + 1) (by omega) (by omega)]
  · subst hq
    have hy : y (c + n) = true := by rw [← h _ (by omega) (by omega)]; exact hx
    rw [hx, hy, h (c + n - 1) (by omega) (by omega)]
    simp [rule]

theorem setCell_eq_self (x : Int → Bool) (p : Int) (b : Bool) (h : x p = b) : setCell x p b = x := by
  funext q; by_cases hq : q = p
  · subst hq; simp [setCell, h]
  · simp [setCell, hq]

/-- **Eastern OR-collapse, for `evol`.** The cell `evol x (n + 1) c` reads the two eastern cells
`x (c + n)` and `x (c + n + 1)` of its cone only through their `or`. This is the eastern OR-collapse of
`Rule30ConeNoiseStability` (G.P.J.W. Quint with Gemini, `eastern_or_collapse_and_penultimate_influence_law`,
stated there for `coneApex`); it is proved again here for `evol` and `setCell`, where the signed sums of
`Rule30AlgebraicDegree` live, from `right_corner_indep` and `right_corner_indep'`. -/
theorem evol_east_or_collapse (n : Nat) (x : Int → Bool) (c : Int) :
    evol x (n + 1) c =
      evol (setCell (setCell x (c + n) false) (c + n + 1) (x (c + n) || x (c + n + 1))) (n + 1) c := by
  have key : ∀ z : Int → Bool, z (c + n + 1) = true → ∀ b : Bool,
      evol z (n + 1) c = evol (setCell z (c + n) b) (n + 1) c := by
    intro z hz b
    apply right_corner_indep (n + 1) z _ c
    · have e : c + ((n + 1 : Nat) : Int) = c + n + 1 := by omega
      rw [e]; exact hz
    · intro q _ _ hq
      simp only [setCell]; rw [ite_eq_right (by omega)]
  have hne : c + (n : Int) + 1 ≠ c + n := by omega
  cases h1 : x (c + n + 1) <;> cases h0 : x (c + n)
  · simp only [Bool.or_false]
    rw [setCell_eq_self x _ false h0, setCell_eq_self x _ false h1]
  · simp only [Bool.or_false]
    have h2 : evol x (n + 1) c = evol (setCell x (c + n + 1) true) (n + 1) c :=
      right_corner_indep' n x _ c h0 (fun q _ _ => by simp only [setCell]; rw [ite_eq_right (by omega)])
    rw [h2, key (setCell x (c + n + 1) true) (by simp [setCell]) false, setCell_comm' x true false hne]
  · simp only [Bool.or_true]
    rw [setCell_eq_self x _ false h0, setCell_eq_self x _ true h1]
  · simp only [Bool.or_true]
    rw [key x h1 false, setCell_eq_self (setCell x (c + n) false) (c + n + 1) true
      (by simp [setCell, hne, h1])]

/-- A signed sum vanishes when `f` does not read one of the summed cells. -/
theorem sss_zero_of_indep (f : (Int → Bool) → Bool) (v : Int) :
    ∀ (vars : List Int) (base : Int → Bool), DistinctList vars → v ∈ vars →
      (∀ x : Int → Bool, (∀ q, q ∉ vars → x q = base q) →
        f (setCell x v false) = f (setCell x v true)) →
      signedSubcubeSum base vars f = 0
  | [], _, _, hv, _ => by simp at hv
  | u :: vs, base, hd, hv, h => by
    cases hd with
    | cons hu hvs =>
      rw [sss_cons]
      by_cases huv : u = v
      · rw [← huv] at h
        rw [signedSubcubeSum_setCell f u false vs base hu,
          signedSubcubeSum_setCell f u true vs base hu,
          signedSubcubeSum_congr (fun x => f (setCell x u false)) (fun x => f (setCell x u true)) vs base
            (fun x hx => h x (fun q hq => hx q (fun hm => hq (List.mem_cons_of_mem _ hm))))]
        omega
      · have hv' : v ∈ vs := by
          rcases List.mem_cons.mp hv with e | e
          · exact absurd e.symm huv
          · exact e
        have sub : ∀ b : Bool, ∀ x : Int → Bool, (∀ q, q ∉ vs → x q = setCell base u b q) →
            ∀ q, q ∉ u :: vs → x q = base q := by
          intro b x hx q hq
          have hqu : q ≠ u := fun e => hq (e ▸ List.mem_cons_self)
          rw [hx q (fun hm => hq (List.mem_cons_of_mem _ hm))]; simp [setCell, hqu]
        rw [sss_zero_of_indep f v vs _ hvs hv' (fun x hx => h x (sub false x hx)),
          sss_zero_of_indep f v vs _ hvs hv' (fun x hx => h x (sub true x hx))]
        omega

/-- Summing out a cell in the middle of the list. -/
theorem sss_mid (f : (Int → Bool) → Bool) (u : Int) (m : List Int) :
    ∀ (l : List Int) (base : Int → Bool), u ∉ l →
      signedSubcubeSum base (l ++ u :: m) f =
        signedSubcubeSum (setCell base u false) (l ++ m) f -
          signedSubcubeSum (setCell base u true) (l ++ m) f
  | [], _, _ => rfl
  | w :: l, base, hu => by
    have huw : w ≠ u := fun e => hu (e ▸ List.mem_cons_self)
    have hul : u ∉ l := fun e => hu (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, sss_cons]
    rw [sss_mid f u m l _ hul, sss_mid f u m l _ hul,
      setCell_comm' base false false huw, setCell_comm' base false true huw,
      setCell_comm' base true false huw, setCell_comm' base true true huw]
    omega

/-- **Right-corner drop.** Summing out the right corner `x n` of the cone of `evol · n 0`, with
`x (n - 1)` summed too, gives the sum with the corner white: the black half vanishes. -/
theorem drop_right_corner (n : Nat) (r : Int) (hr : (n : Int) = r) (base : Int → Bool)
    (l m : List Int) (hd : DistinctList (l ++ m)) (hnm : r ∉ l ++ m) (hm : r - 1 ∈ l ++ m) :
    signedSubcubeSum base (l ++ r :: m) (fun x => evol x n 0) =
      signedSubcubeSum (setCell base r false) (l ++ m) (fun x => evol x n 0) := by
  subst hr
  have hnl : (n : Int) ∉ l := fun e => hnm (List.mem_append.mpr (Or.inl e))
  rw [sss_mid _ _ _ l base hnl,
    sss_zero_of_indep _ ((n : Int) - 1) (l ++ m) (setCell base (n : Int) true) hd hm]
  · omega
  · intro x hx
    have hxn : x n = true := by rw [hx _ hnm]; simp [setCell]
    apply right_corner_indep n _ _ 0
    · simp only [setCell, Int.zero_add]; rw [ite_eq_right (by omega)]; exact hxn
    · intro q _ _ hq
      simp only [setCell]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Second right-corner drop.** Summing out `x (n - 1)` (`1 ≤ n`), with the corner `x n` summed
too, gives the sum with `x (n - 1)` white. -/
theorem drop_second_right (n : Nat) (hn : 1 ≤ n) (r : Int) (hr : (n : Int) - 1 = r)
    (base : Int → Bool) (l m : List Int) (hd : DistinctList (l ++ m)) (hnm : r ∉ l ++ m)
    (hm : r + 1 ∈ l ++ m) :
    signedSubcubeSum base (l ++ r :: m) (fun x => evol x n 0) =
      signedSubcubeSum (setCell base r false) (l ++ m) (fun x => evol x n 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnl : r ∉ l := fun e => hnm (List.mem_append.mpr (Or.inl e))
  rw [sss_mid _ _ _ l base hnl, sss_zero_of_indep _ (r + 1) (l ++ m) (setCell base r true) hd hm]
  · omega
  · intro x hx
    have hxr : x r = true := by rw [hx _ hnm]; simp [setCell]
    have e : (0 : Int) + k = r := by omega
    apply right_corner_indep' k _ _ 0
    · simp only [setCell]; rw [e, ite_eq_right (by omega)]; exact hxr
    · intro q _ _
      simp only [setCell]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem coneVarsDesc_succ_append (a : Int) :
    ∀ K : Nat, coneVarsDesc a (K + 1) = coneVarsDesc (a - 1) K ++ [a]
  | 0 => by simp [coneVarsDesc]
  | K + 1 => by
    rw [show coneVarsDesc a (K + 1 + 1) = (a - ((K + 1 : Nat) : Int)) :: coneVarsDesc a (K + 1)
      from rfl, coneVarsDesc_succ_append a K]
    show _ = ((a - 1) - (K : Int)) :: (coneVarsDesc (a - 1) K ++ [a])
    congr 1; omega

theorem mem_coneVarsDesc' (a q : Int) : ∀ K : Nat, q ∈ coneVarsDesc a K ↔ a - K < q ∧ q ≤ a
  | 0 => by simp only [coneVarsDesc, List.not_mem_nil, false_iff]; omega
  | K + 1 => by
    rw [show coneVarsDesc a (K + 1) = (a - (K : Int)) :: coneVarsDesc a K from rfl, List.mem_cons,
      mem_coneVarsDesc' a q K]
    omega

theorem distinct_coneVarsDesc (a : Int) : ∀ K : Nat, DistinctList (coneVarsDesc a K)
  | 0 => .nil
  | K + 1 => .cons (by rw [mem_coneVarsDesc']; omega) (distinct_coneVarsDesc a K)

theorem setCell_white (p : Int) : setCell (fun _ : Int => false) p false = fun _ => false := by
  funext q; by_cases h : q = p <;> simp [setCell, h]

/-- **Interior formula.** For `1 ≤ n`, `rule30Delta n` is twice the signed sum over the `2 n - 1`
interior cells `-(n - 1), …, n - 1` with both corners `x (-n)` and `x n` white. -/
theorem rule30Delta_eq_interior (n : Nat) (hn : 1 ≤ n) :
    rule30Delta n = 2 * signedSubcubeSum (fun _ => false)
      (coneVarsDesc ((n : Int) - 1) (2 * n - 1)) (fun x => evol x n 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
  have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hmem := fun q => mem_coneVarsDesc' (((k + 1 : Nat) : Int) - 1) q (2 * k + 1)
  have h1 : -(((k + 1 : Nat) : Int)) ∉
      coneVarsDesc (((k + 1 : Nat) : Int) - 1) (2 * k + 1) ++ [((k + 1 : Nat) : Int)] := by
    rw [List.mem_append, hmem, List.mem_singleton]; omega
  have h3 : DistinctList (coneVarsDesc (((k + 1 : Nat) : Int) - 1) (2 * k + 1) ++ []) := by
    rw [List.append_nil]; exact distinct_coneVarsDesc _ _
  have h4 : ((k + 1 : Nat) : Int) ∉ coneVarsDesc (((k + 1 : Nat) : Int) - 1) (2 * k + 1) ++ [] := by
    rw [List.append_nil, hmem]; omega
  have h5 : ((k + 1 : Nat) : Int) - 1 ∈ coneVarsDesc (((k + 1 : Nat) : Int) - 1) (2 * k + 1) ++ [] := by
    rw [List.append_nil, hmem]; omega
  unfold rule30Delta
  rw [e1, e2, show coneVarsDesc ((k + 1 : Nat) : Int) (2 * k + 1 + 1 + 1) =
      (((k + 1 : Nat) : Int) - ((2 * k + 1 + 1 : Nat) : Int)) ::
        coneVarsDesc ((k + 1 : Nat) : Int) (2 * k + 1 + 1) from rfl,
    coneVarsDesc_succ_append _ (2 * k + 1),
    show ((k + 1 : Nat) : Int) - ((2 * k + 1 + 1 : Nat) : Int) = -(((k + 1 : Nat) : Int)) by omega,
    corner_halving (k + 1) _ _ h1 (by simp), setCell_white,
    drop_right_corner (k + 1) _ rfl _ _ [] h3 h4 h5, setCell_white, List.append_nil]

theorem coneVarsDesc_two_back (a : Int) (K : Nat) :
    coneVarsDesc a (K + 2) = coneVarsDesc (a - 2) K ++ (a - 1) :: [a] := by
  rw [show K + 2 = (K + 1) + 1 from rfl, coneVarsDesc_succ_append, coneVarsDesc_succ_append,
    show a - 1 - 1 = a - 2 by omega]
  simp only [List.append_assoc, List.singleton_append]

theorem distinct_append_single {l : List Int} {a : Int} (hl : DistinctList l) (ha : a ∉ l) :
    DistinctList (l ++ [a]) := by
  induction hl with
  | nil => exact .cons (by simp) .nil
  | @cons x xs hx hxs ih =>
    refine .cons ?_ (ih (fun h => ha (List.mem_cons_of_mem _ h)))
    intro hm
    rcases List.mem_append.mp hm with h | h
    · exact hx h
    · rw [List.mem_singleton] at h
      exact ha (by rw [← h]; exact List.mem_cons_self)

/-- **Right-corner faces.** For `1 ≤ n`: with the right corner `x n` black, the signed sum of
`evol · n 0` over the other `2 n` cells of the cone vanishes; with it white, it is `rule30Delta n`. -/
theorem face_right_corner (n : Nat) (hn : 1 ≤ n) :
    signedSubcubeSum (setCell (fun _ => false) (n : Int) true)
        (coneVarsDesc ((n : Int) - 1) (2 * n)) (fun x => evol x n 0) = 0 ∧
      signedSubcubeSum (setCell (fun _ => false) (n : Int) false)
        (coneVarsDesc ((n : Int) - 1) (2 * n)) (fun x => evol x n 0) = rule30Delta n := by
  have hmem := fun q => mem_coneVarsDesc' ((n : Int) - 1) q (2 * n)
  have h0 : signedSubcubeSum (setCell (fun _ => false) (n : Int) true)
      (coneVarsDesc ((n : Int) - 1) (2 * n)) (fun x => evol x n 0) = 0 := by
    apply sss_zero_of_indep _ ((n : Int) - 1) _ _ (distinct_coneVarsDesc _ _) (by rw [hmem]; omega)
    intro x hx
    have hxn : x n = true := by rw [hx _ (by rw [hmem]; omega)]; simp [setCell]
    apply right_corner_indep n _ _ 0
    · simp only [setCell, Int.zero_add]; rw [ite_eq_right (by omega)]; exact hxn
    · intro q _ _ hq
      simp only [setCell]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨h0, ?_⟩
  have hnl : (n : Int) ∉ coneVarsDesc ((n : Int) - 1) (2 * n) := by rw [hmem]; omega
  unfold rule30Delta
  rw [coneVarsDesc_succ_append, sss_mid _ _ _ _ _ hnl, List.append_nil, h0]
  omega

/-- **Faces of the corner's neighbor.** For `1 ≤ n`: with `x (n - 1)` black, the signed sum of
`evol · n 0` over the other `2 n` cells of the cone vanishes; with it white, it is
`rule30Delta n`. -/
theorem face_second_right (n : Nat) (hn : 1 ≤ n) :
    signedSubcubeSum (setCell (fun _ => false) ((n : Int) - 1) true)
        (coneVarsDesc ((n : Int) - 2) (2 * n - 1) ++ [(n : Int)]) (fun x => evol x n 0) = 0 ∧
      signedSubcubeSum (setCell (fun _ => false) ((n : Int) - 1) false)
        (coneVarsDesc ((n : Int) - 2) (2 * n - 1) ++ [(n : Int)]) (fun x => evol x n 0) =
        rule30Delta n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hmem := fun q => mem_coneVarsDesc' (((k + 1 : Nat) : Int) - 2) q (2 * (k + 1) - 1)
  have hd : DistinctList (coneVarsDesc (((k + 1 : Nat) : Int) - 2) (2 * (k + 1) - 1) ++
      [((k + 1 : Nat) : Int)]) :=
    distinct_append_single (distinct_coneVarsDesc _ _) (by rw [hmem]; omega)
  have h0 : signedSubcubeSum (setCell (fun _ => false) (((k + 1 : Nat) : Int) - 1) true)
      (coneVarsDesc (((k + 1 : Nat) : Int) - 2) (2 * (k + 1) - 1) ++ [((k + 1 : Nat) : Int)])
      (fun x => evol x (k + 1) 0) = 0 := by
    apply sss_zero_of_indep _ ((k + 1 : Nat) : Int) _ _ hd (by simp)
    intro x hx
    have hxr : x (((k + 1 : Nat) : Int) - 1) = true := by
      rw [hx _ (by rw [List.mem_append, hmem, List.mem_singleton]; omega)]; simp [setCell]
    have e : (0 : Int) + k = ((k + 1 : Nat) : Int) - 1 := by omega
    apply right_corner_indep' k _ _ 0
    · simp only [setCell]; rw [e, ite_eq_right (by omega)]; exact hxr
    · intro q _ _
      simp only [setCell]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨h0, ?_⟩
  have hnl : ((k + 1 : Nat) : Int) - 1 ∉ coneVarsDesc (((k + 1 : Nat) : Int) - 2) (2 * (k + 1) - 1) := by
    rw [hmem]; omega
  unfold rule30Delta
  rw [show 2 * (k + 1) + 1 = (2 * (k + 1) - 1) + 2 by omega, coneVarsDesc_two_back,
    sss_mid _ _ _ _ _ hnl, h0]
  omega

/-! ### 12. Kernel-checked values

Each `*_c…` lemma evaluates one bit-sliced chunk of at most 24 summed cells in the kernel
(`decide +kernel` on `fastSigned`); the `*_n…` lemmas add chunks up the `sss_cons` tree.
Elaboration is kept sequential so that only one chunk is in memory at a time. -/

set_option Elab.async false

private theorem rule30Delta_zero : rule30Delta 0 = -1 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_one : rule30Delta 1 = -2 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_two : rule30Delta 2 = -4 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_three : rule30Delta 3 = -4 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_four : rule30Delta 4 = -4 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_five : rule30Delta 5 = -4 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_six : rule30Delta 6 = 8 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_seven : rule30Delta 7 = -4 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_eight : rule30Delta 8 = -20 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_nine : rule30Delta 9 = 16 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_ten : rule30Delta 10 = 12 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem rule30Delta_eleven : rule30Delta 11 = -16 := by
  rw [rule30Delta, fastSigned_eq _ _ _ (distinct_coneVarsDesc _ _)]; decide +kernel

private theorem dI12 :
    signedSubcubeSum (fun _ => false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] (fun x => evol x 12 0) = 58 := by
  rw [fastSigned_eq 12 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem rule30Delta_twelve : rule30Delta 12 = 116 := by
  have e : coneVarsDesc (((12 : Nat) : Int) - 1) (2 * 12 - 1) = [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  rw [rule30Delta_eq_interior 12 (by decide), e, dI12] <;> omega

private theorem dI13_c0 :
    signedSubcubeSum (setCell (fun _ => false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 13 0) = 69 := by
  rw [fastSigned_eq 13 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI13_c1 :
    signedSubcubeSum (setCell (fun _ => false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 13 0) = 63 := by
  rw [fastSigned_eq 13 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI13 :
    signedSubcubeSum (fun _ => false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 13 0) = 6 := by
  rw [sss_cons, dI13_c0, dI13_c1] <;> omega

private theorem rule30Delta_thirteen : rule30Delta 13 = 12 := by
  have e : coneVarsDesc (((13 : Nat) : Int) - 1) (2 * 13 - 1) = [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [rule30Delta_eq_interior 13 (by decide), e, dI13] <;> omega

private theorem dI14_c000 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) false) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI14_c001 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) false) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 15 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI14_n00 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -13 := by
  rw [sss_cons, dI14_c000, dI14_c001] <;> omega

private theorem dI14_c010 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) false) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI14_c011 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) false) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 30 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI14_n01 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -28 := by
  rw [sss_cons, dI14_c010, dI14_c011] <;> omega

private theorem dI14_n0 :
    signedSubcubeSum (setCell (fun _ => false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 15 := by
  rw [sss_cons, dI14_n00, dI14_n01] <;> omega

private theorem dI14_c100 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) true) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -41 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI14_c101 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) true) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI14_n10 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -39 := by
  rw [sss_cons, dI14_c100, dI14_c101] <;> omega

private theorem dI14_c110 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) true) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -21 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI14_c111 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) true) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 33 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI14_n11 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -54 := by
  rw [sss_cons, dI14_c110, dI14_c111] <;> omega

private theorem dI14_n1 :
    signedSubcubeSum (setCell (fun _ => false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 15 := by
  rw [sss_cons, dI14_n10, dI14_n11] <;> omega

private theorem dI14 :
    signedSubcubeSum (fun _ => false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 0 := by
  rw [sss_cons, dI14_n0, dI14_n1] <;> omega

private theorem rule30Delta_fourteen : rule30Delta 14 = 0 := by
  have e : coneVarsDesc (((14 : Nat) : Int) - 1) (2 * 14 - 1) = [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide
  rw [rule30Delta_eq_interior 14 (by decide), e, dI14] <;> omega

private theorem dI15_c00000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 19 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c00001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 36 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n0000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -17 := by
  rw [sss_cons, dI15_c00000, dI15_c00001] <;> omega

private theorem dI15_c00010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -18 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c00011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -2 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n0001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -16 := by
  rw [sss_cons, dI15_c00010, dI15_c00011] <;> omega

private theorem dI15_n000 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -1 := by
  rw [sss_cons, dI15_n0000, dI15_n0001] <;> omega

private theorem dI15_c00100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -6 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c00101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 42 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n0010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -48 := by
  rw [sss_cons, dI15_c00100, dI15_c00101] <;> omega

private theorem dI15_c00110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 31 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c00111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 15 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n0011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 16 := by
  rw [sss_cons, dI15_c00110, dI15_c00111] <;> omega

private theorem dI15_n001 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -64 := by
  rw [sss_cons, dI15_n0010, dI15_n0011] <;> omega

private theorem dI15_n00 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-14) false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 63 := by
  rw [sss_cons, dI15_n000, dI15_n001] <;> omega

private theorem dI15_c01000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 38 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c01001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -28 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n0100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 66 := by
  rw [sss_cons, dI15_c01000, dI15_c01001] <;> omega

private theorem dI15_c01010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -48 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c01011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -7 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n0101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -41 := by
  rw [sss_cons, dI15_c01010, dI15_c01011] <;> omega

private theorem dI15_n010 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 107 := by
  rw [sss_cons, dI15_n0100, dI15_n0101] <;> omega

private theorem dI15_c01100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 18 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c01101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 16 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n0110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 2 := by
  rw [sss_cons, dI15_c01100, dI15_c01101] <;> omega

private theorem dI15_c01110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -32 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c01111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 21 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n0111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -53 := by
  rw [sss_cons, dI15_c01110, dI15_c01111] <;> omega

private theorem dI15_n011 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-14) false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 55 := by
  rw [sss_cons, dI15_n0110, dI15_n0111] <;> omega

private theorem dI15_n01 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-14) false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 52 := by
  rw [sss_cons, dI15_n010, dI15_n011] <;> omega

private theorem dI15_n0 :
    signedSubcubeSum (setCell (fun _ => false) (-14) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 11 := by
  rw [sss_cons, dI15_n00, dI15_n01] <;> omega

private theorem dI15_c10000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 15 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c10001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 21 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n1000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -6 := by
  rw [sss_cons, dI15_c10000, dI15_c10001] <;> omega

private theorem dI15_c10010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 0 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c10011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -26 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n1001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 26 := by
  rw [sss_cons, dI15_c10010, dI15_c10011] <;> omega

private theorem dI15_n100 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -32 := by
  rw [sss_cons, dI15_n1000, dI15_n1001] <;> omega

private theorem dI15_c10100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 19 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c10101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 10 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n1010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 9 := by
  rw [sss_cons, dI15_c10100, dI15_c10101] <;> omega

private theorem dI15_c10110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 2 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c10111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 18 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n1011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -16 := by
  rw [sss_cons, dI15_c10110, dI15_c10111] <;> omega

private theorem dI15_n101 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 25 := by
  rw [sss_cons, dI15_n1010, dI15_n1011] <;> omega

private theorem dI15_n10 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-14) true) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -57 := by
  rw [sss_cons, dI15_n100, dI15_n101] <;> omega

private theorem dI15_c11000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 4 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c11001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -15 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n1100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 19 := by
  rw [sss_cons, dI15_c11000, dI15_c11001] <;> omega

private theorem dI15_c11010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -32 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c11011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -15 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n1101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -17 := by
  rw [sss_cons, dI15_c11010, dI15_c11011] <;> omega

private theorem dI15_n110 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 36 := by
  rw [sss_cons, dI15_n1100, dI15_n1101] <;> omega

private theorem dI15_c11100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 11 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c11101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 12 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n1110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -1 := by
  rw [sss_cons, dI15_c11100, dI15_c11101] <;> omega

private theorem dI15_c11110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -33 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_c11111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 24 := by
  rw [fastSigned_eq 15 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI15_n1111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -57 := by
  rw [sss_cons, dI15_c11110, dI15_c11111] <;> omega

private theorem dI15_n111 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-14) true) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 56 := by
  rw [sss_cons, dI15_n1110, dI15_n1111] <;> omega

private theorem dI15_n11 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-14) true) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -20 := by
  rw [sss_cons, dI15_n110, dI15_n111] <;> omega

private theorem dI15_n1 :
    signedSubcubeSum (setCell (fun _ => false) (-14) true) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = -37 := by
  rw [sss_cons, dI15_n10, dI15_n11] <;> omega

private theorem dI15 :
    signedSubcubeSum (fun _ => false) [-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 15 0) = 48 := by
  rw [sss_cons, dI15_n0, dI15_n1] <;> omega

private theorem rule30Delta_fifteen : rule30Delta 15 = 96 := by
  have e : coneVarsDesc (((15 : Nat) : Int) - 1) (2 * 15 - 1) = [-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  rw [rule30Delta_eq_interior 15 (by decide), e, dI15] <;> omega

private theorem dI16_c0000000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 10 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0000001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n000000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 8 := by
  rw [sss_cons, dI16_c0000000, dI16_c0000001] <;> omega

private theorem dI16_c0000010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -9 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0000011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 19 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n000001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -28 := by
  rw [sss_cons, dI16_c0000010, dI16_c0000011] <;> omega

private theorem dI16_n00000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 36 := by
  rw [sss_cons, dI16_n000000, dI16_n000001] <;> omega

private theorem dI16_c0000100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 26 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0000101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -12 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n000010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 38 := by
  rw [sss_cons, dI16_c0000100, dI16_c0000101] <;> omega

private theorem dI16_c0000110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 39 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0000111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -32 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n000011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 71 := by
  rw [sss_cons, dI16_c0000110, dI16_c0000111] <;> omega

private theorem dI16_n00001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -33 := by
  rw [sss_cons, dI16_n000010, dI16_n000011] <;> omega

private theorem dI16_n0000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 69 := by
  rw [sss_cons, dI16_n00000, dI16_n00001] <;> omega

private theorem dI16_c0001000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -33 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0001001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -9 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n000100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -24 := by
  rw [sss_cons, dI16_c0001000, dI16_c0001001] <;> omega

private theorem dI16_c0001010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -17 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0001011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -12 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n000101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -5 := by
  rw [sss_cons, dI16_c0001010, dI16_c0001011] <;> omega

private theorem dI16_n00010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -19 := by
  rw [sss_cons, dI16_n000100, dI16_n000101] <;> omega

private theorem dI16_c0001100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -7 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0001101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n000110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -5 := by
  rw [sss_cons, dI16_c0001100, dI16_c0001101] <;> omega

private theorem dI16_c0001110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 12 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0001111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 0 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n000111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 12 := by
  rw [sss_cons, dI16_c0001110, dI16_c0001111] <;> omega

private theorem dI16_n00011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -17 := by
  rw [sss_cons, dI16_n000110, dI16_n000111] <;> omega

private theorem dI16_n0001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -2 := by
  rw [sss_cons, dI16_n00010, dI16_n00011] <;> omega

private theorem dI16_n000 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 71 := by
  rw [sss_cons, dI16_n0000, dI16_n0001] <;> omega

private theorem dI16_c0010000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0010001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -11 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n001000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 14 := by
  rw [sss_cons, dI16_c0010000, dI16_c0010001] <;> omega

private theorem dI16_c0010010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0010011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -18 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n001001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 15 := by
  rw [sss_cons, dI16_c0010010, dI16_c0010011] <;> omega

private theorem dI16_n00100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -1 := by
  rw [sss_cons, dI16_n001000, dI16_n001001] <;> omega

private theorem dI16_c0010100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 0 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0010101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -4 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n001010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 4 := by
  rw [sss_cons, dI16_c0010100, dI16_c0010101] <;> omega

private theorem dI16_c0010110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 32 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0010111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 11 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n001011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 21 := by
  rw [sss_cons, dI16_c0010110, dI16_c0010111] <;> omega

private theorem dI16_n00101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -17 := by
  rw [sss_cons, dI16_n001010, dI16_n001011] <;> omega

private theorem dI16_n0010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 16 := by
  rw [sss_cons, dI16_n00100, dI16_n00101] <;> omega

private theorem dI16_c0011000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 15 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0011001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 14 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n001100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 1 := by
  rw [sss_cons, dI16_c0011000, dI16_c0011001] <;> omega

private theorem dI16_c0011010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0011011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 10 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n001101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -13 := by
  rw [sss_cons, dI16_c0011010, dI16_c0011011] <;> omega

private theorem dI16_n00110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 14 := by
  rw [sss_cons, dI16_n001100, dI16_n001101] <;> omega

private theorem dI16_c0011100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 0 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0011101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -12 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n001110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 12 := by
  rw [sss_cons, dI16_c0011100, dI16_c0011101] <;> omega

private theorem dI16_c0011110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 23 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0011111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -5 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n001111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 28 := by
  rw [sss_cons, dI16_c0011110, dI16_c0011111] <;> omega

private theorem dI16_n00111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -16 := by
  rw [sss_cons, dI16_n001110, dI16_n001111] <;> omega

private theorem dI16_n0011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 30 := by
  rw [sss_cons, dI16_n00110, dI16_n00111] <;> omega

private theorem dI16_n001 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -14 := by
  rw [sss_cons, dI16_n0010, dI16_n0011] <;> omega

private theorem dI16_n00 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-15) false) (-14) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 85 := by
  rw [sss_cons, dI16_n000, dI16_n001] <;> omega

private theorem dI16_c0100000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 22 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0100001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 9 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n010000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 13 := by
  rw [sss_cons, dI16_c0100000, dI16_c0100001] <;> omega

private theorem dI16_c0100010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 8 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0100011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -20 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n010001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 28 := by
  rw [sss_cons, dI16_c0100010, dI16_c0100011] <;> omega

private theorem dI16_n01000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -15 := by
  rw [sss_cons, dI16_n010000, dI16_n010001] <;> omega

private theorem dI16_c0100100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 6 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0100101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 11 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n010010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -5 := by
  rw [sss_cons, dI16_c0100100, dI16_c0100101] <;> omega

private theorem dI16_c0100110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0100111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 15 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n010011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -12 := by
  rw [sss_cons, dI16_c0100110, dI16_c0100111] <;> omega

private theorem dI16_n01001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 7 := by
  rw [sss_cons, dI16_n010010, dI16_n010011] <;> omega

private theorem dI16_n0100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -22 := by
  rw [sss_cons, dI16_n01000, dI16_n01001] <;> omega

private theorem dI16_c0101000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -41 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0101001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 16 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n010100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -57 := by
  rw [sss_cons, dI16_c0101000, dI16_c0101001] <;> omega

private theorem dI16_c0101010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 6 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0101011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n010101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [sss_cons, dI16_c0101010, dI16_c0101011] <;> omega

private theorem dI16_n01010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -60 := by
  rw [sss_cons, dI16_n010100, dI16_n010101] <;> omega

private theorem dI16_c0101100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -10 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0101101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 10 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n010110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -20 := by
  rw [sss_cons, dI16_c0101100, dI16_c0101101] <;> omega

private theorem dI16_c0101110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -14 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0101111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 14 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n010111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -28 := by
  rw [sss_cons, dI16_c0101110, dI16_c0101111] <;> omega

private theorem dI16_n01011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 8 := by
  rw [sss_cons, dI16_n010110, dI16_n010111] <;> omega

private theorem dI16_n0101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -68 := by
  rw [sss_cons, dI16_n01010, dI16_n01011] <;> omega

private theorem dI16_n010 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 46 := by
  rw [sss_cons, dI16_n0100, dI16_n0101] <;> omega

private theorem dI16_c0110000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -22 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0110001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 7 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n011000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -29 := by
  rw [sss_cons, dI16_c0110000, dI16_c0110001] <;> omega

private theorem dI16_c0110010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 23 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0110011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -21 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n011001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 44 := by
  rw [sss_cons, dI16_c0110010, dI16_c0110011] <;> omega

private theorem dI16_n01100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -73 := by
  rw [sss_cons, dI16_n011000, dI16_n011001] <;> omega

private theorem dI16_c0110100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -15 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0110101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -20 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n011010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 5 := by
  rw [sss_cons, dI16_c0110100, dI16_c0110101] <;> omega

private theorem dI16_c0110110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -8 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0110111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -22 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n011011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 14 := by
  rw [sss_cons, dI16_c0110110, dI16_c0110111] <;> omega

private theorem dI16_n01101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -9 := by
  rw [sss_cons, dI16_n011010, dI16_n011011] <;> omega

private theorem dI16_n0110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -64 := by
  rw [sss_cons, dI16_n01100, dI16_n01101] <;> omega

private theorem dI16_c0111000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 0 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0111001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -19 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n011100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 19 := by
  rw [sss_cons, dI16_c0111000, dI16_c0111001] <;> omega

private theorem dI16_c0111010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 13 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0111011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n011101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 10 := by
  rw [sss_cons, dI16_c0111010, dI16_c0111011] <;> omega

private theorem dI16_n01110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 9 := by
  rw [sss_cons, dI16_n011100, dI16_n011101] <;> omega

private theorem dI16_c0111100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -4 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0111101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -13 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n011110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 9 := by
  rw [sss_cons, dI16_c0111100, dI16_c0111101] <;> omega

private theorem dI16_c0111110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -24 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c0111111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 14 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n011111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -38 := by
  rw [sss_cons, dI16_c0111110, dI16_c0111111] <;> omega

private theorem dI16_n01111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 47 := by
  rw [sss_cons, dI16_n011110, dI16_n011111] <;> omega

private theorem dI16_n0111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -38 := by
  rw [sss_cons, dI16_n01110, dI16_n01111] <;> omega

private theorem dI16_n011 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-15) false) (-14) true) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -26 := by
  rw [sss_cons, dI16_n0110, dI16_n0111] <;> omega

private theorem dI16_n01 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-15) false) (-14) true) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 72 := by
  rw [sss_cons, dI16_n010, dI16_n011] <;> omega

private theorem dI16_n0 :
    signedSubcubeSum (setCell (fun _ => false) (-15) false) [-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 13 := by
  rw [sss_cons, dI16_n00, dI16_n01] <;> omega

private theorem dI16_c1000000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1000001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -26 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n100000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 29 := by
  rw [sss_cons, dI16_c1000000, dI16_c1000001] <;> omega

private theorem dI16_c1000010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 17 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1000011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 5 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n100001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 12 := by
  rw [sss_cons, dI16_c1000010, dI16_c1000011] <;> omega

private theorem dI16_n10000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 17 := by
  rw [sss_cons, dI16_n100000, dI16_n100001] <;> omega

private theorem dI16_c1000100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1000101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -10 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n100010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 12 := by
  rw [sss_cons, dI16_c1000100, dI16_c1000101] <;> omega

private theorem dI16_c1000110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -12 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1000111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 11 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n100011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -23 := by
  rw [sss_cons, dI16_c1000110, dI16_c1000111] <;> omega

private theorem dI16_n10001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 35 := by
  rw [sss_cons, dI16_n100010, dI16_n100011] <;> omega

private theorem dI16_n1000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -18 := by
  rw [sss_cons, dI16_n10000, dI16_n10001] <;> omega

private theorem dI16_c1001000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -5 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1001001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 5 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n100100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -10 := by
  rw [sss_cons, dI16_c1001000, dI16_c1001001] <;> omega

private theorem dI16_c1001010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1001011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -21 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n100101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 24 := by
  rw [sss_cons, dI16_c1001010, dI16_c1001011] <;> omega

private theorem dI16_n10010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -34 := by
  rw [sss_cons, dI16_n100100, dI16_n100101] <;> omega

private theorem dI16_c1001100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -1 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1001101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -30 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n100110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 29 := by
  rw [sss_cons, dI16_c1001100, dI16_c1001101] <;> omega

private theorem dI16_c1001110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -18 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1001111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 1 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n100111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -19 := by
  rw [sss_cons, dI16_c1001110, dI16_c1001111] <;> omega

private theorem dI16_n10011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 48 := by
  rw [sss_cons, dI16_n100110, dI16_n100111] <;> omega

private theorem dI16_n1001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -82 := by
  rw [sss_cons, dI16_n10010, dI16_n10011] <;> omega

private theorem dI16_n100 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 64 := by
  rw [sss_cons, dI16_n1000, dI16_n1001] <;> omega

private theorem dI16_c1010000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -20 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1010001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 24 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n101000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -44 := by
  rw [sss_cons, dI16_c1010000, dI16_c1010001] <;> omega

private theorem dI16_c1010010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 9 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1010011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n101001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 7 := by
  rw [sss_cons, dI16_c1010010, dI16_c1010011] <;> omega

private theorem dI16_n10100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -51 := by
  rw [sss_cons, dI16_n101000, dI16_n101001] <;> omega

private theorem dI16_c1010100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 17 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1010101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -6 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n101010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 23 := by
  rw [sss_cons, dI16_c1010100, dI16_c1010101] <;> omega

private theorem dI16_c1010110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1010111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 1 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n101011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 1 := by
  rw [sss_cons, dI16_c1010110, dI16_c1010111] <;> omega

private theorem dI16_n10101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 22 := by
  rw [sss_cons, dI16_n101010, dI16_n101011] <;> omega

private theorem dI16_n1010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -73 := by
  rw [sss_cons, dI16_n10100, dI16_n10101] <;> omega

private theorem dI16_c1011000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -1 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1011001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 7 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n101100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -8 := by
  rw [sss_cons, dI16_c1011000, dI16_c1011001] <;> omega

private theorem dI16_c1011010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -25 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1011011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 9 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n101101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -34 := by
  rw [sss_cons, dI16_c1011010, dI16_c1011011] <;> omega

private theorem dI16_n10110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 26 := by
  rw [sss_cons, dI16_n101100, dI16_n101101] <;> omega

private theorem dI16_c1011100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -33 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1011101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n101110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -35 := by
  rw [sss_cons, dI16_c1011100, dI16_c1011101] <;> omega

private theorem dI16_c1011110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 38 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1011111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n101111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 35 := by
  rw [sss_cons, dI16_c1011110, dI16_c1011111] <;> omega

private theorem dI16_n10111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -70 := by
  rw [sss_cons, dI16_n101110, dI16_n101111] <;> omega

private theorem dI16_n1011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 96 := by
  rw [sss_cons, dI16_n10110, dI16_n10111] <;> omega

private theorem dI16_n101 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -169 := by
  rw [sss_cons, dI16_n1010, dI16_n1011] <;> omega

private theorem dI16_n10 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-15) true) (-14) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 233 := by
  rw [sss_cons, dI16_n100, dI16_n101] <;> omega

private theorem dI16_c1100000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 25 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1100001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 11 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n110000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 14 := by
  rw [sss_cons, dI16_c1100000, dI16_c1100001] <;> omega

private theorem dI16_c1100010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 12 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1100011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n110001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 10 := by
  rw [sss_cons, dI16_c1100010, dI16_c1100011] <;> omega

private theorem dI16_n11000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 4 := by
  rw [sss_cons, dI16_n110000, dI16_n110001] <;> omega

private theorem dI16_c1100100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 20 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1100101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 7 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n110010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 13 := by
  rw [sss_cons, dI16_c1100100, dI16_c1100101] <;> omega

private theorem dI16_c1100110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1100111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -20 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n110011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 22 := by
  rw [sss_cons, dI16_c1100110, dI16_c1100111] <;> omega

private theorem dI16_n11001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -9 := by
  rw [sss_cons, dI16_n110010, dI16_n110011] <;> omega

private theorem dI16_n1100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 13 := by
  rw [sss_cons, dI16_n11000, dI16_n11001] <;> omega

private theorem dI16_c1101000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -27 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1101001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 12 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n110100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -39 := by
  rw [sss_cons, dI16_c1101000, dI16_c1101001] <;> omega

private theorem dI16_c1101010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -24 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1101011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -8 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n110101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -16 := by
  rw [sss_cons, dI16_c1101010, dI16_c1101011] <;> omega

private theorem dI16_n11010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -23 := by
  rw [sss_cons, dI16_n110100, dI16_n110101] <;> omega

private theorem dI16_c1101100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 20 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1101101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n110110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 18 := by
  rw [sss_cons, dI16_c1101100, dI16_c1101101] <;> omega

private theorem dI16_c1101110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 42 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1101111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 9 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n110111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 33 := by
  rw [sss_cons, dI16_c1101110, dI16_c1101111] <;> omega

private theorem dI16_n11011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -15 := by
  rw [sss_cons, dI16_n110110, dI16_n110111] <;> omega

private theorem dI16_n1101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -8 := by
  rw [sss_cons, dI16_n11010, dI16_n11011] <;> omega

private theorem dI16_n110 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 21 := by
  rw [sss_cons, dI16_n1100, dI16_n1101] <;> omega

private theorem dI16_c1110000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -13 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1110001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 6 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n111000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -19 := by
  rw [sss_cons, dI16_c1110000, dI16_c1110001] <;> omega

private theorem dI16_c1110010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 1 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1110011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 29 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n111001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -28 := by
  rw [sss_cons, dI16_c1110010, dI16_c1110011] <;> omega

private theorem dI16_n11100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 9 := by
  rw [sss_cons, dI16_n111000, dI16_n111001] <;> omega

private theorem dI16_c1110100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 8 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1110101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 4 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n111010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 4 := by
  rw [sss_cons, dI16_c1110100, dI16_c1110101] <;> omega

private theorem dI16_c1110110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -10 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1110111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 18 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n111011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -28 := by
  rw [sss_cons, dI16_c1110110, dI16_c1110111] <;> omega

private theorem dI16_n11101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 32 := by
  rw [sss_cons, dI16_n111010, dI16_n111011] <;> omega

private theorem dI16_n1110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -23 := by
  rw [sss_cons, dI16_n11100, dI16_n11101] <;> omega

private theorem dI16_c1111000 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) false) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 20 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1111001 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) false) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -6 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n111100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) false) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 26 := by
  rw [sss_cons, dI16_c1111000, dI16_c1111001] <;> omega

private theorem dI16_c1111010 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) false) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 7 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1111011 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) false) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 2 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n111101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) false) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 5 := by
  rw [sss_cons, dI16_c1111010, dI16_c1111011] <;> omega

private theorem dI16_n11110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 21 := by
  rw [sss_cons, dI16_n111100, dI16_n111101] <;> omega

private theorem dI16_c1111100 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) true) (-10) false) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1111101 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) true) (-10) false) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 3 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n111110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) true) (-10) false) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 0 := by
  rw [sss_cons, dI16_c1111100, dI16_c1111101] <;> omega

private theorem dI16_c1111110 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) true) (-10) true) (-9) false) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -9 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_c1111111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) true) (-10) true) (-9) true) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -24 := by
  rw [fastSigned_eq 16 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem dI16_n111111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) true) (-10) true) [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 15 := by
  rw [sss_cons, dI16_c1111110, dI16_c1111111] <;> omega

private theorem dI16_n11111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -15 := by
  rw [sss_cons, dI16_n111110, dI16_n111111] <;> omega

private theorem dI16_n1111 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 36 := by
  rw [sss_cons, dI16_n11110, dI16_n11111] <;> omega

private theorem dI16_n111 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-15) true) (-14) true) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -59 := by
  rw [sss_cons, dI16_n1110, dI16_n1111] <;> omega

private theorem dI16_n11 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-15) true) (-14) true) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 80 := by
  rw [sss_cons, dI16_n110, dI16_n111] <;> omega

private theorem dI16_n1 :
    signedSubcubeSum (setCell (fun _ => false) (-15) true) [-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = 153 := by
  rw [sss_cons, dI16_n10, dI16_n11] <;> omega

private theorem dI16 :
    signedSubcubeSum (fun _ => false) [-15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun x => evol x 16 0) = -140 := by
  rw [sss_cons, dI16_n0, dI16_n1] <;> omega

private theorem rule30Delta_sixteen : rule30Delta 16 = -280 := by
  have e : coneVarsDesc (((16 : Nat) : Int) - 1) (2 * 16 - 1) = [-15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [rule30Delta_eq_interior 16 (by decide), e, dI16] <;> omega

/-- **Values of `rule30Delta n` for `n ≤ 16`.** The only zero is `rule30Delta 14 = 0`. -/
theorem rule30Delta_values :
    rule30Delta 0 = -1 ∧ rule30Delta 1 = -2 ∧ rule30Delta 2 = -4 ∧ rule30Delta 3 = -4 ∧ rule30Delta 4 = -4 ∧ rule30Delta 5 = -4 ∧ rule30Delta 6 = 8 ∧ rule30Delta 7 = -4 ∧ rule30Delta 8 = -20 ∧ rule30Delta 9 = 16 ∧ rule30Delta 10 = 12 ∧ rule30Delta 11 = -16 ∧ rule30Delta 12 = 116 ∧ rule30Delta 13 = 12 ∧ rule30Delta 14 = 0 ∧ rule30Delta 15 = 96 ∧ rule30Delta 16 = -280 :=
  ⟨rule30Delta_zero, rule30Delta_one, rule30Delta_two, rule30Delta_three, rule30Delta_four, rule30Delta_five, rule30Delta_six, rule30Delta_seven, rule30Delta_eight, rule30Delta_nine, rule30Delta_ten, rule30Delta_eleven, rule30Delta_twelve, rule30Delta_thirteen, rule30Delta_fourteen, rule30Delta_fifteen, rule30Delta_sixteen⟩

/-! ### 13. A two-level certificate for `n = 14` -/

private theorem v14_m13_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-13) false) 14 false) (-12) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m13_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-13) false) 14 false) (-12) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 15 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m13_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) false) 14 false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -13 := by
  rw [sss_cons, v14_m13_c00, v14_m13_c01] <;> omega

private theorem v14_m13_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-13) false) 14 false) (-12) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m13_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-13) false) 14 false) (-12) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 30 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m13_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-13) false) 14 false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -28 := by
  rw [sss_cons, v14_m13_c10, v14_m13_c11] <;> omega

private theorem v14_m13 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-13) false) 14 false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 15 := by
  rw [sss_cons, v14_m13_n0, v14_m13_n1] <;> omega

private theorem f14_m13 :
    signedSubcubeSum (setCell (fun _ => false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 15 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m13)

private theorem g14_m13 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-13) false) 13 false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 15 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m13

private theorem k14_m13 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m13]; decide)

private theorem k14_14_m13 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-13)), v14_m13]; decide)

private theorem k14_13_m13 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-13)), g14_m13]; decide)

private theorem v14_m12_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-12) false) 14 false) (-13) false) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m12_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-12) false) 14 false) (-13) false) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 15 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m12_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-12) false) 14 false) (-13) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -13 := by
  rw [sss_cons, v14_m12_c00, v14_m12_c01] <;> omega

private theorem v14_m12_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-12) false) 14 false) (-13) true) (-11) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -41 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m12_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-12) false) 14 false) (-13) true) (-11) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m12_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-12) false) 14 false) (-13) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -39 := by
  rw [sss_cons, v14_m12_c10, v14_m12_c11] <;> omega

private theorem v14_m12 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-12) false) 14 false) [-13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 26 := by
  rw [sss_cons, v14_m12_n0, v14_m12_n1] <;> omega

private theorem f14_m12 :
    signedSubcubeSum (setCell (fun _ => false) (-12) false) [-13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 26 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-12) false) [-13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m12)

private theorem g14_m12 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-12) false) 13 false) [-13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 26 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-12) false) [-13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m12

private theorem k14_m12 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-12) false) [-13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m12]; decide)

private theorem k14_14_m12 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-12) false) [-13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-12)), v14_m12]; decide)

private theorem k14_13_m12 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-12) false) [-13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-12)), g14_m12]; decide)

private theorem v14_m11_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-11) false) 14 false) (-13) false) (-12) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m11_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-11) false) 14 false) (-13) false) (-12) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m11_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-11) false) 14 false) (-13) false) [-12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 0 := by
  rw [sss_cons, v14_m11_c00, v14_m11_c01] <;> omega

private theorem v14_m11_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-11) false) 14 false) (-13) true) (-12) false) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -41 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m11_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-11) false) 14 false) (-13) true) (-12) true) [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -21 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m11_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-11) false) 14 false) (-13) true) [-12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -20 := by
  rw [sss_cons, v14_m11_c10, v14_m11_c11] <;> omega

private theorem v14_m11 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-11) false) 14 false) [-13, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 20 := by
  rw [sss_cons, v14_m11_n0, v14_m11_n1] <;> omega

private theorem f14_m11 :
    signedSubcubeSum (setCell (fun _ => false) (-11) false) [-13, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 20 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-11) false) [-13, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m11)

private theorem g14_m11 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-11) false) 13 false) [-13, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 20 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-11) false) [-13, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m11

private theorem k14_m11 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-11) false) [-13, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m11]; decide)

private theorem k14_14_m11 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-11) false) [-13, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-11)), v14_m11]; decide)

private theorem k14_13_m11 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-11) false) [-13, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-11)), g14_m11]; decide)

private theorem v14_m10_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-10) false) 14 false) (-13) false) (-12) false) [-11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 5 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m10_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-10) false) 14 false) (-13) false) (-12) true) [-11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -21 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m10_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-10) false) 14 false) (-13) false) [-12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 26 := by
  rw [sss_cons, v14_m10_c00, v14_m10_c01] <;> omega

private theorem v14_m10_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-10) false) 14 false) (-13) true) (-12) false) [-11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -27 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m10_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-10) false) 14 false) (-13) true) (-12) true) [-11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -67 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m10_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-10) false) 14 false) (-13) true) [-12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 40 := by
  rw [sss_cons, v14_m10_c10, v14_m10_c11] <;> omega

private theorem v14_m10 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-10) false) 14 false) [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -14 := by
  rw [sss_cons, v14_m10_n0, v14_m10_n1] <;> omega

private theorem f14_m10 :
    signedSubcubeSum (setCell (fun _ => false) (-10) false) [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = -14 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-10) false) [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m10)

private theorem g14_m10 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-10) false) 13 false) [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = -14 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-10) false) [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m10

private theorem k14_m10 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-10) false) [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m10]; decide)

private theorem k14_14_m10 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-10) false) [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-10)), v14_m10]; decide)

private theorem k14_13_m10 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-10) false) [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-10)), g14_m10]; decide)

private theorem v14_m9_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-9) false) 14 false) (-13) false) (-12) false) [-11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -11 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m9_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-9) false) 14 false) (-13) false) (-12) true) [-11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 13 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m9_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-9) false) 14 false) (-13) false) [-12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -24 := by
  rw [sss_cons, v14_m9_c00, v14_m9_c01] <;> omega

private theorem v14_m9_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-9) false) 14 false) (-13) true) (-12) false) [-11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 1 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m9_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-9) false) 14 false) (-13) true) (-12) true) [-11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -33 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m9_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-9) false) 14 false) (-13) true) [-12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 34 := by
  rw [sss_cons, v14_m9_c10, v14_m9_c11] <;> omega

private theorem v14_m9 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-9) false) 14 false) [-13, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -58 := by
  rw [sss_cons, v14_m9_n0, v14_m9_n1] <;> omega

private theorem f14_m9 :
    signedSubcubeSum (setCell (fun _ => false) (-9) false) [-13, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = -58 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-9) false) [-13, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m9)

private theorem g14_m9 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-9) false) 13 false) [-13, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = -58 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-9) false) [-13, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m9

private theorem k14_m9 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-9) false) [-13, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m9]; decide)

private theorem k14_14_m9 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-9) false) [-13, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-9)), v14_m9]; decide)

private theorem k14_13_m9 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-9) false) [-13, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-9)), g14_m9]; decide)

private theorem v14_m8_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-8) false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -16 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m8_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-8) false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -29 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m8_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-8) false) 14 false) (-13) false) [-12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 13 := by
  rw [sss_cons, v14_m8_c00, v14_m8_c01] <;> omega

private theorem v14_m8_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-8) false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -66 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m8_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-8) false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -9 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m8_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-8) false) 14 false) (-13) true) [-12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -57 := by
  rw [sss_cons, v14_m8_c10, v14_m8_c11] <;> omega

private theorem v14_m8 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-8) false) 14 false) [-13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 70 := by
  rw [sss_cons, v14_m8_n0, v14_m8_n1] <;> omega

private theorem f14_m8 :
    signedSubcubeSum (setCell (fun _ => false) (-8) false) [-13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 70 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-8) false) [-13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m8)

private theorem g14_m8 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-8) false) 13 false) [-13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 70 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-8) false) [-13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m8

private theorem k14_m8 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-8) false) [-13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m8]; decide)

private theorem k14_14_m8 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-8) false) [-13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-8)), v14_m8]; decide)

private theorem k14_13_m8 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-8) false) [-13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-8)), g14_m8]; decide)

private theorem v14_m7_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-7) false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -37 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m7_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-7) false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 3 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m7_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-7) false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -40 := by
  rw [sss_cons, v14_m7_c00, v14_m7_c01] <;> omega

private theorem v14_m7_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-7) false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -47 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m7_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-7) false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 9 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m7_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-7) false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -56 := by
  rw [sss_cons, v14_m7_c10, v14_m7_c11] <;> omega

private theorem v14_m7 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-7) false) 14 false) [-13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 16 := by
  rw [sss_cons, v14_m7_n0, v14_m7_n1] <;> omega

private theorem f14_m7 :
    signedSubcubeSum (setCell (fun _ => false) (-7) false) [-13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 16 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-7) false) [-13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m7)

private theorem g14_m7 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-7) false) 13 false) [-13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 16 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-7) false) [-13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m7

private theorem k14_m7 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-7) false) [-13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m7]; decide)

private theorem k14_14_m7 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-7) false) [-13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-7)), v14_m7]; decide)

private theorem k14_13_m7 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-7) false) [-13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-7)), g14_m7]; decide)

private theorem v14_m6_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-6) false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 35 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m6_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-6) false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 1 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m6_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-6) false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 34 := by
  rw [sss_cons, v14_m6_c00, v14_m6_c01] <;> omega

private theorem v14_m6_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-6) false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -29 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m6_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-6) false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -3 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m6_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-6) false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -26 := by
  rw [sss_cons, v14_m6_c10, v14_m6_c11] <;> omega

private theorem v14_m6 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-6) false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 60 := by
  rw [sss_cons, v14_m6_n0, v14_m6_n1] <;> omega

private theorem f14_m6 :
    signedSubcubeSum (setCell (fun _ => false) (-6) false) [-13, -12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 60 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-6) false) [-13, -12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m6)

private theorem g14_m6 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-6) false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 60 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-6) false) [-13, -12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m6

private theorem k14_m6 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-6) false) [-13, -12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m6]; decide)

private theorem k14_14_m6 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-6) false) [-13, -12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-6)), v14_m6]; decide)

private theorem k14_13_m6 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-6) false) [-13, -12, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-6)), g14_m6]; decide)

private theorem v14_m5_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-5) false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 4 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m5_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-5) false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -5 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m5_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-5) false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 9 := by
  rw [sss_cons, v14_m5_c00, v14_m5_c01] <;> omega

private theorem v14_m5_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-5) false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -46 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m5_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-5) false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -27 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m5_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-5) false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -19 := by
  rw [sss_cons, v14_m5_c10, v14_m5_c11] <;> omega

private theorem v14_m5 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-5) false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 28 := by
  rw [sss_cons, v14_m5_n0, v14_m5_n1] <;> omega

private theorem f14_m5 :
    signedSubcubeSum (setCell (fun _ => false) (-5) false) [-13, -12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 28 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-5) false) [-13, -12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m5)

private theorem g14_m5 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-5) false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 28 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-5) false) [-13, -12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m5

private theorem k14_m5 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-5) false) [-13, -12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m5]; decide)

private theorem k14_14_m5 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-5) false) [-13, -12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-5)), v14_m5]; decide)

private theorem k14_13_m5 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-5) false) [-13, -12, -11, -10, -9, -8, -7, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-5)), g14_m5]; decide)

private theorem v14_m4_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-4) false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 7 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m4_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-4) false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 0 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m4_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-4) false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 7 := by
  rw [sss_cons, v14_m4_c00, v14_m4_c01] <;> omega

private theorem v14_m4_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-4) false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -1 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m4_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-4) false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -28 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m4_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-4) false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 27 := by
  rw [sss_cons, v14_m4_c10, v14_m4_c11] <;> omega

private theorem v14_m4 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-4) false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -20 := by
  rw [sss_cons, v14_m4_n0, v14_m4_n1] <;> omega

private theorem f14_m4 :
    signedSubcubeSum (setCell (fun _ => false) (-4) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = -20 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-4) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m4)

private theorem g14_m4 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-4) false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = -20 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-4) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m4

private theorem k14_m4 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-4) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m4]; decide)

private theorem k14_14_m4 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-4) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-4)), v14_m4]; decide)

private theorem k14_13_m4 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-4) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-4)), g14_m4]; decide)

private theorem v14_m3_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-3) false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 20 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m3_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-3) false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -37 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m3_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-3) false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 57 := by
  rw [sss_cons, v14_m3_c00, v14_m3_c01] <;> omega

private theorem v14_m3_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-3) false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -10 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m3_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-3) false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -21 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m3_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-3) false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 11 := by
  rw [sss_cons, v14_m3_c10, v14_m3_c11] <;> omega

private theorem v14_m3 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-3) false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 46 := by
  rw [sss_cons, v14_m3_n0, v14_m3_n1] <;> omega

private theorem f14_m3 :
    signedSubcubeSum (setCell (fun _ => false) (-3) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 46 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-3) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m3)

private theorem g14_m3 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-3) false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 46 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-3) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m3

private theorem k14_m3 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-3) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m3]; decide)

private theorem k14_14_m3 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-3) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-3)), v14_m3]; decide)

private theorem k14_13_m3 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-3) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-3)), g14_m3]; decide)

private theorem v14_m2_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-2) false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 5 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m2_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-2) false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -39 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m2_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-2) false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 44 := by
  rw [sss_cons, v14_m2_c00, v14_m2_c01] <;> omega

private theorem v14_m2_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-2) false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 5 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m2_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-2) false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -11 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m2_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-2) false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 16 := by
  rw [sss_cons, v14_m2_c10, v14_m2_c11] <;> omega

private theorem v14_m2 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-2) false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 28 := by
  rw [sss_cons, v14_m2_n0, v14_m2_n1] <;> omega

private theorem f14_m2 :
    signedSubcubeSum (setCell (fun _ => false) (-2) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 28 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-2) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m2)

private theorem g14_m2 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-2) false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 28 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-2) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m2

private theorem k14_m2 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-2) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m2]; decide)

private theorem k14_14_m2 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-2) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-2)), v14_m2]; decide)

private theorem k14_13_m2 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-2) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-2)), g14_m2]; decide)

private theorem v14_m1_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-1) false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -63 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m1_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-1) false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -6 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m1_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-1) false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -57 := by
  rw [sss_cons, v14_m1_c00, v14_m1_c01] <;> omega

private theorem v14_m1_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-1) false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -17 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m1_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) (-1) false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -36 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_m1_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) (-1) false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 19 := by
  rw [sss_cons, v14_m1_c10, v14_m1_c11] <;> omega

private theorem v14_m1 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-1) false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -76 := by
  rw [sss_cons, v14_m1_n0, v14_m1_n1] <;> omega

private theorem f14_m1 :
    signedSubcubeSum (setCell (fun _ => false) (-1) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = -76 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) (-1) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_m1)

private theorem g14_m1 :
    signedSubcubeSum (setCell (setCell (fun _ => false) (-1) false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = -76 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) (-1) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_m1

private theorem k14_m1 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) (-1) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_m1]; decide)

private theorem k14_14_m1 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) (-1) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ (-1)), v14_m1]; decide)

private theorem k14_13_m1 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) (-1) false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ (-1)), g14_m1]; decide)

private theorem v14_0_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 0 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 18 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_0_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 0 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -2 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_0_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 0 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 20 := by
  rw [sss_cons, v14_0_c00, v14_0_c01] <;> omega

private theorem v14_0_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 0 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -6 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_0_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 0 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -18 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_0_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 0 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 12 := by
  rw [sss_cons, v14_0_c10, v14_0_c11] <;> omega

private theorem v14_0 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 0 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 8 := by
  rw [sss_cons, v14_0_n0, v14_0_n1] <;> omega

private theorem f14_0 :
    signedSubcubeSum (setCell (fun _ => false) 0 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 8 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 0 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_0)

private theorem g14_0 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 0 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 8 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 0 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_0

private theorem k14_0 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 0 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_0]; decide)

private theorem k14_14_0 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 0 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 0), v14_0]; decide)

private theorem k14_13_0 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 0 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 0), g14_0]; decide)

private theorem v14_1_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 1 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 19 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_1_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 1 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -21 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_1_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 1 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 40 := by
  rw [sss_cons, v14_1_c00, v14_1_c01] <;> omega

private theorem v14_1_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 1 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -9 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_1_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 1 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -23 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_1_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 1 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 14 := by
  rw [sss_cons, v14_1_c10, v14_1_c11] <;> omega

private theorem v14_1 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 1 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 26 := by
  rw [sss_cons, v14_1_n0, v14_1_n1] <;> omega

private theorem f14_1 :
    signedSubcubeSum (setCell (fun _ => false) 1 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 26 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 1 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_1)

private theorem g14_1 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 1 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 26 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 1 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_1

private theorem k14_1 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 1 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_1]; decide)

private theorem k14_14_1 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 1 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 1), v14_1]; decide)

private theorem k14_13_1 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 1 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 1), g14_1]; decide)

private theorem v14_2_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 2 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -18 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_2_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 2 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -13 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_2_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 2 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -5 := by
  rw [sss_cons, v14_2_c00, v14_2_c01] <;> omega

private theorem v14_2_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 2 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 10 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_2_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 2 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -49 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_2_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 2 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 59 := by
  rw [sss_cons, v14_2_c10, v14_2_c11] <;> omega

private theorem v14_2 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 2 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -64 := by
  rw [sss_cons, v14_2_n0, v14_2_n1] <;> omega

private theorem f14_2 :
    signedSubcubeSum (setCell (fun _ => false) 2 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = -64 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 2 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_2)

private theorem g14_2 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 2 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = -64 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 2 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_2

private theorem k14_2 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 2 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_2]; decide)

private theorem k14_14_2 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 2 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 2), v14_2]; decide)

private theorem k14_13_2 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 2 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 2), g14_2]; decide)

private theorem v14_3_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 3 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -27 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_3_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 3 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -40 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_3_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 3 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 13 := by
  rw [sss_cons, v14_3_c00, v14_3_c01] <;> omega

private theorem v14_3_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 3 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 1 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_3_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 3 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -50 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_3_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 3 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 51 := by
  rw [sss_cons, v14_3_c10, v14_3_c11] <;> omega

private theorem v14_3 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 3 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -38 := by
  rw [sss_cons, v14_3_n0, v14_3_n1] <;> omega

private theorem f14_3 :
    signedSubcubeSum (setCell (fun _ => false) 3 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = -38 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 3 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_3)

private theorem g14_3 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 3 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = -38 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 3 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_3

private theorem k14_3 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 3 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_3]; decide)

private theorem k14_14_3 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 3 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 3), v14_3]; decide)

private theorem k14_13_3 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 3 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 3), g14_3]; decide)

private theorem v14_4_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 4 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -23 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_4_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 4 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -10 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_4_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 4 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -13 := by
  rw [sss_cons, v14_4_c00, v14_4_c01] <;> omega

private theorem v14_4_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 4 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -43 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_4_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 4 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -14 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_4_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 4 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -29 := by
  rw [sss_cons, v14_4_c10, v14_4_c11] <;> omega

private theorem v14_4 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 4 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 16 := by
  rw [sss_cons, v14_4_n0, v14_4_n1] <;> omega

private theorem f14_4 :
    signedSubcubeSum (setCell (fun _ => false) 4 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 16 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 4 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_4)

private theorem g14_4 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 4 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 16 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 4 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_4

private theorem k14_4 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 4 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_4]; decide)

private theorem k14_14_4 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 4 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 4), v14_4]; decide)

private theorem k14_13_4 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 4 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 4), g14_4]; decide)

private theorem v14_5_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 5 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -5 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_5_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 5 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -30 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_5_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 5 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 25 := by
  rw [sss_cons, v14_5_c00, v14_5_c01] <;> omega

private theorem v14_5_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 5 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -17 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_5_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 5 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -54 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_5_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 5 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 37 := by
  rw [sss_cons, v14_5_c10, v14_5_c11] <;> omega

private theorem v14_5 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 5 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -12 := by
  rw [sss_cons, v14_5_n0, v14_5_n1] <;> omega

private theorem f14_5 :
    signedSubcubeSum (setCell (fun _ => false) 5 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = -12 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 5 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_5)

private theorem g14_5 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 5 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = -12 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 5 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_5

private theorem k14_5 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 5 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_5]; decide)

private theorem k14_14_5 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 5 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 5), v14_5]; decide)

private theorem k14_13_5 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 5 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 5), g14_5]; decide)

private theorem v14_6_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 6 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -15 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_6_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 6 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -5 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_6_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 6 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -10 := by
  rw [sss_cons, v14_6_c00, v14_6_c01] <;> omega

private theorem v14_6_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 6 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -19 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_6_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 6 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -49 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_6_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 6 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 30 := by
  rw [sss_cons, v14_6_c10, v14_6_c11] <;> omega

private theorem v14_6 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 6 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -40 := by
  rw [sss_cons, v14_6_n0, v14_6_n1] <;> omega

private theorem f14_6 :
    signedSubcubeSum (setCell (fun _ => false) 6 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = -40 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 6 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_6)

private theorem g14_6 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 6 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = -40 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 6 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_6

private theorem k14_6 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 6 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_6]; decide)

private theorem k14_14_6 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 6 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 6), v14_6]; decide)

private theorem k14_13_6 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 6 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 6), g14_6]; decide)

private theorem v14_7_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 7 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 10 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_7_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 7 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -39 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_7_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 7 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 49 := by
  rw [sss_cons, v14_7_c00, v14_7_c01] <;> omega

private theorem v14_7_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 7 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -14 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_7_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 7 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -19 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_7_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 7 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 5 := by
  rw [sss_cons, v14_7_c10, v14_7_c11] <;> omega

private theorem v14_7 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 7 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 44 := by
  rw [sss_cons, v14_7_n0, v14_7_n1] <;> omega

private theorem f14_7 :
    signedSubcubeSum (setCell (fun _ => false) 7 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 44 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 7 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_7)

private theorem g14_7 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 7 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 44 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 7 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_7

private theorem k14_7 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 7 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_7]; decide)

private theorem k14_14_7 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 7 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 7), v14_7]; decide)

private theorem k14_13_7 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 7 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 7), g14_7]; decide)

private theorem v14_8_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 8 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 15 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_8_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 8 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -59 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_8_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 8 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 74 := by
  rw [sss_cons, v14_8_c00, v14_8_c01] <;> omega

private theorem v14_8_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 8 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -11 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_8_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 8 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = -23 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_8_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 8 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 12 := by
  rw [sss_cons, v14_8_c10, v14_8_c11] <;> omega

private theorem v14_8 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 8 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] (fun x => evol x 14 0) = 62 := by
  rw [sss_cons, v14_8_n0, v14_8_n1] <;> omega

private theorem f14_8 :
    signedSubcubeSum (setCell (fun _ => false) 8 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 62 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 8 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_8)

private theorem g14_8 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 8 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14] (fun x => evol x 14 0) = 62 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 8 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_8

private theorem k14_8 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 8 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_8]; decide)

private theorem k14_14_8 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 8 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 8), v14_8]; decide)

private theorem k14_13_8 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 8 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 8), g14_8]; decide)

private theorem v14_9_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 9 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] (fun x => evol x 14 0) = -21 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_9_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 9 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] (fun x => evol x 14 0) = -27 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_9_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 9 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] (fun x => evol x 14 0) = 6 := by
  rw [sss_cons, v14_9_c00, v14_9_c01] <;> omega

private theorem v14_9_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 9 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] (fun x => evol x 14 0) = -41 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_9_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 9 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] (fun x => evol x 14 0) = -29 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_9_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 9 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] (fun x => evol x 14 0) = -12 := by
  rw [sss_cons, v14_9_c10, v14_9_c11] <;> omega

private theorem v14_9 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 9 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] (fun x => evol x 14 0) = 18 := by
  rw [sss_cons, v14_9_n0, v14_9_n1] <;> omega

private theorem f14_9 :
    signedSubcubeSum (setCell (fun _ => false) 9 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14] (fun x => evol x 14 0) = 18 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 9 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_9)

private theorem g14_9 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 9 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14] (fun x => evol x 14 0) = 18 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 9 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_9

private theorem k14_9 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 9 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_9]; decide)

private theorem k14_14_9 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 9 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 9), v14_9]; decide)

private theorem k14_13_9 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 9 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 9), g14_9]; decide)

private theorem v14_10_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 10 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] (fun x => evol x 14 0) = 5 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_10_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 10 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] (fun x => evol x 14 0) = -50 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_10_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 10 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] (fun x => evol x 14 0) = 55 := by
  rw [sss_cons, v14_10_c00, v14_10_c01] <;> omega

private theorem v14_10_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 10 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] (fun x => evol x 14 0) = -29 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_10_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 10 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] (fun x => evol x 14 0) = -32 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_10_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 10 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] (fun x => evol x 14 0) = 3 := by
  rw [sss_cons, v14_10_c10, v14_10_c11] <;> omega

private theorem v14_10 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 10 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] (fun x => evol x 14 0) = 52 := by
  rw [sss_cons, v14_10_n0, v14_10_n1] <;> omega

private theorem f14_10 :
    signedSubcubeSum (setCell (fun _ => false) 10 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14] (fun x => evol x 14 0) = 52 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 10 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_10)

private theorem g14_10 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 10 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] (fun x => evol x 14 0) = 52 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 10 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_10

private theorem k14_10 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 10 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_10]; decide)

private theorem k14_14_10 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 10 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 10), v14_10]; decide)

private theorem k14_13_10 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 10 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 10), g14_10]; decide)

private theorem v14_11_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 11 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] (fun x => evol x 14 0) = -7 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_11_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 11 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] (fun x => evol x 14 0) = -14 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_11_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 11 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] (fun x => evol x 14 0) = 7 := by
  rw [sss_cons, v14_11_c00, v14_11_c01] <;> omega

private theorem v14_11_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 11 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] (fun x => evol x 14 0) = -23 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_11_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 11 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] (fun x => evol x 14 0) = -14 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_11_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 11 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] (fun x => evol x 14 0) = -9 := by
  rw [sss_cons, v14_11_c10, v14_11_c11] <;> omega

private theorem v14_11 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 11 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] (fun x => evol x 14 0) = 16 := by
  rw [sss_cons, v14_11_n0, v14_11_n1] <;> omega

private theorem f14_11 :
    signedSubcubeSum (setCell (fun _ => false) 11 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14] (fun x => evol x 14 0) = 16 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 11 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_11)

private theorem g14_11 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 11 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14] (fun x => evol x 14 0) = 16 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 11 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_11

private theorem k14_11 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 11 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_11]; decide)

private theorem k14_14_11 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 11 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 11), v14_11]; decide)

private theorem k14_13_11 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 11 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 11), g14_11]; decide)

private theorem v14_12_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 12 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] (fun x => evol x 14 0) = -7 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_12_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 12 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] (fun x => evol x 14 0) = -14 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_12_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 12 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] (fun x => evol x 14 0) = 7 := by
  rw [sss_cons, v14_12_c00, v14_12_c01] <;> omega

private theorem v14_12_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 12 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] (fun x => evol x 14 0) = -23 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_12_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 12 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] (fun x => evol x 14 0) = -14 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_12_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 12 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] (fun x => evol x 14 0) = -9 := by
  rw [sss_cons, v14_12_c10, v14_12_c11] <;> omega

private theorem v14_12 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 12 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] (fun x => evol x 14 0) = 16 := by
  rw [sss_cons, v14_12_n0, v14_12_n1] <;> omega

private theorem f14_12 :
    signedSubcubeSum (setCell (fun _ => false) 12 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] (fun x => evol x 14 0) = 16 :=
  (drop_right_corner 14 14 rfl (setCell (fun _ => false) 12 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] []
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).trans
    (by rw [List.append_nil]; exact v14_12)

private theorem g14_12 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 12 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14] (fun x => evol x 14 0) = 16 :=
  (drop_second_right 14 (by decide) 13 (by decide) (setCell (fun _ => false) 12 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [14]
    (distinct_of_nodupB _ (by decide)) (by decide) (by decide)).symm.trans f14_12

private theorem k14_12 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 12 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [f14_12]; decide)

private theorem k14_14_12 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 12 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 12), v14_12]; decide)

private theorem k14_13_12 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 12 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (13 : Int) ≠ 12), g14_12]; decide)

private theorem v14_13_14_c00 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 13 false) 14 false) (-13) false) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 14 0) = -173 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_13_14_c01 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 13 false) 14 false) (-13) false) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 14 0) = 157 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_13_14_n0 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 13 false) 14 false) (-13) false) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 14 0) = -330 := by
  rw [sss_cons, v14_13_14_c00, v14_13_14_c01] <;> omega

private theorem v14_13_14_c10 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 13 false) 14 false) (-13) true) (-12) false) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 14 0) = -7 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_13_14_c11 :
    signedSubcubeSum (setCell (setCell (setCell (setCell (fun _ => false) 13 false) 14 false) (-13) true) (-12) true) [-11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 14 0) = -71 := by
  rw [fastSigned_eq 14 _ _ (distinct_of_nodupB _ (by decide))]; decide +kernel

private theorem v14_13_14_n1 :
    signedSubcubeSum (setCell (setCell (setCell (fun _ => false) 13 false) 14 false) (-13) true) [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 14 0) = 64 := by
  rw [sss_cons, v14_13_14_c10, v14_13_14_c11] <;> omega

private theorem v14_13_14 :
    signedSubcubeSum (setCell (setCell (fun _ => false) 13 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (fun x => evol x 14 0) = -394 := by
  rw [sss_cons, v14_13_14_n0, v14_13_14_n1] <;> omega

private theorem k14_13_14 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 13 false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] :=
  .sum (distinct_of_nodupB _ (by decide)) (by rw [v14_13_14]; decide)

private theorem k14_14_13 :
    Cert (fun x => evol x 14 0) (setCell (setCell (fun _ => false) 14 false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] :=
  .sum (distinct_of_nodupB _ (by decide))
    (by rw [setCell_comm' _ false false (by decide : (14 : Int) ≠ 13), v14_13_14]; decide)

private theorem k14_13 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 13 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] := by
  refine .split (fun _ => false) (distinct_of_nodupB _ (by decide)) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k14_13_m13
  · exact k14_13_m12
  · exact k14_13_m11
  · exact k14_13_m10
  · exact k14_13_m9
  · exact k14_13_m8
  · exact k14_13_m7
  · exact k14_13_m6
  · exact k14_13_m5
  · exact k14_13_m4
  · exact k14_13_m3
  · exact k14_13_m2
  · exact k14_13_m1
  · exact k14_13_0
  · exact k14_13_1
  · exact k14_13_2
  · exact k14_13_3
  · exact k14_13_4
  · exact k14_13_5
  · exact k14_13_6
  · exact k14_13_7
  · exact k14_13_8
  · exact k14_13_9
  · exact k14_13_10
  · exact k14_13_11
  · exact k14_13_12
  · exact k14_13_14

private theorem k14_14 : Cert (fun x => evol x 14 0) (setCell (fun _ => false) 14 false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by
  refine .split (fun _ => false) (distinct_of_nodupB _ (by decide)) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k14_14_m13
  · exact k14_14_m12
  · exact k14_14_m11
  · exact k14_14_m10
  · exact k14_14_m9
  · exact k14_14_m8
  · exact k14_14_m7
  · exact k14_14_m6
  · exact k14_14_m5
  · exact k14_14_m4
  · exact k14_14_m3
  · exact k14_14_m2
  · exact k14_14_m1
  · exact k14_14_0
  · exact k14_14_1
  · exact k14_14_2
  · exact k14_14_3
  · exact k14_14_4
  · exact k14_14_5
  · exact k14_14_6
  · exact k14_14_7
  · exact k14_14_8
  · exact k14_14_9
  · exact k14_14_10
  · exact k14_14_11
  · exact k14_14_12
  · exact k14_14_13

private theorem k14_root : Cert (fun x => evol x 14 0) (fun _ => false) [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by
  refine .split (fun _ => false) (distinct_of_nodupB _ (by decide)) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k14_m13
  · exact k14_m12
  · exact k14_m11
  · exact k14_m10
  · exact k14_m9
  · exact k14_m8
  · exact k14_m7
  · exact k14_m6
  · exact k14_m5
  · exact k14_m4
  · exact k14_m3
  · exact k14_m2
  · exact k14_m1
  · exact k14_0
  · exact k14_1
  · exact k14_2
  · exact k14_3
  · exact k14_4
  · exact k14_5
  · exact k14_6
  · exact k14_7
  · exact k14_8
  · exact k14_9
  · exact k14_10
  · exact k14_11
  · exact k14_12
  · exact k14_13
  · exact k14_14

/-- **`evol · 14 0` is evasive** although `rule30Delta 14 = 0`: every decision tree computing it
has depth `29`. The certificate splits at the root over the 28 cells `-13, …, 14` (the left
corner is lifted by `corner_lift`), answering white everywhere; 26 faces have nonzero signed
sums, and the two silent faces `x 13` and `x 14` are split once more. -/
theorem evol_fourteen_evasive :
    ∀ T : DTree, (∀ x, T.eval x = evol x 14 0) → 2 * 14 + 1 ≤ T.depth := by
  have e : coneVarsDesc ((14 : Nat) : Int) (2 * 14 + 1) =
      -((14 : Nat) : Int) :: [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  exact evasive_of_cert 14
    (by rw [e]; exact corner_lift 14 k14_root rfl (by decide) (by decide))

/-! ### 14. Summary -/

/-- **Evasiveness of the Rule 30 center cell for `n ≤ 16`.** Every decision tree computing
`evol · n 0` reads all `2 n + 1` cells of the cone on some input. For `n ≠ 14` this is the kit's
criterion with `rule30Delta n ≠ 0`; for `n = 14`, where `rule30Delta 14 = 0`, it is the
two-level certificate `evol_fourteen_evasive`. -/
theorem evol_center_evasive_le_sixteen (n : Nat) (hn : n ≤ 16) :
    ∀ T : DTree, (∀ x, T.eval x = evol x n 0) → 2 * n + 1 ≤ T.depth := by
  intro T hT
  have crit := dtree_signed_fourier_evasiveness_criterion.2.1
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact crit 0 (by rw [rule30Delta_zero]; decide) T hT
  · exact crit 1 (by rw [rule30Delta_one]; decide) T hT
  · exact crit 2 (by rw [rule30Delta_two]; decide) T hT
  · exact crit 3 (by rw [rule30Delta_three]; decide) T hT
  · exact crit 4 (by rw [rule30Delta_four]; decide) T hT
  · exact crit 5 (by rw [rule30Delta_five]; decide) T hT
  · exact crit 6 (by rw [rule30Delta_six]; decide) T hT
  · exact crit 7 (by rw [rule30Delta_seven]; decide) T hT
  · exact crit 8 (by rw [rule30Delta_eight]; decide) T hT
  · exact crit 9 (by rw [rule30Delta_nine]; decide) T hT
  · exact crit 10 (by rw [rule30Delta_ten]; decide) T hT
  · exact crit 11 (by rw [rule30Delta_eleven]; decide) T hT
  · exact crit 12 (by rw [rule30Delta_twelve]; decide) T hT
  · exact crit 13 (by rw [rule30Delta_thirteen]; decide) T hT
  · exact evol_fourteen_evasive T hT
  · exact crit 15 (by rw [rule30Delta_fifteen]; decide) T hT
  · exact crit 16 (by rw [rule30Delta_sixteen]; decide) T hT

/-- **Decision-tree complexity of the center cell for `n ≤ 16`**: exactly `2 n + 1`. -/
theorem evol_center_decision_tree_complexity_le_sixteen (n : Nat) (hn : n ≤ 16) :
    (∀ T : DTree, (∀ x, T.eval x = evol x n 0) → 2 * n + 1 ≤ T.depth) ∧
      ∃ T : DTree, (∀ x, T.eval x = evol x n 0) ∧ T.depth = 2 * n + 1 :=
  ⟨evol_center_evasive_le_sixteen n hn, fullConeTree n,
    (evol_dtree_universal_two_mul_bounds.2.2.2 n).2, (evol_dtree_universal_two_mul_bounds.2.2.2 n).1⟩

end Ruliology.CellularAutomata.Rule30Evasiveness
