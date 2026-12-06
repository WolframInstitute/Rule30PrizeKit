module

public import Ruliology.CellularAutomata.Rule30SeedLeftSide
public import Ruliology.CellularAutomata.Rule30DiagonalWords
public import Ruliology.CellularAutomata.Rule30LightCone

/-!
# Forcing sets: a few white cells that force a long white stretch of the initial row

Say that a list `C` of cells (time, position) *forces* `n` white cells from `a` if every configuration whose evolution
is white on `C` is white on the cells `a, …, a + n - 1` of its initial row (`Forces`). How short can `C` be?

* Inside the initial row, no shorter than the stretch: such a set holds every cell it forces (`row_forcing_complete`).
* On one right diagonal, half: `k` white cells force `2 k - 1` (`diag_forces`, the white triangle of
  `Rule30DiagonalWords.diag_run_white`).
* Behind a left edge, far fewer. `Detector K T m` says that at tick `T`, behind the leftmost black cell of any
  configuration, every `m` consecutive cells among the wheels `0, …, K` hold a black cell. Given a detector, take the
  `m` cells of row `T` whose light cones end at `a + K`. If the initial row is white on the `R = 2 T + m - K - 1`
  cells before `a` and those `m` cells are white, it is white on the `K + 1` cells from `a` (`sensor_step`). For the
  proof, cut the configuration off left of `a`. The `m` cells cannot tell (`evol_local`). If the window held a black
  cell, the cut configuration would have its leftmost black cell there, and at tick `T` the `m` cells would lie on its
  wheels `0, …, K` or on the diagonal of that cell, which is black. The `m = 2 r - 1` cells follow from a white run of
  `r` cells on a right diagonal from row `T` (`run_row_white`), so a window costs `r` cells. Windows chain, each with
  the earlier ones as its run-up (`sensor_chain`). So after any forcing set whose stretch has at least `R` cells,
  `r n` more cells make the stretch `(K + 1) n` cells longer (`forces_extend`), and if the cells read only the stretch
  they still do (`reads_extend`).
* On one right diagonal the same step bridges a gap (`diag_bridge`): if the diagonal is white on its first `k`
  readings and on `r` readings from reading `T`, and `2 (T - k) + m ≤ K`, it is white on every reading below
  `T + r`. A short run under a long one forces the gap between them.

The kit's left side gives the detectors, each from one kernel evaluation per phase of a strip (`spread`,
`window_black`).

* `detector_four`, `window_21_black`: from tick 177,575 on, every 21 consecutive cells among the first 87,867 behind
  the leftmost black cell hold a black cell, for every configuration. This is
  `Rule30FourFronts.forced_front_four_left_side` and the fact that no row of the four strips `A0`, `A1`, `B0`, `B1`
  has 21 consecutive white wheels. Twenty-one is exact: the row `A1` has 20 consecutive white cells at tick 177,578,
  on the wheels 63,915 to 63,934 (`white_run_twenty`, `not_detector_twenty`).
* `detector_400`: from tick 798 on, every 11 consecutive cells among the first 401
  (`Rule30FourFronts.forced_front_400_left_side`).
* `detector_zone`: for every `K ≤ 87,866`, from tick `16 K + 15` on, every 21 consecutive cells among the first
  `K + 1` (`Rule30FourFrontsBase.F_linear_bounds`).
* `sparse_forcing`: 604 cells of a right diagonal force 1,207 white cells; 6 cells for each of 664 windows of 401
  cells bring the stretch to 267,471 (`sparse_forcing_400`: `604 + 6 n` cells force `1,207 + 401 n`); from there each
  window of 87,867 cells costs 11 cells. So for every `n`, `4,588 + 11 n` cells force `267,471 + 87,867 n` white cells
  and read no others. `sparse_forcing_every`: `N` white cells are forced by at most `4,588 + 11 N / 87,867` cells,
  one in 7,988. With `forced_front_four_left_side` alone the run-up comes from the diagonal: `133,653 + 11 n` cells
  force `267,305 + 87,867 n` (`sparse_forcing_diag`, `sparse_forcing_diag_every`).
* `seed_pinned`, `pinned_triangle`: with one such set on each side of the black cell, `9,177 + 22 n` cells of the
  rule 30 pattern pin the seed on `-N, …, N` for `N = 267,471 + 87,867 n`: a configuration whose evolution agrees
  with the pattern on them agrees with the seed there, and so with the pattern at every cell `(t, p)` with
  `|p| + t ≤ N`. The first level alone pins it with `1,209 + 12 n` cells for `N = 1,207 + 401 n`
  (`seed_pinned_400`), and the one-level sets with `267,307 + 22 n` for `N = 267,305 + 87,867 n`
  (`seed_pinned_diag`).
* `bridge_four`, `bridge_400`, `bridge_every`: on any right diagonal of any configuration, under a white run of `k`
  readings a white run of 11 readings from reading `T ≥ 177,575` forces a gap of up to 43,922 readings; a white run of
  6 from reading `T ≥ 798` forces a gap of up to 194; and with no condition on `T`, a white run of 11 forces every gap
  `g ≤ 43,922` with `31 g + 351 ≤ k`.
* `ladder_white`, `ladder_growth`, `ladder_tail`: so on one right diagonal, a first white run of `k0 ≥ 351` readings
  and `n` further runs of 11 force the first `ladder k0 n` readings white, where each rung multiplies the forced
  readings by `32 / 31` (up to 40) until they number 1,361,933, and adds 43,933 after that. Up to there the number
  of cells grows like the logarithm of the stretch.
* `seed_window_19`, `seed_run_18`: the single seed is on `A0` (`Rule30SeedLeftSide`), whose rows have at most 18
  consecutive white wheels. From row 176,968 on, every 19 consecutive cells among the first 87,867 behind the left
  edge of the rule 30 pattern hold a black cell, and 18 consecutive white cells, on the left diagonals 53,247 to
  53,264, come back every 16 rows.

Why a black cell is always near: two adjacent wheels cannot both stay white, because a white pair forces the pair one
wheel nearer the edge to be white as well, down to wheel `0`, which is black (`white_pair_descends`; for the seed this
is `Rule30LeftReset`'s fact that no two consecutive left diagonals are eventually white). So where the wheels `j` and
`j + 1` have period `P`, a black cell lies on them within any `P` consecutive ticks (`periodic_pair_black`), with no
evaluation of the strips: 32 cells on two adjacent wheels behind any left edge from tick 177,575
(`pair_black_four`). In a row this bounds white runs by `2 P - 1`. The evaluated longest runs on `A0` are 1, 3, 4, 10
and 18 on the wheels of period 1, 2, 4, 8 and 16.

Not claimed: any lower bound on the size of a forcing set, that these sets are smallest, sharp constants in
`bridge_every` (the kit's sharp fronts suggest gaps near a third of the run, against a thirty-first here), and
anything about the center column.
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ForcingSets

open Rule30Jen Rule30Realization Rule30Diagonals Rule30FiniteDiagonals Rule30AgedLeftDiagonals
open Rule30ZeroBoundaryBarriers (evol_local left_edge)
open Rule30LightCone (evol_window evol_eq_false_of_window_false)
open Rule30UniversalLeftSide (rowAt ofRow ofRow_left Ld_ofRow)
open Rule30FourLeftSides (Sp Sp_mod Sp_add_mul A0 A1 B0 B1 A0_return A1_return B0_return B1_return rows_finite)
open Rule30FourFrontsBase (OnStrip AlignedFrom F F_linear_bounds)
open Rule30FourFronts (forced_front_four forced_front_four_left_side forced_front_400_left_side wd wd_lt)
open Rule30SeedLeftSide (seed_eq_A0_176968)
open Rule30DiagonalWords (diag diag_run_white)

/-! ### Forcing sets -/

/-- Every cell `(time, position)` of `C` is white in the evolution of `x`. -/
def WhiteAt (x : Int → Bool) (C : List (Nat × Int)) : Prop :=
  ∀ c, c ∈ C → evol x c.1 c.2 = false

/-- `C` forces `n` white cells of the initial row from position `a`: every configuration whose evolution is white on
`C` is white on `a, …, a + n - 1`. -/
def Forces (C : List (Nat × Int)) (a : Int) (n : Nat) : Prop :=
  ∀ x : Int → Bool, WhiteAt x C → ∀ q, a ≤ q → q < a + n → x q = false

theorem whiteAt_append {x : Int → Bool} {C C' : List (Nat × Int)} :
    WhiteAt x (C ++ C') ↔ WhiteAt x C ∧ WhiteAt x C' := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc), fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

/-- Every cell of `C` reads only the cells `a, …, a + n - 1` of the initial row: its light cone at time `0` lies
inside them. -/
def ReadsWithin (C : List (Nat × Int)) (a : Int) (n : Nat) : Prop :=
  ∀ c, c ∈ C → a ≤ c.2 - c.1 ∧ c.2 + c.1 < a + n

theorem forces_mono {C : List (Nat × Int)} {a : Int} {n n' : Nat} (h : Forces C a n) (hn : n' ≤ n) :
    Forces C a n' :=
  fun x hx q h1 h2 => h x hx q h1 (by omega)

/-- The `m` cells `p, …, p + m - 1` of row `t`. -/
def rowCells (t : Nat) (p : Int) : Nat → List (Nat × Int)
  | 0 => []
  | m + 1 => rowCells t p m ++ [(t, p + m)]

theorem length_rowCells (t : Nat) (p : Int) (m : Nat) : (rowCells t p m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rowCells, List.length_append, ih]; rfl

theorem mem_rowCells {t : Nat} {p : Int} {m i : Nat} (hi : i < m) : (t, p + i) ∈ rowCells t p m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [rowCells, List.mem_append]
    by_cases h : i < m
    · exact Or.inl (ih h)
    · have e : i = m := by omega
      subst e
      exact Or.inr (List.mem_singleton.2 rfl)

theorem of_mem_rowCells {t : Nat} {p : Int} {m : Nat} {c : Nat × Int} (h : c ∈ rowCells t p m) :
    ∃ i, i < m ∧ c = (t, p + i) := by
  induction m with
  | zero => simp [rowCells] at h
  | succ m ih =>
    rw [rowCells, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨m, by omega, List.mem_singleton.1 h⟩

/-- The `k` cells `(t, p + t)`, `t < k`, of the right diagonal through `p`. -/
def diagCells (p : Int) : Nat → List (Nat × Int)
  | 0 => []
  | k + 1 => diagCells p k ++ [(k, p + k)]

theorem length_diagCells (p : Int) (k : Nat) : (diagCells p k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [diagCells, List.length_append, ih]; rfl

theorem mem_diagCells {p : Int} {k t : Nat} (ht : t < k) : (t, p + t) ∈ diagCells p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [diagCells, List.mem_append]
    by_cases h : t < k
    · exact Or.inl (ih h)
    · have e : t = k := by omega
      subst e
      exact Or.inr (List.mem_singleton.2 rfl)

theorem of_mem_diagCells {p : Int} {k : Nat} {c : Nat × Int} (h : c ∈ diagCells p k) :
    ∃ t, t < k ∧ c = (t, p + t) := by
  induction k with
  | zero => simp [diagCells] at h
  | succ k ih =>
    rw [diagCells, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨t, ht, e⟩ := ih h
      exact ⟨t, by omega, e⟩
    · exact ⟨k, by omega, List.mem_singleton.1 h⟩

/-- The `r` cells `(T + i, p + i)`, `i < r`: a run on a right diagonal, from time `T`. -/
def runCells (T : Nat) (p : Int) : Nat → List (Nat × Int)
  | 0 => []
  | r + 1 => runCells T p r ++ [(T + r, p + r)]

theorem length_runCells (T : Nat) (p : Int) (r : Nat) : (runCells T p r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [runCells, List.length_append, ih]; rfl

theorem mem_runCells {T : Nat} {p : Int} {r i : Nat} (hi : i < r) : (T + i, p + i) ∈ runCells T p r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [runCells, List.mem_append]
    by_cases h : i < r
    · exact Or.inl (ih h)
    · have e : i = r := by omega
      subst e
      exact Or.inr (List.mem_singleton.2 rfl)

theorem of_mem_runCells {T : Nat} {p : Int} {r : Nat} {c : Nat × Int} (h : c ∈ runCells T p r) :
    ∃ i, i < r ∧ c = (T + i, p + i) := by
  induction r with
  | zero => simp [runCells] at h
  | succ r ih =>
    rw [runCells, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨r, by omega, List.mem_singleton.1 h⟩

/-- **Inside the initial row there is no saving.** A forcing set made of cells of the initial row holds every cell
it forces. -/
theorem row_forcing_complete {C : List (Nat × Int)} {a : Int} {n : Nat} (hC : ∀ c, c ∈ C → c.1 = 0)
    (hf : Forces C a n) (q : Int) (h1 : a ≤ q) (h2 : q < a + n) : (0, q) ∈ C := by
  apply Classical.byContradiction
  intro hq
  have hw : WhiteAt (fun p => decide (p = q)) C := by
    intro c hc
    have h0 := hC c hc
    obtain ⟨t, p⟩ := c
    simp only at h0
    subst h0
    show decide (p = q) = false
    have hne : p ≠ q := fun e => hq (e ▸ hc)
    simpa using hne
  have h := hf _ hw q h1 h2
  simp at h

/-- The white triangle: `k` white readings of the right diagonal through `p`, from time `0`, make the `2 k - 1`
cells of the initial row from `p` white. -/
theorem diag_white_row {x : Int → Bool} {p : Int} {k : Nat} (hd : ∀ t, t < k → diag x p t = false) :
    ∀ q, p ≤ q → q < p + ((2 * k - 1 : Nat) : Int) → x q = false := by
  intro q h1 h2
  by_cases hq : q = p
  · subst hq
    have h := hd 0 (by omega)
    have e : q + ((0 : Nat) : Int) = q := by omega
    unfold diag at h
    rw [e] at h
    exact h
  · have h := diag_run_white x p 0 k (fun t ht => by rw [hd _ (by omega), hd _ (by omega)])
      (q - p).toNat 0 (by omega) (by omega)
    have e : p + ((0 : Nat) : Int) + ((0 : Nat) : Int) + (((q - p).toNat : Nat) : Int) = q := by omega
    rw [e] at h
    exact h

/-- **One right diagonal: half.** `k` white cells on the right diagonal through `p` force the `2 k - 1` cells from
`p` (the white triangle). -/
theorem diag_forces (p : Int) (k : Nat) : Forces (diagCells p k) p (2 * k - 1) :=
  fun _ hx => diag_white_row (fun _ ht => hx _ (mem_diagCells ht))

/-- A white run of `r` cells on a right diagonal from `(T, p)` makes the `2 r - 1` cells of row `T` from `p` white. -/
theorem run_row_white {x : Int → Bool} {T : Nat} {p : Int} {r : Nat}
    (h : ∀ i, i < r → evol x (T + i) (p + i) = false) (i : Nat) (hi : i + 1 < 2 * r) :
    evol x T (p + i) = false := by
  by_cases h0 : i = 0
  · subst h0
    exact h 0 (by omega)
  · have hd : ∀ t, t < r → diag x (p - T) (T + t) = false := fun t ht => by
      show evol x (T + t) (p - T + ((T + t : Nat) : Int)) = false
      rw [show p - (T : Int) + ((T + t : Nat) : Int) = p + t by omega]
      exact h t ht
    have e := diag_run_white x (p - T) T r (fun t ht => by rw [hd _ (by omega), hd _ (by omega)]) i 0
      (by omega) (by omega)
    exact (evol_congr (by omega)).trans e

/-! ### Sensors behind a left edge -/

/-- `Detector K T m`: at tick `T`, behind the leftmost black cell of any configuration, every `m` consecutive cells
among the wheels `0, …, K` hold a black cell. Wheel `j` at tick `T` is the cell `lo - T + j`. -/
def Detector (K T m : Nat) : Prop :=
  ∀ (x : Int → Bool) (lo : Int), (∀ p, p < lo → x p = false) → x lo = true →
    ∀ j, j + m ≤ K + 1 → ∃ i, i < m ∧ Ld x lo (j + i) T = true

/-- The configuration `x` with everything left of `a` made white. -/
def cut (x : Int → Bool) (a : Int) (p : Int) : Bool := if p < a then false else x p

theorem cut_left {x : Int → Bool} {a p : Int} (h : p < a) : cut x a p = false := by
  simp [cut, h]

theorem cut_right {x : Int → Bool} {a p : Int} (h : a ≤ p) : cut x a p = x p := by
  have h' : ¬ p < a := by omega
  simp [cut, h']

/-- A black cell in a window has a leftmost one. -/
theorem exists_leftmost {x : Int → Bool} {a : Int} :
    ∀ (n : Nat) (q : Int), a ≤ q → q < a + n → x q = true →
      ∃ lo, a ≤ lo ∧ lo ≤ q ∧ x lo = true ∧ ∀ p, a ≤ p → p < lo → x p = false
  | 0, q, h1, h2, _ => by omega
  | n + 1, q, h1, h2, hq => by
    by_cases h : ∃ p, a ≤ p ∧ p < q ∧ x p = true
    · obtain ⟨p, hp1, hp2, hp3⟩ := h
      obtain ⟨lo, l1, l2, l3, l4⟩ := exists_leftmost n p hp1 (by omega) hp3
      exact ⟨lo, l1, by omega, l3, l4⟩
    · refine ⟨q, h1, Int.le_refl _, hq, fun p hp1 hp2 => ?_⟩
      cases hx : x p with
      | false => rfl
      | true => exact absurd ⟨p, hp1, hp2, hx⟩ h

/-- **One window.** Let the initial row be white on the `R` cells before `a`, where `R + K + 1 = 2 T + m`. If the `m`
cells of row `T` from `a + K + 1 - m - T` are white, the row is white on the `K + 1` cells from `a`. Those `m` cells
read exactly the cells `a - R, …, a + K` of the initial row. -/
theorem sensor_step {K T m R : Nat} (hd : Detector K T m) (hR : R + K + 1 = 2 * T + m)
    {x : Int → Bool} {a : Int} (hrun : ∀ q, a - R ≤ q → q < a → x q = false)
    (hs : ∀ i, i < m → evol x T (a + K + 1 - m - T + i) = false) :
    ∀ q, a ≤ q → q < a + ((K + 1 : Nat) : Int) → x q = false := by
  intro q h1 h2
  cases hq : x q with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨lo, l1, l2, l3, l4⟩ := exists_leftmost (K + 1) q h1 h2 hq
    have hyl : ∀ p, p < lo → cut x a p = false := by
      intro p hp
      by_cases hpa : p < a
      · exact cut_left hpa
      · rw [cut_right (by omega)]
        exact l4 p (by omega) hp
    have hylo : cut x a lo = true := by
      rw [cut_right l1]
      exact l3
    -- the sensors read the same in `x` and in the cut configuration
    have hsame : ∀ i, i < m → evol (cut x a) T (a + K + 1 - m - T + i) = false := by
      intro i hi
      rw [← hs i hi]
      apply evol_local (a := a + K + 1 - m - T + i - T) (b := a + K + 1 - m - T + i + T) ?_ T _
        (by omega) (by omega)
      intro p hp1 hp2
      by_cases hpa : p < a
      · rw [cut_left hpa]
        exact (hrun p (by omega) hpa).symm
      · exact cut_right (by omega)
    by_cases hd0 : lo + m ≤ a + K + 1
    · -- every sensor is on a wheel of the cut configuration
      obtain ⟨i, hi, hb⟩ := hd (cut x a) lo hyl hylo (a + K + 1 - m - lo).toNat (by omega)
      have hb' : evol (cut x a) T (a + K + 1 - m - T + i) = true := (evol_congr (by omega)).trans hb
      rw [hsame i hi] at hb'
      cases hb'
    · -- the leftmost black cell has moved onto a sensor
      have he := (left_edge hylo hyl T).1
      have hi : (lo + m - (a + K + 1)).toNat < m := by omega
      have hb' : evol (cut x a) T (a + K + 1 - m - T + (((lo + m - (a + K + 1)).toNat : Nat) : Int)) = true :=
        (evol_congr (by omega)).trans he
      rw [hsame _ hi] at hb'
      cases hb'

/-- A detector for the wheels `0, …, K` is one for the wheels `0, …, K'`, `K' ≤ K`. -/
theorem detector_mono {K K' T m : Nat} (hd : Detector K T m) (h : K' ≤ K) : Detector K' T m :=
  fun x lo hl hb j hj => hd x lo hl hb j (by omega)

/-- The sensors of `n` consecutive windows of `K + 1` cells from `a`. For each window they are a run of `r` cells on
a right diagonal from row `T`: white, it makes the `m = 2 r - 1` cells of row `T` that `sensor_step` asks for white
(`run_row_white`). -/
def sensorCells (K T m r : Nat) : Int → Nat → List (Nat × Int)
  | _, 0 => []
  | a, n + 1 => runCells T (a + K + 1 - m - T) r ++ sensorCells K T m r (a + ((K + 1 : Nat) : Int)) n

theorem length_sensorCells (K T m r : Nat) : ∀ (n : Nat) (a : Int), (sensorCells K T m r a n).length = r * n
  | 0, _ => rfl
  | n + 1, a => by
    rw [sensorCells, List.length_append, length_runCells, length_sensorCells K T m r n, Nat.mul_add_one,
      Nat.add_comm]

/-- **Windows chain.** After a white run-up of `R` cells, `r n` white sensor cells force `(K + 1) n` white cells:
each window is the run-up of the next. -/
theorem sensor_chain {K T m R r : Nat} (hd : Detector K T m) (hR : R + K + 1 = 2 * T + m) (hm : m + 1 = 2 * r)
    {x : Int → Bool} :
    ∀ (n : Nat) (a : Int), (∀ q, a - R ≤ q → q < a → x q = false) → WhiteAt x (sensorCells K T m r a n) →
      ∀ q, a ≤ q → q < a + (((K + 1) * n : Nat) : Int) → x q = false
  | 0, a, _, _ => fun q h1 h2 => by omega
  | n + 1, a, hrun, hw => by
    rw [sensorCells, whiteAt_append] at hw
    have h1 := sensor_step hd hR hrun (fun i hi =>
      run_row_white (fun j hj => hw.1 _ (mem_runCells hj)) i (by omega))
    have ih := sensor_chain hd hR hm n (a + ((K + 1 : Nat) : Int)) (fun q hq1 hq2 => by
      by_cases hqa : q < a
      · exact hrun q (by omega) hqa
      · exact h1 q (by omega) hq2) hw.2
    intro q hq1 hq2
    have e : (K + 1) * (n + 1) = (K + 1) * n + (K + 1) := Nat.mul_add_one _ _
    by_cases hq : q < a + ((K + 1 : Nat) : Int)
    · exact h1 q hq1 hq
    · exact ih q (by omega) (by omega)

/-- The cells of the sensors read the run-up and the windows, nothing else. -/
theorem sensorCells_read {K T m R r : Nat} (hR : R + K + 1 = 2 * T + m) (hm : m + 1 = 2 * r) :
    ∀ (n : Nat) (a : Int) (c : Nat × Int), c ∈ sensorCells K T m r a n →
      a - R ≤ c.2 - c.1 ∧ c.2 + c.1 < a + (((K + 1) * n : Nat) : Int)
  | 0, _, _, h => by simp [sensorCells] at h
  | n + 1, a, c, h => by
    rw [sensorCells, List.mem_append] at h
    have e : (K + 1) * (n + 1) = (K + 1) * n + (K + 1) := Nat.mul_add_one _ _
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := of_mem_runCells h
      constructor
      · show a - (R : Int) ≤ a + K + 1 - m - T + i - ((T + i : Nat) : Int)
        omega
      · show a + K + 1 - m - T + i + ((T + i : Nat) : Int) < a + (((K + 1) * (n + 1) : Nat) : Int)
        omega
    · obtain ⟨h1, h2⟩ := sensorCells_read hR hm n _ c h
      constructor <;> omega

/-- **Extending a forcing set.** Let `R + K + 1 = 2 T + m` and `m + 1 = 2 r`. After any forcing set whose stretch has
at least `R` cells, the sensors of `n` windows make it `(K + 1) n` cells longer, with `r n` more cells. -/
theorem forces_extend {K T m R r : Nat} (hd : Detector K T m) (hR : R + K + 1 = 2 * T + m) (hm : m + 1 = 2 * r)
    {C : List (Nat × Int)} {a : Int} {N : Nat} (hC : Forces C a N) (hN : R ≤ N) (n : Nat) :
    Forces (C ++ sensorCells K T m r (a + N) n) a (N + (K + 1) * n) := by
  intro x hx q h1 h2
  rw [whiteAt_append] at hx
  by_cases hq : q < a + N
  · exact hC x hx.1 q h1 hq
  · exact sensor_chain hd hR hm n (a + N) (fun p hp1 hp2 => hC x hx.1 p (by omega) hp2) hx.2 q (by omega)
      (by omega)

/-- If the cells of the set read only its stretch, so do the cells of the extended set. -/
theorem reads_extend {K T m R r : Nat} (hR : R + K + 1 = 2 * T + m) (hm : m + 1 = 2 * r) {C : List (Nat × Int)}
    {a : Int} {N : Nat} (hC : ReadsWithin C a N) (hN : R ≤ N) (n : Nat) :
    ReadsWithin (C ++ sensorCells K T m r (a + N) n) a (N + (K + 1) * n) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨h1, h2⟩ := hC c hc
    constructor <;> omega
  · obtain ⟨h1, h2⟩ := sensorCells_read hR hm n (a + N) c hc
    constructor <;> omega

/-- The cells of a right diagonal read only the cells they force. -/
theorem diag_reads (p : Int) (k : Nat) : ReadsWithin (diagCells p k) p (2 * k - 1) := by
  intro c hc
  obtain ⟨t, ht, rfl⟩ := of_mem_diagCells hc
  constructor
  · show p ≤ p + (t : Int) - (t : Int)
    omega
  · show p + (t : Int) + (t : Int) < p + ((2 * k - 1 : Nat) : Int)
    omega

/-- **Bridging on one right diagonal.** Let every `m` consecutive cells among the wheels `0, …, K` hold a black cell
at tick `T`. If the right diagonal through `p` is white on its first `k` readings and on the `r` readings from `T`,
with `2 (T - k) + m ≤ K` and `m + 1 ≤ 2 r`, then it is white on every reading below `T + r`: the gap of `T - k`
readings is bridged. -/
theorem diag_bridge {K T m : Nat} (hd : Detector K T m) {x : Int → Bool} {p : Int} {k r : Nat} (hk1 : 1 ≤ k)
    (hkT : k ≤ T) (hK : 2 * (T - k) + m ≤ K) (hm : m + 1 ≤ 2 * r) (hup : ∀ t, t < k → diag x p t = false)
    (hlow : ∀ i, i < r → diag x p (T + i) = false) : ∀ t, t < T + r → diag x p t = false := by
  have hrow := diag_white_row hup
  have hsens : ∀ i, i < m → evol x T (p + T + i) = false := fun i hi =>
    run_row_white (r := r) (fun j hj => (evol_congr (by omega)).trans (hlow j hj)) i (by omega)
  have hwin := sensor_step (K := 2 * (T - k) + m) (R := 2 * k - 1) (detector_mono hd hK) (by omega)
    (a := p + ((2 * k - 1 : Nat) : Int)) (fun q hq1 hq2 => hrow q (by omega) hq2)
    (fun i hi => (evol_congr (by omega)).trans (hsens i hi))
  intro t ht
  by_cases htT : t < T
  · show evol x t (p + t) = false
    apply evol_eq_false_of_window_false
    intro q hq1 hq2
    by_cases hq : q < p + ((2 * k - 1 : Nat) : Int)
    · exact hrow q (by omega) hq
    · exact hwin q (by omega) (by omega)
  · have h := hlow (t - T) (by omega)
    rwa [show T + (t - T) = t by omega] at h

/-! ### Two detectors from the kit's left side -/

/-- Bit `j` of `spread r m` is the OR of the bits `j, …, j + m - 1` of `r`. -/
def spread (r : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => spread r m ||| (r >>> m)

theorem spread_black {r m j : Nat} (h : (spread r m).testBit j = true) :
    ∃ i, i < m ∧ r.testBit (j + i) = true := by
  induction m with
  | zero => simp [spread] at h
  | succ m ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · obtain ⟨i, hi, hb⟩ := ih h
      exact ⟨i, by omega, hb⟩
    · exact ⟨m, by omega, by rw [Nat.add_comm]; exact h⟩

/-- From one kernel evaluation: at phase `r` of the strip of `v`, every `m` consecutive wheels from a wheel `j < n`
hold a black cell. -/
theorem window_black {v m n r j : Nat} (h : spread (rowAt 87867 v r) m % 2 ^ n = 2 ^ n - 1) (hj : j < n) :
    ∃ i, i < m ∧ Sp v (j + i) r = true := by
  have e := congrArg (fun y => y.testBit j) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hj, decide_true, Bool.true_and] at e
  exact spread_black e

/-- From one kernel evaluation: at phase `r` the `n` wheels from `lo` are white. -/
theorem gap_white {v r lo n i : Nat} (h : (rowAt 87867 v r >>> lo) % 2 ^ n = 0) (hi : i < n) :
    Sp v (lo + i) r = false := by
  have e := congrArg (fun y => y.testBit i) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hi, decide_true, Bool.true_and,
    Nat.zero_testBit] at e
  exact e

theorem A0_runs : ∀ r, r < 16 → spread (rowAt 87867 A0 r) 21 % 2 ^ 87847 = 2 ^ 87847 - 1 := by decide +kernel
theorem A1_runs : ∀ r, r < 16 → spread (rowAt 87867 A1 r) 21 % 2 ^ 87847 = 2 ^ 87847 - 1 := by decide +kernel
theorem B0_runs : ∀ r, r < 16 → spread (rowAt 87867 B0 r) 21 % 2 ^ 87847 = 2 ^ 87847 - 1 := by decide +kernel
theorem B1_runs : ∀ r, r < 16 → spread (rowAt 87867 B1 r) 21 % 2 ^ 87847 = 2 ^ 87847 - 1 := by decide +kernel
theorem A0_runs_19 : ∀ r, r < 16 → spread (rowAt 87867 A0 r) 19 % 2 ^ 87849 = 2 ^ 87849 - 1 := by decide +kernel
theorem A0_runs_400 : ∀ r, r < 16 → spread (rowAt 87867 A0 r) 11 % 2 ^ 391 = 2 ^ 391 - 1 := by decide +kernel
theorem A1_gap : (rowAt 87867 A1 10 >>> 63915) % 2 ^ 20 = 0 := by decide +kernel
theorem A0_gap : (rowAt 87867 A0 5 >>> 53247) % 2 ^ 18 = 0 := by decide +kernel

/-- A configuration on a strip through wheel `J`, whose rows have no `m` consecutive white wheels from any wheel
below `n`. -/
theorem detector_of_strip {x : Int → Bool} {lo : Int} {v s T0 J m n T j : Nat} (hv : rowAt 87867 v 16 = v)
    (hr : ∀ r, r < 16 → spread (rowAt 87867 v r) m % 2 ^ n = 2 ^ n - 1)
    (hon : OnStrip (Ld x lo) v s T0 J) (hT : T0 + s ≤ T) (hj : j < n) (hJ : j + m ≤ J + 1) :
    ∃ i, i < m ∧ Ld x lo (j + i) T = true := by
  obtain ⟨i, hi, hb⟩ := window_black (hr ((T - s) % 16) (Nat.mod_lt _ (by omega))) hj
  refine ⟨i, hi, ?_⟩
  have e := hon (j + i) (by omega) (T - s) (by omega)
  rw [show T - s + s = T by omega] at e
  rw [e, Sp_mod hv]
  exact hb

/-- **Every 21 consecutive cells.** From tick 177,575 on, behind the leftmost black cell of any configuration, every
21 consecutive cells among the wheels `0, …, 87,866` hold a black cell. -/
theorem detector_four (T : Nat) (hT : 177575 ≤ T) : Detector 87866 T 21 := by
  intro x lo hleft hlo j hj
  obtain ⟨s, hs, h⟩ := forced_front_four_left_side hleft hlo
  rcases h with h | h | h | h
  · exact detector_of_strip (m := 21) (n := 87847) A0_return A0_runs h (by omega) (by omega) (by omega)
  · exact detector_of_strip (m := 21) (n := 87847) A1_return A1_runs h (by omega) (by omega) (by omega)
  · exact detector_of_strip (m := 21) (n := 87847) B0_return B0_runs h (by omega) (by omega) (by omega)
  · exact detector_of_strip (m := 21) (n := 87847) B1_return B1_runs h (by omega) (by omega) (by omega)

/-- The same in cells: the 21 cells from `lo - T + j` of row `T`. -/
theorem window_21_black {x : Int → Bool} {lo : Int} (hleft : ∀ p, p < lo → x p = false) (hlo : x lo = true)
    (T : Nat) (hT : 177575 ≤ T) (j : Nat) (hj : j + 20 ≤ 87866) :
    ∃ i, i < 21 ∧ evol x T (lo - T + ((j + i : Nat) : Int)) = true :=
  detector_four T hT x lo hleft hlo j (by omega)

/-- **Twenty is attained.** The row `A1` has its leftmost black cell at `0`, and at tick 177,578 its wheels 63,915 to
63,934 are white. -/
theorem white_run_twenty : (∀ p, p < 0 → ofRow A1 p = false) ∧ ofRow A1 0 = true ∧
    ∀ i, i < 20 → Ld (ofRow A1) 0 (63915 + i) 177578 = false := by
  refine ⟨ofRow_left A1, ?_, fun i hi => ?_⟩
  · have h := rows_finite.2.2.2.2.2.1
    simpa [ofRow] using h
  · rw [Ld_ofRow (K := 87867) (by omega) A1 177578 (63915 + i) (by omega)]
    show Sp A1 (63915 + i) 177578 = false
    have h := gap_white (v := A1) (r := 10) (lo := 63915) (n := 20) A1_gap hi
    rw [Sp_mod A1_return, show 177578 % 16 = 10 from rfl]
    exact h

/-- So 21 cannot be lowered. -/
theorem not_detector_twenty : ¬ Detector 87866 177578 20 := by
  intro hd
  obtain ⟨i, hi, hb⟩ := hd (ofRow A1) 0 white_run_twenty.1 white_run_twenty.2.1 63915 (by omega)
  rw [white_run_twenty.2.2 i hi] at hb
  cases hb

/-! ### Forcing sets and bridges from the four fronts alone -/

/-- **One level.** For every `n`, `133,653` cells of a right diagonal and `11 n` sensor cells force
`267,305 + 87,867 n` white cells of the initial row, and read no other cell of it. -/
theorem sparse_forcing_diag (a : Int) (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 133653 + 11 * n ∧ Forces C a (267305 + 87867 * n) ∧
      ReadsWithin C a (267305 + 87867 * n) := by
  have hd := detector_four 177575 (Nat.le_refl _)
  have hf : Forces (diagCells a 133653) a 267305 := diag_forces a 133653
  have hr : ReadsWithin (diagCells a 133653) a 267305 := diag_reads a 133653
  refine ⟨diagCells a 133653 ++ sensorCells 87866 177575 21 11 (a + ((267305 : Nat) : Int)) n, ?_,
    forces_extend (R := 267304) hd (by omega) (by omega) hf (by omega) n,
    reads_extend (R := 267304) (by omega) (by omega) hr (by omega) n⟩
  rw [List.length_append, length_diagCells, length_sensorCells]

/-- Every length with the one-level sets: at most `133,653 + 11 N / 87,867` cells. -/
theorem sparse_forcing_diag_every (a : Int) (N : Nat) :
    ∃ C : List (Nat × Int), 87867 * C.length ≤ 11 * N + 87867 * 133653 ∧ Forces C a N := by
  obtain ⟨C, hl, hf, _⟩ := sparse_forcing_diag a (N / 87867)
  exact ⟨C, by omega, forces_mono hf (by omega)⟩

/-- **The gap under a long run.** On any right diagonal of any configuration: a white run of `k` readings, a gap of
at most 43,922 readings, and a white run of 11 readings from reading `T ≥ 177,575` force the gap white. -/
theorem bridge_four {x : Int → Bool} {p : Int} {k T : Nat} (hk1 : 1 ≤ k) (hkT : k ≤ T) (hT : 177575 ≤ T)
    (hg : T - k ≤ 43922) (hup : ∀ t, t < k → diag x p t = false)
    (hlow : ∀ i, i < 11 → diag x p (T + i) = false) : ∀ t, t < T + 11 → diag x p t = false :=
  diag_bridge (K := 87866) (m := 21) (detector_four T hT) hk1 hkT (by omega) (by omega) hup hlow

/-! ### Pinning the single seed -/

/-- `C` pins the single seed on `-N, …, N`: every configuration whose evolution agrees with the rule 30 pattern on
the cells of `C` agrees with the seed on those cells of the initial row. -/
def PinsSeed (C : List (Nat × Int)) (N : Nat) : Prop :=
  ∀ x : Int → Bool, (∀ c, c ∈ C → evol x c.1 c.2 = cell c.1 c.2) → ∀ q, -(N : Int) ≤ q → q ≤ N → x q = seed q

/-- A cell of the rule 30 pattern that reads only white cells of the seed's row is white. -/
theorem cell_white_of_reads {c : Nat × Int} {a : Int} {n : Nat} (h : a ≤ c.2 - c.1 ∧ c.2 + c.1 < a + n)
    (hz : 0 < a ∨ a + n ≤ 0) : cell c.1 c.2 = false := by
  rw [← evol_seed]
  apply evol_eq_false_of_window_false
  intro q hq1 hq2
  have hne : q ≠ 0 := by omega
  simp [seed, hne]

/-- A forcing set for each side that reads only its side, and the black cell: together they pin the seed. -/
theorem pins_of_forces {CL CR : List (Nat × Int)} {N : Nat} (hL : Forces CL (-(N : Int)) N)
    (hLr : ReadsWithin CL (-(N : Int)) N) (hR : Forces CR 1 N) (hRr : ReadsWithin CR 1 N) :
    PinsSeed (CL ++ (0, 0) :: CR) N := by
  intro x hx q h1 h2
  have hwL : WhiteAt x CL := fun c hc => by
    rw [hx c (List.mem_append_left _ hc)]
    exact cell_white_of_reads (hLr c hc) (Or.inr (by omega))
  have hwR : WhiteAt x CR := fun c hc => by
    rw [hx c (List.mem_append_right _ (List.Mem.tail _ hc))]
    exact cell_white_of_reads (hRr c hc) (Or.inl (by omega))
  have h0 : x 0 = true := hx (0, 0) (List.mem_append_right _ (List.Mem.head _))
  by_cases hq0 : q = 0
  · subst hq0
    rw [h0]
    rfl
  · have hs : seed q = false := by simp [seed, hq0]
    rw [hs]
    by_cases hneg : q < 0
    · exact hL x hwL q h1 (by omega)
    · exact hR x hwR q (by omega) (by omega)

/-- A pinned seed pins the pattern: every cell `(t, p)` with `-N ≤ p - t` and `p + t ≤ N` agrees. -/
theorem pinned_triangle {C : List (Nat × Int)} {N : Nat} (h : PinsSeed C N) {x : Int → Bool}
    (hx : ∀ c, c ∈ C → evol x c.1 c.2 = cell c.1 c.2) (t : Nat) (p : Int) (h1 : -(N : Int) ≤ p - t)
    (h2 : p + t ≤ N) : evol x t p = cell t p := by
  rw [← evol_seed]
  exact evol_window (fun q hq1 hq2 => h x hx q (by omega) (by omega))

/-- One level: `267,307 + 22 n` cells of the rule 30 pattern pin the seed on `-N, …, N`, `N = 267,305 + 87,867 n`. -/
theorem seed_pinned_diag (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 267307 + 22 * n ∧ PinsSeed C (267305 + 87867 * n) := by
  obtain ⟨CL, lL, fL, rL⟩ := sparse_forcing_diag (-((267305 + 87867 * n : Nat) : Int)) n
  obtain ⟨CR, lR, fR, rR⟩ := sparse_forcing_diag 1 n
  refine ⟨CL ++ (0, 0) :: CR, ?_, pins_of_forces fL rL fR rR⟩
  rw [List.length_append, List.length_cons, lL, lR]
  omega

/-! ### Two levels: the first 401 wheels supply the run-up -/

/-- From tick 798 on, every 11 consecutive cells among the wheels `0, …, 400`. -/
theorem detector_400 (T : Nat) (hT : 798 ≤ T) : Detector 400 T 11 := by
  intro x lo hleft hlo j hj
  obtain ⟨s, hs, h⟩ := forced_front_400_left_side hleft hlo
  exact detector_of_strip (m := 11) (n := 391) A0_return A0_runs_400 h (by omega) (by omega) (by omega)

/-- The first level: `604 + 6 n` cells force `1,207 + 401 n` white cells. -/
theorem sparse_forcing_400 (a : Int) (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 604 + 6 * n ∧ Forces C a (1207 + 401 * n) ∧
      ReadsWithin C a (1207 + 401 * n) := by
  have hd := detector_400 798 (Nat.le_refl _)
  have hf : Forces (diagCells a 604) a 1207 := diag_forces a 604
  have hr : ReadsWithin (diagCells a 604) a 1207 := diag_reads a 604
  refine ⟨diagCells a 604 ++ sensorCells 400 798 11 6 (a + ((1207 : Nat) : Int)) n, ?_,
    forces_extend (R := 1206) hd (by omega) (by omega) hf (by omega) n,
    reads_extend (R := 1206) (by omega) (by omega) hr (by omega) n⟩
  rw [List.length_append, length_diagCells, length_sensorCells]

/-- The first level pins the seed too: `1,209 + 12 n` cells of the rule 30 pattern pin it on `-N, …, N`,
`N = 1,207 + 401 n`. -/
theorem seed_pinned_400 (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 1209 + 12 * n ∧ PinsSeed C (1207 + 401 * n) := by
  obtain ⟨CL, lL, fL, rL⟩ := sparse_forcing_400 (-((1207 + 401 * n : Nat) : Int)) n
  obtain ⟨CR, lR, fR, rR⟩ := sparse_forcing_400 1 n
  refine ⟨CL ++ (0, 0) :: CR, ?_, pins_of_forces fL rL fR rR⟩
  rw [List.length_append, List.length_cons, lL, lR]
  omega

/-- **Sparse forcing sets.** For every `n`, a list of `4,588 + 11 n` cells forces `267,471 + 87,867 n` white cells of
the initial row and reads no other cell of it: 604 cells of a right diagonal, 6 cells for each of 664 windows of 401
cells, and 11 cells for each of `n` windows of 87,867 cells. -/
theorem sparse_forcing (a : Int) (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 4588 + 11 * n ∧ Forces C a (267471 + 87867 * n) ∧
      ReadsWithin C a (267471 + 87867 * n) := by
  obtain ⟨C, hl, hf, hr⟩ := sparse_forcing_400 a 664
  have hf' : Forces C a 267471 := hf
  have hr' : ReadsWithin C a 267471 := hr
  have hd := detector_four 177575 (Nat.le_refl _)
  refine ⟨C ++ sensorCells 87866 177575 21 11 (a + ((267471 : Nat) : Int)) n, ?_,
    forces_extend (R := 267304) hd (by omega) (by omega) hf' (by omega) n,
    reads_extend (R := 267304) (by omega) (by omega) hr' (by omega) n⟩
  rw [List.length_append, length_sensorCells, hl]

/-- **Every length.** `N` white cells are forced by at most `4,588 + 11 N / 87,867` cells: one cell in 7,988. -/
theorem sparse_forcing_every (a : Int) (N : Nat) :
    ∃ C : List (Nat × Int), 87867 * C.length ≤ 11 * N + 87867 * 4588 ∧ Forces C a N := by
  obtain ⟨C, hl, hf, _⟩ := sparse_forcing a (N / 87867)
  exact ⟨C, by omega, forces_mono hf (by omega)⟩

/-- **The rule 30 pattern is pinned by few of its own cells.** For every `n`, `9,177 + 22 n` cells of the pattern
pin the seed on the cells `-N, …, N` of its row, `N = 267,471 + 87,867 n`: no other configuration agrees with the
pattern on them unless it agrees with the seed there. -/
theorem seed_pinned (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 9177 + 22 * n ∧ PinsSeed C (267471 + 87867 * n) := by
  obtain ⟨CL, lL, fL, rL⟩ := sparse_forcing (-((267471 + 87867 * n : Nat) : Int)) n
  obtain ⟨CR, lR, fR, rR⟩ := sparse_forcing 1 n
  refine ⟨CL ++ (0, 0) :: CR, ?_, pins_of_forces fL rL fR rR⟩
  rw [List.length_append, List.length_cons, lL, lR]
  omega

/-- The gap under a run, at the small size: a white run of `k` readings, a gap of at most 194 readings, and a white
run of 6 readings from reading `T ≥ 798` force the gap white. -/
theorem bridge_400 {x : Int → Bool} {p : Int} {k T : Nat} (hk1 : 1 ≤ k) (hkT : k ≤ T) (hT : 798 ≤ T)
    (hg : T - k ≤ 194) (hup : ∀ t, t < k → diag x p t = false)
    (hlow : ∀ i, i < 6 → diag x p (T + i) = false) : ∀ t, t < T + 6 → diag x p t = false :=
  diag_bridge (K := 400) (m := 11) (detector_400 T hT) hk1 hkT (by omega) (by omega) hup hlow

/-! ### Every depth: the ladder -/

/-- **A detector at every depth.** For every `K ≤ 87,866`, from tick `16 K + 15` on, every 21 consecutive cells
among the wheels `0, …, K` behind the leftmost black cell of any configuration hold a black cell
(`Rule30FourFrontsBase.F_linear_bounds`: wheel `j` is on its strip from strip tick `16 j`). -/
theorem detector_zone (K : Nat) (hK : K ≤ 87866) (T : Nat) (hT : 16 * K + 15 ≤ T) : Detector K T 21 := by
  intro x lo hleft hlo j hj
  have hrec := Ld_recurrence (x := x) (anchor := lo) hleft
  have h0 : Ld x lo 0 0 = true := by simpa [Ld, evol] using hlo
  obtain ⟨s, hs, h⟩ := forced_front_four hrec h0
  have key : ∀ v, AlignedFrom (Ld x lo) v s (F (wd v)) 87866 → OnStrip (Ld x lo) v s (16 * K) K :=
    fun v hal i hi t ht => hal i (by omega) t (Nat.le_trans (F_linear_bounds (wd_lt v) i).2 (by omega))
  rcases h with h | h | h | h
  · exact detector_of_strip (m := 21) (n := 87847) A0_return A0_runs (key A0 h) (by omega) (by omega) (by omega)
  · exact detector_of_strip (m := 21) (n := 87847) A1_return A1_runs (key A1 h) (by omega) (by omega) (by omega)
  · exact detector_of_strip (m := 21) (n := 87847) B0_return B0_runs (key B0 h) (by omega) (by omega) (by omega)
  · exact detector_of_strip (m := 21) (n := 87847) B1_return B1_runs (key B1 h) (by omega) (by omega) (by omega)

/-- **The gap under a run, at every size.** On any right diagonal of any configuration: under a white run of `k`
readings, a white run of 11 readings forces every gap of `g` readings with `31 g + 351 ≤ k` and `g ≤ 43,922`. -/
theorem bridge_every {x : Int → Bool} {p : Int} {k T : Nat} (hkT : k ≤ T) (hg : 31 * (T - k) + 351 ≤ k)
    (hg' : T - k ≤ 43922) (hup : ∀ t, t < k → diag x p t = false)
    (hlow : ∀ i, i < 11 → diag x p (T + i) = false) : ∀ t, t < T + 11 → diag x p t = false :=
  diag_bridge (K := 2 * (T - k) + 21) (m := 21) (detector_zone _ (by omega) T (by omega)) (by omega) hkT
    (Nat.le_refl _) (by omega) hup hlow

/-- The gap that 11 readings bridge under a run of `k` readings. -/
def gapOf (k : Nat) : Nat := min ((k - 351) / 31) 43922

theorem gapOf_le (k : Nat) (hk : 351 ≤ k) : 31 * gapOf k + 351 ≤ k ∧ gapOf k ≤ 43922 := by
  have h1 := Nat.min_le_left ((k - 351) / 31) 43922
  have h2 := Nat.min_le_right ((k - 351) / 31) 43922
  unfold gapOf
  omega

/-- The readings forced after `n` rungs, from a first run of `k0`: each rung is a gap of `gapOf` and a run of 11. -/
def ladder (k0 : Nat) : Nat → Nat
  | 0 => k0
  | n + 1 => ladder k0 n + gapOf (ladder k0 n) + 11

theorem le_ladder (k0 : Nat) : ∀ n, k0 ≤ ladder k0 n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have h := le_ladder k0 n
    show k0 ≤ ladder k0 n + gapOf (ladder k0 n) + 11
    omega

/-- **The ladder: one right diagonal, eleven cells a rung.** On any right diagonal of any configuration, let the
first `k0 ≥ 351` readings be white, and for each `i < n` the 11 readings after a gap of `gapOf (ladder k0 i)` below
the first `ladder k0 i`. Then the first `ladder k0 n` readings are white. These are `k0 + 11 n` cells. -/
theorem ladder_white {x : Int → Bool} {p : Int} {k0 : Nat} (hk0 : 351 ≤ k0) :
    ∀ n, (∀ t, t < k0 → diag x p t = false) →
      (∀ i, i < n → ∀ j, j < 11 → diag x p (ladder k0 i + gapOf (ladder k0 i) + j) = false) →
      ∀ t, t < ladder k0 n → diag x p t = false
  | 0, h0, _ => h0
  | n + 1, h0, hr => by
    have ih := ladder_white hk0 n h0 (fun i hi => hr i (by omega))
    have hge := le_ladder k0 n
    obtain ⟨g1, g2⟩ := gapOf_le (ladder k0 n) (by omega)
    exact bridge_every (k := ladder k0 n) (T := ladder k0 n + gapOf (ladder k0 n)) (by omega) (by omega) (by omega)
      ih (hr n (by omega))

/-- **Geometric growth.** While the forced readings number between 381 and 1,361,933, a rung multiplies them by
`32 / 31`, up to 40: `32 k ≤ 31 k' + 40`. Above 1,361,963 a rung adds 43,933. -/
theorem ladder_growth (k0 n : Nat) (h1 : 381 ≤ ladder k0 n) (h2 : ladder k0 n ≤ 1361933) :
    32 * ladder k0 n ≤ 31 * ladder k0 (n + 1) + 40 := by
  show 32 * ladder k0 n ≤ 31 * (ladder k0 n + gapOf (ladder k0 n) + 11) + 40
  have e : gapOf (ladder k0 n) = (ladder k0 n - 351) / 31 := by
    unfold gapOf
    exact Nat.min_eq_left (by omega)
  rw [e]
  omega

theorem ladder_tail (k0 n : Nat) (h : 1361963 ≤ ladder k0 n) : ladder k0 (n + 1) = ladder k0 n + 43933 := by
  show ladder k0 n + gapOf (ladder k0 n) + 11 = ladder k0 n + 43933
  have e : gapOf (ladder k0 n) = 43922 := by
    unfold gapOf
    exact Nat.min_eq_right (by omega)
  rw [e]

/-! ### The single seed -/

/-- **The rule 30 pattern.** From row 176,968 on, every 19 consecutive cells among the first 87,867 behind the left
edge hold a black cell. -/
theorem seed_window_19 {t : Nat} (ht : 176968 ≤ t) (j : Nat) (hj : j + 18 ≤ 87866) :
    ∃ i, i < 19 ∧ D (j + i) t = true := by
  obtain ⟨i, hi, hb⟩ := window_black (v := A0) (m := 19) (n := 87849) (r := t % 16)
    (A0_runs_19 (t % 16) (Nat.mod_lt _ (by omega))) (show j < 87849 by omega)
  refine ⟨i, hi, ?_⟩
  rw [seed_eq_A0_176968 (by omega) ht, Sp_mod A0_return]
  exact hb

/-- Nineteen is exact: the 18 cells on the left diagonals 53,247 to 53,264 are white every 16 rows. -/
theorem seed_run_18 (q i : Nat) (hi : i < 18) : D (53247 + i) (176981 + 16 * q) = false := by
  have h := gap_white (v := A0) (r := 5) (lo := 53247) (n := 18) A0_gap hi
  rw [seed_eq_A0_176968 (by omega) (by omega), Sp_mod A0_return, show (176981 + 16 * q) % 16 = 5 by omega]
  exact h

/-! ### Why a black cell is always near -/

/-- A white pair of adjacent wheels forces the pair one wheel nearer the edge to be white, down to wheel `0`. -/
theorem white_pair_descends {b : Nat → Nat → Bool} (hb : Recurrence b) (T : Nat) :
    ∀ j, (∀ t, T ≤ t → b j t = false ∧ b (j + 1) t = false) → b 0 T = false
  | 0, h => (h T (Nat.le_refl _)).1
  | j + 1, h => white_pair_descends hb T j (fun t ht => by
      have e := hb.2.2 j t
      have h2 : b (j + 2) (t + 1) = false := (h (t + 1) (by omega)).2
      have h3 : b (j + 2) t = false := (h t ht).2
      rw [h2, (h t ht).1, h3] at e
      have hj : b j t = false := by
        revert e
        cases b j t <;> simp
      exact ⟨hj, (h t ht).1⟩)

theorem wheel_zero_const {b : Nat → Nat → Bool} (hb : Recurrence b) (h0 : b 0 0 = true) : ∀ t, b 0 t = true
  | 0 => h0
  | t + 1 => by rw [hb.1 t]; exact wheel_zero_const hb h0 t

/-- **No evaluation needed.** In an array with the left-diagonal recurrence and a black wheel `0`, if the wheels `j`
and `j + 1` have period `P` from tick `T`, a black cell lies on them within the `P` ticks from `T`. -/
theorem periodic_pair_black {b : Nat → Nat → Bool} (hb : Recurrence b) (h0 : b 0 0 = true) {j P T : Nat}
    (hP : 0 < P) (hper : ∀ t, T ≤ t → b j (t + P) = b j t ∧ b (j + 1) (t + P) = b (j + 1) t) :
    ∃ r, r < P ∧ (b j (T + r) = true ∨ b (j + 1) (T + r) = true) := by
  apply Classical.byContradiction
  intro hno
  have hw : ∀ r, r < P → b j (T + r) = false ∧ b (j + 1) (T + r) = false := by
    intro r hr
    constructor
    · cases h : b j (T + r) with
      | false => rfl
      | true => exact absurd ⟨r, hr, Or.inl h⟩ hno
    · cases h : b (j + 1) (T + r) with
      | false => rfl
      | true => exact absurd ⟨r, hr, Or.inr h⟩ hno
  have hall : ∀ q r, r < P → b j (T + r + q * P) = false ∧ b (j + 1) (T + r + q * P) = false := by
    intro q
    induction q with
    | zero =>
      intro r hr
      rw [Nat.zero_mul, Nat.add_zero]
      exact hw r hr
    | succ q ih =>
      intro r hr
      have hp := hper (T + r + q * P) (by omega)
      have e : T + r + (q + 1) * P = T + r + q * P + P := by rw [Nat.add_one_mul]; omega
      rw [e, hp.1, hp.2]
      exact ih r hr
  have hzero : b 0 T = false := white_pair_descends hb T j (fun t ht => by
    have h := hall ((t - T) / P) ((t - T) % P) (Nat.mod_lt _ hP)
    have e : T + (t - T) % P + (t - T) / P * P = t := by
      have hm := Nat.mod_add_div (t - T) P
      rw [Nat.mul_comm] at hm
      omega
    rw [e] at h
    exact h)
  rw [wheel_zero_const hb h0 T] at hzero
  cases hzero

/-- **Two adjacent wheels, sixteen ticks.** Behind the leftmost black cell of any configuration, the 32 cells of two
adjacent wheels `j, j + 1 ≤ 87,866` over any 16 consecutive ticks from tick 177,575 hold a black cell. -/
theorem pair_black_four {x : Int → Bool} {lo : Int} (hleft : ∀ p, p < lo → x p = false) (hlo : x lo = true)
    (j : Nat) (hj : j + 1 ≤ 87866) (T : Nat) (hT : 177575 ≤ T) :
    ∃ r, r < 16 ∧ (Ld x lo j (T + r) = true ∨ Ld x lo (j + 1) (T + r) = true) := by
  have hrec := Ld_recurrence (x := x) (anchor := lo) hleft
  have h0 : Ld x lo 0 0 = true := by simpa [Ld, evol] using hlo
  obtain ⟨s, hs, h⟩ := forced_front_four_left_side hleft hlo
  have key : ∀ v, rowAt 87867 v 16 = v → OnStrip (Ld x lo) v s 177560 87866 →
      ∀ i, i ≤ 87866 → ∀ t, T ≤ t → Ld x lo i (t + 16) = Ld x lo i t := by
    intro v hv hon i hi t ht
    have e1 := hon i hi (t + 16 - s) (by omega)
    have e2 := hon i hi (t - s) (by omega)
    rw [show t + 16 - s + s = t + 16 by omega] at e1
    rw [show t - s + s = t by omega] at e2
    rw [e1, e2, show t + 16 - s = (t - s) + 1 * 16 by omega, Sp_add_mul hv]
  have per : ∀ i, i ≤ 87866 → ∀ t, T ≤ t → Ld x lo i (t + 16) = Ld x lo i t := by
    rcases h with h | h | h | h
    · exact key A0 A0_return h
    · exact key A1 A1_return h
    · exact key B0 B0_return h
    · exact key B1 B1_return h
  exact periodic_pair_black hrec h0 (by omega) (fun t ht => ⟨per j (by omega) t ht, per (j + 1) hj t ht⟩)

end Rule30ForcingSets
end Ruliology.CellularAutomata
