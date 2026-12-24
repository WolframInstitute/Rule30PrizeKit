module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30EtherThreeLeft
public import Ruliology.CellularAutomata.Rule30PeriodThreeEntry

/-!
# Coupled period-three `011` trap entry at slope `1` (`T + 461`)

For an uncoupled right half driven by `011^∞` that is white beyond `D`,
`Rule30PeriodThreeEntry.finite_enters_011` proves entry into `trap011` at every gate tick
`N ≥ 3 D + 820`, and `Rule30PeriodThreeEntry.slope_011` shows that no uncoupled right-half bound
can achieve slope below `5/2` (and an infinite right half need never enter: it may instead keep a
white gate forever, `Rule30PeriodThreeEntry.enters_or_constant_011`).

For a **coupled bi-infinite** Rule 30 evolution `evol c` whose **west half** is finitely supported
(`∀ p < -W, c p = false`) — with **no finiteness assumption whatsoever on the right half** — the
left-permutivity sideways coupling breaks through the `5/2` right-half slope barrier to **slope `1`**:

1. **Exact constant-gate prefix forcing (`constant_gate_forces_west_ether`,
   `finite_west_constant_gate_exact`, `finite_west_constant_gate_bound`).**
   Under a `011` center column on `0 .. 3 r`, left permutivity fixes column `-1` at phases `1, 2`
   to `(0, 1)` and at phase `0` to the complement of the gate `evol c (3 k) 1`. Therefore, keeping
   the gate constant (`b = false` or `b = true`) for `r` periods forces the initial west strip
   `c (-1), ..., c (-3 r)` to match the unique matching `011` period-3 ether alignment
   (`etherConf 11` for white gate `b = false`, `etherConf 2` for black gate `b = true`). Since both
   ether alignments have maximum zero run length `4` going west, a west half white left of `-W`
   satisfies `3 r ≤ M3 b W ≤ W + 4`. In particular, no coupled evolution with finite west support
   and `011` center can have an eventually constant gate (`coupled_no_eventual_constant_gate_011`).
2. **Coupled trap entry at slope `1` (`coupled_enters_011_exact`, `coupled_enters_011`).**
   By `Rule30PeriodThreeEntry.outside_011`, staying outside `trap011` at a gate tick `N = 306 + 3 q`
   forces the gate to be white (`false`) at every gate tick `153 + 3 i` for `0 ≤ i ≤ q` (`q + 1`
   consecutive periods). Restarting at tick `153`, where the west support has expanded to at most
   `W + 153`, forces `evol c 153` to match `etherConf 11` to depth `3 (q + 1) = N - 303`
   (`coupled_outside_011_forces_west_ether11`), so `N - 303 ≤ M3_11 (W + 153) ≤ W + 157`, i.e.
   `N ≤ W + 460`. Hence `W + 461 ≤ N` (and the exact mod-12 refinement `303 + M3_11 (W + 153) < N`)
   forces `InTrap trap011 (rightFilm c) N`, even when the right half is infinite.
3. **Single-cell Rule 30 improvement (`centre_011_coupled`, `centre_free_011_coupled`,
   `centre_gaps_011_coupled`).**
   Taking `c := fun p => cell T p` (`W = T`) improves `Rule30PeriodThreeEntry.centre_011` from
   `3 T + 820` to `T + 461`, and `Rule30PeriodThreeEntry.centre_free_011` from `4 T + 822` to
   `2 T + 461`.

**Scope:** This is a partial structural strengthening of trap entry for `011`; it does **not**
prove `Left011`, `C3w w011`, period-3 exclusion, or Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30PeriodThreeCoupledEntry

open Rule30Jen Rule30Diagonals Rule30Ether Rule30EtherThree Rule30Realization
open Rule30PeriodThreeEntry Rule30PeriodThreeEntryTables

/-! ### Bi-infinite film bridge and west support -/

/-- The right half (`p ≥ 0`) of a bi-infinite Rule 30 evolution from `c`. -/
def rightFilm (c : Int → Bool) (t p : Nat) : Bool := evol c t (p : Int)

theorem rightFilm_isR30 (c : Int → Bool) : IsR30 (rightFilm c) := by
  intro t p
  show evol c (t + 1) ((p + 1 : Nat) : Int) =
    rule (evol c t (p : Int)) (evol c t ((p + 1 : Nat) : Int)) (evol c t ((p + 2 : Nat) : Int))
  simp only [evol]
  have e1 : ((p + 1 : Nat) : Int) - 1 = (p : Int) := by omega
  have e2 : ((p + 1 : Nat) : Int) + 1 = ((p + 2 : Nat) : Int) := by omega
  rw [e1, e2]

theorem evol_add (c : Int → Bool) (s : Nat) : ∀ (t : Nat) (p : Int),
    evol (evol c s) t p = evol c (s + t) p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (evol c s) t (p - 1)) (evol (evol c s) t p) (evol (evol c s) t (p + 1)) =
      evol c (s + (t + 1)) p
    rw [evol_add c s t (p - 1), evol_add c s t p, evol_add c s t (p + 1),
      show s + (t + 1) = (s + t) + 1 by omega]
    rfl

theorem evol_cell (T : Nat) : ∀ (t : Nat) (p : Int),
    evol (fun q => cell T q) t p = cell (T + t) p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (fun q => cell T q) t (p - 1)) (evol (fun q => cell T q) t p)
      (evol (fun q => cell T q) t (p + 1)) = cell (T + (t + 1)) p
    rw [evol_cell T t (p - 1), evol_cell T t p, evol_cell T t (p + 1),
      show T + (t + 1) = (T + t) + 1 by omega]
    rfl

/-- Finite west support spreads west by at most one cell per tick. -/
theorem evol_west_support {c : Int → Bool} {W : Nat}
    (hW : ∀ p : Int, p < -(W : Int) → c p = false) :
    ∀ (t : Nat) (p : Int), p < -((W + t : Nat) : Int) → evol c t p = false
  | 0, p, hp => hW p (by omega)
  | t + 1, p, hp => by
    show rule (evol c t (p - 1)) (evol c t p) (evol c t (p + 1)) = false
    rw [evol_west_support hW t (p - 1) (by omega),
      evol_west_support hW t p (by omega),
      evol_west_support hW t (p + 1) (by omega)]
    rfl

/-! ### Left-permutivity sideways uniqueness -/

/-- Left permutivity of bi-infinite Rule 30. -/
theorem evol_left (c : Int → Bool) (t : Nat) (p : Int) :
    evol c t (p - 1) = xor (evol c (t + 1) p) (evol c t p || evol c t (p + 1)) := by
  show evol c t (p - 1) =
    xor (xor (evol c t (p - 1)) (evol c t p || evol c t (p + 1))) (evol c t p || evol c t (p + 1))
  exact (xor_xor_cancel _ _).symm

/-- **Sideways prefix uniqueness.** If two bi-infinite Rule 30 evolutions agree on column `0` for
`0 ≤ t ≤ H` and on column `-1` for `0 ≤ t < H`, then they agree on the entire west causal triangle
`t + d ≤ H` (in particular, their initial rows agree on `-1, ..., -H`). -/
theorem evol_west_eq_of_col0_colM1 {c1 c2 : Int → Bool} {H : Nat}
    (h0 : ∀ t, t ≤ H → evol c1 t 0 = evol c2 t 0)
    (h1 : ∀ t, t < H → evol c1 t (-1) = evol c2 t (-1)) :
    ∀ (d t : Nat), t + d ≤ H → evol c1 t (-(d : Int)) = evol c2 t (-(d : Int)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t htd
    match d with
    | 0 =>
      simpa using h0 t (by omega)
    | 1 =>
      simpa using h1 t (by omega)
    | m + 2 =>
      have e : -((m + 2 : Nat) : Int) = -((m + 1 : Nat) : Int) - 1 := by omega
      have ep : -((m + 1 : Nat) : Int) + 1 = -(m : Int) := by omega
      rw [e, evol_left, evol_left, ep]
      rw [ih (m + 1) (by omega) (t + 1) (by omega),
        ih (m + 1) (by omega) t (by omega),
        ih m (by omega) t (by omega)]

/-- Column `-1` under a `011` center column on `0 .. 3 r` is uniquely fixed by the gate
`evol c (3 k) 1` on `0 ≤ k < r`. -/
theorem evol_colM1_of_011 {c : Int → Bool} {r : Nat}
    (h0 : ∀ t, t ≤ 3 * r → evol c t 0 = wordAt3 w011 t) :
    ∀ t, t < 3 * r →
      (t % 3 = 0 → evol c t (-1) = !evol c t 1) ∧
      (t % 3 = 1 → evol c t (-1) = false) ∧
      (t % 3 = 2 → evol c t (-1) = true) := by
  intro t ht
  have c0 := h0 t (by omega)
  have c1 := h0 (t + 1) (by omega)
  rw [wordAt3_011] at c0 c1
  have hl := evol_left c t 0
  rw [show (0 : Int) - 1 = -1 by rfl, show (0 : Int) + 1 = 1 by rfl, c0, c1] at hl
  refine ⟨fun hφ => ?_, fun hφ => ?_, fun hφ => ?_⟩
  · rw [hl, hφ, show (t + 1) % 3 = 1 by omega]; cases evol c t 1 <;> rfl
  · rw [hl, hφ, show (t + 1) % 3 = 2 by omega]; rfl
  · rw [hl, hφ, show (t + 1) % 3 = 0 by omega]; rfl

/-! ### The two `011` period-3 ether alignments -/

/-- Bi-infinite initial row of the period-3 ether aligned so column `0` is ether column `j0`. -/
def etherConf (j0 : Nat) (p : Int) : Bool :=
  ether3 (((p + (j0 : Int)) % 12).toNat) 0

theorem evol_etherConf (j0 : Nat) : ∀ (t : Nat) (p : Int),
    evol (etherConf j0) t p = ether3 (((p + (j0 : Int)) % 12).toNat) t
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (etherConf j0) t (p - 1)) (evol (etherConf j0) t p)
      (evol (etherConf j0) t (p + 1)) = ether3 (((p + (j0 : Int)) % 12).toNat) (t + 1)
    rw [evol_etherConf j0 t (p - 1), evol_etherConf j0 t p, evol_etherConf j0 t (p + 1),
      ether3_rule]
    congr 1
    · exact ether3_congr (by omega) rfl
    · exact ether3_congr (by omega) rfl

/-- The `011` ether alignment corresponding to constant gate value `b`:
`11` for the white gate (`false`) and `2` for the black gate (`true`). -/
def gateEther (b : Bool) : Nat := if b then 2 else 11

theorem etherConf_col0_011 (b : Bool) (t : Nat) :
    evol (etherConf (gateEther b)) t 0 = wordAt3 w011 t := by
  rw [evol_etherConf]
  cases b
  · have h := aligned3_spec (w := w011) (j0 := 11) (s := 0) (by decide) t
    simpa [gateEther, show ((0 : Int) + 11) % 12 = 11 by decide] using h
  · have h := aligned3_spec (w := w011) (j0 := 2) (s := 0) (by decide) t
    simpa [gateEther, show ((0 : Int) + 2) % 12 = 2 by decide] using h

theorem etherConf_gate_011 (b : Bool) (k : Nat) :
    evol (etherConf (gateEther b)) (3 * k) 1 = b := by
  rw [evol_etherConf]
  cases b
  · exact (ether3_congr (j' := 0) (φ' := 0) (by decide) (by omega)).trans rfl
  · exact (ether3_congr (j' := 3) (φ' := 0) (by decide) (by omega)).trans rfl

/-! ### Exact west black-depth offset and period-3 budget `M3` -/

/-- Exact distance `offset ∈ {1, ..., 5}` from `W` to the first black cell of
`etherConf (gateEther b)` strictly west of `-W`. -/
def firstBlackOffset (b : Bool) (W : Nat) : Nat :=
  match b, W % 12 with
  | false, 0 => 1
  | false, 1 => 1
  | false, 2 => 1
  | false, 3 => 1
  | false, 4 => 1
  | false, 5 => 3
  | false, 6 => 2
  | false, 7 => 1
  | false, 8 => 5
  | false, 9 => 4
  | false, 10 => 3
  | false, _ => 2
  | true, 0 => 4
  | true, 1 => 3
  | true, 2 => 2
  | true, 3 => 1
  | true, 4 => 1
  | true, 5 => 1
  | true, 6 => 1
  | true, 7 => 1
  | true, 8 => 3
  | true, 9 => 2
  | true, 10 => 1
  | true, _ => 5

/-- Exact maximum number of ticks `3 r` during which a west half white left of `-W` can keep a
constant gate `b` under a `011` center column. -/
def M3 (b : Bool) (W : Nat) : Nat :=
  3 * ((W + firstBlackOffset b W - 1) / 3)

/-- White-gate (`j = 11`) exact period-3 budget. -/
abbrev M3_11 (W : Nat) : Nat := M3 false W

/-- Black-gate (`j = 2`) exact period-3 budget. -/
abbrev M3_2 (W : Nat) : Nat := M3 true W

theorem firstBlackOffset_bounds (b : Bool) (W : Nat) :
    1 ≤ firstBlackOffset b W ∧ firstBlackOffset b W ≤ 5 := by
  have hmod : W % 12 < 12 := Nat.mod_lt W (by decide)
  cases b <;> unfold firstBlackOffset <;>
    (have : W % 12 = 0 ∨ W % 12 = 1 ∨ W % 12 = 2 ∨ W % 12 = 3 ∨ W % 12 = 4 ∨ W % 12 = 5 ∨
      W % 12 = 6 ∨ W % 12 = 7 ∨ W % 12 = 8 ∨ W % 12 = 9 ∨ W % 12 = 10 ∨ W % 12 = 11 := by omega) <;>
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem M3_le (b : Bool) (W : Nat) : M3 b W ≤ W + 4 := by
  have hb := firstBlackOffset_bounds b W
  unfold M3
  omega

theorem M3_11_ge_153 (W : Nat) : 153 ≤ M3_11 (W + 153) := by
  have hb := firstBlackOffset_bounds false (W + 153)
  unfold M3_11 M3
  omega

theorem etherConf_black_small : ∀ (b : Bool) (r : Nat), r < 12 →
    etherConf (gateEther b) (-((r + firstBlackOffset b r : Nat) : Int)) = true := by
  decide

/-- The cell at depth `W + firstBlackOffset b W > W` in `etherConf (gateEther b)` is black. -/
theorem etherConf_black_at_first_offset (b : Bool) (W : Nat) :
    etherConf (gateEther b) (-((W + firstBlackOffset b W : Nat) : Int)) = true := by
  have hfo : firstBlackOffset b W = firstBlackOffset b (W % 12) := by
    unfold firstBlackOffset
    rw [Nat.mod_mod]
  have hsmall := etherConf_black_small b (W % 12) (Nat.mod_lt W (by decide))
  rw [hfo]
  unfold etherConf at hsmall ⊢
  rw [← hsmall]
  apply ether3_congr _ rfl
  omega

/-! ### Finite-west constant-gate observation theorems -/

/-- **Constant-gate west prefix forcing.** Under a `011` center on `0 .. 3 r`, keeping the gate
equal to `b` for `r` consecutive periods forces the initial west strip `c (-1), ..., c (-3 r)` to
agree with `etherConf (gateEther b)`. -/
theorem constant_gate_forces_west_ether {c : Int → Bool} {b : Bool} {r : Nat}
    (h0 : ∀ t, t ≤ 3 * r → evol c t 0 = wordAt3 w011 t)
    (hg : ∀ k, k < r → evol c (3 * k) 1 = b) :
    ∀ d, d ≤ 3 * r → c (-(d : Int)) = etherConf (gateEther b) (-(d : Int)) := by
  have h0e : ∀ t, t ≤ 3 * r → evol c t 0 = evol (etherConf (gateEther b)) t 0 := by
    intro t ht
    rw [h0 t ht, etherConf_col0_011]
  have h1e : ∀ t, t < 3 * r → evol c t (-1) = evol (etherConf (gateEther b)) t (-1) := by
    intro t ht
    have mc := evol_colM1_of_011 h0 t ht
    have me := evol_colM1_of_011 (r := r) (fun s _ => etherConf_col0_011 b s) t ht
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · rw [mc.1 h, me.1 h]
      have ht3 : t = 3 * (t / 3) := by omega
      rw [ht3, hg (t / 3) (by omega), etherConf_gate_011]
    · rw [mc.2.1 h, me.2.1 h]
    · rw [mc.2.2 h, me.2.2 h]
  intro d hd
  exact evol_west_eq_of_col0_colM1 h0e h1e d 0 (by omega)

/-- **Exact finite-west constant-gate budget.** A bi-infinite evolution whose west half is white
left of `-W` (with arbitrary right half) cannot follow `011` on `0 .. 3 r` while keeping a constant
gate `b` on `0 .. r - 1` beyond `3 r ≤ M3 b W`. -/
theorem finite_west_constant_gate_exact {c : Int → Bool} {W : Nat} {b : Bool} {r : Nat}
    (hW : ∀ p : Int, p < -(W : Int) → c p = false)
    (h0 : ∀ t, t ≤ 3 * r → evol c t 0 = wordAt3 w011 t)
    (hg : ∀ k, k < r → evol c (3 * k) 1 = b) :
    3 * r ≤ M3 b W := by
  let d := W + firstBlackOffset b W
  have hd_gt : W < d := by have := (firstBlackOffset_bounds b W).1; omega
  have hlt : 3 * r < d := by
    apply Classical.byContradiction
    intro hge
    have hd_le : d ≤ 3 * r := Nat.le_of_not_lt hge
    have h1 := constant_gate_forces_west_ether h0 hg d hd_le
    have h2 : c (-(d : Int)) = false := hW (-(d : Int)) (by omega)
    have h3 : etherConf (gateEther b) (-(d : Int)) = true := etherConf_black_at_first_offset b W
    rw [h2, h3] at h1
    exact Bool.false_ne_true h1
  unfold M3
  omega

/-- **Uniform finite-west constant-gate bound (`3 r ≤ W + 4`).** -/
theorem finite_west_constant_gate_bound {c : Int → Bool} {W : Nat} {b : Bool} {r : Nat}
    (hW : ∀ p : Int, p < -(W : Int) → c p = false)
    (h0 : ∀ t, t ≤ 3 * r → evol c t 0 = wordAt3 w011 t)
    (hg : ∀ k, k < r → evol c (3 * k) 1 = b) :
    3 * r ≤ W + 4 :=
  Nat.le_trans (finite_west_constant_gate_exact hW h0 hg) (M3_le b W)

/-- **No eventually constant gate for a coupled finite-west `011` evolution.** Contrasts the
uncoupled right-half dichotomy `Rule30PeriodThreeEntry.enters_or_constant_011`. -/
theorem coupled_no_eventual_constant_gate_011 {c : Int → Bool} {W : Nat}
    (hW : ∀ p : Int, p < -(W : Int) → c p = false)
    (h0 : ∀ t, evol c t 0 = wordAt3 w011 t) :
    ¬ ∃ K b, ∀ k, K ≤ k → evol c (3 * k) 1 = b := by
  rintro ⟨K, b, hK⟩
  let c' := evol c (3 * K)
  have hW' : ∀ p : Int, p < -((W + 3 * K : Nat) : Int) → c' p = false :=
    fun p hp => evol_west_support hW (3 * K) p hp
  have h0' : ∀ t, t ≤ 3 * (W + 3 * K + 2) → evol c' t 0 = wordAt3 w011 t := by
    intro t _
    rw [evol_add, h0 (3 * K + t)]
    unfold wordAt3
    congr 1
    omega
  have hg' : ∀ k, k < W + 3 * K + 2 → evol c' (3 * k) 1 = b := by
    intro k _
    rw [evol_add, show 3 * K + 3 * k = 3 * (K + k) by omega]
    exact hK (K + k) (by omega)
  have hb := finite_west_constant_gate_bound hW' h0' hg'
  omega

/-! ### Coupled `011` trap entry at slope `1` (arbitrary right half) -/

/-- Staying outside `trap011` at a gate tick `N ≥ 306` forces the west half at tick `153` to match
the white-gate ether alignment `etherConf 11` to depth `N - 303`. -/
theorem coupled_outside_011_forces_west_ether11 {c : Int → Bool} {N : Nat}
    (clock : ∀ j, j < N → evol c j 0 = wordAt3 w011 j)
    (hN : N % 3 = 0) (hN306 : 306 ≤ N)
    (no : ¬ InTrap trap011 (rightFilm c) N) :
    ∀ d, d ≤ N - 303 → evol c 153 (-(d : Int)) = etherConf 11 (-(d : Int)) := by
  let q := (N - 306) / 3
  have hNq : N = 0 + 3 * (102 + q) := by omega
  have hd : Drive (rightFilm c) false true true 0 (102 + q) := by
    intro i hi
    refine ⟨?_, ?_, ?_⟩
    · have h := clock (3 * i) (by omega)
      rw [wordAt3_011] at h
      simpa [rightFilm, show (3 * i) % 3 = 0 by omega] using h
    · have h := clock (3 * i + 1) (by omega)
      rw [wordAt3_011] at h
      simpa [rightFilm, show (3 * i + 1) % 3 = 1 by omega] using h
    · have h := clock (3 * i + 2) (by omega)
      rw [wordAt3_011] at h
      simpa [rightFilm, show (3 * i + 2) % 3 = 2 by omega] using h
  have no' : ¬ InTrap trap011 (rightFilm c) (0 + 3 * (102 + q)) := by
    rwa [← hNq]
  have hout := outside_011 (rightFilm_isR30 c) hd no'
  let c' := evol c 153
  have h0' : ∀ t, t ≤ 3 * (q + 1) → evol c' t 0 = wordAt3 w011 t := by
    intro t ht
    rw [evol_add, clock (153 + t) (by omega)]
    unfold wordAt3
    congr 1
    omega
  have hg' : ∀ k, k < q + 1 → evol c' (3 * k) 1 = false := by
    intro k hk
    have hc := hout k (by omega)
    have hbit := cell_of_code hc (j := 0) (by decide)
    have h0bit : (142378952 : Nat).testBit 0 = false := by decide
    rw [h0bit] at hbit
    simpa [c', evol_add, rightFilm] using hbit
  intro d hd
  have hmatch := constant_gate_forces_west_ether (b := false) h0' hg' d (by omega)
  simpa [c', gateEther] using hmatch

/-- **Exact coupled `011` trap entry (arbitrary right half).** If `c` is white strictly left of
`-W` (with **no** finiteness assumption on `p ≥ 1`), and its center column follows `011` for
`N` ticks with `N % 3 = 0` and `303 + M3_11 (W + 153) < N`, then the right half is in `trap011`
at tick `N`. -/
theorem coupled_enters_011_exact {c : Int → Bool} {W N : Nat}
    (hW : ∀ p : Int, p < -(W : Int) → c p = false)
    (clock : ∀ j, j < N → evol c j 0 = wordAt3 w011 j)
    (hN : N % 3 = 0) (late : 303 + M3_11 (W + 153) < N) :
    InTrap trap011 (rightFilm c) N := by
  have hN306 : 306 ≤ N := by
    have h153 := M3_11_ge_153 W
    omega
  apply Classical.byContradiction
  intro no
  have hmatch := coupled_outside_011_forces_west_ether11 clock hN hN306 no
  let W' := W + 153
  let d := W' + firstBlackOffset false W'
  have hd_gt : W' < d := by have := (firstBlackOffset_bounds false W').1; omega
  have hd_le : d ≤ N - 303 := by
    have hM : M3_11 (W + 153) = 3 * ((d - 1) / 3) := rfl
    rw [hM] at late
    omega
  have h1 := hmatch d hd_le
  have h2 : evol c 153 (-(d : Int)) = false := evol_west_support hW 153 (-(d : Int)) (by omega)
  have h3 : etherConf 11 (-(d : Int)) = true := etherConf_black_at_first_offset false W'
  rw [h2, h3] at h1
  exact Bool.false_ne_true h1

/-- **Coupled `011` trap entry at slope `1` (`W + 461`, arbitrary right half).** Breaks through
the uncoupled right-half `5/2` slope barrier (`Rule30PeriodThreeEntry.slope_011`). -/
theorem coupled_enters_011 {c : Int → Bool} {W N : Nat}
    (hW : ∀ p : Int, p < -(W : Int) → c p = false)
    (clock : ∀ j, j < N → evol c j 0 = wordAt3 w011 j)
    (hN : N % 3 = 0) (late : W + 461 ≤ N) :
    InTrap trap011 (rightFilm c) N :=
  coupled_enters_011_exact hW clock hN (by
    have hle := M3_le false (W + 153)
    unfold M3_11
    omega)

/-! ### Single-cell Rule 30 improvements (`T + 461` and `2 T + 461`) -/

/-- **Exact single-cell `011` trap entry** using the western front budget `M3_11 (T + 153)`. -/
theorem centre_011_coupled_exact {T N : Nat}
    (clock : ∀ j, j < N → cell (T + j) 0 = wordAt3 w011 j)
    (hN : N % 3 = 0) (late : 303 + M3_11 (T + 153) < N) :
    InTrap trap011 trueRight (T + N) := by
  let c : Int → Bool := fun p => cell T p
  have hW : ∀ p : Int, p < -(T : Int) → c p = false := fun p hp => cell_eq_false_of_lt T p hp
  have hclk : ∀ j, j < N → evol c j 0 = wordAt3 w011 j := by
    intro j hj
    rw [evol_cell]
    exact clock j hj
  have hIn := coupled_enters_011_exact hW hclk hN late
  refine trap_congr (fun p => ?_) hIn
  show cell (T + N) ((p + 1 : Nat) : Int) = evol c N ((p + 1 : Nat) : Int)
  exact (evol_cell T N ((p + 1 : Nat) : Int)).symm

/-- **Single-cell `011` trap entry at `T + 461`.** Improves `Rule30PeriodThreeEntry.centre_011`
from `3 T + 820` to `T + 461`. -/
theorem centre_011_coupled {T N : Nat}
    (clock : ∀ j, j < N → cell (T + j) 0 = wordAt3 w011 j)
    (hN : N % 3 = 0) (late : T + 461 ≤ N) :
    InTrap trap011 trueRight (T + N) :=
  centre_011_coupled_exact clock hN (by
    have hle := M3_le false (T + 153)
    unfold M3_11
    omega)

/-- Beside an eventual `011`, the single-cell gate avoids `words011` from any gate tick in the trap. -/
theorem centre_free_011_of_trap {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t - T))
    {t : Nat} (le : T ≤ t) (ht : (t - T) % 3 = 0) (inTrap : InTrap trap011 trueRight t)
    {v : List Bool} (hv : v ∈ words011) :
    ¬ ∀ i, i < v.length → cell (t + 3 * i) 1 = v.getD i false := by
  intro sp
  have clock : ∀ n j, j < n → cell (T + j) 0 = wordAt3 w011 j := fun _ j _ => by
    rw [h (T + j) (by omega)]
    congr 1
    omega
  have inTrue : InTrap trap011 trueRight (T + (t - T)) := by
    rw [Nat.add_sub_of_le le]; exact inTrap
  have inHalf : InTrap trap011 (half w011 (fun p => trueRight T p) 0) (t - T) := by
    refine trap_congr (fun p => ?_) inTrue
    exact (agree trueRight_isR30 (c := fun s => wordAt3 w011 (s + 0)) (clock (t - T))
      (t - T) (Nat.le_refl _) p).symm
  refine avoids_011 (φ := 0) (by omega) inHalf hv 0 (fun i hi => ?_)
  have e := agree trueRight_isR30 (c := fun s => wordAt3 w011 (s + 0))
    (T := T) (N := t - T + 3 * i) (clock _) (t - T + 3 * i) (Nat.le_refl _) 0
  rw [← sp i hi]
  show half w011 (fun p => trueRight T p) 0 (t - T + 3 * (0 + i)) 1 = cell (t + 3 * i) 1
  rw [show t - T + 3 * (0 + i) = t - T + 3 * i by omega]
  refine e.symm.trans ?_
  show cell (T + (t - T + 3 * i)) ((0 + 1 : Nat) : Int) = cell (t + 3 * i) 1
  rw [show T + (t - T + 3 * i) = t + 3 * i by omega]
  rfl

/-- **Forbidden gate words of the single cell beside an eventual `011` from `2 T + 461`.**
Improves `Rule30PeriodThreeEntry.centre_free_011` from `4 T + 822` to `2 T + 461`. -/
theorem centre_free_011_coupled {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t - T))
    {t : Nat} (late : 2 * T + 461 ≤ t) (ht : (t - T) % 3 = 0)
    {v : List Bool} (hv : v ∈ words011) :
    ¬ ∀ i, i < v.length → cell (t + 3 * i) 1 = v.getD i false := by
  refine centre_free_011_of_trap h (by omega) ht ?_ hv
  have inTrue := centre_011_coupled (T := T) (N := t - T) (fun j _ => by
    rw [h (T + j) (by omega), Nat.add_sub_cancel_left]) ht (by omega)
  rw [Nat.add_sub_of_le (by omega)] at inTrue
  exact inTrue

/-- **Trap gap law of the single cell beside an eventual `011` from `2 T + 461`.**
After a white gate reading at `t + 3 i` with `6 ≤ i`, the next white gate reading occurs `3` or
`6 .. 17` gate steps later. -/
theorem centre_gaps_011_coupled {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t - T))
    {t : Nat} (late : 2 * T + 461 ≤ t) (ht : (t - T) % 3 = 0)
    {i : Nat} (hi : 6 ≤ i) (white : cell (t + 3 * i) 1 = false) :
    ∃ g, (g = 3 ∨ (6 ≤ g ∧ g ≤ 17)) ∧
      (∀ k, 0 < k → k < g → cell (t + 3 * (i + k)) 1 = true) ∧
      cell (t + 3 * (i + g)) 1 = false := by
  have clock : ∀ n j, j < n → cell (T + j) 0 = wordAt3 w011 j := fun _ j _ => by
    rw [h (T + j) (by omega)]
    congr 1
    omega
  have inTrue : InTrap trap011 trueRight (T + (t - T)) :=
    centre_011_coupled (clock (t - T)) ht (by omega)
  have inHalf : InTrap trap011 (half w011 (fun p => trueRight T p) 0) (t - T) := by
    refine trap_congr (fun p => ?_) inTrue
    exact (agree trueRight_isR30 (c := fun s => wordAt3 w011 (s + 0)) (clock (t - T))
      (t - T) (Nat.le_refl _) p).symm
  have hgate : ∀ m, gate (half w011 (fun p => trueRight T p) 0) (t - T) m = cell (t + 3 * m) 1 := by
    intro m
    have e := agree trueRight_isR30 (c := fun s => wordAt3 w011 (s + 0))
      (T := T) (N := t - T + 3 * m) (clock _) (t - T + 3 * m) (Nat.le_refl _) 0
    show half w011 (fun p => trueRight T p) 0 (t - T + 3 * m) 1 = cell (t + 3 * m) 1
    refine e.symm.trans ?_
    show cell (T + (t - T + 3 * m)) ((0 + 1 : Nat) : Int) = cell (t + 3 * m) 1
    rw [show T + (t - T + 3 * m) = t + 3 * m by omega]
    rfl
  have white' : gate (half w011 (fun p => trueRight T p) 0) (t - T) i = false := by
    rw [hgate i]; exact white
  obtain ⟨g, hg, hnext, hblack⟩ := gaps_011 (φ := 0) (by omega) inHalf i hi white'
  refine ⟨g, hg, fun k hk1 hk2 => ?_, ?_⟩
  · rw [← hgate (i + k)]; exact hblack k hk1 hk2
  · rw [← hgate (i + g)]; exact hnext

end Rule30PeriodThreeCoupledEntry
end Ruliology.CellularAutomata
