module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30ZeroBoundarySmall
public import Ruliology.CellularAutomata.Rule30PeriodTwo
public import Ruliology.CellularAutomata.Rule30PeriodTwoCoupled
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
public import Ruliology.CellularAutomata.Rule30GateTrap
public import Ruliology.CellularAutomata.Rule30SidewaysLocks
public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30EtherLockTower
public import Ruliology.CellularAutomata.Rule30PeriodFourLockTower
public import Ruliology.CellularAutomata.Rule30PeriodFourSecondary
public import Ruliology.CellularAutomata.Rule30XorBoundaryBasinCollapse
public import Ruliology.CellularAutomata.Rule30PeriodFourEtherCoreAndRelays

/-!
# Singleton Eastern-Half Driving Bridges, Unbounded-Depth Lock-Tower Avoidance, and Lock-Capture Reductions

1. Exact Singleton Eastern-Half Driving and Window Identities (`∀ T, ∀ t, ∀ p`):
   - `eastRow`, `cell_right_edge`, `eastRow_finSupp`, `eastRow_outer_edge`: extracts the exact
     eastern half `p ↦ cell T p` (`p ≥ 1`, zero at `0`) of the singleton evolution at tick `T`,
     supported on `1 .. T` with active outer cell `eastRow T T = true` for `T ≥ 1`.
   - `cell_eq_drv_eastRow`, `cell_eq_drv_of_center_tail`, `singleton_rowOf_eq_drv`,
     `singleton_winW_eq`, `singleton_winDrv_eq`: identifies `cell (T + t) p` (`p ≥ 0`) and its
     width-`W` windows with `Rule30Ether.drv` started from `eastRow T`.

2. Unbounded-Depth (`∀ d ∈ ℕ`) Singleton Avoidance of the Period-2 Lock Tower and Trap-or-Lock Reductions:
   - `singleton_altCol_finSupp_Psi`, `singleton_period_two_excluded_le_16`,
     `singleton_never_has_periodic_white_gate`, `singleton_never_enters_sideways_lock`: under
     `∀ u, center (T + u) = altCol u`, `Psi (eastRow T)` equals `zrow (leftRow T) 0` and has
     support `≤ T`, ruling out `T ≤ 16`, excluding eventual periodicity of
     `u (eastRow T)`, and excluding every periodic sideways lock certified by `lockCheck`.
   - `singleton_never_enters_period_two_tower_all_d`, `singleton_period_two_never_enters_tower_all_d`:
     at no tick and no rung `d ∈ ℕ` (`W_d = 19 + 7 * d`) can the singleton eastern half enter
     `Rule30EtherLockTower.InEtherWallLock`.
   - `singleton_period_two_never_hits_gate_trap`, `period_two_excluded_of_singleton_periodic_gate`,
     `period_two_excluded_of_singleton_trap_or_lock`: under `Q01Gap`, `eastRow T` never enters
     `Rule30GateTrap.trap` at any odd tick, reducing Period-2 center exclusion to capture of the
     single physical row `eastRow T` into either `Rule30GateTrap.trap` or periodic `u`.

3. Unbounded-Depth (`∀ d ∈ ℕ, ∀ j₀, ∀ s`) Singleton Avoidance of the Period-4 Lock Tower and Secondary Wall Locks:
   - `singleton_never_enters_period_four_tower_all_d`,
     `singleton_least_period_four_never_enters_tower_all_d`: under any Period-4 center word `w`
     (and lifted across all transients to any Least-Period-4 `center`), at no tick `t₀ ≥ 0`, no
     ether alignment `(j₀, s)`, and no tower depth `d ∈ ℕ` can `eastRow T` enter
     `Rule30PeriodFourLockTower.InEtherWallAt`.
   - `singleton_never_enters_period_four_secondary`,
     `singleton_period_four_phase_locks_excluded`, `least_period_four_excluded_of_singleton_col12_lock`:
     rules out `Rule30PeriodFourSecondary.Captured` and all-time eastern column periodicity at every
     column `q ≥ 1` (including column `4` for seed `73` on `w0001`), establishes individual
     `1`-in-`4` phase non-periodicity on columns `1, 2, 3` (`w0001`), `1, 2` (`w0011`), and `1`
     (`w0111`), and reduces Least-Period-4 exclusion to lock capture of `eastRow T` alone.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SingletonTowerAvoidance

open Rule30Jen (cell rule EventuallyPeriodic jen)
open Rule30Prize (center)
open Rule30Diagonals (cell_eq_false_of_gt)
open Rule30BlackRuns (cell_right_edge)
open Rule30ZeroBoundary (FinSupp InX zrow zrow_zero_of_pos leftRow leftRow_fin left_half_is_zbl)
open Rule30ZeroBoundarySmall (q01_width_le_16)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u Psi Psi_unique drv_congr not_finSupp_Psi_of_eventuallyPeriodic)
open Rule30GateTrap (Q01Gap not_finSupp_Psi_of_Q01Gap)
open Rule30SidewaysLocks (winW cls lockCheck not_finSupp_Psi_of_lock)
open Rule30Ether (rowOf drv wordAt wordAt_period cell_eq_drv aligned w0001 w0011 w0111)
open Rule30PeriodFourSkeleton (periodic4_normalize)
open Rule30EtherLockTower (InEtherWallLock)
open Rule30PeriodFourLockTower (widthAt winDrv InEtherWallAt col1_white_locked_at)
open Rule30PeriodFourSecondary (dial Captured)
open Rule30XorBoundaryBasinCollapse (eastern_col2_relay_and_gate_0011 eastern_col2_col3_relay_0001)
open Rule30PeriodFourEtherCoreAndRelays (eastern_col1_relay_and_no11_0111
  center_period_four_white_phase_col1_aperiodic two_sided_eastern_lock_incompatibility)


/-! ### Section 1: Exact Singleton Eastern-Half Driving and Window Identities -/

/-- Eastern half of the singleton Rule 30 configuration at tick `T`, zeroed at index `0`. -/
def eastRow (T : Nat) (p : Nat) : Bool :=
  if p = 0 then false else cell T (p : Int)

/-- `eastRow T` has finite support bounded by `T` (`∀ p > T, eastRow T p = false`). -/
theorem eastRow_finSupp (T : Nat) :
    FinSupp (eastRow T) ∧ ∀ p : Nat, T < p → eastRow T p = false := by
  have hbound : ∀ p : Nat, T < p → eastRow T p = false := by
    intro p hp
    unfold eastRow
    rw [ite_eq_right (by omega)]
    exact cell_eq_false_of_gt T (p : Int) (by omega)
  exact ⟨⟨T, hbound⟩, hbound⟩

/-- For every `T ≥ 1`, the outer boundary cell `p = T` of `eastRow T` is black (`true`). -/
theorem eastRow_outer_edge (T : Nat) (hT : 1 ≤ T) : eastRow T T = true := by
  unfold eastRow
  rw [ite_eq_right (by omega)]
  exact cell_right_edge T

/-- Exact driving identity expressing `cell (T + t) p` via `drv` on `eastRow T`. -/
theorem cell_eq_drv_eastRow (T t p : Nat) :
    cell (T + t) (p : Int) = drv (fun u => center (T + u)) (eastRow T) t p := by
  have h1 : cell (T + t) (p : Int) =
      drv (fun u => cell (T + u) 0) (fun q => cell T (q : Int)) t p :=
    cell_eq_drv T t p
  have h2 : drv (fun u => cell (T + u) 0) (fun q => cell T (q : Int)) t p =
      drv (fun u => center (T + u)) (eastRow T) t p :=
    drv_congr (fun q hq => by unfold eastRow; rw [ite_eq_right (by omega)]) t p
  exact h1.trans h2

/-- Specialization of `cell_eq_drv_eastRow` when the center tail from `T` matches a driver `c`. -/
theorem cell_eq_drv_of_center_tail {T : Nat} {c : Nat → Bool}
    (hc : ∀ u : Nat, center (T + u) = c u) (t p : Nat) :
    cell (T + t) (p : Int) = drv c (eastRow T) t p := by
  rw [cell_eq_drv_eastRow T t p, show (fun u => center (T + u)) = c from funext hc]

/-- Window congruence identifying singleton eastern strips with `drv c (eastRow T)` strips. -/
theorem singleton_rowOf_eq_drv {T : Nat} {c : Nat → Bool}
    (hc : ∀ u : Nat, center (T + u) = c u) (t k W : Nat) :
    rowOf (fun u p => cell (T + u) (p : Int)) t k W = rowOf (drv c (eastRow T)) t k W := by
  unfold rowOf
  exact Rule30SidewaysLocks.seg_congr W (fun i _ => cell_eq_drv_of_center_tail hc t (k + i + 1))

/-- Under `∀ u, center (T + u) = altCol u`, width-`W` singleton eastern windows equal `winW`. -/
theorem singleton_winW_eq {T : Nat} (hc : ∀ u : Nat, center (T + u) = altCol u) (W t : Nat) :
    rowOf (fun u p => cell (T + u) (p : Int)) t 0 W = winW W (eastRow T) t :=
  singleton_rowOf_eq_drv hc t 0 W

/-- Under `∀ u, center (T + u) = wordAt w u`, width-`W` singleton eastern windows equal `winDrv`. -/
theorem singleton_winDrv_eq {T : Nat} {w : List Bool}
    (hc : ∀ u : Nat, center (T + u) = wordAt w u) (W t : Nat) :
    rowOf (fun u p => cell (T + u) (p : Int)) t 0 W = winDrv w W (eastRow T) t :=
  singleton_rowOf_eq_drv hc t 0 W


/-! ### Section 2: Unbounded-Depth Singleton Avoidance of the Period-2 Lock Tower and Trap-or-Lock Reductions -/

private theorem altCol_pair_from {T : Nat} (hc : ∀ u : Nat, center (T + u) = altCol u) :
    ∀ j : Nat, cell (T + 2 * j) 0 = true ∧ cell (T + 2 * j + 1) 0 = false := by
  intro j
  refine ⟨?_, ?_⟩
  · have e := hc (2 * j)
    unfold center altCol at e
    simpa [show (2 * j) % 2 = 0 by omega] using e
  · have e := hc (2 * j + 1)
    unfold center altCol at e
    rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega] at e
    simpa [show (2 * j + 1) % 2 = 1 by omega] using e

/-- Under `∀ u, center (T + u) = altCol u`, `leftRow T` lies in `InX`, `zrow (leftRow T) 0`
coincides identically with `Psi (eastRow T)`, and `Psi (eastRow T)` has finite support `≤ T`. -/
theorem singleton_altCol_finSupp_Psi {T : Nat} (hc : ∀ u : Nat, center (T + u) = altCol u) :
    InX (leftRow T) ∧
    zrow (leftRow T) 0 = Psi (eastRow T) ∧
    FinSupp (Psi (eastRow T)) := by
  have hpair := altCol_pair_from hc
  have hw : ∀ t : Nat, T ≤ t → (center t && center (t + 1)) = false := by
    intro t ht
    obtain ⟨j, rfl | rfl⟩ : ∃ j, t = T + 2 * j ∨ t = T + 2 * j + 1 := ⟨(t - T) / 2, by omega⟩
    · show (cell (T + 2 * j) 0 && cell (T + 2 * j + 1) 0) = false
      rw [(hpair j).2, Bool.and_false]
    · show (cell (T + 2 * j + 1) 0 && cell (T + 2 * j + 1 + 1) 0) = false
      rw [(hpair j).2, Bool.false_and]
  have hz := left_half_is_zbl hw
  have hX : InX (leftRow T) := fun s => by
    rw [hz (2 * s) 1 (Nat.le_refl 1)]
    exact Rule30PeriodTwo.m1_even hpair s
  have hC : ∀ s : Nat, zrow (leftRow T) (2 * s + 1) 1 = !drv altCol (eastRow T) (2 * s + 1) 1 := by
    intro s
    rw [hz (2 * s + 1) 1 (Nat.le_refl 1), ← cell_eq_drv_of_center_tail hc (2 * s + 1) 1]
    show cell (T + (2 * s + 1)) (-1) = !cell (T + (2 * s + 1)) 1
    rw [show T + (2 * s + 1) = T + 2 * s + 1 by omega, Rule30PeriodTwo.p1_odd hpair s]
    cases cell (T + 2 * s + 1) (-1) <;> rfl
  have hpsi : zrow (leftRow T) 0 = Psi (eastRow T) := Psi_unique hX hC
  have hfin : FinSupp (Psi (eastRow T)) := by
    refine ⟨T, fun k hk => ?_⟩
    rw [← hpsi, zrow_zero_of_pos _ (by omega)]
    exact leftRow_fin T k hk
  exact ⟨hX, hpsi, hfin⟩

/-- Exclusion of `∀ u, center (T + u) = altCol u` for every onset `T ≤ 16`. -/
theorem singleton_period_two_excluded_le_16 {T : Nat} (hT : T ≤ 16) :
    ¬ ∀ u : Nat, center (T + u) = altCol u := by
  intro hc
  have hX := (singleton_altCol_finSupp_Psi hc).1
  obtain ⟨j, _, hz⟩ := q01_width_le_16 (leftRow T) (fun k hk => leftRow_fin T k (by omega))
  have hb := hX j
  rw [hz] at hb
  cases hb

/-- Under `∀ u, center (T + u) = altCol u`, the white-step eastern column-`1` stream `u (eastRow T)`
(equivalently `s ↦ cell (T + 2 * s + 1) 1`) is never eventually periodic. -/
theorem singleton_never_has_periodic_white_gate {T : Nat}
    (hc : ∀ u : Nat, center (T + u) = altCol u) :
    ¬ EventuallyPeriodic (u (eastRow T)) ∧
    ¬ EventuallyPeriodic (fun s => cell (T + 2 * s + 1) 1) := by
  have hfin := (singleton_altCol_finSupp_Psi hc).2.2
  have hnu : ¬ EventuallyPeriodic (u (eastRow T)) :=
    fun hep => not_finSupp_Psi_of_eventuallyPeriodic (eastRow T) hep hfin
  refine ⟨hnu, fun hep_cell => hnu ?_⟩
  have heq : (fun s => cell (T + 2 * s + 1) 1) = u (eastRow T) := by
    funext s
    unfold u
    rw [show T + 2 * s + 1 = T + (2 * s + 1) by omega]
    exact cell_eq_drv_of_center_tail hc (2 * s + 1) 1
  rwa [← heq]

/-- Under `∀ u, center (T + u) = altCol u`, `eastRow T` never enters any periodic sideways lock
certified by `Rule30SidewaysLocks.lockCheck`. -/
theorem singleton_never_enters_sideways_lock {T V p : Nat} {word : List Bool}
    {codes : List (List Nat)} (hc : ∀ u : Nat, center (T + u) = altCol u)
    (hlock : lockCheck (V + 1) p word codes = true) (hp : 0 < p)
    (s0 k : Nat) (hk : k < p) :
    winW (V + 1) (eastRow T) (2 * s0 + 1) ∉ cls (V + 1) codes k := by
  intro hmem
  exact not_finSupp_Psi_of_lock hlock hp (eastRow T) hk hmem
    (singleton_altCol_finSupp_Psi hc).2.2

/-- If `center (T + u) = altCol u` for all `u ∈ ℕ`, then at no odd tick `2 * s + 1` and no tower depth
`d ∈ ℕ` (`width d = 19 + 7 * d`) does the singleton eastern half enter `InEtherWallLock d k`. -/
theorem singleton_never_enters_period_two_tower_all_d {T : Nat}
    (hc : ∀ u : Nat, center (T + u) = altCol u) (d k s : Nat) :
    ¬ InEtherWallLock d k (winW (Rule30EtherLockTower.width d) (eastRow T) (2 * s + 1)) ∧
    ¬ InEtherWallLock d k
        (rowOf (fun u p => cell (T + u) (p : Int)) (2 * s + 1) 0 (Rule30EtherLockTower.width d)) := by
  have hnot : ¬ InEtherWallLock d k (winW (Rule30EtherLockTower.width d) (eastRow T) (2 * s + 1)) := by
    intro hmem
    exact (Rule30EtherLockTower.family d k s (eastRow T) hmem).2.2.1
      (singleton_altCol_finSupp_Psi hc).2.2
  refine ⟨hnot, ?_⟩
  rw [singleton_winW_eq hc]
  exact hnot

/-- Normalized lift of `singleton_never_enters_period_two_tower_all_d` to any unnormalized
eventual Period-2 center hypothesis `∀ t ≥ T₀, center (t + 2) = center t`. -/
theorem singleton_period_two_never_enters_tower_all_d {T₀ : Nat}
    (hper2 : ∀ t : Nat, T₀ ≤ t → center (t + 2) = center t) :
    ∃ T : Nat, (∀ u : Nat, center (T + u) = altCol u) ∧
      ∀ d k s : Nat,
        ¬ InEtherWallLock d k (winW (Rule30EtherLockTower.width d) (eastRow T) (2 * s + 1)) := by
  obtain ⟨T, hT⟩ := Rule30PeriodTwo.normalize hper2
  have hc : ∀ u : Nat, center (T + u) = altCol u := by
    intro u
    unfold center altCol
    obtain ⟨j, rfl | rfl⟩ : ∃ j, u = 2 * j ∨ u = 2 * j + 1 := ⟨u / 2, by omega⟩
    · simp [(hT j).1]
    · rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega]
      simp [(hT j).2, show (2 * j + 1) % 2 = 1 by omega]
  exact ⟨T, hc, fun d k s => (singleton_never_enters_period_two_tower_all_d hc d k s).1⟩

/-- Assuming `Q01Gap`, under `∀ u, center (T + u) = altCol u`, at no odd tick `t₀` does the
singleton eastern half enter `Rule30GateTrap.trap`. -/
theorem singleton_period_two_never_hits_gate_trap (hQ : Q01Gap) {T : Nat}
    (hc : ∀ u : Nat, center (T + u) = altCol u) (t0 : Nat) (hodd : t0 % 2 = 1) :
    Rule30GateTrap.win (eastRow T) t0 ∉ Rule30GateTrap.trap ∧
    rowOf (fun u p => cell (T + u) (p : Int)) t0 0 16 ∉ Rule30GateTrap.trap := by
  have hnot : Rule30GateTrap.win (eastRow T) t0 ∉ Rule30GateTrap.trap := by
    intro htrap
    exact not_finSupp_Psi_of_Q01Gap hQ (eastRow T) hodd htrap
      (singleton_altCol_finSupp_Psi hc).2.2
  refine ⟨hnot, ?_⟩
  have heq : rowOf (fun u p => cell (T + u) (p : Int)) t0 0 16 = Rule30GateTrap.win (eastRow T) t0 :=
    singleton_rowOf_eq_drv hc t0 0 16
  rw [heq]
  exact hnot

/-- If for every normalized Period-2 onset `T > 16`, `u (eastRow T)` is eventually periodic (for
instance by entering some rung of `Rule30EtherLockTower` or some sideways lock), then `center` is
never eventually `2`-periodic. -/
theorem period_two_excluded_of_singleton_periodic_gate
    (hper_gate : ∀ T : Nat, 16 < T → (∀ u : Nat, center (T + u) = altCol u) →
      EventuallyPeriodic (u (eastRow T))) :
    ¬ ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t → center (t + 2) = center t := by
  rintro ⟨T₀, hT₀⟩
  obtain ⟨T, hc, _⟩ := singleton_period_two_never_enters_tower_all_d hT₀
  by_cases hle : T ≤ 16
  · exact singleton_period_two_excluded_le_16 hle hc
  · exact (singleton_never_has_periodic_white_gate hc).1 (hper_gate T (by omega) hc)

/-- Under `Q01Gap`, Period-2 center exclusion reduces solely to showing that the single physical
eastern slice `eastRow T` (`T > 16`) cannot simultaneously avoid `Rule30GateTrap.trap` at all odd
ticks and avoid eventual periodicity of `u (eastRow T)`. -/
theorem period_two_excluded_of_singleton_trap_or_lock (hQ : Q01Gap)
    (hcapt : ∀ T : Nat, 16 < T → (∀ u : Nat, center (T + u) = altCol u) →
      (∃ t0 : Nat, t0 % 2 = 1 ∧ Rule30GateTrap.win (eastRow T) t0 ∈ Rule30GateTrap.trap) ∨
      EventuallyPeriodic (u (eastRow T))) :
    ¬ ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t → center (t + 2) = center t := by
  rintro ⟨T₀, hT₀⟩
  obtain ⟨T, hc, _⟩ := singleton_period_two_never_enters_tower_all_d hT₀
  by_cases hle : T ≤ 16
  · exact singleton_period_two_excluded_le_16 hle hc
  · rcases hcapt T (by omega) hc with ⟨t0, hodd, htrap⟩ | hep
    · exact (singleton_period_two_never_hits_gate_trap hQ hc t0 hodd).1 htrap
    · exact (singleton_never_has_periodic_white_gate hc).1 hep


/-! ### Section 3: Unbounded-Depth Singleton Avoidance of the Period-4 Lock Tower and Secondary Wall Locks -/

private theorem center_period_four_of_wordAt {T : Nat} {w : List Bool}
    (hc : ∀ u : Nat, center (T + u) = wordAt w u) :
    ∀ t : Nat, T ≤ t → center (t + 4) = center t := by
  intro t ht
  have e1 := hc ((t - T) + 4)
  have e2 := hc (t - T)
  rw [show T + ((t - T) + 4) = t + 4 by omega] at e1
  rw [show T + (t - T) = t by omega] at e2
  rw [e1, e2, show (t - T) + 4 = (t - T) + 4 * 1 by omega, wordAt_period]

/-- Under `∀ u, center (T + u) = wordAt w u`, `eastRow T` never satisfies white-time column-`1`
periodicity of period `4 * Q` (`Q ≥ 1`). -/
theorem singleton_never_locks_white_col1_period_four {T : Nat} {w : List Bool}
    (hc : ∀ u : Nat, center (T + u) = wordAt w u) :
    ¬ ∃ N Q : Nat, 0 < Q ∧ ∀ t : Nat, N ≤ t → wordAt w t = false →
        drv (wordAt w) (eastRow T) (t + 4 * Q) 1 = drv (wordAt w) (eastRow T) t 1 := by
  rintro ⟨N, Q, hQ, hlock⟩
  have hper4 := center_period_four_of_wordAt hc
  obtain ⟨φ, _, hwhite, hnot_ep⟩ := center_period_four_white_phase_col1_aperiodic T hper4
  refine hnot_ep ⟨N, Q, hQ, fun m hm => ?_⟩
  dsimp only
  have hwm : wordAt w (4 * m + φ) = false := by
    have hw0 := hwhite m
    rwa [show T + 4 * m + φ = T + (4 * m + φ) by omega, hc (4 * m + φ)] at hw0
  have he1 := cell_eq_drv_of_center_tail hc (4 * (m + Q) + φ) 1
  have he2 := cell_eq_drv_of_center_tail hc (4 * m + φ) 1
  show cell (T + 4 * (m + Q) + φ) ((1 : Nat) : Int) = cell (T + 4 * m + φ) ((1 : Nat) : Int)
  rw [show T + (4 * (m + Q) + φ) = T + 4 * (m + Q) + φ by omega] at he1
  rw [show T + (4 * m + φ) = T + 4 * m + φ by omega] at he2
  rw [he1, he2, show 4 * (m + Q) + φ = (4 * m + φ) + 4 * Q by omega]
  exact hlock (4 * m + φ) (by omega) hwm

/-- Under `∀ u, center (T + u) = wordAt w u`, no eastern column `q ≥ 1` of `drv (wordAt w) (eastRow T)`
is ever eventually periodic. -/
theorem singleton_never_locks_any_eastern_col_period_four {T : Nat} {w : List Bool}
    (hc : ∀ u : Nat, center (T + u) = wordAt w u) (q : Nat) (hq : 1 ≤ q) :
    ¬ EventuallyPeriodic (fun t => drv (wordAt w) (eastRow T) t q) := by
  rintro ⟨N, P, hP, hper⟩
  have hper4 := center_period_four_of_wordAt hc
  refine ((two_sided_eastern_lock_incompatibility T).2 hper4).1 q hq ⟨T + N, P, hP, fun t ht => ?_⟩
  dsimp only
  have e1 := cell_eq_drv_of_center_tail hc ((t - T) + P) q
  have e2 := cell_eq_drv_of_center_tail hc (t - T) q
  rw [show T + ((t - T) + P) = t + P by omega] at e1
  rw [show T + (t - T) = t by omega] at e2
  rw [e1, e2]
  exact hper (t - T) (by omega)

/-- For any Period-4 word `w` aligned with `(j₀, s)`, if `center (T + u) = wordAt w u` for all `u ∈ ℕ`,
then at no tick `t₀ ≥ 0` and no tower depth `d ∈ ℕ` (`widthAt j₀ d = baseOffset j₀ + 13 + 7 * d`)
does the singleton eastern half enter `InEtherWallAt j₀ s d (t₀ % 4)`. -/
theorem singleton_never_enters_period_four_tower_all_d {T : Nat} {w : List Bool} {j0 s : Nat}
    (hal : aligned w j0 s = true) (hc : ∀ u : Nat, center (T + u) = wordAt w u) (d t0 : Nat) :
    ¬ InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) (eastRow T) t0) ∧
    ¬ InEtherWallAt j0 s d (t0 % 4)
        (rowOf (fun u p => cell (T + u) (p : Int)) t0 0 (widthAt j0 d)) := by
  have hnot : ¬ InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) (eastRow T) t0) := by
    intro h0
    have hlock := (col1_white_locked_at hal d t0 (eastRow T) h0).2 1 (by decide)
    exact singleton_never_locks_white_col1_period_four hc ⟨t0, 1, by decide, hlock⟩
  refine ⟨hnot, ?_⟩
  rw [singleton_winDrv_eq hc]
  exact hnot

/-- Whenever `center` has least period `4` from `T₀` (`∀ t ≥ T₀, center (t + 4) = center t` and
`¬ ∀ t ≥ T₀, center (t + 2) = center t`), there exist `w ∈ [w0001, w0011, w0111]` and
`T ∈ [T₀, T₀ + 3]` with `∀ u, center (T + u) = wordAt w u` such that `eastRow T` avoids every
aligned rung `(j₀, s, d)` of `Rule30PeriodFourLockTower` at every tick `t₀ ∈ ℕ`. -/
theorem singleton_least_period_four_never_enters_tower_all_d {T₀ : Nat}
    (hper4 : ∀ t : Nat, T₀ ≤ t → center (t + 4) = center t)
    (hnot2 : ¬ ∀ t : Nat, T₀ ≤ t → center (t + 2) = center t) :
    ∃ w : List Bool, ∃ T : Nat,
      w ∈ [w0001, w0011, w0111] ∧ T₀ ≤ T ∧ T ≤ T₀ + 3 ∧
      (∀ u : Nat, center (T + u) = wordAt w u) ∧
      ∀ j0 s d t0 : Nat, aligned w j0 s = true →
        ¬ InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) (eastRow T) t0) := by
  rcases periodic4_normalize (c := center) hper4 with hper2 | ⟨w, T, hw, hlo, hhi, htail⟩
  · exact False.elim (hnot2 hper2)
  · have hc : ∀ u : Nat, center (T + u) = wordAt w u := by
      intro u
      have e := htail (T + u) (by omega)
      rwa [show T + u - T = u by omega] at e
    have hw_mem : w ∈ [w0001, w0011, w0111] := by
      rcases hw with rfl | rfl | rfl <;> simp
    exact ⟨w, T, hw_mem, hlo, hhi, hc, fun j0 s d t0 hal =>
      (singleton_never_enters_period_four_tower_all_d hal hc d t0).1⟩

private theorem dial_eventuallyPeriodic (r : Nat) :
    EventuallyPeriodic (fun n => dial (r + n)) := by
  refine ⟨0, 8, by decide, fun n _ => ?_⟩
  dsimp only
  unfold dial
  have hmod : (r + (n + 8)) % 8 = (r + n) % 8 := by omega
  rw [hmod]

/-- Under `∀ u, center (T + u) = wordAt w u`, at no column `q ≥ 1` (including `q = 1, 2, 3, 4` and
`q = depthAt j 0 + 1`) can `drv (wordAt w) (eastRow T)` lock to the secondary Period-8 `dial`
clock, nor can `eastRow T` enter `Rule30PeriodFourSecondary.Captured w j s t₀ r`. -/
theorem singleton_never_enters_period_four_secondary {T : Nat} {w : List Bool}
    (hc : ∀ u : Nat, center (T + u) = wordAt w u) :
    (∀ q t0 r : Nat, 1 ≤ q →
      ¬ ∀ n : Nat, drv (wordAt w) (eastRow T) (t0 + n) q = dial (r + n)) ∧
    (∀ j s t0 r : Nat, ¬ Captured w j s t0 r (eastRow T)) := by
  have hno_dial : ∀ q t0 r : Nat, 1 ≤ q →
      ¬ ∀ n : Nat, drv (wordAt w) (eastRow T) (t0 + n) q = dial (r + n) := by
    intro q t0 r hq hdial
    obtain ⟨N0, P, hP, hper⟩ := dial_eventuallyPeriodic r
    refine singleton_never_locks_any_eastern_col_period_four hc q hq ⟨t0 + N0, P, hP, fun t ht => ?_⟩
    dsimp only
    have e1 := hdial ((t - t0) + P)
    have e2 := hdial (t - t0)
    rw [show t0 + ((t - t0) + P) = t + P by omega] at e1
    rw [show t0 + (t - t0) = t by omega] at e2
    rw [e1, e2]
    exact hper (t - t0) (by omega)
  refine ⟨hno_dial, fun j s t0 r hcap => ?_⟩
  exact hno_dial (Rule30PeriodFourLockTower.depthAt j 0 + 1) t0 r (by omega) hcap.2

/-- Even for single-phase (`4`-tick sub-sampled) locks on `drv (wordAt w) (eastRow T)`:
- under `w0001`, phase `1` of column `1`, phase `0` of column `2`, and phase `3` of column `3` are
  each individually non-eventually-periodic;
- under `w0011`, phase `0` of column `1` and phase `3` of column `2` are each individually
  non-eventually-periodic;
- under `w0111`, phase `0` of column `1` is non-eventually-periodic. -/
theorem singleton_period_four_phase_locks_excluded (T : Nat) :
    ((∀ u : Nat, center (T + u) = wordAt w0001 u) →
      ¬ EventuallyPeriodic (fun m => drv (wordAt w0001) (eastRow T) (4 * m + 1) 1) ∧
      ¬ EventuallyPeriodic (fun m => drv (wordAt w0001) (eastRow T) (4 * m) 2) ∧
      ¬ EventuallyPeriodic (fun m => drv (wordAt w0001) (eastRow T) (4 * m + 3) 3)) ∧
    ((∀ u : Nat, center (T + u) = wordAt w0011 u) →
      ¬ EventuallyPeriodic (fun m => drv (wordAt w0011) (eastRow T) (4 * m) 1) ∧
      ¬ EventuallyPeriodic (fun m => drv (wordAt w0011) (eastRow T) (4 * m + 3) 2)) ∧
    ((∀ u : Nat, center (T + u) = wordAt w0111 u) →
      ¬ EventuallyPeriodic (fun m => drv (wordAt w0111) (eastRow T) (4 * m) 1)) := by
  have to_tail : ∀ {w : List Bool}, (∀ u : Nat, center (T + u) = wordAt w u) →
      ∀ t : Nat, T ≤ t → cell t 0 = wordAt w (t - T) := by
    intro w hc t ht
    have e := hc (t - T)
    rwa [show T + (t - T) = t by omega] at e
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · have hper4 := center_period_four_of_wordAt hc
    obtain ⟨_, hnot2, hnot3⟩ := eastern_col2_col3_relay_0001 T (to_tail hc)
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨M, P, hP, hp1⟩
      obtain ⟨T', _, hs0001⟩ := Rule30PeriodFourSkeleton.skeleton_0001_explicit T (fun s hs => by
        rw [to_tail hc s hs, Rule30PeriodFourSkeleton.wordAt_0001])
      have hnot_p1 : ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + 1) 1) := by
        have hrel := Rule30PeriodFourEtherCoreAndRelays.parametric_k_stage_constant_gate_relay
          T 4 1 1 (by decide) (by decide) hper4
          ⟨(T' - T) + 1, fun m _ => ⟨fun _ hj => by omega, by
            show center (T + (4 * m + 1)) = false
            rw [hc (4 * m + 1), Rule30PeriodFourSkeleton.wordAt_0001]
            simp [show (4 * m + 1) % 4 = 1 by omega]⟩⟩
          (fun ψ hψ hne => by
            let M₀ := (T' - T) + 1
            rcases (by omega : ψ = 0 ∨ ψ = 2 ∨ ψ = 3) with rfl | rfl | rfl
            · exact ⟨M₀, 1, by decide, fun m hm => by
                dsimp only
                rw [((hs0001 (T + 4 * (m + 1) + 0) (by dsimp [M₀] at hm; omega)).1 (by omega)).2.2,
                    ((hs0001 (T + 4 * m + 0) (by dsimp [M₀] at hm; omega)).1 (by omega)).2.2]⟩
            · exact ⟨M₀, 1, by decide, fun m hm => by
                dsimp only
                rw [((hs0001 (T + 4 * (m + 1) + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2,
                    ((hs0001 (T + 4 * m + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2]⟩
            · exact ⟨M₀, 1, by decide, fun m hm => by
                dsimp only
                rw [((hs0001 (T + 4 * (m + 1) + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2.2,
                    ((hs0001 (T + 4 * m + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2.2]⟩)
        exact hrel.2
      refine hnot_p1 ⟨M, P, hP, fun m hm => ?_⟩
      show cell (T + (4 * (m + P) + 1)) ((1 : Nat) : Int) = cell (T + (4 * m + 1)) ((1 : Nat) : Int)
      rw [cell_eq_drv_of_center_tail hc (4 * (m + P) + 1) 1,
          cell_eq_drv_of_center_tail hc (4 * m + 1) 1]
      exact hp1 m hm
    · intro hep2
      refine hnot2 ?_
      have heq : (fun m => cell (T + 4 * m) 2) =
          (fun m => drv (wordAt w0001) (eastRow T) (4 * m) 2) :=
        funext (fun m => cell_eq_drv_of_center_tail hc (4 * m) 2)
      rwa [heq]
    · intro hep3
      refine hnot3 ?_
      have heq : (fun m => cell (T + 4 * m + 3) 3) =
          (fun m => drv (wordAt w0001) (eastRow T) (4 * m + 3) 3) := by
        funext m
        rw [show T + 4 * m + 3 = T + (4 * m + 3) by omega]
        exact cell_eq_drv_of_center_tail hc (4 * m + 3) 3
      rwa [heq]
  · have hper4 := center_period_four_of_wordAt hc
    obtain ⟨T', _, hs0011⟩ := Rule30PeriodFourSkeleton.skeleton_0011_explicit T (fun s hs => by
      rw [to_tail hc s hs, Rule30PeriodFourSkeleton.wordAt_0011])
    have hnot1 : ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + 0) 1) := by
      refine (Rule30PeriodFourEtherCoreAndRelays.parametric_k_stage_constant_gate_relay
        T 4 0 1 (by decide) (by decide) hper4
        ⟨(T' - T) + 1, fun m _ => ⟨fun _ hj => by omega, by
          show center (T + 4 * m) = false
          rw [hc (4 * m), Rule30PeriodFourSkeleton.wordAt_0011]
          simp⟩⟩
        (fun ψ hψ hne => by
          let M₀ := (T' - T) + 1
          rcases (by omega : ψ = 1 ∨ ψ = 2 ∨ ψ = 3) with rfl | rfl | rfl
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hs0011 (T + 4 * (m + 1) + 1) (by dsimp [M₀] at hm; omega)).2.1 (by omega)).2,
                  ((hs0011 (T + 4 * m + 1) (by dsimp [M₀] at hm; omega)).2.1 (by omega)).2]⟩
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hs0011 (T + 4 * (m + 1) + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2,
                  ((hs0011 (T + 4 * m + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2]⟩
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hs0011 (T + 4 * (m + 1) + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2,
                  ((hs0011 (T + 4 * m + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2]⟩)).2
    obtain ⟨_, _, hnot2⟩ := eastern_col2_relay_and_gate_0011 T (to_tail hc)
    refine ⟨fun hep1 => hnot1 ?_, fun hep2 => hnot2 ?_⟩
    · have heq : (fun m => cell (T + 4 * m + 0) 1) =
          (fun m => drv (wordAt w0011) (eastRow T) (4 * m) 1) :=
        funext (fun m => by simpa using cell_eq_drv_of_center_tail hc (4 * m) 1)
      rwa [heq]
    · have heq : (fun m => cell (T + 4 * m + 3) 2) =
          (fun m => drv (wordAt w0011) (eastRow T) (4 * m + 3) 2) := by
        funext m
        rw [show T + 4 * m + 3 = T + (4 * m + 3) by omega]
        exact cell_eq_drv_of_center_tail hc (4 * m + 3) 2
      rwa [heq]
  · have hnot1 := (eastern_col1_relay_and_no11_0111 T (to_tail hc)).2.2.2.2
    intro hep1
    refine hnot1 ?_
    have heq : (fun m => cell (T + 4 * m) 1) =
        (fun m => drv (wordAt w0111) (eastRow T) (4 * m) 1) :=
      funext (fun m => cell_eq_drv_of_center_tail hc (4 * m) 1)
    rwa [heq]

/-- Least-Period-4 `center` is excluded across all transients `T₀ ∈ ℕ` as soon as the
single physical eastern slice `eastRow T` at any normalized Period-4 onset `T` (`w ∈ {w0001, w0011, w0111}`)
either locks white-time column `1` to period `4 * Q`, locks some eastern column `q ≥ 1` (such as
`q ∈ {1, 2}` or `q = 4`) to eventual periodicity, or enters any rung `(j₀, s, d)` of
`Rule30PeriodFourLockTower`. -/
theorem least_period_four_excluded_of_singleton_col12_lock
    (hcapt : ∀ (w : List Bool) (T : Nat),
      w ∈ [w0001, w0011, w0111] → (∀ u : Nat, center (T + u) = wordAt w u) →
      (∃ N Q : Nat, 0 < Q ∧ ∀ t : Nat, N ≤ t → wordAt w t = false →
          drv (wordAt w) (eastRow T) (t + 4 * Q) 1 = drv (wordAt w) (eastRow T) t 1) ∨
      (∃ q : Nat, 1 ≤ q ∧ EventuallyPeriodic (fun t => drv (wordAt w) (eastRow T) t q)) ∨
      (∃ j0 s d t0 : Nat, aligned w j0 s = true ∧
          InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) (eastRow T) t0))) :
    ¬ ∃ T₀ : Nat, (∀ t : Nat, T₀ ≤ t → center (t + 4) = center t) ∧
        (¬ ∀ t : Nat, T₀ ≤ t → center (t + 2) = center t) := by
  rintro ⟨T₀, hper4, hnot2⟩
  obtain ⟨w, T, hw, _, _, hc, hno_tower⟩ :=
    singleton_least_period_four_never_enters_tower_all_d hper4 hnot2
  rcases hcapt w T hw hc with hwhite | ⟨q, hq, hcol⟩ | ⟨j0, s, d, t0, hal, htow⟩
  · exact singleton_never_locks_white_col1_period_four hc hwhite
  · exact singleton_never_locks_any_eastern_col_period_four hc q hq hcol
  · exact hno_tower j0 s d t0 hal htow

end Ruliology.CellularAutomata.Rule30SingletonTowerAvoidance
