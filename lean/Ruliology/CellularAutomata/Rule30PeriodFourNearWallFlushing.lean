module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodFourLockTower
public import Ruliology.CellularAutomata.Rule30SingletonTowerAvoidance

/-!
# All-tail near-wall period-four flushing, pure-ether prefix locking, and westward ether forcing

Studies driven eastern half-lines `drv (wordAt w) R` across the six canonical alignments
`(w, j0, s) ∈ canonicalAlignmentsP4` for `w ∈ {w0001, w0011, w0111}`:

1. Shrinking causal-cone algebra and all-width (`∀ L : Nat`) pure-ether prefix locking:
   - `coneIter`, `winDrv_add_cone`, `etherPrefix`, `brickPrefix`, `coneMaskOK`,
     `etherPrefix_self_locks_ge_base`, `etherPrefix_self_locks_canonical`,
     `etherPrefix_white_col1_locked`, `singleton_eastRow_ne_etherPrefix`: zero-padded pure-ether
     prefixes of every length `L : Nat` enter `InEtherWallP4` by tick `14`, lock white-time
     column `1` to period `4`, and never equal `eastRow T` under a matched periodic center tail.
   - `etherPerturbed`, `winDrv_init_etherPerturbed`, `coneIter_brickPrefix`, and the stride-packed
     bit-plane causal-window engine (`coneRunPlanesNat`, `coneRunPlanesNat_sound`,
     `init7ResPlanesP4`, `checkAlign10BitAllP4`, `checkAlign10BitAllP4_sound`).

2. Backward preimage uniqueness and `670`-column all-tail near-wall flushing (`K ≤ 8`):
   - `drv_add`, `drv_mul4_add`, `drv_unique_of_east_tail`, `nearWall_non_ether_never_pure_ether`:
     left-permutivity of `rule` gives backward uniqueness from any eastern agreement boundary
     `p ≥ K + 1`, so no non-ether prefix on `1 .. K` paired with eastern `(j0, s)` ether returns
     to pure `(j0, s)` ether at any tick.
   - `nearWallBuf8`, `nearWallBuf8_add_eight_le_670`, `nearWall_eight_bit_flushes_col670_all_tails`,
     `nearWall_defect_flushes_slab670_all_tails`, `nearWall_defect_locks_white_col1_all_tails`:
     for every right half `R : Nat → Bool` (with arbitrary continuation beyond the buffer)
     matching `ether (j0 + p) s` on `K + 1 ≤ p ≤ 8 + nearWallBuf8 j0 s` (`≤ 670`, `K ≤ 8`),
     either `R` matches `ether (j0 + p) s` across `1 .. K` (and `1 .. 8`) or `drv (wordAt w) R`
     enters an aligned `InEtherWallAt` rung `d' ≤ 1` by tick `t ≤ 664`.

3. Westward ether forcing under matched periodic center tails:
   - `drv_westward_ether_forcing`, `singleton_eastRow_westward_ether_forcing`,
     `singleton_cell_westward_ether_forcing`, `singleton_least_period_four_westward_ether_forcing`:
     under `∀ u, center (T + u) = wordAt w u`, at every onset `T` and period multiple `4 * m`,
     agreement of `cell (T + 4 * m)` with `(j0, s)` ether on `K + 1 .. 8 + nearWallBuf8 j0 s`
     (`K ≤ 8`) forces agreement across `1 .. 8`.

These results concern driven eastern configurations and hypotheses on a periodic center tail;
least period four and Prize Problem 1 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFourNearWallFlushing

open Rule30Jen (cell rule)
open Rule30Prize (center)
open Rule30StripCertificates (lin3 seg seg_succ length_seg)
open Rule30ZeroBoundary (FinSupp)
open Rule30Ether (ether ether_congr ether_rule wallStates rowOf drv drv_col0 drv_init
  wordAt aligned aligned_spec etherRow w0001 w0011 w0111)
open Rule30PeriodFourSkeleton (seg_getD)
open Rule30PeriodFourLockTower (baseOffset depthAt widthAt j0Of shiftOf widthP4
  aligned_canonical winDrv brickAt frameAt frameAt_ether InEtherWallAt InEtherWallP4
  step1 winDrv_step1 brick_junction_fin etherRow_congr seg_join col1_white_locked_at)
open Rule30SingletonTowerAvoidance (eastRow cell_eq_drv_of_center_tail
  singleton_never_locks_white_col1_period_four
  singleton_least_period_four_never_enters_tower_all_d)


/-- One-step shrinking causal-cone identity on driven eastern windows (`winDrv`). -/
theorem winDrv_succ_cone (w : List Bool) (W : Nat) (R : Nat → Bool) (t : Nat) :
    winDrv w W R (t + 1) = lin3 (wordAt w t :: winDrv w (W + 1) R t) := by
  rw [winDrv_step1]
  unfold step1 winDrv rowOf
  have hs : seg (fun i => drv (wordAt w) R t (0 + i + 1)) W ++
      [drv (wordAt w) R t (W + 1)] =
      seg (fun i => drv (wordAt w) R t (0 + i + 1)) (W + 1) := by
    have h0 := (seg_succ W (fun i => drv (wordAt w) R t (0 + i + 1))).symm
    rwa [Nat.zero_add] at h0
  rw [hs]

/-- Iterated `n`-step shrinking causal-cone operator from driver phase `φ`. -/
def coneIter (w : List Bool) (φ : Nat) : Nat → List Bool → List Bool
  | 0, s => s
  | n + 1, s => coneIter w (φ + 1) n (lin3 (wordAt w φ :: s))

theorem coneIter_phase_mod (w : List Bool) :
    ∀ (n φ₁ φ₂ : Nat) (s : List Bool), φ₁ % 4 = φ₂ % 4 →
      coneIter w φ₁ n s = coneIter w φ₂ n s
  | 0, _, _, _, _ => rfl
  | n + 1, φ₁, φ₂, s, hmod => by
    have hw : wordAt w φ₁ = wordAt w φ₂ := by unfold wordAt; rw [hmod]
    unfold coneIter
    rw [hw]
    exact coneIter_phase_mod w n (φ₁ + 1) (φ₂ + 1) _ (by omega)

/-- Exact `n`-tick causal-cone evaluation of `winDrv w W R (t + n)` from `winDrv w (W + n) R t`. -/
theorem winDrv_add_cone (w : List Bool) (R : Nat → Bool) :
    ∀ (n W t : Nat), winDrv w W R (t + n) = coneIter w t n (winDrv w (W + n) R t)
  | 0, _, _ => rfl
  | n + 1, W, t => by
    rw [show t + (n + 1) = (t + 1) + n by omega,
        winDrv_add_cone w R n W (t + 1),
        winDrv_succ_cone w (W + n) R t,
        show W + (n + 1) = (W + n) + 1 by omega]
    rfl

theorem winDrv_getD (w : List Bool) (K : Nat) (R : Nat → Bool) (t i : Nat) (hi : i < K) :
    (winDrv w K R t).getD i false = drv (wordAt w) R t (i + 1) := by
  unfold winDrv rowOf
  rw [seg_getD _ K i hi, Nat.zero_add]

theorem winDrv_length (w : List Bool) (K : Nat) (R : Nat → Bool) (t : Nat) :
    (winDrv w K R t).length = K := by
  unfold winDrv rowOf
  exact length_seg K _


/-- Zero-padded pure-ether prefix of width `L` at alignment `(j0, s)` on `p ≥ 1`. -/
def etherPrefix (j0 s L p : Nat) : Bool :=
  if decide (1 ≤ p) && decide (p ≤ L) then ether (j0 + p) s else false

/-- `etherPrefix j0 s L` has finite support bounded by `L`. -/
theorem etherPrefix_finSupp (j0 s L : Nat) :
    FinSupp (etherPrefix j0 s L) ∧ ∀ p : Nat, L < p → etherPrefix j0 s L p = false := by
  have hb : ∀ p : Nat, L < p → etherPrefix j0 s L p = false := by
    intro p hp
    unfold etherPrefix
    simp [show ¬ (p ≤ L) by omega]
  exact ⟨⟨L, hb⟩, hb⟩

/-- Concatenation of `d` spatial-period-7 ether bricks `brickAt j0 f`. -/
def brickPrefix (j0 : Nat) : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, f => brickAt j0 f ++ brickPrefix j0 d f

private theorem frameAt_add_bricks_ec (j0 : Nat) :
    ∀ (d delta f : Nat) (v : List Bool),
      frameAt j0 (d + delta) f v = brickPrefix j0 d f ++ frameAt j0 delta f v
  | 0, _, _, _ => by simp [brickPrefix]
  | d + 1, delta, f, v => by
    rw [Nat.succ_add, frameAt, frameAt_add_bricks_ec j0 d delta f v, brickPrefix, List.append_assoc]

private theorem winDrv_init_etherPrefix (w : List Bool) (j0 s L0 W0 : Nat) (hL0 : 0 < L0) :
    ∀ d : Nat,
      winDrv w (7 * d + W0) (etherPrefix j0 s (7 * d + L0)) 0 =
        brickPrefix j0 d s ++ winDrv w W0 (etherPrefix j0 s L0) 0
  | 0 => by simp [brickPrefix]
  | d + 1 => by
    rw [show 7 * (d + 1) + W0 = 7 + (7 * d + W0) by omega,
        show 7 * (d + 1) + L0 = 7 + (7 * d + L0) by omega]
    have hsplit : winDrv w (7 + (7 * d + W0)) (etherPrefix j0 s (7 + (7 * d + L0))) 0 =
        brickAt j0 s ++ winDrv w (7 * d + W0) (etherPrefix j0 s (7 * d + L0)) 0 := by
      unfold winDrv rowOf
      rw [seg_join _ 7 (7 * d + W0)]
      congr 1
      · unfold brickAt etherRow
        apply Rule30Ether.seg_congr
        intro i hi
        rw [Nat.zero_add, drv_init _ _ _ (by omega)]
        unfold etherPrefix
        simp only [show 1 ≤ i + 1 by omega, show i + 1 ≤ 7 + (7 * d + L0) by omega,
                   decide_true, Bool.true_and, ↓reduceIte]
        exact ether_congr rfl (by omega)
      · apply Rule30Ether.seg_congr
        intro i hi
        rw [Nat.zero_add, Nat.zero_add, drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
        unfold etherPrefix
        by_cases hle : i + 1 ≤ 7 * d + L0
        · simp only [show 1 ≤ 7 + i + 1 by omega, show 7 + i + 1 ≤ 7 + (7 * d + L0) by omega,
                     show 1 ≤ i + 1 by omega, hle, decide_true, Bool.true_and, ↓reduceIte]
          exact ether_congr (by omega) rfl
        · simp [show ¬ (7 + i + 1 ≤ 7 + (7 * d + L0)) by omega, hle]
    rw [hsplit, winDrv_init_etherPrefix w j0 s L0 W0 hL0 d, brickPrefix, List.append_assoc]

private theorem lin3_brickPrefix_ec (j0 f : Nat) (u : List Bool) (hlen : 2 ≤ u.length)
    (hmask : (ether (j0 % 7) (f % 4) || (u.headD false == ether (j0 % 7 + 1) (f % 4))) = true) :
    ∀ d : Nat,
      lin3 (ether j0 (f % 4) :: (brickPrefix j0 d f ++ u)) =
        brickPrefix j0 d (f + 1) ++ lin3 (ether j0 (f % 4) :: u)
  | 0 => rfl
  | d + 1 => by
    have hc0 : ether j0 (f % 4) = ether (j0 % 7) (f % 4) := ether_congr (by omega) rfl
    rw [hc0]
    let tail := brickPrefix j0 d f ++ u
    have htail_len : 2 ≤ tail.length := by
      dsimp [tail]; rw [List.length_append]; omega
    obtain ⟨h0, b1, rest, hlist⟩ : ∃ h0 b1 rest, tail = h0 :: b1 :: rest := by
      cases l1 : tail with
      | nil => rw [l1] at htail_len; contradiction
      | cons a l2 =>
        cases l2 with
        | nil => rw [l1] at htail_len; simp at htail_len
        | cons b tl => exact ⟨a, b, tl, rfl⟩
    have hhead : h0 = tail.headD false := by rw [hlist]; rfl
    have htail_mask : (ether (j0 % 7) (f % 4) || (h0 == ether (j0 % 7 + 1) (f % 4))) = true := by
      rw [hhead]
      cases d with
      | zero => simpa [tail, brickPrefix] using hmask
      | succ m =>
        have hhd : (brickPrefix j0 (m + 1) f ++ u).headD false = ether (j0 + 1) (f % 4) := rfl
        dsimp [tail]; rw [hhd, ether_congr (j := j0 + 1) (j' := j0 % 7 + 1) (by omega) rfl]
        simp
    have hbr1 : brickAt j0 f = brickAt (j0 % 7) (f % 4) := by
      unfold brickAt; exact etherRow_congr (by omega) (by omega) 7
    have hbr2 : brickAt (j0 % 7) (f % 4 + 1) = brickAt j0 (f + 1) := by
      unfold brickAt; exact etherRow_congr (by omega) (by omega) 7
    show lin3 (ether (j0 % 7) (f % 4) :: (brickAt j0 f ++ tail)) =
      brickAt j0 (f + 1) ++ brickPrefix j0 d (f + 1) ++ lin3 (ether (j0 % 7) (f % 4) :: u)
    rw [hbr1, hlist]
    have hj := brick_junction_fin ⟨j0 % 7, Nat.mod_lt _ (by decide)⟩
      ⟨f % 4, Nat.mod_lt _ (by decide)⟩ h0 b1 rest htail_mask
    rw [hj, hbr2, ← hlist, ← hc0,
        lin3_brickPrefix_ec j0 f u hlen hmask d, List.append_assoc]

/-- Boolean check that `n` causal-window steps from phase `k` keep the junction OR mask active. -/
def coneMaskOK (j0 s : Nat) (w : List Bool) : Nat → Nat → List Bool → Bool
  | 0, _, _ => true
  | n + 1, k, u =>
    decide (2 ≤ u.length) &&
    (ether (j0 % 7) ((k + s) % 4) || (u.headD false == ether (j0 % 7 + 1) ((k + s) % 4))) &&
    coneMaskOK j0 s w n (k + 1) (lin3 (wordAt w k :: u))

/-- Causal-window steps commute across `d` leading seven-cell ether bricks when `coneMaskOK` holds. -/
theorem coneIter_brickPrefix {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d : Nat) :
    ∀ (n k : Nat) (u : List Bool),
      coneMaskOK j0 s w n k u = true →
      coneIter w k n (brickPrefix j0 d (k + s) ++ u) =
        brickPrefix j0 d (k + n + s) ++ coneIter w k n u
  | 0, k, u, _ => by simp [coneIter]
  | n + 1, k, u, hok => by
    unfold coneMaskOK at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hlen, hmask⟩, hrest⟩ := hok
    unfold coneIter
    have hc0 : wordAt w k = ether j0 ((k + s) % 4) := by
      rw [← aligned_spec hal k]; exact ether_congr rfl (by omega)
    rw [hc0, lin3_brickPrefix_ec j0 (k + s) u hlen hmask d, ← hc0,
        show k + s + 1 = k + 1 + s by omega,
        coneIter_brickPrefix hal d n (k + 1) (lin3 (wordAt w k :: u)) hrest,
        show k + 1 + n + s = k + (n + 1) + s by omega]

/-- Ten-tick base-rung (`d = 0`) causal-cone mask and lock-entry checker for `etherPrefix`. -/
def basePrefixLocks10 (w : List Bool) (j0 s L0 delta : Nat) : Bool :=
  let W0 := widthAt j0 delta
  let u0 := winDrv w (W0 + 10) (etherPrefix j0 s L0) 0
  let u10 := coneIter w 0 10 u0
  coneMaskOK j0 s w 10 0 u0 &&
  wallStates.any (fun e => (e.1 == (10 + s) % 4) && (u10 == frameAt j0 delta (10 + s) e.2))

private theorem etherPrefix_locks_of_base10 {w : List Bool} {j0 s L0 delta : Nat}
    (hal : aligned w j0 s = true) (hL0 : 0 < L0)
    (hbase : basePrefixLocks10 w j0 s L0 delta = true) (d : Nat) :
    InEtherWallAt j0 s (d + delta) (10 % 4)
      (winDrv w (widthAt j0 (d + delta)) (etherPrefix j0 s (7 * d + L0)) 10) := by
  unfold basePrefixLocks10 at hbase
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hbase
  obtain ⟨hmask, ⟨e, he_mem, he_ph, he_win⟩⟩ := hbase
  have hW : widthAt j0 (d + delta) + 10 = 7 * d + (widthAt j0 delta + 10) := by
    unfold widthAt; omega
  have hcone := winDrv_add_cone w (etherPrefix j0 s (7 * d + L0)) 10 (widthAt j0 (d + delta)) 0
  have hs0 : brickPrefix j0 d s = brickPrefix j0 d (0 + s) := by rw [Nat.zero_add]
  rw [Nat.zero_add, hW, winDrv_init_etherPrefix w j0 s L0 (widthAt j0 delta + 10) hL0 d,
      hs0, coneIter_brickPrefix hal d 10 0 _ hmask, Nat.zero_add, he_win,
      ← frameAt_add_bricks_ec j0 d delta (10 + s) e.2] at hcone
  refine ⟨e.2, ?_, ?_⟩
  · have hph : (10 % 4 + s) % 4 = (10 + s) % 4 := by omega
    rw [hph, ← he_ph]; exact he_mem
  · rw [hcone, frameAt_ether, frameAt_ether]
    have hph : (10 % 4 + s) % 4 = (10 + s) % 4 := by omega
    rw [hph]

private theorem base10_checks_pass :
    (List.range 7).all (fun r => basePrefixLocks10 w0001 6 0 (3 + r) 0) = true ∧
    (List.range 7).all (fun r => basePrefixLocks10 w0001 5 0 (4 + r) 0) = true ∧
    (List.range 7).all (fun r => basePrefixLocks10 w0011 0 0 (2 + r) 0) = true ∧
    (List.range 7).all (fun r => basePrefixLocks10 w0011 4 0 (5 + r) 0) = true ∧
    (List.range 4).all (fun r => basePrefixLocks10 w0111 2 2 (1 + r) 0) = true ∧
    basePrefixLocks10 w0111 2 2 5 1 = true ∧
    basePrefixLocks10 w0111 2 2 6 1 = true ∧
    basePrefixLocks10 w0111 2 2 7 1 = true := by
  decide +kernel

/-- Across all five zero-erosion Period-4 alignments `(w0001, 6, 0)`, `(w0001, 5, 0)`,
`(w0011, 0, 0)`, `(w0011, 4, 0)`, and `(w0111, 2, 2)`, every non-empty pure-ether prefix of length
`L ≥ baseOffset j0` (`L ≥ 1`) self-locks into `InEtherWallAt j0 s d'` by tick `10`. -/
theorem etherPrefix_self_locks_ge_base {w : List Bool} {j0 s : Nat}
    (hmem : (w, j0, s) ∈ [(w0001, 6, 0), (w0001, 5, 0), (w0011, 0, 0), (w0011, 4, 0), (w0111, 2, 2)])
    (L : Nat) (hpos : 1 ≤ L) (hge : baseOffset j0 ≤ L) :
    ∃ d' : Nat, InEtherWallAt j0 s d' (10 % 4)
      (winDrv w (widthAt j0 d') (etherPrefix j0 s L) 10) := by
  obtain ⟨c0001_6, c0001_5, c0011_0, c0011_4, c0111_lo, c0111_5, c0111_6, c0111_7⟩ := base10_checks_pass
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hbo : baseOffset 6 = 3 := by decide
    rw [hbo] at hge
    let d := (L - 3) / 7
    let r := (L - 3) % 7
    have hr : r < 7 := Nat.mod_lt _ (by decide)
    have hL : L = 7 * d + (3 + r) := by dsimp [d, r]; omega
    rw [hL]
    exact ⟨d + 0, etherPrefix_locks_of_base10 (by decide) (by omega)
      (List.all_eq_true.1 c0001_6 r (List.mem_range.2 hr)) d⟩
  · have hbo : baseOffset 5 = 4 := by decide
    rw [hbo] at hge
    let d := (L - 4) / 7
    let r := (L - 4) % 7
    have hr : r < 7 := Nat.mod_lt _ (by decide)
    have hL : L = 7 * d + (4 + r) := by dsimp [d, r]; omega
    rw [hL]
    exact ⟨d + 0, etherPrefix_locks_of_base10 (by decide) (by omega)
      (List.all_eq_true.1 c0001_5 r (List.mem_range.2 hr)) d⟩
  · have hbo : baseOffset 0 = 2 := by decide
    rw [hbo] at hge
    let d := (L - 2) / 7
    let r := (L - 2) % 7
    have hr : r < 7 := Nat.mod_lt _ (by decide)
    have hL : L = 7 * d + (2 + r) := by dsimp [d, r]; omega
    rw [hL]
    exact ⟨d + 0, etherPrefix_locks_of_base10 (by decide) (by omega)
      (List.all_eq_true.1 c0011_0 r (List.mem_range.2 hr)) d⟩
  · have hbo : baseOffset 4 = 5 := by decide
    rw [hbo] at hge
    let d := (L - 5) / 7
    let r := (L - 5) % 7
    have hr : r < 7 := Nat.mod_lt _ (by decide)
    have hL : L = 7 * d + (5 + r) := by dsimp [d, r]; omega
    rw [hL]
    exact ⟨d + 0, etherPrefix_locks_of_base10 (by decide) (by omega)
      (List.all_eq_true.1 c0011_4 r (List.mem_range.2 hr)) d⟩
  · let d := (L - 1) / 7
    let r := (L - 1) % 7
    have hr : r < 7 := Nat.mod_lt _ (by decide)
    have hL : L = 7 * d + (1 + r) := by dsimp [d, r]; omega
    rw [hL]
    by_cases hr4 : r < 4
    · exact ⟨d + 0, etherPrefix_locks_of_base10 (by decide) (by omega)
        (List.all_eq_true.1 c0111_lo r (List.mem_range.2 hr4)) d⟩
    · rcases (by omega : r = 4 ∨ r = 5 ∨ r = 6) with hr4' | hr5' | hr6'
      · rw [hr4']
        exact ⟨d + 1, etherPrefix_locks_of_base10 (by decide) (by decide) c0111_5 d⟩
      · rw [hr5']
        exact ⟨d + 1, etherPrefix_locks_of_base10 (by decide) (by decide) c0111_6 d⟩
      · rw [hr6']
        exact ⟨d + 1, etherPrefix_locks_of_base10 (by decide) (by decide) c0111_7 d⟩

private def smallPrefixLocks (w : List Bool) (j0 s L t0 : Nat) : Bool :=
  let u := coneIter w 0 t0 (winDrv w (widthAt j0 0 + t0) (etherPrefix j0 s L) 0)
  wallStates.any (fun e => (e.1 == (t0 + s) % 4) && (u == frameAt j0 0 (t0 + s) e.2))

private theorem etherPrefix_locks_of_small {w : List Bool} {j0 s L t0 : Nat}
    (hs : smallPrefixLocks w j0 s L t0 = true) :
    InEtherWallAt j0 s 0 (t0 % 4) (winDrv w (widthAt j0 0) (etherPrefix j0 s L) t0) := by
  unfold smallPrefixLocks at hs
  simp only [List.any_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
  obtain ⟨e, he_mem, he_ph, he_win⟩ := hs
  have hcone := winDrv_add_cone w (etherPrefix j0 s L) t0 (widthAt j0 0) 0
  rw [Nat.zero_add, he_win] at hcone
  have hph : (t0 % 4 + s) % 4 = (t0 + s) % 4 := by omega
  refine ⟨e.2, ?_, ?_⟩
  · rw [hph, ← he_ph]; exact he_mem
  · rw [hcone, frameAt_ether, frameAt_ether, hph]

private theorem small_canonical_checks :
    smallPrefixLocks w0001 6 0 0 14 = true ∧
    smallPrefixLocks w0001 6 0 1 14 = true ∧
    smallPrefixLocks w0001 6 0 2 14 = true ∧
    smallPrefixLocks w0011 0 0 0 12 = true ∧
    smallPrefixLocks w0011 0 0 1 12 = true ∧
    smallPrefixLocks w0111 2 2 0 10 = true := by
  decide +kernel

/-- For every canonical Period-4 word `w ∈ [w0001, w0011, w0111]` and every prefix length `L ∈ ℕ`
(`0` escape widths), `etherPrefix (j0Of w) (shiftOf w) L` enters `InEtherWallP4 w` by tick `14`. -/
theorem etherPrefix_self_locks_canonical {w : List Bool} (hw : w ∈ [w0001, w0011, w0111])
    (L : Nat) :
    ∃ d t0 : Nat, t0 ≤ 14 ∧
      InEtherWallP4 w d (t0 % 4) (winDrv w (widthP4 w d) (etherPrefix (j0Of w) (shiftOf w) L) t0) := by
  obtain ⟨s0001_0, s0001_1, s0001_2, s0011_0, s0011_1, s0111_0⟩ := small_canonical_checks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · have hj : j0Of w0001 = 6 := by decide
    have hs : shiftOf w0001 = 0 := by decide
    unfold InEtherWallP4 widthP4
    rw [hj, hs]
    by_cases hlt : L < 3
    · rcases (by omega : L = 0 ∨ L = 1 ∨ L = 2) with rfl | rfl | rfl
      · exact ⟨0, 14, by decide, etherPrefix_locks_of_small s0001_0⟩
      · exact ⟨0, 14, by decide, etherPrefix_locks_of_small s0001_1⟩
      · exact ⟨0, 14, by decide, etherPrefix_locks_of_small s0001_2⟩
    · have hbo6 : baseOffset 6 = 3 := by decide
      obtain ⟨d', hd'⟩ := etherPrefix_self_locks_ge_base (w := w0001) (j0 := 6) (s := 0)
        (by simp) L (by omega) (by omega)
      exact ⟨d', 10, by decide, hd'⟩
  · have hj : j0Of w0011 = 0 := by decide
    have hs : shiftOf w0011 = 0 := by decide
    unfold InEtherWallP4 widthP4
    rw [hj, hs]
    by_cases hlt : L < 2
    · rcases (by omega : L = 0 ∨ L = 1) with rfl | rfl
      · exact ⟨0, 12, by decide, etherPrefix_locks_of_small s0011_0⟩
      · exact ⟨0, 12, by decide, etherPrefix_locks_of_small s0011_1⟩
    · have hbo0 : baseOffset 0 = 2 := by decide
      obtain ⟨d', hd'⟩ := etherPrefix_self_locks_ge_base (w := w0011) (j0 := 0) (s := 0)
        (by simp) L (by omega) (by omega)
      exact ⟨d', 10, by decide, hd'⟩
  · have hj : j0Of w0111 = 2 := by decide
    have hs : shiftOf w0111 = 2 := by decide
    unfold InEtherWallP4 widthP4
    rw [hj, hs]
    rcases Nat.eq_zero_or_pos L with rfl | hpos
    · exact ⟨0, 10, by decide, etherPrefix_locks_of_small s0111_0⟩
    · have hbo2 : baseOffset 2 = 0 := by decide
      obtain ⟨d', hd'⟩ := etherPrefix_self_locks_ge_base (w := w0111) (j0 := 2) (s := 2)
        (by simp) L hpos (by omega)
      exact ⟨d', 10, by decide, hd'⟩

/-- Every canonical Period-4 `etherPrefix` (`∀ L ∈ ℕ`) locks white-time column `1` to period `4`
from tick `14` onward. -/
theorem etherPrefix_white_col1_locked {w : List Bool} (hw : w ∈ [w0001, w0011, w0111]) (L : Nat) :
    ∀ t : Nat, 14 ≤ t → wordAt w t = false →
      drv (wordAt w) (etherPrefix (j0Of w) (shiftOf w) L) (t + 4) 1 =
        drv (wordAt w) (etherPrefix (j0Of w) (shiftOf w) L) t 1 := by
  obtain ⟨d, t0, ht0, hentry⟩ := etherPrefix_self_locks_canonical hw L
  have hal := aligned_canonical w hw
  intro t ht hw_t
  have hlock := (col1_white_locked_at hal d t0 (etherPrefix (j0Of w) (shiftOf w) L) hentry).2
    1 (by decide) t (by omega) hw_t
  simpa using hlock

/-- Under `∀ u, center (T + u) = wordAt w u` (`w ∈ [w0001, w0011, w0111]`), the singleton slice
`eastRow T` never equals any canonical `etherPrefix` of any width `L ∈ ℕ`. -/
theorem singleton_eastRow_ne_etherPrefix {T : Nat} {w : List Bool}
    (hw : w ∈ [w0001, w0011, w0111]) (hc : ∀ u : Nat, center (T + u) = wordAt w u) (L : Nat) :
    eastRow T ≠ etherPrefix (j0Of w) (shiftOf w) L := by
  intro heq
  refine singleton_never_locks_white_col1_period_four hc ⟨14, 1, by decide, fun t ht hwt => ?_⟩
  rw [heq, Nat.mul_one]
  exact etherPrefix_white_col1_locked hw L t ht hwt


/-- Six canonical `(word, j0, s)` alignments for the Period-4 ether lock tower. -/
def canonicalAlignmentsP4 : List (List Bool × Nat × Nat) :=
  [(w0001, 6, 0), (w0001, 5, 0), (w0011, 0, 0), (w0011, 1, 3), (w0011, 4, 0), (w0111, 2, 2)]

/-- Zero-padded pure-ether prefix of width `L` at alignment `(j0, s)` followed by a `K`-bit
trailing perturbation word `mask` on columns `L + 1 .. L + K`. -/
def etherPerturbed (j0 s L K mask p : Nat) : Bool :=
  if decide (1 ≤ p) && decide (p ≤ L) then ether (j0 + p) s
  else if decide (L < p) && decide (p ≤ L + K) then mask.testBit (p - L - 1)
  else false

/-- `etherPerturbed j0 s L K mask` has finite support bounded by `L + K`. -/
theorem etherPerturbed_finSupp (j0 s L K mask : Nat) :
    FinSupp (etherPerturbed j0 s L K mask) ∧
      ∀ p : Nat, L + K < p → etherPerturbed j0 s L K mask p = false := by
  have hb : ∀ p : Nat, L + K < p → etherPerturbed j0 s L K mask p = false := by
    intro p hp
    unfold etherPerturbed
    simp [show ¬ (p ≤ L) by omega, show ¬ (p ≤ L + K) by omega]
  exact ⟨⟨L + K, hb⟩, hb⟩

/-- Zero perturbation mask reduces `etherPerturbed` to `etherPrefix`. -/
theorem etherPerturbed_zero_eq_etherPrefix (j0 s L K : Nat) :
    etherPerturbed j0 s L K 0 = etherPrefix j0 s L := by
  funext p
  unfold etherPerturbed etherPrefix
  by_cases h1 : decide (1 ≤ p) && decide (p ≤ L)
  · simp [h1]
  · simp [h1]

/-- Zero perturbation width `K = 0` reduces `etherPerturbed` to `etherPrefix`. -/
theorem etherPerturbed_zero_width_eq_etherPrefix (j0 s L mask : Nat) :
    etherPerturbed j0 s L 0 mask = etherPrefix j0 s L := by
  funext p
  unfold etherPerturbed etherPrefix
  by_cases h1 : decide (1 ≤ p) && decide (p ≤ L)
  · simp [h1]
  · have h2 : (decide (L < p) && decide (p ≤ L + 0)) = false := by
      rw [Nat.add_zero]
      by_cases hgt : L < p
      · simp [hgt, show ¬ (p ≤ L) by omega]
      · simp [hgt]
    rw [h2]
    simp [h1]

/-- Padding perturbation width from `K₁` to `K₂ ≥ K₁` leaves `etherPerturbed` unchanged whenever
`mask < 2 ^ K₁`. -/
theorem etherPerturbed_mono_K {j0 s L K₁ K₂ mask : Nat} (hle : K₁ ≤ K₂) (hmask : mask < 2 ^ K₁) :
    etherPerturbed j0 s L K₁ mask = etherPerturbed j0 s L K₂ mask := by
  funext p
  unfold etherPerturbed
  by_cases h1 : decide (1 ≤ p) && decide (p ≤ L)
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : L < p
    · by_cases hp1 : p ≤ L + K₁
      · simp [hgt, hp1, show p ≤ L + K₂ by omega]
      · by_cases hp2 : p ≤ L + K₂
        · have hbit : mask.testBit (p - L - 1) = false := by
            refine Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmask ?_)
            exact Nat.pow_le_pow_right (by decide) (by omega)
          simp [hgt, hp1, hp2, hbit]
        · simp [hgt, hp1, hp2]
    · simp [hgt]

private theorem take_prefix_eq : ∀ (xs ys : List Bool) (n : Nat),
    xs.length = n → (xs ++ ys).take n = xs
  | [], _, 0, _ => rfl
  | _ :: _, _, 0, h => by simp at h
  | [], _, _ + 1, h => by simp at h
  | x :: xs, ys, n + 1, h => by
    simp only [List.cons_append, List.take_succ_cons]
    congr 1
    exact take_prefix_eq xs ys n (by simp at h; exact h)

private theorem take_append_add : ∀ (xs ys : List Bool) (n m : Nat),
    xs.length = n → (xs ++ ys).take (n + m) = xs ++ ys.take m
  | [], _, 0, _, _ => by simp
  | _ :: _, _, 0, _, h => by simp at h
  | [], _, _ + 1, _, h => by simp at h
  | x :: xs, ys, n + 1, m, h => by
    rw [Nat.succ_add]
    simp only [List.cons_append, List.take_succ_cons]
    congr 1
    exact take_append_add xs ys n m (by simp at h; exact h)

private theorem brickPrefix_length (j0 : Nat) : ∀ (d f : Nat), (brickPrefix j0 d f).length = 7 * d
  | 0, _ => rfl
  | d + 1, f => by
    unfold brickPrefix brickAt etherRow
    rw [List.length_append, length_seg, brickPrefix_length j0 d f]
    omega

private theorem brickPrefix_phase_congr (j0 : Nat) :
    ∀ (d f₁ f₂ : Nat), f₁ % 4 = f₂ % 4 → brickPrefix j0 d f₁ = brickPrefix j0 d f₂
  | 0, _, _, _ => rfl
  | d + 1, f₁, f₂, hf => by
    unfold brickPrefix brickAt
    have hbr : etherRow j0 (f₁ % 4) 7 = etherRow j0 (f₂ % 4) 7 := by
      rw [hf]
    rw [hbr, brickPrefix_phase_congr j0 d f₁ f₂ hf]

/-- Prefix truncation identity on driven eastern windows (`winDrv`). -/
theorem winDrv_take_le (w : List Bool) (R : Nat → Bool) (t : Nat) {W₀ W₁ : Nat}
    (hle : W₀ ≤ W₁) :
    (winDrv w W₁ R t).take W₀ = winDrv w W₀ R t := by
  unfold winDrv rowOf
  rw [show W₁ = W₀ + (W₁ - W₀) by omega, seg_join _ W₀ (W₁ - W₀)]
  exact take_prefix_eq _ _ W₀ (length_seg W₀ _)

private theorem frameAt_add_bricks (j0 : Nat) :
    ∀ (d delta f : Nat) (v : List Bool),
      frameAt j0 (d + delta) f v = brickPrefix j0 d f ++ frameAt j0 delta f v
  | 0, _, _, _ => by simp [brickPrefix]
  | d + 1, delta, f, v => by
    rw [Nat.succ_add, frameAt, frameAt_add_bricks j0 d delta f v, brickPrefix, List.append_assoc]

/-- Exact `7 * d` leading-brick factorization of `winDrv` at `t = 0` on `etherPerturbed` whenever
`0 < L0`. -/
theorem winDrv_init_etherPerturbed (w : List Bool) (j0 s L0 K mask W0 : Nat) (hL0 : 0 < L0) :
    ∀ d : Nat,
      winDrv w (7 * d + W0) (etherPerturbed j0 s (7 * d + L0) K mask) 0 =
        brickPrefix j0 d s ++ winDrv w W0 (etherPerturbed j0 s L0 K mask) 0
  | 0 => by simp [brickPrefix]
  | d + 1 => by
    rw [show 7 * (d + 1) + W0 = 7 + (7 * d + W0) by omega,
        show 7 * (d + 1) + L0 = 7 + (7 * d + L0) by omega]
    have hsplit : winDrv w (7 + (7 * d + W0)) (etherPerturbed j0 s (7 + (7 * d + L0)) K mask) 0 =
        brickAt j0 s ++ winDrv w (7 * d + W0) (etherPerturbed j0 s (7 * d + L0) K mask) 0 := by
      unfold winDrv rowOf
      rw [seg_join _ 7 (7 * d + W0)]
      congr 1
      · unfold brickAt etherRow
        apply Rule30Ether.seg_congr
        intro i _
        rw [Nat.zero_add, drv_init _ _ _ (by omega)]
        unfold etherPerturbed
        simp only [show 1 ≤ i + 1 by omega, show i + 1 ≤ 7 + (7 * d + L0) by omega,
                   decide_true, Bool.true_and, ↓reduceIte]
        exact ether_congr rfl (by omega)
      · apply Rule30Ether.seg_congr
        intro i _
        rw [Nat.zero_add, Nat.zero_add, drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
        unfold etherPerturbed
        by_cases hle : i + 1 ≤ 7 * d + L0
        · simp only [show 1 ≤ 7 + i + 1 by omega, show 7 + i + 1 ≤ 7 + (7 * d + L0) by omega,
                     show 1 ≤ i + 1 by omega, hle, decide_true, Bool.true_and, ↓reduceIte]
          exact ether_congr (by omega) rfl
        · have h1 : (decide (1 ≤ 7 + i + 1) && decide (7 + i + 1 ≤ 7 + (7 * d + L0))) = false := by
            simp [show ¬ (7 + i + 1 ≤ 7 + (7 * d + L0)) by omega]
          have h2 : (decide (1 ≤ i + 1) && decide (i + 1 ≤ 7 * d + L0)) = false := by
            simp [hle]
          rw [h1, h2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hleK : i + 1 ≤ 7 * d + L0 + K
          · simp only [show 7 + (7 * d + L0) < 7 + i + 1 by omega,
                       show 7 + i + 1 ≤ 7 + (7 * d + L0) + K by omega,
                       show 7 * d + L0 < i + 1 by omega, hleK,
                       decide_true, Bool.true_and, ↓reduceIte]
            congr 1
            omega
          · simp [show ¬ (7 + i + 1 ≤ 7 + (7 * d + L0) + K) by omega, hleK]
    rw [hsplit, winDrv_init_etherPerturbed w j0 s L0 K mask W0 hL0 d, brickPrefix, List.append_assoc]

private theorem coneIter_add (w : List Bool) :
    ∀ (n₁ n₂ step : Nat) (u : List Bool),
      coneIter w step (n₁ + n₂) u = coneIter w (step + n₁) n₂ (coneIter w step n₁ u)
  | 0, _, step, _ => by rw [Nat.zero_add, Nat.add_zero]; rfl
  | n₁ + 1, n₂, step, u => by
    rw [Nat.succ_add]
    simp only [coneIter]
    rw [coneIter_add w n₁ n₂ (step + 1), show step + 1 + n₁ = step + (n₁ + 1) by omega]

private theorem coneMaskOK_add (j0 s : Nat) (w : List Bool) :
    ∀ (n₁ n₂ step : Nat) (u : List Bool),
      coneMaskOK j0 s w n₁ step u = true →
      coneMaskOK j0 s w n₂ (step + n₁) (coneIter w step n₁ u) = true →
      coneMaskOK j0 s w (n₁ + n₂) step u = true
  | 0, _, _, _, _, h₂ => by rw [Nat.zero_add]; rw [Nat.add_zero] at h₂; exact h₂
  | n₁ + 1, n₂, step, u, h₁, h₂ => by
    rw [Nat.succ_add]
    unfold coneMaskOK at h₁ ⊢
    unfold coneIter at h₂
    simp only [Bool.and_eq_true] at h₁ ⊢
    refine ⟨h₁.1, coneMaskOK_add j0 s w n₁ n₂ (step + 1) _ h₁.2 ?_⟩
    rwa [show step + 1 + n₁ = step + (n₁ + 1) by omega]


/-! ### Section 2: Stride-Packed Multi-Lane Single-Integer Causal-Window Engine -/

/-- Single-field wrapper used to sequence large natural-number bindings under kernel reduction. -/
structure BoxNatP4 where
  (val : Nat)

/-- Wraps a natural number into `BoxNatP4` before continuation passing. -/
noncomputable def boxLitP4 (v : Nat) : BoxNatP4 :=
  Bool.rec (Nat.rec (BoxNatP4.mk (nat_lit 0)) (fun p _ => BoxNatP4.mk p) (Nat.add v (nat_lit 1)))
           (BoxNatP4.mk (nat_lit 0)) (Nat.beq v (nat_lit 0))

/-- Applies continuation `k` to a boxed natural number `v`. -/
noncomputable def letBoxP4 {α : Type} (v : Nat) : (Nat → α) → α :=
  BoxNatP4.rec (fun pv (k : Nat → α) => k pv) (boxLitP4 v)

theorem letBoxP4_eq {α : Type} (v : Nat) (k : Nat → α) : letBoxP4 v k = k v := by
  unfold letBoxP4 boxLitP4
  cases hb : Nat.beq v 0
  · change BoxNatP4.rec (fun pv (k : Nat → α) => k pv)
      (Nat.rec (BoxNatP4.mk 0) (fun p _ => BoxNatP4.mk p) (Nat.succ v)) k = k v
    rfl
  · have hv : v = 0 := Nat.eq_of_beq_eq_true hb
    subst hv; rfl

/-- Non-short-circuiting Boolean disjunction via `Bool.rec`. -/
noncomputable def borP4 (a b : Bool) : Bool := Bool.rec b true a
/-- Non-short-circuiting Boolean conjunction via `Bool.rec`. -/
noncomputable def bandP4 (a b : Bool) : Bool := Bool.rec false b a

private theorem borP4_eq (a b : Bool) : borP4 a b = (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bandP4_true {a b : Bool} (h : bandP4 a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp [bandP4] at h ⊢

/-- Tests bit `idx` of `x` using primitive shift and bitwise-and operations. -/
def bitAtNat (x idx : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight x idx) (nat_lit 1)) (nat_lit 1)

private theorem bitAtNat_eq (x idx : Nat) : bitAtNat x idx = x.testBit idx := by
  unfold bitAtNat
  cases h : x.testBit idx
  · have hz : Nat.land (Nat.shiftRight x idx) 1 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      change ((x >>> idx) &&& 1).testBit i = (0 : Nat).testBit i
      rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftRight]
      cases i with
      | zero => rw [Nat.add_zero, h]; rfl
      | succ k =>
        have h1 : (1 : Nat).testBit (k + 1) = false :=
          Nat.testBit_lt_two_pow (Nat.pow_lt_pow_right (by decide) (by omega : 0 < k + 1))
        rw [h1, Bool.and_false]
    rw [hz]; rfl
  · have ho : Nat.land (Nat.shiftRight x idx) 1 = 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      change ((x >>> idx) &&& 1).testBit i = (1 : Nat).testBit i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      cases i with
      | zero => rw [Nat.add_zero, h]; rfl
      | succ k =>
        have h1 : (1 : Nat).testBit (k + 1) = false :=
          Nat.testBit_lt_two_pow (Nat.pow_lt_pow_right (by decide) (by omega : 0 < k + 1))
        rw [h1, Bool.and_false]
    rw [ho]; rfl

/-- Packed 28-bit Period-4 ether table (`bitAtNat etherBits28 (4 * (j % 7) + (φ % 4)) = ether j φ`). -/
def etherBits28 : Nat := nat_lit 0x88cab6c

private theorem etherBits28_fin :
    ∀ (j : Fin 7) (φ : Fin 4),
      etherBits28.testBit (4 * j.val + φ.val) = ether j.val φ.val := by
  decide

private theorem etherBits28_spec (j φ : Nat) :
    bitAtNat etherBits28 (4 * (j % 7) + (φ % 4)) = ether j φ := by
  rw [bitAtNat_eq]
  have h := etherBits28_fin ⟨j % 7, Nat.mod_lt _ (by decide)⟩ ⟨φ % 4, Nat.mod_lt _ (by decide)⟩
  rw [h]
  exact ether_congr (Nat.mod_mod j 7) (Nat.mod_mod φ 4)

/-- Computes `2 ^ k` by shifting `1` left by `k`. -/
def shl1P4 (k : Nat) : Nat :=
  Nat.shiftLeft (nat_lit 1) k

/-- All-ones bitmask `2 ^ n - 1` of width `n`. -/
def onesMaskP4 (n : Nat) : Nat :=
  Nat.sub (Nat.shiftLeft (nat_lit 1) n) (nat_lit 1)

theorem onesMaskP4_bit (n m : Nat) :
    (onesMaskP4 n).testBit m = decide (m < n) := by
  unfold onesMaskP4
  change (1 <<< n - 1).testBit m = decide (m < n)
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

/-- Extracts `n` spatial cells of lane `mask` from a stride-`M` packed `Nat` word `cur`. -/
def laneWin (M mask : Nat) : Nat → Nat → List Bool
  | _, 0 => []
  | cur, n + 1 => cur.testBit mask :: laneWin M mask (Nat.shiftRight cur M) n

theorem laneWin_length (M mask : Nat) : ∀ (n cur : Nat), (laneWin M mask cur n).length = n
  | 0, _ => rfl
  | n + 1, cur => by simp [laneWin, laneWin_length M mask n]

private theorem shr_shr_eq (cur a b : Nat) :
    Nat.shiftRight (Nat.shiftRight cur a) b = Nat.shiftRight cur (a + b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((cur >>> a) >>> b).testBit i = (cur >>> (a + b)).testBit i
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_assoc]

theorem laneWin_append (M mask : Nat) : ∀ (a b cur : Nat),
    laneWin M mask cur (a + b) =
      laneWin M mask cur a ++ laneWin M mask (Nat.shiftRight cur (M * a)) b
  | 0, b, cur => by
    have h0 : Nat.shiftRight cur (M * 0) = cur := by
      rw [Nat.mul_zero]; change cur >>> 0 = cur; exact Nat.shiftRight_zero
    rw [Nat.zero_add, h0]; rfl
  | a + 1, b, cur => by
    rw [Nat.succ_add, laneWin, laneWin, List.cons_append,
        laneWin_append M mask a b (Nat.shiftRight cur M),
        shr_shr_eq cur M (M * a),
        show M + M * a = M * (a + 1) by rw [Nat.mul_succ]; omega]

theorem laneWin_take_le (M mask : Nat) {W₀ W₁ : Nat} (hle : W₀ ≤ W₁) (cur : Nat) :
    (laneWin M mask cur W₁).take W₀ = laneWin M mask cur W₀ := by
  rw [show W₁ = W₀ + (W₁ - W₀) by omega, laneWin_append M mask W₀ (W₁ - W₀) cur]
  exact take_prefix_eq _ _ W₀ (laneWin_length M mask W₀ cur)

theorem laneWin_getD (M mask : Nat) : ∀ (n cur i : Nat), i < n →
    (laneWin M mask cur n).getD i false = cur.testBit (M * i + mask)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, cur, 0, _ => by rw [Nat.mul_zero, Nat.zero_add]; rfl
  | n + 1, cur, i + 1, hi => by
    show (laneWin M mask (Nat.shiftRight cur M) n).getD i false = cur.testBit (M * (i + 1) + mask)
    rw [laneWin_getD M mask n (Nat.shiftRight cur M) i (by omega)]
    change (cur >>> M).testBit (M * i + mask) = _
    rw [Nat.testBit_shiftRight, show M + (M * i + mask) = M * (i + 1) + mask by rw [Nat.mul_succ]; omega]

private theorem laneWin_land_onesMask {M mask B : Nat} (hm : mask < M) (cur : Nat) :
    ∀ {n : Nat}, n ≤ B →
      laneWin M mask (Nat.land cur (onesMaskP4 (M * B))) n = laneWin M mask cur n
  | 0, _ => rfl
  | n + 1, hle => by
    apply List.ext_getElem
    · rw [laneWin_length, laneWin_length]
    · intro i h1 h2
      have hi : i < n + 1 := by rw [laneWin_length] at h2; exact h2
      have hd1 := laneWin_getD M mask (n + 1) (Nat.land cur (onesMaskP4 (M * B))) i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hd1
      have hd2 := laneWin_getD M mask (n + 1) cur i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hd2
      rw [hd1, hd2]
      change (cur &&& onesMaskP4 (M * B)).testBit (M * i + mask) = _
      have hlt : M * i + mask < M * B := by
        have h1' : M * (i + 1) ≤ M * B := Nat.mul_le_mul_left M (by omega)
        rw [Nat.mul_succ] at h1'; omega
      rw [Nat.testBit_and, onesMaskP4_bit, decide_eq_true hlt, Bool.and_true]

/-- Simultaneous one-step Rule 30 update across all `M` lanes and all spatial positions inside a
single stride-`M` `Nat` word `cur`. -/
noncomputable def stepPlanesNat (M allM : Nat) (c0 : Bool) (cur : Nat) : Nat :=
  let c0Mask := Bool.rec (nat_lit 0) allM c0
  let left := Nat.lor (Nat.shiftLeft cur M) c0Mask
  let right := Nat.shiftRight cur M
  Nat.xor left (Nat.lor cur right)

private theorem stepPlanesNat_bit {M mask : Nat} (hm : mask < M) (c0 : Bool) (cur i : Nat) :
    (stepPlanesNat M (onesMaskP4 M) c0 cur).testBit (M * i + mask) =
      rule (if i = 0 then c0 else cur.testBit (M * (i - 1) + mask))
           (cur.testBit (M * i + mask))
           (cur.testBit (M * (i + 1) + mask)) := by
  unfold stepPlanesNat
  let c0Mask := Bool.rec (motive := fun _ => Nat) 0 (onesMaskP4 M) c0
  let left := Nat.lor (Nat.shiftLeft cur M) c0Mask
  let right := Nat.shiftRight cur M
  change (left ^^^ (cur ||| right)).testBit (M * i + mask) = _
  rw [Nat.testBit_xor, Nat.testBit_or]
  have hright : right.testBit (M * i + mask) = cur.testBit (M * (i + 1) + mask) := by
    change (cur >>> M).testBit (M * i + mask) = _
    rw [Nat.testBit_shiftRight, show M + (M * i + mask) = M * (i + 1) + mask by rw [Nat.mul_succ]; omega]
  have hleft : left.testBit (M * i + mask) =
      (if i = 0 then c0 else cur.testBit (M * (i - 1) + mask)) := by
    change ((cur <<< M) ||| c0Mask).testBit (M * i + mask) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add]
      rw [decide_eq_false (show ¬ (M ≤ mask) by omega), Bool.false_and, Bool.false_or]
      dsimp [c0Mask]
      cases c0
      · simp
      · dsimp only; rw [onesMaskP4_bit]; exact decide_eq_true hm
    | succ j =>
      simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, show j + 1 - 1 = j by omega]
      have hge : M ≤ M * (j + 1) + mask := by rw [Nat.mul_succ]; omega
      have hsub : M * (j + 1) + mask - M = M * j + mask := by rw [Nat.mul_succ]; omega
      have hc0_hi : c0Mask.testBit (M * (j + 1) + mask) = false := by
        dsimp [c0Mask]
        cases c0
        · simp
        · dsimp only; rw [onesMaskP4_bit]; exact decide_eq_false (by omega)
      rw [decide_eq_true hge, Bool.true_and, hsub, hc0_hi, Bool.or_false]
  rw [hleft, hright]
  rfl

private theorem lin3_length_cons2 : ∀ (a b : Bool) (xs : List Bool),
    (lin3 (a :: b :: xs)).length = xs.length
  | _, _, [] => rfl
  | _, b, c :: tl => by simp [lin3, lin3_length_cons2 b c tl]

private theorem lin3_getD : ∀ (xs : List Bool) (i : Nat),
    i + 2 < xs.length →
    (lin3 xs).getD i false = rule (xs.getD i false) (xs.getD (i + 1) false) (xs.getD (i + 2) false)
  | a :: b :: c :: tl, 0, _ => rfl
  | a :: b :: c :: tl, i + 1, hi =>
    lin3_getD (b :: c :: tl) i (by simp at hi ⊢; omega)
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | [_, _], _, hi => by simp at hi; omega

/-- Stride-`M` single-integer `stepPlanesNat` commutes with `laneWin M mask` and `lin3` across all
window lengths `n` and all lanes `mask < M`. -/
theorem lin3_laneWin {M mask : Nat} (hm : mask < M) (n : Nat) (c0 : Bool) (cur : Nat) :
    lin3 (c0 :: laneWin M mask cur (n + 1)) =
      laneWin M mask (stepPlanesNat M (onesMaskP4 M) c0 cur) n := by
  apply List.ext_getElem
  · rw [laneWin, lin3_length_cons2, laneWin_length, laneWin_length]
  · intro i h1 h2
    have hi : i < n := by rw [laneWin_length] at h2; exact h2
    have hd_rhs := laneWin_getD M mask n (stepPlanesNat M (onesMaskP4 M) c0 cur) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hd_rhs
    have hlen_in : (c0 :: laneWin M mask cur (n + 1)).length = n + 2 := by
      simp [laneWin_length]
    have hd_lhs := lin3_getD (c0 :: laneWin M mask cur (n + 1)) i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hd_lhs
    rw [hd_lhs, hd_rhs, stepPlanesNat_bit hm c0 cur i]
    have hg1 : (c0 :: laneWin M mask cur (n + 1)).getD (i + 1) false = cur.testBit (M * i + mask) := by
      show (laneWin M mask cur (n + 1)).getD i false = _
      exact laneWin_getD M mask (n + 1) cur i (by omega)
    have hg2 : (c0 :: laneWin M mask cur (n + 1)).getD (i + 2) false = cur.testBit (M * (i + 1) + mask) := by
      show (laneWin M mask cur (n + 1)).getD (i + 1) false = _
      exact laneWin_getD M mask (n + 1) cur (i + 1) (by omega)
    rw [hg1, hg2]
    cases i with
    | zero => rfl
    | succ j =>
      simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, show j + 1 - 1 = j by omega]
      have hg0 : (c0 :: laneWin M mask cur (n + 1)).getD (j + 1) false = cur.testBit (M * j + mask) := by
        show (laneWin M mask cur (n + 1)).getD j false = _
        exact laneWin_getD M mask (n + 1) cur j (by omega)
      rw [hg0]

/-- Tail-recursive `n`-tick stride-`M` causal-window runner verifying `coneMaskOK` across all
`M` lanes simultaneously using integer primitives. -/
noncomputable def coneRunPlanesNat (M allM j0Mod7 s : Nat) :
    Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, cur, k => k cur
  | n + 1, step, cur, k =>
    let f := Nat.mod (Nat.add step s) (nat_lit 4)
    let e0 := bitAtNat etherBits28 (Nat.add (Nat.mul (nat_lit 4) j0Mod7) f)
    let e1 := bitAtNat etherBits28
      (Nat.add (Nat.mul (nat_lit 4) (Nat.mod (Nat.add j0Mod7 (nat_lit 1)) (nat_lit 7))) f)
    let col1Target := Bool.rec (nat_lit 0) allM e1
    let ok := borP4 e0 (Nat.beq (Nat.land cur allM) col1Target)
    Bool.rec false
      (letBoxP4 (stepPlanesNat M allM e0 cur) fun nxt =>
        coneRunPlanesNat M allM j0Mod7 s n (Nat.add step (nat_lit 1)) nxt k)
      ok

/-- Soundness of `coneRunPlanesNat` across all lanes `mask < M` uniformly for all `W ≥ 2`. -/
theorem coneRunPlanesNat_sound {w : List Bool} {j0 s M mask : Nat}
    (hal : aligned w j0 s = true) (hm : mask < M) (k : Nat → Bool) :
    ∀ (n step cur : Nat),
      coneRunPlanesNat M (onesMaskP4 M) (j0 % 7) s n step cur k = true →
      ∃ curEnd : Nat,
        k curEnd = true ∧
        ∀ W : Nat, 2 ≤ W →
          coneMaskOK j0 s w n step (laneWin M mask cur (W + n)) = true ∧
          coneIter w step n (laneWin M mask cur (W + n)) = laneWin M mask curEnd W
  | 0, _, cur, h => ⟨cur, h, fun _ _ => ⟨rfl, rfl⟩⟩
  | n + 1, step, cur, h => by
    unfold coneRunPlanesNat at h
    let f := (step + s) % 4
    have he0 : bitAtNat etherBits28 (4 * (j0 % 7) + f) = ether (j0 % 7) f := by
      have hs := etherBits28_spec (j0 % 7) (step + s)
      rw [Nat.mod_mod] at hs
      exact hs.trans (ether_congr rfl (Nat.mod_mod (step + s) 4).symm)
    have he1 : bitAtNat etherBits28 (4 * ((j0 % 7 + 1) % 7) + f) = ether (j0 % 7 + 1) f :=
      (etherBits28_spec (j0 % 7 + 1) (step + s)).trans
        (ether_congr rfl (Nat.mod_mod (step + s) 4).symm)
    let e0 := bitAtNat etherBits28 (4 * (j0 % 7) + f)
    let e1 := bitAtNat etherBits28 (4 * ((j0 % 7 + 1) % 7) + f)
    let col1Target := Bool.rec (motive := fun _ => Nat) 0 (onesMaskP4 M) e1
    let ok := borP4 e0 (Nat.beq (Nat.land cur (onesMaskP4 M)) col1Target)
    change Bool.rec false
      (letBoxP4 (stepPlanesNat M (onesMaskP4 M) e0 cur) fun nxt =>
        coneRunPlanesNat M (onesMaskP4 M) (j0 % 7) s n (step + 1) nxt k) ok = true at h
    cases hok : ok
    · rw [hok] at h; cases h
    · rw [hok] at h; dsimp only at h
      rw [letBoxP4_eq] at h
      have hc0 : e0 = wordAt w step := by
        dsimp [e0]
        rw [he0]
        have hal_s := Rule30Ether.aligned_spec hal step
        have hcong : ether (j0 % 7) f = ether j0 (step + s) :=
          ether_congr (Nat.mod_mod j0 7) (Nat.mod_mod (step + s) 4)
        exact hcong.trans hal_s
      rw [hc0] at h
      obtain ⟨curEnd, hk, ihW⟩ :=
        coneRunPlanesNat_sound hal hm k n (step + 1)
          (stepPlanesNat M (onesMaskP4 M) (wordAt w step) cur) h
      refine ⟨curEnd, hk, fun W hW => ?_⟩
      obtain ⟨hmask_tl, hiter_tl⟩ := ihW W hW
      have hlin : lin3 (wordAt w step :: laneWin M mask cur (W + (n + 1))) =
          laneWin M mask (stepPlanesNat M (onesMaskP4 M) (wordAt w step) cur) (W + n) := by
        rw [show W + (n + 1) = (W + n) + 1 by omega]
        exact lin3_laneWin hm (W + n) (wordAt w step) cur
      rw [← hlin] at hmask_tl hiter_tl
      have hok_or : (e0 || Nat.beq (Nat.land cur (onesMaskP4 M)) col1Target) = true := by
        rw [← borP4_eq]; exact hok
      have hok_m : (ether (j0 % 7) ((step + s) % 4) ||
          ((laneWin M mask cur (W + (n + 1))).headD false ==
            ether (j0 % 7 + 1) ((step + s) % 4))) = true := by
        rw [Bool.or_eq_true] at hok_or ⊢
        rcases hok_or with he0_true | hcol1
        · left; dsimp [e0] at he0_true; rwa [he0] at he0_true
        · right
          have heq_land := Nat.eq_of_beq_eq_true hcol1
          have hbit := congrArg (fun z : Nat => z.testBit mask) heq_land
          change (cur &&& onesMaskP4 M).testBit mask = col1Target.testBit mask at hbit
          rw [Nat.testBit_and, onesMaskP4_bit, decide_eq_true hm, Bool.and_true] at hbit
          have hhd : (laneWin M mask cur (W + (n + 1))).headD false = cur.testBit mask := by
            rw [show W + (n + 1) = (W + n) + 1 by omega]; rfl
          rw [hhd, beq_iff_eq, hbit]
          dsimp [col1Target]
          cases he1_val : e1
          · dsimp only
            rw [Nat.zero_testBit, ← he1]
            dsimp [e1] at he1_val
            exact he1_val.symm
          · dsimp only
            rw [onesMaskP4_bit, decide_eq_true hm, ← he1]
            dsimp [e1] at he1_val
            exact he1_val.symm
      refine ⟨?_, hiter_tl⟩
      unfold coneMaskOK
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [laneWin_length]
      exact ⟨⟨by omega, hok_m⟩, hmask_tl⟩


/-! ### Section 3: Seven-Residue Stride-`7 * 2 ^ K` Initializer and Compact Wall-Code Matcher -/

/-- Repeats a `sh`-bit pattern `2 ^ n` times by iterated doubling shifts. -/
noncomputable def repPow2P4 : Nat → Nat → Nat → Nat
  | 0, _, pat => pat
  | n + 1, sh, pat =>
    letBoxP4 (Nat.lor pat (Nat.shiftLeft pat sh)) fun p2 => repPow2P4 n (Nat.mul (nat_lit 2) sh) p2

/-- Builds the `2 ^ K`-bit plane carrying bit `b` of the lane index. -/
noncomputable def mkMaskBitPlaneP4 (K b : Nat) : Nat :=
  let w := shl1P4 b
  letBoxP4 (Nat.shiftLeft (onesMaskP4 w) w) fun pat =>
    repPow2P4 (Nat.sub K (Nat.add b (nat_lit 1))) (Nat.mul (nat_lit 2) w) pat

private theorem shl1P4_eq (k : Nat) : shl1P4 k = 2 ^ k := by
  unfold shl1P4; change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem testBit_add_pow2_succ_p4 (j q : Nat) :
    (j + 2 ^ (q + 1)).testBit q = j.testBit q := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.pow_succ, Nat.add_mul_div_left j 2 (Nat.two_pow_pos q), Nat.add_mod_right]

private theorem repPow2P4_bit (P : Nat → Bool) :
    ∀ (n sh pat : Nat),
      (∀ j, P (j + sh) = P j) →
      (∀ j, pat.testBit j = (decide (j < sh) && P j)) →
      ∀ i, (repPow2P4 n sh pat).testBit i = (decide (i < 2 ^ n * sh) && P i)
  | 0, sh, pat, _, hpat, i => by
    unfold repPow2P4; rw [Nat.pow_zero, Nat.one_mul]; exact hpat i
  | n + 1, sh, pat, hper, hpat, i => by
    unfold repPow2P4
    rw [letBoxP4_eq]
    change (repPow2P4 n (2 * sh) (Nat.lor pat (Nat.shiftLeft pat sh))).testBit i = _
    have hper2 : ∀ j, P (j + 2 * sh) = P j := fun j => by
      rw [show j + 2 * sh = (j + sh) + sh by omega, hper, hper]
    have hpat2 : ∀ j, (Nat.lor pat (Nat.shiftLeft pat sh)).testBit j =
        (decide (j < 2 * sh) && P j) := by
      intro j
      change (pat ||| (pat <<< sh)).testBit j = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, hpat j, hpat (j - sh)]
      by_cases hj1 : j < sh
      · simp [hj1, show ¬ sh ≤ j by omega, show j < 2 * sh by omega]
      · by_cases hj2 : j < 2 * sh
        · have heq : P (j - sh) = P j := by
            have h := hper (j - sh)
            rw [show j - sh + sh = j by omega] at h
            exact h.symm
          rw [← heq]
          simp [hj1, hj2, show sh ≤ j by omega, show j - sh < sh by omega]
        · simp [hj1, hj2, show ¬ j - sh < sh by omega]
    rw [repPow2P4_bit P n (2 * sh) _ hper2 hpat2 i,
        show 2 ^ n * (2 * sh) = 2 ^ (n + 1) * sh by rw [Nat.pow_succ, Nat.mul_assoc]]

private theorem mkMaskBitPlaneP4_bit {K b : Nat} (hb : b < K) (m : Nat) :
    (mkMaskBitPlaneP4 K b).testBit m = (decide (m < 2 ^ K) && m.testBit b) := by
  unfold mkMaskBitPlaneP4
  rw [letBoxP4_eq, shl1P4_eq]
  change (repPow2P4 (K - (b + 1)) (2 * 2 ^ b) (Nat.shiftLeft (onesMaskP4 (2 ^ b)) (2 ^ b))).testBit m = _
  rw [show 2 * 2 ^ b = 2 ^ (b + 1) by rw [Nat.pow_succ]; omega]
  have hbase : ∀ j, (Nat.shiftLeft (onesMaskP4 (2 ^ b)) (2 ^ b)).testBit j =
      (decide (j < 2 ^ (b + 1)) && j.testBit b) := by
    intro j
    change ((onesMaskP4 (2 ^ b)) <<< (2 ^ b)).testBit j = _
    rw [Nat.testBit_shiftLeft, onesMaskP4_bit, Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    by_cases hj1 : j < 2 ^ b
    · rw [Nat.div_eq_of_lt hj1]
      simp [show ¬ 2 ^ b ≤ j by omega, show j < 2 ^ (b + 1) by rw [Nat.pow_succ]; omega]
    · by_cases hj2 : j < 2 ^ (b + 1)
      · have hsub : j - 2 ^ b < 2 ^ b := by rw [Nat.pow_succ] at hj2; omega
        have hdiv : j / 2 ^ b = 1 := by
          rw [show j = (j - 2 ^ b) + 2 ^ b * 1 by omega,
              Nat.add_mul_div_left _ 1 hpos, Nat.div_eq_of_lt hsub]
        rw [hdiv]
        simp [show 2 ^ b ≤ j by omega, hsub, hj2]
      · have hnsub : ¬ (j - 2 ^ b < 2 ^ b) := by rw [Nat.pow_succ] at hj2; omega
        simp [show 2 ^ b ≤ j by omega, hnsub, hj2]
  rw [repPow2P4_bit (fun j => j.testBit b) (K - (b + 1)) (2 ^ (b + 1)) _
        (fun j => testBit_add_pow2_succ_p4 j b) hbase m,
      ← Nat.pow_add, show (K - (b + 1)) + (b + 1) = K by omega]

/-- Selects the `r`-th `N`-lane residue block inside a packed multi-residue word. -/
def sliceMaskP4 (N r : Nat) : Nat :=
  Nat.shiftLeft (onesMaskP4 N) (Nat.mul N r)

private theorem sliceMaskP4_bit {N mask : Nat} (hm : mask < N) (r' r : Nat) :
    (sliceMaskP4 N r').testBit (N * r + mask) = decide (r' = r) := by
  unfold sliceMaskP4
  change ((onesMaskP4 N) <<< (N * r')).testBit (N * r + mask) = decide (r' = r)
  rw [Nat.testBit_shiftLeft, onesMaskP4_bit]
  by_cases hrr : r' = r
  · subst hrr
    simp [show N * r' ≤ N * r' + mask by omega, hm]
  · by_cases hlt : r < r'
    · have hle : N * (r + 1) ≤ N * r' := Nat.mul_le_mul_left N (by omega)
      have hnle : ¬ (N * r' ≤ N * r + mask) := by rw [Nat.mul_succ] at hle; omega
      simp [hnle, hrr]
    · have hle : N * (r' + 1) ≤ N * r := Nat.mul_le_mul_left N (by omega)
      have hge : N * r' ≤ N * r + mask := by rw [Nat.mul_succ] at hle; omega
      have hnsub : ¬ (N * r + mask - N * r' < N) := by rw [Nat.mul_succ] at hle; omega
      simp [hge, hnsub, hrr]

/-- Populates `n` pure-ether columns across the lanes selected by `slMask`. -/
noncomputable def buildEtherSliceNat (M slMask j0 s : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let cellVal := bitAtNat etherBits28
      (Nat.add (Nat.mul (nat_lit 4) (Nat.mod (Nat.add j0 (Nat.add i (nat_lit 1))) (nat_lit 7)))
               (Nat.mod s (nat_lit 4)))
    let blk := Bool.rec (nat_lit 0) (Nat.shiftLeft slMask (Nat.mul M i)) cellVal
    buildEtherSliceNat M slMask j0 s i (Nat.lor acc blk)

private theorem buildEtherSliceNat_bit {M lane : Nat} (hl : lane < M)
    (slMask : Nat) (hsl_hi : ∀ j : Nat, M ≤ j → slMask.testBit j = false) (j0 s : Nat) :
    ∀ (n acc i : Nat),
      (i < n → slMask.testBit lane = true → acc.testBit (M * i + lane) = false) →
      (buildEtherSliceNat M slMask j0 s n acc).testBit (M * i + lane) =
        if i < n ∧ slMask.testBit lane = true then ether (j0 + (i + 1)) s
        else acc.testBit (M * i + lane)
  | 0, acc, i, _ => by
    unfold buildEtherSliceNat
    simp only [show ¬ (i < 0) by omega, false_and, ↓reduceIte]
  | n + 1, acc, i, hacc => by
    unfold buildEtherSliceNat
    have hcell : bitAtNat etherBits28 (4 * ((j0 + (n + 1)) % 7) + (s % 4)) =
        ether (j0 + (n + 1)) s := etherBits28_spec (j0 + (n + 1)) s
    let cellVal := bitAtNat etherBits28 (4 * ((j0 + (n + 1)) % 7) + (s % 4))
    let blk := Bool.rec (motive := fun _ => Nat) 0 (Nat.shiftLeft slMask (M * n)) cellVal
    let nxt := Nat.lor acc blk
    change (buildEtherSliceNat M slMask j0 s n nxt).testBit (M * i + lane) = _
    have hblk_bit : blk.testBit (M * i + lane) =
        (cellVal && slMask.testBit lane && decide (i = n)) := by
      dsimp [blk]
      cases hc : cellVal
      · simp
      · dsimp only
        change (slMask <<< (M * n)).testBit (M * i + lane) = _
        rw [Nat.testBit_shiftLeft]
        by_cases hkn : i = n
        · subst hkn
          have hsub : M * i + lane - M * i = lane := by omega
          rw [decide_eq_true (show M * i ≤ M * i + lane by omega), hsub]
          simp
        · by_cases hlt : i < n
          · have hle : M * (i + 1) ≤ M * n := Nat.mul_le_mul_left M (by omega)
            have hnle : ¬ (M * n ≤ M * i + lane) := by rw [Nat.mul_succ] at hle; omega
            simp [hnle, hkn]
          · have hle : M * (n + 1) ≤ M * i := Nat.mul_le_mul_left M (by omega)
            have hge : M * n ≤ M * i + lane := by rw [Nat.mul_succ] at hle; omega
            have hhi : M ≤ M * i + lane - M * n := by rw [Nat.mul_succ] at hle; omega
            rw [decide_eq_true hge, hsl_hi _ hhi]
            simp [hkn]
    have hnxt_bit : nxt.testBit (M * i + lane) =
        (acc.testBit (M * i + lane) || (cellVal && slMask.testBit lane && decide (i = n))) := by
      change (acc ||| blk).testBit (M * i + lane) = _; rw [Nat.testBit_or, hblk_bit]
    rw [buildEtherSliceNat_bit hl slMask hsl_hi j0 s n nxt i (fun hin hsl => by
          rw [hnxt_bit, hacc (by omega) hsl]; simp [show i ≠ n by omega])]
    by_cases hsl : slMask.testBit lane = true
    · by_cases hin : i < n
      · simp [hin, hsl, show i < n + 1 by omega]
      · by_cases heq : i = n
        · subst heq
          rw [hnxt_bit, hacc (by omega) hsl]
          dsimp [cellVal]; rw [hcell]
          simp [hsl]
        · rw [hnxt_bit]
          simp [hin, hsl, heq, show ¬ (i < n + 1) by omega]
    · rw [hnxt_bit]
      cases hval : slMask.testBit lane
      · simp
      · exact False.elim (hsl hval)

/-- Populates the `K`-bit outer suffix across residue block `r` starting at offset `L0`. -/
noncomputable def buildSuffixSliceNat (K M N r L0 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc =>
    let bp := mkMaskBitPlaneP4 K b
    let blk := Nat.shiftLeft bp (Nat.add (Nat.mul M (Nat.add L0 b)) (Nat.mul N r))
    buildSuffixSliceNat K M N r L0 b (Nat.lor acc blk)

private theorem buildSuffixSliceNat_bit {K mask r₀ r : Nat}
    (hm : mask < 2 ^ K) (hr₀ : r₀ < 7) (hr : r < 7) (L0 : Nat) :
    ∀ (n : Nat), n ≤ K → ∀ (acc i : Nat),
      (r = r₀ → L0 ≤ i → i < L0 + n →
        acc.testBit ((7 * 2 ^ K) * i + (2 ^ K * r₀ + mask)) = false) →
      (buildSuffixSliceNat K (7 * 2 ^ K) (2 ^ K) r L0 n acc).testBit
          ((7 * 2 ^ K) * i + (2 ^ K * r₀ + mask)) =
        if r = r₀ ∧ L0 ≤ i ∧ i < L0 + n then mask.testBit (i - L0)
        else acc.testBit ((7 * 2 ^ K) * i + (2 ^ K * r₀ + mask))
  | 0, _, acc, i, _ => by
    unfold buildSuffixSliceNat
    simp only [Nat.add_zero, show ¬ (r = r₀ ∧ L0 ≤ i ∧ i < L0) by omega, ↓reduceIte]
  | b + 1, hb1, acc, i, hacc => by
    unfold buildSuffixSliceNat
    have hbK : b < K := by omega
    let N := 2 ^ K
    let M := 7 * N
    let lane := N * r₀ + mask
    have hlane_lt : lane < M := by
      dsimp [lane, M]
      have h1 : N * (r₀ + 1) ≤ N * 7 := Nat.mul_le_mul_left N (by omega)
      rw [Nat.mul_succ, Nat.mul_comm N 7] at h1
      dsimp [N] at h1 ⊢; omega
    let bp := mkMaskBitPlaneP4 K b
    let blk := Nat.shiftLeft bp (M * (L0 + b) + N * r)
    let nxt := Nat.lor acc blk
    change (buildSuffixSliceNat K M N r L0 b nxt).testBit (M * i + lane) = _
    have hblk_bit : blk.testBit (M * i + lane) =
        (mask.testBit b && decide (r = r₀) && decide (i = L0 + b)) := by
      change (bp <<< (M * (L0 + b) + N * r)).testBit (M * i + lane) = _
      rw [Nat.testBit_shiftLeft]
      by_cases hkeq : i = L0 + b
      · subst hkeq
        by_cases hrr : r = r₀
        · subst hrr
          have hge : M * (L0 + b) + N * r ≤ M * (L0 + b) + lane := by dsimp [lane]; omega
          have hsub : M * (L0 + b) + lane - (M * (L0 + b) + N * r) = mask := by dsimp [lane]; omega
          rw [decide_eq_true hge, Bool.true_and, hsub]
          dsimp [bp]; rw [mkMaskBitPlaneP4_bit hbK mask]
          simp [hm]
        · by_cases hlt : r₀ < r
          · have hle : N * (r₀ + 1) ≤ N * r := Nat.mul_le_mul_left N (by omega)
            have hnle : ¬ (M * (L0 + b) + N * r ≤ M * (L0 + b) + lane) := by
              rw [Nat.mul_succ] at hle; dsimp [lane, N] at hle ⊢; omega
            simp [hnle, hrr]
          · have hle : N * (r + 1) ≤ N * r₀ := Nat.mul_le_mul_left N (by omega)
            have hge : M * (L0 + b) + N * r ≤ M * (L0 + b) + lane := by
              rw [Nat.mul_succ] at hle; dsimp [lane]; omega
            have hnsub : ¬ (M * (L0 + b) + lane - (M * (L0 + b) + N * r) < 2 ^ K) := by
              rw [Nat.mul_succ] at hle; dsimp [lane, N] at hle ⊢; omega
            dsimp [bp]; rw [mkMaskBitPlaneP4_bit hbK]
            simp [hge, hnsub, hrr]
      · by_cases hlt : i < L0 + b
        · have hle : M * (i + 1) ≤ M * (L0 + b) := Nat.mul_le_mul_left M (by omega)
          have hnle : ¬ (M * (L0 + b) + N * r ≤ M * i + lane) := by
            rw [Nat.mul_succ] at hle; omega
          simp [hnle, hkeq]
        · have hle : M * (L0 + b + 1) ≤ M * i := Nat.mul_le_mul_left M (by omega)
          have hr_bound : N * r + N ≤ M := by
            dsimp [M]; rw [Nat.mul_comm 7 N, ← Nat.mul_succ]
            exact Nat.mul_le_mul_left N (by omega)
          have hge : M * (L0 + b) + N * r ≤ M * i + lane := by
            rw [Nat.mul_succ] at hle; omega
          have hnsub : ¬ (M * i + lane - (M * (L0 + b) + N * r) < 2 ^ K) := by
            rw [Nat.mul_succ] at hle; dsimp [N] at hr_bound ⊢; omega
          dsimp [bp]; rw [mkMaskBitPlaneP4_bit hbK]
          simp [hge, hnsub, hkeq]
    have hnxt_bit : nxt.testBit (M * i + lane) =
        (acc.testBit (M * i + lane) || (mask.testBit b && decide (r = r₀) && decide (i = L0 + b))) := by
      change (acc ||| blk).testBit (M * i + lane) = _; rw [Nat.testBit_or, hblk_bit]
    rw [buildSuffixSliceNat_bit hm hr₀ hr L0 b (by omega) nxt i (fun hrr hlo hhi => by
          dsimp [M, N, lane] at hnxt_bit
          rw [hnxt_bit, hacc hrr hlo (by omega)]; simp [show i ≠ L0 + b by omega])]
    dsimp [M, N, lane] at hnxt_bit
    by_cases hrr : r = r₀
    · subst hrr
      by_cases hlo : L0 ≤ i
      · by_cases hin : i < L0 + b
        · simp [hlo, hin, show i < L0 + (b + 1) by omega]
        · by_cases heq : i = L0 + b
          · subst heq
            rw [hnxt_bit, hacc rfl (by omega) (by omega)]
            simp [show L0 + b - L0 = b by omega]
          · rw [hnxt_bit]
            simp [hlo, hin, heq, show ¬ (i < L0 + (b + 1)) by omega]
      · rw [hnxt_bit]
        simp [hlo, show i ≠ L0 + b by omega]
    · rw [hnxt_bit]
      simp [hrr]

/-- Populates seven consecutive length residues `LBase .. LBase + 6` across `7 * 2 ^ K` lanes. -/
noncomputable def build7ResiduesInitP4 (j0 s LBase K M N : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
    let L0 := Nat.add LBase r
    letBoxP4 (sliceMaskP4 N r) fun sl =>
    let eth := buildEtherSliceNat M sl j0 s L0 acc
    letBoxP4 (buildSuffixSliceNat K M N r L0 K eth) fun suf =>
      build7ResiduesInitP4 j0 s LBase K M N r suf

/-- Packs all `7` modulo-7 length residues `LBase + r` (`r ∈ 0 .. 6`) and all `2 ^ K` perturbation
masks into a single stride-`7 * 2 ^ K` `Nat` word. -/
noncomputable def init7ResPlanesP4 (j0 s LBase K : Nat) : Nat :=
  let N := shl1P4 K
  let M := Nat.mul (nat_lit 7) N
  build7ResiduesInitP4 j0 s LBase K M N (nat_lit 7) (nat_lit 0)

private theorem build7ResiduesInitP4_bit {K mask r₀ : Nat}
    (hm : mask < 2 ^ K) (hr₀ : r₀ < 7) (j0 s LBase : Nat) :
    ∀ (cnt : Nat), cnt ≤ 7 → ∀ (acc i : Nat),
      (r₀ < cnt → acc.testBit ((7 * 2 ^ K) * i + (2 ^ K * r₀ + mask)) = false) →
      (build7ResiduesInitP4 j0 s LBase K (7 * 2 ^ K) (2 ^ K) cnt acc).testBit
          ((7 * 2 ^ K) * i + (2 ^ K * r₀ + mask)) =
        if r₀ < cnt then etherPerturbed j0 s (LBase + r₀) K mask (i + 1)
        else acc.testBit ((7 * 2 ^ K) * i + (2 ^ K * r₀ + mask))
  | 0, _, acc, i, _ => by
    unfold build7ResiduesInitP4
    simp only [show ¬ (r₀ < 0) by omega, ↓reduceIte]
  | r + 1, hr1, acc, i, hacc => by
    unfold build7ResiduesInitP4
    simp only [letBoxP4_eq]
    have hr7 : r < 7 := by omega
    let N := 2 ^ K
    let M := 7 * N
    let lane := N * r₀ + mask
    have hlane_lt : lane < M := by
      dsimp [lane, M]
      have h1 : N * (r₀ + 1) ≤ N * 7 := Nat.mul_le_mul_left N (by omega)
      rw [Nat.mul_succ, Nat.mul_comm N 7] at h1
      dsimp [N] at h1 ⊢; omega
    let sl := sliceMaskP4 N r
    have hsl_hi : ∀ j : Nat, M ≤ j → sl.testBit j = false := by
      intro j hj
      dsimp [sl]; unfold sliceMaskP4
      change ((onesMaskP4 N) <<< (N * r)).testBit j = false
      rw [Nat.testBit_shiftLeft, onesMaskP4_bit]
      have hr_bound : N * (r + 1) ≤ M := by
        dsimp [M]; rw [Nat.mul_comm 7 N]; exact Nat.mul_le_mul_left N hr1
      by_cases hge : N * r ≤ j
      · have hnsub : ¬ (j - N * r < N) := by rw [Nat.mul_succ] at hr_bound; omega
        simp [hge, hnsub]
      · simp [hge]
    have hsl_lane : sl.testBit lane = decide (r = r₀) := sliceMaskP4_bit hm r r₀
    let eth := buildEtherSliceNat M sl j0 s (LBase + r) acc
    have heth_i : eth.testBit (M * i + lane) =
        if i < LBase + r ∧ r = r₀ then ether (j0 + (i + 1)) s else acc.testBit (M * i + lane) := by
      dsimp [eth]
      rw [buildEtherSliceNat_bit hlane_lt sl hsl_hi j0 s (LBase + r) acc i
            (fun _ hsl => by
              rw [hsl_lane, decide_eq_true_eq] at hsl; subst hsl
              exact hacc (by omega))]
      by_cases hi1 : i < LBase + r <;> by_cases hrr : r = r₀ <;> simp [hsl_lane, hi1, hrr]
    let suf := buildSuffixSliceNat K M N r (LBase + r) K eth
    change (build7ResiduesInitP4 j0 s LBase K M N r suf).testBit (M * i + lane) = _
    have hsuf_i : suf.testBit (M * i + lane) =
        if r = r₀ then etherPerturbed j0 s (LBase + r₀) K mask (i + 1)
        else acc.testBit (M * i + lane) := by
      dsimp [suf, M, N, lane]
      rw [buildSuffixSliceNat_bit hm hr₀ hr7 (LBase + r) K (Nat.le_refl K) eth i
            (fun hrr hlo _ => by
              dsimp [M, N, lane] at heth_i
              rw [heth_i]
              simp only [show ¬ (i < LBase + r) by omega, false_and, ↓reduceIte]
              exact hacc (by omega))]
      dsimp [M, N, lane] at heth_i
      rw [heth_i]
      by_cases hrr : r = r₀
      · subst hrr
        unfold etherPerturbed
        by_cases hk1 : i < LBase + r
        · simp [hk1, show 1 ≤ i + 1 by omega, show i + 1 ≤ LBase + r by omega,
                show ¬ (LBase + r ≤ i) by omega]
        · by_cases hk2 : i < LBase + r + K
          · simp [hk2, show LBase + r ≤ i by omega, show ¬ (i + 1 ≤ LBase + r) by omega,
                  show LBase + r < i + 1 by omega, show i + 1 ≤ LBase + r + K by omega,
                  show i + 1 - (LBase + r) - 1 = i - (LBase + r) by omega]
          · rw [hacc (by omega)]
            simp [hk1, hk2, show ¬ (i + 1 ≤ LBase + r) by omega,
                  show ¬ (i + 1 ≤ LBase + r + K) by omega]
      · simp [hrr]
    rw [build7ResiduesInitP4_bit hm hr₀ j0 s LBase r (by omega) suf i (fun hrlt => by
          dsimp [M, N, lane] at hsuf_i
          rw [hsuf_i]
          simp only [show r ≠ r₀ by omega, ↓reduceIte]
          exact hacc (by omega))]
    dsimp [M, N, lane] at hsuf_i
    by_cases hrlt : r₀ < r
    · simp [hrlt, show r₀ < r + 1 by omega]
    · by_cases hrr : r = r₀
      · subst hrr
        rw [hsuf_i]
        simp
      · rw [hsuf_i]
        simp [hrlt, hrr, show ¬ (r₀ < r + 1) by omega]

theorem laneWin_init7ResPlanesP4 (w : List Bool) (j0 s LBase K W : Nat) {r mask : Nat}
    (hr : r < 7) (hm : mask < 2 ^ K) :
    laneWin (7 * 2 ^ K) (2 ^ K * r + mask) (init7ResPlanesP4 j0 s LBase K) W =
      winDrv w W (etherPerturbed j0 s (LBase + r) K mask) 0 := by
  unfold init7ResPlanesP4
  rw [shl1P4_eq]
  change laneWin (7 * 2 ^ K) (2 ^ K * r + mask)
      (build7ResiduesInitP4 j0 s LBase K (7 * 2 ^ K) (2 ^ K) 7 0) W =
    winDrv w W (etherPerturbed j0 s (LBase + r) K mask) 0
  apply List.ext_getElem
  · rw [laneWin_length, winDrv_length]
  · intro i h1 h2
    have hi : i < W := by rw [winDrv_length] at h2; exact h2
    have hd_lhs := laneWin_getD (7 * 2 ^ K) (2 ^ K * r + mask) W
      (build7ResiduesInitP4 j0 s LBase K (7 * 2 ^ K) (2 ^ K) 7 0) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hd_lhs
    have hd_rhs := winDrv_getD w W (etherPerturbed j0 s (LBase + r) K mask) 0 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hd_rhs
    rw [hd_lhs, hd_rhs, drv_init _ _ _ (by omega),
        build7ResiduesInitP4_bit hm hr j0 s LBase 7 (Nat.le_refl 7) 0 i (fun _ => Nat.zero_testBit _)]
    simp [hr]

/-- Fast `bitAtNat`-based ether-row builder equivalent to `etherRow j0 (φ % 4) cnt`. -/
def etherRowFastAuxP4 (j0 fMod4 : Nat) : Nat → Nat → List Bool
  | 0, _ => []
  | cnt + 1, off =>
    bitAtNat etherBits28
      (Nat.add (Nat.mul (nat_lit 4) (Nat.mod (Nat.add j0 (Nat.add off (nat_lit 1))) (nat_lit 7))) fMod4) ::
      etherRowFastAuxP4 j0 fMod4 cnt (Nat.add off (nat_lit 1))

private theorem etherRowFastAuxP4_eq (j0 φ : Nat) :
    ∀ (cnt off : Nat),
      etherRowFastAuxP4 j0 (φ % 4) cnt off =
        seg (fun i => ether (j0 + off + (i + 1)) (φ % 4)) cnt
  | 0, _ => rfl
  | cnt + 1, off => by
    unfold etherRowFastAuxP4 seg
    have hhd : bitAtNat etherBits28 (4 * ((j0 + (off + 1)) % 7) + (φ % 4)) =
        ether (j0 + off + 1) (φ % 4) := by
      have hs := etherBits28_spec (j0 + (off + 1)) (φ % 4)
      rw [Nat.mod_mod] at hs
      exact hs.trans (ether_congr (by omega) rfl)
    change bitAtNat etherBits28 (4 * ((j0 + (off + 1)) % 7) + (φ % 4)) ::
        etherRowFastAuxP4 j0 (φ % 4) cnt (off + 1) = _
    rw [hhd, Nat.add_zero, etherRowFastAuxP4_eq j0 φ cnt (off + 1)]
    congr 1
    apply Rule30Ether.seg_congr
    intro i _
    exact ether_congr (by omega) rfl

private theorem etherRowFast_eq_etherRow (j0 φ b : Nat) :
    etherRowFastAuxP4 j0 (φ % 4) b 0 = etherRow j0 (φ % 4) b := by
  rw [etherRowFastAuxP4_eq j0 φ b 0]
  unfold etherRow
  apply Rule30Ether.seg_congr
  intro i _
  rw [Nat.add_zero]

/-- Unpacks the low `n` bits of `code` as a `List Bool`. -/
def unpackBitsP4 : Nat → Nat → List Bool
  | _, 0 => []
  | code, n + 1 => bitAtNat code (nat_lit 0) :: unpackBitsP4 (Nat.shiftRight code (nat_lit 1)) n

private theorem unpackBitsP4_length : ∀ (code n : Nat), (unpackBitsP4 code n).length = n
  | _, 0 => rfl
  | code, n + 1 => by
    have ih := unpackBitsP4_length (Nat.shiftRight code 1) n
    unfold unpackBitsP4
    simp only [List.length_cons]
    exact congrArg (· + 1) ih

/-- Phase-indexed 13-bit integer codes of the 109 `wallStates` entries. -/
def wallCodesPhaseP4 : Nat → List Nat
  | 0 => [168, 4264, 2216, 6312, 1192, 5288, 7336, 424, 4520, 6568, 3496, 130, 4226,
          1154, 5250, 642, 4738, 2690, 6786, 1666, 5762, 3714, 7810, 386, 4482, 6530]
  | 1 => [710, 4806, 2758, 6854, 1734, 5830, 3782, 7878, 454, 4550, 6598, 6086, 4038,
          8134, 1197, 5293, 685, 4781, 6829, 3757, 429, 4525, 6573, 3501, 7597, 1965,
          6061, 4013, 8109]
  | 2 => [164, 4260, 2212, 6308, 1188, 5284, 676, 4772, 2724, 6820, 1700, 5796, 3748,
          7844, 6052, 4004, 8100, 106, 4202, 618, 4714, 2666, 6762, 1642, 5738, 3690, 7786]
  | 3 => [190, 4286, 702, 4798, 2750, 6846, 1726, 5822, 7870, 446, 4542, 6590, 3518,
          7614, 6078, 4030, 8126, 171, 4267, 6315, 939, 5035, 2987, 7083, 1963, 6059, 8107]
  | _ => []

private theorem wallCodesPhaseP4_fin_sound :
    ∀ (f : Fin 4),
      (wallCodesPhaseP4 f.val).all
        (fun c => decide ((f.val, unpackBitsP4 c 13) ∈ wallStates)) = true := by
  decide

private theorem wallCodesPhaseP4_mem {f c : Nat} (hf : f < 4)
    (hc : c ∈ wallCodesPhaseP4 f) :
    (f, unpackBitsP4 c 13) ∈ wallStates := by
  have hall := wallCodesPhaseP4_fin_sound ⟨f, hf⟩
  exact of_decide_eq_true (List.all_eq_true.1 hall c hc)

/-- Allocation-free multi-lane pattern matcher returning the `M`-bit mask of lanes matching `pat`
from bit offset `off` in `cur`. -/
noncomputable def matchListFast (M allM : Nat) : List Bool → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | b :: bs, cur, off, acc =>
    let cellM := Nat.land (Nat.shiftRight cur off) allM
    let hitM := Bool.rec (Nat.xor allM cellM) cellM b
    matchListFast M allM bs cur (Nat.add off M) (Nat.land acc hitM)

private theorem decide_cons_eq (a b : Bool) (xs ys : List Bool) :
    decide (a :: xs = b :: ys) = (decide (a = b) && decide (xs = ys)) := by
  by_cases h1 : a = b <;> by_cases h2 : xs = ys <;> simp [h1, h2]

private theorem matchListFast_bit {M mask : Nat} (hm : mask < M) (cur : Nat) :
    ∀ (pat : List Bool) (k acc : Nat),
      (matchListFast M (onesMaskP4 M) pat cur (M * k) acc).testBit mask =
        (acc.testBit mask && decide (laneWin M mask (Nat.shiftRight cur (M * k)) pat.length = pat))
  | [], _, acc => by simp [matchListFast, laneWin]
  | b :: bs, k, acc => by
    unfold matchListFast
    let curK := Nat.shiftRight cur (M * k)
    let cellM := Nat.land curK (onesMaskP4 M)
    let hitM := Bool.rec (motive := fun _ => Nat) (Nat.xor (onesMaskP4 M) cellM) cellM b
    have hoff : Nat.add (M * k) M = M * (k + 1) := by
      change M * k + M = M * (k + 1); rw [Nat.mul_succ]
    rw [hoff, matchListFast_bit hm cur bs (k + 1) (Nat.land acc hitM)]
    have hhit : hitM.testBit mask = decide (curK.testBit mask = b) := by
      have hcell : cellM.testBit mask = curK.testBit mask := by
        change (curK &&& onesMaskP4 M).testBit mask = _
        rw [Nat.testBit_and, onesMaskP4_bit, decide_eq_true hm, Bool.and_true]
      dsimp [hitM]
      cases b
      · dsimp only
        change (onesMaskP4 M ^^^ cellM).testBit mask = _
        rw [Nat.testBit_xor, onesMaskP4_bit, decide_eq_true hm, hcell]
        cases curK.testBit mask <;> rfl
      · dsimp only
        rw [hcell]
        cases curK.testBit mask <;> rfl
    have hacc_bit : (Nat.land acc hitM).testBit mask =
        (acc.testBit mask && decide (curK.testBit mask = b)) := by
      change (acc &&& hitM).testBit mask = _; rw [Nat.testBit_and, hhit]
    rw [hacc_bit]
    have hlw : laneWin M mask curK (b :: bs).length =
        curK.testBit mask :: laneWin M mask (Nat.shiftRight cur (M * (k + 1))) bs.length := by
      have hsh : Nat.shiftRight curK M = Nat.shiftRight cur (M * (k + 1)) :=
        (shr_shr_eq cur (M * k) M).trans (congrArg (Nat.shiftRight cur) hoff)
      show curK.testBit mask :: laneWin M mask (Nat.shiftRight curK M) bs.length = _
      rw [hsh]
    rw [hlw, decide_cons_eq, Bool.and_assoc]

/-- Accumulates multi-lane matches against a list of `13`-bit wall codes. -/
noncomputable def matchCodeListFast (M allM curTail prefAcc : Nat) : List Nat → Nat → Nat
  | [], hitAcc => hitAcc
  | c :: cs, hitAcc =>
    let m := matchListFast M allM (unpackBitsP4 c (nat_lit 13)) curTail (nat_lit 0) prefAcc
    matchCodeListFast M allM curTail prefAcc cs (Nat.lor hitAcc m)

private theorem matchCodeListFast_bit {M mask : Nat} (hm : mask < M)
    (curTail prefAcc : Nat) :
    ∀ (cs : List Nat) (hitAcc : Nat),
      (matchCodeListFast M (onesMaskP4 M) curTail prefAcc cs hitAcc).testBit mask = true →
      hitAcc.testBit mask = true ∨
        ∃ c ∈ cs, prefAcc.testBit mask = true ∧
          laneWin M mask curTail 13 = unpackBitsP4 c 13
  | [], hitAcc, h => Or.inl h
  | c :: cs, hitAcc, h => by
    unfold matchCodeListFast at h
    rcases matchCodeListFast_bit hm curTail prefAcc cs _ h with hhd | ⟨c', hmem, hp, hw⟩
    · change (hitAcc ||| matchListFast M (onesMaskP4 M) (unpackBitsP4 c 13) curTail 0 prefAcc).testBit mask = true at hhd
      rw [Nat.testBit_or, Bool.or_eq_true] at hhd
      rcases hhd with hh | hmc
      · exact Or.inl hh
      · have h0 : (0 : Nat) = M * 0 := (Nat.mul_zero M).symm
        rw [h0, matchListFast_bit hm curTail (unpackBitsP4 c 13) 0 prefAcc, ← h0] at hmc
        have hshr0 : Nat.shiftRight curTail 0 = curTail := Nat.shiftRight_zero
        rw [hshr0, unpackBitsP4_length, Bool.and_eq_true, decide_eq_true_eq] at hmc
        exact Or.inr ⟨c, List.Mem.head _, hmc.1, hmc.2⟩
    · exact Or.inr ⟨c', List.Mem.tail _ hmem, hp, hw⟩

/-- Accumulates multi-lane `InEtherWallAt` matches across `cnt` consecutive rungs from `delta`. -/
noncomputable def matchDeltaSpanFast (M allM j0 f cur : Nat) : Nat → Nat → Nat → Nat
  | 0, _, unionAcc => unionAcc
  | cnt + 1, delta, unionAcc =>
    let depth := Nat.add (baseOffset j0) (Nat.mul (nat_lit 7) delta)
    letBoxP4 (Nat.land cur (onesMaskP4 (Nat.mul M (Nat.add depth (nat_lit 13))))) fun curSmall =>
    letBoxP4 (matchListFast M allM (etherRowFastAuxP4 j0 f depth (nat_lit 0)) curSmall (nat_lit 0) allM) fun prefAcc =>
    let unionAcc' :=
      Bool.rec
        (letBoxP4 (Nat.shiftRight curSmall (Nat.mul M depth)) fun curTail =>
         Nat.lor unionAcc (matchCodeListFast M allM curTail prefAcc (wallCodesPhaseP4 f) (nat_lit 0)))
        unionAcc
        (Nat.beq prefAcc (nat_lit 0))
    letBoxP4 unionAcc' fun uBox =>
      matchDeltaSpanFast M allM j0 f cur cnt (Nat.add delta (nat_lit 1)) uBox

private theorem matchDeltaSpanFast_bit {M mask : Nat} (hm : mask < M)
    (j0 tH s cur : Nat) :
    ∀ (cnt dStart unionAcc : Nat),
      (matchDeltaSpanFast M (onesMaskP4 M) j0 ((tH + s) % 4) cur cnt dStart unionAcc).testBit mask = true →
      unionAcc.testBit mask = true ∨
        ∃ delta : Nat, dStart ≤ delta ∧ delta < dStart + cnt ∧
          InEtherWallAt j0 s delta (tH % 4) (laneWin M mask cur (widthAt j0 delta))
  | 0, _, _, h => Or.inl h
  | cnt + 1, dStart, unionAcc, h => by
    unfold matchDeltaSpanFast at h
    simp only [letBoxP4_eq] at h
    let f := (tH + s) % 4
    let depth := Nat.add (baseOffset j0) (Nat.mul 7 dStart)
    let curSmall := Nat.land cur (onesMaskP4 (Nat.mul M (Nat.add depth 13)))
    let prefAcc := matchListFast M (onesMaskP4 M) (etherRowFastAuxP4 j0 f depth 0) curSmall 0 (onesMaskP4 M)
    rcases matchDeltaSpanFast_bit hm j0 tH s cur cnt (Nat.add dStart 1) _ h with
      hu | ⟨delta, hlo, hhi, hwall⟩
    · cases hpz : Nat.beq prefAcc 0
      · rw [hpz] at hu; dsimp only at hu
        try rw [letBoxP4_eq] at hu
        change (unionAcc ||| matchCodeListFast M (onesMaskP4 M)
          (Nat.shiftRight curSmall (Nat.mul M depth)) prefAcc (wallCodesPhaseP4 f) 0).testBit mask = true at hu
        rw [Nat.testBit_or, Bool.or_eq_true] at hu
        rcases hu with hu0 | hdh
        · exact Or.inl hu0
        · rcases matchCodeListFast_bit hm (Nat.shiftRight curSmall (Nat.mul M depth))
            prefAcc (wallCodesPhaseP4 f) 0 hdh with h0 | ⟨c, hc_mem, hpref_m, htail_m⟩
          · simp at h0
          · right
            have hf4 : f < 4 := Nat.mod_lt _ (by decide)
            have hw_mem : (f, unpackBitsP4 c 13) ∈ wallStates := wallCodesPhaseP4_mem hf4 hc_mem
            refine ⟨dStart, Nat.le_refl _, by change dStart < dStart + (cnt + 1); omega, unpackBitsP4 c 13, ?_, ?_⟩
            · have hph : (tH % 4 + s) % 4 = f := by dsimp [f]; omega
              rwa [hph]
            · dsimp [prefAcc] at hpref_m
              have h0 : (0 : Nat) = M * 0 := (Nat.mul_zero M).symm
              rw [h0, matchListFast_bit hm curSmall _ 0 (onesMaskP4 M), ← h0] at hpref_m
              have hshr0 : Nat.shiftRight curSmall 0 = curSmall := Nat.shiftRight_zero
              have her_eq : etherRowFastAuxP4 j0 f depth 0 = etherRow j0 ((tH + s) % 4) depth :=
                etherRowFast_eq_etherRow j0 (tH + s) depth
              rw [hshr0, her_eq, onesMaskP4_bit, decide_eq_true hm, Bool.true_and,
                  show (etherRow j0 ((tH + s) % 4) depth).length = depth from length_seg depth _,
                  decide_eq_true_eq] at hpref_m
              have hdepth_eq : depth = baseOffset j0 + 7 * dStart := rfl
              have hw_eq : widthAt j0 dStart = depth + 13 := by
                unfold widthAt; rw [hdepth_eq]; omega
              have hcs_eq : laneWin M mask curSmall (depth + 13) = laneWin M mask cur (depth + 13) := by
                dsimp [curSmall]
                change laneWin M mask (Nat.land cur (onesMaskP4 (M * (depth + 13)))) (depth + 13) = _
                exact laneWin_land_onesMask hm cur (Nat.le_refl _)
              have hsh_eq : Nat.shiftRight curSmall (Nat.mul M depth) = Nat.shiftRight curSmall (M * depth) := rfl
              rw [hsh_eq] at htail_m
              rw [hw_eq, ← hcs_eq, laneWin_append M mask depth 13 curSmall,
                  hpref_m, htail_m, frameAt_ether,
                  show depth = depthAt j0 dStart by rfl,
                  show (tH % 4 + s) % 4 = (tH + s) % 4 by omega]
      · rw [hpz] at hu; exact Or.inl hu
    · exact Or.inr ⟨delta, by change dStart + 1 ≤ delta at hlo; omega,
                    by change delta < dStart + 1 + cnt at hhi; omega, hwall⟩

private theorem slice_subset_bit {N r mask hits : Nat} (hm : mask < N)
    (hok : Nat.beq (Nat.land hits (sliceMaskP4 N r)) (sliceMaskP4 N r) = true) :
    hits.testBit (N * r + mask) = true := by
  have heq := Nat.eq_of_beq_eq_true hok
  have hb := congrArg (fun z : Nat => z.testBit (N * r + mask)) heq
  change (hits &&& sliceMaskP4 N r).testBit (N * r + mask) =
    (sliceMaskP4 N r).testBit (N * r + mask) at hb
  rw [Nat.testBit_and, sliceMaskP4_bit hm r r] at hb
  simpa using hb

private theorem lift_lane_wall_all_d {w : List Bool} {j0 s : Nat} (L0 K mask tH dLo dMax : Nat)
    (hal : aligned w j0 s = true) (hL0 : 0 < L0) {M lane curEnd : Nat}
    (hmask_ok : coneMaskOK j0 s w tH 0
      (winDrv w (widthAt j0 dMax + tH) (etherPerturbed j0 s L0 K mask) 0) = true)
    (hiter_eq : coneIter w 0 tH
      (winDrv w (widthAt j0 dMax + tH) (etherPerturbed j0 s L0 K mask) 0) =
      laneWin M lane curEnd (widthAt j0 dMax))
    {delta : Nat} (hd_lo : dLo ≤ delta) (hd_hi : delta ≤ dMax)
    (hwall0 : InEtherWallAt j0 s delta (tH % 4) (laneWin M lane curEnd (widthAt j0 delta)))
    (d : Nat) :
    ∃ delta' : Nat, dLo ≤ delta' ∧ delta' ≤ dMax ∧
      InEtherWallAt j0 s (d + delta') (tH % 4)
        (winDrv w (widthAt j0 (d + delta'))
          (etherPerturbed j0 s (7 * d + L0) K mask) tH) := by
  obtain ⟨v, hv_mem, hv_win⟩ := hwall0
  refine ⟨delta, hd_lo, hd_hi, v, hv_mem, ?_⟩
  have hle_W : widthAt j0 (d + delta) ≤ 7 * d + widthAt j0 dMax := by
    unfold widthAt; omega
  rw [← winDrv_take_le w (etherPerturbed j0 s (7 * d + L0) K mask) tH hle_W]
  have hcone := winDrv_add_cone w (etherPerturbed j0 s (7 * d + L0) K mask)
    tH (7 * d + widthAt j0 dMax) 0
  rw [Nat.zero_add,
      show 7 * d + widthAt j0 dMax + tH = 7 * d + (widthAt j0 dMax + tH) by omega,
      winDrv_init_etherPerturbed w j0 s L0 K mask (widthAt j0 dMax + tH) hL0 d,
      show brickPrefix j0 d s = brickPrefix j0 d (0 + s) by rw [Nat.zero_add],
      coneIter_brickPrefix hal d tH 0 _ hmask_ok,
      Nat.zero_add, hiter_eq] at hcone
  rw [hcone,
      show widthAt j0 (d + delta) = 7 * d + widthAt j0 delta by unfold widthAt; omega,
      take_append_add _ _ (7 * d) (widthAt j0 delta) (brickPrefix_length j0 d (tH + s)),
      laneWin_take_le M lane (show widthAt j0 delta ≤ widthAt j0 dMax by unfold widthAt; omega),
      hv_win,
      brickPrefix_phase_congr j0 d (tH + s) (tH % 4 + s) (by omega),
      ← frameAt_add_bricks j0 d delta (tH % 4 + s) v]



/-! ### Section 3b: Ten-Bit (`7168`-Lane) Outer-Suffix Causal-Window Verifier -/

private theorem nat_mul_eq_p4 (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_add_eq_p4 (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_mod_eq_p4 (a b : Nat) : Nat.mod a b = a % b := rfl

/-- Cone-truncated `475`-tick (`0 → 265 → 370 → 475`) verifier checking all `7168` causal lanes
(`7` length residues `67 .. 73` × `1024` `10`-bit outer masks) at alignment `(j0, s)`. -/
noncomputable def checkAlign10BitAllP4 (j0 s : Nat) : Bool :=
  let M := nat_lit 7168
  letBoxP4 (onesMaskP4 M) fun allM =>
  let wMax := widthAt j0 (nat_lit 12)
  letBoxP4 (init7ResPlanesP4 j0 s (nat_lit 67) (nat_lit 10)) fun initCur =>
  coneRunPlanesNat M allM (Nat.mod j0 (nat_lit 7)) s (nat_lit 265) (nat_lit 0) initCur fun raw265 =>
  letBoxP4 (Nat.land raw265 (onesMaskP4 (Nat.mul M (Nat.add wMax (nat_lit 210))))) fun cur265 =>
  coneRunPlanesNat M allM (Nat.mod j0 (nat_lit 7)) s (nat_lit 105) (nat_lit 265) cur265 fun raw370 =>
  letBoxP4 (Nat.land raw370 (onesMaskP4 (Nat.mul M (Nat.add wMax (nat_lit 105))))) fun cur370 =>
  coneRunPlanesNat M allM (Nat.mod j0 (nat_lit 7)) s (nat_lit 105) (nat_lit 370) cur370 fun cur475 =>
    let f475 := Nat.mod (Nat.add (nat_lit 475) s) (nat_lit 4)
    letBoxP4 (matchDeltaSpanFast M allM j0 f475 cur475 (nat_lit 13) (nat_lit 0) (nat_lit 0)) fun h475 =>
    Nat.beq h475 allM

/-- Soundness of `checkAlign10BitAllP4`: lifts all `7168` verified base lanes across `d` leading
seven-cell ether bricks (`L = 7 * d + (67 + r)`). -/
theorem checkAlign10BitAllP4_sound {w : List Bool} {j0 s : Nat}
    (hal : aligned w j0 s = true) (hok : checkAlign10BitAllP4 j0 s = true) :
    ∀ (d r : Nat), r < 7 → ∀ {mask : Nat}, mask < 1024 →
      coneMaskOK j0 s w 475 0
        (winDrv w (widthAt j0 12 + 475) (etherPerturbed j0 s (67 + r) 10 mask) 0) = true ∧
      ∃ delta : Nat, delta ≤ 12 ∧
        InEtherWallAt j0 s (d + delta) (475 % 4)
          (winDrv w (widthAt j0 (d + delta))
            (etherPerturbed j0 s (7 * d + (67 + r)) 10 mask) 475) := by
  unfold checkAlign10BitAllP4 at hok
  simp only [letBoxP4_eq, nat_mul_eq_p4, nat_add_eq_p4, nat_mod_eq_p4] at hok
  intro d r hr mask hm
  let lane := 1024 * r + mask
  have hlane : lane < 7168 := by dsimp [lane]; omega
  have hm_pow : mask < 2 ^ 10 := by simpa [show (2 : Nat) ^ 10 = 1024 by decide] using hm
  let wMax := widthAt j0 12
  have hwMax2 : 2 ≤ wMax := by dsimp [wMax]; unfold widthAt; omega
  obtain ⟨raw265, hk265, hW265⟩ :=
    coneRunPlanesNat_sound (w := w) (M := 7168) (mask := lane) hal hlane _
      265 0 (init7ResPlanesP4 j0 s 67 10) hok
  let cur265 := Nat.land raw265 (onesMaskP4 (7168 * (wMax + 210)))
  obtain ⟨raw370, hk370, hW370⟩ :=
    coneRunPlanesNat_sound (w := w) (M := 7168) (mask := lane) hal hlane _
      105 265 cur265 hk265
  let cur370 := Nat.land raw370 (onesMaskP4 (7168 * (wMax + 105)))
  obtain ⟨cur475, hk475, hW475⟩ :=
    coneRunPlanesNat_sound (w := w) (M := 7168) (mask := lane) hal hlane _
      105 370 cur370 hk370
  obtain ⟨hm1, hit1⟩ := hW265 (wMax + 210) (by omega)
  obtain ⟨hm2, hit2⟩ := hW370 (wMax + 105) (by omega)
  obtain ⟨hm3, hit3⟩ := hW475 wMax hwMax2
  have htr1 : laneWin 7168 lane cur265 (wMax + 105 + 105) = laneWin 7168 lane raw265 (wMax + 210) := by
    rw [show wMax + 105 + 105 = wMax + 210 by omega]
    exact laneWin_land_onesMask hlane raw265 (Nat.le_refl _)
  have htr2 : laneWin 7168 lane cur370 (wMax + 105) = laneWin 7168 lane raw370 (wMax + 105) :=
    laneWin_land_onesMask hlane raw370 (Nat.le_refl _)
  rw [htr1] at hm2 hit2
  rw [htr2] at hm3 hit3
  rw [show (wMax + 210) + 265 = wMax + 475 by omega] at hm1 hit1
  have hinit_eq :
      laneWin 7168 lane (init7ResPlanesP4 j0 s 67 10) (wMax + 475) =
        winDrv w (wMax + 475) (etherPerturbed j0 s (67 + r) 10 mask) 0 := by
    have h7 := laneWin_init7ResPlanesP4 w j0 s 67 10 (wMax + 475) hr hm_pow
    simpa [lane, show (2 : Nat) ^ 10 = 1024 by decide] using h7
  have hm12 : coneMaskOK j0 s w 370 0
      (laneWin 7168 lane (init7ResPlanesP4 j0 s 67 10) (wMax + 475)) = true := by
    have hc := coneMaskOK_add j0 s w 265 105 0 _ hm1 (by rw [Nat.zero_add, hit1]; exact hm2)
    simpa using hc
  have hit12 : coneIter w 0 370
      (laneWin 7168 lane (init7ResPlanesP4 j0 s 67 10) (wMax + 475)) =
      laneWin 7168 lane raw370 (wMax + 105) := by
    rw [show (370 : Nat) = 265 + 105 from rfl,
        coneIter_add w 265 105 0, Nat.zero_add, hit1, hit2]
  have hm_ok : coneMaskOK j0 s w 475 0
      (winDrv w (wMax + 475) (etherPerturbed j0 s (67 + r) 10 mask) 0) = true := by
    have hc := coneMaskOK_add j0 s w 370 105 0 _ hm12 (by rw [Nat.zero_add, hit12]; exact hm3)
    rwa [hinit_eq] at hc
  have hit_eq : coneIter w 0 475
      (winDrv w (wMax + 475) (etherPerturbed j0 s (67 + r) 10 mask) 0) =
      laneWin 7168 lane cur475 wMax := by
    rw [← hinit_eq, show (475 : Nat) = 370 + 105 from rfl,
        coneIter_add w 370 105 0, Nat.zero_add, hit12, hit3]
  have hbit : (matchDeltaSpanFast 7168 (onesMaskP4 7168) j0 ((475 + s) % 4)
      cur475 13 0 0).testBit lane = true := by
    rw [Nat.eq_of_beq_eq_true hk475, onesMaskP4_bit]
    exact decide_eq_true hlane
  rcases matchDeltaSpanFast_bit hlane j0 475 s cur475 13 0 0 hbit with
    h0 | ⟨delta, _, hhi, hwall⟩
  · simp at h0
  · obtain ⟨d', _, hhi', hw'⟩ := lift_lane_wall_all_d (67 + r) 10 mask 475 0 12
      hal (by omega) hm_ok hit_eq (by omega) (by omega) hwall d
    exact ⟨hm_ok, d', hhi', hw'⟩


/-! ### Section 1: Near-Wall Prefix Masks, Backward Uniqueness, and All-Tail Window Agreement -/

/-- Packs `f 1 .. f K` into the low `K` bits of a natural number (`< 2 ^ K`). -/
def packPrefix (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => packPrefix f k + if f (k + 1) then 2 ^ k else 0

/-- Packed `K`-bit mask of `ether (j0 + p) s` on columns `1 ≤ p ≤ K`. -/
def etherMask (j0 s K : Nat) : Nat :=
  packPrefix (fun p => ether (j0 + p) s) K

/-- Packed `K`-bit mask of `R p` on columns `1 ≤ p ≤ K`. -/
def prefixMask (R : Nat → Bool) (K : Nat) : Nat :=
  packPrefix R K

theorem packPrefix_lt (f : Nat → Bool) : ∀ K : Nat, packPrefix f K < 2 ^ K
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have ih := packPrefix_lt f k
    unfold packPrefix
    rw [Nat.pow_succ]
    cases f (k + 1) <;> simp <;> omega

theorem etherMask_lt (j0 s K : Nat) : etherMask j0 s K < 2 ^ K :=
  packPrefix_lt _ K

theorem prefixMask_lt (R : Nat → Bool) (K : Nat) : prefixMask R K < 2 ^ K :=
  packPrefix_lt R K

theorem packPrefix_testBit (f : Nat → Bool) :
    ∀ (K i : Nat), (packPrefix f K).testBit i = (decide (i < K) && f (i + 1))
  | 0, _ => by simp [packPrefix]
  | k + 1, i => by
    have hlt : packPrefix f k < 2 ^ k := packPrefix_lt f k
    unfold packPrefix
    cases hf : f (k + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [packPrefix_testBit f k i]
      by_cases hi : i < k
      · simp [hi, show i < k + 1 by omega]
      · by_cases heq : i = k
        · subst heq; simp [hi, hf]
        · simp [hi, show ¬ (i < k + 1) by omega]
    · simp only [↓reduceIte]
      have hdiv_mod : ∀ j : Nat, (packPrefix f k + 2 ^ k).testBit j =
          if j = k then true else (packPrefix f k).testBit j := by
        intro j
        by_cases hj : j < k
        · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hmul : 2 ^ k = 2 ^ (k - j - 1) * 2 * 2 ^ j := by
            rw [← Nat.pow_succ, ← Nat.pow_add,
                show (k - j - 1) + 1 + j = k by omega]
          rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
              Nat.mul_comm (2 ^ (k - j - 1)) 2, Nat.add_mul_mod_self_left]
          simp [show j ≠ k by omega]
        · by_cases heq : j = k
          · subst heq
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv1 : (packPrefix f j + 2 ^ j) / 2 ^ j = 1 := by
              rw [show packPrefix f j + 2 ^ j = packPrefix f j + 1 * 2 ^ j by omega,
                  Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
                  Nat.div_eq_of_lt hlt]
            simp [hdiv1]
          · have hgt : k + 1 ≤ j := by omega
            have hsum_lt : packPrefix f k + 2 ^ k < 2 ^ j := by
              calc packPrefix f k + 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
                _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hgt
            rw [Nat.testBit_lt_two_pow hsum_lt,
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
            simp [heq]
      rw [hdiv_mod i, packPrefix_testBit f k i]
      by_cases heq : i = k
      · subst heq; simp [hf]
      · by_cases hi : i < k
        · simp [heq, hi, show i < k + 1 by omega]
        · simp [heq, hi, show ¬ (i < k + 1) by omega]

theorem etherMask_testBit (j0 s K i : Nat) (hi : i < K) :
    (etherMask j0 s K).testBit i = ether (j0 + (i + 1)) s := by
  unfold etherMask
  rw [packPrefix_testBit]; simp [hi]

theorem prefixMask_testBit (R : Nat → Bool) (K i : Nat) (hi : i < K) :
    (prefixMask R K).testBit i = R (i + 1) := by
  unfold prefixMask
  rw [packPrefix_testBit]; simp [hi]

/-- `prefixMask R K = etherMask j0 s K` holds if and only if `R` matches `ether (j0 + p) s` across
all near-wall columns `1 ≤ p ≤ K`. -/
theorem prefixMask_eq_etherMask_iff (R : Nat → Bool) (j0 s K : Nat) :
    prefixMask R K = etherMask j0 s K ↔
      ∀ p : Nat, 1 ≤ p → p ≤ K → R p = ether (j0 + p) s := by
  constructor
  · intro heq p hp1 hpK
    have hb := congrArg (fun z : Nat => z.testBit (p - 1)) heq
    rw [prefixMask_testBit R K (p - 1) (by omega),
        etherMask_testBit j0 s K (p - 1) (by omega),
        show p - 1 + 1 = p by omega] at hb
    exact hb
  · intro hall
    apply Nat.eq_of_testBit_eq; intro i
    unfold prefixMask etherMask
    rw [packPrefix_testBit, packPrefix_testBit]
    by_cases hi : i < K
    · simp [hi, hall (i + 1) (by omega) (by omega)]
    · simp [hi]

/-- Reference right half with `K`-bit prefix `mask` on `1 .. K` and pure `(j0, s)` ether on all
columns `p > K`. -/
def nearWallModel (j0 s K mask p : Nat) : Bool :=
  if p = 0 then false
  else if p ≤ K then mask.testBit (p - 1)
  else ether (j0 + p) s

/-- Exact semigroup time-shift law for `drv` under any center stream `c`. -/
theorem drv_add (c R : Nat → Bool) (s : Nat) :
    ∀ (t p : Nat),
      drv c R (s + t) p = drv (fun u => c (s + u)) (drv c R s) t p
  | 0, 0 => by simp [drv, drv_col0]
  | 0, p + 1 => by simp [drv]
  | t + 1, 0 => by rw [← Nat.add_assoc]; rfl
  | t + 1, p + 1 => by
    rw [← Nat.add_assoc]
    show rule (drv c R (s + t) p) (drv c R (s + t) (p + 1)) (drv c R (s + t) (p + 2)) = _
    rw [drv_add c R s t p, drv_add c R s t (p + 1), drv_add c R s t (p + 2)]
    rfl

/-- Period-`4` block time-shift identity for `drv (wordAt w)` (`∀ m, t, p ∈ ℕ`). -/
theorem drv_mul4_add (w : List Bool) (R : Nat → Bool) (m t p : Nat) :
    drv (wordAt w) R (4 * m + t) p = drv (wordAt w) (drv (wordAt w) R (4 * m)) t p := by
  have hsh : (fun u : Nat => wordAt w (4 * m + u)) = wordAt w := by
    funext u
    unfold wordAt
    rw [show (4 * m + u) % 4 = u % 4 by omega]
  rw [drv_add, hsh]

private theorem rule_left_cancel {a₁ a₂ b d : Bool} (h : rule a₁ b d = rule a₂ b d) : a₁ = a₂ := by
  cases a₁ <;> cases a₂ <;> cases b <;> cases d <;> simp [rule] at h ⊢

private theorem drv_one_step_backward_from_east (c₀ : Bool) {A B : Nat → Bool} :
    ∀ (K : Nat),
      (∀ p : Nat, K + 1 ≤ p → A p = B p) →
      (∀ p : Nat, 1 ≤ p → drv (fun _ => c₀) A 1 p = drv (fun _ => c₀) B 1 p) →
      ∀ p : Nat, 1 ≤ p → A p = B p
  | 0, he, _, p, hp => he p hp
  | k + 1, he, h1, p, hp => by
    have he_k : ∀ q : Nat, k + 1 ≤ q → A q = B q := by
      intro q hq
      by_cases hgt : k + 2 ≤ q
      · exact he q hgt
      · have hqk : q = k + 1 := by omega
        subst hqk
        have hs := h1 (k + 2) (by omega)
        change rule (drv _ A 0 (k + 1)) (drv _ A 0 (k + 2)) (drv _ A 0 (k + 3)) =
               rule (drv _ B 0 (k + 1)) (drv _ B 0 (k + 2)) (drv _ B 0 (k + 3)) at hs
        rw [drv_init _ _ (k + 1) (by omega), drv_init _ _ (k + 2) (by omega),
            drv_init _ _ (k + 3) (by omega),
            he (k + 2) (by omega), he (k + 3) (by omega)] at hs
        exact rule_left_cancel hs
    exact drv_one_step_backward_from_east c₀ k he_k h1 p hp

/-- Multi-step backward uniqueness from any eastern agreement boundary `p ≥ K + 1`. -/
theorem drv_unique_of_east_tail (c : Nat → Bool) (t K : Nat) {R₁ R₂ : Nat → Bool}
    (he : ∀ p : Nat, K + 1 ≤ p → R₁ p = R₂ p)
    (ht : ∀ p : Nat, 1 ≤ p → drv c R₁ t p = drv c R₂ t p) :
    ∀ p : Nat, 1 ≤ p → R₁ p = R₂ p := by
  induction t generalizing c K R₁ R₂ with
  | zero =>
    intro p hp
    have h := ht p hp
    rwa [drv_init _ _ p hp, drv_init _ _ p hp] at h
  | succ t ih =>
    have he1 : ∀ p : Nat, K + 2 ≤ p → drv c R₁ 1 p = drv c R₂ 1 p := by
      intro p hp
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      show rule (drv c R₁ 0 q) (drv c R₁ 0 (q + 1)) (drv c R₁ 0 (q + 2)) =
           rule (drv c R₂ 0 q) (drv c R₂ 0 (q + 1)) (drv c R₂ 0 (q + 2))
      rw [drv_init c R₁ q (by omega), drv_init c R₁ (q + 1) (by omega),
          drv_init c R₁ (q + 2) (by omega),
          drv_init c R₂ q (by omega), drv_init c R₂ (q + 1) (by omega),
          drv_init c R₂ (q + 2) (by omega),
          he q (by omega), he (q + 1) (by omega), he (q + 2) (by omega)]
    have ht_shift : ∀ p : Nat, 1 ≤ p →
        drv (fun u => c (1 + u)) (drv c R₁ 1) t p =
        drv (fun u => c (1 + u)) (drv c R₂ 1) t p := by
      intro p hp
      rw [← drv_add c R₁ 1 t p, ← drv_add c R₂ 1 t p, show 1 + t = t + 1 by omega]
      exact ht p hp
    have h1_all : ∀ p : Nat, 1 ≤ p → drv c R₁ 1 p = drv c R₂ 1 p :=
      ih (fun u => c (1 + u)) (K + 1) he1 ht_shift
    have h1_const : ∀ p : Nat, 1 ≤ p →
        drv (fun _ => c 0) R₁ 1 p = drv (fun _ => c 0) R₂ 1 p := by
      intro p hp
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have hs := h1_all (q + 1) (by omega)
      cases q with
      | zero =>
        change rule (drv c R₁ 0 0) (drv c R₁ 0 1) (drv c R₁ 0 2) =
               rule (drv c R₂ 0 0) (drv c R₂ 0 1) (drv c R₂ 0 2) at hs
        rw [drv_col0, drv_col0] at hs
        simpa [drv, drv_col0] using hs
      | succ r =>
        simp [drv] at hs ⊢
        exact hs
    exact drv_one_step_backward_from_east (c 0) K he h1_const

private theorem drv_pure_ether {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true) :
    ∀ (t p : Nat), drv (wordAt w) (fun q => ether (j0 + q) s) t p = ether (j0 + p) (t + s)
  | 0, 0 => by
    rw [drv_col0, Nat.add_zero, Nat.zero_add, ← Rule30Ether.aligned_spec hal 0, Nat.zero_add]
  | 0, p + 1 => by
    rw [drv_init _ _ (p + 1) (by omega), Nat.zero_add]
  | t + 1, 0 => by
    rw [drv_col0, Nat.add_zero j0, ← Rule30Ether.aligned_spec hal (t + 1)]
  | t + 1, p + 1 => by
    show rule (drv (wordAt w) _ t p) (drv (wordAt w) _ t (p + 1)) (drv (wordAt w) _ t (p + 2)) = _
    rw [drv_pure_ether hal t p, drv_pure_ether hal t (p + 1), drv_pure_ether hal t (p + 2),
        show t + 1 + s = (t + s) + 1 by omega, ether_rule (j0 + (p + 1)) (t + s)]
    have hl : ether (j0 + p) (t + s) = ether (j0 + (p + 1) + 6) (t + s) :=
      ether_congr (by omega) rfl
    rw [hl, show j0 + (p + 2) = j0 + (p + 1) + 1 by omega]

/-- No non-ether near-wall configuration on `1 .. K` paired with pure `(j0, s)` eastern ether on
`p ≥ K + 1` can ever return to pure `(j0, s)` ether at any tick `t ∈ ℕ`. -/
theorem nearWall_non_ether_never_pure_ether {w : List Bool} {j0 s K : Nat}
    (hal : aligned w j0 s = true) {R : Nat → Bool}
    (heast : ∀ p : Nat, K + 1 ≤ p → R p = ether (j0 + p) s)
    (hdiff : ∃ p : Nat, 1 ≤ p ∧ p ≤ K ∧ R p ≠ ether (j0 + p) s) (t : Nat) :
    ¬ ∀ p : Nat, 1 ≤ p → drv (wordAt w) R t p = ether (j0 + p) (t + s) := by
  intro hret
  obtain ⟨p₀, hp1, _, hne⟩ := hdiff
  have heq_t : ∀ p : Nat, 1 ≤ p →
      drv (wordAt w) R t p = drv (wordAt w) (fun q => ether (j0 + q) s) t p := by
    intro p hp
    rw [hret p hp, drv_pure_ether hal t p]
  exact hne (drv_unique_of_east_tail (wordAt w) t K heast heq_t p₀ hp1)

/-- All-tail window agreement at tick `0`: for any infinite right half `R : Nat → Bool` (with no
finite-support assumption) agreeing with `ether (j0 + p) s` across `K + 1 ≤ p ≤ K + B`, every
initial window of width `W ≤ K + B` agrees with `nearWallModel j0 s K (prefixMask R K)`. -/
theorem winDrv_eq_nearWallModel_of_buffer (w : List Bool) (j0 s K B : Nat) (R : Nat → Bool)
    (hbuf : ∀ p : Nat, K + 1 ≤ p → p ≤ K + B → R p = ether (j0 + p) s)
    {W : Nat} (hW : W ≤ K + B) :
    winDrv w W R 0 = winDrv w W (nearWallModel j0 s K (prefixMask R K)) 0 := by
  unfold winDrv rowOf
  apply Rule30Ether.seg_congr
  intro i hi
  rw [Nat.zero_add, drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
  unfold nearWallModel
  simp only [show i + 1 ≠ 0 by omega, ↓reduceIte]
  by_cases hle : i + 1 ≤ K
  · simp only [hle, ↓reduceIte, show i + 1 - 1 = i by omega]
    exact (prefixMask_testBit R K i (by omega)).symm
  · simp only [hle, ↓reduceIte]
    exact hbuf (i + 1) (by omega) (by omega)

/-- All-tail causal-cone window localization: whenever `R : Nat → Bool` agrees with
`ether (j0 + p) s` on `K + 1 ≤ p ≤ K + B`, every driven window `winDrv w W R t` with
`W + t ≤ K + B` equals `coneIter` on `nearWallModel` regardless of `R p` for `p > K + B`. -/
theorem winDrv_cone_nearWallModel_of_buffer (w : List Bool) (j0 s K B : Nat) (R : Nat → Bool)
    (hbuf : ∀ p : Nat, K + 1 ≤ p → p ≤ K + B → R p = ether (j0 + p) s)
    {W t : Nat} (hcone : W + t ≤ K + B) :
    winDrv w W R t =
      coneIter w 0 t (winDrv w (W + t) (nearWallModel j0 s K (prefixMask R K)) 0) := by
  have hc := winDrv_add_cone w R t W 0
  rw [Nat.zero_add] at hc
  rw [hc, winDrv_eq_nearWallModel_of_buffer w j0 s K B R hbuf hcone]


/-! ### Section 2: Multi-Alignment Bit-Parallel Near-Wall Causal-Window Runner -/

/-- Integer identifier for the three canonical Period-4 words (`0 ↦ w0001`, `1 ↦ w0011`,
`2 ↦ w0111`). -/
def wordOfId : Nat → List Bool
  | 0 => w0001
  | 1 => w0011
  | _ => w0111

/-- Fast integer driver bit evaluator matching `wordAt (wordOfId wid) step`. -/
noncomputable def wordBitFast (wid step : Nat) : Bool :=
  let r := Nat.mod step (nat_lit 4)
  Bool.rec
    (Bool.rec (Nat.ble (nat_lit 1) r) (Nat.ble (nat_lit 2) r) (Nat.beq wid (nat_lit 1)))
    (Nat.beq r (nat_lit 3))
    (Nat.beq wid (nat_lit 0))

private theorem wordBitFast_eq {wid : Nat} (hwid : wid < 3) (step : Nat) :
    wordBitFast wid step = wordAt (wordOfId wid) step := by
  have h1 : wordBitFast wid step = wordBitFast wid (step % 4) := by
    unfold wordBitFast
    dsimp only
    have hm : Nat.mod (step % 4) 4 = Nat.mod step 4 := Nat.mod_mod step 4
    rw [hm]
  have h2 : wordAt (wordOfId wid) step = wordAt (wordOfId wid) (step % 4) := by
    unfold wordAt; rw [Nat.mod_mod]
  rw [h1, h2]
  have hr : step % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases (by omega : wid = 0 ∨ wid = 1 ∨ wid = 2) with rfl | rfl | rfl <;>
    rcases (by omega : step % 4 = 0 ∨ step % 4 = 1 ∨ step % 4 = 2 ∨ step % 4 = 3) with
      h | h | h | h <;>
    rw [h] <;> rfl

/-- Aligned `(j0', s')` target list for driver `wordOfId wid`. -/
def alignedTargetsById : Nat → List (Nat × Nat)
  | 0 => [(6, 0), (5, 0)]
  | 1 => [(0, 0), (1, 3), (4, 0)]
  | _ => [(2, 2)]

private theorem aligned_of_mem_alignedTargetsById {wid j0' s' : Nat} (hwid : wid < 3)
    (hmem : (j0', s') ∈ alignedTargetsById wid) :
    aligned (wordOfId wid) j0' s' = true := by
  rcases (by omega : wid = 0 ∨ wid = 1 ∨ wid = 2) with rfl | rfl | rfl
  · simp only [alignedTargetsById, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp only [alignedTargetsById, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp only [alignedTargetsById, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; decide

/-- Packs the `K` near-wall columns `1 .. K` across all `2 ^ K` lanes simultaneously. -/
noncomputable def buildNearWallPrefixNat (K M : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc =>
    let bp := mkMaskBitPlaneP4 K b
    let blk := Nat.shiftLeft bp (Nat.mul M b)
    buildNearWallPrefixNat K M b (Nat.lor acc blk)

private theorem buildNearWallPrefixNat_bit {K mask : Nat} (hm : mask < 2 ^ K) :
    ∀ (n : Nat), n ≤ K → ∀ (acc i : Nat),
      (i < n → acc.testBit (2 ^ K * i + mask) = false) →
      (buildNearWallPrefixNat K (2 ^ K) n acc).testBit (2 ^ K * i + mask) =
        if i < n then mask.testBit i else acc.testBit (2 ^ K * i + mask)
  | 0, _, acc, i, _ => by
    unfold buildNearWallPrefixNat
    simp [show ¬ (i < 0) by omega]
  | b + 1, hb1, acc, i, hacc => by
    unfold buildNearWallPrefixNat
    have hbK : b < K := by omega
    let M := 2 ^ K
    let bp := mkMaskBitPlaneP4 K b
    let blk := Nat.shiftLeft bp (M * b)
    let nxt := Nat.lor acc blk
    change (buildNearWallPrefixNat K M b nxt).testBit (M * i + mask) = _
    have hblk : blk.testBit (M * i + mask) = (mask.testBit b && decide (i = b)) := by
      change (bp <<< (M * b)).testBit (M * i + mask) = _
      rw [Nat.testBit_shiftLeft]
      by_cases heq : i = b
      · subst heq
        rw [decide_eq_true (show M * i ≤ M * i + mask by omega),
            show M * i + mask - M * i = mask by omega]
        dsimp [bp]; rw [mkMaskBitPlaneP4_bit hbK mask]
        simp [hm]
      · by_cases hlt : i < b
        · have hle : M * (i + 1) ≤ M * b := Nat.mul_le_mul_left M (by omega)
          have hnle : ¬ (M * b ≤ M * i + mask) := by rw [Nat.mul_succ] at hle; dsimp [M] at hle ⊢; omega
          simp [hnle, heq]
        · have hle : M * (b + 1) ≤ M * i := Nat.mul_le_mul_left M (by omega)
          have hge : M * b ≤ M * i + mask := by rw [Nat.mul_succ] at hle; omega
          have hnsub : ¬ (M * i + mask - M * b < 2 ^ K) := by
            rw [Nat.mul_succ] at hle; dsimp [M] at hle ⊢; omega
          dsimp [bp]; rw [mkMaskBitPlaneP4_bit hbK]
          simp [hge, hnsub, heq]
    have hnxt : nxt.testBit (M * i + mask) =
        (acc.testBit (M * i + mask) || (mask.testBit b && decide (i = b))) := by
      change (acc ||| blk).testBit (M * i + mask) = _; rw [Nat.testBit_or, hblk]
    rw [buildNearWallPrefixNat_bit hm b (by omega) nxt i (fun hin => by
          dsimp [M] at hnxt; rw [hnxt, hacc (by omega)]; simp [show i ≠ b by omega])]
    dsimp [M] at hnxt
    by_cases hin : i < b
    · simp [hin, show i < b + 1 by omega]
    · by_cases heq : i = b
      · subst heq
        rw [hnxt, hacc (by omega)]
        simp
      · rw [hnxt]
        simp [hin, heq, show ¬ (i < b + 1) by omega]

/-- Appends `cnt` columns of pure `(j0, s)` ether starting at spatial index `K` (`p = K + 1 .. K + cnt`). -/
noncomputable def buildNearWallEtherNat (M allM j0 s K : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | cnt + 1, acc =>
    let idx := Nat.add K cnt
    let cellVal := bitAtNat etherBits28
      (Nat.add (Nat.mul (nat_lit 4) (Nat.mod (Nat.add j0 (Nat.add idx (nat_lit 1))) (nat_lit 7)))
               (Nat.mod s (nat_lit 4)))
    let blk := Bool.rec (nat_lit 0) (Nat.shiftLeft allM (Nat.mul M idx)) cellVal
    buildNearWallEtherNat M allM j0 s K cnt (Nat.lor acc blk)

private theorem buildNearWallEtherNat_bit {M mask : Nat} (hm : mask < M) (j0 s K : Nat) :
    ∀ (cnt acc i : Nat),
      (K ≤ i → i < K + cnt → acc.testBit (M * i + mask) = false) →
      (buildNearWallEtherNat M (onesMaskP4 M) j0 s K cnt acc).testBit (M * i + mask) =
        if K ≤ i ∧ i < K + cnt then ether (j0 + (i + 1)) s
        else acc.testBit (M * i + mask)
  | 0, acc, i, _ => by
    unfold buildNearWallEtherNat
    rw [ite_eq_right (by omega)]
  | cnt + 1, acc, i, hacc => by
    unfold buildNearWallEtherNat
    let idx := K + cnt
    have hcell : bitAtNat etherBits28 (4 * ((j0 + (idx + 1)) % 7) + (s % 4)) =
        ether (j0 + (idx + 1)) s := etherBits28_spec (j0 + (idx + 1)) s
    let cellVal := bitAtNat etherBits28 (4 * ((j0 + (idx + 1)) % 7) + (s % 4))
    let blk := Bool.rec (motive := fun _ => Nat) 0 (Nat.shiftLeft (onesMaskP4 M) (M * idx)) cellVal
    let nxt := Nat.lor acc blk
    change (buildNearWallEtherNat M (onesMaskP4 M) j0 s K cnt nxt).testBit (M * i + mask) = _
    have hblk : blk.testBit (M * i + mask) = (cellVal && decide (i = idx)) := by
      dsimp [blk]
      cases hc : cellVal
      · simp
      · dsimp only
        change ((onesMaskP4 M) <<< (M * idx)).testBit (M * i + mask) = _
        rw [Nat.testBit_shiftLeft, onesMaskP4_bit]
        by_cases heq : i = idx
        · simp [heq, show M * idx ≤ M * idx + mask by omega, hm]
        · by_cases hlt : i < idx
          · have hle : M * (i + 1) ≤ M * idx := Nat.mul_le_mul_left M (by omega)
            have hnle : ¬ (M * idx ≤ M * i + mask) := by rw [Nat.mul_succ] at hle; omega
            simp [hnle, heq]
          · have hle : M * (idx + 1) ≤ M * i := Nat.mul_le_mul_left M (by omega)
            have hge : M * idx ≤ M * i + mask := by rw [Nat.mul_succ] at hle; omega
            have hnsub : ¬ (M * i + mask - M * idx < M) := by rw [Nat.mul_succ] at hle; omega
            simp [hge, hnsub, heq]
    have hnxt : nxt.testBit (M * i + mask) =
        (acc.testBit (M * i + mask) || (cellVal && decide (i = idx))) := by
      change (acc ||| blk).testBit (M * i + mask) = _; rw [Nat.testBit_or, hblk]
    rw [buildNearWallEtherNat_bit hm j0 s K cnt nxt i (fun hlo hhi => by
          rw [hnxt, hacc hlo (by omega)]; simp [show i ≠ idx by dsimp [idx]; omega])]
    by_cases hlo : K ≤ i
    · by_cases hin : i < K + cnt
      · simp [hlo, hin, show i < K + (cnt + 1) by omega]
      · by_cases heq : i = idx
        · subst heq
          rw [hnxt, hacc hlo (by dsimp [idx]; omega)]
          dsimp [cellVal]; rw [hcell]
          simp [idx]
        · rw [hnxt]
          simp [hlo, hin, heq, show ¬ (i < K + (cnt + 1)) by dsimp [idx] at heq; omega]
    · rw [hnxt]
      simp [hlo, show i ≠ idx by dsimp [idx]; omega]

/-- Packed initial `2 ^ K`-lane word for near-wall defects of width `K` followed by `B` pure-ether
buffer columns. -/
noncomputable def initNearWallPlanesP4 (j0 s K B : Nat) : Nat :=
  let M := shl1P4 K
  let allM := onesMaskP4 M
  letBoxP4 (buildNearWallPrefixNat K M K (nat_lit 0)) fun pref =>
    buildNearWallEtherNat M allM j0 s K B pref

theorem laneWin_initNearWallPlanesP4 (w : List Bool) (j0 s K B : Nat) {mask : Nat}
    (hm : mask < 2 ^ K) {W : Nat} (hW : W ≤ K + B) :
    laneWin (2 ^ K) mask (initNearWallPlanesP4 j0 s K B) W =
      winDrv w W (nearWallModel j0 s K mask) 0 := by
  unfold initNearWallPlanesP4
  rw [shl1P4_eq, letBoxP4_eq]
  apply List.ext_getElem
  · rw [laneWin_length, winDrv_length]
  · intro i h1 h2
    have hi : i < W := by rw [winDrv_length] at h2; exact h2
    have hd_l := laneWin_getD (2 ^ K) mask W
      (buildNearWallEtherNat (2 ^ K) (onesMaskP4 (2 ^ K)) j0 s K B
        (buildNearWallPrefixNat K (2 ^ K) K 0)) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hd_l
    have hd_r := winDrv_getD w W (nearWallModel j0 s K mask) 0 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hd_r
    rw [hd_l, hd_r, drv_init _ _ _ (by omega)]
    have hpref_hi : ∀ j : Nat, K ≤ j →
        (buildNearWallPrefixNat K (2 ^ K) K 0).testBit (2 ^ K * j + mask) = false := by
      intro j hj
      rw [buildNearWallPrefixNat_bit hm K (Nat.le_refl K) 0 j (fun _ => Nat.zero_testBit _)]
      simp [show ¬ (j < K) by omega]
    rw [buildNearWallEtherNat_bit hm j0 s K B _ i (fun hlo _ => hpref_hi i hlo)]
    unfold nearWallModel
    simp only [show i + 1 ≠ 0 by omega, ↓reduceIte]
    by_cases hlt : i < K
    · rw [buildNearWallPrefixNat_bit hm K (Nat.le_refl K) 0 i (fun _ => Nat.zero_testBit _)]
      simp [hlt, show ¬ (K ≤ i) by omega, show i + 1 ≤ K by omega, show i + 1 - 1 = i by omega]
    · simp [show K ≤ i by omega, show i < K + B by omega, show ¬ (i + 1 ≤ K) by omega]

/-- Tail-recursive `n`-step multi-lane causal-window stepper under driver `wordOfId wid`. -/
noncomputable def stepIterPlanesNat (M allM wid : Nat) : Nat → Nat → Nat → Nat
  | 0, _, cur => cur
  | n + 1, step, cur =>
    let c0 := wordBitFast wid step
    letBoxP4 (stepPlanesNat M allM c0 cur) fun nxt =>
      stepIterPlanesNat M allM wid n (Nat.add step (nat_lit 1)) nxt

theorem stepIterPlanesNat_sound {wid M mask : Nat} (hwid : wid < 3) (hm : mask < M) :
    ∀ (n step cur W : Nat),
      coneIter (wordOfId wid) step n (laneWin M mask cur (W + n)) =
        laneWin M mask (stepIterPlanesNat M (onesMaskP4 M) wid n step cur) W
  | 0, _, _, _ => rfl
  | n + 1, step, cur, W => by
    unfold stepIterPlanesNat coneIter
    rw [letBoxP4_eq, wordBitFast_eq hwid step,
        show W + (n + 1) = (W + n) + 1 by omega,
        lin3_laneWin hm (W + n) (wordAt (wordOfId wid) step) cur,
        show Nat.add step 1 = step + 1 from rfl,
        stepIterPlanesNat_sound hwid hm n (step + 1) _ W]

/-- Bounded-cone single-rung `(j0', s', delta)` matcher guarding `widthAt j0' delta ≤ W_rem`. -/
noncomputable def matchRungBoundedNW (M allM j0' s' t W_rem cur delta unionAcc : Nat) : Nat :=
  let depth := Nat.add (baseOffset j0') (Nat.mul (nat_lit 7) delta)
  let wReq := Nat.add depth (nat_lit 13)
  Bool.rec
    unionAcc
    (let f := Nat.mod (Nat.add t s') (nat_lit 4)
     letBoxP4 (Nat.land cur (onesMaskP4 (Nat.mul M wReq))) fun curSmall =>
     letBoxP4 (matchListFast M allM (etherRowFastAuxP4 j0' f depth (nat_lit 0)) curSmall (nat_lit 0) allM) fun prefAcc =>
     Bool.rec
       (letBoxP4 (Nat.shiftRight curSmall (Nat.mul M depth)) fun curTail =>
        Nat.lor unionAcc (matchCodeListFast M allM curTail prefAcc (wallCodesPhaseP4 f) (nat_lit 0)))
       unionAcc
       (Nat.beq prefAcc (nat_lit 0)))
    (Nat.ble wReq W_rem)

private theorem matchRungBoundedNW_bit {M mask : Nat} (hm : mask < M)
    (j0' s' t W_rem cur delta unionAcc : Nat)
    (h : (matchRungBoundedNW M (onesMaskP4 M) j0' s' t W_rem cur delta unionAcc).testBit mask = true) :
    unionAcc.testBit mask = true ∨
      (widthAt j0' delta ≤ W_rem ∧
       InEtherWallAt j0' s' delta (t % 4) (laneWin M mask cur (widthAt j0' delta))) := by
  unfold matchRungBoundedNW at h
  dsimp only at h
  let depth := Nat.add (baseOffset j0') (Nat.mul 7 delta)
  let wReq := Nat.add depth 13
  cases hble : Nat.ble wReq W_rem
  · dsimp only [wReq, depth] at hble
    rw [hble] at h; exact Or.inl h
  · dsimp only [wReq, depth] at hble
    rw [hble] at h; dsimp only at h
    simp only [letBoxP4_eq] at h
    let f := Nat.mod (Nat.add t s') 4
    let curSmall := Nat.land cur (onesMaskP4 (Nat.mul M wReq))
    let prefAcc := matchListFast M (onesMaskP4 M) (etherRowFastAuxP4 j0' f depth 0) curSmall 0 (onesMaskP4 M)
    cases hpz : Nat.beq prefAcc 0
    · dsimp only [prefAcc, curSmall, f, wReq, depth] at hpz
      rw [hpz] at h; dsimp only at h
      try rw [letBoxP4_eq] at h
      change (unionAcc ||| matchCodeListFast M (onesMaskP4 M)
        (Nat.shiftRight curSmall (Nat.mul M depth)) prefAcc (wallCodesPhaseP4 f) 0).testBit mask = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hu0 | hdh
      · exact Or.inl hu0
      · rcases matchCodeListFast_bit hm (Nat.shiftRight curSmall (Nat.mul M depth))
          prefAcc (wallCodesPhaseP4 f) 0 hdh with h0 | ⟨c, hc_mem, hpref_m, htail_m⟩
        · simp at h0
        · right
          have hw_eq : widthAt j0' delta = wReq := by
            unfold widthAt; dsimp [wReq, depth]; omega
          have hw_le : widthAt j0' delta ≤ W_rem := by
            rw [hw_eq]; exact Nat.le_of_ble_eq_true hble
          have hf4 : f < 4 := Nat.mod_lt _ (by decide)
          have hw_mem : (f, unpackBitsP4 c 13) ∈ wallStates := wallCodesPhaseP4_mem hf4 hc_mem
          refine ⟨hw_le, unpackBitsP4 c 13, ?_, ?_⟩
          · have hph : (t % 4 + s') % 4 = f := by
              change (t % 4 + s') % 4 = (t + s') % 4; omega
            rwa [hph]
          · dsimp [prefAcc] at hpref_m
            have h0 : (0 : Nat) = M * 0 := (Nat.mul_zero M).symm
            rw [h0, matchListFast_bit hm curSmall _ 0 (onesMaskP4 M), ← h0] at hpref_m
            have hshr0 : Nat.shiftRight curSmall 0 = curSmall := Nat.shiftRight_zero
            have her_eq : etherRowFastAuxP4 j0' f depth 0 = etherRow j0' ((t + s') % 4) depth := by
              change etherRowFastAuxP4 j0' ((t + s') % 4) depth 0 = _
              rw [etherRowFastAuxP4_eq j0' (t + s') depth 0]
              unfold etherRow
              exact Rule30Ether.seg_congr _ _ _ (fun _ _ => by rw [Nat.add_zero])
            rw [hshr0, her_eq, onesMaskP4_bit, decide_eq_true hm, Bool.true_and,
                show (etherRow j0' ((t + s') % 4) depth).length = depth from length_seg depth _,
                decide_eq_true_eq] at hpref_m
            have hcs_eq : laneWin M mask curSmall wReq = laneWin M mask cur wReq := by
              dsimp [curSmall]
              change laneWin M mask (Nat.land cur (onesMaskP4 (M * wReq))) wReq = _
              exact laneWin_land_onesMask hm cur (Nat.le_refl _)
            have hsh_eq : Nat.shiftRight curSmall (Nat.mul M depth) = Nat.shiftRight curSmall (M * depth) := rfl
            rw [hsh_eq] at htail_m
            rw [hw_eq, ← hcs_eq,
                show wReq = depth + 13 from rfl,
                laneWin_append M mask depth 13 curSmall,
                hpref_m, htail_m, frameAt_ether,
                show depth = depthAt j0' delta from rfl,
                show (t % 4 + s') % 4 = (t + s') % 4 by omega]
    · dsimp only [prefAcc, curSmall, f, wReq, depth] at hpz
      rw [hpz] at h; exact Or.inl h

/-- Matches rungs `delta ∈ {0, 1}` across a list of aligned target pairs `(j0', s')`. -/
noncomputable def matchTargetsRungs01NW (M allM t W_rem cur : Nat) :
    List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | js :: rest, acc =>
    letBoxP4 (matchRungBoundedNW M allM js.1 js.2 t W_rem cur (nat_lit 0) acc) fun acc0 =>
    letBoxP4 (matchRungBoundedNW M allM js.1 js.2 t W_rem cur (nat_lit 1) acc0) fun acc1 =>
      matchTargetsRungs01NW M allM t W_rem cur rest acc1

private theorem matchTargetsRungs01NW_bit {M mask : Nat} (hm : mask < M)
    (t W_rem cur : Nat) :
    ∀ (targets : List (Nat × Nat)) (acc : Nat),
      (matchTargetsRungs01NW M (onesMaskP4 M) t W_rem cur targets acc).testBit mask = true →
      acc.testBit mask = true ∨
        ∃ j0' s' delta, (j0', s') ∈ targets ∧ delta ≤ 1 ∧ widthAt j0' delta ≤ W_rem ∧
          InEtherWallAt j0' s' delta (t % 4) (laneWin M mask cur (widthAt j0' delta))
  | [], acc, h => Or.inl h
  | (j0', s') :: rest, acc, h => by
    unfold matchTargetsRungs01NW at h
    simp only [letBoxP4_eq] at h
    rcases matchTargetsRungs01NW_bit hm t W_rem cur rest _ h with
      h1 | ⟨ja, sa, da, hmem, hda, hw, hwall⟩
    · rcases matchRungBoundedNW_bit hm j0' s' t W_rem cur 1 _ h1 with
        h0 | ⟨hw1, hwall1⟩
      · rcases matchRungBoundedNW_bit hm j0' s' t W_rem cur 0 acc h0 with
          hacc | ⟨hw0, hwall0⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨j0', s', 0, List.Mem.head _, by decide, hw0, hwall0⟩
      · exact Or.inr ⟨j0', s', 1, List.Mem.head _, by decide, hw1, hwall1⟩
    · exact Or.inr ⟨ja, sa, da, List.Mem.tail _ hmem, hda, hw, hwall⟩

/-- Two-checkpoint multi-lane verifier checking that all `2 ^ K - 1` non-ether `K`-bit near-wall
corruptions flush into an aligned `InEtherWallAt` rung `d' ≤ 1` at tick `t₁` or `t₂` within
initial cone width `K + B`. -/
noncomputable def checkNearWallFlush2P4 (wid j0 s K B t₁ t₂ : Nat) : Bool :=
  letBoxP4 (shl1P4 K) fun M =>
  letBoxP4 (onesMaskP4 M) fun allM =>
  letBoxP4 (initNearWallPlanesP4 j0 s K B) fun initCur =>
  letBoxP4 (stepIterPlanesNat M allM wid t₁ (nat_lit 0) initCur) fun cur1 =>
  let wRem1 := Nat.sub (Nat.add K B) t₁
  let targets := alignedTargetsById wid
  letBoxP4 (matchTargetsRungs01NW M allM t₁ wRem1 cur1 targets (nat_lit 0)) fun hits1 =>
  letBoxP4 (stepIterPlanesNat M allM wid (Nat.sub t₂ t₁) t₁ cur1) fun cur2 =>
  let wRem2 := Nat.sub (Nat.add K B) t₂
  letBoxP4 (matchTargetsRungs01NW M allM t₂ wRem2 cur2 targets hits1) fun hits2 =>
  let targetHits := Nat.xor allM (shl1P4 (etherMask j0 s K))
  Nat.beq hits2 targetHits

private theorem checkNearWallFlush2P4_sound {wid j0 s K B t₁ t₂ : Nat}
    (hwid : wid < 3) (ht12 : t₁ ≤ t₂) (ht2B : t₂ ≤ K + B)
    (hok : checkNearWallFlush2P4 wid j0 s K B t₁ t₂ = true) :
    ∀ {mask : Nat}, mask < 2 ^ K → mask ≠ etherMask j0 s K →
      ∃ j0' s' d' t : Nat,
        aligned (wordOfId wid) j0' s' = true ∧
        d' ≤ 1 ∧ (t = t₁ ∨ t = t₂) ∧
        widthAt j0' d' + t ≤ K + B ∧
        InEtherWallAt j0' s' d' (t % 4)
          (coneIter (wordOfId wid) 0 t
            (winDrv (wordOfId wid) (widthAt j0' d' + t) (nearWallModel j0 s K mask) 0)) := by
  unfold checkNearWallFlush2P4 at hok
  simp only [letBoxP4_eq, shl1P4_eq] at hok
  intro mask hm hne
  let M := 2 ^ K
  let allM := onesMaskP4 M
  let initCur := initNearWallPlanesP4 j0 s K B
  let cur1 := stepIterPlanesNat M allM wid t₁ 0 initCur
  let wRem1 := K + B - t₁
  let targets := alignedTargetsById wid
  let hits1 := matchTargetsRungs01NW M allM t₁ wRem1 cur1 targets 0
  let cur2 := stepIterPlanesNat M allM wid (t₂ - t₁) t₁ cur1
  let wRem2 := K + B - t₂
  let hits2 := matchTargetsRungs01NW M allM t₂ wRem2 cur2 targets hits1
  have heq := Nat.eq_of_beq_eq_true hok
  have hbit : hits2.testBit mask = true := by
    have hb := congrArg (fun z : Nat => z.testBit mask) heq
    change hits2.testBit mask = (allM ^^^ 2 ^ etherMask j0 s K).testBit mask at hb
    rw [Nat.testBit_xor, onesMaskP4_bit, decide_eq_true hm, Nat.testBit_two_pow] at hb
    simp [hne.symm] at hb
    exact hb
  rcases matchTargetsRungs01NW_bit hm t₂ wRem2 cur2 targets hits1 hbit with
    hh1 | ⟨j0', s', d', hmem, hd', hw_le, hwall2⟩
  · rcases matchTargetsRungs01NW_bit hm t₁ wRem1 cur1 targets 0 hh1 with
      h0 | ⟨j0', s', d', hmem, hd', hw_le, hwall1⟩
    · simp at h0
    · have hal' := aligned_of_mem_alignedTargetsById hwid hmem
      have hcone_le : widthAt j0' d' + t₁ ≤ K + B := by dsimp [wRem1] at hw_le; omega
      refine ⟨j0', s', d', t₁, hal', hd', Or.inl rfl, hcone_le, ?_⟩
      rw [← laneWin_initNearWallPlanesP4 (wordOfId wid) j0 s K B hm hcone_le,
          stepIterPlanesNat_sound hwid hm t₁ 0 initCur (widthAt j0' d')]
      exact hwall1
  · have hal' := aligned_of_mem_alignedTargetsById hwid hmem
    have hcone_le : widthAt j0' d' + t₂ ≤ K + B := by dsimp [wRem2] at hw_le; omega
    refine ⟨j0', s', d', t₂, hal', hd', Or.inr rfl, hcone_le, ?_⟩
    have ht_split : t₂ = t₁ + (t₂ - t₁) := by omega
    rw [← laneWin_initNearWallPlanesP4 (wordOfId wid) j0 s K B hm hcone_le]
    have hsplit_iter : coneIter (wordOfId wid) 0 t₂ (laneWin M mask initCur (widthAt j0' d' + t₂)) =
        coneIter (wordOfId wid) 0 (t₁ + (t₂ - t₁)) (laneWin M mask initCur (widthAt j0' d' + t₂)) := by
      rw [← ht_split]
    rw [hsplit_iter, coneIter_add (wordOfId wid) t₁ (t₂ - t₁) 0, Nat.zero_add,
        show widthAt j0' d' + t₂ = (widthAt j0' d' + (t₂ - t₁)) + t₁ by omega,
        stepIterPlanesNat_sound hwid hm t₁ 0 initCur (widthAt j0' d' + (t₂ - t₁)),
        stepIterPlanesNat_sound hwid hm (t₂ - t₁) t₁ cur1 (widthAt j0' d')]
    exact hwall2




/-! ### Section 4: `670`-Column All-Tail Near-Wall Flushing (`K ≤ 8`) and Westward Ether Forcing -/

/-- Reference configuration with a fixed `8`-bit near-wall prefix `m₀` on `1 .. 8`, pure `(j0, s)`
ether on `9 .. 670`, and an `8`-bit tail word `tail8` on `671 .. 678`. -/
def nearWallTail8Model (j0 s m₀ tail8 p : Nat) : Bool :=
  if p = 0 then false
  else if p ≤ 8 then m₀.testBit (p - 1)
  else if p ≤ 670 then ether (j0 + p) s
  else if p ≤ 678 then tail8.testBit (p - 671)
  else false

/-- Packs a fixed `8`-bit prefix `m₀` across all `256` lanes on spatial cells `0 .. 7` (`p = 1 .. 8`). -/
noncomputable def buildFixedPrefix8Nat (M allM m₀ : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc =>
    let blk := Bool.rec (nat_lit 0) (Nat.shiftLeft allM (Nat.mul M b)) (bitAtNat m₀ b)
    buildFixedPrefix8Nat M allM m₀ b (Nat.lor acc blk)

private theorem buildFixedPrefix8Nat_bit {M mask : Nat} (hm : mask < M) (m₀ : Nat) :
    ∀ (n acc i : Nat),
      (i < n → acc.testBit (M * i + mask) = false) →
      (buildFixedPrefix8Nat M (onesMaskP4 M) m₀ n acc).testBit (M * i + mask) =
        if i < n then m₀.testBit i else acc.testBit (M * i + mask)
  | 0, acc, i, _ => by
    unfold buildFixedPrefix8Nat; simp [show ¬ (i < 0) by omega]
  | b + 1, acc, i, hacc => by
    unfold buildFixedPrefix8Nat
    let blk := Bool.rec (motive := fun _ => Nat) 0 (Nat.shiftLeft (onesMaskP4 M) (M * b)) (bitAtNat m₀ b)
    let nxt := Nat.lor acc blk
    change (buildFixedPrefix8Nat M (onesMaskP4 M) m₀ b nxt).testBit (M * i + mask) = _
    have hblk : blk.testBit (M * i + mask) = (m₀.testBit b && decide (i = b)) := by
      dsimp [blk]
      rw [bitAtNat_eq]
      cases hb : m₀.testBit b
      · simp
      · dsimp only
        change ((onesMaskP4 M) <<< (M * b)).testBit (M * i + mask) = _
        rw [Nat.testBit_shiftLeft, onesMaskP4_bit]
        by_cases heq : i = b
        · simp [heq, show M * b ≤ M * b + mask by omega, hm]
        · by_cases hlt : i < b
          · have hle : M * (i + 1) ≤ M * b := Nat.mul_le_mul_left M (by omega)
            have hnle : ¬ (M * b ≤ M * i + mask) := by rw [Nat.mul_succ] at hle; omega
            simp [hnle, heq]
          · have hle : M * (b + 1) ≤ M * i := Nat.mul_le_mul_left M (by omega)
            have hge : M * b ≤ M * i + mask := by rw [Nat.mul_succ] at hle; omega
            have hnsub : ¬ (M * i + mask - M * b < M) := by rw [Nat.mul_succ] at hle; omega
            simp [hge, hnsub, heq]
    have hnxt : nxt.testBit (M * i + mask) =
        (acc.testBit (M * i + mask) || (m₀.testBit b && decide (i = b))) := by
      change (acc ||| blk).testBit (M * i + mask) = _; rw [Nat.testBit_or, hblk]
    rw [buildFixedPrefix8Nat_bit hm m₀ b nxt i (fun hin => by
          rw [hnxt, hacc (by omega)]; simp [show i ≠ b by omega])]
    by_cases hin : i < b
    · simp [hin, show i < b + 1 by omega]
    · by_cases heq : i = b
      · subst heq; rw [hnxt, hacc (by omega)]; simp
      · rw [hnxt]; simp [hin, heq, show ¬ (i < b + 1) by omega]

/-- Packs all `256` `8`-bit tail masks across spatial cells `670 .. 677` (`p = 671 .. 678`). -/
noncomputable def buildTail8At670Nat (M : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc =>
    let bp := mkMaskBitPlaneP4 (nat_lit 8) b
    let blk := Nat.shiftLeft bp (Nat.mul M (Nat.add (nat_lit 670) b))
    buildTail8At670Nat M b (Nat.lor acc blk)

private theorem buildTail8At670Nat_bit {tail8 : Nat} (ht : tail8 < 256) :
    ∀ (n : Nat), n ≤ 8 → ∀ (acc i : Nat),
      (670 ≤ i → i < 670 + n → acc.testBit (256 * i + tail8) = false) →
      (buildTail8At670Nat 256 n acc).testBit (256 * i + tail8) =
        if 670 ≤ i ∧ i < 670 + n then tail8.testBit (i - 670)
        else acc.testBit (256 * i + tail8)
  | 0, _, acc, i, _ => by
    unfold buildTail8At670Nat; simp [show ¬ (670 ≤ i ∧ i < 670 + 0) by omega]
  | b + 1, hb1, acc, i, hacc => by
    unfold buildTail8At670Nat
    have hb8 : b < 8 := by omega
    let bp := mkMaskBitPlaneP4 8 b
    let blk := Nat.shiftLeft bp (256 * (670 + b))
    let nxt := Nat.lor acc blk
    change (buildTail8At670Nat 256 b nxt).testBit (256 * i + tail8) = _
    have ht_pow : tail8 < 2 ^ 8 := by simpa [show (2 : Nat) ^ 8 = 256 by decide] using ht
    have hblk : blk.testBit (256 * i + tail8) = (tail8.testBit b && decide (i = 670 + b)) := by
      change (bp <<< (256 * (670 + b))).testBit (256 * i + tail8) = _
      rw [Nat.testBit_shiftLeft]
      by_cases heq : i = 670 + b
      · subst heq
        rw [decide_eq_true (show 256 * (670 + b) ≤ 256 * (670 + b) + tail8 by omega),
            show 256 * (670 + b) + tail8 - 256 * (670 + b) = tail8 by omega]
        dsimp [bp]; rw [mkMaskBitPlaneP4_bit hb8 tail8]; simp [ht_pow]
      · by_cases hlt : i < 670 + b
        · have hle : 256 * (i + 1) ≤ 256 * (670 + b) := Nat.mul_le_mul_left 256 (by omega)
          have hnle : ¬ (256 * (670 + b) ≤ 256 * i + tail8) := by rw [Nat.mul_succ] at hle; omega
          simp [hnle, heq]
        · have hle : 256 * (670 + b + 1) ≤ 256 * i := Nat.mul_le_mul_left 256 (by omega)
          have hge : 256 * (670 + b) ≤ 256 * i + tail8 := by rw [Nat.mul_succ] at hle; omega
          have hnsub : ¬ (256 * i + tail8 - 256 * (670 + b) < 2 ^ 8) := by
            rw [show (2 : Nat) ^ 8 = 256 by decide]; rw [Nat.mul_succ] at hle; omega
          dsimp [bp]; rw [mkMaskBitPlaneP4_bit hb8]; simp [hge, hnsub, heq]
    have hnxt : nxt.testBit (256 * i + tail8) =
        (acc.testBit (256 * i + tail8) || (tail8.testBit b && decide (i = 670 + b))) := by
      change (acc ||| blk).testBit (256 * i + tail8) = _; rw [Nat.testBit_or, hblk]
    rw [buildTail8At670Nat_bit ht b (by omega) nxt i (fun hlo hhi => by
          rw [hnxt, hacc hlo (by omega)]; simp [show i ≠ 670 + b by omega])]
    by_cases hlo : 670 ≤ i
    · by_cases hin : i < 670 + b
      · simp [hlo, hin, show i < 670 + (b + 1) by omega]
      · by_cases heq : i = 670 + b
        · subst heq; rw [hnxt, hacc (by omega) (by omega)]; simp [show 670 + b - 670 = b by omega]
        · rw [hnxt]; simp [hlo, hin, heq, show ¬ (i < 670 + (b + 1)) by omega]
    · rw [hnxt]; simp [hlo, show i ≠ 670 + b by omega]

/-- Initializes `256` stride-`256` lanes for `(j0, s, m₀)` with `m₀` on `1 .. 8`, `(j0, s)` ether
on `9 .. 670`, and all `256` `8`-bit tails on `671 .. 678`. -/
noncomputable def initTail8ShieldPlanesP4 (j0 s m₀ : Nat) : Nat :=
  let M := nat_lit 256
  letBoxP4 (onesMaskP4 M) fun allM =>
  letBoxP4 (buildFixedPrefix8Nat M allM m₀ (nat_lit 8) (nat_lit 0)) fun pref =>
  letBoxP4 (buildNearWallEtherNat M allM j0 s (nat_lit 8) (nat_lit 662) pref) fun eth =>
    buildTail8At670Nat M (nat_lit 8) eth

private theorem laneWin_initTail8ShieldPlanesP4 (w : List Bool) (j0 s m₀ : Nat)
    {tail8 W : Nat} (ht : tail8 < 256) (hW : W ≤ 678) :
    laneWin 256 tail8 (initTail8ShieldPlanesP4 j0 s m₀) W =
      winDrv w W (nearWallTail8Model j0 s m₀ tail8) 0 := by
  unfold initTail8ShieldPlanesP4
  simp only [letBoxP4_eq]
  let pref := buildFixedPrefix8Nat 256 (onesMaskP4 256) m₀ 8 0
  let eth := buildNearWallEtherNat 256 (onesMaskP4 256) j0 s 8 662 pref
  let cur0 := buildTail8At670Nat 256 8 eth
  change laneWin 256 tail8 cur0 W = winDrv w W (nearWallTail8Model j0 s m₀ tail8) 0
  apply List.ext_getElem
  · rw [laneWin_length, winDrv_length]
  · intro i h1 h2
    have hi : i < W := by rw [winDrv_length] at h2; exact h2
    have hd_l := laneWin_getD 256 tail8 W cur0 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hd_l
    have hd_r := winDrv_getD w W (nearWallTail8Model j0 s m₀ tail8) 0 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hd_r
    rw [hd_l, hd_r, drv_init _ _ _ (by omega)]
    have hpref : ∀ k : Nat, pref.testBit (256 * k + tail8) = if k < 8 then m₀.testBit k else false := by
      intro k
      dsimp [pref]
      rw [buildFixedPrefix8Nat_bit ht m₀ 8 0 k (fun _ => Nat.zero_testBit _), Nat.zero_testBit]
    have heth : ∀ k : Nat, eth.testBit (256 * k + tail8) =
        if 8 ≤ k ∧ k < 670 then ether (j0 + (k + 1)) s
        else if k < 8 then m₀.testBit k else false := by
      intro k
      dsimp [eth]
      rw [buildNearWallEtherNat_bit ht j0 s 8 662 pref k (fun hlo _ => by
            rw [hpref k]; simp [show ¬ (k < 8) by omega]),
          hpref k]
    dsimp [cur0]
    rw [buildTail8At670Nat_bit ht 8 (Nat.le_refl 8) eth i (fun hlo _ => by
          rw [heth i]; simp [show ¬ (8 ≤ i ∧ i < 670) by omega, show ¬ (i < 8) by omega]),
        heth i]
    unfold nearWallTail8Model
    by_cases hi8 : i < 8
    · simp [hi8, show i + 1 ≤ 8 by omega,
            show ¬ (8 ≤ i) by omega, show ¬ (670 ≤ i) by omega]
    · by_cases hi670 : i < 670
      · simp [hi670, show 8 ≤ i by omega, show ¬ (670 ≤ i) by omega,
              show ¬ (i + 1 ≤ 8) by omega, show i + 1 ≤ 670 by omega]
      · simp [show 670 ≤ i by omega, show i < 678 by omega,
              show ¬ (i + 1 ≤ 8) by omega,
              show ¬ (i + 1 ≤ 670) by omega, show i + 1 ≤ 678 by omega,
              show i + 1 - 671 = i - 670 by omega]

/-- Combined `670`-column verifier for `(w0011, 0, 0)`: checks `253` masks outside `{2, 6, 114}` at
tick `635` within cone width `670`, and checks `mask = 6` and `mask = 114` at tick `664` across all
`256` `8`-bit tails on `671 .. 678`. -/
noncomputable def checkW0011Col670AllTails : Bool :=
  let M := nat_lit 256
  letBoxP4 (onesMaskP4 M) fun allM =>
  letBoxP4 (initNearWallPlanesP4 (nat_lit 0) (nat_lit 0) (nat_lit 8) (nat_lit 662)) fun init256 =>
  letBoxP4 (stepIterPlanesNat M allM (nat_lit 1) (nat_lit 635) (nat_lit 0) init256) fun cur635 =>
  letBoxP4 (matchTargetsRungs01NW M allM (nat_lit 635) (nat_lit 35) cur635
    (alignedTargetsById (nat_lit 1)) (nat_lit 0)) fun hits635 =>
  let target253 := Nat.xor allM
    (Nat.lor (shl1P4 (nat_lit 2)) (Nat.lor (shl1P4 (nat_lit 6)) (shl1P4 (nat_lit 114))))
  let ok253 := Nat.beq (Nat.land hits635 target253) target253
  letBoxP4 (initTail8ShieldPlanesP4 (nat_lit 0) (nat_lit 0) (nat_lit 6)) fun init6 =>
  letBoxP4 (stepIterPlanesNat M allM (nat_lit 1) (nat_lit 664) (nat_lit 0) init6) fun cur6 =>
  letBoxP4 (matchRungBoundedNW M allM (nat_lit 1) (nat_lit 3) (nat_lit 664) (nat_lit 14) cur6
    (nat_lit 0) (nat_lit 0)) fun hits6 =>
  letBoxP4 (initTail8ShieldPlanesP4 (nat_lit 0) (nat_lit 0) (nat_lit 114)) fun init114 =>
  letBoxP4 (stepIterPlanesNat M allM (nat_lit 1) (nat_lit 664) (nat_lit 0) init114) fun cur114 =>
  letBoxP4 (matchRungBoundedNW M allM (nat_lit 1) (nat_lit 3) (nat_lit 664) (nat_lit 14) cur114
    (nat_lit 0) (nat_lit 0)) fun hits114 =>
  bandP4 ok253 (bandP4 (Nat.beq hits6 allM) (Nat.beq hits114 allM))

/-- Eastern pure-ether buffer widths for `K = 8` across the six canonical Period-4 alignments
(`8 + nearWallBuf8 j0 s ≤ 670`). -/
def nearWallBuf8 (j0 s : Nat) : Nat :=
  if j0 == 6 && s == 0 then 456
  else if j0 == 5 && s == 0 then 536
  else if j0 == 0 && s == 0 then 662
  else if j0 == 1 && s == 3 then 656
  else if j0 == 4 && s == 0 then 551
  else 389

theorem nearWallBuf8_add_eight_le_670 (j0 s : Nat) :
    8 + nearWallBuf8 j0 s ≤ 670 := by
  unfold nearWallBuf8
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

private theorem nearWall_eight_checks_pass :
    checkNearWallFlush2P4 0 6 0 8 456 440 448 = true ∧
    checkNearWallFlush2P4 0 5 0 8 536 521 528 = true ∧
    checkW0011Col670AllTails = true ∧
    checkNearWallFlush2P4 1 1 3 8 656 642 650 = true ∧
    checkNearWallFlush2P4 1 4 0 8 551 537 544 = true ∧
    checkNearWallFlush2P4 2 2 2 8 389 377 384 = true := by
  decide +kernel

private theorem w0011_00_col670_flushes_all_tails
    (hok : checkW0011Col670AllTails = true) (R : Nat → Bool)
    (hbuf : ∀ p : Nat, 9 ≤ p → p ≤ 670 → R p = ether (0 + p) 0) :
    (∀ p : Nat, 1 ≤ p → p ≤ 8 → R p = ether (0 + p) 0) ∨
      ∃ j0' s' d' t : Nat,
        aligned w0011 j0' s' = true ∧ d' ≤ 1 ∧ t ≤ 664 ∧
        InEtherWallAt j0' s' d' (t % 4) (winDrv w0011 (widthAt j0' d') R t) := by
  have hem : etherMask 0 0 8 = 2 := by decide +kernel
  by_cases heq2 : prefixMask R 8 = 2
  · rw [← hem] at heq2
    exact Or.inl ((prefixMask_eq_etherMask_iff R 0 0 8).1 heq2)
  · right
    have hm : prefixMask R 8 < 256 := prefixMask_lt R 8
    have hm_pow : prefixMask R 8 < 2 ^ 8 := by simpa [show (2 : Nat) ^ 8 = 256 by decide] using hm
    unfold checkW0011Col670AllTails at hok
    simp only [letBoxP4_eq, shl1P4_eq] at hok
    obtain ⟨hok253, hok6_114⟩ := bandP4_true hok
    obtain ⟨hok6, hok114⟩ := bandP4_true hok6_114
    by_cases heq6 : prefixMask R 8 = 6
    · let tail8 := packPrefix (fun q => R (670 + q)) 8
      have ht8 : tail8 < 256 := packPrefix_lt _ 8
      have hbit : (matchRungBoundedNW 256 (onesMaskP4 256) 1 3 664 14
          (stepIterPlanesNat 256 (onesMaskP4 256) 1 664 0 (initTail8ShieldPlanesP4 0 0 6))
          0 0).testBit tail8 = true := by
        rw [Nat.eq_of_beq_eq_true hok6, onesMaskP4_bit]
        exact decide_eq_true ht8
      rcases matchRungBoundedNW_bit ht8 1 3 664 14 _ 0 0 hbit with h0 | ⟨_, hwall⟩
      · simp at h0
      · have hw1 : wordOfId 1 = w0011 := rfl
        have hstep := stepIterPlanesNat_sound (wid := 1) (by decide) ht8 664 0
          (initTail8ShieldPlanesP4 0 0 6) (widthAt 1 0)
        rw [hw1] at hstep
        rw [← hstep,
            laneWin_initTail8ShieldPlanesP4 w0011 0 0 6 ht8 (show widthAt 1 0 + 664 ≤ 678 by decide)] at hwall
        have hwin_eq : winDrv w0011 (widthAt 1 0 + 664) R 0 =
            winDrv w0011 (widthAt 1 0 + 664) (nearWallTail8Model 0 0 6 tail8) 0 := by
          unfold winDrv rowOf
          apply Rule30Ether.seg_congr
          intro i hi
          have hi678 : i < 678 := by
            have : widthAt 1 0 + 664 = 678 := by decide
            omega
          rw [Nat.zero_add, drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
          unfold nearWallTail8Model
          simp only [show i + 1 ≠ 0 by omega, ↓reduceIte]
          by_cases hle8 : i + 1 ≤ 8
          · simp only [hle8, ↓reduceIte, show i + 1 - 1 = i by omega]
            have hb := prefixMask_testBit R 8 i (by omega)
            rw [heq6] at hb; exact hb.symm
          · by_cases hle670 : i + 1 ≤ 670
            · simp only [hle8, hle670, ↓reduceIte]
              exact hbuf (i + 1) (by omega) hle670
            · simp only [hle8, hle670, show i + 1 ≤ 678 by omega, ↓reduceIte]
              have hb := packPrefix_testBit (fun q => R (670 + q)) 8 (i + 1 - 671)
              simp only [show i + 1 - 671 < 8 by omega, decide_true, Bool.true_and,
                         show 670 + (i + 1 - 671 + 1) = i + 1 by omega] at hb
              exact hb.symm
        have hcone := winDrv_add_cone w0011 R 664 (widthAt 1 0) 0
        rw [Nat.zero_add, hwin_eq] at hcone
        rw [← hcone] at hwall
        exact ⟨1, 3, 0, 664, by decide, by decide, by decide, hwall⟩
    · by_cases heq114 : prefixMask R 8 = 114
      · let tail8 := packPrefix (fun q => R (670 + q)) 8
        have ht8 : tail8 < 256 := packPrefix_lt _ 8
        have hbit : (matchRungBoundedNW 256 (onesMaskP4 256) 1 3 664 14
            (stepIterPlanesNat 256 (onesMaskP4 256) 1 664 0 (initTail8ShieldPlanesP4 0 0 114))
            0 0).testBit tail8 = true := by
          rw [Nat.eq_of_beq_eq_true hok114, onesMaskP4_bit]
          exact decide_eq_true ht8
        rcases matchRungBoundedNW_bit ht8 1 3 664 14 _ 0 0 hbit with h0 | ⟨_, hwall⟩
        · simp at h0
        · have hw1 : wordOfId 1 = w0011 := rfl
          have hstep := stepIterPlanesNat_sound (wid := 1) (by decide) ht8 664 0
            (initTail8ShieldPlanesP4 0 0 114) (widthAt 1 0)
          rw [hw1] at hstep
          rw [← hstep,
              laneWin_initTail8ShieldPlanesP4 w0011 0 0 114 ht8 (show widthAt 1 0 + 664 ≤ 678 by decide)] at hwall
          have hwin_eq : winDrv w0011 (widthAt 1 0 + 664) R 0 =
              winDrv w0011 (widthAt 1 0 + 664) (nearWallTail8Model 0 0 114 tail8) 0 := by
            unfold winDrv rowOf
            apply Rule30Ether.seg_congr
            intro i hi
            have hi678 : i < 678 := by
              have : widthAt 1 0 + 664 = 678 := by decide
              omega
            rw [Nat.zero_add, drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
            unfold nearWallTail8Model
            simp only [show i + 1 ≠ 0 by omega, ↓reduceIte]
            by_cases hle8 : i + 1 ≤ 8
            · simp only [hle8, ↓reduceIte, show i + 1 - 1 = i by omega]
              have hb := prefixMask_testBit R 8 i (by omega)
              rw [heq114] at hb; exact hb.symm
            · by_cases hle670 : i + 1 ≤ 670
              · simp only [hle8, hle670, ↓reduceIte]
                exact hbuf (i + 1) (by omega) hle670
              · simp only [hle8, hle670, show i + 1 ≤ 678 by omega, ↓reduceIte]
                have hb := packPrefix_testBit (fun q => R (670 + q)) 8 (i + 1 - 671)
                simp only [show i + 1 - 671 < 8 by omega, decide_true, Bool.true_and,
                           show 670 + (i + 1 - 671 + 1) = i + 1 by omega] at hb
                exact hb.symm
          have hcone := winDrv_add_cone w0011 R 664 (widthAt 1 0) 0
          rw [Nat.zero_add, hwin_eq] at hcone
          rw [← hcone] at hwall
          exact ⟨1, 3, 0, 664, by decide, by decide, by decide, hwall⟩
      · let mask := prefixMask R 8
        let target253 := Nat.xor (onesMaskP4 256) (Nat.lor (2 ^ 2) (Nat.lor (2 ^ 6) (2 ^ 114)))
        have ht_bit : target253.testBit mask = true := by
          dsimp [target253]
          change (onesMaskP4 256 ^^^ (2 ^ 2 ||| (2 ^ 6 ||| 2 ^ 114))).testBit mask = true
          rw [Nat.testBit_xor, onesMaskP4_bit, decide_eq_true hm,
              Nat.testBit_or, Nat.testBit_or,
              Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
          have h2 : (2 = mask) = False := propext ⟨fun e => heq2 e.symm, False.elim⟩
          have h6 : (6 = mask) = False := propext ⟨fun e => heq6 e.symm, False.elim⟩
          have h114 : (114 = mask) = False := propext ⟨fun e => heq114 e.symm, False.elim⟩
          simp [h2, h6, h114]
        have hhits_bit : (matchTargetsRungs01NW 256 (onesMaskP4 256) 635 35
            (stepIterPlanesNat 256 (onesMaskP4 256) 1 635 0 (initNearWallPlanesP4 0 0 8 662))
            (alignedTargetsById 1) 0).testBit mask = true := by
          have heq := Nat.eq_of_beq_eq_true hok253
          have hb := congrArg (fun z : Nat => z.testBit mask) heq
          change ((matchTargetsRungs01NW 256 (onesMaskP4 256) 635 35 _ _ 0) &&& target253).testBit mask =
            target253.testBit mask at hb
          rw [Nat.testBit_and, ht_bit, Bool.and_true] at hb
          exact hb
        rcases matchTargetsRungs01NW_bit hm 635 35 _ (alignedTargetsById 1) 0 hhits_bit with
          h0 | ⟨j0', s', d', hmem_t, hd', hw_le, hwall⟩
        · simp at h0
        · have hal' := aligned_of_mem_alignedTargetsById (wid := 1) (by decide) hmem_t
          have hw1 : wordOfId 1 = w0011 := rfl
          have hcone_le : widthAt j0' d' + 635 ≤ 670 := by omega
          have hstep := stepIterPlanesNat_sound (wid := 1) (by decide) hm 635 0
            (initNearWallPlanesP4 0 0 8 662) (widthAt j0' d')
          have hinit_eq : laneWin 256 mask (initNearWallPlanesP4 0 0 8 662) (widthAt j0' d' + 635) =
              winDrv w0011 (widthAt j0' d' + 635) (nearWallModel 0 0 8 mask) 0 := by
            simpa [show (2 : Nat) ^ 8 = 256 by decide] using
              laneWin_initNearWallPlanesP4 w0011 0 0 8 662 hm_pow hcone_le
          rw [hw1] at hstep hal'
          rw [← hstep, hinit_eq,
              ← winDrv_cone_nearWallModel_of_buffer w0011 0 0 8 662 R hbuf hcone_le] at hwall
          exact ⟨j0', s', d', 635, hal', hd', by decide, hwall⟩

attribute [local irreducible]
  checkNearWallFlush2P4 checkW0011Col670AllTails initTail8ShieldPlanesP4
  initNearWallPlanesP4 stepIterPlanesNat matchTargetsRungs01NW matchRungBoundedNW

/-- All-tail `8`-bit near-wall flushing across all six canonical Period-4 alignments within column
`670`: for every right half `R : Nat → Bool` agreeing with `ether (j0 + p) s` on
`9 ≤ p ≤ 8 + nearWallBuf8 j0 s`, either `R` matches `ether (j0 + p) s` across `1 ≤ p ≤ 8`, or
`drv (wordAt w) R` enters an aligned `InEtherWallAt` rung `d' ≤ 1` by tick `t ≤ 664`. -/
theorem nearWall_eight_bit_flushes_col670_all_tails {w : List Bool} {j0 s : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) (R : Nat → Bool)
    (hbuf : ∀ p : Nat, 9 ≤ p → p ≤ 8 + nearWallBuf8 j0 s → R p = ether (j0 + p) s) :
    (∀ p : Nat, 1 ≤ p → p ≤ 8 → R p = ether (j0 + p) s) ∨
      ∃ j0' s' d' t : Nat,
        aligned w j0' s' = true ∧ d' ≤ 1 ∧ t ≤ 664 ∧
        InEtherWallAt j0' s' d' (t % 4) (winDrv w (widthAt j0' d') R t) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := nearWall_eight_checks_pass
  unfold canonicalAlignmentsP4 at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases heq : prefixMask R 8 = etherMask 6 0 8
    · exact Or.inl ((prefixMask_eq_etherMask_iff R 6 0 8).1 heq)
    · right
      have hm : prefixMask R 8 < 2 ^ 8 := prefixMask_lt R 8
      change ∀ p, 9 ≤ p → p ≤ 8 + 456 → R p = ether (6 + p) 0 at hbuf
      obtain ⟨j0', s', d', t, hal', hd', ht, hcone, hwall⟩ :=
        checkNearWallFlush2P4_sound (by decide) (by decide) (by decide) c0 hm heq
      have hw_id : wordOfId 0 = w0001 := rfl
      rw [hw_id] at hal' hwall
      rw [← winDrv_cone_nearWallModel_of_buffer w0001 6 0 8 456 R hbuf hcone] at hwall
      exact ⟨j0', s', d', t, hal', hd', by rcases ht with rfl | rfl <;> decide, hwall⟩
  · by_cases heq : prefixMask R 8 = etherMask 5 0 8
    · exact Or.inl ((prefixMask_eq_etherMask_iff R 5 0 8).1 heq)
    · right
      have hm : prefixMask R 8 < 2 ^ 8 := prefixMask_lt R 8
      change ∀ p, 9 ≤ p → p ≤ 8 + 536 → R p = ether (5 + p) 0 at hbuf
      obtain ⟨j0', s', d', t, hal', hd', ht, hcone, hwall⟩ :=
        checkNearWallFlush2P4_sound (by decide) (by decide) (by decide) c1 hm heq
      have hw_id : wordOfId 0 = w0001 := rfl
      rw [hw_id] at hal' hwall
      rw [← winDrv_cone_nearWallModel_of_buffer w0001 5 0 8 536 R hbuf hcone] at hwall
      exact ⟨j0', s', d', t, hal', hd', by rcases ht with rfl | rfl <;> decide, hwall⟩
  · change ∀ p, 9 ≤ p → p ≤ 670 → R p = ether (0 + p) 0 at hbuf
    exact w0011_00_col670_flushes_all_tails c2 R hbuf
  · by_cases heq : prefixMask R 8 = etherMask 1 3 8
    · exact Or.inl ((prefixMask_eq_etherMask_iff R 1 3 8).1 heq)
    · right
      have hm : prefixMask R 8 < 2 ^ 8 := prefixMask_lt R 8
      change ∀ p, 9 ≤ p → p ≤ 8 + 656 → R p = ether (1 + p) 3 at hbuf
      obtain ⟨j0', s', d', t, hal', hd', ht, hcone, hwall⟩ :=
        checkNearWallFlush2P4_sound (by decide) (by decide) (by decide) c3 hm heq
      have hw_id : wordOfId 1 = w0011 := rfl
      rw [hw_id] at hal' hwall
      rw [← winDrv_cone_nearWallModel_of_buffer w0011 1 3 8 656 R hbuf hcone] at hwall
      exact ⟨j0', s', d', t, hal', hd', by rcases ht with rfl | rfl <;> decide, hwall⟩
  · by_cases heq : prefixMask R 8 = etherMask 4 0 8
    · exact Or.inl ((prefixMask_eq_etherMask_iff R 4 0 8).1 heq)
    · right
      have hm : prefixMask R 8 < 2 ^ 8 := prefixMask_lt R 8
      change ∀ p, 9 ≤ p → p ≤ 8 + 551 → R p = ether (4 + p) 0 at hbuf
      obtain ⟨j0', s', d', t, hal', hd', ht, hcone, hwall⟩ :=
        checkNearWallFlush2P4_sound (by decide) (by decide) (by decide) c4 hm heq
      have hw_id : wordOfId 1 = w0011 := rfl
      rw [hw_id] at hal' hwall
      rw [← winDrv_cone_nearWallModel_of_buffer w0011 4 0 8 551 R hbuf hcone] at hwall
      exact ⟨j0', s', d', t, hal', hd', by rcases ht with rfl | rfl <;> decide, hwall⟩
  · by_cases heq : prefixMask R 8 = etherMask 2 2 8
    · exact Or.inl ((prefixMask_eq_etherMask_iff R 2 2 8).1 heq)
    · right
      have hm : prefixMask R 8 < 2 ^ 8 := prefixMask_lt R 8
      change ∀ p, 9 ≤ p → p ≤ 8 + 389 → R p = ether (2 + p) 2 at hbuf
      obtain ⟨j0', s', d', t, hal', hd', ht, hcone, hwall⟩ :=
        checkNearWallFlush2P4_sound (by decide) (by decide) (by decide) c5 hm heq
      have hw_id : wordOfId 2 = w0111 := rfl
      rw [hw_id] at hal' hwall
      rw [← winDrv_cone_nearWallModel_of_buffer w0111 2 2 8 389 R hbuf hcone] at hwall
      exact ⟨j0', s', d', t, hal', hd', by rcases ht with rfl | rfl <;> decide, hwall⟩

/-- General `K ≤ 8` all-tail near-wall flushing with alignment-specific buffer `8 + nearWallBuf8 j0 s`. -/
theorem nearWall_defect_flushes_all_tails {w : List Bool} {j0 s K : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) (hK : K ≤ 8) (R : Nat → Bool)
    (hbuf : ∀ p : Nat, K + 1 ≤ p → p ≤ 8 + nearWallBuf8 j0 s → R p = ether (j0 + p) s) :
    (∀ p : Nat, 1 ≤ p → p ≤ K → R p = ether (j0 + p) s) ∨
      ∃ j0' s' d' t : Nat,
        aligned w j0' s' = true ∧ d' ≤ 1 ∧ t ≤ 664 ∧
        InEtherWallAt j0' s' d' (t % 4) (winDrv w (widthAt j0' d') R t) := by
  rcases nearWall_eight_bit_flushes_col670_all_tails hmem R
      (fun p hp9 hhi => hbuf p (by omega) hhi) with hall8 | hflush
  · exact Or.inl (fun p hp1 hpK => hall8 p hp1 (by omega))
  · exact Or.inr hflush

/-- Uniform `670`-column all-tail near-wall flushing for `K₁ ≤ 8` and arbitrary continuation beyond
column `670`. -/
theorem nearWall_defect_flushes_slab670_all_tails {w : List Bool} {j0 s K₁ : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) (hK₁ : K₁ ≤ 8) (R : Nat → Bool)
    (hbuf : ∀ p : Nat, K₁ + 1 ≤ p → p ≤ 670 → R p = ether (j0 + p) s) :
    (∀ p : Nat, 1 ≤ p → p ≤ K₁ → R p = ether (j0 + p) s) ∨
      ∃ j0' s' d' t : Nat,
        aligned w j0' s' = true ∧ d' ≤ 1 ∧ t ≤ 664 ∧
        InEtherWallAt j0' s' d' (t % 4) (winDrv w (widthAt j0' d') R t) := by
  have hle670 := nearWallBuf8_add_eight_le_670 j0 s
  exact nearWall_defect_flushes_all_tails hmem hK₁ R (fun p hlo hhi => hbuf p hlo (by omega))

/-- Every non-ether near-wall prefix on `1 .. K` (`K ≤ 8`) followed by `(j0, s)` ether on
`K + 1 .. 8 + nearWallBuf8 j0 s` locks white-time column `1` of `drv (wordAt w) R` to period `4`
from tick `664` onward, for every right tail `R : Nat → Bool`. -/
theorem nearWall_defect_locks_white_col1_all_tails {w : List Bool} {j0 s K : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) (hK : K ≤ 8) (R : Nat → Bool)
    (hbuf : ∀ p : Nat, K + 1 ≤ p → p ≤ 8 + nearWallBuf8 j0 s → R p = ether (j0 + p) s)
    (hdiff : ∃ p : Nat, 1 ≤ p ∧ p ≤ K ∧ R p ≠ ether (j0 + p) s) :
    ∀ t : Nat, 664 ≤ t → wordAt w t = false →
      drv (wordAt w) R (t + 4) 1 = drv (wordAt w) R t 1 := by
  rcases nearWall_defect_flushes_all_tails hmem hK R hbuf with hall | ⟨j0', s', d', t₀, hal', _, ht₀, hentry⟩
  · obtain ⟨p₀, hp1, hpK, hne⟩ := hdiff
    exact False.elim (hne (hall p₀ hp1 hpK))
  · intro t ht hwt
    have hlock := (col1_white_locked_at hal' d' t₀ R hentry).2 1 (by decide) t (by omega) hwt
    simpa using hlock

/-- Westward Period-4 ether forcing on `drv (wordAt w) R` (`∀ m : Nat`): if white-time column `1`
is not eventually `4 * Q`-periodic, then at every block multiple `4 * m`, an eastern `(j0, s)`
ether buffer on `K + 1 .. 8 + nearWallBuf8 j0 s` (`K ≤ 8`) forces `drv (wordAt w) R (4 * m)` to
match `ether (j0 + p) s` across `1 .. 8`. -/
theorem drv_westward_ether_forcing {w : List Bool} {j0 s K : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) (hK : K ≤ 8) (R : Nat → Bool)
    (hnolock : ¬ ∃ N Q : Nat, 0 < Q ∧ ∀ t : Nat, N ≤ t → wordAt w t = false →
      drv (wordAt w) R (t + 4 * Q) 1 = drv (wordAt w) R t 1)
    (m : Nat)
    (hbuf : ∀ p : Nat, K + 1 ≤ p → p ≤ 8 + nearWallBuf8 j0 s →
      drv (wordAt w) R (4 * m) p = ether (j0 + p) s) :
    ∀ p : Nat, 1 ≤ p → p ≤ 8 → drv (wordAt w) R (4 * m) p = ether (j0 + p) s := by
  let Rm : Nat → Bool := drv (wordAt w) R (4 * m)
  rcases nearWall_eight_bit_flushes_col670_all_tails hmem Rm
      (fun p hp9 hhi => hbuf p (by omega) hhi) with hall8 | ⟨j0', s', d', t₀, hal', _, _, hentry⟩
  · exact hall8
  · refine False.elim (hnolock ⟨4 * m + t₀, 1, by decide, fun t ht hwt => ?_⟩)
    let u := t - 4 * m
    have hu_ge : t₀ ≤ u := by dsimp [u]; omega
    have hwu : wordAt w u = false := by
      have hw_eq : wordAt w (4 * m + u) = wordAt w u := by
        unfold wordAt; rw [show (4 * m + u) % 4 = u % 4 by omega]
      rw [← hw_eq, show 4 * m + u = t by dsimp [u]; omega]
      exact hwt
    have hlock := (col1_white_locked_at hal' d' t₀ Rm hentry).2 1 (by decide) u hu_ge hwu
    rw [Nat.mul_one, show t + 4 = 4 * m + (u + 4) by dsimp [u]; omega,
        drv_mul4_add w R m (u + 4) 1]
    conv => rhs; rw [show t = 4 * m + u by dsimp [u]; omega, drv_mul4_add w R m u 1]
    simpa [Rm] using hlock

/-- Singleton `eastRow T` westward Period-4 ether forcing (`∀ T, m : Nat`, `K ≤ 8`) under
`∀ u, center (T + u) = wordAt w u`. -/
theorem singleton_eastRow_westward_ether_forcing {T : Nat} {w : List Bool} {j0 s K : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hc : ∀ u : Nat, center (T + u) = wordAt w u) (hK : K ≤ 8) (m : Nat)
    (hbuf : ∀ p : Nat, K + 1 ≤ p → p ≤ 8 + nearWallBuf8 j0 s →
      drv (wordAt w) (eastRow T) (4 * m) p = ether (j0 + p) s) :
    ∀ p : Nat, 1 ≤ p → p ≤ 8 → drv (wordAt w) (eastRow T) (4 * m) p = ether (j0 + p) s :=
  drv_westward_ether_forcing hmem hK (eastRow T)
    (singleton_never_locks_white_col1_period_four hc) m hbuf

/-- Full-lattice singleton `cell (T + 4 * m)` westward Period-4 ether forcing (`∀ T, m : Nat`,
`K ≤ 8`) under `∀ u, center (T + u) = wordAt w u`. -/
theorem singleton_cell_westward_ether_forcing {T : Nat} {w : List Bool} {j0 s K : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hc : ∀ u : Nat, center (T + u) = wordAt w u) (hK : K ≤ 8) (m : Nat)
    (hbuf : ∀ p : Nat, K + 1 ≤ p → p ≤ 8 + nearWallBuf8 j0 s →
      cell (T + 4 * m) (p : Int) = ether (j0 + p) s) :
    ∀ p : Nat, 1 ≤ p → p ≤ 8 → cell (T + 4 * m) (p : Int) = ether (j0 + p) s := by
  intro p hp1 hp8
  rw [cell_eq_drv_of_center_tail hc (4 * m) p]
  refine singleton_eastRow_westward_ether_forcing hmem hc hK m (fun q hlo hhi => ?_) p hp1 hp8
  rw [← cell_eq_drv_of_center_tail hc (4 * m) q]
  exact hbuf q hlo hhi

/-- Least-Period-4 lift of westward ether forcing across all transients `T₀ : Nat`. -/
theorem singleton_least_period_four_westward_ether_forcing {T₀ : Nat}
    (hper4 : ∀ t : Nat, T₀ ≤ t → center (t + 4) = center t)
    (hnot2 : ¬ ∀ t : Nat, T₀ ≤ t → center (t + 2) = center t) :
    ∃ w : List Bool, ∃ T : Nat,
      w ∈ [w0001, w0011, w0111] ∧ T₀ ≤ T ∧ T ≤ T₀ + 3 ∧
      (∀ u : Nat, center (T + u) = wordAt w u) ∧
      ∀ j0 s K m : Nat,
        (w, j0, s) ∈ canonicalAlignmentsP4 → K ≤ 8 →
        (∀ p : Nat, K + 1 ≤ p → p ≤ 8 + nearWallBuf8 j0 s →
          drv (wordAt w) (eastRow T) (4 * m) p = ether (j0 + p) s) →
        ∀ p : Nat, 1 ≤ p → p ≤ 8 → drv (wordAt w) (eastRow T) (4 * m) p = ether (j0 + p) s := by
  obtain ⟨w, T, hw, hlo, hhi, hc, _⟩ :=
    singleton_least_period_four_never_enters_tower_all_d hper4 hnot2
  exact ⟨w, T, hw, hlo, hhi, hc,
    fun _ _ _ m hmem hK hbuf => singleton_eastRow_westward_ether_forcing hmem hc hK m hbuf⟩

end Ruliology.CellularAutomata.Rule30PeriodFourNearWallFlushing
