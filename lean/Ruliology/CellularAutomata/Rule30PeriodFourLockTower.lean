module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Parametric All-Depth Period-4 Sideways Ether-Lock Tower (`0001`, `0011`, `0111`)

Generalizes the Period-2 inductive brick lock-tower architecture (`Rule30EtherLockTower`) to all
three least-period-4 necklaces `w0001`, `w0011`, `w0111` (and all six upstream alignments in
`A0001`, `A0011`, `A0111`) toward `Rule30Ether.Lock`:

* `baseOffset j0 = (9 - j0 % 7) % 7` places column `depthAt j0 d = baseOffset j0 + 7 * d` on `B3`
  (`(j0 + depthAt j0 d) % 7 = 2`), yielding window widths `widthAt j0 d = baseOffset j0 + 13 + 7 * d`
  (`16 + 7d` and `17 + 7d` for `w0001`; `14 + 7d`, `15 + 7d`, `18 + 7d` for `w0011`; `13 + 7d` for
  `w0111`).
* `step1_frameAt`, `closed1_at`, `persists_at`: 1-tick phase-tracked window closure proved
  uniformly for all `d ∈ ℕ` by structural induction over 7-cell ether bricks, with no per-`d`
  kernel enumeration.
* `prefix_transfer_at`: entry at tick `t0` depends only on the first `widthAt j0 d + t0` cells of
  the right half, transferring the lock across every arbitrary infinite tail beyond.
* `col1_white_locked_at` and `lock_disjunct_of_entry_P4`: for every `d ∈ ℕ` (including `d = 0`,
  `W = 13` on `w0111`), entry at `t0` locks column `1` to period `4` across all white driver times
  from `t0` onward, directly discharging the masked-Jen disjunct of `Rule30Ether.Lock w`. When
  `0 < depthAt j0 d` (`∀ d` for `w0001`/`w0011`, and `∀ d ≥ 1` for `w0111`), `col1_all_time_periodic_at`
  locks column `1` to period `4` across all times `t ≥ t0`, while `w0111_rung0_black_time_split`
  proves `0 < depthAt j0 d` is sharp.
* `seedTowerAt`, `no_smaller_rung_at`, `first_rung_unbounded_P4`: explicit finitely supported seeds
  enter rung `d` at `t = 0` and avoid every shallower rung `e < d` (and every cross-alignment rung
  of smaller width) at all ticks `t ∈ ℕ`.
-/

@[expose] public section
set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PeriodFourLockTower

open Rule30Jen Rule30StripCertificates Rule30Ether
open Rule30ZeroBoundary (FinSupp)

/-! ### Exact `B3` Alignment Offsets and Tower Geometry -/

/-- Minimal offset `r ∈ {0..6}` placing column `j0 + r` on `B3` (`(j0 + r) % 7 = 2`). -/
def baseOffset (j0 : Nat) : Nat := (9 - j0 % 7) % 7

theorem baseOffset_lt (j0 : Nat) : baseOffset j0 < 7 := by
  unfold baseOffset; omega

theorem baseOffset_b3 (j0 : Nat) : (j0 + baseOffset j0) % 7 = 2 := by
  unfold baseOffset; omega

def depthAt (j0 d : Nat) : Nat := baseOffset j0 + 7 * d

def widthAt (j0 d : Nat) : Nat := baseOffset j0 + 13 + 7 * d

theorem depthAt_b3 (j0 d : Nat) : (j0 + depthAt j0 d) % 7 = 2 := by
  unfold depthAt baseOffset; omega

/-- Canonical ether column `j0` for `w0001` (`6`), `w0011` (`0`), and `w0111` (`2`). -/
def j0Of (w : List Bool) : Nat :=
  if w == w0001 then 6 else if w == w0011 then 0 else 2

/-- Canonical phase shift `s` for `w0001` (`0`), `w0011` (`0`), and `w0111` (`2`). -/
def shiftOf (w : List Bool) : Nat :=
  if w == w0111 then 2 else 0

/-- Canonical base offset `r_w ∈ {0..6}`: `3` for `w0001`, `2` for `w0011`, `0` for `w0111`. -/
def rOf (w : List Bool) : Nat := baseOffset (j0Of w)

/-- Canonical rung width `W_{w,d} = r_w + 13 + 7 * d`. -/
def widthP4 (w : List Bool) (d : Nat) : Nat := widthAt (j0Of w) d

theorem rOf_values : rOf w0001 = 3 ∧ rOf w0011 = 2 ∧ rOf w0111 = 0 := by decide

theorem widthP4_values (d : Nat) :
    widthP4 w0001 d = 16 + 7 * d ∧
    widthP4 w0011 d = 15 + 7 * d ∧
    widthP4 w0111 d = 13 + 7 * d := by
  have h1 : baseOffset (j0Of w0001) = 3 := by decide
  have h2 : baseOffset (j0Of w0011) = 2 := by decide
  have h3 : baseOffset (j0Of w0111) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> unfold widthP4 widthAt
  · rw [h1]
  · rw [h2]
  · rw [h3]

theorem aligned_canonical :
    ∀ w ∈ [w0001, w0011, w0111], aligned w (j0Of w) (shiftOf w) = true := by decide

/-! ### Inductive 7-Cell Ether Bricks and Window Frames -/

/-- Driven right-half window of width `W` (columns `1..W`) under `wordAt w` at tick `t`. -/
def winDrv (w : List Bool) (W : Nat) (R : Nat → Bool) (t : Nat) : List Bool :=
  rowOf (drv (wordAt w) R) t 0 W

def brickAt (j0 f : Nat) : List Bool := etherRow j0 (f % 4) 7

def frameAt (j0 : Nat) : Nat → Nat → List Bool → List Bool
  | 0, f, v => etherRow j0 (f % 4) (baseOffset j0) ++ v
  | d + 1, f, v => brickAt j0 f ++ frameAt j0 d f v

/-- Phase-tracked Period-4 ether-wall window predicate for alignment `(j0, s)` at rung `d`. -/
def InEtherWallAt (j0 s d φ : Nat) (win : List Bool) : Prop :=
  ∃ v, ((φ + s) % 4, v) ∈ wallStates ∧ win = frameAt j0 d (φ + s) v

/-- Canonical Period-4 ether-wall window predicate for `w ∈ {w0001, w0011, w0111}`. -/
def InEtherWallP4 (w : List Bool) (d φ : Nat) (win : List Bool) : Prop :=
  InEtherWallAt (j0Of w) (shiftOf w) d φ win

theorem wall_length : ∀ e ∈ wallStates, e.2.length = 13 := by decide

theorem frameAt_length (j0 d f : Nat) (v : List Bool) (hv : v.length = 13) :
    (frameAt j0 d f v).length = widthAt j0 d := by
  induction d with
  | zero => simp [frameAt, etherRow, length_seg, hv, widthAt]
  | succ d ih => simp [frameAt, brickAt, etherRow, length_seg, ih, widthAt]; omega

theorem seg_join (f : Nat → Bool) (m n : Nat) :
    seg f (m + n) = seg f m ++ seg (fun i => f (m + i)) n := by
  induction m generalizing f with
  | zero => simp [seg]
  | succ m ih =>
    rw [Nat.succ_add]
    change f 0 :: seg (fun i => f (i + 1)) (m + n) = f 0 :: (_ ++ _)
    rw [ih]
    congr 3
    funext i
    congr 1
    omega

theorem etherRow_congr {j0 j0' φ φ' : Nat} (hj : j0 % 7 = j0' % 7) (hφ : φ % 4 = φ' % 4)
    (b : Nat) : etherRow j0 φ b = etherRow j0' φ' b := by
  unfold etherRow
  apply Rule30Ether.seg_congr
  intro i _
  exact ether_congr (by omega) hφ

theorem frameAt_ether (j0 d f : Nat) (v : List Bool) :
    frameAt j0 d f v = etherRow j0 (f % 4) (depthAt j0 d) ++ v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show depthAt j0 (d + 1) = 7 + depthAt j0 d by unfold depthAt; omega]
    unfold etherRow
    rw [seg_join _ 7 (depthAt j0 d), frameAt, ih, List.append_assoc]
    congr 2
    apply Rule30Ether.seg_congr
    intro i _
    exact ether_congr (by omega) rfl

theorem frameAt_phase_mod (j0 d f : Nat) (v : List Bool) :
    frameAt j0 d (f % 4) v = frameAt j0 d f v := by
  rw [frameAt_ether, frameAt_ether, Nat.mod_mod]

/-! ### Uniform 1-Tick and 4-Tick Window Closure Across All Rungs `d ∈ ℕ` -/

def step1 (c0 : Bool) (win : List Bool) (x : Bool) : List Bool :=
  lin3 (c0 :: (win ++ [x]))

def wallStep (f : Nat) (v : List Bool) (x : Bool) : List Bool :=
  lin3 (ether 2 f :: (v ++ [x]))

theorem winDrv_step1 (w : List Bool) (W : Nat) (R : Nat → Bool) (t : Nat) :
    winDrv w W R (t + 1) = step1 (wordAt w t) (winDrv w W R t) (drv (wordAt w) R t (W + 1)) := by
  unfold winDrv step1
  rw [rowOf_succ (drv_isR30 _ _), drv_col0, Nat.zero_add]

theorem base_step1_fin :
    ∀ j0 : Fin 7, ∀ e ∈ wallStates, ∀ x : Bool,
      step1 (ether j0.val e.1) (frameAt j0.val 0 e.1 e.2) x =
        frameAt j0.val 0 ((e.1 + 1) % 4) (wallStep e.1 e.2 x) := by
  decide +kernel

theorem brick_junction_fin :
    ∀ j0 : Fin 7, ∀ f : Fin 4, ∀ h0 b1 : Bool, ∀ rest : List Bool,
      (ether j0.val f.val || (h0 == ether (j0.val + 1) f.val)) = true →
      lin3 (ether j0.val f.val :: (brickAt j0.val f.val ++ (h0 :: b1 :: rest))) =
        brickAt j0.val (f.val + 1) ++ lin3 (ether j0.val f.val :: h0 :: b1 :: rest) := by
  intro j0 f h0 b1 rest hmask
  have hcheck : ∀ j0 : Fin 7, ∀ f : Fin 4, ∀ h0 b1 : Bool,
      (ether j0.val f.val || (h0 == ether (j0.val + 1) f.val)) = true →
      lin3 (ether j0.val f.val :: (brickAt j0.val f.val ++ [h0, b1])) =
        brickAt j0.val (f.val + 1) ++ [rule (ether j0.val f.val) h0 b1] := by
    decide
  have h7 := hcheck j0 f h0 b1 hmask
  have lin3_split8 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool) (tl : List Bool),
      lin3 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] ++ lin3 (a8 :: a9 :: tl) =
        lin3 (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: tl) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 tl; rfl
  have hb : ∃ b0 b2 b3 b4 b5 b6 b7,
      brickAt j0.val f.val = [b0, b2, b3, b4, b5, b6, b7] := by
    refine ⟨ether (j0.val + 1) (f.val % 4), ether (j0.val + 2) (f.val % 4),
      ether (j0.val + 3) (f.val % 4), ether (j0.val + 4) (f.val % 4),
      ether (j0.val + 5) (f.val % 4), ether (j0.val + 6) (f.val % 4),
      ether (j0.val + 7) (f.val % 4), ?_⟩
    rfl
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, hbr⟩ := hb
  rw [hbr] at h7 ⊢
  simp only [List.cons_append, List.nil_append] at h7 ⊢
  rw [← lin3_split8 (ether j0.val f.val) s1 s2 s3 s4 s5 s6 s7 h0 b1 rest, h7]
  simp [lin3, rule]

theorem frameAt_mask (j0 d f : Nat) (v : List Bool) (hv : (f % 4, v) ∈ wallStates) :
    (ether (j0 % 7) (f % 4) || ((frameAt j0 d f v).headD false == ether (j0 % 7 + 1) (f % 4))) = true := by
  rw [frameAt_ether]
  rcases Nat.eq_zero_or_pos (depthAt j0 d) with h0 | hpos
  · have hj2 : j0 % 7 = 2 := by
      have hb := depthAt_b3 j0 d
      omega
    have heth0 : etherRow j0 (f % 4) (depthAt j0 d) = [] := by rw [h0]; rfl
    rw [heth0, List.nil_append, hj2]
    by_cases he : ether 2 (f % 4) = true
    · simp [he]
    · simp only [Bool.not_eq_true] at he
      have hw := (wall_facts hv).1 he
      rw [he, Bool.false_or, beq_iff_eq]
      exact hw
  · obtain ⟨m, hm⟩ : ∃ m, depthAt j0 d = m + 1 := ⟨depthAt j0 d - 1, by omega⟩
    rw [hm]
    have hhd : (etherRow j0 (f % 4) (m + 1) ++ v).headD false = ether (j0 + 1) (f % 4) := rfl
    rw [hhd, ether_congr (j := j0 + 1) (j' := j0 % 7 + 1) (by omega) rfl]
    simp

theorem frameAt_mod7 (j0 d f : Nat) (v : List Bool) :
    frameAt (j0 % 7) d f v = frameAt j0 d f v := by
  have hd : depthAt (j0 % 7) d = depthAt j0 d := by
    unfold depthAt baseOffset; rw [Nat.mod_mod]
  rw [frameAt_ether, frameAt_ether, hd]
  congr 1
  exact etherRow_congr (Nat.mod_mod j0 7) rfl _

theorem step1_frameAt (j0 d f : Nat) (v : List Bool) (hv : (f % 4, v) ∈ wallStates) (x : Bool) :
    step1 (ether j0 (f % 4)) (frameAt j0 d f v) x =
      frameAt j0 d (f + 1) (wallStep (f % 4) v x) := by
  have hc0 : ether j0 (f % 4) = ether (j0 % 7) (f % 4) := ether_congr (by omega) rfl
  rw [hc0, ← frameAt_mod7 j0 d f v, ← frameAt_mod7 j0 d (f + 1)]
  induction d with
  | zero =>
    have hb := base_step1_fin ⟨j0 % 7, Nat.mod_lt _ (by decide)⟩ (f % 4, v) hv x
    simpa only [frameAt_phase_mod, show (f % 4 + 1) % 4 = (f + 1) % 4 by omega] using hb
  | succ d ih =>
    have hlen : (frameAt (j0 % 7) d f v ++ [x]).length ≥ 2 := by
      rw [List.length_append, frameAt_length _ _ _ _ (wall_length _ hv)]
      unfold widthAt; omega
    obtain ⟨h0, b1, rest, hlist⟩ : ∃ h0 b1 rest, frameAt (j0 % 7) d f v ++ [x] = h0 :: b1 :: rest := by
      cases l1 : frameAt (j0 % 7) d f v ++ [x] with
      | nil => rw [l1] at hlen; contradiction
      | cons a l2 =>
        cases l2 with
        | nil => rw [l1] at hlen; simp at hlen
        | cons b tl => exact ⟨a, b, tl, rfl⟩
    have hhead : h0 = (frameAt (j0 % 7) d f v).headD false := by
      have hne : frameAt (j0 % 7) d f v ≠ [] := by
        intro hnil
        have := frameAt_length (j0 % 7) d f v (wall_length _ hv)
        rw [hnil] at this
        unfold widthAt at this; simp only [List.length_nil] at this; omega
      cases hf : frameAt (j0 % 7) d f v with
      | nil => exact absurd hf hne
      | cons a tl =>
        rw [hf, List.cons_append] at hlist
        injection hlist with ha _
        simpa using ha.symm
    have hmask : (ether (j0 % 7) (f % 4) || (h0 == ether (j0 % 7 + 1) (f % 4))) = true := by
      rw [hhead, frameAt_mod7]
      exact frameAt_mask j0 d f v hv
    unfold step1
    rw [frameAt, List.append_assoc, hlist]
    have hj := brick_junction_fin ⟨j0 % 7, Nat.mod_lt _ (by decide)⟩ ⟨f % 4, Nat.mod_lt _ (by decide)⟩
      h0 b1 rest hmask
    have hbr1 : brickAt (j0 % 7) (f % 4) = brickAt (j0 % 7) f := by
      unfold brickAt; rw [Nat.mod_mod]
    have hbr2 : brickAt (j0 % 7) (f % 4 + 1) = brickAt (j0 % 7) (f + 1) := by
      unfold brickAt; rw [show (f % 4 + 1) % 4 = (f + 1) % 4 by omega]
    rw [hbr1, hbr2] at hj
    rw [hj, ← hlist]
    change brickAt (j0 % 7) (f + 1) ++ step1 (ether (j0 % 7) (f % 4)) (frameAt (j0 % 7) d f v) x =
      brickAt (j0 % 7) (f + 1) ++ frameAt (j0 % 7) d (f + 1) (wallStep (f % 4) v x)
    rw [ih]

/-- **1-Tick Closure.** Every window in `InEtherWallAt j0 s d φ` steps into `InEtherWallAt j0 s d (φ + 1)`
under any right boundary cell `x : Bool`. -/
theorem closed1_at {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d φ : Nat) {win : List Bool} (h : InEtherWallAt j0 s d φ win) (x : Bool) :
    InEtherWallAt j0 s d (φ + 1) (step1 (wordAt w φ) win x) := by
  obtain ⟨v, hv, rfl⟩ := h
  have hc0 : wordAt w φ = ether j0 ((φ + s) % 4) := by
    rw [← aligned_spec hal φ]
    exact ether_congr rfl (by omega)
  rw [hc0, step1_frameAt j0 d (φ + s) v hv x]
  refine ⟨wallStep ((φ + s) % 4) v x, ?_, ?_⟩
  · have hw := (wall_facts hv).2 x
    rwa [show ((φ + s) % 4 + 1) % 4 = (φ + 1 + s) % 4 by omega] at hw
  · rw [show φ + 1 + s = φ + s + 1 by omega]

theorem inEtherWallAt_phase_mod (j0 s d φ : Nat) (win : List Bool) :
    InEtherWallAt j0 s d (φ % 4) win ↔ InEtherWallAt j0 s d φ win := by
  unfold InEtherWallAt
  have hm : (φ % 4 + s) % 4 = (φ + s) % 4 := by omega
  constructor <;> rintro ⟨v, hv, hwin⟩ <;> refine ⟨v, ?_, ?_⟩
  · rwa [← hm]
  · rw [hwin, ← frameAt_phase_mod j0 d (φ + s), ← hm, frameAt_phase_mod]
  · rwa [hm]
  · rw [hwin, ← frameAt_phase_mod j0 d (φ % 4 + s), hm, frameAt_phase_mod]

/-- **All-Tick Persistence.** Once `R` enters `InEtherWallAt j0 s d (t0 % 4)` at tick `t0`, it
stays in `InEtherWallAt j0 s d ((t0 + n) % 4)` for all `n ∈ ℕ`, regardless of the tail beyond
`widthAt j0 d`. -/
theorem persists_at {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d t0 : Nat) (R : Nat → Bool)
    (h0 : InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) R t0)) (n : Nat) :
    InEtherWallAt j0 s d ((t0 + n) % 4) (winDrv w (widthAt j0 d) R (t0 + n)) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [show t0 + (n + 1) = (t0 + n) + 1 by omega, winDrv_step1]
    have hw : wordAt w (t0 + n) = wordAt w ((t0 + n) % 4) := by
      unfold wordAt; rw [Nat.mod_mod]
    rw [hw]
    have hc := closed1_at hal d ((t0 + n) % 4) ih (drv (wordAt w) R (t0 + n) (widthAt j0 d + 1))
    have hc' := (inEtherWallAt_phase_mod j0 s d ((t0 + n) % 4 + 1) _).mpr hc
    rwa [show ((t0 + n) % 4 + 1) % 4 = (t0 + (n + 1)) % 4 by omega] at hc'

/-- **4-Tick Period Invariance.** Every 4 ticks returns to the exact same phase class `t0 % 4`. -/
theorem persists4_at {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d t0 : Nat) (R : Nat → Bool)
    (h0 : InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) R t0)) (m : Nat) :
    InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) R (t0 + 4 * m)) := by
  have hp := persists_at hal d t0 R h0 (4 * m)
  rwa [show (t0 + 4 * m) % 4 = t0 % 4 by omega] at hp

/-! ### Prefix Transfer Across Arbitrary Infinite Tails -/

theorem winDrv_prefix_congr (w : List Bool) (R S : Nat → Bool) :
    ∀ t k W, (∀ i, i < k + W + t → S (i + 1) = R (i + 1)) →
      rowOf (drv (wordAt w) S) t k W = rowOf (drv (wordAt w) R) t k W
  | 0, k, W, pre => by
    unfold rowOf
    apply Rule30Ether.seg_congr
    intro i hi
    rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
    exact pre (k + i) (by omega)
  | t + 1, k, W, pre => by
    rw [rowOf_succ (drv_isR30 _ _), rowOf_succ (drv_isR30 _ _)]
    have hleft : drv (wordAt w) S t k = drv (wordAt w) R t k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [drv_col0, drv_col0]
      · have e := winDrv_prefix_congr w R S t (k - 1) 1 (fun i hi => pre i (by omega))
        have h1 := rowOf_head (drv (wordAt w) S) t (k - 1) 0
        have h2 := rowOf_head (drv (wordAt w) R) t (k - 1) 0
        rw [show k - 1 + 1 = k by omega] at h1 h2
        rw [← h1, ← h2, e]
    have hmid := winDrv_prefix_congr w R S t k W (fun i hi => pre i (by omega))
    have hright : drv (wordAt w) S t (k + W + 1) = drv (wordAt w) R t (k + W + 1) := by
      have e := winDrv_prefix_congr w R S t (k + W) 1 (fun i hi => pre i (by omega))
      have h1 := rowOf_head (drv (wordAt w) S) t (k + W) 0
      have h2 := rowOf_head (drv (wordAt w) R) t (k + W) 0
      rw [← h1, ← h2, e]
    rw [hleft, hmid, hright]

/-- **All-Tail Prefix Transfer.** Any right half `S` matching `R` on cells `1 .. widthAt j0 d + t0`
enters the exact same lock state at tick `t0`, for any infinite continuation beyond. -/
theorem prefix_transfer_at (w : List Bool) (j0 s d t0 : Nat) (R S : Nat → Bool)
    (pre : ∀ i, i < widthAt j0 d + t0 → S (i + 1) = R (i + 1))
    (h : InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) R t0)) :
    InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) S t0) := by
  have heq : winDrv w (widthAt j0 d) S t0 = winDrv w (widthAt j0 d) R t0 :=
    winDrv_prefix_congr w R S t0 0 (widthAt j0 d) (by simpa using pre)
  rwa [heq]

/-! ### Column-`1` Period-4 Laws and Direct `Rule30Ether.Lock` Satisfaction -/

theorem head_frameAt_white {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d φ : Nat) {win : List Bool} (h : InEtherWallAt j0 s d φ win)
    (hwhite : wordAt w φ = false) :
    win.headD false = ether (j0 + 1) (φ + s) := by
  obtain ⟨v, hv, rfl⟩ := h
  rw [frameAt_ether]
  rcases Nat.eq_zero_or_pos (depthAt j0 d) with h0 | hpos
  · have hj2 : j0 % 7 = 2 := by
      have hb := depthAt_b3 j0 d; omega
    have heth0 : etherRow j0 ((φ + s) % 4) (depthAt j0 d) = [] := by rw [h0]; rfl
    rw [heth0, List.nil_append]
    have hw2 : ether 2 ((φ + s) % 4) = false := by
      have e := aligned_spec hal φ
      rw [hwhite] at e
      rw [← e]
      exact ether_congr (by omega) (by omega)
    have hhd := (wall_facts hv).1 hw2
    rw [hhd]
    exact ether_congr (by omega) (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, depthAt j0 d = m + 1 := ⟨depthAt j0 d - 1, by omega⟩
    rw [hm]
    show ether (j0 + 1) ((φ + s) % 4) = ether (j0 + 1) (φ + s)
    exact ether_congr rfl (by omega)

theorem head_frameAt_pos (j0 s d φ : Nat) (hpos : 0 < depthAt j0 d)
    {win : List Bool} (h : InEtherWallAt j0 s d φ win) :
    win.headD false = ether (j0 + 1) (φ + s) := by
  obtain ⟨v, _, rfl⟩ := h
  rw [frameAt_ether]
  obtain ⟨m, hm⟩ : ∃ m, depthAt j0 d = m + 1 := ⟨depthAt j0 d - 1, by omega⟩
  rw [hm]
  show ether (j0 + 1) ((φ + s) % 4) = ether (j0 + 1) (φ + s)
  exact ether_congr rfl (by omega)

/-- **Universal White-Time Column-1 Lock (`∀ d ∈ ℕ`).** For every rung `d ∈ ℕ` (including `d = 0`
on `w0111` where `W = 13`), entry at `t0` forces `drv (wordAt w) R t 1 = ether (j0 + 1) (t + s)`
and 4-periodicity `drv (wordAt w) R (t + 4 * Q) 1 = drv (wordAt w) R t 1` at every white driver
time `t ≥ t0`, directly satisfying the first disjunct of `Rule30Ether.Lock w`. -/
theorem col1_white_locked_at {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d t0 : Nat) (R : Nat → Bool)
    (h0 : InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) R t0)) :
    (∀ t, t0 ≤ t → wordAt w t = false → drv (wordAt w) R t 1 = ether (j0 + 1) (t + s)) ∧
    (∀ Q, 0 < Q → ∀ t, t0 ≤ t → wordAt w t = false →
      drv (wordAt w) R (t + 4 * Q) 1 = drv (wordAt w) R t 1) := by
  have key : ∀ t, t0 ≤ t → wordAt w t = false → drv (wordAt w) R t 1 = ether (j0 + 1) (t + s) := by
    intro t ht hw
    have hp := persists_at hal d t0 R h0 (t - t0)
    rw [show t0 + (t - t0) = t by omega] at hp
    have hw_mod : wordAt w (t % 4) = false := by unfold wordAt at hw ⊢; rwa [Nat.mod_mod]
    have hhd := head_frameAt_white hal d (t % 4) hp hw_mod
    have hw1 : (winDrv w (widthAt j0 d) R t).headD false = drv (wordAt w) R t 1 := by
      unfold winDrv
      rw [show widthAt j0 d = (baseOffset j0 + 12 + 7 * d) + 1 by unfold widthAt; omega]
      exact rowOf_head _ t 0 _
    rw [← hw1, hhd]
    exact ether_congr rfl (by omega)
  refine ⟨key, fun Q _ t ht hw => ?_⟩
  have hw4 : wordAt w (t + 4 * Q) = false := by rw [wordAt_period]; exact hw
  rw [key (t + 4 * Q) (by omega) hw4, key t ht hw]
  exact ether_congr rfl (by omega)

/-- **All-Time Period-4 Column-1 Lock (`0 < depthAt j0 d`).** Whenever `0 < depthAt j0 d` (every
`d ∈ ℕ` for `w0001` and `w0011`, and every `d ≥ 1` for `w0111`), entry at `t0` forces unconditional
period-4 column `1` across all phases (`drv (wordAt w) R (t0 + 4 * n) 1 = ether (j0 + 1) (t0 + s)`
and `EventuallyPeriodic (fun t => drv (wordAt w) R t 1)`). -/
theorem col1_all_time_periodic_at {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d t0 : Nat) (hpos : 0 < depthAt j0 d) (R : Nat → Bool)
    (h0 : InEtherWallAt j0 s d (t0 % 4) (winDrv w (widthAt j0 d) R t0)) :
    (∀ t, t0 ≤ t → drv (wordAt w) R t 1 = ether (j0 + 1) (t + s)) ∧
    (∀ n, drv (wordAt w) R (t0 + 4 * n) 1 = ether (j0 + 1) (t0 + s)) ∧
    EventuallyPeriodic (fun t => drv (wordAt w) R t 1) := by
  have key : ∀ t, t0 ≤ t → drv (wordAt w) R t 1 = ether (j0 + 1) (t + s) := by
    intro t ht
    have hp := persists_at hal d t0 R h0 (t - t0)
    rw [show t0 + (t - t0) = t by omega] at hp
    have hhd := head_frameAt_pos j0 s d (t % 4) hpos hp
    have hw1 : (winDrv w (widthAt j0 d) R t).headD false = drv (wordAt w) R t 1 := by
      unfold winDrv
      rw [show widthAt j0 d = (baseOffset j0 + 12 + 7 * d) + 1 by unfold widthAt; omega]
      exact rowOf_head _ t 0 _
    rw [← hw1, hhd]
    exact ether_congr rfl (by omega)
  refine ⟨key, fun n => ?_, ⟨t0, 4, by decide, fun t ht => ?_⟩⟩
  · rw [key (t0 + 4 * n) (by omega)]
    exact ether_congr rfl (by omega)
  · dsimp only
    rw [key (t + 4) (by omega), key t ht]
    exact ether_congr rfl (by omega)

/-- **Direct `Rule30Ether.Lock` Disjunct for All-Tail Prefix Families (`∀ d ∈ ℕ`).** -/
theorem lock_disjunct_of_entry_P4 {w : List Bool} (hw : w ∈ [w0001, w0011, w0111])
    (d t0 : Nat) (R S : Nat → Bool)
    (pre : ∀ i, i < widthP4 w d + t0 → S (i + 1) = R (i + 1))
    (h0 : InEtherWallP4 w d (t0 % 4) (winDrv w (widthP4 w d) R t0)) :
    (∃ N Q, 0 < Q ∧ ∀ t, N ≤ t → wordAt w t = false →
        drv (wordAt w) S (t + 4 * Q) 1 = drv (wordAt w) S t 1) ∨
    (∃ q, 1 ≤ q ∧ EventuallyPeriodic (fun t => drv (wordAt w) S t q)) := by
  left
  have hal := aligned_canonical w hw
  have hS := prefix_transfer_at w (j0Of w) (shiftOf w) d t0 R S pre h0
  exact ⟨t0, 1, by decide, (col1_white_locked_at hal d t0 S hS).2 1 (by decide)⟩

/-! ### Explicit Finite Seeds at Every Rung `d ∈ ℕ` Avoiding All Shallower Rungs `e < d` -/

def ws1 : List Bool :=
  [false, true, true, false, false, false, true, true, false, true, false, false, false]
def ws3 : List Bool :=
  [false, true, true, true, true, true, false, true, false, false, false, false, false]

def seedWall (s : Nat) : List Bool :=
  match s % 4 with
  | 0 => ws0
  | 1 => ws1
  | 2 => ws2
  | _ => ws3

theorem seedWall_mem (s : Nat) : (s % 4, seedWall s) ∈ wallStates := by
  have : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [seedWall, h] <;> decide

theorem seedWall_len (s : Nat) : (seedWall s).length = 13 :=
  wall_length _ (seedWall_mem s)

/-- Explicit right-half seed at rung `d` for alignment `(j0, s)`. -/
def seedTowerAt (j0 s d : Nat) : Nat → Bool :=
  config j0 s (depthAt j0 d) (seedWall s)

/-- Canonical right-half seed at rung `d` for `w ∈ {w0001, w0011, w0111}`. -/
def seedTowerP4 (w : List Bool) (d : Nat) : Nat → Bool :=
  seedTowerAt (j0Of w) (shiftOf w) d

theorem seed_finite_at (j0 s d : Nat) :
    FinSupp (seedTowerAt j0 s d) ∧ ∀ p, widthAt j0 d < p → seedTowerAt j0 s d p = false := by
  have hsupp : ∀ p, widthAt j0 d < p → seedTowerAt j0 s d p = false := by
    intro p hp
    exact config_finite j0 s (depthAt j0 d) (seedWall s) p (by unfold widthAt depthAt at *; omega)
  exact ⟨⟨widthAt j0 d, hsupp⟩, hsupp⟩

theorem list_getD_append_left (a b : List Bool) (i : Nat) (hi : i < a.length) :
    (a ++ b).getD i false = a.getD i false := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

theorem list_getD_append_right (a b : List Bool) (i : Nat) (hi : a.length ≤ i) :
    (a ++ b).getD i false = b.getD (i - a.length) false := by
  induction a generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      rw [ih i (by simp at hi; omega)]
      congr 1; omega

theorem seed_entry_at (w : List Bool) (j0 s d : Nat) :
    InEtherWallAt j0 s d 0 (winDrv w (widthAt j0 d) (seedTowerAt j0 s d) 0) := by
  refine ⟨seedWall s, by simpa using seedWall_mem s, ?_⟩
  rw [Nat.zero_add, frameAt_ether]
  have hlen : (etherRow j0 (s % 4) (depthAt j0 d) ++ seedWall s).length = widthAt j0 d := by
    rw [List.length_append, etherRow, length_seg, seedWall_len]; unfold widthAt depthAt; omega
  unfold winDrv rowOf
  rw [← hlen]
  conv => rhs; rw [← seg_getD_self (etherRow j0 (s % 4) (depthAt j0 d) ++ seedWall s)]
  apply Rule30Ether.seg_congr
  intro i hi
  have hiW : i < widthAt j0 d := by rwa [hlen] at hi
  rw [Nat.zero_add, drv_init _ _ _ (by omega)]
  unfold seedTowerAt config
  by_cases hle : i + 1 ≤ depthAt j0 d
  · rw [ite_eq_left ⟨by omega, hle⟩,
      list_getD_append_left _ _ i (by simp [etherRow, length_seg]; omega)]
    have hget : (etherRow j0 (s % 4) (depthAt j0 d)).getD i false = ether (j0 + (i + 1)) (s % 4) := by
      have hseg : ∀ (n : Nat) (f : Nat → Bool) (idx : Nat), idx < n → (seg f n).getD idx false = f idx := by
        intro n
        induction n with
        | zero => intro _ _ hlt; omega
        | succ n ih =>
          intro f idx hlt
          cases idx with
          | zero => rfl
          | succ idx => exact ih (fun k => f (k + 1)) idx (by omega)
      exact hseg (depthAt j0 d) _ i (by omega)
    rw [hget]
    exact ether_congr rfl (by omega)
  · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by unfold widthAt at hiW; unfold depthAt; omega⟩,
      list_getD_append_right _ _ i (by simp [etherRow, length_seg]; omega)]
    simp only [etherRow, length_seg]
    congr 1
    omega

def ws2Alt : List Bool :=
  [false, false, true, false, false, true, false, true, false, false, false, false, false]

/-- Sharpness of `0 < depthAt j0 d` on `w0111`: at `d = 0` (`W = 13`, `r_{0111} = 0`),
`config 2 2 0 ws2Alt` enters `InEtherWallP4 w0111 0 0` and locks white driver times (`t % 4 = 0`),
yet column `1` differs between black driver ticks `t = 1` and `t = 5`. -/
theorem w0111_rung0_black_time_split :
    InEtherWallP4 w0111 0 0 (winDrv w0111 (widthP4 w0111 0) (config 2 2 0 ws2Alt) 0) ∧
    drv (wordAt w0111) (config 2 2 0 ws2Alt) 1 1 = false ∧
    drv (wordAt w0111) (config 2 2 0 ws2Alt) 5 1 = true := by
  refine ⟨⟨ws2Alt, by decide, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- No 13-cell wall state begins with the 7-cell pure ether block right of `B3`. -/
theorem wall_take7_ne_ether :
    ∀ a ∈ wallStates, ∀ f : Fin 4, a.2.take 7 ≠ etherRow 2 f.val 7 := by
  decide

/-- No 13-cell wall state is a pure-ether segment at any offset or phase. -/
theorem wall_ne_pure_ether13 :
    ∀ a ∈ wallStates, ∀ k : Fin 7, ∀ f : Fin 4, a.2 ≠ etherRow k.val f.val 13 := by
  decide +kernel

theorem seg_take : ∀ (m n : Nat) (f : Nat → Bool), n ≤ m → (seg f m).take n = seg f n
  | _, 0, _, _ => rfl
  | 0, _ + 1, _, h => absurd h (by omega)
  | m + 1, n + 1, f, h => by
    show f 0 :: (seg (fun i => f (i + 1)) m).take n = f 0 :: seg (fun i => f (i + 1)) n
    rw [seg_take m n _ (by omega)]

theorem no_short_frame_at (j0 e d f g : Nat) (hlt : e < d) (v u tail : List Bool)
    (hu : (g % 4, u) ∈ wallStates) :
    frameAt j0 d f v ≠ frameAt j0 e g u ++ tail := by
  intro heq
  rw [frameAt_ether, frameAt_ether, List.append_assoc] at heq
  have hsplit : depthAt j0 d = depthAt j0 e + (7 + 7 * (d - 1 - e)) := by
    unfold depthAt; omega
  rw [hsplit] at heq
  unfold etherRow at heq
  rw [seg_join _ (depthAt j0 e) (7 + 7 * (d - 1 - e)),
    seg_join _ 7 (7 * (d - 1 - e)), List.append_assoc, List.append_assoc] at heq
  have hdrop := congrArg (List.drop (depthAt j0 e)) heq
  rw [List.drop_left' (length_seg _ _), List.drop_left' (length_seg _ _)] at hdrop
  have htake := congrArg (List.take 7) hdrop
  rw [List.take_append_of_le_length (by rw [length_seg]; omega),
    List.take_of_length_le (by rw [length_seg]; exact Nat.le_refl 7),
    List.take_append_of_le_length (by rw [wall_length _ hu]; decide)] at htake
  have heth2 : seg (fun i => ether (j0 + (depthAt j0 e + i + 1)) (f % 4)) 7 =
      etherRow 2 (f % 4) 7 := by
    unfold etherRow
    apply Rule30Ether.seg_congr
    intro i _
    have hb3 := depthAt_b3 j0 e
    exact ether_congr (by omega) rfl
  rw [heth2] at htake
  exact wall_take7_ne_ether (g % 4, u) hu ⟨f % 4, Nat.mod_lt _ (by decide)⟩ htake.symm

/-- **Strict Rung Separation (`e < d`).** `seedTowerAt j0 s d` never enters any shallower rung
`e < d` at any tick `t ∈ ℕ` or for any phase index `φ ∈ ℕ`. -/
theorem no_smaller_rung_at {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d e : Nat) (hlt : e < d) (t φ : Nat) :
    ¬ InEtherWallAt j0 s e φ (winDrv w (widthAt j0 e) (seedTowerAt j0 s d) t) := by
  have hp := persists_at hal d 0 (seedTowerAt j0 s d) (seed_entry_at w j0 s d) t
  simp only [Nat.zero_add] at hp
  obtain ⟨v, _, hv⟩ := hp
  rintro ⟨u, hu, he⟩
  let big := winDrv w (widthAt j0 d) (seedTowerAt j0 s d) t
  have htake : big.take (widthAt j0 e) = winDrv w (widthAt j0 e) (seedTowerAt j0 s d) t := by
    apply seg_take
    unfold widthAt; omega
  have hjoin : frameAt j0 d (t % 4 + s) v = frameAt j0 e (φ + s) u ++ big.drop (widthAt j0 e) := by
    rw [← hv, ← he, ← htake, List.take_append_drop]
  exact no_short_frame_at j0 e d (t % 4 + s) (φ + s) hlt v u _ hu hjoin

/-- **Cross-Alignment Rung Avoidance.** Whenever `widthAt j0' e ≤ depthAt j0 d`, `seedTowerAt j0 s d`
never enters rung `e` of any alignment `(j0', s')` at any tick `t ∈ ℕ`. -/
theorem no_cross_alignment_rung_of_le {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d j0' s' e : Nat) (hle : widthAt j0' e ≤ depthAt j0 d) (t φ : Nat) :
    ¬ InEtherWallAt j0' s' e φ (winDrv w (widthAt j0' e) (seedTowerAt j0 s d) t) := by
  have hp := persists_at hal d 0 (seedTowerAt j0 s d) (seed_entry_at w j0 s d) t
  simp only [Nat.zero_add] at hp
  obtain ⟨v, _, hv⟩ := hp
  rintro ⟨u, hu, he⟩
  have htake : (winDrv w (widthAt j0 d) (seedTowerAt j0 s d) t).take (widthAt j0' e) =
      winDrv w (widthAt j0' e) (seedTowerAt j0 s d) t :=
    seg_take _ _ _ (by unfold widthAt depthAt at *; omega)
  rw [hv, frameAt_ether,
    List.take_append_of_le_length (by rw [etherRow, length_seg]; exact hle)] at htake
  unfold etherRow at htake
  rw [seg_take _ _ _ hle] at htake
  rw [← htake, frameAt_ether] at he
  have hsplit : widthAt j0' e = depthAt j0' e + 13 := by unfold widthAt depthAt; omega
  rw [hsplit, seg_join _ (depthAt j0' e) 13] at he
  have hdrop := congrArg (List.drop (depthAt j0' e)) he
  rw [List.drop_left' (length_seg _ _), List.drop_left' (by rw [etherRow, length_seg])] at hdrop
  have heth13 : seg (fun i => ether (j0 + (depthAt j0' e + i + 1)) ((t % 4 + s) % 4)) 13 =
      etherRow ((j0 + depthAt j0' e) % 7) ((t % 4 + s) % 4) 13 := by
    unfold etherRow
    apply Rule30Ether.seg_congr
    intro i _
    exact ether_congr (by omega) rfl
  rw [heth13] at hdrop
  exact wall_ne_pure_ether13 ((φ + s') % 4, u) hu
    ⟨(j0 + depthAt j0' e) % 7, Nat.mod_lt _ (by decide)⟩
    ⟨(t % 4 + s) % 4, Nat.mod_lt _ (by decide)⟩ hdrop.symm

/-- **Unbounded First-Rung Width Across All Three Least-Period-4 Words (`w0001`, `w0011`, `w0111`).**
For any width bound `B` and each `w ∈ [w0001, w0011, w0111]`, there is an explicit `FinSupp` seed
entering `InEtherWallP4 w d` at `t = 0` (locking column `1` to period `4` on all times `t ≥ 0`),
while avoiding every rung of width `≤ B` across **every** alignment `(j0', s')` at all times `t`. -/
theorem first_rung_unbounded_P4 (B : Nat) :
    ∀ w ∈ [w0001, w0011, w0111], ∃ d : Nat,
      B < widthP4 w d ∧
      FinSupp (seedTowerP4 w d) ∧
      InEtherWallP4 w d 0 (winDrv w (widthP4 w d) (seedTowerP4 w d) 0) ∧
      (∀ t, drv (wordAt w) (seedTowerP4 w d) (t + 4) 1 = drv (wordAt w) (seedTowerP4 w d) t 1) ∧
      (∀ e, e < d → ∀ t φ, ¬ InEtherWallP4 w e φ (winDrv w (widthP4 w e) (seedTowerP4 w d) t)) ∧
      (∀ j0' s' e, widthAt j0' e ≤ B → ∀ t φ,
        ¬ InEtherWallAt j0' s' e φ (winDrv w (widthAt j0' e) (seedTowerP4 w d) t)) := by
  intro w hw
  have hal := aligned_canonical w hw
  let d := B + 1
  have hpos : 0 < depthAt (j0Of w) d := by unfold depthAt d; omega
  have hper := (col1_all_time_periodic_at hal d 0 hpos (seedTowerP4 w d)
    (seed_entry_at w (j0Of w) (shiftOf w) d)).1
  refine ⟨d, by unfold widthP4 widthAt d; omega,
    (seed_finite_at (j0Of w) (shiftOf w) d).1,
    seed_entry_at w (j0Of w) (shiftOf w) d,
    fun t => ?_,
    fun e hlt t φ => no_smaller_rung_at hal d e hlt t φ,
    fun j0' s' e hle t φ =>
      no_cross_alignment_rung_of_le hal d j0' s' e (by unfold depthAt d; omega) t φ⟩
  rw [hper (t + 4) (by omega), hper t (by omega)]
  exact ether_congr rfl (by omega)

/-! ### Bridge to `Rule30Ether.S0001`, Tower Dichotomy → `Lock`, and `B2` Ether-Left Witness -/

/-- Rung `0` of `(w0001, 6, 0)` (width `16`, `109` states) coincides with `Rule30Ether.S0001`. -/
theorem rung0_0001_matches_S0001 :
    (wallStates.map fun e => (e.1, frameAt 6 0 e.1 e.2)) = S0001 := by
  decide +kernel

/-- **Tower Dichotomy Implies `Rule30Ether.Lock`.** If every finitely supported right half driven
by `w` either enters `InEtherWallAt j0 s d (t0 % 4)` for some aligned `(j0, s) ∈ A`, rung `d ∈ ℕ`,
and tick `t0 ∈ ℕ`, or has an eventually periodic column `q ≥ 1` (or white-masked column `1`), then
`Rule30Ether.Lock w` holds (and `lock_excludes` rules out `w^∞` on `center`). -/
theorem lock_of_tower_dichotomy (w : List Bool) (A : List (Nat × Nat))
    (hal : ∀ a ∈ A, aligned w a.1 a.2 = true)
    (hdich : ∀ (R : Nat → Bool) (n : Nat), (∀ p, n < p → R p = false) →
      (∃ a ∈ A, ∃ d t0 : Nat, InEtherWallAt a.1 a.2 d (t0 % 4) (winDrv w (widthAt a.1 d) R t0)) ∨
      (∃ q, 1 ≤ q ∧ EventuallyPeriodic (fun t => drv (wordAt w) R t q))) :
    Lock w := by
  intro R n hfin
  rcases hdich R n hfin with ⟨⟨j0, s⟩, ha, d, t0, hentry⟩ | hper
  · left
    exact ⟨t0, 1, by decide, (col1_white_locked_at (hal (j0, s) ha) d t0 R hentry).2 1 (by decide)⟩
  · right
    exact hper

/-- Spatial-period-7 left ether glued to `R` at `p > 0` and `c0` at `p = 0`. -/
def glueEtherLeft (j0 s : Nat) (c0 : Bool) (R : Nat → Bool) (p : Int) : Bool :=
  if p < 0 then ether (j0 + 6 * (-p).toNat) s
  else if p = 0 then c0 else R p.toNat

theorem evol_glueEtherLeft {w : List Bool} {j0 s : Nat} (hal : aligned w j0 s = true)
    (d : Nat) :
    ∀ (t : Nat) (p : Int),
      Rule30Realization.evol (glueEtherLeft j0 s (wordAt w 0) (seedTowerAt j0 s d)) t p =
        if p ≤ 0 then ether (j0 + 6 * (-p).toNat) (t + s)
        else drv (wordAt w) (seedTowerAt j0 s d) t p.toNat
  | 0, p => by
    show glueEtherLeft j0 s (wordAt w 0) (seedTowerAt j0 s d) p = _
    by_cases hp : p < 0
    · simp [glueEtherLeft, hp, show p ≤ 0 by omega]
    · by_cases hp0 : p = 0
      · subst hp0
        simp [glueEtherLeft, ← aligned_spec hal 0]
      · simp [glueEtherLeft, hp, hp0, show ¬ p ≤ 0 by omega,
          drv_init _ _ p.toNat (by omega)]
  | t + 1, p => by
    show rule _ _ _ = _
    rw [evol_glueEtherLeft hal d t (p - 1),
        evol_glueEtherLeft hal d t p,
        evol_glueEtherLeft hal d t (p + 1)]
    by_cases hneg : p < 0
    · simp only [show p - 1 ≤ 0 by omega, show p ≤ 0 by omega, ↓reduceIte]
      by_cases hp1 : p + 1 ≤ 0
      · simp only [hp1, ↓reduceIte]
        have e1 : ether (j0 + 6 * (-(p - 1)).toNat) (t + s) =
            ether (j0 + 6 * (-p).toNat + 6) (t + s) := ether_congr (by omega) rfl
        have e3 : ether (j0 + 6 * (-(p + 1)).toNat) (t + s) =
            ether (j0 + 6 * (-p).toNat + 1) (t + s) := ether_congr (by omega) rfl
        rw [e1, e3, show t + 1 + s = (t + s) + 1 by omega, ether_rule]
      · have hpm1 : p = -1 := by omega
        subst hpm1
        simp only [show ¬ ((-1 : Int) + 1 ≤ 0) by omega, ↓reduceIte]
        have e1 : ether (j0 + 6 * (-((-1 : Int) - 1)).toNat) (t + s) =
            ether (j0 + 6 + 6) (t + s) := ether_congr (by omega) rfl
        have e2 : ether (j0 + 6 * (-(-1 : Int)).toNat) (t + s) = ether (j0 + 6) (t + s) := rfl
        have e2' : ether (j0 + 6 * (-(-1 : Int)).toNat) (t + 1 + s) =
            ether (j0 + 6) ((t + s) + 1) := ether_congr rfl (by omega)
        have e3 : drv (wordAt w) (seedTowerAt j0 s d) t ((-1 : Int) + 1).toNat =
            ether (j0 + 6 + 1) (t + s) := by
          show drv (wordAt w) (seedTowerAt j0 s d) t 0 = _
          rw [drv_col0, ← aligned_spec hal t]
          exact ether_congr (by omega) rfl
        rw [e1, e2, e2', e3, ether_rule (j0 + 6) (t + s)]
    · by_cases hp0 : p = 0
      · subst hp0
        simp only [show (0 : Int) - 1 ≤ 0 by omega, show (0 : Int) ≤ 0 by omega,
          show ¬ ((0 : Int) + 1 ≤ 0) by omega, ↓reduceIte]
        have hcol1 : (ether j0 (t + s) ||
            drv (wordAt w) (seedTowerAt j0 s d) t 1) =
            (ether j0 (t + s) || ether (j0 + 1) (t + s)) := by
          by_cases he0 : ether j0 (t + s) = true
          · simp [he0]
          · simp only [Bool.not_eq_true] at he0
            have hw : wordAt w t = false := by rw [← aligned_spec hal t]; exact he0
            have h1 := (col1_white_locked_at hal d 0 (seedTowerAt j0 s d)
              (seed_entry_at w j0 s d)).1 t (by omega) hw
            simp [he0, h1]
        have e1 : ether (j0 + 6 * (-((0 : Int) - 1)).toNat) (t + s) = ether (j0 + 6) (t + s) := rfl
        have e2 : ether (j0 + 6 * (-(0 : Int)).toNat) (t + s) = ether j0 (t + s) := rfl
        change xor (ether (j0 + 6 * (-((0 : Int) - 1)).toNat) (t + s))
          (ether (j0 + 6 * (-(0 : Int)).toNat) (t + s) ||
            drv (wordAt w) (seedTowerAt j0 s d) t 1) = ether j0 (t + 1 + s)
        rw [e1, e2, hcol1, show t + 1 + s = (t + s) + 1 by omega]
        exact (ether_rule j0 (t + s)).symm
      · have hpos : 0 < p := by omega
        simp only [show ¬ (p ≤ 0) by omega, show ¬ (p + 1 ≤ 0) by omega, ↓reduceIte]
        by_cases h1 : p = 1
        · subst h1
          simp only [show (1 : Int) - 1 ≤ 0 by omega, ↓reduceIte]
          have e0 : ether (j0 + 6 * (-((1 : Int) - 1)).toNat) (t + s) =
              drv (wordAt w) (seedTowerAt j0 s d) t 0 := by
            rw [drv_col0, ← aligned_spec hal t]; rfl
          change rule (ether (j0 + 6 * (-((1 : Int) - 1)).toNat) (t + s))
            (drv (wordAt w) (seedTowerAt j0 s d) t 1)
            (drv (wordAt w) (seedTowerAt j0 s d) t 2) =
            drv (wordAt w) (seedTowerAt j0 s d) (t + 1) 1
          rw [e0]; rfl
        · simp only [show ¬ (p - 1 ≤ 0) by omega, ↓reduceIte]
          obtain ⟨q, hq⟩ : ∃ q : Nat, p = (q + 2 : Nat) := ⟨(p - 2).toNat, by omega⟩
          rw [hq]
          have a1 : (((q + 2 : Nat) : Int) - 1).toNat = q + 1 := by omega
          have a2 : ((q + 2 : Nat) : Int).toNat = q + 2 := by omega
          have a3 : (((q + 2 : Nat) : Int) + 1).toNat = q + 3 := by omega
          rw [a1, a2, a3]
          rfl

/-- **`B2` Barrier Realization on Every Rung `d ∈ ℕ` (including `d = 0`).** Gluing the
spatial-period-7 left ether to `seedTowerP4 w d` yields a genuine Rule 30 configuration that enters
rung `d` at `t = 0`, is white right of `widthP4 w d`, and realizes `wordAt w` on `center` from
`t = 0`—showing that `lock_excludes` consumes left-finiteness via `masked_jen`. -/
theorem b2_periodic_left_realizes_every_rung (d : Nat) :
    ∀ w ∈ [w0001, w0011, w0111],
      let j0 := j0Of w
      let s := shiftOf w
      let y := glueEtherLeft j0 s (wordAt w 0) (seedTowerP4 w d)
      InEtherWallP4 w d 0 (winDrv w (widthP4 w d) (seedTowerP4 w d) 0) ∧
      (∀ p : Int, p < 0 → y (p - 7) = y p) ∧
      (∀ p : Int, ((widthP4 w d : Nat) : Int) < p → y p = false) ∧
      (∀ t, Rule30Realization.evol y t 0 = wordAt w t) := by
  intro w hw
  have hal := aligned_canonical w hw
  refine ⟨seed_entry_at w (j0Of w) (shiftOf w) d, fun p hp => ?_, fun p hp => ?_, fun t => ?_⟩
  · simp only [glueEtherLeft, show p - 7 < 0 by omega, hp, ↓reduceIte]
    exact ether_congr (by omega) rfl
  · simp only [glueEtherLeft, show ¬ (p < 0) by omega, show ¬ (p = 0) by omega, ↓reduceIte]
    unfold seedTowerP4
    unfold widthP4 at hp
    exact (seed_finite_at (j0Of w) (shiftOf w) d).2 p.toNat (by omega)
  · unfold seedTowerP4
    rw [evol_glueEtherLeft hal d t 0]
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceIte]
    simpa using aligned_spec hal t

end Ruliology.CellularAutomata.Rule30PeriodFourLockTower
