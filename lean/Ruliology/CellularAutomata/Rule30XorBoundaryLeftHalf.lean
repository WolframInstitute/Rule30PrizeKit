module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30BlackPhaseEscape
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodThreeDepthTwelve
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions
public import Ruliology.CellularAutomata.Rule30PeriodThreeBlockObservables
public import Ruliology.CellularAutomata.Rule30PeriodThreeSilentDefects

/-!
# XOR-Boundary Left Half-Line, Westward Precursor Cascade, and All-Depth Zero-Split Laws

1. **XOR-Boundary Left Half-Line and Sideways Reconstruction (`∀ J, w : Nat → Bool`)**:
   - `sstep`, `srow`, `srow_zero_input_eq_zrow`: left half-line evolution on positive depths `d ≥ 1`
     with an additive XOR boundary input `J(t)` at depth `1` (`srow J L (t + 1) 1 =
     xor (srow J L t 2) (xor (srow J L t 1) (J t))`) and the standard Rule 30 step for `d ≥ 2`,
     reducing to `Rule30ZeroBoundary.zrow` when `J ≡ false`.
   - `driven_eq_srow_of_black_phase`, `driven_eq_srow_of_black_phase_all`, `cell_eq_srow_center`:
     equivalence between `Rule30DrivenLeft.L w s` and `srow (fun t => w t && w (t + 1))` under the
     black-phase constraint `w t = true → L w s t (-1) = !w (t + 1)` (and unconditionally for the
     single-cell evolution `cell` at every `T : Nat`).
     Relation to `Rule30BlackPhaseEscape.L_eq_effective_of_admissible`: that theorem already moves
     an admissible driven left half to `Rule30DrivenLeft.L (fun t => w t && w (t + 1)) s` (which
     keeps an OR gate at `p = -1`), whereas `driven_eq_srow_of_black_phase` rewrites depth `1`
     directly with an XOR input `J(t) = w t && w (t + 1)` over any finite horizon `t ≤ N`, making
     `J(t)` cancel between two starts at depth `1` and making sideways reconstruction `srecon`
     exact for arbitrary `J`.
   - `srow_inv_two`, `srow_inv_ge_two`, `srecon`, `shistory_eq_srecon`, `slam`, `srealization`,
     `srecon_local`, `srecon_aff`: sideways column reconstruction and affine top-bit dependence
     for arbitrary boundary inputs `J`.
   - `srow_edge`, `srow_no_joint_eventually_periodic` (arbitrary `J`),
     `srow_col_not_eventually_periodic` (`EventuallyPeriodic J`, `∀ d ≥ 1`),
     `srow_col_not_eventually_periodic_of_finSupp`, and `srow_aperiodic_input_sharp`: non-periodicity
     of columns for finitely supported starts and sharpness when `J` is allowed to be aperiodic.
2. **XOR-Boundary Silent Defects, Westward Precursor Cascade, and `011^∞` Clearing**:
   - `xor_silent_defect_black_shield` (`∀ r ≥ 1`), `xor_silent_defect_step` (`∀ r ≥ 2`),
     `silent_defect_reignition_requires_west_precursor`, `shallowest_defect_reaches_depth_one`,
     and `shallowest_defect_011_phase_quantized`.
   - `srow_pinned_true_descends_ge_7` (`∀ k ≥ 7`), `skeleton_011_no_eventually_const_col` (`∀ k ≥ 1`),
     and `silent_defect_011_quenches_infinitely_often` (`∀ r ≥ 1`).
3. **All-Depth (`∀ d : Nat`) Block-Observable Zero-Split Laws on `011^∞` and `0111^∞`**:
   - `jointBlock_011_eq_blockMap_local`, `no_forward_split_011_all_d` (`K_011(d) = ⌊(d + 2)/3⌋`).
   - `jointBlock_0111_eq_blockMap_local`, `no_forward_split_0111_all_d` (`K_0111(d) = ⌊(d + 3)/4⌋`).
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30XorBoundaryLeftHalf

open Rule30Jen (cell rule EventuallyPeriodic common_period periodic_mul pigeonhole)
open Rule30Prize (center center_not_eventually_period_one)
open Rule30DrivenLeft (L L_zero L_succ L_col0 cell_eq_L)
open Rule30ZeroBoundary (zrow zrow_wall zrow_succ FinSupp last_black leftRow leftRow_fin)
open Rule30BlackPhaseEscape (or_eq_xor_of_black_phase)
open Rule30Ether (wordAt w0111)
open Rule30EtherThree (fits3 wordAt3 w001 w011 wordAt3_011 effWord3 wordAt3_effWord3
  colPattern3 fits3_011 col_m1_011 normalize_period_three)
open Rule30PeriodFourSkeleton (column_m1_0111 effWord wordAt_effWord fits colPattern
  fits_0011 wordAt_0111)
open Rule30PeriodThreeDecoderCollisions (pk pk_bit)
open Rule30PeriodThreeBlockObservables (Block3 pk_lt_pow2)
open Rule30PeriodThreeSilentDefects (silentDefect eventually_zero_of_rank rkW5 rkW5_spec)

/-! ### Part 1: XOR-Boundary Left Half-Line and Sideways Reconstruction -/

/-- One forward time step of the left half-line with 1-bit XOR boundary input `j` at depth `1` (`p = -1`) and standard Rule 30 updates for `d ≥ 2`. -/
def sstep (j : Bool) (R : Nat → Bool) : Nat → Bool
  | 0 => false
  | 1 => xor (R 2) (xor (R 1) j)
  | d + 2 => rule (R (d + 3)) (R (d + 2)) (R (d + 1))

/-- Left half-line evolution `srow J L t k` (`k` is depth `-p`) with XOR boundary input `J` at depth `1`. -/
def srow (J : Nat → Bool) (L : Nat → Bool) : Nat → Nat → Bool
  | 0 => fun k => if k = 0 then false else L k
  | t + 1 => sstep (J t) (srow J L t)

theorem srow_wall (J L : Nat → Bool) : ∀ t : Nat, srow J L t 0 = false
  | 0 => rfl
  | _ + 1 => rfl

theorem srow_zero_of_pos (J L : Nat → Bool) {k : Nat} (hk : 1 ≤ k) : srow J L 0 k = L k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rfl

theorem srow_succ_one (J L : Nat → Bool) (t : Nat) :
    srow J L (t + 1) 1 = xor (srow J L t 2) (xor (srow J L t 1) (J t)) := rfl

theorem srow_succ_ge_two (J L : Nat → Bool) (t d : Nat) (hd : 2 ≤ d) :
    srow J L (t + 1) d = xor (srow J L t (d + 1)) (srow J L t d || srow J L t (d - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rfl

/-- At zero boundary input `J ≡ false`, `srow` reduces pointwise to `zrow`. -/
theorem srow_zero_input_apply (L : Nat → Bool) : ∀ t k : Nat,
    srow (fun _ => false) L t k = zrow L t k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | t + 1, 0 => rfl
  | t + 1, 1 => by
    rw [srow_succ_one, zrow_succ, srow_zero_input_apply L t 2, srow_zero_input_apply L t 1,
        zrow_wall, Bool.or_false, Bool.xor_false]
  | t + 1, m + 2 => by
    change rule (srow (fun _ => false) L t (m + 3)) (srow (fun _ => false) L t (m + 2))
             (srow (fun _ => false) L t (m + 1)) = zrow L (t + 1) (m + 2)
    rw [zrow_succ, srow_zero_input_apply L t (m + 3), srow_zero_input_apply L t (m + 2),
        srow_zero_input_apply L t (m + 1)]
    rfl

/-- Function-level identity `srow (fun _ => false) L = zrow L`. -/
theorem srow_zero_input_eq_zrow (L : Nat → Bool) :
    srow (fun _ => false) L = zrow L := by
  funext t k
  exact srow_zero_input_apply L t k

theorem srow_congr {J₁ J₂ L₁ L₂ : Nat → Bool}
    (hJ : ∀ s, J₁ s = J₂ s) (hL : ∀ k, 1 ≤ k → L₁ k = L₂ k) :
    ∀ t k : Nat, srow J₁ L₁ t k = srow J₂ L₂ t k
  | 0, 0 => rfl
  | 0, k + 1 => hL (k + 1) (by omega)
  | t + 1, 0 => rfl
  | t + 1, 1 => by
    rw [srow_succ_one, srow_succ_one, hJ t,
        srow_congr hJ hL t 2, srow_congr hJ hL t 1]
  | t + 1, m + 2 => by
    change rule (srow J₁ L₁ t (m + 3)) (srow J₁ L₁ t (m + 2)) (srow J₁ L₁ t (m + 1)) =
           rule (srow J₂ L₂ t (m + 3)) (srow J₂ L₂ t (m + 2)) (srow J₂ L₂ t (m + 1))
    rw [srow_congr hJ hL t (m + 3), srow_congr hJ hL t (m + 2), srow_congr hJ hL t (m + 1)]

/-- Non-autonomous semiflow shift law for `srow`. -/
theorem srow_shift (J L : Nat → Bool) (s : Nat) :
    ∀ t k : Nat, srow J L (s + t) k = srow (fun u => J (s + u)) (srow J L s) t k
  | 0, 0 => by simp [srow_wall]
  | 0, k + 1 => by simp [srow]
  | t + 1, 0 => by simp [srow_wall]
  | t + 1, 1 => by
    rw [show s + (t + 1) = (s + t) + 1 by omega, srow_succ_one, srow_succ_one,
        srow_shift J L s t 2, srow_shift J L s t 1]
  | t + 1, m + 2 => by
    rw [show s + (t + 1) = (s + t) + 1 by omega,
        srow_succ_ge_two _ _ _ (m + 2) (by omega),
        srow_succ_ge_two _ _ _ (m + 2) (by omega),
        srow_shift J L s t (m + 3), srow_shift J L s t (m + 2),
        show (m + 2) - 1 = m + 1 by omega, srow_shift J L s t (m + 1)]

/-- **Equivalence Between `Rule30DrivenLeft.L` and `srow` Under the Black-Phase Constraint (`t ≤ N`).**
For any driver `w`, start `s`, and horizon `N`, if the black-phase constraint
`w t = true → L w s t (-1) = !w (t + 1)` holds for `t < N`, then for all `t ≤ N` and `d ≥ 1`,
`L w s t (-d)` coincides identically with `srow (fun t => w t && w (t + 1)) ... t d`. -/
theorem driven_eq_srow_of_black_phase (w : Nat → Bool) (s : Int → Bool) (N : Nat)
    (hbp : ∀ t : Nat, t < N → w t = true → L w s t (-1) = !w (t + 1)) :
    ∀ t : Nat, t ≤ N → ∀ d : Nat, 1 ≤ d →
      L w s t (-(d : Int)) =
        srow (fun u => w u && w (u + 1))
          (fun k => if k = 0 then false else s (-(k : Int))) t d := by
  intro t
  induction t with
  | zero =>
    intro _ d hd
    rw [L_zero (by omega), srow_zero_of_pos _ _ hd, ite_eq_right (by omega)]
  | succ t ih =>
    intro ht d hd
    by_cases hd1 : d = 1
    · subst hd1
      rw [show -((1 : Nat) : Int) = -1 from rfl, L_succ (by decide),
          show (-1 : Int) - 1 = -((2 : Nat) : Int) from rfl,
          show (-1 : Int) + 1 = 0 from rfl, L_col0, srow_succ_one]
      unfold rule
      rw [or_eq_xor_of_black_phase (L w s t (-1)) (w t) (w (t + 1)) (hbp t (by omega)),
          ih (by omega) 2 (by decide),
          show (-1 : Int) = -((1 : Nat) : Int) from rfl,
          ih (by omega) 1 (by decide)]
    · have hd2 : 2 ≤ d := by omega
      rw [L_succ (by omega), srow_succ_ge_two _ _ t d hd2,
          show -(d : Int) - 1 = -((d + 1 : Nat) : Int) by omega,
          show -(d : Int) + 1 = -((d - 1 : Nat) : Int) by omega,
          ih (by omega) (d + 1) (by omega),
          ih (by omega) d (by omega),
          ih (by omega) (d - 1) (by omega)]
      rfl

/-- All-time equivalence between `Rule30DrivenLeft.L` and `srow` under the black-phase constraint (`∀ t : Nat`). Unlike `Rule30BlackPhaseEscape.L_eq_effective_of_admissible`, which moves to `L (fun t => w t && w (t + 1)) s` with an OR step at `p = -1`, `srow` writes depth `1` directly with `xor` so sideways reconstruction `srecon` holds for every `J`. -/
theorem driven_eq_srow_of_black_phase_all (w : Nat → Bool) (s : Int → Bool)
    (hbp : ∀ t : Nat, w t = true → L w s t (-1) = !w (t + 1)) :
    ∀ t d : Nat, 1 ≤ d →
      L w s t (-(d : Int)) =
        srow (fun u => w u && w (u + 1))
          (fun k => if k = 0 then false else s (-(k : Int))) t d :=
  fun t d hd => driven_eq_srow_of_black_phase w s t (fun u _ => hbp u) t (Nat.le_refl t) d hd

/-- **Unconditional XOR-Boundary Representation of the Single-Seed Left Half (`∀ T : Nat`).**
Because the true Rule 30 evolution satisfies the black-phase relation `center t = true → cell t (-1) = !center (t + 1)`
at every tick `t ∈ ℕ` with zero hypotheses, `cell (T + t) (-d)` equals `srow (center(T+·) && center(T+·+1)) (leftRow T) t d`
unconditionally for all `T, t ∈ ℕ` and `d ≥ 1`. -/
theorem cell_eq_srow_center (T t d : Nat) (hd : 1 ≤ d) :
    cell (T + t) (-(d : Int)) =
      srow (fun u => center (T + u) && center (T + u + 1)) (leftRow T) t d := by
  have hL := cell_eq_L T t (-(d : Int)) (by omega)
  have hbp : ∀ u : Nat, cell (T + u) 0 = true →
      L (fun n => cell (T + n) 0) (fun p => cell T p) u (-1) = !cell (T + (u + 1)) 0 := by
    intro u hcu
    rw [cell_eq_L T u (-1) (by decide)]
    have hstep : cell ((T + u) + 1) 0 =
        xor (cell (T + u) (-1)) (cell (T + u) 0 || cell (T + u) 1) := rfl
    rw [show T + (u + 1) = (T + u) + 1 by omega, hstep, hcu, Bool.true_or]
    cases cell (T + u) (-1) <;> rfl
  rw [← hL, driven_eq_srow_of_black_phase_all _ _ hbp t d hd]
  exact srow_congr (fun u => by show (cell (T + u) 0 && cell (T + (u + 1)) 0) = (center (T + u) && center (T + u + 1)); rw [show T + (u + 1) = T + u + 1 by omega]; rfl)
    (fun k hk => by rw [ite_eq_right (by omega)]; rfl) t d

/-- Sideways reconstruction identity at depth `2`: `c_2(t) = c_1(t+1) ⊕ c_1(t) ⊕ J(t)`. -/
theorem srow_inv_two (J L : Nat → Bool) (t : Nat) :
    srow J L t 2 = xor (srow J L (t + 1) 1) (xor (srow J L t 1) (J t)) := by
  rw [srow_succ_one]
  cases srow J L t 2 <;> cases (xor (srow J L t 1) (J t)) <;> rfl

/-- Sideways reconstruction identity for `d ≥ 2`:
`c_{d+1}(t) = c_d(t+1) ⊕ (c_d(t) || c_{d-1}(t))`, completely independent of `J`. -/
theorem srow_inv_ge_two (J L : Nat → Bool) (t d : Nat) (hd : 2 ≤ d) :
    srow J L t (d + 1) = xor (srow J L (t + 1) d) (srow J L t d || srow J L t (d - 1)) := by
  rw [srow_succ_ge_two J L t d hd]
  cases srow J L t (d + 1) <;> cases (srow J L t d || srow J L t (d - 1)) <;> rfl

/-- Sideways column reconstruction `srecon J a d t` from depth-1 history `a` and XOR boundary input `J`. -/
def srecon (J a : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | 1, t => a t
  | 2, t => xor (a (t + 1)) (xor (a t) (J t))
  | d + 3, t => xor (srecon J a (d + 2) (t + 1)) (srecon J a (d + 2) t || srecon J a (d + 1) t)

/-- Every column `d` of `srow J L` is reconstructed identically from `c_1` and `J`. -/
theorem shistory_eq_srecon (J L : Nat → Bool) :
    ∀ d t : Nat, srow J L t d = srecon J (fun s => srow J L s 1) d t
  | 0, t => srow_wall J L t
  | 1, _ => rfl
  | 2, t => srow_inv_two J L t
  | d + 3, t => by
    unfold srecon
    rw [← shistory_eq_srecon J L (d + 2) (t + 1),
        ← shistory_eq_srecon J L (d + 2) t,
        ← shistory_eq_srecon J L (d + 1) t]
    simpa [show (d + 2) - 1 = d + 1 by omega] using srow_inv_ge_two J L t (d + 2) (by omega)

/-- Unique initial configuration `slam J a` realizing an arbitrary depth-1 history `a` under `J`. -/
def slam (J a : Nat → Bool) (k : Nat) : Bool := srecon J a k 0

private theorem srow_slam_all (J a : Nat → Bool) :
    ∀ t d : Nat, srow J (slam J a) t d = srecon J a d t
  | 0, 0 => rfl
  | 0, d + 1 => rfl
  | t + 1, 0 => rfl
  | t + 1, 1 => by
    rw [srow_succ_one, srow_slam_all J a t 2, srow_slam_all J a t 1]
    unfold srecon
    cases a (t + 1) <;> cases (xor (a t) (J t)) <;> rfl
  | t + 1, d + 2 => by
    rw [srow_succ_ge_two _ _ t (d + 2) (by omega),
        srow_slam_all J a t (d + 3), srow_slam_all J a t (d + 2),
        show (d + 2) - 1 = d + 1 by omega, srow_slam_all J a t (d + 1)]
    change xor (xor (srecon J a (d + 2) (t + 1)) (srecon J a (d + 2) t || srecon J a (d + 1) t))
             (srecon J a (d + 2) t || srecon J a (d + 1) t) = srecon J a (d + 2) (t + 1)
    cases srecon J a (d + 2) (t + 1) <;> cases (srecon J a (d + 2) t || srecon J a (d + 1) t) <;> rfl

/-- Exact existence and uniqueness of sideways realization for arbitrary `(J, a)`. -/
theorem srealization (J a : Nat → Bool) :
    (∀ t : Nat, srow J (slam J a) t 1 = a t) ∧
    (∀ L : Nat → Bool, (∀ t : Nat, srow J L t 1 = a t) → ∀ k : Nat, 1 ≤ k → L k = slam J a k) := by
  refine ⟨fun t => srow_slam_all J a t 1, fun L hL k hk => ?_⟩
  have hfun : (fun s => srow J L s 1) = a := funext hL
  rw [← srow_zero_of_pos J L hk, shistory_eq_srecon J L k 0, hfun]
  rfl

/-- Finite-window locality of `srecon`: `srecon J a d t` depends only on `a` on `[t, t + d - 1]`
and on `J` on `[t, t + d - 2]`. -/
theorem srecon_local {J₁ J₂ a₁ a₂ : Nat → Bool} :
    ∀ d t : Nat,
      (∀ i : Nat, i < d → a₁ (t + i) = a₂ (t + i)) →
      (∀ i : Nat, i + 1 < d → J₁ (t + i) = J₂ (t + i)) →
      srecon J₁ a₁ d t = srecon J₂ a₂ d t
  | 0, _, _, _ => rfl
  | 1, t, ha, _ => by
    show a₁ t = a₂ t
    have h0 := ha 0 (by decide)
    rwa [Nat.add_zero] at h0
  | 2, t, ha, hJ => by
    unfold srecon
    have h0 := ha 0 (by decide)
    have h1 := ha 1 (by decide)
    have hj0 := hJ 0 (by decide)
    rw [Nat.add_zero] at h0 hj0
    rw [h0, h1, hj0]
  | d + 3, t, ha, hJ => by
    change xor (srecon J₁ a₁ (d + 2) (t + 1)) (srecon J₁ a₁ (d + 2) t || srecon J₁ a₁ (d + 1) t) =
           xor (srecon J₂ a₂ (d + 2) (t + 1)) (srecon J₂ a₂ (d + 2) t || srecon J₂ a₂ (d + 1) t)
    rw [@srecon_local J₁ J₂ a₁ a₂ (d + 2) (t + 1)
          (fun i hi => by rw [show (t + 1) + i = t + (i + 1) by omega]; exact ha (i + 1) (by omega))
          (fun i hi => by rw [show (t + 1) + i = t + (i + 1) by omega]; exact hJ (i + 1) (by omega)),
        @srecon_local J₁ J₂ a₁ a₂ (d + 2) t (fun i hi => ha i (by omega)) (fun i hi => hJ i (by omega)),
        @srecon_local J₁ J₂ a₁ a₂ (d + 1) t (fun i hi => ha i (by omega)) (fun i hi => hJ i (by omega))]

/-- Affine top-bit dependence of `srecon`: holding `J` and `a` fixed on `[t, t + d - 2]`,
`srecon J a d t` depends linearly on the top boundary bit `a (t + (d - 1))`. -/
theorem srecon_aff (J a₁ a₂ : Nat → Bool) :
    ∀ d : Nat, 1 ≤ d → ∀ t : Nat,
      (∀ i : Nat, i < d - 1 → a₁ (t + i) = a₂ (t + i)) →
      xor (srecon J a₁ d t) (srecon J a₂ d t) =
        xor (a₁ (t + (d - 1))) (a₂ (t + (d - 1)))
  | 0, hd, _, _ => by omega
  | 1, _, t, _ => by simp [srecon]
  | 2, _, t, ha => by
    unfold srecon
    have h0 := ha 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [h0]
    cases a₁ (t + 1) <;> cases a₂ (t + 1) <;> cases a₂ t <;> cases J t <;> rfl
  | d + 3, _, t, ha => by
    unfold srecon
    have heq2 : srecon J a₁ (d + 2) t = srecon J a₂ (d + 2) t :=
      srecon_local (d + 2) t (fun i hi => ha i (by omega)) (fun _ _ => rfl)
    have heq1 : srecon J a₁ (d + 1) t = srecon J a₂ (d + 1) t :=
      srecon_local (d + 1) t (fun i hi => ha i (by omega)) (fun _ _ => rfl)
    rw [heq2, heq1]
    have hcancel : ∀ x y z : Bool, xor (xor x z) (xor y z) = xor x y := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    rw [hcancel,
        srecon_aff J a₁ a₂ (d + 2) (by omega) (t + 1) (fun i hi => by
          rw [show (t + 1) + i = t + (i + 1) by omega]; exact ha (i + 1) (by omega)),
        show (t + 1) + ((d + 2) - 1) = t + ((d + 3) - 1) by omega]

/-- Finite support propagates outward at speed at most `1` under arbitrary `J`. -/
theorem srow_fin {J L : Nat → Bool} {W : Nat} (hW : ∀ k : Nat, W < k → L k = false) :
    ∀ t k : Nat, W + t < k → srow J L t k = false
  | 0, k, hk => by
    cases k with
    | zero => rfl
    | succ m => exact hW (m + 1) (by omega)
  | t + 1, k, hk => by
    have hk2 : 2 ≤ k := by omega
    rw [srow_succ_ge_two J L t k hk2,
        srow_fin hW t (k + 1) (by omega),
        srow_fin hW t k (by omega),
        srow_fin hW t (k - 1) (by omega)]
    rfl

/-- Outward speed-1 left edge for arbitrary XOR boundary input `J`. -/
theorem srow_edge (J : Nat → Bool) {L : Nat → Bool} {m : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k : Nat, m < k → L k = false) :
    ∀ t : Nat, srow J L t (m + t) = true ∧ ∀ k : Nat, m + t < k → srow J L t k = false
  | 0 => ⟨by rw [Nat.add_zero, srow_zero_of_pos J L hm]; exact hedge,
          fun k hk => srow_fin hfin 0 k hk⟩
  | t + 1 => by
    obtain ⟨ih_edge, ih_fin⟩ := srow_edge J hm hedge hfin t
    refine ⟨?_, fun k hk => srow_fin hfin (t + 1) k hk⟩
    rw [srow_succ_ge_two J L t (m + (t + 1)) (by omega),
        ih_fin (m + (t + 1) + 1) (by omega),
        ih_fin (m + (t + 1)) (by omega),
        show (m + (t + 1)) - 1 = m + t by omega, ih_edge]
    rfl

/-- **No Two Adjacent Columns of `srow J L` Are Jointly Eventually Periodic (Arbitrary `J`).**
Because `srow_inv_ge_two` does not touch `J`, joint eventual periodicity of `(c_d, c_{d+1})`
(`d ≥ 1`) propagates to all deeper columns and collides with `srow_edge`, even for aperiodic `J`. -/
theorem srow_no_joint_eventually_periodic (J : Nat → Bool) {L : Nat → Bool} {m : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k : Nat, m < k → L k = false)
    (d : Nat) (hd : 1 ≤ d) :
    ¬ (EventuallyPeriodic (fun t => srow J L t d) ∧
       EventuallyPeriodic (fun t => srow J L t (d + 1))) := by
  rintro ⟨hpd, hpd1⟩
  obtain ⟨T, P, hP, hp0, hp1⟩ := common_period hpd hpd1
  have hall : ∀ n : Nat,
      (∀ t : Nat, T ≤ t → srow J L (t + P) (d + n) = srow J L t (d + n)) ∧
      (∀ t : Nat, T ≤ t → srow J L (t + P) (d + n + 1) = srow J L t (d + n + 1)) := by
    intro n
    induction n with
    | zero => simpa using ⟨hp0, hp1⟩
    | succ n ih =>
      refine ⟨ih.2, fun t ht => ?_⟩
      have hd2 : 2 ≤ d + n + 1 := by omega
      rw [show d + (n + 1) + 1 = (d + n + 1) + 1 by omega,
          srow_inv_ge_two J L (t + P) (d + n + 1) hd2,
          srow_inv_ge_two J L t (d + n + 1) hd2,
          show (t + P) + 1 = (t + 1) + P by omega,
          ih.2 (t + 1) (by omega), ih.2 t ht,
          show (d + n + 1) - 1 = d + n by omega, ih.1 t ht]
  let t₁ : Nat := d + T + P
  have hper := (hall ((m + t₁) - d)).1 (t₁ - P) (by omega)
  rw [show d + ((m + t₁) - d) = m + t₁ by omega,
      show (t₁ - P) + P = t₁ by omega] at hper
  have he1 := (srow_edge J hm hedge hfin t₁).1
  have he0 := (srow_edge J hm hedge hfin (t₁ - P)).2 (m + t₁) (by omega)
  rw [he1, he0] at hper
  cases hper

private def sstrip (J L : Nat → Bool) (d t : Nat) : List Bool :=
  (List.range (d - 1)).map fun i => srow J L t (i + 1)

private theorem sstrip_agree (J L : Nat → Bool) {d t₁ t₂ : Nat} (hd : 2 ≤ d)
    (hs : sstrip J L d t₁ = sstrip J L d t₂)
    (hb : ∀ r : Nat, J (t₁ + r) = J (t₂ + r) ∧ srow J L (t₁ + r) d = srow J L (t₂ + r) d) :
    ∀ r k : Nat, k ≤ d → srow J L (t₁ + r) k = srow J L (t₂ + r) k := by
  intro r
  induction r with
  | zero =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [srow_wall]
    · by_cases hkd : k = d
      · subst hkd; exact (hb 0).2
      · have hidx : k - 1 < d - 1 := by omega
        have hget := congrArg (fun l => l.getD (k - 1) false) hs
        simp only [sstrip, List.getD_eq_getElem?_getD, List.getElem?_map,
                   List.getElem?_range hidx, Option.map_some, Option.getD_some] at hget
        rwa [show (k - 1) + 1 = k by omega] at hget
  | succ r ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [srow_wall]
    · by_cases hkd : k = d
      · subst hkd; exact (hb (r + 1)).2
      · by_cases hk1 : k = 1
        · subst hk1
          rw [show t₁ + (r + 1) = (t₁ + r) + 1 by omega,
              show t₂ + (r + 1) = (t₂ + r) + 1 by omega,
              srow_succ_one, srow_succ_one,
              ih 2 (by omega), ih 1 (by omega), (hb r).1]
        · have hk2 : 2 ≤ k := by omega
          rw [show t₁ + (r + 1) = (t₁ + r) + 1 by omega,
              show t₂ + (r + 1) = (t₂ + r) + 1 by omega,
              srow_succ_ge_two J L _ k hk2, srow_succ_ge_two J L _ k hk2,
              ih (k + 1) (by omega), ih k (by omega), ih (k - 1) (by omega)]

/-- **No Column of `srow J L` Is Eventually Periodic Under Eventually Periodic Boundary Input `J` (`∀ d ≥ 1`).**
For any eventually periodic XOR boundary input `J` and any nonzero finitely supported start `L`,
no column `d ≥ 1` of `srow J L` is eventually periodic. -/
theorem srow_col_not_eventually_periodic {J L : Nat → Bool} {m : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k : Nat, m < k → L k = false)
    (hJ : EventuallyPeriodic J) (d : Nat) (hd : 1 ≤ d) :
    ¬ EventuallyPeriodic (fun t => srow J L t d) := by
  intro hcol
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨T, P, hP, hpc, hpJ⟩ := common_period hcol hJ
    have hc2 : EventuallyPeriodic (fun t => srow J L t 2) :=
      ⟨T, P, hP, fun t ht => by
        dsimp only
        rw [srow_inv_two, srow_inv_two, show (t + P) + 1 = (t + 1) + P by omega,
            hpc (t + 1) (by omega), hpc t ht, hpJ t ht]⟩
    exact srow_no_joint_eventually_periodic J hm hedge hfin 1 (Nat.le_refl 1) ⟨hcol, hc2⟩
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨T, P, hP, hpc, hpJ⟩ := common_period hcol hJ
    obtain ⟨n₁, n₂, hlt, -, heq⟩ := pigeonhole (d - 1)
      (fun n => sstrip J L d (T + n * P))
      (fun _ => by simp [sstrip])
    have hprev : EventuallyPeriodic (fun t => srow J L t (d - 1)) := by
      refine ⟨T + n₁ * P, (n₂ - n₁) * P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩
      have hmul_le : n₁ * P ≤ n₂ * P := Nat.mul_le_mul_right P (by omega)
      have hkey := sstrip_agree J L hd2 heq (fun r => ⟨?_, ?_⟩)
        (t - (T + n₁ * P)) (d - 1) (by omega)
      · rw [show T + n₁ * P + (t - (T + n₁ * P)) = t by omega,
            show T + n₂ * P + (t - (T + n₁ * P)) = t + (n₂ - n₁) * P by
              rw [Nat.sub_mul]; omega] at hkey
        exact hkey.symm
      · rw [show T + n₂ * P + r = (T + n₁ * P + r) + (n₂ - n₁) * P by
              rw [Nat.sub_mul]; omega]
        exact (periodic_mul (f := J) hpJ (n₂ - n₁) (T + n₁ * P + r) (by omega)).symm
      · rw [show T + n₂ * P + r = (T + n₁ * P + r) + (n₂ - n₁) * P by
              rw [Nat.sub_mul]; omega]
        exact (periodic_mul (f := fun s => srow J L s d) hpc (n₂ - n₁) (T + n₁ * P + r) (by omega)).symm
    have hpair : EventuallyPeriodic (fun t => srow J L t (d - 1)) ∧
                 EventuallyPeriodic (fun t => srow J L t ((d - 1) + 1)) := by
      rw [show (d - 1) + 1 = d by omega]
      exact ⟨hprev, hcol⟩
    exact srow_no_joint_eventually_periodic J hm hedge hfin (d - 1) (by omega) hpair

private theorem find_last_black {L : Nat → Bool} :
    ∀ W : Nat, (∀ k : Nat, W < k → L k = false) → (∃ k : Nat, 1 ≤ k ∧ L k = true) →
      ∃ m : Nat, 1 ≤ m ∧ L m = true ∧ ∀ k : Nat, m < k → L k = false
  | 0, hW, ⟨k₀, hk₀, ht⟩ => absurd ht (by rw [hW k₀ (by omega)]; decide)
  | W + 1, hW, hnz => by
    by_cases hb : L (W + 1) = true
    · exact ⟨W + 1, by omega, hb, hW⟩
    · have hW' : ∀ k : Nat, W < k → L k = false := by
        intro k hk
        by_cases hke : k = W + 1
        · subst hke; cases h : L (W + 1) <;> simp_all
        · exact hW k (by omega)
      exact find_last_black W hW' hnz

/-- `FinSupp` wrapper for `srow_col_not_eventually_periodic`. -/
theorem srow_col_not_eventually_periodic_of_finSupp {J L : Nat → Bool}
    (hfin : FinSupp L) (hnz : ∃ k : Nat, 1 ≤ k ∧ L k = true)
    (hJ : EventuallyPeriodic J) (d : Nat) (hd : 1 ≤ d) :
    ¬ EventuallyPeriodic (fun t => srow J L t d) := by
  obtain ⟨W, hW⟩ := hfin
  obtain ⟨m, hm, hedge, hz⟩ := find_last_black W hW hnz
  exact srow_col_not_eventually_periodic hm hedge hz hJ d hd

private def pinRow : Nat → Nat → Bool
  | 0 => fun k => decide (k = 1)
  | t + 1 => sstep (pinRow t 2) (pinRow t)

/-- **Sharpness of `EventuallyPeriodic J` (`srow_aperiodic_input_sharp`).**
Without `EventuallyPeriodic J`, single-column non-periodicity fails even from the singleton
finitely supported start `L = 1_{k=1}`: choosing the feedback boundary input `J(t) = c_2(t)`
pins `c_1(t) = true` for all `t ∈ ℕ` (forcing `J` itself to be aperiodic). -/
theorem srow_aperiodic_input_sharp :
    ∃ (J L : Nat → Bool),
      L 1 = true ∧ (∀ k : Nat, 1 < k → L k = false) ∧
      (∀ t : Nat, srow J L t 1 = true) ∧
      ¬ EventuallyPeriodic J := by
  let L₀ : Nat → Bool := fun k => decide (k = 1)
  let J₀ : Nat → Bool := fun t => pinRow t 2
  have hrow : ∀ t : Nat, srow J₀ L₀ t = pinRow t := by
    intro t
    induction t with
    | zero =>
      funext k
      cases k <;> rfl
    | succ t ih =>
      show sstep (J₀ t) (srow J₀ L₀ t) = sstep (pinRow t 2) (pinRow t)
      rw [ih]
  have hc1 : ∀ t : Nat, srow J₀ L₀ t 1 = true := by
    intro t
    rw [hrow t]
    cases t with
    | zero => rfl
    | succ t =>
      have prev : pinRow t 1 = true := by
        induction t with
        | zero => rfl
        | succ u ihu =>
          show xor (pinRow u 2) (xor (pinRow u 1) (pinRow u 2)) = true
          rw [ihu]; cases pinRow u 2 <;> rfl
      show xor (pinRow t 2) (xor (pinRow t 1) (pinRow t 2)) = true
      rw [prev]; cases pinRow t 2 <;> rfl
  have hfin : ∀ k : Nat, 1 < k → L₀ k = false := fun k hk => by
    dsimp [L₀]; simp [show k ≠ 1 by omega]
  refine ⟨J₀, L₀, rfl, hfin, hc1, fun hJ => ?_⟩
  exact srow_col_not_eventually_periodic (L := L₀) (m := 1) (Nat.le_refl 1) rfl hfin hJ 1
    (Nat.le_refl 1) ⟨0, 1, by decide, fun t _ => by dsimp only; rw [hc1 (t + 1), hc1 t]⟩


/-! ### Part 2: XOR-Boundary Silent Defects, Westward Precursor Cascade, and `011^∞` Clearing -/

/-- Column difference (silent defect) under shared XOR boundary input `J` `δ_r(t) = srow J L₁ t r ⊕ srow J L₂ t r`. -/
def xorSilentDefect (J L₁ L₂ : Nat → Bool) (r t : Nat) : Bool :=
  xor (srow J L₁ t r) (srow J L₂ t r)

/-- `r` is the maximal disagreement depth of `(L₁, L₂)` under shared XOR boundary input `J`. -/
def IsXorMaximalSilentDefect (J L₁ L₂ : Nat → Bool) (r : Nat) : Prop :=
  1 ≤ r ∧ (∃ t : Nat, xorSilentDefect J L₁ L₂ r t = true) ∧
    (∀ k : Nat, r < k → ∀ t : Nat, srow J L₁ t k = srow J L₂ t k)

private theorem srow_eq_of_defect_false {J L₁ L₂ : Nat → Bool} {r t : Nat}
    (h : xorSilentDefect J L₁ L₂ r t = false) : srow J L₁ t r = srow J L₂ t r := by
  unfold xorSilentDefect at h; revert h
  cases srow J L₁ t r <;> cases srow J L₂ t r <;> decide

/-- Local adjacent-column agreement under shared XOR boundary input `J` propagates deeper by 1 column per tick
for every `d ≥ 0` (including `d = 0` via `srow_inv_two`, and `d ≥ 1` via `srow_inv_ge_two`). -/
theorem xor_agree_deeper_of_adjacent_agree (J L₁ L₂ : Nat → Bool) (t₀ N d : Nat)
    (hobs : ∀ i : Nat, i < N →
      srow J L₁ (t₀ + i) d = srow J L₂ (t₀ + i) d ∧
      srow J L₁ (t₀ + i) (d + 1) = srow J L₂ (t₀ + i) (d + 1)) :
    ∀ k i : Nat, k + i < N →
      srow J L₁ (t₀ + i) (d + k) = srow J L₂ (t₀ + i) (d + k) ∧
      srow J L₁ (t₀ + i) (d + k + 1) = srow J L₂ (t₀ + i) (d + k + 1)
  | 0, i, hi => by simpa using hobs i (by omega)
  | k + 1, i, hi => by
    have ih0 := xor_agree_deeper_of_adjacent_agree J L₁ L₂ t₀ N d hobs k i (by omega)
    have ih1 := xor_agree_deeper_of_adjacent_agree J L₁ L₂ t₀ N d hobs k (i + 1) (by omega)
    refine ⟨by simpa [Nat.add_assoc] using ih0.2, ?_⟩
    by_cases hdk0 : d + k = 0
    · have hd0 : d = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hd0; subst hk0
      show srow J L₁ (t₀ + i) 2 = srow J L₂ (t₀ + i) 2
      rw [srow_inv_two, srow_inv_two,
          show (t₀ + i) + 1 = t₀ + (i + 1) by omega,
          ih1.2, ih0.2]
    · have hge2 : 2 ≤ d + k + 1 := by omega
      rw [show d + (k + 1) + 1 = (d + k + 1) + 1 by omega,
          srow_inv_ge_two J L₁ (t₀ + i) (d + k + 1) hge2,
          srow_inv_ge_two J L₂ (t₀ + i) (d + k + 1) hge2,
          show (t₀ + i) + 1 = t₀ + (i + 1) by omega,
          ih1.2, ih0.2,
          show (d + k + 1) - 1 = d + k by omega, ih0.1]

theorem xor_agree_all_ge_of_adjacent_agree (J L₁ L₂ : Nat → Bool) (d : Nat)
    (hobs : ∀ t : Nat, srow J L₁ t d = srow J L₂ t d ∧ srow J L₁ t (d + 1) = srow J L₂ t (d + 1)) :
    ∀ k : Nat, d ≤ k → ∀ t : Nat, srow J L₁ t k = srow J L₂ t k := by
  intro k hk t
  have h := (xor_agree_deeper_of_adjacent_agree J L₁ L₂ t (k - d + 1) d
    (fun i _ => hobs (t + i)) (k - d) 0 (by omega)).1
  rwa [Nat.add_zero, show d + (k - d) = k by omega] at h

private theorem find_xor_maximal_silent_defect (J L₁ L₂ : Nat → Bool)
    (hdis : ∃ t₀ : Nat, srow J L₁ t₀ 1 ≠ srow J L₂ t₀ 1) :
    ∀ n : Nat, (∀ k : Nat, n < k → ∀ t : Nat, srow J L₁ t k = srow J L₂ t k) →
      ∃ r : Nat, 1 ≤ r ∧ r ≤ n ∧ IsXorMaximalSilentDefect J L₁ L₂ r
  | 0, hgt => by
    obtain ⟨t₀, ht₀⟩ := hdis
    exact absurd (hgt 1 (by omega) t₀) ht₀
  | n + 1, hgt => by
    by_cases hex : ∃ t : Nat, xorSilentDefect J L₁ L₂ (n + 1) t = true
    · exact ⟨n + 1, by omega, Nat.le_refl _, by omega, hex, hgt⟩
    · have h_eq : ∀ t : Nat, srow J L₁ t (n + 1) = srow J L₂ t (n + 1) := by
        intro t
        cases hsd : xorSilentDefect J L₁ L₂ (n + 1) t
        · exact srow_eq_of_defect_false hsd
        · exact absurd ⟨t, hsd⟩ hex
      have hgt' : ∀ k : Nat, n < k → ∀ t : Nat, srow J L₁ t k = srow J L₂ t k := by
        intro k hk t
        by_cases hke : k = n + 1
        · subst hke; exact h_eq t
        · exact hgt k (by omega) t
      obtain ⟨r, hr1, _, hmax⟩ := find_xor_maximal_silent_defect J L₁ L₂ hdis n hgt'
      exact ⟨r, hr1, by omega, hmax⟩

/-- Existence and uniqueness of the maximal silent-defect depth `1 ≤ r < d` under shared XOR boundary input `J`. -/
theorem xor_exists_maximal_silent_defect (J L₁ L₂ : Nat → Bool) (d : Nat) (hd : 2 ≤ d)
    (hdis : ∃ t₀ : Nat, srow J L₁ t₀ 1 ≠ srow J L₂ t₀ 1)
    (hobs : ∀ t : Nat, srow J L₁ t d = srow J L₂ t d ∧ srow J L₁ t (d + 1) = srow J L₂ t (d + 1)) :
    ∃ r : Nat, 1 ≤ r ∧ r < d ∧ IsXorMaximalSilentDefect J L₁ L₂ r ∧
      ∀ r' : Nat, IsXorMaximalSilentDefect J L₁ L₂ r' → r' = r := by
  have hall := xor_agree_all_ge_of_adjacent_agree J L₁ L₂ d hobs
  obtain ⟨r, hr1, hrle, hmax⟩ := find_xor_maximal_silent_defect J L₁ L₂ hdis (d - 1)
    (fun k hk t => hall k (by omega) t)
  refine ⟨r, hr1, by omega, hmax, fun r' hmax' => ?_⟩
  rcases Nat.lt_trichotomy r' r with hlt | heq | hgt
  · obtain ⟨t, ht⟩ := hmax.2.1
    have he := hmax'.2.2 r hlt t
    unfold xorSilentDefect at ht; rw [he, Bool.xor_self] at ht; cases ht
  · exact heq
  · obtain ⟨t, ht⟩ := hmax'.2.1
    have he := hmax.2.2 r' hgt t
    unfold xorSilentDefect at ht; rw [he, Bool.xor_self] at ht; cases ht

/-- **Eastern Black-Neighbor Condition for Silent Defects (`∀ r ≥ 1`, Arbitrary `J`).**
Because `r + 1 ≥ 2` evolves by `srow_inv_ge_two` without touching `J`, any active defect
`δ_r(t) = true` invisible at `(c_{r+1}, c_{r+2})` requires `c_{r+1}(L₁, t) = true`. -/
theorem xor_silent_defect_black_shield (J L₁ L₂ : Nat → Bool) (r : Nat) (hr : 1 ≤ r)
    (h1 : ∀ t : Nat, srow J L₁ t (r + 1) = srow J L₂ t (r + 1))
    (h2 : ∀ t : Nat, srow J L₁ t (r + 2) = srow J L₂ t (r + 2)) :
    ∀ t : Nat, xorSilentDefect J L₁ L₂ r t = true → srow J L₁ t (r + 1) = true := by
  intro t hsd
  have i1 := srow_inv_ge_two J L₁ t (r + 1) (by omega)
  have i2 := srow_inv_ge_two J L₂ t (r + 1) (by omega)
  rw [show (r + 1) - 1 = r by omega] at i1 i2
  rw [← h2 t, ← h1 (t + 1), ← h1 t] at i2
  have heq := i1.symm.trans i2
  unfold xorSilentDefect at hsd
  revert heq hsd
  cases srow J L₁ (t + 1) (r + 1) <;> cases srow J L₁ t (r + 1) <;>
    cases srow J L₁ t r <;> cases srow J L₂ t r <;> decide

/-- **One-Step Silent-Defect Update Under Shared XOR Boundary Input (`∀ r ≥ 2`, Arbitrary `J`).** -/
theorem xor_silent_defect_step (J L₁ L₂ : Nat → Bool) (r : Nat) (hr : 2 ≤ r)
    (h1 : ∀ t : Nat, srow J L₁ t (r + 1) = srow J L₂ t (r + 1)) (t : Nat) :
    xorSilentDefect J L₁ L₂ r (t + 1) =
      xor (srow J L₁ t r || srow J L₁ t (r - 1)) (srow J L₂ t r || srow J L₂ t (r - 1)) := by
  unfold xorSilentDefect
  rw [srow_succ_ge_two J L₁ t r hr, srow_succ_ge_two J L₂ t r hr, h1 t]
  cases srow J L₂ t (r + 1) <;> cases (srow J L₁ t r || srow J L₁ t (r - 1)) <;>
    cases (srow J L₂ t r || srow J L₂ t (r - 1)) <;> rfl

/-- Self-quenching law (`r ≥ 2`): `δ_r(t) = false ∧ c_r(t) = true ⟹ δ_r(t + 1) = false`. -/
theorem xor_silent_defect_self_quench (J L₁ L₂ : Nat → Bool) (r : Nat) (hr : 2 ≤ r)
    (h1 : ∀ t : Nat, srow J L₁ t (r + 1) = srow J L₂ t (r + 1)) (t : Nat) :
    xorSilentDefect J L₁ L₂ r t = false → srow J L₁ t r = true →
      xorSilentDefect J L₁ L₂ r (t + 1) = false := by
  intro hsd hc1
  rw [xor_silent_defect_step J L₁ L₂ r hr h1 t]
  unfold xorSilentDefect at hsd
  rw [hc1] at hsd ⊢
  revert hsd
  cases srow J L₂ t r <;> cases srow J L₁ t (r - 1) <;> cases srow J L₂ t (r - 1) <;> decide

/-- Western injection law (`r ≥ 2`): `δ_r(t) = false ∧ c_r(t) = false ⟹ δ_r(t + 1) = δ_{r-1}(t)`. -/
theorem xor_silent_defect_west_inject (J L₁ L₂ : Nat → Bool) (r : Nat) (hr : 2 ≤ r)
    (h1 : ∀ t : Nat, srow J L₁ t (r + 1) = srow J L₂ t (r + 1)) (t : Nat) :
    xorSilentDefect J L₁ L₂ r t = false → srow J L₁ t r = false →
      xorSilentDefect J L₁ L₂ r (t + 1) = xorSilentDefect J L₁ L₂ (r - 1) t := by
  intro hsd hc1
  rw [xor_silent_defect_step J L₁ L₂ r hr h1 t]
  unfold xorSilentDefect at hsd ⊢
  rw [hc1] at hsd ⊢
  revert hsd
  cases srow J L₂ t r <;> cases srow J L₁ t (r - 1) <;> cases srow J L₂ t (r - 1) <;> decide

/-- **Depth-1 Defect Conservation Under Arbitrary XOR Boundary Input `J`.**
Because `J(t)` couples linearly (`⊕ J(t)`) to both branches, `c_2(L₁) = c_2(L₂)` implies
`δ_1(t + 1) = δ_1(t)` for every `t ∈ ℕ` and arbitrary `J`. -/
theorem xor_silent_defect_depth_one_const (J L₁ L₂ : Nat → Bool)
    (h2 : ∀ t : Nat, srow J L₁ t 2 = srow J L₂ t 2) :
    ∀ t : Nat, xorSilentDefect J L₁ L₂ 1 t = xorSilentDefect J L₁ L₂ 1 0
  | 0 => rfl
  | t + 1 => by
    have hstep : xorSilentDefect J L₁ L₂ 1 (t + 1) = xorSilentDefect J L₁ L₂ 1 t := by
      unfold xorSilentDefect
      rw [srow_succ_one, srow_succ_one, h2 t]
      cases srow J L₂ t 2 <;> cases srow J L₁ t 1 <;> cases srow J L₂ t 1 <;> cases J t <;> rfl
    rw [hstep, xor_silent_defect_depth_one_const J L₁ L₂ h2 t]

/-- Under `FinSupp L₁` and `EventuallyPeriodic J`, agreement on `(c_2, c_3)` forces `δ_1 ≡ false`. -/
theorem xor_no_silent_defect_at_depth_one (J L₁ L₂ : Nat → Bool)
    (hfin : FinSupp L₁) (hJ : EventuallyPeriodic J)
    (h2 : ∀ t : Nat, srow J L₁ t 2 = srow J L₂ t 2)
    (h3 : ∀ t : Nat, srow J L₁ t 3 = srow J L₂ t 3) :
    ∀ t : Nat, xorSilentDefect J L₁ L₂ 1 t = false := by
  intro t
  cases h0 : xorSilentDefect J L₁ L₂ 1 0
  · rw [xor_silent_defect_depth_one_const J L₁ L₂ h2 t, h0]
  · exfalso
    have hc2 : ∀ s : Nat, srow J L₁ s 2 = true := fun s =>
      xor_silent_defect_black_shield J L₁ L₂ 1 (Nat.le_refl 1) h2 h3 s
        (by rw [xor_silent_defect_depth_one_const J L₁ L₂ h2 s, h0])
    have hnz : ∃ k : Nat, 1 ≤ k ∧ L₁ k = true := ⟨2, by decide, by simpa [srow] using hc2 0⟩
    exact srow_col_not_eventually_periodic_of_finSupp hfin hnz hJ 2 (by decide)
      ⟨0, 1, by decide, fun u _ => by dsimp only; rw [hc2 (u + 1), hc2 u]⟩

/-- **Algebraic Westward Precursor Law (`silent_defect_reignition_requires_west_precursor`).**
For any depth `r ≥ 2` and arbitrary XOR boundary input `J`, if `c_{r+1}` agrees on `(L₁, L₂)`,
then any re-ignition `δ_r(t) = false ∧ δ_r(t + 1) = true` after a quench forces a simultaneous
white window `c_r(L₁, t) = false ∧ c_r(L₂, t) = false` and an active western precursor defect
`δ_{r-1}(t) = true`. -/
theorem silent_defect_reignition_requires_west_precursor (J L₁ L₂ : Nat → Bool)
    (r : Nat) (hr : 2 ≤ r)
    (h1 : ∀ s : Nat, srow J L₁ s (r + 1) = srow J L₂ s (r + 1)) (t : Nat)
    (hq : xorSilentDefect J L₁ L₂ r t = false)
    (hre : xorSilentDefect J L₁ L₂ r (t + 1) = true) :
    srow J L₁ t r = false ∧ srow J L₂ t r = false ∧
      xorSilentDefect J L₁ L₂ (r - 1) t = true := by
  have heq : srow J L₁ t r = srow J L₂ t r := srow_eq_of_defect_false hq
  cases hc1 : srow J L₁ t r
  · have hc2 : srow J L₂ t r = false := by rw [← heq, hc1]
    have hinj := xor_silent_defect_west_inject J L₁ L₂ r hr h1 t hq hc1
    rw [hre] at hinj
    exact ⟨rfl, hc2, hinj.symm⟩
  · have hsq := xor_silent_defect_self_quench J L₁ L₂ r hr h1 t hq hc1
    rw [hre] at hsq
    cases hsq

/-- Zero-boundary (`zrow`) corollary of `silent_defect_reignition_requires_west_precursor`
for all `r ≥ 1` (showing `r ≥ 2` is forced since `δ_1` is conserved at `r = 1`). -/
theorem silent_defect_reignition_requires_west_precursor_zrow (L₁ L₂ : Nat → Bool)
    (r : Nat) (hr : 1 ≤ r)
    (h1 : ∀ s : Nat, zrow L₁ s (r + 1) = zrow L₂ s (r + 1)) (t : Nat)
    (hq : silentDefect L₁ L₂ r t = false)
    (hre : silentDefect L₁ L₂ r (t + 1) = true) :
    2 ≤ r ∧ zrow L₁ t r = false ∧ zrow L₂ t r = false ∧
      silentDefect L₁ L₂ (r - 1) t = true := by
  have hsd_eq : ∀ k u, xorSilentDefect (fun _ => false) L₁ L₂ k u = silentDefect L₁ L₂ k u := by
    intro k u
    unfold xorSilentDefect silentDefect
    rw [srow_zero_input_apply, srow_zero_input_apply]
  have h1' : ∀ s : Nat, srow (fun _ => false) L₁ s (r + 1) = srow (fun _ => false) L₂ s (r + 1) := by
    intro s; rw [srow_zero_input_apply, srow_zero_input_apply, h1 s]
  by_cases hr1 : r = 1
  · subst hr1
    have hconst := xor_silent_defect_depth_one_const (fun _ => false) L₁ L₂ h1'
    have hstep : xorSilentDefect (fun _ => false) L₁ L₂ 1 (t + 1) =
        xorSilentDefect (fun _ => false) L₁ L₂ 1 t :=
      (hconst (t + 1)).trans (hconst t).symm
    rw [hsd_eq, hsd_eq, hq, hre] at hstep
    cases hstep
  · have hr2 : 2 ≤ r := by omega
    have hq' : xorSilentDefect (fun _ => false) L₁ L₂ r t = false := by rw [hsd_eq]; exact hq
    have hre' : xorSilentDefect (fun _ => false) L₁ L₂ r (t + 1) = true := by rw [hsd_eq]; exact hre
    obtain ⟨c1, c2, hw⟩ := silent_defect_reignition_requires_west_precursor
      (fun _ => false) L₁ L₂ r hr2 h1' t hq' hre'
    rw [srow_zero_input_apply] at c1 c2
    rw [hsd_eq] at hw
    exact ⟨hr2, c1, c2, hw⟩

/-- **Unit-Speed Shallowest-Defect Propagation (`shallowest_defect_reaches_depth_one`).**
For any XOR boundary input `J`, if `k ≥ 1` is the shallowest active disagreement column at tick `t`
(`δ_j(t) = false` for `1 ≤ j < k` and `δ_k(t) = true`), then `δ_1(t + (k - 1)) = true`. -/
theorem shallowest_defect_reaches_depth_one (J L₁ L₂ : Nat → Bool) :
    ∀ k : Nat, 1 ≤ k → ∀ t : Nat,
      (∀ j : Nat, 1 ≤ j → j < k → xorSilentDefect J L₁ L₂ j t = false) →
      xorSilentDefect J L₁ L₂ k t = true →
      xorSilentDefect J L₁ L₂ 1 (t + (k - 1)) = true
  | 0, hk, _, _, _ => by omega
  | 1, _, t, _, hk1 => by simpa using hk1
  | m + 2, _, t, hlt, hkm => by
    by_cases hm0 : m = 0
    · subst hm0
      have hd1 : srow J L₁ t 1 = srow J L₂ t 1 :=
        srow_eq_of_defect_false (hlt 1 (Nat.le_refl 1) (by decide))
      show xorSilentDefect J L₁ L₂ 1 (t + 1) = true
      unfold xorSilentDefect at hkm ⊢
      rw [srow_succ_one, srow_succ_one, hd1]
      revert hkm
      cases srow J L₁ t 2 <;> cases srow J L₂ t 2 <;> cases (xor (srow J L₂ t 1) (J t)) <;> decide
    · have hm1 : 1 ≤ m := by omega
      have hlt_next : ∀ j : Nat, 1 ≤ j → j < m + 1 →
          xorSilentDefect J L₁ L₂ j (t + 1) = false := by
        intro j hj1 hjlt
        by_cases hj_one : j = 1
        · subst hj_one
          have e1 := srow_eq_of_defect_false (hlt 1 (Nat.le_refl 1) (by omega))
          have e2 := srow_eq_of_defect_false (hlt 2 (by decide) (by omega))
          unfold xorSilentDefect
          rw [srow_succ_one, srow_succ_one, e1, e2, Bool.xor_self]
        · have hj2 : 2 ≤ j := by omega
          have e_up := srow_eq_of_defect_false (hlt (j + 1) (by omega) (by omega))
          have e_cur := srow_eq_of_defect_false (hlt j hj1 (by omega))
          have e_dn := srow_eq_of_defect_false (hlt (j - 1) (by omega) (by omega))
          unfold xorSilentDefect
          rw [srow_succ_ge_two J L₁ t j hj2, srow_succ_ge_two J L₂ t j hj2,
              e_up, e_cur, e_dn, Bool.xor_self]
      have hk_next : xorSilentDefect J L₁ L₂ (m + 1) (t + 1) = true := by
        have e_cur := srow_eq_of_defect_false (hlt (m + 1) (by omega) (by omega))
        have e_dn := srow_eq_of_defect_false (hlt m hm1 (by omega))
        unfold xorSilentDefect at hkm ⊢
        rw [srow_succ_ge_two J L₁ t (m + 1) (by omega),
            srow_succ_ge_two J L₂ t (m + 1) (by omega),
            show (m + 1) + 1 = m + 2 from rfl,
            show (m + 1) - 1 = m by omega, e_cur, e_dn]
        revert hkm
        cases srow J L₁ t (m + 2) <;> cases srow J L₂ t (m + 2) <;>
          cases (srow J L₂ t (m + 1) || srow J L₂ t m) <;> decide
      have ih := shallowest_defect_reaches_depth_one J L₁ L₂ (m + 1) (by omega) (t + 1) hlt_next hk_next
      rwa [show (t + 1) + ((m + 1) - 1) = t + ((m + 2) - 1) by omega] at ih

/-- Period-3 `011^∞` effective XOR boundary input `J_{011}(t) = [t % 3 = 1]` (`(0, 1, 0)^∞`). -/
def J011 (t : Nat) : Bool := decide (t % 3 = 1)

theorem J011_eq_effWord3 (t : Nat) : J011 t = wordAt3 (effWord3 w011) t := by
  unfold J011
  rw [wordAt3_effWord3, wordAt3_011, wordAt3_011]
  rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h
  · rw [h, show (t + 1) % 3 = 1 by omega]; rfl
  · rw [h, show (t + 1) % 3 = 2 by omega]; rfl
  · rw [h, show (t + 1) % 3 = 0 by omega]; rfl

/-- Canonical `011^∞` depth-1 boundary stream `(u_m, false, true)` parameterized by `u : Nat → Bool`. -/
def stream011 (u : Nat → Bool) (t : Nat) : Bool :=
  if t % 3 = 0 then u (t / 3) else if t % 3 = 1 then false else true

theorem stream011_fits3 (u : Nat → Bool) (t : Nat) :
    fits3 (colPattern3 w011) (t % 3) (stream011 u t) = true := by
  rw [fits3_011]
  unfold stream011
  rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h <;> simp [h]

/-- **Shallow-Front Phase Quantization on `011^∞` (`shallowest_defect_011_phase_quantized`).**
Because `011^∞` fixes phases `1` (`false`) and `2` (`true`), any shallowest active defect at
depth `k ≥ 1` and tick `t` satisfies `(t + (k - 1)) % 3 = 0`. -/
theorem shallowest_defect_011_phase_quantized (J L₁ L₂ : Nat → Bool) (k t : Nat) (hk : 1 ≤ k)
    (hS₁ : ∀ s : Nat, fits3 (colPattern3 w011) (s % 3) (srow J L₁ s 1) = true)
    (hS₂ : ∀ s : Nat, fits3 (colPattern3 w011) (s % 3) (srow J L₂ s 1) = true)
    (hlt : ∀ j : Nat, 1 ≤ j → j < k → xorSilentDefect J L₁ L₂ j t = false)
    (hkt : xorSilentDefect J L₁ L₂ k t = true) :
    (t + (k - 1)) % 3 = 0 := by
  have hd1 := shallowest_defect_reaches_depth_one J L₁ L₂ k hk t hlt hkt
  let τ := t + (k - 1)
  have f1 := hS₁ τ
  have f2 := hS₂ τ
  rw [fits3_011] at f1 f2
  rcases (by omega : τ % 3 = 0 ∨ τ % 3 = 1 ∨ τ % 3 = 2) with e | e | e
  · exact e
  · simp only [e, ↓reduceIte, beq_iff_eq] at f1 f2
    unfold xorSilentDefect at hd1
    change xor (srow J L₁ τ 1) (srow J L₂ τ 1) = true at hd1
    rw [f1, f2] at hd1; cases hd1
  · simp only [e, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, beq_iff_eq] at f1 f2
    unfold xorSilentDefect at hd1
    change xor (srow J L₁ τ 1) (srow J L₂ τ 1) = true at hd1
    rw [f1, f2] at hd1; cases hd1


private def fitsPhase011 (ph mask : Nat) : Bool :=
  if ph = 1 then !mask.testBit 0 else if ph = 2 then mask.testBit 0 else true

private def pinStep011 (k ph mask : Nat) : Nat :=
  pk (fun i =>
    if i = 0 then
      xor (if k = 2 then true else mask.testBit 1) (xor (mask.testBit 0) (decide (ph = 1)))
    else
      xor (if i + 2 = k then true else mask.testBit (i + 1))
          (mask.testBit i || mask.testBit (i - 1))) (k - 1)

private def survives011 (k : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, ph, mask => fitsPhase011 ph mask && survives011 k n ((ph + 1) % 3) (pinStep011 k ph mask)

private theorem pinned011_dies_le_6 :
    ∀ k : Fin 5, ∀ m : Fin 32,
      survives011 (k.val + 2) 11 0 (m.val % 2 ^ (k.val + 1)) = false := by
  decide +kernel

private def encRow011 (L : Nat → Bool) (t w : Nat) : Nat :=
  pk (fun i => srow J011 L t (i + 1)) w

private theorem encRow011_step_pinned (L : Nat → Bool) (k t : Nat)
    (hk2 : 2 ≤ k) (hpin : srow J011 L t k = true) :
    pinStep011 k (t % 3) (encRow011 L t (k - 1)) = encRow011 L (t + 1) (k - 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold pinStep011
  conv => lhs; rw [pk_bit]
  conv => rhs; unfold encRow011; rw [pk_bit]
  by_cases hi : i < k - 1
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, encRow011, pk_bit, show 0 < k - 1 by omega, decide_true, Bool.true_and]
      rw [srow_succ_one]
      have hJ : J011 t = decide (t % 3 = 1) := rfl
      rw [hJ]
      by_cases hk_eq2 : k = 2
      · subst hk_eq2; simp [hpin]
      · simp [hk_eq2, show 1 < k - 1 by omega]
    · simp only [hi0, ↓reduceIte, encRow011, pk_bit, hi, show i - 1 < k - 1 by omega,
                 decide_true, Bool.true_and, show (i - 1) + 1 = i by omega]
      rw [srow_succ_ge_two J011 L t (i + 1) (by omega), show (i + 1) - 1 = i by omega]
      by_cases hitop : i + 2 = k
      · rw [show i + 1 + 1 = k by omega]; simp [hpin]
      · simp [hitop, show i + 1 < k - 1 by omega]
  · simp [hi]

private theorem survives011_of_pinned (L : Nat → Bool) (k : Nat) (hk2 : 2 ≤ k) :
    ∀ n t : Nat,
      (∀ j : Nat, j < n → srow J011 L (t + j) k = true ∧
        fits3 (colPattern3 w011) ((t + j) % 3) (srow J011 L (t + j) 1) = true) →
      survives011 k n (t % 3) (encRow011 L t (k - 1)) = true
  | 0, _, _ => rfl
  | n + 1, t, h => by
    unfold survives011
    obtain ⟨hp0, hf0⟩ := h 0 (by omega)
    rw [Nat.add_zero] at hp0 hf0
    have hv : fitsPhase011 (t % 3) (encRow011 L t (k - 1)) = true := by
      unfold fitsPhase011 encRow011
      rw [pk_bit]
      simp only [show 0 < k - 1 by omega, decide_true, Bool.true_and, Nat.zero_add]
      rw [fits3_011] at hf0
      rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with e | e | e
      · simp [e]
      · simp only [e, ↓reduceIte, beq_iff_eq] at hf0 ⊢; simp [hf0]
      · simp only [e, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, beq_iff_eq] at hf0 ⊢; exact hf0
    rw [hv, Bool.true_and, encRow011_step_pinned L k t hk2 hp0,
        show (t % 3 + 1) % 3 = (t + 1) % 3 by omega]
    exact survives011_of_pinned L k hk2 n (t + 1) (fun j hj => by
      rw [show (t + 1) + j = t + (j + 1) by omega]
      exact h (j + 1) (by omega))

/-- Universal bulk `rkW5` descent (`∀ k ≥ 7`, arbitrary XOR boundary input `J`): if `c_k(t) = true`
for `t ≥ T`, then `c_{k-2}(t) = true` for `t ≥ T + 9`. -/
theorem srow_pinned_true_descends_ge_7 (J L : Nat → Bool) (k T : Nat) (hk : 7 ≤ k)
    (hpin : ∀ t : Nat, T ≤ t → srow J L t k = true) :
    ∀ t : Nat, T + 9 ≤ t → srow J L t (k - 2) = true := by
  let S : Nat → Nat := fun n =>
    rkW5 (srow J L (T + n) (k - 1)) (srow J L (T + n) (k - 2)) (srow J L (T + n) (k - 3))
          (srow J L (T + n) (k - 4)) (srow J L (T + n) (k - 5))
  have hstep : ∀ n,
      (S n = 0 → srow J L (T + n) (k - 2) = true ∧ S (n + 1) = 0) ∧
      (0 < S n → S (n + 1) < S n) := by
    intro n
    have sp := rkW5_spec (srow J L (T + n) (k - 1)) (srow J L (T + n) (k - 2))
      (srow J L (T + n) (k - 3)) (srow J L (T + n) (k - 4)) (srow J L (T + n) (k - 5))
      (srow J L (T + n) (k - 6))
    have e5 : srow J L (T + (n + 1)) (k - 1) =
        xor true (srow J L (T + n) (k - 1) || srow J L (T + n) (k - 2)) := by
      rw [show T + (n + 1) = (T + n) + 1 by omega,
          srow_succ_ge_two J L (T + n) (k - 1) (by omega),
          show (k - 1) + 1 = k by omega, show (k - 1) - 1 = k - 2 by omega,
          hpin (T + n) (by omega)]
    have e4 : srow J L (T + (n + 1)) (k - 2) =
        xor (srow J L (T + n) (k - 1)) (srow J L (T + n) (k - 2) || srow J L (T + n) (k - 3)) := by
      rw [show T + (n + 1) = (T + n) + 1 by omega,
          srow_succ_ge_two J L (T + n) (k - 2) (by omega),
          show (k - 2) + 1 = k - 1 by omega, show (k - 2) - 1 = k - 3 by omega]
    have e3 : srow J L (T + (n + 1)) (k - 3) =
        xor (srow J L (T + n) (k - 2)) (srow J L (T + n) (k - 3) || srow J L (T + n) (k - 4)) := by
      rw [show T + (n + 1) = (T + n) + 1 by omega,
          srow_succ_ge_two J L (T + n) (k - 3) (by omega),
          show (k - 3) + 1 = k - 2 by omega, show (k - 3) - 1 = k - 4 by omega]
    have e2 : srow J L (T + (n + 1)) (k - 4) =
        xor (srow J L (T + n) (k - 3)) (srow J L (T + n) (k - 4) || srow J L (T + n) (k - 5)) := by
      rw [show T + (n + 1) = (T + n) + 1 by omega,
          srow_succ_ge_two J L (T + n) (k - 4) (by omega),
          show (k - 4) + 1 = k - 3 by omega, show (k - 4) - 1 = k - 5 by omega]
    have e1 : srow J L (T + (n + 1)) (k - 5) =
        xor (srow J L (T + n) (k - 4)) (srow J L (T + n) (k - 5) || srow J L (T + n) (k - 6)) := by
      rw [show T + (n + 1) = (T + n) + 1 by omega,
          srow_succ_ge_two J L (T + n) (k - 5) (by omega),
          show (k - 5) + 1 = k - 4 by omega, show (k - 5) - 1 = k - 6 by omega]
    dsimp only [S]; rw [e5, e4, e3, e2, e1]; exact ⟨sp.1, sp.2.1⟩
  have hev := eventually_zero_of_rank S (fun n => srow J L (T + n) (k - 2) = true) 9
    (fun n => (hstep n).1) (fun n => (hstep n).2)
    (rkW5_spec (srow J L (T + 0) (k - 1)) (srow J L (T + 0) (k - 2))
      (srow J L (T + 0) (k - 3)) (srow J L (T + 0) (k - 4))
      (srow J L (T + 0) (k - 5)) (srow J L (T + 0) (k - 6))).2.2
  intro t ht
  have := hev (t - T) (by omega)
  rwa [show T + (t - T) = t by omega] at this

private theorem no_const_col_011_le (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits3 (colPattern3 w011) (t % 3) (srow J011 L t 1) = true) :
    ∀ K k : Nat, 1 ≤ k → k ≤ K →
      ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J011 L t k = b) := by
  intro K
  induction K with
  | zero => intro k hk1 hk0; omega
  | succ K ih =>
    intro k hk1 hkK
    by_cases hlt : k ≤ K
    · exact ih k hk1 hlt
    · have hke : k = K + 1 := by omega
      subst hke
      rintro ⟨T, b, hT⟩
      obtain ⟨T₀, hT₀⟩ := hskel
      rcases K with _ | m
      · let t₁ := 3 * (max T T₀ + 1) + 1
        have f1 := hT₀ t₁ (by dsimp [t₁]; omega)
        have f2 := hT₀ (t₁ + 1) (by dsimp [t₁]; omega)
        rw [show t₁ % 3 = 1 by dsimp [t₁]; omega, fits3_011] at f1
        rw [show (t₁ + 1) % 3 = 2 by dsimp [t₁]; omega, fits3_011] at f2
        have v1 : srow J011 L t₁ 1 = false := by simpa using f1
        have v2 : srow J011 L (t₁ + 1) 1 = true := by simpa using f2
        have e1 := hT t₁ (by dsimp [t₁]; omega)
        have e2 := hT (t₁ + 1) (by dsimp [t₁]; omega)
        rw [v1] at e1; rw [v2, ← e1] at e2; cases e2
      · cases b with
        | false =>
          rcases m with _ | r
          · let t₁ := 3 * (max T T₀ + 1) + 1
            have f1 := hT₀ t₁ (by dsimp [t₁]; omega)
            have f4 := hT₀ (t₁ + 3) (by dsimp [t₁]; omega)
            rw [show t₁ % 3 = 1 by dsimp [t₁]; omega, fits3_011] at f1
            rw [show (t₁ + 3) % 3 = 1 by dsimp [t₁]; omega, fits3_011] at f4
            have c1_0 : srow J011 L t₁ 1 = false := by simpa using f1
            have c1_3 : srow J011 L (t₁ + 3) 1 = false := by simpa using f4
            have s1 : srow J011 L (t₁ + 1) 1 = true := by
              rw [srow_succ_one, hT t₁ (by dsimp [t₁]; omega), c1_0]
              unfold J011; simp [show t₁ % 3 = 1 by dsimp [t₁]; omega]
            have s2 : srow J011 L (t₁ + 2) 1 = true := by
              rw [show t₁ + 2 = (t₁ + 1) + 1 by omega, srow_succ_one,
                  hT (t₁ + 1) (by dsimp [t₁]; omega), s1]
              unfold J011; simp [show (t₁ + 1) % 3 = 2 by dsimp [t₁]; omega]
            have s3 : srow J011 L (t₁ + 3) 1 = true := by
              rw [show t₁ + 3 = (t₁ + 2) + 1 by omega, srow_succ_one,
                  hT (t₁ + 2) (by dsimp [t₁]; omega), s2]
              unfold J011; simp [show (t₁ + 2) % 3 = 0 by dsimp [t₁]; omega]
            rw [c1_3] at s3; cases s3
          · have hmono : ∀ t : Nat, T ≤ t →
                srow J011 L (t + 1) (r + 2) = (srow J011 L t (r + 2) || srow J011 L t (r + 1)) := by
              intro t ht
              rw [srow_succ_ge_two J011 L t (r + 2) (by omega),
                  show (r + 2) + 1 = r + 3 by omega,
                  show (r + 2) - 1 = r + 1 by omega, hT t ht]
              cases (srow J011 L t (r + 2) || srow J011 L t (r + 1)) <;> rfl
            by_cases hex : ∃ t₁ : Nat, T ≤ t₁ ∧ srow J011 L t₁ (r + 2) = true
            · obtain ⟨t₁, ht₁, htrue⟩ := hex
              have hstay : ∀ j : Nat, srow J011 L (t₁ + j) (r + 2) = true := by
                intro j
                induction j with
                | zero => rwa [Nat.add_zero]
                | succ j ihj =>
                  rw [show t₁ + (j + 1) = (t₁ + j) + 1 by omega,
                      hmono (t₁ + j) (by omega), ihj, Bool.true_or]
              refine ih (r + 2) (by omega) (Nat.le_refl _) ⟨t₁, true, fun t ht => ?_⟩
              have := hstay (t - t₁)
              rwa [show t₁ + (t - t₁) = t by omega] at this
            · refine ih (r + 2) (by omega) (Nat.le_refl _) ⟨T, false, fun t ht => ?_⟩
              cases hv : srow J011 L t (r + 2)
              · rfl
              · exact absurd ⟨t, ht, hv⟩ hex
        | true =>
          by_cases hle6 : m + 2 ≤ 6
          · let t₁ := 3 * (max T T₀ + 1)
            have hsurv := survives011_of_pinned L (m + 2) (by omega) 11 t₁
              (fun j _ => ⟨hT (t₁ + j) (by dsimp [t₁]; omega),
                           hT₀ (t₁ + j) (by dsimp [t₁]; omega)⟩)
            rw [show t₁ % 3 = 0 by dsimp [t₁]; omega] at hsurv
            have hlt_enc : encRow011 L t₁ (m + 1) < 2 ^ (m + 1) := pk_lt_pow2 _ (m + 1)
            have hlt32 : encRow011 L t₁ (m + 1) < 32 :=
              Nat.lt_of_lt_of_le hlt_enc
                (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show m + 1 ≤ 5 by omega))
            have hdie := pinned011_dies_le_6 ⟨m, by omega⟩ ⟨encRow011 L t₁ (m + 1), hlt32⟩
            simp only [Nat.mod_eq_of_lt hlt_enc] at hdie
            rw [show (m + 2) - 1 = m + 1 by omega] at hsurv
            rw [hdie] at hsurv; cases hsurv
          · have hge7 : 7 ≤ m + 2 := by omega
            have hdesc := srow_pinned_true_descends_ge_7 J011 L (m + 2) T hge7 hT
            exact ih m (by omega) (by omega) ⟨T + 9, true, hdesc⟩

/-- **All-Column Non-Constancy on `011^∞` (`∀ k ≥ 1`).**
No column `k ≥ 1` of `srow J011 L` on an eventual `011^∞` depth-1 skeleton is ever eventually constant. -/
theorem skeleton_011_no_eventually_const_col (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits3 (colPattern3 w011) (t % 3) (srow J011 L t 1) = true) :
    ∀ k : Nat, 1 ≤ k → ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J011 L t k = b) :=
  fun k hk => no_const_col_011_le L hskel k k hk (Nat.le_refl k)

/-- **Infinitely-Often Silent-Defect Quenching on `011^∞` (`∀ r ≥ 1`).** -/
theorem silent_defect_011_quenches_infinitely_often (L₁ L₂ : Nat → Bool) (r : Nat) (hr : 1 ≤ r)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits3 (colPattern3 w011) (t % 3) (srow J011 L₁ t 1) = true)
    (h1 : ∀ t : Nat, srow J011 L₁ t (r + 1) = srow J011 L₂ t (r + 1))
    (h2 : ∀ t : Nat, srow J011 L₁ t (r + 2) = srow J011 L₂ t (r + 2)) :
    ∀ T : Nat, ∃ t : Nat, T ≤ t ∧ xorSilentDefect J011 L₁ L₂ r t = false := by
  intro T
  by_cases hex : ∃ t : Nat, T ≤ t ∧ xorSilentDefect J011 L₁ L₂ r t = false
  · exact hex
  · exfalso
    refine skeleton_011_no_eventually_const_col L₁ hskel (r + 1) (by omega) ⟨T, true, fun t ht => ?_⟩
    apply xor_silent_defect_black_shield J011 L₁ L₂ r hr h1 h2 t
    cases hsd : xorSilentDefect J011 L₁ L₂ r t
    · exact absurd ⟨t, ht, hsd⟩ hex
    · rfl


/-! ### Part 3: All-Depth (`∀ d : Nat`) Block-Observable Zero-Split Laws on `011^∞` and `0111^∞` -/

/-- Sharp block-observable memory of `(C_d^{011}(m), C_{d+1}^{011}(m))` on `011^∞`: `K_{011}(d) = ⌊(d + 2) / 3⌋`. -/
def K_011 (d : Nat) : Nat := (d + 2) / 3

/-- Pivot tick offset `ψ_{011}(d) = (3 - d % 3) % 3 ∈ {0, 1, 2}` at depth `d + 1`. -/
def psi011 (d : Nat) : Nat := (3 - d % 3) % 3

theorem psi011_lt_3 (d : Nat) : psi011 d < 3 := by
  unfold psi011; omega

theorem psi011_add_d (d : Nat) : psi011 d + d = 3 * K_011 d := by
  unfold psi011 K_011; omega

/-- 3-step block of column `d` at block index `m` under `srow J L`. -/
def sBlock3 (J L : Nat → Bool) (d m : Nat) : Block3 :=
  (srow J L (3 * m) d, srow J L (3 * m + 1) d, srow J L (3 * m + 2) d)

/-- Adjacent-column 3-step block pair `(C_d(m), C_{d+1}(m))` under `srow J L`. -/
def sJointBlock3 (J L : Nat → Bool) (d m : Nat) : Block3 × Block3 :=
  (sBlock3 J L d m, sBlock3 J L (d + 1) m)

/-- Local sliding-block map for `(C_d^{011}(m), C_{d+1}^{011}(m))`. -/
def blockObs011 (d : Nat) (f : Nat → Bool) : Block3 × Block3 :=
  ((srecon J011 (stream011 f) d 0, srecon J011 (stream011 f) d 1, srecon J011 (stream011 f) d 2),
   (srecon J011 (stream011 f) (d + 1) 0, srecon J011 (stream011 f) (d + 1) 1,
    srecon J011 (stream011 f) (d + 1) 2))

/-- Bi-infinite sliding-block observable map on `(Int → Bool)` for `011^∞`. -/
def biJointBlock011 (d : Nat) (u : Int → Bool) (m : Int) : Block3 × Block3 :=
  blockObs011 d (fun i => u (m + (i : Int)))

/-- Local `N`-tick `011^∞` depth-1 skeleton trace predicate starting at phase-0 aligned tick `t₀`. -/
def Skeleton011Trace (L : Nat → Bool) (t₀ N : Nat) : Prop :=
  ∀ j : Nat, j < N → fits3 (colPattern3 w011) (j % 3) (srow J011 L (t₀ + j) 1) = true

private theorem srecon_shift_3m (a : Nat → Bool) (m : Nat) :
    ∀ q r : Nat, srecon J011 a q (3 * m + r) = srecon J011 (fun u => a (3 * m + u)) q r
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, r => by
    unfold srecon
    have hJ : J011 (3 * m + r) = J011 r := by
      unfold J011; simp [show (3 * m + r) % 3 = r % 3 by omega]
    rw [hJ, show (3 * m + r) + 1 = 3 * m + (r + 1) by omega]
  | q + 3, r => by
    unfold srecon
    rw [show (3 * m + r) + 1 = 3 * m + (r + 1) by omega,
        srecon_shift_3m a m (q + 2) (r + 1),
        srecon_shift_3m a m (q + 2) r,
        srecon_shift_3m a m (q + 1) r]

/-- Exact local sliding-block factorization of `sJointBlock3 J011 L d m` (`∀ d ∈ ℕ`). -/
theorem jointBlock_011_eq_blockMap_local (L : Nat → Bool) (d m : Nat)
    (hS : Skeleton011Trace L (3 * m) (d + 3)) :
    sJointBlock3 J011 L d m =
      blockObs011 d (fun i => srow J011 L (3 * (m + i)) 1) := by
  have hmatch : ∀ u : Nat, u < d + 3 →
      srow J011 L (3 * m + u) 1 = stream011 (fun i => srow J011 L (3 * (m + i)) 1) u := by
    intro u hu
    have hf := hS u hu
    rw [fits3_011] at hf
    unfold stream011
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with e | e | e
    · simp only [e, ↓reduceIte]
      congr 1; omega
    · simp only [e, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, beq_iff_eq] at hf ⊢; exact hf
    · simp only [e, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, beq_iff_eq] at hf ⊢
      exact hf
  have hcomp : ∀ q r : Nat, r < 3 → q ≤ d + 1 →
      srow J011 L (3 * m + r) q = srecon J011 (stream011 (fun i => srow J011 L (3 * (m + i)) 1)) q r := by
    intro q r hr hq
    rw [shistory_eq_srecon J011 L q (3 * m + r), srecon_shift_3m]
    exact srecon_local q r (fun i hi => hmatch (r + i) (by omega)) (fun _ _ => rfl)
  unfold sJointBlock3 sBlock3 blockObs011
  rw [show 3 * m = 3 * m + 0 by omega,
      hcomp d 0 (by decide) (by omega),
      show (3 * m + 0) + 1 = 3 * m + 1 by omega,
      hcomp d 1 (by decide) (by omega),
      show (3 * m + 0) + 2 = 3 * m + 2 by omega,
      hcomp d 2 (by decide) (by omega),
      hcomp (d + 1) 0 (by decide) (by omega),
      hcomp (d + 1) 1 (by decide) (by omega),
      hcomp (d + 1) 2 (by decide) (by omega)]

private def get3 : Block3 → Nat → Bool
  | (b0, _, _), 0 => b0
  | (_, b1, _), 1 => b1
  | (_, _, b2), _ => b2

private theorem get3_srecon (J a : Nat → Bool) (q r : Nat) (hr : r < 3) :
    get3 (srecon J a q 0, srecon J a q 1, srecon J a q 2) r = srecon J a q r := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> rfl

/-- **Analytic Zero Forward Splits for All Depths on `011^∞` (`∀ d ∈ ℕ`).**
Flipping the top block bit `K_{011}(d)` while fixing bits `0 .. K_{011}(d) - 1` always flips
the `ψ_{011}(d)`-th phase of `C_{d+1}^{011}`. -/
theorem no_forward_split_011_all_d (d x : Nat) (hx : x < 2 ^ K_011 d) :
    blockObs011 d (fun i => x.testBit i) ≠
      blockObs011 d (fun i => (Nat.lor x (Nat.shiftLeft 1 (K_011 d))).testBit i) := by
  intro heq
  let f₁ : Nat → Bool := fun i => x.testBit i
  let f₂ : Nat → Bool := fun i => (Nat.lor x (Nat.shiftLeft 1 (K_011 d))).testBit i
  have hcomp := congrArg (fun p => get3 p.2 (psi011 d)) heq
  unfold blockObs011 at hcomp
  rw [get3_srecon J011 (stream011 f₁) (d + 1) (psi011 d) (psi011_lt_3 d),
      get3_srecon J011 (stream011 f₂) (d + 1) (psi011 d) (psi011_lt_3 d)] at hcomp
  have haff := srecon_aff J011 (stream011 f₁) (stream011 f₂) (d + 1) (by omega) (psi011 d) (fun i hi => by
    have hlt : psi011 d + i < 3 * K_011 d := by have := psi011_add_d d; omega
    unfold stream011
    by_cases hm : (psi011 d + i) % 3 = 0
    · simp only [hm, ↓reduceIte]
      have hq : (psi011 d + i) / 3 < K_011 d := by omega
      dsimp [f₁, f₂]
      change x.testBit _ = (x ||| (1 <<< K_011 d)).testBit _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [show ¬ K_011 d ≤ (psi011 d + i) / 3 by omega]
    · simp [hm])
  rw [hcomp, Bool.xor_self, show (d + 1) - 1 = d by omega, psi011_add_d d] at haff
  unfold stream011 at haff
  simp only [show (3 * K_011 d) % 3 = 0 by omega, ↓reduceIte,
             show (3 * K_011 d) / 3 = K_011 d by omega] at haff
  have hb1 : f₁ (K_011 d) = false := Nat.testBit_lt_two_pow hx
  have hb2 : f₂ (K_011 d) = true := by
    dsimp [f₂]
    change (x ||| (1 <<< K_011 d)).testBit (K_011 d) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have h10 : (1 : Nat).testBit 0 = true := by decide
    simp [h10]
  rw [hb1, hb2] at haff
  cases haff


/-- Period-4 `0111^∞` effective XOR boundary input `J_{0111}(t) = [t % 4 ∈ {1, 2}]` (`(0, 1, 1, 0)^∞`). -/
def J0111 (t : Nat) : Bool := decide (t % 4 = 1 ∨ t % 4 = 2)

theorem J0111_eq_effWord (t : Nat) : J0111 t = wordAt (effWord w0111) t := by
  unfold J0111
  rw [wordAt_effWord, wordAt_0111, wordAt_0111]
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
  · rw [h, show (t + 1) % 4 = 1 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 2 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 3 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 0 by omega]; rfl

/-- Canonical `0111^∞` depth-1 boundary stream `(u_m, false, false, true)` parameterized by `u`. -/
def stream0111 (u : Nat → Bool) (t : Nat) : Bool :=
  if t % 4 = 0 then u (t / 4) else if t % 4 = 3 then true else false

theorem stream0111_fits (u : Nat → Bool) (t : Nat) :
    fits (colPattern w0111) (t % 4) (stream0111 u t) = true := by
  rw [fits_0011 w0111 (Or.inr rfl)]
  unfold stream0111
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;> simp [h]

/-- Sharp block-observable memory of `(C_d^{0111}(m), C_{d+1}^{0111}(m))`: `K_{0111}(d) = ⌊(d + 3) / 4⌋`. -/
def K_0111 (d : Nat) : Nat := (d + 3) / 4

/-- Pivot tick offset `ψ_{0111}(d) = (4 - d % 4) % 4 ∈ {0, 1, 2, 3}` at depth `d + 1`. -/
def psi0111 (d : Nat) : Nat := (4 - d % 4) % 4

theorem psi0111_lt_4 (d : Nat) : psi0111 d < 4 := by
  unfold psi0111; omega

theorem psi0111_add_d (d : Nat) : psi0111 d + d = 4 * K_0111 d := by
  unfold psi0111 K_0111; omega

/-- 4-step column block type for Period-4 `0111^∞`. -/
abbrev Block4 : Type := Bool × Bool × Bool × Bool

def sBlock4 (J L : Nat → Bool) (d m : Nat) : Block4 :=
  (srow J L (4 * m) d, srow J L (4 * m + 1) d, srow J L (4 * m + 2) d, srow J L (4 * m + 3) d)

def sJointBlock4 (J L : Nat → Bool) (d m : Nat) : Block4 × Block4 :=
  (sBlock4 J L d m, sBlock4 J L (d + 1) m)

def blockObs0111 (d : Nat) (f : Nat → Bool) : Block4 × Block4 :=
  ((srecon J0111 (stream0111 f) d 0, srecon J0111 (stream0111 f) d 1,
    srecon J0111 (stream0111 f) d 2, srecon J0111 (stream0111 f) d 3),
   (srecon J0111 (stream0111 f) (d + 1) 0, srecon J0111 (stream0111 f) (d + 1) 1,
    srecon J0111 (stream0111 f) (d + 1) 2, srecon J0111 (stream0111 f) (d + 1) 3))

def biJointBlock0111 (d : Nat) (u : Int → Bool) (m : Int) : Block4 × Block4 :=
  blockObs0111 d (fun i => u (m + (i : Int)))

def Skeleton0111Trace (L : Nat → Bool) (t₀ N : Nat) : Prop :=
  ∀ j : Nat, j < N → fits (colPattern w0111) (j % 4) (srow J0111 L (t₀ + j) 1) = true

private theorem srecon_shift_4m (a : Nat → Bool) (m : Nat) :
    ∀ q r : Nat, srecon J0111 a q (4 * m + r) = srecon J0111 (fun u => a (4 * m + u)) q r
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, r => by
    unfold srecon
    have hJ : J0111 (4 * m + r) = J0111 r := by
      unfold J0111; simp [show (4 * m + r) % 4 = r % 4 by omega]
    rw [hJ, show (4 * m + r) + 1 = 4 * m + (r + 1) by omega]
  | q + 3, r => by
    unfold srecon
    rw [show (4 * m + r) + 1 = 4 * m + (r + 1) by omega,
        srecon_shift_4m a m (q + 2) (r + 1),
        srecon_shift_4m a m (q + 2) r,
        srecon_shift_4m a m (q + 1) r]

theorem jointBlock_0111_eq_blockMap_local (L : Nat → Bool) (d m : Nat)
    (hS : Skeleton0111Trace L (4 * m) (d + 4)) :
    sJointBlock4 J0111 L d m =
      blockObs0111 d (fun i => srow J0111 L (4 * (m + i)) 1) := by
  have hmatch : ∀ u : Nat, u < d + 4 →
      srow J0111 L (4 * m + u) 1 = stream0111 (fun i => srow J0111 L (4 * (m + i)) 1) u := by
    intro u hu
    have hf := hS u hu
    rw [fits_0011 w0111 (Or.inr rfl)] at hf
    unfold stream0111
    rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3) with e | e | e | e
    · simp only [e, ↓reduceIte]; congr 1; omega
    · simp only [e, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 3 by decide, ↓reduceIte, beq_iff_eq] at hf ⊢
      exact hf
    · simp only [e, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 3 by decide, ↓reduceIte, beq_iff_eq] at hf ⊢
      exact hf
    · simp only [e, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, beq_iff_eq] at hf ⊢
      exact hf
  have hcomp : ∀ q r : Nat, r < 4 → q ≤ d + 1 →
      srow J0111 L (4 * m + r) q = srecon J0111 (stream0111 (fun i => srow J0111 L (4 * (m + i)) 1)) q r := by
    intro q r hr hq
    rw [shistory_eq_srecon J0111 L q (4 * m + r), srecon_shift_4m]
    exact srecon_local q r (fun i hi => hmatch (r + i) (by omega)) (fun _ _ => rfl)
  unfold sJointBlock4 sBlock4 blockObs0111
  rw [show 4 * m = 4 * m + 0 by omega,
      hcomp d 0 (by decide) (by omega),
      show (4 * m + 0) + 1 = 4 * m + 1 by omega,
      hcomp d 1 (by decide) (by omega),
      show (4 * m + 0) + 2 = 4 * m + 2 by omega,
      hcomp d 2 (by decide) (by omega),
      show (4 * m + 0) + 3 = 4 * m + 3 by omega,
      hcomp d 3 (by decide) (by omega),
      hcomp (d + 1) 0 (by decide) (by omega),
      hcomp (d + 1) 1 (by decide) (by omega),
      hcomp (d + 1) 2 (by decide) (by omega),
      hcomp (d + 1) 3 (by decide) (by omega)]

private def get4 : Block4 → Nat → Bool
  | (b0, _, _, _), 0 => b0
  | (_, b1, _, _), 1 => b1
  | (_, _, b2, _), 2 => b2
  | (_, _, _, b3), _ => b3

private theorem get4_srecon (J a : Nat → Bool) (q r : Nat) (hr : r < 4) :
    get4 (srecon J a q 0, srecon J a q 1, srecon J a q 2, srecon J a q 3) r = srecon J a q r := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- **Analytic Zero Forward Splits for All Depths on `0111^∞` (`∀ d ∈ ℕ`).** -/
theorem no_forward_split_0111_all_d (d x : Nat) (hx : x < 2 ^ K_0111 d) :
    blockObs0111 d (fun i => x.testBit i) ≠
      blockObs0111 d (fun i => (Nat.lor x (Nat.shiftLeft 1 (K_0111 d))).testBit i) := by
  intro heq
  let f₁ : Nat → Bool := fun i => x.testBit i
  let f₂ : Nat → Bool := fun i => (Nat.lor x (Nat.shiftLeft 1 (K_0111 d))).testBit i
  have hcomp := congrArg (fun p => get4 p.2 (psi0111 d)) heq
  unfold blockObs0111 at hcomp
  rw [get4_srecon J0111 (stream0111 f₁) (d + 1) (psi0111 d) (psi0111_lt_4 d),
      get4_srecon J0111 (stream0111 f₂) (d + 1) (psi0111 d) (psi0111_lt_4 d)] at hcomp
  have haff := srecon_aff J0111 (stream0111 f₁) (stream0111 f₂) (d + 1) (by omega) (psi0111 d) (fun i hi => by
    have hlt : psi0111 d + i < 4 * K_0111 d := by have := psi0111_add_d d; omega
    unfold stream0111
    by_cases hm : (psi0111 d + i) % 4 = 0
    · simp only [hm, ↓reduceIte]
      have hq : (psi0111 d + i) / 4 < K_0111 d := by omega
      dsimp [f₁, f₂]
      change x.testBit _ = (x ||| (1 <<< K_0111 d)).testBit _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [show ¬ K_0111 d ≤ (psi0111 d + i) / 4 by omega]
    · simp [hm])
  rw [hcomp, Bool.xor_self, show (d + 1) - 1 = d by omega, psi0111_add_d d] at haff
  unfold stream0111 at haff
  simp only [show (4 * K_0111 d) % 4 = 0 by omega, ↓reduceIte,
             show (4 * K_0111 d) / 4 = K_0111 d by omega] at haff
  have hb1 : f₁ (K_0111 d) = false := Nat.testBit_lt_two_pow hx
  have hb2 : f₂ (K_0111 d) = true := by
    dsimp [f₂]
    change (x ||| (1 <<< K_0111 d)).testBit (K_0111 d) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have h10 : (1 : Nat).testBit 0 = true := by decide
    simp [h10]
  rw [hb1, hb2] at haff
  cases haff


end Ruliology.CellularAutomata.Rule30XorBoundaryLeftHalf
