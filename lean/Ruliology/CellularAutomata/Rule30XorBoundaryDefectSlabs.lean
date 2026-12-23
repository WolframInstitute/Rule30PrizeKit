module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
public import Ruliology.CellularAutomata.Rule30BlackPhaseEscape
public import Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions
public import Ruliology.CellularAutomata.Rule30PeriodThreeBlockObservables
public import Ruliology.CellularAutomata.Rule30XorBoundaryLeftHalf

/-!
# Multi-Bit XOR-Boundary Zero-Split Laws, Oldest-Bit Light-Cone Erasure, and Multi-Column Defect-Slab Confinement

1. Universal Unitriangular Multi-Bit Black-Phase Zero-Forward-Split Laws (`∀ P, ∀ d ∈ ℕ`):
   - `universal_unitriangular_no_forward_split`, `universal_black_phase_no_forward_split`: for any external
     XOR boundary input `J`, any driver `w`, any window period `P`, and any depth `d ∈ ℕ`, holding
     the causal-past boundary slice `[P * m, P * m + d)` fixed makes the `P`-tick column-`(d + 1)`
     observation `(c_{d+1}(P * m + i))_{i < P}` an exact unitriangular affine bijection over `𝔽₂`
     in the newly entering boundary bits `[P * m + d, P * (m + 1) + d)`.
   - `no_forward_split_0011_all_d`, `no_forward_split_0011_coupled_all_d`,
     `no_forward_split_0001_all_d`, `no_forward_split_0001_coupled_all_d`: exact instantiations to
     Period-4 `0011^∞` (both 2 free bits/period black-phase and 1 free bit/period coupled) and
     Period-4 `0001^∞` (both 3 free bits/period black-phase and 1 free bit/period coupled) for all `d ∈ ℕ`.

2. Period-4 `0011^∞` Column Non-Constancy vs. Black-Phase Wall & Sharp `d ≥ 6` Ether Collision:
   - `skeleton_0011_no_eventually_const_col` (`∀ k ≥ 1`) and
     `silent_defect_0011_clears_infinitely_often` (`∀ r ≥ 1`) on coupled `colPattern w0011`.
   - `black_phase_0011_no_eventually_const_le_3` (`1 ≤ k ≤ 3`) vs.
     `black_phase_0011_alternating_wall_ge_4` (`∀ k ≥ 4`, `c_k ≡ decide (k % 2 = 0)` on `(1, 1, 0, 1)^∞`),
     proving sharpness of the eastern phase-1 `false` coupling.
   - `pure_future_0011_coupled_injective_iff` (`d ≤ 5`) and `ether_wall_0011_collision_ge_6` (`∀ d ≥ 6`), characterizing the exact `d = 6` onset of
     period-8 western ether-wall collisions in the `0011^∞` block pair graph.

3. Oldest-Bit Light-Cone Erasure Across `(0 1^{P-1})^∞` (`P = 3`, `P = 4`, `∀ P ≥ 5`):
   - `pure_future_01111_injective_iff` (`d ≤ 3`), `lower_bit_cancels_01Pm1_all_P_ge_5_ge_4` (`∀ P ≥ 5, ∀ d ≥ 4`),
     `lower_bit_cancels_01111_ge_4`, and
     `lower_bit_cancels_0001_coupled_ge_4` (`∀ d ≥ 4`).
   - `lower_bit_cancels_011_ge_27` and `pure_future_011_collision_ge_27` (`∀ d ≥ 27` universal
     tail-independent erasure of `u_0` on `011^∞`), and `lower_bit_cancels_011_iff` (`27 ≤ d`).
   - `oldest_bit_survives_0111_all_d` (`∀ d ∈ ℕ`), proving via a spatial-period-7 ether-tail
     perturbation that `b_min(d) = 0` persists at every depth `d ∈ ℕ` on Period-4 `0111^∞`.

4. Multi-Column Defect-Slab Confinement, Extinction Persistence & Depth-1 Gap Bounds (`∀ J, ∀ r ≥ 1`):
   - `slabZero`, `IsSlabFront`, `slab_extinction_step`, `slab_extinction_persists`: once an
     `r`-column defect slab `[1..r]` clears at tick `t` under eastern agreement at `r + 1`, it
     remains identically zero for all future ticks `t + u`.
   - `slab_front_exists_unique`, `slab_front_step_or_depth_one`,
     `slab_zero_of_depth_one_clear_window`, `slab_permanent_extinction_of_depth_one_gap`,
     `slab_depth_one_gap_bound`, `slab_periodic_free_window_extinction`,
     `slab_two_sided_uniqueness`, `slab_periodic_two_sided_uniqueness`, and
     `slab_extinction_requires_boundary_defect_pair`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30XorBoundaryDefectSlabs

open Rule30Jen (cell rule EventuallyPeriodic)
open Rule30Prize (center)
open Rule30ZeroBoundary (FinSupp)
open Rule30StripCertificates (allBelow allBelow_spec)
open Rule30LeftAntiPeriod (interleave)
open Rule30BlackPhaseEscape (evenWord oddWord)
open Rule30Ether (wordAt w0001 w0011 w0111)
open Rule30EtherThree (fits3 wordAt3 w011 colPattern3 fits3_011)
open Rule30PeriodFourSkeleton (effWord wordAt_effWord fits colPattern fits_0001 fits_0011
  wordAt_0001 wordAt_0011 wordAt_0111)
open Rule30PeriodThreeDecoderCollisions (pk pk_bit)
open Rule30XorBoundaryLeftHalf (sstep srow srow_wall srow_zero_of_pos srow_succ_one
  srow_succ_ge_two srow_congr srecon shistory_eq_srecon slam srealization srecon_local srecon_aff
  xorSilentDefect xor_agree_deeper_of_adjacent_agree xor_agree_all_ge_of_adjacent_agree
  xor_silent_defect_black_shield shallowest_defect_reaches_depth_one
  srow_pinned_true_descends_ge_7 J011 stream011 stream011_fits3 J0111 stream0111
  Block4 sBlock4 sJointBlock4)

/-- Boolean `xor` vanishes if and only if its arguments are equal. -/
theorem xor_eq_false_iff_eq (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-! ### Section 1: Universal Unitriangular Multi-Bit Black-Phase Zero-Forward-Split Laws -/

/-- Length-`P` joint `(c_d, c_{d+1})` block observation window at block `m` on `srecon J a`. -/
def sWindow (J a : Nat → Bool) (P d m : Nat) : List (Bool × Bool) :=
  (List.range P).map fun i => (srecon J a d (P * m + i), srecon J a (d + 1) (P * m + i))

/-- Pointwise extraction from `sWindow` equality. -/
theorem sWindow_eq_at {J a₁ a₂ : Nat → Bool} {P d m : Nat}
    (hwin : sWindow J a₁ P d m = sWindow J a₂ P d m) {i : Nat} (hi : i < P) :
    srecon J a₁ d (P * m + i) = srecon J a₂ d (P * m + i) ∧
    srecon J a₁ (d + 1) (P * m + i) = srecon J a₂ (d + 1) (P * m + i) := by
  have hget := congrArg (fun l => l[i]?) hwin
  simp only [sWindow, List.getElem?_map, List.getElem?_range hi, Option.map_some,
             Option.some.injEq, Prod.mk.injEq] at hget
  exact hget

/-- Holding the `d`-tick causal-past state `[P * m, P * m + d)` fixed, agreement of column `d + 1`
across `[P * m, P * (m + 1))` uniquely determines all `P` newly entering top light-cone bits
`[P * m + d, P * (m + 1) + d)`. -/
theorem universal_unitriangular_no_forward_split (J a₁ a₂ : Nat → Bool) (P d m : Nat)
    (hpast : ∀ s : Nat, P * m ≤ s → s < P * m + d → a₁ s = a₂ s)
    (hcol : ∀ i : Nat, i < P →
      srecon J a₁ (d + 1) (P * m + i) = srecon J a₂ (d + 1) (P * m + i)) :
    ∀ s : Nat, P * m ≤ s → s < P * (m + 1) + d → a₁ s = a₂ s := by
  have hstep : ∀ k : Nat, k ≤ P →
      ∀ s : Nat, P * m ≤ s → s < P * m + d + k → a₁ s = a₂ s := by
    intro k
    induction k with
    | zero =>
      intro _ s hlo hhi
      exact hpast s hlo (by omega)
    | succ k ih =>
      intro hk s hlo hhi
      by_cases hlt : s < P * m + d + k
      · exact ih (by omega) s hlo hlt
      · have hs : s = P * m + d + k := by omega
        subst hs
        have haff := srecon_aff J a₁ a₂ (d + 1) (by omega) (P * m + k) (fun j hj =>
          ih (by omega) (P * m + k + j) (by omega) (by omega))
        rw [hcol k (by omega), Bool.xor_self,
            show (P * m + k) + ((d + 1) - 1) = P * m + d + k by omega] at haff
        exact (xor_eq_false_iff_eq _ _).1 haff.symm
  intro s hlo hhi
  exact hstep P (Nat.le_refl P) s hlo (by rw [Nat.mul_add, Nat.mul_one] at hhi; omega)

/-- Black-phase boundary constraint `w(t) = true → a(t) = !w(t + 1)`. -/
def BlackPhaseSkeleton (w a : Nat → Bool) : Prop :=
  ∀ t : Nat, w t = true → a t = !w (t + 1)

/-- For any driver `w` and window length `P ≥ 2`, two black-phase-compatible boundary histories that agree on
their white-tick (`w(s) = false`) free degrees of freedom across `[P * m, P * m + d)` and emit the
same joint block `sWindow` at block `m` agree on every tick (and every newly entering free
degree of freedom) across `[P * m, P * (m + 1) + d)`. -/
theorem universal_black_phase_no_forward_split (w a₁ a₂ : Nat → Bool) (P d m : Nat) (_hP : 2 ≤ P)
    (hw₁ : BlackPhaseSkeleton w a₁) (hw₂ : BlackPhaseSkeleton w a₂)
    (hfree : ∀ s : Nat, P * m ≤ s → s < P * m + d → w s = false → a₁ s = a₂ s)
    (hwin : sWindow (fun t => w t && w (t + 1)) a₁ P d m =
            sWindow (fun t => w t && w (t + 1)) a₂ P d m) :
    ∀ s : Nat, P * m ≤ s → s < P * (m + 1) + d → a₁ s = a₂ s := by
  refine universal_unitriangular_no_forward_split (fun t => w t && w (t + 1)) a₁ a₂ P d m
    (fun s hlo hhi => ?_) (fun i hi => (sWindow_eq_at hwin hi).2)
  cases hws : w s
  · exact hfree s hlo hhi hws
  · rw [hw₁ s hws, hw₂ s hws]

/-- Period-4 `0011^∞` XOR boundary input `J_{0011}(t) = [t % 4 = 2]`. -/
def J0011 (t : Nat) : Bool := decide (t % 4 = 2)

theorem J0011_eq_effWord (t : Nat) : J0011 t = wordAt (effWord w0011) t := by
  unfold J0011
  rw [wordAt_effWord, wordAt_0011, wordAt_0011]
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
  · rw [h, show (t + 1) % 4 = 1 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 2 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 3 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 0 by omega]; rfl

/-- Period-4 `0001^∞` XOR boundary input `J_{0001}(t) = false`. -/
def J0001 (_t : Nat) : Bool := false

theorem J0001_eq_effWord (t : Nat) : J0001 t = wordAt (effWord w0001) t := by
  unfold J0001
  rw [wordAt_effWord, wordAt_0001, wordAt_0001]
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
  · rw [h, show (t + 1) % 4 = 1 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 2 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 3 by omega]; rfl
  · rw [h, show (t + 1) % 4 = 0 by omega]; rfl

/-- Black-Phase 2-free-bit-per-period `0011^∞` boundary stream `(u_m, v_m, false, true)`. -/
def stream0011_2bit (u v : Nat → Bool) (t : Nat) : Bool :=
  if t % 4 = 0 then u (t / 4)
  else if t % 4 = 1 then v (t / 4)
  else if t % 4 = 2 then false
  else true

/-- Sharp enumeration of white-phase free ticks `4 * (n / 2) + (n % 2)` on 2-free-bit `0011^∞`. -/
def tau0011 (n : Nat) : Nat := 4 * (n / 2) + (n % 2)

/-- Sharp number of `0011^∞` free bits inside the 1-block joint block cone `[0, d + 3]`. -/
def M_0011_2bit (d : Nat) : Nat :=
  2 * ((d + 3) / 4) + (if (d + 3) % 4 = 0 then 1 else 2)

theorem tau0011_le_iff (n d : Nat) : tau0011 n ≤ d + 3 ↔ n < M_0011_2bit d := by
  unfold tau0011 M_0011_2bit
  split <;> omega

theorem stream0011_fits (u : Nat → Bool) (t : Nat) :
    fits (colPattern w0011) (t % 4) (stream0111 u t) = true := by
  rw [fits_0011 w0011 (Or.inl rfl)]
  unfold stream0111
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;> simp [h]

/-- Black-Phase 3-free-bit-per-period `0001^∞` boundary stream `(u_m, v_m, w_m, true)`. -/
def stream0001_3bit (u v w : Nat → Bool) (t : Nat) : Bool :=
  if t % 4 = 0 then u (t / 4)
  else if t % 4 = 1 then v (t / 4)
  else if t % 4 = 2 then w (t / 4)
  else true

/-- Sharp enumeration of white-phase free ticks `4 * (n / 3) + (n % 3)` on 3-free-bit `0001^∞`. -/
def tau0001 (n : Nat) : Nat := 4 * (n / 3) + (n % 3)

/-- Interleaved 3-bit-per-block free stream `(u_m, v_m, w_m)` on `0001^∞`. -/
def freeBit0001 (u v w : Nat → Bool) (n : Nat) : Bool :=
  if n % 3 = 0 then u (n / 3) else if n % 3 = 1 then v (n / 3) else w (n / 3)

/-- Sharp number of `0001^∞` free bits inside the 1-block joint block cone `[0, d + 3]`. -/
def M_0001_3bit (d : Nat) : Nat :=
  3 * ((d + 3) / 4) + (if (d + 3) % 4 = 0 then 1 else if (d + 3) % 4 = 1 then 2 else 3)

theorem tau0001_le_iff (n d : Nat) : tau0001 n ≤ d + 3 ↔ n < M_0001_3bit d := by
  unfold tau0001 M_0001_3bit
  split
  · omega
  · split <;> omega

/-- Coupled 1-free-bit-per-period `0001^∞` boundary stream `(false, u_m, false, true)`. -/
def stream0001 (u : Nat → Bool) (t : Nat) : Bool :=
  if t % 4 = 1 then u (t / 4) else if t % 4 = 3 then true else false

theorem stream0001_fits (u : Nat → Bool) (t : Nat) :
    fits (colPattern w0001) (t % 4) (stream0001 u t) = true := by
  rw [fits_0001]
  unfold stream0001
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;> simp [h]

private theorem sJointBlock4_col_next_eq {J L₁ L₂ : Nat → Bool} {d m : Nat}
    (hobs : sJointBlock4 J L₁ d m = sJointBlock4 J L₂ d m)
    {a₁ a₂ : Nat → Bool}
    (ha₁ : ∀ t, srow J L₁ t 1 = a₁ t) (ha₂ : ∀ t, srow J L₂ t 1 = a₂ t) :
    ∀ i : Nat, i < 4 →
      srecon J a₁ (d + 1) (4 * m + i) = srecon J a₂ (d + 1) (4 * m + i) := by
  unfold sJointBlock4 sBlock4 at hobs
  injection hobs with _ h2
  injection h2 with b0 b13
  injection b13 with b1 b23
  injection b23 with b2 b3
  have f1 : (fun s => srow J L₁ s 1) = a₁ := funext ha₁
  have f2 : (fun s => srow J L₂ s 1) = a₂ := funext ha₂
  intro i hi
  rw [← f1, ← f2, ← shistory_eq_srecon J L₁ (d + 1) (4 * m + i),
      ← shistory_eq_srecon J L₂ (d + 1) (4 * m + i)]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simpa using b0
  · exact b1
  · exact b2
  · exact b3

/-- Given the `M_0011_2bit d - 2` sharp state free bits at block `m`, the joint block
`sJointBlock4` uniquely determines both newly entering free bits (`4`-ary zero-split shift). -/
theorem no_forward_split_0011_all_d (d m : Nat) (u₁ v₁ u₂ v₂ : Nat → Bool)
    (hst : ∀ n : Nat, n < M_0011_2bit d - 2 →
      interleave u₁ v₁ (2 * m + n) = interleave u₂ v₂ (2 * m + n))
    (hobs : sJointBlock4 J0011 (slam J0011 (stream0011_2bit u₁ v₁)) d m =
            sJointBlock4 J0011 (slam J0011 (stream0011_2bit u₂ v₂)) d m) :
    ∀ n : Nat, n < M_0011_2bit d →
      interleave u₁ v₁ (2 * m + n) = interleave u₂ v₂ (2 * m + n) := by
  let a₁ := stream0011_2bit u₁ v₁
  let a₂ := stream0011_2bit u₂ v₂
  have hpast : ∀ s : Nat, 4 * m ≤ s → s < 4 * m + d → a₁ s = a₂ s := by
    intro s hlo hhi
    unfold a₁ a₂ stream0011_2bit
    rcases (by omega : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3) with h | h | h | h
    · let n := 2 * (s / 4 - m)
      have htau : tau0011 (n + 2) ≤ d + 3 := by unfold tau0011; dsimp [n]; omega
      have hnlt : n < M_0011_2bit d - 2 := by
        have := (tau0011_le_iff (n + 2) d).1 htau; omega
      have heq := hst n hnlt
      unfold interleave at heq
      simp only [show (2 * m + n) % 2 = 0 by dsimp [n]; omega, ↓reduceIte,
                 show (2 * m + n) / 2 = s / 4 by dsimp [n]; omega] at heq
      simp [h, heq]
    · let n := 2 * (s / 4 - m) + 1
      have htau : tau0011 (n + 2) ≤ d + 3 := by unfold tau0011; dsimp [n]; omega
      have hnlt : n < M_0011_2bit d - 2 := by
        have := (tau0011_le_iff (n + 2) d).1 htau; omega
      have heq := hst n hnlt
      unfold interleave at heq
      simp only [show (2 * m + n) % 2 = 1 by dsimp [n]; omega, show (1 : Nat) ≠ 0 by decide,
                 ↓reduceIte, show (2 * m + n) / 2 = s / 4 by dsimp [n]; omega] at heq
      simp [h, heq]
    · simp [h]
    · simp [h]
  have hall := universal_unitriangular_no_forward_split J0011 a₁ a₂ 4 d m hpast
    (sJointBlock4_col_next_eq hobs (srealization J0011 a₁).1 (srealization J0011 a₂).1)
  intro n hn
  have htau : tau0011 n ≤ d + 3 := (tau0011_le_iff n d).2 hn
  let s := 4 * m + tau0011 n
  have hs := hall s (by dsimp [s]; omega) (by dsimp [s]; unfold tau0011 at htau ⊢; omega)
  unfold a₁ a₂ stream0011_2bit at hs
  unfold interleave
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
  · have hs0 : s % 4 = 0 := by dsimp [s]; unfold tau0011; omega
    have hsd : s / 4 = (2 * m + n) / 2 := by dsimp [s]; unfold tau0011; omega
    simp only [hs0, ↓reduceIte, hsd] at hs
    simp [show (2 * m + n) % 2 = 0 by omega, hs]
  · have hs1 : s % 4 = 1 := by dsimp [s]; unfold tau0011; omega
    have hsd : s / 4 = (2 * m + n) / 2 := by dsimp [s]; unfold tau0011; omega
    simp only [hs1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hsd] at hs
    simp [show (2 * m + n) % 2 = 1 by omega, hs]

/-- On coupled `0011^∞`, agreement on the free-bit prefix up to block `m` and on `(c_d, c_{d+1})` at block `m` forces `u (m + K) = v (m + K)` at every depth `d`. -/
theorem no_forward_split_0011_coupled_all_d (d m : Nat) (u₁ u₂ : Nat → Bool)
    (hst : ∀ j : Nat, j < (d + 3) / 4 → u₁ (m + j) = u₂ (m + j))
    (hobs : sJointBlock4 J0011 (slam J0011 (stream0111 u₁)) d m =
            sJointBlock4 J0011 (slam J0011 (stream0111 u₂)) d m) :
    u₁ (m + (d + 3) / 4) = u₂ (m + (d + 3) / 4) := by
  let a₁ := stream0111 u₁
  let a₂ := stream0111 u₂
  have hpast : ∀ s : Nat, 4 * m ≤ s → s < 4 * m + d → a₁ s = a₂ s := by
    intro s hlo hhi
    unfold a₁ a₂ stream0111
    by_cases h0 : s % 4 = 0
    · have hj : s / 4 - m < (d + 3) / 4 := by omega
      have heq := hst (s / 4 - m) hj
      rw [show m + (s / 4 - m) = s / 4 by omega] at heq
      simp [h0, heq]
    · simp [h0]
  have hall := universal_unitriangular_no_forward_split J0011 a₁ a₂ 4 d m hpast
    (sJointBlock4_col_next_eq hobs (srealization J0011 a₁).1 (srealization J0011 a₂).1)
  let s := 4 * (m + (d + 3) / 4)
  have hs := hall s (by dsimp [s]; omega) (by dsimp [s]; omega)
  unfold a₁ a₂ stream0111 at hs
  simpa [show s % 4 = 0 by dsimp [s]; omega, show s / 4 = m + (d + 3) / 4 by dsimp [s]; omega] using hs

/-- Given the `M_0001_3bit d - 3` sharp state free bits at block `m`, the joint block
`sJointBlock4` uniquely determines all 3 newly entering free bits (`8`-ary zero-split shift). -/
theorem no_forward_split_0001_all_d (d m : Nat) (u₁ v₁ w₁ u₂ v₂ w₂ : Nat → Bool)
    (hst : ∀ n : Nat, n < M_0001_3bit d - 3 →
      freeBit0001 u₁ v₁ w₁ (3 * m + n) = freeBit0001 u₂ v₂ w₂ (3 * m + n))
    (hobs : sJointBlock4 J0001 (slam J0001 (stream0001_3bit u₁ v₁ w₁)) d m =
            sJointBlock4 J0001 (slam J0001 (stream0001_3bit u₂ v₂ w₂)) d m) :
    ∀ n : Nat, n < M_0001_3bit d →
      freeBit0001 u₁ v₁ w₁ (3 * m + n) = freeBit0001 u₂ v₂ w₂ (3 * m + n) := by
  let a₁ := stream0001_3bit u₁ v₁ w₁
  let a₂ := stream0001_3bit u₂ v₂ w₂
  have hpast : ∀ s : Nat, 4 * m ≤ s → s < 4 * m + d → a₁ s = a₂ s := by
    intro s hlo hhi
    unfold a₁ a₂ stream0001_3bit
    rcases (by omega : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3) with h | h | h | h
    · let n := 3 * (s / 4 - m)
      have htau : tau0001 (n + 3) ≤ d + 3 := by unfold tau0001; dsimp [n]; omega
      have hnlt : n < M_0001_3bit d - 3 := by
        have := (tau0001_le_iff (n + 3) d).1 htau; omega
      have heq := hst n hnlt
      unfold freeBit0001 at heq
      simp only [show (3 * m + n) % 3 = 0 by dsimp [n]; omega, ↓reduceIte,
                 show (3 * m + n) / 3 = s / 4 by dsimp [n]; omega] at heq
      simp [h, heq]
    · let n := 3 * (s / 4 - m) + 1
      have htau : tau0001 (n + 3) ≤ d + 3 := by unfold tau0001; dsimp [n]; omega
      have hnlt : n < M_0001_3bit d - 3 := by
        have := (tau0001_le_iff (n + 3) d).1 htau; omega
      have heq := hst n hnlt
      unfold freeBit0001 at heq
      simp only [show (3 * m + n) % 3 = 1 by dsimp [n]; omega, show (1 : Nat) ≠ 0 by decide,
                 ↓reduceIte, show (3 * m + n) / 3 = s / 4 by dsimp [n]; omega] at heq
      simp [h, heq]
    · let n := 3 * (s / 4 - m) + 2
      have htau : tau0001 (n + 3) ≤ d + 3 := by unfold tau0001; dsimp [n]; omega
      have hnlt : n < M_0001_3bit d - 3 := by
        have := (tau0001_le_iff (n + 3) d).1 htau; omega
      have heq := hst n hnlt
      unfold freeBit0001 at heq
      simp only [show (3 * m + n) % 3 = 2 by dsimp [n]; omega, show (2 : Nat) ≠ 0 by decide,
                 show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
                 show (3 * m + n) / 3 = s / 4 by dsimp [n]; omega] at heq
      simp [h, heq]
    · simp [h]
  have hall := universal_unitriangular_no_forward_split J0001 a₁ a₂ 4 d m hpast
    (sJointBlock4_col_next_eq hobs (srealization J0001 a₁).1 (srealization J0001 a₂).1)
  intro n hn
  have htau : tau0001 n ≤ d + 3 := (tau0001_le_iff n d).2 hn
  let s := 4 * m + tau0001 n
  have hs := hall s (by dsimp [s]; omega) (by dsimp [s]; unfold tau0001 at htau ⊢; omega)
  unfold a₁ a₂ stream0001_3bit at hs
  unfold freeBit0001
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · have hs0 : s % 4 = 0 := by dsimp [s]; unfold tau0001; omega
    have hsd : s / 4 = (3 * m + n) / 3 := by dsimp [s]; unfold tau0001; omega
    simp only [hs0, ↓reduceIte, hsd] at hs
    simp [show (3 * m + n) % 3 = 0 by omega, hs]
  · have hs1 : s % 4 = 1 := by dsimp [s]; unfold tau0001; omega
    have hsd : s / 4 = (3 * m + n) / 3 := by dsimp [s]; unfold tau0001; omega
    simp only [hs1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hsd] at hs
    simp [show (3 * m + n) % 3 = 1 by omega, hs]
  · have hs2 : s % 4 = 2 := by dsimp [s]; unfold tau0001; omega
    have hsd : s / 4 = (3 * m + n) / 3 := by dsimp [s]; unfold tau0001; omega
    simp only [hs2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, hsd] at hs
    simp [show (3 * m + n) % 3 = 2 by omega, hs]

/-- On coupled `0001^∞`, agreement on the free-bit prefix up to block `m` and on `(c_d, c_{d+1})` at block `m` forces `u (m + K) = v (m + K)` for every `d ≥ 1`. -/
theorem no_forward_split_0001_coupled_all_d (d m : Nat) (hd : 1 ≤ d) (u₁ u₂ : Nat → Bool)
    (hst : ∀ j : Nat, j < (d + 2) / 4 → u₁ (m + j) = u₂ (m + j))
    (hobs : sJointBlock4 J0001 (slam J0001 (stream0001 u₁)) d m =
            sJointBlock4 J0001 (slam J0001 (stream0001 u₂)) d m) :
    u₁ (m + (d + 2) / 4) = u₂ (m + (d + 2) / 4) := by
  let a₁ := stream0001 u₁
  let a₂ := stream0001 u₂
  have hpast : ∀ s : Nat, 4 * m ≤ s → s < 4 * m + d → a₁ s = a₂ s := by
    intro s hlo hhi
    unfold a₁ a₂ stream0001
    by_cases h1 : s % 4 = 1
    · have hj : s / 4 - m < (d + 2) / 4 := by omega
      have heq := hst (s / 4 - m) hj
      rw [show m + (s / 4 - m) = s / 4 by omega] at heq
      simp [h1, heq]
    · simp [h1]
  have hall := universal_unitriangular_no_forward_split J0001 a₁ a₂ 4 d m hpast
    (sJointBlock4_col_next_eq hobs (srealization J0001 a₁).1 (srealization J0001 a₂).1)
  let s := 4 * (m + (d + 2) / 4) + 1
  have hs := hall s (by dsimp [s]; omega) (by dsimp [s]; omega)
  unfold a₁ a₂ stream0001 at hs
  simpa [show s % 4 = 1 by dsimp [s]; omega, show s / 4 = m + (d + 2) / 4 by dsimp [s]; omega] using hs


/-! ### Call-by-Value Bitmask Column-Pair Evaluator for Finite Light-Cone Base Steps -/

private noncomputable def cbvNat {α : Type} (v : Nat) (k : Nat → α) : α :=
  Nat.rec (k (nat_lit 0)) (fun p _ => k (Nat.succ p)) v

private theorem cbvNat_eq {α : Type} (v : Nat) (k : Nat → α) : cbvNat v k = k v := by
  cases v <;> rfl

private noncomputable def spairLoop : Nat → Nat → Nat → Nat × Nat
  | 0, prev, cur => (prev, cur)
  | n + 1, prev, cur =>
    cbvNat ((cur >>> 1) ^^^ (cur ||| prev)) (fun nxt => spairLoop n cur nxt)

private noncomputable def spairFast (jMask wt : Nat) : Nat → Nat × Nat
  | 0 => (0, wt)
  | d + 1 =>
    cbvNat jMask (fun jV =>
      cbvNat wt (fun wtV =>
        cbvNat ((wtV >>> 1) ^^^ (wtV ^^^ jV)) (fun c2 => spairLoop d wtV c2)))

private theorem spairLoop_spec (J a : Nat → Bool) :
    ∀ (n k M t prev cur : Nat),
      (∀ i : Nat, i < M → prev.testBit i = srecon J a (k + 1) (t + i)) →
      (∀ i : Nat, i < M → cur.testBit i = srecon J a (k + 2) (t + i)) →
      ∀ i : Nat, i + n < M →
        (spairLoop n prev cur).1.testBit i = srecon J a (k + n + 1) (t + i) ∧
        (spairLoop n prev cur).2.testBit i = srecon J a (k + n + 2) (t + i)
  | 0, k, M, t, prev, cur, hp, hc, i, hi => by
    simpa [spairLoop] using ⟨hp i hi, hc i hi⟩
  | n + 1, k, M, t, prev, cur, hp, hc, i, hi => by
    unfold spairLoop
    rw [cbvNat_eq]
    have hnxt : ∀ j : Nat, j < M - 1 →
        (((cur >>> 1) ^^^ (cur ||| prev))).testBit j = srecon J a (k + 3) (t + j) := by
      intro j hj
      rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or, Nat.add_comm 1 j,
          hc (j + 1) (by omega), hc j (by omega), hp j (by omega)]
      show _ = xor (srecon J a (k + 2) ((t + j) + 1))
                   (srecon J a (k + 2) (t + j) || srecon J a (k + 1) (t + j))
      rw [show (t + j) + 1 = t + (j + 1) by omega]
    have ih := spairLoop_spec J a n (k + 1) (M - 1) t cur ((cur >>> 1) ^^^ (cur ||| prev))
      (fun j hj => hc j (by omega)) hnxt i (by omega)
    simpa [show k + 1 + n + 1 = k + (n + 1) + 1 by omega,
           show k + 1 + n + 2 = k + (n + 1) + 2 by omega] using ih

private theorem spairFast_spec (J a : Nat → Bool) (N d : Nat) (hd : 1 ≤ d) :
    ∀ i : Nat, i + d < N →
      (spairFast (pk J N) (pk a N) d).1.testBit i = srecon J a d i ∧
      (spairFast (pk J N) (pk a N) d).2.testBit i = srecon J a (d + 1) i := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  intro i hi
  simp only [spairFast, cbvNat_eq]
  have hp : ∀ j : Nat, j < N - 1 → (pk a N).testBit j = srecon J a 1 (0 + j) := by
    intro j hj; rw [pk_bit]; simp [srecon, show j < N by omega]
  have hc : ∀ j : Nat, j < N - 1 →
      (((pk a N) >>> 1) ^^^ ((pk a N) ^^^ (pk J N))).testBit j = srecon J a 2 (0 + j) := by
    intro j hj
    rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.add_comm 1 j,
        pk_bit, pk_bit, pk_bit]
    simp [srecon, show j + 1 < N by omega, show j < N by omega]
  have h := spairLoop_spec J a m 0 (N - 1) 0 (pk a N) (((pk a N) >>> 1) ^^^ ((pk a N) ^^^ (pk J N)))
    hp hc i (by omega)
  simpa using h

private theorem srecon_shift (J₁ J₂ a₁ a₂ : Nat → Bool) :
    ∀ k t₁ t₂ : Nat,
      (∀ i : Nat, i < k → a₁ (t₁ + i) = a₂ (t₂ + i)) →
      (∀ i : Nat, i + 1 < k → J₁ (t₁ + i) = J₂ (t₂ + i)) →
      srecon J₁ a₁ k t₁ = srecon J₂ a₂ k t₂
  | 0, _, _, _, _ => rfl
  | 1, _, _, ha, _ => by simpa [srecon] using ha 0 (by decide)
  | 2, _, _, ha, hJ => by
    have h0 := ha 0 (by decide); rw [Nat.add_zero, Nat.add_zero] at h0
    have h1 := ha 1 (by decide)
    have j0 := hJ 0 (by decide); rw [Nat.add_zero, Nat.add_zero] at j0
    simp only [srecon, h1, h0, j0]
  | d + 3, t₁, t₂, ha, hJ => by
    unfold srecon
    rw [srecon_shift J₁ J₂ a₁ a₂ (d + 2) (t₁ + 1) (t₂ + 1)
          (fun i hi => by
            have := ha (i + 1) (by omega)
            rwa [show t₁ + (i + 1) = (t₁ + 1) + i by omega,
                 show t₂ + (i + 1) = (t₂ + 1) + i by omega] at this)
          (fun i hi => by
            have := hJ (i + 1) (by omega)
            rwa [show t₁ + (i + 1) = (t₁ + 1) + i by omega,
                 show t₂ + (i + 1) = (t₂ + 1) + i by omega] at this),
        srecon_shift J₁ J₂ a₁ a₂ (d + 2) t₁ t₂
          (fun i hi => ha i (by omega)) (fun i hi => hJ i (by omega)),
        srecon_shift J₁ J₂ a₁ a₂ (d + 1) t₁ t₂
          (fun i hi => ha i (by omega)) (fun i hi => hJ i (by omega))]


/-! ### Section 2: Period-4 `0011^∞` Column Non-Constancy vs. Black-Phase Wall & Sharp `d ≥ 6` Ether Collision -/

private def valid0011 (ph mask : Nat) : Bool :=
  if ph = 1 then !mask.testBit 0
  else if ph = 2 then !mask.testBit 0
  else if ph = 3 then mask.testBit 0
  else true

private def pinStep0011 (k : Nat) (b : Bool) (ph mask : Nat) : Nat :=
  pk (fun i =>
    if i = 0 then
      xor (if k = 2 then b else mask.testBit 1) (xor (mask.testBit 0) (decide (ph = 2)))
    else
      xor (if i + 2 = k then b else mask.testBit (i + 1))
          (mask.testBit i || mask.testBit (i - 1))) (k - 1)

private def survives0011 (k : Nat) (b : Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, ph, mask => valid0011 ph mask && survives0011 k b n ((ph + 1) % 4) (pinStep0011 k b ph mask)

private theorem pinned0011_dies_le_6 :
    ∀ k : Fin 5, ∀ ph : Fin 4, ∀ m : Fin 32,
      survives0011 (k.val + 2) true 10 ph.val (m.val % 2 ^ (k.val + 1)) = false := by
  decide +kernel

private def encRow0011 (L : Nat → Bool) (t w : Nat) : Nat :=
  pk (fun i => srow J0011 L t (i + 1)) w

private theorem encRow0011_step_pinned (L : Nat → Bool) (k t : Nat) (b : Bool)
    (hk2 : 2 ≤ k) (hpin : srow J0011 L t k = b) :
    pinStep0011 k b (t % 4) (encRow0011 L t (k - 1)) = encRow0011 L (t + 1) (k - 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold pinStep0011
  conv => lhs; rw [pk_bit]
  conv => rhs; unfold encRow0011; rw [pk_bit]
  by_cases hi : i < k - 1
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, encRow0011, pk_bit, show 0 < k - 1 by omega, decide_true, Bool.true_and]
      rw [srow_succ_one]
      have hJ : J0011 t = decide (t % 4 = 2) := rfl
      rw [hJ]
      by_cases hk_eq2 : k = 2
      · subst hk_eq2; simp [hpin]
      · simp [hk_eq2, show 1 < k - 1 by omega]
    · simp only [hi0, ↓reduceIte, encRow0011, pk_bit, hi, show i - 1 < k - 1 by omega,
                 decide_true, Bool.true_and, show (i - 1) + 1 = i by omega]
      rw [srow_succ_ge_two J0011 L t (i + 1) (by omega), show (i + 1) - 1 = i by omega]
      by_cases hitop : i + 2 = k
      · rw [show i + 1 + 1 = k by omega]; simp [hpin]
      · simp [hitop, show i + 1 < k - 1 by omega]
  · simp [hi]

private theorem survives0011_of_pinned (L : Nat → Bool) (k : Nat) (b : Bool) (hk2 : 2 ≤ k) :
    ∀ n t : Nat,
      (∀ j : Nat, j < n → srow J0011 L (t + j) k = b ∧
        fits (colPattern w0011) ((t + j) % 4) (srow J0011 L (t + j) 1) = true) →
      survives0011 k b n (t % 4) (encRow0011 L t (k - 1)) = true
  | 0, _, _ => rfl
  | n + 1, t, h => by
    unfold survives0011
    obtain ⟨hp0, hf0⟩ := h 0 (by omega)
    rw [Nat.add_zero] at hp0 hf0
    have hv : valid0011 (t % 4) (encRow0011 L t (k - 1)) = true := by
      unfold valid0011 encRow0011
      rw [pk_bit]
      simp only [show 0 < k - 1 by omega, decide_true, Bool.true_and, Nat.zero_add]
      rw [fits_0011 w0011 (Or.inl rfl)] at hf0
      rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e
      · simp [e]
      · simp only [e, ↓reduceIte, beq_iff_eq] at hf0 ⊢; simp [hf0]
      · simp only [e, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, beq_iff_eq] at hf0 ⊢; simp [hf0]
      · simp only [e, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte,
                   beq_iff_eq] at hf0 ⊢
        exact hf0
    rw [hv, Bool.true_and, encRow0011_step_pinned L k t b hk2 hp0,
        show (t % 4 + 1) % 4 = (t + 1) % 4 by omega]
    exact survives0011_of_pinned L k b hk2 n (t + 1) (fun j hj => by
      rw [show (t + 1) + j = t + (j + 1) by omega]
      exact h (j + 1) (by omega))

private theorem no_const_col_0011_le (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0011) (t % 4) (srow J0011 L t 1) = true) :
    ∀ K k : Nat, 1 ≤ k → k ≤ K →
      ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J0011 L t k = b) := by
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
      · let t₁ := 4 * (max T T₀ + 1) + 2
        have f1 := hT₀ t₁ (by dsimp [t₁]; omega)
        have f2 := hT₀ (t₁ + 1) (by dsimp [t₁]; omega)
        rw [show t₁ % 4 = 2 by dsimp [t₁]; omega, fits_0011 w0011 (Or.inl rfl)] at f1
        rw [show (t₁ + 1) % 4 = 3 by dsimp [t₁]; omega, fits_0011 w0011 (Or.inl rfl)] at f2
        have v1 : srow J0011 L t₁ 1 = false := by simpa using f1
        have v2 : srow J0011 L (t₁ + 1) 1 = true := by simpa using f2
        have e1 := hT t₁ (by dsimp [t₁]; omega)
        have e2 := hT (t₁ + 1) (by dsimp [t₁]; omega)
        rw [v1] at e1; rw [v2, ← e1] at e2; cases e2
      · cases b with
        | false =>
          rcases m with _ | r
          · let t₁ := 4 * (max T T₀ + 1) + 3
            have f3 := hT₀ t₁ (by dsimp [t₁]; omega)
            have f5 := hT₀ (t₁ + 2) (by dsimp [t₁]; omega)
            rw [show t₁ % 4 = 3 by dsimp [t₁]; omega, fits_0011 w0011 (Or.inl rfl)] at f3
            rw [show (t₁ + 2) % 4 = 1 by dsimp [t₁]; omega, fits_0011 w0011 (Or.inl rfl)] at f5
            have v3 : srow J0011 L t₁ 1 = true := by simpa using f3
            have v5 : srow J0011 L (t₁ + 2) 1 = false := by simpa using f5
            have c2_3 := hT t₁ (by dsimp [t₁]; omega)
            have c2_4 := hT (t₁ + 1) (by dsimp [t₁]; omega)
            rw [Rule30XorBoundaryLeftHalf.srow_inv_two J0011 L t₁, v3,
                show J0011 t₁ = false by unfold J0011; simp [show t₁ % 4 = 3 by dsimp [t₁]; omega]] at c2_3
            rw [Rule30XorBoundaryLeftHalf.srow_inv_two J0011 L (t₁ + 1),
                show (t₁ + 1) + 1 = t₁ + 2 by omega, v5,
                show J0011 (t₁ + 1) = false by unfold J0011; simp [show (t₁ + 1) % 4 = 0 by dsimp [t₁]; omega]] at c2_4
            revert c2_3 c2_4
            cases srow J0011 L (t₁ + 1) 1 <;> decide
          · have hmono : ∀ t : Nat, T ≤ t → srow J0011 L t (r + 2) = true →
                ∀ n : Nat, srow J0011 L (t + n) (r + 2) = true := by
              intro t ht h1 n
              induction n with
              | zero => rwa [Nat.add_zero]
              | succ n ihn =>
                rw [show t + (n + 1) = (t + n) + 1 by omega,
                    srow_succ_ge_two J0011 L (t + n) (r + 2) (by omega),
                    hT (t + n) (by omega), ihn, Bool.true_or]
                rfl
            by_cases hex : ∃ t : Nat, T ≤ t ∧ srow J0011 L t (r + 2) = true
            · obtain ⟨T₁, hT₁, ht1⟩ := hex
              exact ih (r + 2) (by omega) (by omega) ⟨T₁, true, fun t ht => by
                have := hmono T₁ hT₁ ht1 (t - T₁)
                rwa [show T₁ + (t - T₁) = t by omega] at this⟩
            · exact ih (r + 2) (by omega) (by omega) ⟨T, false, fun t ht => by
                cases hs : srow J0011 L t (r + 2)
                · rfl
                · exact absurd ⟨t, ht, hs⟩ hex⟩
        | true =>
          by_cases hle6 : m + 2 ≤ 6
          · let t₁ := max T T₀
            have hsurv := survives0011_of_pinned L (m + 2) true (by omega) 10 t₁
              (fun j _ => ⟨hT (t₁ + j) (by dsimp [t₁]; omega), hT₀ (t₁ + j) (by dsimp [t₁]; omega)⟩)
            have hlt : encRow0011 L t₁ (m + 1) < 2 ^ (m + 1) :=
              Rule30PeriodThreeBlockObservables.pk_lt_pow2 _ (m + 1)
            have h32 : encRow0011 L t₁ (m + 1) < 32 := by
              have : 2 ^ (m + 1) ≤ 32 := by
                rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
              omega
            have hdie := pinned0011_dies_le_6 ⟨m, by omega⟩ ⟨t₁ % 4, by omega⟩ ⟨encRow0011 L t₁ (m + 1), h32⟩
            dsimp only at hdie
            rw [Nat.mod_eq_of_lt hlt, show m + 1 = (m + 2) - 1 by omega] at hdie
            rw [hsurv] at hdie; cases hdie
          · have h7 : 7 ≤ m + 2 := by omega
            have hdesc := srow_pinned_true_descends_ge_7 J0011 L (m + 2) T h7 hT
            exact ih m (by omega) (by omega) ⟨T + 9, true, hdesc⟩

/-- If column `1` eventually fits `colPattern w0011`, then no column `k ≥ 1` of `srow J0011 L` is
eventually constant. -/
theorem skeleton_0011_no_eventually_const_col (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0011) (t % 4) (srow J0011 L t 1) = true) :
    ∀ k : Nat, 1 ≤ k →
      ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J0011 L t k = b) :=
  fun k hk => no_const_col_0011_le L hskel k k hk (Nat.le_refl k)

/-- On coupled `0011^∞`, any disagreement at column `r ≥ 1` silent on `(c_{r+1}, c_{r+2})` equals `false` infinitely often. -/
theorem silent_defect_0011_clears_infinitely_often (L₁ L₂ : Nat → Bool) (r : Nat) (hr : 1 ≤ r)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0011) (t % 4) (srow J0011 L₁ t 1) = true)
    (h1 : ∀ t : Nat, srow J0011 L₁ t (r + 1) = srow J0011 L₂ t (r + 1))
    (h2 : ∀ t : Nat, srow J0011 L₁ t (r + 2) = srow J0011 L₂ t (r + 2)) :
    ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ xorSilentDefect J0011 L₁ L₂ r t = false := by
  intro N
  refine Classical.byContradiction fun hno => ?_
  have hall_on : ∀ t : Nat, N ≤ t → xorSilentDefect J0011 L₁ L₂ r t = true := by
    intro t ht
    cases hsd : xorSilentDefect J0011 L₁ L₂ r t
    · exact absurd ⟨t, ht, hsd⟩ hno
    · rfl
  exact skeleton_0011_no_eventually_const_col L₁ hskel (r + 1) (by omega)
    ⟨N, true, fun t ht => xor_silent_defect_black_shield J0011 L₁ L₂ r hr h1 h2 t (hall_on t ht)⟩

private def validPureWard0011 (ph mask : Nat) : Bool :=
  if ph = 2 then !mask.testBit 0
  else if ph = 3 then mask.testBit 0
  else true

private def survivesPureWard0011 (k : Nat) (b : Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, ph, mask =>
      validPureWard0011 ph mask &&
        survivesPureWard0011 k b n ((ph + 1) % 4) (pinStep0011 k b ph mask)

private theorem pureWard0011_dies_le_3 :
    ∀ k : Fin 2, ∀ b : Bool, ∀ ph : Fin 4, ∀ m : Fin 4,
      survivesPureWard0011 (k.val + 2) b 8 ph.val (m.val % 2 ^ (k.val + 1)) = false := by
  decide +kernel

private theorem survivesPureWard0011_of_pinned (L : Nat → Bool) (k : Nat) (b : Bool) (hk2 : 2 ≤ k) :
    ∀ n t : Nat,
      (∀ j : Nat, j < n → srow J0011 L (t + j) k = b ∧
        ((t + j) % 4 = 2 → srow J0011 L (t + j) 1 = false) ∧
        ((t + j) % 4 = 3 → srow J0011 L (t + j) 1 = true)) →
      survivesPureWard0011 k b n (t % 4) (encRow0011 L t (k - 1)) = true
  | 0, _, _ => rfl
  | n + 1, t, h => by
    unfold survivesPureWard0011
    obtain ⟨hp0, hf2, hf3⟩ := h 0 (by omega)
    rw [Nat.add_zero] at hp0 hf2 hf3
    have hv : validPureWard0011 (t % 4) (encRow0011 L t (k - 1)) = true := by
      unfold validPureWard0011 encRow0011
      rw [pk_bit]
      simp only [show 0 < k - 1 by omega, decide_true, Bool.true_and, Nat.zero_add]
      rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e
      · simp [e]
      · simp [e]
      · simp [e, hf2 e]
      · simp [e, hf3 e]
    rw [hv, Bool.true_and, encRow0011_step_pinned L k t b hk2 hp0,
        show (t % 4 + 1) % 4 = (t + 1) % 4 by omega]
    exact survivesPureWard0011_of_pinned L k b hk2 n (t + 1) (fun j hj => by
      rw [show (t + 1) + j = t + (j + 1) by omega]
      exact h (j + 1) (by omega))

private theorem black_phase_0011_no_eventually_const_le_3 (L : Nat → Bool)
    (hward : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      (t % 4 = 2 → srow J0011 L t 1 = false) ∧ (t % 4 = 3 → srow J0011 L t 1 = true)) :
    ∀ k : Nat, 1 ≤ k → k ≤ 3 →
      ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J0011 L t k = b) := by
  intro k hk1 hk3 ⟨T, b, hT⟩
  obtain ⟨T₀, hT₀⟩ := hward
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    let t₁ := 4 * (max T T₀ + 1) + 2
    have v1 := (hT₀ t₁ (by dsimp [t₁]; omega)).1 (by dsimp [t₁]; omega)
    have v2 := (hT₀ (t₁ + 1) (by dsimp [t₁]; omega)).2 (by dsimp [t₁]; omega)
    have e1 := hT t₁ (by dsimp [t₁]; omega)
    have e2 := hT (t₁ + 1) (by dsimp [t₁]; omega)
    rw [v1] at e1; rw [v2, ← e1] at e2; cases e2
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, k = m + 2 := ⟨k - 2, by omega⟩
    have hm : m < 2 := by omega
    let t₁ := max T T₀
    have hsurv := survivesPureWard0011_of_pinned L (m + 2) b (by omega) 8 t₁
      (fun j _ => ⟨hT (t₁ + j) (by dsimp [t₁]; omega), hT₀ (t₁ + j) (by dsimp [t₁]; omega)⟩)
    have hlt : encRow0011 L t₁ (m + 1) < 2 ^ (m + 1) :=
      Rule30PeriodThreeBlockObservables.pk_lt_pow2 _ (m + 1)
    have h4 : encRow0011 L t₁ (m + 1) < 4 := by
      have : 2 ^ (m + 1) ≤ 4 := by rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> decide
      omega
    have hdie := pureWard0011_dies_le_3 ⟨m, hm⟩ b ⟨t₁ % 4, by omega⟩ ⟨encRow0011 L t₁ (m + 1), h4⟩
    dsimp only at hdie
    rw [Nat.mod_eq_of_lt hlt, show m + 1 = (m + 2) - 1 by omega] at hdie
    rw [hsurv] at hdie; cases hdie

private theorem black_phase_0011_alternating_wall_ge_4 :
    ∃ L : Nat → Bool,
      (∀ t : Nat, (t % 4 = 2 → srow J0011 L t 1 = false) ∧ (t % 4 = 3 → srow J0011 L t 1 = true)) ∧
      (∀ k : Nat, 4 ≤ k → ∀ t : Nat, srow J0011 L t k = decide (k % 2 = 0)) := by
  let a := stream0011_2bit (fun _ => true) (fun _ => true)
  let L := slam J0011 a
  have hc1 : ∀ t, srow J0011 L t 1 = decide (t % 4 ≠ 2) := by
    intro t
    rw [(srealization J0011 a).1 t]
    unfold a stream0011_2bit
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;> simp [h]
  have hc2 : ∀ t, srow J0011 L t 2 = decide (t % 4 = 1) := by
    intro t
    rw [Rule30XorBoundaryLeftHalf.srow_inv_two, hc1 (t + 1), hc1 t]
    unfold J0011
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
    · rw [h, show (t + 1) % 4 = 1 by omega]; rfl
    · rw [h, show (t + 1) % 4 = 2 by omega]; rfl
    · rw [h, show (t + 1) % 4 = 3 by omega]; rfl
    · rw [h, show (t + 1) % 4 = 0 by omega]; rfl
  have hc3 : ∀ t, srow J0011 L t 3 = decide (t % 2 = 1) := by
    intro t
    rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L t 2 (by decide),
        hc2 (t + 1), hc2 t, show 2 - 1 = 1 from rfl, hc1 t]
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
    · rw [h, show (t + 1) % 4 = 1 by omega, show t % 2 = 0 by omega]; rfl
    · rw [h, show (t + 1) % 4 = 2 by omega, show t % 2 = 1 by omega]; rfl
    · rw [h, show (t + 1) % 4 = 3 by omega, show t % 2 = 0 by omega]; rfl
    · rw [h, show (t + 1) % 4 = 0 by omega, show t % 2 = 1 by omega]; rfl
  have hc4 : ∀ t, srow J0011 L t 4 = true := by
    intro t
    rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L t 3 (by decide),
        hc3 (t + 1), hc3 t, show 3 - 1 = 2 from rfl, hc2 t]
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
    · rw [h, show (t + 1) % 2 = 1 by omega, show t % 2 = 0 by omega]; rfl
    · rw [h, show (t + 1) % 2 = 0 by omega, show t % 2 = 1 by omega]; rfl
    · rw [h, show (t + 1) % 2 = 1 by omega, show t % 2 = 0 by omega]; rfl
    · rw [h, show (t + 1) % 2 = 0 by omega, show t % 2 = 1 by omega]; rfl
  have hc5 : ∀ t, srow J0011 L t 5 = false := by
    intro t
    rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L t 4 (by decide),
        hc4 (t + 1), hc4 t, Bool.true_or]
    rfl
  have hind : ∀ n : Nat,
      (∀ t, srow J0011 L t (n + 4) = decide ((n + 4) % 2 = 0)) ∧
      (∀ t, srow J0011 L t (n + 5) = decide ((n + 5) % 2 = 0)) := by
    intro n
    induction n with
    | zero => exact ⟨fun t => by simpa using hc4 t, fun t => by simpa using hc5 t⟩
    | succ n ih =>
      refine ⟨ih.2, fun t => ?_⟩
      rw [show (n + 1) + 5 = (n + 5) + 1 by omega,
          Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L t (n + 5) (by omega),
          ih.2 (t + 1), ih.2 t, show (n + 5) - 1 = n + 4 by omega, ih.1 t]
      rcases (by omega : (n + 4) % 2 = 0 ∨ (n + 4) % 2 = 1) with h | h
      · rw [h, show (n + 5) % 2 = 1 by omega, show (n + 5 + 1) % 2 = 0 by omega]; rfl
      · rw [h, show (n + 5) % 2 = 0 by omega, show (n + 5 + 1) % 2 = 1 by omega]; rfl
  refine ⟨L, fun t => ⟨fun h => by rw [hc1 t]; simp [h], fun h => by rw [hc1 t]; simp [h]⟩,
    fun k hk t => ?_⟩
  have := (hind (k - 4)).1 t
  rwa [show (k - 4) + 4 = k by omega] at this

/-- Under the two-free-bit black-phase `0011^∞` boundary constraint (`t % 4 = 2 → c_1(t) = false`
and `t % 4 = 3 → c_1(t) = true`), column `k ≥ 1` of `srow J0011` can be eventually constant if and
only if `4 ≤ k`. -/
theorem black_phase_0011_eventually_const_col_iff {k : Nat} (hk : 1 ≤ k) :
    (∃ L : Nat → Bool,
      (∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
        (t % 4 = 2 → srow J0011 L t 1 = false) ∧ (t % 4 = 3 → srow J0011 L t 1 = true)) ∧
      (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J0011 L t k = b)) ↔ 4 ≤ k := by
  constructor
  · rintro ⟨L, hbp, hconst⟩
    refine Classical.byContradiction fun hlt => ?_
    exact black_phase_0011_no_eventually_const_le_3 L hbp k hk (by omega) hconst
  · intro hk4
    obtain ⟨L, hbp, hwall⟩ := black_phase_0011_alternating_wall_ge_4
    exact ⟨L, ⟨0, fun t _ => hbp t⟩, ⟨0, decide (k % 2 = 0), fun t _ => hwall k hk4 t⟩⟩

private theorem col5_decoder_0011 (L : Nat → Bool)
    (hS : ∀ t : Nat, fits (colPattern w0011) (t % 4) (srow J0011 L t 1) = true) (m : Nat) :
    xor (srow J0011 L (4 * m) 5) (srow J0011 L (4 * m + 1) 5) = srow J0011 L (4 * m) 1 := by
  have hf : ∀ q : Nat,
      srow J0011 L (4 * q + 1) 1 = false ∧
      srow J0011 L (4 * q + 2) 1 = false ∧
      srow J0011 L (4 * q + 3) 1 = true := by
    intro q
    have f1 := hS (4 * q + 1); have f2 := hS (4 * q + 2); have f3 := hS (4 * q + 3)
    rw [show (4 * q + 1) % 4 = 1 by omega, fits_0011 w0011 (Or.inl rfl)] at f1
    rw [show (4 * q + 2) % 4 = 2 by omega, fits_0011 w0011 (Or.inl rfl)] at f2
    rw [show (4 * q + 3) % 4 = 3 by omega, fits_0011 w0011 (Or.inl rfl)] at f3
    exact ⟨by simpa using f1, by simpa using f2, by simpa using f3⟩
  have hc2 : ∀ q : Nat,
      srow J0011 L (4 * q) 2 = srow J0011 L (4 * q) 1 ∧
      srow J0011 L (4 * q + 1) 2 = false ∧
      srow J0011 L (4 * q + 2) 2 = false ∧
      srow J0011 L (4 * q + 3) 2 = !srow J0011 L (4 * (q + 1)) 1 := by
    intro q
    obtain ⟨f1, f2, f3⟩ := hf q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_two, f1,
          show J0011 (4 * q) = false by unfold J0011; simp [show (4 * q) % 4 = 0 by omega]]
      cases srow J0011 L (4 * q) 1 <;> rfl
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_two, show (4 * q + 1) + 1 = 4 * q + 2 by omega, f2, f1,
          show J0011 (4 * q + 1) = false by unfold J0011; simp [show (4 * q + 1) % 4 = 1 by omega]]; rfl
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_two, show (4 * q + 2) + 1 = 4 * q + 3 by omega, f3, f2,
          show J0011 (4 * q + 2) = true by unfold J0011; simp [show (4 * q + 2) % 4 = 2 by omega]]; rfl
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_two, show (4 * q + 3) + 1 = 4 * (q + 1) by omega, f3,
          show J0011 (4 * q + 3) = false by unfold J0011; simp [show (4 * q + 3) % 4 = 3 by omega]]
      cases srow J0011 L (4 * (q + 1)) 1 <;> rfl
  have hc3 : ∀ q : Nat,
      srow J0011 L (4 * q) 3 = srow J0011 L (4 * q) 1 ∧
      srow J0011 L (4 * q + 1) 3 = false ∧
      srow J0011 L (4 * q + 2) 3 = !srow J0011 L (4 * (q + 1)) 1 ∧
      srow J0011 L (4 * q + 3) 3 = !srow J0011 L (4 * (q + 1)) 1 := by
    intro q
    obtain ⟨f1, f2, f3⟩ := hf q
    obtain ⟨c20, c21, c22, c23⟩ := hc2 q
    obtain ⟨c20n, _, _, _⟩ := hc2 (q + 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * q) 2 (by decide), c21, c20]
      cases srow J0011 L (4 * q) 1 <;> rfl
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * q + 1) 2 (by decide),
          show (4 * q + 1) + 1 = 4 * q + 2 by omega, c22, c21, show 2 - 1 = 1 from rfl, f1]; rfl
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * q + 2) 2 (by decide),
          show (4 * q + 2) + 1 = 4 * q + 3 by omega, c23, c22, show 2 - 1 = 1 from rfl, f2]
      cases srow J0011 L (4 * (q + 1)) 1 <;> rfl
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * q + 3) 2 (by decide),
          show (4 * q + 3) + 1 = 4 * (q + 1) by omega, c20n, c23, show 2 - 1 = 1 from rfl, f3]
      cases srow J0011 L (4 * (q + 1)) 1 <;> rfl
  have hc4 : ∀ q : Nat,
      srow J0011 L (4 * q) 4 = srow J0011 L (4 * q) 1 ∧
      srow J0011 L (4 * q + 1) 4 = !srow J0011 L (4 * (q + 1)) 1 ∧
      srow J0011 L (4 * q + 2) 4 = false := by
    intro q
    obtain ⟨c20, c21, c22, _⟩ := hc2 q
    obtain ⟨c30, c31, c32, c33⟩ := hc3 q
    refine ⟨?_, ?_, ?_⟩
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * q) 3 (by decide),
          c31, c30, show 3 - 1 = 2 from rfl, c20]
      cases srow J0011 L (4 * q) 1 <;> rfl
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * q + 1) 3 (by decide),
          show (4 * q + 1) + 1 = 4 * q + 2 by omega, c32, c31, show 3 - 1 = 2 from rfl, c21]
      cases srow J0011 L (4 * (q + 1)) 1 <;> rfl
    · rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * q + 2) 3 (by decide),
          show (4 * q + 2) + 1 = 4 * q + 3 by omega, c33, c32, show 3 - 1 = 2 from rfl, c22]
      cases srow J0011 L (4 * (q + 1)) 1 <;> rfl
  obtain ⟨c30, c31, _, _⟩ := hc3 m
  obtain ⟨c40, c41, c42⟩ := hc4 m
  have hc50 : srow J0011 L (4 * m) 5 =
      xor (srow J0011 L (4 * m) 1) (!srow J0011 L (4 * (m + 1)) 1) := by
    rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * m) 4 (by decide),
        c41, c40, show 4 - 1 = 3 from rfl, c30]
    cases srow J0011 L (4 * m) 1 <;> cases srow J0011 L (4 * (m + 1)) 1 <;> rfl
  have hc51 : srow J0011 L (4 * m + 1) 5 = !srow J0011 L (4 * (m + 1)) 1 := by
    rw [Rule30XorBoundaryLeftHalf.srow_inv_ge_two J0011 L (4 * m + 1) 4 (by decide),
        show (4 * m + 1) + 1 = 4 * m + 2 by omega, c42, c41, show 4 - 1 = 3 from rfl, c31]
    cases srow J0011 L (4 * (m + 1)) 1 <;> rfl
  rw [hc50, hc51]
  cases srow J0011 L (4 * m) 1 <;> cases srow J0011 L (4 * (m + 1)) 1 <;> rfl

private theorem pure_future_0011_coupled_injective_le_5 (L₁ L₂ : Nat → Bool) (d : Nat) (hd : d ≤ 5)
    (hS₁ : ∀ t : Nat, fits (colPattern w0011) (t % 4) (srow J0011 L₁ t 1) = true)
    (hS₂ : ∀ t : Nat, fits (colPattern w0011) (t % 4) (srow J0011 L₂ t 1) = true)
    (hobs : ∀ t : Nat, srow J0011 L₁ t d = srow J0011 L₂ t d ∧
                       srow J0011 L₁ t (d + 1) = srow J0011 L₂ t (d + 1)) :
    ∀ k : Nat, 1 ≤ k → ∀ t : Nat, srow J0011 L₁ t k = srow J0011 L₂ t k := by
  have hag5 : ∀ t : Nat, srow J0011 L₁ t 5 = srow J0011 L₂ t 5 := by
    intro t
    have h := xor_agree_deeper_of_adjacent_agree J0011 L₁ L₂ t (6 - d) d
      (fun i _ => hobs (t + i)) (5 - d) 0 (by omega)
    rw [Nat.add_zero, show d + (5 - d) = 5 by omega] at h
    exact h.1
  have hcol1 : ∀ t : Nat, srow J0011 L₁ t 1 = srow J0011 L₂ t 1 := by
    intro t
    have f1 := hS₁ t; have f2 := hS₂ t
    rw [fits_0011 w0011 (Or.inl rfl)] at f1 f2
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e
    · let m := t / 4
      have d1 := col5_decoder_0011 L₁ hS₁ m
      have d2 := col5_decoder_0011 L₂ hS₂ m
      rw [hag5 (4 * m), hag5 (4 * m + 1)] at d1
      have hm := d1.symm.trans d2
      rwa [show 4 * m = t by omega] at hm
    · simp only [e, ↓reduceIte, beq_iff_eq] at f1 f2; rw [f1, f2]
    · simp only [e, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, beq_iff_eq] at f1 f2; rw [f1, f2]
    · simp only [e, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte,
                 beq_iff_eq] at f1 f2
      rw [f1, f2]
  have hfun : (fun s => srow J0011 L₁ s 1) = (fun s => srow J0011 L₂ s 1) := funext hcol1
  intro k _ t
  rw [shistory_eq_srecon J0011 L₁ k t, shistory_eq_srecon J0011 L₂ k t, hfun]

private noncomputable def checkEther0011_67 : Bool :=
  match spairFast (pk J0011 16) (pk (stream0111 evenWord) 16) 6,
        spairFast (pk J0011 16) (pk (stream0111 oddWord)  16) 6 with
  | (e1, e2), (o1, o2) =>
    allBelow (fun i => (e1.testBit i == o1.testBit i) && (e2.testBit i == o2.testBit i)) 8

private theorem ether_0011_67_base : checkEther0011_67 = true := by decide +kernel

/-- On coupled `0011^∞`, the two opposite alternating free-bit streams produce identical columns `c_d` for every `d ≥ 6`. -/
theorem ether_wall_0011_collision_ge_6 :
    let L₁ := slam J0011 (stream0111 evenWord)
    let L₂ := slam J0011 (stream0111 oddWord)
    (∀ t : Nat, fits (colPattern w0011) (t % 4) (srow J0011 L₁ t 1) = true) ∧
    (∀ t : Nat, fits (colPattern w0011) (t % 4) (srow J0011 L₂ t 1) = true) ∧
    srow J0011 L₁ 0 1 ≠ srow J0011 L₂ 0 1 ∧
    (∀ d : Nat, 6 ≤ d → ∀ t : Nat, srow J0011 L₁ t d = srow J0011 L₂ t d) := by
  dsimp only
  let a₁ := stream0111 evenWord
  let a₂ := stream0111 oddWord
  let L₁ := slam J0011 a₁
  let L₂ := slam J0011 a₂
  have hc₁ := (srealization J0011 a₁).1
  have hc₂ := (srealization J0011 a₂).1
  have hmod₁ : ∀ s : Nat, a₁ s = a₁ (s % 8) := by
    intro s
    unfold a₁ stream0111 evenWord
    have h4 : s % 4 = (s % 8) % 4 := by omega
    have h2 : (s / 4) % 2 = ((s % 8) / 4) % 2 := by omega
    rw [h4, h2]
  have hmod₂ : ∀ s : Nat, a₂ s = a₂ (s % 8) := by
    intro s
    unfold a₂ stream0111 oddWord
    have h4 : s % 4 = (s % 8) % 4 := by omega
    have h2 : (s / 4) % 2 = ((s % 8) / 4) % 2 := by omega
    rw [h4, h2]
  have hag67 : ∀ t : Nat, srow J0011 L₁ t 6 = srow J0011 L₂ t 6 ∧
                          srow J0011 L₁ t 7 = srow J0011 L₂ t 7 := by
    intro t
    rw [shistory_eq_srecon J0011 L₁ 6 t, shistory_eq_srecon J0011 L₂ 6 t,
        shistory_eq_srecon J0011 L₁ 7 t, shistory_eq_srecon J0011 L₂ 7 t,
        funext hc₁, funext hc₂]
    have sp₁ := spairFast_spec J0011 a₁ 16 6 (by decide) (t % 8) (by omega)
    have sp₂ := spairFast_spec J0011 a₂ 16 6 (by decide) (t % 8) (by omega)
    have hraw := ether_0011_67_base
    unfold checkEther0011_67 at hraw
    have hb := allBelow_spec hraw (t % 8) (by omega)
    dsimp only [a₁, a₂] at sp₁ sp₂
    rcases Bool.and_eq_true_iff.1 hb with ⟨hb1, hb2⟩
    have e6 : srecon J0011 a₁ 6 (t % 8) = srecon J0011 a₂ 6 (t % 8) := by
      rw [← sp₁.1, ← sp₂.1]; exact beq_iff_eq.1 hb1
    have e7 : srecon J0011 a₁ 7 (t % 8) = srecon J0011 a₂ 7 (t % 8) := by
      rw [← sp₁.2, ← sp₂.2]; exact beq_iff_eq.1 hb2
    have hloc₁ : ∀ k : Nat, srecon J0011 a₁ k t = srecon J0011 a₁ k (t % 8) := fun k =>
      srecon_shift J0011 J0011 a₁ a₁ k t (t % 8)
        (fun i _ => by rw [hmod₁ (t + i), hmod₁ (t % 8 + i), show (t + i) % 8 = (t % 8 + i) % 8 by omega])
        (fun i _ => by unfold J0011; simp [show (t + i) % 4 = (t % 8 + i) % 4 by omega])
    have hloc₂ : ∀ k : Nat, srecon J0011 a₂ k t = srecon J0011 a₂ k (t % 8) := fun k =>
      srecon_shift J0011 J0011 a₂ a₂ k t (t % 8)
        (fun i _ => by rw [hmod₂ (t + i), hmod₂ (t % 8 + i), show (t + i) % 8 = (t % 8 + i) % 8 by omega])
        (fun i _ => by unfold J0011; simp [show (t + i) % 4 = (t % 8 + i) % 4 by omega])
    rw [hloc₁ 6, hloc₂ 6, hloc₁ 7, hloc₂ 7]
    exact ⟨e6, e7⟩
  refine ⟨fun t => by rw [hc₁ t]; exact stream0011_fits evenWord t,
          fun t => by rw [hc₂ t]; exact stream0011_fits oddWord t,
          by rw [hc₁ 0, hc₂ 0]; decide,
          fun d hd t => xor_agree_all_ge_of_adjacent_agree J0011 L₁ L₂ 6 hag67 d hd t⟩

/-- On coupled Period-4 `0011^∞`, agreement of columns `(d, d + 1)` at all ticks determines every
column `k ≥ 1` if and only if `d ≤ 5`. -/
theorem pure_future_0011_coupled_injective_iff (d : Nat) :
    (∀ L₁ L₂ : Nat → Bool,
      (∀ t : Nat, fits (colPattern w0011) (t % 4) (srow J0011 L₁ t 1) = true) →
      (∀ t : Nat, fits (colPattern w0011) (t % 4) (srow J0011 L₂ t 1) = true) →
      (∀ t : Nat, srow J0011 L₁ t d = srow J0011 L₂ t d ∧
                  srow J0011 L₁ t (d + 1) = srow J0011 L₂ t (d + 1)) →
      ∀ k : Nat, 1 ≤ k → ∀ t : Nat, srow J0011 L₁ t k = srow J0011 L₂ t k) ↔ d ≤ 5 := by
  constructor
  · intro hinj
    refine Classical.byContradiction fun hgt => ?_
    obtain ⟨hf₁, hf₂, hne, hcol⟩ := ether_wall_0011_collision_ge_6
    exact hne (hinj _ _ hf₁ hf₂ (fun t => ⟨hcol d (by omega) t, hcol (d + 1) (by omega) t⟩)
      1 (Nat.le_refl 1) 0)
  · intro hd L₁ L₂ hS₁ hS₂ hobs
    exact pure_future_0011_coupled_injective_le_5 L₁ L₂ d hd hS₁ hS₂ hobs


/-! ### Section 3: Oldest-Bit Light-Cone Erasure Across `(0 1^{P-1})^∞` -/

/-- XOR boundary input `J_{0 1^{P-1}}(t) = [1 ≤ t % P ≤ P - 2]` of the single-white-phase period-`P`
driver `(0 1^{P-1})^∞`. -/
def J01Pm1 (P t : Nat) : Bool := decide (1 ≤ t % P ∧ t % P + 2 ≤ P)

/-- Canonical `(0 1^{P-1})^∞` black-phase boundary stream `(u_m, 0, ..., 0, 1)`. -/
def stream01Pm1 (P : Nat) (u : Nat → Bool) (t : Nat) : Bool :=
  if t % P = 0 then u (t / P) else decide (t % P + 1 = P)

/-- Period-5 `01111^∞` XOR boundary input `J_{01111}(t) = [1 ≤ t % 5 ≤ 3]`. -/
abbrev J01111 : Nat → Bool := J01Pm1 5

/-- Period-5 `01111^∞` black-phase boundary stream `(u_m, 0, 0, 0, 1)`. -/
abbrev stream01111 : (Nat → Bool) → Nat → Bool := stream01Pm1 5

/-- At depth `3`, `c_3(5 * m) = !u_m` decodes `u_m` directly with zero past burn-in. -/
theorem pure_future_01111_injective_le_3 (u₁ u₂ : Nat → Bool) (d : Nat) (hd : d ≤ 3)
    (hobs : ∀ t : Nat,
      srow J01111 (slam J01111 (stream01111 u₁)) t d =
        srow J01111 (slam J01111 (stream01111 u₂)) t d ∧
      srow J01111 (slam J01111 (stream01111 u₁)) t (d + 1) =
        srow J01111 (slam J01111 (stream01111 u₂)) t (d + 1)) :
    ∀ m : Nat, u₁ m = u₂ m := by
  let a₁ := stream01111 u₁
  let a₂ := stream01111 u₂
  let L₁ := slam J01111 a₁
  let L₂ := slam J01111 a₂
  have hag3 : ∀ t : Nat, srow J01111 L₁ t 3 = srow J01111 L₂ t 3 := fun t =>
    (xor_agree_deeper_of_adjacent_agree J01111 L₁ L₂ t (4 - d) d
      (fun i _ => hobs (t + i)) (3 - d) 0 (by omega)).1 |> fun h => by
        rwa [Nat.add_zero, show d + (3 - d) = 3 by omega] at h
  have hc3 : ∀ (u : Nat → Bool) (m : Nat),
      srecon J01111 (stream01111 u) 3 (5 * m) = !u m := by
    intro u m
    have a0 : stream01111 u (5 * m) = u m := by
      unfold stream01111 stream01Pm1
      simp [show (5 * m) % 5 = 0 by omega, show (5 * m) / 5 = m by omega]
    have a1 : stream01111 u (5 * m + 1) = false := by
      unfold stream01111 stream01Pm1
      simp [show (5 * m + 1) % 5 = 1 by omega]
    have a2 : stream01111 u (5 * m + 2) = false := by
      unfold stream01111 stream01Pm1
      simp [show (5 * m + 2) % 5 = 2 by omega]
    have j0 : J01111 (5 * m) = false := by
      unfold J01111 J01Pm1; simp [show (5 * m) % 5 = 0 by omega]
    have j1 : J01111 (5 * m + 1) = true := by
      unfold J01111 J01Pm1; simp [show (5 * m + 1) % 5 = 1 by omega]
    simp only [srecon]
    rw [show 5 * m + 1 + 1 = 5 * m + 2 from rfl, a0, a1, a2, j0, j1]
    cases u m <;> rfl
  intro m
  have heq := hag3 (5 * m)
  rw [shistory_eq_srecon J01111 L₁ 3 (5 * m), shistory_eq_srecon J01111 L₂ 3 (5 * m),
      funext (srealization J01111 a₁).1, funext (srealization J01111 a₂).1,
      hc3 u₁ m, hc3 u₂ m] at heq
  cases h1 : u₁ m <;> cases h2 : u₂ m <;> simp_all

/-- For every period `P ≥ 5` on `(0 1^{P-1})^∞`, phases `1, 2, 3` of `c_1` are white while
`J(0) = false, J(1) = true, J(2) = true`, creating a forced black cell `c_4(0) = true`
that absorbs `c_3(0) = !u_0` at depth `5` and erases `u_0` from every column `d ≥ 4` and tick `t ∈ ℕ`. -/
theorem lower_bit_cancels_01Pm1_all_P_ge_5_ge_4 (P d : Nat) (hP : 5 ≤ P) (hd : 4 ≤ d)
    (u₁ u₂ : Nat → Bool) (htail : ∀ m : Nat, 1 ≤ m → u₁ m = u₂ m) :
    ∀ t : Nat,
      srow (J01Pm1 P) (slam (J01Pm1 P) (stream01Pm1 P u₁)) t d =
        srow (J01Pm1 P) (slam (J01Pm1 P) (stream01Pm1 P u₂)) t d := by
  let J := J01Pm1 P
  let a₁ := stream01Pm1 P u₁
  let a₂ := stream01Pm1 P u₂
  let L₁ := slam J a₁
  let L₂ := slam J a₂
  have ha_ge1 : ∀ s : Nat, 1 ≤ s → a₁ s = a₂ s := by
    intro s hs
    unfold a₁ a₂ stream01Pm1
    by_cases h0 : s % P = 0
    · have hm : 1 ≤ s / P := by
        rcases Nat.eq_zero_or_pos (s / P) with hq | hq
        · exfalso
          have hdiv : s = P * (s / P) + s % P := (Nat.div_add_mod s P).symm
          rw [hq, h0, Nat.mul_zero] at hdiv
          omega
        · omega
      simp [h0, htail (s / P) hm]
    · simp [h0]
  have hloc_ge1 : ∀ k t : Nat, 1 ≤ t → srecon J a₁ k t = srecon J a₂ k t :=
    fun k t ht => srecon_local k t (fun i _ => ha_ge1 (t + i) (by omega)) (fun _ _ => rfl)
  have hc45_zero : ∀ u : Nat → Bool,
      srecon J (stream01Pm1 P u) 4 0 = true ∧
      srecon J (stream01Pm1 P u) 5 0 = !srecon J (stream01Pm1 P u) 4 1 := by
    intro u
    have a0 : stream01Pm1 P u 0 = u 0 := by unfold stream01Pm1; simp [Nat.zero_mod, Nat.zero_div]
    have a1 : stream01Pm1 P u 1 = false := by
      unfold stream01Pm1; simp [Nat.mod_eq_of_lt (by omega : 1 < P), show 1 + 1 ≠ P by omega]
    have a2 : stream01Pm1 P u 2 = false := by
      unfold stream01Pm1; simp [Nat.mod_eq_of_lt (by omega : 2 < P), show 2 + 1 ≠ P by omega]
    have a3 : stream01Pm1 P u 3 = false := by
      unfold stream01Pm1; simp [Nat.mod_eq_of_lt (by omega : 3 < P), show 3 + 1 ≠ P by omega]
    have j0 : J 0 = false := by unfold J J01Pm1; simp [Nat.zero_mod]
    have j1 : J 1 = true := by
      unfold J J01Pm1; simp [Nat.mod_eq_of_lt (by omega : 1 < P), show 1 + 2 ≤ P by omega]
    have j2 : J 2 = true := by
      unfold J J01Pm1; simp [Nat.mod_eq_of_lt (by omega : 2 < P), show 2 + 2 ≤ P by omega]
    have c4 : srecon J (stream01Pm1 P u) 4 0 = true := by
      simp only [srecon]
      rw [a0, a1, a2, a3, j0, j1, j2]
      cases u 0 <;> rfl
    refine ⟨c4, ?_⟩
    change xor (srecon J (stream01Pm1 P u) 4 1)
               (srecon J (stream01Pm1 P u) 4 0 || srecon J (stream01Pm1 P u) 3 0) = _
    rw [c4, Bool.true_or]
    cases srecon J (stream01Pm1 P u) 4 1 <;> rfl
  have hag45 : ∀ t : Nat, srow J L₁ t 4 = srow J L₂ t 4 ∧ srow J L₁ t 5 = srow J L₂ t 5 := by
    intro t
    rw [shistory_eq_srecon J L₁ 4 t, shistory_eq_srecon J L₂ 4 t,
        shistory_eq_srecon J L₁ 5 t, shistory_eq_srecon J L₂ 5 t,
        funext (srealization J a₁).1, funext (srealization J a₂).1]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [(hc45_zero u₁).1, (hc45_zero u₂).1, (hc45_zero u₁).2, (hc45_zero u₂).2,
          hloc_ge1 4 1 (Nat.le_refl 1)]
      exact ⟨rfl, rfl⟩
    · exact ⟨hloc_ge1 4 t ht, hloc_ge1 5 t ht⟩
  exact xor_agree_all_ge_of_adjacent_agree J L₁ L₂ 4 hag45 d hd

/-- On `01111^∞`, `(c_d, c_{d+1})` at block `0` is independent of the oldest bit `u 0` for every `d ≥ 4`. -/
theorem lower_bit_cancels_01111_ge_4 (d : Nat) (hd : 4 ≤ d)
    (u₁ u₂ : Nat → Bool) (htail : ∀ m : Nat, 1 ≤ m → u₁ m = u₂ m) :
    ∀ t : Nat,
      srow J01111 (slam J01111 (stream01111 u₁)) t d =
        srow J01111 (slam J01111 (stream01111 u₂)) t d :=
  lower_bit_cancels_01Pm1_all_P_ge_5_ge_4 5 d (by decide) hd u₁ u₂ htail

private theorem pure_future_01111_collision_ge_4 (d : Nat) (hd : 4 ≤ d) (u : Nat → Bool) :
    let u' : Nat → Bool := fun m => if m = 0 then !u 0 else u m
    u' 0 ≠ u 0 ∧
    ∀ t : Nat,
      srow J01111 (slam J01111 (stream01111 u')) t d =
        srow J01111 (slam J01111 (stream01111 u)) t d ∧
      srow J01111 (slam J01111 (stream01111 u')) t (d + 1) =
        srow J01111 (slam J01111 (stream01111 u)) t (d + 1) := by
  dsimp only
  refine ⟨by simp, fun t => ⟨?_, ?_⟩⟩
  · exact lower_bit_cancels_01111_ge_4 d hd _ u (fun m hm => by simp [show m ≠ 0 by omega]) t
  · exact lower_bit_cancels_01111_ge_4 (d + 1) (by omega) _ u
      (fun m hm => by simp [show m ≠ 0 by omega]) t

/-- On Period-5 `01111^∞`, agreement of columns `(d, d + 1)` at all ticks determines the free-bit
sequence `u` if and only if `d ≤ 3`. -/
theorem pure_future_01111_injective_iff (d : Nat) :
    (∀ u₁ u₂ : Nat → Bool,
      (∀ t : Nat,
        srow J01111 (slam J01111 (stream01111 u₁)) t d =
          srow J01111 (slam J01111 (stream01111 u₂)) t d ∧
        srow J01111 (slam J01111 (stream01111 u₁)) t (d + 1) =
          srow J01111 (slam J01111 (stream01111 u₂)) t (d + 1)) →
      ∀ m : Nat, u₁ m = u₂ m) ↔ d ≤ 3 := by
  constructor
  · intro hinj
    refine Classical.byContradiction fun hgt => ?_
    obtain ⟨hne, hobs⟩ := pure_future_01111_collision_ge_4 d (by omega) (fun _ => false)
    exact hne (hinj _ _ hobs 0)
  · intro hd u₁ u₂ hobs
    exact pure_future_01111_injective_le_3 u₁ u₂ d hd hobs

private theorem coupled_0001_45_base :
    ∀ b1 : Bool,
      let a₀ := fun s : Nat => if s = 1 then false else if s = 5 then b1 else decide (s % 4 = 3)
      let a₁ := fun s : Nat => if s = 1 then true  else if s = 5 then b1 else decide (s % 4 = 3)
      srecon J0001 a₀ 4 0 = srecon J0001 a₁ 4 0 ∧
      srecon J0001 a₀ 4 1 = srecon J0001 a₁ 4 1 ∧
      srecon J0001 a₀ 5 0 = srecon J0001 a₁ 5 0 ∧
      srecon J0001 a₀ 5 1 = srecon J0001 a₁ 5 1 := by
  decide +kernel

/-- On coupled `0001^∞`, `(c_d, c_{d+1})` at block `0` is independent of the oldest bit `u 0` for every `d ≥ 4`. -/
theorem lower_bit_cancels_0001_coupled_ge_4 (d : Nat) (hd : 4 ≤ d)
    (u₁ u₂ : Nat → Bool) (htail : ∀ m : Nat, 1 ≤ m → u₁ m = u₂ m) :
    ∀ t : Nat,
      srow J0001 (slam J0001 (stream0001 u₁)) t d =
        srow J0001 (slam J0001 (stream0001 u₂)) t d := by
  let a₁ := stream0001 u₁
  let a₂ := stream0001 u₂
  let L₁ := slam J0001 a₁
  let L₂ := slam J0001 a₂
  have ha_ge2 : ∀ s : Nat, 2 ≤ s → a₁ s = a₂ s := by
    intro s hs
    unfold a₁ a₂ stream0001
    by_cases h1 : s % 4 = 1
    · simp [h1, htail (s / 4) (by omega)]
    · simp [h1]
  have hag45 : ∀ t : Nat, srow J0001 L₁ t 4 = srow J0001 L₂ t 4 ∧
                          srow J0001 L₁ t 5 = srow J0001 L₂ t 5 := by
    intro t
    rw [shistory_eq_srecon J0001 L₁ 4 t, shistory_eq_srecon J0001 L₂ 4 t,
        shistory_eq_srecon J0001 L₁ 5 t, shistory_eq_srecon J0001 L₂ 5 t,
        funext (srealization J0001 a₁).1, funext (srealization J0001 a₂).1]
    by_cases ht2 : 2 ≤ t
    · exact ⟨srecon_local 4 t (fun i _ => ha_ge2 (t + i) (by omega)) (fun _ _ => rfl),
             srecon_local 5 t (fun i _ => ha_ge2 (t + i) (by omega)) (fun _ _ => rfl)⟩
    · let af := fun b0 : Bool => fun s : Nat =>
        if s = 1 then b0 else if s = 5 then u₂ 1 else decide (s % 4 = 3)
      have eq1 : ∀ k s : Nat, s ≤ 1 → k ≤ 5 → srecon J0001 a₁ k s = srecon J0001 (af (u₁ 0)) k s := by
        intro k s hs hk
        refine srecon_local k s (fun i hi => ?_) (fun _ _ => rfl)
        have hsi : s + i ≤ 5 := by omega
        unfold a₁ stream0001 af
        rcases (by omega : s + i = 0 ∨ s + i = 1 ∨ s + i = 2 ∨ s + i = 3 ∨ s + i = 4 ∨ s + i = 5) with e | e | e | e | e | e
        · simp [e]
        · simp [e]
        · simp [e]
        · simp [e]
        · simp [e]
        · simp [e, htail 1 (Nat.le_refl 1)]
      have eq2 : ∀ k s : Nat, s ≤ 1 → k ≤ 5 → srecon J0001 a₂ k s = srecon J0001 (af (u₂ 0)) k s := by
        intro k s hs hk
        refine srecon_local k s (fun i hi => ?_) (fun _ _ => rfl)
        have hsi : s + i ≤ 5 := by omega
        unfold a₂ stream0001 af
        rcases (by omega : s + i = 0 ∨ s + i = 1 ∨ s + i = 2 ∨ s + i = 3 ∨ s + i = 4 ∨ s + i = 5) with e | e | e | e | e | e <;> simp [e]
      have hb := coupled_0001_45_base (u₂ 1)
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · rw [eq1 4 0 (by decide) (by decide), eq2 4 0 (by decide) (by decide),
            eq1 5 0 (by decide) (by decide), eq2 5 0 (by decide) (by decide)]
        cases u₁ 0 <;> cases u₂ 0
        · exact ⟨rfl, rfl⟩
        · exact ⟨hb.1, hb.2.2.1⟩
        · exact ⟨hb.1.symm, hb.2.2.1.symm⟩
        · exact ⟨rfl, rfl⟩
      · rw [eq1 4 1 (by decide) (by decide), eq2 4 1 (by decide) (by decide),
            eq1 5 1 (by decide) (by decide), eq2 5 1 (by decide) (by decide)]
        cases u₁ 0 <;> cases u₂ 0
        · exact ⟨rfl, rfl⟩
        · exact ⟨hb.2.1, hb.2.2.2⟩
        · exact ⟨hb.2.1.symm, hb.2.2.2.symm⟩
        · exact ⟨rfl, rfl⟩
  exact xor_agree_all_ge_of_adjacent_agree J0001 L₁ L₂ 4 hag45 d hd

private def a011Mask (u0 : Bool) (mask : Nat) (s : Nat) : Bool :=
  if s % 3 = 0 then (if s = 0 then u0 else mask.testBit (s / 3 - 1))
  else if s % 3 = 1 then false
  else true

private noncomputable def checkIndep011_27 : Bool :=
  cbvNat (pk J011 28) fun jM =>
  allBelow (fun m =>
    match spairFast jM (pk (a011Mask false m) 28) 27,
          spairFast jM (pk (a011Mask true  m) 28) 27 with
    | (f1, f2), (t1, t2) =>
      (f1.testBit 0 == t1.testBit 0) && (f2.testBit 0 == t2.testBit 0)) 512

private theorem indep_011_27_28_base : checkIndep011_27 = true := by decide +kernel

/-- For every depth `d ≥ 27`, every tail `(u_1, u_2, ...)`, and every tick `t ∈ ℕ`, flipping the
oldest free bit `u_0` leaves `srow J011 (slam J011 (stream011 u)) t d` completely invariant. -/
theorem lower_bit_cancels_011_ge_27 (d : Nat) (hd : 27 ≤ d)
    (u₁ u₂ : Nat → Bool) (htail : ∀ m : Nat, 1 ≤ m → u₁ m = u₂ m) :
    ∀ t : Nat,
      srow J011 (slam J011 (stream011 u₁)) t d =
        srow J011 (slam J011 (stream011 u₂)) t d := by
  let a₁ := stream011 u₁
  let a₂ := stream011 u₂
  let L₁ := slam J011 a₁
  let L₂ := slam J011 a₂
  have ha_ge1 : ∀ s : Nat, 1 ≤ s → a₁ s = a₂ s := by
    intro s hs
    unfold a₁ a₂ stream011
    by_cases h0 : s % 3 = 0
    · simp [h0, htail (s / 3) (by omega)]
    · simp [h0]
  let m9 : Nat := pk (fun j => u₂ (j + 1)) 9
  have hm9_lt : m9 < 512 := Rule30PeriodThreeBlockObservables.pk_lt_pow2 _ 9
  have ha_mask : ∀ (u : Nat → Bool), (∀ m : Nat, 1 ≤ m → u m = u₂ m) →
      ∀ i : Nat, i < 28 → stream011 u i = a011Mask (u 0) m9 i := by
    intro u hu i hi
    unfold stream011 a011Mask
    by_cases h0 : i % 3 = 0
    · by_cases hi0 : i = 0
      · subst hi0; simp
      · have hq1 : 1 ≤ i / 3 := by omega
        have hq9 : i / 3 - 1 < 9 := by omega
        simp only [h0, hi0, ↓reduceIte, hu (i / 3) hq1]
        dsimp [m9]
        rw [pk_bit]
        simp [hq9, show (i / 3 - 1) + 1 = i / 3 by omega]
    · simp [h0]
  have hag27 : ∀ t : Nat, srow J011 L₁ t 27 = srow J011 L₂ t 27 ∧
                          srow J011 L₁ t 28 = srow J011 L₂ t 28 := by
    intro t
    rw [shistory_eq_srecon J011 L₁ 27 t, shistory_eq_srecon J011 L₂ 27 t,
        shistory_eq_srecon J011 L₁ 28 t, shistory_eq_srecon J011 L₂ 28 t,
        funext (srealization J011 a₁).1, funext (srealization J011 a₂).1]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have e1_27 : srecon J011 a₁ 27 0 = srecon J011 (a011Mask (u₁ 0) m9) 27 0 :=
        srecon_local 27 0 (fun i hi => by simpa using ha_mask u₁ htail i (by omega)) (fun _ _ => rfl)
      have e2_27 : srecon J011 a₂ 27 0 = srecon J011 (a011Mask (u₂ 0) m9) 27 0 :=
        srecon_local 27 0 (fun i hi => by simpa using ha_mask u₂ (fun _ _ => rfl) i (by omega)) (fun _ _ => rfl)
      have e1_28 : srecon J011 a₁ 28 0 = srecon J011 (a011Mask (u₁ 0) m9) 28 0 :=
        srecon_local 28 0 (fun i hi => by simpa using ha_mask u₁ htail i hi) (fun _ _ => rfl)
      have e2_28 : srecon J011 a₂ 28 0 = srecon J011 (a011Mask (u₂ 0) m9) 28 0 :=
        srecon_local 28 0 (fun i hi => by simpa using ha_mask u₂ (fun _ _ => rfl) i hi) (fun _ _ => rfl)
      rw [e1_27, e2_27, e1_28, e2_28]
      have spF := spairFast_spec J011 (a011Mask false m9) 28 27 (by decide) 0 (by decide)
      have spT := spairFast_spec J011 (a011Mask true  m9) 28 27 (by decide) 0 (by decide)
      have hraw := indep_011_27_28_base
      unfold checkIndep011_27 at hraw
      rw [cbvNat_eq] at hraw
      have hm := allBelow_spec hraw m9 hm9_lt
      dsimp only at hm
      rcases Bool.and_eq_true_iff.1 hm with ⟨hm1, hm2⟩
      have hb : srecon J011 (a011Mask false m9) 27 0 = srecon J011 (a011Mask true m9) 27 0 ∧
                srecon J011 (a011Mask false m9) 28 0 = srecon J011 (a011Mask true m9) 28 0 :=
        ⟨by rw [← spF.1, ← spT.1]; exact beq_iff_eq.1 hm1,
         by rw [← spF.2, ← spT.2]; exact beq_iff_eq.1 hm2⟩
      cases u₁ 0 <;> cases u₂ 0
      · exact ⟨rfl, rfl⟩
      · exact hb
      · exact ⟨hb.1.symm, hb.2.symm⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨srecon_local 27 t (fun i _ => ha_ge1 (t + i) (by omega)) (fun _ _ => rfl),
             srecon_local 28 t (fun i _ => ha_ge1 (t + i) (by omega)) (fun _ _ => rfl)⟩
  exact xor_agree_all_ge_of_adjacent_agree J011 L₁ L₂ 27 hag27 d hd

/-- On `011^∞`, flipping `u 0` leaves `(c_d, c_{d+1})` unchanged at every tick for every `d ≥ 27` and every tail. -/
theorem pure_future_011_collision_ge_27 (d : Nat) (hd : 27 ≤ d) (u : Nat → Bool) :
    let u' : Nat → Bool := fun m => if m = 0 then !u 0 else u m
    u' 0 ≠ u 0 ∧
    ∀ t : Nat,
      srow J011 (slam J011 (stream011 u')) t d =
        srow J011 (slam J011 (stream011 u)) t d ∧
      srow J011 (slam J011 (stream011 u')) t (d + 1) =
        srow J011 (slam J011 (stream011 u)) t (d + 1) := by
  dsimp only
  refine ⟨by simp, fun t => ⟨?_, ?_⟩⟩
  · exact lower_bit_cancels_011_ge_27 d hd _ u (fun m hm => by simp [show m ≠ 0 by omega]) t
  · exact lower_bit_cancels_011_ge_27 (d + 1) (by omega) _ u
      (fun m hm => by simp [show m ≠ 0 by omega]) t

private noncomputable def checkWitness011_26 : Bool :=
  (spairFast (pk J011 28) (pk (a011Mask false 119) 28) 26).1.testBit 0 !=
  (spairFast (pk J011 28) (pk (a011Mask true  119) 28) 26).1.testBit 0

private theorem witness_011_26_base : checkWitness011_26 = true := by decide +kernel

private theorem lower_bit_survives_011_at_26 :
    ∃ u₀ u₁ : Nat → Bool,
      u₀ 0 = false ∧ u₁ 0 = true ∧ (∀ m : Nat, 1 ≤ m → u₀ m = u₁ m) ∧
      srow J011 (slam J011 (stream011 u₀)) 0 26 ≠
        srow J011 (slam J011 (stream011 u₁)) 0 26 := by
  let u₀ : Nat → Bool := fun m => if m = 0 then false else (119 : Nat).testBit (m - 1)
  let u₁ : Nat → Bool := fun m => if m = 0 then true  else (119 : Nat).testBit (m - 1)
  refine ⟨u₀, u₁, rfl, rfl, fun m hm => by simp [u₀, u₁, show m ≠ 0 by omega], ?_⟩
  rw [shistory_eq_srecon J011 _ 26 0, shistory_eq_srecon J011 _ 26 0,
      funext (srealization J011 (stream011 u₀)).1,
      funext (srealization J011 (stream011 u₁)).1]
  have e0 : srecon J011 (stream011 u₀) 26 0 = srecon J011 (a011Mask false 119) 26 0 :=
    srecon_local 26 0 (fun i _ => by
      rw [Nat.zero_add]
      unfold stream011 a011Mask u₀
      by_cases h0 : i % 3 = 0
      · by_cases hi0 : i = 0
        · subst hi0; simp
        · simp [h0, hi0, show i / 3 ≠ 0 by omega]
      · simp [h0]) (fun _ _ => rfl)
  have e1 : srecon J011 (stream011 u₁) 26 0 = srecon J011 (a011Mask true 119) 26 0 :=
    srecon_local 26 0 (fun i _ => by
      rw [Nat.zero_add]
      unfold stream011 a011Mask u₁
      by_cases h0 : i % 3 = 0
      · by_cases hi0 : i = 0
        · subst hi0; simp
        · simp [h0, hi0, show i / 3 ≠ 0 by omega]
      · simp [h0]) (fun _ _ => rfl)
  rw [e0, e1]
  have spF := spairFast_spec J011 (a011Mask false 119) 28 26 (by decide) 0 (by decide)
  have spT := spairFast_spec J011 (a011Mask true  119) 28 26 (by decide) 0 (by decide)
  rw [← spF.1, ← spT.1]
  have hw := witness_011_26_base
  unfold checkWitness011_26 at hw
  exact bne_iff_ne.1 hw

/-- On Period-3 `011^∞`, columns `(d, d + 1)` are independent of `u 0` across all ticks `t` and all
tails `(u 1, u 2, ...)` if and only if `27 ≤ d`. -/
theorem lower_bit_cancels_011_iff (d : Nat) :
    (∀ u₁ u₂ : Nat → Bool, (∀ m : Nat, 1 ≤ m → u₁ m = u₂ m) →
      ∀ t : Nat,
        srow J011 (slam J011 (stream011 u₁)) t d =
          srow J011 (slam J011 (stream011 u₂)) t d ∧
        srow J011 (slam J011 (stream011 u₁)) t (d + 1) =
          srow J011 (slam J011 (stream011 u₂)) t (d + 1)) ↔ 27 ≤ d := by
  constructor
  · intro hcan
    refine Classical.byContradiction fun hlt => ?_
    obtain ⟨u₀, u₁, _, _, htail, hne26⟩ := lower_bit_survives_011_at_26
    exact hne26 (xor_agree_all_ge_of_adjacent_agree J011
      (slam J011 (stream011 u₀)) (slam J011 (stream011 u₁)) d (hcan u₀ u₁ htail) 26 (by omega) 0)
  · intro hd u₁ u₂ htail t
    exact ⟨lower_bit_cancels_011_ge_27 d hd u₁ u₂ htail t,
           lower_bit_cancels_011_ge_27 (d + 1) (by omega) u₁ u₂ htail t⟩

private def eth0111 (ph r : Nat) : Bool :=
  if ph = 0 then decide (r = 1 ∨ r = 2 ∨ r = 5)
  else if ph = 1 then decide (r ≠ 1)
  else if ph = 2 then decide (r = 0)
  else decide (r = 1 ∨ r = 6 ∨ r = 0)

private theorem eth0111_bulk_step :
    ∀ ph : Fin 4, ∀ r : Fin 7,
      eth0111 ph.val ((r.val + 2) % 7) =
        xor (eth0111 ((ph.val + 1) % 4) ((r.val + 1) % 7))
            (eth0111 ph.val ((r.val + 1) % 7) || eth0111 ph.val r.val) := by
  decide +kernel

/-- Single-bit `u_0 = b` perturbation against the Period-4 ether tail `u_m = true` (`m ≥ 1`). -/
def uEth0111 (b : Bool) (m : Nat) : Bool :=
  if m = 0 then b else true

/-- Unlike `P = 3` (`d ≥ 27`) and `P ≥ 5` (`d ≥ 4`), Period-4 `0111^∞` never erases `u_0` at any depth:
against the Period-4 ether tail `u_m = true` (`m ≥ 1`), flipping `u_0` induces a spatial-period-7
period-7 discrepancy `δ_k(0) = decide (k % 7 ∉ {0, 4})` that never vanishes on two adjacent columns
`(d, d + 1)`. -/
theorem oldest_bit_survives_0111_all_d (d : Nat) :
    let L₀ := slam J0111 (stream0111 (uEth0111 false))
    let L₁ := slam J0111 (stream0111 (uEth0111 true))
    srow J0111 L₀ 0 d ≠ srow J0111 L₁ 0 d ∨
    srow J0111 L₀ 0 (d + 1) ≠ srow J0111 L₁ 0 (d + 1) := by
  dsimp only
  let a₀ := stream0111 (uEth0111 false)
  let a₁ := stream0111 (uEth0111 true)
  let L₀ := slam J0111 a₀
  let L₁ := slam J0111 a₁
  have heth : ∀ (b : Bool) (n : Nat),
      (∀ t : Nat, 1 ≤ t → srecon J0111 (stream0111 (uEth0111 b)) (n + 1) t = eth0111 (t % 4) ((n + 1) % 7)) ∧
      (∀ t : Nat, 1 ≤ t → srecon J0111 (stream0111 (uEth0111 b)) (n + 2) t = eth0111 (t % 4) ((n + 2) % 7)) := by
    intro b n
    induction n with
    | zero =>
      have h1 : ∀ t : Nat, 1 ≤ t → stream0111 (uEth0111 b) t = eth0111 (t % 4) 1 := by
        intro t ht
        unfold stream0111 uEth0111 eth0111
        rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
        · simp [h, show t / 4 ≠ 0 by omega]
        · simp [h]
        · simp [h]
        · simp [h]
      refine ⟨fun t ht => by simpa [srecon] using h1 t ht, fun t ht => ?_⟩
      unfold srecon
      rw [h1 (t + 1) (by omega), h1 t ht]
      unfold J0111 eth0111
      rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
      · rw [h, show (t + 1) % 4 = 1 by omega]; rfl
      · rw [h, show (t + 1) % 4 = 2 by omega]; rfl
      · rw [h, show (t + 1) % 4 = 3 by omega]; rfl
      · rw [h, show (t + 1) % 4 = 0 by omega]; rfl
    | succ n ih =>
      refine ⟨ih.2, fun t ht => ?_⟩
      change xor (srecon J0111 (stream0111 (uEth0111 b)) (n + 2) (t + 1))
                 (srecon J0111 (stream0111 (uEth0111 b)) (n + 2) t ||
                  srecon J0111 (stream0111 (uEth0111 b)) (n + 1) t) = _
      rw [ih.2 (t + 1) (by omega), ih.2 t ht, ih.1 t ht,
          show (t + 1) % 4 = ((t % 4) + 1) % 4 by omega,
          show (n + 2) % 7 = (((n + 1) % 7) + 1) % 7 by omega,
          show (n + 1 + 2) % 7 = (((n + 1) % 7) + 2) % 7 by omega]
      exact (eth0111_bulk_step ⟨t % 4, by omega⟩ ⟨(n + 1) % 7, by omega⟩).symm
  have ht0_false : ∀ n : Nat,
      srecon J0111 a₀ (n + 1) 0 = decide ((n + 1) % 7 = 3 ∨ (n + 1) % 7 = 6) ∧
      srecon J0111 a₀ (n + 2) 0 = decide ((n + 2) % 7 = 3 ∨ (n + 2) % 7 = 6) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by unfold srecon a₀ stream0111 uEth0111; rfl, ?_⟩
      unfold srecon a₀ stream0111 uEth0111 J0111; rfl
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change xor (srecon J0111 a₀ (n + 2) 1)
                 (srecon J0111 a₀ (n + 2) 0 || srecon J0111 a₀ (n + 1) 0) = _
      rw [(heth false n).2 1 (Nat.le_refl 1), ih.2, ih.1]
      unfold eth0111
      rcases (by omega : (n + 1) % 7 = 0 ∨ (n + 1) % 7 = 1 ∨ (n + 1) % 7 = 2 ∨ (n + 1) % 7 = 3 ∨
                         (n + 1) % 7 = 4 ∨ (n + 1) % 7 = 5 ∨ (n + 1) % 7 = 6) with h | h | h | h | h | h | h <;>
        (have h2 : (n + 2) % 7 = ((n + 1) % 7 + 1) % 7 := by omega
         have h3 : (n + 1 + 2) % 7 = ((n + 1) % 7 + 2) % 7 := by omega
         rw [h2, h3, h]; decide)
  have ht0_true : ∀ n : Nat,
      srecon J0111 a₁ (n + 1) 0 = decide ((n + 1) % 7 = 1 ∨ (n + 1) % 7 = 2 ∨ (n + 1) % 7 = 5) ∧
      srecon J0111 a₁ (n + 2) 0 = decide ((n + 2) % 7 = 1 ∨ (n + 2) % 7 = 2 ∨ (n + 2) % 7 = 5) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by unfold srecon a₁ stream0111 uEth0111; rfl, ?_⟩
      unfold srecon a₁ stream0111 uEth0111 J0111; rfl
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change xor (srecon J0111 a₁ (n + 2) 1)
                 (srecon J0111 a₁ (n + 2) 0 || srecon J0111 a₁ (n + 1) 0) = _
      rw [(heth true n).2 1 (Nat.le_refl 1), ih.2, ih.1]
      unfold eth0111
      rcases (by omega : (n + 1) % 7 = 0 ∨ (n + 1) % 7 = 1 ∨ (n + 1) % 7 = 2 ∨ (n + 1) % 7 = 3 ∨
                         (n + 1) % 7 = 4 ∨ (n + 1) % 7 = 5 ∨ (n + 1) % 7 = 6) with h | h | h | h | h | h | h <;>
        (have h2 : (n + 2) % 7 = ((n + 1) % 7 + 1) % 7 := by omega
         have h3 : (n + 1 + 2) % 7 = ((n + 1) % 7 + 2) % 7 := by omega
         rw [h2, h3, h]; decide)
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · right
    rw [shistory_eq_srecon J0111 L₀ 1 0, shistory_eq_srecon J0111 L₁ 1 0,
        funext (srealization J0111 a₀).1, funext (srealization J0111 a₁).1,
        (ht0_false 0).1, (ht0_true 0).1]
    decide
  · rw [shistory_eq_srecon J0111 L₀ d 0, shistory_eq_srecon J0111 L₁ d 0,
        shistory_eq_srecon J0111 L₀ (d + 1) 0, shistory_eq_srecon J0111 L₁ (d + 1) 0,
        funext (srealization J0111 a₀).1, funext (srealization J0111 a₁).1]
    have f0 := (ht0_false (d - 1)).1
    have f1 := (ht0_false (d - 1)).2
    have t0 := (ht0_true (d - 1)).1
    have t1 := (ht0_true (d - 1)).2
    rw [show (d - 1) + 1 = d by omega] at f0 t0
    rw [show (d - 1) + 2 = d + 1 by omega] at f1 t1
    rw [f0, t0, f1, t1]
    rcases (by omega : d % 7 = 0 ∨ d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 3 ∨
                       d % 7 = 4 ∨ d % 7 = 5 ∨ d % 7 = 6) with h | h | h | h | h | h | h <;>
      (have hn : (d + 1) % 7 = (d % 7 + 1) % 7 := by omega
       rw [hn, h]; decide)


/-! ### Section 4: Multi-Column Defect-Slab Confinement, Extinction Persistence & Depth-1 Gap Bounds -/

/-- The `r`-column defect slab `[1..r]` vanishes at tick `t` (`δ_1(t) = ... = δ_r(t) = false`). -/
def slabZero (J L₁ L₂ : Nat → Bool) (r t : Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ r → xorSilentDefect J L₁ L₂ k t = false

/-- `k` is the unique shallowest active disagreement column in the `[1..r]` slab at tick `t`. -/
def IsSlabFront (J L₁ L₂ : Nat → Bool) (r t k : Nat) : Prop :=
  1 ≤ k ∧ k ≤ r ∧
    (∀ j : Nat, 1 ≤ j → j < k → xorSilentDefect J L₁ L₂ j t = false) ∧
    xorSilentDefect J L₁ L₂ k t = true

/-- If the `[1..r]` defect slab is clear at tick `t` and column `r + 1` agrees at tick `t`, then the
entire `[1..r]` slab remains clear at tick `t + 1`. -/
theorem slab_extinction_step (J L₁ L₂ : Nat → Bool) (r t : Nat)
    (hz : slabZero J L₁ L₂ r t)
    (heast : srow J L₁ t (r + 1) = srow J L₂ t (r + 1)) :
    slabZero J L₁ L₂ r (t + 1) := by
  intro k hk1 hkr
  have hcol : ∀ m : Nat, m ≤ r + 1 → srow J L₁ t m = srow J L₂ t m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [srow_wall, srow_wall]
    · by_cases hmr : m ≤ r
      · exact (xor_eq_false_iff_eq _ _).1 (hz m hpos hmr)
      · have hme : m = r + 1 := by omega
        subst hme; exact heast
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    unfold xorSilentDefect
    rw [srow_succ_one, srow_succ_one, hcol 2 (by omega), hcol 1 (by omega), Bool.xor_self]
  · have hk2 : 2 ≤ k := by omega
    unfold xorSilentDefect
    rw [srow_succ_ge_two J L₁ t k hk2, srow_succ_ge_two J L₂ t k hk2,
        hcol (k + 1) (by omega), hcol k (by omega), hcol (k - 1) (by omega), Bool.xor_self]

/-- Once an `r`-column defect slab `[1..r]` clears at a single tick `t`, eastern agreement at column
`r + 1` keeps the slab identically zero for all future ticks `t + u`. -/
theorem slab_extinction_persists (J L₁ L₂ : Nat → Bool) (r t : Nat)
    (heast : ∀ u : Nat, srow J L₁ (t + u) (r + 1) = srow J L₂ (t + u) (r + 1))
    (hz : slabZero J L₁ L₂ r t) :
    ∀ u : Nat, slabZero J L₁ L₂ r (t + u)
  | 0 => by simpa using hz
  | u + 1 => by
    rw [show t + (u + 1) = (t + u) + 1 by omega]
    exact slab_extinction_step J L₁ L₂ r (t + u)
      (slab_extinction_persists J L₁ L₂ r t heast hz u) (heast u)

/-- Either columns `1..r` agree at tick `t`, or there is a unique least column `1 ≤ k ≤ r` where they differ. -/
theorem slab_front_exists_unique (J L₁ L₂ : Nat → Bool) (r t : Nat)
    (hact : ∃ k : Nat, 1 ≤ k ∧ k ≤ r ∧ xorSilentDefect J L₁ L₂ k t = true) :
    ∃ k : Nat, IsSlabFront J L₁ L₂ r t k ∧
      ∀ k' : Nat, IsSlabFront J L₁ L₂ r t k' → k' = k := by
  have hscan : ∀ m : Nat, m ≤ r →
      (∀ j : Nat, 1 ≤ j → j ≤ r - m → xorSilentDefect J L₁ L₂ j t = false) →
      (∃ k : Nat, r - m < k ∧ k ≤ r ∧ xorSilentDefect J L₁ L₂ k t = true) →
      ∃ k : Nat, IsSlabFront J L₁ L₂ r t k := by
    intro m
    induction m with
    | zero =>
      intro _ _ ⟨k, hgt, hle, _⟩
      omega
    | succ m ih =>
      intro hmr hcl ⟨k₀, hgt, hle, ht⟩
      let c := r - (m + 1) + 1
      by_cases hc_on : xorSilentDefect J L₁ L₂ c t = true
      · refine ⟨c, by dsimp [c]; omega, by dsimp [c]; omega,
          fun j hj1 hjlt => hcl j hj1 (by dsimp [c] at hjlt; omega), hc_on⟩
      · have hcl' : ∀ j : Nat, 1 ≤ j → j ≤ r - m → xorSilentDefect J L₁ L₂ j t = false := by
          intro j hj1 hjle
          by_cases hje : j = c
          · subst hje
            cases hs : xorSilentDefect J L₁ L₂ c t
            · rfl
            · exact absurd hs hc_on
          · exact hcl j hj1 (by dsimp [c] at hje; omega)
        have hne : k₀ ≠ c := fun he => by subst he; exact hc_on ht
        exact ih (by omega) hcl' ⟨k₀, by dsimp [c] at hne; omega, hle, ht⟩
  obtain ⟨k₀, hk1, hkr, hkt⟩ := hact
  obtain ⟨k, hfk⟩ := hscan r (Nat.le_refl r) (fun j hj1 hj0 => by omega)
    ⟨k₀, by omega, hkr, hkt⟩
  refine ⟨k, hfk, fun k' hfk' => ?_⟩
  rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
  · have hz := hfk.2.2.1 k' hfk'.1 hlt
    rw [hfk'.2.2.2] at hz; cases hz
  · exact heq
  · have hz := hfk'.2.2.1 k hfk.1 hgt
    rw [hfk.2.2.2] at hz; cases hz

/-- Unlike the eastern boundary `r` (which can alternate with `r - 1`), the westernmost active front
`k` of `[1..r]` either sits at `k = 1` (`δ_1(t) = true`) or strictly decreases to `k - 1` at `t + 1`. -/
theorem slab_front_step_or_depth_one (J L₁ L₂ : Nat → Bool) (r t k : Nat)
    (hf : IsSlabFront J L₁ L₂ r t k) :
    (k = 1 ∧ xorSilentDefect J L₁ L₂ 1 t = true) ∨
    (2 ≤ k ∧ IsSlabFront J L₁ L₂ r (t + 1) (k - 1)) := by
  obtain ⟨hk1, hkr, hlt, hkt⟩ := hf
  by_cases hk_eq1 : k = 1
  · subst hk_eq1; exact Or.inl ⟨rfl, hkt⟩
  · right
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro j hj1 hjlt
      by_cases hj_one : j = 1
      · subst hj_one
        have e1 := (xor_eq_false_iff_eq _ _).1 (hlt 1 (Nat.le_refl 1) (by omega))
        have e2 := (xor_eq_false_iff_eq _ _).1 (hlt 2 (by decide) (by omega))
        unfold xorSilentDefect
        rw [srow_succ_one, srow_succ_one, e1, e2, Bool.xor_self]
      · have hj2 : 2 ≤ j := by omega
        have eup := (xor_eq_false_iff_eq _ _).1 (hlt (j + 1) (by omega) (by omega))
        have ecr := (xor_eq_false_iff_eq _ _).1 (hlt j hj1 (by omega))
        have edn := (xor_eq_false_iff_eq _ _).1 (hlt (j - 1) (by omega) (by omega))
        unfold xorSilentDefect
        rw [srow_succ_ge_two J L₁ t j hj2, srow_succ_ge_two J L₂ t j hj2,
            eup, ecr, edn, Bool.xor_self]
    · by_cases hk2 : k = 2
      · subst hk2
        have e1 := (xor_eq_false_iff_eq _ _).1 (hlt 1 (Nat.le_refl 1) (by decide))
        show xorSilentDefect J L₁ L₂ 1 (t + 1) = true
        unfold xorSilentDefect at hkt ⊢
        rw [srow_succ_one, srow_succ_one, e1]
        revert hkt
        cases srow J L₁ t 2 <;> cases srow J L₂ t 2 <;> cases (xor (srow J L₂ t 1) (J t)) <;> decide
      · have hkm1 : 2 ≤ k - 1 := by omega
        have ecr := (xor_eq_false_iff_eq _ _).1 (hlt (k - 1) (by omega) (by omega))
        have edn := (xor_eq_false_iff_eq _ _).1 (hlt (k - 2) (by omega) (by omega))
        unfold xorSilentDefect at hkt ⊢
        rw [srow_succ_ge_two J L₁ t (k - 1) hkm1, srow_succ_ge_two J L₂ t (k - 1) hkm1,
            show (k - 1) + 1 = k by omega, show (k - 1) - 1 = k - 2 by omega, ecr, edn]
        revert hkt
        cases srow J L₁ t k <;> cases srow J L₂ t k <;>
          cases (srow J L₂ t (k - 1) || srow J L₂ t (k - 2)) <;> decide

/-- If `δ_1(t + i) = false` for `r` consecutive ticks `0 ≤ i < r`, then the entire `r`-column slab
`[1..r]` vanishes at tick `t` (even without assuming eastern agreement at `r + 1`). -/
theorem slab_zero_of_depth_one_clear_window (J L₁ L₂ : Nat → Bool) (r t : Nat)
    (hwin : ∀ i : Nat, i < r → xorSilentDefect J L₁ L₂ 1 (t + i) = false) :
    slabZero J L₁ L₂ r t := by
  intro k hk1 hkr
  cases hsd : xorSilentDefect J L₁ L₂ k t
  · rfl
  · exfalso
    obtain ⟨kf, ⟨hkf1, hkfr, hlt, hkt⟩, _⟩ := slab_front_exists_unique J L₁ L₂ r t ⟨k, hk1, hkr, hsd⟩
    have hd1 := shallowest_defect_reaches_depth_one J L₁ L₂ kf hkf1 t hlt hkt
    rw [hwin (kf - 1) (by omega)] at hd1
    cases hd1

/-- Under eastern agreement at column `r + 1`, `r` consecutive ticks with `δ_1 = false` permanently
clears the entire `[1..r]` slab for all future ticks `t + u`. -/
theorem slab_permanent_extinction_of_depth_one_gap (J L₁ L₂ : Nat → Bool) (r t : Nat)
    (heast : ∀ u : Nat, srow J L₁ (t + u) (r + 1) = srow J L₂ (t + u) (r + 1))
    (hwin : ∀ i : Nat, i < r → xorSilentDefect J L₁ L₂ 1 (t + i) = false) :
    ∀ u : Nat, slabZero J L₁ L₂ r (t + u) :=
  slab_extinction_persists J L₁ L₂ r t heast (slab_zero_of_depth_one_clear_window J L₁ L₂ r t hwin)

/-- In any silent slab `[1..r]` (eastern agreement at `r + 1`) that is non-zero at some tick `t + u`,
every `r`-tick window `[t, t + r)` contains at least one active depth-1 defect `δ_1(t + i) = true`. -/
theorem slab_depth_one_gap_bound (J L₁ L₂ : Nat → Bool) (r t u : Nat)
    (heast : ∀ v : Nat, srow J L₁ (t + v) (r + 1) = srow J L₂ (t + v) (r + 1))
    (hact : ∃ k : Nat, 1 ≤ k ∧ k ≤ r ∧ xorSilentDefect J L₁ L₂ k (t + u) = true) :
    ∃ i : Nat, i < r ∧ xorSilentDefect J L₁ L₂ 1 (t + i) = true := by
  refine Classical.byContradiction fun hno => ?_
  have hwin : ∀ i : Nat, i < r → xorSilentDefect J L₁ L₂ 1 (t + i) = false := by
    intro i hi
    cases hs : xorSilentDefect J L₁ L₂ 1 (t + i)
    · rfl
    · exact absurd ⟨i, hi, hs⟩ hno
  obtain ⟨k, hk1, hkr, hkt⟩ := hact
  have hz := slab_permanent_extinction_of_depth_one_gap J L₁ L₂ r t heast hwin u k hk1 hkr
  rw [hkt] at hz; cases hz

/-- On any period-`P` skeleton with a single free phase `φ₀ < P`, agreement of just `W` consecutive
free bits (`r < P * (W + 1)`, i.e. `W ≥ ⌊r / P⌋`) creates `P * (W + 1) - 1 ≥ r` consecutive
depth-1 clear ticks and permanently clears the `[1..r]` silent slab. -/
theorem slab_periodic_free_window_extinction (P φ₀ : Nat) (J L₁ L₂ : Nat → Bool) (r m₀ W : Nat)
    (hP : 1 ≤ P) (_hφ : φ₀ < P) (hanchor : P - 1 ≤ P * m₀ + φ₀) (hr : r < P * (W + 1))
    (hfixed : ∀ τ : Nat, τ % P ≠ φ₀ → xorSilentDefect J L₁ L₂ 1 τ = false)
    (heast : ∀ u : Nat,
      srow J L₁ ((P * m₀ + φ₀ - (P - 1)) + u) (r + 1) =
        srow J L₂ ((P * m₀ + φ₀ - (P - 1)) + u) (r + 1))
    (hfree : ∀ j : Nat, j < W →
      xorSilentDefect J L₁ L₂ 1 (P * (m₀ + j) + φ₀) = false) :
    ∀ u : Nat, slabZero J L₁ L₂ r ((P * m₀ + φ₀ - (P - 1)) + u) := by
  let t₀ := P * m₀ + φ₀ - (P - 1)
  refine slab_permanent_extinction_of_depth_one_gap J L₁ L₂ r t₀ heast (fun i hi => ?_)
  by_cases hph : (t₀ + i) % P = φ₀
  · let q := (t₀ + i) / P
    have hdiv : t₀ + i = P * q + φ₀ := by
      have := (Nat.div_add_mod (t₀ + i) P).symm
      rwa [hph] at this
    have hqm : m₀ ≤ q := by
      refine Classical.byContradiction fun hlt => ?_
      have hle : P * q + P ≤ P * m₀ := by
        have : q + 1 ≤ m₀ := by omega
        have := Nat.mul_le_mul_left P this
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      dsimp [t₀] at hdiv; omega
    have hqhi : q < m₀ + W := by
      refine Classical.byContradiction fun hge => ?_
      have hle : P * (m₀ + W) ≤ P * q := Nat.mul_le_mul_left P (by omega)
      have hmul : P * (m₀ + W) = P * m₀ + P * W := Nat.mul_add P m₀ W
      have hrw : P * (W + 1) = P * W + P := by rw [Nat.mul_add, Nat.mul_one]
      dsimp [t₀] at hdiv; omega
    have hj : q - m₀ < W := by omega
    have hf := hfree (q - m₀) hj
    rwa [show m₀ + (q - m₀) = q by omega, ← hdiv] at hf
  · exact hfixed (t₀ + i) hph

/-- For any XOR boundary input `J` (including multi-free-bit drivers), if two histories emit the same
adjacent column pair `(c_d, c_{d+1})` from tick `t₀` onward and agree on `c_1` across the
`(d - 1)`-tick burn-in window `[t₀, t₀ + d - 1)`, then every column `k ≥ 1` agrees for all `t ≥ t₀`. -/
theorem slab_two_sided_uniqueness (J L₁ L₂ : Nat → Bool) (d t₀ : Nat) (hd : 1 ≤ d)
    (hobs : ∀ u : Nat,
      srow J L₁ (t₀ + u) d = srow J L₂ (t₀ + u) d ∧
      srow J L₁ (t₀ + u) (d + 1) = srow J L₂ (t₀ + u) (d + 1))
    (hburn : ∀ i : Nat, i < d - 1 → srow J L₁ (t₀ + i) 1 = srow J L₂ (t₀ + i) 1) :
    ∀ u k : Nat, 1 ≤ k → srow J L₁ (t₀ + u) k = srow J L₂ (t₀ + u) k := by
  have heast : ∀ u : Nat, srow J L₁ (t₀ + u) ((d - 1) + 1) = srow J L₂ (t₀ + u) ((d - 1) + 1) := by
    intro u; rw [show (d - 1) + 1 = d by omega]; exact (hobs u).1
  have hwin : ∀ i : Nat, i < d - 1 → xorSilentDefect J L₁ L₂ 1 (t₀ + i) = false := by
    intro i hi; unfold xorSilentDefect; rw [hburn i hi, Bool.xor_self]
  have hslab := slab_permanent_extinction_of_depth_one_gap J L₁ L₂ (d - 1) t₀ heast hwin
  intro u k hk1
  by_cases hlt : k ≤ d - 1
  · exact (xor_eq_false_iff_eq _ _).1 (hslab u k hk1 hlt)
  · have hge := xor_agree_deeper_of_adjacent_agree J L₁ L₂ (t₀ + u) (k - d + 1) d
      (fun i _ => by rw [show (t₀ + u) + i = t₀ + (u + i) by omega]; exact hobs (u + i))
      (k - d) 0 (by omega)
    rw [Nat.add_zero, show d + (k - d) = k by omega] at hge
    exact hge.1

/-- On any period-`P` skeleton with one free phase `φ₀ < P`, agreeing on `(c_d, c_{d+1})` from
`t₀ = P * m₀ + φ₀ - (P - 1)` onward and on `W` consecutive free bits (`d ≤ P * (W + 1)`) forces
every bulk column `k ≥ 1` (and every subsequent free bit) to agree for all `t ≥ t₀`. -/
theorem slab_periodic_two_sided_uniqueness (P φ₀ : Nat) (J L₁ L₂ : Nat → Bool) (d m₀ W : Nat)
    (hP : 1 ≤ P) (hφ : φ₀ < P) (hanchor : P - 1 ≤ P * m₀ + φ₀) (hd : 1 ≤ d) (hdW : d ≤ P * (W + 1))
    (hfixed : ∀ τ : Nat, τ % P ≠ φ₀ → xorSilentDefect J L₁ L₂ 1 τ = false)
    (hobs : ∀ u : Nat,
      srow J L₁ ((P * m₀ + φ₀ - (P - 1)) + u) d =
        srow J L₂ ((P * m₀ + φ₀ - (P - 1)) + u) d ∧
      srow J L₁ ((P * m₀ + φ₀ - (P - 1)) + u) (d + 1) =
        srow J L₂ ((P * m₀ + φ₀ - (P - 1)) + u) (d + 1))
    (hfree : ∀ j : Nat, j < W →
      xorSilentDefect J L₁ L₂ 1 (P * (m₀ + j) + φ₀) = false) :
    ∀ u k : Nat, 1 ≤ k →
      srow J L₁ ((P * m₀ + φ₀ - (P - 1)) + u) k =
        srow J L₂ ((P * m₀ + φ₀ - (P - 1)) + u) k := by
  let t₀ := P * m₀ + φ₀ - (P - 1)
  have heast : ∀ u : Nat, srow J L₁ (t₀ + u) ((d - 1) + 1) = srow J L₂ (t₀ + u) ((d - 1) + 1) := by
    intro u; rw [show (d - 1) + 1 = d by omega]; exact (hobs u).1
  have hslab := slab_periodic_free_window_extinction P φ₀ J L₁ L₂ (d - 1) m₀ W hP hφ hanchor
    (by omega) hfixed heast hfree
  intro u k hk1
  by_cases hlt : k ≤ d - 1
  · exact (xor_eq_false_iff_eq _ _).1 (hslab u k hk1 hlt)
  · have hge := xor_agree_deeper_of_adjacent_agree J L₁ L₂ (t₀ + u) (k - d + 1) d
      (fun i _ => by rw [show (t₀ + u) + i = t₀ + (u + i) by omega]; exact hobs (u + i))
      (k - d) 0 (by omega)
    rw [Nat.add_zero, show d + (k - d) = k by omega] at hge
    exact hge.1

/-- At the final active tick `t` before a silent slab `[1..r]` (`r ≥ 2`) clears (`slabZero` at
`t + 1`), both boundary columns `1` and `2` carry active defects (`δ_1(t) = δ_2(t) = true`). -/
theorem slab_extinction_requires_boundary_defect_pair (J L₁ L₂ : Nat → Bool) (r t : Nat) (hr : 2 ≤ r)
    (_heast : srow J L₁ t (r + 1) = srow J L₂ t (r + 1))
    (hact : ∃ k : Nat, 1 ≤ k ∧ k ≤ r ∧ xorSilentDefect J L₁ L₂ k t = true)
    (hnext : slabZero J L₁ L₂ r (t + 1)) :
    xorSilentDefect J L₁ L₂ 1 t = true ∧ xorSilentDefect J L₁ L₂ 2 t = true := by
  obtain ⟨kf, hfk, _⟩ := slab_front_exists_unique J L₁ L₂ r t hact
  rcases slab_front_step_or_depth_one J L₁ L₂ r t kf hfk with ⟨_, hd1⟩ | ⟨_, hfn⟩
  · refine ⟨hd1, ?_⟩
    have hz1 := hnext 1 (Nat.le_refl 1) (by omega)
    unfold xorSilentDefect at hd1 hz1 ⊢
    rw [srow_succ_one, srow_succ_one] at hz1
    revert hd1 hz1
    cases srow J L₁ t 2 <;> cases srow J L₂ t 2 <;>
      cases srow J L₁ t 1 <;> cases srow J L₂ t 1 <;> cases J t <;> decide
  · exfalso
    have hz := hnext (kf - 1) hfn.1 hfn.2.1
    rw [hfn.2.2.2] at hz; cases hz

end Ruliology.CellularAutomata.Rule30XorBoundaryDefectSlabs
