module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions
public import Ruliology.CellularAutomata.Rule30PeriodThreeBlockObservables
public import Ruliology.CellularAutomata.Rule30XorBoundaryLeftHalf
public import Ruliology.CellularAutomata.Rule30XorBoundaryDefectSlabs
public import Ruliology.CellularAutomata.Rule30XorBoundaryBasinCollapse
public import Ruliology.CellularAutomata.Rule30PeriodFourEtherCoreAndRelays

/-!
# Six-Bit Period-Three Observation Pair Systems, Shift-Graph Projection, and Causal-Cone Bi-Peeling Depth-Descent

1. Infinite-Family Period-3 Six-Bit Block-Pair Systems and Shift-Graph Projection (`∀ S, ∀ d ≥ 1`):
   - `obsCode3`, `J001`, `bareStream`, `obs001`, `obs011`, `obs011Red`, `system001`, `system011`:
     exact `6`-bit (`64`-value) joint `(c_d, c_{d+1})` block-observation encodings and infinite-family
     `BlockPairSystem` instances for both canonical Period-3 branches `001^∞` and `011^∞`.
   - `forward_chain_of_bipeel`, `midpoint_in_bipeel`, `empty_bipeel_of_lsb_invariant`: general
     directed-graph lemmas extracting forward paths from `biPeel`, placing path midpoints inside
     `biPeel`, and lifting empty bi-peeled cores across an erased least-significant state bit
     whenever the reduced transition has no forward split.
   - `obs011_eq_obs011Red_ge_27`, `obs011Red_no_forward_split`,
     `empty_bipeel_011_of_red_ge_27`: exact `∀ d ≥ 27` reduction from width `(d + 2) / 3` on `011^∞`
     to reduced width `(d - 1) / 3`.

2. Infinite-Family Causal-Cone Depth-Descent and Cross-Center Unification (`∀ 1 ≤ d ≤ D`):
   - `empty_bipeel_001_of_deeper`, `empty_bipeel_011_of_deeper`: proves for every `1 ≤ d ≤ D` that
     an empty `biPeel` core at depth `D` forces an empty `biPeel` core at depth `d` within at most
     `2 * t_D + (D - d) + 1` rounds by splicing any shallower off-diagonal chain into two boundary
     streams and propagating `(c_d, c_{d+1})` agreement forward to `(c_D, c_{D+1})`.
   - `two_sided_001_collapse_of_deeper`, `two_sided_011_collapse_of_deeper`,
     `center_001_collapse_of_two_sided`, `center_011_collapse_of_two_sided`,
     `center_period_three_collapse_of_branches`: transfers empty top-depth bi-peeling to
     two-sided all-column collapse (without `FinSupp`) and unified Period-3 singleton cross-center
     collapse across all phases and transients.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeBiPeelDescent

open Rule30Jen (cell rule EventuallyPeriodic cell_left_edge)
open Rule30Prize (center)
open Rule30ZeroBoundary (FinSupp leftRow leftRow_fin)
open Rule30EtherThree (fits3 wordAt3 w001 w011 wordAt3_001 wordAt3_011
  colPattern001s colPattern3 fits3_001s fits3_011
  col_m1_001_skeleton col_m1_eq_not_p1_all_phases_011 normalize_period_three)
open Rule30PeriodThreeDecoderCollisions (pk pk_bit)
open Rule30PeriodThreeBlockObservables (pk_lt_pow2 bareStream)
open Rule30XorBoundaryLeftHalf (srow srow_congr srow_shift cell_eq_srow_center
  srecon shistory_eq_srecon slam srealization srecon_local
  xor_agree_deeper_of_adjacent_agree xor_agree_all_ge_of_adjacent_agree
  J011 stream011 stream011_fits3)
open Rule30XorBoundaryDefectSlabs (universal_unitriangular_no_forward_split
  lower_bit_cancels_011_ge_27)
open Rule30XorBoundaryBasinCollapse (biPeel bipeel_subset_zero
  pairEncode pairEncode_lt pairEncode_inj BlockPairSystem OffDiagSet)
open Rule30PeriodFourEtherCoreAndRelays (ShiftOffEdge all_col_agreement_of_empty_bipeel)

/-! ### Section 1: Six-Bit Period-3 Block Observations and Shift-Graph Projection -/

/-- Exact 6-bit `(c_d, c_{d+1})` 3-tick block observation code via `srecon`. -/
def obsCode3 (J a : Nat → Bool) (d : Nat) : Nat :=
  pk (fun i => if i < 3 then srecon J a d i else srecon J a (d + 1) (i - 3)) 6

theorem obsCode3_lt_64 (J a : Nat → Bool) (d : Nat) : obsCode3 J a d < 64 :=
  pk_lt_pow2 _ 6

theorem obsCode3_eq_iff (J a₁ a₂ : Nat → Bool) (d : Nat) :
    obsCode3 J a₁ d = obsCode3 J a₂ d ↔
      (∀ i : Nat, i < 3 →
        srecon J a₁ d i = srecon J a₂ d i ∧
        srecon J a₁ (d + 1) i = srecon J a₂ (d + 1) i) := by
  constructor
  · intro heq i hi
    have h1 := congrArg (fun z => z.testBit i) heq
    have h2 := congrArg (fun z => z.testBit (i + 3)) heq
    unfold obsCode3 at h1 h2
    rw [pk_bit, pk_bit] at h1 h2
    simp only [show i < 6 by omega, hi, decide_true, Bool.true_and, ↓reduceIte] at h1
    simp only [show i + 3 < 6 by omega, show ¬ (i + 3 < 3) by omega,
               decide_true, Bool.true_and, ↓reduceIte, show i + 3 - 3 = i by omega] at h2
    exact ⟨h1, h2⟩
  · intro hall
    apply Nat.eq_of_testBit_eq; intro k
    unfold obsCode3
    rw [pk_bit, pk_bit]
    by_cases hk6 : k < 6
    · by_cases hk3 : k < 3
      · simp [hk6, hk3, (hall k hk3).1]
      · simp [hk6, hk3, (hall (k - 3) (by omega)).2]
    · simp [hk6]

/-- Effective boundary driver for Period-3 `001^∞` (`J ≡ false`). -/
def J001 (_t : Nat) : Bool := false

/-- Transition observation function for Period-3 `001^∞` at depth `d`. -/
def obs001 (d w : Nat) : Nat :=
  obsCode3 J001 (bareStream (fun j => w.testBit j)) d

/-- Transition observation function for Period-3 `011^∞` at depth `d`. -/
def obs011 (d w : Nat) : Nat :=
  obsCode3 J011 (stream011 (fun j => w.testBit j)) d

/-- Reduced (`u_0`-erased) transition observation function for Period-3 `011^∞` (`d ≥ 27`). -/
def obs011Red (d w : Nat) : Nat :=
  obsCode3 J011 (stream011 (fun j => if j = 0 then false else w.testBit (j - 1))) d

private theorem srecon_shift3 (J a₁ a₂ : Nat → Bool) (hJ : ∀ t, J (t + 3) = J t) :
    ∀ k m i : Nat,
      (∀ s : Nat, s < k → a₁ (3 * m + i + s) = a₂ (i + s)) →
      srecon J a₁ k (3 * m + i) = srecon J a₂ k i
  | 0, _, _, _ => rfl
  | 1, m, i, ha => by simpa [srecon] using ha 0 (by decide)
  | 2, m, i, ha => by
    have hJ_mul : ∀ n u : Nat, J (3 * n + u) = J u := by
      intro n; induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        rw [show 3 * (n + 1) + u = (3 * n + u) + 3 by omega, hJ _, ih u]
    have e0 := ha 0 (by decide); rw [Nat.add_zero, Nat.add_zero] at e0
    have e1 := ha 1 (by decide)
    simp only [srecon, e1, e0, hJ_mul m i]
  | k + 3, m, i, ha => by
    unfold srecon
    rw [show (3 * m + i) + 1 = 3 * m + (i + 1) by omega,
        srecon_shift3 J a₁ a₂ hJ (k + 2) m (i + 1) (fun s hs => by
          have := ha (s + 1) (by omega)
          rwa [show 3 * m + i + (s + 1) = 3 * m + (i + 1) + s by omega,
               show i + (s + 1) = (i + 1) + s by omega] at this),
        srecon_shift3 J a₁ a₂ hJ (k + 2) m i (fun s hs => ha s (by omega)),
        srecon_shift3 J a₁ a₂ hJ (k + 1) m i (fun s hs => ha s (by omega))]

private theorem pk_mod_pow2_succ (f : Nat → Bool) (S : Nat) :
    pk f (S + 1) % (2 ^ S) = pk f S := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, pk_bit, pk_bit]
  by_cases hi : i < S
  · simp [hi, show i < S + 1 by omega]
  · simp [hi]

private theorem pk_div_two_succ (f : Nat → Bool) (S : Nat) :
    pk f (S + 1) / 2 = pk (fun j => f (j + 1)) S := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, pk_bit, pk_bit, Nat.add_comm 1 i]
  by_cases hi : i < S
  · simp [hi, show i + 1 < S + 1 by omega]
  · simp [hi, show ¬ (i + 1 < S + 1) by omega]

private theorem pk_div_two_shift (g : Nat → Bool) (m S : Nat) :
    pk (fun j => g (m + j)) (S + 1) / 2 = pk (fun j => g (m + 1 + j)) S := by
  rw [pk_div_two_succ]
  congr 1; funext j; congr 1; omega

/-- Block-pair system for Period-3 `001^∞` at arbitrary depth `d ≥ 2`. -/
def system001 (d : Nat) (hd : 2 ≤ d) :
    BlockPairSystem J001 3 d (2 ^ ((d + 1) / 3)) where
  Admissible L := ∀ t : Nat, fits3 colPattern001s (t % 3) (srow J001 L t 1) = true
  stateAt L m := pk (fun j => srow J001 L (3 * (m + j) + 1) 1) ((d + 1) / 3)
  readLag := 0
  readout x i := if i = 1 then x.testBit 0 else decide (i = 2)
  E_off := ShiftOffEdge ((d + 1) / 3) 1 (obs001 d)
  hP := by decide
  hd := by omega
  state_lt _ _ _ := pk_lt_pow2 _ _
  readout_spec L hA m i hi := by
    rw [Nat.add_zero]
    have hf := hA (3 * m + i)
    rw [show (3 * m + i) % 3 = i by omega, fits3_001s] at hf
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [↓reduceIte, beq_iff_eq] at hf ⊢; simpa using hf
    · simp only [↓reduceIte, pk_bit, show 0 < (d + 1) / 3 by omega, decide_true,
                 Bool.true_and, Nat.add_zero]
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
                 ↓reduceIte, beq_iff_eq] at hf ⊢; simpa using hf
  diag_step L₁ L₂ m hA₁ hA₂ hst hcol := by
    let u₁ : Nat → Bool := fun k => srow J001 L₁ (3 * k + 1) 1
    let u₂ : Nat → Bool := fun k => srow J001 L₂ (3 * k + 1) 1
    have hstr : ∀ L (hA : ∀ t, fits3 colPattern001s (t % 3) (srow J001 L t 1) = true) t,
        srow J001 L t 1 = bareStream (fun k => srow J001 L (3 * k + 1) 1) t := by
      intro L hA t
      have hf := hA t
      rw [fits3_001s] at hf
      unfold bareStream
      rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with e | e | e
      · simp only [e, ↓reduceIte, beq_iff_eq] at hf; simp [e, hf]
      · simp [e, show 3 * (t / 3) + 1 = t by omega]
      · simp only [e, show (2 : Nat) ≠ 0 by decide, ↓reduceIte, beq_iff_eq] at hf; simp [e, hf]
    have hpast : ∀ s : Nat, 3 * m ≤ s → s < 3 * m + d →
        bareStream u₁ s = bareStream u₂ s := by
      intro s hlo hhi
      unfold bareStream
      by_cases h1 : s % 3 = 1
      · have hj : s / 3 - m < (d + 1) / 3 := by omega
        have hb := congrArg (fun z => z.testBit (s / 3 - m)) hst
        rw [pk_bit, pk_bit] at hb
        simp only [hj, decide_true, Bool.true_and, show m + (s / 3 - m) = s / 3 by omega] at hb
        simp [h1, u₁, u₂, hb]
      · simp [h1]
    have hrec : ∀ i : Nat, i < 3 →
        srecon J001 (bareStream u₁) (d + 1) (3 * m + i) =
        srecon J001 (bareStream u₂) (d + 1) (3 * m + i) := by
      intro i hi
      rw [← funext (hstr L₁ hA₁), ← funext (hstr L₂ hA₂),
          ← shistory_eq_srecon J001 L₁ (d + 1) (3 * m + i),
          ← shistory_eq_srecon J001 L₂ (d + 1) (3 * m + i), hcol i hi]
    have hall := universal_unitriangular_no_forward_split
      J001 (bareStream u₁) (bareStream u₂) 3 d m hpast hrec
    apply Nat.eq_of_testBit_eq; intro j
    rw [pk_bit, pk_bit]
    by_cases hj : j < (d + 1) / 3
    · simp only [hj, decide_true, Bool.true_and]
      have hs := hall (3 * (m + 1 + j) + 1) (by omega) (by omega)
      unfold bareStream at hs
      simpa [show (3 * (m + 1 + j) + 1) % 3 = 1 by omega,
             show (3 * (m + 1 + j) + 1) / 3 = m + 1 + j by omega, u₁, u₂] using hs
    · simp [hj]
  off_edge L₁ L₂ m hA₁ hA₂ hne hne_next hobs := by
    let S := (d + 1) / 3
    let w₁ := pk (fun j => srow J001 L₁ (3 * (m + j) + 1) 1) (S + 1)
    let w₂ := pk (fun j => srow J001 L₂ (3 * (m + j) + 1) 1) (S + 1)
    have hstr : ∀ L (hA : ∀ t, fits3 colPattern001s (t % 3) (srow J001 L t 1) = true)
        (w : Nat) (hw : ∀ j < S + 1, w.testBit j = srow J001 L (3 * (m + j) + 1) 1)
        (i s : Nat), i < 3 → s < d + 1 →
        srow J001 L (3 * m + i + s) 1 = bareStream (fun j => w.testBit j) (i + s) := by
      intro L hA w hw i s hi hs
      have hf := hA (3 * m + i + s)
      rw [show (3 * m + i + s) % 3 = (i + s) % 3 by omega, fits3_001s] at hf
      unfold bareStream
      rcases (by omega : (i + s) % 3 = 0 ∨ (i + s) % 3 = 1 ∨ (i + s) % 3 = 2) with e | e | e
      · simp only [e, ↓reduceIte, beq_iff_eq] at hf; simp [e, hf]
      · have hq : (i + s) / 3 < S + 1 := by dsimp [S]; omega
        simp only [e, ↓reduceIte, hw ((i + s) / 3) hq]
        congr 1; omega
      · simp only [e, show (2 : Nat) ≠ 0 by decide, ↓reduceIte, beq_iff_eq] at hf; simp [e, hf]
    have hw₁_bit : ∀ j < S + 1, w₁.testBit j = srow J001 L₁ (3 * (m + j) + 1) 1 := fun j hj => by
      dsimp [w₁]; rw [pk_bit]; simp [hj]
    have hw₂_bit : ∀ j < S + 1, w₂.testBit j = srow J001 L₂ (3 * (m + j) + 1) 1 := fun j hj => by
      dsimp [w₂]; rw [pk_bit]; simp [hj]
    have hmod₁ : w₁ % 2 ^ S = pk (fun j => srow J001 L₁ (3 * (m + j) + 1) 1) S :=
      pk_mod_pow2_succ _ S
    have hmod₂ : w₂ % 2 ^ S = pk (fun j => srow J001 L₂ (3 * (m + j) + 1) 1) S :=
      pk_mod_pow2_succ _ S
    have hdiv₁ : w₁ / 2 = pk (fun j => srow J001 L₁ (3 * (m + 1 + j) + 1) 1) S :=
      pk_div_two_shift (fun k => srow J001 L₁ (3 * k + 1) 1) m S
    have hdiv₂ : w₂ / 2 = pk (fun j => srow J001 L₂ (3 * (m + 1 + j) + 1) 1) S :=
      pk_div_two_shift (fun k => srow J001 L₂ (3 * k + 1) 1) m S
    refine ⟨w₁, w₂, pk_lt_pow2 _ _, pk_lt_pow2 _ _,
      by rw [hmod₁, hmod₂]; exact hne,
      by show w₁ / 2 ≠ w₂ / 2; rw [hdiv₁, hdiv₂]; exact hne_next,
      ?_, by rw [hmod₁, hmod₂], by show _ = pairEncode _ (w₁ / 2) (w₂ / 2); rw [hdiv₁, hdiv₂]⟩
    unfold obs001
    refine (obsCode3_eq_iff _ _ _ d).2 fun i hi => ?_
    have eq1_d := srecon_shift3 J001 (fun t => srow J001 L₁ t 1)
      (bareStream (fun j => w₁.testBit j)) (fun _ => rfl) d m i
      (fun s hs => hstr L₁ hA₁ w₁ hw₁_bit i s hi (by omega))
    have eq2_d := srecon_shift3 J001 (fun t => srow J001 L₂ t 1)
      (bareStream (fun j => w₂.testBit j)) (fun _ => rfl) d m i
      (fun s hs => hstr L₂ hA₂ w₂ hw₂_bit i s hi (by omega))
    have eq1_d1 := srecon_shift3 J001 (fun t => srow J001 L₁ t 1)
      (bareStream (fun j => w₁.testBit j)) (fun _ => rfl) (d + 1) m i
      (fun s hs => hstr L₁ hA₁ w₁ hw₁_bit i s hi hs)
    have eq2_d1 := srecon_shift3 J001 (fun t => srow J001 L₂ t 1)
      (bareStream (fun j => w₂.testBit j)) (fun _ => rfl) (d + 1) m i
      (fun s hs => hstr L₂ hA₂ w₂ hw₂_bit i s hi hs)
    rw [← eq1_d, ← eq2_d, ← eq1_d1, ← eq2_d1,
        ← shistory_eq_srecon J001 L₁ d (3 * m + i),
        ← shistory_eq_srecon J001 L₂ d (3 * m + i),
        ← shistory_eq_srecon J001 L₁ (d + 1) (3 * m + i),
        ← shistory_eq_srecon J001 L₂ (d + 1) (3 * m + i)]
    exact hobs i hi

/-- Block-pair system for Period-3 `011^∞` at arbitrary depth `d ≥ 1`. -/
def system011 (d : Nat) (hd : 1 ≤ d) :
    BlockPairSystem J011 3 d (2 ^ ((d + 2) / 3)) where
  Admissible L := ∀ t : Nat, fits3 (colPattern3 w011) (t % 3) (srow J011 L t 1) = true
  stateAt L m := pk (fun j => srow J011 L (3 * (m + j)) 1) ((d + 2) / 3)
  readLag := 0
  readout x i := if i = 0 then x.testBit 0 else decide (i = 2)
  E_off := ShiftOffEdge ((d + 2) / 3) 1 (obs011 d)
  hP := by decide
  hd := hd
  state_lt _ _ _ := pk_lt_pow2 _ _
  readout_spec L hA m i hi := by
    rw [Nat.add_zero]
    have hf := hA (3 * m + i)
    rw [show (3 * m + i) % 3 = i by omega, fits3_011] at hf
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [↓reduceIte, pk_bit, show 0 < (d + 2) / 3 by omega, decide_true,
                 Bool.true_and, Nat.add_zero]
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, beq_iff_eq] at hf ⊢; simpa using hf
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
                 ↓reduceIte, beq_iff_eq] at hf ⊢; simpa using hf
  diag_step L₁ L₂ m hA₁ hA₂ hst hcol := by
    let u₁ : Nat → Bool := fun k => srow J011 L₁ (3 * k) 1
    let u₂ : Nat → Bool := fun k => srow J011 L₂ (3 * k) 1
    have hstr : ∀ L (hA : ∀ t, fits3 (colPattern3 w011) (t % 3) (srow J011 L t 1) = true) t,
        srow J011 L t 1 = stream011 (fun k => srow J011 L (3 * k) 1) t := by
      intro L hA t
      have hf := hA t
      rw [fits3_011] at hf
      unfold stream011
      rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with e | e | e
      · simp [e, show 3 * (t / 3) = t by omega]
      · simp only [e, ↓reduceIte, beq_iff_eq] at hf; simp [e, hf]
      · simp only [e, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, beq_iff_eq] at hf; simp [e, hf]
    have hpast : ∀ s : Nat, 3 * m ≤ s → s < 3 * m + d →
        stream011 u₁ s = stream011 u₂ s := by
      intro s hlo hhi
      unfold stream011
      by_cases h0 : s % 3 = 0
      · have hj : s / 3 - m < (d + 2) / 3 := by omega
        have hb := congrArg (fun z => z.testBit (s / 3 - m)) hst
        rw [pk_bit, pk_bit] at hb
        simp only [hj, decide_true, Bool.true_and, show m + (s / 3 - m) = s / 3 by omega] at hb
        simp [h0, u₁, u₂, hb]
      · simp [h0]
    have hrec : ∀ i : Nat, i < 3 →
        srecon J011 (stream011 u₁) (d + 1) (3 * m + i) =
        srecon J011 (stream011 u₂) (d + 1) (3 * m + i) := by
      intro i hi
      rw [← funext (hstr L₁ hA₁), ← funext (hstr L₂ hA₂),
          ← shistory_eq_srecon J011 L₁ (d + 1) (3 * m + i),
          ← shistory_eq_srecon J011 L₂ (d + 1) (3 * m + i), hcol i hi]
    have hall := universal_unitriangular_no_forward_split
      J011 (stream011 u₁) (stream011 u₂) 3 d m hpast hrec
    apply Nat.eq_of_testBit_eq; intro j
    rw [pk_bit, pk_bit]
    by_cases hj : j < (d + 2) / 3
    · simp only [hj, decide_true, Bool.true_and]
      have hs := hall (3 * (m + 1 + j)) (by omega) (by omega)
      unfold stream011 at hs
      simpa [show (3 * (m + 1 + j)) % 3 = 0 by omega,
             show (3 * (m + 1 + j)) / 3 = m + 1 + j by omega, u₁, u₂] using hs
    · simp [hj]
  off_edge L₁ L₂ m hA₁ hA₂ hne hne_next hobs := by
    let S := (d + 2) / 3
    let w₁ := pk (fun j => srow J011 L₁ (3 * (m + j)) 1) (S + 1)
    let w₂ := pk (fun j => srow J011 L₂ (3 * (m + j)) 1) (S + 1)
    have hJ3 : ∀ t, J011 (t + 3) = J011 t := fun t => by
      unfold J011; simp [show (t + 3) % 3 = t % 3 by omega]
    have hstr : ∀ L (hA : ∀ t, fits3 (colPattern3 w011) (t % 3) (srow J011 L t 1) = true)
        (w : Nat) (hw : ∀ j < S + 1, w.testBit j = srow J011 L (3 * (m + j)) 1)
        (i s : Nat), i < 3 → s < d + 1 →
        srow J011 L (3 * m + i + s) 1 = stream011 (fun j => w.testBit j) (i + s) := by
      intro L hA w hw i s hi hs
      have hf := hA (3 * m + i + s)
      rw [show (3 * m + i + s) % 3 = (i + s) % 3 by omega, fits3_011] at hf
      unfold stream011
      rcases (by omega : (i + s) % 3 = 0 ∨ (i + s) % 3 = 1 ∨ (i + s) % 3 = 2) with e | e | e
      · have hq : (i + s) / 3 < S + 1 := by dsimp [S]; omega
        simp only [e, ↓reduceIte, hw ((i + s) / 3) hq]
        congr 1; omega
      · simp only [e, ↓reduceIte, beq_iff_eq] at hf; simp [e, hf]
      · simp only [e, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, beq_iff_eq] at hf; simp [e, hf]
    have hw₁_bit : ∀ j < S + 1, w₁.testBit j = srow J011 L₁ (3 * (m + j)) 1 := fun j hj => by
      dsimp [w₁]; rw [pk_bit]; simp [hj]
    have hw₂_bit : ∀ j < S + 1, w₂.testBit j = srow J011 L₂ (3 * (m + j)) 1 := fun j hj => by
      dsimp [w₂]; rw [pk_bit]; simp [hj]
    have hmod₁ : w₁ % 2 ^ S = pk (fun j => srow J011 L₁ (3 * (m + j)) 1) S :=
      pk_mod_pow2_succ _ S
    have hmod₂ : w₂ % 2 ^ S = pk (fun j => srow J011 L₂ (3 * (m + j)) 1) S :=
      pk_mod_pow2_succ _ S
    have hdiv₁ : w₁ / 2 = pk (fun j => srow J011 L₁ (3 * (m + 1 + j)) 1) S :=
      pk_div_two_shift (fun k => srow J011 L₁ (3 * k) 1) m S
    have hdiv₂ : w₂ / 2 = pk (fun j => srow J011 L₂ (3 * (m + 1 + j)) 1) S :=
      pk_div_two_shift (fun k => srow J011 L₂ (3 * k) 1) m S
    refine ⟨w₁, w₂, pk_lt_pow2 _ _, pk_lt_pow2 _ _,
      by rw [hmod₁, hmod₂]; exact hne,
      by show w₁ / 2 ≠ w₂ / 2; rw [hdiv₁, hdiv₂]; exact hne_next,
      ?_, by rw [hmod₁, hmod₂], by show _ = pairEncode _ (w₁ / 2) (w₂ / 2); rw [hdiv₁, hdiv₂]⟩
    unfold obs011
    refine (obsCode3_eq_iff _ _ _ d).2 fun i hi => ?_
    have eq1_d := srecon_shift3 J011 (fun t => srow J011 L₁ t 1)
      (stream011 (fun j => w₁.testBit j)) hJ3 d m i
      (fun s hs => hstr L₁ hA₁ w₁ hw₁_bit i s hi (by omega))
    have eq2_d := srecon_shift3 J011 (fun t => srow J011 L₂ t 1)
      (stream011 (fun j => w₂.testBit j)) hJ3 d m i
      (fun s hs => hstr L₂ hA₂ w₂ hw₂_bit i s hi (by omega))
    have eq1_d1 := srecon_shift3 J011 (fun t => srow J011 L₁ t 1)
      (stream011 (fun j => w₁.testBit j)) hJ3 (d + 1) m i
      (fun s hs => hstr L₁ hA₁ w₁ hw₁_bit i s hi hs)
    have eq2_d1 := srecon_shift3 J011 (fun t => srow J011 L₂ t 1)
      (stream011 (fun j => w₂.testBit j)) hJ3 (d + 1) m i
      (fun s hs => hstr L₂ hA₂ w₂ hw₂_bit i s hi hs)
    rw [← eq1_d, ← eq2_d, ← eq1_d1, ← eq2_d1,
        ← shistory_eq_srecon J011 L₁ d (3 * m + i),
        ← shistory_eq_srecon J011 L₂ d (3 * m + i),
        ← shistory_eq_srecon J011 L₁ (d + 1) (3 * m + i),
        ← shistory_eq_srecon J011 L₂ (d + 1) (3 * m + i)]
    exact hobs i hi

/-- Extracts a forward path of length `T` in `(V₀, E)` starting at any vertex `z₀ ∈ biPeel V₀ E T`. -/
theorem forward_chain_of_bipeel {V₀ : Nat → Prop} {E : Nat → Nat → Prop} :
    ∀ (T : Nat) {z₀ : Nat}, biPeel V₀ E T z₀ →
      ∃ z : Nat → Nat, z 0 = z₀ ∧
        (∀ m : Nat, m ≤ T → V₀ (z m)) ∧
        (∀ m : Nat, m < T → E (z m) (z (m + 1)))
  | 0, z₀, hz =>
    ⟨fun _ => z₀, rfl, fun _ _ => hz, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | T + 1, z₀, hz => by
    obtain ⟨hz_cur, _, w, hw, he⟩ := hz
    obtain ⟨z', hz'0, hV', hE'⟩ := forward_chain_of_bipeel T hw
    refine ⟨fun m => match m with | 0 => z₀ | m + 1 => z' m, rfl, ?_, ?_⟩
    · intro m hm
      cases m with
      | zero => exact bipeel_subset_zero hz_cur
      | succ m => exact hV' m (by omega)
    · intro m hm
      cases m with
      | zero => dsimp only; rw [hz'0]; exact he
      | succ m => exact hE' m (by omega)

/-- The midpoint `Z k` of any directed path `Z 0 → Z 1 → ... → Z (2 * k)` in `(V₀, E)` lies in
`biPeel V₀ E k`. -/
theorem midpoint_in_bipeel {V₀ : Nat → Prop} {E : Nat → Nat → Prop}
    (Z : Nat → Nat) (k : Nat)
    (hV : ∀ m : Nat, m ≤ 2 * k → V₀ (Z m))
    (hE : ∀ m : Nat, m < 2 * k → E (Z m) (Z (m + 1))) :
    biPeel V₀ E k (Z k) := by
  have h_band : ∀ r : Nat, r ≤ k → ∀ i : Nat, r ≤ i → i + r ≤ 2 * k → biPeel V₀ E r (Z i) := by
    intro r
    induction r with
    | zero => intro _ i _ hi; exact hV i (by omega)
    | succ r ih =>
      intro hr i hlo hhi
      refine ⟨ih (by omega) i (by omega) (by omega),
        ⟨Z (i - 1), ih (by omega) (i - 1) (by omega) (by omega), ?_⟩,
        ⟨Z (i + 1), ih (by omega) (i + 1) (by omega) (by omega), hE i (by omega)⟩⟩
      have heq : (i - 1) + 1 = i := by omega
      simpa [heq] using hE (i - 1) (by omega)
  exact h_band k (Nat.le_refl k) k (Nat.le_refl k) (by omega)

private theorem div_two_mod_pow2 (w S : Nat) :
    (w / 2) % 2 ^ S = (w % 2 ^ (S + 1)) / 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, show (2 : Nat) = 2 ^ 1 from rfl,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases hi : i < S
  · simp [hi, show 1 + i < S + 1 by omega]
  · simp [hi, show ¬ (1 + i < S + 1) by omega]

/-- Whenever `obsFn` is invariant under flipping bit `0` on `[0, 2^(S+2))` and the reduced observation
`u ↦ obsFn (2 * u)` has no forward splits on `[0, 2^(S+1))`, an empty `t`-round bi-peeled core at
width `S` forces an empty `(2 * t + 1)`-round bi-peeled core at width `S + 1`. -/
theorem empty_bipeel_of_lsb_invariant {S t : Nat} (obsFn : Nat → Nat)
    (hinv : ∀ u : Nat, u < 2 ^ (S + 1) → obsFn (2 * u) = obsFn (2 * u + 1))
    (hunit : ∀ u₁ u₂ : Nat, u₁ < 2 ^ (S + 1) → u₂ < 2 ^ (S + 1) →
      u₁ % 2 ^ S = u₂ % 2 ^ S → obsFn (2 * u₁) = obsFn (2 * u₂) → u₁ = u₂)
    (hempty : ∀ z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ S)) (ShiftOffEdge S 1 (fun u => obsFn (2 * u))) t z) :
    ∀ Z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ (S + 1))) (ShiftOffEdge (S + 1) 1 obsFn) (2 * t + 1) Z := by
  intro Z₀ hZ₀
  obtain ⟨Z, _, hVZ, hEZ⟩ := forward_chain_of_bipeel (2 * t + 1) hZ₀
  have hobs_even : ∀ w : Nat, w < 2 ^ (S + 2) → obsFn w = obsFn (2 * (w / 2)) := by
    intro w hw
    have hu : w / 2 < 2 ^ (S + 1) := by
      have : 2 ^ (S + 2) = 2 ^ (S + 1) * 2 := by rw [Nat.pow_succ]
      omega
    rcases (by omega : w = 2 * (w / 2) ∨ w = 2 * (w / 2) + 1) with hw0 | hw1
    · exact congrArg obsFn hw0
    · rw [congrArg obsFn hw1]; exact (hinv (w / 2) hu).symm
  have hdec : ∀ m : Nat, m ≤ 2 * t + 1 →
      let X₁ := Z m / 2 ^ (S + 1)
      let X₂ := Z m % 2 ^ (S + 1)
      X₁ < 2 ^ (S + 1) ∧ X₂ < 2 ^ (S + 1) ∧ X₁ ≠ X₂ ∧
      Z m = pairEncode (2 ^ (S + 1)) X₁ X₂ := by
    intro m hm
    obtain ⟨a, b, ha, hb, hne, heq⟩ := hVZ m hm
    have hpos : 0 < 2 ^ (S + 1) := Nat.two_pow_pos (S + 1)
    have hdiv : pairEncode (2 ^ (S + 1)) a b / 2 ^ (S + 1) = a := by
      unfold pairEncode
      rw [Nat.add_comm, Nat.mul_comm a, Nat.add_mul_div_left b a hpos,
          Nat.div_eq_of_lt hb, Nat.zero_add]
    have hmod : pairEncode (2 ^ (S + 1)) a b % 2 ^ (S + 1) = b := by
      unfold pairEncode
      rw [Nat.add_comm, Nat.mul_comm a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    rw [heq]
    dsimp only
    rw [hdiv, hmod]
    exact ⟨ha, hb, hne, rfl⟩
  by_cases hhit : ∃ m : Nat, m ≤ 2 * t ∧
      (Z m / 2 ^ (S + 1)) / 2 = (Z m % 2 ^ (S + 1)) / 2
  · obtain ⟨m, hm, heq_div⟩ := hhit
    obtain ⟨hX1, hX2, _, hZm⟩ := hdec m (by omega)
    obtain ⟨hY1, hY2, hYne, hZm1⟩ := hdec (m + 1) (by omega)
    obtain ⟨W₁, W₂, hW1, hW2, _, _, hobsW, hsrcW, hdstW⟩ := hEZ m (by omega)
    rw [hZm] at hsrcW
    rw [hZm1] at hdstW
    obtain ⟨eX1, eX2⟩ := pairEncode_inj hX2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hsrcW
    have hW1_div_lt : W₁ / 2 < 2 ^ (S + 1) := by
      have : 2 ^ (S + 1 + 1) = 2 ^ (S + 1) * 2 := by rw [Nat.pow_succ]
      omega
    have hW2_div_lt : W₂ / 2 < 2 ^ (S + 1) := by
      have : 2 ^ (S + 1 + 1) = 2 ^ (S + 1) * 2 := by rw [Nat.pow_succ]
      omega
    obtain ⟨eY1, eY2⟩ := pairEncode_inj hY2
      (by show W₂ / 2 ^ 1 < 2 ^ (S + 1); simpa using hW2_div_lt) hdstW
    have hu_eq : W₁ / 2 = W₂ / 2 := by
      refine hunit (W₁ / 2) (W₂ / 2) hW1_div_lt hW2_div_lt ?_ ?_
      · rw [div_two_mod_pow2, div_two_mod_pow2, ← eX1, ← eX2, heq_div]
      · rw [← hobs_even W₁ hW1, ← hobs_even W₂ hW2, hobsW]
    apply hYne
    rw [eY1, eY2]
    simpa using hu_eq
  · have hdiv_ne : ∀ m : Nat, m ≤ 2 * t →
        (Z m / 2 ^ (S + 1)) / 2 ≠ (Z m % 2 ^ (S + 1)) / 2 :=
      fun m hm he => hhit ⟨m, hm, he⟩
    let z : Nat → Nat := fun m =>
      pairEncode (2 ^ S) ((Z m / 2 ^ (S + 1)) / 2) ((Z m % 2 ^ (S + 1)) / 2)
    have hVz : ∀ m : Nat, m ≤ 2 * t → OffDiagSet (2 ^ S) (z m) := by
      intro m hm
      obtain ⟨hX1, hX2, _, _⟩ := hdec m (by omega)
      have hp : 2 ^ (S + 1) = 2 ^ S * 2 := by rw [Nat.pow_succ]
      exact ⟨_, _, by omega, by omega, hdiv_ne m hm, rfl⟩
    have hEz : ∀ m : Nat, m < 2 * t →
        ShiftOffEdge S 1 (fun u => obsFn (2 * u)) (z m) (z (m + 1)) := by
      intro m hm
      obtain ⟨hX1, hX2, _, hZm⟩ := hdec m (by omega)
      obtain ⟨hY1, hY2, _, hZm1⟩ := hdec (m + 1) (by omega)
      obtain ⟨W₁, W₂, hW1, hW2, _, _, hobsW, hsrcW, hdstW⟩ := hEZ m (by omega)
      rw [hZm] at hsrcW
      rw [hZm1] at hdstW
      obtain ⟨eX1, eX2⟩ := pairEncode_inj hX2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hsrcW
      have hW1_div_lt : W₁ / 2 < 2 ^ (S + 1) := by
        have : 2 ^ (S + 1 + 1) = 2 ^ (S + 1) * 2 := by rw [Nat.pow_succ]
        omega
      have hW2_div_lt : W₂ / 2 < 2 ^ (S + 1) := by
        have : 2 ^ (S + 1 + 1) = 2 ^ (S + 1) * 2 := by rw [Nat.pow_succ]
        omega
      obtain ⟨eY1, eY2⟩ := pairEncode_inj hY2
        (by show W₂ / 2 ^ 1 < 2 ^ (S + 1); simpa using hW2_div_lt) hdstW
      have hmod_u1 : (W₁ / 2) % 2 ^ S = (Z m / 2 ^ (S + 1)) / 2 := by
        rw [div_two_mod_pow2, ← eX1]
      have hmod_u2 : (W₂ / 2) % 2 ^ S = (Z m % 2 ^ (S + 1)) / 2 := by
        rw [div_two_mod_pow2, ← eX2]
      have hdiv_u1 : (W₁ / 2) / 2 ^ 1 = (Z (m + 1) / 2 ^ (S + 1)) / 2 := by
        rw [eY1]
      have hdiv_u2 : (W₂ / 2) / 2 ^ 1 = (Z (m + 1) % 2 ^ (S + 1)) / 2 := by
        rw [eY2]
      refine ⟨W₁ / 2, W₂ / 2, hW1_div_lt, hW2_div_lt,
        by rw [hmod_u1, hmod_u2]; exact hdiv_ne m (by omega),
        by rw [hdiv_u1, hdiv_u2]; exact hdiv_ne (m + 1) (by omega),
        by dsimp only; rw [← hobs_even W₁ hW1, ← hobs_even W₂ hW2, hobsW],
        by dsimp [z]; rw [hmod_u1, hmod_u2],
        by dsimp [z]; rw [hdiv_u1, hdiv_u2]⟩
    exact hempty (z t) (midpoint_in_bipeel z t hVz hEz)

/-- Exact `∀ d ≥ 27` least-significant-bit invariance of `obs011 d` matching `obs011Red d`. -/
theorem obs011_eq_obs011Red_ge_27 (d : Nat) (hd : 27 ≤ d) (w : Nat) :
    obs011 d w = obs011Red d (w / 2) := by
  unfold obs011 obs011Red
  refine (obsCode3_eq_iff _ _ _ d).2 fun i _hi => ?_
  let u₁ : Nat → Bool := fun j => w.testBit j
  let u₂ : Nat → Bool := fun j => if j = 0 then false else (w / 2).testBit (j - 1)
  have htail : ∀ m : Nat, 1 ≤ m → u₁ m = u₂ m := by
    intro m hm
    dsimp [u₁, u₂]
    simp only [show m ≠ 0 by omega, ↓reduceIte]
    rw [show (2 : Nat) = 2 ^ 1 from rfl,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        show 1 + (m - 1) = m by omega]
  have hd_eq := lower_bit_cancels_011_ge_27 d hd u₁ u₂ htail i
  have hd1_eq := lower_bit_cancels_011_ge_27 (d + 1) (by omega) u₁ u₂ htail i
  rw [shistory_eq_srecon, shistory_eq_srecon,
      funext (srealization J011 (stream011 u₁)).1,
      funext (srealization J011 (stream011 u₂)).1] at hd_eq hd1_eq
  exact ⟨hd_eq, hd1_eq⟩

/-- For every `d ≥ 1`, `obs011Red d` has no forward splits. -/
theorem obs011Red_no_forward_split {d : Nat} (_hd : 1 ≤ d) {u₁ u₂ : Nat}
    (hu₁ : u₁ < 2 ^ (((d - 1) / 3) + 1)) (hu₂ : u₂ < 2 ^ (((d - 1) / 3) + 1))
    (hmod : u₁ % 2 ^ ((d - 1) / 3) = u₂ % 2 ^ ((d - 1) / 3))
    (hobs : obs011Red d u₁ = obs011Red d u₂) :
    u₁ = u₂ := by
  let S := (d - 1) / 3
  let a₁ := stream011 (fun j => if j = 0 then false else u₁.testBit (j - 1))
  let a₂ := stream011 (fun j => if j = 0 then false else u₂.testBit (j - 1))
  have hpast : ∀ s : Nat, 3 * 0 ≤ s → s < 3 * 0 + d → a₁ s = a₂ s := by
    intro s _ hhi
    dsimp [a₁, a₂]
    unfold stream011
    by_cases h0 : s % 3 = 0
    · by_cases hs0 : s / 3 = 0
      · have hs_eq : s = 0 := by omega
        subst hs_eq; rfl
      · have hq : s / 3 - 1 < (d - 1) / 3 := by omega
        have hb := congrArg (fun z => z.testBit (s / 3 - 1)) hmod
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hb
        simp only [hq, decide_true, Bool.true_and] at hb
        simp [h0, hs0, hb]
    · simp [h0]
  have hcol : ∀ i : Nat, i < 3 →
      srecon J011 a₁ (d + 1) (3 * 0 + i) = srecon J011 a₂ (d + 1) (3 * 0 + i) := by
    intro i hi
    simpa using ((obsCode3_eq_iff J011 a₁ a₂ d).1 hobs i hi).2
  have hall := universal_unitriangular_no_forward_split J011 a₁ a₂ 3 d 0 hpast hcol
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hjS : j < S
  · have hb := congrArg (fun z => z.testBit j) hmod
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hb
    simp only [show j < (d - 1) / 3 from hjS, decide_true, Bool.true_and] at hb
    exact hb
  · by_cases hj1 : j < S + 1
    · have hj_eq : j = S := by omega
      rw [hj_eq]
      have hs := hall (3 * (S + 1)) (by omega) (by dsimp [S]; omega)
      dsimp [a₁, a₂] at hs
      unfold stream011 at hs
      simpa [show (3 * (S + 1)) % 3 = 0 by omega,
             show (3 * (S + 1)) / 3 = S + 1 by omega] using hs
    · have hge : S + 1 ≤ j := by omega
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu₁ (Nat.pow_le_pow_right (by decide : 0 < 2) hge)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu₂ (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]

/-- Empty `t`-round bi-peeling of the `(d - 1) / 3`-bit reduced `011^∞` system implies empty `(2 * t + 1)`-round bi-peeling of `system011 d` for `d ≥ 27`. -/
theorem empty_bipeel_011_of_red_ge_27 {d t : Nat} (hd : 27 ≤ d)
    (hempty : ∀ z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ ((d - 1) / 3)))
          (ShiftOffEdge ((d - 1) / 3) 1 (obs011Red d)) t z) :
    ∀ Z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ ((d + 2) / 3)))
          (ShiftOffEdge ((d + 2) / 3) 1 (obs011 d)) (2 * t + 1) Z := by
  have hS : (d + 2) / 3 = (d - 1) / 3 + 1 := by omega
  have heq_fn : (fun u => obs011 d (2 * u)) = obs011Red d := by
    funext u
    rw [obs011_eq_obs011Red_ge_27 d hd (2 * u), show (2 * u) / 2 = u by omega]
  rw [hS]
  refine empty_bipeel_of_lsb_invariant (obs011 d)
    (fun u _ => by
      rw [obs011_eq_obs011Red_ge_27 d hd (2 * u),
          obs011_eq_obs011Red_ge_27 d hd (2 * u + 1),
          show (2 * u) / 2 = u by omega, show (2 * u + 1) / 2 = u by omega])
    (fun u₁ u₂ hu₁ hu₂ hmod hobs => by
      rw [obs011_eq_obs011Red_ge_27 d hd (2 * u₁),
          obs011_eq_obs011Red_ge_27 d hd (2 * u₂),
          show (2 * u₁) / 2 = u₁ by omega, show (2 * u₂) / 2 = u₂ by omega] at hobs
      exact obs011Red_no_forward_split (by omega) hu₁ hu₂ hmod hobs)
    (by rwa [heq_fn])


/-! ### Section 2: Causal-Cone Bi-Peeling Depth-Descent and Cross-Center Unification -/

private theorem empty_offDiag_one {E : Nat → Nat → Prop} {t z : Nat} :
    ¬ biPeel (OffDiagSet 1) E t z := by
  intro hz
  obtain ⟨x, y, hx, hy, hne, _⟩ := bipeel_subset_zero hz
  omega

private theorem splice_shift_chain {S T : Nat} {P_obs : Nat → Nat → Prop} (z : Nat → Nat)
    (hV : ∀ m : Nat, m ≤ T → OffDiagSet (2 ^ S) (z m))
    (hE : ∀ m : Nat, m < T → ∃ w₁ w₂ : Nat,
      w₁ < 2 ^ (S + 1) ∧ w₂ < 2 ^ (S + 1) ∧
      z m = pairEncode (2 ^ S) (w₁ % 2 ^ S) (w₂ % 2 ^ S) ∧
      z (m + 1) = pairEncode (2 ^ S) (w₁ / 2) (w₂ / 2) ∧
      P_obs w₁ w₂) :
    ∃ u₁ u₂ : Nat → Bool,
      (∀ m : Nat, m ≤ T →
        z m = pairEncode (2 ^ S)
          (pk (fun j => u₁ (m + j)) S) (pk (fun j => u₂ (m + j)) S) ∧
        pk (fun j => u₁ (m + j)) S ≠ pk (fun j => u₂ (m + j)) S) ∧
      (∀ m : Nat, m < T →
        P_obs (pk (fun j => u₁ (m + j)) (S + 1))
              (pk (fun j => u₂ (m + j)) (S + 1))) := by
  have hpos : 0 < 2 ^ S := Nat.two_pow_pos S
  let x₁ : Nat → Nat := fun m => z m / 2 ^ S
  let x₂ : Nat → Nat := fun m => z m % 2 ^ S
  have hdec : ∀ m : Nat, m ≤ T →
      x₁ m < 2 ^ S ∧ x₂ m < 2 ^ S ∧ x₁ m ≠ x₂ m ∧ z m = pairEncode (2 ^ S) (x₁ m) (x₂ m) := by
    intro m hm
    obtain ⟨a, b, ha, hb, hne, heq⟩ := hV m hm
    have hdiv : pairEncode (2 ^ S) a b / 2 ^ S = a := by
      unfold pairEncode
      rw [Nat.add_comm, Nat.mul_comm a, Nat.add_mul_div_left b a hpos,
          Nat.div_eq_of_lt hb, Nat.zero_add]
    have hmod : pairEncode (2 ^ S) a b % 2 ^ S = b := by
      unfold pairEncode
      rw [Nat.add_comm, Nat.mul_comm a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    dsimp [x₁, x₂]; rw [heq, hdiv, hmod]
    exact ⟨ha, hb, hne, rfl⟩
  let wPair : Nat → Nat × Nat := fun m =>
    if hm : m < T then
      (Classical.choose (hE m hm), Classical.choose (Classical.choose_spec (hE m hm)))
    else (0, 0)
  have hw_spec : ∀ m : Nat, m < T →
      let w₁ := (wPair m).1
      let w₂ := (wPair m).2
      w₁ < 2 ^ (S + 1) ∧ w₂ < 2 ^ (S + 1) ∧
      w₁ % 2 ^ S = x₁ m ∧ w₂ % 2 ^ S = x₂ m ∧
      w₁ / 2 = x₁ (m + 1) ∧ w₂ / 2 = x₂ (m + 1) ∧
      P_obs w₁ w₂ := by
    intro m hm
    dsimp [wPair]
    simp only [hm, ↓reduceDIte]
    let w1 := Classical.choose (hE m hm)
    have hs1 := Classical.choose_spec (hE m hm)
    let w2 := Classical.choose hs1
    obtain ⟨hw1, hw2, esrc, edst, hp⟩ := Classical.choose_spec hs1
    obtain ⟨_, hx2, _, ezm⟩ := hdec m (by omega)
    obtain ⟨_, hy2, _, ezm1⟩ := hdec (m + 1) (by omega)
    have esrc' : pairEncode (2 ^ S) (x₁ m) (x₂ m) = pairEncode (2 ^ S) (w1 % 2 ^ S) (w2 % 2 ^ S) :=
      ezm.symm.trans esrc
    have edst' : pairEncode (2 ^ S) (x₁ (m + 1)) (x₂ (m + 1)) = pairEncode (2 ^ S) (w1 / 2) (w2 / 2) :=
      ezm1.symm.trans edst
    obtain ⟨ex1, ex2⟩ := pairEncode_inj hx2 (Nat.mod_lt _ hpos) esrc'
    have hwd2 : w2 / 2 < 2 ^ S := by
      have : 2 ^ (S + 1) = 2 ^ S * 2 := by rw [Nat.pow_succ]
      omega
    obtain ⟨ey1, ey2⟩ := pairEncode_inj hy2 hwd2 edst'
    exact ⟨hw1, hw2, ex1.symm, ex2.symm, ey1.symm, ey2.symm, hp⟩
  let u₁ : Nat → Bool := fun k =>
    if k < S then (x₁ 0).testBit k else ((wPair (k - S)).1).testBit S
  let u₂ : Nat → Bool := fun k =>
    if k < S then (x₂ 0).testBit k else ((wPair (k - S)).2).testBit S
  have hu_x : ∀ m : Nat, m ≤ T →
      (∀ j : Nat, j < S → u₁ (m + j) = (x₁ m).testBit j) ∧
      (∀ j : Nat, j < S → u₂ (m + j) = (x₂ m).testBit j) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun j hj => by dsimp [u₁]; simp [hj],
              fun j hj => by dsimp [u₂]; simp [hj]⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨_, _, em1, em2, ed1, ed2, _⟩ := hw_spec m (by omega)
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [← ed1, show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
            Nat.testBit_shiftRight, show 1 + j = j + 1 by omega]
        by_cases hj1 : j + 1 < S
        · rw [show m + 1 + j = m + (j + 1) by omega, ih1 (j + 1) hj1, ← em1,
              Nat.testBit_mod_two_pow]
          simp [hj1]
        · have hjeq : j + 1 = S := by omega
          rw [hjeq, show m + 1 + j = m + S by omega]
          dsimp [u₁]
          simp [show ¬ (m + S < S) by omega, show m + S - S = m by omega]
      · rw [← ed2, show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
            Nat.testBit_shiftRight, show 1 + j = j + 1 by omega]
        by_cases hj1 : j + 1 < S
        · rw [show m + 1 + j = m + (j + 1) by omega, ih2 (j + 1) hj1, ← em2,
              Nat.testBit_mod_two_pow]
          simp [hj1]
        · have hjeq : j + 1 = S := by omega
          rw [hjeq, show m + 1 + j = m + S by omega]
          dsimp [u₂]
          simp [show ¬ (m + S < S) by omega, show m + S - S = m by omega]
  have hpk_x : ∀ m : Nat, m ≤ T →
      pk (fun j => u₁ (m + j)) S = x₁ m ∧ pk (fun j => u₂ (m + j)) S = x₂ m := by
    intro m hm
    obtain ⟨hx1, hx2, _, _⟩ := hdec m hm
    obtain ⟨b1, b2⟩ := hu_x m hm
    refine ⟨?_, ?_⟩
    · apply Nat.eq_of_testBit_eq; intro j
      rw [pk_bit]
      by_cases hj : j < S
      · simp [hj, b1 j hj]
      · have hge : S ≤ j := by omega
        simp [hj]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx1 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    · apply Nat.eq_of_testBit_eq; intro j
      rw [pk_bit]
      by_cases hj : j < S
      · simp [hj, b2 j hj]
      · have hge : S ≤ j := by omega
        simp [hj]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx2 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
  have hpk_w : ∀ m : Nat, m < T →
      pk (fun j => u₁ (m + j)) (S + 1) = (wPair m).1 ∧
      pk (fun j => u₂ (m + j)) (S + 1) = (wPair m).2 := by
    intro m hm
    obtain ⟨hw1, hw2, em1, em2, _, _, _⟩ := hw_spec m hm
    obtain ⟨b1, b2⟩ := hu_x m (by omega)
    refine ⟨?_, ?_⟩
    · apply Nat.eq_of_testBit_eq; intro j
      rw [pk_bit]
      by_cases hjS : j < S
      · rw [b1 j hjS, ← em1, Nat.testBit_mod_two_pow]
        simp [hjS, show j < S + 1 by omega]
      · by_cases hj1 : j < S + 1
        · have hjeq : j = S := by omega
          rw [hjeq]
          simp only [Nat.lt_succ_self, decide_true, Bool.true_and]
          dsimp [u₁]
          simp [show ¬ (m + S < S) by omega, show m + S - S = m by omega]
        · have hge : S + 1 ≤ j := by omega
          simp [hj1]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw1 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    · apply Nat.eq_of_testBit_eq; intro j
      rw [pk_bit]
      by_cases hjS : j < S
      · rw [b2 j hjS, ← em2, Nat.testBit_mod_two_pow]
        simp [hjS, show j < S + 1 by omega]
      · by_cases hj1 : j < S + 1
        · have hjeq : j = S := by omega
          rw [hjeq]
          simp only [Nat.lt_succ_self, decide_true, Bool.true_and]
          dsimp [u₂]
          simp [show ¬ (m + S < S) by omega, show m + S - S = m by omega]
        · have hge : S + 1 ≤ j := by omega
          simp [hj1]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw2 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
  refine ⟨u₁, u₂, fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨_, _, hne, ezm⟩ := hdec m hm
    obtain ⟨p1, p2⟩ := hpk_x m hm
    rw [p1, p2]
    exact ⟨ezm, hne⟩
  · obtain ⟨pw1, pw2⟩ := hpk_w m hm
    rw [pw1, pw2]
    exact (hw_spec m hm).2.2.2.2.2.2

/-- An empty `t_D`-round bi-peeled off-diagonal core at depth `D` forces an empty
`(2 * t_D + (D - d) + 1)`-round bi-peeled off-diagonal core at every shallower depth `1 ≤ d ≤ D`. -/
theorem empty_bipeel_001_of_deeper {d D t_D : Nat} (_hd : 1 ≤ d) (hle : d ≤ D)
    (hempty : ∀ Z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ ((D + 1) / 3))) (ShiftOffEdge ((D + 1) / 3) 1 (obs001 D)) t_D Z) :
    ∀ z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ ((d + 1) / 3)))
          (ShiftOffEdge ((d + 1) / 3) 1 (obs001 d)) (2 * t_D + (D - d) + 1) z := by
  let Sd := (d + 1) / 3
  let SD := (D + 1) / 3
  have _hS_le : Sd ≤ SD := Nat.div_le_div_right (by omega)
  rcases Nat.eq_zero_or_pos Sd with hSd0 | _hSd_pos
  · intro z hz
    have h1 : 2 ^ ((d + 1) / 3) = 1 := by change 2 ^ Sd = 1; rw [hSd0]
    rw [h1] at hz
    exact empty_offDiag_one hz
  · intro z₀ hz₀
    let T := 2 * t_D + (D - d) + 1
    obtain ⟨z, _, hVz, hEz⟩ := forward_chain_of_bipeel T hz₀
    obtain ⟨u₁, u₂, hu_st, hu_obs⟩ := splice_shift_chain
      (P_obs := fun w₁ w₂ => obs001 d w₁ = obs001 d w₂) z hVz
      (fun m hm => by
        obtain ⟨w₁, w₂, hw1, hw2, _, _, hobs, hsrc, hdst⟩ := hEz m hm
        exact ⟨w₁, w₂, hw1, hw2, hsrc, hdst, hobs⟩)
    have hag_d : ∀ t : Nat, t < 3 * T →
        srow J001 (slam J001 (bareStream u₁)) t d = srow J001 (slam J001 (bareStream u₂)) t d ∧
        srow J001 (slam J001 (bareStream u₁)) t (d + 1) =
          srow J001 (slam J001 (bareStream u₂)) t (d + 1) := by
      intro t ht
      let m := t / 3
      let i := t % 3
      have hm : m < T := by dsimp [m]; omega
      have hi : i < 3 := Nat.mod_lt t (by decide)
      have ht_eq : t = 3 * m + i := (Nat.div_add_mod t 3).symm
      rw [ht_eq, shistory_eq_srecon, shistory_eq_srecon, shistory_eq_srecon, shistory_eq_srecon,
          funext (srealization J001 (bareStream u₁)).1,
          funext (srealization J001 (bareStream u₂)).1]
      have hloc : ∀ (u : Nat → Bool) (k : Nat), k ≤ d + 1 →
          srecon J001 (bareStream u) k (3 * m + i) =
          srecon J001 (bareStream (fun j => (pk (fun r => u (m + r)) (Sd + 1)).testBit j)) k i := by
        intro u k hk
        refine srecon_shift3 J001 (bareStream u) _ (fun _ => rfl) k m i fun s hs => ?_
        unfold bareStream
        rw [show (3 * m + i + s) % 3 = (i + s) % 3 by omega]
        by_cases h1 : (i + s) % 3 = 1
        · have hq : (i + s) / 3 < Sd + 1 := by dsimp [Sd]; omega
          simp [h1, pk_bit, hq, show (3 * m + i + s) / 3 = m + (i + s) / 3 by omega]
        · simp [h1]
      rw [hloc u₁ d (by omega), hloc u₂ d (by omega),
          hloc u₁ (d + 1) (Nat.le_refl _), hloc u₂ (d + 1) (Nat.le_refl _)]
      exact (obsCode3_eq_iff _ _ _ d).1 (hu_obs m hm) i hi
    have hag_D : ∀ t : Nat, t < 3 * (2 * t_D) →
        srecon J001 (bareStream u₁) D t = srecon J001 (bareStream u₂) D t ∧
        srecon J001 (bareStream u₁) (D + 1) t = srecon J001 (bareStream u₂) (D + 1) t := by
      intro t ht
      have hprop := xor_agree_deeper_of_adjacent_agree J001
        (slam J001 (bareStream u₁)) (slam J001 (bareStream u₂))
        0 (3 * T) d (fun k hk => by simpa using hag_d k hk)
        (D - d) t (by dsimp [T]; omega)
      rw [Nat.zero_add, show d + (D - d) = D by omega,
          shistory_eq_srecon, shistory_eq_srecon, shistory_eq_srecon, shistory_eq_srecon,
          funext (srealization J001 (bareStream u₁)).1,
          funext (srealization J001 (bareStream u₂)).1] at hprop
      exact hprop
    let Z : Nat → Nat := fun m =>
      pairEncode (2 ^ SD) (pk (fun j => u₁ (m + j)) SD) (pk (fun j => u₂ (m + j)) SD)
    have hne_SD : ∀ m : Nat, m ≤ 2 * t_D →
        pk (fun j => u₁ (m + j)) SD ≠ pk (fun j => u₂ (m + j)) SD := by
      intro m hm heq
      apply (hu_st m (by dsimp [T]; omega)).2
      apply Nat.eq_of_testBit_eq; intro j
      rw [pk_bit, pk_bit]
      by_cases hj : j < Sd
      · have hb := congrArg (fun x => x.testBit j) heq
        rw [pk_bit, pk_bit] at hb
        simp only [show j < SD by dsimp [Sd, SD] at *; omega, decide_true, Bool.true_and] at hb
        simp [Sd, hj, hb]
      · simp [Sd, hj]
    have hVZ : ∀ m : Nat, m ≤ 2 * t_D → OffDiagSet (2 ^ SD) (Z m) := fun m hm =>
      ⟨_, _, pk_lt_pow2 _ _, pk_lt_pow2 _ _, hne_SD m hm, rfl⟩
    have hEZ : ∀ m : Nat, m < 2 * t_D → ShiftOffEdge SD 1 (obs001 D) (Z m) (Z (m + 1)) := by
      intro m hm
      let W₁ := pk (fun j => u₁ (m + j)) (SD + 1)
      let W₂ := pk (fun j => u₂ (m + j)) (SD + 1)
      have hm1 : W₁ % 2 ^ SD = pk (fun j => u₁ (m + j)) SD := pk_mod_pow2_succ _ SD
      have hm2 : W₂ % 2 ^ SD = pk (fun j => u₂ (m + j)) SD := pk_mod_pow2_succ _ SD
      have hd1 : W₁ / 2 = pk (fun j => u₁ (m + 1 + j)) SD := pk_div_two_shift u₁ m SD
      have hd2 : W₂ / 2 = pk (fun j => u₂ (m + 1 + j)) SD := pk_div_two_shift u₂ m SD
      refine ⟨W₁, W₂, pk_lt_pow2 _ _, pk_lt_pow2 _ _,
        by rw [hm1, hm2]; exact hne_SD m (by omega),
        by show W₁ / 2 ≠ W₂ / 2; rw [hd1, hd2]; exact hne_SD (m + 1) (by omega),
        ?_, by dsimp [Z]; rw [hm1, hm2],
        by show _ = pairEncode _ (W₁ / 2) (W₂ / 2); dsimp [Z]; rw [hd1, hd2]⟩
      unfold obs001
      refine (obsCode3_eq_iff _ _ _ D).2 fun i hi => ?_
      have hloc : ∀ (u : Nat → Bool) (W : Nat)
          (hW : W = pk (fun j => u (m + j)) (SD + 1)) (k : Nat), k ≤ D + 1 →
          srecon J001 (bareStream u) k (3 * m + i) =
          srecon J001 (bareStream (fun j => W.testBit j)) k i := by
        intro u W hW k hk
        subst hW
        refine srecon_shift3 J001 (bareStream u) _ (fun _ => rfl) k m i fun s hs => ?_
        unfold bareStream
        rw [show (3 * m + i + s) % 3 = (i + s) % 3 by omega]
        by_cases h1 : (i + s) % 3 = 1
        · have hq : (i + s) / 3 < SD + 1 := by dsimp [SD]; omega
          simp [h1, pk_bit, hq, show (3 * m + i + s) / 3 = m + (i + s) / 3 by omega]
        · simp [h1]
      rw [← hloc u₁ W₁ rfl D (by omega), ← hloc u₂ W₂ rfl D (by omega),
          ← hloc u₁ W₁ rfl (D + 1) (Nat.le_refl _), ← hloc u₂ W₂ rfl (D + 1) (Nat.le_refl _)]
      exact hag_D (3 * m + i) (by omega)
    exact hempty (Z t_D) (midpoint_in_bipeel Z t_D hVZ hEZ)

/-- An empty `t_D`-round bi-peeled off-diagonal core at depth `D` forces an empty
`(2 * t_D + (D - d) + 1)`-round bi-peeled off-diagonal core at every shallower depth `1 ≤ d ≤ D`. -/
theorem empty_bipeel_011_of_deeper {d D t_D : Nat} (hd : 1 ≤ d) (hle : d ≤ D)
    (hempty : ∀ Z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ ((D + 2) / 3))) (ShiftOffEdge ((D + 2) / 3) 1 (obs011 D)) t_D Z) :
    ∀ z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ ((d + 2) / 3)))
          (ShiftOffEdge ((d + 2) / 3) 1 (obs011 d)) (2 * t_D + (D - d) + 1) z := by
  let Sd := (d + 2) / 3
  let SD := (D + 2) / 3
  have _hSd_pos : 0 < Sd := by dsimp [Sd]; omega
  have _hS_le : Sd ≤ SD := Nat.div_le_div_right (by omega)
  have hJ3 : ∀ t, J011 (t + 3) = J011 t := fun t => by
    unfold J011; simp [show (t + 3) % 3 = t % 3 by omega]
  intro z₀ hz₀
  let T := 2 * t_D + (D - d) + 1
  obtain ⟨z, _, hVz, hEz⟩ := forward_chain_of_bipeel T hz₀
  obtain ⟨u₁, u₂, hu_st, hu_obs⟩ := splice_shift_chain
    (P_obs := fun w₁ w₂ => obs011 d w₁ = obs011 d w₂) z hVz
    (fun m hm => by
      obtain ⟨w₁, w₂, hw1, hw2, _, _, hobs, hsrc, hdst⟩ := hEz m hm
      exact ⟨w₁, w₂, hw1, hw2, hsrc, hdst, hobs⟩)
  have hag_d : ∀ t : Nat, t < 3 * T →
      srow J011 (slam J011 (stream011 u₁)) t d = srow J011 (slam J011 (stream011 u₂)) t d ∧
      srow J011 (slam J011 (stream011 u₁)) t (d + 1) =
        srow J011 (slam J011 (stream011 u₂)) t (d + 1) := by
    intro t ht
    let m := t / 3
    let i := t % 3
    have hm : m < T := by dsimp [m]; omega
    have hi : i < 3 := Nat.mod_lt t (by decide)
    have ht_eq : t = 3 * m + i := (Nat.div_add_mod t 3).symm
    rw [ht_eq, shistory_eq_srecon, shistory_eq_srecon, shistory_eq_srecon, shistory_eq_srecon,
        funext (srealization J011 (stream011 u₁)).1,
        funext (srealization J011 (stream011 u₂)).1]
    have hloc : ∀ (u : Nat → Bool) (k : Nat), k ≤ d + 1 →
        srecon J011 (stream011 u) k (3 * m + i) =
        srecon J011 (stream011 (fun j => (pk (fun r => u (m + r)) (Sd + 1)).testBit j)) k i := by
      intro u k hk
      refine srecon_shift3 J011 (stream011 u) _ hJ3 k m i fun s hs => ?_
      unfold stream011
      rw [show (3 * m + i + s) % 3 = (i + s) % 3 by omega]
      by_cases h0 : (i + s) % 3 = 0
      · have hq : (i + s) / 3 < Sd + 1 := by dsimp [Sd]; omega
        simp [h0, pk_bit, hq, show (3 * m + i + s) / 3 = m + (i + s) / 3 by omega]
      · simp [h0]
    rw [hloc u₁ d (by omega), hloc u₂ d (by omega),
        hloc u₁ (d + 1) (Nat.le_refl _), hloc u₂ (d + 1) (Nat.le_refl _)]
    exact (obsCode3_eq_iff _ _ _ d).1 (hu_obs m hm) i hi
  have hag_D : ∀ t : Nat, t < 3 * (2 * t_D) →
      srecon J011 (stream011 u₁) D t = srecon J011 (stream011 u₂) D t ∧
      srecon J011 (stream011 u₁) (D + 1) t = srecon J011 (stream011 u₂) (D + 1) t := by
    intro t ht
    have hprop := xor_agree_deeper_of_adjacent_agree J011
      (slam J011 (stream011 u₁)) (slam J011 (stream011 u₂))
      0 (3 * T) d (fun k hk => by simpa using hag_d k hk)
      (D - d) t (by dsimp [T]; omega)
    rw [Nat.zero_add, show d + (D - d) = D by omega,
        shistory_eq_srecon, shistory_eq_srecon, shistory_eq_srecon, shistory_eq_srecon,
        funext (srealization J011 (stream011 u₁)).1,
        funext (srealization J011 (stream011 u₂)).1] at hprop
    exact hprop
  let Z : Nat → Nat := fun m =>
    pairEncode (2 ^ SD) (pk (fun j => u₁ (m + j)) SD) (pk (fun j => u₂ (m + j)) SD)
  have hne_SD : ∀ m : Nat, m ≤ 2 * t_D →
      pk (fun j => u₁ (m + j)) SD ≠ pk (fun j => u₂ (m + j)) SD := by
    intro m hm heq
    apply (hu_st m (by dsimp [T]; omega)).2
    apply Nat.eq_of_testBit_eq; intro j
    rw [pk_bit, pk_bit]
    by_cases hj : j < Sd
    · have hb := congrArg (fun x => x.testBit j) heq
      rw [pk_bit, pk_bit] at hb
      simp only [show j < SD by dsimp [Sd, SD] at *; omega, decide_true, Bool.true_and] at hb
      simp [Sd, hj, hb]
    · simp [Sd, hj]
  have hVZ : ∀ m : Nat, m ≤ 2 * t_D → OffDiagSet (2 ^ SD) (Z m) := fun m hm =>
    ⟨_, _, pk_lt_pow2 _ _, pk_lt_pow2 _ _, hne_SD m hm, rfl⟩
  have hEZ : ∀ m : Nat, m < 2 * t_D → ShiftOffEdge SD 1 (obs011 D) (Z m) (Z (m + 1)) := by
    intro m hm
    let W₁ := pk (fun j => u₁ (m + j)) (SD + 1)
    let W₂ := pk (fun j => u₂ (m + j)) (SD + 1)
    have hm1 : W₁ % 2 ^ SD = pk (fun j => u₁ (m + j)) SD := pk_mod_pow2_succ _ SD
    have hm2 : W₂ % 2 ^ SD = pk (fun j => u₂ (m + j)) SD := pk_mod_pow2_succ _ SD
    have hd1 : W₁ / 2 = pk (fun j => u₁ (m + 1 + j)) SD := pk_div_two_shift u₁ m SD
    have hd2 : W₂ / 2 = pk (fun j => u₂ (m + 1 + j)) SD := pk_div_two_shift u₂ m SD
    refine ⟨W₁, W₂, pk_lt_pow2 _ _, pk_lt_pow2 _ _,
      by rw [hm1, hm2]; exact hne_SD m (by omega),
      by show W₁ / 2 ≠ W₂ / 2; rw [hd1, hd2]; exact hne_SD (m + 1) (by omega),
      ?_, by dsimp [Z]; rw [hm1, hm2],
      by show _ = pairEncode _ (W₁ / 2) (W₂ / 2); dsimp [Z]; rw [hd1, hd2]⟩
    unfold obs011
    refine (obsCode3_eq_iff _ _ _ D).2 fun i hi => ?_
    have hloc : ∀ (u : Nat → Bool) (W : Nat)
        (hW : W = pk (fun j => u (m + j)) (SD + 1)) (k : Nat), k ≤ D + 1 →
        srecon J011 (stream011 u) k (3 * m + i) =
        srecon J011 (stream011 (fun j => W.testBit j)) k i := by
      intro u W hW k hk
      subst hW
      refine srecon_shift3 J011 (stream011 u) _ hJ3 k m i fun s hs => ?_
      unfold stream011
      rw [show (3 * m + i + s) % 3 = (i + s) % 3 by omega]
      by_cases h0 : (i + s) % 3 = 0
      · have hq : (i + s) / 3 < SD + 1 := by dsimp [SD]; omega
        simp [h0, pk_bit, hq, show (3 * m + i + s) / 3 = m + (i + s) / 3 by omega]
      · simp [h0]
    rw [← hloc u₁ W₁ rfl D (by omega), ← hloc u₂ W₂ rfl D (by omega),
        ← hloc u₁ W₁ rfl (D + 1) (Nat.le_refl _), ← hloc u₂ W₂ rfl (D + 1) (Nat.le_refl _)]
    exact hag_D (3 * m + i) (by omega)
  exact hempty (Z t_D) (midpoint_in_bipeel Z t_D hVZ hEZ)

/-- If `system001 D` bi-peels to the empty set, two `001^∞` histories that eventually agree on `(c_d, c_{d+1})` for `1 ≤ d ≤ D` eventually agree on every column `k ≥ 1`. -/
theorem two_sided_001_collapse_of_deeper {d D t_D : Nat} (_hd : 1 ≤ d) (hle : d ≤ D) (hD2 : 2 ≤ D)
    (hempty : ∀ Z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ ((D + 1) / 3))) (ShiftOffEdge ((D + 1) / 3) 1 (obs001 D)) t_D Z)
    {L₁ L₂ : Nat → Bool}
    (hS₁ : ∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t → fits3 colPattern001s (t % 3) (srow J001 L₁ t 1) = true)
    (hS₂ : ∃ T₂ : Nat, ∀ t : Nat, T₂ ≤ t → fits3 colPattern001s (t % 3) (srow J001 L₂ t 1) = true)
    (hobs : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      srow J001 L₁ t d = srow J001 L₂ t d ∧ srow J001 L₁ t (d + 1) = srow J001 L₂ t (d + 1)) :
    ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
      srow J001 L₁ t k = srow J001 L₂ t k := by
  obtain ⟨T₁, hT₁⟩ := hS₁
  obtain ⟨T₂, hT₂⟩ := hS₂
  obtain ⟨T₀, hT₀⟩ := hobs
  let M := T₁ + T₂ + T₀
  let L₁' := srow J001 L₁ (3 * M)
  let L₂' := srow J001 L₂ (3 * M)
  have hsh : ∀ (L : Nat → Bool) (t k : Nat),
      srow (fun u => J001 (3 * M + u)) (srow J001 L (3 * M)) t k = srow J001 L (3 * M + t) k :=
    fun L t k => (srow_shift J001 L (3 * M) t k).symm
  have hJ_eq : (fun u => J001 (3 * M + u)) = J001 := rfl
  have hA₁ : (system001 D hD2).Admissible L₁' := by
    intro t
    have h := hT₁ (3 * M + t) (by omega)
    rw [show (3 * M + t) % 3 = t % 3 by omega, ← hsh L₁ t 1, hJ_eq] at h
    exact h
  have hA₂ : (system001 D hD2).Admissible L₂' := by
    intro t
    have h := hT₂ (3 * M + t) (by omega)
    rw [show (3 * M + t) % 3 = t % 3 by omega, ← hsh L₂ t 1, hJ_eq] at h
    exact h
  have hag_d' : ∀ t : Nat, srow J001 L₁' t d = srow J001 L₂' t d ∧
                           srow J001 L₁' t (d + 1) = srow J001 L₂' t (d + 1) := by
    intro t
    have h1 := hsh L₁ t d; have h2 := hsh L₂ t d
    have h3 := hsh L₁ t (d + 1); have h4 := hsh L₂ t (d + 1)
    rw [hJ_eq] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    exact hT₀ (3 * M + t) (by omega)
  have hall_ge := xor_agree_all_ge_of_adjacent_agree J001 L₁' L₂' d hag_d'
  obtain ⟨Tm, hTm⟩ := all_col_agreement_of_empty_bipeel (system001 D hD2) hempty hA₁ hA₂
    ⟨0, fun t _ => ⟨hall_ge D hle t, hall_ge (D + 1) (by omega) t⟩⟩
  refine ⟨3 * M + Tm, fun t ht k hk => ?_⟩
  have h := hTm (t - 3 * M) (by omega) k hk
  have e1 := hsh L₁ (t - 3 * M) k; have e2 := hsh L₂ (t - 3 * M) k
  rw [hJ_eq] at e1 e2
  rw [e1, e2, show 3 * M + (t - 3 * M) = t by omega] at h
  exact h

/-- If `system011 D` bi-peels to the empty set, two `011^∞` histories that eventually agree on `(c_d, c_{d+1})` for `1 ≤ d ≤ D` eventually agree on every column `k ≥ 1`. -/
theorem two_sided_011_collapse_of_deeper {d D t_D : Nat} (hd : 1 ≤ d) (hle : d ≤ D)
    (hempty : ∀ Z : Nat,
      ¬ biPeel (OffDiagSet (2 ^ ((D + 2) / 3))) (ShiftOffEdge ((D + 2) / 3) 1 (obs011 D)) t_D Z)
    {L₁ L₂ : Nat → Bool}
    (hS₁ : ∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t → fits3 (colPattern3 w011) (t % 3) (srow J011 L₁ t 1) = true)
    (hS₂ : ∃ T₂ : Nat, ∀ t : Nat, T₂ ≤ t → fits3 (colPattern3 w011) (t % 3) (srow J011 L₂ t 1) = true)
    (hobs : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      srow J011 L₁ t d = srow J011 L₂ t d ∧ srow J011 L₁ t (d + 1) = srow J011 L₂ t (d + 1)) :
    ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
      srow J011 L₁ t k = srow J011 L₂ t k := by
  obtain ⟨T₁, hT₁⟩ := hS₁
  obtain ⟨T₂, hT₂⟩ := hS₂
  obtain ⟨T₀, hT₀⟩ := hobs
  let M := T₁ + T₂ + T₀
  let L₁' := srow J011 L₁ (3 * M)
  let L₂' := srow J011 L₂ (3 * M)
  have hJ_eq : (fun u => J011 (3 * M + u)) = J011 := by
    funext u; unfold J011; simp [show (3 * M + u) % 3 = u % 3 by omega]
  have hsh : ∀ (L : Nat → Bool) (t k : Nat),
      srow J011 (srow J011 L (3 * M)) t k = srow J011 L (3 * M + t) k := by
    intro L t k
    have h := (srow_shift J011 L (3 * M) t k).symm
    rwa [hJ_eq] at h
  have hA₁ : (system011 D (by omega)).Admissible L₁' := by
    intro t
    have h := hT₁ (3 * M + t) (by omega)
    rwa [show (3 * M + t) % 3 = t % 3 by omega, ← hsh L₁ t 1] at h
  have hA₂ : (system011 D (by omega)).Admissible L₂' := by
    intro t
    have h := hT₂ (3 * M + t) (by omega)
    rwa [show (3 * M + t) % 3 = t % 3 by omega, ← hsh L₂ t 1] at h
  have hag_d' : ∀ t : Nat, srow J011 L₁' t d = srow J011 L₂' t d ∧
                           srow J011 L₁' t (d + 1) = srow J011 L₂' t (d + 1) := by
    intro t
    rw [hsh L₁ t d, hsh L₂ t d, hsh L₁ t (d + 1), hsh L₂ t (d + 1)]
    exact hT₀ (3 * M + t) (by omega)
  have hall_ge := xor_agree_all_ge_of_adjacent_agree J011 L₁' L₂' d hag_d'
  obtain ⟨Tm, hTm⟩ := all_col_agreement_of_empty_bipeel (system011 D (by omega)) hempty hA₁ hA₂
    ⟨0, fun t _ => ⟨hall_ge D hle t, hall_ge (D + 1) (by omega) t⟩⟩
  refine ⟨3 * M + Tm, fun t ht k hk => ?_⟩
  have h := hTm (t - 3 * M) (by omega) k hk
  rwa [hsh L₁ (t - 3 * M) k, hsh L₂ (t - 3 * M) k, show 3 * M + (t - 3 * M) = t by omega] at h

/-- Under `center (T + t) = wordAt w001 t`, two-sided collapse at depth `d` forces every `001^∞` history agreeing with `leftRow T` on `(c_d, c_{d+1})` to agree on all columns `k ≥ 1`. -/
theorem center_001_collapse_of_two_sided {d : Nat} (hd : 1 ≤ d)
    (htwo : ∀ (L₁ L₂ : Nat → Bool),
      (∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t → fits3 colPattern001s (t % 3) (srow J001 L₁ t 1) = true) →
      (∃ T₂ : Nat, ∀ t : Nat, T₂ ≤ t → fits3 colPattern001s (t % 3) (srow J001 L₂ t 1) = true) →
      (∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
        srow J001 L₁ t d = srow J001 L₂ t d ∧ srow J001 L₁ t (d + 1) = srow J001 L₂ t (d + 1)) →
      ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
        srow J001 L₁ t k = srow J001 L₂ t k)
    (T : Nat) (hc : ∀ t : Nat, T ≤ t → cell t 0 = wordAt3 w001 (t - T))
    (L₂ : Nat → Bool)
    (hS₂ : ∃ T₂ : Nat, ∀ u : Nat, T₂ ≤ u → fits3 colPattern001s (u % 3) (srow J001 L₂ u 1) = true)
    (hobs : ∃ U₀ : Nat, ∀ u : Nat, U₀ ≤ u →
      cell (T + u) (-(d : Int)) = srow J001 L₂ u d ∧
      cell (T + u) (-((d + 1 : Nat) : Int)) = srow J001 L₂ u (d + 1)) :
    ∃ U_merge : Nat, ∀ u : Nat, U_merge ≤ u → ∀ k : Nat, 1 ≤ k →
      cell (T + u) (-(k : Int)) = srow J001 L₂ u k := by
  have hJ_center : ∀ u : Nat, (center (T + u) && center (T + u + 1)) = J001 u := by
    intro u
    show (cell (T + u) 0 && cell (T + u + 1) 0) = false
    rw [hc (T + u) (by omega), hc (T + u + 1) (by omega), wordAt3_001, wordAt3_001,
        show T + u - T = u by omega, show T + u + 1 - T = u + 1 by omega]
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h | h | h
    · simp [h, show (u + 1) % 3 = 1 by omega]
    · simp [h, show (u + 1) % 3 = 2 by omega]
    · simp [h, show (u + 1) % 3 = 0 by omega]
  have hcell_srow : ∀ u k : Nat, 1 ≤ k →
      cell (T + u) (-(k : Int)) = srow J001 (leftRow T) u k := by
    intro u k hk
    rw [cell_eq_srow_center T u k hk]
    exact srow_congr hJ_center (fun _ _ => rfl) u k
  obtain ⟨T', hT', hskel⟩ := col_m1_001_skeleton T hc
  have hS₁ : ∃ U₁ : Nat, ∀ u : Nat, U₁ ≤ u →
      fits3 colPattern001s (u % 3) (srow J001 (leftRow T) u 1) = true := by
    refine ⟨T' - T, fun u hu => ?_⟩
    rw [← hcell_srow u 1 (Nat.le_refl 1), show (-(1 : Nat) : Int) = -1 from rfl, fits3_001s]
    obtain ⟨s0, _, s2⟩ := hskel (T + u) (by omega)
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with e | e | e
    · simp [e, s0 (by omega)]
    · simp [e]
    · simp [e, s2 (by omega)]
  obtain ⟨U₀, hU₀⟩ := hobs
  obtain ⟨Um, hUm⟩ := htwo (leftRow T) L₂ hS₁ hS₂ ⟨U₀, fun u hu => by
    have h := hU₀ u hu
    rwa [hcell_srow u d hd, hcell_srow u (d + 1) (by omega)] at h⟩
  exact ⟨Um, fun u hu k hk => by rw [hcell_srow u k hk]; exact hUm u hu k hk⟩

/-- Under `center (T + t) = wordAt w011 t`, two-sided collapse at depth `d` forces every `011^∞` history agreeing with `leftRow T` on `(c_d, c_{d+1})` to agree on all columns `k ≥ 1`. -/
theorem center_011_collapse_of_two_sided {d : Nat} (hd : 1 ≤ d)
    (htwo : ∀ (L₁ L₂ : Nat → Bool),
      (∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t → fits3 (colPattern3 w011) (t % 3) (srow J011 L₁ t 1) = true) →
      (∃ T₂ : Nat, ∀ t : Nat, T₂ ≤ t → fits3 (colPattern3 w011) (t % 3) (srow J011 L₂ t 1) = true) →
      (∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
        srow J011 L₁ t d = srow J011 L₂ t d ∧ srow J011 L₁ t (d + 1) = srow J011 L₂ t (d + 1)) →
      ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
        srow J011 L₁ t k = srow J011 L₂ t k)
    (T : Nat) (hc : ∀ t : Nat, T ≤ t → cell t 0 = wordAt3 w011 (t - T))
    (L₂ : Nat → Bool)
    (hS₂ : ∃ T₂ : Nat, ∀ u : Nat, T₂ ≤ u → fits3 (colPattern3 w011) (u % 3) (srow J011 L₂ u 1) = true)
    (hobs : ∃ U₀ : Nat, ∀ u : Nat, U₀ ≤ u →
      cell (T + u) (-(d : Int)) = srow J011 L₂ u d ∧
      cell (T + u) (-((d + 1 : Nat) : Int)) = srow J011 L₂ u (d + 1)) :
    ∃ U_merge : Nat, ∀ u : Nat, U_merge ≤ u → ∀ k : Nat, 1 ≤ k →
      cell (T + u) (-(k : Int)) = srow J011 L₂ u k := by
  have hJ_center : ∀ u : Nat, (center (T + u) && center (T + u + 1)) = J011 u := by
    intro u
    show (cell (T + u) 0 && cell (T + u + 1) 0) = decide (u % 3 = 1)
    rw [hc (T + u) (by omega), hc (T + u + 1) (by omega), wordAt3_011, wordAt3_011,
        show T + u - T = u by omega, show T + u + 1 - T = u + 1 by omega]
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h | h | h
    · simp [h, show (u + 1) % 3 = 1 by omega]
    · simp [h, show (u + 1) % 3 = 2 by omega]
    · simp [h, show (u + 1) % 3 = 0 by omega]
  have hcell_srow : ∀ u k : Nat, 1 ≤ k →
      cell (T + u) (-(k : Int)) = srow J011 (leftRow T) u k := by
    intro u k hk
    rw [cell_eq_srow_center T u k hk]
    exact srow_congr hJ_center (fun _ _ => rfl) u k
  obtain ⟨T', hT', hcomp⟩ := col_m1_eq_not_p1_all_phases_011 T hc
  obtain ⟨T'', hT'', hblk⟩ := Rule30EtherThree.col_m1_p1_black_phases_011 T hc
  have hS₁ : ∃ U₁ : Nat, ∀ u : Nat, U₁ ≤ u →
      fits3 (colPattern3 w011) (u % 3) (srow J011 (leftRow T) u 1) = true := by
    refine ⟨(T' - T) + (T'' - T), fun u hu => ?_⟩
    rw [← hcell_srow u 1 (Nat.le_refl 1), show (-(1 : Nat) : Int) = -1 from rfl, fits3_011]
    have _ := hcomp (T + u) (by omega)
    obtain ⟨b1, b2⟩ := hblk (T + u) (by omega)
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with e | e | e
    · simp [e]
    · simp [e, (b1 (by omega)).1]
    · simp [e, (b2 (by omega)).1]
  obtain ⟨U₀, hU₀⟩ := hobs
  obtain ⟨Um, hUm⟩ := htwo (leftRow T) L₂ hS₁ hS₂ ⟨U₀, fun u hu => by
    have h := hU₀ u hu
    rwa [hcell_srow u d hd, hcell_srow u (d + 1) (by omega)] at h⟩
  exact ⟨Um, fun u hu k hk => by rw [hcell_srow u k hk]; exact hUm u hu k hk⟩

/-- Effective boundary driver associated to an arbitrary 3-periodic center word `w`. -/
def sourceOfWord3 (w : List Bool) (u : Nat) : Bool :=
  wordAt3 w u && wordAt3 w (u + 1)

/-- Skeleton constraint pattern associated to an arbitrary 3-periodic center word `w`. -/
def patternOfWord3 (w : List Bool) : List (Option Bool) :=
  if w = w001 then colPattern001s else colPattern3 w

/-- Any Period-3 center column (`∀ t ≥ T₀, center (t + 3) = center t`) normalizes to some onset `T ≥ T₀`
and canonical necklace `w ∈ {w001, w011}` on which every admissible comparison history `L₂` agreeing
eventually on `(c_d, c_{d+1})` merges with the singleton western half on all columns `k ≥ 1`. -/
theorem center_period_three_collapse_of_branches {d : Nat} (hd : 1 ≤ d)
    (h001 : ∀ (L₁ L₂ : Nat → Bool),
      (∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t → fits3 colPattern001s (t % 3) (srow J001 L₁ t 1) = true) →
      (∃ T₂ : Nat, ∀ t : Nat, T₂ ≤ t → fits3 colPattern001s (t % 3) (srow J001 L₂ t 1) = true) →
      (∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
        srow J001 L₁ t d = srow J001 L₂ t d ∧ srow J001 L₁ t (d + 1) = srow J001 L₂ t (d + 1)) →
      ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
        srow J001 L₁ t k = srow J001 L₂ t k)
    (h011 : ∀ (L₁ L₂ : Nat → Bool),
      (∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t → fits3 (colPattern3 w011) (t % 3) (srow J011 L₁ t 1) = true) →
      (∃ T₂ : Nat, ∀ t : Nat, T₂ ≤ t → fits3 (colPattern3 w011) (t % 3) (srow J011 L₂ t 1) = true) →
      (∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
        srow J011 L₁ t d = srow J011 L₂ t d ∧ srow J011 L₁ t (d + 1) = srow J011 L₂ t (d + 1)) →
      ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
        srow J011 L₁ t k = srow J011 L₂ t k)
    (T₀ : Nat) (hper : ∀ t : Nat, T₀ ≤ t → center (t + 3) = center t) :
    ∃ (T : Nat) (w : List Bool),
      T₀ ≤ T ∧ (w = w001 ∨ w = w011) ∧
      (∀ t : Nat, T ≤ t → cell t 0 = wordAt3 w (t - T)) ∧
      ∀ (L₂ : Nat → Bool),
        (∃ T₂ : Nat, ∀ u : Nat, T₂ ≤ u →
          fits3 (patternOfWord3 w) (u % 3) (srow (sourceOfWord3 w) L₂ u 1) = true) →
        (∃ U₀ : Nat, ∀ u : Nat, U₀ ≤ u →
          cell (T + u) (-(d : Int)) = srow (sourceOfWord3 w) L₂ u d ∧
          cell (T + u) (-((d + 1 : Nat) : Int)) = srow (sourceOfWord3 w) L₂ u (d + 1)) →
        ∃ U_merge : Nat, ∀ u : Nat, U_merge ≤ u → ∀ k : Nat, 1 ≤ k →
          cell (T + u) (-(k : Int)) = srow (sourceOfWord3 w) L₂ u k := by
  have hJ001_eq : sourceOfWord3 w001 = J001 := by
    funext u; unfold sourceOfWord3 J001; rw [wordAt3_001, wordAt3_001]
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h | h | h
    · simp [h, show (u + 1) % 3 = 1 by omega]
    · simp [h, show (u + 1) % 3 = 2 by omega]
    · simp [h, show (u + 1) % 3 = 0 by omega]
  have hJ011_eq : sourceOfWord3 w011 = J011 := by
    funext u; unfold sourceOfWord3 J011; rw [wordAt3_011, wordAt3_011]
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h | h | h
    · simp [h, show (u + 1) % 3 = 1 by omega]
    · simp [h, show (u + 1) % 3 = 2 by omega]
    · simp [h, show (u + 1) % 3 = 0 by omega]
  rcases normalize_period_three hper with ⟨T, hT, hc⟩ | ⟨T, hT, hc⟩
  · refine ⟨T, w001, hT, Or.inl rfl, hc, fun L₂ hS₂ hobs => ?_⟩
    have hP : patternOfWord3 w001 = colPattern001s := rfl
    rw [hP, hJ001_eq] at hS₂
    rw [hJ001_eq] at hobs ⊢
    exact center_001_collapse_of_two_sided hd h001 T hc L₂ hS₂ hobs
  · refine ⟨T, w011, hT, Or.inr rfl, hc, fun L₂ hS₂ hobs => ?_⟩
    have hP : patternOfWord3 w011 = colPattern3 w011 := rfl
    rw [hP, hJ011_eq] at hS₂
    rw [hJ011_eq] at hobs ⊢
    exact center_011_collapse_of_two_sided hd h011 T hc L₂ hS₂ hobs


end Ruliology.CellularAutomata.Rule30PeriodThreeBiPeelDescent
