module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodThreeDepthTwelve
public import Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions
public import Ruliology.CellularAutomata.Rule30PeriodThreeJointDecoders

/-!
# Period-3 Three-Step Block Observables, All-Depth Zero-Split Law, and `d ≥ 15` Pure-Future Collisions

1. **Sliding-Block Representation on the `(0, u_m, 1)` Skeleton (`jointBlock_eq_blockMap`,
   `blockObs_eq_sharp`, `block_top_bit_pivot`, `no_forward_split_all_d`)**:
   grouping each zero-boundary column into 3-step blocks `C_d(m) = (c_d(3m), c_d(3m+1), c_d(3m+2))`
   on the `(0, u_m, 1)` depth-1 skeleton (with no forbidden gate words), the adjacent-column pair
   `(C_d(m), C_{d+1}(m))` is a finite sliding-block function of `(u_m, …, u_{m + K_d})` with
   `K_d = ⌊(d + 3)/3⌋`, factoring through `K_sharp(d) = ⌊(d + 1)/3⌋`. At every depth `d : Nat`,
   `c_{d+1}(3m + pivotPhase d)` depends affinely on `u_{m + K_sharp(d)}`, so no prefix of length
   `K_sharp(d)` produces the same 6-bit block observation on next bits `0` and `1`.
2. **Pure-Future Collision Family Across All Depths `d ≥ 15` (`pure_future_collision_ge_15`)**:
   for every `d ≥ 15`, two `(0, u_m, 1)`-skeleton evolutions realizing `u = (0, 1, 1, …)` and
   `v = (1, 1, 1, …)` disagree at `t = 1` yet agree on `(c_d(t), c_{d+1}(t))` for all `t : Nat`,
   ruling out pure-future decoding without past context at every depth `d ≥ 15`.
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeBlockObservables

open Rule30Jen (cell rule EventuallyPeriodic periodic_mul)
open Rule30Prize (center)
open Rule30ZeroBoundary (zrow zrow_inv zrow_wall zrow_shift zrow_fin last_black
  recon recon_aff history_eq_recon lam realization col_not_eventually_periodic
  FinSupp leftRow leftRow_fin left_half_is_zbl)
open Rule30EtherThree (fits3 wordAt3 w001 wordAt3_001 colPattern001s fits3_001s col_m1_001_skeleton)
open Rule30PeriodThreeDepthTwelve (tripleBit)
open Rule30PeriodThreeDecoderCollisions (pk pk_bit pair pair_sound)
open Rule30PeriodThreeJointDecoders (agree_deeper_of_adjacent_agree)

/-! ### Part 1: Three-Step Column Blocks and Sliding-Block Factorization -/
/-- Sliding-block memory radius `K_d = ⌊(d + 3) / 3⌋`. -/
def K_d (d : Nat) : Nat := (d + 3) / 3

/-- Sharp sliding-block memory `K_sharp(d) = ⌊(d + 1) / 3⌋`. -/
def K_sharp (d : Nat) : Nat := (d + 1) / 3

theorem K_sharp_le_K_d (d : Nat) : K_sharp d ≤ K_d d := by
  unfold K_sharp K_d; omega

abbrev Block3 : Type := Bool × Bool × Bool

/-- 3-step column block `C_d(m) = (c_d(3m), c_d(3m+1), c_d(3m+2))` on a zero-boundary evolution. -/
def colBlock (L : Nat → Bool) (d m : Nat) : Block3 :=
  (zrow L (3 * m) d, zrow L (3 * m + 1) d, zrow L (3 * m + 2) d)

/-- Adjacent-column 3-step block pair `(C_d(m), C_{d+1}(m)) ∈ {0,1}^3 × {0,1}^3`. -/
def jointBlock (L : Nat → Bool) (d m : Nat) : Block3 × Block3 :=
  (colBlock L d m, colBlock L (d + 1) m)

/-- Bare `(0, u_m, 1)` skeleton predicate on `[t0, t0 + N)` (`0` forbidden gate words). -/
def Skeleton001Trace (L : Nat → Bool) (t0 N : Nat) : Prop :=
  ∀ j, j < N → fits3 colPattern001s (j % 3) (zrow L (t0 + j) 1) = true

/-- Canonical bare `(0, u_m, 1)` depth-1 column sequence associated to a phase stream `u`. -/
def bareStream (u : Nat → Bool) (t : Nat) : Bool :=
  if t % 3 = 1 then u (t / 3) else decide (t % 3 = 2)

theorem bareStream_fits3 (u : Nat → Bool) (m j : Nat) :
    fits3 colPattern001s (j % 3) (bareStream u (3 * m + j)) = true := by
  rw [fits3_001s]
  unfold bareStream
  have hmod : (3 * m + j) % 3 = j % 3 := by omega
  rw [hmod]
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h <;> simp [h]

theorem pk_lt_pow2 (f : Nat → Bool) (n : Nat) : pk f n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit (n := n)
  intro i hi; rw [pk_bit]; simp [show ¬ i < n by omega]

noncomputable def skelTr : Nat → Nat → Nat :=
  Nat.rec (fun _ => nat_lit 0) (fun _ ih u =>
    ((nat_lit 4) ||| ((u &&& (nat_lit 1)) <<< (nat_lit 1))) |||
      ((ih (u >>> (nat_lit 1))) <<< (nat_lit 3)))

noncomputable def pairFast (trace : Nat) : Nat → Nat × Nat :=
  Nat.rec (nat_lit 0, trace) (fun _ ih =>
    (ih.2, (ih.2 >>> (nat_lit 1)) ^^^ (ih.2 ||| ih.1)))

noncomputable def obsCode6 (d nTrples w : Nat) : Nat :=
  let p := pairFast (skelTr nTrples w) d
  (p.1 &&& (nat_lit 7)) ||| ((p.2 &&& (nat_lit 7)) <<< (nat_lit 3))

theorem pairFast_eq_pair (trace : Nat) : ∀ d, pairFast trace d = pair trace d
  | 0 => rfl
  | d + 1 => by
    change ((pairFast trace d).2, ((pairFast trace d).2 >>> 1) ^^^
      ((pairFast trace d).2 ||| (pairFast trace d).1)) = pair trace (d + 1)
    rw [pairFast_eq_pair trace d]; rfl

theorem skelTr_bit : ∀ n u j, (skelTr n u).testBit j =
    (decide (j < 3 * n) && tripleBit u j)
  | 0, _, _ => by change (0 : Nat).testBit _ = _; simp
  | n + 1, u, j => by
    change (((4 ||| ((u &&& 1) <<< 1)) ||| ((skelTr n (u >>> 1)) <<< 3))).testBit j = _
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
        skelTr_bit n (u >>> 1)]
    by_cases hj3 : j < 3
    · have hlt : j < 3 * (n + 1) := by omega
      have hge3 : ¬ 3 ≤ j := by omega
      simp only [hlt, decide_true, Bool.true_and, hge3, decide_false, Bool.false_and, Bool.or_false]
      unfold tripleBit
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · have h4 : (4 : Nat).testBit 0 = false := by decide
        rw [h4]; simp
      · have h4 : (4 : Nat).testBit 1 = false := by decide
        have h1 : (1 : Nat).testBit 0 = true := by decide
        rw [h4, Bool.false_or]
        simp only [Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self, Nat.testBit_and, h1, Bool.and_true]
        rfl
      · have h4 : (4 : Nat).testBit 2 = true := by decide
        rw [h4, Bool.true_or]; rfl
    · have hge3 : 3 ≤ j := by omega
      have h4 : (4 : Nat).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge3))
      have h1 : (u &&& 1).testBit (j - 1) = false := by
        have hlt2 : (u &&& 1) < 2 ^ 1 := by
          change (u &&& (2 ^ 1 - 1)) < 2
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [h4, h1, Bool.and_false, Bool.false_or, Bool.false_or]
      simp only [hge3, decide_true, Bool.true_and]
      by_cases hlt : j < 3 * (n + 1)
      · have hlt' : j - 3 < 3 * n := by omega
        simp only [hlt, hlt', decide_true, Bool.true_and]
        unfold tripleBit
        rw [show (j - 3) % 3 = j % 3 by omega]
        by_cases hm1 : j % 3 = 1
        · simp only [hm1, ↓reduceIte, Nat.testBit_shiftRight, show 1 + (j - 3) / 3 = j / 3 by omega]
        · simp only [hm1, ↓reduceIte]
      · have hlt' : ¬ (j - 3 < 3 * n) := by omega
        simp [hlt, hlt']

private theorem testBit_seven (i : Nat) : (7 : Nat).testBit i = decide (i < 3) := by
  by_cases hi : i < 3
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  · have hge : 3 ≤ i := by omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
    simp [hi]

theorem obsCode6_bit_lo (d nTr w i : Nat) (hi : i < 3) :
    (obsCode6 d nTr w).testBit i = (pair (skelTr nTr w) d).1.testBit i := by
  unfold obsCode6
  rw [pairFast_eq_pair, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, testBit_seven]
  simp [hi, show ¬ 3 ≤ i by omega]

theorem obsCode6_bit_hi (d nTr w i : Nat) (hi : i < 3) :
    (obsCode6 d nTr w).testBit (i + 3) = (pair (skelTr nTr w) d).2.testBit i := by
  unfold obsCode6
  rw [pairFast_eq_pair, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
      testBit_seven, testBit_seven]
  simp [hi, show ¬ (i + 3 < 3) by omega, show 3 ≤ i + 3 by omega, show i + 3 - 3 = i by omega]

theorem obsCode6_lt_64 (d nTr w : Nat) : obsCode6 d nTr w < 64 := by
  change obsCode6 d nTr w < 2 ^ 6
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold obsCode6
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
      testBit_seven, testBit_seven]
  simp [show ¬ i < 3 by omega, show 3 ≤ i by omega, show ¬ (i - 3 < 3) by omega]

def decodeObs6 (o : Nat) : Block3 × Block3 :=
  ((o.testBit 0, o.testBit 1, o.testBit 2), (o.testBit 3, o.testBit 4, o.testBit 5))

/-- 1D sliding-block observation map on `K_d + 1` free phase bits (`K_d = ⌊(d + 3)/3⌋`). -/
noncomputable def blockObs (d : Nat) (f : Nat → Bool) : Block3 × Block3 :=
  decodeObs6 (obsCode6 d (K_d d + 2) (pk f (K_d d + 1)))

/-- Sharp 1D sliding-block observation map on `K_sharp(d) + 1` free phase bits. -/
noncomputable def blockObsSharp (d : Nat) (f : Nat → Bool) : Block3 × Block3 :=
  decodeObs6 (obsCode6 d (K_sharp d + 2) (pk f (K_sharp d + 1)))

private theorem zrow_eq_skelTr_of_skeleton (L : Nat → Bool) (t0 d nTr nPk : Nat)
    (hnTr : d + 3 ≤ 3 * nTr) (hnPk : K_sharp d + 1 ≤ nPk)
    (hS : Skeleton001Trace L t0 (d + 3)) :
    ∀ j, j < d + 3 →
      zrow L (t0 + j) 1 =
        (skelTr nTr (pk (fun i => zrow L (t0 + 3 * i + 1) 1) nPk)).testBit j := by
  intro j hj
  rw [skelTr_bit]
  have hj3 : j < 3 * nTr := by omega
  simp only [hj3, decide_true, Bool.true_and]
  have hf := hS j hj
  rw [fits3_001s] at hf
  unfold tripleBit
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with e | e | e
  · simp only [e] at hf ⊢; simpa using hf
  · simp only [e, ↓reduceIte, pk_bit]
    have hdiv : j / 3 < nPk := by unfold K_sharp at hnPk; omega
    simp only [hdiv, decide_true, Bool.true_and, show t0 + 3 * (j / 3) + 1 = t0 + j by omega]
  · simp only [e] at hf ⊢; simpa using hf

private theorem obsCode6_eq_jointBlock (L : Nat → Bool) (t0 d nTr nPk : Nat)
    (hnTr : d + 3 ≤ 3 * nTr) (hnPk : K_sharp d + 1 ≤ nPk)
    (hS : Skeleton001Trace L t0 (d + 3)) :
    decodeObs6 (obsCode6 d nTr (pk (fun i => zrow L (t0 + 3 * i + 1) 1) nPk)) =
      ((zrow L t0 d, zrow L (t0 + 1) d, zrow L (t0 + 2) d),
       (zrow L t0 (d + 1), zrow L (t0 + 1) (d + 1), zrow L (t0 + 2) (d + 1))) := by
  have htr := zrow_eq_skelTr_of_skeleton L t0 d nTr nPk hnTr hnPk hS
  have ps0 := pair_sound L t0 _ (d + 3) htr d 0 (by omega)
  have ps1 := pair_sound L t0 _ (d + 3) htr d 1 (by omega)
  have ps2 := pair_sound L t0 _ (d + 3) htr d 2 (by omega)
  unfold decodeObs6
  rw [obsCode6_bit_lo d nTr _ 0 (by omega), obsCode6_bit_lo d nTr _ 1 (by omega),
      obsCode6_bit_lo d nTr _ 2 (by omega),
      show (3 : Nat) = 0 + 3 from rfl, obsCode6_bit_hi d nTr _ 0 (by omega),
      show (4 : Nat) = 1 + 3 from rfl, obsCode6_bit_hi d nTr _ 1 (by omega),
      show (5 : Nat) = 2 + 3 from rfl, obsCode6_bit_hi d nTr _ 2 (by omega),
      ps0.1, ps1.1, ps2.1, ps0.2, ps1.2, ps2.2, Nat.add_zero]

/-- **Local Sliding-Block Representation (`d + 3` ticks).** -/
theorem jointBlock_eq_blockMap_local (L : Nat → Bool) (d m : Nat)
    (hS : Skeleton001Trace L (3 * m) (d + 3)) :
    jointBlock L d m = blockObs d (fun i => zrow L (3 * (m + i) + 1) 1) := by
  unfold blockObs jointBlock colBlock
  have heq : (fun i => zrow L (3 * (m + i) + 1) 1) = (fun i => zrow L (3 * m + 3 * i + 1) 1) := by
    funext i; congr 2; omega
  rw [heq]
  exact (obsCode6_eq_jointBlock L (3 * m) d (K_d d + 2) (K_d d + 1)
    (by unfold K_d; omega) (by unfold K_sharp K_d; omega) hS).symm

/-- **Sliding-Block Representation (`jointBlock_eq_blockMap`).**
For any ZBL start `L` satisfying the bare `(0, u_m, 1)` skeleton on `[0, 3 * (m + K_d d + 1))`,
`(C_d(m), C_{d+1}(m))` equals `blockObs d (fun i => zrow L (3 * (m + i) + 1) 1)`. -/
theorem jointBlock_eq_blockMap (L : Nat → Bool) (d m : Nat)
    (hS : Skeleton001Trace L 0 (3 * (m + K_d d + 1))) :
    jointBlock L d m = blockObs d (fun i => zrow L (3 * (m + i) + 1) 1) := by
  apply jointBlock_eq_blockMap_local
  intro j hj
  have h0 := hS (3 * m + j) (by unfold K_d; omega)
  rwa [Nat.zero_add, show (3 * m + j) % 3 = j % 3 by omega] at h0

/-- **Sharp Memory Factorization (`blockObs_eq_sharp`).**
The sliding-block map `blockObs d` (`K_d = ⌊(d + 3)/3⌋`) factors through `K_sharp(d) = ⌊(d + 1)/3⌋`. -/
theorem blockObs_eq_sharp (d : Nat) (f : Nat → Bool) :
    blockObs d f = blockObsSharp d f := by
  let L := lam (bareStream f)
  have hcol : ∀ t, zrow L t 1 = bareStream f t := (realization (bareStream f)).1
  have hS : Skeleton001Trace L 0 (d + 3) := by
    intro j _
    rw [Nat.zero_add, hcol j]
    simpa using bareStream_fits3 f 0 j
  have hf : (fun i => zrow L (0 + 3 * i + 1) 1) = f := by
    funext i
    rw [Nat.zero_add, hcol (3 * i + 1)]
    unfold bareStream
    simp [show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega]
  have h1 := obsCode6_eq_jointBlock L 0 d (K_d d + 2) (K_d d + 1)
    (by unfold K_d; omega) (by unfold K_sharp K_d; omega) hS
  have h2 := obsCode6_eq_jointBlock L 0 d (K_sharp d + 2) (K_sharp d + 1)
    (by unfold K_sharp; omega) (Nat.le_refl _) hS
  rw [hf] at h1 h2
  exact h1.trans h2.symm

/-- Top-edge pivot phase `φ(d) = 2 - ((d + 1) mod 3) ∈ {0, 1, 2}` for `C_{d+1}`. -/
def pivotPhase (d : Nat) : Nat := 2 - ((d + 1) % 3)

theorem pivotPhase_lt_three (d : Nat) : pivotPhase d < 3 := by
  unfold pivotPhase; omega

theorem pivotPhase_add_depth (d : Nat) : pivotPhase d + d = 3 * K_sharp d + 1 := by
  unfold pivotPhase K_sharp; omega

/-- **Universal Top-Edge Triangularity (`∀ d ∈ ℕ`).**
At every depth `d`, phase `pivotPhase d` of `C_{d+1}(m)` depends purely affinely on
`u_{m + K_sharp(d)}`. -/
theorem block_top_bit_pivot (L₁ L₂ : Nat → Bool) (d m : Nat)
    (hS₁ : Skeleton001Trace L₁ (3 * m) (d + 3))
    (hS₂ : Skeleton001Trace L₂ (3 * m) (d + 3))
    (hpre : ∀ i, i < K_sharp d →
      zrow L₁ (3 * (m + i) + 1) 1 = zrow L₂ (3 * (m + i) + 1) 1) :
    xor (zrow L₁ (3 * m + pivotPhase d) (d + 1)) (zrow L₂ (3 * m + pivotPhase d) (d + 1)) =
      xor (zrow L₁ (3 * (m + K_sharp d) + 1) 1) (zrow L₂ (3 * (m + K_sharp d) + 1) 1) := by
  rw [history_eq_recon L₁ (d + 1) (3 * m + pivotPhase d),
      history_eq_recon L₂ (d + 1) (3 * m + pivotPhase d)]
  have hag : ∀ j, j < d →
      zrow L₁ (3 * m + pivotPhase d + j) 1 = zrow L₂ (3 * m + pivotPhase d + j) 1 := by
    intro j hj
    have hlt : pivotPhase d + j < 3 * K_sharp d + 1 := by
      have := pivotPhase_add_depth d; omega
    have hlt2 : pivotPhase d + j < d + 3 := by
      have := pivotPhase_lt_three d; omega
    have f1 := hS₁ (pivotPhase d + j) hlt2
    have f2 := hS₂ (pivotPhase d + j) hlt2
    rw [fits3_001s] at f1 f2
    rw [show 3 * m + pivotPhase d + j = 3 * m + (pivotPhase d + j) by omega]
    rcases (by omega : (pivotPhase d + j) % 3 = 0 ∨ (pivotPhase d + j) % 3 = 1 ∨
        (pivotPhase d + j) % 3 = 2) with e | e | e
    · simp only [e] at f1 f2
      have b1 : zrow L₁ (3 * m + (pivotPhase d + j)) 1 = false := by simpa using f1
      have b2 : zrow L₂ (3 * m + (pivotPhase d + j)) 1 = false := by simpa using f2
      rw [b1, b2]
    · have hdiv : (pivotPhase d + j) / 3 < K_sharp d := by omega
      have hp := hpre ((pivotPhase d + j) / 3) hdiv
      rwa [show 3 * (m + (pivotPhase d + j) / 3) + 1 = 3 * m + (pivotPhase d + j) by omega] at hp
    · simp only [e] at f1 f2
      have b1 : zrow L₁ (3 * m + (pivotPhase d + j)) 1 = true := by simpa using f1
      have b2 : zrow L₂ (3 * m + (pivotPhase d + j)) 1 = true := by simpa using f2
      rw [b1, b2]
  have haff := recon_aff d (fun t => zrow L₁ t 1) (fun t => zrow L₂ t 1) (3 * m + pivotPhase d) hag
  rw [haff]
  congr 1 <;> (congr 1; have := pivotPhase_add_depth d; omega)

/-- **Zero Forward Splits Across All Depths (`∀ d ∈ ℕ`).**
No state `x < 2^(K_sharp d)` produces the same 6-bit adjacent-column block observation on next bits `0` and `1`. -/
theorem no_forward_split_all_d (d x : Nat) (hx : x < 2 ^ K_sharp d) :
    obsCode6 d (K_sharp d + 2) x ≠
      obsCode6 d (K_sharp d + 2) (x ||| (1 <<< K_sharp d)) := by
  intro heq
  let f₀ : Nat → Bool := fun i => x.testBit i
  let f₁ : Nat → Bool := fun i => (x ||| (1 <<< K_sharp d)).testBit i
  let L₀ := lam (bareStream f₀)
  let L₁ := lam (bareStream f₁)
  have hc₀ : ∀ t, zrow L₀ t 1 = bareStream f₀ t := (realization (bareStream f₀)).1
  have hc₁ : ∀ t, zrow L₁ t 1 = bareStream f₁ t := (realization (bareStream f₁)).1
  have hS₀ : Skeleton001Trace L₀ 0 (d + 3) := fun j _ => by
    rw [Nat.zero_add, hc₀ j]; simpa using bareStream_fits3 f₀ 0 j
  have hS₁ : Skeleton001Trace L₁ 0 (d + 3) := fun j _ => by
    rw [Nat.zero_add, hc₁ j]; simpa using bareStream_fits3 f₁ 0 j
  have hpk₀ : pk (fun i => zrow L₀ (0 + 3 * i + 1) 1) (K_sharp d + 1) = x := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [pk_bit]
    by_cases hi : i < K_sharp d + 1
    · simp only [hi, decide_true, Bool.true_and, Nat.zero_add, hc₀ (3 * i + 1)]
      unfold bareStream f₀
      simp [show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega]
    · simp only [hi, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))).symm
  have hpk₁ : pk (fun i => zrow L₁ (0 + 3 * i + 1) 1) (K_sharp d + 1) =
      x ||| (1 <<< K_sharp d) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [pk_bit]
    by_cases hi : i < K_sharp d + 1
    · simp only [hi, decide_true, Bool.true_and, Nat.zero_add, hc₁ (3 * i + 1)]
      unfold bareStream f₁
      simp [show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega]
    · simp only [hi, decide_false, Bool.false_and]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hx' : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have h1' : (1 : Nat).testBit (i - K_sharp d) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      simp [hx', h1']
  have hj₀ := obsCode6_eq_jointBlock L₀ 0 d (K_sharp d + 2) (K_sharp d + 1)
    (by unfold K_sharp; omega) (Nat.le_refl _) hS₀
  have hj₁ := obsCode6_eq_jointBlock L₁ 0 d (K_sharp d + 2) (K_sharp d + 1)
    (by unfold K_sharp; omega) (Nat.le_refl _) hS₁
  rw [hpk₀] at hj₀; rw [hpk₁, ← heq] at hj₁
  have hsame := hj₀.symm.trans hj₁
  have hpiv := block_top_bit_pivot L₀ L₁ d 0
    (by simpa using hS₀) (by simpa using hS₁) (fun i hi => by
      rw [hc₀ (3 * (0 + i) + 1), hc₁ (3 * (0 + i) + 1)]
      unfold bareStream f₀ f₁
      simp only [show (3 * (0 + i) + 1) % 3 = 1 by omega, ↓reduceIte,
        show (3 * (0 + i) + 1) / 3 = i by omega, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [show ¬ K_sharp d ≤ i by omega])
  have hphi_eq : zrow L₀ (3 * 0 + pivotPhase d) (d + 1) = zrow L₁ (3 * 0 + pivotPhase d) (d + 1) := by
    have hphi := pivotPhase_lt_three d
    injection hsame with _ h2
    injection h2 with e0 e12
    injection e12 with e1 e2
    rcases (by omega : pivotPhase d = 0 ∨ pivotPhase d = 1 ∨ pivotPhase d = 2) with e | e | e
    · rw [e]; simpa using e0
    · rw [e]; simpa using e1
    · rw [e]; simpa using e2
  rw [hphi_eq, Bool.xor_self] at hpiv
  rw [hc₀ (3 * (0 + K_sharp d) + 1), hc₁ (3 * (0 + K_sharp d) + 1)] at hpiv
  unfold bareStream f₀ f₁ at hpiv
  simp only [show (3 * (0 + K_sharp d) + 1) % 3 = 1 by omega, ↓reduceIte,
    show (3 * (0 + K_sharp d) + 1) / 3 = K_sharp d by omega, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self] at hpiv
  have hxtop : x.testBit (K_sharp d) = false := Nat.testBit_lt_two_pow hx
  have h10 : (1 : Nat).testBit 0 = true := by decide
  rw [hxtop, h10] at hpiv
  cases hpiv


/-! ### Part 2: Pure-Future Collision Family Across All Depths `d ≥ 15` -/

private theorem d15_merge_check : obsCode6 15 7 62 = obsCode6 15 7 63 := by decide +kernel

/-- **Pure-Future Collision Family from Depth `15` (`pure_future_collision_ge_15`).**
For every depth `d ≥ 15`, two bare-skeleton ZBL starts realizing `u = (0, 1, 1, 1, …)` and
`v = (1, 1, 1, 1, …)` disagree at `t = 1` (`u_0 ≠ v_0`) yet have identical `(c_d(t), c_{d+1}(t))`
for all `t ∈ ℕ`. Hence no pure-future (`L_- = 0`) block decoder exists at any `d ≥ 15`. -/
theorem pure_future_collision_ge_15 (d : Nat) (hd : 15 ≤ d) :
    ∃ L₀ L₁ : Nat → Bool,
      (∀ t, fits3 colPattern001s (t % 3) (zrow L₀ t 1) = true) ∧
      (∀ t, fits3 colPattern001s (t % 3) (zrow L₁ t 1) = true) ∧
      zrow L₀ 1 1 = false ∧ zrow L₁ 1 1 = true ∧
      ∀ t, zrow L₀ t d = zrow L₁ t d ∧ zrow L₀ t (d + 1) = zrow L₁ t (d + 1) := by
  let u₀ : Nat → Bool := fun i => decide (0 < i)
  let u₁ : Nat → Bool := fun _ => true
  let L₀ := lam (bareStream u₀)
  let L₁ := lam (bareStream u₁)
  have hc₀ : ∀ t, zrow L₀ t 1 = bareStream u₀ t := (realization (bareStream u₀)).1
  have hc₁ : ∀ t, zrow L₁ t 1 = bareStream u₁ t := (realization (bareStream u₁)).1
  have hS₀ : ∀ t, fits3 colPattern001s (t % 3) (zrow L₀ t 1) = true := fun t => by
    rw [hc₀ t]; simpa using bareStream_fits3 u₀ 0 t
  have hS₁ : ∀ t, fits3 colPattern001s (t % 3) (zrow L₁ t 1) = true := fun t => by
    rw [hc₁ t]; simpa using bareStream_fits3 u₁ 0 t
  have hag15 : ∀ t, zrow L₀ t 15 = zrow L₁ t 15 ∧ zrow L₀ t 16 = zrow L₁ t 16 := by
    intro t
    have hloc₀ : Skeleton001Trace L₀ (3 * (t / 3)) 18 := fun j _ => by
      have := hS₀ (3 * (t / 3) + j); rwa [show (3 * (t / 3) + j) % 3 = j % 3 by omega] at this
    have hloc₁ : Skeleton001Trace L₁ (3 * (t / 3)) 18 := fun j _ => by
      have := hS₁ (3 * (t / 3) + j); rwa [show (3 * (t / 3) + j) % 3 = j % 3 by omega] at this
    have hj₀ := obsCode6_eq_jointBlock L₀ (3 * (t / 3)) 15 7 6 (by omega) (by unfold K_sharp; omega) hloc₀
    have hj₁ := obsCode6_eq_jointBlock L₁ (3 * (t / 3)) 15 7 6 (by omega) (by unfold K_sharp; omega) hloc₁
    have hobs : obsCode6 15 7 (pk (fun i => zrow L₀ (3 * (t / 3) + 3 * i + 1) 1) 6) =
        obsCode6 15 7 (pk (fun i => zrow L₁ (3 * (t / 3) + 3 * i + 1) 1) 6) := by
      by_cases hm : t / 3 = 0
      · rw [hm]
        have hp₀ : pk (fun i => zrow L₀ (3 * 0 + 3 * i + 1) 1) 6 = 62 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [pk_bit]
          by_cases hi : i < 6
          · simp only [hi, decide_true, Bool.true_and, hc₀ (3 * 0 + 3 * i + 1)]
            unfold bareStream u₀
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · simp only [hi, decide_false, Bool.false_and]
            exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 62 < 2 ^ 6)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))).symm
        have hp₁ : pk (fun i => zrow L₁ (3 * 0 + 3 * i + 1) 1) 6 = 63 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [pk_bit]
          by_cases hi : i < 6
          · simp only [hi, decide_true, Bool.true_and, hc₁ (3 * 0 + 3 * i + 1)]
            unfold bareStream u₁
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · simp only [hi, decide_false, Bool.false_and]
            exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))).symm
        rw [hp₀, hp₁]; exact d15_merge_check
      · congr 1
        apply Nat.eq_of_testBit_eq; intro i
        rw [pk_bit, pk_bit]
        by_cases hi : i < 6
        · simp only [hi, decide_true, Bool.true_and,
            hc₀ (3 * (t / 3) + 3 * i + 1), hc₁ (3 * (t / 3) + 3 * i + 1)]
          unfold bareStream u₀ u₁
          simp [show (3 * (t / 3) + 3 * i + 1) % 3 = 1 by omega,
                show 0 < (3 * (t / 3) + 3 * i + 1) / 3 by omega]
        · simp [hi]
    rw [hobs] at hj₀
    have hpair := hj₀.symm.trans hj₁
    injection hpair with h1 h2
    injection h1 with a0 a12; injection a12 with a1 a2
    injection h2 with b0 b12; injection b12 with b1 b2
    rcases (by omega : t = 3 * (t / 3) ∨ t = 3 * (t / 3) + 1 ∨ t = 3 * (t / 3) + 2) with ht | ht | ht
    · rw [← ht] at a0 b0; exact ⟨a0, b0⟩
    · rw [← ht] at a1 b1; exact ⟨a1, b1⟩
    · rw [← ht] at a2 b2; exact ⟨a2, b2⟩
  refine ⟨L₀, L₁, hS₀, hS₁, ?_, ?_, fun t => ?_⟩
  · rw [hc₀ 1]; rfl
  · rw [hc₁ 1]; rfl
  · have hstep := agree_deeper_of_adjacent_agree L₀ L₁ t (d - 15 + 1) 15
      (fun i _ => hag15 (t + i)) (d - 15) 0 (by omega)
    simpa [show 15 + (d - 15) = d by omega] using hstep


end Ruliology.CellularAutomata.Rule30PeriodThreeBlockObservables
