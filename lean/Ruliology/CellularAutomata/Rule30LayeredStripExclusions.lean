module

public import Ruliology.CellularAutomata.Rule30LayeredStripCertificates
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Data
public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Part0
public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Part1
public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Part2
public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Part3
public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Part4
public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Part5
public import Ruliology.CellularAutomata.Rule30Certificates.Layered000011111111Data
public import Ruliology.CellularAutomata.Rule30Certificates.Layered000011111111Check

/-!
# Rule 30 never eventually repeats `00111111`, `000011111111` or `0^4 1^q` (`q ≥ 8`)

Instances of the checker in `Rule30LayeredStripCertificates`, for every column of every
configuration with a leftmost black cell and for the center column of the single-cell seed,
after any finite transient:

- `not_eventually_00111111_leftmost`, `not_eventually_00111111_rot_leftmost`,
  `not_eventually_00111111_center`: the word `00111111` and each of its rotations. The ladder
  reaches width `33`, with `19,338` leaves and periodic leaves of periods up to `21`; its data is
  in `Rule30Certificates.Layered00111111Data`, and its leaves are checked in
  `Layered00111111Part0` to `Part5`.
- `not_eventually_000011111111_leftmost`, `not_eventually_000011111111_center`: the word
  `000011111111`, through its rotation `111111110000`. The ladder reaches width `20`, with
  `4,276` leaves, and its width-`12` leaves are checked together by `checkBaseLevels`
  (`Rule30Certificates.Layered000011111111Data` and `Layered000011111111Check`).
- `not_eventually_zeros4_ones_ge8_leftmost`, `not_eventually_zeros4_ones_ge8_center`: the words
  `0^4 1^q` for every `q ≥ 8`, from the case `q = 8` and
  `Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs` for `q ≥ 9`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripExclusions

open Rule30Jen Rule30Prize Rule30Realization Rule30PeriodTwoSideways
open Rule30FiniteConfigs Rule30FiniteMaskedJen Rule30StripCertificates
open Rule30FiniteStrips Rule30FastImage Rule30WordRotation
open Rule30FiniteBlackRuns Rule30LayeredStripCertificates

private theorem band_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

/-! ### Flagship certified exclusion 1: `00111111` (period 8) -/

/-- Combined root check for the width-33 `00111111` ladder certificate. -/
theorem c8_checkSub_ok :
    checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 0 0 c8_root = true :=
  (band_true (band_true c8_sub_0_ok (band_true (band_true (band_true c8_sub_1_ok (band_true c8_sub_2_ok (band_true c8_sub_3_ok (band_true (band_true c8_sub_4_ok (band_true (band_true c8_sub_5_ok (band_true c8_sub_6_ok (band_true c8_sub_7_ok (band_true (band_true (band_true c8_sub_8_ok (band_true c8_sub_9_ok c8_sub_10_ok)) c8_sub_11_ok) c8_sub_12_ok)))) (band_true c8_sub_13_ok (band_true (band_true c8_sub_14_ok (band_true c8_sub_15_ok c8_sub_16_ok)) c8_sub_17_ok)))) (band_true (band_true c8_sub_18_ok (band_true c8_sub_19_ok (band_true c8_sub_20_ok c8_sub_21_ok))) (band_true c8_sub_22_ok (band_true c8_sub_23_ok c8_sub_24_ok))))))) c8_sub_25_ok) (band_true c8_sub_26_ok (band_true c8_sub_27_ok (band_true (band_true (band_true c8_sub_28_ok (band_true (band_true c8_sub_29_ok c8_sub_30_ok) c8_sub_31_ok)) (band_true (band_true (band_true (band_true c8_sub_32_ok c8_sub_33_ok) (band_true (band_true c8_sub_34_ok c8_sub_35_ok) c8_sub_36_ok)) c8_sub_37_ok) (band_true c8_sub_38_ok (band_true (band_true c8_sub_39_ok c8_sub_40_ok) c8_sub_41_ok)))) (band_true (band_true (band_true c8_sub_42_ok (band_true c8_sub_43_ok (band_true (band_true c8_sub_44_ok (band_true (band_true (band_true c8_sub_45_ok c8_sub_46_ok) c8_sub_47_ok) c8_sub_48_ok)) c8_sub_49_ok))) c8_sub_50_ok) c8_sub_51_ok)))))) (band_true (band_true (band_true (band_true (band_true (band_true c8_sub_52_ok (band_true c8_sub_53_ok (band_true (band_true (band_true c8_sub_54_ok c8_sub_55_ok) (band_true (band_true c8_sub_56_ok c8_sub_57_ok) c8_sub_58_ok)) c8_sub_59_ok))) c8_sub_60_ok) c8_sub_61_ok) (band_true c8_sub_62_ok (band_true (band_true (band_true c8_sub_63_ok (band_true c8_sub_64_ok c8_sub_65_ok)) c8_sub_66_ok) c8_sub_67_ok))) c8_sub_68_ok) (band_true c8_sub_69_ok (band_true c8_sub_70_ok (band_true (band_true (band_true (band_true c8_sub_71_ok (band_true c8_sub_72_ok (band_true (band_true (band_true (band_true c8_sub_73_ok c8_sub_74_ok) c8_sub_75_ok) c8_sub_76_ok) c8_sub_77_ok))) (band_true c8_sub_78_ok (band_true (band_true (band_true c8_sub_79_ok c8_sub_80_ok) c8_sub_81_ok) (band_true c8_sub_82_ok c8_sub_83_ok)))) c8_sub_84_ok) (band_true c8_sub_85_ok (band_true (band_true (band_true (band_true c8_sub_86_ok (band_true (band_true c8_sub_87_ok c8_sub_88_ok) c8_sub_89_ok)) c8_sub_90_ok) (band_true c8_sub_91_ok c8_sub_92_ok)) c8_sub_93_ok)))))))

/-- **Unconditional exclusion of `00111111` (every column of every left-finite configuration).** -/
theorem not_eventually_00111111_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int) :
    ¬ Rule30FiniteStrips.EventuallyWord x j [false, false, true, true, true, true, true, true] :=
  not_eventuallyWord_of_layered_leftmost hlo hzero j c8_word c8_bmAt c8_nbmAt c8_ptable c8_root
    (by decide) c8_bmSpec_ok c8_bounds_ok c8_checkSub_ok

/-- **Unconditional exclusion of every rotation of `00111111` (every column, left-finite).** -/
theorem not_eventually_00111111_rot_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    {u v : List Bool} (huv : u ++ v = [false, false, true, true, true, true, true, true]) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (v ++ u) := by
  intro hrot
  have hpos : 0 < (v ++ u).length := by
    have hlen := congrArg List.length huv
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega
  have h0 := eventuallyWord_swap hpos hrot
  rw [huv] at h0
  exact not_eventually_00111111_leftmost hlo hzero j h0

/-- **Unconditional exclusion of `00111111` on the single-seed center column.** -/
theorem not_eventually_00111111_center :
    ¬ Rule30StripCertificates.EventuallyWord [false, false, true, true, true, true, true, true] :=
  not_eventuallyWord_of_layered_center c8_word c8_bmAt c8_nbmAt c8_ptable c8_root
    (by decide) c8_bmSpec_ok c8_bounds_ok c8_checkSub_ok

/-! ### Flagship certified exclusion 2: `000011111111` and the infinite family `0^4 1^q` (`q ≥ 8`) -/

/-- **Unconditional exclusion of `000011111111` (`0^4 1^8`, every column, left-finite).** -/
theorem not_eventually_000011111111_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int) :
    ¬ Rule30FiniteStrips.EventuallyWord x j
      [false, false, false, false, true, true, true, true, true, true, true, true] := by
  have hbase : checkBaseLevels c12_word c12_bmAt c12_nbmAt c12e_bmAt c12e_nbmAt
      (fullSet 12) (fullSet 13) c12_ptable c12_root c12_baseLevels = true := by
    rw [← c12_full_ok, ← c12e_full_ok]; exact c12_baseLevels_ok
  have hskip : checkSubSkip c12_word c12_bmAt c12_nbmAt c12_ptable c12_root
      (baseUnion c12_baseLevels) 0 0 c12_root = true := by
    rw [← c12_skipMask_ok]; exact c12_checkSubSkip_ok
  have h12 : ¬ Rule30FiniteStrips.EventuallyWord x j c12_word :=
    not_eventuallyWord_of_layered_base_leftmost hlo hzero j c12_word c12_bmAt c12_nbmAt
      c12e_bmAt c12e_nbmAt c12_ptable c12_root c12_baseLevels (by decide)
      c12_bmSpec_ok c12e_bmSpec_ok c12_bounds_ok hbase hskip
  intro hword
  exact h12 (eventuallyWord_swap
    (u := [false, false, false, false])
    (v := [true, true, true, true, true, true, true, true]) (by decide) hword)

/-- **Unconditional exclusion of `000011111111` (`0^4 1^8`) on the single-seed center column.** -/
theorem not_eventually_000011111111_center :
    ¬ Rule30StripCertificates.EventuallyWord
      [false, false, false, false, true, true, true, true, true, true, true, true] := by
  intro ⟨T0, hT⟩
  refine not_eventually_000011111111_leftmost (x := Rule30Realization.seed) (lo := 0)
    rfl (fun p hp => decide_eq_false (by omega)) 0 ⟨T0, ?_⟩
  intro t ht
  rw [Rule30Realization.evol_seed]
  exact hT t ht

private theorem getD_zeros4_ones (q idx : Nat) (hidx : idx < 4 + q) :
    (List.replicate 4 false ++ List.replicate q true).getD idx false = decide (4 ≤ idx) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h4 : idx < 4
  · rw [List.getElem?_append_left (by simp; omega)]
    have hdec : decide (4 ≤ idx) = false := decide_eq_false (by omega)
    rw [hdec]
    match idx, h4 with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [show idx - 4 < q by omega, show 4 ≤ idx by omega]

/-- **Infinite family exclusion `0^4 1^q` for all `q ≥ 8` (every column, left-finite).**
Combines the width-20 layered certificate at `q = 8` (`not_eventually_000011111111_leftmost`)
with `Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs` for every `q ≥ 9`. -/
theorem not_eventually_zeros4_ones_ge8_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate 4 false ++ List.replicate q true) := by
  by_cases hq8 : q = 8
  · subst hq8
    exact not_eventually_000011111111_leftmost hlo hzero j
  · have hq9 : 9 ≤ q := by omega
    intro ⟨T0, hT⟩
    have hlen : (List.replicate 4 false ++ List.replicate q true).length = 4 + q := by simp; omega
    have hval : ∀ t, T0 ≤ t → evol x t j = decide (4 ≤ (t - T0) % (4 + q)) := by
      intro t ht
      rw [hT t ht, hlen]
      exact getD_zeros4_ones q ((t - T0) % (4 + q)) (Nat.mod_lt _ (by omega))
    refine not_eventuallyPeriodic_of_long_one_runs hlo hzero j (T := T0)
      (fun u hu h9 h8 s hs => ?_) ⟨T0, 4 + q, by omega, fun t ht => ?_⟩
    · rw [hval (u + 9) (by omega)] at h9
      rw [hval (u + 8) (by omega)] at h8
      have hr9 : (u + 9 - T0) % (4 + q) < 4 := by
        simp only [decide_eq_false_iff_not, Nat.not_le] at h9; exact h9
      have hr8 : 4 ≤ (u + 8 - T0) % (4 + q) := of_decide_eq_true h8
      have hstep1 : (u + 9 - T0) % (4 + q) = ((u + 8 - T0) % (4 + q) + 1) % (4 + q) := by
        rw [show u + 9 - T0 = (u + 8 - T0) + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by omega : 1 < 4 + q)]
      have hrem8_lt : (u + 8 - T0) % (4 + q) < 4 + q := Nat.mod_lt _ (by omega)
      have hrem8 : (u + 8 - T0) % (4 + q) = 3 + q := by
        by_cases hlt : (u + 8 - T0) % (4 + q) + 1 < 4 + q
        · rw [Nat.mod_eq_of_lt hlt] at hstep1; omega
        · omega
      have hrem9 : (u + 9 - T0) % (4 + q) = 0 := by
        rw [hrem8, show 3 + q + 1 = 4 + q by omega, Nat.mod_self] at hstep1; exact hstep1
      rw [hval (u + s) (by omega)]
      apply decide_eq_true
      have hd := Nat.div_add_mod (u + 9 - T0) (4 + q)
      rw [hrem9, Nat.add_zero] at hd
      have hdiv_pos : 1 ≤ (u + 9 - T0) / (4 + q) := by
        cases hq0 : (u + 9 - T0) / (4 + q) with
        | zero => rw [hq0, Nat.mul_zero] at hd; omega
        | succ _ => omega
      have hsub : u + s - T0 = ((u + 9 - T0) / (4 + q) - 1) * (4 + q) + (q + s - 5) := by
        have h1 : (4 + q) * ((u + 9 - T0) / (4 + q)) =
            ((u + 9 - T0) / (4 + q) - 1) * (4 + q) + (4 + q) := by
          rw [Nat.mul_comm, ← Nat.succ_mul]
          congr 1; omega
        omega
      rw [hsub, Nat.mul_comm ((u + 9 - T0) / (4 + q) - 1), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · show evol x (t + (4 + q)) j = evol x t j
      rw [hval (t + (4 + q)) (by omega), hval t ht,
        show t + (4 + q) - T0 = (t - T0) + (4 + q) by omega, Nat.add_mod_right]

/-- **Infinite family exclusion `0^4 1^q` for all `q ≥ 8` on the single-seed center column.** -/
theorem not_eventually_zeros4_ones_ge8_center (q : Nat) (hq : 8 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate 4 false ++ List.replicate q true) := by
  intro ⟨T0, hT⟩
  refine not_eventually_zeros4_ones_ge8_leftmost (x := Rule30Realization.seed) (lo := 0)
    rfl (fun p hp => decide_eq_false (by omega)) 0 q hq ⟨T0, ?_⟩
  intro t ht
  rw [Rule30Realization.evol_seed]
  exact hT t ht

end Ruliology.CellularAutomata.Rule30LayeredStripExclusions
