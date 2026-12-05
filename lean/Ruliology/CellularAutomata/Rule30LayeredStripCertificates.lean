module

public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30WordRotation
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30Certificates.LayeredStripCore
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
# Multi-width layered rank-and-phase strip certificates for Rule 30

Generalizes fixed-width bitmask and stratified strip certificates (`Rule30StripCertificates`,
`Rule30FiniteStrips`, `Rule30StratifiedStripCertificates`) to multi-width binary prefix-trie
ladders (`Ladder`), where periodic strongly connected components peel at intermediate strip
widths `d ≥ |w|` and only branching components lift to higher strip widths.

## General soundness

For any nonempty word `w : List Bool`, any column `j` of any configuration `x` with a leftmost
black cell (hence every nonzero finite configuration and the single-seed center), and any
arbitrary finite transient:

- `orCol_periodic_of_layered`: a verified `Ladder` (`checkSub`, `checkBounds`, `bmSpec`) forces
  the masked right-boundary stream `orCol x j` to be eventually periodic whenever column `j`
  eventually repeats `w`.
- `not_eventuallyWord_of_layered_leftmost`, `not_eventuallyWord_of_layered_finite`,
  `not_eventuallyWord_of_layered_center`: uniform exclusion of `w`, and
  `not_eventuallyWord_rot_of_layered_leftmost` for every rotation of `w`.

## Flagship certified exclusions

- `not_eventually_00111111_leftmost`, `not_eventually_00111111_rot_leftmost`,
  `not_eventually_00111111_center`: unconditional exclusion of the period-8 word `00111111`
  (and every rotation of it), certified by a multi-width ladder up to width `33` (`19,338`
  leaves, `11` periodic SCCs of periods up to `21`).
- `not_eventually_000011111111_leftmost`, `not_eventually_000011111111_center`: unconditional
  exclusion of the period-12 word `000011111111` (`0^4 1^8`), certified via its rotation
  `111111110000` by a ladder up to width `20` (`4,276` leaves, `3` periodic SCCs of period `1`).
- `not_eventually_zeros4_ones_ge8_leftmost`, `not_eventually_zeros4_ones_ge8_center`: infinite
  family exclusion of `0^4 1^q` for every `q ≥ 8`, lowering the black-run threshold for
  `0^4 1^q` from `q ≥ 9` (`Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs`) to
  `q ≥ 8`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripCertificates

open Rule30Jen Rule30Prize Rule30Realization Rule30PeriodTwoSideways
open Rule30FiniteConfigs Rule30FiniteMaskedJen Rule30StripCertificates
open Rule30FiniteStrips Rule30FastImage Rule30WordRotation Rule30FiniteBlackRuns

/-! ### Bit-level arithmetic helpers and single-tick strip soundness -/

private theorem band_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem and_one_eq_toNat_testBit0 (n : Nat) : n &&& 1 = (n.testBit 0).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
  cases hm : n % 2 with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem and_one_bne_zero (n : Nat) : (n &&& 1 != 0) = n.testBit 0 := by
  rw [and_one_eq_toNat_testBit0]
  cases n.testBit 0 <;> rfl

private theorem and_one_beq_zero (n : Nat) : (n &&& 1 == 0) = !(n.testBit 0) := by
  rw [and_one_eq_toNat_testBit0]
  cases n.testBit 0 <;> rfl

/-- Exact `Nat` single-tick bit update for `step0 ((1 <<< d) - 1) c.toNat s`. -/
theorem testBit_step0 {d : Nat} (c : Bool) (s k : Nat) (hk : k < d) :
    (step0 ((1 <<< d) - 1) c.toNat s).testBit k =
      rule (if k = 0 then c else s.testBit (k - 1)) (s.testBit k) (s.testBit (k + 1)) := by
  unfold step0
  rw [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_shiftRight]
  have hkd : decide (k < d) = true := decide_eq_true hk
  rw [hkd, Bool.and_true]
  cases k with
  | zero =>
    have hc : c.toNat.testBit 0 = c := by cases c <;> rfl
    simp [rule, hc]
  | succ k' =>
    have hge : 1 ≤ k' + 1 := by omega
    have hsub : k' + 1 - 1 = k' := by omega
    have hc1 : (1 : Nat).testBit (k' + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hc0 : c.toNat.testBit (k' + 1) = false := by cases c <;> simp [hc1]
    simp [rule, hge, hsub, hc0, Nat.add_comm]

theorem testBit_step0_lt_of_lt {d : Nat} (c : Bool) (s : Nat) (hs : s < 2 ^ d) :
    step0 ((1 <<< d) - 1) c.toNat s < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold step0
  rw [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight]
  have h1 : decide (i < d) = false := decide_eq_false (by omega)
  have h2 : s.testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hi))
  have h3 : s.testBit (1 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega)))
  simp [h1, h2, h3]

theorem step0_eq_stripStep_false {d : Nat} (c : Bool) (s : Nat) (hs : s < 2 ^ d) :
    step0 ((1 <<< d) - 1) c.toNat s = stripStep d c false s := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · rw [testBit_step0 c s k hk, testBit_stripStep d c false s hs k hk]
    congr 1
    by_cases hk1 : k + 1 = d
    · rw [ite_eq_left hk1]
      exact Nat.testBit_lt_two_pow (by rw [← hk1] at hs; exact hs)
    · rw [ite_eq_right hk1]
  · have hlt1 : step0 ((1 <<< d) - 1) c.toNat s < 2 ^ d := testBit_step0_lt_of_lt c s hs
    have hlt2 : stripStep d c false s < 2 ^ d := stripStep_lt d c false s
    have hle : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hle),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 hle)]

theorem step1_eq_stripStep_true {d : Nat} (hd : 1 ≤ d) (c : Bool) (s : Nat) (hs : s < 2 ^ d) :
    (let left := ((s <<< 1) ||| c.toNat) &&& ((1 <<< d) - 1)
     let base := s ||| (s >>> 1)
     let s0 := left ^^^ base
     if base &&& (1 <<< (d - 1)) != 0 then s0 else s0 ^^^ (1 <<< (d - 1))) =
      stripStep d c true s := by
  dsimp only
  have hs0 : (((s <<< 1) ||| c.toNat) &&& ((1 <<< d) - 1)) ^^^ (s ||| (s >>> 1)) =
      stripStep d c false s := step0_eq_stripStep_false c s hs
  have htop : ((s ||| (s >>> 1)) &&& (1 <<< (d - 1)) != 0) = s.testBit (d - 1) := by
    have hsr : (s >>> 1).testBit (d - 1) = false := by
      rw [Nat.testBit_shiftRight, show 1 + (d - 1) = d by omega]
      exact Nat.testBit_lt_two_pow hs
    have hand : (s ||| (s >>> 1)) &&& (1 <<< (d - 1)) =
        if s.testBit (d - 1) then 1 <<< (d - 1) else 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hi : d - 1 = i
      · subst hi
        rw [hsr, Bool.or_false, decide_eq_true rfl, Bool.and_true]
        cases s.testBit (d - 1)
        · simp
        · simp
      · rw [decide_eq_false hi, Bool.and_false]
        cases s.testBit (d - 1)
        · simp
        · simp only [↓reduceIte, testBit_one_shiftLeft, decide_eq_false hi]
    rw [hand]
    cases s.testBit (d - 1)
    · rfl
    · have hne : 1 <<< (d - 1) ≠ 0 := by
        rw [Nat.one_shiftLeft]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
      simp [bne_iff_ne, hne]
  rw [htop, hs0]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · by_cases hlast : k = d - 1
    · subst hlast
      rw [testBit_stripStep d c true s hs (d - 1) hk]
      have hk1 : d - 1 + 1 = d := by omega
      rw [ite_eq_left hk1]
      cases hbit : s.testBit (d - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, testBit_one_shiftLeft,
          testBit_stripStep d c false s hs (d - 1) hk, ite_eq_left hk1, hbit]
        cases (if d - 1 = 0 then c else s.testBit (d - 1 - 1)) <;> rfl
      · simp only [↓reduceIte, testBit_stripStep d c false s hs (d - 1) hk, ite_eq_left hk1, hbit]
        cases (if d - 1 = 0 then c else s.testBit (d - 1 - 1)) <;> rfl
    · have hne : d - 1 ≠ k := by omega
      have hk1 : k + 1 ≠ d := by omega
      cases hbit : s.testBit (d - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, testBit_one_shiftLeft,
          decide_eq_false hne, Bool.xor_false, testBit_stripStep d c false s hs k hk,
          testBit_stripStep d c true s hs k hk, ite_eq_right hk1]
      · simp only [↓reduceIte, testBit_stripStep d c false s hs k hk,
          testBit_stripStep d c true s hs k hk, ite_eq_right hk1]
  · have hlt0 : stripStep d c false s < 2 ^ d := stripStep_lt d c false s
    have hlt1 : stripStep d c true s < 2 ^ d := stripStep_lt d c true s
    have hle : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hne : d - 1 ≠ k := by omega
    cases s.testBit (d - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, testBit_one_shiftLeft,
        decide_eq_false hne, Bool.xor_false]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt0 hle),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hle)]
    · simp only [↓reduceIte]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt0 hle),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hle)]

/-! ### Deterministic lower-cone soundness (`evolveLow`) -/

/-- Cone agreement during `evolveLow`: after `t` ticks from `T0`, the remaining strip `s` agrees
with `evol x (T0 + t)` on columns `j + 1 .. j + (d - t)`, accumulating the exact lower output,
upper-strip left wall, and masked OR stream. -/
theorem evolveLow_spec {x : Int → Bool} {j : Int} {d p T0 : Nat} (hdp : p ≤ d) :
    ∀ (u : List Bool) (t s wall om : Nat),
      t + u.length = p →
      (∀ k, k < d - t → s.testBit k = evol x (T0 + t) (j + 1 + k)) →
      (∀ k, k < u.length → evol x (T0 + t + k) j = u.getD k false) →
      (∀ k, k < t → wall.testBit k = evol x (T0 + k) (j + ((d - p : Nat) : Int))) →
      (∀ k, t ≤ k → wall.testBit k = false) →
      (∀ k, k < t → om.testBit k = orCol x j (T0 + k)) →
      (∀ k, t ≤ k → om.testBit k = false) →
      let res := evolveLow d p ((1 <<< d) - 1) ((1 <<< (d - p)) - 1) u t s wall om
      (∀ k, k < d - p → res.1.testBit k = evol x (T0 + p) (j + 1 + k)) ∧
      (∀ k, k < p → res.2.1.testBit k = evol x (T0 + k) (j + ((d - p : Nat) : Int))) ∧
      (∀ k, k < p → res.2.2.testBit k = orCol x j (T0 + k))
  | [], t, s, wall, om, htp, hcone, _, hwall, _, hom, _ => by
    have hteq : t = p := by simpa using htp
    subst hteq
    refine ⟨fun k hk => ?_, hwall, hom⟩
    dsimp [evolveLow]
    rw [Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hk,
      Bool.and_true]
    exact hcone k hk
  | c :: cs, t, s, wall, om, htp, hcone, hdrv, hwall, hwall0, hom, hom0 => by
    have hlen : t + (cs.length + 1) = p := by simpa using htp
    have hc : evol x (T0 + t) j = c := by simpa using hdrv 0 (by simp)
    have hcone_next : ∀ k, k < d - (t + 1) →
        (step0 ((1 <<< d) - 1) c.toNat s).testBit k = evol x (T0 + (t + 1)) (j + 1 + k) := by
      intro k hk
      rw [testBit_step0 c s k (by omega)]
      show rule _ _ _ = rule (evol x (T0 + t) (j + 1 + (k : Int) - 1))
        (evol x (T0 + t) (j + 1 + k)) (evol x (T0 + t) (j + 1 + k + 1))
      have hmid : s.testBit k = evol x (T0 + t) (j + 1 + k) := hcone k (by omega)
      have hrt : s.testBit (k + 1) = evol x (T0 + t) (j + 1 + k + 1) := by
        rw [hcone (k + 1) (by omega)]; congr 1; omega
      have hlt : (if k = 0 then c else s.testBit (k - 1)) =
          evol x (T0 + t) (j + 1 + (k : Int) - 1) := by
        split
        · rename_i h0; subst h0; rw [← hc]; congr 1; omega
        · rename_i h0; rw [hcone (k - 1) (by omega)]; congr 1; omega
      rw [hlt, hmid, hrt]
    have hwall_bit :
        (if d == p then c.toNat else (s >>> (d - p - 1)) &&& 1) =
          (evol x (T0 + t) (j + ((d - p : Nat) : Int))).toNat := by
      by_cases heq : d = p
      · subst heq
        have hj0 : j + ((d - d : Nat) : Int) = j := by omega
        rw [hj0, hc]; simp
      · have hne : (d == p) = false := beq_false_of_ne heq
        rw [ite_eq_right (by simp [hne])]
        have hlt_dp : d - p - 1 < d - t := by omega
        have hbit : s.testBit (d - p - 1) = evol x (T0 + t) (j + ((d - p : Nat) : Int)) := by
          rw [hcone (d - p - 1) hlt_dp]
          congr 1; omega
        rw [and_one_eq_toNat_testBit0, Nat.testBit_shiftRight, Nat.add_zero, hbit]
    have hom_bit :
        (if c || (s &&& 1 != 0) then 1 <<< t else 0) = (orCol x j (T0 + t)).toNat <<< t := by
      have hcol1 : s.testBit 0 = evol x (T0 + t) (j + 1) := by
        simpa using hcone 0 (by omega)
      have hor : (c || (s &&& 1 != 0)) = orCol x j (T0 + t) := by
        unfold orCol; rw [and_one_bne_zero, hcol1, hc]
      rw [hor]
      cases orCol x j (T0 + t) <;> simp
    have hwall_next : ∀ k, k < t + 1 →
        (wall ||| ((if d == p then c.toNat else (s >>> (d - p - 1)) &&& 1) <<< t)).testBit k =
          evol x (T0 + k) (j + ((d - p : Nat) : Int)) := by
      intro k hk
      rw [hwall_bit, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_toNat]
      by_cases hkt : k < t
      · rw [hwall k hkt]
        simp [show ¬ t ≤ k by omega]
      · have hkeq : k = t := by omega
        subst hkeq
        rw [hwall0 k (Nat.le_refl k)]
        simp
    have hwall0_next : ∀ k, t + 1 ≤ k →
        (wall ||| ((if d == p then c.toNat else (s >>> (d - p - 1)) &&& 1) <<< t)).testBit k =
          false := by
      intro k hk
      rw [hwall_bit, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_toNat, hwall0 k (by omega)]
      simp [show k - t ≠ 0 by omega]
    have hom_next : ∀ k, k < t + 1 →
        (om ||| (if c || (s &&& 1 != 0) then 1 <<< t else 0)).testBit k = orCol x j (T0 + k) := by
      intro k hk
      rw [hom_bit, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_toNat]
      by_cases hkt : k < t
      · rw [hom k hkt]
        simp [show ¬ t ≤ k by omega]
      · have hkeq : k = t := by omega
        subst hkeq
        rw [hom0 k (Nat.le_refl k)]
        simp
    have hom0_next : ∀ k, t + 1 ≤ k →
        (om ||| (if c || (s &&& 1 != 0) then 1 <<< t else 0)).testBit k = false := by
      intro k hk
      rw [hom_bit, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_toNat, hom0 k (by omega)]
      simp [show k - t ≠ 0 by omega]
    have hdrv_next : ∀ k, k < cs.length → evol x (T0 + (t + 1) + k) j = cs.getD k false := by
      intro k hk
      have h1 := hdrv (k + 1) (by simp; omega)
      rw [show T0 + t + (k + 1) = T0 + (t + 1) + k by omega] at h1
      simpa using h1
    simpa [evolveLow] using
      evolveLow_spec hdp cs (t + 1) (step0 ((1 <<< d) - 1) c.toNat s)
        (wall ||| ((if d == p then c.toNat else (s >>> (d - p - 1)) &&& 1) <<< t))
        (om ||| (if c || (s &&& 1 != 0) then 1 <<< t else 0))
        (by omega) hcone_next hdrv_next hwall_next hwall0_next hom_next hom0_next

/-! ### Open-East top-`p` reachable-mask soundness (`reachMask`) -/

private theorem land_one_shl_eq_zero_iff (seen y : Nat) :
    (seen &&& (1 <<< y) == 0) = !(seen.testBit y) := by
  by_cases h : seen.testBit y = true
  · rw [h, Bool.not_true]
    apply beq_false_of_ne
    intro h0
    have hb := congrArg (fun n : Nat => n.testBit y) h0
    rw [Nat.testBit_and, testBit_one_shiftLeft, decide_eq_true rfl, h] at hb
    simp at hb
  · have hf : seen.testBit y = false := Bool.eq_false_iff.mpr h
    rw [hf, Bool.not_false]
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_one_shiftLeft]
    by_cases hyi : y = i
    · subst hyi; simp [hf]
    · simp [hyi]

theorem stepSeen_mem {p : Nat} (hp : 1 ≤ p) (c : Bool) :
    ∀ (cur : List Nat) (seen : Nat) (acc : List Nat),
      (∀ y, seen.testBit y = true → y ∈ acc) →
      (∀ y, y ∈ acc → y ∈ stepSeen ((1 <<< p) - 1) (1 <<< (p - 1)) c.toNat cur seen acc) ∧
      (∀ s, s ∈ cur → s < 2 ^ p → ∀ e : Bool,
        stripStep p c e s ∈ stepSeen ((1 <<< p) - 1) (1 <<< (p - 1)) c.toNat cur seen acc)
  | [], _, _, _ => ⟨fun _ hy => hy, fun _ hs => nomatch hs⟩
  | s :: ss, seen, acc, hinv => by
    unfold stepSeen
    dsimp only
    let left := ((s <<< 1) ||| c.toNat) &&& ((1 <<< p) - 1)
    let base := s ||| (s >>> 1)
    let s0 := left ^^^ base
    let b0 := 1 <<< s0
    have hs0_eq : s < 2 ^ p → s0 = stripStep p c false s :=
      fun h => step0_eq_stripStep_false c s h
    have hs1_eq : s < 2 ^ p →
        (if base &&& (1 <<< (p - 1)) != 0 then s0 else s0 ^^^ (1 <<< (p - 1))) =
          stripStep p c true s :=
      fun h => step1_eq_stripStep_true hp c s h
    by_cases htop : (base &&& (1 <<< (p - 1)) != 0) = true
    · rw [ite_eq_left htop]
      by_cases hb0 : (seen &&& b0 == 0) = true
      · rw [ite_eq_left hb0]
        have hinv1 : ∀ y, (seen ||| b0).testBit y = true → y ∈ s0 :: acc := by
          intro y hy
          rw [Nat.testBit_or, testBit_one_shiftLeft] at hy
          rcases Bool.or_eq_true_iff.mp hy with h1 | h2
          · exact List.mem_cons_of_mem _ (hinv y h1)
          · have : s0 = y := of_decide_eq_true h2; subst this; exact List.mem_cons_self
        have ih := stepSeen_mem hp c ss (seen ||| b0) (s0 :: acc) hinv1
        refine ⟨fun y hy => ih.1 y (List.mem_cons_of_mem _ hy), fun s' hs' hlt e => ?_⟩
        rcases List.mem_cons.mp hs' with rfl | htail
        · have he : stripStep p c e s' = s0 := by
            cases e
            · exact (hs0_eq hlt).symm
            · have := hs1_eq hlt; rw [ite_eq_left htop] at this; exact this.symm
          rw [he]; exact ih.1 s0 List.mem_cons_self
        · exact ih.2 s' htail hlt e
      · rw [ite_eq_right hb0]
        have hs0_seen : seen.testBit s0 = true := by
          have h1 := land_one_shl_eq_zero_iff seen s0
          cases hst : seen.testBit s0
          · rw [hst] at h1; exact absurd h1 hb0
          · rfl
        have ih := stepSeen_mem hp c ss seen acc hinv
        refine ⟨ih.1, fun s' hs' hlt e => ?_⟩
        rcases List.mem_cons.mp hs' with rfl | htail
        · have he : stripStep p c e s' = s0 := by
            cases e
            · exact (hs0_eq hlt).symm
            · have := hs1_eq hlt; rw [ite_eq_left htop] at this; exact this.symm
          rw [he]; exact ih.1 s0 (hinv s0 hs0_seen)
        · exact ih.2 s' htail hlt e
    · rw [ite_eq_right htop]
      let s1 := s0 ^^^ (1 <<< (p - 1))
      let b1 := 1 <<< s1
      by_cases hb0 : (seen &&& b0 == 0) = true
      · rw [ite_eq_left hb0]
        let seen1 := seen ||| b0
        by_cases hb1 : (seen1 &&& b1 == 0) = true
        · rw [ite_eq_left hb1]
          have hinv2 : ∀ y, (seen1 ||| b1).testBit y = true → y ∈ s1 :: s0 :: acc := by
            intro y hy
            rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at hy
            rcases Bool.or_eq_true_iff.mp hy with h01 | h2
            · rcases Bool.or_eq_true_iff.mp h01 with h0 | h1
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hinv y h0))
              · have : s0 = y := of_decide_eq_true h1; subst this
                exact List.mem_cons_of_mem _ List.mem_cons_self
            · have : s1 = y := of_decide_eq_true h2; subst this; exact List.mem_cons_self
          have ih := stepSeen_mem hp c ss (seen1 ||| b1) (s1 :: s0 :: acc) hinv2
          refine ⟨fun y hy => ih.1 y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)),
            fun s' hs' hlt e => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | htail
          · cases e
            · rw [← hs0_eq hlt]; exact ih.1 s0 (List.mem_cons_of_mem _ List.mem_cons_self)
            · have := hs1_eq hlt; rw [ite_eq_right htop] at this; rw [← this]
              exact ih.1 s1 List.mem_cons_self
          · exact ih.2 s' htail hlt e
        · rw [ite_eq_right hb1]
          have hs1_seen : seen1.testBit s1 = true := by
            have h1 := land_one_shl_eq_zero_iff seen1 s1
            cases hst : seen1.testBit s1
            · rw [hst] at h1; exact absurd h1 hb1
            · rfl
          have hinv1 : ∀ y, seen1.testBit y = true → y ∈ s0 :: acc := by
            intro y hy
            rw [Nat.testBit_or, testBit_one_shiftLeft] at hy
            rcases Bool.or_eq_true_iff.mp hy with h0 | h1
            · exact List.mem_cons_of_mem _ (hinv y h0)
            · have : s0 = y := of_decide_eq_true h1; subst this; exact List.mem_cons_self
          have ih := stepSeen_mem hp c ss seen1 (s0 :: acc) hinv1
          refine ⟨fun y hy => ih.1 y (List.mem_cons_of_mem _ hy), fun s' hs' hlt e => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | htail
          · cases e
            · rw [← hs0_eq hlt]; exact ih.1 s0 List.mem_cons_self
            · have := hs1_eq hlt; rw [ite_eq_right htop] at this; rw [← this]
              exact ih.1 s1 (hinv1 s1 hs1_seen)
          · exact ih.2 s' htail hlt e
      · rw [ite_eq_right hb0]
        have hs0_seen : seen.testBit s0 = true := by
          have h1 := land_one_shl_eq_zero_iff seen s0
          cases hst : seen.testBit s0
          · rw [hst] at h1; exact absurd h1 hb0
          · rfl
        by_cases hb1 : (seen &&& b1 == 0) = true
        · rw [ite_eq_left hb1]
          have hinv1 : ∀ y, (seen ||| b1).testBit y = true → y ∈ s1 :: acc := by
            intro y hy
            rw [Nat.testBit_or, testBit_one_shiftLeft] at hy
            rcases Bool.or_eq_true_iff.mp hy with h0 | h1
            · exact List.mem_cons_of_mem _ (hinv y h0)
            · have : s1 = y := of_decide_eq_true h1; subst this; exact List.mem_cons_self
          have ih := stepSeen_mem hp c ss (seen ||| b1) (s1 :: acc) hinv1
          refine ⟨fun y hy => ih.1 y (List.mem_cons_of_mem _ hy), fun s' hs' hlt e => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | htail
          · cases e
            · rw [← hs0_eq hlt]; exact ih.1 s0 (List.mem_cons_of_mem _ (hinv s0 hs0_seen))
            · have := hs1_eq hlt; rw [ite_eq_right htop] at this; rw [← this]
              exact ih.1 s1 List.mem_cons_self
          · exact ih.2 s' htail hlt e
        · rw [ite_eq_right hb1]
          have hs1_seen : seen.testBit s1 = true := by
            have h1 := land_one_shl_eq_zero_iff seen s1
            cases hst : seen.testBit s1
            · rw [hst] at h1; exact absurd h1 hb1
            · rfl
          have ih := stepSeen_mem hp c ss seen acc hinv
          refine ⟨ih.1, fun s' hs' hlt e => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | htail
          · cases e
            · rw [← hs0_eq hlt]; exact ih.1 s0 (hinv s0 hs0_seen)
            · have := hs1_eq hlt; rw [ite_eq_right htop] at this; rw [← this]
              exact ih.1 s1 (hinv s1 hs1_seen)
          · exact ih.2 s' htail hlt e

theorem stepSeenLast_mem {p : Nat} (hp : 1 ≤ p) (c : Bool) :
    ∀ (cur : List Nat) (seen : Nat),
      (∀ y, seen.testBit y = true →
        (stepSeenLast ((1 <<< p) - 1) (1 <<< (p - 1)) c.toNat cur seen).testBit y = true) ∧
      (∀ s, s ∈ cur → s < 2 ^ p → ∀ e : Bool,
        (stepSeenLast ((1 <<< p) - 1) (1 <<< (p - 1)) c.toNat cur seen).testBit
          (stripStep p c e s) = true)
  | [], _ => ⟨fun _ hy => hy, fun _ hs => nomatch hs⟩
  | s :: ss, seen => by
    unfold stepSeenLast
    dsimp only
    let left := ((s <<< 1) ||| c.toNat) &&& ((1 <<< p) - 1)
    let base := s ||| (s >>> 1)
    let s0 := left ^^^ base
    let seen1 := seen ||| (1 <<< s0)
    by_cases htop : (base &&& (1 <<< (p - 1)) != 0) = true
    · rw [ite_eq_left htop]
      have ih := stepSeenLast_mem hp c ss seen1
      refine ⟨fun y hy => ih.1 y (by rw [Nat.testBit_or, hy]; rfl), fun s' hs' hlt e => ?_⟩
      rcases List.mem_cons.mp hs' with rfl | htail
      · have he : stripStep p c e s' = s0 := by
          cases e
          · exact (step0_eq_stripStep_false c s' hlt).symm
          · have := step1_eq_stripStep_true hp c s' hlt
            rw [ite_eq_left htop] at this; exact this.symm
        rw [he]
        exact ih.1 s0 (by rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_true rfl, Bool.or_true])
      · exact ih.2 s' htail hlt e
    · rw [ite_eq_right htop]
      let s1 := s0 ^^^ (1 <<< (p - 1))
      have ih := stepSeenLast_mem hp c ss (seen1 ||| (1 <<< s1))
      refine ⟨fun y hy => ih.1 y (by rw [Nat.testBit_or, Nat.testBit_or, hy]; rfl),
        fun s' hs' hlt e => ?_⟩
      rcases List.mem_cons.mp hs' with rfl | htail
      · cases e
        · rw [← step0_eq_stripStep_false c s' hlt]
          exact ih.1 s0 (by
            rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, decide_eq_true rfl]
            simp)
        · have := step1_eq_stripStep_true hp c s' hlt
          rw [ite_eq_right htop] at this; rw [← this]
          exact ih.1 s1 (by
            rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_true rfl, Bool.or_true])
      · exact ih.2 s' htail hlt e

theorem reachMaskAux_sound {x : Int → Bool} {j' : Int} {p : Nat} (hp : 1 ≤ p) :
    ∀ (n : Nat), 1 ≤ n → ∀ (t wall : Nat) (cur : List Nat) (s : Nat),
      s ∈ cur → Enc x p t j' s →
      (∀ k, k < n → wall.testBit k = evol x (t + k) j') →
      ∃ s', Enc x p (t + n) j' s' ∧
        (reachMaskAux ((1 <<< p) - 1) (1 <<< (p - 1)) n wall cur).testBit s' = true
  | 0, hn, _, _, _, _, _, _, _ => absurd hn (by omega)
  | 1, _, t, wall, cur, s, hmem, henc, hwall => by
    have hc : wall &&& 1 = (evol x t j').toNat := by
      rw [and_one_eq_toNat_testBit0]
      have h0 : wall.testBit 0 = evol x t j' := by simpa using hwall 0 (by omega)
      rw [h0]
    refine ⟨stripStep p (evol x t j') (evol x t (j' + 1 + p)) s, enc_step henc, ?_⟩
    change (stepSeenLast ((1 <<< p) - 1) (1 <<< (p - 1)) (wall &&& 1) cur 0).testBit _ = true
    rw [hc]
    exact (stepSeenLast_mem hp (evol x t j') cur 0).2 s hmem henc.1 _
  | n + 2, _, t, wall, cur, s, hmem, henc, hwall => by
    have hc : wall &&& 1 = (evol x t j').toNat := by
      rw [and_one_eq_toNat_testBit0]
      have h0 : wall.testBit 0 = evol x t j' := by simpa using hwall 0 (by omega)
      rw [h0]
    have hstep_mem :
        stripStep p (evol x t j') (evol x t (j' + 1 + p)) s ∈
          stepSeen ((1 <<< p) - 1) (1 <<< (p - 1)) (evol x t j').toNat cur 0 [] :=
      (stepSeen_mem hp (evol x t j') cur 0 [] (by intro y hy; simp at hy)).2 s hmem henc.1 _
    have hwall' : ∀ k, k < n + 1 → (wall >>> 1).testBit k = evol x (t + 1 + k) j' := by
      intro k hk
      rw [Nat.testBit_shiftRight, show 1 + k = k + 1 by omega, hwall (k + 1) (by omega)]
      congr 1; omega
    obtain ⟨s', henc', hbit⟩ :=
      reachMaskAux_sound hp (n + 1) (by omega) (t + 1) (wall >>> 1) _ _ hstep_mem (enc_step henc)
        hwall'
    refine ⟨s', ?_, ?_⟩
    · rwa [show t + (n + 2) = t + 1 + (n + 1) by omega]
    · change (reachMaskAux ((1 <<< p) - 1) (1 <<< (p - 1)) (n + 1) (wall >>> 1)
        (stepSeen ((1 <<< p) - 1) (1 <<< (p - 1)) (wall &&& 1) cur 0 [])).testBit s' = true
      rw [hc]
      exact hbit

/-! ### Ladder semantics and prefix/mask resolution soundness -/

/-- Resolve any infinite-width strip `R` through a `Ladder`, returning `(rank, per, phase, uMask)`. -/
def resolve : Ladder → Nat → Nat × Nat × Nat × Nat
  | .T r, _ => (r, 0, 0, 0)
  | .P r per ph um, _ => (r, per, ph, um)
  | .B _ c0 c1, R => if R &&& 1 == 0 then resolve c0 (R >>> 1) else resolve c1 (R >>> 1)

/-- Maximum depth of a `Ladder`. -/
def ladderDepth : Ladder → Nat
  | .T _ => 0
  | .P _ _ _ _ => 0
  | .B _ c0 c1 => 1 + max (ladderDepth c0) (ladderDepth c1)

theorem checkBoundsAux_sound : ∀ (L : Ladder) (bound R : Nat),
    checkBoundsAux bound L = true → (resolve L R).1 ≤ bound
  | .T r, bound, _, h => by simpa [checkBoundsAux, resolve] using h
  | .P r _ _ _, bound, _, h => by simpa [checkBoundsAux, resolve] using h
  | .B hi c0 c1, bound, R, h => by
    simp only [checkBoundsAux, Bool.and_eq_true, decide_eq_true_eq] at h
    dsimp [resolve]
    split
    · exact Nat.le_trans (checkBoundsAux_sound c0 hi (R >>> 1) h.1.2) h.1.1
    · exact Nat.le_trans (checkBoundsAux_sound c1 hi (R >>> 1) h.2) h.1.1

theorem checkBounds_branch : ∀ (L : Ladder) (R : Nat),
    checkBounds L = true →
    ∀ hi c0 c1, L = .B hi c0 c1 → (resolve L R).1 ≤ hi := by
  intro L R hb hi c0 c1 hEq
  subst hEq
  simp only [checkBounds, Bool.and_eq_true] at hb
  dsimp [resolve]
  split
  · exact checkBoundsAux_sound c0 hi (R >>> 1) hb.1
  · exact checkBoundsAux_sound c1 hi (R >>> 1) hb.2

theorem checkBounds_sub_0 {hi : Nat} {c0 c1 : Ladder} (h : checkBounds (.B hi c0 c1) = true) :
    checkBounds c0 = true := by
  simp only [checkBounds, Bool.and_eq_true] at h
  cases c0 with
  | T _ => rfl
  | P _ _ _ _ => rfl
  | B hi0 a0 a1 =>
    simp only [checkBoundsAux, Bool.and_eq_true] at h
    simp [checkBounds, h.1.1.2, h.1.2]

theorem checkBounds_sub_1 {hi : Nat} {c0 c1 : Ladder} (h : checkBounds (.B hi c0 c1) = true) :
    checkBounds c1 = true := by
  simp only [checkBounds, Bool.and_eq_true] at h
  cases c1 with
  | T _ => rfl
  | P _ _ _ _ => rfl
  | B hi1 a0 a1 =>
    simp only [checkBoundsAux, Bool.and_eq_true] at h
    simp [checkBounds, h.2.1.2, h.2.2]

theorem walkPrefix_sound :
    ∀ (rem : Nat) (L : Ladder) (lo R : Nat),
      checkBounds L = true →
      (∀ k, k < rem → lo.testBit k = R.testBit k) →
      resolve (walkPrefix rem L lo) (R >>> rem) = resolve L R ∧
      checkBounds (walkPrefix rem L lo) = true
  | 0, L, _, R, hb, _ => by simp [walkPrefix, hb]
  | rem + 1, .T r, _, _, hb, _ => by simp [walkPrefix, resolve, hb]
  | rem + 1, .P r per ph um, _, _, hb, _ => by simp [walkPrefix, resolve, hb]
  | rem + 1, .B hi c0 c1, lo, R, hb, hag => by
    have h0 : (lo &&& 1 == 0) = (R &&& 1 == 0) := by
      rw [and_one_beq_zero, and_one_beq_zero, hag 0 (by omega)]
    have hag' : ∀ k, k < rem → (lo >>> 1).testBit k = (R >>> 1).testBit k := by
      intro k hk
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, hag (1 + k) (by omega)]
    have hsh : R >>> (rem + 1) = (R >>> 1) >>> rem := by
      rw [Nat.add_comm rem 1, ← Nat.shiftRight_add]
    dsimp [walkPrefix, resolve]
    rw [h0, hsh]
    split
    · exact walkPrefix_sound rem c0 (lo >>> 1) (R >>> 1) (checkBounds_sub_0 hb) hag'
    · exact walkPrefix_sound rem c1 (lo >>> 1) (R >>> 1) (checkBounds_sub_1 hb) hag'

theorem bmSpecAux_sound (p : Nat) (bmAt nbmAt : Nat → Nat) :
    ∀ (m : Nat), bmSpecAux p (fullSet p) bmAt nbmAt m = true →
      ∀ j, j < m → bmAt j = bm j p ∧ nbmAt j = fullSet p ^^^ bm j p
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, h, j, hj => by
    simp only [bmSpecAux, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hjm : j < m
    · exact bmSpecAux_sound p bmAt nbmAt m h.2 j hjm
    · have hjeq : j = m := by omega
      subst hjeq; exact h.1

theorem bmSpec_sound {p : Nat} {bmAt nbmAt : Nat → Nat} (h : bmSpec p bmAt nbmAt = true)
    {j x : Nat} (hj : j < p) (hx : x < 2 ^ p) :
    (bmAt j).testBit x = x.testBit j ∧ (nbmAt j).testBit x = !(x.testBit j) := by
  obtain ⟨h1, h2⟩ := bmSpecAux_sound p bmAt nbmAt p h j hj
  rw [h1, h2, testBit_bm, Nat.testBit_xor, testBit_fullSet, testBit_bm]
  simp [hx]

theorem checkMask_sound {p r per ph : Nat} {bmAt nbmAt : Nat → Nat}
    (hbm : bmSpec p bmAt nbmAt = true) :
    ∀ (L : Ladder) (j M hi' R' : Nat),
      checkBounds L = true →
      checkMask p r per ph bmAt nbmAt j M L = true →
      M.testBit hi' = true →
      hi' < 2 ^ p →
      (∀ k, k < p - j → R'.testBit k = hi'.testBit (j + k)) →
      let res := resolve L R'
      res.1 < r ∨ (0 < per ∧ res.1 = r ∧ res.2.1 = per ∧ res.2.2.1 = (ph + 1) % per)
  | .T r', _, M, hi', _, _, hchk, hM, _, _ => by
    have hMne : M ≠ 0 := by
      intro h0; subst h0; simp at hM
    cases hMeq : M with
    | zero => exact absurd hMeq hMne
    | succ m =>
      rw [hMeq] at hchk
      simp only [checkMask, decide_eq_true_eq] at hchk
      exact Or.inl hchk
  | .P r' per' ph' um', _, M, hi', _, _, hchk, hM, _, _ => by
    have hMne : M ≠ 0 := by
      intro h0; subst h0; simp at hM
    cases hMeq : M with
    | zero => exact absurd hMeq hMne
    | succ m =>
      rw [hMeq] at hchk
      simp only [checkMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hchk
      rcases hchk with hlt | ⟨⟨⟨hp0, hr⟩, hper⟩, hph⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hp0, hr, hper, hph⟩
  | .B hi c0 c1, j, M, hi', R', hb, hchk, hM, hlt_hi, hag => by
    have hMne : M ≠ 0 := by
      intro h0; subst h0; simp at hM
    cases hMeq : M with
    | zero => exact absurd hMeq hMne
    | succ m =>
      rw [hMeq] at hchk hM
      change (if hi < r then true
              else if j ≥ p then false
              else checkMask p r per ph bmAt nbmAt (j + 1) ((m + 1) &&& nbmAt j) c0 &&
                   checkMask p r per ph bmAt nbmAt (j + 1) ((m + 1) &&& bmAt j) c1) = true at hchk
      by_cases hhir : hi < r
      · exact Or.inl (Nat.lt_of_le_of_lt (checkBounds_branch (.B hi c0 c1) R' hb hi c0 c1 rfl) hhir)
      · rw [ite_eq_right hhir] at hchk
        by_cases hjp : j ≥ p
        · rw [ite_eq_left hjp] at hchk; exact absurd hchk (by decide)
        · rw [ite_eq_right hjp, Bool.and_eq_true] at hchk
          have hjlt : j < p := by omega
          have hbit0 : R'.testBit 0 = hi'.testBit j := by simpa using hag 0 (by omega)
          have hbit_eq : (R' &&& 1 == 0) = !(hi'.testBit j) := by
            rw [and_one_beq_zero, hbit0]
          have hag' : ∀ k, k < p - (j + 1) → (R' >>> 1).testBit k = hi'.testBit (j + 1 + k) := by
            intro k hk
            rw [Nat.testBit_shiftRight, show 1 + k = k + 1 by omega, hag (k + 1) (by omega)]
            congr 1; omega
          obtain ⟨hbm1, hnbm1⟩ := bmSpec_sound hbm hjlt hlt_hi
          dsimp [resolve]
          rw [hbit_eq]
          cases hhj : hi'.testBit j
          · simp only [Bool.not_false, ↓reduceIte]
            have hM0 : ((m + 1) &&& nbmAt j).testBit hi' = true := by
              rw [Nat.testBit_and, hM, hnbm1, hhj]; rfl
            exact checkMask_sound hbm c0 (j + 1) ((m + 1) &&& nbmAt j) hi' (R' >>> 1)
              (checkBounds_sub_0 hb) hchk.1 hM0 hlt_hi hag'
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hM1 : ((m + 1) &&& bmAt j).testBit hi' = true := by
              rw [Nat.testBit_and, hM, hbm1, hhj]; rfl
            exact checkMask_sound hbm c1 (j + 1) ((m + 1) &&& bmAt j) hi' (R' >>> 1)
              (checkBounds_sub_1 hb) hchk.2 hM1 hlt_hi hag'

/-- Walking `checkSub` along the true strip `R` extracts the exact leaf `(d', s', r, per, ph, um)`
reached by `resolve L (R >>> d)` with `d' ≤ d + ladderDepth L` and `checkLeaf = true`. -/
theorem checkSub_resolve {w : List Bool} {bmAt nbmAt : Nat → Nat}
    {ptable : List (Nat × List Nat)} {root : Ladder} :
    ∀ (L : Ladder) (d s R : Nat),
      checkSub w bmAt nbmAt ptable root d s L = true →
      s < 2 ^ d →
      (∀ k, k < d → s.testBit k = R.testBit k) →
      ∃ d' s', d ≤ d' ∧ d' ≤ d + ladderDepth L ∧ s' < 2 ^ d' ∧
        (∀ k, k < d' → s'.testBit k = R.testBit k) ∧
        let res := resolve L (R >>> d)
        checkLeaf w bmAt nbmAt ptable root d' s' res.1 res.2.1 res.2.2.1 res.2.2.2 = true
  | .T r, d, s, _, hchk, hs, hag =>
      ⟨d, s, Nat.le_refl d, by dsimp [ladderDepth]; omega, hs, hag, hchk⟩
  | .P r per ph um, d, s, _, hchk, hs, hag =>
      ⟨d, s, Nat.le_refl d, by dsimp [ladderDepth]; omega, hs, hag, hchk⟩
  | .B hi c0 c1, d, s, R, hchk, hs, hag => by
    simp only [checkSub, Bool.and_eq_true] at hchk
    have hsh : (R >>> d) >>> 1 = R >>> (d + 1) := by rw [← Nat.shiftRight_add]
    have hbitd : ((R >>> d) &&& 1 == 0) = !(R.testBit d) := by
      rw [and_one_beq_zero, Nat.testBit_shiftRight, Nat.add_zero]
    dsimp [resolve]
    rw [hbitd, hsh]
    cases hRd : R.testBit d
    · simp only [Bool.not_false, ↓reduceIte]
      have hs0 : s < 2 ^ (d + 1) :=
        Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega))
      have hag0 : ∀ k, k < d + 1 → s.testBit k = R.testBit k := by
        intro k hk
        by_cases hkd : k < d
        · exact hag k hkd
        · have hkeq : k = d := by omega
          subst hkeq; rw [Nat.testBit_lt_two_pow hs, hRd]
      obtain ⟨d', s', hd1, hd2, hs', hag', hleaf⟩ :=
        checkSub_resolve c0 (d + 1) s R hchk.1 hs0 hag0
      exact ⟨d', s', by omega, by dsimp [ladderDepth]; omega, hs', hag', hleaf⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hs1 : (s ||| (1 <<< d)) < 2 ^ (d + 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_or, testBit_one_shiftLeft]
        have h1 : s.testBit i = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega)))
        have h2 : decide (d = i) = false := decide_eq_false (by omega)
        simp [h1, h2]
      have hag1 : ∀ k, k < d + 1 → (s ||| (1 <<< d)).testBit k = R.testBit k := by
        intro k hk
        rw [Nat.testBit_or, testBit_one_shiftLeft]
        by_cases hkd : k < d
        · rw [hag k hkd, decide_eq_false (by omega), Bool.or_false]
        · have hkeq : k = d := by omega
          subst hkeq; rw [decide_eq_true rfl, Bool.or_true, hRd]
      obtain ⟨d', s', hd1, hd2, hs', hag', hleaf⟩ :=
        checkSub_resolve c1 (d + 1) (s ||| (1 <<< d)) R hchk.2 hs1 hag1
      exact ⟨d', s', by omega, by dsimp [ladderDepth]; omega, hs', hag', hleaf⟩

/-! ### Main general soundness theorem -/

private theorem exists_min_nat (f : Nat → Nat) : ∃ m0, ∀ m, f m0 ≤ f m := by
  have h : ∀ B, (∃ m, f m ≤ B) → ∃ m0, ∀ m, f m0 ≤ f m := by
    intro B
    induction B with
    | zero =>
      rintro ⟨m0, hm0⟩
      exact ⟨m0, fun m => by omega⟩
    | succ B ih =>
      rintro ⟨m1, hm1⟩
      by_cases hlt : ∃ m, f m ≤ B
      · exact ih hlt
      · refine ⟨m1, fun m => ?_⟩
        by_cases hle : f m ≤ B
        · exact absurd ⟨m, hle⟩ hlt
        · omega
  exact h (f 0) ⟨0, Nat.le_refl _⟩

/-- **General multi-width layered strip soundness (`orCol` periodicity).**
If column `j` of `evol x` eventually repeats the nonempty word `w`, and `(root, ptable, bmAt, nbmAt)`
passes `bmSpec`, `checkBounds`, and `checkSub`, then `orCol x j` is eventually periodic. -/
theorem orCol_periodic_of_layered {x : Int → Bool} (j : Int) (w : List Bool)
    (bmAt nbmAt : Nat → Nat) (ptable : List (Nat × List Nat)) (root : Ladder)
    (hw : 0 < w.length)
    (hbm : bmSpec w.length bmAt nbmAt = true)
    (hb : checkBounds root = true)
    (hchk : checkSub w bmAt nbmAt ptable root 0 0 root = true)
    (hword : Rule30FiniteStrips.EventuallyWord x j w) :
    EventuallyPeriodic (Rule30FiniteMaskedJen.orCol x j) := by
  obtain ⟨T0, hT⟩ := hword
  let p := w.length
  let Kmax := ladderDepth root
  let R : Nat → Nat := fun m => encRow x (T0 + m * p) j Kmax
  let st : Nat → Nat × Nat × Nat × Nat := fun m => resolve root (R m)
  have hblock : ∀ m k, k < p → evol x (T0 + m * p + k) j = w.getD k false := by
    intro m k hk
    rw [hT _ (by omega), show T0 + m * p + k - T0 = k + m * p by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hstep : ∀ m,
      ((st (m + 1)).1 < (st m).1 ∨
        (0 < (st m).2.1 ∧ (st (m + 1)).1 = (st m).1 ∧ (st (m + 1)).2.1 = (st m).2.1 ∧
          (st (m + 1)).2.2.1 = ((st m).2.2.1 + 1) % (st m).2.1)) ∧
      (0 < (st m).2.1 →
        (∃ ms, lookupPTable (st m).1 ptable = some ms ∧
          ms.length = (st m).2.1 ∧ ms.getD (st m).2.2.1 0 = (st m).2.2.2) ∧
        (∀ k, k < p → (st m).2.2.2.testBit k = orCol x j (T0 + m * p + k))) := by
    intro m
    obtain ⟨d, s, _, hdK, hs_lt, hs_ag, hleaf⟩ :=
      checkSub_resolve root 0 0 (R m) hchk (by omega)
        (fun _ hk => absurd hk (Nat.not_lt_zero _))
    simp only [Nat.zero_add, Nat.shiftRight_zero] at hdK hleaf
    let r := (st m).1
    let per := (st m).2.1
    let ph := (st m).2.2.1
    let um := (st m).2.2.2
    change checkLeaf w bmAt nbmAt ptable root d s r per ph um = true at hleaf
    unfold checkLeaf at hleaf
    dsimp only at hleaf
    let okHead := decide (p ≤ d) &&
      (if per == 0 then true
       else decide (ph < per) &&
         match lookupPTable r ptable with
         | none => false
         | some ms => (ms.length == per) && (ms.getD ph 0 == um))
    have hokHead : okHead = true := by
      cases hok : okHead
      · change (if !okHead then false else _) = true at hleaf
        rw [hok] at hleaf; simp at hleaf
      · rfl
    change (if !okHead then false else _) = true at hleaf
    rw [hokHead] at hleaf
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
    have hdp : p ≤ d := of_decide_eq_true ((Bool.and_eq_true _ _).mp hokHead).1
    have hs_cone : ∀ k, k < d → s.testBit k = evol x (T0 + m * p) (j + 1 + k) := by
      intro k hk
      rw [hs_ag k hk]
      exact (enc_encRow (x := x) Kmax (T0 + m * p) j).2 k (by omega)
    let ev := evolveLow d p ((1 <<< d) - 1) ((1 <<< (d - p)) - 1) w 0 s 0 0
    have hev := evolveLow_spec (x := x) (j := j) (T0 := T0 + m * p) hdp w 0 s 0 0
      (by omega) (by simpa using hs_cone) (by simpa using hblock m)
      (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun k _ => Nat.zero_testBit k)
      (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun k _ => Nat.zero_testBit k)
    have hlo : ∀ k, k < d - p → ev.1.testBit k = evol x (T0 + (m + 1) * p) (j + 1 + k) := by
      intro k hk
      rw [show T0 + (m + 1) * p = T0 + m * p + p by rw [Nat.succ_mul]; omega]
      exact hev.1 k hk
    have hwall : ∀ k, k < p →
        ev.2.1.testBit k = evol x (T0 + m * p + k) (j + ((d - p : Nat) : Int)) := hev.2.1
    have hom : ∀ k, k < p → ev.2.2.testBit k = orCol x j (T0 + m * p + k) := hev.2.2
    have hper_info : 0 < per →
        (∃ ms, lookupPTable r ptable = some ms ∧ ms.length = per ∧ ms.getD ph 0 = um) ∧
        (∀ k, k < p → um.testBit k = orCol x j (T0 + m * p + k)) := by
      intro hper0
      have h2 := ((Bool.and_eq_true _ _).mp hokHead).2
      have hne0 : (per == 0) = false := beq_false_of_ne (Nat.ne_of_gt hper0)
      rw [ite_eq_right (by simp [hne0]), Bool.and_eq_true] at h2
      have hpt : ∃ ms, lookupPTable r ptable = some ms ∧ ms.length = per ∧ ms.getD ph 0 = um := by
        cases hlu : lookupPTable r ptable with
        | none => rw [hlu] at h2; simp at h2
        | some ms =>
          rw [hlu, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h2
          exact ⟨ms, rfl, h2.2.1, h2.2.2⟩
      have hom_eq : ev.2.2 = um := by
        by_cases heq : ev.2.2 = um
        · exact heq
        · have hcond : (decide (per > 0) && (ev.2.2 != um)) = true := by
            simp [hper0, bne_iff_ne, heq]
          change (if (decide (per > 0) && (ev.2.2 != um)) = true then false else _) = true at hleaf
          rw [ite_eq_left hcond] at hleaf
          simp at hleaf
      exact ⟨hpt, fun k hk => by rw [← hom_eq]; exact hom k hk⟩
    have hbranch_chk :
        (match walkPrefix (d - p) root ev.1 with
         | .T r' => decide (r' < r)
         | .P r' per' ph' _ =>
             decide (r' < r) ||
               (decide (per > 0) && (r' == r) && (per' == per) && (ph' == (ph + 1) % per))
         | .B hi c0 c1 =>
             if hi < r then true
             else
               let M := reachMask p ev.2.1 (s >>> (d - p))
               checkMask p r per ph bmAt nbmAt 0 M (.B hi c0 c1)) = true := by
      change (if (decide (per > 0) && (ev.2.2 != um)) = true then false else _) = true at hleaf
      by_cases hguard : (decide (per > 0) && (ev.2.2 != um)) = true
      · rw [ite_eq_left hguard] at hleaf; simp at hleaf
      · rw [ite_eq_right hguard] at hleaf; exact hleaf
    have hlo_ag : ∀ k, k < d - p → ev.1.testBit k = (R (m + 1)).testBit k := by
      intro k hk
      rw [hlo k hk, (enc_encRow (x := x) Kmax (T0 + (m + 1) * p) j).2 k (by omega)]
    obtain ⟨hwalk_eq, hwalk_b⟩ := walkPrefix_sound (d - p) root ev.1 (R (m + 1)) hb hlo_ag
    refine ⟨?_, hper_info⟩
    cases hwres : walkPrefix (d - p) root ev.1 with
    | T r' =>
      rw [hwres] at hbranch_chk hwalk_eq
      have hst1 : st (m + 1) = (r', 0, 0, 0) := by
        change resolve root (R (m + 1)) = _; rw [← hwalk_eq]; rfl
      rw [hst1]
      exact Or.inl (of_decide_eq_true hbranch_chk)
    | P r' per' ph' um' =>
      rw [hwres] at hbranch_chk hwalk_eq
      have hst1 : st (m + 1) = (r', per', ph', um') := by
        change resolve root (R (m + 1)) = _; rw [← hwalk_eq]; rfl
      rw [hst1]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch_chk
      rcases hbranch_chk with hlt | ⟨⟨⟨hp0, hr⟩, hper⟩, hph⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hp0, hr, hper, hph⟩
    | B hi c0 c1 =>
      rw [hwres] at hbranch_chk hwalk_eq hwalk_b
      by_cases hhir : hi < r
      · have hle := checkBounds_branch (.B hi c0 c1) (R (m + 1) >>> (d - p)) hwalk_b hi c0 c1 rfl
        have hst1 : (st (m + 1)).1 ≤ hi := by
          change (resolve root (R (m + 1))).1 ≤ hi; rw [← hwalk_eq]; exact hle
        exact Or.inl (Nat.lt_of_le_of_lt hst1 hhir)
      · dsimp only at hbranch_chk
        rw [ite_eq_right hhir] at hbranch_chk
        have hhi_enc : Enc x p (T0 + m * p) (j + ((d - p : Nat) : Int)) (s >>> (d - p)) := by
          refine ⟨?_, fun k hk => ?_⟩
          · apply Nat.lt_pow_two_of_testBit
            intro i hi_ge
            rw [Nat.testBit_shiftRight]
            exact Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le hs_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          · rw [Nat.testBit_shiftRight, hs_cone (d - p + k) (by omega)]
            congr 1; omega
        obtain ⟨hi', hhi'_enc, hM_bit⟩ :=
          reachMaskAux_sound (x := x) (j' := j + ((d - p : Nat) : Int)) (p := p) (by omega)
            p (by omega) (T0 + m * p) ev.2.1 [s >>> (d - p)] (s >>> (d - p))
            List.mem_cons_self hhi_enc hwall
        have hag_top : ∀ k, k < p - 0 →
            (R (m + 1) >>> (d - p)).testBit k = hi'.testBit (0 + k) := by
          intro k hk
          rw [Nat.zero_add, Nat.testBit_shiftRight,
            (enc_encRow (x := x) Kmax (T0 + (m + 1) * p) j).2 (d - p + k) (by omega),
            hhi'_enc.2 k (by omega)]
          rw [show T0 + (m + 1) * p = T0 + m * p + p by rw [Nat.succ_mul]; omega]
          congr 1; omega
        have hres := checkMask_sound hbm (.B hi c0 c1) 0 (reachMask p ev.2.1 (s >>> (d - p)))
          hi' (R (m + 1) >>> (d - p)) hwalk_b hbranch_chk hM_bit hhi'_enc.1 hag_top
        have hst1 : resolve (.B hi c0 c1) (R (m + 1) >>> (d - p)) = st (m + 1) := hwalk_eq
        simpa [hst1] using hres
  have hdec : ∀ m, (st (m + 1)).1 ≤ (st m).1 := by
    intro m
    rcases (hstep m).1 with hlt | ⟨_, heq, _, _⟩
    · exact Nat.le_of_lt hlt
    · exact Nat.le_of_eq heq
  have hmono : ∀ a b, a ≤ b → (st b).1 ≤ (st a).1 := by
    intro a b hab
    obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (hdec (a + k)) (ih (by omega))
  obtain ⟨m0, hm0⟩ := exists_min_nat (fun m => (st m).1)
  have hconst_r : ∀ m, m0 ≤ m → (st m).1 = (st m0).1 := by
    intro m hm
    exact Nat.le_antisymm (hmono m0 m hm) (hm0 m)
  have hper_step : ∀ m, m0 ≤ m →
      0 < (st m).2.1 ∧ (st (m + 1)).2.1 = (st m).2.1 ∧
      (st (m + 1)).2.2.1 = ((st m).2.2.1 + 1) % (st m).2.1 := by
    intro m hm
    rcases (hstep m).1 with hlt | ⟨hp0, _, hper_eq, hph_eq⟩
    · have h1 := hconst_r m hm
      have h2 := hconst_r (m + 1) (by omega)
      omega
    · exact ⟨hp0, hper_eq, hph_eq⟩
  let perStar := (st m0).2.1
  have hperStar_pos : 0 < perStar := (hper_step m0 (Nat.le_refl m0)).1
  have hconst_per : ∀ k, (st (m0 + k)).2.1 = perStar := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show m0 + (k + 1) = (m0 + k) + 1 by omega, (hper_step (m0 + k) (by omega)).2.1, ih]
  let m1 := m0 + 1
  have hph_lt : ∀ m, m1 ≤ m → (st m).2.2.1 < perStar := by
    intro m hm
    have hprev : m0 ≤ m - 1 := by omega
    have hstep_prev := hper_step (m - 1) hprev
    have hper_prev : (st (m - 1)).2.1 = perStar := by
      have := hconst_per (m - 1 - m0)
      rwa [show m0 + (m - 1 - m0) = m - 1 by omega] at this
    have hm_eq : m - 1 + 1 = m := by omega
    rw [← hm_eq, hstep_prev.2.2, hper_prev]
    exact Nat.mod_lt _ hperStar_pos
  have hph_adv : ∀ a b, (st (m1 + a + b)).2.2.1 = ((st (m1 + a)).2.2.1 + b) % perStar := by
    intro a b
    induction b with
    | zero =>
      simp only [Nat.add_zero]
      exact (Nat.mod_eq_of_lt (hph_lt (m1 + a) (by omega))).symm
    | succ b ih =>
      have hst_per : (st (m1 + a + b)).2.1 = perStar := by
        have := hconst_per (1 + a + b)
        rwa [show m0 + (1 + a + b) = m1 + a + b by omega] at this
      rw [show m1 + a + (b + 1) = (m1 + a + b) + 1 by omega,
        (hper_step (m1 + a + b) (by omega)).2.2, hst_per, ih, Nat.add_mod,
        Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hphase_shift : ∀ a, (st (m1 + a + perStar)).2.2.1 = (st (m1 + a)).2.2.1 := by
    intro a
    rw [hph_adv a perStar, Nat.add_mod_right, Nat.mod_eq_of_lt (hph_lt (m1 + a) (by omega))]
  have hum_shift : ∀ a, (st (m1 + a + perStar)).2.2.2 = (st (m1 + a)).2.2.2 := by
    intro a
    have hp1 : 0 < (st (m1 + a)).2.1 := (hper_step (m1 + a) (by omega)).1
    have hp2 : 0 < (st (m1 + a + perStar)).2.1 := (hper_step (m1 + a + perStar) (by omega)).1
    obtain ⟨⟨ms1, hlu1, _, hget1⟩, _⟩ := (hstep (m1 + a)).2 hp1
    obtain ⟨⟨ms2, hlu2, _, hget2⟩, _⟩ := (hstep (m1 + a + perStar)).2 hp2
    have hr_eq : (st (m1 + a + perStar)).1 = (st (m1 + a)).1 := by
      rw [hconst_r (m1 + a + perStar) (by omega), hconst_r (m1 + a) (by omega)]
    rw [hr_eq, hlu1] at hlu2
    have hms : ms1 = ms2 := Option.some.inj hlu2
    subst hms
    rw [← hget1, ← hget2, hphase_shift a]
  refine ⟨T0 + m1 * p, perStar * p, Nat.mul_pos hperStar_pos hw, fun t ht => ?_⟩
  show orCol x j (t + perStar * p) = orCol x j t
  let q := (t - (T0 + m1 * p)) / p
  let rem := (t - (T0 + m1 * p)) % p
  have hrem : rem < p := Nat.mod_lt _ hw
  have ht_eq : t = T0 + (m1 + q) * p + rem := by
    have hd : p * q + rem = t - (T0 + m1 * p) := Nat.div_add_mod (t - (T0 + m1 * p)) p
    have hmul : p * q = q * p := Nat.mul_comm p q
    have hadd : (m1 + q) * p = m1 * p + q * p := Nat.add_mul m1 q p
    omega
  have ht2_eq : t + perStar * p = T0 + (m1 + q + perStar) * p + rem := by
    have hadd : (m1 + q + perStar) * p = (m1 + q) * p + perStar * p :=
      Nat.add_mul (m1 + q) perStar p
    omega
  have hm1q : m0 ≤ m1 + q := Nat.le_trans (Nat.le_succ m0) (Nat.le_add_right m1 q)
  have hm1qp : m0 ≤ m1 + q + perStar := Nat.le_trans hm1q (Nat.le_add_right _ perStar)
  have hp1 : 0 < (st (m1 + q)).2.1 := (hper_step (m1 + q) hm1q).1
  have hp2 : 0 < (st (m1 + q + perStar)).2.1 := (hper_step (m1 + q + perStar) hm1qp).1
  have hb1 := ((hstep (m1 + q)).2 hp1).2 rem hrem
  have hb2 := ((hstep (m1 + q + perStar)).2 hp2).2 rem hrem
  rw [ht2_eq, ht_eq, ← hb2, ← hb1, hum_shift q]

/-- **General multi-width layered strip soundness (every column of every left-finite config).** -/
theorem not_eventuallyWord_of_layered_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (w : List Bool) (bmAt nbmAt : Nat → Nat) (ptable : List (Nat × List Nat)) (root : Ladder)
    (hw : 0 < w.length)
    (hbm : bmSpec w.length bmAt nbmAt = true)
    (hb : checkBounds root = true)
    (hchk : checkSub w bmAt nbmAt ptable root 0 0 root = true) :
    ¬ Rule30FiniteStrips.EventuallyWord x j w := by
  intro hword
  have hcper : EventuallyPeriodic (fun t => evol x t j) := by
    obtain ⟨T0, hT⟩ := hword
    refine ⟨T0, w.length, hw, fun t ht => ?_⟩
    change evol x (t + w.length) j = evol x t j
    rw [hT t ht, hT (t + w.length) (by omega),
      show t + w.length - T0 = (t - T0) + w.length by omega, Nat.add_mod_right]
  exact orCol_not_eventuallyPeriodic hlo hzero j hcper
    (orCol_periodic_of_layered j w bmAt nbmAt ptable root hw hbm hb hchk hword)

/-- **General multi-width layered strip soundness (every rotation `v ++ u` of `w = u ++ v`).** -/
theorem not_eventuallyWord_rot_of_layered_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (u v : List Bool) (bmAt nbmAt : Nat → Nat) (ptable : List (Nat × List Nat)) (root : Ladder)
    (hw : 0 < (u ++ v).length)
    (hbm : bmSpec (u ++ v).length bmAt nbmAt = true)
    (hb : checkBounds root = true)
    (hchk : checkSub (u ++ v) bmAt nbmAt ptable root 0 0 root = true) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (v ++ u) := by
  intro hrot
  have hpos' : 0 < (v ++ u).length := by simp only [List.length_append] at hw ⊢; omega
  exact not_eventuallyWord_of_layered_leftmost hlo hzero j (u ++ v) bmAt nbmAt ptable root
    hw hbm hb hchk (eventuallyWord_swap hpos' hrot)

/-- **General multi-width layered strip soundness (every nonzero finite configuration).** -/
theorem not_eventuallyWord_of_layered_finite {x : Int → Bool}
    (hfin : FinConfig x) (hne : ∃ p, x p = true) (j : Int)
    (w : List Bool) (bmAt nbmAt : Nat → Nat) (ptable : List (Nat × List Nat)) (root : Ladder)
    (hw : 0 < w.length)
    (hbm : bmSpec w.length bmAt nbmAt = true)
    (hb : checkBounds root = true)
    (hchk : checkSub w bmAt nbmAt ptable root 0 0 root = true) :
    ¬ Rule30FiniteStrips.EventuallyWord x j w := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact not_eventuallyWord_of_layered_leftmost hlo hzero j w bmAt nbmAt ptable root hw hbm hb hchk

private def singleSeed (p : Int) : Bool := decide (p = 0)

private theorem evol_singleSeed : ∀ (t : Nat) (p : Int), evol singleSeed t p = cell t p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol singleSeed t (p - 1)) (evol singleSeed t p) (evol singleSeed t (p + 1)) =
      rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
    rw [evol_singleSeed t (p - 1), evol_singleSeed t p, evol_singleSeed t (p + 1)]

/-- **General multi-width layered strip soundness (single-seed center column).** -/
theorem not_eventuallyWord_of_layered_center
    (w : List Bool) (bmAt nbmAt : Nat → Nat) (ptable : List (Nat × List Nat)) (root : Ladder)
    (hw : 0 < w.length)
    (hbm : bmSpec w.length bmAt nbmAt = true)
    (hb : checkBounds root = true)
    (hchk : checkSub w bmAt nbmAt ptable root 0 0 root = true) :
    ¬ Rule30StripCertificates.EventuallyWord w := by
  intro ⟨T0, hT⟩
  refine not_eventuallyWord_of_layered_leftmost (x := singleSeed) (lo := 0)
    rfl (fun p hp => decide_eq_false (by omega)) 0 w bmAt nbmAt ptable root hw hbm hb hchk ⟨T0, ?_⟩
  intro t ht
  rw [evol_singleSeed]
  exact hT t ht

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

/-! ### Hybrid bit-parallel base-layer soundness (`orCol_periodic_of_layered_base`) -/

private theorem flipFast_eq_flipStep (K k Lm T : Nat) :
    flipFast (1 <<< k) (1 <<< K) (bm k (K + 1)) (fullSet (K + 1) ^^^ bm k (K + 1))
      (bm K (K + 1)) (fullSet (K + 1) ^^^ bm K (K + 1)) Lm (fullSet (K + 1) ^^^ Lm) T =
      flipStep K (K + 1) k Lm T := by
  unfold flipFast flipStep
  simp only [Nat.one_shiftLeft]

private theorem sweepFast_eq_sweep {K : Nat} {bmExt nbmExt : Nat → Nat}
    (hbm : bmSpec (K + 1) bmExt nbmExt = true) (a : Bool) :
    ∀ k, k ≤ K → ∀ T,
      sweepFast K bmExt nbmExt (fullSet (K + 1)) a k T = sweep K a k T
  | 0, _, _ => rfl
  | k + 1, hk, T => by
    unfold sweepFast sweep
    dsimp only
    obtain ⟨hbk, hnbk⟩ := bmSpecAux_sound (K + 1) bmExt nbmExt (K + 1) hbm k (by omega)
    obtain ⟨hbK, hnbK⟩ := bmSpecAux_sound (K + 1) bmExt nbmExt (K + 1) hbm K (by omega)
    have hLm :
        (if (k == 0) = true then if a = true then fullSet (K + 1) else 0 else bmExt (k - 1)) =
          leftMask (K + 1) a k := by
      unfold leftMask
      cases k with
      | zero => simp
      | succ k' =>
        have h1 := (bmSpecAux_sound (K + 1) bmExt nbmExt (K + 1) hbm k' (by omega)).1
        simp [h1]
    have hnLm :
        (if (k == 0) = true then if a = true then 0 else fullSet (K + 1) else nbmExt (k - 1)) =
          fullSet (K + 1) ^^^ leftMask (K + 1) a k := by
      unfold leftMask
      cases k with
      | zero =>
        cases a <;> simp
      | succ k' =>
        have h2 := (bmSpecAux_sound (K + 1) bmExt nbmExt (K + 1) hbm k' (by omega)).2
        simp [h2]
    rw [hbk, hnbk, hbK, hnbK, hLm, hnLm, flipFast_eq_flipStep]
    exact sweepFast_eq_sweep hbm a k (by omega) _

theorem fimageFast_eq_fimage {K : Nat} {bmExt nbmExt : Nat → Nat}
    (hbm : bmSpec (K + 1) bmExt nbmExt = true) (a : Bool) (S : Nat) :
    fimageFast K bmExt nbmExt (fullSet K) (fullSet (K + 1)) a S = fimage K a S := by
  unfold fimageFast fimage
  dsimp only
  rw [Nat.one_shiftLeft, sweepFast_eq_sweep hbm a K (Nat.le_refl K)]

theorem enc_fimageWFast {x : Int → Bool} {j : Int} {p : Nat} {bmExt nbmExt : Nat → Nat}
    (hbm : bmSpec (p + 1) bmExt nbmExt = true) :
    ∀ (u : List Bool) (t s S : Nat),
      Enc x p t j s → S.testBit s = true →
      (∀ k, k < u.length → evol x (t + k) j = u.getD k false) →
      ∃ s', Enc x p (t + u.length) j s' ∧
        (fimageWFast p bmExt nbmExt (fullSet p) (fullSet (p + 1)) u S).testBit s' = true
  | [], t, s, S, he, hS, _ => ⟨s, he, hS⟩
  | a :: u, t, s, S, he, hS, hu => by
    have ha : evol x t j = a := by simpa using hu 0 (by simp)
    have he1 := enc_step he
    rw [ha] at he1
    have hS1 : (fimageFast p bmExt nbmExt (fullSet p) (fullSet (p + 1)) a S).testBit
        (stripStep p a (evol x t (j + 1 + p)) s) = true := by
      rw [fimageFast_eq_fimage hbm]
      exact fimage_mem (a := a) he.1 hS _
    obtain ⟨s', he', hS'⟩ := enc_fimageWFast hbm u (t + 1) _ _ he1 hS1 (fun k hk => by
      have h1 := hu (k + 1) (by simp; omega)
      rw [show t + (k + 1) = t + 1 + k by omega] at h1
      simpa using h1)
    refine ⟨s', ?_, hS'⟩
    rwa [show t + (a :: u).length = t + 1 + u.length by simp; omega]

theorem checkMaskEq_sound {p r per ph um : Nat} {bmAt nbmAt : Nat → Nat}
    (hbm : bmSpec p bmAt nbmAt = true) :
    ∀ (L : Ladder) (j M s R : Nat),
      checkMaskEq p r per ph um bmAt nbmAt j M L = true →
      M.testBit s = true →
      s < 2 ^ p →
      (∀ k, k < p - j → R.testBit k = s.testBit (j + k)) →
      resolve L R = (r, per, ph, um)
  | .T r', _, M, s, _, hchk, hM, _, _ => by
    have hMne : M ≠ 0 := by intro h0; subst h0; simp at hM
    cases hMeq : M with
    | zero => exact absurd hMeq hMne
    | succ m =>
      rw [hMeq] at hchk
      simp only [checkMaskEq, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨hr, hper⟩, hph⟩, hum⟩ := hchk
      dsimp [resolve]; rw [hr, hper, hph, hum]
  | .P r' per' ph' um', _, M, s, _, hchk, hM, _, _ => by
    have hMne : M ≠ 0 := by intro h0; subst h0; simp at hM
    cases hMeq : M with
    | zero => exact absurd hMeq hMne
    | succ m =>
      rw [hMeq] at hchk
      simp only [checkMaskEq, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨hr, hper⟩, hph⟩, hum⟩ := hchk
      dsimp [resolve]; rw [hr, hper, hph, hum]
  | .B _ c0 c1, j, M, s, R, hchk, hM, hs, hag => by
    have hMne : M ≠ 0 := by intro h0; subst h0; simp at hM
    cases hMeq : M with
    | zero => exact absurd hMeq hMne
    | succ m =>
      rw [hMeq] at hchk hM
      change (if j ≥ p then false
              else checkMaskEq p r per ph um bmAt nbmAt (j + 1) ((m + 1) &&& nbmAt j) c0 &&
                   checkMaskEq p r per ph um bmAt nbmAt (j + 1) ((m + 1) &&& bmAt j) c1) = true at hchk
      by_cases hjp : j ≥ p
      · rw [ite_eq_left hjp] at hchk; exact absurd hchk (by decide)
      · rw [ite_eq_right hjp, Bool.and_eq_true] at hchk
        have hjlt : j < p := by omega
        have hbit0 : R.testBit 0 = s.testBit j := by simpa using hag 0 (by omega)
        have hbit_eq : (R &&& 1 == 0) = !(s.testBit j) := by rw [and_one_beq_zero, hbit0]
        have hag' : ∀ k, k < p - (j + 1) → (R >>> 1).testBit k = s.testBit (j + 1 + k) := by
          intro k hk
          rw [Nat.testBit_shiftRight, show 1 + k = k + 1 by omega, hag (k + 1) (by omega)]
          congr 1; omega
        obtain ⟨hbm1, hnbm1⟩ := bmSpec_sound hbm hjlt hs
        dsimp [resolve]
        rw [hbit_eq]
        cases hsj : s.testBit j
        · simp only [Bool.not_false, ↓reduceIte]
          have hM0 : ((m + 1) &&& nbmAt j).testBit s = true := by
            rw [Nat.testBit_and, hM, hnbm1, hsj]; rfl
          exact checkMaskEq_sound hbm c0 (j + 1) ((m + 1) &&& nbmAt j) s (R >>> 1)
            hchk.1 hM0 hs hag'
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hM1 : ((m + 1) &&& bmAt j).testBit s = true := by
            rw [Nat.testBit_and, hM, hbm1, hsj]; rfl
          exact checkMaskEq_sound hbm c1 (j + 1) ((m + 1) &&& bmAt j) s (R >>> 1)
            hchk.2 hM1 hs hag'

private theorem land_one_shl_bne_zero (um t : Nat) : (um &&& (1 <<< t) != 0) = um.testBit t := by
  have h := land_one_shl_eq_zero_iff um t
  cases hu : um.testBit t
  · rw [hu] at h
    have h0 : um &&& (1 <<< t) = 0 := beq_iff_eq.mp h
    rw [h0]; rfl
  · rw [hu] at h
    have hne : um &&& (1 <<< t) ≠ 0 := by
      intro h0; rw [h0] at h; exact absurd h (by decide)
    simp [bne_iff_ne, hne]

theorem checkOrConstFast_sound {x : Int → Bool} {j : Int} {p um : Nat}
    {bmAt nbmAt bmExt nbmExt : Nat → Nat} (hp : 1 ≤ p)
    (hbm : bmSpec p bmAt nbmAt = true) (hbme : bmSpec (p + 1) bmExt nbmExt = true) :
    ∀ (u : List Bool) (T0 t s S : Nat),
      checkOrConstFast p bmAt nbmAt bmExt nbmExt (fullSet p) (fullSet (p + 1)) um u t S = true →
      Enc x p (T0 + t) j s → S.testBit s = true →
      (∀ k, k < u.length → evol x (T0 + t + k) j = u.getD k false) →
      ∀ k, k < u.length → um.testBit (t + k) = orCol x j (T0 + t + k)
  | [], _, _, _, _, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | c :: cs, T0, t, s, S, hchk, he, hS, hdrv, k, hk => by
    simp only [checkOrConstFast, Bool.and_eq_true] at hchk
    have hc : evol x (T0 + t) j = c := by simpa using hdrv 0 (by simp)
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      unfold orCol
      rw [hc]
      have hbitOk := hchk.1
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hbitOk ⊢
        obtain ⟨hbm0, hnbm0⟩ := bmSpec_sound hbm (by omega : 0 < p) he.1
        have hcol1 : evol x (T0 + t) (j + 1) = s.testBit 0 := by
          simpa using (he.2 0 (by omega)).symm
        rw [hcol1]
        rw [land_one_shl_bne_zero] at hbitOk
        cases humt : um.testBit t
        · rw [humt] at hbitOk
          simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hbitOk
          have hb := congrArg (fun n : Nat => n.testBit s) hbitOk
          rw [Nat.testBit_and, hS, hbm0, Bool.true_and, Nat.zero_testBit] at hb
          exact hb.symm
        · rw [humt] at hbitOk
          simp only [↓reduceIte, beq_iff_eq] at hbitOk
          have hb := congrArg (fun n : Nat => n.testBit s) hbitOk
          rw [Nat.testBit_and, hS, hnbm0, Bool.true_and, Nat.zero_testBit] at hb
          cases hs0 : s.testBit 0
          · rw [hs0] at hb; exact absurd hb (by decide)
          · rfl
      · simp only [↓reduceIte, Bool.true_or] at hbitOk ⊢
        rw [land_one_shl_bne_zero] at hbitOk
        exact hbitOk
    | succ k' =>
      have he1 := enc_step he
      rw [hc] at he1
      have hS1 : (fimageFast p bmExt nbmExt (fullSet p) (fullSet (p + 1)) c S).testBit
          (stripStep p c (evol x (T0 + t) (j + 1 + p)) s) = true := by
        rw [fimageFast_eq_fimage hbme]
        exact fimage_mem (a := c) he.1 hS _
      have hdrv' : ∀ m, m < cs.length → evol x (T0 + (t + 1) + m) j = cs.getD m false := by
        intro m hm
        have h1 := hdrv (m + 1) (by simp; omega)
        rw [show T0 + t + (m + 1) = T0 + (t + 1) + m by omega] at h1
        simpa using h1
      have hih := checkOrConstFast_sound hp hbm hbme cs T0 (t + 1)
        (stripStep p c (evol x (T0 + t) (j + 1 + p)) s) _ hchk.2
        (by rwa [show T0 + (t + 1) = T0 + t + 1 by omega]) hS1 hdrv' k' (by simp at hk; omega)
      rwa [show t + (k' + 1) = t + 1 + k' by omega, show T0 + t + (k' + 1) = T0 + (t + 1) + k' by omega]

theorem checkSubSkip_resolve {w : List Bool} {bmAt nbmAt : Nat → Nat}
    {ptable : List (Nat × List Nat)} {root : Ladder} {skipMask : Nat} :
    ∀ (L : Ladder) (d s R : Nat),
      checkSubSkip w bmAt nbmAt ptable root skipMask d s L = true →
      s < 2 ^ d →
      (∀ k, k < d → s.testBit k = R.testBit k) →
      ∃ d' s', d ≤ d' ∧ d' ≤ d + ladderDepth L ∧ s' < 2 ^ d' ∧
        (∀ k, k < d' → s'.testBit k = R.testBit k) ∧
        let res := resolve L (R >>> d)
        ((d' = w.length ∧ skipMask.testBit s' = true) ∨
          checkLeaf w bmAt nbmAt ptable root d' s' res.1 res.2.1 res.2.2.1 res.2.2.2 = true)
  | .T r, d, s, _, hchk, hs, hag => by
    refine ⟨d, s, Nat.le_refl d, by dsimp [ladderDepth]; omega, hs, hag, ?_⟩
    unfold checkSubSkip at hchk
    by_cases hcond : (d == w.length && (skipMask &&& (1 <<< s) != 0)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, land_one_shl_bne_zero] at hcond
      exact Or.inl hcond
    · rw [ite_eq_right hcond] at hchk
      exact Or.inr hchk
  | .P r per ph um, d, s, _, hchk, hs, hag => by
    refine ⟨d, s, Nat.le_refl d, by dsimp [ladderDepth]; omega, hs, hag, ?_⟩
    unfold checkSubSkip at hchk
    by_cases hcond : (d == w.length && (skipMask &&& (1 <<< s) != 0)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, land_one_shl_bne_zero] at hcond
      exact Or.inl hcond
    · rw [ite_eq_right hcond] at hchk
      exact Or.inr hchk
  | .B hi c0 c1, d, s, R, hchk, hs, hag => by
    simp only [checkSubSkip, Bool.and_eq_true] at hchk
    have hsh : (R >>> d) >>> 1 = R >>> (d + 1) := by rw [← Nat.shiftRight_add]
    have hbitd : ((R >>> d) &&& 1 == 0) = !(R.testBit d) := by
      rw [and_one_beq_zero, Nat.testBit_shiftRight, Nat.add_zero]
    dsimp [resolve]
    rw [hbitd, hsh]
    cases hRd : R.testBit d
    · simp only [Bool.not_false, ↓reduceIte]
      have hs0 : s < 2 ^ (d + 1) :=
        Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega))
      have hag0 : ∀ k, k < d + 1 → s.testBit k = R.testBit k := by
        intro k hk
        by_cases hkd : k < d
        · exact hag k hkd
        · have hkeq : k = d := by omega
          subst hkeq; rw [Nat.testBit_lt_two_pow hs, hRd]
      obtain ⟨d', s', hd1, hd2, hs', hag', hleaf⟩ :=
        checkSubSkip_resolve c0 (d + 1) s R hchk.1 hs0 hag0
      exact ⟨d', s', by omega, by dsimp [ladderDepth]; omega, hs', hag', hleaf⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hs1 : (s ||| (1 <<< d)) < 2 ^ (d + 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_or, testBit_one_shiftLeft]
        have h1 : s.testBit i = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega)))
        have h2 : decide (d = i) = false := decide_eq_false (by omega)
        simp [h1, h2]
      have hag1 : ∀ k, k < d + 1 → (s ||| (1 <<< d)).testBit k = R.testBit k := by
        intro k hk
        rw [Nat.testBit_or, testBit_one_shiftLeft]
        by_cases hkd : k < d
        · rw [hag k hkd, decide_eq_false (by omega), Bool.or_false]
        · have hkeq : k = d := by omega
          subst hkeq; rw [decide_eq_true rfl, Bool.or_true, hRd]
      obtain ⟨d', s', hd1, hd2, hs', hag', hleaf⟩ :=
        checkSubSkip_resolve c1 (d + 1) (s ||| (1 <<< d)) R hchk.2 hs1 hag1
      exact ⟨d', s', by omega, by dsimp [ladderDepth]; omega, hs', hag', hleaf⟩

private theorem mem_baseLevels_of_testBit_baseUnion {s : Nat} :
    ∀ (levels : List (Nat × Nat × Nat × Nat × Nat)),
      (baseUnion levels).testBit s = true →
      ∃ r per ph um S, (r, per, ph, um, S) ∈ levels ∧ S.testBit s = true
  | [], h => by simp [baseUnion] at h
  | (r, per, ph, um, S) :: rest, h => by
    simp only [baseUnion, Nat.testBit_or] at h
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact ⟨r, per, ph, um, S, List.mem_cons_self, h1⟩
    · obtain ⟨r', per', ph', um', S', hm, hb⟩ := mem_baseLevels_of_testBit_baseUnion rest h2
      exact ⟨r', per', ph', um', S', List.mem_cons_of_mem _ hm, hb⟩

private theorem checkBaseLevels_mem {w : List Bool} {bmAt nbmAt bmExt nbmExt : Nat → Nat}
    {fullP fullExt : Nat} {ptable : List (Nat × List Nat)} {root : Ladder} :
    ∀ (levels : List (Nat × Nat × Nat × Nat × Nat)),
      checkBaseLevels w bmAt nbmAt bmExt nbmExt fullP fullExt ptable root levels = true →
      ∀ r per ph um S, (r, per, ph, um, S) ∈ levels →
        checkBaseEntry w bmAt nbmAt bmExt nbmExt fullP fullExt ptable root r per ph um S = true
  | [], _, _, _, _, _, _, hm => nomatch hm
  | (r0, per0, ph0, um0, S0) :: rest, h, r, per, ph, um, S, hm => by
    simp only [checkBaseLevels, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq; exact h.1
    · exact checkBaseLevels_mem rest h.2 r per ph um S htail

/-- **General hybrid bit-parallel base + multi-width layered soundness.**
Certifies width-`|w|` leaves in bulk via `checkBaseLevels` (`fimageFast`) and lifted leaves
via `checkSubSkip`. -/
theorem orCol_periodic_of_layered_base {x : Int → Bool} (j : Int) (w : List Bool)
    (bmAt nbmAt bmExt nbmExt : Nat → Nat) (ptable : List (Nat × List Nat)) (root : Ladder)
    (baseLevels : List (Nat × Nat × Nat × Nat × Nat))
    (hw : 0 < w.length)
    (hbm : bmSpec w.length bmAt nbmAt = true)
    (hbme : bmSpec (w.length + 1) bmExt nbmExt = true)
    (hb : checkBounds root = true)
    (hbase : checkBaseLevels w bmAt nbmAt bmExt nbmExt
      (fullSet w.length) (fullSet (w.length + 1)) ptable root baseLevels = true)
    (hskip : checkSubSkip w bmAt nbmAt ptable root (baseUnion baseLevels) 0 0 root = true)
    (hword : Rule30FiniteStrips.EventuallyWord x j w) :
    EventuallyPeriodic (Rule30FiniteMaskedJen.orCol x j) := by
  obtain ⟨T0, hT⟩ := hword
  let p := w.length
  let Kmax := max p (ladderDepth root)
  let R : Nat → Nat := fun m => encRow x (T0 + m * p) j Kmax
  let st : Nat → Nat × Nat × Nat × Nat := fun m => resolve root (R m)
  have hblock : ∀ m k, k < p → evol x (T0 + m * p + k) j = w.getD k false := by
    intro m k hk
    rw [hT _ (by omega), show T0 + m * p + k - T0 = k + m * p by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hstep : ∀ m,
      ((st (m + 1)).1 < (st m).1 ∨
        (0 < (st m).2.1 ∧ (st (m + 1)).1 = (st m).1 ∧ (st (m + 1)).2.1 = (st m).2.1 ∧
          (st (m + 1)).2.2.1 = ((st m).2.2.1 + 1) % (st m).2.1)) ∧
      (0 < (st m).2.1 →
        (∃ ms, lookupPTable (st m).1 ptable = some ms ∧
          ms.length = (st m).2.1 ∧ ms.getD (st m).2.2.1 0 = (st m).2.2.2) ∧
        (∀ k, k < p → (st m).2.2.2.testBit k = orCol x j (T0 + m * p + k))) := by
    intro m
    obtain ⟨d, s, _, hdK, hs_lt, hs_ag, hcase⟩ :=
      checkSubSkip_resolve root 0 0 (R m) hskip (by omega)
        (fun _ hk => absurd hk (Nat.not_lt_zero _))
    simp only [Nat.zero_add, Nat.shiftRight_zero] at hdK hcase
    rcases hcase with ⟨hdp_eq, hbit_union⟩ | hleaf
    · -- Certified by bit-parallel `baseLevels`!
      subst hdp_eq
      obtain ⟨r, per, ph, um, S, hmemL, hS_bit⟩ := mem_baseLevels_of_testBit_baseUnion baseLevels hbit_union
      have hent := checkBaseLevels_mem baseLevels hbase r per ph um S hmemL
      simp only [checkBaseEntry, Bool.and_eq_true] at hent
      obtain ⟨⟨⟨_, hmaskEq⟩, hperChk⟩, hmaskImg⟩ := hent
      have hst_eq : st m = (r, per, ph, um) :=
        checkMaskEq_sound hbm root 0 S s (R m) hmaskEq hS_bit hs_lt (fun k hk => by
          rw [Nat.zero_add]; exact (hs_ag k hk).symm)
      have hs_enc : Enc x p (T0 + m * p) j s := by
        refine ⟨hs_lt, fun k hk => ?_⟩
        rw [hs_ag k hk]
        exact (enc_encRow (x := x) Kmax (T0 + m * p) j).2 k (by dsimp [Kmax]; omega)
      obtain ⟨s', hs'_enc, himg_bit⟩ :=
        enc_fimageWFast hbme w (T0 + m * p) s S hs_enc hS_bit (hblock m)
      have hag1 : ∀ k, k < p - 0 → (R (m + 1)).testBit k = s'.testBit (0 + k) := by
        intro k hk
        rw [Nat.zero_add, (enc_encRow (x := x) Kmax (T0 + (m + 1) * p) j).2 k (by dsimp [Kmax]; omega),
          hs'_enc.2 k (by omega)]
        rw [show T0 + (m + 1) * p = T0 + m * p + p by rw [Nat.succ_mul]; omega]
      have hres := checkMask_sound hbm root 0
        (fimageWFast p bmExt nbmExt (fullSet p) (fullSet (p + 1)) w S) s' (R (m + 1))
        hb hmaskImg himg_bit hs'_enc.1 hag1
      rw [hst_eq]
      refine ⟨hres, fun hper0 => ?_⟩
      have hne0 : (per == 0) = false := beq_false_of_ne (Nat.ne_of_gt hper0)
      rw [ite_eq_right (by simp [hne0]), Bool.and_eq_true, Bool.and_eq_true] at hperChk
      obtain ⟨⟨_, hptChk⟩, horChk⟩ := hperChk
      have hpt : ∃ ms, lookupPTable r ptable = some ms ∧ ms.length = per ∧ ms.getD ph 0 = um := by
        cases hlu : lookupPTable r ptable with
        | none => rw [hlu] at hptChk; simp at hptChk
        | some ms =>
          rw [hlu, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hptChk
          exact ⟨ms, rfl, hptChk.1, hptChk.2⟩
      have hor := checkOrConstFast_sound (x := x) (j := j) (by omega) hbm hbme w (T0 + m * p) 0 s S
        horChk (by simpa using hs_enc) hS_bit (by simpa using hblock m)
      exact ⟨hpt, fun k hk => by simpa using hor k hk⟩
    · -- Certified by lifted `checkLeaf` (identical to `orCol_periodic_of_layered`)
      let r := (st m).1
      let per := (st m).2.1
      let ph := (st m).2.2.1
      let um := (st m).2.2.2
      change checkLeaf w bmAt nbmAt ptable root d s r per ph um = true at hleaf
      unfold checkLeaf at hleaf
      dsimp only at hleaf
      let okHead := decide (p ≤ d) &&
        (if per == 0 then true
         else decide (ph < per) &&
           match lookupPTable r ptable with
           | none => false
           | some ms => (ms.length == per) && (ms.getD ph 0 == um))
      have hokHead : okHead = true := by
        cases hok : okHead
        · change (if !okHead then false else _) = true at hleaf
          rw [hok] at hleaf; simp at hleaf
        · rfl
      change (if !okHead then false else _) = true at hleaf
      rw [hokHead] at hleaf
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
      have hdp : p ≤ d := of_decide_eq_true ((Bool.and_eq_true _ _).mp hokHead).1
      have hs_cone : ∀ k, k < d → s.testBit k = evol x (T0 + m * p) (j + 1 + k) := by
        intro k hk
        rw [hs_ag k hk]
        exact (enc_encRow (x := x) Kmax (T0 + m * p) j).2 k (by dsimp [Kmax]; omega)
      let ev := evolveLow d p ((1 <<< d) - 1) ((1 <<< (d - p)) - 1) w 0 s 0 0
      have hev := evolveLow_spec (x := x) (j := j) (T0 := T0 + m * p) hdp w 0 s 0 0
        (by omega) (by simpa using hs_cone) (by simpa using hblock m)
        (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun k _ => Nat.zero_testBit k)
        (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun k _ => Nat.zero_testBit k)
      have hlo : ∀ k, k < d - p → ev.1.testBit k = evol x (T0 + (m + 1) * p) (j + 1 + k) := by
        intro k hk
        rw [show T0 + (m + 1) * p = T0 + m * p + p by rw [Nat.succ_mul]; omega]
        exact hev.1 k hk
      have hwall : ∀ k, k < p →
          ev.2.1.testBit k = evol x (T0 + m * p + k) (j + ((d - p : Nat) : Int)) := hev.2.1
      have hom : ∀ k, k < p → ev.2.2.testBit k = orCol x j (T0 + m * p + k) := hev.2.2
      have hper_info : 0 < per →
          (∃ ms, lookupPTable r ptable = some ms ∧ ms.length = per ∧ ms.getD ph 0 = um) ∧
          (∀ k, k < p → um.testBit k = orCol x j (T0 + m * p + k)) := by
        intro hper0
        have h2 := ((Bool.and_eq_true _ _).mp hokHead).2
        have hne0 : (per == 0) = false := beq_false_of_ne (Nat.ne_of_gt hper0)
        rw [ite_eq_right (by simp [hne0]), Bool.and_eq_true] at h2
        have hpt : ∃ ms, lookupPTable r ptable = some ms ∧ ms.length = per ∧ ms.getD ph 0 = um := by
          cases hlu : lookupPTable r ptable with
          | none => rw [hlu] at h2; simp at h2
          | some ms =>
            rw [hlu, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h2
            exact ⟨ms, rfl, h2.2.1, h2.2.2⟩
        have hom_eq : ev.2.2 = um := by
          by_cases heq : ev.2.2 = um
          · exact heq
          · have hcond : (decide (per > 0) && (ev.2.2 != um)) = true := by
              simp [hper0, bne_iff_ne, heq]
            change (if (decide (per > 0) && (ev.2.2 != um)) = true then false else _) = true at hleaf
            rw [ite_eq_left hcond] at hleaf
            simp at hleaf
        exact ⟨hpt, fun k hk => by rw [← hom_eq]; exact hom k hk⟩
      have hbranch_chk :
          (match walkPrefix (d - p) root ev.1 with
           | .T r' => decide (r' < r)
           | .P r' per' ph' _ =>
               decide (r' < r) ||
                 (decide (per > 0) && (r' == r) && (per' == per) && (ph' == (ph + 1) % per))
           | .B hi c0 c1 =>
               if hi < r then true
               else
                 let M := reachMask p ev.2.1 (s >>> (d - p))
                 checkMask p r per ph bmAt nbmAt 0 M (.B hi c0 c1)) = true := by
        change (if (decide (per > 0) && (ev.2.2 != um)) = true then false else _) = true at hleaf
        by_cases hguard : (decide (per > 0) && (ev.2.2 != um)) = true
        · rw [ite_eq_left hguard] at hleaf; simp at hleaf
        · rw [ite_eq_right hguard] at hleaf; exact hleaf
      have hlo_ag : ∀ k, k < d - p → ev.1.testBit k = (R (m + 1)).testBit k := by
        intro k hk
        rw [hlo k hk, (enc_encRow (x := x) Kmax (T0 + (m + 1) * p) j).2 k (by dsimp [Kmax]; omega)]
      obtain ⟨hwalk_eq, hwalk_b⟩ := walkPrefix_sound (d - p) root ev.1 (R (m + 1)) hb hlo_ag
      refine ⟨?_, hper_info⟩
      cases hwres : walkPrefix (d - p) root ev.1 with
      | T r' =>
        rw [hwres] at hbranch_chk hwalk_eq
        have hst1 : st (m + 1) = (r', 0, 0, 0) := by
          change resolve root (R (m + 1)) = _; rw [← hwalk_eq]; rfl
        rw [hst1]; exact Or.inl (of_decide_eq_true hbranch_chk)
      | P r' per' ph' um' =>
        rw [hwres] at hbranch_chk hwalk_eq
        have hst1 : st (m + 1) = (r', per', ph', um') := by
          change resolve root (R (m + 1)) = _; rw [← hwalk_eq]; rfl
        rw [hst1]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch_chk
        rcases hbranch_chk with hlt | ⟨⟨⟨hp0, hr⟩, hper⟩, hph⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨hp0, hr, hper, hph⟩
      | B hi c0 c1 =>
        rw [hwres] at hbranch_chk hwalk_eq hwalk_b
        by_cases hhir : hi < r
        · have hle := checkBounds_branch (.B hi c0 c1) (R (m + 1) >>> (d - p)) hwalk_b hi c0 c1 rfl
          have hst1 : (st (m + 1)).1 ≤ hi := by
            change (resolve root (R (m + 1))).1 ≤ hi; rw [← hwalk_eq]; exact hle
          exact Or.inl (Nat.lt_of_le_of_lt hst1 hhir)
        · dsimp only at hbranch_chk
          rw [ite_eq_right hhir] at hbranch_chk
          have hhi_enc : Enc x p (T0 + m * p) (j + ((d - p : Nat) : Int)) (s >>> (d - p)) := by
            refine ⟨?_, fun k hk => ?_⟩
            · apply Nat.lt_pow_two_of_testBit
              intro i hi_ge
              rw [Nat.testBit_shiftRight]
              exact Nat.testBit_lt_two_pow
                (Nat.lt_of_lt_of_le hs_lt (Nat.pow_le_pow_right (by omega) (by omega)))
            · rw [Nat.testBit_shiftRight, hs_cone (d - p + k) (by omega)]
              congr 1; omega
          obtain ⟨hi', hhi'_enc, hM_bit⟩ :=
            reachMaskAux_sound (x := x) (j' := j + ((d - p : Nat) : Int)) (p := p) (by omega)
              p (by omega) (T0 + m * p) ev.2.1 [s >>> (d - p)] (s >>> (d - p))
              List.mem_cons_self hhi_enc hwall
          have hag_top : ∀ k, k < p - 0 →
              (R (m + 1) >>> (d - p)).testBit k = hi'.testBit (0 + k) := by
            intro k hk
            rw [Nat.zero_add, Nat.testBit_shiftRight,
              (enc_encRow (x := x) Kmax (T0 + (m + 1) * p) j).2 (d - p + k) (by dsimp [Kmax]; omega),
              hhi'_enc.2 k (by omega)]
            rw [show T0 + (m + 1) * p = T0 + m * p + p by rw [Nat.succ_mul]; omega]
            congr 1; omega
          have hres := checkMask_sound hbm (.B hi c0 c1) 0 (reachMask p ev.2.1 (s >>> (d - p)))
            hi' (R (m + 1) >>> (d - p)) hwalk_b hbranch_chk hM_bit hhi'_enc.1 hag_top
          have hst1 : resolve (.B hi c0 c1) (R (m + 1) >>> (d - p)) = st (m + 1) := hwalk_eq
          simpa [hst1] using hres
  have hdec : ∀ m, (st (m + 1)).1 ≤ (st m).1 := by
    intro m
    rcases (hstep m).1 with hlt | ⟨_, heq, _, _⟩
    · exact Nat.le_of_lt hlt
    · exact Nat.le_of_eq heq
  have hmono : ∀ a b, a ≤ b → (st b).1 ≤ (st a).1 := by
    intro a b hab
    obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (hdec (a + k)) (ih (by omega))
  obtain ⟨m0, hm0⟩ := exists_min_nat (fun m => (st m).1)
  have hconst_r : ∀ m, m0 ≤ m → (st m).1 = (st m0).1 := fun m hm =>
    Nat.le_antisymm (hmono m0 m hm) (hm0 m)
  have hper_step : ∀ m, m0 ≤ m →
      0 < (st m).2.1 ∧ (st (m + 1)).2.1 = (st m).2.1 ∧
      (st (m + 1)).2.2.1 = ((st m).2.2.1 + 1) % (st m).2.1 := by
    intro m hm
    rcases (hstep m).1 with hlt | ⟨hp0, _, hper_eq, hph_eq⟩
    · have h1 := hconst_r m hm; have h2 := hconst_r (m + 1) (by omega); omega
    · exact ⟨hp0, hper_eq, hph_eq⟩
  let perStar := (st m0).2.1
  have hperStar_pos : 0 < perStar := (hper_step m0 (Nat.le_refl m0)).1
  have hconst_per : ∀ k, (st (m0 + k)).2.1 = perStar := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [show m0 + (k + 1) = (m0 + k) + 1 by omega, (hper_step (m0 + k) (by omega)).2.1, ih]
  let m1 := m0 + 1
  have hph_lt : ∀ m, m1 ≤ m → (st m).2.2.1 < perStar := by
    intro m hm
    have hstep_prev := hper_step (m - 1) (by omega)
    have hper_prev : (st (m - 1)).2.1 = perStar := by
      have := hconst_per (m - 1 - m0)
      rwa [show m0 + (m - 1 - m0) = m - 1 by omega] at this
    rw [show m = (m - 1) + 1 by omega, hstep_prev.2.2, hper_prev]
    exact Nat.mod_lt _ hperStar_pos
  have hph_adv : ∀ a b, (st (m1 + a + b)).2.2.1 = ((st (m1 + a)).2.2.1 + b) % perStar := by
    intro a b; induction b with
    | zero => simp only [Nat.add_zero]; exact (Nat.mod_eq_of_lt (hph_lt (m1 + a) (by omega))).symm
    | succ b ih =>
      have hst_per : (st (m1 + a + b)).2.1 = perStar := by
        have := hconst_per (1 + a + b)
        rwa [show m0 + (1 + a + b) = m1 + a + b by omega] at this
      rw [show m1 + a + (b + 1) = (m1 + a + b) + 1 by omega,
        (hper_step (m1 + a + b) (by omega)).2.2, hst_per, ih, Nat.add_mod,
        Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hphase_shift : ∀ a, (st (m1 + a + perStar)).2.2.1 = (st (m1 + a)).2.2.1 := fun a => by
    rw [hph_adv a perStar, Nat.add_mod_right, Nat.mod_eq_of_lt (hph_lt (m1 + a) (by omega))]
  have hum_shift : ∀ a, (st (m1 + a + perStar)).2.2.2 = (st (m1 + a)).2.2.2 := by
    intro a
    have hp1 : 0 < (st (m1 + a)).2.1 := (hper_step (m1 + a) (by omega)).1
    have hp2 : 0 < (st (m1 + a + perStar)).2.1 := (hper_step (m1 + a + perStar) (by omega)).1
    obtain ⟨⟨ms1, hlu1, _, hget1⟩, _⟩ := (hstep (m1 + a)).2 hp1
    obtain ⟨⟨ms2, hlu2, _, hget2⟩, _⟩ := (hstep (m1 + a + perStar)).2 hp2
    have hr_eq : (st (m1 + a + perStar)).1 = (st (m1 + a)).1 := by
      rw [hconst_r (m1 + a + perStar) (by omega), hconst_r (m1 + a) (by omega)]
    rw [hr_eq, hlu1] at hlu2
    have hms : ms1 = ms2 := Option.some.inj hlu2
    subst hms
    rw [← hget1, ← hget2, hphase_shift a]
  refine ⟨T0 + m1 * p, perStar * p, Nat.mul_pos hperStar_pos hw, fun t ht => ?_⟩
  show orCol x j (t + perStar * p) = orCol x j t
  let q := (t - (T0 + m1 * p)) / p
  let rem := (t - (T0 + m1 * p)) % p
  have hrem : rem < p := Nat.mod_lt _ hw
  have ht_eq : t = T0 + (m1 + q) * p + rem := by
    have hd : p * q + rem = t - (T0 + m1 * p) := Nat.div_add_mod (t - (T0 + m1 * p)) p
    have hmul : p * q = q * p := Nat.mul_comm p q
    have hadd : (m1 + q) * p = m1 * p + q * p := Nat.add_mul m1 q p
    omega
  have ht2_eq : t + perStar * p = T0 + (m1 + q + perStar) * p + rem := by
    have hadd : (m1 + q + perStar) * p = (m1 + q) * p + perStar * p :=
      Nat.add_mul (m1 + q) perStar p
    omega
  have hm1q : m0 ≤ m1 + q := Nat.le_trans (Nat.le_succ m0) (Nat.le_add_right m1 q)
  have hm1qp : m0 ≤ m1 + q + perStar := Nat.le_trans hm1q (Nat.le_add_right _ perStar)
  have hp1 : 0 < (st (m1 + q)).2.1 := (hper_step (m1 + q) hm1q).1
  have hp2 : 0 < (st (m1 + q + perStar)).2.1 := (hper_step (m1 + q + perStar) hm1qp).1
  have hb1 := ((hstep (m1 + q)).2 hp1).2 rem hrem
  have hb2 := ((hstep (m1 + q + perStar)).2 hp2).2 rem hrem
  rw [ht2_eq, ht_eq, ← hb2, ← hb1, hum_shift q]

/-- **General hybrid bit-parallel base + layered soundness (every column, left-finite).** -/
theorem not_eventuallyWord_of_layered_base_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (w : List Bool) (bmAt nbmAt bmExt nbmExt : Nat → Nat)
    (ptable : List (Nat × List Nat)) (root : Ladder)
    (baseLevels : List (Nat × Nat × Nat × Nat × Nat))
    (hw : 0 < w.length)
    (hbm : bmSpec w.length bmAt nbmAt = true)
    (hbme : bmSpec (w.length + 1) bmExt nbmExt = true)
    (hb : checkBounds root = true)
    (hbase : checkBaseLevels w bmAt nbmAt bmExt nbmExt
      (fullSet w.length) (fullSet (w.length + 1)) ptable root baseLevels = true)
    (hskip : checkSubSkip w bmAt nbmAt ptable root (baseUnion baseLevels) 0 0 root = true) :
    ¬ Rule30FiniteStrips.EventuallyWord x j w := by
  intro hword
  have hcper : EventuallyPeriodic (fun t => evol x t j) := by
    obtain ⟨T0, hT⟩ := hword
    refine ⟨T0, w.length, hw, fun t ht => ?_⟩
    change evol x (t + w.length) j = evol x t j
    rw [hT t ht, hT (t + w.length) (by omega),
      show t + w.length - T0 = (t - T0) + w.length by omega, Nat.add_mod_right]
  exact orCol_not_eventuallyPeriodic hlo hzero j hcper
    (orCol_periodic_of_layered_base j w bmAt nbmAt bmExt nbmExt ptable root baseLevels
      hw hbm hbme hb hbase hskip hword)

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
  refine not_eventually_000011111111_leftmost (x := singleSeed) (lo := 0)
    rfl (fun p hp => decide_eq_false (by omega)) 0 ⟨T0, ?_⟩
  intro t ht
  rw [evol_singleSeed]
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
  refine not_eventually_zeros4_ones_ge8_leftmost (x := singleSeed) (lo := 0)
    rfl (fun p hp => decide_eq_false (by omega)) 0 q hq ⟨T0, ?_⟩
  intro t ht
  rw [evol_singleSeed]
  exact hT t ht

end Ruliology.CellularAutomata.Rule30LayeredStripCertificates
