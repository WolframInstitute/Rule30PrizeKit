module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30LeftReset
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30WhiteSpacing
public import Ruliology.CellularAutomata.Rule30PeriodDivisibility
public import Ruliology.CellularAutomata.Rule30TailWalk
public import Ruliology.CellularAutomata.Rule30RankCert
public import Ruliology.CellularAutomata.Rule30BackwardWalk
public import Ruliology.CellularAutomata.Rule30LeftSettlingGap7

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30WhiteGapBridge

open Rule30Jen Rule30Prize Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded Rule30WhiteSpacing
open Rule30PeriodDivisibility Rule30TailWalk Rule30RankCert Rule30BackwardWalk Rule30LeftSettlingGap7

/-! ## Part A: Zero-entropy rank-certificate bridge (gaps 9–12, 15–40) -/
theorem no_gap_of_oddCert {c : TreeCert} {r : Nat}
    (hg3 : 3 ≤ c.g) (hg : c.g = 2 * r + 1) (hN : c.N = 2 ^ r)
    (hodd : allRange 0 c.N (checkOddAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allCycleStates c c.cycles)) = true)
    (hcyc : checkCyclesList c c.cycles = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) : False := by
  obtain ⟨T, hT⟩ := tail_walk_bridge hg3 hj hjg
  have hsw : stateWidth c.g = r := by rw [hg]; simp [stateWidth]
  have hres := walk_odd_cert_sound hg hN hodd hcov hcyc
    (v := walkState j c.g) (f := D (j + 1)) (T := T)
    (fun t ht => by rw [hN, ← hsw]; exact (hT t ht).1)
    (fun t ht => (hT t ht).2.1)
    (fun t ht => (hT t ht).2.2)
  rcases hres with hwhite | ⟨p, hnp2, hlp⟩
  · exact D_no_two_white j ⟨hj, hwhite⟩
  · exact not_evPeriodic_two_pow_of_nonPow2 hlp hnp2 (j + 1) (D_periodic (j + 1))

theorem no_gap_of_evenCert {c : TreeCert}
    (hg3 : 3 ≤ c.g) (hN : c.N = 2 ^ stateWidth c.g)
    (heven : allRange 0 c.N (checkEvenAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allCycleStates c c.cycles)) = true)
    (hcyc : checkCyclesList c c.cycles = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) : False := by
  obtain ⟨T, hT⟩ := tail_walk_bridge hg3 hj hjg
  have hres := walk_even_cert_sound heven hcov hcyc
    (v := walkState j c.g) (f := D (j + 1)) (T := T)
    (fun t ht => by rw [hN]; exact (hT t ht).1)
    (fun t ht => (hT t ht).2.1)
    (fun t ht => (hT t ht).2.2)
  rcases hres with hwhite | ⟨p, hnp2, hlp⟩
  · exact D_no_two_white j ⟨hj, hwhite⟩
  · exact not_evPeriodic_two_pow_of_nonPow2 hlp hnp2 (j + 1) (D_periodic (j + 1))



/-! ## Part B: Gap-7 / Gap-5 reduction bridge + `evWhite_D_twenty_eight` -/
/-! ## 1. Short kernel proof of `evWhite_D_twenty_eight` -/

private def simRow : Nat → Nat
  | 0 => 1 <<< 31
  | t + 1 =>
    let r := simRow t
    (r <<< 1) ^^^ (r ||| (r >>> 1))

private theorem cell_eq_false_of_lt : ∀ (t : Nat) (p : Int), p < -(t : Int) → cell t p = false
  | 0, p, hp => by simp [cell]; omega
  | t + 1, p, hp => by
    simp only [cell]
    rw [cell_eq_false_of_lt t (p - 1) (by omega),
        cell_eq_false_of_lt t p (by omega),
        cell_eq_false_of_lt t (p + 1) (by omega)]
    rfl

private theorem testBit_one_of_ne_zero (m : Nat) (hm : m ≠ 0) : (1 : Nat).testBit m = false := by
  cases m with
  | zero => omega
  | succ n => simp [Nat.testBit_succ]

private theorem testBit_simRow : ∀ (t : Nat), t ≤ 31 → ∀ k : Nat,
    (simRow t).testBit k = cell t ((k : Int) - 31)
  | 0, _, k => by
    simp only [simRow, cell, Nat.testBit_shiftLeft]
    by_cases hk : k = 31
    · subst hk; decide
    · have h1 : ¬ ((k : Int) - 31 = 0) := by omega
      simp only [h1, decide_false]
      by_cases hge : 31 ≤ k
      · simp only [hge, decide_true, Bool.true_and]
        exact testBit_one_of_ne_zero (k - 31) (by omega)
      · simp [hge]
  | t + 1, ht, k => by
    simp only [simRow, cell, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight]
    have ih := testBit_simRow t (by omega)
    have hmid : (simRow t).testBit k = cell t ((k : Int) - 31) := ih k
    have hright : (simRow t).testBit (1 + k) = cell t ((k : Int) - 31 + 1) := by
      rw [Nat.add_comm 1 k]
      have := ih (k + 1)
      have heq : ((k + 1 : Nat) : Int) - 31 = (k : Int) - 31 + 1 := by omega
      rw [heq] at this; exact this
    have hleft : (decide (1 ≤ k) && (simRow t).testBit (k - 1)) = cell t ((k : Int) - 31 - 1) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hlt : cell t ((0 : Int) - 31 - 1) = false := cell_eq_false_of_lt t _ (by omega)
        simpa [hlt]
      · have hge : 1 ≤ k := by omega
        have := ih (k - 1)
        have heq : ((k - 1 : Nat) : Int) - 31 = (k : Int) - 31 - 1 := by omega
        rw [heq] at this
        simpa [hge] using this
    rw [hleft, hmid, hright]; rfl

private def mask26 : Nat := (1 <<< 26) - 1

private theorem mask26_testBit (i : Nat) (hi : i < 26) : mask26.testBit i = true := by
  have heq : mask26 = 2 ^ 26 - 1 := by decide
  rw [heq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private def step26 (m : Nat) : Nat :=
  (((m <<< 2) ||| 1) &&& mask26) ^^^ (((m <<< 1) &&& mask26) ||| m)

private def d28Cycle (k : Nat) : Nat :=
  match k % 4 with
  | 0 => 0x1e972cf
  | 1 => 0x05e3ce2
  | 2 => 0x1868e6f
  | _ => 0x195a742

private theorem d28_row31_check : ((simRow 31 >>> 3) &&& mask26) = 0x1e972cf := by
  decide +kernel

private theorem step26_c0 : step26 0x1e972cf = 0x05e3ce2 := by decide +kernel
private theorem step26_c1 : step26 0x05e3ce2 = 0x1868e6f := by decide +kernel
private theorem step26_c2 : step26 0x1868e6f = 0x195a742 := by decide +kernel
private theorem step26_c3 : step26 0x195a742 = 0x1e972cf := by decide +kernel

private theorem step26_d28Cycle (k : Nat) : step26 (d28Cycle k) = d28Cycle (k + 1) := by
  have hm : k % 4 < 4 := Nat.mod_lt k (by decide)
  have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  unfold d28Cycle
  rw [h1]
  match h : k % 4 with
  | 0 => exact step26_c0
  | 1 => exact step26_c1
  | 2 => exact step26_c2
  | 3 => exact step26_c3
  | n + 4 => omega

private theorem D_two_ge2 (t : Nat) (ht : 2 ≤ t) : D 2 t = false := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  have hs := D_step 0 (k + 1)
  have h0 : D 0 (k + 1) = true := D_zero (k + 1)
  have h1 : D 1 (k + 1) = true := D_one k
  rw [h0, h1] at hs
  simpa [rule] using hs

private theorem D_three_plus_eq_d28Cycle : ∀ (k i : Nat), i < 26 →
    D (3 + i) (31 + k) = (d28Cycle k).testBit i
  | 0, i, hi => by
    have hsim := testBit_simRow 31 (Nat.le_refl 31) (3 + i)
    have hD : D (3 + i) 31 = cell 31 ((3 + i : Nat) - 31) := by
      simp [D]
    rw [Nat.add_zero, hD, ← hsim]
    have hmask : ((simRow 31 >>> 3) &&& mask26).testBit i = (simRow 31).testBit (3 + i) := by
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 3 i, mask26_testBit i hi]
      simp
    rw [← hmask, d28_row31_check]
    rfl
  | k + 1, i, hi => by
    have hstep := D_step (1 + i) (31 + k)
    have hidx : 1 + i + 2 = 3 + i := by omega
    have ht : 31 + (k + 1) = 31 + k + 1 := by omega
    rw [hidx] at hstep
    rw [ht, hstep, ← step26_d28Cycle k]
    simp only [step26, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hmi : mask26.testBit i = true := mask26_testBit i hi
    have hc : D (3 + i) (31 + k) = (d28Cycle k).testBit i :=
      D_three_plus_eq_d28Cycle k i hi
    have hb : D (1 + i + 1) (31 + k) = (decide (1 ≤ i) && (d28Cycle k).testBit (i - 1)) := by
      cases i with
      | zero =>
        simpa using D_two_ge2 (31 + k) (by omega)
      | succ i' =>
        have h1 : 1 + (i' + 1) + 1 = 3 + i' := by omega
        rw [h1]
        simpa using D_three_plus_eq_d28Cycle k i' (by omega)
    have ha : D (1 + i) (31 + k) =
        ((decide (2 ≤ i) && (d28Cycle k).testBit (i - 2)) || (1 : Nat).testBit i) := by
      match i with
      | 0 =>
        have hD1 : D 1 (31 + k) = true := by
          have := D_one (30 + k); simpa [show 30 + k + 1 = 31 + k by omega] using this
        simp [hD1]
      | 1 =>
        have hD2 : D 2 (31 + k) = false := D_two_ge2 (31 + k) (by omega)
        have h1b : (1 : Nat).testBit 1 = false := testBit_one_of_ne_zero 1 (by decide)
        simp [hD2, h1b]
      | i' + 2 =>
        have h1 : 1 + (i' + 2) = 3 + i' := by omega
        have h1b : (1 : Nat).testBit (i' + 2) = false := testBit_one_of_ne_zero (i' + 2) (by omega)
        rw [h1, h1b]
        simpa using D_three_plus_eq_d28Cycle k i' (by omega)
    rw [ha, hb, hc, hmi]
    simp

/-- **Diagonal `D 28` is eventually white** (onset 31), proved directly via `simRow 31` + 26-bit period-4 cycle. -/
theorem evWhite_D_twenty_eight : EvWhite (D 28) := by
  refine ⟨31, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = 31 + k := ⟨t - 31, by omega⟩
  have h := D_three_plus_eq_d28Cycle k 25 (by omega)
  have h25 : (d28Cycle k).testBit 25 = false := by
    unfold d28Cycle
    have hm : k % 4 < 4 := Nat.mod_lt k (by decide)
    match hmod : k % 4 with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | n + 4 => omega
  simpa [h25] using h

/-! ## 2. Intermediate-lane readout bridge -/

/-- Fast readout of lane `g - m` (which equals `D (j + m)`) from a lane-1 edge `s → s'`. -/
def laneReadoutFast (g m s s' : Nat) : Bool :=
  evalLaneFast (g - m) (edgeWin g s (s'.testBit (stateWidth g - 1)))

/-- For any `1 ≤ m ≤ g`, `laneReadoutFast g m` along `walkState j g` equals `D (j + m)`. -/
theorem tail_walk_bridge_lane {j g m T t : Nat}
    (hg : 3 ≤ g) (hm1 : 1 ≤ m) (hmg : m ≤ g) (ht : T ≤ t)
    (h0 : ∀ s, T ≤ s → D (j + g) s = false) :
    laneReadoutFast g m (walkState j g t) (walkState j g (t + 1)) = D (j + m) t := by
  have hsw1 : 1 ≤ stateWidth g := by simp [stateWidth]; omega
  have hbit : (walkState j g (t + 1)).testBit (stateWidth g - 1) =
      lane j g 1 (t + stateWidth g) := by
    simp only [walkState]
    rw [Rule30TailWalk.testBit_packNat (lane j g 1) (stateWidth g) (t + 1) (stateWidth g - 1) (by omega)]
    have : t + 1 + (stateWidth g - 1) = t + stateWidth g := by omega
    rw [this]
  have hpack : edgeWin g (walkState j g t) ((walkState j g (t + 1)).testBit (stateWidth g - 1)) =
      Rule30TailWalk.packNat (lane j g 1) t (stateWidth g + 1) := by
    rw [hbit, edgeWin, walkState, ← Rule30TailWalk.packNat_succ_right]
  rw [laneReadoutFast, hpack, evalLaneFast_eq_evalLane]
  have hW : (g - m - 1) / 2 < stateWidth g + 1 := by simp [stateWidth]; omega
  have hev := evalLane_packNat_eq_lane (j := j) (g := g) (T := T) (t := t)
    (W := stateWidth g + 1) (k := g - m) ht (by omega) hW h0
  rw [hev]
  have hlane : lane j g (g - m) t = D (j + m) t := by
    simp only [lane]
    congr 1; omega
  exact hlane

/-! ## 3. Extended cycle checker (tags: 0 = white D(j+1), 1 = non-2^k period, 2 = white D(j+m)) -/

def allCycleStatesExt (c : TreeCert) : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | (s0, P, _) :: rest => cycleStatesGo c.cycNext P s0 ++ allCycleStatesExt c rest

theorem mem_allCycleStatesExt (c : TreeCert) :
    ∀ xs u, u ∈ allCycleStatesExt c xs →
      ∃ cyc ∈ xs, ∃ φ, φ < cyc.2.1 ∧ iter c.cycNext φ cyc.1 = u
  | [], _, h => nomatch h
  | (s0, P, tag) :: rest, u, h => by
    simp only [allCycleStatesExt, List.mem_append] at h
    rcases h with h1 | h2
    · obtain ⟨φ, hφ, heq⟩ := mem_cycleStatesGo c.cycNext P s0 u h1
      exact ⟨(s0, P, tag), List.mem_cons_self, φ, hφ, heq⟩
    · obtain ⟨cyc, hmem, φ, hφ, heq⟩ := mem_allCycleStatesExt c rest u h2
      exact ⟨cyc, List.mem_cons_of_mem _ hmem, φ, hφ, heq⟩

def checkOneCycleExt (m : Nat) (c : TreeCert) (cyc : Nat × Nat × Nat) : Bool :=
  let (s0, P, tag) := cyc
  decide (0 < P) && (iter c.cycNext P s0 == s0) &&
  if tag == 0 then
    allFin P fun i => !readoutFast c.g (iter c.cycNext i s0) (c.cycNext (iter c.cycNext i s0))
  else if tag == 1 then
    decide (1 < stripTwo P) &&
    allFin P fun q =>
      decide (q = 0) ||
      anyFin P fun i =>
        readoutFast c.g (iter c.cycNext i s0) (c.cycNext (iter c.cycNext i s0)) !=
        readoutFast c.g (iter c.cycNext ((i + q) % P) s0) (c.cycNext (iter c.cycNext ((i + q) % P) s0))
  else if tag == 2 then
    allFin P fun i => !laneReadoutFast c.g m (iter c.cycNext i s0) (c.cycNext (iter c.cycNext i s0))
  else
    false

def checkCyclesListExt (m : Nat) (c : TreeCert) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | cyc :: rest => checkOneCycleExt m c cyc && checkCyclesListExt m c rest

theorem checkCyclesListExt_mem (m : Nat) (c : TreeCert) :
    ∀ xs, checkCyclesListExt m c xs = true → ∀ cyc, cyc ∈ xs → checkOneCycleExt m c cyc = true
  | [], _, _, h => nomatch h
  | a :: rest, h, cyc, hmem => by
    simp only [checkCyclesListExt, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ hm => exact checkCyclesListExt_mem m c rest h.2 cyc hm

theorem walk_of_step_sound_ext {m : Nat} {c : TreeCert} {cyclesExt : List (Nat × Nat × Nat)}
    (hcov : ∀ u, u < c.N → c.inCyc u = true → u ∈ allCycleStatesExt c cyclesExt)
    (hcyc : checkCyclesListExt m c cyclesExt = true)
    {v : Nat → Nat} {f fm : Nat → Bool} {T : Nat}
    (hlt    : ∀ t, T ≤ t → v t < c.N)
    (hread  : ∀ t, T ≤ t → f t = readout c.g (v t) (v (t + 1)))
    (hreadm : ∀ t, T ≤ t → fm t = laneReadoutFast c.g m (v t) (v (t + 1)))
    (hstep  : ∀ t, T ≤ t →
      c.rank (v (t + 1)) < c.rank (v t) ∨
      (c.inCyc (v t) = true ∧ v (t + 1) = c.cycNext (v t) ∧ c.rank (v (t + 1)) = c.rank (v t))) :
    EvWhite f ∨ (∃ p : Nat, 1 < stripTwo p ∧ LeastEvPeriod f p) ∨ EvWhite fm := by
  have hmono : ∀ t, T ≤ t → c.rank (v (t + 1)) ≤ c.rank (v t) := by
    intro t ht
    rcases hstep t ht with hlt_r | ⟨_, _, heq_r⟩ <;> omega
  obtain ⟨T', hTT', hconst⟩ := eventually_const_of_nonincreasing (r := fun t => c.rank (v t)) hmono
  have hcyc_step : ∀ t, T' ≤ t → c.inCyc (v t) = true ∧ v (t + 1) = c.cycNext (v t) := by
    intro t ht
    rcases hstep t (by omega) with hlt_r | ⟨hin, hnxt, _⟩
    · exfalso; have h1 := hconst t ht; have h2 := hconst (t + 1) (by omega); omega
    · exact ⟨hin, hnxt⟩
  let u0 := v T'
  have hu0_in : c.inCyc u0 = true := (hcyc_step T' (Nat.le_refl T')).1
  have hv_iter : ∀ k, v (T' + k) = iter c.cycNext k u0 := by
    intro k
    induction k with
    | zero => simp [iter, u0]
    | succ k ih =>
      have h1 : T' + (k + 1) = (T' + k) + 1 := by omega
      rw [h1, (hcyc_step (T' + k) (by omega)).2, ih, iter_succ_right]
  have hu0_mem : u0 ∈ allCycleStatesExt c cyclesExt := hcov u0 (hlt T' hTT') hu0_in
  obtain ⟨⟨s0, P, tag⟩, hmem, φ, _, hφ⟩ := mem_allCycleStatesExt c cyclesExt u0 hu0_mem
  have hcs := checkCyclesListExt_mem m c cyclesExt hcyc (s0, P, tag) hmem
  simp only [checkOneCycleExt] at hcs
  let w : Nat → Bool := fun k => readout c.g (iter c.cycNext k s0) (c.cycNext (iter c.cycNext k s0))
  let wm : Nat → Bool := fun k => laneReadoutFast c.g m (iter c.cycNext k s0) (c.cycNext (iter c.cycNext k s0))
  have hf_agree : ∀ k, f (T' + k) = w (φ + k) := by
    intro k
    rw [hread (T' + k) (by omega), hv_iter k]
    have h1 : T' + k + 1 = T' + (k + 1) := by omega
    rw [h1, hv_iter (k + 1), iter_succ_right, ← hφ, ← iter_add c.cycNext φ k s0]
  have hfm_agree : ∀ k, fm (T' + k) = wm (φ + k) := by
    intro k
    rw [hreadm (T' + k) (by omega), hv_iter k]
    have h1 : T' + k + 1 = T' + (k + 1) := by omega
    rw [h1, hv_iter (k + 1), iter_succ_right, ← hφ, ← iter_add c.cycNext φ k s0]
  match tag with
  | 0 =>
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
    rcases hcs with ⟨⟨hP, hret⟩, hall_w⟩
    have hw_per : ∀ i, w (i + P) = w i := by
      intro i; simp only [w]; rw [Nat.add_comm i P, iter_add, hret]
    left
    refine ⟨T', fun t ht => ?_⟩
    have ht' : t = T' + (t - T') := by omega
    rw [ht', hf_agree (t - T'), ← periodic_mod hw_per (φ + (t - T'))]
    have hmod : (φ + (t - T')) % P < P := Nat.mod_lt _ hP
    have hwb := (allFin_eq_true P _).mp hall_w ((φ + (t - T')) % P) hmod
    simpa [w, readoutFast_eq] using hwb
  | 1 =>
    simp only [show ((1 : Nat) == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
    rcases hcs with ⟨⟨hP, hret⟩, ⟨hnp2, hmin_b⟩⟩
    have hw_per : ∀ i, w (i + P) = w i := by
      intro i; simp only [w]; rw [Nat.add_comm i P, iter_add, hret]
    have hmin_p : ∀ q, 0 < q → q < P → ∃ i, i < P ∧ w i ≠ w ((i + q) % P) := by
      intro q hq hqlt
      have hq_b := (allFin_eq_true P _).mp hmin_b q hqlt
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hq_b
      rcases hq_b with hq0 | hany
      · omega
      · obtain ⟨i, hi, hne⟩ := (anyFin_eq_true P _).mp hany
        simp only [bne_iff_ne, readoutFast_eq] at hne
        exact ⟨i, hi, hne⟩
    exact Or.inr (Or.inl ⟨P, hnp2, leastEvPeriod_of_periodic_tail_shifted hP hw_per hf_agree hmin_p⟩)
  | 2 =>
    simp only [show ((2 : Nat) == 0) = false by decide, show ((2 : Nat) == 1) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hcs
    rcases hcs with ⟨⟨hP, hret⟩, hall_wm⟩
    have hwm_per : ∀ i, wm (i + P) = wm i := by
      intro i; simp only [wm]; rw [Nat.add_comm i P, iter_add, hret]
    right; right
    refine ⟨T', fun t ht => ?_⟩
    have ht' : t = T' + (t - T') := by omega
    rw [ht', hfm_agree (t - T'), ← periodic_mod hwm_per (φ + (t - T'))]
    have hmod : (φ + (t - T')) % P < P := Nat.mod_lt _ hP
    have hwb := (allFin_eq_true P _).mp hall_wm ((φ + (t - T')) % P) hmod
    simpa [wm] using hwb
  | n + 3 =>
    have h0 : ((n + 3 : Nat) == 0) = false := by simp
    have h1 : ((n + 3 : Nat) == 1) = false := by simp
    have h2 : ((n + 3 : Nat) == 2) = false := by simp
    simp [h0, h1, h2] at hcs

/-! ## 4. Odd and even extended soundness + gap-7 / gap-5 reduction wrappers -/

private theorem odd_step_of_check {c : TreeCert} {r : Nat}
    (hg : c.g = 2 * r + 1) (hN : c.N = 2 ^ r)
    (hodd : allRange 0 c.N (checkOddAt c) = true)
    {v : Nat → Nat} {T : Nat}
    (hlt : ∀ t, T ≤ t → v t < c.N)
    (hedge : ∀ t, T ≤ t → IsEdge c.g (v t) (v (t + 1))) :
    ∀ t, T ≤ t →
      c.rank (v (t + 1)) < c.rank (v t) ∨
      (c.inCyc (v t) = true ∧ v (t + 1) = c.cycNext (v t) ∧ c.rank (v (t + 1)) = c.rank (v t)) := by
  intro t ht
  have hu : v t < c.N := hlt t ht
  have hck := (allRange_eq_true 0 c.N (checkOddAt c)).mp hodd (v t) (Nat.zero_le _) (by omega)
  simp only [checkOddAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨b, hb, hnxt⟩ := hedge t ht
  have hb_eq : b = evalLaneFast c.g (v t) := by
    rw [hg] at hb ⊢
    exact (hasEdgeBit_odd_unique (r := r) (s := v t) (by omega) b).mp hb
  have hv1 : v (t + 1) = nextState c.g (v t) (evalLaneFast c.g (v t)) := by
    rw [← hnxt, hb_eq]
  rw [hv1]
  rcases hck with hlt_r | ⟨⟨hin, hcb⟩, heq_r⟩
  · exact Or.inl hlt_r
  · right
    refine ⟨hin, ?_, heq_r⟩
    simp only [TreeCert.cycNext, ← hcb]

private theorem even_step_of_check {c : TreeCert}
    (heven : allRange 0 c.N (checkEvenAt c) = true)
    {v : Nat → Nat} {T : Nat}
    (hlt : ∀ t, T ≤ t → v t < c.N)
    (hedge : ∀ t, T ≤ t → IsEdge c.g (v t) (v (t + 1))) :
    ∀ t, T ≤ t →
      c.rank (v (t + 1)) < c.rank (v t) ∨
      (c.inCyc (v t) = true ∧ v (t + 1) = c.cycNext (v t) ∧ c.rank (v (t + 1)) = c.rank (v t)) := by
  have hnot_dead : ∀ t, T ≤ t → c.isDead (v t) = false := by
    have haux : ∀ d t, T ≤ t → c.isDead (v t) = true → c.delta (v t) = d → False := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro t ht hdu hdel
        have hu : v t < c.N := hlt t ht
        have hck := (allRange_eq_true 0 c.N (checkEvenAt c)).mp heven (v t) (Nat.zero_le _) (by omega)
        simp only [checkEvenAt, hdu, ↓reduceIte, Bool.and_eq_true] at hck
        obtain ⟨b, hb, hnxt⟩ := hedge t ht
        have hdb : checkDeadBitFast c (v t) b = true := by
          cases b
          · exact hck.1
          · exact hck.2
        simp only [checkDeadBitFast, hasEdgeBitFast_eq, hb, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, decide_eq_true_eq] at hdb
        rw [hnxt] at hdb
        exact ih (c.delta (v (t + 1))) (by omega) (t + 1) (by omega) hdb.1 rfl
    intro t ht
    cases hd : c.isDead (v t)
    · rfl
    · exact False.elim (haux (c.delta (v t)) t ht hd rfl)
  intro t ht
  have hu : v t < c.N := hlt t ht
  have hdu : c.isDead (v t) = false := hnot_dead t ht
  have hdv : c.isDead (v (t + 1)) = false := hnot_dead (t + 1) (by omega)
  have hck := (allRange_eq_true 0 c.N (checkEvenAt c)).mp heven (v t) (Nat.zero_le _) (by omega)
  simp only [checkEvenAt, hdu, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
  obtain ⟨b, hb, hnxt⟩ := hedge t ht
  have hrb : checkRankBitFast c (v t) b = true := by
    cases b
    · exact hck.1
    · exact hck.2
  simp only [checkRankBitFast, hasEdgeBitFast_eq, hb, Bool.not_true, Bool.false_or] at hrb
  rw [hnxt, hdv, Bool.false_or] at hrb
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrb
  rcases hrb with hlt_r | ⟨⟨hin, hcb⟩, heq_r⟩
  · exact Or.inl hlt_r
  · right
    refine ⟨hin, ?_, heq_r⟩
    rw [← hnxt]; simp only [TreeCert.cycNext, ← hcb]

private theorem cov_of_allRange {c : TreeCert} {cyclesExt : List (Nat × Nat × Nat)}
    (hcov : allRange 0 c.N (checkInCycAt c (allCycleStatesExt c cyclesExt)) = true) :
    ∀ u, u < c.N → c.inCyc u = true → u ∈ allCycleStatesExt c cyclesExt := by
  intro u hu hin
  have h := (allRange_eq_true 0 c.N _).mp hcov u (Nat.zero_le _) (by omega)
  simp only [checkInCycAt, hin, Bool.not_true, Bool.false_or] at h
  exact (listContains_iff u _).mp h

/-- Top-level odd-gap reduction using `Rule30LeftSettlingGap7.no_white_gap_seven` (for `g = 35, 43`). -/
theorem no_gap_of_oddCert_gap7 {c : TreeCert} {r : Nat} {cyclesExt : List (Nat × Nat × Nat)}
    (hg7 : 7 ≤ c.g) (hg : c.g = 2 * r + 1) (hN : c.N = 2 ^ r)
    (hodd : allRange 0 c.N (checkOddAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allCycleStatesExt c cyclesExt)) = true)
    (hcyc : checkCyclesListExt 7 c cyclesExt = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) : False := by
  obtain ⟨T1, hT1⟩ := hj
  obtain ⟨T2, hT2⟩ := hjg
  let T := max T1 T2
  have h0 : ∀ s, T ≤ s → D (j + c.g) s = false := fun s hs => hT2 s (by omega)
  obtain ⟨T', hT'⟩ := tail_walk_bridge (j := j) (g := c.g) (by omega) ⟨T1, hT1⟩ ⟨T2, hT2⟩
  let T0 := max T T'
  have hsw : stateWidth c.g = r := by rw [hg]; simp [stateWidth]
  have hlt : ∀ t, T0 ≤ t → walkState j c.g t < c.N := fun t ht => by
    rw [hN, ← hsw]; exact (hT' t (by omega)).1
  have hedge : ∀ t, T0 ≤ t → IsEdge c.g (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (isEdgeBool_iff _ _ _).mp (hT' t (by omega)).2.1
  have hread : ∀ t, T0 ≤ t → D (j + 1) t = readout c.g (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (hT' t (by omega)).2.2
  have hread7 : ∀ t, T0 ≤ t →
      D (j + 7) t = laneReadoutFast c.g 7 (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (tail_walk_bridge_lane (by omega) (by omega) hg7 (by omega) h0).symm
  have hres := walk_of_step_sound_ext (m := 7) (cov_of_allRange hcov) hcyc
    hlt hread hread7 (odd_step_of_check hg hN hodd hlt hedge)
  rcases hres with hwhite | ⟨p, hnp2, hlp⟩ | h7
  · exact D_no_two_white j ⟨⟨T1, hT1⟩, hwhite⟩
  · exact not_evPeriodic_two_pow_of_nonPow2 hlp hnp2 (j + 1) (D_periodic (j + 1))
  · exact Rule30LeftSettlingGap7.no_white_gap_seven j ⟨⟨T1, hT1⟩, h7⟩

/-- Top-level even-gap reduction using `Rule30LeftSettlingGap7.no_white_gap_seven` (for `g = 28, 36, 42, 50`). -/
theorem no_gap_of_evenCert_gap7 {c : TreeCert} {cyclesExt : List (Nat × Nat × Nat)}
    (hg7 : 7 ≤ c.g) (hN : c.N = 2 ^ stateWidth c.g)
    (heven : allRange 0 c.N (checkEvenAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allCycleStatesExt c cyclesExt)) = true)
    (hcyc : checkCyclesListExt 7 c cyclesExt = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) : False := by
  obtain ⟨T1, hT1⟩ := hj
  obtain ⟨T2, hT2⟩ := hjg
  let T := max T1 T2
  have h0 : ∀ s, T ≤ s → D (j + c.g) s = false := fun s hs => hT2 s (by omega)
  obtain ⟨T', hT'⟩ := tail_walk_bridge (j := j) (g := c.g) (by omega) ⟨T1, hT1⟩ ⟨T2, hT2⟩
  let T0 := max T T'
  have hlt : ∀ t, T0 ≤ t → walkState j c.g t < c.N := fun t ht => by
    rw [hN]; exact (hT' t (by omega)).1
  have hedge : ∀ t, T0 ≤ t → IsEdge c.g (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (isEdgeBool_iff _ _ _).mp (hT' t (by omega)).2.1
  have hread : ∀ t, T0 ≤ t → D (j + 1) t = readout c.g (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (hT' t (by omega)).2.2
  have hread7 : ∀ t, T0 ≤ t →
      D (j + 7) t = laneReadoutFast c.g 7 (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (tail_walk_bridge_lane (by omega) (by omega) hg7 (by omega) h0).symm
  have hres := walk_of_step_sound_ext (m := 7) (cov_of_allRange hcov) hcyc
    hlt hread hread7 (even_step_of_check heven hlt hedge)
  rcases hres with hwhite | ⟨p, hnp2, hlp⟩ | h7
  · exact D_no_two_white j ⟨⟨T1, hT1⟩, hwhite⟩
  · exact not_evPeriodic_two_pow_of_nonPow2 hlp hnp2 (j + 1) (D_periodic (j + 1))
  · exact Rule30LeftSettlingGap7.no_white_gap_seven j ⟨⟨T1, hT1⟩, h7⟩

/-- Top-level even-gap reduction using `Rule30WhiteSpacing.gap_five_iff_eq_two` (for `g = 26`). -/
theorem gap_eq_two_of_evenCert_gap5 {c : TreeCert} {cyclesExt : List (Nat × Nat × Nat)}
    (hg5 : 5 ≤ c.g) (hN : c.N = 2 ^ stateWidth c.g)
    (heven : allRange 0 c.N (checkEvenAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allCycleStatesExt c cyclesExt)) = true)
    (hcyc : checkCyclesListExt 5 c cyclesExt = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) : j = 2 := by
  obtain ⟨T1, hT1⟩ := hj
  obtain ⟨T2, hT2⟩ := hjg
  let T := max T1 T2
  have h0 : ∀ s, T ≤ s → D (j + c.g) s = false := fun s hs => hT2 s (by omega)
  obtain ⟨T', hT'⟩ := tail_walk_bridge (j := j) (g := c.g) (by omega) ⟨T1, hT1⟩ ⟨T2, hT2⟩
  let T0 := max T T'
  have hlt : ∀ t, T0 ≤ t → walkState j c.g t < c.N := fun t ht => by
    rw [hN]; exact (hT' t (by omega)).1
  have hedge : ∀ t, T0 ≤ t → IsEdge c.g (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (isEdgeBool_iff _ _ _).mp (hT' t (by omega)).2.1
  have hread : ∀ t, T0 ≤ t → D (j + 1) t = readout c.g (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (hT' t (by omega)).2.2
  have hread5 : ∀ t, T0 ≤ t →
      D (j + 5) t = laneReadoutFast c.g 5 (walkState j c.g t) (walkState j c.g (t + 1)) :=
    fun t ht => (tail_walk_bridge_lane (by omega) (by omega) hg5 (by omega) h0).symm
  have hres := walk_of_step_sound_ext (m := 5) (cov_of_allRange hcov) hcyc
    hlt hread hread5 (even_step_of_check heven hlt hedge)
  rcases hres with hwhite | ⟨p, hnp2, hlp⟩ | h5
  · exact False.elim (D_no_two_white j ⟨⟨T1, hT1⟩, hwhite⟩)
  · exact False.elim (not_evPeriodic_two_pow_of_nonPow2 hlp hnp2 (j + 1) (D_periodic (j + 1)))
  · exact (Rule30WhiteSpacing.gap_five_iff_eq_two j).mp ⟨⟨T1, hT1⟩, h5⟩



/-! ## Part C: General-period backward-walk bridge + `gap41_bwd_kill` -/
/-- Cycle specification for an odd-gap lane-graph + backward-walk certificate. -/
inductive BwdCycleSpec where
  | white (s0 P : Nat)
  | nonPow2 (s0 P : Nat)
  | bwdKill (s0 P w mu lam : Nat)
  | bwdUniqueHit (s0 P w hit mu lam : Nat)

def BwdCycleSpec.s0 : BwdCycleSpec → Nat
  | .white s0 _ => s0
  | .nonPow2 s0 _ => s0
  | .bwdKill s0 _ _ _ _ => s0
  | .bwdUniqueHit s0 _ _ _ _ _ => s0

def BwdCycleSpec.period : BwdCycleSpec → Nat
  | .white _ P => P
  | .nonPow2 _ P => P
  | .bwdKill _ P _ _ _ => P
  | .bwdUniqueHit _ P _ _ _ _ => P

def allBwdCycleStates (c : TreeCert) : List BwdCycleSpec → List Nat
  | [] => []
  | cyc :: rest => cycleStatesGo c.cycNext cyc.period cyc.s0 ++ allBwdCycleStates c rest

theorem mem_allBwdCycleStates (c : TreeCert) :
    ∀ xs u, u ∈ allBwdCycleStates c xs →
      ∃ cyc, cyc ∈ xs ∧ ∃ i, i < cyc.period ∧ Rule30RankCert.iter c.cycNext i cyc.s0 = u
  | [], _, h => nomatch h
  | cyc :: rest, u, h => by
    simp only [allBwdCycleStates, List.mem_append] at h
    rcases h with h1 | h2
    · obtain ⟨i, hi, heq⟩ := mem_cycleStatesGo c.cycNext cyc.period cyc.s0 u h1
      exact ⟨cyc, List.Mem.head _, i, hi, heq⟩
    · obtain ⟨cyc', hmem, i, hi, heq⟩ := mem_allBwdCycleStates c rest u h2
      exact ⟨cyc', List.Mem.tail _ hmem, i, hi, heq⟩

/-- Check that a cycle's readout bits match the packed word `w` (low `P` bits). -/
def checkReadoutWord (c : TreeCert) (s0 P w : Nat) : Bool :=
  allFin P fun i =>
    readoutFast c.g (Rule30RankCert.iter c.cycNext i s0) (c.cycNext (Rule30RankCert.iter c.cycNext i s0)) ==
    w.testBit i

/-- Check one cycle specification (lane-graph closure + readout / period / backward-walk check). -/
def checkOneBwdCycle (c : TreeCert) : BwdCycleSpec → Bool
  | .white s0 P =>
    decide (0 < P) && (Rule30RankCert.iter c.cycNext P s0 == s0) &&
    allFin P fun i =>
      !readoutFast c.g (Rule30RankCert.iter c.cycNext i s0) (c.cycNext (Rule30RankCert.iter c.cycNext i s0))
  | .nonPow2 s0 P =>
    decide (0 < P) && (Rule30RankCert.iter c.cycNext P s0 == s0) &&
    decide (1 < stripTwo P) &&
    allFin P fun q =>
      decide (q = 0) ||
      anyFin P fun i =>
        readoutFast c.g (Rule30RankCert.iter c.cycNext i s0) (c.cycNext (Rule30RankCert.iter c.cycNext i s0)) !=
        readoutFast c.g (Rule30RankCert.iter c.cycNext ((i + q) % P) s0)
          (c.cycNext (Rule30RankCert.iter c.cycNext ((i + q) % P) s0))
  | .bwdKill s0 P w mu lam =>
    decide (0 < P) && (Rule30RankCert.iter c.cycNext P s0 == s0) &&
    checkReadoutWord c s0 P w &&
    checkBwdKill P w mu lam
  | .bwdUniqueHit s0 P w hit mu lam =>
    decide (0 < P) && (Rule30RankCert.iter c.cycNext P s0 == s0) &&
    checkReadoutWord c s0 P w &&
    checkBwdUniqueHit P w hit mu lam

def checkBwdCyclesList (c : TreeCert) : List BwdCycleSpec → Bool
  | [] => true
  | cyc :: rest => checkOneBwdCycle c cyc && checkBwdCyclesList c rest

theorem checkBwdCyclesList_mem (c : TreeCert) :
    ∀ xs, checkBwdCyclesList c xs = true → ∀ cyc, cyc ∈ xs → checkOneBwdCycle c cyc = true
  | [], _, _, h => nomatch h
  | a :: rest, h, cyc, hmem => by
    simp only [checkBwdCyclesList, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ hm => exact checkBwdCyclesList_mem c rest h.2 cyc hm

/-- Extract the list of surviving `(P, w)` words from a cycle specification list. -/
def survivingWords : List BwdCycleSpec → List (Nat × Nat)
  | [] => []
  | .white _ _ :: rest => survivingWords rest
  | .nonPow2 _ _ :: rest => survivingWords rest
  | .bwdKill _ P w _ _ :: rest => (P, w) :: survivingWords rest
  | .bwdUniqueHit _ P w _ _ _ :: rest => (P, w) :: survivingWords rest

/-- Helper: extract `TailIsShiftOfNat` from a periodic readout agreeing with `w.testBit`. -/
private theorem tailIsShiftOfNat_of_cycle {c : TreeCert} {j T' φ s0 P w : Nat}
    (hP : 0 < P)
    (hret : Rule30RankCert.iter c.cycNext P s0 = s0)
    (hword : checkReadoutWord c s0 P w = true)
    (hf_agree : ∀ k, D (j + 1) (T' + k) =
      readout c.g (Rule30RankCert.iter c.cycNext (φ + k) s0)
        (c.cycNext (Rule30RankCert.iter c.cycNext (φ + k) s0))) :
    TailIsShiftOfNat j P w := by
  let rd : Nat → Bool := fun k =>
    readout c.g (Rule30RankCert.iter c.cycNext k s0) (c.cycNext (Rule30RankCert.iter c.cycNext k s0))
  have hrd_per : ∀ i, rd (i + P) = rd i := by
    intro i; simp only [rd]; rw [Nat.add_comm i P, Rule30RankCert.iter_add, hret]
  let r0 := (φ + P - T' % P) % P
  refine ⟨T', r0, fun t ht => ?_⟩
  have ht' : t = T' + (t - T') := by omega
  rw [ht', hf_agree (t - T')]
  change rd (φ + (t - T')) = w.testBit ((T' + (t - T') + r0) % P)
  rw [← periodic_mod hrd_per (φ + (t - T'))]
  have hmod_lt : (φ + (t - T')) % P < P := Nat.mod_lt _ hP
  have hbit := (allFin_eq_true P _).mp hword ((φ + (t - T')) % P) hmod_lt
  simp only [beq_iff_eq, readoutFast_eq] at hbit
  change readout c.g _ _ = _
  rw [hbit]
  congr 1
  have hle : T' % P ≤ P := Nat.le_of_lt (Nat.mod_lt T' hP)
  have h1 : (T' + (t - T') + r0) % P = (T' % P + (t - T') + (φ + P - T' % P)) % P := by
    simp only [r0]
    rw [Nat.add_mod (T' + (t - T')), Nat.mod_mod, ← Nat.add_mod]
    have hadd : T' + (t - T') + (φ + P - T' % P) = T' + ((t - T') + (φ + P - T' % P)) := by omega
    have hadd2 : T' % P + (t - T') + (φ + P - T' % P) = T' % P + ((t - T') + (φ + P - T' % P)) := by omega
    rw [hadd, hadd2]; simp [Nat.add_mod]
  have h2 : T' % P + (t - T') + (φ + P - T' % P) = (φ + (t - T')) + P := by omega
  rw [h1, h2, Nat.add_mod_right]

/-- Core odd-gap lane-graph walk theorem: an eventually-white pair `(D j, D (j + c.g))`
    must land on a listed cycle `cyc ∈ cycles`, which cannot be `.white` or `.nonPow2`. -/
theorem walk_odd_bwd_lands_on_cycle {c : TreeCert} {r : Nat} {cycles : List BwdCycleSpec}
    (hg3 : 3 ≤ c.g) (hg : c.g = 2 * r + 1) (hN : c.N = 2 ^ r)
    (hodd : allRange 0 c.N (checkOddAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allBwdCycleStates c cycles)) = true)
    (hcyc : checkBwdCyclesList c cycles = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) :
    ∃ cyc, cyc ∈ cycles ∧
      match cyc with
      | .white _ _ => False
      | .nonPow2 _ _ => False
      | .bwdKill _ P w _ _ => TailIsShiftOfNat j P w ∧ checkOneBwdCycle c cyc = true
      | .bwdUniqueHit _ P w _ _ _ => TailIsShiftOfNat j P w ∧ checkOneBwdCycle c cyc = true := by
  obtain ⟨T, hT⟩ := tail_walk_bridge hg3 hj hjg
  have hsw : stateWidth c.g = r := by rw [hg]; simp [stateWidth]
  let v := walkState j c.g
  have hlt : ∀ t, T ≤ t → v t < c.N := fun t ht => by rw [hN, ← hsw]; exact (hT t ht).1
  have hedge : ∀ t, T ≤ t → isEdgeBool c.g (v t) (v (t + 1)) = true := fun t ht => (hT t ht).2.1
  have hread : ∀ t, T ≤ t → D (j + 1) t = readout c.g (v t) (v (t + 1)) := fun t ht => (hT t ht).2.2
  have hstep : ∀ t, T ≤ t →
      c.rank (v (t + 1)) < c.rank (v t) ∨
      (c.inCyc (v t) = true ∧ v (t + 1) = c.cycNext (v t) ∧ c.rank (v (t + 1)) = c.rank (v t)) := by
    intro t ht
    have hco := (allRange_eq_true 0 c.N _).mp hodd (v t) (Nat.zero_le _) (by simpa using hlt t ht)
    obtain ⟨b, hb, hnxt⟩ := (isEdgeBool_iff c.g (v t) (v (t + 1))).mp (hedge t ht)
    have hbeq : b = evalLaneFast c.g (v t) := by
      have hlt2 : v t < 2 ^ r := by rw [← hN]; exact hlt t ht
      rw [hg] at hb ⊢
      exact (hasEdgeBit_odd_unique hlt2 b).mp hb
    simp only [checkOddAt, ← hbeq, hnxt, Bool.or_eq_true, Bool.and_eq_true,
               decide_eq_true_eq, beq_iff_eq] at hco
    rcases hco with hlt_r | ⟨⟨hin, hbc⟩, heq_r⟩
    · exact Or.inl hlt_r
    · right; refine ⟨hin, ?_, heq_r⟩; rw [← hnxt, hbc]; rfl
  have hmono : ∀ t, T ≤ t → c.rank (v (t + 1)) ≤ c.rank (v t) := by
    intro t ht; rcases hstep t ht with h | ⟨_, _, h⟩ <;> omega
  obtain ⟨T', hTT', hconst⟩ := eventually_const_of_nonincreasing (r := fun t => c.rank (v t)) hmono
  have hcyc_step : ∀ t, T' ≤ t → c.inCyc (v t) = true ∧ v (t + 1) = c.cycNext (v t) := by
    intro t ht
    rcases hstep t (by omega) with hlt_r | ⟨hin, hnxt, _⟩
    · exfalso; have h1 := hconst t ht; have h2 := hconst (t + 1) (by omega); omega
    · exact ⟨hin, hnxt⟩
  let u0 := v T'
  have hu0_in : c.inCyc u0 = true := (hcyc_step T' (Nat.le_refl T')).1
  have hv_iter : ∀ k, v (T' + k) = Rule30RankCert.iter c.cycNext k u0 := by
    intro k
    induction k with
    | zero => simp [Rule30RankCert.iter, u0]
    | succ k ih =>
      have h1 : T' + (k + 1) = (T' + k) + 1 := by omega
      rw [h1, (hcyc_step (T' + k) (by omega)).2, ih, Rule30RankCert.iter_succ_right]
  have hu0_mem : u0 ∈ allBwdCycleStates c cycles := by
    have h := (allRange_eq_true 0 c.N _).mp hcov u0 (Nat.zero_le _) (by simpa using hlt T' hTT')
    simp only [checkInCycAt, hu0_in, Bool.not_true, Bool.false_or, listContains_iff] at h
    exact h
  obtain ⟨cyc, hmem, φ, _, hφ⟩ := mem_allBwdCycleStates c cycles u0 hu0_mem
  have hcs := checkBwdCyclesList_mem c cycles hcyc cyc hmem
  have hf_agree : ∀ k, D (j + 1) (T' + k) =
      readout c.g (Rule30RankCert.iter c.cycNext (φ + k) cyc.s0)
        (c.cycNext (Rule30RankCert.iter c.cycNext (φ + k) cyc.s0)) := by
    intro k
    rw [hread (T' + k) (by omega), hv_iter k]
    have h1 : T' + k + 1 = T' + (k + 1) := by omega
    rw [h1, hv_iter (k + 1), Rule30RankCert.iter_succ_right, ← hφ, ← Rule30RankCert.iter_add c.cycNext φ k cyc.s0]
  refine ⟨cyc, hmem, ?_⟩
  cases cyc with
  | white s0 P =>
    simp only [checkOneBwdCycle, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
    rcases hcs with ⟨⟨hP, hret⟩, hall_w⟩
    let rd : Nat → Bool := fun k =>
      readout c.g (Rule30RankCert.iter c.cycNext k s0) (c.cycNext (Rule30RankCert.iter c.cycNext k s0))
    have hrd_per : ∀ i, rd (i + P) = rd i := by
      intro i; simp only [rd]; rw [Nat.add_comm i P, Rule30RankCert.iter_add, hret]
    have hwhite : EvWhite (D (j + 1)) := by
      refine ⟨T', fun t ht => ?_⟩
      have ht' : t = T' + (t - T') := by omega
      rw [ht', hf_agree (t - T')]
      change rd (φ + (t - T')) = false
      rw [← periodic_mod hrd_per (φ + (t - T'))]
      have hwb := (allFin_eq_true P _).mp hall_w ((φ + (t - T')) % P) (Nat.mod_lt _ hP)
      simpa [rd, readoutFast_eq] using hwb
    exact D_no_two_white j ⟨hj, hwhite⟩
  | nonPow2 s0 P =>
    simp only [checkOneBwdCycle, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
    rcases hcs with ⟨⟨⟨hP, hret⟩, hnp2⟩, hmin_b⟩
    let rd : Nat → Bool := fun k =>
      readout c.g (Rule30RankCert.iter c.cycNext k s0) (c.cycNext (Rule30RankCert.iter c.cycNext k s0))
    have hrd_per : ∀ i, rd (i + P) = rd i := by
      intro i; simp only [rd]; rw [Nat.add_comm i P, Rule30RankCert.iter_add, hret]
    have hmin_p : ∀ q, 0 < q → q < P → ∃ i, i < P ∧ rd i ≠ rd ((i + q) % P) := by
      intro q hq hqlt
      have hq_b := (allFin_eq_true P _).mp hmin_b q hqlt
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hq_b
      rcases hq_b with hq0 | hany
      · omega
      · obtain ⟨i, hi, hne⟩ := (anyFin_eq_true P _).mp hany
        simp only [bne_iff_ne, readoutFast_eq] at hne
        exact ⟨i, hi, hne⟩
    have hlp := leastEvPeriod_of_periodic_tail_shifted hP hrd_per hf_agree hmin_p
    exact not_evPeriodic_two_pow_of_nonPow2 hlp hnp2 (j + 1) (D_periodic (j + 1))
  | bwdKill s0 P w mu lam =>
    have hcs' := hcs
    simp only [checkOneBwdCycle, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
    rcases hcs with ⟨⟨⟨hP, hret⟩, hword⟩, _⟩
    exact ⟨tailIsShiftOfNat_of_cycle hP hret hword hf_agree, hcs'⟩
  | bwdUniqueHit s0 P w hit mu lam =>
    have hcs' := hcs
    simp only [checkOneBwdCycle, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
    rcases hcs with ⟨⟨⟨hP, hret⟩, hword⟩, _⟩
    exact ⟨tailIsShiftOfNat_of_cycle hP hret hword hf_agree, hcs'⟩

/-- **Lane-graph reduction theorem:** an eventually-white pair `(D j, D (j + c.g))` forces
    `D (j + 1)`'s tail to be a shift of one of the listed surviving words `survivingWords cycles`. -/
theorem lane_graph_forces_surviving_word {c : TreeCert} {r : Nat} {cycles : List BwdCycleSpec}
    (hg3 : 3 ≤ c.g) (hg : c.g = 2 * r + 1) (hN : c.N = 2 ^ r)
    (hodd : allRange 0 c.N (checkOddAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allBwdCycleStates c cycles)) = true)
    (hcyc : checkBwdCyclesList c cycles = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) :
    ∃ pw, pw ∈ survivingWords cycles ∧ TailIsShiftOfNat j pw.1 pw.2 := by
  obtain ⟨cyc, hmem, hland⟩ := walk_odd_bwd_lands_on_cycle hg3 hg hN hodd hcov hcyc j hj hjg
  have hmem_surv : ∀ (xs : List BwdCycleSpec) (cyc : BwdCycleSpec), cyc ∈ xs →
      match cyc with
      | .white _ _ => True
      | .nonPow2 _ _ => True
      | .bwdKill _ P w _ _ => (P, w) ∈ survivingWords xs
      | .bwdUniqueHit _ P w _ _ _ => (P, w) ∈ survivingWords xs := by
    intro xs
    induction xs with
    | nil => intro _ h; exact nomatch h
    | cons a rest ih =>
      intro cyc h
      cases h with
      | head =>
        cases a <;> simp [survivingWords]
      | tail _ hm =>
        have h1 := ih cyc hm
        cases a <;> cases cyc <;> simp [survivingWords] at h1 ⊢ <;> first | exact h1 | exact Or.inr h1
  have hm := hmem_surv cycles cyc hmem
  cases cyc with
  | white _ _ => exact False.elim hland
  | nonPow2 _ _ => exact False.elim hland
  | bwdKill _ P w _ _ => exact ⟨(P, w), hm, hland.1⟩
  | bwdUniqueHit _ P w _ _ _ => exact ⟨(P, w), hm, hland.1⟩

/-- Check that no cycle in `cycles` is a `.bwdUniqueHit` (every surviving cycle is killed). -/
def allSurvivingKilled : List BwdCycleSpec → Bool
  | [] => true
  | .bwdUniqueHit _ _ _ _ _ _ :: _ => false
  | _ :: rest => allSurvivingKilled rest

/-- Check that every `.bwdUniqueHit` cycle in `cycles` has `hit = target`. -/
def allUniqueHitsEq (target : Nat) : List BwdCycleSpec → Bool
  | [] => true
  | .bwdUniqueHit _ _ _ hit _ _ :: rest => (hit == target) && allUniqueHitsEq target rest
  | _ :: rest => allUniqueHitsEq target rest

/-- **Top-level odd-gap backward-walk kill theorem** (for `g = 13, 29, 41`). -/
theorem no_gap_of_oddBwdCert {c : TreeCert} {r : Nat} {cycles : List BwdCycleSpec}
    (hg3 : 3 ≤ c.g) (hg : c.g = 2 * r + 1) (hN : c.N = 2 ^ r)
    (hodd : allRange 0 c.N (checkOddAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allBwdCycleStates c cycles)) = true)
    (hcyc : checkBwdCyclesList c cycles = true)
    (hkill : allSurvivingKilled cycles = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) : False := by
  obtain ⟨cyc, hmem, hland⟩ := walk_odd_bwd_lands_on_cycle hg3 hg hN hodd hcov hcyc j hj hjg
  have hno_hit : ∀ xs cyc, allSurvivingKilled xs = true → cyc ∈ xs →
      match cyc with | .bwdUniqueHit _ _ _ _ _ _ => False | _ => True := by
    intro xs
    induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a rest ih =>
      intro cyc hk hm
      cases a <;> simp only [allSurvivingKilled] at hk
      · cases hm with | head => trivial | tail _ hm' => exact ih cyc hk hm'
      · cases hm with | head => trivial | tail _ hm' => exact ih cyc hk hm'
      · cases hm with | head => trivial | tail _ hm' => exact ih cyc hk hm'
      · exact False.elim (Bool.false_ne_true hk)
  have hnk := hno_hit cycles cyc hkill hmem
  cases cyc with
  | white _ _ => exact hland
  | nonPow2 _ _ => exact hland
  | bwdKill s0 P w mu lam =>
    rcases hland with ⟨htail, hcs⟩
    simp only [checkOneBwdCycle, Bool.and_eq_true] at hcs
    exact checkBwdKill_sound hcs.2 hj htail
  | bwdUniqueHit _ _ _ _ _ _ => exact hnk

/-- **Top-level odd-gap backward-walk unique-hit theorem** (for `g = 21 → j = 7`). -/
theorem gap_eq_of_oddBwdCert {c : TreeCert} {r target : Nat} {cycles : List BwdCycleSpec}
    (hg3 : 3 ≤ c.g) (hg : c.g = 2 * r + 1) (hN : c.N = 2 ^ r)
    (hodd : allRange 0 c.N (checkOddAt c) = true)
    (hcov : allRange 0 c.N (checkInCycAt c (allBwdCycleStates c cycles)) = true)
    (hcyc : checkBwdCyclesList c cycles = true)
    (htarg : allUniqueHitsEq target cycles = true)
    (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + c.g))) : j = target := by
  obtain ⟨cyc, hmem, hland⟩ := walk_odd_bwd_lands_on_cycle hg3 hg hN hodd hcov hcyc j hj hjg
  have hhit_eq : ∀ xs cyc, allUniqueHitsEq target xs = true → cyc ∈ xs →
      match cyc with | .bwdUniqueHit _ _ _ hit _ _ => hit = target | _ => True := by
    intro xs
    induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a rest ih =>
      intro cyc ht hm
      cases a <;> simp only [allUniqueHitsEq] at ht
      · cases hm with | head => trivial | tail _ hm' => exact ih cyc ht hm'
      · cases hm with | head => trivial | tail _ hm' => exact ih cyc ht hm'
      · cases hm with | head => trivial | tail _ hm' => exact ih cyc ht hm'
      · simp only [Bool.and_eq_true, beq_iff_eq] at ht
        cases hm with | head => exact ht.1 | tail _ hm' => exact ih cyc ht.2 hm'
  have hteq := hhit_eq cycles cyc htarg hmem
  cases cyc with
  | white _ _ => exact False.elim hland
  | nonPow2 _ _ => exact False.elim hland
  | bwdKill s0 P w mu lam =>
    rcases hland with ⟨htail, hcs⟩
    simp only [checkOneBwdCycle, Bool.and_eq_true] at hcs
    exact False.elim (checkBwdKill_sound hcs.2 hj htail)
  | bwdUniqueHit s0 P w hit mu lam =>
    rcases hland with ⟨htail, hcs⟩
    simp only [checkOneBwdCycle, Bool.and_eq_true] at hcs
    rw [← hteq]
    exact checkBwdUniqueHit_sound hcs.2 hj htail

/-! ## Standalone kernel-checked `g = 41` backward-walk kill & conditional theorem -/

/-- Kernel-checked backward-walk kill of the unique surviving `g = 41` cycle word
    (`P = 8`, `w = 0x6b = 0b01101011` i.e. `11010110` LSB-first, `mu = 0`, `lam = 1064`). -/
theorem gap41_bwd_kill : checkBwdKill 8 0x6b 0 1064 = true := by
  decide +kernel

/-- The surviving `g = 41` word `(P = 8, w = 0x6b)` is impossible after any eventually-white `D j`. -/
theorem gap41_surviving_word_impossible (j : Nat) (hj : EvWhite (D j))
    (htail : TailIsShiftOfNat j 8 0x6b) : False :=
  checkBwdKill_sound gap41_bwd_kill hj htail

/-- Conditional certificate interface for odd `g = 41` (`N = 2^20`). -/
def HasOddBwdCert (g : Nat) : Prop :=
  ∃ (c : TreeCert) (r : Nat) (cycles : List BwdCycleSpec),
    c.g = g ∧ 3 ≤ c.g ∧ c.g = 2 * r + 1 ∧ c.N = 2 ^ r ∧
    allRange 0 c.N (checkOddAt c) = true ∧
    allRange 0 c.N (checkInCycAt c (allBwdCycleStates c cycles)) = true ∧
    checkBwdCyclesList c cycles = true ∧
    allSurvivingKilled cycles = true

theorem no_gap_41_evWhite_cond (hcert : HasOddBwdCert 41)
    (j : Nat) (hj : EvWhite (D j)) (hj41 : EvWhite (D (j + 41))) : False := by
  rcases hcert with ⟨c, r, cycles, hcg, hg3, hg, hN, hodd, hcov, hcyc, hkill⟩
  rw [← hcg] at hj41
  exact no_gap_of_oddBwdCert hg3 hg hN hodd hcov hcyc hkill j hj hj41



end Rule30WhiteGapBridge
end Ruliology.CellularAutomata
