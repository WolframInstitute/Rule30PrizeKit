module

public import Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips

/-! Driven-west versions of the Rule30PrizeKit reset, pair-profile and strip arguments.
Moving coordinate i corresponds to physical site i - t. All local updates used
in the driven history have output at or west of the physical origin. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenWest
open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips (History Match Law leftEnd rightEnd)
open Ruliology.CellularAutomata.Rule30LeftReset (EvPer EvWhite periodic_iter)
open Ruliology.CellularAutomata.Rule30LeftUnbounded (Trunc zero win B Bpow pairCode pairCode_inj pairCode_lt
  pigeonhole Bpow_zero win_trunc zero_trunc xor_cancel)

structure West (x : History) : Prop where
  step : ∀ (t : Nat) (i : Int), i ≤ (t : Int) + 1 →
    x (t + 1) i = rule (x t (i - 2)) (x t (i - 1)) (x t i)
  dark : ∀ t i, i < 0 → x t i = false
  edge : ∀ t, x t 0 = true

variable {x : History}
abbrev diag (x : History) (j t : Nat) := x t (j : Int)
local notation "D" => diag x

theorem D_zero (h : West x) (t : Nat) : D 0 t = true := h.edge t

theorem D_one (h : West x) (t : Nat) : D 1 (t + 1) = true := by
  have eq := h.step t 1 (by omega)
  simpa [diag, rule, h.dark t (-1) (by decide), h.edge] using eq

theorem D_step (h : West x) (j t : Nat) (ht : j + 2 ≤ t) :
    D (j+2) (t+1) = xor (D j t) (D (j+1) t || D (j+2) t) := by
  have e := h.step t (↑(j + 2 : Nat)) (by omega)
  simpa only [diag, rule, show ((j+2 : Nat) : Int)-2 = (j : Int) by omega,
    show ((j+2 : Nat) : Int)-1 = ((j+1 : Nat) : Int) by omega] using e

-- Shift the clock into the west before using the kit's unrestricted stream lemmas.
theorem next (h : West x) {j L : Nat} (ha : EvPer (D j) L) (hb : EvPer (D (j+1)) L) :
    EvPer (D (j+2)) L ∨ EvWhite (D (j+1)) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  let s := max (j+2) (max a b)
  have step (t : Nat) := D_step h j (s+t) (by dsimp [s]; omega)
  have res := Rule30LeftReset.period_or_white (s := 0) (L := L)
    (x := fun t => D (j+2) (s+t)) (a := fun t => D j (s+t)) (b := fun t => D (j+1) (s+t))
    (fun t => by simpa [Nat.add_assoc] using step t)
    (fun t _ => by simpa [Nat.add_assoc] using ha (s+t) (by dsimp [s]; omega))
    (fun t _ => by simpa [Nat.add_assoc] using hb (s+t) (by dsimp [s]; omega))
  rcases res with e | e
  · left
    refine ⟨s+L, fun t ht => ?_⟩
    simpa [← Nat.add_assoc, show s + (t-s) = t by omega] using e (t-s) (by omega)
  · right
    exact ⟨s, fun t ht => by simpa [show s + (t-s) = t by omega] using e (t-s) (by omega)⟩

theorem double (h : West x) {j L : Nat} (ha : EvPer (D j) L) (hb : EvWhite (D (j+1))) :
    EvPer (D (j+2)) (2*L) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  let s := max (j+2) (max a b)
  have step (t : Nat) := D_step h j (s+t) (by dsimp [s]; omega)
  have res := Rule30LeftReset.white_double (s := 0) (L := L)
    (x := fun t => D (j+2) (s+t)) (a := fun t => D j (s+t)) (b := fun t => D (j+1) (s+t))
    (fun t => by simpa [Nat.add_assoc] using step t)
    (fun t _ => by simpa [Nat.add_assoc] using ha (s+t) (by dsimp [s]; omega))
    (fun t _ => hb (s+t) (by dsimp [s]; omega))
  refine ⟨s, fun t ht => ?_⟩
  simpa [← Nat.add_assoc, show s + (t-s) = t by omega] using res (t-s) (by omega)

open Classical in
noncomputable def count (x : History) : Nat → Nat
  | 0 => 0
  | j+1 => count x j + (if EvWhite (diag x (j+1)) then 1 else 0)

local notation "whiteCount" => count x
theorem D_zero_evper (h : West x) (L : Nat) : EvPer (D 0) L :=
  ⟨0, fun t _ => by rw [D_zero h, D_zero h]⟩

theorem D_one_evper (h : West x) (L : Nat) : EvPer (D 1) L :=
  ⟨1, fun t ht => by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [show s + 1 + L = (s + L) + 1 by omega, D_one h, D_one h]⟩

theorem D_evper_pow_whiteCount_pair (h : West x) :
    ∀ j, EvPer (D j) (2 ^ whiteCount j) ∧ EvPer (D (j + 1)) (2 ^ whiteCount j) := by
  intro j
  induction j with
  | zero => exact ⟨D_zero_evper h _, D_one_evper h _⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases hw : EvWhite (D (j + 1))
    · have hc : whiteCount (j + 1) = whiteCount j + 1 := by
        simp only [count, hw, ↓reduceIte]
      rw [hc, Nat.pow_succ, Nat.mul_comm]
      exact ⟨h2.two, double h h1 hw⟩
    · have hc : whiteCount (j + 1) = whiteCount j := by
        simp only [count, hw, ↓reduceIte, Nat.add_zero]
      rw [hc]
      rcases next h h1 h2 with h | h
      · exact ⟨h2, h⟩
      · exact absurd h hw

theorem D_evper_pow_whiteCount (h : West x) (j : Nat) : EvPer (D j) (2 ^ whiteCount j) :=
  (D_evper_pow_whiteCount_pair h j).1


def signature (x : History) (Q S : Nat) : Nat → (Nat → Bool) × (Nat → Bool)
  | 0 => (zero, zero)
  | 1 => (zero, win (diag x 0) Q S)
  | i + 2 => (win (diag x i) Q S, win (diag x (i + 1)) Q S)

local notation "Sig" => signature x

theorem Sig_trunc (Q S : Nat) : ∀ i, Trunc Q (Sig Q S i).1 ∧ Trunc Q (Sig Q S i).2
  | 0 => ⟨zero_trunc Q, zero_trunc Q⟩
  | 1 => ⟨zero_trunc Q, win_trunc _ Q S⟩
  | _ + 2 => ⟨win_trunc _ Q S, win_trunc _ Q S⟩


theorem B_Sig_succ (hw : West x) {m Q S : Nat} (hQ : 0 < Q) (hS : m + 2 ≤ S)
    (hper : ∀ j, j ≤ m + 1 → ∀ t, S ≤ t → D j (t + Q) = D j t) :
    ∀ i, i ≤ m + 1 → B Q (Sig Q S (i + 1)) = Sig Q S i := by
  intro i hi
  match i with
  | 0 =>
    show B Q (zero, win (D 0) Q S) = (zero, zero)
    unfold B
    rw [Prod.mk.injEq]
    refine ⟨funext fun r => ?_, rfl⟩
    simp only [win, zero, D_zero hw]
    split
    · split <;> simp [*]
    · rfl
  | 1 =>
    show B Q (win (D 0) Q S, win (D 1) Q S) = (zero, win (D 0) Q S)
    unfold B
    rw [Prod.mk.injEq]
    refine ⟨funext fun r => ?_, rfl⟩
    simp only [win, zero, D_zero hw]
    split
    · rename_i hr
      have h1 : ∀ x, D 1 (S + x) = true := by
        intro x
        obtain ⟨s, hs⟩ : ∃ s, S + x = s + 1 := ⟨S + x - 1, by omega⟩
        rw [hs, D_one hw]
      have h1' : D 1 S = true := by have := h1 0; simpa using this
      split <;> simp [*]
    · rfl
  | i + 2 =>
    show B Q (win (D (i + 1)) Q S, win (D (i + 2)) Q S) = (win (D i) Q S, win (D (i + 1)) Q S)
    unfold B
    rw [Prod.mk.injEq]
    refine ⟨funext fun r => ?_, rfl⟩
    simp only [win]
    split
    · rename_i hr
      have hstep := D_step hw i (S + r) (by omega)
      rw [show S + r + 1 = S + (r + 1) by omega] at hstep
      try simp only [hr, ↓reduceIte]
      split
      · rename_i hr1
        try simp only [hr1, ↓reduceIte]
        rw [hstep, xor_cancel]
      · rename_i hr1
        try simp only [hQ, ↓reduceIte]
        have hwrap : D (i + 2) (S + 0) = D (i + 2) (S + (r + 1)) := by
          show D (i + 2) S = D (i + 2) (S + (r + 1))
          rw [show S + (r + 1) = S + Q by omega, hper (i + 2) (by omega) S (Nat.le_refl S)]
        first
          | rw [hwrap, hstep, xor_cancel]
          | (rw [Nat.add_zero] at hwrap; rw [hwrap, hstep, xor_cancel])
    · rfl

theorem Bpow_Sig (hw : West x) {m Q S : Nat} (hQ : 0 < Q) (hS : m + 2 ≤ S)
    (hper : ∀ j, j ≤ m + 1 → ∀ t, S ≤ t → D j (t + Q) = D j t) :
    ∀ k i, k ≤ i → i ≤ m + 2 → Bpow Q k (Sig Q S i) = Sig Q S (i - k) := by
  intro k
  induction k with
  | zero => intro i _ _; simp [Bpow]
  | succ k ih =>
    intro i hk hi
    simp only [Bpow]
    rw [ih i (by omega) hi, show i - k = (i - (k + 1)) + 1 by omega,
      B_Sig_succ hw hQ hS hper (i - (k + 1)) (by omega)]

theorem Sig_inj (hw : West x) {m Q S : Nat} (hQ : 0 < Q) (hS : m + 2 ≤ S)
    (hper : ∀ j, j ≤ m + 1 → ∀ t, S ≤ t → D j (t + Q) = D j t) :
    ∀ a b, a < b → b ≤ m + 2 → Sig Q S a ≠ Sig Q S b := by
  intro a b hab hb heq
  have h1 : Sig Q S 0 = Sig Q S (b - a) := by
    have e1 := Bpow_Sig hw hQ hS hper a a (Nat.le_refl _) (by omega)
    have e2 := Bpow_Sig hw hQ hS hper a b (by omega) hb
    rw [Nat.sub_self] at e1
    rw [← e1, heq, e2]
  have h2 : Sig Q S 1 = (zero, zero) := by
    have e3 := Bpow_Sig hw hQ hS hper (b - a - 1) (b - a) (by omega) (by omega)
    rw [show b - a - (b - a - 1) = 1 by omega] at e3
    rw [← e3, ← h1]
    exact Bpow_zero Q _
  have := congrArg (fun p => p.2 0) h2
  simp [signature, win, zero, hQ, D_zero hw] at this


theorem left_profile_bound (hw : West x) {m Q S : Nat} (hQ : 0 < Q) (hS : m + 2 ≤ S)
    (hper : ∀ j, j ≤ m + 1 → ∀ t, S ≤ t → D j (t + Q) = D j t) : m + 3 ≤ 2 ^ (2 * Q) := by
  apply pigeonhole (2 ^ (2 * Q)) (m + 3) (fun i => pairCode Q (Sig Q S i))
  · intro i _; exact pairCode_lt Q _
  · intro i j hi hj hij
    have hij' : Sig Q S i = Sig Q S j :=
      pairCode_inj (Sig_trunc Q S i).1 (Sig_trunc Q S i).2 (Sig_trunc Q S j).1 (Sig_trunc Q S j).2
        hij
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hij' (Sig_inj hw hQ hS hper i j h (by omega))
    · exact h
    · exact absurd hij'.symm (Sig_inj hw hQ hS hper j i h (by omega))

theorem common_threshold {Q : Nat} : ∀ m, (∀ j, j ≤ m → EvPer (D j) Q) →
    ∃ S, 1 ≤ S ∧ ∀ j, j ≤ m → ∀ t, S ≤ t → D j (t + Q) = D j t := by
  intro m
  induction m with
  | zero =>
    intro h
    obtain ⟨T, hT⟩ := h 0 (Nat.le_refl _)
    refine ⟨T + 1, by omega, fun j hj t ht => ?_⟩
    have : j = 0 := by omega
    subst this
    exact hT t (by omega)
  | succ m ih =>
    intro h
    obtain ⟨S, hS1, hS⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨T, hT⟩ := h (m + 1) (Nat.le_refl _)
    refine ⟨max S T, by omega, fun j hj t ht => ?_⟩
    rcases Nat.lt_or_ge j (m + 1) with hlt | hge
    · exact hS j (by omega) t (by omega)
    · have : j = m + 1 := by omega
      subst this
      exact hT t (by omega)


theorem D_common_period_bound (hw : West x) {m Q : Nat} (hQ : 0 < Q)
    (h : ∀ j, j ≤ m + 1 → EvPer (D j) Q) : m + 3 ≤ 2 ^ (2 * Q) := by
  obtain ⟨S, hS, hper⟩ := common_threshold (m + 1) h
  exact left_profile_bound hw hQ (S := S+m+2) (by omega) (fun j hj t ht => hper j hj t (by omega))

theorem D_period_unbounded (hw : West x) (Q : Nat) (hQ : 0 < Q) :
    ∃ j, j ≤ 2 ^ (2 * Q) ∧ ¬ EvPer (D j) Q := by
  by_cases h : ∃ j, j ≤ 2 ^ (2 * Q) ∧ ¬ EvPer (D j) Q
  · exact h
  · exfalso
    have hall : ∀ j, j ≤ 2 ^ (2 * Q) → EvPer (D j) Q := fun j hj =>
      Classical.byContradiction fun hj' => h ⟨j, hj, hj'⟩
    have hpos : 0 < 2 ^ (2 * Q) := Nat.two_pow_pos _
    have := D_common_period_bound hw hQ (m := 2 ^ (2 * Q) - 1) (fun j hj => hall j (by omega))
    omega




-- At a settled white diagonal, the two input streams agree on their common tail.
theorem equal_before_white (h : West x) {j T : Nat} (w : ∀ t, T ≤ t → D (j+2) t = false)
    (t : Nat) (ht : T ≤ t) (hj : j+2 ≤ t) : D j t = D (j+1) t := by
  have e := D_step h j t hj
  rw [w t ht, w (t+1) (by omega)] at e
  revert e
  cases D j t <;> cases D (j+1) t <;> decide

theorem no_two_white (h : West x) : ∀ j, ¬(EvWhite (D j) ∧ EvWhite (D (j+1))) := by
  intro j
  induction j with
  | zero =>
    rintro ⟨⟨T, ht⟩, _⟩
    have e := ht T (by omega)
    rw [D_zero h] at e
    contradiction
  | succ j ih =>
    rintro ⟨w, ⟨T, hT⟩⟩
    apply ih
    refine ⟨?_, w⟩
    obtain ⟨U,hU⟩ := w
    exact ⟨max (j+2) (max T U), fun t ht => (equal_before_white h hT t (by omega) (by omega)).trans
      (hU t (by omega))⟩

theorem black_after_white (h : West x) {j : Nat} (w : EvWhite (D j)) :
    ∃ T, ∀ t, T ≤ t → D (j+2) t = true := by
  obtain ⟨U, hU⟩ := w
  let V := max U (j+2)
  have hit : ∃ t, V ≤ t ∧ D (j+1) t = true := by
    apply Classical.byContradiction
    intro no
    apply no_two_white h j
    refine ⟨⟨U,hU⟩, V, fun t ht => ?_⟩
    cases eq : D (j+1) t
    · rfl
    · exact False.elim (no ⟨t,ht,eq⟩)
  obtain ⟨t,ht,black⟩ := hit
  have step (a : Nat) (ha : V ≤ a) : D (j+2) (a+1) = (D (j+1) a || D (j+2) a) := by
    rw [D_step h j a (by dsimp [V] at *; omega), hU a (by dsimp [V] at *; omega), Bool.false_xor]
  refine ⟨t+1, fun a ha => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, a = t+1+n := ⟨a-(t+1),by omega⟩
  induction n with
  | zero => rw [Nat.add_zero, step t ht, black]; rfl
  | succ n ih =>
    rw [show t+1+(n+1) = (t+1+n)+1 by omega, step _ (by omega), ih (by omega), Bool.or_true]

theorem count_unbounded (h : West x) (N : Nat) :
    ∃ j, j ≤ 2 ^ (2 * 2 ^ N) ∧ N < whiteCount j := by
  obtain ⟨j, bound, hj⟩ := D_period_unbounded h (2 ^ N) (Nat.two_pow_pos _)
  refine ⟨j, bound, Classical.byContradiction fun hc => hj ?_⟩
  exact Rule30LeftUnbounded.EvPer.of_dvd (D_evper_pow_whiteCount h j) (Nat.pow_dvd_pow 2 (by omega))

theorem count_le : ∀ j, whiteCount j ≤ j
  | 0 => by simp [count]
  | j+1 => by
    have := count_le j
    simp only [count]
    split <;> omega

-- A white diagonal of explicitly bounded depth past any prescribed depth.
theorem white_past (h : West x) (m : Nat) :
    ∃ j, m < j ∧ j ≤ 2 ^ (2 * 2 ^ m) ∧ EvWhite (D j) := by
  obtain ⟨z,bound,big⟩ := count_unbounded h m
  have ex : ∃ i, m < whiteCount i := ⟨z,big⟩
  obtain ⟨i,hi,least⟩ := Rule30FrontLaw.exists_least ex
  have hle : i ≤ z := by
    apply Classical.byContradiction
    intro e
    exact least z (by omega) big
  refine ⟨i, by have := count_le (x:=x) i; omega, by omega, ?_⟩
  cases i with
  | zero => simp [count] at hi
  | succ i =>
    have prev := least i (by omega)
    apply Classical.byContradiction
    intro nw
    simp [count, nw] at hi
    contradiction


open Ruliology.CellularAutomata.Rule30WhiteSpacing (EvBlack not_white_black)

theorem white_index_ge_two (h : West x) {j : Nat} (w : EvWhite (D j)) : 2 ≤ j := by
  obtain ⟨T,hT⟩ := w
  match j with
  | 0 => have := hT T (by omega); rw [D_zero h] at this; contradiction
  | 1 => have := hT (T+1) (by omega); rw [D_one h] at this; contradiction
  | j+2 => omega

theorem white_before_black (h : West x) {j : Nat} (hb : EvBlack (D (j+2))) : EvWhite (D j) := by
  obtain ⟨T, hT⟩ := hb
  refine ⟨max T (j+2), fun t ht => ?_⟩
  have hs := D_step h j t (by omega)
  rw [hT t (by omega), hT (t+1) (by omega)] at hs
  cases eq : D j t <;> simp [eq] at hs ⊢

theorem no_black_pair (hwst : West x) (j : Nat) : ¬ (EvBlack (D (j + 2)) ∧ EvBlack (D (j + 3))) := by
  rintro ⟨h1, h2⟩
  exact no_two_white hwst j ⟨white_before_black hwst h1, white_before_black hwst (j := j + 1) h2⟩

theorem no_white_gap_two (hwst : West x) (j : Nat) : ¬ (EvWhite (D j) ∧ EvWhite (D (j + 2))) := by
  rintro ⟨h1, h2⟩
  exact not_white_black h2 (black_after_white hwst h1)

theorem no_white_gap_three (hwst : West x) (j : Nat) : ¬ (EvWhite (D j) ∧ EvWhite (D (j + 3))) := by
  rintro ⟨hw, ⟨T, hT⟩⟩
  have hj := white_index_ge_two hwst hw
  obtain ⟨S, hS⟩ := black_after_white hwst hw
  have hb : EvBlack (D (j + 1)) := by
    refine ⟨max (j+4) (max T S), fun t ht => ?_⟩
    rw [equal_before_white hwst (j := j+1) hT t (by omega) (by omega)]
    exact hS t (by omega)
  have hn := no_black_pair hwst (j - 1)
  have he1 : j - 1 + 2 = j + 1 := by omega
  have he2 : j - 1 + 3 = j + 2 := by omega
  rw [he1, he2] at hn
  exact hn ⟨hb, ⟨S, hS⟩⟩

theorem no_white_gap_four (hwst : West x) (j : Nat) : ¬ (EvWhite (D j) ∧ EvWhite (D (j + 4))) := by
  rintro ⟨hw, ⟨T, hT⟩⟩
  obtain ⟨S, hS⟩ := black_after_white hwst hw
  have hb : EvBlack (D (j + 3)) := by
    refine ⟨max (j+4) (max T S), fun t ht => ?_⟩
    rw [← equal_before_white hwst (j := j+2) hT t (by omega) (by omega)]
    exact hS t (by omega)
  exact no_black_pair hwst j ⟨⟨S, hS⟩, hb⟩

theorem white_spacing (hwst : West x) {i j : Nat} (hi : EvWhite (D i)) (hj : EvWhite (D j)) (hij : i < j) :
    i + 5 ≤ j := by
  by_cases h : i + 5 ≤ j
  · exact h
  exfalso
  have hcases : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact no_two_white hwst i ⟨hi, hj⟩
  · exact no_white_gap_two hwst i ⟨hi, hj⟩
  · exact no_white_gap_three hwst i ⟨hi, hj⟩
  · exact no_white_gap_four hwst i ⟨hi, hj⟩



theorem count_mono {i j : Nat} (hij : i ≤ j) : whiteCount i ≤ whiteCount j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · exact eq ▸ Nat.le_refl _
    · have := ih (by omega)
      simp only [count]
      split <;> omega

def reach (n : Nat) : Nat := 2 ^ (2 * 2 ^ n)

theorem exists_rank (h : West x) (n : Nat) :
    ∃ j, n+1 ≤ whiteCount j ∧ ∀ i < j, ¬n+1 ≤ whiteCount i := by
  obtain ⟨j,_,hj⟩ := count_unbounded h n
  exact Rule30FrontLaw.exists_least ⟨j,hj⟩

/-- The n-th eventually white diagonal, counted from zero. -/
noncomputable def wall (h : West x) (n : Nat) := Classical.choose (exists_rank h n)

private theorem first (h : West x) (n : Nat) :
    n+1 ≤ whiteCount (wall h n) ∧ ∀ i < wall h n, ¬n+1 ≤ whiteCount i :=
  Classical.choose_spec (exists_rank h n)

theorem exact_rank (hw : West x) (n : Nat) : EvWhite (D (wall hw n)) ∧ whiteCount (wall hw n) = n + 1 := by
  have h := first hw n
  generalize e : wall hw n = j at *
  cases j with
  | zero => simp [count] at h
  | succ j =>
    have prev := h.2 j (by omega)
    by_cases white : EvWhite (D (j + 1))
    · have hi := h.1
      rw [count, ite_eq_left white] at hi
      exact ⟨white, by rw [count, ite_eq_left white]; omega⟩
    · have hi := h.1
      rw [count, ite_eq_right white] at hi
      omega

/-- Consecutive eventually white left diagonals are separated by at least five indices. -/
theorem separated (hw : West x) (n : Nat) : wall hw n + 5 ≤ wall hw (n + 1) := by
  have a := exact_rank hw n
  have b := exact_rank (hw : West x) (n + 1)
  apply white_spacing hw a.1 b.1
  apply Classical.byContradiction
  intro h
  have order := count_mono (x:=x) (by omega : wall hw (n + 1) ≤ wall hw n)
  omega



theorem walls_before (h : West x) (n N : Nat) (hn : n ≤ N) : wall h n ≤ reach N := by
  obtain ⟨j,bound,big⟩ := count_unbounded h N
  apply Classical.byContradiction
  intro outside
  have hd : j ≤ reach N := bound
  exact (first h n).2 j (by omega) (by omega)

theorem wall_white (h : West x) (n : Nat) : EvWhite (D (wall h n)) := (exact_rank h n).1
theorem wall_lower (h : West x) : ∀ n, 5*n ≤ wall h n
  | 0 => by omega
  | n+1 => by have := wall_lower h n; have := separated h n; omega

theorem settled_by (h : West x) : ∀ N, ∃ T, ∀ n, n ≤ N → ∀ t, T ≤ t →
    D (wall h n) t = false ∧ D (wall h n+2) t = true := by
  intro N
  induction N with
  | zero =>
    obtain ⟨a,ha⟩ := wall_white h 0
    obtain ⟨b,hb⟩ := black_after_white h (wall_white h 0)
    refine ⟨max a b, fun n hn t ht => ?_⟩
    obtain rfl : n = 0 := by omega
    exact ⟨ha t (by omega), hb t (by omega)⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := wall_white h (n+1)
    obtain ⟨c,hc⟩ := black_after_white h (wall_white h (n+1))
    refine ⟨max a (max b c), fun i hi t ht => ?_⟩
    rcases Nat.lt_or_ge i (n+1) with lt | ge
    · exact ha i (by omega) t (by omega)
    · obtain rfl : i = n+1 := by omega
      exact ⟨hb t (by omega),hc t (by omega)⟩

theorem copy_forward (x y : History) (vx : West x) (vy : Law y) (A n : Nat) (l r : Int)
    (west : r ≤ (A : Int)) (initial : Match l r (x A) (y A)) : Match (l + 2 * n) r (x (A + n)) (y (A + n)) := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    intro i lo hi
    rw [Nat.add_succ, vx.step _ _ (by omega), vy, ih (i - 2) (by omega) (by omega), ih (i - 1) (by omega) (by omega),
      ih i (by omega) hi]

/-- One aligned white/black pair restores ancestor agreement two sites farther west. -/
theorem restore (x y : History) (vx : West x) (vy : Law y) (a : Nat) (l r J : Int)
    (west : r ≤ (a : Int)+1) (obs : Match l r (x (a + 1)) (y (a + 1))) (room : l ≤ J ∧ J + 3 ≤ r)
    (white : x a J = y a J) (bx : x a (J + 2) = true) (byy : y a (J + 2) = true) :
    Match (l - 2) J (x a) (y a) := by
  have recover (i : Int) (lo : l ≤ i + 2) (hi : i + 2 ≤ r)
      (b : x a (i + 1) = y a (i + 1)) (c : x a (i + 2) = y a (i + 2)) : x a i = y a i := by
    have step := obs (i + 2) lo hi
    rw [vx.step a _ (by omega), vy a _] at step
    simp only [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega, rule, b, c] at step
    exact Bool.xor_left_inj.mp step
  have neighbor : x a (J + 1) = y a (J + 1) := by
    have step := obs (J + 3) (by omega) room.2
    rw [vx.step a _ (by omega), vy a _] at step
    simpa only [show J + 3 - 2 = J + 1 by omega, show J + 3 - 1 = J + 2 by omega, rule, bx, byy,
      Bool.true_or, Bool.xor_true, Bool.not_inj_iff] using step
  have readBack (n : Nat) (hz : l - 2 ≤ J - n) :
      x a (J - n) = y a (J - n) ∧ x a (J - n + 1) = y a (J - n + 1) := by
    induction n with
    | zero => simpa using And.intro white neighbor
    | succ n ih =>
      have ⟨b, c⟩ := ih (by omega)
      have e1 : J - (n + 1 : Nat) + 1 = J - n := by omega
      have e2 : J - (n + 1 : Nat) + 2 = J - n + 1 := by omega
      exact ⟨recover _ (by omega) (by omega) (by rwa [e1]) (by rwa [e2]), by rwa [e1]⟩
  intro i low high
  have atI : J - ((J - i).toNat : Int) = i := by omega
  simpa only [atI] using (readBack (J - i).toNat (by omega)).1


theorem excludes (hw : West x) (y : History) (law : Law y) (q P : Nat) (space : 0 < q) (time : 0 < P)
    (sp : ∀ a i, y a (i + q) = y a i) (tm : ∀ a i, y (a + P) i = y a i) (f : Nat → Nat)
    (k A : Nat) (old : k ≤ A)
    (inside : ∀ i < k, f i + 3 ≤ A-k)
    (place : ∀ i < k, leftEnd q (i + 1) + 2 * (P - 1 : Nat) ≤ (f i : Int))
    (separated : ∀ i, i + 1 < k → f i + 3 ≤ f (i + 1))
    (stable : ∀ i < k, ∀ t ≥ A - k, D (f i) t = false ∧ D (f i + 2) t = true) :
    ¬Match (leftEnd q k) (rightEnd f k) (x A) (y A) := by
  induction k generalizing A with
  | zero =>
    intro obs
    have at0 := obs 0 (by simp [leftEnd]) (by simp [rightEnd])
    have before := obs (-(q : Int)) (by simp [leftEnd]) (by simp [rightEnd])
    have dark := hw.dark A (-(q : Int)) (by omega)
    have lit := hw.edge A
    have opposite := sp A (-(q : Int))
    rw [show -(q : Int) + q = 0 by omega, ← at0, ← before, dark, lit] at opposite
    contradiction
  | succ k ih =>
    intro obs
    let J := f k
    let a := A - 1
    have age : a + 1 = A := by dsimp [a]; omega
    have lower := place k (by omega)
    change Match (leftEnd q (k + 1)) (↑(f k + 3)) (x A) (y A) at obs
    have room := inside k (by omega)
    have copied := copy_forward x y hw law A (P - 1) _ _ (by omega) obs
    have real (t : Nat) (ht : A - (k + 1) ≤ t) :
        x t (J : Int) = false ∧ x t ((J : Int) + 2) = true := by
      simpa [J, diag] using stable k (by omega) t ht
    have prior := real a (by dsimp [a]; omega)
    have future := real (A + (P - 1)) (by omega)
    have earlier (i : Int) : y (A + (P - 1)) i = y a i := by
      rw [show A + (P - 1) = a + P by omega, tm]
    have atWhite := copied (J : Int) (by dsimp [J]; omega) (by dsimp [J]; omega)
    have atBlack := copied ((J : Int) + 2) (by dsimp [J]; omega) (by dsimp [J]; omega)
    rw [earlier, future.1] at atWhite
    rw [earlier, future.2] at atBlack
    have restored := restore x y hw law a (leftEnd q (k + 1)) (↑(f k + 3)) J
      (by dsimp [a]; omega) (by simpa only [age] using obs) (by dsimp [J]; omega)
      (prior.1.trans atWhite) prior.2 atBlack.symm
    apply ih a (by omega) (fun i hi => by have := inside i (by omega); dsimp [a]; omega) (fun i hi => place i (by omega)) (fun i hi => separated i (by omega))
      (fun i hi t ht => stable i (by omega) t (by dsimp [a] at ht; omega))
    intro i low high
    apply restored i (by unfold leftEnd at *; omega)
    cases k with
    | zero => dsimp [rightEnd] at high; dsimp [J]; omega
    | succ k =>
      have rel := separated k (by omega)
      dsimp [rightEnd] at high; dsimp [J]; omega


theorem no_cyclic_strip (hw : West x) (q P k : Nat) (qp : 0 < q) (pp : 0 < P) :
    ∃ R age : Nat, ∀ A, age ≤ A → ∀ y : History, Law y →
    (∀ t i, y t (i + q) = y t i) → (∀ t i, y (t + P) i = y t i) →
    ¬ Match (leftEnd q k) (R : Int) (x A) (y A) := by
  let f := fun i => wall hw (P+i)
  obtain ⟨T,hT⟩ := settled_by hw (P+k)
  have mono : ∀ i j, i ≤ j → wall hw i ≤ wall hw j := by
    intro i j hij
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact Nat.le_refl _
    | succ j ih =>
      by_cases eq : i=j+1
      · exact eq ▸ Nat.le_refl _
      · have := ih (by omega)
        have := separated hw j
        omega
  refine ⟨rightEnd f k, k + T + wall hw (P+k) + 3, ?_⟩
  intro A old y law sp tm
  apply excludes hw y law q P qp pp sp tm f k A (by omega)
  · intro i hi
    have := mono (P+i) (P+k) (by omega)
    dsimp [f]; omega
  · intro i hi
    have := wall_lower hw (P+i)
    dsimp [leftEnd,f]; omega
  · intro i hi
    have := separated hw (P+i)
    dsimp [f]; rw [←Nat.add_assoc]; omega
  · intro i hi t ht
    exact hT (P+i) (by omega) t (by omega)

end Ruliology.CellularAutomata.Rule30DrivenWest
