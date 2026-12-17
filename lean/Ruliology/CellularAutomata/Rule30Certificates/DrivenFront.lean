module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenWest

/-! An explicit settling clock, uniform in the eastern history. The diagonal
    at depth j repeats by tick 2^j. The bound leaves time for a full input
    period after the update has entered the physical west. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenWest.DrivenFront

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30FrontLaw (periodic_two reset_periodic white_double exists_least)
open Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips (History Match Law leftEnd rightEnd)

variable {x : History}
local notation "D" => diag x

/-- The one-bit front test of Rule30FrontLaw applies from any start at
    which the driven diagonal and its inputs are all in the western half. -/
theorem front_law (h : West x) {j s L u : Nat} (valid : j+2 ≤ s)
    (ha : ∀ t, s ≤ t → D j (t+L) = D j t)
    (hb : ∀ t, s ≤ t → D (j+1) (t+L) = D (j+1) t)
    (black : D (j+1) (s+u) = true)
    (white : ∀ w, w < u → D (j+1) (s+w) = false) :
    (D (j+2) (s+L) = D (j+2) s →
      ∀ n, D (j+2) (s+n+L) = D (j+2) (s+n)) ∧
    (D (j+2) (s+L) ≠ D (j+2) s →
      (∀ n, n ≤ u → D (j+2) (s+n+L) ≠ D (j+2) (s+n)) ∧
      (∀ n, u < n → D (j+2) (s+n+L) = D (j+2) (s+n))) := by
  let v := fun n => D (j+2) (s+n)
  let a := fun n => D j (s+n)
  let b := fun n => D (j+1) (s+n)
  have law (n : Nat) : v (n+1) = xor (a n) (b n || v n) := by
    simpa [v,a,b,Nat.add_assoc] using D_step h j (s+n) (by omega)
  have pa (n : Nat) (_ : 0 ≤ n) : a (n+L) = a n := by
    simpa [a,Nat.add_assoc] using ha (s+n) (by omega)
  have pb (n : Nat) (_ : 0 ≤ n) : b (n+L) = b n := by
    simpa [b,Nat.add_assoc] using hb (s+n) (by omega)
  have whites (n : Nat) (_ : 0 ≤ n) (lt : n < u) : b n = false := white n lt
  have yes := Rule30FrontLaw.front_match law pa pb (Nat.zero_le u) black whites
  have no := Rule30FrontLaw.front_mismatch law pa pb whites
  have later := reset_periodic law pa pb (Nat.zero_le u) black
  constructor
  · intro eq n
    simpa [v,Nat.add_assoc] using yes (by simpa [v] using eq) n (Nat.zero_le _)
  · intro ne
    constructor
    · intro n le
      simpa [v,Nat.add_assoc] using no (by simpa [v] using ne) n (Nat.zero_le _) le
    · intro n gt
      simpa [v,Nat.add_assoc] using later n gt

/-- A reset within the first input period settles the next diagonal. If
    there is no reset in that period, the middle input stays white and the
    diagonal already repeats after two periods. -/
private theorem ready {v a b : Nat → Bool} {L : Nat} (pos : 0 < L)
    (law : ∀ t, v (t+1) = xor (a t) (b t || v t))
    (ha : ∀ t, a (t+L) = a t) (hb : ∀ t, b (t+L) = b t) :
    ∀ t, L ≤ t → v (t+2*L) = v t := by
  by_cases hit : ∃ u, b u = true
  · obtain ⟨u,hu,first⟩ := exists_least hit
    have early : u < L := by
      apply Nat.lt_of_not_ge
      intro late
      have eq := hb (u-L)
      rw [Nat.sub_add_cancel late, hu] at eq
      exact first (u-L) (by omega) eq.symm
    have once := reset_periodic (s := 0) law (fun t _ => ha t) (fun t _ => hb t)
      (Nat.zero_le u) hu
    exact fun t ht => periodic_two once t (by omega)
  · have white (t : Nat) : b t = false := by
      cases e : b t
      · rfl
      · exact False.elim (hit ⟨t,e⟩)
    exact fun t _ => white_double (s := 0) law (fun n _ => ha n) (fun n _ => hb n)
      (fun n _ => white n) t (Nat.zero_le t)

/-- Uniform explicit onset for all diagonals of every driven west. -/
theorem periodic (h : West x) (j t : Nat) (old : 2^j ≤ t) :
    D j (t+2^j) = D j t := by
  have pair (k : Nat) :
      (∀ u, 2^k ≤ u → D k (u+2^k) = D k u) ∧
      (∀ u, 2^(k+1) ≤ u → D (k+1) (u+2^(k+1)) = D (k+1) u) := by
    induction k with
    | zero =>
      refine ⟨fun u _ => by rw [D_zero h,D_zero h], ?_⟩
      intro u hu
      obtain ⟨n,rfl⟩ : ∃ n, u = n+1 := ⟨u-1, by simp at hu; omega⟩
      rw [show n+1+2^(0+1) = (n+2)+1 by omega, D_one h, D_one h]
    | succ k ih =>
      obtain ⟨ha,hb⟩ := ih
      refine ⟨hb, ?_⟩
      let s := 2^(k+1)
      have valid : k+2 ≤ s := by
        exact @Nat.lt_two_pow_self (k+1)
      have ge : 2^k ≤ s := by dsimp [s]; rw [Nat.pow_succ]; omega
      have even (n : Nat) : D k (s+(n+s)) = D k (s+n) := by
        have e := periodic_two ha (s+n) (by omega)
        simpa only [s,Nat.pow_succ, Nat.mul_comm 2 (2^k), Nat.add_assoc] using e
      have one (n : Nat) : D (k+1) (s+(n+s)) = D (k+1) (s+n) := by
        simpa only [Nat.add_assoc] using hb (s+n) (by dsimp [s]; omega)
      have step (n : Nat) := D_step h k (s+n) (by omega)
      have ok := ready (v := fun n => D (k+2) (s+n))
        (a := fun n => D k (s+n)) (b := fun n => D (k+1) (s+n))
        (Nat.two_pow_pos (k+1)) (fun n => by simpa [Nat.add_assoc] using step n) even one
      intro u hu
      change 2^(k+1+1) ≤ u at hu
      rw [Nat.pow_succ] at hu ⊢
      have e := ok (u-s) (by dsimp [s]; omega)
      change D (k+2) (s+(u-s+2*s)) = D (k+2) (s+(u-s)) at e
      rw [show s+(u-s) = u by dsimp [s]; omega,
        show s+(u-s+2*s) = u+s*2 by dsimp [s]; omega] at e
      exact e
  exact (pair j).1 t old

/-- Pull any eventual constant back to the explicit onset. -/
theorem settled {j : Nat} (h : West x) {c : Bool}
    (constant : ∃ a, ∀ t, a ≤ t → D j t = c) (t : Nat) (old : 2^j ≤ t) :
    D j t = c := by
  obtain ⟨a,ha⟩ := constant
  have e := Rule30LeftReset.periodic_iter (periodic h j) a t old
  have far := Nat.le_mul_of_pos_right a (Nat.two_pow_pos j)
  rw [← e]
  exact ha _ (by omega)

private theorem period_back {v : Nat → Bool} {L Q a : Nat}
    (pos : 0 < L) (known : ∀ t, a ≤ t → v (t+L) = v t)
    (later : Rule30LeftReset.EvPer v Q) (t : Nat) (old : a ≤ t) :
    v (t+Q) = v t := by
  obtain ⟨b,hb⟩ := later
  have far := Nat.le_mul_of_pos_right b pos
  have shift := Rule30LeftReset.periodic_iter known b
  rw [← shift (t+Q) (by omega), show t+Q+b*L = t+b*L+Q by omega,
    hb _ (by omega), shift _ old]

/-- Any common eventual period Q is effective at depth j from 1+jQ on.
    The extra tick at the start already covers the clipped western input law. -/
theorem common_period (hw : West x) {Q m : Nat} (pos : 0 < Q)
    (allPer : ∀ d, d ≤ m → Rule30LeftReset.EvPer (D d) Q) :
    ∀ j, j ≤ m → ∀ t, 1+j*Q ≤ t → D j (t+Q) = D j t := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro jm
    match j with
    | 0 => intro t _; rw [D_zero hw,D_zero hw]
    | 1 =>
      intro t old
      obtain ⟨n,rfl⟩ : ∃ n, t = n+1 := ⟨t-1, by omega⟩
      rw [show n+1+Q = (n+Q)+1 by omega, D_one hw, D_one hw]
    | k+2 =>
      let s := 1+(k+1)*Q
      have stepBound : s+Q = 1+(k+2)*Q := by dsimp [s]; rw [Nat.succ_mul (k+1)]; omega
      have valid : k+2 ≤ s := by
        have := Nat.le_mul_of_pos_right (k+1) pos
        dsimp [s]; omega
      have prev : 1+k*Q ≤ s := by dsimp [s]; rw [Nat.succ_mul]; omega
      have step (n : Nat) := D_step hw k (s+n) (by omega)
      have dbl := ready (v := fun n => D (k+2) (s+n))
        (a := fun n => D k (s+n)) (b := fun n => D (k+1) (s+n)) pos
        (fun n => by simpa [Nat.add_assoc] using step n)
        (fun n => by simpa [Nat.add_assoc] using ih k (by omega) (by omega) (s+n) (by omega))
        (fun n => by simpa [Nat.add_assoc] using ih (k+1) (by omega) (by omega) (s+n) (by dsimp [s]; omega))
      apply period_back (L := 2*Q) (by omega) _ (allPer _ jm)
      intro t ht
      have z := dbl (t-s) (by omega)
      change D (k+2) (s+(t-s+2*Q)) = D (k+2) (s+(t-s)) at z
      rwa [show s+(t-s+2*Q) = t+2*Q by omega, show s+(t-s) = t by omega] at z

/-- The kit's numerical age for all ranked pairs up to N, valid for every east. -/
def threshold (N : Nat) : Nat := 1+(reach N+2)*2^(N+1)

theorem settled_by (hw : West x) (n N : Nat) (hn : n ≤ N) (t : Nat) (old : threshold N ≤ t) :
    D (wall hw n) t = false ∧ D (wall hw n+2) t = true := by
  let w := wall hw n
  let Q := 2^(N+1)
  have bound := walls_before hw n N hn
  have rank := exact_rank hw n
  have ncount : count x w = n+1 := rank.2
  obtain ⟨b,hb⟩ := black_after_white hw rank.1
  have periods (j : Nat) (hj : j ≤ w+2) : Rule30LeftReset.EvPer (D j) Q := by
    by_cases left : j ≤ w
    · have cnt := count_mono (x := x) left
      apply Rule30LeftUnbounded.EvPer.of_dvd (D_evper_pow_whiteCount hw j)
      apply Nat.pow_dvd_pow
      omega
    · by_cases next : j = w+1
      · subst j
        apply Rule30LeftUnbounded.EvPer.of_dvd (D_evper_pow_whiteCount_pair hw w).2
        apply Nat.pow_dvd_pow
        omega
      · have eq : j = w+2 := by omega
        subst j
        exact ⟨b,fun u hu => (hb (u+Q) (Nat.le_trans hu (Nat.le_add_right u Q))).trans (hb u hu).symm⟩
  have pos : 0 < Q := Nat.two_pow_pos _
  have nowAt (j : Nat) (hj : j ≤ w+2) (c : Bool)
      (late : ∃ a, ∀ u, a ≤ u → D j u = c) : D j t = c := by
    obtain ⟨a,ha⟩ := late
    have enough : j ≤ reach N+2 := by dsimp [w] at hj; omega
    have mulBound := Nat.mul_le_mul_right Q enough
    have since : 1+j*Q ≤ t := by change 1+(reach N+2)*Q ≤ t at old; omega
    have shifted := Rule30LeftReset.periodic_iter (common_period hw pos periods j hj) a t since
    have far := Nat.le_mul_of_pos_right a pos
    rw [← shifted]
    exact ha _ (by omega)
  exact ⟨nowAt w (by omega) false rank.1, nowAt (w+2) (by omega) true ⟨b,hb⟩⟩

/-- Explicit driven-west version of the kit's quantitative strip exclusion. -/
theorem no_cyclic_strip (hw : West x) (q P k A : Nat) (qp : 0 < q) (pp : 0 < P)
    (old : k + threshold (P+k) ≤ A) (y : History) (law : Law y)
    (sp : ∀ t i, y t (i+q) = y t i) (tm : ∀ t i, y (t+P) i = y t i) :
    ¬ Match (leftEnd q k) (reach (P+k)+3) (x A) (y A) := by
  let f := fun i => wall hw (P+i)
  have inside : reach (P+k)+3 ≤ threshold (P+k) := by
    have := Nat.le_mul_of_pos_right (reach (P+k)+2) (Nat.two_pow_pos (P+k+1))
    unfold threshold; omega
  have loc (i : Nat) (hi : i < k) : f i ≤ reach (P+k) :=
    walls_before hw (P+i) (P+k) (by omega)
  apply fun obs => excludes hw y law q P qp pp sp tm f k A (by omega)
    (fun i hi => by have := loc i hi; omega) ?_ ?_ ?_ ?_
  · intro i hi
    have := wall_lower hw (P+i)
    dsimp [f,leftEnd]; omega
  · intro i hi
    have e := separated hw (P+i)
    dsimp [f]; rw [←Nat.add_assoc]; omega
  · intro i hi t ht
    exact settled_by hw (P+i) (P+k) (by omega) t (by omega)
  · intro i lo hi
    apply obs i lo
    cases k with
    | zero => simp [rightEnd] at hi; omega
    | succ k =>
      have := loc k (by omega)
      dsimp [rightEnd] at hi; omega

end Ruliology.CellularAutomata.Rule30DrivenWest.DrivenFront
