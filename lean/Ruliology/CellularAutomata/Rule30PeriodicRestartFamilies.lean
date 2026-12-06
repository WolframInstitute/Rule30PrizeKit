module

public import Ruliology.CellularAutomata.Rule30MarkedGapsBarriers

/-!
# Parametric white-restart failure families (`0^q 1`, isolated blacks, `0^q 11`) and `P ≤ 16`

Proves exact `Rule30MarkedGaps.FirstFailure` ticks for every rotation `r` of `0^q 1` (`q - r % (q + 1)`
for `q > 0` and `1` for `q = 0`, `single_rotations`) and proves that every rotation of any nonzero
periodic word with isolated black ticks fails strictly before `P` (`isolated_rotations`). For double
pulses `0^q 11`, characterizes all-rotation failure via the return map `Y_{n+1} = F_0^q (F_1^2 Y_n)`
(`burst_failure_iff_escape`, `double_rotations`). A prefix-pruned kernel certificate over all
`131,054` nonzero phased words for `1 ≤ P ≤ 16` proves failure within `< 47` ticks
(`periodic_driver_fails_16`), excluding every eventual center period `1 ≤ P ≤ 16` at every transient
under late white gaps (`no_period_le_16_of_gaps`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodicRestartFamilies

open Rule30Jen Rule30MarkedGaps Rule30MarkedGapsBarriers
open Rule30PeriodTwoLadder (L orb orb_succ testBit_L)

theorem fail_bits (c : Nat → Bool) (t : Nat) :
    Failed c t ↔ c t = true ∧ (orb c 0 t).testBit 0 = c (t + 1) := by
  rw [← failB_iff, failB, Bool.and_eq_true, beq_iff_eq]

theorem advance (c d : Nat → Bool) (x t : Nat) : ∀ n,
    (∀ i, i < n → c (t + i) = d i) → orb c x (t + n) = orb d (orb c x t) n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.add_succ, orb_succ, orb_succ, advance c d x t n (fun i hi => h i (by omega)),
      h n (by omega)]

theorem white_start {c : Nat → Bool} {a : Nat} (h : ∀ i, i < a → c i = false) :
    orb c 0 a = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [orb_succ, h a (by omega), ih (fun i hi => h i (by omega))]; rfl

theorem white_shift {c d : Nat → Bool} {a : Nat} (h : ∀ i, i < a → c i = false)
    (shift : ∀ i, c (a + i) = d i) (t : Nat) :
    FirstFailure c (a + t) ↔ FirstFailure d t := by
  have eq (i : Nat) : Failed c (a + i) ↔ Failed d i := by
    rw [fail_bits, fail_bits, advance c d 0 a i (fun j _ => shift j), white_start h,
      shift, Nat.add_assoc, shift]
  constructor
  · rintro ⟨bad, pre⟩
    exact ⟨(eq _).1 bad, fun k hk f => pre (a + k) (by omega) ((eq _).2 f)⟩
  · rintro ⟨bad, pre⟩
    refine ⟨(eq _).2 bad, fun k hk f => ?_⟩
    by_cases hka : k < a
    · exact Bool.noConfusion ((h k hka).symm.trans f.1)
    · have e : a + (k - a) = k := by omega
      exact pre (k-a) (by omega) ((eq (k-a)).1 (by rwa [e]))

theorem zero_then_ten {c : Nat → Bool} {a : Nat} (w : ∀ i, i < a → c i = false)
    (on : c a = true) (off : c (a+1) = false) : FirstFailure c a := by
  refine ⟨(fail_bits _ _).2 ⟨on, ?_⟩, fun k hk f => Bool.noConfusion ((w k hk).symm.trans f.1)⟩
  rw [white_start w, off]; rfl

theorem zero_then_three {c : Nat → Bool} {a : Nat} (w : ∀ i, i < a → c i = false)
    (on : c a = true) (next : c (a+1) = true) (last : c (a+2) = true) :
    FirstFailure c (a+1) := by
  refine ⟨(fail_bits _ _).2 ⟨next, ?_⟩, fun k hk f => ?_⟩
  · rw [orb_succ, white_start w, on, last]; decide
  · by_cases ha : k < a
    · exact Bool.noConfusion ((w k ha).symm.trans f.1)
    · have e : k = a := by omega
      subst k
      have b := ((fail_bits _ _).1 f).2
      rw [white_start w, next] at b
      contradiction

def single (q r t : Nat) : Bool := decide ((r % (q+1) + t) % (q+1) = q)

theorem single_rotations (q r : Nat) :
    FirstFailure (single q r) (if q = 0 then 1 else q - r % (q+1)) := by
  by_cases hq : q = 0
  · subst q
    exact zero_then_three (a := 0) (by omega) (by simp [single, Nat.mod_one]) (by simp [single, Nat.mod_one]) (by simp [single, Nat.mod_one])
  rw [ite_eq_right hq]
  let j := r % (q+1)
  have hj : j < q+1 := Nat.mod_lt _ (by omega)
  apply zero_then_ten
  · intro i hi
    change decide ((j+i) % (q+1) = q) = false
    rw [Nat.mod_eq_of_lt (by change i < q-j at hi; omega)]
    exact decide_eq_false (by change i < q-j at hi; omega)
  · change decide ((j+(q-j)) % (q+1) = q) = true
    simp [show j+(q-j) = q by omega, Nat.mod_eq_of_lt (show q<q+1 by omega)]
  · change decide ((j+(q-j+1)) % (q+1) = q) = false
    simp [show j+(q-j+1) = q+1 by omega, Ne.symm hq]

def burst (q t : Nat) : Bool := decide (t % (q+2) < 2)
def double (q r t : Nat) : Bool := burst q (r % (q+2) + t + 2)
def returnRow (q x : Nat) : Nat := orb (fun _ => false) (L true (L true x)) q
def sample (q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => returnRow q (sample q n)

theorem burst_period (q n j : Nat) :
    burst q (n*(q+2)+j) = burst q j := by
  simp [burst, Nat.mul_comm n (q+2), Nat.mul_add_mod_self_left]

theorem packed_sample (q n : Nat) : orb (burst q) 0 (n*(q+2)) = sample q n := by
  induction n with
  | zero => simp [orb, sample]
  | succ n ih =>
    let a := n*(q+2)
    have b0 : burst q a = true := by simp [a, burst]
    have b1 : burst q (a+1) = true := by
      rw [burst_period]; simp [burst, Nat.mod_eq_of_lt (show 1<q+2 by omega)]
    have z (i : Nat) (hi : i < q) : burst q (a+2+i) = false := by
      change burst q (n*(q+2)+2+i) = false
      rw [Nat.add_assoc, burst_period]
      simp [burst, Nat.mod_eq_of_lt (show 2+i<q+2 by omega)]
    rw [show (n+1)*(q+2) = a+2+q by dsimp [a]; rw [Nat.succ_mul]; omega,
      advance (burst q) (fun _ => false) 0 (a+2) q z, orb_succ, orb_succ, b0, b1]
    change orb (fun _ => false) (L true (L true (orb (burst q) 0 (n*(q+2))))) q = _
    rw [ih]; rfl

theorem burst_failure_phase {q : Nat} (hq : 0 < q) (n j : Nat) (hj : j < q+2) :
    Failed (burst q) (n*(q+2)+j) ↔
      (j = 0 ∧ (sample q n).testBit 0 = true) ∨
      (j = 1 ∧ (sample q n).testBit 1 = true) := by
  rw [fail_bits, burst_period, Nat.add_assoc, burst_period]
  rcases j with _ | j
  · simp [burst, packed_sample, Nat.mod_eq_of_lt (show 1 < q+2 by omega)]
  rcases j with _ | j
  · rw [orb_succ, packed_sample, testBit_L]
    simp [burst, Rule30PeriodTwoLadder.rn,
      Nat.mod_eq_of_lt (show 2 < q+2 by omega), Nat.mod_eq_of_lt (show 1 < q+2 by omega)]
  · simp [burst, Nat.mod_eq_of_lt hj, show ¬ j+1+1 < 2 by omega]

def exits (q n : Nat) : Bool := (sample q n).testBit 0 || (sample q n).testBit 1

theorem burst_first {q n : Nat} (hq : 0 < q) (now : exits q n = true)
    (before : ∀ k, k < n → exits q k = false) :
    FirstFailure (burst q) (n*(q+2) + (if (sample q n).testBit 0 then 0 else 1)) := by
  let p := q+2
  let j := if (sample q n).testBit 0 then 0 else 1
  have jle : j ≤ 1 := by dsimp [j]; split <;> decide
  have h0 : 0 < p := by dsimp [p]; omega
  refine ⟨(burst_failure_phase hq n j (by omega)).2 ?_, fun k hk bad => ?_⟩
  · cases b : (sample q n).testBit 0 <;> simp_all [exits, j]
  · let m := k / p
    let i := k % p
    have hi : i < p := Nat.mod_lt _ h0
    have e : m*p+i = k := by
      dsimp [m,i]; rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    have phases := (burst_failure_phase hq m i hi).1 (e ▸ bad)
    change k < n*p+j at hk
    by_cases less : m < n
    · have no := before m less
      rcases phases with h | h <;> simp [exits, h.2] at no
    have mn : m = n := by
      apply Classical.byContradiction
      intro ne
      have mono := Nat.mul_le_mul_right p (show n+1 ≤ m by omega)
      rw [Nat.succ_mul] at mono; omega
    rw [mn] at phases e
    have ij : i < j := by omega
    rcases phases with a | b
    · simp [j, a.2] at ij
    · omega

theorem double_rotations {q : Nat} (hq : 0 < q) (r : Nat) :
    (r % (q+2) = q+1 → FirstFailure (double q r) 0) ∧
    (r % (q+2) ≤ q → ∀ l, FirstFailure (double q r) (q - r % (q+2) + l) ↔
      FirstFailure (burst q) l) := by
  let j := r % (q+2)
  constructor
  · intro h
    apply zero_then_ten (a := 0) (by omega)
    · simp [double, burst, h, show q+1+2 = 1+(q+2) by omega,
        Nat.mod_eq_of_lt (show 1<q+2 by omega)]
    · simp [double, burst, h, show q+1+1+2 = 2+(q+2) by omega,
        Nat.mod_eq_of_lt (show 2<q+2 by omega)]
  · intro hj l
    change j ≤ q at hj
    apply white_shift
    · intro i hi
      change i < q-j at hi
      change decide ((j+i+2) % (q+2) < 2) = false
      simp [Nat.mod_eq_of_lt (show j+i+2 < q+2 by omega)]
    · intro i
      change burst q (j+(q-j+i)+2) = burst q i
      simp [burst, show j+(q-j+i)+2 = i+(q+2) by omega]

theorem double_all_black (r : Nat) : FirstFailure (double 0 r) 1 :=
  zero_then_three (a := 0) (by omega) (by simp [double, burst, Nat.mod_lt])
    (by simp [double, burst, Nat.mod_lt]) (by simp [double, burst, Nat.mod_lt])

theorem burst_failure_iff_escape {q : Nat} (hq : 0 < q) :
    (∃ l, FirstFailure (burst q) l) ↔ ∃ n, exits q n = true := by
  constructor
  · rintro ⟨l, bad, _⟩
    have h := Nat.mod_add_div l (q+2)
    rw [Nat.mul_comm, Nat.add_comm] at h
    have ph := (burst_failure_phase hq (l / (q+2)) (l % (q+2)) (Nat.mod_lt _ (by omega))).1 (by rwa [h])
    exact ⟨l / (q+2), by rcases ph with a | a <;> simp only [exits, a.2, Bool.true_or, Bool.or_true]⟩
  · intro h
    obtain ⟨n,yes,first⟩ := Rule30DrivenLeft.exists_least_nat h
    exact ⟨_, burst_first hq yes (fun k hk => by
      cases e : exits q k <;> first | rfl | exact False.elim (first k hk e))⟩

theorem isolated_rotations {c : Nat → Bool} {p : Nat} (hp : 0 < p)
    (per : ∀ t, c (t+p) = c t) (black : ∃ j, j < p ∧ c j = true)
    (isolated : ∀ t, c t = true → c (t+1) = false) (r : Nat) :
    ∃ a, a < p ∧ FirstFailure (fun t => c (r+t)) a := by
  obtain ⟨j, hj, on⟩ := black
  let i := r % p
  have hi : i < p := Nat.mod_lt _ hp
  have rep (t : Nat) : c t = c (t % p) := by
    have e := Rule30Jen.periodic_mul (T := 0) (f := c) (fun t _ => per t)
      (t/p) (t%p) (by omega)
    have d := Nat.mod_add_div t p
    rw [Nat.mul_comm p] at d
    rwa [d] at e
  have witness : ∃ a, a < p ∧ c (r+a) = true := by
    by_cases small : i ≤ j
    · refine ⟨j-i, by omega, ?_⟩
      rw [rep, Nat.add_mod, Nat.mod_eq_of_lt (show j-i<p by omega)]
      change c ((i+(j-i))%p) = true
      rwa [show i+(j-i)=j by omega, Nat.mod_eq_of_lt hj]
    · refine ⟨p+j-i, by omega, ?_⟩
      rw [rep, Nat.add_mod, Nat.mod_eq_of_lt (show p+j-i<p by omega)]
      change c ((i+(p+j-i))%p) = true
      rwa [show i+(p+j-i)=j+p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  obtain ⟨b, hb, hit⟩ := witness
  obtain ⟨a, yes, least⟩ := Rule30DrivenLeft.exists_least_nat (P := fun k => c (r+k) = true) ⟨b,hit⟩
  have le : a ≤ b := Nat.le_of_not_lt (fun h => least b h hit)
  exact ⟨a, by omega, zero_then_ten (fun i hi => by
    cases e : c (r+i) <;> first | rfl | exact False.elim (least i hi e))
    yes (by simpa [Nat.add_assoc] using isolated (r+a) yes)⟩

theorem double_of_escape {q : Nat} (hq : 0 < q) (h : ∃ n, exits q n = true) (r : Nat) :
    ∃ l, FirstFailure (double q r) l := by
  have hr := Nat.mod_lt r (show 0 < q+2 by omega)
  by_cases hj : r % (q+2) = q+1
  · exact ⟨0, (double_rotations hq r).1 hj⟩
  · obtain ⟨l,hf⟩ := (burst_failure_iff_escape hq).2 h
    exact ⟨_, ((double_rotations hq r).2 (by omega) l).2 hf⟩

theorem double_unbounded_exact (B : Nat) :
    ∃ q, B < q ∧ ∀ r, FirstFailure (double q r)
      (if r % (q+2) = q+1 then 0 else q - r % (q+2) + (q+2)) := by
  let row := Rule30PeriodTwoLadder.startOf 3
  have left : ∀ i : Int, i < -(2 : Int) → row i = false := by
    intro i hi
    change (if i < 0 then (3 : Nat).testBit (-1-i).toNat else false) = false
    rw [ite_eq_left (by omega)]
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (by decide : 3 < 2^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have np := Rule30DrivenLeft.col_neg_one_not_periodic (s := row) (c := fun _ => false)
    (m := 2) left (by decide) (by decide) ⟨0,1,by decide,fun _ _ => rfl⟩
  have existsOn : ∃ q, B < q ∧ (sample q 1).testBit 0 = true := by
    apply Classical.byContradiction
    intro h
    apply np
    have off (t : Nat) (ht : B < t) :
        Rule30DrivenLeft.L (fun _ => false) row t (-1) = false := by
      rw [Rule30PeriodTwoLadder.orb_zero_eq_L 3 t (-1) (by decide)]
      have row1 : sample t 1 = orb (fun _ => false) 3 t := by
        change orb (fun _ => false) (L true (L true 0)) t = _
        rw [show L true (L true 0) = 3 by decide]
      rw [show (-1 - (-1 : Int)).toNat = 0 by decide, ← row1]
      cases e : (sample t 1).testBit 0 <;> first | rfl | exact False.elim (h ⟨t, ht, e⟩)
    exact ⟨B+1,1,by decide,fun t ht => (off (t+1) (by omega)).trans (off t (by omega)).symm⟩
  obtain ⟨q,hq,on⟩ := existsOn
  refine ⟨q, hq, fun r => ?_⟩
  have pos : 0 < q := by omega
  split
  · next h => exact (double_rotations pos r).1 h
  · next h =>
      have hr := Nat.mod_lt r (show 0 < q+2 by omega)
      apply ((double_rotations pos r).2 (by omega) (q+2)).2
      have f := burst_first (n := 1) pos (by simp only [exits,on,Bool.true_or])
        (fun k hk => by
          have e : k = 0 := by omega
          subst k
          simp [exits, sample])
      simpa [on] using f

def tree (p fuel : Nat) : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, t, a, _, b =>
    let word := (if b then 2^t else 0) + a
    word == 0 || scan (fun u => word.testBit (u % p)) fuel 0 0
  | k+1, t, a, x, b =>
    let go (d : Bool) := (b && (x.testBit 0 == d)) ||
      tree p fuel k (t+1) ((if b then 2^t else 0)+a) (L b x) d
    go false && go true

abbrev bits (p w t : Nat) := w.testBit (t % p)

theorem tree_sound {p fuel w : Nat} (hw : w ≠ 0) (cap : w < 2^p) (bound : p ≤ fuel) :
    ∀ k t, t+k+1 = p →
      tree p fuel k t (Rule30PeriodTwoLadder.enc (fun i => w.testBit i) t)
        (orb (bits p w) 0 t) (w.testBit t) = true →
      ∃ u, u < fuel ∧ Failed (bits p w) u := by
  intro k
  induction k with
  | zero =>
    intro t len ok
    have enc : Rule30PeriodTwoLadder.enc (fun i => w.testBit i) (t+1) = w := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Rule30PeriodTwoLadder.testBit_enc]
      by_cases h : i < t+1
      · simp [h]
      · have z : w.testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h,z]
    change ((Rule30PeriodTwoLadder.enc (fun i => w.testBit i) (t+1) == 0) ||
      scan (bits p (Rule30PeriodTwoLadder.enc (fun i => w.testBit i) (t+1))) fuel 0 0) = true at ok
    rw [enc] at ok
    have hs : scan (bits p w) fuel 0 0 = true := by simpa [hw] using ok
    obtain ⟨u, _, hu, bad⟩ := scan_sound (bits p w) fuel 0 hs
    exact ⟨u, by omega, bad⟩
  | succ k ih =>
    intro t len ok
    rw [tree, Bool.and_eq_true] at ok
    let d := w.testBit (t+1)
    have a (v : Bool) : ((w.testBit t && ((orb (bits p w) 0 t).testBit 0 == v)) ||
        tree p fuel k (t+1) (Rule30PeriodTwoLadder.enc (fun i => w.testBit i) (t+1))
          (L (w.testBit t) (orb (bits p w) 0 t)) v) = true := by
      cases v
      · exact ok.1
      · exact ok.2
    have ct : bits p w t = w.testBit t := by simp [bits, Nat.mod_eq_of_lt (show t<p by omega)]
    have cd : bits p w (t+1) = d := by simp [bits, d, Nat.mod_eq_of_lt (show t+1<p by omega)]
    have branch := a d
    rw [Bool.or_eq_true] at branch
    rcases branch with bad | next
    · refine ⟨t, by omega, (fail_bits _ _).2 ?_⟩
      rw [ct, cd]; simpa using bad
    · apply ih (t+1) (by omega)
      rwa [orb_succ, ct]

def covered (k : Nat) := tree (k+1) 47 k 0 0 0 false && tree (k+1) 47 k 0 0 0 true

theorem covered16 : (List.range 16).all covered = true := by decide +kernel

theorem periodic_driver_fails_16 {p w : Nat} (pos : 0 < p) (lim : p ≤ 16)
    (hw : w ≠ 0) (cap : w < 2^p) : ∃ l, l < 47 ∧ FirstFailure (bits p w) l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have both := List.all_eq_true.1 covered16 k (List.mem_range.2 (by omega))
  rw [covered, Bool.and_eq_true] at both
  have ok : tree (k+1) 47 k 0 0 0 (w.testBit 0) = true := by
    cases w.testBit 0
    · exact both.1
    · exact both.2
  obtain ⟨u, hu, bad⟩ := tree_sound hw cap (by omega : k+1 ≤ 47) k 0 (by omega) ok
  obtain ⟨l, yes, least⟩ := Rule30DrivenLeft.exists_least_nat ⟨u,bad⟩
  have le : l ≤ u := Nat.le_of_not_lt (fun h => least u h bad)
  exact ⟨l, by omega, yes, least⟩

theorem no_period_le_16_of_gaps
    (gaps : ∀ w : Nat, ∃ s ≥ w, ∀ q : Int, -(w : Int) ≤ q → q < 0 → cell s q = false) :
    ¬ ∃ T P, 0 < P ∧ P ≤ 16 ∧ ∀ t, T ≤ t → cell (t + P) 0 = cell t 0 := by
  rintro ⟨T, P, pos, lim, per⟩
  exact no_period_of_gaps pos (fun _ hw cap => by
    obtain ⟨l, _, h⟩ := periodic_driver_fails_16 pos lim hw cap
    exact ⟨l, h⟩) gaps T per

end Ruliology.CellularAutomata.Rule30PeriodicRestartFamilies
