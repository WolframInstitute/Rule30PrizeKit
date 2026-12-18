module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30VacuumGapPeriodLocks
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding
public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# Rule 30 periods, black counts and cyclic changes

For the singleton on the infinite line we prove

* `period_by_black` — a proposed positive period with at most
  K black dates has length at most 2^(79 K + 81).
* `period_by_changes` — one with at most R cyclic changes has
  length at most 2^(76 R + 81).

Neither result assumes a bound on the onset or minimality of the period.
The intermediate theorem `slab_history` concerns every initial
full-line row and makes no temporal periodicity assumption.

A constant episode produces an isolated black marker in a periodic
ancestor. Counting how often its spatial period can double bounds the
width of solid rows. Eastern agreement then bounds the proposed period.
-/

@[expose] public section

/-!
White episodes in a spatially periodic Rule 30 history.

A black cell coming from the east evolves at a free left edge until reaching
site 1. It latches there while site 0 stays white. The four settled 20-cell
collars also give an isolated black immediately after arrival, during the
short interval before the nine-black shield takes over.
-/
namespace Ruliology.CellularAutomata.Rule30MarkedPeriods.Rule30WhiteEpisode

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Period)
open Rule30InverseDoublingPause (IsolatedBlack)
open Rule30VacuumGapPeriodLocks
open Rule30FiniteBlackRuns (black_stays black_shield nine_black)
open Rule30PeriodicPreimageDepth (modulo_read whites_forever)

private theorem first_east {x : Int → Bool} {p : Nat} (hp : 0 < p)
    (per : Period x p) (on : ∃ j, x j = true) (off : x 0 = false) :
    ∃ b : Nat, 1 ≤ b ∧ b ≤ p ∧ x b = true ∧ ∀ j : Int, 0 < j → j < b → x j = false := by
  obtain ⟨j, hj⟩ := on
  rw [modulo_read per j] at hj
  have lo := Int.emod_nonneg j (show (p : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos j (show 0 < (p : Int) by omega)
  have witness : ∃ n : Nat, n ≤ p ∧ x n = true := by
    refine ⟨(j % (p : Int)).toNat, by omega, ?_⟩
    rwa [Int.toNat_of_nonneg lo]
  obtain ⟨n, hn, hit⟩ := witness
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m : Nat, m < n ∧ x m = true
    · obtain ⟨m, hmn, hm⟩ := earlier
      exact ih m hmn (by omega) hm
    · have pos : 1 ≤ n := by
        by_cases zero : n = 0
        · subst n
          simp [off] at hit
        · omega
      refine ⟨n, pos, hn, hit, fun i hi lt => Bool.eq_false_iff.mpr fun h => ?_⟩
      exact earlier ⟨i.toNat, by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩

private def cut (x : Int → Bool) (b : Nat) (i : Int) : Bool :=
  if i < b then false else x i

private theorem cut_off (x : Int → Bool) (b : Nat) : ∀ i < (b : Int), cut x b i = false :=
  fun i hi => by simp [cut, hi]

/-- A white boundary agrees with the free left edge until its first arrival. -/
private theorem cut_agrees {x : Int → Bool} {b t : Nat}
    (first : ∀ i : Int, 0 < i → i < b → x i = false)
    (quiet : ∀ s, s < t → evol x s 0 = false) (pre : t < b) :
    ∀ i : Int, 0 < i → evol x t i = evol (cut x b) t i := by
  induction t with
  | zero =>
    intro i hi
    change x i = cut x b i
    unfold cut
    split
    · exact first _ hi ‹_›
    · rfl
  | succ t ih =>
    have same := ih (fun s hs => quiet s (by omega)) (by omega)
    have zero : evol x t 0 = evol (cut x b) t 0 := by
      rw [quiet _ (by omega), evol_left_zero _ _ (cut_off x b) _ _ (by omega)]
    intro i hi
    have west : evol x t (i-1) = evol (cut x b) t (i-1) := by
      by_cases h : i-1=0
      · rwa [h]
      · exact same _ (by omega)
    rw [evol, evol, west, same i hi, same (i+1) (by omega)]

private theorem arrive {x : Int → Bool} {b : Nat}
    (hb : 1 ≤ b) (hit : x b = true) (first : ∀ i : Int, 0 < i → i < b → x i = false)
    (quiet : ∀ s, s < b-1 → evol x s 0 = false) : evol x (b-1) 1 = true := by
  have edge := evol_left_edge (cut x b) b (by simp [cut, hit]) (cut_off x b) (b-1)
  rw [show (b : Int) - ((b-1 : Nat) : Int) = 1 by omega] at edge
  exact (cut_agrees first quiet (by omega) 1 (by decide)).trans edge

private theorem packed (y : Int → Bool) (a : Int) (n : Nat) :
    packCollar y a n < 2^n ∧
    ∀ j, j < n → (packCollar y a n).testBit j = y (a + (j : Int)) := by
  induction n with
  | zero => exact ⟨by simp [packCollar], fun _ h => by omega⟩
  | succ n ih =>
    have low := ih.1
    rw [packCollar]
    constructor
    · rw [Nat.pow_succ, Nat.mul_two]
      split <;> omega
    · intro j hj
      have htop := Nat.testBit_lt_two_pow low
      by_cases e : j = n
      · subst j
        cases b : y (a + (n : Int)) <;> simp [Nat.add_comm, Nat.testBit_two_pow_add_eq, htop]
      · cases b : y (a + (n : Int))
        · simpa using ih.2 j (by omega)
        · simp only [↓reduceIte, Nat.add_comm (packCollar y a n), Nat.testBit_two_pow_add_gt (show j < n by omega)]
          exact ih.2 j (by omega)

private def clamp (c : Nat) : Nat → Nat
  | 0 => c
  | r+1 => let v := clamp c r; (v <<< 1) ^^^ (v ||| (v >>> 1))

private def leftBit (z j : Nat) : Bool := if j = 0 then false else z.testBit (j-1)

private def clampedCheck : Bool :=
  core20.all fun c => (List.range 9).all fun r =>
    (List.range (19-r)).any fun j =>
      let z := clamp c r
      !leftBit z j && z.testBit j && !(z.testBit (j+1))

private theorem clampedCheck_true : clampedCheck = true := by decide +kernel

private theorem clamp_step (c r j : Nat) :
    (clamp c (r+1)).testBit j = rule (leftBit (clamp c r) j)
      ((clamp c r).testBit j) ((clamp c r).testBit (j+1)) := by
  simp only [clamp, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.add_comm 1 j, rule, leftBit]
  cases j <;> simp

private theorem clamp_agrees {x : Int → Bool} {t c r : Nat}
    (bits : ∀ j, j < 20 → c.testBit j = evol x t (1 + (j : Int)))
    (white : ∀ s, s ≤ r → evol x (t+s) 0 = false) :
    ∀ j, j + r < 20 → (clamp c r).testBit j = evol x (t+r) (1 + (j : Int)) := by
  induction r with
  | zero => exact bits
  | succ r ih =>
    have prev := ih (fun s hs => white s (by omega))
    intro j hj
    have left : leftBit (clamp c r) j = evol x (t+r) (1 + (j : Int) - 1) := by
      by_cases h : j = 0
      · subst j
        simp [leftBit, white r (by omega)]
      · rw [leftBit, ite_eq_right h, prev _ (by omega)]
        congr 1
        omega
    rw [clamp_step, ← Nat.add_assoc, evol, left, prev j (by omega), prev (j+1) (by omega)]
    rw [show (1 : Int) + ((j+1 : Nat) : Int) = 1 + (j : Int) + 1 by omega]

private theorem clamped_marker {x : Int → Bool} {t c r : Nat}
    (core : c ∈ core20) (bits : ∀ j, j < 20 → c.testBit j = evol x t (1 + (j : Int)))
    (short : r < 9) (white : ∀ s, s ≤ r → evol x (t+s) 0 = false) :
    ∃ i, IsolatedBlack (evol x (t+r)) i := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp clampedCheck_true c core) r
    (List.mem_range.mpr short)
  obtain ⟨j, hj, hit⟩ := List.any_eq_true.mp check
  have room := List.mem_range.mp hj
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  have agree := clamp_agrees bits white
  refine ⟨1 + (j : Int), ?_, ?_, ?_⟩
  · by_cases zero : j = 0
    · subst j
      simpa using white r (Nat.le_refl _)
    · have off := hit.1.1
      rw [leftBit, ite_eq_right zero, agree _ (by omega)] at off
      rwa [show (1 : Int) + (j : Int) - 1 = 1 + ((j-1 : Nat) : Int) by omega]
  · rw [← agree j (by omega)]
    exact hit.1.2
  · rw [show (1 : Int) + (j : Int) + 1 = 1 + ((j+1 : Nat) : Int) by omega,
        ← agree (j+1) (by omega)]
    exact hit.2

/-- At every endpoint of 36 consecutive white observations of column zero,
the spatial row has an isolated black somewhere. -/
theorem white_marker (x : Int → Bool) (p : Nat) (hp : 0 < p) (hper : Period x p)
    (nonempty : ∃ j, x j = true) (white : ∀ s, s < 36 → evol x s 0 = false) :
    ∃ i, IsolatedBlack (evol x 35) i := by
  obtain ⟨b, hb, _, hit, first⟩ := first_east hp hper nonempty (white 0 (by decide))
  have edge : cut x b b = true := by simp [cut, hit]
  by_cases far : 35 < b
  · have agree := cut_agrees first (t:=35) (fun s hs => white s (by omega)) far
    obtain ⟨j, pos, _, h⟩ := leftFinite_collar_has_isolatedBlack (cut x b) b edge
      (cut_off x b) 35 (by decide)
    let z : Int := b - (35 : Nat) + (j : Int)
    have above : 1 < z := by dsimp [z]; omega
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [agree _ (by omega)]; exact h.1
    · rw [agree _ (by omega)]; exact h.2.1
    · rw [agree _ (by omega)]; exact h.2.2
  have arrival := arrive hb hit first (fun s hs => white s (by omega))
  by_cases early : b ≤ 27
  · have stays (s : Nat) (lo : b-1 ≤ s) (hi : s ≤ 35) : evol x s 1 = true := by
      have q := black_stays x 0 (b-1) (35-(b-1)) (fun i hi => white _ (by omega))
        arrival (s-(b-1)) (by omega)
      rwa [show b-1+(s-(b-1)) = s by omega] at q
    exact ⟨1, white 35 (by decide), stays _ (by omega) (by omega),
      (nine_black x 26 1 (fun j hj => stays _ (by omega) (by omega))).1⟩
  let t := b-1
  let c := packCollar (evol (cut x b) t) 1 20
  have odd : packCollar (cut x b) b 20 % 2 = 1 := by
    have bit := (packed (cut x b) b 20).2 0 (by decide)
    simpa [Nat.testBit_zero, edge] using bit
  have core : c ∈ core20 := by
    have h := iterQ_20_in_core20 (packCollar (cut x b) b 20) t odd (by dsimp [t]; omega)
    rw [← packCollar_evol_eq_iterQ _ _ (cut_off x b),
      show (b : Int) - (t : Int) = 1 by dsimp [t]; omega] at h
    exact h
  have bits (j : Nat) (hj : j < 20) : c.testBit j = evol x t (1 + (j : Int)) := by
    rw [cut_agrees first (t:=t) (fun s hs => white s (by dsimp [t] at *; omega))
      (by dsimp [t]; omega) _ (by omega)]
    exact (packed _ _ 20).2 j hj
  have pre : 27 ≤ t ∧ t ≤ 35 := by dsimp [t]; omega
  have result := clamped_marker core bits (r:=35-t) (by omega) (fun s hs => white _ (by omega))
  rwa [show t+(35-t) = 35 by omega] at result

private theorem stable_stripe {y : Int → Bool} {p : Nat} (hp : 0 < p) (per : Period y p)
    (bits : ∀ j : Int, 0 ≤ j → j ≤ (p : Int) → y j = decide (j % 2 = 1)) :
    ∀ n, evol y n = y := by
  have inverse (i : Int) : y (i+1) = !(y i) := by
    let r := i % (p : Int)
    have lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hi : r < (p : Int) := Int.emod_lt_of_pos _ (by omega)
    have shift := Rule30PeriodicPreimageDepth.shift_int per (i / (p : Int)) (r+1)
    rw [show r + 1 + i / (p : Int) * (p : Int) = i + 1 by
      have eq := Int.emod_add_ediv_mul i (p : Int)
      dsimp [r]; omega] at shift
    rw [shift, modulo_read per i, bits r lo (by omega), bits (r+1) (by omega) (by omega)]
    by_cases odd : r % 2 = 1
    · simp [odd, show (r+1) % 2 ≠ 1 by omega]
    · simp [odd, show (r+1) % 2 = 1 by omega]
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    have west := inverse (j-1)
    rw [show j-1+1=j by omega] at west
    change rule (evol y n (j-1)) (evol y n j) (evol y n (j+1)) = y j
    rw [ih, inverse j, west]
    cases y (j-1) <;> rfl

/-- A spatially periodic ancestor of a solid black row cannot support a long
white observation at a fixed site. Arrival by tick p−1 and a 9p-tick shield
would make the whole ring a stationary checkerboard. -/
theorem white_bound (x : Int → Bool) (p L h : Nat) (hp : 0 < p) (hper : Period x p)
    (room : L ≤ h) (finalBlack : ∀ i, evol x h i = true)
    (white : ∀ s, s < L → evol x s 0 = false) : L ≤ 10*p+20 := by
  apply Nat.le_of_not_gt
  intro long
  have on : ∃ j, x j = true := by
    apply Classical.byContradiction
    intro nowhere
    have eq : x = fun _ => false :=
      funext fun j => Bool.eq_false_iff.mpr (fun hj => nowhere ⟨j, hj⟩)
    have last := finalBlack 0
    rw [eq, whites_forever] at last
    contradiction
  obtain ⟨b, hb, le, hit, first⟩ := first_east hp hper on (white 0 (by omega))
  have arrival := arrive hb hit first (fun s hs => white s (by omega))
  let t := b-1+9*p
  have fit : t < L := by dsimp [t]; omega
  have stays := black_stays x 0 (b-1) (9*p) (fun i hi => white _ (by omega)) arrival
  have shield := black_shield x 1 p (b-1) (fun s hs => stays s (by omega))
  have bits (j : Int) (lo : 0 ≤ j) (hi : j ≤ (p : Int)) :
      evol x t j = decide (j % 2 = 1) := by
    by_cases zero : j = 0
    · subst j
      exact white t fit
    by_cases one : j = 1
    · subst j
      exact stays (9*p) (Nat.le_refl _)
    let i := j.toNat / 2
    have pair := shield i (by dsimp [i]; omega) (by dsimp [i]; omega)
    by_cases odd : j % 2 = 1
    · have h := pair.2
      rw [show 1 + 2 * (i : Int) = j by dsimp [i]; omega] at h
      rw [decide_eq_true odd]
      exact h
    · have h := pair.1
      rw [show 1 + 2 * (i : Int) - 1 = j by dsimp [i]; omega] at h
      rw [decide_eq_false odd]
      exact h
  have per : Period (evol x t) p :=
    Rule30ZeroBoundaryBarriers.evol_shift_all hper t
  have still := stable_stripe hp per bits (h-t)
  rw [evol_add, show t + (h-t) = h by omega] at still
  have contrary := finalBlack 0
  rw [still, white t fit] at contrary
  contradiction

end Ruliology.CellularAutomata.Rule30MarkedPeriods.Rule30WhiteEpisode

/-!
# A period bound from color changes and eastern white witnesses

Count the changes of color across one period, including the closing seam.
From a late white-mask disagreement, first locate the last black before it.
Scan one period backwards from there. Each change finishes a whole run in
this scan. A black run supplies an eastern shield on its own. A white run
following a black with a nearby eastern white cell supplies the opposite
stripe after a bounded delay. Either run has bounded length in terms of
the distance still to the disagreement.

The argument uses Rule30MaskedJen.periodic_window, the stripe capture of
Rule30ArbitraryWhitePadding, and the shields of Rule30BlackRuns. The
scan is related to Rule30SparseWhitePeriods but charges only changes of
color, and uses an explicit witness hypothesis at late black dates.
-/

namespace Ruliology.CellularAutomata.Rule30MarkedPeriods.Rule30RunBound
open Rule30Jen Rule30Prize Rule30ArbitraryWhitePadding.Capture
open Rule30BlackRuns.SelfShielded

def change (f : Nat → Bool) (s : Nat) : Bool := xor (f s) (f (s+1))

def flips (f : Nat → Bool) (a n : Nat) : Nat :=
  (List.range n).countP (fun s => change f (a+s))

theorem flips_append (f : Nat → Bool) (a n m : Nat) :
    flips f a (n+m) = flips f a n + flips f (a+n) m := by
  simp [flips, List.range_add, List.countP_append, List.countP_map,
    Function.comp_def, Nat.add_assoc]

theorem flips_succ (f : Nat → Bool) (a n : Nat) :
    flips f a (n+1) = flips f a n + (change f (a+n)).toNat := by
  rw [flips_append]
  have single (t : Nat) : flips f t 1 = (change f t).toNat := by
    cases c : change f t <;> simp [flips, List.range_succ, c]
  rw [single]

theorem flips_cons (f : Nat → Bool) (a n : Nat) :
    flips f a (n+1) = (change f a).toNat + flips f (a+1) n := by
  rw [Nat.add_comm n 1, flips_append]
  have one := flips_succ f a 0
  simp [show flips f a 0=0 by simp [flips]] at one
  rw [one]

theorem flips_period {f : Nat → Bool} {T P : Nat}
    (per : ∀ t, T ≤ t → f (t+P) = f t) (a : Nat) (ha : T ≤ a) :
    flips f a P = flips f T P := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction k with
  | zero => rfl
  | succ k ih =>
    have first := flips_cons f (T+k) P
    have last := flips_succ f (T+k) P
    have same : change f (T+k+P) = change f (T+k) := by
      rw [change, change, show T+k+P+1 = T+k+1+P by omega]
      rw [per _ (by omega), per _ (by omega)]
    rw [same, ih] at last
    rw [show T+k.succ=T+k+1 by omega]
    omega

theorem flips_mono (f : Nat → Bool) (a : Nat) {n m : Nat} (h : n ≤ m) :
    flips f a n ≤ flips f a m := by
  rw [← Nat.add_sub_of_le h, flips_append]
  omega

private theorem black_step (n : Nat) :
    blackCount (n+1) = blackCount n + (if center n then 1 else 0) := by
  cases c : center n <;> simp [blackCount, List.range_succ, List.filter_append, c]

private theorem dual_counts (a n : Nat) :
    flips center a n + (center a).toNat + 2*blackCount a ≤
      2*blackCount (a+n) + (center (a+n)).toNat ∧
    flips center a n + (center (a+n)).toNat + 2*blackCount (a+n) ≤
      2*n + (center a).toNat + 2*blackCount a := by
  induction n with
  | zero => simp [flips, Nat.add_comm]
  | succ n ih =>
    rw [flips_succ, show a+n.succ=a+n+1 by omega, black_step, change]
    cases l : center (a+n) <;> cases r : center (a+n+1) <;>
      simp [l] at ih ⊢ <;> omega

/-- A cyclic change costs one endpoint of each color. -/
theorem flips_le_dual_counts {T P : Nat}
    (per : ∀ t, T ≤ t → center (t+P) = center t) :
    flips center T P ≤ 2*(blackCount (T+P) - blackCount T) ∧
    flips center T P ≤ 2*(P - (blackCount (T+P) - blackCount T)) := by
  have h := dual_counts T P
  rw [per T (Nat.le_refl _)] at h
  omega

private theorem last_black (r v : Nat) (hr : center r = true) (hrv : r < v) :
    ∃ a, r ≤ a ∧ a < v ∧ center a = true ∧
      ∀ u, a < u → u < v → center u = false := by
  induction v with
  | zero => omega
  | succ v ih =>
    cases c : center v with
    | true => exact ⟨v, by omega, by omega, c, fun u hu hv => by omega⟩
    | false =>
      obtain ⟨a,ha,hav,ca,clear⟩ := ih (by
        by_cases e : r = v
        · rw [e, c] at hr
          contradiction
        · omega)
      refine ⟨a,ha,by omega,ca,?_⟩
      intro u lo hi
      by_cases e : u=v
      · rwa [e]
      · exact clear u lo (by omega)

/-- The run after a black at a ends d ticks before the chosen mismatch.
If its length paid for capture and ⌈d/2⌉ shield pairs, the two readings
at the mismatch would agree. The endpoint of the run need not be black. -/
private theorem gap_limit {T P B A v : Nat}
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (witness : ∀ t, A ≤ t → center t = true →
      ∃ j : Nat, 1 ≤ j ∧ j ≤ B ∧ cell t j = false)
    (mismatch : cell v 1 ≠ cell (v-P) 1) (a L : Nat)
    (late : T + A + P ≤ a) (black : center a = true)
    (white : ∀ u, a < u → u < a+1+L → center u = false)
    (stop : a+1+L ≤ v) :
    L < B + 9 * ((v-(a+1+L)+1)/2) := by
  let d := v-(a+1+L)
  let j := (d+1)/2
  apply Classical.byContradiction
  intro bad
  have enough : B + 9*j ≤ L := Nat.le_of_not_lt bad
  have prev : center (a-P) = true := by
    rw [←per (a-P) (by omega), show a-P+P = a by omega, black]
  have stripe := (tail_and_stripe a B j L black (witness a (by omega) black)
    (fun s hs => white _ (by omega) (by omega)) enough).2
  have prevStripe := (tail_and_stripe (a-P) B j L prev (witness _ (by omega) prev)
    (fun s hs => by
      change center (a-P+1+s) = false
      rw [←per (a-P+1+s) (by omega)]
      exact white _ (by omega) (by omega)) enough).2
  have driver (s : Nat) : cell (a+1+L+s) 0 = cell (a-P+1+L+s) 0 := by
    rw [show a+1+L+s = a-P+1+L+s+P by omega]
    exact per _ (by omega)
  have same := Rule30BlackRuns.cone_agree (a+1+L) (a-P+1+L) (2*j+1) driver
    (fun i hi hj => (stripe i hi (by omega)).trans (prevStripe i hi (by omega)).symm)
    d 1 (by decide) (by dsimp [j]; omega)
  rw [show a+1+L+d=v by dsimp [d]; omega,
      show a-P+1+L+d=v-P by dsimp [d]; omega] at same
  exact mismatch same

/-- A black run ending just before a white tick creates a determined
eastern response lasting four ticks for each shield pair. -/
private theorem black_limit {T P v : Nat}
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (mismatch : cell v 1 ≠ cell (v-P) 1) (a L : Nat)
    (late : T + P ≤ a) (black : ∀ u, a ≤ u → u < a+L → center u = true)
    (ends : center (a+L) = false) (stop : a+L ≤ v) :
    L < 9 * ((v-(a+L))/4+1) := by
  let j := (v-(a+L))/4+1
  apply Classical.byContradiction
  intro bad
  have enough : 9*j ≤ L := Nat.le_of_not_lt bad
  let r := a+L-9*j
  have hr : r+9*j=a+L := by dsimp [r]; omega
  have stripe := wbAt_of_black_shield 0 j r
    (fun s hs => black _ (by omega) (by omega))
  have prevStripe := wbAt_of_black_shield 0 j (r-P) (fun s hs => by
    change center (r-P+s) = true
    rw [←per (r-P+s) (by omega)]
    exact black _ (by omega) (by omega))
  rw [hr] at stripe
  rw [show r-P+9*j=a+L-P by omega] at prevStripe
  have old : center (a+L-P) = false := by
    rw [←per (a+L-P) (by omega), show a+L-P+P=a+L by omega, ends]
  have driver (s : Nat) : cell (a+L+s) 0 = cell (a+L-P+s) 0 := by
    rw [show a+L+s=a+L-P+s+P by omega]
    exact per _ (by omega)
  have same := wbAt_agree_four (a+L) (a+L-P) 0 j ends old stripe prevStripe driver
    (v-(a+L)) (by dsimp [j]; omega)
  rw [show a+L+(v-(a+L))=v by omega,
      show a+L-P+(v-(a+L))=v-P by omega] at same
  exact mismatch same

private theorem same_of_no_change {f : Nat → Bool} {s : Nat}
    (h : change f s = false) : f s = f (s+1) := by
  unfold change at h
  cases h0 : f s <;> cases h1 : f (s+1) <;> simp_all

private theorem diff_of_change {f : Nat → Bool} {s : Nat}
    (h : change f s = true) : f s ≠ f (s+1) := by
  unfold change at h
  cases h0 : f s <;> cases h1 : f (s+1) <;> simp_all

/-- Charge the run from b+1 to a-l inclusive to the change at b. -/
private theorem pay_run {T P B A v a b l : Nat}
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (witness : ∀ t, A ≤ t → center t = true →
      ∃ j : Nat, 1 ≤ j ∧ j ≤ B ∧ cell t j = false)
    (mismatch : cell v 1 ≠ cell (v-P) 1)
    (late : T + A + P ≤ b) (order : b < a-l) (earlier : a < v) (near : v ≤ a+B)
    (left : change center b = true) (right : change center (a-l) = true)
    (run : ∀ u, b < u → u ≤ a-l → center u = center (a-l)) :
    a-b+B+2 ≤ 7*(l+B+2) := by
  have start := run (b+1) (by omega) (by omega)
  have h := diff_of_change left
  rw [start] at h
  have h' := diff_of_change right
  cases bit : center (a-l) with
  | false =>
    rw [bit] at h
    have cb : center b = true := by cases t : center b <;> simp_all
    have lim := gap_limit per witness mismatch b (a-l-b) late cb
      (fun u lo hi => (run u lo (by omega)).trans bit) (by omega)
    omega
  | true =>
    rw [bit] at h'
    have endw : center (b+1+(a-l-b)) = false := by
      rw [show b+1+(a-l-b) = a-l+1 by omega]
      cases t : center (a-l+1) <;> simp_all
    have lim := black_limit per mismatch (b+1) (a-l-b) (by omega)
      (fun u lo hi => (run u (by omega) (by omega)).trans bit) endw (by omega)
    omega

/-- At the n-th stage l is the distance from the initial change at a to
the earliest change seen, including a. An unfinished run costs nothing. -/
private theorem scan {T P B A v a : Nat}
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (witness : ∀ t, A ≤ t → center t = true →
      ∃ j : Nat, 1 ≤ j ∧ j ≤ B ∧ cell t j = false)
    (mismatch : cell v 1 ≠ cell (v-P) 1)
    (late : T + A + 2*P ≤ a) (earlier : a < v) (near : v ≤ a+B)
    (initial : change center a = true) :
    ∀ n, n ≤ P →
      ∃ l, l ≤ n ∧ l+B+2 ≤ (B+2) * 7 ^ flips center (a-n) n ∧
        change center (a-l) = true ∧
        ∀ u, a-n ≤ u → u ≤ a-l → center u = center (a-l) := by
  intro n
  induction n with
  | zero =>
    exact fun _ => ⟨0, by omega, by simp [flips], initial,
      fun u h h' => congrArg center (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨l,hl,cap,hit,clear⟩ := ih (by omega)
    have succ : a-(n+1)+1 = a-n := by omega
    rw [flips_cons, succ]
    cases step : change center (a-(n+1)) with
    | false =>
      refine ⟨l,by omega,?_,hit,?_⟩
      · simpa using cap
      · intro u hu hu'
        by_cases start : u = a-(n+1)
        · rw [start, same_of_no_change step, succ]
          exact clear _ (by omega) (by omega)
        · exact clear u (by omega) hu'
    | true =>
      have lim := pay_run per witness mismatch (by omega) (by omega) earlier near
        step hit (fun u lo hi => clear u (by omega) hi)
      refine ⟨n+1, Nat.le_refl _, ?_, step, ?_⟩
      · rw [Bool.toNat_true, Nat.add_comm 1, Nat.pow_succ, ←Nat.mul_assoc]
        omega
      · intro u h h'
        exact congrArg center (by omega)

/-- If all late black dates have an eastern white witness in radius B,
the number K of cyclic changes bounds the entire period. -/
theorem seven_bound {T P K B A : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (count : flips center T P ≤ K)
    (witness : ∀ t, A ≤ t → center t = true →
      ∃ j : Nat, 1 ≤ j ∧ j ≤ B ∧ cell t j = false) :
    P+B+2 ≤ (B+2) * 7 ^ K := by
  have any : ∃ r, T + A + 2*P ≤ r ∧ center r = true := by
    apply Classical.byContradiction
    intro none
    exact center_not_eventually_constant ⟨T+A+2*P,false,fun t ht =>
      Bool.eq_false_iff.mpr (fun ct => none ⟨t,ht,ct⟩)⟩
  obtain ⟨r,hr,cr⟩ := any
  obtain ⟨v,hv,_,wv,mismatch⟩ := Rule30MaskedJen.periodic_window hp per (r+1) (by omega)
  obtain ⟨a,ha,av,ca,clear⟩ := last_black r v cr (by omega)
  have lim := gap_limit per witness mismatch a (v-(a+1)) (by omega) ca
    (fun u hu hu' => clear u hu (by omega)) (by omega)
  have next : center (a+1) = false := by
    by_cases eq : a+1 = v
    · rw [eq]; exact wv
    · exact clear _ (by omega) (by omega)
  have hit : change center a = true := by rw [change, ca, next]; rfl
  obtain ⟨l,hl,cap,_,flat⟩ := scan per witness mismatch
    (by omega) av (by omega) hit P (Nat.le_refl _)
  have old : change center (a-P) = true := by
    rw [change, ←per (a-P) (by omega), ←per (a-P+1) (by omega),
        show a-P+P=a by omega, show a-P+1+P=a+1 by omega, ca, next]
    rfl
  have full : l=P := by
    by_cases less : l<P
    · have x := flat (a-P) (by omega) (by omega)
      have y := flat (a-P+1) (by omega) (by omega)
      exact (diff_of_change old (x.trans y.symm)).elim
    · omega
  rw [full,flips_period per (a-P) (by omega)] at cap
  exact Nat.le_trans cap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) count))

theorem bound_of_witness {T P K B A : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (count : flips center T P ≤ K)
    (witness : ∀ t, A ≤ t → center t = true →
      ∃ j : Nat, 1 ≤ j ∧ j ≤ B ∧ cell t j = false) :
    P ≤ (B+2) * 8 ^ K :=
  Nat.le_trans (show P ≤ P+B+2 by omega)
    (Nat.le_trans (seven_bound hp per count witness)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)))

end Ruliology.CellularAutomata.Rule30MarkedPeriods.Rule30RunBound

/-!
# Spatial period growth paid for by marked dates

Start one step before a solid black row, with spatial period three.
Each further step back can at most double the available period.
A constant episode of 36 dates certifies a marker at its last row.
Charge the other steps to dates covering changes in one fixed column.
This works on a finite horizontal run because the actual history
agrees with successive full-line lifts.
-/
namespace Ruliology.CellularAutomata.Rule30MarkedPeriods

open Rule30Realization (evol seed evol_seed)
open Rule30Prize (center blackCount)
open Rule30Jen (cell)
open Rule30InverseSpatialPeriod (Period period_predecessor)
open Rule30InverseDoublingPause (IsolatedBlack marker_preserves_period)
open Rule30VacuumGapPeriodLocks (evol_add)
open Rule30FiniteBlackRuns (black_shield nine_black)
open Rule30WhiteEpisode (white_marker white_bound)
open Rule30ZeroBoundaryBarriers (evol_shift_all)

def visits (f : Nat → Bool) (n : Nat) := (List.range n).countP f

private theorem visits_step (f : Nat → Bool) (n : Nat) :
    visits f (n+1) = visits f n + if f n then 1 else 0 := by
  simp [visits, List.range_succ, List.countP_append]

private theorem visits_mono (f : Nat → Bool) {a b : Nat} (le : a ≤ b) :
    visits f a ≤ visits f b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc, visits_step]
    omega

private theorem visits_clear (f : Nat → Bool) {a b : Nat}
    (le : visits f b ≤ visits f a) : ∀ i, a ≤ i → i < b → f i = false := by
  intro i lo hi
  have low := visits_mono f lo
  have high := visits_mono f (show i+1 ≤ b by omega)
  rw [visits_step] at high
  cases bit : f i with
  | false => rfl
  | true => simp [bit] at high; omega

private theorem visits_suffix (f g : Nat → Bool) (a h : Nat)
    (same : ∀ s, s < h → f (a+s) = g s) : visits g h ≤ visits f (a+h) := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    have small := ih (fun s hs => same s (by omega))
    rw [← Nat.add_assoc, visits_step, visits_step, same h (by omega)]
    omega

/-- One token per date, capped by the budget credited to all marked
dates so far and one initial allowance. A date skipped by this clock
must lie at the end of a long constant episode. -/
private def clock (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => min (clock f n + 1) (36 * (visits f (n+1) + 1))

private theorem clock_cap (f : Nat → Bool) (n : Nat) :
    clock f n ≤ 36 * (visits f n + 1) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.min_le_right ..

private theorem clock_step (f : Nat → Bool) (n : Nat) :
    clock f n ≤ clock f (n+1) ∧ clock f (n+1) ≤ clock f n + 1 := by
  have prev := clock_cap f n
  have inc := visits_mono f (show n ≤ n+1 by omega)
  rw [clock]
  omega

private theorem clock_bounds (f : Nat → Bool) {a b : Nat} (le : a ≤ b) :
    clock f a ≤ clock f b ∧ clock f b ≤ clock f a + (b-a) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => simp
  | succ d ih =>
    have s := clock_step f (a+d)
    rw [← Nat.add_assoc]
    omega

private theorem clock_pause (f : Nat → Bool) (s : Nat)
    (pause : clock f s = clock f (s+1)) :
    35 ≤ s ∧ ∀ u, u < 36 → f (s-35+u) = false := by
  have paid : 36 * (visits f (s+1) + 1) ≤ clock f s := by
    rw [clock] at pause
    omega
  have early := (clock_bounds f (Nat.zero_le s)).2
  rw [clock] at early
  have late := (clock_bounds f (show s-35 ≤ s by omega)).2
  have cap := clock_cap f (s-35)
  refine ⟨by omega, fun u hu => ?_⟩
  exact visits_clear f (a:=s-35) (b:=s+1) (by omega) _ (by omega) (by omega)

def trace (x : Int → Bool) (s : Nat) := evol x s 0

private theorem reaches {x : Int → Bool} {h s : Nat}
    (black : evol x h = fun _ => true) (hs : s ≤ h) :
    evol (evol x s) (h-s) = fun _ => true := by
  rw [evol_add, show s+(h-s)=h by omega, black]

private theorem has_black {x : Int → Bool} {h : Nat}
    (black : evol x h = fun _ => true) : ∃ i, x i = true := by
  apply Classical.byContradiction
  intro no
  have eq : x = fun _ => false :=
    funext fun i => Bool.eq_false_iff.mpr (fun hi => no ⟨i,hi⟩)
  have last := congrFun black 0
  rw [eq, Rule30PeriodicPreimageDepth.whites_forever] at last
  contradiction

private theorem has_white {x : Int → Bool} {h : Nat} (pos : 0 < h)
    (black : evol x h = fun _ => true) : ∃ i, x i = false := by
  apply Classical.byContradiction
  intro no
  have eq : x = fun _ => true :=
    funext fun i => by cases e : x i with
    | true => rfl
    | false => exact (no ⟨i,e⟩).elim
  have last := congrFun black 0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [eq, show a.succ = 1+a by omega, ← evol_add] at last
  change evol (fun _ => false) a 0 = true at last
  rw [Rule30PeriodicPreimageDepth.whites_forever] at last
  contradiction

/-- A mark on at least one endpoint of each change suffices.
Examples include all black dates, all white dates and all flip dates. -/
def Covers (f g : Nat → Bool) (h : Nat) : Prop :=
  ∀ u, u+1 < h → g u = false → g (u+1) = false → f u = f (u+1)

private theorem quiet {f g : Nat → Bool} {h a n : Nat} (cover : Covers f g h)
    (fit : a+n ≤ h) (clear : ∀ u, u < n → g (a+u) = false) :
    ∀ u, u < n → f (a+u) = f a := by
  intro u hu
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [← Nat.add_assoc, ← cover (a+u) (by omega) (clear u (by omega))
       (by rw [Nat.add_assoc]; exact clear _ hu)]
    exact ih (by omega)

private theorem constant_marker {x : Int → Bool} {p : Nat} {b : Bool}
    (pos : 0 < p) (per : Period x p) (on : ∃ j, x j = true)
    (still : ∀ u, u < 36 → evol x u 0 = b) :
    ∃ i, IsolatedBlack (evol x 35) i := by
  cases b with
  | false => exact white_marker x p pos per on still
  | true =>
    have sh := black_shield x 0 2 17 (fun s hs => still _ (by omega))
    have early := sh 1 (by decide) (by decide)
    have late := sh 2 (by decide) (by decide)
    exact ⟨2,early.1,early.2,late.1⟩

private theorem constant_bound {x : Int → Bool} {p L h : Nat} {b : Bool}
    (pos : 0 < p) (per : Period x p) (fit : L ≤ h) (black : evol x h = fun _ => true)
    (still : ∀ u, u < L → evol x u 0 = b) : L ≤ 10*p+29 := by
  cases b with
  | false =>
    have lim := white_bound x p L h pos per fit (fun j => congrFun black j) still
    omega
  | true =>
    by_cases short : L ≤ 9
    · omega
    let z := fun i => evol x 9 (i+1)
    have id (s : Nat) (j : Int) : evol z s j = evol x (9+s) (j+1) := by
      rw [← evol_add]
      exact (evol_shift_all (x':=evol x 9) (x:=z) (d:=1) (fun _ => rfl) s j).symm
    have perp : Period z p := by
      intro j
      unfold z
      rw [show j + (p:Int) + 1 = j + 1 + (p:Int) by omega]
      exact evol_shift_all per 9 (j+1)
    have final (j : Int) : evol z (h-9) j = true := by
      rw [id, show 9+(h-9)=h by omega, black]
    have off (s : Nat) (hs : s < L-9) : evol z s 0 = false := by
      rw [id, Nat.add_comm 9 s]
      exact (nine_black x s 0 (fun i hi => still _ (by omega))).1
    have lim := white_bound z p (L-9) (h-9) pos perp (by omega) final off
    omega

private theorem pause_marker {x : Int → Bool} {g : Nat → Bool} {h s q : Nat}
    (cover : Covers (trace x) g h) (pos : 0 < q)
    (per : Period x q) (black : evol x h = fun _ => true) (fit : s < h)
    (pause : clock g s = clock g (s+1)) :
    ∃ i, IsolatedBlack (evol x s) i := by
  obtain ⟨hs,white⟩ := clock_pause _ _ pause
  have still := quiet cover (a:=s-35) (n:=36) (by omega) white
  have got := constant_marker (x:=evol x (s-35)) (b:=trace x (s-35)) pos (evol_shift_all per _)
    (has_black (reaches black (by omega))) (fun u hu => by rw [evol_add]; exact still u hu)
  rwa [evol_add, show s-35+35=s by omega] at got

/-- A small period for every row before the all-black image. -/
private theorem charged_period {x : Int → Bool} {h q : Nat} {g : Nat → Bool}
    (cover : Covers (trace x) g h) (pos : 0 < q)
    (per : Period x q) (black : evol x h = fun _ => true)
    (base : Period (evol x (h-1)) 3) :
    ∀ a, a < h → ∃ p : Nat, 0 < p ∧
      p ≤ 3 * 2 ^ (clock g h - clock g (a+1)) ∧ Period (evol x a) p := by
  let f := g
  have aux : ∀ n a : Nat, a+1+n=h → ∃ p : Nat, 0 < p ∧
      p ≤ 3 * 2 ^ (clock f h - clock f (a+1)) ∧ Period (evol x a) p := by
    intro n
    induction n with
    | zero =>
      intro a ha
      refine ⟨3,by decide, ?_, ?_⟩
      · simp [show a+1=h by omega]
      · rwa [show a=h-1 by omega]
    | succ n ih =>
      intro a ha
      obtain ⟨p,hp,cap,perP⟩ := ih (a+1) (by omega)
      have image : evol (evol x a) 1 = evol x (a+1) := evol_add x a 1
      have out : Period (evol (evol x a) 1) p := image.symm ▸ perP
      by_cases pause : clock f (a+1) = clock f (a+1+1)
      · obtain ⟨i,marker⟩ := pause_marker cover pos per black (s:=a+1) (by omega) pause
        rw [← image] at marker
        exact ⟨p,hp,by rwa [pause],marker_preserves_period hp out marker⟩
      · have inc := clock_step f (a+1)
        have fit := (clock_bounds f (show a+1+1 ≤ h by omega)).1
        have white := has_white (by omega : 0 < h-(a+1)) (reaches black (by omega))
        rw [← image] at white
        refine ⟨2*p,by omega,?_,period_predecessor hp out white⟩
        rw [show clock f h - clock f (a+1) = clock f h - clock f (a+1+1) + 1 by omega,
          Nat.pow_succ, ← Nat.mul_assoc]
        omega
  exact fun a ha => aux (h-(a+1)) a (by omega)

/-- Upper bounds on an ancestor's spatial period, observation time and
final slab radius, as functions of a proposed budget of marks. -/
def modulus (k : Nat) := 3 * 2 ^ (36 * (k+1))
def horizon (k : Nat) := (k+1) * (10 * modulus k + 30)
def radius (k : Nat) := 2 * modulus k * horizon k + 4 * modulus k

private theorem modulus_min (k : Nat) : 3 ≤ modulus k := by
  have h := Nat.two_pow_pos (36 * (k+1))
  unfold modulus
  omega

private theorem small_period {x : Int → Bool} {h q k : Nat} {g : Nat → Bool}
    (cover : Covers (trace x) g h) (pos : 0 < q)
    (per : Period x q) (black : evol x h = fun _ => true) (age : 0 < h)
    (base : Period (evol x (h-1)) 3)
    (few : visits g h ≤ k) :
    ∃ p : Nat, 0 < p ∧ p ≤ modulus k ∧ Period x p := by
  obtain ⟨p,hp,cap,perP⟩ := charged_period cover pos per black base 0 age
  refine ⟨p,hp,Nat.le_trans cap ?_,perP⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have bound := clock_cap g h
  omega

private theorem many_visits {x : Int → Bool} {h p k : Nat} {g : Nat → Bool}
    (cover : Covers (trace x) g h) (pos : 0 < p)
    (per : Period x p) (black : evol x h = fun _ => true) (cap : p ≤ modulus k) :
    ∀ n : Nat, n * (10 * modulus k + 30) ≤ h →
      n ≤ visits g (n * (10 * modulus k + 30)) := by
  let D := 10 * modulus k + 30
  intro n
  induction n with
  | zero => exact fun _ => Nat.zero_le _
  | succ n ih =>
    rw [Nat.succ_mul]
    intro fit
    have prev := ih (by omega)
    apply Nat.le_of_not_gt
    intro bad
    have clear := visits_clear g (a:=n*D) (b:=n*D+D) (by dsimp [D]; omega)
    have final := reaches black (s:=n*D) (by dsimp [D]; omega)
    have still := quiet cover (a:=n*D) (n:=D) (by dsimp [D]; omega)
      (fun u hu => clear _ (by omega) (by omega))
    have lim := constant_bound (x:=evol x (n*D)) (L:=D) (b:=trace x (n*D)) pos
      (evol_shift_all per _) (by dsimp [D]; omega) final
      (fun s hs => by rw [evol_add]; exact still s hs)
    dsimp [D] at lim
    omega

/-! The one-sided versions of the Kit's finite periodic lifts.
We only need the west endpoint at zero. Direct use of the inverse-window
lemma keeps the dependency list small. -/

open Rule30PeriodicPreimageDepth (modulo_read)
open Rule30InverseSpatialPeriod (period_predecessor_window)

private theorem three (x : Int → Bool) (j : Int)
    (out : ∀ i : Int, j+1 ≤ i → i ≤ j+3 → evol x 1 i = true) : x (j+3) = x j := by
  have a := out (j+1) (by omega) (by omega)
  have b := out (j+2) (by omega) (by omega)
  have c := out (j+3) (by omega) (by omega)
  rw [evol, show j+1-1 = j by omega, show j+1+1 = j+2 by omega] at a
  rw [evol, show j+2-1 = j+1 by omega, show j+2+1 = j+3 by omega] at b
  rw [evol, show j+3-1 = j+2 by omega, show j+3+1 = j+4 by omega] at c
  exact (by decide : ∀ u v w s t : Bool, Rule30Jen.rule u v w = true →
    Rule30Jen.rule v w s = true → Rule30Jen.rule w s t = true → s = u) _ _ _ _ _ a b c

private theorem last_period {x : Int → Bool} {h : Nat} (age : 0 < h)
    (black : evol x h = fun _ => true) : Period (evol x (h-1)) 3 := by
  intro j
  exact three _ j (fun i _ _ => by rw [evol_add, show h-1+1=h by omega, black])

private theorem extend_row (x y : Int → Bool) {r : Int} {p : Nat} (pos : 0 < p)
    (room : (p:Int) ≤ r) (per : Period y p)
    (same : ∀ j : Int, 0 ≤ j → j ≤ r → evol x 1 j = y j)
    (pre : ∀ j : Int, -1 ≤ j → j + p ≤ r → x (j+p) = x j) :
    ∃ z : Int → Bool, Period z p ∧ evol z 1 = y ∧
        ∀ j : Int, 0 ≤ j → j ≤ r → x j = z j := by
  let z := fun i : Int => x ((i+1) % p - 1)
  have pz : Period z p := by
    intro i
    dsimp [z]
    rw [show i+(p:Int)+1 = i+1+(p:Int) by omega, Int.add_emod_right]
  have matchAll : ∀ n : Nat, ∀ i : Int, i+1 = n → i ≤ r → x i = z i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i val hi
      by_cases low : i+1 < p
      · dsimp [z]
        rw [Int.emod_eq_of_lt (by omega) low, Int.add_sub_cancel]
      · have e := pre (i-p) (by omega) (by omega)
        have v := pz (i-p)
        rw [Int.sub_add_cancel] at e v
        rw [e, v]
        exact ih (n-p) (by omega) _ (by omega) (by omega)
  have agree (i : Int) (lo : -1 ≤ i) (hi : i ≤ r) : x i = z i :=
    matchAll (i+1).toNat _ (by omega) hi
  refine ⟨z, pz, ?_, fun j lo hi => agree _ (by omega) hi⟩
  have pe : Period (evol z 1) p := evol_shift_all pz 1
  funext j
  have lo := Int.emod_nonneg j (by omega : (p:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos j (by omega : 0 < (p:Int))
  rw [modulo_read pe j, modulo_read per j, ← same _ lo (by omega)]
  simp only [evol]
  rw [agree (_-1) (by omega) (by omega), agree _ (by omega) (by omega),
    agree (_+1) (by omega) (by omega)]

private theorem lift_black (x : Int → Bool) {r : Int} (room : 3 ≤ r)
    (black : ∀ j : Int, 0 ≤ j → j ≤ r → evol x 1 j = true) :
    ∃ z : Int → Bool, Period z 3 ∧ evol z 1 = (fun _ => true) ∧
        ∀ j : Int, 0 ≤ j → j ≤ r → x j = z j :=
  extend_row x _ (by decide) room (fun _ => rfl) black
    (fun j lo hi => three x j (fun i a b => black _ (by omega) (by omega)))

private theorem lift_mixed (x y : Int → Bool) {r : Int} {p : Nat}
    (pos : 0 < p) (room : 4*(p:Int) ≤ r) (per : Period y p) (white : ∃ i, y i = false)
    (same : ∀ j : Int, 0 ≤ j → j ≤ r → evol x 1 j = y j) :
    ∃ z : Int → Bool, Period z (2*p) ∧ evol z 1 = y ∧
        ∀ j : Int, 0 ≤ j → j ≤ r-2*(p:Int) → x j = z j := by
  obtain ⟨i,hi⟩ := white
  let m := r-2*(p:Int) - ((r-2*(p:Int)-i) % (p:Int))
  have bound : r-3*(p:Int) < m ∧ m ≤ r-2*(p:Int) := by
    have lo := Int.emod_nonneg (r-2*(p:Int)-i) (by omega : (p:Int) ≠ 0)
    have up := Int.emod_lt_of_pos (r-2*(p:Int)-i) (by omega : 0 < (p:Int))
    dsimp [m]
    omega
  have atM : evol x 1 m = false := by
    have id : m = i + ((r-2*(p:Int)-i) / (p:Int)) * (p:Int) := by
      have eq := Int.emod_add_ediv_mul (r-2*(p:Int)-i) (p:Int)
      dsimp [m]
      omega
    rw [same _ (by omega) (by omega), id, Rule30PeriodicPreimageDepth.shift_int per, hi]
  have equal (j : Int) (lo : -1 < j) (hi : j ≤ m+p) :
      evol x 1 (j+p) = evol x 1 j := by
    rw [same _ (by omega) (by omega), same _ (by omega) (by omega), per]
  have doubled : Period y (2*p) := by
    intro j
    rw [show j + ((2*p:Nat):Int) = j + (p:Int) + (p:Int) by omega, per, per]
  apply extend_row x y (by omega) (by omega) doubled (fun j a b => same _ a (by omega))
  intro j a b
  rw [show j + ((2*p:Nat):Int) = j + 2*(p:Int) by omega]
  exact period_predecessor_window pos equal atM _ a (by omega)

private theorem inherit_cover {f v g : Nat → Bool} {a h : Nat}
    (cover : Covers f g (a+h)) (same : ∀ u, u < h → f (a+u) = v u) :
    Covers v (fun u => g (a+u)) h := by
  intro u fit l r
  rw [← same u (by omega), ← same (u+1) fit, ← Nat.add_assoc]
  exact cover _ (by omega) l (by rwa [Nat.add_assoc])

private theorem history_cap {x y : Int → Bool} {g : Nat → Bool} {k h H q : Nat}
    (cover : Covers (trace x) g H) (few : visits g H ≤ k)
    (age : 0 < h) (fit : h ≤ H) (black : evol y h = fun _ => true)
    (pos : 0 < q) (per : Period y q)
    (same : ∀ u, u < h → trace x (H-h+u) = trace y u) :
    h < horizon k ∧ ∃ p : Nat, 0 < p ∧ p ≤ modulus k ∧ Period y p := by
  have sub : Covers (trace y) (fun s => g (H-h+s)) h :=
    inherit_cover (by rwa [show H-h+h=H by omega]) same
  have mass := visits_suffix g (fun s => g (H-h+s)) (H-h) h (fun s _ => rfl)
  rw [show H-h+h=H by omega] at mass
  obtain ⟨p,hp,cap,period⟩ :=
    small_period sub pos per black age (last_period age black) (Nat.le_trans mass few)
  refine ⟨?_,p,hp,cap,period⟩
  apply Nat.lt_of_not_ge
  intro room
  have min := many_visits sub hp period black cap (k+1) room
  exact Nat.not_succ_le_self k (Nat.le_trans min
    (Nat.le_trans (visits_mono _ room) (Nat.le_trans mass few)))

private theorem rewind {x : Int → Bool} {g : Nat → Bool} {k H : Nat} {r : Int}
    (cover : Covers (trace x) g H) (few : visits g H ≤ k)
    (room : ((2 * modulus k * H + 4 * modulus k : Nat):Int) ≤ r)
    (black : ∀ j : Int, 0 ≤ j → j ≤ r → evol x H j = true) :
    ∀ h, 0 < h → h ≤ H →
      ∃ (y : Int → Bool) (q : Nat), 0 < q ∧ Period y q ∧ evol y h = (fun _ => true) ∧
      (∀ j : Int, 0 ≤ j → j ≤ r-((2 * modulus k * h : Nat):Int) →
        evol x (H-h) j = y j) ∧
      ∀ u, u < h → trace x (H-h+u) = trace y u := by
  intro h
  induction h with
  | zero => omega
  | succ h ih =>
    intro age fit
    have min := modulus_min k
    have paid := Nat.mul_le_mul_left (2 * modulus k) fit
    rw [Nat.mul_succ] at paid
    by_cases first : h = 0
    · subst h
      have seg (j : Int) (lo : 0 ≤ j) (hi : j ≤ r) :
          evol (evol x (H-1)) 1 j = true := by
        rw [evol_add, show H-1+1=H by omega]
        exact black j lo hi
      obtain ⟨z,per,out,agree⟩ := lift_black _ (by omega) seg
      refine ⟨z,3,by decide,per,out,(fun j lo hi => agree _ lo (by omega)),?_⟩
      intro u hu
      have : u=0 := by omega
      subst u
      exact agree 0 (by omega) (by omega)
    · obtain ⟨y,q,pos,per,out,agree,hist⟩ := ih (by omega) (by omega)
      obtain ⟨_,p,hp,cap,small⟩ :=
        history_cap cover few (by omega) (by omega) out pos per hist
      let w := evol x (H-(h+1))
      have image : evol w 1 = evol x (H-h) := by
        unfold w
        rw [evol_add, show H-(h+1)+1=H-h by omega]
      have len : 4*(p:Int) ≤ r-((2 * modulus k * h : Nat):Int) := by omega
      obtain ⟨z,pz,lift,base⟩ := lift_mixed w y hp len small (has_white (by omega) out)
        (fun j lo hi => by rw [image]; exact agree j lo hi)
      have reach : evol z (h+1) = (fun _ => true) := by
        rw [show h+1 = 1+h by omega, ← evol_add, lift, out]
      refine ⟨z,2*p,by omega,pz,reach,?_,?_⟩
      · intro j lo hi
        rw [Nat.mul_succ] at hi
        exact base _ lo (by omega)
      · intro u hu
        cases u with
        | zero => exact base 0 (by omega) (by omega)
        | succ u =>
          unfold trace
          rw [show H-(h+1)+(u+1) = H-h+u by omega, show u+1=1+u by omega,
            ← evol_add z 1 u, lift]
          exact hist u (by omega)

/-- A solid horizontal run at the final time forces many black dates,
white dates and changes at its first site in the preceding time window.
The initial full-line row is arbitrary. No period is assumed. -/
theorem slab_history (x : Int → Bool) (k : Nat) (g : Nat → Bool)
    (cover : Covers (trace x) g (horizon k))
    (black : ∀ j : Int, 0 ≤ j → j ≤ (radius k:Int) → evol x (horizon k) j = true) :
    k < visits g (horizon k) := by
  apply Nat.lt_of_not_ge
  intro few
  have pos : 0 < horizon k := Nat.mul_pos (by omega) (by omega)
  obtain ⟨y,q,hq,per,out,_,hist⟩ :=
    rewind cover few (k:=k) (Int.le_refl _) black (horizon k) pos (Nat.le_refl _)
  exact Nat.lt_irrefl _ (history_cap cover few pos (Nat.le_refl _) out hq per hist).1

open Rule30RunBound (change flips flips_le_dual_counts bound_of_witness)

private theorem visits_period {g : Nat → Bool} {T P : Nat}
    (per : ∀ t, T ≤ t → g (t+P) = g t) (a : Nat) (ha : T ≤ a) :
    visits (fun s => g (a+s)) P = visits (fun s => g (T+s)) P := by
  have slide (u : Nat) (hu : T ≤ u) :
      visits (fun s => g (u+1+s)) P = visits (fun s => g (u+s)) P := by
    have eq := @visits_step (fun s => g (u+s)) P
    rw [per u hu] at eq
    unfold visits at eq
    rw [Nat.add_comm P 1, List.range_add, List.countP_append, List.countP_map] at eq
    cases b : g u <;> simp [List.range_succ, Function.comp_def, b] at eq <;>
      simpa [visits, Nat.add_assoc, Nat.add_comm 1] using eq
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, slide _ (by omega), ih (by omega)]

private theorem eastern_witness {g : Nat → Bool} {T P k : Nat}
    (per : ∀ t, T ≤ t → g (t+P) = g t)
    (cover : ∀ u, T ≤ u → g u = false → g (u+1) = false → center u = center (u+1))
    (few : visits (fun s => g (T+s)) P ≤ k)
    (long : horizon k ≤ P) :
    ∀ t, T+horizon k ≤ t → center t = true →
      ∃ j : Nat, 1 ≤ j ∧ j ≤ radius k ∧ cell t j = false := by
  intro t ht on
  let a := t-horizon k
  let x := evol seed a
  have id (s : Nat) : trace x s = center (a+s) := by
    unfold trace x
    rw [evol_add, evol_seed]
    rfl
  have late : T ≤ a := by dsimp [a]; omega
  have marks : Covers (trace x) (fun s => g (a+s)) (horizon k) := by
    intro u _ lo hi
    rw [id, id, ← Nat.add_assoc]
    exact cover _ (by omega) lo (by rw [Nat.add_assoc]; exact hi)
  have cap := visits_mono (fun s => g (a+s)) long
  rw [visits_period per a late] at cap
  apply Classical.byContradiction
  intro no
  have solid (j : Int) (lo : 0 ≤ j) (hi : j ≤ (radius k:Int)) :
      evol x (horizon k) j = true := by
    unfold x
    rw [evol_add, show a+horizon k=t by dsimp [a]; omega, evol_seed]
    by_cases b : j = 0
    · subst j
      exact on
    cases bit : cell t j with
    | true => rfl
    | false => exact (no ⟨j.toNat,by omega,by omega,by rwa [Int.toNat_of_nonneg lo]⟩).elim
  exact Nat.not_lt_of_ge (Nat.le_trans cap few) (slab_history x k _ marks solid)

/-- A compact explicit bound using any periodic marking which covers
all changes. The period need not be minimal. -/
theorem period_of_marks {g : Nat → Bool} {T P k : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (marked : ∀ t, T ≤ t → g (t+P) = g t)
    (cover : ∀ u, T ≤ u → g u = false → g (u+1) = false → center u = center (u+1))
    (few : visits (fun s => g (T+s)) P ≤ k) :
    P ≤ (radius k + 2) * 8 ^ flips center T P := by
  by_cases long : horizon k ≤ P
  · exact bound_of_witness hp per (Nat.le_refl _) (eastern_witness marked cover few long)
  have lower := modulus_min k
  have hi : horizon k ≤ 2 * modulus k * horizon k :=
    Nat.le_mul_of_pos_left _ (by omega)
  have lim : P ≤ radius k + 2 := by unfold radius; omega
  exact Nat.le_trans lim (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

private theorem size_bound (k : Nat) :
    radius k + 2 ≤ 2 ^ (73*k+81) := by
  let M := modulus k
  have min : 3 ≤ M := modulus_min k
  have lim : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have upper : horizon k ≤ 2^k * (20*M) :=
    Nat.mul_le_mul lim (show 10*M+30 ≤ 20*M by omega)
  have scale := Nat.mul_le_mul_left (2*M) upper
  have enough : M ≤ M * M * 2^k :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have eql : 2*M * (2^k * (20*M)) = 40 * (M*M*2^k) := by
    rw [show 40 = 2*20 by decide]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  rw [eql] at scale
  have cap : radius k + 2 ≤ 46 * (M*M*2^k) := by
    change 2*M*horizon k+4*M+2 ≤ _
    omega
  have e : 46 * (M*M*2^k) = 414 * (2^(36*(k+1)) * 2^(36*(k+1)) * 2^k) := by
    dsimp [M, modulus]
    rw [show 414 = 46*3*3 by decide]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  rw [e, ← Nat.pow_add, ← Nat.pow_add] at cap
  rw [show 73*k+81 = 9+(36*(k+1)+36*(k+1)+k) by omega, Nat.pow_add 2 9]
  exact Nat.le_trans cap (Nat.mul_le_mul_right _ (by decide))

theorem dyadic_of_marks {g : Nat → Bool} {T P k : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (marked : ∀ t, T ≤ t → g (t+P) = g t)
    (cover : ∀ u, T ≤ u → g u = false → g (u+1) = false → center u = center (u+1))
    (few : visits (fun s => g (T+s)) P ≤ k) :
    P ≤ 2 ^ (73*k + 81 + 3 * flips center T P) := by
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.le_trans (period_of_marks hp per marked cover few)
    (Nat.mul_le_mul_right _ (size_bound k))

private theorem count_center (a n : Nat) :
    visits (fun s => center (a+s)) n = blackCount (a+n) - blackCount a := by
  unfold blackCount
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.range_add,
    List.countP_append, List.countP_map, Nat.add_sub_cancel_left]
  rfl

/-- Single-exponential cap in the number of black dates, for every
onset, any placement of the black dates and any positive period. -/
theorem period_by_black {T P K : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (few : blackCount (T+P) - blackCount T ≤ K) : P ≤ 2 ^ (79*K + 81) := by
  have size := dyadic_of_marks (g:=center) (k:=K) hp per per
    (fun _ _ l r => l.trans r.symm) (by rwa [count_center])
  have cap := (flips_le_dual_counts per).1
  exact Nat.le_trans size (Nat.pow_le_pow_right (by decide) (by omega))

/-- Single-exponential cap in the number of changes of color in a
cyclic period, even when both colors are frequent. -/
theorem period_by_changes {T P R : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (few : flips center T P ≤ R) : P ≤ 2 ^ (76*R + 81) := by
  have marked (u : Nat) (hu : T ≤ u) : change center (u+P) = change center u := by
    rw [change, change, show u+P+1=u+1+P by omega, per u hu, per _ (by omega)]
  have cover (u : Nat) (_ : T ≤ u) (l : change center u = false)
      (_ : change center (u+1) = false) : center u = center (u+1) := by
    unfold change at l
    cases a : center u <;> cases b : center (u+1) <;> simp_all
  have size := dyadic_of_marks (k:=R) hp per marked cover few
  exact Nat.le_trans size (Nat.pow_le_pow_right (by decide) (by omega))

end Ruliology.CellularAutomata.Rule30MarkedPeriods
