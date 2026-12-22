module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions
public import Ruliology.CellularAutomata.Rule30PrizeHierarchy

/-!
# A finite clock, a deadline reduction and a window barrier for the 001 skeleton

Under a white boundary, the period-three skeleton asks column `-1` to read
`(0, *, 1)`. The middle reading of each triple is free. If those readings have
period `p` on a prefix of length `h`, the full prefix has period `3p`.
For a start with last black depth `m`, `Rule30ZeroBoundary.jen_clock` then gives
`h + 1 ≤ m + 6p` (`free_clock_001`).

`Rule30EtherThreeSkeleton` reports a C check through width 70 at all three
offsets. To prove `C3s001` it would suffice to prove any width-dependent
deadline at offset zero, by restarting at an aligned time (`C3s001_of_deadline`).
For each width and horizon this is equivalent to finding a black cell beyond
the width in every reconstructed prefix (`deadline_iff_black`).

`window_barrier_001` shows a limitation of periodic-window bounds. One infinite
head satisfies the skeleton, avoids all the complemented gate words and has
`n + 1 ≤ 2P + 108` on every window of length `n` and period `P > 0`. Thus it
passes every numerical Jen window test with width parameter at least 108.
Yet no finitely supported start realizes it. The construction encodes a limit
of shifts of Thue–Morse and separates it from each finite start in turn.

`C3s001` and exclusion of eventual `001` remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PhaseClock001

open Rule30Jen Rule30EtherThree Rule30ZeroBoundary
open Rule30PeriodThreeEntry
open Rule30PeriodThreeDecoderCollisions (streamFromFree)
open Rule30PrizeHierarchy (thueMorse thueMorse_two_mul thueMorse_two_mul_add_one)

/-- The first `h` readings of `a` have the skeleton pattern, starting at phase zero. -/
def Phase001 (a : Nat → Bool) (h : Nat) : Prop :=
  ∀ t, t < h → fits3 colPattern001s (t % 3) (a t) = true

/-- A period of the free readings bounds the duration of a fitting prefix. -/
theorem free_clock_001 {L : Nat → Bool} {m h p : Nat}
    (hm : 1 ≤ m) (edge : L m = true) (fin : ∀ d, m < d → L d = false)
    (pat : Phase001 (fun t => zrow L t 1) h) (hp : 0 < p)
    (free : ∀ j, 3 * (j + p) + 1 < h →
      zrow L (3 * (j + p) + 1) 1 = zrow L (3 * j + 1) 1) :
    h + 1 ≤ m + 6 * p := by
  by_cases hh : h = 0
  · omega
  have per : ∀ t, 0 ≤ t → t + 3 * p ≤ 0 + (h - 1) →
      zrow L (t + 3 * p) 1 = zrow L t 1 := by
    intro t _ ht
    by_cases h1 : t % 3 = 1
    · have eq := free (t / 3) (by omega)
      rw [show 3 * (t / 3 + p) + 1 = t + 3 * p by omega,
          show 3 * (t / 3) + 1 = t by omega] at eq
      exact eq
    · have a := pat t (by omega)
      have b := pat (t + 3 * p) (by omega)
      rw [fits3_001s] at a b
      rw [show (t + 3 * p) % 3 = t % 3 by omega] at b
      rcases (show t % 3 = 0 ∨ t % 3 = 2 by omega) with hz | hz
      · simp [hz] at a b
        exact b.trans a.symm
      · simp [hz] at a b
        exact b.trans a.symm
  have bound := jen_clock hm edge fin (T := 0) (ℓ := h - 1) (P := 3 * p) (by omega) per
  omega

/-! ### Deadlines and reconstruction -/

/-- No start white beyond depth `M` fits the first `h` ticks. -/
def Deadline001 (M h : Nat) : Prop :=
  ∀ L : Nat → Bool, (∀ d, M < d → L d = false) →
    ¬ Phase001 (fun t => zrow L t 1) h

/-- Only the first `h` depths of the inverse row matter for a deadline at `h`. -/
theorem deadline_iff_black (M h : Nat) :
    Deadline001 M h ↔ ∀ a : Nat → Bool, Phase001 a h →
      ∃ d, M < d ∧ d ≤ h ∧ lam a d = true := by
  constructor
  · intro fail a pat
    apply Classical.byContradiction
    intro miss
    let L := fun d => if d ≤ M then lam a d else false
    have fin : ∀ d, M < d → L d = false := by
      intro d hd
      exact if_neg (by omega : ¬ d ≤ M)
    apply fail L fin
    intro t ht
    have eq : zrow L t 1 = zrow (lam a) t 1 := by
      apply zrow_light_cone
      intro i _ hi
      unfold L
      split
      · rfl
      · cases hb : lam a i with
        | false => rfl
        | true => exact (miss ⟨i, by omega, by omega, hb⟩).elim
    show fits3 colPattern001s (t % 3) (zrow L t 1) = true
    rw [eq, (realization a).1 t]
    exact pat t ht
  · intro hit L fin pat
    obtain ⟨d, lo, _, black⟩ := hit (fun t => zrow L t 1) pat
    have e := history_eq_recon L d 0
    rw [zrow_zero_of_pos L (by omega : 1 ≤ d), fin d lo] at e
    exact Bool.false_ne_true (e.trans black)

/-- Any deadline at phase zero excludes a fitting tail, by restarting at `3*K`. -/
theorem C3s001_of_deadline (D : Nat → Nat) (fail : ∀ M, Deadline001 M (D M)) :
    C3s001 := by
  rintro s ⟨M, hs⟩ ⟨K, fits⟩
  let c : Nat → Bool := fun _ => false
  let y := Rule30DrivenLeft.L c s (3 * K)
  let row := fun d : Nat => y (-(d : Int))
  have fin : ∀ d, M + 3 * K < d → row d = false := by
    intro d hd
    exact L_eq_false_of_lt c s M hs (3 * K) (-(d : Int)) (by omega)
  apply fail (M + 3 * K) row fin
  intro t _
  have hx := fits (3 * K + t) (by omega)
  rw [show (3 * K + t) % 3 = t % 3 by omega] at hx
  have eq : Rule30DrivenLeft.L c s (3 * K + t) (-1) = zrow row t 1 :=
    (Rule30DrivenLeft.L_add c s (3 * K) t (-1) (by decide)).trans
      (L_eq_zrow y t 1 (by decide))
  show fits3 colPattern001s (t % 3) (zrow row t 1) = true
  rw [← eq]
  exact hx

/-- An aligned deadline at every width rules out an eventual `001` center. -/
theorem not_eventually_001_of_deadline (D : Nat → Nat) (fail : ∀ M, Deadline001 M (D M)) :
    ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T) :=
  not_eventually_001_of_C3s (C3s001_of_deadline D fail)

/-! ### Thue–Morse factors

An overlap of period r is a factor of length 2r+1 with that period.
An even period halves on taking alternate symbols. For odd period,
one of each pair of corresponding adjacent pairs starts at an even index.
-/

/-- No factor of length `2*r+1` has positive period `r`. -/
def OverlapFree (b : Nat → Bool) : Prop :=
  ∀ s r : Nat, 0 < r → ¬ ∀ i : Nat, i ≤ r → b (s + i + r) = b (s + i)

private theorem even_pair (n : Nat) (he : n % 2 = 0) :
    thueMorse (n + 1) = !thueMorse n := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk, thueMorse_two_mul_add_one, thueMorse_two_mul]

/-- Every length-`2*r+1` Thue–Morse factor breaks period `r > 0`. -/
theorem thueMorse_overlap_free : OverlapFree thueMorse := by
  intro s r
  induction r using Nat.strongRecOn generalizing s with
  | ind r ih =>
    intro hr rep
    rcases Nat.mod_two_eq_zero_or_one r with he | ho
    · apply ih (r / 2) (by omega) (s / 2) (by omega)
      intro i hi
      have e := rep (2 * i) (by omega)
      rcases Nat.mod_two_eq_zero_or_one s with hs | hs
      · rw [show s + 2 * i + r = 2 * (s / 2 + i + r / 2) by omega,
            show s + 2 * i = 2 * (s / 2 + i) by omega,
            thueMorse_two_mul, thueMorse_two_mul] at e
        exact e
      · rw [show s + 2 * i + r = 2 * (s / 2 + i + r / 2) + 1 by omega,
            show s + 2 * i = 2 * (s / 2 + i) + 1 by omega,
            thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at e
        simpa only [Bool.not_not] using congrArg (fun z : Bool => !z) e
    · have flip (i : Nat) (hi : i < r) :
          thueMorse (s + (i + 1)) = !thueMorse (s + i) := by
        by_cases even : (s + i) % 2 = 0
        · rw [← Nat.add_assoc]
          exact even_pair (s + i) even
        · rw [← rep (i + 1) (by omega), ← rep i (by omega),
              show s + (i + 1) + r = s + i + r + 1 by omega]
          exact even_pair (s + i + r) (by omega)
      have alt : ∀ i, i ≤ r → thueMorse (s + i) =
          if i % 2 = 0 then thueMorse s else !thueMorse s := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i prev =>
          intro hi
          rw [flip i (by omega), prev (by omega)]
          rcases Nat.mod_two_eq_zero_or_one i with h | h
          · rw [if_pos h, if_neg (by omega : ¬ (i + 1) % 2 = 0)]
          · rw [if_neg (by omega : ¬ i % 2 = 0), if_pos (by omega : (i + 1) % 2 = 0),
                Bool.not_not]
      have e := alt r (by omega)
      have same := rep 0 (by omega)
      rw [Nat.add_zero] at same
      rw [same, if_neg (by omega : ¬ r % 2 = 0)] at e
      cases h : thueMorse s <;> simp [h] at e

/-- Each Thue–Morse prefix has a second occurrence at a positive displacement. -/
private theorem repeated_prefix (n : Nat) :
    ∃ d : Nat, 0 < d ∧ ∀ i, i ≤ n → thueMorse (d + i) = thueMorse i := by
  induction n with
  | zero =>
    refine ⟨3, by decide, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    decide
  | succ n ih =>
    obtain ⟨d, hd, eq⟩ := ih
    refine ⟨2 * d, by omega, ?_⟩
    intro i hi
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · obtain ⟨k, hk⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
      rw [hk, show 2 * d + 2 * k = 2 * (d + k) by omega, thueMorse_two_mul,
          thueMorse_two_mul, eq k (by omega)]
    · obtain ⟨k, hk⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
      rw [hk, show 2 * d + (2 * k + 1) = 2 * (d + k) + 1 by omega, thueMorse_two_mul_add_one,
          thueMorse_two_mul_add_one, eq k (by omega)]

/-! ### Separating the head from all finite rows

A pair (s,n) specifies the first n symbols of the shift by s. Extend that
factor to disagree with one prescribed stream. Taking nested factors gives
a stream with only Thue–Morse factors that differs from every stream on a list
indexed by the natural numbers.
-/

private def ExtendsAway (f : Nat → Bool) (x y : Nat × Nat) : Prop :=
  x.2 < y.2 ∧
  (∀ i, i < x.2 → thueMorse (y.1 + i) = thueMorse (x.1 + i)) ∧
  ∃ i, i < y.2 ∧ thueMorse (y.1 + i) ≠ f i

private theorem extend_away (f : Nat → Bool) (x : Nat × Nat) :
    ∃ y, ExtendsAway f x y := by
  obtain ⟨d, hd, copy⟩ := repeated_prefix (x.1 + x.2)
  have diff : ∃ i, i ≤ d ∧ thueMorse (x.1 + i + d) ≠ thueMorse (x.1 + i) := by
    apply Classical.byContradiction
    intro no
    apply thueMorse_overlap_free x.1 d hd
    intro i hi
    exact Classical.byContradiction (fun ne => no ⟨i, hi, ne⟩)
  obtain ⟨i, hi, ne⟩ := diff
  by_cases e : thueMorse (x.1 + i) = f i
  · refine ⟨(d + x.1, x.2 + d + 1), ?_⟩
    change x.2 < x.2 + d + 1 ∧ (∀ j, j < x.2 →
      thueMorse (d + x.1 + j) = thueMorse (x.1 + j)) ∧
      ∃ j, j < x.2 + d + 1 ∧ thueMorse (d + x.1 + j) ≠ f j
    refine ⟨by omega, ?_, i, by omega, ?_⟩
    · intro j hj
      rw [Nat.add_assoc]
      exact copy (x.1 + j) (by omega)
    · rw [show d + x.1 + i = x.1 + i + d by omega, ← e]
      exact ne
  · refine ⟨(x.1, x.2 + d + 1), ?_⟩
    exact ⟨show x.2 < x.2 + d + 1 by omega, fun _ _ => rfl, i,
      show i < x.2 + d + 1 by omega, e⟩

private theorem nested_limit (x : Nat → Nat × Nat)
    (grow : ∀ n, (x n).2 < (x (n + 1)).2)
    (copy : ∀ n i, i < (x n).2 → thueMorse ((x (n + 1)).1 + i) = thueMorse ((x n).1 + i)) :
    ∃ b : Nat → Bool, OverlapFree b ∧
      ∀ n i, i < (x n).2 → b i = thueMorse ((x n).1 + i) := by
  have large : ∀ n, n ≤ (x n).2 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (grow n)
  have later (n i : Nat) (hi : i < (x n).2) : ∀ j,
      i < (x (n + j)).2 ∧ thueMorse ((x (n + j)).1 + i) = thueMorse ((x n).1 + i) := by
    intro j
    induction j with
    | zero => exact ⟨hi, rfl⟩
    | succ j ih =>
      exact ⟨Nat.lt_trans ih.1 (grow (n + j)), (copy (n + j) i ih.1).trans ih.2⟩
  let b := fun i => thueMorse ((x (i + 1)).1 + i)
  have agree (n i : Nat) (hi : i < (x n).2) : b i = thueMorse ((x n).1 + i) := by
    have e := (later n i hi (i + 1)).2
    have f := (later (i + 1) i (large (i + 1)) n).2
    rw [Nat.add_comm (i + 1) n] at f
    exact f.symm.trans e
  refine ⟨b, ?_, agree⟩
  intro s r hr rep
  let k := s + 2 * r + 1
  have len : s + 2 * r + 1 ≤ (x k).2 := large k
  apply thueMorse_overlap_free ((x k).1 + s) r hr
  intro i hi
  have e := rep i hi
  rw [agree k (s + i + r) (by omega), agree k (s + i) (by omega)] at e
  simpa only [Nat.add_assoc] using e

private theorem avoid_list (f : Nat → Nat → Bool) :
    ∃ b : Nat → Bool, OverlapFree b ∧ ∀ n, ∃ i, b i ≠ f n i := by
  let x : Nat → Nat × Nat := Nat.rec (motive := fun _ => Nat × Nat)
    (0, 0) (fun n z => Classical.choose (extend_away (f n) z))
  have step (n : Nat) : ExtendsAway (f n) (x n) (x (n + 1)) :=
    Classical.choose_spec (extend_away (f n) (x n))
  obtain ⟨b, good, agree⟩ := nested_limit x (fun n => (step n).1) (fun n => (step n).2.1)
  refine ⟨b, good, ?_⟩
  intro n
  obtain ⟨i, hi, ne⟩ := (step n).2.2
  exact ⟨i, fun e => ne ((agree (n + 1) i hi).symm.trans e)⟩

/-! ### The two gate blocks

Bits are read in time order, starting at index zero. The blocks
`001111100111001111` and `001111100111100111` have a common marker
`0011111` at index zero and carry the input bit at index 12.
The marker and the longest forbidden word both fit across two blocks.
-/

/-- Bit `i < 18` of the gate block for the source bit `b`. -/
def blockBit (b : Bool) (i : Nat) : Bool :=
  if i = 12 then b else if i = 14 then !b else
    decide ((2 ≤ i ∧ i ≤ 6) ∨ (9 ≤ i ∧ i ≤ 11) ∨ 15 ≤ i)

private def seam (b c : Bool) (i : Nat) : Bool :=
  if i < 18 then blockBit b i else blockBit c (i - 18)

/-- Concatenate the length-18 blocks to obtain the free readings. -/
def tape (b : Nat → Bool) (j : Nat) : Bool :=
  blockBit (b (j / 18)) (j % 18)

private theorem tape_seam (b : Nat → Bool) (j i : Nat) (hi : i < 8) :
    tape b (j + i) = seam (b (j / 18)) (b (j / 18 + 1)) (j % 18 + i) := by
  unfold tape seam
  split
  · rw [show (j + i) / 18 = j / 18 by omega, show (j + i) % 18 = j % 18 + i by omega]
  · rw [show (j + i) / 18 = j / 18 + 1 by omega, show (j + i) % 18 = j % 18 + i - 18 by omega]

private theorem seam_marker : ∀ b c : Bool, ∀ r : Fin 18,
    (∀ i : Nat, i < 7 → seam b c (r.val + i) = decide (2 ≤ i)) ↔ r.val = 0 := by
  decide +kernel

private theorem tape_marker (b : Nat → Bool) (j : Nat) :
    (∀ i : Nat, i < 7 → tape b (j + i) = decide (2 ≤ i)) ↔ j % 18 = 0 := by
  have e := seam_marker (b (j / 18)) (b (j / 18 + 1)) ⟨j % 18, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro mark
    apply e.mp
    intro i hi
    exact (tape_seam b j i (by omega)).symm.trans (mark i hi)
  · intro hz i hi
    exact (tape_seam b j i (by omega)).trans (e.mpr hz i hi)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem seam_avoids : ∀ b c : Bool, ∀ r : Fin 18, ∀ v ∈ words001,
    ¬ ∀ i : Nat, i < v.length → seam b c (r.val + i) = !v.getD i false := by
  decide +kernel

private theorem tape_avoids (b : Nat → Bool) (j : Nat) (v : List Bool) (hv : v ∈ words001) :
    ¬ ∀ i : Nat, i < v.length → tape b (j + i) = !v.getD i false := by
  have small : ∀ w ∈ words001, w.length ≤ 8 := by decide
  have len := small v hv
  intro hit
  apply seam_avoids (b (j / 18)) (b (j / 18 + 1)) ⟨j % 18, Nat.mod_lt _ (by decide)⟩ v hv
  intro i hi
  exact (tape_seam b j i (by omega)).symm.trans (hit i hi)

private theorem tape_read (b : Nat → Bool) (j : Nat) :
    tape b (18 * j + 12) = b j := by
  unfold tape
  rw [show (18 * j + 12) / 18 = j by omega, show (18 * j + 12) % 18 = 12 by omega] <;> rfl

private theorem head_free_bit (u : Nat → Bool) (j : Nat) :
    streamFromFree u (3 * j + 1) = u j := by
  unfold streamFromFree
  rw [if_pos (by omega : (3 * j + 1) % 3 = 1), show (3 * j + 1) / 3 = j by omega]

private theorem head_fits (u : Nat → Bool) (t : Nat) :
    fits3 colPattern001s (t % 3) (streamFromFree u t) = true := by
  rw [fits3_001s]
  unfold streamFromFree
  rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with hz | hz | hz <;> simp [hz]

private theorem head_avoids (b : Nat → Bool) :
    Free words001 1 (streamFromFree (tape b)) 0 := by
  intro k _ hk v hv hit
  apply tape_avoids b (k / 3) v hv
  intro i hi
  have e := hit i hi
  rw [show k + 3 * i = 3 * (k / 3 + i) + 1 by omega, head_free_bit] at e
  exact e

private theorem head_read (b : Nat → Bool) (j : Nat) :
    streamFromFree (tape b) (54 * j + 37) = b j := by
  rw [show 54 * j + 37 = 3 * (18 * j + 12) + 1 by omega, head_free_bit, tape_read]

/-! ### Periodic windows -/

/-- A uniform upper bound on the length of every periodic window, at every onset. -/
def WindowBound001 (a : Nat → Bool) : Prop :=
  ∀ T n P : Nat, 0 < P →
    (∀ t, T ≤ t → t + P < T + n → a (t + P) = a t) → n + 1 ≤ 2 * P + 108

/-- A period in a long window preserves the two fixed phases. -/
private theorem phase_align (u : Nat → Bool) (T n P : Nat) (long : 2 * P + 108 ≤ n)
    (per : ∀ t, T ≤ t → t + P < T + n → streamFromFree u (t + P) = streamFromFree u t) :
    P % 3 = 0 := by
  rcases (show P % 3 = 0 ∨ P % 3 = 1 ∨ P % 3 = 2 by omega) with hz | hz | hz
  · exact hz
  · let t := 3 * (T / 3) + 2
    have e := per t (by unfold t; omega) (by unfold t; omega)
    have h0 : (t + P) % 3 = 0 := by unfold t; omega
    have h2 : t % 3 = 2 := by unfold t; omega
    simp [streamFromFree, h0, h2] at e
  · let t := 3 * (T / 3 + 1)
    have e := per t (by unfold t; omega) (by unfold t; omega)
    have h2 : (t + P) % 3 = 2 := by unfold t; omega
    have h0 : t % 3 = 0 := by unfold t; omega
    simp [streamFromFree, h0, h2] at e

/-- A marker in the window reappears one period later, at a block start. -/
private theorem block_align (b : Nat → Bool) (T n P : Nat) (long : 2 * P + 108 ≤ n)
    (per : ∀ t, T ≤ t → t + P < T + n →
      streamFromFree (tape b) (t + P) = streamFromFree (tape b) t) :
    P % 54 = 0 := by
  have hp := phase_align (tape b) T n P long per
  let k := (T + 53) / 54
  have lo : T ≤ 54 * k := by unfold k; omega
  have hi : 54 * k ≤ T + 53 := by unfold k; omega
  have mark := (tape_marker b (18 * k)).mpr (by omega)
  have again : (18 * k + P / 3) % 18 = 0 := by
    apply (tape_marker b (18 * k + P / 3)).mp
    intro i hi'
    have e := per (3 * (18 * k + i) + 1) (by omega) (by omega)
    rw [show 3 * (18 * k + i) + 1 + P = 3 * (18 * k + P / 3 + i) + 1 by omega,
        head_free_bit, head_free_bit] at e
    exact e.trans (mark i hi')
  omega

/-- Once a period aligns blocks, the input bits would have an overlap. -/
private theorem head_window (b : Nat → Bool) (good : OverlapFree b) :
    WindowBound001 (streamFromFree (tape b)) := by
  intro T n P hp per
  apply Nat.le_of_not_lt
  intro bad
  have long : 2 * P + 108 ≤ n := by omega
  have aligned := block_align b T n P long per
  let k := (T + 53) / 54
  have lo : T ≤ 54 * k := by unfold k; omega
  have hi : 54 * k ≤ T + 53 := by unfold k; omega
  apply good k (P / 54) (by omega)
  intro i hi'
  have e := per (54 * (k + i) + 37) (by omega) (by omega)
  rw [show 54 * (k + i) + 37 + P = 54 * (k + i + P / 54) + 37 by omega, head_read, head_read] at e
  exact e

/-- The direct encoding of Thue–Morse meets the three tests on the head. -/
theorem thueMorse_head_001 :
    let a := streamFromFree (tape thueMorse)
    (∀ t, fits3 colPattern001s (t % 3) (a t) = true) ∧
    Free words001 1 a 0 ∧ WindowBound001 a :=
  ⟨head_fits (tape thueMorse), head_avoids thueMorse,
    head_window thueMorse thueMorse_overlap_free⟩

/-- A head can meet the phase and gate constraints and all the window bounds
    while disagreeing with the head of every finitely supported start. -/
theorem window_barrier_001 :
    ∃ a : Nat → Bool,
      (∀ t, fits3 colPattern001s (t % 3) (a t) = true) ∧
      Free words001 1 a 0 ∧ WindowBound001 a ∧
      ¬ ∃ L : Nat → Bool, FinSupp L ∧ ∀ t, zrow L t 1 = a t := by
  let f := fun n i : Nat => zrow (IntegerForm.rowOfNat n) (54 * i + 37) 1
  obtain ⟨b, good, away⟩ := avoid_list f
  refine ⟨streamFromFree (tape b), head_fits _, head_avoids _, head_window _ good, ?_⟩
  rintro ⟨L, ⟨W, fin⟩, same⟩
  obtain ⟨i, ne⟩ := away (IntegerForm.natOfRow L W)
  apply ne
  exact (head_read b i).symm.trans
    ((same (54 * i + 37)).symm.trans
      (zrow_congr (IntegerForm.rowOfNat_natOfRow fin) (54 * i + 37) 1).symm)

end Ruliology.CellularAutomata.Rule30PhaseClock001
