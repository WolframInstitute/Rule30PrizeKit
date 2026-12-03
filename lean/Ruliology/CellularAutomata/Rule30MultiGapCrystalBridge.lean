module

public import Ruliology.CellularAutomata.Rule30CrystalBridge

/-!
# Multi-gap crystal bridge exclusion with a single linear black shield

A single black run of linear length `B ≥ 9 * (L + 1)` excludes any eventually periodic word in
every column of every configuration with a leftmost black cell when the remainder of the period
consists of arbitrarily many pulses of length at most `L`, separated by white gaps of length at
least `10 * L + 10`, with an arbitrary final white gap `lastGap ≥ 0` (`single_shield_multi_gap`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MultiGapCrystalBridge

open Rule30Realization (evol)
open Rule30FiniteStrips (EventuallyWord)
open Rule30WhitePulse (shield_stripe)
open Rule30CrystalBridge (HasStripe cross_gap)

abbrev white (n : Nat) := List.replicate n false
abbrev black (n : Nat) := List.replicate n true

def pulseWord (v : List Bool) (gap : Nat) : List Bool := v ++ white gap

def suffix (last : List Bool) (lastGap : Nat) : List (List Bool × Nat) → List Bool
  | [] => pulseWord last lastGap
  | (v, gap) :: more => pulseWord v gap ++ suffix last lastGap more

private def Reads (x : Int → Bool) (i : Int) (t : Nat) (word : List Bool) : Prop :=
  ∀ s, s < word.length → evol x (t + s) i = word.getD s false

private theorem extend_reads {x : Int → Bool} {i : Int} {t : Nat} {u v : List Bool}
    (reads : Reads x i t (u ++ v)) : Reads x i (t + u.length) v := by
  intro s fit
  have h := reads (u.length + s) (by simp; omega)
  simp only [Nat.add_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show u.length ≤ u.length + s by omega),
    show u.length + s - u.length = s by omega] at h ⊢
  exact h

private theorem white_in_head {x : Int → Bool} {i : Int} {t z : Nat} (pulse tail : List Bool)
    (reads : Reads x i t (pulseWord pulse z ++ tail)) :
    ∀ s, s < z → evol x (t + pulse.length + s) i = false := by
  intro s fit
  have h := reads (pulse.length + s) (by simp [pulseWord]; omega)
  have hwithin : pulse.length + s < (pulseWord pulse z).length := by simp [pulseWord]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hwithin] at h
  unfold pulseWord at h
  rw [List.getElem?_append_right (show pulse.length ≤ pulse.length + s by omega),
    show pulse.length + s - pulse.length = s by omega] at h
  simpa [fit, Nat.add_assoc] using h

private theorem suffix_agrees {x : Int → Bool} {i : Int} (L : Nat)
    (last : List Bool) (lastGap : Nat) (lastFit : last.length ≤ L)
    (internal : List (List Bool × Nat))
    (limits : ∀ q ∈ internal, q.1.length ≤ L ∧ 10 * L + 10 ≤ q.2)
    (T U : Nat) (origin : Int) (w : Nat) (wide : 2 * L + 2 ≤ w)
    (stripeT : HasStripe x T i origin w) (stripeU : HasStripe x U i origin w)
    (driver : ∀ s, evol x (T + s) i = evol x (U + s) i)
    (reads : Reads x i T (suffix last lastGap internal)) :
    ∀ s, s ≤ (suffix last lastGap internal).length →
      evol x (T + s) (i + 1) = evol x (U + s) (i + 1) := by
  induction internal generalizing T U origin w with
  | nil =>
    intro s fs
    have h := white_in_head last ([] : List Bool) (z := lastGap)
      (by simpa [suffix] using reads)
    exact (cross_gap T U w last.length lastGap (by omega) stripeT stripeU driver h).1 s
      (by simpa only [suffix, pulseWord, List.length_append, List.length_replicate] using fs)
  | cons q internal ih =>
    rcases q with ⟨v, z⟩
    have bound := limits (v, z) (by simp)
    have ok : v.length ≤ L ∧ 10 * L + 10 ≤ z := bound
    let rest := suffix last lastGap internal
    have heading : Reads x i T (pulseWord v z ++ rest) := reads
    have h := white_in_head v rest heading
    have through := cross_gap T U w v.length z (by omega) stripeT stripeU driver h
    intro s fit
    by_cases early : s ≤ v.length + z
    · exact through.1 s early
    · obtain ⟨newT, newU⟩ := through.2 (L + 1) (by omega)
      have runLen : (pulseWord v z).length = v.length + z := by simp [pulseWord]
      have remaining : Reads x i (T + v.length + z) rest := by
        simpa only [runLen, ← Nat.add_assoc] using extend_reads heading
      have hd (j : Nat) : evol x (T + v.length + z + j) i = evol x (U + v.length + z + j) i := by
        simpa only [Nat.add_assoc] using driver (v.length + z + j)
      have laterLen : s - (v.length + z) ≤ rest.length := by
        change s ≤ (pulseWord v z ++ rest).length at fit
        rw [List.length_append, runLen] at fit
        omega
      have eq := ih (fun q hq => limits q (List.mem_cons_of_mem _ hq)) (T + v.length + z)
        (U + v.length + z) i (2 * (L + 1) + 1) (by omega) newT newU hd remaining
        (s - (v.length + z)) laterLen
      rwa [show T + v.length + z + (s - (v.length + z)) = T + s by omega,
        show U + v.length + z + (s - (v.length + z)) = U + s by omega] at eq

/-- One black shield supplies every intermediate pulse. The final
white gap can have any length, including zero. -/
theorem single_shield_multi_gap {x : Int → Bool} {lo : Int}
    (hit : x lo = true) (vacuum : ∀ p, p < lo → x p = false) (i : Int) (L B : Nat)
    (internal : List (List Bool × Nat))
    (limits : ∀ q ∈ internal, q.1.length ≤ L ∧ 10 * L + 10 ≤ q.2)
    (last : List Bool) (lastGap : Nat) (lastFit : last.length ≤ L)
    (long : 9 * (L + 1) ≤ B) :
    ¬ EventuallyWord x i (black B ++ suffix last lastGap internal) := by
  rintro ⟨T, clock⟩
  let v := suffix last lastGap internal
  let P := B + v.length
  let tick := fun n => T + n * P
  let endBlack := fun n => tick n + B
  have pos : 0 < P := by dsimp [P]; omega
  change ∀ t, T ≤ t → evol x t i = (black B ++ v).getD ((t - T) % (black B ++ v).length) false at clock
  have size : (black B ++ v).length = P := by simp [P]
  rw [size] at clock
  have per (t : Nat) (late : T ≤ t) : evol x (t + P) i = evol x t i := by
    rw [clock _ (by omega), clock t late, show t + P - T = (t - T) + P by omega, Nat.add_mod_right]
  have next (n : Nat) : tick (n + 1) = tick n + P := by simp [tick, Nat.succ_mul, Nat.add_assoc]
  have word (n : Nat) : Reads x i (tick n) (black B ++ v) := by
    intro s fit
    rw [size] at fit
    rw [clock _ (by dsimp [tick]; omega),
      show tick n + s - T = s + n * P by dsimp [tick]; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt fit]
  have blk (n s : Nat) (fit : s < B) : evol x (tick n + s) i = true := by
    rw [word n s (by rw [size]; dsimp [P]; omega)]
    have first : s < (black B).length := by simpa using fit
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left first]
    simp [fit]
  have after (n : Nat) : Reads x i (endBlack n) v := by
    simpa only [endBlack, List.length_replicate] using extend_reads (word n)
  have stripe (n : Nat) : HasStripe x (endBlack n) i (i - 1) (2 * (L + 1)) := by
    let start := tick n + (B - 9 * (L + 1))
    have holds (s : Nat) (fit : s < 9 * (L + 1)) : evol x (start + s) (i - 1 + 1) = true := by
      rw [show i - 1 + 1 = i by omega, show start + s = tick n + (B - 9 * (L + 1) + s) by dsimp [start]; omega]
      exact blk _ _ (by omega)
    intro p low high
    have h := shield_stripe x (i - 1) start (L + 1) holds p (by omega) (by omega)
    rwa [show start + 9 * (L + 1) = endBlack n by dsimp [start, endBlack]; omega] at h
  have compare (n s : Nat) : evol x (endBlack (n + 1) + s) i = evol x (endBlack n + s) i := by
    rw [show endBlack (n + 1) + s = endBlack n + s + P by dsimp [endBlack]; rw [next]; omega]
    exact per _ (by dsimp [endBlack, tick]; omega)
  have views (n s : Nat) (_ : 2 ≤ n) (fit : s < P) :
      Rule30FiniteMaskedJen.orCol x i (T + (n + 1) * P + s) =
        Rule30FiniteMaskedJen.orCol x i (T + n * P + s) := by
    change Rule30FiniteMaskedJen.orCol x i (tick (n + 1) + s) =
      Rule30FiniteMaskedJen.orCol x i (tick n + s)
    unfold Rule30FiniteMaskedJen.orCol
    by_cases early : s < B
    · simp only [blk (n + 1) s early, blk n s early, Bool.true_or]
    · change s < B + (suffix last lastGap internal).length at fit
      have eq := suffix_agrees L last lastGap lastFit internal limits (endBlack (n + 1)) (endBlack n)
        (i - 1) (2 * (L + 1)) (by omega) (stripe (n + 1)) (stripe n) (compare n) (after (n + 1))
        (s - B) (by omega)
      rw [show tick (n + 1) + s = endBlack (n + 1) + (s - B) by dsimp [endBlack]; omega,
        show tick n + s = endBlack n + (s - B) by dsimp [endBlack]; omega, compare n (s - B), eq]
  exact Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hit vacuum i ⟨T, P, pos, per⟩
    ⟨T + 2 * P, P, pos, Rule30ArbitraryWhitePadding.phase_periodic
      (Rule30FiniteMaskedJen.orCol x i) T P pos (fun n hn s hs => views n s hn hs)⟩

end Ruliology.CellularAutomata.Rule30MultiGapCrystalBridge
