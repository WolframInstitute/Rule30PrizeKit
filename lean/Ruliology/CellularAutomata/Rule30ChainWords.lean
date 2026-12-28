module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30WestwardChains

/-!
# One long run excludes a chain word

`Rule30WestwardChains` builds, from a sequence `u` whose black runs all have length at least nine,
the columns `chain u 0 = u, chain u 1, chain u 2, …` to its left, and shows that a column reading
`chain u j` is impossible beside a right half that shows a certain pattern of `j` cells. Here the
pattern is forced, for every right half, by one long run of `u`:

* `even_excluded`: depth `2k`, one black run of `u` of length at least `11k` and `9k + 9`;
* `odd_excluded`: depth `2k + 1`, one white run of `u` of length at least `11k + 11`.

Then no column of a configuration with a leftmost black cell reads `chain u j` from any time on.
The rest of the period of `u` is free: any number of black runs of length at least nine, separated
by white runs of any lengths. The needed length depends on the depth only, not on the period.

The reason: deep inside a run of `u` the chain alternates in depth (`interior`), so column `j` is
black there for a long time. By the kit's `black_shield` the cells on its right are then stripes,
and these stripes are the values of the chain. From then on the columns follow the chain
(`columns_follow`), one of them reads `u`, and masked Jen applies.

`locks` is the statement before periodicity is used: the `j` columns follow the chain from the
long run on, for every right half. `comb_excluded` is a concrete family: for every `N` the word
`1^17 0^2 (1^8 0^2)^N`, with one long run however long the period.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30ChainWords

open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30WestwardChains

/-! ### Starting later -/

theorem runs_shift {u : Nat → Bool} (hu : Runs u) (a : Nat)
    (ha : u a = true → ∀ r, r < 9 → u (a + r) = true) : Runs fun t => u (a + t) := by
  intro t hb hw
  obtain ⟨r, hr, hrun⟩ := hu (a + t) hb hw
  by_cases har : a ≤ r
  · refine ⟨r - a, by omega, fun s hs => ?_⟩
    show u (a + (r - a + s)) = true
    rw [show a + (r - a + s) = r + s by omega]; exact hrun s hs
  · have hb0 : u a = true := by
      have := hrun (a - r) (by omega)
      rwa [show r + (a - r) = a by omega] at this
    have hw' : u (a + (t + 1)) = false := hw
    rw [ha hb0 (t + 1) (by omega)] at hw'
    exact absurd hw' (by decide)

theorem chain_shift {u : Nat → Bool} {a : Nat} (ha : mask u a = true) : ∀ j,
    (∀ t, chain (fun t => u (a + t)) j t = chain u j (a + t)) ∧
    (∀ t, behind (fun t => u (a + t)) j t = behind u j (a + t))
  | 0 => ⟨fun _ => rfl, fun t => by
      cases t with
      | zero => exact ha.symm
      | succ t => rfl⟩
  | j + 1 => by
    have ih := chain_shift ha j
    have hc : ∀ t, chain (fun t => u (a + t)) (j + 1) t = chain u (j + 1) (a + t) := fun t => by
      rw [chain_succ, chain_succ, ih.1, ih.2]; rfl
    refine ⟨hc, fun t => ?_⟩
    show (chain (fun t => u (a + t)) (j + 1) t || chain (fun t => u (a + t)) j t) = _
    rw [hc, ih.1]; rfl

/-! ### Deep inside a run -/

/-- **Inside a run of `u` the chain alternates in depth**: `b, !b, b, …`. -/
theorem interior {u : Nat → Bool} {b : Bool} : ∀ m t,
    (∀ r, r ≤ m → u (t + r) = b ∧ mask u (t + r) = true) →
    chain u m t = xor b (decide (m % 2 = 1)) ∧ behind u m t = true
  | 0, t, h => by
    have := h 0 (Nat.le_refl 0)
    exact ⟨by show u t = _; rw [show u t = b from this.1]; cases b <;> rfl, this.2⟩
  | m + 1, t, h => by
    have h1 := interior m t fun r hr => h r (by omega)
    have h2 := interior m (t + 1) fun r hr => by
      rw [show t + 1 + r = t + (r + 1) by omega]; exact h (r + 1) (by omega)
    have hc : chain u (m + 1) t = xor b (decide ((m + 1) % 2 = 1)) := by
      rw [chain_succ, h2.1, h1.2]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · rw [show (m + 1) % 2 = 1 by omega, hm]; cases b <;> rfl
      · rw [show (m + 1) % 2 = 0 by omega, hm]; cases b <;> rfl
    refine ⟨hc, ?_⟩
    show (chain u (m + 1) t || chain u m t) = true
    rw [hc, h1.1]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [show (m + 1) % 2 = 1 by omega, hm]; cases b <;> rfl
    · rw [show (m + 1) % 2 = 0 by omega, hm]; cases b <;> rfl

/-- **A long run locks the right half.** Let `u` be constant, `b`, for `n` ticks from `a` (with
the mask black), and let `j` be even for `b` black and odd for `b` white. With `h` stripes,
`j ≤ 2h`, if `n` is long enough then `j` columns on the right of a column that reads `chain u j`
follow the chain from time `a + 9h` on, for every right half. -/
theorem locks {u : Nat → Bool} (hu : Runs u) {b : Bool} {a n h j : Nat}
    (hrun : ∀ r, r < n → u (a + r) = b ∧ mask u (a + r) = true)
    (hb : (b = true ∧ j = 2 * h ∧ 9 * h + 9 ≤ n) ∨ (b = false ∧ j + 1 = 2 * h))
    (hn : 9 * h + j ≤ n) {x : Int → Bool} {i : Int} {T : Nat}
    (hc : ∀ s, evol x (T + s) i = chain u j s) :
    ((fun t => u (a + 9 * h + t)) 0 = true ∨
        evol x (T + (a + 9 * h)) (i + (j : Int) + 1) = true) ∧
      Runs (fun t => u (a + 9 * h + t)) ∧
      ∀ s m, m ≤ j → evol x (T + (a + 9 * h) + s) (i + ((j - m : Nat) : Int)) =
        chain (fun t => u (a + 9 * h + t)) m s := by
  -- the column is black for `9h` ticks
  have hblack : ∀ s, s < 9 * h → evol x (T + a + s) i = true := fun s hs => by
    rw [show T + a + s = T + (a + s) by omega, hc,
      (interior (b := b) j (a + s) fun r hr => by
        rw [show a + s + r = a + (s + r) by omega]; exact hrun (s + r) (by omega)).1]
    rcases hb with ⟨rfl, hj, _⟩ | ⟨rfl, hj⟩
    · rw [show j % 2 = 0 by omega]; rfl
    · rw [show j % 2 = 1 by omega]; rfl
  have hst := Rule30FiniteBlackRuns.black_shield x i h (T + a) hblack
  rw [show T + a + 9 * h = T + (a + 9 * h) by omega] at hst
  have hlt : 9 * h < n := by omega
  have hmask : mask u (a + 9 * h) = true := (hrun _ hlt).2
  have hsh := chain_shift hmask
  have hentry : (fun t => u (a + 9 * h + t)) 0 = true ∨
      evol x (T + (a + 9 * h)) (i + (j : Int) + 1) = true := by
    rcases hb with ⟨rfl, hj, _⟩ | ⟨rfl, hj⟩
    · exact Or.inl (hrun _ hlt).1
    · have := (hst h (by omega) (Nat.le_refl h)).2
      exact Or.inr (by rwa [show i + 2 * (h : Int) = i + (j : Int) + 1 by omega] at this)
  have hruns : Runs fun t => u (a + 9 * h + t) := by
    refine runs_shift hu _ fun hbl r hr => ?_
    rcases hb with ⟨rfl, hj, h9⟩ | ⟨rfl, hj⟩
    · rw [show a + 9 * h + r = a + (9 * h + r) by omega]; exact (hrun _ (by omega)).1
    · rw [(hrun _ hlt).1] at hbl; exact absurd hbl (by decide)
  refine ⟨hentry, hruns, columns_follow hruns hentry (fun s => ?_) fun m hm => ?_⟩
  · rw [(hsh j).1, show T + (a + 9 * h) + s = T + (a + 9 * h + s) by omega, hc]
  · -- the stripes are the pattern
    rw [(hsh m).1, Nat.add_zero, (interior (b := b) m (a + 9 * h) fun r hr => by
      rw [show a + 9 * h + r = a + (9 * h + r) by omega]; exact hrun _ (by omega)).1]
    rcases Nat.mod_two_eq_zero_or_one (j - m) with hd | hd
    · have := (hst ((j - m) / 2) (by omega) (by omega)).2
      rw [show i + 2 * (((j - m) / 2 : Nat) : Int) = i + ((j - m : Nat) : Int) by omega] at this
      rw [this]
      rcases hb with ⟨rfl, hj, _⟩ | ⟨rfl, hj⟩
      · rw [show m % 2 = 0 by omega]; rfl
      · rw [show m % 2 = 1 by omega]; rfl
    · have := (hst ((j - m + 1) / 2) (by omega) (by omega)).1
      rw [show i + 2 * (((j - m + 1) / 2 : Nat) : Int) - 1 = i + ((j - m : Nat) : Int) by omega]
        at this
      rw [this]
      rcases hb with ⟨rfl, hj, _⟩ | ⟨rfl, hj⟩
      · rw [show m % 2 = 1 by omega]; rfl
      · rw [show m % 2 = 0 by omega]; rfl

/-! ### Whole words excluded -/

theorem not_of_locks {v : Nat → Bool} (hv : Runs v) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, v (t + P) = v t) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) {c : Int} {T : Nat}
    (h0 : v 0 = true ∨ evol x T (c + 1) = true) (hc : ∀ s, evol x (T + s) c = v s) : False := by
  refine Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero c
    ⟨T, P, hP, fun t ht => ?_⟩ ⟨T + 1, P, hP, fun t ht => ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
    show evol x (T + s + P) _ = evol x (T + s) _
    rw [show T + s + P = T + (s + P) by omega, hc, hc, hper]
  · obtain ⟨s, rfl⟩ : ∃ s, t = T + (s + 1) := ⟨t - T - 1, by omega⟩
    show (evol x (T + (s + 1) + P) _ || evol x (T + (s + 1) + P) _) =
      (evol x (T + (s + 1)) _ || evol x (T + (s + 1)) _)
    rw [show T + (s + 1) + P = T + (s + P + 1) by omega, gate hv h0 (s + P + 1) fun r _ => hc r,
      gate hv h0 (s + 1) fun r _ => hc r]
    show (v (s + P + 1) || !v (s + P)) = (v (s + 1) || !v s)
    rw [show s + P + 1 = (s + 1) + P by omega, hper, hper]

theorem excluded_of_run {u : Nat → Bool} (hu : LongRuns u) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, u (t + P) = u t) {b : Bool} {a n h j : Nat}
    (hrun : ∀ r, r < n → u (a + r) = b ∧ mask u (a + r) = true)
    (hb : (b = true ∧ j = 2 * h ∧ 9 * h + 9 ≤ n) ∨ (b = false ∧ j + 1 = 2 * h))
    (hn : 9 * h + j ≤ n) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T : Nat) :
    ¬ ∀ s, evol x (T + s) i = chain u j s := by
  intro hc
  obtain ⟨h0, hr, hf⟩ := locks hu.run hrun hb hn hc
  refine not_of_locks hr hP (fun t => ?_) hlo hzero (c := i + (j : Int)) h0 fun s => ?_
  · show u (a + 9 * h + (t + P)) = u (a + 9 * h + t)
    rw [← Nat.add_assoc, hper]
  · have := hf s 0 (Nat.zero_le j)
    rwa [Nat.sub_zero] at this

/-- **Even depths.** Let `u` be periodic with every black run of length at least nine, and with one
black run of length `n ≥ 11k, 9k + 9`. No column of a configuration with a leftmost black cell
reads `chain u (2k)` from any time on. -/
theorem even_excluded {u : Nat → Bool} (hu : LongRuns u) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, u (t + P) = u t) {k a n : Nat} (h1 : 11 * k ≤ n) (h2 : 9 * k + 9 ≤ n)
    (hrun : ∀ r, r < n → u (a + r) = true) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T : Nat) :
    ¬ ∀ s, evol x (T + s) i = chain u (2 * k) s := by
  refine excluded_of_run hu hP hper (b := true) (a := a) (n := n) (h := k) (fun r hr => ?_)
    (Or.inl ⟨rfl, rfl, h2⟩) (by omega) hlo hzero i T
  refine ⟨hrun r hr, ?_⟩
  have := hrun r hr
  cases hs : a + r with
  | zero => rfl
  | succ s => rw [hs] at this; show (u (s + 1) || !u s) = true; rw [this]; rfl

/-- **Odd depths.** Let `u` be periodic with every black run of length at least nine, and with one
white run of length at least `11k + 11`. No column of a configuration with a leftmost black cell
reads `chain u (2k + 1)` from any time on. -/
theorem odd_excluded {u : Nat → Bool} (hu : LongRuns u) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, u (t + P) = u t) {k a : Nat}
    (hrun : ∀ r, r < 11 * k + 11 → u (a + r) = false) {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) (T : Nat) :
    ¬ ∀ s, evol x (T + s) i = chain u (2 * k + 1) s := by
  refine excluded_of_run hu hP hper (b := false) (a := a + 1) (n := 11 * k + 10) (h := k + 1)
    (fun r hr => ?_) (Or.inr ⟨rfl, by omega⟩) (by omega) hlo hzero i T
  have h1 := hrun (r + 1) (by omega)
  have h0 := hrun r (by omega)
  rw [show a + 1 + r = a + r + 1 by omega]
  refine ⟨h1, ?_⟩
  show (u (a + r + 1) || !u (a + r)) = true
  rw [h0]; simp

/-- **Every depth, all long words.** If `a ≥ 6j + 9` and `q ≥ 6j + 6`, no column of a configuration
with a leftmost black cell ever repeats the word `chain (1^a 0^q)^∞ j`. -/
theorem blocks_excluded {a q j : Nat} (ha : 6 * j + 9 ≤ a) (hq : 6 * j + 6 ≤ q)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (i : Int) (T : Nat) : ¬ ∀ s, evol x (T + s) i = chain (blocks a q) j s := by
  have hu : LongRuns (blocks a q) := blocks_longRuns (by omega)
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
    refine even_excluded hu (by omega) (blocks_periodic a q) (a := 0) (n := a) (by omega) (by omega)
      (fun r hr => ?_) hlo hzero i T
    rw [Nat.zero_add]
    exact decide_eq_true (by rw [Nat.mod_eq_of_lt (by omega)]; exact hr)
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
    refine odd_excluded hu (by omega) (blocks_periodic a q) (a := a) (fun r hr => ?_) hlo hzero i T
    exact decide_eq_false (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-! ### A concrete family: black runs of eight, and one of seventeen -/

/-- `(1^18 0 (1^9 0)^N)^∞`. -/
def comb (N t : Nat) : Bool :=
  decide (t % (19 + 10 * N) < 18 ∨
    (19 ≤ t % (19 + 10 * N) ∧ (t % (19 + 10 * N) - 19) % 10 < 9))

/-- `(1^16 0^2 1 (1^7 0^2 1)^N)^∞`: up to rotation, `1^17 0^2 (1^8 0^2)^N`. -/
def combWord (N t : Nat) : Bool :=
  decide (¬ (t % (19 + 10 * N) = 16 ∨ t % (19 + 10 * N) = 17) ∧
    ¬ (19 ≤ t % (19 + 10 * N) ∧
      ((t % (19 + 10 * N) - 19) % 10 = 7 ∨ (t % (19 + 10 * N) - 19) % 10 = 8)))

theorem mod_succ (t P : Nat) (hP : 1 < P) :
    (t % P + 1 < P ∧ (t + 1) % P = t % P + 1) ∨ (t % P + 1 = P ∧ (t + 1) % P = 0) := by
  have hlt := Nat.mod_lt t (show 0 < P by omega)
  have hd := Nat.div_add_mod t P
  by_cases h : t % P + 1 < P
  · refine Or.inl ⟨h, ?_⟩
    rw [show t + 1 = (t % P + 1) + P * (t / P) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h]
  · refine Or.inr ⟨by omega, ?_⟩
    rw [show t + 1 = P + P * (t / P) by omega, Nat.add_mul_mod_self_left, Nat.mod_self]

theorem comb_periodic (N t : Nat) : comb N (t + (19 + 10 * N)) = comb N t := by
  simp [comb]

theorem comb_longRuns (N : Nat) : LongRuns (comb N) := by
  refine ⟨by simp [comb], fun t hb hw => ?_⟩
  simp only [comb, decide_eq_true_eq, decide_eq_false_iff_not] at hb hw
  have hd := Nat.div_add_mod t (19 + 10 * N)
  have hs := mod_succ t (19 + 10 * N) (by omega)
  have hge : 17 ≤ t % (19 + 10 * N) := by omega
  refine ⟨t - 8, by omega, fun s hs' => ?_⟩
  simp only [comb, decide_eq_true_eq]
  rw [show t - 8 + s = (t % (19 + 10 * N) - 8 + s) + (19 + 10 * N) * (t / (19 + 10 * N)) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem comb_chain (N t : Nat) : chain (comb N) 2 t = combWord N t := by
  have key : ∀ k, (comb N k = true ∧ (k % (19 + 10 * N) < 18 ∨
      (19 ≤ k % (19 + 10 * N) ∧ (k % (19 + 10 * N) - 19) % 10 < 9))) ∨
      (comb N k = false ∧ ¬ (k % (19 + 10 * N) < 18 ∨
      (19 ≤ k % (19 + 10 * N) ∧ (k % (19 + 10 * N) - 19) % 10 < 9))) := fun k => by
    by_cases h : (k % (19 + 10 * N) < 18 ∨
      (19 ≤ k % (19 + 10 * N) ∧ (k % (19 + 10 * N) - 19) % 10 < 9))
    · exact Or.inl ⟨decide_eq_true h, h⟩
    · exact Or.inr ⟨decide_eq_false h, h⟩
  cases t with
  | zero =>
    have h1 : 1 % (19 + 10 * N) = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : 2 % (19 + 10 * N) = 2 := Nat.mod_eq_of_lt (by omega)
    simp [chain, back, mask, comb, combWord, h1, h2]
  | succ t =>
    have e : chain (comb N) 2 (t + 1) =
        xor (xor (comb N (t + 3)) (comb N (t + 2) || !comb N (t + 1)))
          (xor (comb N (t + 2)) (comb N (t + 1) || !comb N t) || comb N (t + 1)) := rfl
    have s0 := mod_succ t (19 + 10 * N) (by omega)
    have s1 : ((t + 1) % (19 + 10 * N) + 1 < (19 + 10 * N) ∧ (t + 2) % (19 + 10 * N) = (t + 1) % (19 + 10 * N) + 1) ∨
        ((t + 1) % (19 + 10 * N) + 1 = (19 + 10 * N) ∧ (t + 2) % (19 + 10 * N) = 0) := mod_succ (t + 1) _ (by omega)
    have s2 : ((t + 2) % (19 + 10 * N) + 1 < (19 + 10 * N) ∧ (t + 3) % (19 + 10 * N) = (t + 2) % (19 + 10 * N) + 1) ∨
        ((t + 2) % (19 + 10 * N) + 1 = (19 + 10 * N) ∧ (t + 3) % (19 + 10 * N) = 0) := mod_succ (t + 2) _ (by omega)
    rw [e]
    unfold combWord
    rcases key t with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases key (t + 1) with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
      rcases key (t + 2) with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rcases key (t + 3) with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> rw [a0, a1, a2, a3] <;> symm <;>
      first
        | exact decide_eq_true (by omega)
        | exact decide_eq_false (by omega)

/-- **One long run is enough, however long the period.** For every `N`, no column of a
configuration with a leftmost black cell ever repeats `1^17 0^2 (1^8 0^2)^N` (written here from
another cell of the period). -/
theorem comb_excluded (N : Nat) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T : Nat) :
    ¬ ∀ s, evol x (T + s) i = combWord N s := fun hc =>
  even_excluded (comb_longRuns N) (by omega) (comb_periodic N) (k := 1) (a := 0) (n := 18)
    (by omega) (by omega) (fun r hr => decide_eq_true (Or.inl (by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; exact hr))) hlo hzero i T
    fun s => by rw [hc s]; exact (comb_chain N s).symm

/-- The center column of the single black cell, even depths. -/
theorem center_even {u : Nat → Bool} (hu : LongRuns u) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, u (t + P) = u t) {k a n : Nat} (h1 : 11 * k ≤ n) (h2 : 9 * k + 9 ≤ n)
    (hrun : ∀ r, r < n → u (a + r) = true) (T : Nat) :
    ¬ ∀ s, Rule30Prize.center (T + s) = chain u (2 * k) s := fun hc =>
  even_excluded hu hP hper h1 h2 hrun (x := seed) (lo := 0) (by simp [seed])
    (fun p hp => by simp [seed]; omega) 0 T fun s => by rw [evol_seed]; exact hc s

/-- The center column of the single black cell, odd depths. -/
theorem center_odd {u : Nat → Bool} (hu : LongRuns u) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, u (t + P) = u t) {k a : Nat}
    (hrun : ∀ r, r < 11 * k + 11 → u (a + r) = false) (T : Nat) :
    ¬ ∀ s, Rule30Prize.center (T + s) = chain u (2 * k + 1) s := fun hc =>
  odd_excluded hu hP hper hrun (x := seed) (lo := 0) (by simp [seed])
    (fun p hp => by simp [seed]; omega) 0 T fun s => by rw [evol_seed]; exact hc s

end Rule30ChainWords
end Ruliology.CellularAutomata
