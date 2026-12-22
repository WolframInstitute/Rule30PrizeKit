module

public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodBudget

/-!
# Rule 30: long periods with few color changes

The center column of the single seed, eventually periodic with period `p` from `a`, read over
one period `a, …, a + p - 1`, has `nch a p` color changes (counted cyclically, since
`center (a + p) = center a`).

* `few_changes`: for every `r` there is `N` such that no period of length `p ≥ N`, at any
  onset, has at most `r` color changes. The constant `N = (r + 1) · av r r + 1` comes from an
  explicit, fast growing threshold sequence; it shows computability, not a practical size.

**Method.** A scale `A < Lg` is clean when no run has a length in `[A, Lg)` (`scale_exists`):
with at most `r` runs and thresholds `av r 0 < … < av r r`, the counts of runs reaching each
threshold cannot drop at every step. At a clean scale every window of `n = (r + 1) A` ticks meets
a run of length at least `Lg` (`meet`), so the long runs are separated by stretches of at most
`n` ticks.

* If some long run is black, a black run of `9 j` ticks fixes the cells `1 … 2 j` to an
  alternating word (`Rule30BlackRuns.black_shield`, `good_black`), the same one period later.
  Across a stretch of at most `n` ticks the agreement shrinks by one cell per tick
  (`agree_steps`) and a black cell survives near the center (`pat_steps`); on the following
  white long run it reaches cell `1` within the agreement (`arrival`) and stays (`white_keep`),
  after which cell `1` black for `9 j` ticks shields the next cells (`good_white`). By induction
  from a late black long run (`chain`), cell `1` agrees with one period later at every late white
  tick, which masked Jen excludes (`Rule30MaskedJen.masked_jen_center`).
* If every long run is white, the stretches are islands of at most `n` ticks separated by white
  gaps of at least `paddingThreshold n`, which `Rule30Certificates.PeriodBudget.no_island_schedule`
  excludes.
* With no change at all the center is eventually constant (`center_not_eventually_constant`).

Compare `Rule30BlackPhasePeriods`, which bounds the period by its number of black ticks, and
`Rule30LongRunTails`, which allows long black runs followed by tails of a regular language.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30FewChanges

open Rule30Jen Rule30Prize

theorem cell_succ (t : Nat) (p : Int) :
    cell (t + 1) p = xor (cell t (p - 1)) (cell t p || cell t (p + 1)) := rfl

/-! ### Dynamics of the right half under a periodic center -/

/-- The cells `1 … w` agree at the ticks `t` and `t + p`. -/
def Agree (p t w : Nat) : Prop := ∀ q : Nat, 1 ≤ q → q ≤ w → cell (t + p) q = cell t q

/-- One tick with equal centers loses one cell of agreement. -/
theorem agree_step {p t w : Nat} (hc : cell (t + p) 0 = cell t 0) (h : Agree p t (w + 1)) :
    Agree p (t + 1) w := by
  intro q h1 h2
  have e2 := h q h1 (by omega)
  have e3 : cell (t + p) ((q : Int) + 1) = cell t ((q : Int) + 1) := by
    have := h (q + 1) (by omega) (by omega); simpa using this
  have e1 : cell (t + p) ((q : Int) - 1) = cell t ((q : Int) - 1) := by
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1
    · subst h1; simpa using hc
    · have := h (q - 1) (by omega) (by omega)
      rwa [show ((q - 1 : Nat) : Int) = (q : Int) - 1 by omega] at this
  rw [show t + 1 + p = (t + p) + 1 by omega, cell_succ, cell_succ, e1, e2, e3]

theorem agree_steps {p : Nat} : ∀ l t w, (∀ s, s < l → cell (t + s + p) 0 = cell (t + s) 0) →
    Agree p t (w + l) → Agree p (t + l) w := by
  intro l
  induction l with
  | zero => intro t w _ h; simpa using h
  | succ l ih =>
    intro t w hc h
    have := ih t (w + 1) (fun s hs => hc s (by omega)) (by rwa [show w + 1 + l = w + (l + 1) by omega])
    rw [show t + (l + 1) = t + l + 1 by omega]
    exact agree_step (by simpa [Nat.add_right_comm] using hc l (by omega)) this

/-- An alternating stretch: cell `q` is black iff `q` is odd, flipped by `z`. -/
def Pat (t A B : Nat) (z : Bool) : Prop :=
  ∀ q : Nat, A ≤ q → q ≤ B → cell t q = xor (decide (q % 2 = 1)) z

/-- An alternating stretch survives, shrinking by one cell on each side per tick. -/
theorem pat_step {t A B : Nat} {z : Bool} (hA : 1 ≤ A) (h : Pat t A B z) :
    Pat (t + 1) (A + 1) (B - 1) z := by
  intro q h1 h2
  rw [cell_succ]
  have e1 := h (q - 1) (by omega) (by omega)
  have e2 := h q (by omega) (by omega)
  have e3 := h (q + 1) (by omega) (by omega)
  rw [show ((q - 1 : Nat) : Int) = (q : Int) - 1 by omega] at e1
  rw [show ((q + 1 : Nat) : Int) = (q : Int) + 1 by omega] at e3
  rw [e1, e2, e3]
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · rw [show (q - 1) % 2 = 1 by omega, show (q + 1) % 2 = 1 by omega, hq]; cases z <;> rfl
  · rw [show (q - 1) % 2 = 0 by omega, show (q + 1) % 2 = 0 by omega, hq]; cases z <;> rfl

theorem pat_steps {A B : Nat} {z : Bool} (hA : 1 ≤ A) :
    ∀ l t, Pat t A B z → Pat (t + l) (A + l) (B - l) z := by
  intro l
  induction l with
  | zero => intro t h; simpa using h
  | succ l ih =>
    intro t h
    have := pat_step (A := A + l) (by omega) (ih t h)
    rw [show t + (l + 1) = t + l + 1 by omega, show A + (l + 1) = A + l + 1 by omega,
      show B - (l + 1) = B - l - 1 by omega]
    exact this

/-- Black on column `m` for `9 j` ticks: cells `m + 1 … m + 2 j` alternate, white first. -/
theorem shield_pat (m j t : Nat) (h : ∀ s, s < 9 * j → cell (t + s) m = true) :
    Pat (t + 9 * j) (m + 1) (m + 2 * j) (decide (m % 2 = 0)) := by
  intro q h1 h2
  have hs := Rule30BlackRuns.black_shield (m : Int) j t (fun s hs => h s hs)
  rcases Nat.mod_two_eq_zero_or_one (q - m) with hq | hq
  · have := (hs ((q - m) / 2) (by omega) (by omega)).2
    rw [show (m : Int) + 2 * (((q - m) / 2 : Nat) : Int) = (q : Int) by omega] at this
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [show q % 2 = 0 by omega, hm]; rfl
    · rw [show q % 2 = 1 by omega, hm]; rfl
  · have := (hs ((q - m + 1) / 2) (by omega) (by omega)).1
    rw [show (m : Int) + 2 * (((q - m + 1) / 2 : Nat) : Int) - 1 = (q : Int) by omega] at this
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [show q % 2 = 1 by omega, hm]; rfl
    · rw [show q % 2 = 0 by omega, hm]; rfl

/-- Under a white center the first black cell moves one cell inward per tick, then stays. -/
theorem arrival : ∀ (i t : Nat), 1 ≤ i → cell t (i : Int) = true → (∀ s, s + 1 < i → cell (t + s) 0 = false) →
    ∃ s, s + 1 ≤ i ∧ cell (t + s) 1 = true := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro t hi hb hw
    by_cases hlow : ∃ i', 1 ≤ i' ∧ i' < i ∧ cell t i' = true
    · obtain ⟨i', h1, h2, h3⟩ := hlow
      obtain ⟨s, hs, hs'⟩ := ih i' h2 t h1 h3 (fun s hs => hw s (by omega))
      exact ⟨s, by omega, hs'⟩
    · rcases Nat.eq_or_lt_of_le hi with h1 | h1
      · subst h1; exact ⟨0, by omega, by simpa using hb⟩
      · have hz : ∀ i', 1 ≤ i' → i' < i → cell t i' = false := fun i' a b => by
          cases hc : cell t i'
          · rfl
          · exact absurd ⟨i', a, b, hc⟩ hlow
        have hnext : cell (t + 1) (i - 1 : Nat) = true := by
          rw [cell_succ, show ((i - 1 : Nat) : Int) - 1 = ((i - 2 : Nat) : Int) by omega,
            show ((i - 1 : Nat) : Int) + 1 = (i : Int) by omega, hb]
          have : cell t ((i - 2 : Nat) : Int) = false := by
            rcases Nat.eq_zero_or_pos (i - 2) with h0 | h0
            · rw [h0]; simpa using hw 0 (by omega)
            · exact hz (i - 2) (by omega) (by omega)
          rw [this, hz (i - 1) (by omega) (by omega)]; rfl
        obtain ⟨s, hs, hs'⟩ := ih (i - 1) (by omega) (t + 1) (by omega) hnext
          (fun s hs => by rw [show t + 1 + s = t + (s + 1) by omega]; exact hw (s + 1) (by omega))
        exact ⟨s + 1, by omega, by rw [show t + (s + 1) = t + 1 + s by omega]; exact hs'⟩

/-- Under a white center a black cell `1` stays black. -/
theorem white_keep (t : Nat) (hw : cell t 0 = false) (h : cell t 1 = true) : cell (t + 1) 1 = true := by
  rw [cell_succ]; simp only [show (1 : Int) - 1 = 0 by decide]; rw [hw, h]; rfl

/-! ### The chain of good ticks -/

section Chain

variable {a p : Nat} (per : ∀ t, a ≤ t → cell (t + p) 0 = cell t 0)
include per

/-- A good tick: the cells `1 … W` agree with one period later and alternate. -/
def Good (p u W : Nat) : Prop := Agree p u W ∧ ∃ z, Pat u 1 W z

omit per in
theorem pat_agree {u W : Nat} {z z' : Bool} (h1 : Pat u 1 W z) (h2 : Pat (u + p) 1 W z')
    (hz : z = z') : Agree p u W := by
  intro q hq1 hq2; rw [h1 q hq1 hq2, h2 q hq1 hq2, hz]

/-- After `9 j` black ticks the tick is good. -/
theorem good_black {u j : Nat} (hu : a + 9 * j ≤ u) (hb : ∀ s, s < 9 * j → cell (u - 9 * j + s) 0 = true) :
    Good p u (2 * j) := by
  have h1 := shield_pat 0 j (u - 9 * j) (fun s hs => by simpa using hb s hs)
  have h2 := shield_pat 0 j (u - 9 * j + p) (fun s hs => by
    show cell (u - 9 * j + p + s) 0 = true
    rw [show u - 9 * j + p + s = (u - 9 * j + s) + p by omega, per _ (by omega)]; exact hb s hs)
  rw [show u - 9 * j + 9 * j = u by omega] at h1
  rw [show u - 9 * j + p + 9 * j = u + p by omega] at h2
  simp only [Nat.zero_add] at h1 h2
  exact ⟨pat_agree h1 h2 rfl, _, h1⟩

/-- Within `n` ticks after a good tick of width `2 j > n`, cell `1` agrees with one period later. -/
theorem stretch_agree {e0 j n : Nat} (he : a ≤ e0) (hjn : n < 2 * j) (hg : Good p e0 (2 * j)) :
    ∀ l, l ≤ n → cell (e0 + l + p) 1 = cell (e0 + l) 1 := by
  intro l hl
  have := agree_steps l e0 (2 * j - l) (fun s _ => per _ (by omega))
    (by rw [show 2 * j - l + l = 2 * j by omega]; exact hg.1)
  exact this 1 (by omega) (by omega)

/-- A white run after a short stretch: cell `1` agrees on the whole run, and the end is good. -/
theorem good_white {e0 t0 e j n : Nat} (he : a ≤ e0) (h0 : e0 ≤ t0) (hl : t0 - e0 ≤ n)
    (hj : 3 * n + 4 ≤ 2 * j) (hlen : t0 + n + 1 + 9 * j ≤ e) (hg : Good p e0 (2 * j))
    (hw : ∀ t, t0 ≤ t → t < e → cell t 0 = false) :
    (∀ t, t0 ≤ t → t < e → cell (t + p) 1 = cell t 1) ∧ Good p e (2 * j + 1) := by
  obtain ⟨hag, z, hpat⟩ := hg
  let l := t0 - e0
  -- at `t0`: agreement on `2 j - l` cells and a black cell at `l + 1` or `l + 2`
  have ag0 : Agree p t0 (2 * j - l) := by
    have := agree_steps l e0 (2 * j - l) (fun s _ => per _ (by omega))
      (by rw [show 2 * j - l + l = 2 * j by omega]; exact hag)
    rwa [show e0 + l = t0 by omega] at this
  have pt0 : Pat t0 (1 + l) (2 * j - l) z := by
    have := pat_steps (A := 1) (B := 2 * j) (z := z) (by omega) l e0 hpat
    rwa [show e0 + l = t0 by omega] at this
  obtain ⟨i, hi1, hi2, hib⟩ : ∃ i, 1 ≤ i ∧ i ≤ l + 2 ∧ cell t0 (i : Int) = true := by
    have c1 := pt0 (l + 1) (by omega) (by omega)
    have c2 := pt0 (l + 2) (by omega) (by omega)
    by_cases hc : cell t0 ((l + 1 : Nat) : Int) = true
    · exact ⟨l + 1, by omega, by omega, hc⟩
    · refine ⟨l + 2, by omega, by omega, ?_⟩
      rw [c2]; rw [c1] at hc
      rcases Nat.mod_two_eq_zero_or_one (l + 1) with hq | hq
      · rw [show (l + 2) % 2 = 1 by omega]; rw [hq] at hc; cases z <;> simp_all
      · rw [show (l + 2) % 2 = 0 by omega]; rw [hq] at hc; cases z <;> simp_all
  obtain ⟨s, hs, hs1⟩ := arrival i t0 hi1 hib (fun s hs => hw _ (by omega) (by omega))
  -- cell `1` is black from `t0 + s` to the end of the white run
  have keep1 : ∀ u, ∀ d, d ≤ u → t0 + d < e → cell (t0 + d) 1 = true → cell (t0 + u) 1 = true →
      True := fun _ _ _ _ _ _ => trivial
  have black1 : ∀ k, t0 + s + k ≤ e → cell (t0 + s + k) 1 = true := by
    intro k
    induction k with
    | zero => intro _; simpa using hs1
    | succ k ih =>
      intro hk
      rw [show t0 + s + (k + 1) = t0 + s + k + 1 by omega]
      exact white_keep _ (hw _ (by omega) (by omega)) (ih (by omega))
  have black1p : ∀ k, t0 + s + k ≤ e → cell (t0 + s + k + p) 1 = true := by
    have hs1p : cell (t0 + s + p) 1 = true := by
      have := agree_steps s t0 (2 * j - l - s) (fun s' _ => per _ (by omega))
        (by rw [show 2 * j - l - s + s = 2 * j - l by omega]; exact ag0)
      have h : cell (t0 + s + p) 1 = cell (t0 + s) 1 := this 1 (by omega) (by omega)
      rw [h]; simpa using hs1
    intro k
    induction k with
    | zero => intro _; simpa using hs1p
    | succ k ih =>
      intro hk
      rw [show t0 + s + (k + 1) + p = t0 + s + k + p + 1 by omega]
      refine white_keep _ ?_ (ih (by omega))
      rw [show t0 + s + k + p = (t0 + s + k) + p by omega, per _ (by omega)]
      exact hw _ (by omega) (by omega)
  refine ⟨fun t ht1 ht2 => ?_, ?_⟩
  · by_cases hts : t < t0 + s
    · have := agree_steps (t - t0) t0 (2 * j - l - (t - t0)) (fun s' _ => per _ (by omega))
        (by rw [show 2 * j - l - (t - t0) + (t - t0) = 2 * j - l by omega]; exact ag0)
      rw [show t0 + (t - t0) = t by omega] at this
      exact this 1 (by omega) (by omega)
    · have e1 := black1 (t - (t0 + s)) (by omega)
      have e2 := black1p (t - (t0 + s)) (by omega)
      rw [show t0 + s + (t - (t0 + s)) = t by omega] at e1 e2
      rw [e1, e2]
  · -- the end of the white run is good: cell `1` black for `9 j` ticks shields the cells `2 …`
    have hb : ∀ s', s' < 9 * j → cell (e - 9 * j + s') (1 : Nat) = true := by
      intro s' hs'
      have := black1 (e - 9 * j + s' - (t0 + s)) (by omega)
      rwa [show t0 + s + (e - 9 * j + s' - (t0 + s)) = e - 9 * j + s' by omega] at this
    have hbp : ∀ s', s' < 9 * j → cell (e - 9 * j + p + s') (1 : Nat) = true := by
      intro s' hs'
      have := black1p (e - 9 * j + s' - (t0 + s)) (by omega)
      rwa [show t0 + s + (e - 9 * j + s' - (t0 + s)) + p = e - 9 * j + p + s' by omega] at this
    have h1 := shield_pat 1 j (e - 9 * j) hb
    have h2 := shield_pat 1 j (e - 9 * j + p) hbp
    rw [show e - 9 * j + 9 * j = e by omega] at h1
    rw [show e - 9 * j + p + 9 * j = e + p by omega] at h2
    have c1 : cell e (1 : Nat) = true := by
      have := black1 (e - (t0 + s)) (by omega); rwa [show t0 + s + (e - (t0 + s)) = e by omega] at this
    have c1p : cell (e + p) (1 : Nat) = true := by
      have := black1p (e - (t0 + s)) (by omega)
      rwa [show t0 + s + (e - (t0 + s)) + p = e + p by omega] at this
    have full : ∀ u, cell u (1 : Nat) = true → Pat u 2 (1 + 2 * j) false → Pat u 1 (2 * j + 1) false := by
      intro u hu hp q hq1 hq2
      rcases Nat.eq_or_lt_of_le hq1 with hq | hq
      · subst hq; rw [hu]; rfl
      · exact hp q (by omega) (by omega)
    have P1 := full e c1 (by simpa using h1)
    have P2 := full (e + p) c1p (by simpa using h2)
    exact ⟨pat_agree P1 P2 rfl, _, P1⟩

end Chain

/-! ### Counting color changes -/

/-- A color change of the center between `t` and `t + 1`. -/
def chg (t : Nat) : Bool := cell t 0 != cell (t + 1) 0

/-- The number of changes at `x, …, x + L - 1`. -/
def nch (x L : Nat) : Nat := ((List.range L).filter fun i => chg (x + i)).length

theorem nch_add (x L₁ L₂ : Nat) : nch x (L₁ + L₂) = nch x L₁ + nch (x + L₁) L₂ := by
  simp only [nch, List.range_add, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  congr 2
  apply List.filter_congr; intro i _; simp [Function.comp, Nat.add_assoc]

theorem nch_one (x : Nat) : nch x 1 = if chg x then 1 else 0 := by
  simp only [nch, List.range_one]; cases h : chg x <;> simp [List.filter, h]

theorem nch_mono (x : Nat) {L L' : Nat} (h : L ≤ L') : nch x L ≤ nch x L' := by
  rw [show L' = L + (L' - L) by omega, nch_add]; omega

theorem nch_pos {x L : Nat} {i : Nat} (hi : i < L) (hc : chg (x + i) = true) : 1 ≤ nch x L := by
  simp only [nch]
  apply List.length_pos_iff_exists_mem.mpr
  exact ⟨i, by simp [List.mem_filter, List.mem_range, hi, hc]⟩

section Periodic

variable {a p : Nat} (per : ∀ t, a ≤ t → cell (t + p) 0 = cell t 0)
include per

theorem chg_per (t : Nat) (ht : a ≤ t) : chg (t + p) = chg t := by
  simp only [chg]; rw [per t ht, show t + p + 1 = (t + 1) + p by omega, per (t + 1) (by omega)]

theorem nch_shift : ∀ x, a ≤ x → nch x p = nch a p := by
  have key : ∀ d, nch (a + d) p = nch a p := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have e1 := nch_add (a + d) 1 p
      have e2 := nch_add (a + d) p 1
      rw [show 1 + p = p + 1 by omega] at e1
      rw [e1, nch_one, nch_one, chg_per per (a + d) (by omega)] at e2
      rw [show a + (d + 1) = a + d + 1 by omega]
      omega
  intro x hx
  have := key (x - a); rwa [show a + (x - a) = x by omega] at this

omit per in
/-- Disjoint windows of length `A`, each with a change, are counted. -/
theorem nch_windows (x A : Nat) : ∀ K, (∀ k, k < K → ∃ i, i < A ∧ chg (x + k * A + i) = true) →
    K ≤ nch x (K * A) := by
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro h
    rw [Nat.succ_mul, nch_add]
    have h1 := ih (fun k hk => h k (by omega))
    obtain ⟨i, hi, hc⟩ := h K (by omega)
    have h2 := nch_pos (x := x + K * A) hi hc
    omega

/-- In `r + 1` consecutive windows of length `A` inside one period, one has no change. -/
theorem quiet_window {r A x : Nat} (hx : a ≤ x) (hr : nch a p ≤ r) (hp : (r + 1) * A ≤ p) :
    ∃ k, k ≤ r ∧ ∀ i, i < A → chg (x + k * A + i) = false := by
  apply Classical.byContradiction
  intro hno
  have : ∀ k, k < r + 1 → ∃ i, i < A ∧ chg (x + k * A + i) = true := by
    intro k hk
    apply Classical.byContradiction
    intro h2
    exact hno ⟨k, by omega, fun i hi => by
      cases hc : chg (x + k * A + i)
      · rfl
      · exact absurd ⟨i, hi, hc⟩ h2⟩
  have h1 := nch_windows x A (r + 1) this
  have h2 := nch_mono x hp
  rw [nch_shift per x hx] at h2
  omega

omit per in
/-- The last change before `y`: a run start `s ≤ y` with constant center on `[s, y]`. -/
theorem last_change : ∀ y b0, (∃ t, b0 ≤ t ∧ t < y ∧ chg t = true) →
    ∃ s, b0 < s ∧ s ≤ y ∧ chg (s - 1) = true ∧ ∀ k, s + k ≤ y → cell (s + k) 0 = cell s 0 := by
  intro y
  induction y with
  | zero => intro b0 ⟨t, _, h, _⟩; omega
  | succ y ih =>
    intro b0 hex
    by_cases hy : chg y = true
    · obtain ⟨t, h1, h2, _⟩ := hex
      exact ⟨y + 1, by omega, Nat.le_refl _, by simpa using hy,
        fun k hk => by rw [show k = 0 by omega]⟩
    · obtain ⟨t, h1, h2, h3⟩ := hex
      have ht : t < y := by
        rcases Nat.lt_or_ge t y with h | h
        · exact h
        · rw [show t = y by omega] at h3; exact absurd h3 hy
      obtain ⟨s, s1, s2, s3, s4⟩ := ih b0 ⟨t, h1, ht, h3⟩
      refine ⟨s, s1, by omega, s3, fun k hk => ?_⟩
      rcases Nat.lt_or_ge (s + k) (y + 1) with h | h
      · exact s4 k (by omega)
      · rw [show s + k = y + 1 by omega]
        have : cell y 0 = cell (y + 1) 0 := by
          simp only [chg] at hy; simpa using hy
        rw [← this, ← s4 (y - s) (by omega), show s + (y - s) = y by omega]

omit per in
/-- The first change from `s` on, if one occurs within `L` ticks. -/
theorem first_change (s : Nat) : ∀ L, (∃ i, i < L ∧ chg (s + i) = true) →
    ∃ i, i < L ∧ chg (s + i) = true ∧ ∀ i', i' < i → chg (s + i') = false := by
  intro L
  induction L with
  | zero => intro ⟨i, h, _⟩; omega
  | succ L ih =>
    intro hex
    by_cases h : ∃ i, i < L ∧ chg (s + i) = true
    · obtain ⟨i, h1, h2, h3⟩ := ih h; exact ⟨i, by omega, h2, h3⟩
    · obtain ⟨i, h1, h2⟩ := hex
      refine ⟨i, h1, h2, fun i' hi' => ?_⟩
      cases hc : chg (s + i')
      · rfl
      · exact absurd ⟨i', by omega, hc⟩ h

omit per in
theorem const_of_no_change (s : Nat) : ∀ k, (∀ i, i < k → chg (s + i) = false) →
    cell (s + k) 0 = cell s 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have := h k (by omega)
    simp only [chg, bne_eq_false_iff_eq] at this
    rw [show s + (k + 1) = s + k + 1 by omega, ← this, ih (fun i hi => h i (by omega))]

/-- A change in every period window after `a`. -/
theorem change_in_period (hpos : 1 ≤ nch a p) (x : Nat) (hx : a ≤ x) :
    ∃ i, i < p ∧ chg (x + i) = true := by
  rw [← nch_shift per x hx] at hpos
  simp only [nch] at hpos
  obtain ⟨i, hi⟩ := List.length_pos_iff_exists_mem.mp hpos
  simp only [List.mem_filter, List.mem_range] at hi
  exact ⟨i, hi.1, hi.2⟩

/-- A maximal run `[s, e)`: changes at `s - 1` and `e - 1`, constant between. -/
def Run (s e : Nat) : Prop :=
  s < e ∧ chg (s - 1) = true ∧ chg (e - 1) = true ∧ ∀ k, s + k < e → cell (s + k) 0 = cell s 0

/-- Every late tick lies in a maximal run. -/
theorem run_of (hpos : 1 ≤ nch a p) (y : Nat) (hy : a + p ≤ y) :
    ∃ s e, Run s e ∧ s ≤ y ∧ y < e ∧ y < s + p := by
  obtain ⟨i0, hi0, hc0⟩ := change_in_period per hpos (y - p) (by omega)
  obtain ⟨s, s1, s2, s3, s4⟩ := last_change y (y - p) ⟨y - p + i0, by omega, by omega, hc0⟩
  obtain ⟨i, hi, hc, hfirst⟩ := first_change y p (change_in_period per hpos y (by omega))
  refine ⟨s, y + i + 1, ⟨by omega, s3, by simpa using hc, fun k hk => ?_⟩, s2, by omega, by omega⟩
  rcases Nat.lt_or_ge (s + k) (y + 1) with h | h
  · exact s4 k (by omega)
  · have := const_of_no_change y (s + k - y) (fun i' hi' => hfirst i' (by omega))
    rw [show y + (s + k - y) = s + k by omega] at this
    rw [this, ← s4 (y - s) (by omega), show s + (y - s) = y by omega]

end Periodic

/-! ### Choosing a scale -/

/-- The run from `s` lasts at least `L` ticks. -/
def longB (s L : Nat) : Bool := (List.range L).all fun k => cell (s + k) 0 == cell s 0

theorem longB_iff (s L : Nat) : longB s L = true ↔ ∀ k, k < L → cell (s + k) 0 = cell s 0 := by
  simp [longB, List.all_eq_true, List.mem_range]

theorem longB_mono {s L L' : Nat} (h : L ≤ L') (hl : longB s L' = true) : longB s L = true := by
  rw [longB_iff] at *; exact fun k hk => hl k (by omega)

/-- The thresholds: `n = (r + 1) A` is the stretch bound at scale `A`. -/
def nOf (r A : Nat) : Nat := (r + 1) * A

def jOf (n : Nat) : Nat := 2 * n + 2

def Mthr (r A : Nat) : Nat :=
  9 * jOf (nOf r A) + nOf r A + 1 + Rule30ArbitraryWhitePadding.paddingThreshold (nOf r A)

def av (r : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => max (av r i + 1) (Mthr r (av r i))

theorem av_pos (r : Nat) : ∀ i, 1 ≤ av r i
  | 0 => Nat.le_refl 1
  | i + 1 => Nat.le_trans (by have := av_pos r i; omega) (Nat.le_max_left _ _)

theorem av_lt (r i : Nat) : av r i < av r (i + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

theorem av_mono (r : Nat) {i i' : Nat} (h : i ≤ i') : av r i ≤ av r i' := by
  induction i' with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ i' ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (av_lt r i'))

section Scale

variable {a p : Nat} (per : ∀ t, a ≤ t → cell (t + p) 0 = cell t 0)
include per

theorem longB_per (s L : Nat) (hs : a ≤ s) : longB (s + p) L = longB s L := by
  simp only [longB]
  congr 1; funext k
  rw [show s + p + k = (s + k) + p by omega, per _ (by omega), per s hs]

theorem reduce_mul (t : Nat) (ht : a ≤ t) : ∀ m, chg (t + m * p) = chg t ∧
    ∀ L, longB (t + m * p + 1) L = longB (t + 1) L := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    refine ⟨by rw [chg_per per _ (by omega), ih.1], fun L => ?_⟩
    rw [show t + m * p + p + 1 = (t + m * p + 1) + p by omega, longB_per per _ _ (by omega), ih.2 L]

/-- The changes whose next run lasts at least `L` ticks, in one period. -/
def fcount (a p L : Nat) : Nat :=
  ((List.range p).filter fun k => chg (a + k) && longB (a + k + 1) L).length

omit per in
theorem fcount_sub {L L' : Nat} (h : L ≤ L') :
    List.Sublist ((List.range p).filter fun k => chg (a + k) && longB (a + k + 1) L')
      ((List.range p).filter fun k => chg (a + k) && longB (a + k + 1) L) := by
  have e : ((List.range p).filter fun k => chg (a + k) && longB (a + k + 1) L') =
      ((List.range p).filter fun k => chg (a + k) && longB (a + k + 1) L).filter
        (fun k => chg (a + k) && longB (a + k + 1) L') := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    cases h1 : chg (a + k) <;> cases h2 : longB (a + k + 1) L' <;> simp
    exact longB_mono h h2
  rw [e]; exact List.filter_sublist

/-- A change at `t ≥ a` reduced into the first period. -/
theorem reduce (t : Nat) (ht : a ≤ t) (hp : 0 < p) : ∃ k, k < p ∧ chg (a + k) = chg t ∧
    ∀ L, longB (a + k + 1) L = longB (t + 1) L := by
  refine ⟨(t - a) % p, Nat.mod_lt _ hp, ?_⟩
  have := reduce_mul per (a + (t - a) % p) (by omega) ((t - a) / p)
  have e : a + (t - a) % p + (t - a) / p * p = t := by
    have := Nat.mod_add_div (t - a) p; rw [Nat.mul_comm] at this; omega
  rw [e] at this
  exact ⟨this.1.symm, fun L => (this.2 L).symm⟩

theorem fcount_pos {L s : Nat} (hp : 0 < p) (hs : a + 1 ≤ s) (hc : chg (s - 1) = true)
    (hl : longB s L = true) : 1 ≤ fcount a p L := by
  obtain ⟨k, hk, h1, h2⟩ := reduce per (s - 1) (by omega) hp
  apply List.length_pos_iff_exists_mem.mpr
  refine ⟨k, ?_⟩
  simp only [List.mem_filter, List.mem_range, hk, true_and, Bool.and_eq_true]
  rw [h1, h2 L, show s - 1 + 1 = s by omega]
  exact ⟨hc, hl⟩

/-- Equal counts at two thresholds: every late run reaching the first reaches the second. -/
theorem clean_of_eq {L L' : Nat} (h : L ≤ L') (hp : 0 < p) (he : fcount a p L' = fcount a p L)
    (s : Nat) (hs : a + 1 ≤ s) (hc : chg (s - 1) = true) (hl : longB s L = true) :
    longB s L' = true := by
  have heq := List.Sublist.eq_of_length (fcount_sub (a := a) (p := p) h) he
  obtain ⟨k, hk, h1, h2⟩ := reduce per (s - 1) (by omega) hp
  have hmem : k ∈ (List.range p).filter fun k => chg (a + k) && longB (a + k + 1) L := by
    simp only [List.mem_filter, List.mem_range, hk, true_and, Bool.and_eq_true]
    rw [h1, h2 L, show s - 1 + 1 = s by omega]; exact ⟨hc, hl⟩
  rw [← heq] at hmem
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hmem
  have := hmem.2.2
  rwa [h2 L', show s - 1 + 1 = s by omega] at this

/-- **Scale selection.** With at most `r` changes per period and a long enough period, some scale
`i < r` has no run length in `[av r i, av r (i + 1))`. -/
theorem scale_exists {r : Nat} (hpos : 1 ≤ nch a p) (hr : nch a p ≤ r)
    (hp : (r + 1) * av r r ≤ p) :
    ∃ i, i < r ∧ ∀ s, a + 1 ≤ s → chg (s - 1) = true → longB s (av r i) = true →
      longB s (av r (i + 1)) = true := by
  have hp0 : 0 < p := by
    have h1 : 1 * 1 ≤ (r + 1) * av r r := Nat.mul_le_mul (by omega) (av_pos r r)
    omega
  -- the count at scale `0` is the number of changes
  have f0 : fcount a p (av r 0) ≤ r := by
    have : fcount a p (av r 0) = nch a p := by
      simp only [fcount, nch]
      congr 1; apply List.filter_congr; intro k _
      have : longB (a + k + 1) (av r 0) = true := by
        rw [longB_iff]; intro i hi; rw [show i = 0 by simp [av] at hi; omega]
      rw [this, Bool.and_true]
    omega
  -- a run of length `av r r` exists
  have fr : 1 ≤ fcount a p (av r r) := by
    obtain ⟨k, hk, hq⟩ := quiet_window per (r := r) (A := av r r) (x := a + p) (by omega) hr hp
    let y := a + p + k * av r r
    obtain ⟨s, e, ⟨hse, hs1, he1, hconst⟩, hsy, hye, hys⟩ := run_of per hpos y (by omega)
    have hlong : longB s (av r r) = true := by
      rw [longB_iff]; intro i hi
      apply hconst
      apply Classical.byContradiction; intro hlt
      -- the change at `e - 1` would lie inside the quiet window
      have := hq (e - 1 - y) (by omega)
      rw [show y + (e - 1 - y) = e - 1 by omega] at this
      rw [he1] at this; exact absurd this (by decide)
    exact fcount_pos per hp0 (by omega) hs1 hlong
  -- pigeonhole on the non-increasing counts
  have mono : ∀ i, fcount a p (av r (i + 1)) ≤ fcount a p (av r i) := fun i =>
    (fcount_sub (Nat.le_of_lt (av_lt r i))).length_le
  have : ∃ i, i < r ∧ fcount a p (av r (i + 1)) = fcount a p (av r i) := by
    apply Classical.byContradiction; intro hno
    have dec : ∀ i, i ≤ r → fcount a p (av r i) + i ≤ fcount a p (av r 0) := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := mono i
        have h3 : fcount a p (av r (i + 1)) ≠ fcount a p (av r i) := fun h => hno ⟨i, by omega, h⟩
        omega
    have := dec r (Nat.le_refl _)
    omega
  obtain ⟨i, hi, he⟩ := this
  exact ⟨i, hi, fun s hs hc hl => clean_of_eq per (Nat.le_of_lt (av_lt r i)) hp0 he s hs hc hl⟩

end Scale

/-! ### Assembly -/

theorem good_weaken {p u w : Nat} (h : Good p u (w + 1)) : Good p u w := by
  obtain ⟨hag, z, hz⟩ := h
  exact ⟨fun q h1 h2 => hag q h1 (by omega), z, fun q h1 h2 => hz q h1 (by omega)⟩

theorem run_const {s e : Nat} (h : Run s e) (t : Nat) (h1 : s ≤ t) (h2 : t < e) :
    cell t 0 = cell s 0 := by
  have := h.2.2.2 (t - s) (by omega); rwa [show s + (t - s) = t by omega] at this

theorem run_end {s e : Nat} (h : Run s e) : cell e 0 = !cell s 0 := by
  have hc := h.2.2.1
  have := run_const h (e - 1) (by have := h.1; omega) (by have := h.1; omega)
  simp only [chg] at hc
  rw [show e - 1 + 1 = e by have := h.1; omega, this] at hc
  cases h1 : cell s 0 <;> cases h2 : cell e 0 <;> simp_all

/-- No run end strictly inside a run. -/
theorem no_end_inside {s e u : Nat} (h : Run s e) (h1 : s < u) (h2 : u < e) : chg (u - 1) = false := by
  simp only [chg, bne_eq_false_iff_eq]
  rw [run_const h _ (by omega) (by omega), show u - 1 + 1 = u by omega, run_const h u (by omega) h2]

section Assemble

variable {a p : Nat} (per : ∀ t, a ≤ t → cell (t + p) 0 = cell t 0)
include per

/-- At a clean scale every window of `n` ticks meets a run of length at least `Lg`. -/
theorem meet {r A Lg : Nat} (hA : 1 ≤ A) (hpos : 1 ≤ nch a p) (hr : nch a p ≤ r)
    (hp : (r + 1) * A ≤ p)
    (clean : ∀ s, a + 1 ≤ s → chg (s - 1) = true → longB s A = true → longB s Lg = true)
    (x : Nat) (hx : a + p ≤ x) :
    ∃ s e y, Run s e ∧ s + Lg ≤ e ∧ x ≤ y ∧ y < x + nOf r A ∧ s ≤ y ∧ y < e ∧ y < s + p := by
  obtain ⟨k, hk, hq⟩ := quiet_window per (r := r) (A := A) (x := x) (by omega) hr hp
  let y := x + k * A
  obtain ⟨s, e, hrun, hsy, hye, hys⟩ := run_of per hpos y (by omega)
  have hlong : longB s A = true := by
    rw [longB_iff]; intro i hi
    apply hrun.2.2.2
    apply Classical.byContradiction; intro hlt
    have := hq (e - 1 - y) (by omega)
    rw [show y + (e - 1 - y) = e - 1 by omega, hrun.2.2.1] at this
    exact absurd this (by decide)
  have hL := clean s (by omega) hrun.2.1 hlong
  rw [longB_iff] at hL
  have hLe : s + Lg ≤ e := by
    apply Classical.byContradiction; intro hlt
    have h2 := hrun.2.2.1
    have hlt1 : e - 1 < e := by have := hrun.1; omega
    simp only [chg] at h2
    rw [show e - 1 = s + (e - 1 - s) by have := hrun.1; omega, hL _ (by omega),
      show s + (e - 1 - s) + 1 = s + (e - s) by have := hrun.1; omega, hL _ (by omega)] at h2
    simp at h2
  have hky : k * A + A ≤ (r + 1) * A := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨s, e, y, hrun, hLe, by omega, by simp only [nOf]; omega, hsy, hye, hys⟩

end Assemble

section Cases

variable {a p : Nat} (per : ∀ t, a ≤ t → cell (t + p) 0 = cell t 0)
include per

theorem black_good {s e j : Nat} (hrun : Run s e) (hl : s + 9 * j ≤ e) (hc : cell s 0 = true)
    (ha : a + 9 * j ≤ e) : Good p e (2 * j) :=
  good_black per ha (fun s' hs' => by rw [run_const hrun _ (by omega) (by omega)]; exact hc)

/-- **The chain.** After a late black long run ending at `T`, every long run end is good, and
on every later white long run cell `1` agrees with one period later. -/
theorem chain {r A Lg : Nat} (hA : 1 ≤ A) (hpos : 1 ≤ nch a p) (hr : nch a p ≤ r)
    (hp : (r + 1) * A ≤ p)
    (clean : ∀ s, a + 1 ≤ s → chg (s - 1) = true → longB s A = true → longB s Lg = true)
    (hLg : 9 * jOf (nOf r A) + nOf r A + 1 ≤ Lg) {sB T : Nat} (hB : Run sB T) (hBl : sB + Lg ≤ T)
    (hBc : cell sB 0 = true) (hlate : a + 2 * p + nOf r A + 9 * jOf (nOf r A) + 1 ≤ sB) :
    ∀ e, T ≤ e → ∀ s, Run s e → s + Lg ≤ e →
      Good p e (2 * jOf (nOf r A)) ∧
        (cell s 0 = false → ∀ t, s ≤ t → t < e → cell (t + p) 1 = cell t 1) := by
  have meet' := meet per hA hpos hr hp clean
  generalize hn : nOf r A = n at *
  generalize hjj : jOf n = j at *
  have hj : j = 2 * n + 2 := by rw [← hjj]; rfl
  have goodT : Good p T (2 * j) := black_good per hB (by omega) hBc (by omega)
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro hTe s hrun hlen
    rcases Nat.eq_or_lt_of_le hTe with hTe | hTe
    · subst hTe
      refine ⟨goodT, fun hw => ?_⟩
      have h1 := run_const hrun (T - 1) (by omega) (by omega)
      have h2 := run_const hB (T - 1) (by omega) (by omega)
      rw [h1, hw] at h2; rw [hBc] at h2; exact absurd h2 (by decide)
    · have hsT : T ≤ s := by
        apply Classical.byContradiction; intro hlt
        have := no_end_inside hrun (u := T) (by omega) hTe
        rw [hB.2.2.1] at this; exact absurd this (by decide)
      by_cases hc : cell s 0 = true
      · refine ⟨black_good per hrun (by omega) hc (by omega), fun hw => ?_⟩
        rw [hc] at hw; exact absurd hw (by decide)
      · have hw : cell s 0 = false := by cases h : cell s 0 <;> simp_all
        -- the previous long run ends within `n` before `s`
        obtain ⟨s', e', y, hrun', hlen', hy1, hy2, hsy, hye, _⟩ :=
          meet' (s - n) (by omega)
        have he's : e' ≤ s := by
          apply Classical.byContradiction; intro hlt
          have := no_end_inside hrun' (u := s) (by omega) (by omega)
          rw [hrun.2.1] at this; exact absurd this (by decide)
        obtain ⟨e0, he0a, he0s, he0n, hg⟩ : ∃ e0, a ≤ e0 ∧ e0 ≤ s ∧ s - e0 ≤ n ∧ Good p e0 (2 * j) := by
          by_cases hTe' : T ≤ e'
          · exact ⟨e', by omega, he's, by omega,
              (ih e' (by omega) hTe' s' hrun' hlen').1⟩
          · exact ⟨T, by omega, hsT, by omega, goodT⟩
        have gw := good_white per (e0 := e0) (t0 := s) (e := e) (j := j) (n := n) he0a he0s he0n
          (by omega) (by omega) hg (fun t h1 h2 => by rw [run_const hrun t h1 h2]; exact hw)
        exact ⟨good_weaken gw.2, fun _ => gw.1⟩

theorem run_shift {s e : Nat} (h : Run s e) (hs : a + 1 ≤ s) : Run (s + p) (e + p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, ?_, ?_, fun k hk => ?_⟩
  · rw [show s + p - 1 = (s - 1) + p by omega, chg_per per _ (by omega)]; exact h2
  · rw [show e + p - 1 = (e - 1) + p by omega, chg_per per _ (by omega)]; exact h3
  · rw [show s + p + k = (s + k) + p by omega, per _ (by omega), per s (by omega)]
    exact h4 k (by omega)

theorem run_shift_mul {s e : Nat} (h : Run s e) (hs : a + 1 ≤ s) :
    ∀ m, Run (s + m * p) (e + m * p) ∧ cell (s + m * p) 0 = cell s 0 := by
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    refine ⟨run_shift per ih.1 (by omega), ?_⟩
    rw [per _ (by omega), ih.2]

end Cases

/-! ### The theorem -/

/-- **Few changes, bounded period.** For every `r` there is `N` such that no period of length
`p ≥ N` of the single-seed center, at any onset `a`, has at most `r` color changes in one
period (counted cyclically, `nch a p`). -/
theorem few_changes (r : Nat) : ∃ N, ∀ a p, N ≤ p → (∀ t, a ≤ t → cell (t + p) 0 = cell t 0) →
    nch a p ≤ r → False := by
  refine ⟨(r + 1) * av r r + 1, fun a p hN per hr => ?_⟩
  have hp0 : 0 < p := by omega
  by_cases hpos : 1 ≤ nch a p
  · have hpr : (r + 1) * av r r ≤ p := by omega
    obtain ⟨i, hi, clean⟩ := scale_exists per hpos hr hpr
    have hA : 1 ≤ av r i := av_pos r i
    have hpA : (r + 1) * av r i ≤ p :=
      Nat.le_trans (Nat.mul_le_mul_left _ (av_mono r (Nat.le_of_lt hi))) hpr
    have hLg : Mthr r (av r i) ≤ av r (i + 1) := Nat.le_max_right _ _
    have meet' := meet per hA hpos hr hpA clean
    have chain' : ∀ sB T, Run sB T → sB + av r (i + 1) ≤ T → cell sB 0 = true →
        a + 2 * p + nOf r (av r i) + 9 * jOf (nOf r (av r i)) + 1 ≤ sB →
        ∀ e, T ≤ e → ∀ s, Run s e → s + av r (i + 1) ≤ e →
          Good p e (2 * jOf (nOf r (av r i))) ∧
            (cell s 0 = false → ∀ t, s ≤ t → t < e → cell (t + p) 1 = cell t 1) :=
      fun sB T h1 h2 h3 h4 =>
        chain per hA hpos hr hpA clean (by simp only [Mthr] at hLg; omega) h1 h2 h3 h4
    have hpad : Rule30ArbitraryWhitePadding.paddingThreshold (nOf r (av r i)) ≤ av r (i + 1) := by
      simp only [Mthr] at hLg; omega
    generalize hA' : av r i = A at *
    generalize hLg' : av r (i + 1) = Lg at *
    generalize hn : nOf r A = n at *
    have hn1 : 1 ≤ n := by
      have h := Nat.mul_le_mul (show 1 ≤ r + 1 by omega) hA
      rw [← hn]; simp only [nOf]; omega
    generalize hjj : jOf n = j at *
    have hj : j = 2 * n + 2 := by rw [← hjj]; rfl
    by_cases hM : ∃ s e, Run s e ∧ s + Lg ≤ e ∧ a + 1 ≤ s ∧ cell s 0 = true
    · -- a black long run: shift it late and run the chain
      obtain ⟨s0, e0, hrun0, hlen0, hs0, hc0⟩ := hM
      let m := a + 2 * p + n + 9 * j + 1
      obtain ⟨hrunB, hcB⟩ := run_shift_mul per hrun0 hs0 m
      have hmp : m ≤ m * p := Nat.le_mul_of_pos_right m hp0
      have hch := chain' _ _ hrunB (by omega) (by rw [hcB]; exact hc0) (by omega)
      apply Rule30MaskedJen.masked_jen_center hp0 per (e0 + m * p + n + 1)
      intro t ht hwt
      obtain ⟨s, e, y, hrun, hlen, hy1, hy2, hsy, hye, _⟩ := meet' (t + 1 - n) (by omega)
      by_cases hte : t < e
      · have hcs : cell s 0 = false := by rw [← run_const hrun t (by omega) hte]; exact hwt
        have hsT : e0 + m * p ≤ s := by
          apply Classical.byContradiction; intro hlt
          have := no_end_inside hrun (u := e0 + m * p) (by omega) (by omega)
          rw [hrunB.2.2.1] at this; exact absurd this (by decide)
        exact (hch e (by omega) s hrun hlen).2 hcs t (by omega) hte
      · have hg := (hch e (by omega) s hrun hlen).1
        have := stretch_agree per (e0 := e) (j := j) (n := n) (by omega) (by omega) hg (t - e) (by omega)
        rwa [show e + (t - e) = t by omega] at this
    · -- every long run is white: islands separated by long white gaps
      have hW : ∀ s e, Run s e → s + Lg ≤ e → a + 1 ≤ s → cell s 0 = false := by
        intro s e h1 h2 h3
        cases hc : cell s 0
        · rfl
        · exact absurd ⟨s, e, h1, h2, h3, hc⟩ hM
      let LW : Nat → Prop := fun u => ∃ s0, Run s0 u ∧ s0 + Lg ≤ u ∧ a + p ≤ s0
      have next : ∀ u, LW u → ∃ u', LW u' ∧ Rule30Certificates.PeriodBudget.Island n u u' := by
        intro u ⟨s0, hr0, hl0, hs0⟩
        obtain ⟨s', e', y, hrun', hlen', hy1, hy2, hsy, hye, hys⟩ := meet' u (by omega)
        have hus : u ≤ s' := by
          apply Classical.byContradiction; intro hlt
          have := no_end_inside hrun' (u := u) (by omega) (by omega)
          rw [hr0.2.2.1] at this; exact absurd this (by decide)
        have hcu : cell u 0 = true := by rw [run_end hr0, hW s0 u hr0 hl0 (by omega)]; rfl
        have hcs' : cell s' 0 = false := hW s' e' hrun' hlen' (by omega)
        have hus' : u < s' := by
          rcases Nat.eq_or_lt_of_le hus with h | h
          · rw [h] at hcu; rw [hcu] at hcs'; exact absurd hcs' (by decide)
          · exact h
        have hblack : cell (s' - 1) 0 = true := by
          have := hrun'.2.1
          simp only [chg] at this
          rw [show s' - 1 + 1 = s' by omega, hcs'] at this
          cases h : cell (s' - 1) 0 <;> simp_all
        refine ⟨e', ⟨s', hrun', hlen', by omega⟩, s' - 1 - u, by omega, ?_, ?_, ?_⟩
        · rw [show u + (s' - 1 - u) = s' - 1 by omega]; exact hblack
        · show u + (s' - 1 - u) + 1 + Rule30ArbitraryWhitePadding.paddingThreshold n ≤ e'
          omega
        · intro t h1 h2
          show cell t 0 = false
          rw [run_const hrun' t (by omega) h2]; exact hcs'
      obtain ⟨s1, e1, y1, hrun1, hlen1, hy11, _, hsy1, hye1, hys1⟩ := meet' (a + 2 * p) (by omega)
      have h0 : LW e1 := ⟨s1, hrun1, hlen1, by omega⟩
      let seq : Nat → {u // LW u} := fun m => Nat.rec (motive := fun _ => {u // LW u}) ⟨e1, h0⟩
        (fun _ v => ⟨Classical.choose (next v.1 v.2), (Classical.choose_spec (next v.1 v.2)).1⟩) m
      apply Rule30Certificates.PeriodBudget.no_island_schedule (n := n) hp0 (by omega) per
        (fun m => (seq m).1)
      · show a ≤ e1
        have := hrun1.1; omega
      · intro m
        exact (Classical.choose_spec (next (seq m).1 (seq m).2)).2
  · -- no change at all: the center is eventually constant
    have hz : nch a p = 0 := by omega
    apply center_not_eventually_constant
    refine ⟨a, cell a 0, fun t ht => ?_⟩
    have nochg : ∀ u, a ≤ u → chg u = false := by
      intro u hu
      obtain ⟨k, hk, h1, _⟩ := reduce per u hu hp0
      rw [← h1]
      cases hc : chg (a + k)
      · rfl
      · have := nch_pos (x := a) hk hc; omega
    have := const_of_no_change a (t - a) (fun i _ => nochg (a + i) (by omega))
    rwa [show a + (t - a) = t by omega] at this

end Rule30FewChanges
end Ruliology.CellularAutomata
