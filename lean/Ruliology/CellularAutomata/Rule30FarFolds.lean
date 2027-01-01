module

public import Ruliology.CellularAutomata.Rule30UnbalancedMirror
public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30AutomaticBridge
public import Ruliology.CellularAutomata.Rule30Certificates.WhiteInflowEleven
public import Ruliology.CellularAutomata.Rule30Certificates.WhiteInflowTwelve
public import Ruliology.CellularAutomata.Rule30Certificates.WhiteInflowThirteen

/-!
# Beside a column of period at most 13 no far fold repeats

Take a row with a leftmost black cell in which column `i` has a period `P ≤ 13` from some tick on, and `b ≥ 60`. Then the XOR of the
cell `i + b` with any function of the cells `i - b - 1, …, i + b - 1` is not eventually periodic (`far_not_periodic`). So no fold
`x (i - b) ⊕ x (i + b)` repeats, and no XOR of a set of cells that reaches `b` places to the right and at most `b + 1` to the left.
`Rule30UnbalancedMirror.xor_not_periodic` is the case without the cells `i - b - 1` and `i - b`, for every `P` and `b`.

`not_periodic_of_dark` is the statement for every period and every `b ≥ 1`, if from some tick on no white diagonal of length `b - 1` or
`b` ends at a white cell of column `i`.

**Proof.** Compare two late ticks at the same place of the periods of the column and the XOR, whose rows agree nearer to `i` than `b`
places. Column `i` has the same future. If the cells `i - b` differ, then by `Rule30CoincidentForks` the cells `i + b` differ and the
cells from `i + b - 1` inward are white, one per tick, down to a white cell of column `i` after `b - 1` ticks. If they agree and the
cells `i - b - 1` differ, one of the two rows has such a diagonal from `i + b` on, of length `b` (`west_agree_next`): going back from
its end, the ORs of two neighboring cells differ at every tick, and the two cells before them are equal (`or_back`).

Beside a column of period at most 13 with a black cell in it no white diagonal of length 59 ends at a white cell (`dark`): the
search of `Rule30WhiteInflow` goes back from its end and finds no history. By computation 59 is the least such length: at period 13
there are such diagonals of length 58, from right sides that need not come from a row with a leftmost black cell. So both cells on
the left agree, a repeating XOR gives the cell `i + b`, and `Rule30UnbalancedMirror.no_unbalanced` excludes this.

The proof does not extend to all periods: beside columns of period 36 there are white diagonals of every length
(`Rule30WhiteDiagonalSearch.period_36`). No repeating column is excluded.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FarFolds
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30CoincidentForks
open Rule30WhiteInflow (Hist)
open Rule30AutomaticBridge (eq_of_mod_eq)

/-- The history of the row `x` from tick `t` on, with column `i` at `0`. -/
def hist (x : Int → Bool) (i : Int) (t : Nat) : Nat → Int → Bool := fun k p => evol x (t + k) (i + p)

theorem hist_isR30 (x : Int → Bool) (i : Int) (t : Nat) : IsR30 (hist x i t) := fun k p => by
  show rule (evol x (t + k) (i + p - 1)) (evol x (t + k) (i + p)) (evol x (t + k) (i + p + 1)) = _
  unfold hist
  rw [show i + p - 1 = i + (p - 1) by omega, show i + p + 1 = i + (p + 1) by omega]

/-- Two rows with the same future in column `i` that agree nearer to `i` than `n + 1` places agree at `i - (n + 1)`, if no white
diagonal from `i + n` ends beside a white cell of column `i`. -/
theorem west_agree {x : Int → Bool} {i : Int} {u v n : Nat} (hc : ∀ r, evol x (u + r) i = evol x (v + r) i)
    (hw : ∀ p, i - n ≤ p → p ≤ i + n → evol x u p = evol x v p)
    (dark : ¬ (hist x i u n 0 = false ∧ liveDiag (hist x i u) n)) :
    evol x u (i - (n + 1 : Nat)) = evol x v (i - (n + 1 : Nat)) := by
  refine Classical.byContradiction fun d => ?_
  have c (k : Nat) : hist x i u k 0 = hist x i v k 0 := by simpa [hist] using hc k
  have west : westFirstDiff (hist x i u) (hist x i v) 0 n :=
    ⟨fun j _ hj => hw _ (by omega) (by omega), by simpa only [hist, Int.sub_eq_add_neg, Nat.add_zero] using d⟩
  have near : ∀ j : Nat, 1 ≤ j → j ≤ n → hist x i u 0 j = hist x i v 0 j := fun j _ hj => hw _ (by omega) (by omega)
  by_cases e : hist x i u 0 (n + 1 : Nat) = hist x i v 0 (n + 1 : Nat)
  · refine west_before_east_impossible _ _ (hist_isR30 x i u) (hist_isR30 x i v) n west (fun j h1 hj => ?_) (fun k _ => c k) (c _)
    by_cases h : j = n + 1
    · rw [h]; exact e
    · exact near j h1 (by omega)
  · exact dark (coincident_fork_requires_white_and_live _ _ (hist_isR30 x i u) (hist_isR30 x i v) n west ⟨near, e⟩ fun k _ => c k)

/-- One tick for two rows with the cells `a c` in common and then `x y` and `z w`: if the ORs of the cells two and three differ
after it, then `a = c` and the ORs of `x y` and `z w` differ. -/
theorem or_back : ∀ a c x y z w : Bool, (rule a c x || rule c x y) ≠ (rule a c z || rule c z w) →
    a = c ∧ (x || y) ≠ (z || w) := by decide

/-- As `west_agree`, one place further left: if the rows agree at `i - b, …, i + b - 1`, they agree at `i - (b + 1)`, if no white
diagonal from `i + b` ends beside a white cell of column `i`. -/
theorem west_agree_next {x : Int → Bool} {i : Int} {u v b : Nat} (hb : 1 ≤ b) (hc : ∀ r, evol x (u + r) i = evol x (v + r) i)
    (hw : ∀ p, i - b ≤ p → p < i + b → evol x u p = evol x v p)
    (darkU : ¬ (hist x i u b 0 = false ∧ liveDiag (hist x i u) b))
    (darkV : ¬ (hist x i v b 0 = false ∧ liveDiag (hist x i v) b)) :
    evol x u (i - (b + 1 : Nat)) = evol x v (i - (b + 1 : Nat)) := by
  refine Classical.byContradiction fun d => ?_
  have hU := hist_isR30 x i u
  have hV := hist_isR30 x i v
  have c (k : Nat) : hist x i u k 0 = hist x i v k 0 := by simpa [hist] using hc k
  have west : westFirstDiff (hist x i u) (hist x i v) 0 b :=
    ⟨fun j _ hj => hw _ (by omega) (by omega), by simpa only [hist, Int.sub_eq_add_neg, Nat.add_zero] using d⟩
  have near : ∀ j : Nat, 1 ≤ j → j ≤ b - 1 → hist x i u 0 j = hist x i v 0 j := fun j _ hj => hw _ (by omega) (by omega)
  have same : ∀ s j : Nat, s + j < b → hist x i u s j = hist x i v s j := fun s j h => by
    by_cases z : j = 0
    · subst z; exact c s
    · exact eastAgree_march _ _ hU hV (b - 1) s (by omega) near (fun k _ => c k) j (by omega) (by omega)
  have last := (westFirstDiff_march _ _ hU hV b b (Nat.le_refl b) west fun k _ => c k).2
  have next := c (b + 1)
  rw [hU, hV] at next
  have white : hist x i u b 0 = false ∧ hist x i u b 1 ≠ hist x i v b 1 := by
    have cb := c b
    simp only [show ((b - b + 1 : Nat) : Int) = 1 by omega] at last
    revert next last cb
    simp only [show (0 : Int) - 1 = -1 from rfl, show (0 : Int) + 1 = 1 from rfl]
    cases hist x i u b (-1) <;> cases hist x i v b (-1) <;> cases hist x i u b 0 <;> cases hist x i v b 0 <;>
      cases hist x i u b 1 <;> cases hist x i v b 1 <;> simp [rule]
  -- the ORs of the cells `m + 1`, `m + 2` at tick `b - 1 - m`
  have ors : ∀ m s, s + m + 1 = b → (hist x i u s (m + 1 : Nat) || hist x i u s (m + 2 : Nat)) ≠
      (hist x i v s (m + 1 : Nat) || hist x i v s (m + 2 : Nat)) ∧
      (1 ≤ m → hist x i u s (m - 1 : Nat) = hist x i u s m) := by
    intro m
    induction m with
    | zero =>
      intro s hs
      refine ⟨fun e => white.2 ?_, fun h => by omega⟩
      rw [← hs, hU, hV]
      have := c s
      simp only [Nat.zero_add, show (1 : Int) - 1 = 0 from rfl, show (1 : Int) + 1 = 2 from rfl, rule] at this e ⊢
      rw [this]; congr 1
    | succ m ih =>
      intro s hs
      have e := (ih (s + 1) (by omega)).1
      rw [hU, hU, hV, hV] at e
      simp only [show ((m + 1 : Nat) : Int) - 1 = m by omega, show ((m + 1 : Nat) : Int) + 1 = (m + 2 : Nat) by omega,
        show ((m + 2 : Nat) : Int) - 1 = (m + 1 : Nat) by omega, show ((m + 2 : Nat) : Int) + 1 = (m + 3 : Nat) by omega] at e
      rw [← same s m (by omega), ← same s (m + 1) (by omega)] at e
      have := or_back _ _ _ _ _ _ e
      exact ⟨this.2, fun _ => this.1⟩
  -- a row that is white at `b` keeps the diagonal white
  have live {h : Nat → Int → Bool} (hh : IsR30 h) (h0 : h 0 b = false)
      (eq : ∀ m s, s + m + 1 = b → 1 ≤ m → h s (m - 1 : Nat) = h s m) : liveDiag h b := by
    intro s
    induction s with
    | zero => intro _; exact h0
    | succ s ih =>
      intro hs
      have w := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, b - (s + 1) = m + 1 := ⟨b - (s + 1) - 1, by omega⟩
      have e := eq (m + 1) s (by omega) (by omega)
      rw [show b - s = m + 2 by omega] at w
      rw [hm, hh, show ((m + 1 : Nat) : Int) - 1 = m by omega, show ((m + 1 : Nat) : Int) + 1 = (m + 2 : Nat) by omega, w]
      rw [Nat.add_sub_cancel] at e
      rw [e]; cases h s (m + 1 : Nat) <;> rfl
  have first := (ors (b - 1) 0 (by omega)).1
  rw [show b - 1 + 1 = b by omega] at first
  cases hu : hist x i u 0 b
  · exact darkU ⟨white.1, live hU hu fun m s h1 h2 => (ors m s h1).2 h2⟩
  · refine darkV ⟨(c b).symm.trans white.1, live hV ?_ fun m s h1 h2 => ?_⟩
    · cases hv : hist x i v 0 b
      · rfl
      · rw [hu, hv] at first; exact absurd rfl first
    · rw [← same s (m - 1) (by omega), ← same s m (by omega)]; exact (ors m s h1).2 h2

/-- A column of period at most 13 has one of the periods 7 to 13. -/
theorem no_hist {P : Nat} (hP : 0 < P) (h13 : P ≤ 13) (R : Nat → Nat → Bool) : ¬ Hist R 59 P := by
  intro H
  have twice {m Q : Nat} (h : m * P = Q) (hm : 0 < m) : Hist R 59 Q := by
    refine ⟨H.step, H.white, fun k hk => ?_, ?_⟩
    · subst h
      have : ∀ m, k + m * P ≤ 59 → R (k + m * P) 0 = R k 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          intro h
          rw [Nat.succ_mul] at h ⊢
          rw [← Nat.add_assoc, H.period _ (by omega), ih (by omega)]
      exact this m hk
    · obtain ⟨k, hk, b⟩ := H.letter
      exact ⟨k, Nat.lt_of_lt_of_le hk (h ▸ Nat.le_mul_of_pos_left P hm), b⟩
  match P, hP, h13 with
  | 1, _, _ => exact Rule30WhiteInflow.none_7 R (twice (m := 7) rfl (by decide))
  | 2, _, _ => exact Rule30WhiteInflow.none_8 R (twice (m := 4) rfl (by decide))
  | 3, _, _ => exact Rule30WhiteInflow.none_9 R (twice (m := 3) rfl (by decide))
  | 4, _, _ => exact Rule30WhiteInflow.none_8 R (twice (m := 2) rfl (by decide))
  | 5, _, _ => exact Rule30WhiteInflow.none_10 R (twice (m := 2) rfl (by decide))
  | 6, _, _ => exact Rule30WhiteInflow.none_12 R (twice (m := 2) rfl (by decide))
  | 7, _, _ => exact Rule30WhiteInflow.none_7 R H
  | 8, _, _ => exact Rule30WhiteInflow.none_8 R H
  | 9, _, _ => exact Rule30WhiteInflow.none_9 R H
  | 10, _, _ => exact Rule30WhiteInflow.none_10 R H
  | 11, _, _ => exact Rule30WhiteInflow.none_11 R H
  | 12, _, _ => exact Rule30WhiteInflow.none_12 R H
  | 13, _, _ => exact Rule30WhiteInflow.none_13 R H

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- Beside a column of period `P ≤ 13` no white diagonal of length 59 or more ends at a late white cell of the column. -/
theorem dark {i : Int} {T P : Nat} (hP : 0 < P) (h13 : P ≤ 13) (hc : ∀ t, T ≤ t → evol x (t + P) i = evol x t i)
    {u n : Nat} (hu : T ≤ u) (hn : 59 ≤ n) : ¬ (hist x i u n 0 = false ∧ liveDiag (hist x i u) n) := by
  rintro ⟨w, live⟩
  refine no_hist hP h13 (fun k j => evol x (u + n - k) (i + j)) ⟨fun k hk j => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · have e := evol_left x (u + n - (k + 1)) (i + (j + 1 : Nat))
    rw [show u + n - (k + 1) + 1 = u + n - k by omega, show i + ((j + 1 : Nat) : Int) - 1 = i + j by omega,
      show i + ((j + 1 : Nat) : Int) + 1 = i + (j + 2 : Nat) by omega] at e
    rw [e]; simp
  · by_cases z : k = 0
    · subst z; simpa [hist] using w
    · have := live (n - k) (by omega)
      rw [hist, show n - (n - k) = k by omega, show u + (n - k) = u + n - k by omega] at this
      exact this
  · have := hc (u + n - (k + P)) (by omega)
    rw [show u + n - (k + P) + P = u + n - k by omega] at this
    simpa using this.symm
  · refine Classical.byContradiction fun no => no_column_eventually_constant hlo hzero i ⟨u + n - P + 1, false, ?_⟩
    have white : ∀ k, k < P → evol x (u + n - k) i = false := fun k hk => by
      cases b : evol x (u + n - k) i
      · rfl
      · exact absurd ⟨k, hk, by simpa using b⟩ no
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      by_cases h : t ≤ u + n
      · have := white (u + n - t) (by omega)
        rwa [show u + n - (u + n - t) = t by omega] at this
      · have := hc (t - P) (by omega)
        rw [show t - P + P = t by omega] at this
        rw [this]; exact ih (t - P) (by omega) (by omega)

/-- **No relation if the left side follows.** Let column `i` be eventually periodic and `b ≥ 1`. Suppose that for late ticks `u`, `v`
with the same residue modulo `P` and the same future in column `i`, rows that agree nearer to `i` than `b` places agree at `i - b` and
`i - (b + 1)` too. Then no function `g` of the cells `i - b - 1, …, i + b - 1` has an eventually periodic XOR with the cell `i + b`. -/
theorem not_periodic_of_west (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat) (hb : 1 ≤ b) {P : Nat} (hP : 0 < P)
    (hw : ∃ S, ∀ u v, S ≤ u → S ≤ v → u % P = v % P → (∀ r, evol x (u + r) i = evol x (v + r) i) →
      (∀ p, i - b < p → p < i + b → evol x u p = evol x v p) →
      evol x u (i - b) = evol x v (i - b) ∧ evol x u (i - (b + 1 : Nat)) = evol x v (i - (b + 1 : Nat)))
    (g : (Int → Bool) → Bool) (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  intro h
  obtain ⟨S, hw⟩ := hw
  obtain ⟨T, q, hq, col, out⟩ := common_period hc h
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  refine Rule30UnbalancedMirror.no_unbalanced hlo hzero i hc n ⟨max S T, P * q, Nat.mul_pos hP hq, fun u v hu hv hm near => ?_⟩
  have hmq : u % q = v % q := by rw [← Nat.mod_mul_left_mod u P q, hm, Nat.mod_mul_left_mod]
  have hmP : u % P = v % P := by rw [← Nat.mod_mul_right_mod u P q, hm, Nat.mod_mul_right_mod]
  have center : ∀ r, evol x (u + r) i = evol x (v + r) i := fun r =>
    eq_of_mod_eq (f := fun t => evol x t i) col (by omega) (by omega) (by rw [Nat.add_mod, hmq, ← Nat.add_mod])
  obtain ⟨west, next⟩ := hw u v (by omega) (by omega) hmP center fun p h1 h2 => near p (by omega) (by omega)
  have key := eq_of_mod_eq (f := fun t => xor (g (evol x t)) (evol x t (i + (n + 1 : Nat)))) (T := T) out (m := u) (m' := v)
    (by omega) (by omega) hmq
  have inner : g (evol x u) = g (evol x v) := hg _ _ fun p h1 h2 => by
    by_cases e : p = i - (n + 1 + 1 : Nat)
    · rw [e]; exact next
    · by_cases e : p = i - (n + 1 : Nat)
      · rw [e]; exact west
      · exact near p (by omega) (by omega)
  simp only [inner] at key
  have east := Bool.xor_right_inj.1 key
  rwa [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega] at east

/-- **No relation without long white diagonals.** Let column `i` be eventually periodic, with any period, and `b ≥ 1`. If from some
tick on no white diagonal of length `b - 1` or `b` ends at a white cell of the column, no function `g` of the cells
`i - b - 1, …, i + b - 1` has an eventually periodic XOR with the cell `i + b`. -/
theorem not_periodic_of_dark (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat) (hb : 1 ≤ b)
    (hd : ∃ S, ∀ u, S ≤ u → ∀ n, n = b - 1 ∨ n = b → ¬ (hist x i u n 0 = false ∧ liveDiag (hist x i u) n))
    (g : (Int → Bool) → Bool) (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  obtain ⟨S, hd⟩ := hd
  refine not_periodic_of_west hlo hzero i hc b hb (P := 1) (by omega) ⟨S, fun u v hu hv _ center near => ?_⟩ g hg
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  have west := west_agree center (fun p h1 h2 => near p (by omega) (by omega)) (hd u hu n (by omega))
  refine ⟨west, west_agree_next hb center (fun p h1 h2 => ?_) (hd u hu _ (.inr rfl)) (hd v hv _ (.inr rfl))⟩
  by_cases e : p = i - (n + 1 : Nat)
  · rw [e]; exact west
  · exact near p (by omega) (by omega)

/-- **No relation with reach 60 or more.** If column `i` has a period `P ≤ 13` from some tick on and `b ≥ 60`, no function `g` of
the cells `i - b - 1, …, i + b - 1` has an eventually periodic XOR with the cell `i + b`. -/
theorem far_not_periodic (i : Int) {P : Nat} (hP : 0 < P) (h13 : P ≤ 13) (hc : ∃ T, ∀ t, T ≤ t → evol x (t + P) i = evol x t i)
    (b : Nat) (hb : 60 ≤ b) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  obtain ⟨T, hc⟩ := hc
  exact not_periodic_of_dark hlo hzero i ⟨T, P, hP, hc⟩ b (by omega)
    ⟨T, fun u hu n hn => dark hlo hzero hP h13 hc hu (by omega)⟩ g hg
end

end Ruliology.CellularAutomata.Rule30FarFolds
