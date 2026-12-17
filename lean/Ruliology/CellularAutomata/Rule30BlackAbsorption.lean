module

public import Ruliology.CellularAutomata.Rule30HorizontalDiversity
public import Ruliology.CellularAutomata.Rule30DrivenSevenCell

/-!
# Black absorption: one-step growth of the horizontal vocabulary

`H w` counts the distinct words `row w t` (sites `0, -1, ..., -w`) of the single seed over all
ages. Split the words seen one tick after an age by the colour of the centre at that age:

* `S1 w`: words `row w (t+1)` with `cell t 0 = 1`,
* `S0 w`: words `row w (t+1)` with `cell t 0 = 0`.

A black centre absorbs the eastern neighbour: `cell (t+1) 0 = ¬ cell t (-1)`, so the next word is a
function of `row (w+1) t` alone. A white centre leaves one eastern bit free, so each word of width
`w+1` has at most two successors.

* `absorption`: `2 |S1 w| + |S0 w| ≤ 2 H (w+1)`.
* `overlap_le_of_period_two`: if the centre has period `2` from age `T`, at most `T` words lie in
  both `S1 w` and `S0 w`, at every width.
* `not_period_two_of_overlap`: if the overlap of `S1 w` and `S0 w` is unbounded in `w`, the centre
  column does not have period `1` or `2` from any age.
* `problem1_of_absorption_rate`: if, from some width on, `2 |S1 w| + |S0 w|` is at least
  `2.38 H w`, then the centre column is not eventually periodic. One step of absorption then
  grows the vocabulary by `1.19 > 63/53`, and four steps double it.

For rule 90 the next centre is `x(1) + x(-1)` whatever the centre, and the black half is also
two-to-one.

Contributed by Katip Kurtuluş with Claude (Anthropic), ChatGPT (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlackAbsorption

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity

/-! ## The language is duplicate free -/

theorem binary_nodup' (n : Nat) : (binaryWords n).Nodup := by
  induction n with
  | zero => simp [binaryWords]
  | succ n ih =>
    rw [binaryWords, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (ih.imp (fun h eq => h (List.cons.inj eq).2))
    · exact List.pairwise_map.mpr (ih.imp (fun h eq => h (List.cons.inj eq).2))
    · intro a ha b hb eq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      cases eq

theorem language_nodup' (w : Nat) : (language w).Nodup := by
  classical
  unfold language
  exact List.Pairwise.filter _ (binary_nodup' _)

theorem row_mem (w t : Nat) : row w t ∈ language w := mem_language.mpr ⟨t, rfl⟩

theorem filter_split {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := filter_split p l
    cases h : p a <;> simp [h] <;> omega

/-! ## The next word -/

theorem getD_row {w t j : Nat} (h : j ≤ w) : (row w t).getD j false = cell t (-(j:Int)) := by
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- The word one tick later, computed from a word of width `w+1` and an eastern bit `e`. -/
def nxt (e : Bool) (w : Nat) (u : List Bool) : List Bool :=
  (List.range (w+1)).map (fun k => rule (u.getD (k+1) false) (u.getD k false)
    (if k = 0 then e else u.getD (k-1) false))

theorem row_succ (w t : Nat) : row w (t+1) = nxt (cell t 1) w (row (w+1) t) := by
  show (List.range (w+1)).map (fun k : Nat => cell (t+1) (-(k:Int))) = _
  unfold nxt
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  rw [getD_row (by omega), getD_row (by omega)]
  show rule (cell t (-(k:Int) - 1)) (cell t (-(k:Int))) (cell t (-(k:Int) + 1)) = _
  by_cases h0 : k = 0
  · subst h0
    simp only [↓reduceIte]
    congr 2
  · simp only [h0, ↓reduceIte]
    rw [getD_row (by omega)]
    congr 2 <;> omega

/-- A black centre absorbs the eastern bit. -/
theorem nxt_black {w : Nat} {u : List Bool} (hu : u.getD 0 false = true) (e : Bool) :
    nxt e w u = nxt false w u := by
  unfold nxt
  apply List.map_congr_left
  intro k _
  by_cases h0 : k = 0
  · subst h0; simp only [↓reduceIte, hu, rule]; cases e <;> rfl
  · simp only [h0, ↓reduceIte]

/-! ## The two successor sets -/

/-- Words seen one tick after a black centre. -/
noncomputable def S1 (w : Nat) : List (List Bool) := by
  classical
  exact (language w).filter (fun v => decide (∃ t, cell t 0 = true ∧ row w (t+1) = v))

/-- Words seen one tick after a white centre. -/
noncomputable def S0 (w : Nat) : List (List Bool) := by
  classical
  exact (language w).filter (fun v => decide (∃ t, cell t 0 = false ∧ row w (t+1) = v))

theorem mem_S1 {w : Nat} {v : List Bool} : v ∈ S1 w ↔ ∃ t, cell t 0 = true ∧ row w (t+1) = v := by
  classical
  unfold S1
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨t, ht, rfl⟩; exact ⟨row_mem _ _, t, ht, rfl⟩

theorem mem_S0 {w : Nat} {v : List Bool} : v ∈ S0 w ↔ ∃ t, cell t 0 = false ∧ row w (t+1) = v := by
  classical
  unfold S0
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨t, ht, rfl⟩; exact ⟨row_mem _ _, t, ht, rfl⟩

theorem S1_nodup (w : Nat) : (S1 w).Nodup := by
  classical
  unfold S1
  exact (language_nodup' w).filter _

theorem S0_nodup (w : Nat) : (S0 w).Nodup := by
  classical
  unfold S0
  exact (language_nodup' w).filter _

/-- **Black absorption.** `2 |S1 w| + |S0 w| ≤ 2 H (w+1)`. -/
theorem absorption (w : Nat) : 2 * (S1 w).length + (S0 w).length ≤ 2 * H (w+1) := by
  let B := (language (w+1)).filter (fun u => u.getD 0 false)
  let Wt := (language (w+1)).filter (fun u => !(u.getD 0 false))
  have split : B.length + Wt.length = H (w+1) := filter_split _ _
  have h1 : (S1 w).length ≤ B.length := by
    have := (S1_nodup w).length_le_of_subset (l₂ := B.map (nxt false w)) (by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := mem_S1.mp hv
      have head : (row (w+1) t).getD 0 false = true := by rw [getD_row (by omega)]; simpa using ht
      rw [row_succ, nxt_black head]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨row_mem _ _, head⟩, rfl⟩)
    simpa using this
  have h0 : (S0 w).length ≤ 2 * Wt.length := by
    have := (S0_nodup w).length_le_of_subset (l₂ := Wt.map (nxt false w) ++ Wt.map (nxt true w)) (by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := mem_S0.mp hv
      have head : (row (w+1) t).getD 0 false = false := by rw [getD_row (by omega)]; simpa using ht
      have mem : row (w+1) t ∈ Wt := List.mem_filter.mpr ⟨row_mem _ _, by rw [head]; rfl⟩
      rw [row_succ]
      cases cell t 1
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, mem, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, rfl⟩))
    simp at this; omega
  omega

/-! ## Period two keeps the overlap bounded -/

/-- Words seen one tick after both a black and a white centre. -/
noncomputable def overlap (w : Nat) : List (List Bool) := by
  classical
  exact (S1 w).filter (fun v => decide (v ∈ S0 w))

theorem same_parity {T : Nat} (per : ∀ t, T ≤ t → cell (t+2) 0 = cell t 0) :
    ∀ k a, T ≤ a → cell (a + 2*k) 0 = cell a 0
  | 0, _, _ => rfl
  | k+1, a, ha => by
    rw [show a + 2*(k+1) = (a + 2*k) + 2 by omega, per _ (by omega), same_parity per k a ha]

theorem parity_eq {T a b : Nat} (per : ∀ t, T ≤ t → cell (t+2) 0 = cell t 0)
    (ha : T ≤ a) (hb : T ≤ b) (h : a % 2 = b % 2) : cell a 0 = cell b 0 := by
  rcases Nat.le_total a b with hab | hab
  · obtain ⟨k, rfl⟩ : ∃ k, b = a + 2*k := ⟨(b-a)/2, by omega⟩
    exact (same_parity per k a ha).symm
  · obtain ⟨k, rfl⟩ : ∃ k, a = b + 2*k := ⟨(a-b)/2, by omega⟩
    exact same_parity per k b hb

/-- **Period two bounds the overlap.** -/
theorem overlap_le_of_period_two {T : Nat} (per : ∀ t, T ≤ t → cell (t+2) 0 = cell t 0) (w : Nat) :
    (overlap w).length ≤ T := by
  classical
  have nd : (overlap w).Nodup := by unfold overlap; exact (S1_nodup w).filter _
  have := nd.length_le_of_subset (l₂ := (List.range T).map (fun t => row w (t+1))) (by
    intro v hv
    unfold overlap at hv
    rw [List.mem_filter, decide_eq_true_eq] at hv
    obtain ⟨⟨t, ht, rfl⟩, ⟨t', ht', eq⟩⟩ := And.intro (mem_S1.mp hv.1) (mem_S0.mp hv.2)
    by_cases small : t < T
    · exact List.mem_map.mpr ⟨t, List.mem_range.mpr small, rfl⟩
    by_cases small' : t' < T
    · exact List.mem_map.mpr ⟨t', List.mem_range.mpr small', eq⟩
    exfalso
    have heads : cell (t'+1) 0 = cell (t+1) 0 := by
      have e : (row w (t'+1)).getD 0 false = (row w (t+1)).getD 0 false :=
        congrArg (fun u : List Bool => u.getD 0 false) eq
      rwa [getD_row (by omega), getD_row (by omega)] at e
    have hpar : t % 2 ≠ t' % 2 := fun h => by
      have := parity_eq per (by omega) (by omega) h
      rw [ht, ht'] at this; cases this
    have a := parity_eq per (a := t+1) (b := t') (by omega) (by omega) (by omega)
    have b := parity_eq per (a := t'+1) (b := t) (by omega) (by omega) (by omega)
    rw [ht'] at a; rw [ht] at b
    rw [a, b] at heads; cases heads)
  simpa using this

/-- **Unbounded overlap excludes periods one and two.** -/
theorem not_period_two_of_overlap (h : ∀ N, ∃ w, N < (overlap w).length) :
    ¬ ∃ T, ∀ t, T ≤ t → cell (t+2) 0 = cell t 0 := by
  rintro ⟨T, per⟩
  obtain ⟨w, big⟩ := h T
  exact absurd (overlap_le_of_period_two per w) (by omega)

/-! ## From an absorption rate to Problem 1 -/

/-- **One absorbed step at rate `1.19` settles Problem 1.** If from some width on the words that
follow a black centre, counted twice, together with the words that follow a white centre, number
at least `2.38` times the vocabulary, the vocabulary grows by `1.19` per cell; since
`1.19^4 > 2`, it doubles every four cells. -/
theorem problem1_of_absorption_rate (w₀ : Nat)
    (rate : ∀ w, w₀ ≤ w → 119 * H w ≤ 50 * (2 * (S1 w).length + (S0 w).length)) :
    Rule30Prize.Problem1 := by
  have step : ∀ w, w₀ ≤ w → 119 * H w ≤ 100 * H (w+1) := fun w hw => by
    have := rate w hw; have := absorption w; omega
  apply Rule30DrivenSevenCell.problem1_of_quad_doubling w₀
  intro w hw
  have s0 : 119 * H w ≤ 100 * H (w+1) := step w hw
  have s1 : 119 * H (w+1) ≤ 100 * H (w+2) := step (w+1) (by omega)
  have s2 : 119 * H (w+2) ≤ 100 * H (w+3) := step (w+2) (by omega)
  have s3 : 119 * H (w+3) ≤ 100 * H (w+4) := step (w+3) (by omega)
  omega

end Ruliology.CellularAutomata.Rule30BlackAbsorption
