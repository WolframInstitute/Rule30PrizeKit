module

public import Ruliology.CellularAutomata.Rule30BlackAbsorption
public import Ruliology.CellularAutomata.Rule30CenterRuns

/-!
# Transition vocabularies: the horizontal vocabulary is carried by black-to-white changes

`H w` counts the distinct words `row w t` (sites `0, -1, ..., -w`) of the single seed. Two
sub-vocabularies record the moments when the centre changes colour:

* `A w`: words `row w (t+1)` with `cell t 0 = 1` and `cell (t+1) 0 = 0` (first white ages),
* `Q w`: words `row w (t+1)` with `cell t 0 = 0` and `cell (t+1) 0 = 1` (first black ages).

A black centre absorbs its eastern neighbour, so one tick back from a word whose centre is black
is a function of the later word (`bk_row`). A white centre needs one extra bit, the western
neighbour (`wk_row`); along a white run that bit is the eastern neighbour, which can only switch
on (the mirror law), so a white run of length `l` admits at most `l + 1` western traces.

* `card_A`: `|A w| = |H11 (w+1)|`, where `H11` collects words beginning `1 1`.
* `H1_le`: the black-centred words satisfy `|H1 w| ≤ 1 + Σ_{d<w} |A d|`.
* `H0_le`: the white-centred words satisfy `|H0 w| ≤ (w+1) + Σ_{d<w} (w-d+1) |Q d|`.
* `tp_iff_transition`: `H w` outgrows every multiple of `(63/53)^w` if and only if `|A w|` does.
* `tp_iff_prefix11`: the same holds for `Z11 w = |H11 (w+1)| - |H11 w|`, the number of words
  beginning `1 1` that extend westward in two ways.
* `problem1_of_prefix11_growth`: unbounded `Z11 w / (63/53)^w` settles Problem 1.
* `blackOverlap_le_of_constant_runs`: if every black run starting after a white age `T` has the
  same length, then at most `T + 1` black-centred words are seen both after a black and after a
  white centre, at every width.
* `not_period_le_four_of_blackOverlap`: an unbounded black overlap excludes every eventual
  period `1, 2, 3, 4` of the centre column.

The sufficiency directions are immediate; the content is necessity: no growth is lost when the
vocabulary is restricted to the colour changes, or to the two-way extensions after `1 1`.

Contributed by Katip Kurtuluş with Claude (Anthropic), ChatGPT (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TransitionVocabulary

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity Rule30BlackAbsorption

/-! ## One tick of the rule -/

theorem cell_succ (s : Nat) (p : Int) :
    cell (s+1) p = xor (cell s (p-1)) (cell s p || cell s (p+1)) := rfl

theorem cell_succ_neg (s k : Nat) :
    cell (s+1) (-((k+1 : Nat) : Int)) =
      xor (cell s (-((k+2 : Nat) : Int))) (cell s (-((k+1 : Nat) : Int)) || cell s (-((k : Nat) : Int))) := by
  rw [cell_succ]
  have e1 : (-((k+1 : Nat) : Int)) - 1 = -((k+2 : Nat) : Int) := by omega
  have e2 : (-((k+1 : Nat) : Int)) + 1 = -((k : Nat) : Int) := by omega
  rw [e1, e2]

theorem cell_succ_zero (s : Nat) : cell (s+1) 0 = xor (cell s (-1)) (cell s 0 || cell s 1) := rfl

theorem cell_succ_one (s : Nat) : cell (s+1) 1 = xor (cell s 0) (cell s 1 || cell s 2) := rfl

theorem neg_zero_cast : (-((0 : Nat) : Int)) = 0 := by omega
theorem neg_one_cast : (-((1 : Nat) : Int)) = -1 := by omega

theorem head_row (w t : Nat) : (row w t).getD 0 false = cell t 0 := by
  rw [getD_row (by omega)]; rfl

theorem second_row {w t : Nat} (hw : 1 ≤ w) : (row w t).getD 1 false = cell t (-1) := by
  rw [getD_row hw]; rfl

theorem row_zero (t : Nat) : row 0 t = [cell t 0] := by
  show (List.range 1).map (fun k : Nat => cell t (-(k:Int))) = _
  simp

/-! ## One tick back -/

/-- Bits of the word one tick earlier, behind a black centre. -/
def bkBit (v : List Bool) : Nat → Bool
  | 0 => true
  | 1 => !(v.getD 0 false)
  | k+2 => xor (v.getD (k+1) false) (bkBit v (k+1) || bkBit v k)

/-- The word one tick earlier, behind a black centre. -/
def bk (d : Nat) (v : List Bool) : List Bool := (List.range (d+2)).map (bkBit v)

theorem bkBit_row {d s : Nat} (hs : cell s 0 = true) :
    ∀ k, k ≤ d+1 → bkBit (row d (s+1)) k = cell s (-((k : Nat) : Int))
  | 0, _ => by rw [neg_zero_cast, hs]; rfl
  | 1, _ => by
    rw [neg_one_cast]
    show (!((row d (s+1)).getD 0 false)) = _
    rw [head_row, cell_succ_zero, hs]
    cases cell s (-1) <;> rfl
  | k+2, h => by
    show xor ((row d (s+1)).getD (k+1) false) (bkBit (row d (s+1)) (k+1) || bkBit (row d (s+1)) k) = _
    rw [bkBit_row hs (k+1) (by omega), bkBit_row hs k (by omega), getD_row (by omega), cell_succ_neg]
    cases cell s (-((k+2 : Nat) : Int)) <;> cases (cell s (-((k+1 : Nat) : Int)) || cell s (-((k : Nat) : Int))) <;> rfl

theorem bk_row {d s : Nat} (hs : cell s 0 = true) : bk d (row d (s+1)) = row (d+1) s := by
  show (List.range (d+2)).map (bkBit (row d (s+1))) = (List.range (d+1+1)).map (fun k : Nat => cell s (-(k:Int)))
  apply List.map_congr_left
  intro k hk
  exact bkBit_row hs k (by have := List.mem_range.mp hk; omega)

/-- Bits of the word one tick earlier, behind a white centre with western bit `b`. -/
def wkBit (b : Bool) (v : List Bool) : Nat → Bool
  | 0 => false
  | 1 => b
  | k+2 => xor (v.getD (k+1) false) (wkBit b v (k+1) || wkBit b v k)

/-- The word one tick earlier, behind a white centre with western bit `b`. -/
def wk (d : Nat) (b : Bool) (v : List Bool) : List Bool := (List.range (d+2)).map (wkBit b v)

theorem wkBit_row {d s : Nat} (hs : cell s 0 = false) :
    ∀ k, k ≤ d+1 → wkBit (cell s (-1)) (row d (s+1)) k = cell s (-((k : Nat) : Int))
  | 0, _ => by rw [neg_zero_cast, hs]; rfl
  | 1, _ => by rw [neg_one_cast]; rfl
  | k+2, h => by
    show xor ((row d (s+1)).getD (k+1) false)
      (wkBit (cell s (-1)) (row d (s+1)) (k+1) || wkBit (cell s (-1)) (row d (s+1)) k) = _
    rw [wkBit_row hs (k+1) (by omega), wkBit_row hs k (by omega), getD_row (by omega), cell_succ_neg]
    cases cell s (-((k+2 : Nat) : Int)) <;> cases (cell s (-((k+1 : Nat) : Int)) || cell s (-((k : Nat) : Int))) <;> rfl

theorem wk_row {d s : Nat} (hs : cell s 0 = false) :
    wk d (cell s (-1)) (row d (s+1)) = row (d+1) s := by
  show (List.range (d+2)).map (wkBit (cell s (-1)) (row d (s+1))) =
    (List.range (d+1+1)).map (fun k : Nat => cell s (-(k:Int)))
  apply List.map_congr_left
  intro k hk
  exact wkBit_row hs k (by have := List.mem_range.mp hk; omega)

/-- `l` ticks back through black centres, from width `d` to width `d + l`. -/
def bks : Nat → Nat → List Bool → List Bool
  | 0, _, v => v
  | l+1, d, v => bk (d+l) (bks l d v)

theorem bks_row : ∀ (l d t : Nat), (∀ i, i < l → cell (t+i) 0 = true) →
    bks l d (row d (t+l)) = row (d+l) t
  | 0, d, t, _ => rfl
  | l+1, d, t, h => by
    show bk (d+l) (bks l d (row d (t+(l+1)))) = row (d+(l+1)) t
    rw [show t+(l+1) = (t+1)+l by omega]
    rw [bks_row l d (t+1) (fun i hi => by rw [show t+1+i = t+(i+1) by omega]; exact h (i+1) (by omega))]
    exact bk_row (by simpa using h 0 (by omega))

/-- `l` ticks back through white centres along the western trace `b`. -/
def wks : Nat → Nat → (Nat → Bool) → List Bool → List Bool
  | 0, _, _, v => v
  | l+1, d, b, v => wk (d+l) (b 0) (wks l d (fun i => b (i+1)) v)

theorem wks_row : ∀ (l d t : Nat) (b : Nat → Bool), (∀ i, i < l → cell (t+i) 0 = false) →
    (∀ i, i < l → b i = cell (t+i) (-1)) → wks l d b (row d (t+l)) = row (d+l) t
  | 0, d, t, _, _, _ => rfl
  | l+1, d, t, b, h, hb => by
    show wk (d+l) (b 0) (wks l d (fun i => b (i+1)) (row d (t+(l+1)))) = row (d+(l+1)) t
    rw [show t+(l+1) = (t+1)+l by omega]
    rw [wks_row l d (t+1) (fun i => b (i+1))
      (fun i hi => by rw [show t+1+i = t+(i+1) by omega]; exact h (i+1) (by omega))
      (fun i hi => by rw [show t+1+i = t+(i+1) by omega]; exact hb (i+1) (by omega))]
    have h0 : cell t 0 = false := by simpa using h 0 (by omega)
    have hb0 : b 0 = cell t (-1) := by simpa using hb 0 (by omega)
    rw [hb0]
    exact wk_row h0

/-! ## Runs: either a colour persists, or it changes within the window -/

theorem run_split (col : Bool) (t : Nat) (h0 : cell t 0 = col) : ∀ w : Nat,
    (∀ i, i ≤ w → cell (t+i) 0 = col) ∨
    ∃ l, 1 ≤ l ∧ l ≤ w ∧ (∀ i, i < l → cell (t+i) 0 = col) ∧ cell (t+l) 0 = !col
  | 0 => Or.inl (fun i hi => by rw [show i = 0 by omega]; simpa using h0)
  | w+1 => by
    rcases run_split col t h0 w with all | ⟨l, h1, hl, run, stop⟩
    · cases hc : cell (t+(w+1)) 0 == col
      · right
        refine ⟨w+1, by omega, by omega, fun i hi => all i (by omega), ?_⟩
        have : cell (t+(w+1)) 0 ≠ col := by simpa using hc
        cases col <;> cases hcc : cell (t+(w+1)) 0 <;> simp_all
      · left
        intro i hi
        rcases Nat.lt_or_ge i (w+1) with lt | ge
        · exact all i (by omega)
        · rw [show i = w+1 by omega]; simpa using hc
    · exact Or.inr ⟨l, h1, by omega, run, stop⟩

/-- A boolean sequence that can only switch on is a threshold. -/
theorem threshold (f : Nat → Bool) : ∀ n : Nat, (∀ i, i+1 < n → f i = true → f (i+1) = true) →
    ∃ m, m ≤ n ∧ ∀ i, i < n → f i = decide (m ≤ i)
  | 0, _ => ⟨0, by omega, fun i hi => absurd hi (by omega)⟩
  | n+1, mono => by
    obtain ⟨m, hm, eq⟩ := threshold f n (fun i hi => mono i (by omega))
    by_cases lt : m < n
    · refine ⟨m, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i n with a | b
      · exact eq i a
      · rw [show i = n by omega]
        have prev : f (n-1) = true := by rw [eq (n-1) (by omega)]; simp; omega
        have := mono (n-1) (by omega) prev
        rw [show n-1+1 = n by omega] at this
        rw [this]; simp; omega
    · cases hf : f n
      · refine ⟨n+1, by omega, fun i hi => ?_⟩
        rcases Nat.lt_or_ge i n with a | b
        · rw [eq i a]; simp; omega
        · rw [show i = n by omega, hf]; simp
      · refine ⟨n, by omega, fun i hi => ?_⟩
        rcases Nat.lt_or_ge i n with a | b
        · rw [eq i a]; simp; omega
        · rw [show i = n by omega, hf]; simp

/-- Along a white run the western bit equals the eastern bit until the last tick. -/
theorem white_west {s : Nat} (hs : cell s 0 = false) : cell (s+1) 0 = xor (cell s (-1)) (cell s 1) := by
  rw [cell_succ_zero, hs]; rfl

/-- The mirror law: along a white centre the eastern neighbour can only switch on. -/
theorem white_east {s : Nat} (hs : cell s 0 = false) (he : cell s 1 = true) : cell (s+1) 1 = true := by
  rw [cell_succ_one, hs, he]; rfl

/-- The candidate western trace of a white run of length `l` with threshold `m`. -/
def trc (l m i : Nat) : Bool := if i+1 < l then decide (m ≤ i) else !decide (m ≤ i)

theorem white_trace {t l : Nat} (run : ∀ i, i < l → cell (t+i) 0 = false) (stop : cell (t+l) 0 = true) :
    ∃ m, m ≤ l ∧ ∀ i, i < l → cell (t+i) (-1) = trc l m i := by
  obtain ⟨m, hm, eq⟩ := threshold (fun i => cell (t+i) 1) l (fun i hi he => by
    have := white_east (run i (by omega)) he
    rwa [show t+i+1 = t+(i+1) by omega] at this)
  refine ⟨m, hm, fun i hi => ?_⟩
  have step := white_west (run i hi)
  rw [show t+i+1 = t+(i+1) by omega] at step
  have e : cell (t+i) 1 = decide (m ≤ i) := eq i hi
  unfold trc
  by_cases last : i+1 < l
  · rw [ite_eq_left last]
    have nxt : cell (t+(i+1)) 0 = false := run (i+1) last
    rw [nxt, e] at step
    revert step
    generalize cell (t+i) (-1) = x
    generalize decide (m ≤ i) = y
    cases x <;> cases y <;> decide
  · rw [ite_eq_right last]
    rw [show i+1 = l by omega, stop, e] at step
    revert step
    generalize cell (t+i) (-1) = x
    generalize decide (m ≤ i) = y
    cases x <;> cases y <;> decide

theorem white_trace_long {t w : Nat} (run : ∀ i, i ≤ w → cell (t+i) 0 = false) :
    ∃ m, m ≤ w ∧ ∀ i, i < w → cell (t+i) (-1) = decide (m ≤ i) := by
  obtain ⟨m, hm, eq⟩ := threshold (fun i => cell (t+i) 1) w (fun i hi he => by
    have := white_east (run i (by omega)) he
    rwa [show t+i+1 = t+(i+1) by omega] at this)
  refine ⟨m, hm, fun i hi => ?_⟩
  have step := white_west (run i (by omega))
  rw [show t+i+1 = t+(i+1) by omega, run (i+1) (by omega)] at step
  have e : cell (t+i) 1 = decide (m ≤ i) := eq i hi
  rw [e] at step
  revert step
  generalize cell (t+i) (-1) = x
  generalize decide (m ≤ i) = y
  cases x <;> cases y <;> decide

/-! ## The vocabularies -/

/-- Words at the first white age of a white run (one tick after a black centre). -/
noncomputable def A (w : Nat) : List (List Bool) := by
  classical
  exact (language w).filter (fun v => decide (∃ t, cell t 0 = true ∧ cell (t+1) 0 = false ∧ row w (t+1) = v))

/-- Words at the first black age of a black run (one tick after a white centre). -/
noncomputable def Q (w : Nat) : List (List Bool) := by
  classical
  exact (language w).filter (fun v => decide (∃ t, cell t 0 = false ∧ cell (t+1) 0 = true ∧ row w (t+1) = v))

/-- Words with a black centre. -/
noncomputable def H1 (w : Nat) : List (List Bool) := (language w).filter (fun v => v.getD 0 false)

/-- Words with a white centre. -/
noncomputable def H0 (w : Nat) : List (List Bool) := (language w).filter (fun v => !(v.getD 0 false))

/-- Words whose centre and western neighbour are both black. -/
noncomputable def H11 (w : Nat) : List (List Bool) :=
  (language w).filter (fun v => v.getD 0 false && v.getD 1 false)

theorem mem_A {w : Nat} {v : List Bool} :
    v ∈ A w ↔ ∃ t, cell t 0 = true ∧ cell (t+1) 0 = false ∧ row w (t+1) = v := by
  classical
  unfold A; rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨t, a, b, rfl⟩; exact ⟨row_mem _ _, t, a, b, rfl⟩

theorem mem_Q {w : Nat} {v : List Bool} :
    v ∈ Q w ↔ ∃ t, cell t 0 = false ∧ cell (t+1) 0 = true ∧ row w (t+1) = v := by
  classical
  unfold Q; rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨t, a, b, rfl⟩; exact ⟨row_mem _ _, t, a, b, rfl⟩

theorem A_nodup (w : Nat) : (A w).Nodup := by classical unfold A; exact (language_nodup' w).filter _
theorem Q_nodup (w : Nat) : (Q w).Nodup := by classical unfold Q; exact (language_nodup' w).filter _
theorem H1_nodup (w : Nat) : (H1 w).Nodup := (language_nodup' w).filter _
theorem H0_nodup (w : Nat) : (H0 w).Nodup := (language_nodup' w).filter _
theorem H11_nodup (w : Nat) : (H11 w).Nodup := (language_nodup' w).filter _

theorem A_le_H (w : Nat) : (A w).length ≤ H w := by
  classical unfold A; exact List.length_filter_le _ _

theorem Q_le_H1 (w : Nat) : (Q w).length ≤ (H1 w).length := by
  apply (Q_nodup w).length_le_of_subset
  intro v hv
  obtain ⟨t, _, b, rfl⟩ := mem_Q.mp hv
  exact List.mem_filter.mpr ⟨row_mem _ _, by rw [head_row, b]⟩

theorem H_split (w : Nat) : (H1 w).length + (H0 w).length = H w := filter_split _ _

/-! ## `|A w| = |H11 (w+1)|` -/

theorem black_next {w t : Nat} (ht : cell t 0 = true) : row w (t+1) = nxt false w (row (w+1) t) := by
  rw [row_succ, nxt_black (by rw [head_row, ht])]

theorem card_A (w : Nat) : (A w).length = (H11 (w+1)).length := by
  apply Nat.le_antisymm
  · have := (A_nodup w).length_le_of_subset (l₂ := (H11 (w+1)).map (nxt false w)) (by
      intro v hv
      obtain ⟨t, a, b, rfl⟩ := mem_A.mp hv
      refine List.mem_map.mpr ⟨row (w+1) t, List.mem_filter.mpr ⟨row_mem _ _, ?_⟩, (black_next a).symm⟩
      have hb : cell t (-1) = true := by
        have e := cell_succ_zero t
        rw [a, b] at e
        revert e
        generalize cell t (-1) = x
        generalize cell t 1 = y
        cases x <;> cases y <;> decide
      rw [head_row, second_row (by omega), a, hb]; rfl)
    simpa using this
  · have := (H11_nodup (w+1)).length_le_of_subset (l₂ := (A w).map (bk w)) (by
      intro u hu
      have hu' := List.mem_filter.mp hu
      obtain ⟨t, rfl⟩ := mem_language.mp hu'.1
      have h2 := hu'.2
      rw [head_row, second_row (by omega)] at h2
      simp only [Bool.and_eq_true] at h2
      have a : cell t 0 = true := h2.1
      have m : cell t (-1) = true := h2.2
      have b : cell (t+1) 0 = false := by rw [cell_succ_zero, a, m]; rfl
      exact List.mem_map.mpr ⟨row w (t+1), mem_A.mpr ⟨t, a, b, rfl⟩, bk_row a⟩)
    simpa using this

/-! ## Covering the black-centred words -/

/-- Sum of `|A d|` over `d < n`. -/
noncomputable def VA : Nat → Nat
  | 0 => 0
  | n+1 => VA n + (A n).length

noncomputable def coverB (w : Nat) : Nat → List (List Bool)
  | 0 => []
  | d+1 => coverB w d ++ (A d).map (bks (w-d) d)

theorem coverB_length (w : Nat) : ∀ n, (coverB w n).length = VA n
  | 0 => rfl
  | n+1 => by simp [coverB, VA, coverB_length w n]

theorem mem_coverB' (w : Nat) {d : Nat} {x : List Bool} (hx : x ∈ A d) :
    ∀ n, d < n → bks (w-d) d x ∈ coverB w n
  | 0, h => absurd h (by omega)
  | n+1, h => by
    unfold coverB
    rcases Nat.lt_or_ge d n with lt | ge
    · exact List.mem_append_left _ (mem_coverB' w hx n lt)
    · rw [show d = n by omega] at hx ⊢
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- **Black words come from first white ages.** `|H1 w| ≤ 1 + Σ_{d<w} |A d|`. -/
theorem H1_le (w : Nat) : (H1 w).length ≤ 1 + VA w := by
  have := (H1_nodup w).length_le_of_subset (l₂ := [bks w 0 [true]] ++ coverB w w) (by
    intro u hu
    have hu' := List.mem_filter.mp hu
    obtain ⟨t, rfl⟩ := mem_language.mp hu'.1
    have h0 : cell t 0 = true := by rw [← head_row w t]; exact hu'.2
    rcases run_split true t h0 w with all | ⟨l, h1, hl, run, stop⟩
    · apply List.mem_append_left
      have := bks_row w 0 t (fun i hi => all i (by omega))
      rw [row_zero, all w (by omega), show 0 + w = w by omega] at this
      rw [← this]; exact List.mem_singleton_self _
    · apply List.mem_append_right
      have hA : row (w-l) (t+l) ∈ A (w-l) := by
        refine mem_A.mpr ⟨t+l-1, ?_, ?_, ?_⟩
        · rw [show t+l-1 = t+(l-1) by omega]; exact run (l-1) (by omega)
        · rw [show t+l-1+1 = t+l by omega]; simpa using stop
        · rw [show t+l-1+1 = t+l by omega]
      have := mem_coverB' w hA w (by omega)
      rw [show w - (w-l) = l by omega, bks_row l (w-l) t run, show w-l+l = w by omega] at this
      exact this)
  simp only [List.length_append, List.length_singleton, coverB_length] at this; omega

/-! ## Covering the white-centred words -/

/-- Sum of `(w-d+1) |Q d|` over `d < n`. -/
noncomputable def UQ (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => UQ w n + (w-n+1) * (Q n).length

/-- Sum of `|Q d|` over `d < n`. -/
noncomputable def VQ : Nat → Nat
  | 0 => 0
  | n+1 => VQ n + (Q n).length

noncomputable def coverW (w : Nat) : Nat → List (List Bool)
  | 0 => []
  | d+1 => coverW w d ++ (List.range (w-d+1)).flatMap (fun m => (Q d).map (wks (w-d) d (trc (w-d) m)))

theorem length_flatMap_map {β : Type} (X : List β) (g : Nat → β → List Bool) :
    ∀ L : List Nat, (L.flatMap (fun m => X.map (g m))).length = L.length * X.length
  | [] => by simp
  | a :: L => by
    rw [List.flatMap_cons, List.length_append, List.length_map, length_flatMap_map X g L, List.length_cons]
    rw [Nat.succ_mul]; omega

theorem coverW_length (w : Nat) : ∀ n, (coverW w n).length = UQ w n
  | 0 => rfl
  | n+1 => by
    rw [coverW, List.length_append, coverW_length w n, length_flatMap_map, List.length_range, UQ]

theorem mem_coverW (w : Nat) {d m : Nat} {x : List Bool} (hx : x ∈ Q d) (hm : m ≤ w-d) :
    ∀ n, d < n → wks (w-d) d (trc (w-d) m) x ∈ coverW w n
  | 0, h => absurd h (by omega)
  | n+1, h => by
    unfold coverW
    rcases Nat.lt_or_ge d n with lt | ge
    · exact List.mem_append_left _ (mem_coverW w hx hm n lt)
    · rw [show d = n by omega] at hx hm ⊢
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨m, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨x, hx, rfl⟩⟩)

/-- **White words come from first black ages and a threshold trace.**
`|H0 w| ≤ (w+1) + Σ_{d<w} (w-d+1) |Q d|`. -/
theorem H0_le (w : Nat) : (H0 w).length ≤ (w+1) + UQ w w := by
  have := (H0_nodup w).length_le_of_subset
    (l₂ := (List.range (w+1)).map (fun m => wks w 0 (fun i => decide (m ≤ i)) [false]) ++ coverW w w) (by
    intro u hu
    have hu' := List.mem_filter.mp hu
    obtain ⟨t, rfl⟩ := mem_language.mp hu'.1
    have h0 : cell t 0 = false := by have := hu'.2; rw [head_row] at this; simpa using this
    rcases run_split false t h0 w with all | ⟨l, h1, hl, run, stop⟩
    · apply List.mem_append_left
      obtain ⟨m, hm, tr⟩ := white_trace_long all
      have := wks_row w 0 t (fun i => decide (m ≤ i)) (fun i hi => all i (by omega))
        (fun i hi => (tr i hi).symm)
      rw [row_zero, all w (by omega), show 0 + w = w by omega] at this
      rw [← this]
      exact List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩
    · apply List.mem_append_right
      have stop' : cell (t+l) 0 = true := by simpa using stop
      obtain ⟨m, hm, tr⟩ := white_trace run stop'
      have hQ : row (w-l) (t+l) ∈ Q (w-l) := by
        refine mem_Q.mpr ⟨t+l-1, ?_, ?_, ?_⟩
        · rw [show t+l-1 = t+(l-1) by omega]; exact run (l-1) (by omega)
        · rw [show t+l-1+1 = t+l by omega]; exact stop'
        · rw [show t+l-1+1 = t+l by omega]
      have := mem_coverW w hQ (m := m) (by omega) w (by omega)
      rw [show w - (w-l) = l by omega,
        wks_row l (w-l) t (trc l m) run (fun i hi => (tr i hi).symm), show w-l+l = w by omega] at this
      exact this)
  simp only [List.length_append, List.length_map, List.length_range, coverW_length] at this; omega

/-! ## Growth arithmetic -/

theorem UQ_succ (w : Nat) : ∀ n, n ≤ w+1 → UQ (w+1) n = UQ w n + VQ n
  | 0, _ => rfl
  | n+1, h => by
    rw [UQ, UQ, VQ, UQ_succ w n (by omega), show w+1-n+1 = (w-n+1)+1 by omega, Nat.add_mul]
    omega

theorem UQ_diag (w : Nat) : UQ (w+1) (w+1) = UQ w w + VQ w + 2 * (Q w).length := by
  rw [UQ, UQ_succ w w (by omega), show w+1-w+1 = 2 by omega]

theorem small_pow : ∀ w : Nat, (w+1) * 53^w ≤ 3 * 63^w
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | w+6 => by
    have ih := small_pow (w+5)
    rw [show w+6 = (w+5)+1 by omega, Nat.pow_succ, Nat.pow_succ]
    have key : (w+5+1+1) * 53 ≤ (w+5+1) * 63 := by omega
    calc (w+5+1+1) * (53^(w+5) * 53) = ((w+5+1+1) * 53) * 53^(w+5) := by grind
      _ ≤ ((w+5+1) * 63) * 53^(w+5) := Nat.mul_le_mul_right _ key
      _ = 63 * ((w+5+1) * 53^(w+5)) := by grind
      _ ≤ 63 * (3 * 63^(w+5)) := Nat.mul_le_mul_left _ ih
      _ = 3 * (63^(w+5) * 63) := by grind

theorem VA_bound {M : Nat} (hA : ∀ w, (A w).length * 53^w ≤ M * 63^w) :
    ∀ w, 10 * VA w * 53^w ≤ 53 * M * 63^w
  | 0 => by simp [VA]
  | w+1 => by
    have ih := VA_bound hA w
    have a := hA w
    rw [VA, Nat.pow_succ, Nat.pow_succ]
    generalize VA w = V at *
    generalize (A w).length = a' at *
    generalize 53^w = P at *
    generalize 63^w = R at *
    grind

theorem VQ_bound {K : Nat} (hQ : ∀ w, (Q w).length * 53^w ≤ K * 63^w) :
    ∀ w, 10 * VQ w * 53^w ≤ 53 * K * 63^w
  | 0 => by simp [VQ]
  | w+1 => by
    have ih := VQ_bound hQ w
    have a := hQ w
    rw [VQ, Nat.pow_succ, Nat.pow_succ]
    generalize VQ w = V at *
    generalize (Q w).length = a' at *
    generalize 53^w = P at *
    generalize 63^w = R at *
    grind

theorem UQ_bound {K : Nat} (hQ : ∀ w, (Q w).length * 53^w ≤ K * 63^w) :
    ∀ w, 100 * UQ w w * 53^w ≤ 3869 * K * 63^w
  | 0 => by simp [UQ]
  | w+1 => by
    have ih := UQ_bound hQ w
    have v := VQ_bound hQ w
    have a := hQ w
    rw [UQ_diag, Nat.pow_succ, Nat.pow_succ]
    generalize UQ w w = U at *
    generalize VQ w = V at *
    generalize (Q w).length = a' at *
    generalize 53^w = P at *
    generalize 63^w = R at *
    grind

/-- If the first-white vocabulary stays below `M (63/53)^w`, so does the whole vocabulary, up to
an explicit constant. -/
theorem H_bound_of_A_bound {M : Nat} (hA : ∀ w, (A w).length * 53^w ≤ M * 63^w) (w : Nat) :
    H w * 53^w ≤ (100 * (6*M+1) + 300 + 3869 * (6*M+1)) * 63^w := by
  have h1 : ∀ d, (H1 d).length * 53^d ≤ (6*M+1) * 63^d := fun d => by
    have b := H1_le d
    have v := VA_bound hA d
    have p : 53^d ≤ 63^d := Nat.pow_le_pow_left (by decide) d
    have e : (H1 d).length * 53^d ≤ (1 + VA d) * 53^d := Nat.mul_le_mul_right _ b
    generalize (H1 d).length = x at *
    generalize VA d = V at *
    generalize 53^d = P at *
    generalize 63^d = R at *
    grind
  have hq : ∀ d, (Q d).length * 53^d ≤ (6*M+1) * 63^d := fun d =>
    Nat.le_trans (Nat.mul_le_mul_right _ (Q_le_H1 d)) (h1 d)
  have u := UQ_bound hq w
  have s := small_pow w
  have b0 := H0_le w
  have e0 : (H0 w).length * 53^w ≤ ((w+1) + UQ w w) * 53^w := Nat.mul_le_mul_right _ b0
  have e1 := h1 w
  rw [← H_split w]
  generalize (H0 w).length = y at *
  generalize (H1 w).length = x at *
  generalize UQ w w = U at *
  generalize 53^w = P at *
  generalize 63^w = R at *
  grind

/-- **Transition form of the single problem.** The vocabulary outgrows every multiple of
`(63/53)^w` exactly when the vocabulary of first white ages does. -/
theorem tp_iff_transition :
    (∀ M : Nat, ∃ w, M * 63^w < H w * 53^w) ↔ (∀ M : Nat, ∃ w, M * 63^w < (A w).length * 53^w) := by
  constructor
  · intro tp M
    refine Classical.byContradiction fun hcon => ?_
    have hA : ∀ w, (A w).length * 53^w ≤ M * 63^w := fun w =>
      Nat.le_of_not_lt fun h => hcon ⟨w, h⟩
    obtain ⟨w, big⟩ := tp (100 * (6*M+1) + 300 + 3869 * (6*M+1))
    exact absurd (H_bound_of_A_bound hA w) (Nat.not_le_of_lt big)
  · intro g M
    obtain ⟨w, big⟩ := g M
    exact ⟨w, Nat.lt_of_lt_of_le big (Nat.mul_le_mul_right _ (A_le_H w))⟩

/-! ## Two-way extensions after `1 1` -/

theorem row_take (w t : Nat) : (row (w+1) t).take (w+1) = row w t := by
  show ((List.range (w+2)).map (fun k : Nat => cell t (-(k:Int)))).take (w+1) =
    (List.range (w+1)).map (fun k : Nat => cell t (-(k:Int)))
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]

theorem H11_mono (w : Nat) : (H11 (w+1)).length ≤ (H11 (w+1+1)).length := by
  have := (H11_nodup (w+1)).length_le_of_subset (l₂ := (H11 (w+1+1)).map (fun v => v.take (w+2))) (by
    intro u hu
    have hu' := List.mem_filter.mp hu
    obtain ⟨t, rfl⟩ := mem_language.mp hu'.1
    refine List.mem_map.mpr ⟨row (w+1+1) t, List.mem_filter.mpr ⟨row_mem _ _, ?_⟩, row_take (w+1) t⟩
    have h2 := hu'.2
    rw [head_row, second_row (by omega)] at h2 ⊢
    exact h2)
  simpa using this

/-- Words beginning `1 1` at width `w` that extend westward in two ways. -/
noncomputable def Z11 (w : Nat) : Nat := (H11 (w+1)).length - (H11 w).length

theorem H11_one : (H11 1).length ≤ 1 := by
  have := (H11_nodup 1).length_le_of_subset (l₂ := [[true, true]]) (by
    intro u hu
    have hu' := List.mem_filter.mp hu
    obtain ⟨t, rfl⟩ := mem_language.mp hu'.1
    have h2 := hu'.2
    rw [head_row, second_row (by omega)] at h2
    simp only [Bool.and_eq_true] at h2
    have a : cell t 0 = true := h2.1
    have m : cell t (-1) = true := h2.2
    have : row 1 t = [cell t 0, cell t (-1)] := by
      show (List.range 2).map (fun k : Nat => cell t (-(k:Int))) = _
      simp [List.range_succ]
    rw [this, a, m]; exact List.mem_singleton_self _)
  simpa using this

theorem Z11_le_A (w : Nat) : Z11 w ≤ (A w).length := by
  unfold Z11; rw [card_A]; omega

/-- `|A w| ≤ 1 + Σ_{v=1}^{w} Z11 v`. -/
theorem A_le_sum_Z11 : ∀ w, (A w).length ≤ 1 + ((List.range w).map (fun v => Z11 (v+1))).sum
  | 0 => by rw [card_A]; simpa using H11_one
  | w+1 => by
    have ih := A_le_sum_Z11 w
    rw [card_A] at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have mono := H11_mono w
    have hz : Z11 (w+1) = (H11 (w+1+1)).length - (H11 (w+1)).length := rfl
    omega

theorem sumZ_bound {M : Nat} (hZ : ∀ w, Z11 w * 53^w ≤ M * 63^w) :
    ∀ w, 10 * (1 + ((List.range w).map (fun v => Z11 (v+1))).sum) * 53^w ≤ (10 + 63 * M) * 63^w
  | 0 => by simp
  | w+1 => by
    have ih := sumZ_bound hZ w
    have z := hZ (w+1)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Nat.pow_succ, Nat.pow_succ] at *
    generalize ((List.range w).map (fun v => Z11 (v+1))).sum = S at *
    generalize Z11 (w+1) = z' at *
    generalize 53^w = P at *
    generalize 63^w = R at *
    grind

/-- **Prefix `1 1` form.** The vocabulary outgrows every multiple of `(63/53)^w` exactly when the
number of two-way westward extensions of words beginning `1 1` does. -/
theorem tp_iff_prefix11 :
    (∀ M : Nat, ∃ w, M * 63^w < H w * 53^w) ↔ (∀ M : Nat, ∃ w, M * 63^w < Z11 w * 53^w) := by
  rw [tp_iff_transition]
  constructor
  · intro g M
    refine Classical.byContradiction fun hcon => ?_
    have hZ : ∀ w, Z11 w * 53^w ≤ M * 63^w := fun w => Nat.le_of_not_lt fun h => hcon ⟨w, h⟩
    obtain ⟨w, big⟩ := g (10 + 63 * M)
    have s := sumZ_bound hZ w
    have a : (A w).length * 53^w ≤ (1 + ((List.range w).map (fun v => Z11 (v+1))).sum) * 53^w :=
      Nat.mul_le_mul_right _ (A_le_sum_Z11 w)
    generalize (A w).length = x at *
    generalize ((List.range w).map (fun v => Z11 (v+1))).sum = S at *
    generalize 53^w = P at *
    generalize 63^w = R at *
    grind
  · intro g M
    obtain ⟨w, big⟩ := g M
    exact ⟨w, Nat.lt_of_lt_of_le big (Nat.mul_le_mul_right _ (Z11_le_A w))⟩

/-- **Problem 1 from two-way extensions after `1 1`.** -/
theorem problem1_of_prefix11_growth (growth : ∀ M : Nat, ∃ w, M * 63^w < Z11 w * 53^w) :
    Rule30Prize.Problem1 :=
  Rule30DrivenSevenCell.problem1_of_seven_cell_growth (tp_iff_prefix11.mpr growth)

/-! ## Constant black runs keep the black overlap bounded -/

/-- Black-centred words seen both one tick after a black and one tick after a white centre. -/
noncomputable def blackOverlap (w : Nat) : List (List Bool) := (overlap w).filter (fun v => v.getD 0 false)

theorem mem_overlap {w : Nat} {v : List Bool} : v ∈ overlap w ↔ v ∈ S1 w ∧ v ∈ S0 w := by
  classical
  unfold overlap; rw [List.mem_filter, decide_eq_true_eq]

/-- Equal words carry equal futures through black centres. -/
theorem transfer {w s s' : Nat} (h : row w s = row w s') :
    ∀ n, n ≤ w → (∀ i, i < n → cell (s'+i) 0 = true) → row (w-n) (s+n) = row (w-n) (s'+n)
  | 0, _, _ => by simpa using h
  | n+1, hn, blk => by
    have ih := transfer h n (by omega) (fun i hi => blk i (by omega))
    have hs' : cell (s'+n) 0 = true := blk n (by omega)
    have hs : cell (s+n) 0 = true := by
      have := congrArg (fun u : List Bool => u.getD 0 false) ih
      simp only [head_row] at this; rw [this]; exact hs'
    rw [show w-n = (w-(n+1))+1 by omega] at ih
    rw [show s+(n+1) = (s+n)+1 by omega, show s'+(n+1) = (s'+n)+1 by omega,
      black_next hs, black_next hs', ih]

theorem last_white {T : Nat} (hT : cell T 0 = false) : ∀ t, T ≤ t →
    ∃ a, T ≤ a ∧ a ≤ t ∧ cell a 0 = false ∧ ∀ j, a < j → j ≤ t → cell j 0 = true
  | t, ht => by
    induction t with
    | zero => exact ⟨0, ht, Nat.le_refl _, by rw [show T = 0 by omega] at hT; exact hT, fun j h1 h2 => absurd h2 (by omega)⟩
    | succ t ih =>
      cases hc : cell (t+1) 0
      · exact ⟨t+1, ht, Nat.le_refl _, hc, fun j h1 h2 => absurd h2 (by omega)⟩
      · rcases Nat.lt_or_ge t T with lt | ge
        · rw [show T = t+1 by omega] at hT; rw [hT] at hc; cases hc
        · obtain ⟨a, h1, h2, h3, h4⟩ := ih ge
          refine ⟨a, h1, by omega, h3, fun j hj1 hj2 => ?_⟩
          rcases Nat.lt_or_ge j (t+1) with lt | ge'
          · exact h4 j hj1 (by omega)
          · rw [show j = t+1 by omega]; exact hc

/-- **Constant black runs bound the black overlap.** If every black run that starts after the
white age `T` has length exactly `L`, then at every width at most `T + 1` black-centred words are
seen both after a black centre and after a white centre. -/
theorem blackOverlap_le_of_constant_runs {T L : Nat} (hT : cell T 0 = false)
    (hL : ∀ a, T ≤ a → cell a 0 = false → cell (a+1) 0 = true →
      (∀ i, i < L → cell (a+1+i) 0 = true) ∧ cell (a+1+L) 0 = false) (w : Nat) :
    (blackOverlap w).length ≤ T + 1 := by
  have nd : (blackOverlap w).Nodup := by
    unfold blackOverlap overlap; exact ((S1_nodup w).filter _).filter _
  have := nd.length_le_of_subset (l₂ := (List.range T).map (fun t => row w (t+1)) ++ [bks w 0 [true]]) (by
    intro v hv
    unfold blackOverlap at hv
    rw [List.mem_filter] at hv
    obtain ⟨hS1, hS0⟩ := mem_overlap.mp hv.1
    obtain ⟨t, ht, rfl⟩ := mem_S1.mp hS1
    obtain ⟨t', ht', eq⟩ := mem_S0.mp hS0
    have head : cell (t+1) 0 = true := by have := hv.2; rwa [head_row] at this
    by_cases early : t < T
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr early, rfl⟩)
    by_cases early' : t' < T
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨t', List.mem_range.mpr early', eq⟩)
    have ht0 : T ≤ t := by omega
    have ht0' : T ≤ t' := by omega
    have head' : cell (t'+1) 0 = true := by
      have := congrArg (fun u : List Bool => u.getD 0 false) eq
      simp only [head_row] at this; rw [this]; exact head
    obtain ⟨runL, _⟩ := hL t' ht0' ht' head'
    by_cases long : w < L
    · apply List.mem_append_right
      have := bks_row w 0 (t'+1) (fun i hi => runL i (by omega))
      rw [row_zero, runL w long, show 0 + w = w by omega] at this
      rw [← eq, ← this]; exact List.mem_singleton_self _
    · exfalso
      have tr : ∀ i, i ≤ L → cell (t+1+i) 0 = cell (t'+1+i) 0 := fun i hi => by
        have := transfer eq.symm i (by omega) (fun j hj => runL j (by omega))
        have := congrArg (fun u : List Bool => u.getD 0 false) this
        simpa only [head_row] using this
      obtain ⟨a, ha1, ha2, ha3, ha4⟩ := last_white hT t ht0
      have hat : a < t := by
        rcases Nat.lt_or_ge a t with h | h
        · exact h
        · rw [show a = t by omega, ht] at ha3; cases ha3
      have a1 : cell (a+1) 0 = true := ha4 (a+1) (by omega) (by omega)
      obtain ⟨_, stopA⟩ := hL a ha1 ha3 a1
      by_cases p : a+1+L ≤ t
      · rw [ha4 (a+1+L) (by omega) p] at stopA; cases stopA
      · have i_lt : a+1+L - (t+1) < L := by omega
        have := tr (a+1+L-(t+1)) (by omega)
        rw [show t+1+(a+1+L-(t+1)) = a+1+L by omega, runL _ i_lt] at this
        rw [this] at stopA; cases stopA)
  simpa using this

/-! ## Periods up to four have a single black run length -/

def sel4 (b0 b1 b2 b3 : Bool) (j : Nat) : Bool :=
  if j = 0 then b0 else if j = 1 then b1 else if j = 2 then b2 else b3

def sel3 (b0 b1 b2 : Bool) (j : Nat) : Bool := if j = 0 then b0 else if j = 1 then b1 else b2

theorem fin4 : ∀ (b0 b1 b2 b3 : Bool) (r r0 i : Fin 4),
    sel4 b0 b1 b2 b3 r.val = false → sel4 b0 b1 b2 b3 ((r.val+1) % 4) = true →
    sel4 b0 b1 b2 b3 r0.val = false → sel4 b0 b1 b2 b3 ((r0.val+1) % 4) = true →
    sel4 b0 b1 b2 b3 ((r.val+1+i.val) % 4) = sel4 b0 b1 b2 b3 ((r0.val+1+i.val) % 4) := by decide

theorem fin3 : ∀ (b0 b1 b2 : Bool) (r r0 i : Fin 3),
    sel3 b0 b1 b2 r.val = false → sel3 b0 b1 b2 ((r.val+1) % 3) = true →
    sel3 b0 b1 b2 r0.val = false → sel3 b0 b1 b2 ((r0.val+1) % 3) = true →
    sel3 b0 b1 b2 ((r.val+1+i.val) % 3) = sel3 b0 b1 b2 ((r0.val+1+i.val) % 3) := by decide

theorem mod_period (f : Nat → Bool) (q : Nat) (per : ∀ m, f (m+q) = f m) (m : Nat) :
    f m = f (m % q) := by
  have step : ∀ k r, f (r + k*q) = f r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih => intro r; rw [show r + (k+1)*q = (r + k*q) + q by rw [Nat.succ_mul]; omega, per, ih]
  have e := Nat.mod_add_div m q
  calc f m = f (m % q + (m / q) * q) := by rw [Nat.mul_comm (m / q) q, e]
    _ = f (m % q) := step _ _

theorem rot4 (f : Nat → Bool) (per : ∀ m, f (m+4) = f m) {n n0 : Nat}
    (h1 : f n = false) (h2 : f (n+1) = true) (h3 : f n0 = false) (h4 : f (n0+1) = true) :
    ∀ i, f (n+1+i) = f (n0+1+i) := by
  have key : ∀ m, f m = sel4 (f 0) (f 1) (f 2) (f 3) (m % 4) := fun m => by
    rw [mod_period f 4 per m]
    have : m % 4 < 4 := Nat.mod_lt _ (by decide)
    unfold sel4
    by_cases a : m % 4 = 0
    · simp [a]
    by_cases b : m % 4 = 1
    · simp [b]
    by_cases c : m % 4 = 2
    · simp [c]
    · rw [show m % 4 = 3 by omega]; simp
  intro i
  rw [key] at h1 h2 h3 h4 ⊢
  rw [key (n0+1+i)]
  have := fin4 (f 0) (f 1) (f 2) (f 3) ⟨n % 4, Nat.mod_lt _ (by decide)⟩ ⟨n0 % 4, Nat.mod_lt _ (by decide)⟩
    ⟨i % 4, Nat.mod_lt _ (by decide)⟩ h1 (by rw [show (n % 4 + 1) % 4 = (n+1) % 4 by omega]; exact h2) h3
    (by rw [show (n0 % 4 + 1) % 4 = (n0+1) % 4 by omega]; exact h4)
  simp only at this
  rw [show (n % 4 + 1 + i % 4) % 4 = (n+1+i) % 4 by omega,
    show (n0 % 4 + 1 + i % 4) % 4 = (n0+1+i) % 4 by omega] at this
  exact this

theorem rot3 (f : Nat → Bool) (per : ∀ m, f (m+3) = f m) {n n0 : Nat}
    (h1 : f n = false) (h2 : f (n+1) = true) (h3 : f n0 = false) (h4 : f (n0+1) = true) :
    ∀ i, f (n+1+i) = f (n0+1+i) := by
  have key : ∀ m, f m = sel3 (f 0) (f 1) (f 2) (m % 3) := fun m => by
    rw [mod_period f 3 per m]
    have : m % 3 < 3 := Nat.mod_lt _ (by decide)
    unfold sel3
    by_cases a : m % 3 = 0
    · simp [a]
    by_cases b : m % 3 = 1
    · simp [b]
    · rw [show m % 3 = 2 by omega]; simp
  intro i
  rw [key] at h1 h2 h3 h4 ⊢
  rw [key (n0+1+i)]
  have := fin3 (f 0) (f 1) (f 2) ⟨n % 3, Nat.mod_lt _ (by decide)⟩ ⟨n0 % 3, Nat.mod_lt _ (by decide)⟩
    ⟨i % 3, Nat.mod_lt _ (by decide)⟩ h1 (by rw [show (n % 3 + 1) % 3 = (n+1) % 3 by omega]; exact h2) h3
    (by rw [show (n0 % 3 + 1) % 3 = (n0+1) % 3 by omega]; exact h4)
  simp only at this
  rw [show (n % 3 + 1 + i % 3) % 3 = (n+1+i) % 3 by omega,
    show (n0 % 3 + 1 + i % 3) % 3 = (n0+1+i) % 3 by omega] at this
  exact this

theorem per_iter {T p : Nat} (per : ∀ t, T ≤ t → cell (t+p) 0 = cell t 0) :
    ∀ k t, T ≤ t → cell (t+k*p) 0 = cell t 0
  | 0, t, _ => by simp
  | k+1, t, h => by
    rw [show t+(k+1)*p = (t+k*p)+p by rw [Nat.succ_mul]; omega, per _ (by omega), per_iter per k t h]

/-- From a white age on, a centre column whose rotations agree after every black-run start has a
single black-run length. -/
theorem constant_runs_of_rot {T' q : Nat} (hq : 2 ≤ q)
    (per : ∀ n, cell (T'+(n+q)) 0 = cell (T'+n) 0)
    (rot : ∀ n n0, cell (T'+n) 0 = false → cell (T'+(n+1)) 0 = true →
      cell (T'+n0) 0 = false → cell (T'+(n0+1)) 0 = true →
      ∀ i, cell (T'+(n+1+i)) 0 = cell (T'+(n0+1+i)) 0) :
    ∃ L, ∀ a, T' ≤ a → cell a 0 = false → cell (a+1) 0 = true →
      (∀ i, i < L → cell (a+1+i) 0 = true) ∧ cell (a+1+L) 0 = false := by
  by_cases hs : ∃ n, cell (T'+n) 0 = false ∧ cell (T'+(n+1)) 0 = true
  · obtain ⟨n0, s0, s1⟩ := hs
    have start : cell (T'+n0+1) 0 = true := by rw [show T'+n0+1 = T'+(n0+1) by omega]; exact s1
    rcases run_split true (T'+n0+1) start q with all | ⟨l, _, _, run, stop⟩
    · have := all (q-1) (by omega)
      rw [show T'+n0+1+(q-1) = T'+(n0+q) by omega, per n0, s0] at this; cases this
    · refine ⟨l, fun a ha w0 b0 => ?_⟩
      have w0' : cell (T'+(a-T')) 0 = false := by rw [show T'+(a-T') = a by omega]; exact w0
      have b0' : cell (T'+(a-T'+1)) 0 = true := by rw [show T'+(a-T'+1) = a+1 by omega]; exact b0
      have r := rot (a-T') n0 w0' b0' s0 s1
      have eqi : ∀ i, cell (a+1+i) 0 = cell (T'+n0+1+i) 0 := fun i => by
        have := r i
        rwa [show T'+(a-T'+1+i) = a+1+i by omega, show T'+(n0+1+i) = T'+n0+1+i by omega] at this
      refine ⟨fun i hi => by rw [eqi]; exact run i hi, ?_⟩
      rw [eqi]; simpa using stop
  · refine ⟨0, fun a ha w0 b0 => absurd ⟨a-T', ?_, ?_⟩ hs⟩
    · rw [show T'+(a-T') = a by omega]; exact w0
    · rw [show T'+(a-T'+1) = a+1 by omega]; exact b0

/-- **Unbounded black overlap excludes eventual periods `1` to `4`.** -/
theorem not_period_le_four_of_blackOverlap (h : ∀ N, ∃ w, N < (blackOverlap w).length) :
    ¬ ∃ T p, 1 ≤ p ∧ p ≤ 4 ∧ ∀ t, T ≤ t → cell (t+p) 0 = cell t 0 := by
  rintro ⟨T, p, hp1, hp4, per⟩
  obtain ⟨T', h1, _, hw⟩ := Rule30CenterRuns.exists_white (T+1) (by omega)
  have hT' : cell T' 0 = false := hw
  have runs : ∃ L, ∀ a, T' ≤ a → cell a 0 = false → cell (a+1) 0 = true →
      (∀ i, i < L → cell (a+1+i) 0 = true) ∧ cell (a+1+L) 0 = false := by
    by_cases three : p = 3
    · subst three
      have per3 : ∀ n, cell (T'+(n+3)) 0 = cell (T'+n) 0 := fun n => by
        rw [show T'+(n+3) = (T'+n)+3 by omega]; exact per _ (by omega)
      exact constant_runs_of_rot (by decide) per3 (fun n n0 a b c d i =>
        rot3 (fun m => cell (T'+m) 0) per3 a b c d i)
    · have per4 : ∀ n, cell (T'+(n+4)) 0 = cell (T'+n) 0 := fun n => by
        have k : ∃ k, 4 = k*p := by
          rcases (show p = 1 ∨ p = 2 ∨ p = 4 by omega) with e | e | e
          · exact ⟨4, by omega⟩
          · exact ⟨2, by omega⟩
          · exact ⟨1, by omega⟩
        obtain ⟨k, hk⟩ := k
        rw [show T'+(n+4) = (T'+n)+k*p by omega]; exact per_iter per k _ (by omega)
      exact constant_runs_of_rot (by decide) per4 (fun n n0 a b c d i =>
        rot4 (fun m => cell (T'+m) 0) per4 a b c d i)
  obtain ⟨L, hL⟩ := runs
  obtain ⟨w, big⟩ := h (T'+1)
  exact absurd (blackOverlap_le_of_constant_runs hT' hL w) (by omega)

end Ruliology.CellularAutomata.Rule30TransitionVocabulary
