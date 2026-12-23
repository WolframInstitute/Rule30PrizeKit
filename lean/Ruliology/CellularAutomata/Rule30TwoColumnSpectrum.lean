module

public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy
public import Ruliology.CellularAutomata.Rule30PeriodThreeBackwardPreimage

/-!
# The two-column spectrum of the left-permutive rules 210, 30, 90 and 150

For a rule `left ⊕ g(center, right)` and a column `a`, `lang g a n` lists the realizable
two-column words `(x_t(a), x_t(a+1))_{t<n}` over all configurations `x : Int → Bool` and
`count g a n` counts them.

Generic laws. Flipping `x_0(a-n)` toggles `x_n(a)` and nothing else up to time `n`
(`flip_west_word`), so every one-letter extension comes with its `c0`-partner and every
realizable word has `2` or `4` extensions: `count g a (n+1) = 2 count g a n + 2 openCount g a n`,
with `openCount` the number of words admitting both next `c1` values (`count_succ_open`). If moreover `g` is
right-permutive, `x_0(a+1+n)` toggles `x_n(a+1)` alone (`flip_east_edge`), every word is open and
`count g a n = 4^n` (`count_g90`, `count_g150`). Any column can be prescribed through the left half
(`realize_col`), and a two-column word is realizable as soon as its predecessor at `(a+1, a+2)` is
(`column_recursion`).

Rule 210. Let `y_t(j) = x_t(a+1+j)`. Rule 210 moves the row as `y_{t+1}(j+1) = F y_t (j)` with
`F y i = y i ⊕ (¬y(i+1) ∧ y(i+2))`, and `F` preserves the parity of the first `1`
(`good_F`, `evGood_F`). Hence the five-state automaton `step` tracks that parity
(`sem`): it never dies on a realizable word, forces `c1 = 0` in state `e`, and its absorbing state
`lk` is a permanent diagonal `x_{t0+k}(a+k) = 1` (`lock_forever`) that screens the eastern half,
so after a lock `c1` is a function of the word (`screen`, `lock_determined`). Conversely every word
that the automaton accepts without locking, followed by at most one locking letter, is realized
through the predecessor `(c1(t), c0(t) ⊕ c1(t+1))` (`realize_aword`). Counting by state gives,
for every column `a` and length `L`,

`count g210 a L = (L + 1) * 2 ^ L` (`count_g210`).

Rule 30. `count g30 a L` is the two-column count of `Rule30TwoColumnEntropy` (`count_g30`);
it is strictly below `4 ^ L` for `L ≥ 2` (`count_g30_lt_four_pow`), because after `c1 = 1` the term
`c1 ∨ c2` erases the right input and forces `c1(t+1) = ¬c0(t)` (`g30_forced`); it is at least
`3 * 2 ^ L - 2` because the all-white word is open (`count_g30_ge`); and it dominates the rule 210
count as soon as at least `2 ^ n` words of every length `n` are open (`count_g30_ge_of_open`), strictly
for `L ≥ 5` given one extra open word at length four (`count_g30_gt_of_open`, `spectrum_of_open`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoColumnSpectrum

open Rule30Jen Rule30Realization Rule30TwoColumnEntropy Rule30PeriodThreeBackwardPreimage

/-- A two-column letter `(c0, c1)`. -/
abbrev Letter := Bool × Bool

theorem evolG_g30 (x : Int → Bool) : ∀ t p, evolG g30 x t p = evol x t p
  | 0, _ => rfl
  | t + 1, p => by simp only [evolG, evol, evolG_g30 x t, rule, g30]

/-- The letter of `x` at time `t` on the columns `a`, `a + 1`. -/
def letterAt (g : Bool → Bool → Bool) (x : Int → Bool) (a : Int) (t : Nat) : Letter :=
  (evolG g x t a, evolG g x t (a + 1))

/-- The two-column word of length `n` at columns `a`, `a + 1`. -/
def colWord (g : Bool → Bool → Bool) (a : Int) (n : Nat) (x : Int → Bool) : List Letter :=
  (List.range n).map (letterAt g x a)

theorem colWord_succ (g : Bool → Bool → Bool) (a : Int) (n : Nat) (x : Int → Bool) :
    colWord g a (n + 1) x = colWord g a n x ++ [letterAt g x a n] := by
  simp [colWord, List.range_succ]

theorem colWord_length (g : Bool → Bool → Bool) (a : Int) (n : Nat) (x : Int → Bool) :
    (colWord g a n x).length = n := by
  simp [colWord]

theorem colWord_congr {g : Bool → Bool → Bool} {a : Int} {x x' : Int → Bool} :
    ∀ {n : Nat}, (∀ t, t < n → letterAt g x a t = letterAt g x' a t) →
      colWord g a n x = colWord g a n x'
  | 0, _ => rfl
  | n + 1, h => by
    rw [colWord_succ, colWord_succ, colWord_congr (fun t ht => h t (by omega)), h n (by omega)]

theorem colWord_eq_iff {g : Bool → Bool → Bool} {a : Int} {x : Int → Bool} {n : Nat}
    {f : Nat → Letter} :
    colWord g a n x = (List.range n).map f ↔ ∀ t, t < n → letterAt g x a t = f t := by
  unfold colWord
  constructor
  · intro h t ht
    have e := congrArg (fun l => l[t]?) h
    simpa [ht] using e
  · intro h
    exact List.map_congr_left (fun t ht => h t (List.mem_range.1 ht))

theorem colWord_prefix {g : Bool → Bool → Bool} {a : Int} {x x' : Int → Bool} {n : Nat}
    (h : colWord g a n x = colWord g a n x') : ∀ t, t < n → letterAt g x a t = letterAt g x' a t := by
  intro t ht
  have e := congrArg (fun l => l[t]?) h
  simpa [colWord, ht] using e

/-- The four letters. -/
def letters : List Letter := [(false, false), (true, false), (false, true), (true, true)]

theorem mem_letters (l : Letter) : l ∈ letters := by
  obtain ⟨a, b⟩ := l
  cases a <;> cases b <;> decide

theorem letters_nodup : letters.Nodup := by decide

/-- All words of length `n`. -/
def allW : Nat → List (List Letter)
  | 0 => [[]]
  | n + 1 => (allW n).flatMap fun w => letters.map fun l => w ++ [l]

theorem mem_allW : ∀ (n : Nat) (w : List Letter), w.length = n → w ∈ allW n
  | 0, w, h => by
    rw [List.length_eq_zero_iff.1 h]
    simp [allW]
  | n + 1, w, h => by
    have ne : w ≠ [] := by
      intro e
      rw [e] at h
      simp at h
    have split := (List.dropLast_concat_getLast ne).symm
    have hl : w.dropLast.length = n := by simp [h]
    simp only [allW, List.mem_flatMap, List.mem_map]
    exact ⟨w.dropLast, mem_allW n _ hl, w.getLast ne, mem_letters _, split.symm⟩

/-- Extending every word of a duplicate-free list by duplicate-free letter lists gives no
duplicates. -/
theorem nodup_ext {l : List (List Letter)} (hl : l.Nodup) (E : List Letter → List Letter)
    (hE : ∀ w, (E w).Nodup) : (l.flatMap fun w => (E w).map fun e => w ++ [e]).Nodup := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.nodup_append]
    obtain ⟨hw, hws⟩ := List.nodup_cons.1 hl
    refine ⟨List.Pairwise.map (fun e => w ++ [e]) (fun a b hab e => hab (by simpa using e)) (hE w),
      ih hws, ?_⟩
    intro u hu v hv e
    simp only [List.mem_map] at hu
    simp only [List.mem_flatMap, List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hu
    obtain ⟨w', hw', b, _, rfl⟩ := hv
    have := (List.append_inj' e rfl).1
    exact hw (this ▸ hw')

theorem allW_nodup : ∀ n, (allW n).Nodup
  | 0 => by simp [allW]
  | n + 1 => nodup_ext (allW_nodup n) (fun _ => letters) (fun _ => letters_nodup)

/-- The realizable two-column words of length `n` at the columns `a`, `a + 1`. -/
noncomputable def lang (g : Bool → Bool → Bool) (a : Int) (n : Nat) : List (List Letter) := by
  classical
  exact (allW n).filter fun w => decide (∃ x : Int → Bool, colWord g a n x = w)

/-- The number of realizable two-column words. -/
noncomputable def count (g : Bool → Bool → Bool) (a : Int) (n : Nat) : Nat := (lang g a n).length

theorem mem_lang {g : Bool → Bool → Bool} {a : Int} {n : Nat} {w : List Letter} :
    w ∈ lang g a n ↔ ∃ x : Int → Bool, colWord g a n x = w := by
  classical
  simp only [lang, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨x, rfl⟩
  exact mem_allW n _ (colWord_length g a n x)

theorem lang_nodup (g : Bool → Bool → Bool) (a : Int) (n : Nat) : (lang g a n).Nodup := by
  classical
  exact List.Pairwise.filter _ (allW_nodup n)

theorem colWord_mem (g : Bool → Bool → Bool) (a : Int) (n : Nat) (x : Int → Bool) :
    colWord g a n x ∈ lang g a n :=
  mem_lang.2 ⟨x, rfl⟩

theorem length_eq_of_subset {l l' : List (List Letter)} (h : l.Nodup) (h' : l'.Nodup)
    (s : ∀ w, w ∈ l ↔ w ∈ l') : l.length = l'.length :=
  Nat.le_antisymm (h.length_le_of_subset fun w hw => (s w).1 hw)
    (h'.length_le_of_subset fun w hw => (s w).2 hw)

theorem count_zero (g : Bool → Bool → Bool) (a : Int) : count g a 0 = 1 := by
  have h := length_eq_of_subset (l' := [[]]) (lang_nodup g a 0) (by simp)
    (fun w => by
      rw [mem_lang, List.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · rintro rfl; exact ⟨fun _ => false, rfl⟩)
  simpa [count] using h

/-! ### Counting by one-letter extensions -/

/-- The number of one-letter extensions of `w` that are realizable and satisfy `Q`. -/
noncomputable def ext (g : Bool → Bool → Bool) (a : Int) (n : Nat) (Q : List Letter → Bool)
    (w : List Letter) : Nat :=
  (letters.filter fun l => decide (w ++ [l] ∈ lang g a (n + 1)) && Q (w ++ [l])).length

theorem lang_succ_split {g : Bool → Bool → Bool} {a : Int} {n : Nat} {v : List Letter}
    (hv : v ∈ lang g a (n + 1)) : ∃ w l, w ∈ lang g a n ∧ v = w ++ [l] := by
  obtain ⟨x, rfl⟩ := mem_lang.1 hv
  exact ⟨colWord g a n x, letterAt g x a n, colWord_mem g a n x, colWord_succ g a n x⟩

theorem lang_prefix {g : Bool → Bool → Bool} {a : Int} {n : Nat} {w : List Letter} {l : Letter}
    (h : w ++ [l] ∈ lang g a (n + 1)) : w ∈ lang g a n := by
  obtain ⟨x, hx⟩ := mem_lang.1 h
  rw [colWord_succ] at hx
  rw [← (List.append_inj' hx rfl).1]
  exact colWord_mem g a n x

/-- Realizable words of length `n + 1` satisfying `Q`, summed over their
length-`n` prefixes. -/
theorem count_filter_succ (g : Bool → Bool → Bool) (a : Int) (n : Nat) (Q : List Letter → Bool) :
    ((lang g a (n + 1)).filter Q).length = ((lang g a n).map (ext g a n Q)).sum := by
  classical
  let F := (lang g a n).flatMap fun w =>
    (letters.filter fun l => decide (w ++ [l] ∈ lang g a (n + 1)) && Q (w ++ [l])).map
      fun e => w ++ [e]
  have nF : F.Nodup := nodup_ext (lang_nodup g a n) _ (fun _ => letters_nodup.filter _)
  have eq := length_eq_of_subset ((lang_nodup g a (n + 1)).filter Q) nF (fun v => by
    simp only [List.mem_filter, F, List.mem_flatMap, List.mem_map, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hq⟩
      obtain ⟨w, l, hw, rfl⟩ := lang_succ_split hv
      exact ⟨w, hw, l, ⟨mem_letters l, hv, hq⟩, rfl⟩
    · rintro ⟨w, _, l, ⟨_, hv, hq⟩, rfl⟩
      exact ⟨hv, hq⟩)
  rw [eq]
  simp only [F, List.length_flatMap, List.length_map]
  rfl

theorem sum_two_ind {l : List (List Letter)} {h : List Letter → Nat} (P : List Letter → Bool)
    (hh : ∀ w ∈ l, h w = 2 + 2 * (if P w then 1 else 0)) :
    (l.map h).sum = 2 * l.length + 2 * (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, List.sum_cons, ih (fun v hv => hh v (List.mem_cons_of_mem _ hv)),
      hh w List.mem_cons_self, List.filter_cons]
    cases P w <;> simp <;> omega

theorem sum_ind {l : List (List Letter)} {h : List Letter → Nat} (P : List Letter → Bool)
    (hh : ∀ w ∈ l, h w = 2 * (if P w then 1 else 0)) :
    (l.map h).sum = 2 * (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, List.sum_cons, ih (fun v hv => hh v (List.mem_cons_of_mem _ hv)),
      hh w List.mem_cons_self, List.filter_cons]
    cases P w <;> simp <;> omega

/-! ### Flips -/

/-- Flip the initial cell `q`. -/
def flip (x : Int → Bool) (q : Int) (p : Int) : Bool := if p = q then !x p else x p

theorem flip_west (g : Bool → Bool → Bool) (x : Int → Bool) (q : Int) :
    ∀ (t : Nat) (p : Int), q + t < p → evolG g (flip x q) t p = evolG g x t p
  | 0, p, h => by simp [evolG, flip, show p ≠ q by omega]
  | t + 1, p, h => by
    simp only [evolG]
    rw [flip_west g x q t (p - 1) (by omega), flip_west g x q t p (by omega),
      flip_west g x q t (p + 1) (by omega)]

/-- The flip of `x_0(q)` toggles `x_t(q + t)`. -/
theorem flip_west_edge (g : Bool → Bool → Bool) (x : Int → Bool) (q : Int) :
    ∀ t : Nat, evolG g (flip x q) t (q + t) = !evolG g x t (q + t)
  | 0 => by simp [evolG, flip]
  | t + 1 => by
    simp only [evolG]
    rw [show q + ((t + 1 : Nat) : Int) - 1 = q + t by omega, flip_west_edge g x q t,
      flip_west g x q t (q + ((t + 1 : Nat) : Int)) (by omega),
      flip_west g x q t (q + ((t + 1 : Nat) : Int) + 1) (by omega)]
    cases evolG g x t (q + t) <;> simp

theorem flip_east (g : Bool → Bool → Bool) (x : Int → Bool) (q : Int) :
    ∀ (t : Nat) (p : Int), p + t < q → evolG g (flip x q) t p = evolG g x t p
  | 0, p, h => by simp [evolG, flip, show p ≠ q by omega]
  | t + 1, p, h => by
    simp only [evolG]
    rw [flip_east g x q t (p - 1) (by omega), flip_east g x q t p (by omega),
      flip_east g x q t (p + 1) (by omega)]

/-- The flip of `x_0(q)` toggles `x_t(q - t)` while every center on its path
transmits the right input. -/
theorem flip_east_edge (g : Bool → Bool → Bool) (x : Int → Bool) (q : Int) :
    ∀ t : Nat, (∀ s, s < t → ∀ r, g (evolG g x s (q - s - 1)) (!r) = !g (evolG g x s (q - s - 1)) r) →
      evolG g (flip x q) t (q - t) = !evolG g x t (q - t)
  | 0, _ => by simp [evolG, flip]
  | t + 1, h => by
    simp only [evolG]
    rw [show q - ((t + 1 : Nat) : Int) + 1 = q - t by omega,
      flip_east_edge g x q t (fun s hs => h s (by omega)),
      flip_east g x q t (q - ((t + 1 : Nat) : Int) - 1) (by omega),
      flip_east g x q t (q - ((t + 1 : Nat) : Int)) (by omega),
      show q - ((t + 1 : Nat) : Int) = q - t - 1 by omega, h t (by omega)]
    cases evolG g x t (q - t - 1 - 1) <;> simp

/-- Flipping `x_0(a - n)` toggles `c0` at time `n` and nothing earlier. -/
theorem flip_west_word (g : Bool → Bool → Bool) (x : Int → Bool) (a : Int) (n : Nat) :
    colWord g a (n + 1) (flip x (a - n)) =
      colWord g a n x ++ [(!evolG g x n a, evolG g x n (a + 1))] := by
  rw [colWord_succ, colWord_congr (x' := x) (fun t ht => by
    simp only [letterAt]
    rw [flip_west g x (a - n) t a (by omega), flip_west g x (a - n) t (a + 1) (by omega)])]
  have e := flip_west_edge g x (a - n) n
  rw [show a - (n : Int) + n = a by omega] at e
  simp only [letterAt]
  rw [e, flip_west g x (a - n) n (a + 1) (by omega)]

theorem ext_c0 {g : Bool → Bool → Bool} {a : Int} {n : Nat} {w : List Letter} {c b : Bool}
    (h : w ++ [(c, b)] ∈ lang g a (n + 1)) : w ++ [(!c, b)] ∈ lang g a (n + 1) := by
  obtain ⟨x, hx⟩ := mem_lang.1 h
  refine mem_lang.2 ⟨flip x (a - n), ?_⟩
  rw [flip_west_word]
  rw [colWord_succ] at hx
  obtain ⟨e1, e2⟩ := List.append_inj' hx rfl
  simp only [letterAt, List.cons.injEq, Prod.mk.injEq, and_true] at e2
  rw [e1, e2.1, e2.2]

theorem ext_exists {g : Bool → Bool → Bool} {a : Int} {n : Nat} {w : List Letter}
    (h : w ∈ lang g a n) : ∃ l, w ++ [l] ∈ lang g a (n + 1) := by
  obtain ⟨x, rfl⟩ := mem_lang.1 h
  exact ⟨letterAt g x a n, mem_lang.2 ⟨x, colWord_succ g a n x⟩⟩

/-! ### Prescribing a column and the column recursion -/

/-- Any column can be prescribed through the left half, keeping the initial row east of it. -/
theorem realize_col (g : Bool → Bool → Bool) (y : Int → Bool) (b : Int) (col : Nat → Bool) :
    ∀ L : Nat, ∃ x : Int → Bool, (∀ p, b < p → x p = y p) ∧ ∀ t, t ≤ L → evolG g x t b = col t
  | 0 => by
    by_cases h : y b = col 0
    · exact ⟨y, fun _ _ => rfl, fun t ht => by rw [show t = 0 by omega]; exact h⟩
    · refine ⟨flip y b, fun p hp => by simp [flip, show p ≠ b by omega], fun t ht => ?_⟩
      rw [show t = 0 by omega]
      simp only [evolG, flip]
      revert h; cases y b <;> cases col 0 <;> simp
  | L + 1 => by
    obtain ⟨x, hx, hc⟩ := realize_col g y b col L
    by_cases h : evolG g x (L + 1) b = col (L + 1)
    · exact ⟨x, hx, fun t ht => by
        rcases Nat.lt_or_ge t (L + 1) with lt | ge
        · exact hc t (by omega)
        · rw [show t = L + 1 by omega]; exact h⟩
    · refine ⟨flip x (b - (L + 1 : Nat)), fun p hp => ?_, fun t ht => ?_⟩
      · simp only [flip, show p ≠ b - ((L + 1 : Nat) : Int) by omega, ite_false]
        exact hx p hp
      · rcases Nat.lt_or_ge t (L + 1) with lt | ge
        · rw [flip_west g x _ t b (by omega)]
          exact hc t (by omega)
        · rw [show t = L + 1 by omega]
          have e := flip_west_edge g x (b - (L + 1 : Nat)) (L + 1)
          rw [show b - ((L + 1 : Nat) : Int) + ((L + 1 : Nat) : Int) = b by omega] at e
          rw [e]
          revert h; cases evolG g x (L + 1) b <;> cases col (L + 1) <;> simp

/-- Agreement east of `b` persists while the column `b` agrees. -/
theorem east_agree (g : Bool → Bool → Bool) {x y : Int → Bool} {b : Int} {T : Nat}
    (h0 : ∀ p, b < p → x p = y p) (hb : ∀ s, s < T → evolG g x s b = evolG g y s b) :
    ∀ t, t ≤ T → ∀ p, b < p → evolG g x t p = evolG g y t p
  | 0, _, p, hp => h0 p hp
  | t + 1, ht, p, hp => by
    have ih := east_agree g h0 hb t (by omega)
    simp only [evolG]
    rw [ih p hp, ih (p + 1) (by omega)]
    by_cases e : p - 1 = b
    · rw [e, hb t (by omega)]
    · rw [ih (p - 1) (by omega)]

/-- A two-column word `(u, v)` of length `n + 1` is realizable at
`(a, a + 1)` as soon as `(v, w)` is realized at `(a + 1, a + 2)` on `t < n` and
`v(t+1) = u(t) ⊕ g(v(t), w(t))`. -/
theorem column_recursion (g : Bool → Bool → Bool) (a : Int) (n : Nat) (y : Int → Bool)
    (u v w : Nat → Bool)
    (hy : ∀ t, t < n → evolG g y t (a + 1) = v t ∧ evolG g y t (a + 1 + 1) = w t)
    (rel : ∀ t, t < n → v (t + 1) = xor (u t) (g (v t) (w t))) :
    ∃ x : Int → Bool, ∀ t, t ≤ n → evolG g x t a = u t ∧ evolG g x t (a + 1) = v t := by
  obtain ⟨x1, h1, c1⟩ := realize_col g y (a + 1) v n
  have ea := east_agree g h1 (T := n) (fun s hs => by rw [c1 s (by omega), (hy s hs).1])
  have col0 : ∀ t, t < n → evolG g x1 t a = u t := by
    intro t ht
    have e := c1 (t + 1) (by omega)
    simp only [evolG] at e
    rw [show a + 1 - 1 = a by omega, c1 t (by omega), ea t (by omega) (a + 1 + 1) (by omega),
      (hy t ht).2, rel t ht] at e
    revert e
    cases evolG g x1 t a <;> cases u t <;> cases g (v t) (w t) <;> simp
  by_cases h : evolG g x1 n a = u n
  · exact ⟨x1, fun t ht => by
      rcases Nat.lt_or_ge t n with lt | ge
      · exact ⟨col0 t lt, c1 t ht⟩
      · rw [show t = n by omega]; exact ⟨h, c1 n (Nat.le_refl n)⟩⟩
  · refine ⟨flip x1 (a - n), fun t ht => ?_⟩
    rw [flip_west g x1 (a - n) t (a + 1) (by omega)]
    refine ⟨?_, c1 t ht⟩
    rcases Nat.lt_or_ge t n with lt | ge
    · rw [flip_west g x1 (a - n) t a (by omega)]
      exact col0 t lt
    · rw [show t = n by omega]
      have e := flip_west_edge g x1 (a - n) n
      rw [show a - (n : Int) + n = a by omega] at e
      rw [e]
      revert h; cases evolG g x1 n a <;> cases u n <;> simp

/-! ### Open words -/

/-- A realizable word is *open* when both next `c1` values are realizable. -/
noncomputable def isOpen (g : Bool → Bool → Bool) (a : Int) (n : Nat) (w : List Letter) : Bool :=
  (decide (w ++ [(false, false)] ∈ lang g a (n + 1)) || decide (w ++ [(true, false)] ∈ lang g a (n + 1))) &&
    (decide (w ++ [(false, true)] ∈ lang g a (n + 1)) || decide (w ++ [(true, true)] ∈ lang g a (n + 1)))

/-- The number of open words of length `n`. -/
noncomputable def openCount (g : Bool → Bool → Bool) (a : Int) (n : Nat) : Nat :=
  ((lang g a n).filter (isOpen g a n)).length

theorem ext_true_eq {g : Bool → Bool → Bool} {a : Int} {n : Nat} {w : List Letter}
    (hw : w ∈ lang g a n) : ext g a n (fun _ => true) w = 2 + 2 * (if isOpen g a n w then 1 else 0) := by
  classical
  have c0 : ∀ b, (w ++ [(false, b)] ∈ lang g a (n + 1) ↔ w ++ [(true, b)] ∈ lang g a (n + 1)) :=
    fun b => ⟨fun h => ext_c0 h, fun h => ext_c0 h⟩
  obtain ⟨l, hl⟩ := ext_exists hw
  have some : w ++ [(false, false)] ∈ lang g a (n + 1) ∨ w ++ [(false, true)] ∈ lang g a (n + 1) := by
    obtain ⟨c, b⟩ := l
    cases b
    · exact Or.inl (by cases c; exact hl; exact (c0 false).2 hl)
    · exact Or.inr (by cases c; exact hl; exact (c0 true).2 hl)
  unfold ext isOpen
  simp only [letters, List.filter_cons, List.filter_nil, Bool.and_true]
  rw [decide_eq_decide.2 (c0 false), decide_eq_decide.2 (c0 true)]
  rcases some with h | h
  · rw [decide_eq_true ((c0 false).1 h)]
    by_cases h' : w ++ [(true, true)] ∈ lang g a (n + 1)
    · simp [h']
    · simp [h']
  · rw [decide_eq_true ((c0 true).1 h)]
    by_cases h' : w ++ [(true, false)] ∈ lang g a (n + 1)
    · simp [h']
    · simp [h']

/-- The generic recursion `count(n+1) = 2 count(n) + 2 X(n)`. -/
theorem count_succ_open (g : Bool → Bool → Bool) (a : Int) (n : Nat) :
    count g a (n + 1) = 2 * count g a n + 2 * openCount g a n := by
  have h := count_filter_succ g a n (fun _ => true)
  rw [List.filter_eq_self.2 (fun _ _ => rfl), sum_two_ind (isOpen g a n) (fun w hw => ext_true_eq hw)] at h
  exact h

/-! ### Rules 90 and 150: every word is open -/

theorem open_of_toggle {g : Bool → Bool → Bool} (hg : ∀ c r, g c (!r) = !g c r) {a : Int} {n : Nat}
    {w : List Letter} (hw : w ∈ lang g a n) : isOpen g a n w = true := by
  classical
  obtain ⟨x, rfl⟩ := mem_lang.1 hw
  have own := colWord_mem g a (n + 1) x
  rw [colWord_succ] at own
  have tog : colWord g a (n + 1) (flip x (a + 1 + n)) =
      colWord g a n x ++ [(evolG g x n a, !evolG g x n (a + 1))] := by
    rw [colWord_succ, colWord_congr (x' := x) (fun t ht => by
      simp only [letterAt]
      rw [flip_east g x (a + 1 + n) t a (by omega), flip_east g x (a + 1 + n) t (a + 1) (by omega)])]
    have e := flip_east_edge g x (a + 1 + n) n (fun s _ r => hg _ r)
    rw [show a + 1 + (n : Int) - n = a + 1 by omega] at e
    simp only [letterAt]
    rw [e, flip_east g x (a + 1 + n) n a (by omega)]
  have other := colWord_mem g a (n + 1) (flip x (a + 1 + n))
  rw [tog] at other
  simp only [letterAt] at own
  unfold isOpen
  cases h0 : evolG g x n a <;> cases h1 : evolG g x n (a + 1) <;> simp_all

theorem count_toggle {g : Bool → Bool → Bool} (hg : ∀ c r, g c (!r) = !g c r) (a : Int) :
    ∀ L, count g a L = 4 ^ L
  | 0 => count_zero g a
  | L + 1 => by
    have e : openCount g a L = count g a L := by
      unfold openCount count
      rw [List.filter_eq_self.2 (fun w hw => open_of_toggle hg hw)]
    rw [count_succ_open, e, count_toggle hg a L, Nat.pow_succ]
    omega

/-- Rule 90 has the full two-column language. -/
theorem count_g90 (a : Int) (L : Nat) : count g90 a L = 4 ^ L :=
  count_toggle (g := g90) (fun _ _ => rfl) a L

/-- Rule 150 has the full two-column language. -/
theorem count_g150 (a : Int) (L : Nat) : count g150 a L = 4 ^ L :=
  count_toggle (g := g150) (fun c r => by cases c <;> cases r <;> rfl) a L

/-! ### Rule 210: the parity of the first black cell east of the column -/

theorem evolG_succ (g : Bool → Bool → Bool) (x : Int → Bool) (t : Nat) (p : Int) :
    evolG g x (t + 1) p = xor (evolG g x t (p - 1)) (g (evolG g x t p) (evolG g x t (p + 1))) :=
  rfl

/-- The comoving rule-210 map on a half-row. -/
def F (y : Nat → Bool) (i : Nat) : Bool := xor (y i) ((!y (i + 1)) && y (i + 2))

/-- The first black cell of `y`, if any, has an even index. -/
def Good (y : Nat → Bool) : Prop :=
  ∀ k, (∀ i, i < 2 * k + 1 → y i = false) → y (2 * k + 1) = false

/-- The first black cell of `y`, if any, has an odd index. -/
def EvGood (y : Nat → Bool) : Prop :=
  ∀ k, (∀ i, i < 2 * k → y i = false) → y (2 * k) = false

theorem good_of_head {y : Nat → Bool} (h : y 0 = true) : Good y := fun _ hk => by
  have e := hk 0 (by omega)
  rw [h] at e
  cases e

theorem good_of_tail {y : Nat → Bool} (h : EvGood fun j => y (j + 1)) : Good y := fun k hk =>
  h k (fun i _ => hk (i + 1) (by omega))

theorem evGood_of {y : Nat → Bool} (h0 : y 0 = false) (h : Good fun j => y (j + 1)) : EvGood y
  | 0, _ => h0
  | k + 1, hk => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact h k (fun i _ => hk (i + 1) (by omega))

theorem good_zero_one {y : Nat → Bool} (h : Good y) (h0 : y 0 = false) : y 1 = false :=
  h 0 (fun i _ => by rw [show i = 0 by omega]; exact h0)

theorem evGood_head {y : Nat → Bool} (h : EvGood y) : y 0 = false := h 0 (fun _ hi => by omega)

theorem evGood_of_01 {y : Nat → Bool} (h0 : y 0 = false) (h1 : y 1 = true) : EvGood y
  | 0, _ => h0
  | _ + 1, hk => by
    have e := hk 1 (by omega)
    rw [h1] at e
    cases e

theorem good_tail_of_evGood {y : Nat → Bool} (h : EvGood y) : Good fun j => y (j + 1) :=
  fun k hk => by
    have e := h (k + 1) (fun i _ => by
      rcases i with _ | i
      · exact evGood_head h
      · exact hk i (by omega))
    rwa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] at e

theorem good_F_aux : ∀ (k : Nat) (y : Nat → Bool), Good y →
    (∀ i, i < 2 * k + 1 → F y i = false) → F y (2 * k + 1) = false := by
  intro k
  induction k with
  | zero =>
    intro y hy hk
    have f0 := hk 0 (by omega)
    simp only [F] at f0 ⊢
    cases h0 : y 0
    · have h1 := good_zero_one hy h0
      rw [h0, h1] at f0
      simp only [Bool.not_false, Bool.true_and, Bool.false_xor] at f0
      have h3 : y 3 = false := hy 1 (fun i hi => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact f0)
      rw [h1, f0, h3]
      rfl
    · rw [h0] at f0
      cases h1 : y 1 <;> cases h2 : y 2 <;> simp_all
  | succ k ih =>
    intro y hy hk
    have f0 := hk 0 (by omega)
    have tail : Good fun j => y (j + 2) := by
      cases h0 : y 0
      · have h1 := good_zero_one hy h0
        intro m hm
        have e := hy (m + 1) (fun i hi => by
          rcases i with _ | _ | i
          · exact h0
          · exact h1
          · exact hm i (by omega))
        rwa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] at e
      · simp only [F, h0] at f0
        apply good_of_head
        cases h2 : y 2 <;> cases h1 : y 1 <;> simp_all
    have e := ih (fun j => y (j + 2)) tail (fun i hi => hk (i + 2) (by omega))
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega]
    exact e

/-- The comoving map preserves an even first black cell. -/
theorem good_F {y : Nat → Bool} (h : Good y) : Good (F y) := fun k hk => good_F_aux k y h hk

/-- The comoving map preserves an odd first black cell. -/
theorem evGood_F {y : Nat → Bool} (h : EvGood y) : EvGood (F y) := by
  have h0 := evGood_head h
  have tail := good_tail_of_evGood h
  apply evGood_of
  · simp only [F, h0]
    cases h1 : y 1
    · have h2 : y 2 = false := good_zero_one tail h1
      rw [h2]
      rfl
    · rfl
  · exact good_F tail

/-- The half-row east of the column `a` at time `t`. -/
def row (x : Int → Bool) (a : Int) (t : Nat) (j : Nat) : Bool := evolG g210 x t (a + 1 + j)

theorem row_zero (x : Int → Bool) (a : Int) (t : Nat) : row x a t 0 = evolG g210 x t (a + 1) := by
  simp [row]

theorem row_succ_zero (x : Int → Bool) (a : Int) (t : Nat) :
    row x a (t + 1) 0 = xor (evolG g210 x t a) ((!row x a t 0) && row x a t 1) := by
  unfold row
  rw [evolG_succ, show a + 1 + ((0 : Nat) : Int) - 1 = a by omega,
    show a + 1 + ((0 : Nat) : Int) + 1 = a + 1 + ((1 : Nat) : Int) by omega]
  rfl

theorem row_tail (x : Int → Bool) (a : Int) (t : Nat) :
    (fun j => row x a (t + 1) (j + 1)) = F (row x a t) := by
  funext j
  unfold row F
  rw [evolG_succ, show a + 1 + ((j + 1 : Nat) : Int) - 1 = a + 1 + (j : Int) by omega,
    show a + 1 + ((j + 1 : Nat) : Int) + 1 = a + 1 + ((j + 2 : Nat) : Int) by omega]
  rfl

/-- A permanent diagonal starts at `(t, p)`: a black cell whose eastern half-row has an even
first black cell. -/
def DiagLock (x : Int → Bool) (t : Nat) (p : Int) : Prop :=
  evolG g210 x t p = true ∧ Good fun j : Nat => evolG g210 x t (p + 1 + j)

theorem lock_step {x : Int → Bool} {t : Nat} {p : Int} (h : DiagLock x t p) :
    DiagLock x (t + 1) (p + 1) := by
  obtain ⟨hp, hg⟩ := h
  have e0 : evolG g210 x t (p + 1 + ((0 : Nat) : Int)) = evolG g210 x t (p + 1) := by
    rw [show p + 1 + ((0 : Nat) : Int) = p + 1 by omega]
  have e1 : evolG g210 x t (p + 1 + ((1 : Nat) : Int)) = evolG g210 x t (p + 1 + 1) := by
    rw [show p + 1 + ((1 : Nat) : Int) = p + 1 + 1 by omega]
  constructor
  · rw [evolG_succ, show p + 1 - 1 = p by omega, hp]
    cases h0 : evolG g210 x t (p + 1)
    · have h1 := good_zero_one hg (by rw [e0]; exact h0)
      rw [e1] at h1
      simp [g210, h1]
    · simp [g210]
  · have shape : (fun j : Nat => evolG g210 x (t + 1) (p + 1 + 1 + j)) =
        F (fun j : Nat => evolG g210 x t (p + 1 + j)) := by
      funext j
      unfold F
      rw [evolG_succ, show p + 1 + 1 + (j : Int) - 1 = p + 1 + (j : Int) by omega,
        show p + 1 + 1 + (j : Int) = p + 1 + ((j + 1 : Nat) : Int) by omega,
        show p + 1 + ((j + 1 : Nat) : Int) + 1 = p + 1 + ((j + 2 : Nat) : Int) by omega]
      rfl
    rw [shape]
    exact good_F hg

/-- The diagonal lock is permanent. -/
theorem lock_forever {x : Int → Bool} {t : Nat} {p : Int} (h : DiagLock x t p) :
    ∀ k : Nat, DiagLock x (t + k) (p + k)
  | 0 => by simpa using h
  | k + 1 => by
    rw [show p + ((k + 1 : Nat) : Int) = p + k + 1 by omega]
    exact lock_step (lock_forever h k)

/-- After a common lock at `(t0, a)`, the cells `a + 1, …, a + k` at `t0 + k`
depend only on the column `a` on `t0, …, t0 + k - 1`. -/
theorem screen {x x' : Int → Bool} {a : Int} {t0 : Nat} (hx : DiagLock x t0 a)
    (hx' : DiagLock x' t0 a) : ∀ k : Nat,
      (∀ j, j < k → evolG g210 x (t0 + j) a = evolG g210 x' (t0 + j) a) →
      ∀ i : Nat, 1 ≤ i → i ≤ k → evolG g210 x (t0 + k) (a + i) = evolG g210 x' (t0 + k) (a + i)
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | k + 1, hc, i, h1, h2 => by
    have ih := screen hx hx' k (fun j hj => hc j (by omega))
    have dk := (lock_forever hx k).1
    have dk' := (lock_forever hx' k).1
    by_cases top : i = k + 1
    · rw [top, (lock_forever hx (k + 1)).1, (lock_forever hx' (k + 1)).1]
    · have left : evolG g210 x (t0 + k) (a + i - 1) = evolG g210 x' (t0 + k) (a + i - 1) := by
        by_cases i1 : i = 1
        · rw [i1, show a + ((1 : Nat) : Int) - 1 = a by omega]
          exact hc k (by omega)
        · rw [show a + (i : Int) - 1 = a + ((i - 1 : Nat) : Int) by omega]
          exact ih (i - 1) (by omega) (by omega)
      rw [show t0 + (k + 1) = t0 + k + 1 by omega, evolG_succ, evolG_succ, left]
      by_cases mid : i = k
      · rw [mid, dk, dk']
        simp [g210]
      · rw [ih i h1 (by omega), show a + (i : Int) + 1 = a + ((i + 1 : Nat) : Int) by omega,
          ih (i + 1) (by omega) (by omega)]

/-! ### The rule 210 automaton -/

/-- States: no information (`z`), even first black cell east (`o`), odd first black cell east
(`e`), locked (`lk`), impossible (`dd`). -/
inductive St
  | z | o | e | lk | dd
  deriving DecidableEq

def step : St → Letter → St
  | .z, (false, false) => .z
  | .z, (true, false) => .o
  | .z, (false, true) => .e
  | .z, (true, true) => .lk
  | .o, (false, _) => .e
  | .o, (true, _) => .lk
  | .e, (_, false) => .o
  | .e, (_, true) => .dd
  | .lk, _ => .lk
  | .dd, _ => .dd

def run (w : List Letter) : St := w.foldl step .z

theorem run_snoc (w : List Letter) (l : Letter) : run (w ++ [l]) = step (run w) l := by
  simp [run, List.foldl_append]

def runF (f : Nat → Letter) : Nat → St
  | 0 => .z
  | t + 1 => step (runF f t) (f t)

theorem run_colWord (x : Int → Bool) (a : Int) :
    ∀ n, run (colWord g210 a n x) = runF (letterAt g210 x a) n
  | 0 => rfl
  | n + 1 => by rw [colWord_succ, run_snoc, run_colWord x a n]; rfl

theorem runF_congr {f f' : Nat → Letter} : ∀ {n : Nat}, (∀ t, t < n → f t = f' t) →
    runF f n = runF f' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [runF]
    rw [runF_congr (fun t ht => h t (by omega)), h n (by omega)]

theorem runF_lk {f : Nat → Letter} {t : Nat} (h : runF f t = .lk) : ∀ k, runF f (t + k) = .lk
  | 0 => h
  | k + 1 => by
    show step (runF f (t + k)) (f (t + k)) = .lk
    rw [runF_lk h k]
    rfl

/-- The semantics of the states on the half-row east of the column. -/
def Sem (x : Int → Bool) (a : Int) (t : Nat) : St → Prop
  | .z => True
  | .o => Good (row x a t)
  | .e => EvGood (row x a t)
  | .lk => ∃ t0, t0 < t ∧ DiagLock x t0 a ∧ runF (letterAt g210 x a) t0 ≠ .lk ∧
      runF (letterAt g210 x a) (t0 + 1) = .lk
  | .dd => False

/-- The automaton reads the parity of the first black cell east of the column. -/
theorem sem (x : Int → Bool) (a : Int) : ∀ t, Sem x a t (runF (letterAt g210 x a) t)
  | 0 => trivial
  | t + 1 => by
    have ih := sem x a t
    have r0 := row_succ_zero x a t
    have rt := row_tail x a t
    have d0 := row_zero x a t
    show Sem x a (t + 1) (step (runF (letterAt g210 x a) t) (evolG g210 x t a, evolG g210 x t (a + 1)))
    generalize hs : runF (letterAt g210 x a) t = s at ih
    have lockAt : evolG g210 x t a = true → Good (row x a t) → s ≠ .lk →
        step s (evolG g210 x t a, evolG g210 x t (a + 1)) = .lk →
        Sem x a (t + 1) .lk := fun hc hg hn hl =>
      ⟨t, by omega, ⟨hc, hg⟩, by rw [hs]; exact hn, by
        show step (runF (letterAt g210 x a) t) (letterAt g210 x a t) = .lk
        rw [hs]; exact hl⟩
    have tailGood : Good (row x a t) → Good (row x a (t + 1)) ∨ row x a (t + 1) 0 = false →
        Good (fun j => row x a (t + 1) (j + 1)) := fun hg _ => by rw [rt]; exact good_F hg
    cases s with
    | z =>
      cases hc : evolG g210 x t a <;> cases hd : evolG g210 x t (a + 1)
      · trivial
      · show EvGood (row x a (t + 1))
        have hg : Good (row x a t) := good_of_head (by rw [d0, hd])
        apply evGood_of
        · rw [r0, hc, d0, hd]; rfl
        · rw [rt]; exact good_F hg
      · show Good (row x a (t + 1))
        cases h1 : row x a t 1
        · apply good_of_head
          rw [r0, hc, d0, hd, h1]; rfl
        · apply good_of_tail
          rw [rt]
          exact evGood_F (evGood_of_01 (by rw [d0, hd]) h1)
      · exact lockAt hc (good_of_head (by rw [d0, hd])) (by intro e; cases e) (by rw [hc, hd]; rfl)
    | o =>
      cases hc : evolG g210 x t a
      · show EvGood (row x a (t + 1))
        apply evGood_of
        · rw [r0, hc]
          cases h0 : row x a t 0
          · rw [good_zero_one ih h0]; rfl
          · rfl
        · rw [rt]; exact good_F ih
      · exact lockAt hc ih (by intro e; cases e) (by rw [hc]; rfl)
    | e =>
      have hd : evolG g210 x t (a + 1) = false := by rw [← d0]; exact evGood_head ih
      rw [hd]
      show Good (row x a (t + 1))
      apply good_of_tail
      rw [rt]
      exact evGood_F ih
    | lk =>
      obtain ⟨t0, ht0, rest⟩ := ih
      exact ⟨t0, by omega, rest⟩
    | dd => exact ih.elim

theorem runF_ne_dd (x : Int → Bool) (a : Int) (t : Nat) : runF (letterAt g210 x a) t ≠ .dd := by
  intro h
  have s := sem x a t
  rw [h] at s
  exact s

theorem e_forces (x : Int → Bool) (a : Int) (t : Nat) (h : runF (letterAt g210 x a) t = .e) :
    evolG g210 x t (a + 1) = false := by
  have s := sem x a t
  rw [h] at s
  rw [← row_zero]
  exact evGood_head s

/-- After a lock, `c1` is a function of the word. -/
theorem lock_determined {x x' : Int → Bool} {a : Int} {n : Nat}
    (hw : colWord g210 a n x = colWord g210 a n x') (hl : run (colWord g210 a n x) = .lk) :
    evolG g210 x n (a + 1) = evolG g210 x' n (a + 1) := by
  have agree := colWord_prefix hw
  have rf : ∀ m, m ≤ n → runF (letterAt g210 x a) m = runF (letterAt g210 x' a) m :=
    fun m hm => runF_congr (fun t ht => agree t (by omega))
  rw [run_colWord] at hl
  have s := sem x a n
  have s' := sem x' a n
  rw [hl] at s
  rw [← rf n (Nat.le_refl n), hl] at s'
  obtain ⟨t0, h0, lx, n0, e0⟩ := s
  obtain ⟨t1, h1, lx', n1, e1⟩ := s'
  rw [← rf t1 (by omega)] at n1
  rw [← rf (t1 + 1) (by omega)] at e1
  have same : t0 = t1 := by
    rcases Nat.lt_trichotomy t0 t1 with lt | eq | gt
    · have z := runF_lk e0 (t1 - (t0 + 1))
      rw [show t0 + 1 + (t1 - (t0 + 1)) = t1 by omega] at z
      exact absurd z n1
    · exact eq
    · have z := runF_lk e1 (t0 - (t1 + 1))
      rw [show t1 + 1 + (t0 - (t1 + 1)) = t0 by omega] at z
      exact absurd z n0
  subst same
  have sc := screen lx lx' (n - t0) (fun j hj => by
    have e := agree (t0 + j) (by omega)
    simp only [letterAt, Prod.mk.injEq] at e
    exact e.1) 1 (by omega) (by omega)
  rw [show t0 + (n - t0) = n by omega, show a + ((1 : Nat) : Int) = a + 1 by omega] at sc
  exact sc

/-! ### Realizing the accepted words -/

def isZOE : St → Bool
  | .z => true
  | .o => true
  | .e => true
  | _ => false

def Inv (so sp : St) (v : Bool) : Prop :=
  (so = .z ∧ (sp = .z ∨ (sp = .e ∧ v = true))) ∨ (so = .o ∧ (sp = .e ∨ (sp = .z ∧ v = true))) ∨
    (so = .e ∧ sp = .o ∧ v = false)

theorem inv_step : ∀ (so sp : St) (vt ut vt1 : Bool), Inv so sp vt → isZOE so = true →
    isZOE (step so (ut, vt)) = true → ¬ (step so (ut, vt) = .e ∧ vt1 = true) →
    Inv (step so (ut, vt)) (step sp (vt, xor ut vt1)) vt1 ∧ isZOE (step sp (vt, xor ut vt1)) = true := by
  intro so sp vt ut vt1
  cases so <;> cases sp <;> cases vt <;> cases ut <;> cases vt1 <;> simp [Inv, step, isZOE]

theorem rel_step : ∀ (so : St) (ut c vt1 : Bool), isZOE so = true →
    isZOE (step so (ut, true)) = true → step (step so (ut, true)) (c, vt1) ≠ .dd → vt1 = ut := by
  intro so ut c vt1
  cases so <;> cases ut <;> cases c <;> cases vt1 <;> simp [step, isZOE]

theorem zoe_stuck {f : Nat → Letter} {t : Nat} (h : isZOE (runF f t) = false) :
    ∀ k, isZOE (runF f (t + k)) = false
  | 0 => h
  | k + 1 => by
    have ih := zoe_stuck h k
    show isZOE (step (runF f (t + k)) (f (t + k))) = false
    revert ih
    cases runF f (t + k) <;> simp [isZOE, step]

theorem zoe_mono {f : Nat → Letter} {n : Nat} (h : isZOE (runF f n) = true) :
    ∀ t, t ≤ n → isZOE (runF f t) = true := by
  intro t ht
  cases e : isZOE (runF f t)
  · have z := zoe_stuck e (n - t)
    rw [show t + (n - t) = n by omega, h] at z
    cases z
  · rfl

/-- The predecessor word `(c1(t), c0(t) ⊕ c1(t+1))`. -/
def pf (f : Nat → Letter) (t : Nat) : Letter := ((f t).2, xor (f t).1 (f (t + 1)).2)

theorem pred_aword {f : Nat → Letter} {n : Nat} (hA : isZOE (runF f n) = true)
    (hL : runF f (n + 1) ≠ .dd) : isZOE (runF (pf f) n) = true := by
  have key : ∀ t, t ≤ n → Inv (runF f t) (runF (pf f) t) (f t).2 ∧ isZOE (runF (pf f) t) = true := by
    intro t
    induction t with
    | zero => intro _; cases h : (f 0).2 <;> simp [Inv, runF, isZOE]
    | succ t ih =>
      intro ht
      obtain ⟨iv, _⟩ := ih (by omega)
      have noE : ¬ (step (runF f t) ((f t).1, (f t).2) = .e ∧ (f (t + 1)).2 = true) := by
        rintro ⟨he, hv⟩
        have d : runF f (t + 2) = .dd := by
          show step (step (runF f t) (f t)) (f (t + 1)) = .dd
          rw [show f t = ((f t).1, (f t).2) from rfl, he, show f (t + 1) = ((f (t + 1)).1, (f (t + 1)).2) from rfl, hv]
          rfl
        by_cases last : t + 2 = n + 1
        · rw [last] at d; exact hL d
        · have z := zoe_mono hA (t + 2) (by omega)
          rw [d] at z; cases z
      have r := inv_step (runF f t) (runF (pf f) t) (f t).2 (f t).1 (f (t + 1)).2 iv
        (zoe_mono hA t (by omega)) (zoe_mono hA (t + 1) ht) noE
      exact r
  exact (key n (Nat.le_refl n)).2

theorem aword_rel {f : Nat → Letter} {n : Nat} (hA : isZOE (runF f n) = true)
    (hL : runF f (n + 1) ≠ .dd) : ∀ t, t < n → (f t).2 = true → (f (t + 1)).2 = (f t).1 := by
  intro t ht hv
  have s1 : isZOE (step (runF f t) ((f t).1, true)) = true := by
    have z : isZOE (step (runF f t) (f t)) = true := zoe_mono hA (t + 1) ht
    rwa [show f t = ((f t).1, true) from Prod.ext rfl hv] at z
  have s2 : step (step (runF f t) ((f t).1, true)) ((f (t + 1)).1, (f (t + 1)).2) ≠ .dd := by
    intro d
    have d' : runF f (t + 2) = .dd := by
      show step (step (runF f t) (f t)) (f (t + 1)) = .dd
      rw [show f t = ((f t).1, (f t).2) from rfl, hv]
      exact d
    by_cases last : t + 2 = n + 1
    · rw [last] at d'; exact hL d'
    · have z := zoe_mono hA (t + 2) (by omega)
      rw [d'] at z; cases z
  exact rel_step _ _ _ _ (zoe_mono hA t (by omega)) s1 s2

/-- Every accepted word, followed by at most one locking letter, is realizable at every column. -/
theorem realize_aword : ∀ (n : Nat) (f : Nat → Letter),
    (n = 0 ∨ (isZOE (runF f (n - 1)) = true ∧ runF f n ≠ .dd)) →
    ∀ a : Int, ∃ x : Int → Bool, ∀ t, t < n → letterAt g210 x a t = f t
  | 0, _, _, _ => ⟨fun _ => false, fun _ ht => absurd ht (by omega)⟩
  | n + 1, f, h, a => by
    have hA : isZOE (runF f n) = true := by
      rcases h with h | h
      · omega
      · exact h.1
    have hL : runF f (n + 1) ≠ .dd := by
      rcases h with h | h
      · omega
      · exact h.2
    have hp := pred_aword hA hL
    have hpL : n = 0 ∨ (isZOE (runF (pf f) (n - 1)) = true ∧ runF (pf f) n ≠ .dd) := by
      rcases Nat.eq_zero_or_pos n with z | z
      · exact Or.inl z
      · refine Or.inr ⟨zoe_mono hp (n - 1) (by omega), fun d => ?_⟩
        rw [d] at hp; cases hp
    obtain ⟨y, hy⟩ := realize_aword n (pf f) hpL (a + 1)
    obtain ⟨x, hx⟩ := column_recursion g210 a n y (fun t => (f t).1) (fun t => (f t).2)
      (fun t => xor (f t).1 (f (t + 1)).2)
      (fun t ht => by
        have e := hy t ht
        simp only [letterAt, pf, Prod.mk.injEq] at e
        exact e)
      (fun t ht => by
        cases hv : (f t).2
        · simp [g210]
        · rw [aword_rel hA hL t ht hv]
          simp [g210])
    exact ⟨x, fun t ht => by
      obtain ⟨e1, e2⟩ := hx t (by omega)
      simp only [letterAt, e1, e2]⟩

/-! ### Counting the rule 210 language -/

theorem lang_zero (g : Bool → Bool → Bool) (a : Int) : lang g a 0 = [[]] := by
  have c := count_zero g a
  unfold count at c
  match h : lang g a 0, c with
  | [u], _ =>
    have m : u ∈ lang g a 0 := by rw [h]; exact List.mem_singleton_self u
    obtain ⟨x, rfl⟩ := mem_lang.1 m
    rfl

theorem run_ne_dd {a : Int} {n : Nat} {w : List Letter} (hw : w ∈ lang g210 a n) : run w ≠ .dd := by
  obtain ⟨x, rfl⟩ := mem_lang.1 hw
  rw [run_colWord]
  exact runF_ne_dd x a n

theorem step_ne_dd {a : Int} {n : Nat} {w : List Letter} {l : Letter}
    (h : w ++ [l] ∈ lang g210 a (n + 1)) : step (run w) l ≠ .dd := by
  have e := run_ne_dd h
  rwa [run_snoc] at e

theorem aword_ext_mem {a : Int} {n : Nat} {w : List Letter} {l : Letter} (hw : w ∈ lang g210 a n)
    (hA : isZOE (run w) = true) (hl : step (run w) l ≠ .dd) : w ++ [l] ∈ lang g210 a (n + 1) := by
  obtain ⟨x, rfl⟩ := mem_lang.1 hw
  let f : Nat → Letter := fun t => if t < n then letterAt g210 x a t else l
  have rn : runF f n = run (colWord g210 a n x) := by
    rw [run_colWord]
    exact runF_congr (fun t ht => by simp [f, ht])
  have rn1 : runF f (n + 1) = step (run (colWord g210 a n x)) l := by
    show step (runF f n) (f n) = _
    rw [rn]
    simp [f]
  obtain ⟨x', hx'⟩ := realize_aword (n + 1) f
    (Or.inr ⟨by rw [Nat.add_sub_cancel, rn]; exact hA, by rw [rn1]; exact hl⟩) a
  refine mem_lang.2 ⟨x', ?_⟩
  rw [colWord_succ, colWord_congr (x' := x) (fun t ht => by rw [hx' t (by omega)]; simp [f, ht]),
    hx' n (by omega)]
  simp [f]

theorem lock_same {a : Int} {n : Nat} {w : List Letter} (hl : run w = .lk) {c b c' b' : Bool}
    (h : w ++ [(c, b)] ∈ lang g210 a (n + 1)) (h' : w ++ [(c', b')] ∈ lang g210 a (n + 1)) :
    b = b' := by
  obtain ⟨x, hx⟩ := mem_lang.1 h
  obtain ⟨x', hx'⟩ := mem_lang.1 h'
  rw [colWord_succ] at hx hx'
  obtain ⟨e1, e2⟩ := List.append_inj' hx rfl
  obtain ⟨e1', e2'⟩ := List.append_inj' hx' rfl
  simp only [letterAt, List.cons.injEq, Prod.mk.injEq, and_true] at e2 e2'
  rw [← e2.2, ← e2'.2]
  exact lock_determined (e1.trans e1'.symm) (by rw [e1]; exact hl)

def isZO : St → Bool
  | .z => true
  | .o => true
  | _ => false

def isZE : St → Bool
  | .z => true
  | .e => true
  | _ => false

/-- Open words of rule 210 are exactly the words in state `z` or `o`. -/
theorem isOpen_g210 {a : Int} {n : Nat} {w : List Letter} (hw : w ∈ lang g210 a n) :
    isOpen g210 a n w = isZO (run w) := by
  classical
  have hd := run_ne_dd hw
  unfold isOpen
  generalize hs : run w = s at hd
  cases s with
  | z =>
    have m : ∀ l, w ++ [l] ∈ lang g210 a (n + 1) := fun l => aword_ext_mem hw (by rw [hs]; rfl)
      (by rw [hs]; obtain ⟨c, b⟩ := l; cases c <;> cases b <;> intro e <;> cases e)
    simp [m, isZO]
  | o =>
    have m : ∀ l, w ++ [l] ∈ lang g210 a (n + 1) := fun l => aword_ext_mem hw (by rw [hs]; rfl)
      (by rw [hs]; obtain ⟨c, b⟩ := l; cases c <;> cases b <;> intro e <;> cases e)
    simp [m, isZO]
  | e =>
    have n1 : ∀ c, w ++ [(c, true)] ∉ lang g210 a (n + 1) := fun c m => by
      have z := step_ne_dd m
      rw [hs] at z
      exact z rfl
    rw [decide_eq_false (n1 false), decide_eq_false (n1 true)]
    simp [isZO]
  | lk =>
    show _ = false
    cases h1 : decide (w ++ [(false, false)] ∈ lang g210 a (n + 1)) <;>
      cases h2 : decide (w ++ [(true, false)] ∈ lang g210 a (n + 1)) <;>
      cases h3 : decide (w ++ [(false, true)] ∈ lang g210 a (n + 1)) <;>
      cases h4 : decide (w ++ [(true, true)] ∈ lang g210 a (n + 1)) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4 <;>
      first
        | rfl
        | exact absurd (lock_same hs h1 h3) (by decide)
        | exact absurd (lock_same hs h1 h4) (by decide)
        | exact absurd (lock_same hs h2 h3) (by decide)
        | exact absurd (lock_same hs h2 h4) (by decide)
  | dd => exact absurd rfl hd

theorem ext_state {a : Int} {n : Nat} {w : List Letter} (hw : w ∈ lang g210 a n) (q : St → Bool)
    (hq : q .lk = false) : ext g210 a n (fun v => q (run v)) w =
      (letters.filter fun l => (step (run w) l != .dd) && q (step (run w) l)).length := by
  classical
  unfold ext
  congr 1
  apply List.filter_congr
  intro l _
  simp only [run_snoc]
  cases hA : isZOE (run w)
  · have hlk : run w = .lk := by
      have hd := run_ne_dd hw
      generalize run w = s at hA hd ⊢
      cases s <;> first | rfl | exact absurd rfl hd | cases hA
    rw [hlk, show step .lk l = .lk from rfl, hq]
    simp
  · by_cases hl : step (run w) l = .dd
    · rw [decide_eq_false (fun m => step_ne_dd m hl), hl]
      rfl
    · rw [decide_eq_true (aword_ext_mem hw hA hl)]
      simp [hl]

/-- Words in state `z` or `o`. -/
noncomputable def X210 (a : Int) (n : Nat) : Nat := ((lang g210 a n).filter fun v => isZO (run v)).length

/-- Words in state `z` or `e`. -/
noncomputable def Y210 (a : Int) (n : Nat) : Nat := ((lang g210 a n).filter fun v => isZE (run v)).length

theorem X210_succ (a : Int) (n : Nat) : X210 a (n + 1) = 2 * Y210 a n := by
  unfold X210 Y210
  rw [count_filter_succ g210 a n (fun v => isZO (run v))]
  apply sum_ind (fun v => isZE (run v))
  intro w hw
  rw [ext_state hw isZO rfl]
  have := run_ne_dd hw
  generalize run w = s at this
  cases s <;> first | rfl | exact absurd rfl this

theorem Y210_succ (a : Int) (n : Nat) : Y210 a (n + 1) = 2 * X210 a n := by
  unfold X210 Y210
  rw [count_filter_succ g210 a n (fun v => isZE (run v))]
  apply sum_ind (fun v => isZO (run v))
  intro w hw
  rw [ext_state hw isZE rfl]
  have := run_ne_dd hw
  generalize run w = s at this
  cases s <;> first | rfl | exact absurd rfl this

theorem XY210 (a : Int) : ∀ n, X210 a n = 2 ^ n ∧ Y210 a n = 2 ^ n
  | 0 => by
    simp only [X210, Y210, lang_zero]
    exact ⟨rfl, rfl⟩
  | n + 1 => by
    rw [X210_succ, Y210_succ, (XY210 a n).1, (XY210 a n).2, Nat.pow_succ]
    omega

theorem openCount_g210 (a : Int) (n : Nat) : openCount g210 a n = 2 ^ n := by
  rw [← (XY210 a n).1]
  unfold openCount X210
  congr 1
  exact List.filter_congr (fun w hw => isOpen_g210 hw)

/-- At every column `a`, the number of realizable
two-column words of length `L` is `(L + 1) 2^L`. -/
theorem count_g210 (a : Int) : ∀ L, count g210 a L = (L + 1) * 2 ^ L
  | 0 => count_zero g210 a
  | L + 1 => by
    rw [count_succ_open, openCount_g210, count_g210 a L, Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    rw [Nat.mul_comm 2 (L * 2 ^ L), Nat.mul_assoc, Nat.mul_comm (2 ^ L) 2]

/-- A word is realizable for rule 210 if and only if its automaton run never
dies and, once locked, its `c1` letters follow the lock. In particular a word whose run dies is
never realized. -/
theorem prohibited_g210 (a : Int) (n : Nat) (x : Int → Bool) : run (colWord g210 a n x) ≠ .dd :=
  run_ne_dd (colWord_mem g210 a n x)

/-- Every word whose run stays in `z`, `o`, `e` is realized at every column. -/
theorem realized_g210 (a : Int) : ∀ (n : Nat) (w : List Letter), w.length = n →
    isZOE (run w) = true → w ∈ lang g210 a n
  | 0, w, hl, _ => by
    cases w with
    | nil => rw [lang_zero]; exact List.mem_singleton_self _
    | cons _ _ => simp at hl
  | n + 1, w, hl, hA => by
    have ne : w ≠ [] := by intro e; rw [e] at hl; simp at hl
    have split := List.dropLast_concat_getLast ne
    rw [← split] at hA ⊢
    rw [run_snoc] at hA
    have hw : isZOE (run w.dropLast) = true := by
      generalize run w.dropLast = s at hA
      cases s <;> first | rfl | cases hA
    exact aword_ext_mem (realized_g210 a n _ (by simp [hl]) hw) hw
      (by intro e; rw [e] at hA; cases hA)

/-! ### Rule 30: the bridge and the two bounds -/

theorem colWord_g30 (a : Int) (n : Nat) (x : Int → Bool) : colWord g30 a n x = twoColWord a n x := by
  simp only [colWord, twoColWord]
  congr 1
  funext t
  simp only [letterAt]
  rw [evolG_g30, evolG_g30]

/-- The generic count for rule 30 is the two-column count of the entropy module. -/
theorem count_g30 (a : Int) (L : Nat) : count g30 a L = twoColCount a L :=
  length_eq_of_subset (lang_nodup g30 a L) (twoColLanguage_nodup a L) (fun w => by
    rw [mem_lang, mem_twoColLanguage]
    simp only [colWord_g30])

theorem count_le_four_pow (g : Bool → Bool → Bool) (a : Int) : ∀ n, count g a n ≤ 4 ^ n
  | 0 => by rw [count_zero]; decide
  | n + 1 => by
    have h1 := count_le_four_pow g a n
    have h2 : openCount g a n ≤ count g a n := List.length_filter_le _ _
    rw [count_succ_open, Nat.pow_succ]
    omega

/-- After `c1 = 1`, rule 30 forces
`c1(t+1) = ¬ c0(t)`, because `c1 ∨ c2 = 1` erases the right input. -/
theorem g30_forced {a : Int} {n : Nat} {w : List Letter} {c' c b : Bool}
    (h : w ++ [(c', true)] ++ [(c, b)] ∈ lang g30 a (n + 1 + 1)) : b = !c' := by
  obtain ⟨x, hx⟩ := mem_lang.1 h
  rw [colWord_succ, colWord_succ] at hx
  obtain ⟨e1, e2⟩ := List.append_inj' hx rfl
  obtain ⟨_, e3⟩ := List.append_inj' e1 rfl
  simp only [letterAt, List.cons.injEq, Prod.mk.injEq, and_true] at e2 e3
  rw [← e2.2, evolG_succ, show a + 1 - 1 = a by omega, e3.1, e3.2]
  simp [g30]

theorem not_open_g30 {a : Int} {n : Nat} {w : List Letter} {c' : Bool} :
    isOpen g30 a (n + 1) (w ++ [(c', true)]) = false := by
  classical
  unfold isOpen
  cases c'
  · have n0 : ∀ c, w ++ [(false, true), (c, false)] ∉ lang g30 a (n + 1 + 1) :=
      fun c h => absurd (g30_forced (w := w) (by rw [List.append_assoc]; exact h)) (by decide)
    simp [n0]
  · have n1 : ∀ c, w ++ [(true, true), (c, true)] ∉ lang g30 a (n + 1 + 1) :=
      fun c h => absurd (g30_forced (w := w) (by rw [List.append_assoc]; exact h)) (by decide)
    simp [n1]

theorem exists_last_true (a : Int) (n : Nat) : ∃ w c, w ++ [(c, true)] ∈ lang g30 a (n + 1) := by
  obtain ⟨x, _, hx⟩ := realize_col g30 (fun _ => false) (a + 1) (fun _ => true) n
  refine ⟨colWord g30 a n x, evolG g30 x n a, ?_⟩
  have m := colWord_mem g30 a (n + 1) x
  rw [colWord_succ] at m
  rw [show letterAt g30 x a n = (evolG g30 x n a, true) by
    simp only [letterAt, hx n (Nat.le_refl n)]] at m
  exact m

theorem openCount_lt_g30 (a : Int) (n : Nat) : openCount g30 a (n + 1) < count g30 a (n + 1) := by
  obtain ⟨w, c, hm⟩ := exists_last_true a n
  unfold openCount count
  exact List.length_filter_lt_length_iff_exists.2 ⟨_, hm, by rw [not_open_g30]; decide⟩

/-- From length two on, rule 30 misses part of the full two-column language. -/
theorem count_g30_lt_four_pow (a : Int) {L : Nat} (hL : 2 ≤ L) : count g30 a L < 4 ^ L := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 + 1 := ⟨L - 2, by omega⟩
  have h1 := count_le_four_pow g30 a (n + 1)
  have h2 := openCount_lt_g30 a n
  rw [count_succ_open, Nat.pow_succ]
  omega

/-- The same bound for the two-column count of the entropy module. -/
theorem twoColCount_lt_four_pow (a : Int) {L : Nat} (hL : 2 ≤ L) : twoColCount a L < 4 ^ L := by
  rw [← count_g30]
  exact count_g30_lt_four_pow a hL

/-- The all-white initial row. -/
def zeroRow : Int → Bool := fun _ => false

theorem evolG_zeroRow (g : Bool → Bool → Bool) (hg : g false false = false) :
    ∀ t p, evolG g zeroRow t p = false
  | 0, _ => rfl
  | t + 1, p => by
    rw [evolG_succ, evolG_zeroRow g hg t, evolG_zeroRow g hg t, evolG_zeroRow g hg t, hg]
    rfl

/-- A flip at `a + 1 + n` travels along the white
anti-diagonal and toggles `c1(n)` alone. -/
theorem open_zero_g30 (a : Int) (n : Nat) : isOpen g30 a n (colWord g30 a n zeroRow) = true := by
  classical
  have z := evolG_zeroRow g30 rfl
  have own := colWord_mem g30 a (n + 1) zeroRow
  rw [colWord_succ] at own
  have tog : colWord g30 a (n + 1) (flip zeroRow (a + 1 + n)) =
      colWord g30 a n zeroRow ++ [(false, true)] := by
    rw [colWord_succ, colWord_congr (x' := zeroRow) (fun t ht => by
      simp only [letterAt]
      rw [flip_east g30 zeroRow (a + 1 + n) t a (by omega),
        flip_east g30 zeroRow (a + 1 + n) t (a + 1) (by omega)])]
    have e := flip_east_edge g30 zeroRow (a + 1 + n) n (fun s _ r => by rw [z]; cases r <;> rfl)
    rw [show a + 1 + (n : Int) - n = a + 1 by omega] at e
    simp only [letterAt]
    rw [e, flip_east g30 zeroRow (a + 1 + n) n a (by omega), z, z]
    rfl
  have other := colWord_mem g30 a (n + 1) (flip zeroRow (a + 1 + n))
  rw [tog] at other
  simp only [letterAt, z] at own
  unfold isOpen
  simp [own, other]

theorem one_le_openCount_g30 (a : Int) (n : Nat) : 1 ≤ openCount g30 a n := by
  unfold openCount
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨colWord_mem g30 a n zeroRow, open_zero_g30 a n⟩)

/-- At every column `a` and length `L`, `3 * 2 ^ L ≤ count g30 a L + 2`. -/
theorem count_g30_ge (a : Int) : ∀ L, 3 * 2 ^ L ≤ count g30 a L + 2
  | 0 => by rw [count_zero]; decide
  | L + 1 => by
    have h1 := count_g30_ge a L
    have h2 := one_le_openCount_g30 a L
    rw [count_succ_open, Nat.pow_succ]
    omega

theorem pow_step (L P : Nat) : (L + 1 + 1) * (P * 2) = (L + 1) * P * 2 + P * 2 := by
  rw [Nat.add_mul (L + 1) 1 (P * 2), Nat.one_mul, Nat.mul_assoc]

/-- If at least `2^n` words of each
length `n` are open, then rule 30 has at least the rule 210 count `(L + 1) 2^L`. -/
theorem count_g30_ge_of_open (a : Int) (h : ∀ n, 2 ^ n ≤ openCount g30 a n) :
    ∀ L, (L + 1) * 2 ^ L ≤ count g30 a L
  | 0 => by rw [count_zero]; decide
  | L + 1 => by
    have h1 := count_g30_ge_of_open a h L
    have h2 := h L
    rw [count_succ_open, Nat.pow_succ, pow_step]
    omega

/-- One extra open word at length four makes rule 30 strictly exceed
rule 210 at every length `L ≥ 5`. -/
theorem count_g30_gt_of_open (a : Int) (h : ∀ n, 2 ^ n ≤ openCount g30 a n)
    (h4 : 2 ^ 4 < openCount g30 a 4) : ∀ L, 5 ≤ L → (L + 1) * 2 ^ L < count g30 a L := by
  have key : ∀ k, (k + 4 + 1 + 1) * 2 ^ (k + 4 + 1) < count g30 a (k + 4 + 1) := by
    intro k
    induction k with
    | zero =>
      have h1 : 80 ≤ count g30 a 4 := count_g30_ge_of_open a h 4
      have h4' : 16 < openCount g30 a 4 := h4
      show 192 < count g30 a (4 + 1)
      rw [count_succ_open]
      omega
    | succ k ih =>
      rw [show k + 1 + 4 + 1 = k + 4 + 1 + 1 by omega]
      have h2 := h (k + 4 + 1)
      generalize k + 4 + 1 = M at ih h2 ⊢
      rw [count_succ_open, Nat.pow_succ, pow_step]
      omega
  intro L hL
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 4 + 1 := ⟨L - 5, by omega⟩
  exact key k

/-- Rule 30 lies strictly below the bipermutive
rules 90 and 150 at every length `L ≥ 2`, at every column. -/
theorem spectrum_upper (a : Int) {L : Nat} (hL : 2 ≤ L) :
    count g30 a L < count g90 a L ∧ count g30 a L < count g150 a L := by
  rw [count_g90, count_g150]
  exact ⟨count_g30_lt_four_pow a hL, count_g30_lt_four_pow a hL⟩

/-- The two-column spectrum, with the lower half reduced to the open-word bound. -/
theorem spectrum_of_open (a : Int) (h : ∀ n, 2 ^ n ≤ openCount g30 a n)
    (h4 : 2 ^ 4 < openCount g30 a 4) {L : Nat} (hL : 5 ≤ L) :
    count g210 a L < count g30 a L ∧ count g30 a L < count g90 a L ∧
      count g90 a L = count g150 a L := by
  refine ⟨?_, (spectrum_upper a (by omega)).1, by rw [count_g90, count_g150]⟩
  rw [count_g210]
  exact count_g30_gt_of_open a h h4 L hL

/-- Rule 210 sits strictly below rules 90 and 150 from length two on; at length one all
four letters occur for both. -/
theorem g210_lt_g90 (a : Int) {L : Nat} (hL : 2 ≤ L) : count g210 a L < count g90 a L := by
  rw [count_g210, count_g90]
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 + 1 := ⟨L - 2, by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 2 ^ (n + 1 + 1) ≤ 4 ^ (n + 1 + 1) := Nat.pow_le_pow_left (by decide) _
    have key : (n + 1 + 1 + 1 + 1) * 2 ^ (n + 1 + 1 + 1) =
        (n + 1 + 1 + 1) * 2 ^ (n + 1 + 1) * 2 + 2 ^ (n + 1 + 1) * 2 := by
      rw [Nat.pow_succ (n := 2)]
      exact pow_step _ _
    rw [key, Nat.pow_succ (n := 4)]
    show (n + 1 + 1 + 1) * 2 ^ (n + 1 + 1) * 2 + 2 ^ (n + 1 + 1) * 2 < 4 ^ (n + 1 + 1) * 4
    revert ih hp
    generalize (n + 1 + 1 + 1) * 2 ^ (n + 1 + 1) = X
    generalize 2 ^ (n + 1 + 1) = P
    generalize 4 ^ (n + 1 + 1) = Y
    intro ih hp
    omega

theorem g210_one (a : Int) : count g210 a 1 = count g90 a 1 := by
  rw [count_g210, count_g90]


end Ruliology.CellularAutomata.Rule30TwoColumnSpectrum
