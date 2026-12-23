module

public import Ruliology.CellularAutomata.Rule30TwoColumnSpectrum
public import Ruliology.CellularAutomata.Rule30FiniteRoots

/-!
# Cylinder multiplicities of the two-column words of the left-permutive rules

For a rule `left ⊕ g(center, right)`, a column `a` and a length `L`, the two-column word
`(x_t(a), x_t(a+1))_{t<L}` depends only on the `2L` cells `x(a-L+1), …, x(a+L)` (`colWord_local`).
`mult g a L w` counts the rows of `2L` cells, listed by `allLists (2L)` and placed by `window a L`,
whose word is `w`, so `mult g a L w / 4^L` is the measure of the cylinder of `w` under the
uniform Bernoulli measure.

* The multiplicities of the realizable words add up to `4^L` (`sum_mult`) and every realizable
  word has positive multiplicity (`mult_pos`), so the support of the word measure is exactly
  `lang g a L`.
* Rules 90 and 150 give every word of length `L` multiplicity one (`mult_g90`, `mult_g150`).
* If `g false r = r` the all-white word has multiplicity one (`mult_white`).
* For rule 210 the all-black word has multiplicity at least `2^(L-1)`, because the right input of
  a black cell is masked (`mult_g210_black`), so rule 210 is not uniform on its support for
  `L ≥ 2` (`g210_not_uniform`). Its support has `(L+1) 2^L` of the `4^L` words.
* Rule 30 has a word of multiplicity at least two for `L ≥ 2` (`g30_repeated_word`).
* Words and counts do not depend on the column (`lang_shift`, `count_shift`).
* Unrolling the open-word recursion gives `count g a L = 2^L + Σ_{n<L} openCount g a n · 2^(L-n)`
  (`count_eq_open_sum`), so rule 30 has more two-column words than rule 210 at length `L` exactly
  when `L · 2^L < Σ_{n<L} openCount g30 a n · 2^(L-n)` (`separation_iff`); for rule 210 the sum is
  `L · 2^L` (`g210_open_sum`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoColumnSeparation

open Rule30Jen Rule30FiniteRoots Rule30PeriodThreeBackwardPreimage Rule30Realization Rule30TwoColumnSpectrum

/-! ### Translation -/

theorem evolG_shift (g : Bool → Bool → Bool) (x : Int → Bool) (a : Int) :
    ∀ t p, evolG g (fun q => x (q + a)) t p = evolG g x t (p + a)
  | 0, _ => rfl
  | t + 1, p => by
    simp only [evolG, evolG_shift g x a t]
    rw [show p - 1 + a = p + a - 1 by omega, show p + 1 + a = p + a + 1 by omega]

theorem colWord_shift (g : Bool → Bool → Bool) (x : Int → Bool) (a : Int) (n : Nat) :
    colWord g 0 n (fun q => x (q + a)) = colWord g a n x := by
  unfold colWord
  apply List.map_congr_left
  intro t _
  simp only [letterAt, evolG_shift]
  rw [show (0 : Int) + a = a by omega, show (0 : Int) + 1 + a = a + 1 by omega]

theorem lang_shift (g : Bool → Bool → Bool) (a : Int) (n : Nat) : lang g a n = lang g 0 n := by
  classical
  unfold lang
  apply List.filter_congr
  intro w _
  apply decide_eq_decide.2
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun q => x (q + a), colWord_shift g x a n⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun q => x (q - a), ?_⟩
    rw [← colWord_shift g (fun q => x (q - a)) a n]
    congr
    funext q
    rw [show q + a - a = q by omega]

theorem count_shift (g : Bool → Bool → Bool) (a : Int) (n : Nat) : count g a n = count g 0 n := by
  simp only [count, lang_shift]

/-! ### Locality -/

theorem evolG_local (g : Bool → Bool → Bool) (x y : Int → Bool) :
    ∀ (t : Nat) (p : Int), (∀ q, p - (t : Int) ≤ q → q ≤ p + (t : Int) → x q = y q) →
      evolG g x t p = evolG g y t p
  | 0, p, h => h p (by omega) (by omega)
  | t + 1, p, h => by
    simp only [evolG]
    rw [evolG_local g x y t (p - 1) (fun q h1 h2 => h q (by omega) (by omega)),
      evolG_local g x y t p (fun q h1 h2 => h q (by omega) (by omega)),
      evolG_local g x y t (p + 1) (fun q h1 h2 => h q (by omega) (by omega))]

theorem colWord_local (g : Bool → Bool → Bool) (a : Int) (L : Nat) (x y : Int → Bool)
    (h : ∀ q, a - L + 1 ≤ q → q ≤ a + L → x q = y q) : colWord g a L x = colWord g a L y := by
  apply colWord_congr
  intro t ht
  simp only [letterAt]
  rw [evolG_local g x y t a (fun q h1 h2 => h q (by omega) (by omega)),
    evolG_local g x y t (a + 1) (fun q h1 h2 => h q (by omega) (by omega))]

/-! ### Rows of cells and multiplicities -/

/-- The configuration that carries the row `l` on the cells `a-L+1, a-L+2, …`. -/
def window (a : Int) (L : Nat) (l : List Bool) : Int → Bool :=
  fun p => l.getD (p - (a - L + 1)).toNat false

/-- The row of the `2L` cells `x(a-L+1), …, x(a+L)`. -/
def cells (x : Int → Bool) (a : Int) (L : Nat) : List Bool :=
  (List.range (2 * L)).map fun i : Nat => x (a - L + 1 + (i : Int))

theorem cells_mem (x : Int → Bool) (a : Int) (L : Nat) : cells x a L ∈ allLists (2 * L) := by
  simpa [cells] using mem_allLists (cells x a L)

theorem window_at (a : Int) (L : Nat) (l : List Bool) (i : Nat) :
    window a L l (a - L + 1 + i) = l.getD i false := by
  simp only [window]
  rw [show a - L + 1 + (i : Int) - (a - L + 1) = (i : Int) by omega, Int.toNat_natCast]

theorem window_cells (x : Int → Bool) (a : Int) (L : Nat) :
    ∀ q, a - L + 1 ≤ q → q ≤ a + L → window a L (cells x a L) q = x q := by
  intro q h1 h2
  obtain ⟨i, rfl⟩ : ∃ i : Nat, q = a - L + 1 + i :=
    ⟨(q - (a - L + 1)).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
  rw [window_at]
  have hi : i < 2 * L := by omega
  simp [cells, List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-- The number of rows of `2L` cells around the columns `a`, `a + 1` with two-column word `w`. -/
def mult (g : Bool → Bool → Bool) (a : Int) (L : Nat) (w : List Letter) : Nat :=
  ((allLists (2 * L)).filter fun l => decide (colWord g a L (window a L l) = w)).length

theorem length_filter_or {β : Type} (p q : β → Bool) (hpq : ∀ b, ¬ (p b = true ∧ q b = true)) :
    ∀ l : List β, (l.filter fun b => p b || q b).length = (l.filter p).length + (l.filter q).length
  | [] => rfl
  | b :: l => by
    have ih := length_filter_or p q hpq l
    have hb := hpq b
    simp only [List.filter_cons]
    cases hp : p b <;> cases hq : q b <;> simp_all <;> omega

theorem sum_filter {β γ : Type} [DecidableEq γ] (f : β → γ) (l : List β) :
    ∀ ws : List γ, ws.Nodup →
      (ws.map fun w => (l.filter fun b => decide (f b = w)).length).sum =
        (l.filter fun b => decide (f b ∈ ws)).length
  | [], _ => by
    simp only [List.map_nil, List.sum_nil, List.not_mem_nil, decide_false]
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa [List.filter_cons] using ih
  | w :: ws, h => by
    obtain ⟨hw, hws⟩ := List.nodup_cons.1 h
    rw [List.map_cons, List.sum_cons, sum_filter f l ws hws,
      ← length_filter_or (fun b => decide (f b = w)) (fun b => decide (f b ∈ ws))]
    · congr 1
      apply List.filter_congr
      intro b _
      simp
    · intro b ⟨e1, e2⟩
      simp only [decide_eq_true_eq] at e1 e2
      exact hw (e1 ▸ e2)

/-- The multiplicities of the realizable words add up to the number `4^L` of rows. -/
theorem sum_mult (g : Bool → Bool → Bool) (a : Int) (L : Nat) :
    ((lang g a L).map (mult g a L)).sum = 4 ^ L := by
  have e := sum_filter (fun l => colWord g a L (window a L l)) (allLists (2 * L)) (lang g a L)
    (lang_nodup g a L)
  show ((lang g a L).map fun w =>
    ((allLists (2 * L)).filter fun l => decide (colWord g a L (window a L l) = w)).length).sum = 4 ^ L
  rw [e, List.filter_eq_self.2 (fun l _ => by simpa using colWord_mem g a L _), length_allLists,
    Nat.pow_mul]

theorem mult_pos {g : Bool → Bool → Bool} {a : Int} {L : Nat} {w : List Letter}
    (hw : w ∈ lang g a L) : 0 < mult g a L w := by
  obtain ⟨x, rfl⟩ := mem_lang.1 hw
  apply List.length_pos_of_mem (a := cells x a L)
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨cells_mem x a L, colWord_local g a L _ _ (window_cells x a L)⟩

theorem mem_lang_of_mult_pos {g : Bool → Bool → Bool} {a : Int} {L : Nat} {w : List Letter}
    (h : 0 < mult g a L w) : w ∈ lang g a L := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos h
  rw [List.mem_filter, decide_eq_true_eq] at hl
  exact mem_lang.2 ⟨_, hl.2⟩

/-! ### Uniform rules -/

theorem length_le_sum {β : Type} (F : β → Nat) :
    ∀ ws : List β, (∀ w ∈ ws, 1 ≤ F w) → ws.length ≤ (ws.map F).sum
  | [], _ => by simp
  | w :: ws, h => by
    have := length_le_sum F ws (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have := h w List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem eq_one_of_sum {β : Type} (F : β → Nat) :
    ∀ ws : List β, (∀ w ∈ ws, 1 ≤ F w) → (ws.map F).sum = ws.length → ∀ w ∈ ws, F w = 1
  | [], _, _ => by simp
  | w :: ws, h, e => by
    have h' : ∀ v ∈ ws, 1 ≤ F v := fun v hv => h v (List.mem_cons_of_mem _ hv)
    have hs := length_le_sum F ws h'
    have hw := h w List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons] at e
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · omega
    · exact eq_one_of_sum F ws h' (by omega) v hv

theorem sum_le_length {β : Type} (F : β → Nat) :
    ∀ ws : List β, (∀ w ∈ ws, F w ≤ 1) → (ws.map F).sum ≤ ws.length
  | [], _ => by simp
  | w :: ws, h => by
    have := sum_le_length F ws (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have := h w List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem mult_full {g : Bool → Bool → Bool} {a : Int} {L : Nat} (hc : count g a L = 4 ^ L) :
    ∀ w ∈ lang g a L, mult g a L w = 1 :=
  eq_one_of_sum _ _ (fun _ hw => mult_pos hw) (by rw [sum_mult]; exact hc.symm)

/-- Rule 90 is uniform on the two-column words. -/
theorem mult_g90 (a : Int) (L : Nat) : ∀ w ∈ lang g90 a L, mult g90 a L w = 1 :=
  mult_full (count_g90 a L)

/-- Rule 150 is uniform on the two-column words. -/
theorem mult_g150 (a : Int) (L : Nat) : ∀ w ∈ lang g150 a L, mult g150 a L w = 1 :=
  mult_full (count_g150 a L)

/-- Rule 30 repeats a two-column word. -/
theorem g30_repeated_word (a : Int) {L : Nat} (hL : 2 ≤ L) :
    ∃ w ∈ lang g30 a L, 2 ≤ mult g30 a L w := by
  apply Classical.byContradiction
  intro hne
  have h : ∀ w ∈ lang g30 a L, mult g30 a L w ≤ 1 := by
    intro w hw
    apply Classical.byContradiction
    intro hlt
    exact hne ⟨w, hw, by omega⟩
  have := sum_le_length _ _ h
  rw [sum_mult] at this
  exact absurd (count_g30_lt_four_pow a hL) (by simp only [count]; omega)

/-! ### The all-white word -/

/-- The constant two-column word with letter `c`. -/
def constW (c : Letter) (L : Nat) : List Letter := (List.range L).map fun _ => c

theorem evolG_white {g : Bool → Bool → Bool} (hg : ∀ r, g false r = r) :
    ∀ t p, evolG g (fun _ => false) t p = false
  | 0, _ => rfl
  | t + 1, p => by simp only [evolG, evolG_white hg t, hg]; rfl

/-- A white block of two or more columns held for `n + 1` steps forces a white initial row on
the block widened by `n` cells on both sides. -/
theorem white_spread {g : Bool → Bool → Bool} (hg : ∀ r, g false r = r) (x : Int → Bool) :
    ∀ (n : Nat) (lo hi : Int), lo < hi →
      (∀ t, t ≤ n → ∀ p, lo ≤ p → p ≤ hi → evolG g x t p = false) →
      ∀ p, lo - n ≤ p → p ≤ hi + n → x p = false
  | 0, lo, hi, _, h, p, h1, h2 => h 0 (Nat.le_refl 0) p (by omega) (by omega)
  | n + 1, lo, hi, hlt, h, p, h1, h2 => by
    have wide : ∀ t, t ≤ n → ∀ q, lo - 1 ≤ q → q ≤ hi + 1 → evolG g x t q = false := by
      intro t ht q q1 q2
      by_cases inside : lo ≤ q ∧ q ≤ hi
      · exact h t (by omega) q inside.1 inside.2
      by_cases west : q = lo - 1
      · subst west
        have e := h (t + 1) (by omega) lo (Int.le_refl lo) (by omega)
        have z1 := h t (by omega) lo (Int.le_refl lo) (by omega)
        have z2 := h t (by omega) (lo + 1) (by omega) (by omega)
        simp only [evolG, z1, z2, hg] at e
        simpa using e
      · have east : q = hi + 1 := by omega
        subst east
        have e := h (t + 1) (by omega) hi (by omega) (Int.le_refl hi)
        have z1 := h t (by omega) (hi - 1) (by omega) (by omega)
        have z2 := h t (by omega) hi (by omega) (Int.le_refl hi)
        simp only [evolG, z1, z2, hg] at e
        simpa using e
    exact white_spread hg x n (lo - 1) (hi + 1) (by omega) wide p (by omega) (by omega)

theorem mult_white {g : Bool → Bool → Bool} (hg : ∀ r, g false r = r) (a : Int) {L : Nat}
    (hL : 1 ≤ L) : mult g a L (constW (false, false) L) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have only : ∀ l ∈ (allLists (2 * (n + 1))).filter
      (fun l => decide (colWord g a (n + 1) (window a (n + 1) l) = constW (false, false) (n + 1))),
      l = List.replicate (2 * (n + 1)) false := by
    intro l hl
    rw [List.mem_filter, decide_eq_true_eq] at hl
    have len := length_of_mem_allLists _ _ hl.1
    have hw := colWord_eq_iff.1 hl.2
    have z := white_spread hg (window a (n + 1) l) n a (a + 1) (by omega) (by
      intro t ht p p1 p2
      have := hw t (by omega)
      simp only [letterAt, Prod.mk.injEq] at this
      rcases (show p = a ∨ p = a + 1 by omega) with rfl | rfl
      · exact this.1
      · exact this.2)
    apply List.eq_replicate_iff.2 ⟨len, ?_⟩
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    have := z (a - ↑(n + 1) + 1 + i) (by omega) (by omega)
    rw [window_at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    simpa using this
  have mem : List.replicate (2 * (n + 1)) false ∈ (allLists (2 * (n + 1))).filter
      (fun l => decide (colWord g a (n + 1) (window a (n + 1) l) = constW (false, false) (n + 1))) := by
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨by simpa using mem_allLists (List.replicate (2 * (n + 1)) false), ?_⟩
    have e : window a (n + 1) (List.replicate (2 * (n + 1)) false) = fun _ => false := by
      funext p
      simp only [window, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [e, constW, colWord_eq_iff]
    intro t _
    simp [letterAt, evolG_white hg]
  have le : mult g a (n + 1) (constW (false, false) (n + 1)) ≤ 1 := by
    have nd : ((allLists (2 * (n + 1))).filter (fun l =>
        decide (colWord g a (n + 1) (window a (n + 1) l) = constW (false, false) (n + 1)))).Nodup :=
      List.Pairwise.filter _ (allLists_nodup _)
    have := nd.length_le_of_subset (l₂ := [List.replicate (2 * (n + 1)) false])
      (fun l hl => by simp [only l hl])
    simpa [mult] using this
  have := List.length_pos_of_mem mem
  simp only [mult] at le ⊢
  omega

/-! ### Rule 210: the all-black word -/

theorem black_spread (x : Int → Bool) (lo hi : Int)
    (h : ∀ p, lo ≤ p → p ≤ hi → x p = true) :
    ∀ (t : Nat) (p : Int), lo + t ≤ p → p ≤ hi → evolG g210 x t p = true
  | 0, p, h1, h2 => h p (by omega) h2
  | t + 1, p, h1, h2 => by
    simp only [evolG, black_spread x lo hi h t (p - 1) (by omega) (by omega),
      black_spread x lo hi h t p (by omega) h2, g210]
    rfl

/-- The black cells
`a-L+1, …, a+1` stay black on the columns `a`, `a+1` whatever the `L-1` cells east of them. -/
theorem mult_g210_black (a : Int) {L : Nat} (hL : 1 ≤ L) :
    2 ^ (L - 1) ≤ mult g210 a L (constW (true, true) L) := by
  let rows := (allLists (L - 1)).map fun r => List.replicate (L + 1) true ++ r
  have nd : rows.Nodup :=
    nodup_map_of_inj _ (allLists_nodup _) (fun _ _ _ _ e => List.append_cancel_left e)
  have sub : rows ⊆ (allLists (2 * L)).filter
      (fun l => decide (colWord g210 a L (window a L l) = constW (true, true) L)) := by
    intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
    have len := length_of_mem_allLists _ _ hr
    have hlen : (List.replicate (L + 1) true ++ r).length = 2 * L := by simp [len]; omega
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨hlen ▸ mem_allLists _, ?_⟩
    have blk : ∀ p, a - L + 1 ≤ p → p ≤ a + 1 →
        window a L (List.replicate (L + 1) true ++ r) p = true := by
      intro p h1 h2
      obtain ⟨i, rfl⟩ : ∃ i : Nat, p = a - L + 1 + i :=
        ⟨(p - (a - L + 1)).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
      have hi : i < L + 1 := by omega
      rw [window_at, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi])]
      simp [hi]
    rw [constW, colWord_eq_iff]
    intro t ht
    simp only [letterAt]
    rw [black_spread _ _ _ blk t a (by omega) (by omega),
      black_spread _ _ _ blk t (a + 1) (by omega) (by omega)]
  have := nd.length_le_of_subset sub
  simpa [rows, length_allLists, mult] using this

theorem black_mem (a : Int) {L : Nat} (hL : 1 ≤ L) : constW (true, true) L ∈ lang g210 a L :=
  mem_lang_of_mult_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (mult_g210_black a hL))

theorem white_mem (g : Bool → Bool → Bool) (hg : ∀ r, g false r = r) (a : Int) {L : Nat}
    (hL : 1 ≤ L) : constW (false, false) L ∈ lang g a L :=
  mem_lang_of_mult_pos (by rw [mult_white hg a hL]; exact Nat.one_pos)

/-- Rule 210 is not uniform on its support. For `L ≥ 2` the all-white word has one preimage
row and the all-black word at least `2^(L-1) ≥ 2`; the support has `(L+1) 2^L` words and the
multiplicities add up to `4^L`. -/
theorem g210_not_uniform (a : Int) {L : Nat} (hL : 2 ≤ L) :
    constW (false, false) L ∈ lang g210 a L ∧ mult g210 a L (constW (false, false) L) = 1 ∧
    constW (true, true) L ∈ lang g210 a L ∧ 2 ^ (L - 1) ≤ mult g210 a L (constW (true, true) L) ∧
    2 ≤ 2 ^ (L - 1) ∧ ((lang g210 a L).map (mult g210 a L)).sum = 4 ^ L ∧
    count g210 a L = (L + 1) * 2 ^ L := by
  have hg : ∀ r, g210 false r = r := fun r => by cases r <;> rfl
  refine ⟨white_mem g210 hg a (by omega), mult_white hg a (by omega), black_mem a (by omega),
    mult_g210_black a (by omega), ?_, sum_mult g210 a L, count_g210 a L⟩
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, Nat.pow_succ]
  have := Nat.two_pow_pos k
  omega

/-- The rule 210 support holds the fraction `(L+1) / 2^L` of all words: its relative size
`count · 4^L = (L+1) 2^L · 4^L` against the `4^L` rows splits as `count · 2^L = (L+1) · 4^L`. -/
theorem g210_support_ratio (a : Int) (L : Nat) :
    count g210 a L * 2 ^ L = (L + 1) * 4 ^ L := by
  rw [count_g210, show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow, Nat.mul_assoc]

/-! ### The separation as a weighted sum of open words -/

theorem sum_map_double {β : Type} (l : List β) (f : β → Nat) :
    (l.map fun b => 2 * f b).sum = 2 * (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Unrolling `count (n+1) = 2 count n + 2 openCount n`:
`count g a L = 2^L + Σ_{n<L} openCount g a n · 2^(L-n)`. -/
theorem count_eq_open_sum (g : Bool → Bool → Bool) (a : Int) :
    ∀ L, count g a L = 2 ^ L + ((List.range L).map fun n => openCount g a n * 2 ^ (L - n)).sum
  | 0 => by simp [count_zero]
  | L + 1 => by
    have e : ((List.range L).map fun n => openCount g a n * 2 ^ (L + 1 - n)) =
        (List.range L).map fun n => 2 * (openCount g a n * 2 ^ (L - n)) := by
      apply List.map_congr_left
      intro n hn
      have hn := List.mem_range.1 hn
      rw [show L + 1 - n = (L - n) + 1 by omega, Nat.pow_succ]
      ac_rfl
    rw [count_succ_open, count_eq_open_sum g a L, List.range_succ, List.map_append,
      List.sum_append, e, sum_map_double]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_sub_cancel_left,
      Nat.pow_succ]
    omega

/-- Exact form of the rule 30 / rule 210 separation. The two-column count of rule 30 exceeds
that of rule 210 at length `L` exactly when the open words of the shorter lengths, weighted by
`2^(L-n)`, outweigh `L · 2^L`; rule 210 has `2^n` open words at every length. -/
theorem separation_iff (a : Int) (L : Nat) :
    count g210 a L < count g30 a L ↔
      L * 2 ^ L < ((List.range L).map fun n => openCount g30 a n * 2 ^ (L - n)).sum := by
  rw [count_g210, count_eq_open_sum g30 a L, Nat.add_mul, Nat.one_mul]
  generalize L * 2 ^ L = A
  generalize 2 ^ L = P
  omega

theorem g210_open_sum (a : Int) (L : Nat) :
    ((List.range L).map fun n => openCount g210 a n * 2 ^ (L - n)).sum = L * 2 ^ L := by
  have h := count_eq_open_sum g210 a L
  rw [count_g210, Nat.add_mul, Nat.one_mul] at h
  omega

end Ruliology.CellularAutomata.Rule30TwoColumnSeparation
