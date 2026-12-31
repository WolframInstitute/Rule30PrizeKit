module

public import Ruliology.CellularAutomata.Rule30WhiteEnd
public import Ruliology.CellularAutomata.Rule30Certificates.FreeRightWords

/-!
# Centre words beside a fixed left half

Fix the cells at or left of the centre (`p ≤ 0`) of a configuration and leave the right half
free. The centre word of length `T` is the centre column at times `1, …, T`
(`centreWord x T`, a `List Bool`, under `Rule30Realization.evol`). "At most `N` words" means
that one list of length at most `N` contains every word that occurs; every duplicate-free list
of occurring words is then at most `N` long (`List.Nodup.length_le_of_subset`).

* `FreeRightBound k U`: beside every left half at most `U` centre words of length `k` occur.
* `prefix_bound`: for `0 < k`, `FreeRightBound k U` gives at most `U ^ ⌈T / k⌉` centre words of
  length `T` beside every left half, for every `T`. Two configurations with the same left half
  and the same centre word of length `T` have the same left half at time `T`
  (`agree_at_end`; the left half is driven by the centre column), so a word of length `T + k`
  is a word of length `T` followed by a `k`-step word beside one left half.
* `freeRightBound_eight : FreeRightBound 8 14`, by the kernel-checked
  `Data.centreClasses_length_le`, which runs the `2 ^ 17` windows of cells `-8, …, 8` at once,
  bit-sliced.
* `prefix_bound_eight`, `nodup_prefix_le`: at most `14 ^ ⌈T / 8⌉` centre words of length `T`
  beside every left half, for every `T`.
* `edge_class_of_left`: a bound `U` beside every left half gives `2 ^ m * U` for the rows whose
  leftmost black cell is at `-m`, with the centre at time `0` in the word.
* `edge_class_bound`, `nodup_edge_class_le`: over all configurations whose leftmost black cell
  is at `-m`, at most `2 ^ m * 14 ^ ⌈T / 8⌉` words `c(0), …, c(T)`. The hypothesis is
  `Rule30TraceEdge.HasLeftEdge x (-m)` written out, so that this module does not import it.
* `centreWord_eq_iff_orWord_eq`: beside a fixed left half, two configurations have the same
  centre word at times `1, …, T` if and only if they have the same eastern OR word
  `c(t) || x_t(1)` at times `0, …, T - 1`, since `c(t + 1) = x_t(-1) ^^ (c(t) || x_t(1))` and
  `x_t(-1)` is fixed by the left half and the earlier centre cells.

This fixes the left half and counts centre words. `Rule30OneColumnCapacity`,
`Rule30SevenCellChannel`, `Rule30MaskedForkRate` and `Rule30JointCapacity` count the other way:
they fix the centre word and count eastern observations. `centreWord_eq_iff_orWord_eq` relates the
two objects; it is a restatement of the update rule (compare `Rule30LeftRichness.leftWord_eq`) and
is not claimed as new. The bound allows at most `log₂ 14 / 8 ≈ 0.476` bits of centre column per
step beside every left half, and `14` is attained at two left halves (computed, not proved here).
Beside the left half of the single seed, rule 210 has at least `2 ^ ⌊T / 2⌋` centre words of
length `T`, and rules 90 and 150 have all `2 ^ T` beside every left half (computed; not proved in
this module). So the bound holds for rule 30 and fails for each control rule. It has no direct
bearing on Problems 1 to 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FreeRightWords

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30WhiteEnd (evol_add)
open Data

/-! ## Words -/

/-- The centre word of length `T`: the centre at times `1, …, T`. -/
def centreWord (x : Int → Bool) (T : Nat) : List Bool :=
  (List.range T).map fun i => evol x (i + 1) 0

/-- The centre column at times `0, …, T`. -/
def columnWord (x : Int → Bool) (T : Nat) : List Bool :=
  (List.range (T + 1)).map fun t => evol x t 0

/-- The eastern OR word: `c(t) || x_t(1)` at times `0, …, T - 1`. -/
def orWord (x : Int → Bool) (T : Nat) : List Bool :=
  (List.range T).map fun t => evol x t 0 || evol x t 1

theorem map_range_eq_iff {f g : Nat → Bool} {T : Nat} :
    (List.range T).map f = (List.range T).map g ↔ ∀ t, t < T → f t = g t := by
  constructor
  · intro h t ht
    have h' := congrArg (fun l => l[t]?) h
    simpa [ht] using h'
  · intro h
    exact List.map_congr_left fun t ht => h t (List.mem_range.1 ht)

theorem centreWord_add (x : Int → Bool) (a b : Nat) :
    centreWord x (a + b) = centreWord x a ++ centreWord (evol x a) b := by
  simp only [centreWord, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply, evol_add]
  rfl

theorem centreWord_take (x : Int → Bool) {T T' : Nat} (h : T ≤ T') :
    (centreWord x T').take T = centreWord x T := by
  rw [centreWord, centreWord, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem columnWord_eq (x : Int → Bool) (T : Nat) : columnWord x T = x 0 :: centreWord x T := by
  simp only [columnWord, centreWord, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-! ## The left half is driven by the centre column -/

/-- If `x` and `x'` agree on every cell `p < 0` at time `0` and on the centre at times
`0, …, T - 1`, they agree on every cell `p < 0` at every time `t ≤ T`. -/
theorem left_agree_of_centre {x x' : Int → Bool} {T : Nat}
    (h0 : ∀ p : Int, p < 0 → x p = x' p) (hc : ∀ t, t < T → evol x t 0 = evol x' t 0) :
    ∀ t, t ≤ T → ∀ p : Int, p < 0 → evol x t p = evol x' t p := by
  intro t
  induction t with
  | zero => intro _ p hp; exact h0 p hp
  | succ t ih =>
    intro ht p hp
    have a : evol x t (p - 1) = evol x' t (p - 1) := ih (by omega) (p - 1) (by omega)
    have b : evol x t p = evol x' t p := ih (by omega) p hp
    have c : evol x t (p + 1) = evol x' t (p + 1) := by
      by_cases h : p + 1 < 0
      · exact ih (by omega) (p + 1) h
      · rw [show p + 1 = 0 by omega]; exact hc t (by omega)
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) =
      rule (evol x' t (p - 1)) (evol x' t p) (evol x' t (p + 1))
    rw [a, b, c]

/-- Two configurations with the same cells `p ≤ 0` and the same centre word of length `T` have
the same cells `p ≤ 0` at time `T`. -/
theorem agree_at_end {x x' : Int → Bool} {T : Nat} (h0 : ∀ p : Int, p ≤ 0 → x p = x' p)
    (hw : centreWord x T = centreWord x' T) : ∀ p : Int, p ≤ 0 → evol x T p = evol x' T p := by
  have hc : ∀ t, t ≤ T → evol x t 0 = evol x' t 0 := by
    intro t ht
    cases t with
    | zero => exact h0 0 (by omega)
    | succ s => exact map_range_eq_iff.1 hw s (by omega)
  intro p hp
  by_cases h : p < 0
  · exact left_agree_of_centre (fun q hq => h0 q (by omega)) (fun t ht => hc t (by omega)) T
      (Nat.le_refl T) p h
  · rw [show p = 0 by omega]; exact hc T (Nat.le_refl T)

/-! ## The induction -/

/-- **The free-right bound.** Beside every left half (the cells `p ≤ 0` of `y`), one list of at
most `U` words contains the centre word of length `k` of every configuration with that left
half. -/
def FreeRightBound (k U : Nat) : Prop :=
  ∀ y : Int → Bool, ∃ W : List (List Bool), W.length ≤ U ∧
    ∀ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) → centreWord x k ∈ W

theorem length_flatMap_le {α β : Type} {U : Nat} (f : α → List β) :
    ∀ W : List α, (∀ a, a ∈ W → (f a).length ≤ U) → (W.flatMap f).length ≤ W.length * U
  | [], _ => by simp
  | a :: W, h => by
    have ha := h a (List.mem_cons_self ..)
    have hW := length_flatMap_le f W fun b hb => h b (List.mem_cons_of_mem a hb)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- `n` blocks of `k` steps: at most `U ^ n` words of length `n * k`. -/
theorem prefix_blocks {k U : Nat} (hU : FreeRightBound k U) :
    ∀ (n : Nat) (y : Int → Bool), ∃ W : List (List Bool), W.length ≤ U ^ n ∧
      ∀ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) → centreWord x (n * k) ∈ W
  | 0, y => ⟨[[]], by simp, fun x _ => by simp [centreWord]⟩
  | n + 1, y => by
    obtain ⟨W, hW, hWx⟩ := prefix_blocks hU n y
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice hU
    obtain ⟨r, hr⟩ : ∃ r : List Bool → Int → Bool, ∀ w,
        (∃ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) ∧ centreWord x (n * k) = w) →
        (∀ p : Int, p ≤ 0 → r w p = y p) ∧ centreWord (r w) (n * k) = w := by
      refine Classical.axiomOfChoice (r := fun w (r : Int → Bool) =>
        (∃ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) ∧ centreWord x (n * k) = w) →
        (∀ p : Int, p ≤ 0 → r p = y p) ∧ centreWord r (n * k) = w) fun w => ?_
      by_cases h : ∃ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) ∧ centreWord x (n * k) = w
      · obtain ⟨x, hx⟩ := h
        exact ⟨x, fun _ => hx⟩
      · exact ⟨y, fun h' => absurd h' h⟩
    refine ⟨W.flatMap fun w => (F (evol (r w) (n * k))).map (w ++ ·), ?_, ?_⟩
    · calc _ ≤ W.length * U :=
            length_flatMap_le _ W fun w _ => by rw [List.length_map]; exact (hF _).1
        _ ≤ U ^ n * U := Nat.mul_le_mul_right U hW
        _ = U ^ (n + 1) := (Nat.pow_succ ..).symm
    · intro x hx
      obtain ⟨hr0, hr1⟩ := hr _ ⟨x, hx, rfl⟩
      have hend := agree_at_end (fun p hp => (hx p hp).trans (hr0 p hp).symm) hr1.symm
      rw [Nat.succ_mul, centreWord_add]
      exact List.mem_flatMap.2 ⟨_, hWx x hx, List.mem_map_of_mem ((hF _).2 _ hend)⟩

/-- **The induction.** For `0 < k`, `FreeRightBound k U` gives, beside every left half and for
every `T`, at most `U ^ ⌈T / k⌉` centre words of length `T`. -/
theorem prefix_bound {k U : Nat} (hk : 0 < k) (hU : FreeRightBound k U) (y : Int → Bool)
    (T : Nat) : ∃ W : List (List Bool), W.length ≤ U ^ ((T + k - 1) / k) ∧
      ∀ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) → centreWord x T ∈ W := by
  have hT : T ≤ (T + k - 1) / k * k := by
    have hd := Nat.div_add_mod (T + k - 1) k
    have hm := Nat.mod_lt (T + k - 1) hk
    rw [Nat.mul_comm]
    generalize k * ((T + k - 1) / k) = m at hd ⊢
    omega
  obtain ⟨W, hW, hWx⟩ := prefix_blocks hU ((T + k - 1) / k) y
  refine ⟨W.map (List.take T), by rw [List.length_map]; exact hW, fun x hx => ?_⟩
  rw [← centreWord_take x hT]
  exact List.mem_map_of_mem (hWx x hx)

/-! ## The bit-sliced certificate -/

theorem testBit_varMask (i : Nat) :
    ∀ n z : Nat, (varMask i n).testBit z = (decide (z < 2 ^ n) && z.testBit i)
  | 0, z => by
    by_cases hz : z < 1
    · rw [show z = 0 by omega]; simp [varMask]
    · simp [varMask, hz]
  | n + 1, z => by
    have ih := testBit_varMask i n
    have hp : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ ..
    by_cases hz : z < 2 ^ n
    · have hzi : z < 2 ^ (n + 1) := by omega
      by_cases hn : n = i
      · subst hn
        simp [varMask, Nat.testBit_shiftLeft, hzi, Nat.testBit_lt_two_pow hz]
        omega
      · simp [varMask, hn, Nat.testBit_or, Nat.testBit_shiftLeft, ih, hz, hzi, Nat.not_le.mpr hz]
    · by_cases hz2 : z < 2 ^ (n + 1)
      · obtain ⟨z', rfl⟩ : ∃ z', z = 2 ^ n + z' := ⟨z - 2 ^ n, by omega⟩
        have hz' : z' < 2 ^ n := by omega
        by_cases hn : n = i
        · subst hn
          simp [varMask, Nat.testBit_shiftLeft, hz2, Nat.testBit_two_pow_sub_one, hz',
            Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz']
        · have e : 2 ^ n + z' - 2 ^ n = z' := by omega
          simp only [varMask, hn, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, ih, e, hz',
            hz, hz2, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or,
            ge_iff_le, Nat.le_add_right]
          by_cases hi : i < n
          · rw [Nat.testBit_two_pow_add_gt hi]
          · have h1 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
      · by_cases hn : n = i
        · subst hn
          simp [varMask, Nat.testBit_shiftLeft, hz2, Nat.testBit_two_pow_sub_one]
          omega
        · simp [varMask, hn, Nat.testBit_or, Nat.testBit_shiftLeft, ih, hz, hz2]
          omega

theorem testBit_sliceStep (g : Int → Bool) (z : Nat) :
    ∀ (l : List Nat) (lo : Int), (∀ j (h : j < l.length), l[j].testBit z = g (lo + j)) →
      (sliceStep l).length = l.length - 2 ∧ ∀ j (h : j < (sliceStep l).length),
        (sliceStep l)[j].testBit z = rule (g (lo + j)) (g (lo + j + 1)) (g (lo + j + 2))
  | a :: b :: c :: rest, lo, hl => by
    have hl' : ∀ j (h : j < (b :: c :: rest).length),
        (b :: c :: rest)[j].testBit z = g (lo + 1 + j) := by
      intro j h
      rw [show lo + 1 + (j : Int) = lo + ((j + 1 : Nat) : Int) by omega]
      exact hl (j + 1) (by simp at h ⊢; omega)
    obtain ⟨hlen, hrec⟩ := testBit_sliceStep g z (b :: c :: rest) (lo + 1) hl'
    refine ⟨by simp only [sliceStep, List.length_cons] at hlen ⊢; omega, ?_⟩
    intro j hj
    cases j with
    | zero =>
      have ha := hl 0 (by simp)
      have hb := hl 1 (by simp)
      have hc := hl 2 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha hb hc
      simp only [sliceStep, List.getElem_cons_zero, Nat.testBit_xor, Nat.testBit_or, ha, hb, hc,
        rule]
      rw [show lo + ((0 : Nat) : Int) = lo + (0 : Nat) from rfl,
        show lo + ((1 : Nat) : Int) = lo + ((0 : Nat) : Int) + 1 by omega,
        show lo + ((2 : Nat) : Int) = lo + ((0 : Nat) : Int) + 2 by omega]
    | succ j =>
      simp only [sliceStep, List.getElem_cons_succ]
      have h := hrec j (by simp only [sliceStep, List.length_cons] at hj ⊢; omega)
      rw [h, show lo + 1 + (j : Int) = lo + ((j + 1 : Nat) : Int) by omega]
  | [], _, _ => ⟨rfl, fun _ h => absurd h (by simp [sliceStep])⟩
  | [_], _, _ => ⟨rfl, fun _ h => absurd h (by simp [sliceStep])⟩
  | [_, _], _, _ => ⟨rfl, fun _ h => absurd h (by simp [sliceStep])⟩

theorem testBit_sliceRun (x : Int → Bool) (z : Nat) (l : List Nat) (lo : Int)
    (h0 : ∀ j (h : j < l.length), l[j].testBit z = x (lo + j)) :
    ∀ t, (sliceRun t l).length = l.length - 2 * t ∧ ∀ j (h : j < (sliceRun t l).length),
      (sliceRun t l)[j].testBit z = evol x t (lo + t + j)
  | 0 => ⟨by simp [sliceRun], fun j h => by
      show (l[j]'h).testBit z = x (lo + ((0 : Nat) : Int) + j)
      rw [h0 j h]
      congr 1
      omega⟩
  | t + 1 => by
    obtain ⟨hlen, hbits⟩ := testBit_sliceRun x z l lo h0 t
    obtain ⟨hlen', hbits'⟩ := testBit_sliceStep (evol x t) z (sliceRun t l) (lo + t) hbits
    have hs : sliceRun (t + 1) l = sliceStep (sliceRun t l) := rfl
    refine ⟨by rw [hs, hlen', hlen]; omega, fun j hj => ?_⟩
    have hj' : j < (sliceStep (sliceRun t l)).length := hs ▸ hj
    show ((sliceStep (sliceRun t l))[j]'hj').testBit z = _
    rw [hbits' j hj']
    show _ = rule (evol x t (lo + ((t + 1 : Nat) : Int) + j - 1))
      (evol x t (lo + ((t + 1 : Nat) : Int) + j)) (evol x t (lo + ((t + 1 : Nat) : Int) + j + 1))
    rw [show lo + ((t + 1 : Nat) : Int) + j - 1 = lo + t + j by omega,
      show lo + ((t + 1 : Nat) : Int) + j = lo + t + j + 1 by omega,
      show lo + t + j + 1 + 1 = lo + t + j + 2 by omega]

/-- Every pattern of `n` bits is the low bits of some natural below `2 ^ n`. -/
theorem exists_testBit :
    ∀ (n : Nat) (f : Nat → Bool), ∃ N, N < 2 ^ n ∧ ∀ i, i < n → N.testBit i = f i
  | 0, _ => ⟨0, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, f => by
    obtain ⟨M, hM, hMf⟩ := exists_testBit n (fun i => f (i + 1))
    have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
    refine ⟨(f 0).toNat + 2 * M, by rw [Nat.pow_succ]; omega, ?_⟩
    intro i hi
    cases i with
    | zero => cases f 0 <;> simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, ← hMf i (by omega)]
      congr 1
      cases f 0 <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

/-- The window cell held by bit `b` of an index: bits `0, …, 7` are the cells `1, …, 8`, bits
`8, …, 16` the cells `-8, …, 0`. -/
def cellOf (b : Nat) : Int := if b < 8 then (b : Int) + 1 else (b : Int) - 16

/-- The class of every window survives `refine` with its word. -/
theorem mem_refine (z : Nat) :
    ∀ (ms : List Nat) (P : List (List Bool × Nat)) (w : List Bool) (s : Nat), (w, s) ∈ P →
      s.testBit z = true → w ++ ms.map (fun m => m.testBit z) ∈ (refine ms P).map Prod.fst
  | [], P, w, s, hp, _ => by simpa [refine] using List.mem_map_of_mem (f := Prod.fst) hp
  | m :: ms, P, w, s, hp, hs => by
    have ne : ∀ n : Nat, n.testBit z = true → n ≠ 0 := by
      intro n hn h; rw [h, Nat.zero_testBit] at hn; cases hn
    cases hm : m.testBit z with
    | true =>
      have hb : (s &&& m).testBit z = true := by rw [Nat.testBit_and, hs, hm]; rfl
      have hmem : (w ++ [true], s &&& m) ∈ P.flatMap (split m) :=
        List.mem_flatMap.2 ⟨(w, s), hp, by simp [split, ne _ hb]⟩
      simpa [refine, hm] using mem_refine z ms _ _ _ hmem hb
    | false =>
      have hb : (s ^^^ (s &&& m)).testBit z = true := by
        rw [Nat.testBit_xor, Nat.testBit_and, hs, hm]; rfl
      have hmem : (w ++ [false], s ^^^ (s &&& m)) ∈ P.flatMap (split m) :=
        List.mem_flatMap.2 ⟨(w, s), hp, by simp [split, ne _ hb]⟩
      simpa [refine, hm] using mem_refine z ms _ _ _ hmem hb

/-- **The free-right bound for rule 30 at `k = 8`.** Beside every left half at most `14` centre
words of length `8` occur. -/
theorem freeRightBound_eight : FreeRightBound 8 14 := by
  intro y
  obtain ⟨L, hL, hLy⟩ := exists_testBit 9 fun i => y ((i : Int) - 8)
  refine ⟨(refine centreMasks [([], block L)]).map Prod.fst,
    by rw [List.length_map]; exact centreClasses_length_le L hL, fun x hx => ?_⟩
  obtain ⟨z, hz, hzx⟩ := exists_testBit 17 fun b => x (cellOf b)
  -- the window `z` lies in the block of `L`
  have hzL : z >>> 8 = L := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight]
    by_cases hi : i < 9
    · rw [hzx (8 + i) (by omega), hLy i hi, ← hx _ (by omega)]
      congr 1
      simp only [cellOf]
      split <;> omega
    · have h1 : 2 ^ 17 ≤ 2 ^ (8 + i) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have hblock : (block L).testBit z = true := by
    rw [Nat.shiftRight_eq_div_pow] at hzL
    have hd := Nat.div_add_mod z (2 ^ 8)
    have hm := Nat.mod_lt z (show 0 < 2 ^ 8 by decide)
    rw [hzL] at hd
    have hlo : 256 * L ≤ z := by omega
    have hhi : z - 256 * L < 256 := by omega
    rw [block, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp [hlo, hhi]
  -- the bit-sliced run reads the centre word of `x`
  have hrow : ∀ j (h : j < row0.length), row0[j].testBit z = x (-8 + j) := by
    intro j h
    simp only [row0, List.length_map, List.length_range] at h
    simp only [row0, List.getElem_map, List.getElem_range, testBit_varMask, hz, decide_true,
      Bool.true_and]
    rw [hzx _ (Nat.mod_lt _ (by omega))]
    congr 1
    simp only [cellOf]
    by_cases hj : j ≤ 8
    · rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega
    · rw [show (j + 8) % 17 = j - 9 by omega]; split <;> omega
  have hlen : row0.length = 17 := by simp [row0]
  have hword : centreMasks.map (fun m => m.testBit z) = centreWord x 8 := by
    simp only [centreMasks, centreWord, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi8 := List.mem_range.1 hi
    obtain ⟨hl, hb⟩ := testBit_sliceRun x z row0 (-8) hrow (i + 1)
    have hidx : 7 - i < (sliceRun (i + 1) row0).length := by rw [hl, hlen]; omega
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
      Option.getD_some]
    rw [hb _ hidx]
    congr 1
    omega
  have h := mem_refine z centreMasks [([], block L)] [] (block L) (List.mem_singleton_self _)
    hblock
  rwa [List.nil_append, hword] at h

/-- **The uniform prefix bound for rule 30.** Beside every left half (the cells `p ≤ 0` of `y`)
and for every `T`, one list of at most `14 ^ ⌈T / 8⌉` words contains every centre word of length
`T`. -/
theorem prefix_bound_eight (y : Int → Bool) (T : Nat) :
    ∃ W : List (List Bool), W.length ≤ 14 ^ ((T + 7) / 8) ∧
      ∀ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) → centreWord x T ∈ W :=
  prefix_bound (by decide) freeRightBound_eight y T

/-- The same as a count: every duplicate-free list of centre words of length `T` that occur
beside the left half of `y` has at most `14 ^ ⌈T / 8⌉` entries. -/
theorem nodup_prefix_le (y : Int → Bool) (T : Nat) (l : List (List Bool)) (hl : l.Nodup)
    (hocc : ∀ w, w ∈ l → ∃ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) ∧ centreWord x T = w) :
    l.length ≤ 14 ^ ((T + 7) / 8) := by
  obtain ⟨W, hW, hWx⟩ := prefix_bound_eight y T
  refine Nat.le_trans (List.Nodup.length_le_of_subset hl fun w hw => ?_) hW
  obtain ⟨x, hx, rfl⟩ := hocc w hw
  exact hWx x hx

/-! ## Edge classes -/

/-- The left half (cells `≤ 0`) whose leftmost black cell is `-m`, with the cells
`-m + 1, …, 0` read from the bits `0, …, m - 1` of `n`. -/
def edgeLeft (m n : Nat) (p : Int) : Bool :=
  if p < -(m : Int) then false else if p = -(m : Int) then true else n.testBit (p + m - 1).toNat

/-- **From one left half to an edge class.** If beside every left half one list of at most `U`
words contains every centre word of length `T`, then one list of at most `2 ^ m * U` words contains
every centre column `c(0), …, c(T)` of the configurations whose leftmost black cell is at `-m`. -/
theorem edge_class_of_left {T U : Nat} (hU : ∀ y : Int → Bool, ∃ W : List (List Bool), W.length ≤ U ∧
      ∀ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) → centreWord x T ∈ W) (m : Nat) :
    ∃ W : List (List Bool), W.length ≤ 2 ^ m * U ∧
      ∀ x : Int → Bool, (x (-(m : Int)) = true ∧ ∀ p : Int, p < -(m : Int) → x p = false) → columnWord x T ∈ W := by
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice hU
  refine ⟨(List.range (2 ^ m)).flatMap fun n => (F (edgeLeft m n)).map (edgeLeft m n 0 :: ·),
    ?_, ?_⟩
  · have h := length_flatMap_le (U := U)
      (fun n => (F (edgeLeft m n)).map (edgeLeft m n 0 :: ·)) (List.range (2 ^ m))
      fun n _ => by rw [List.length_map]; exact (hF _).1
    rwa [List.length_range] at h
  · rintro x ⟨hlo, hwhite⟩
    obtain ⟨n, hn, hnx⟩ := exists_testBit m fun i => x ((i : Int) + 1 - m)
    have hagree : ∀ p : Int, p ≤ 0 → x p = edgeLeft m n p := by
      intro p hp
      unfold edgeLeft
      by_cases h1 : p < -(m : Int)
      · simp only [h1, ↓reduceIte]; exact hwhite p h1
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p = -(m : Int)
        · simp only [h2, ↓reduceIte]; exact hlo
        · simp only [h2, ↓reduceIte]
          rw [hnx _ (by omega)]
          congr 1
          omega
    rw [columnWord_eq, hagree 0 (Int.le_refl 0)]
    exact List.mem_flatMap.2 ⟨n, List.mem_range.2 hn,
      List.mem_map_of_mem ((hF _).2 x hagree)⟩

/-- **The edge-class bound.** Over all configurations whose leftmost black cell is at `-m`, one
list of at most `2 ^ m * 14 ^ ⌈T / 8⌉` words contains every centre column `c(0), …, c(T)`. -/
theorem edge_class_bound (m T : Nat) :
    ∃ W : List (List Bool), W.length ≤ 2 ^ m * 14 ^ ((T + 7) / 8) ∧
      ∀ x : Int → Bool, (x (-(m : Int)) = true ∧ ∀ p : Int, p < -(m : Int) → x p = false) → columnWord x T ∈ W :=
  edge_class_of_left (fun y => prefix_bound_eight y T) m

/-- The same as a count: every duplicate-free list of centre columns `c(0), …, c(T)` of
configurations whose leftmost black cell is at `-m` has at most `2 ^ m * 14 ^ ⌈T / 8⌉`
entries. -/
theorem nodup_edge_class_le (m T : Nat) (l : List (List Bool)) (hl : l.Nodup)
    (hocc : ∀ w, w ∈ l → ∃ x : Int → Bool, (x (-(m : Int)) = true ∧ ∀ p : Int, p < -(m : Int) → x p = false) ∧ columnWord x T = w) :
    l.length ≤ 2 ^ m * 14 ^ ((T + 7) / 8) := by
  obtain ⟨W, hW, hWx⟩ := edge_class_bound m T
  refine Nat.le_trans (List.Nodup.length_le_of_subset hl fun w hw => ?_) hW
  obtain ⟨x, hx, rfl⟩ := hocc w hw
  exact hWx x hx

/-! ## Centre words and eastern OR words -/

/-- If the centres agree at times `0, …, t`, the centres at time `t + 1` agree exactly when the
OR words agree at time `t`. -/
theorem centre_succ_iff {x x' : Int → Bool} (h0 : ∀ p : Int, p ≤ 0 → x p = x' p) {t : Nat}
    (hc : ∀ s, s ≤ t → evol x s 0 = evol x' s 0) :
    evol x (t + 1) 0 = evol x' (t + 1) 0 ↔
      (evol x t 0 || evol x t 1) = (evol x' t 0 || evol x' t 1) := by
  have hl : evol x t (-1) = evol x' t (-1) :=
    left_agree_of_centre (fun q hq => h0 q (by omega)) (fun s hs => hc s (by omega)) t
      (Nat.le_refl t) (-1) (by omega)
  have e : ∀ y : Int → Bool, evol y (t + 1) 0 = xor (evol y t (-1)) (evol y t 0 || evol y t 1) :=
    fun _ => rfl
  rw [e x, e x', hl, Bool.xor_right_inj]

/-- **Centre words and OR words.** Beside a fixed left half, two configurations have the same
centre word at times `1, …, T` if and only if they have the same eastern OR word
`c(t) || x_t(1)` at times `0, …, T - 1`. -/
theorem centreWord_eq_iff_orWord_eq {x x' : Int → Bool} (h0 : ∀ p : Int, p ≤ 0 → x p = x' p)
    (T : Nat) : centreWord x T = centreWord x' T ↔ orWord x T = orWord x' T := by
  rw [centreWord, centreWord, orWord, orWord, map_range_eq_iff, map_range_eq_iff]
  constructor
  · intro h t ht
    refine (centre_succ_iff h0 fun s hs => ?_).1 (h t ht)
    cases s with
    | zero => exact h0 0 (by omega)
    | succ s => exact h s (by omega)
  · intro h
    have hall : ∀ t, t ≤ T → ∀ s, s ≤ t → evol x s 0 = evol x' s 0 := by
      intro t
      induction t with
      | zero => intro _ s hs; rw [show s = 0 by omega]; exact h0 0 (by omega)
      | succ t ih =>
        intro ht s hs
        by_cases hst : s ≤ t
        · exact ih (by omega) s hst
        · rw [show s = t + 1 by omega]
          exact (centre_succ_iff h0 (ih (by omega))).2 (h t (by omega))
    exact fun t ht => hall T (Nat.le_refl T) (t + 1) (by omega)

end Ruliology.CellularAutomata.Rule30FreeRightWords

end
