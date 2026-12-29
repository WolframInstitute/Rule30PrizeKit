module

public import Ruliology.CellularAutomata.Rule30Certificates.WideRuns
public import Ruliology.CellularAutomata.Rule30GrammarCategoriesCoupled
public import Ruliology.CellularAutomata.Rule30White17Runs
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30WordRotation

/-!
# Two more runs in the grammar of all black lengths

**Partial result on Problem 1.** `Rule30GrammarCategoriesCoupled.minimumWhite` gives, for every
black length, a number of white ticks from which runs `1^r 0^q` can be mixed freely. This module
adds the runs `1^3 0^16` and `1^5 0^14` to that grammar (`Allowed`). In every column of every row
with a leftmost black cell, no nonempty list of allowed runs repeats forever (`no_mixture`), and a
proposed repetition fails by an explicit tick (`deadline`, `center_deadline`). The runs may be
chosen independently, in any order and number. The run `1^3 0^17` stays outside the grammar, although
`Rule30White17Runs` excludes it alone and in mixtures whose white runs all have at least 17 ticks.

Alone, `1^3 0^16` lowers the bound of the tail `111` in `Rule30PaddedWords` from 17 to 16
(`not_eventually_zeros_111_sixteen`).

**Method.** Any fifteen allowed runs take every strip of 21 cells into one closed set
(`Rule30Certificates.WideRuns`). From that set, the runs prescribe the column's eastern neighbor at
every white tick. Two equal windows of the masked column then contradict
`Rule30FiniteMaskedJen.window_jen_col`. The capture by blocks and the finite window follow
`Rule30GrammarCategoriesCoupled`, which uses 17 cells and six runs. Its finite bound does not assume
that the period consists of whole runs, so it is not superseded.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WideRuns
open Rule30Realization Rule30FiniteMaskedJen Rule30RunEnvelopes
open Rule30StripCertificates (fullSet applyWord iterW)
open Rule30FiniteStrips (Enc EventuallyWord encRow enc_encRow enc_applyWord enc_iterW)
open Rule30White17Runs (blocks driver)
open Rule30White17Data (delay)
open Rule30GrammarCategoriesCoupled (minimumWhite)
open Rule30Certificates.WideRuns

/-- The run `1^r 0^q` is in the grammar of `Rule30GrammarCategoriesCoupled`, or is one of the two
new runs. -/
def Allowed (a : Nat × Nat) : Prop :=
  (1 ≤ a.1 ∧ minimumWhite a.1 ≤ a.2) ∨ a = (3, 16) ∨ a = (5, 14)

theorem Allowed.pos {a : Nat × Nat} (h : Allowed a) : 1 ≤ a.1 := by
  rcases h with h | rfl | rfl
  · exact h.1
  · decide
  · decide

theorem Allowed.covered {r q : Nat} (h : Allowed (r, q)) : Covered r q := by
  rcases h with ⟨hr, hq⟩ | h | h
  · change 1 ≤ r at hr
    change minimumWhite r ≤ q at hq
    by_cases big : 9 ≤ r
    · rw [show r = (r - 9) + 9 by omega] at hq
      exact Or.inr (Or.inr ⟨big, hq⟩)
    have small : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [minimumWhite] at hq <;> simp [Covered, minima] <;> omega
  · simp only [Prod.mk.injEq] at h
    exact Or.inl h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Covered, minima]

/-! ## Capture -/

/-- A sequence of capture steps. -/
inductive Chain : Nat → Nat → Nat → Prop where
  | done (S : Nat) : Chain S S 0
  | next {A W B C n : Nat} (c : Step A W B) (rest : Chain B C n) : Chain A C (n + 1)

theorem chain14 : Chain (fullSet 21) M14 14 :=
  .next step1 <| .next step2 <| .next step3 <| .next step4 <| .next step5 <| .next step6 <|
  .next step7 <| .next step8 <| .next step9 <| .next step10 <| .next step11 <| .next step12 <|
  .next step13 <| .next step14 <| .done M14

theorem Chain.snoc {A B W C n : Nat} (h : Chain A B n) (c : Step B W C) : Chain A C (n + 1) := by
  induction h with
  | done => exact .next c (.done _)
  | next d _ ih => exact .next d (ih c)

theorem chain15 : Chain (fullSet 21) M15 15 := chain14.snoc step15

theorem Chain.sub {A B n : Nat} (h : Chain A B n) : Sub B A := by
  induction h with
  | done => exact sub_refl _
  | next c _ ih => exact sub_trans ih (nested c)

theorem stable {a : Nat × Nat} (h : Allowed a) : Sub (applyWord 21 (driver a) M15) M15 :=
  sub_trans (word_mono _ (nested step15) _) (step_run step15 chain14.sub h.covered)

theorem Chain.follow {A n : Nat} (path : Chain A M15 n) (full : Sub A (fullSet 21))
    {as : List (Nat × Nat)} (len : n ≤ as.length) (ok : ∀ a ∈ as, Allowed a) :
    Sub (applyWord 21 (blocks as) A) M15 := by
  induction as generalizing A n with
  | nil =>
    have e : n = 0 := by simpa using len
    subst n
    cases path
    exact sub_refl _
  | cons a as ih =>
    have ha := ok _ List.mem_cons_self
    have tail : ∀ b ∈ as, Allowed b := fun b hb => ok _ (List.mem_cons_of_mem _ hb)
    change Sub (applyWord 21 (driver a ++ blocks as) A) M15
    rw [apply_append]
    cases path with
    | done => exact sub_trans (word_mono _ (stable ha) _) (ih (.done _) full (Nat.zero_le _) tail)
    | next c rest =>
      exact sub_trans (word_mono _ (step_run c full ha.covered) _)
        (ih rest (sub_trans (nested c) full) (by simpa using len) tail)

/-- `k` copies of a list of runs. -/
def copies (as : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => as ++ copies as k

theorem copies_length (as : List (Nat × Nat)) (k : Nat) :
    (copies as k).length = k * as.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_copies {as : List (Nat × Nat)} {a : Nat × Nat} :
    ∀ {k : Nat}, a ∈ copies as k → a ∈ as
  | 0, h => by simp [copies] at h
  | _ + 1, h => (List.mem_append.mp h).elim id mem_copies

theorem apply_copies (as : List (Nat × Nat)) (k S : Nat) :
    applyWord 21 (blocks (copies as k)) S = iterW 21 (blocks as) k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    have split : blocks (copies as (k + 1)) = blocks as ++ blocks (copies as k) := by
      simp [copies, blocks]
    rw [split, apply_append, ih]
    rfl

/-- **Capture.** Copies of a list with fifteen runs in all take every strip into `M15`. -/
theorem captured {as : List (Nat × Nat)} (ok : ∀ a ∈ as, Allowed a) {k : Nat}
    (enough : 15 ≤ k * as.length) : Sub (iterW 21 (blocks as) k (fullSet 21)) M15 := by
  rw [← apply_copies]
  exact chain15.follow (sub_refl _) (by rwa [copies_length]) (fun a h => ok a (mem_copies h))

/-! ## The response -/

/-- One run fixes the masked column as it is read, tick by tick. -/
theorem run_response {x : Int → Bool} {i : Int} {t z r q s : Nat} (he : Enc x 21 t i z)
    (hz : M15.testBit z = true) (hr : 1 ≤ r) (hs : s < (word r q).length)
    (read : ∀ j, j ≤ s → evol x (t + j) i = (word r q).getD j false) :
    orCol x i (t + s) = (decide (s < r) || decide (delay r ≤ s - r)) := by
  have now := read s (Nat.le_refl _)
  rw [word_getD] at now
  unfold orCol
  rw [now]
  by_cases black : s < r
  · simp [black]
  have len : (word r q).length = r + q := by simp [word]
  have take : (word r q).take s = List.replicate r true ++ List.replicate (s - r) false := by
    simp [word, List.take_append, List.take_replicate, Nat.min_eq_right (by omega : r ≤ s),
      Nat.min_eq_left (by omega : s - r ≤ q)]
  obtain ⟨y, ey, hy⟩ := enc_applyWord ((word r q).take s) t z M15 he hz (fun j hj => by
    rw [List.length_take] at hj
    rw [read j (by omega)]
    simp [List.getD_eq_getElem?_getD, show j < s by omega])
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hs)] at ey
  rw [take, apply_append] at hy
  have east := final_profile chain15.sub hr (s - r) y ey.1 hy
  rw [ey.2 0 (by decide)] at east
  simpa [black] using east

/-- A list of runs fixes the masked column as it is read, from every strip of `M15`. -/
theorem blocks_response (x : Int → Bool) (i : Int) {as : List (Nat × Nat)}
    (ok : ∀ a ∈ as, Allowed a) :
    ∃ g : Nat → Bool, ∀ t z s, Enc x 21 t i z → M15.testBit z = true → s < (blocks as).length →
      (∀ j, j ≤ s → evol x (t + j) i = (blocks as).getD j false) → orCol x i (t + s) = g s := by
  induction as with
  | nil => exact ⟨fun _ => false, fun _ _ _ _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  | cons a as ih =>
    have ha := ok a List.mem_cons_self
    obtain ⟨g, hg⟩ := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    have cut : blocks (a :: as) = driver a ++ blocks as := rfl
    refine ⟨fun s => if s < (driver a).length then
      (decide (s < a.1) || decide (delay a.1 ≤ s - a.1)) else g (s - (driver a).length), ?_⟩
    intro t z s he hz hs read
    rw [cut] at hs read
    have first (j : Nat) (hj : j < (driver a).length) (le : j ≤ s) :
        evol x (t + j) i = (driver a).getD j false := by
      rw [read j le]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    by_cases inside : s < (driver a).length
    · simp only [inside, ite_true]
      exact run_response he hz ha.pos inside (fun j hj => first j (by omega) hj)
    · simp only [inside, ite_false]
      obtain ⟨y, ey, hy⟩ := enc_applyWord (driver a) t z M15 he hz
        (fun j hj => first j hj (by omega))
      have next := hg _ y (s - (driver a).length) ey (stable ha _ hy)
        (by rw [List.length_append] at hs; omega) (fun j hj => by
          rw [show t + (driver a).length + j = t + ((driver a).length + j) by omega,
            read _ (by omega)]
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])
      rwa [show t + (driver a).length + (s - (driver a).length) = t + s by omega] at next

/-! ## The deadline -/

/-- The number of copies of a list of `m` runs that contain fifteen runs, `⌈15 / m⌉`. -/
def rounds (m : Nat) : Nat := (14 + m) / m

theorem rounds_enough {m : Nat} (hm : 0 < m) : 15 ≤ rounds m * m := by
  have d := Nat.div_add_mod (14 + m) m
  have l := Nat.mod_lt (14 + m) hm
  rw [Nat.mul_comm] at d
  unfold rounds
  omega

theorem blocks_pos {as : List (Nat × Nat)} (ne : as ≠ []) (ok : ∀ a ∈ as, Allowed a) :
    0 < (blocks as).length := by
  cases as with
  | nil => contradiction
  | cons a as =>
    have h := (ok a List.mem_cons_self).pos
    change 0 < (driver a ++ blocks as).length
    simp only [List.length_append, word, List.length_replicate]
    omega

/-- **A finite deadline.** Let `P` be the total length of a nonempty list of allowed runs. In every
column `i` of every row with leftmost black cell `lo`, a repetition of the list that starts at tick
`T` fails by tick `2 (T + (rounds + 1) P) + |i - lo|`. -/
theorem deadline {x : Int → Bool} {lo : Int} (hl : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (i : Int) (as : List (Nat × Nat)) (ne : as ≠ [])
    (ok : ∀ a ∈ as, Allowed a) (T : Nat) :
    ∃ t, T ≤ t ∧
      t ≤ 2 * (T + (rounds as.length + 1) * (blocks as).length) + (i - lo).natAbs ∧
      evol x t i ≠ (blocks as).getD ((t - T) % (blocks as).length) false := by
  obtain ⟨g, response⟩ := blocks_response x i ok
  have pos := blocks_pos ne ok
  have enough := rounds_enough (List.length_pos_iff.mpr ne)
  generalize rounds as.length = k at enough ⊢
  generalize hP : (blocks as).length = P at pos response ⊢
  rw [Nat.succ_mul k P]
  apply Classical.byContradiction
  intro bad
  have h (t : Nat) (ge : T ≤ t) (le : t ≤ 2 * (T + (k * P + P)) + (i - lo).natAbs) :
      evol x t i = (blocks as).getD ((t - T) % P) false :=
    Classical.byContradiction fun e => bad ⟨t, ge, le, e⟩
  have observe (t : Nat) (ge : T + k * P ≤ t)
      (le : t ≤ 2 * (T + (k * P + P)) + (i - lo).natAbs) : orCol x i t = g ((t - T) % P) := by
    have split := Nat.div_add_mod (t - T) P
    rw [Nat.mul_comm] at split
    have small := Nat.mod_lt (t - T) pos
    have many : k ≤ (t - T) / P := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    generalize (t - T) / P = n at split many
    generalize (t - T) % P = s at split small ⊢
    have read (m j : Nat) (hj : j < P) (before : T + m * P + j ≤ t) :
        evol x (T + m * P + j) i = (blocks as).getD j false := by
      rw [h _ (by omega) (by omega), show T + m * P + j - T = j + m * P by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have start : (fullSet 21).testBit (encRow x T i 21) = true := by
      rw [Rule30FastImage.testBit_fullSet]
      exact decide_eq_true (enc_encRow 21 T i).1
    obtain ⟨z, ez, inside⟩ := enc_iterW (blocks as) n T _ _ (enc_encRow 21 T i) start
      (fun m j hm hj => by
        rw [hP] at hj ⊢
        have := Nat.mul_le_mul_right P hm
        rw [Nat.succ_mul] at this
        exact read m j hj (by omega))
    rw [hP] at ez
    have := response (T + n * P) z s ez
      (captured ok (Nat.le_trans enough (Nat.mul_le_mul_right _ many)) _ inside) small
      (fun j hj => read n j (by omega) (by omega))
    rwa [show T + n * P + s = t by omega] at this
  -- Compare the windows that start at `b - P` and at `b`.
  obtain ⟨b, hb⟩ : ∃ b, b = max (T + k * P + P) (lo - i).toNat := ⟨_, rfl⟩
  apply window_jen_col hl hz (i := i) (t₁ := b - P) (t₂ := b) (i - lo + b).toNat
    (by omega) (by omega)
  · intro s hs
    rw [h _ (by omega) (by omega), h _ (by omega) (by omega),
      show b + s - T = b - P + s - T + P by omega, Nat.add_mod_right]
  · intro s hs
    rw [observe _ (by omega) (by omega), observe _ (by omega) (by omega),
      show b + s - T = b - P + s - T + P by omega, Nat.add_mod_right]

/-- The deadline in the single-seed center column. -/
theorem center_deadline (as : List (Nat × Nat)) (ne : as ≠ []) (ok : ∀ a ∈ as, Allowed a)
    (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * (T + (rounds as.length + 1) * (blocks as).length) ∧
      Rule30Jen.cell t 0 ≠ (blocks as).getD ((t - T) % (blocks as).length) false := by
  have hz : ∀ p : Int, p < 0 → seed p = false := fun p h => by simp [seed, show p ≠ 0 by omega]
  simpa only [evol_seed, Int.sub_self, Int.natAbs_zero, Nat.add_zero] using
    deadline (x := seed) (lo := 0) (by decide) hz 0 as ne ok T

/-- **Mixtures.** No nonempty list of allowed runs repeats forever, in any column of any row with a
leftmost black cell. -/
theorem no_mixture {x : Int → Bool} {lo : Int} (hl : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (i : Int) (as : List (Nat × Nat)) (ne : as ≠ [])
    (ok : ∀ a ∈ as, Allowed a) : ¬ EventuallyWord x i (blocks as) := by
  rintro ⟨T, h⟩
  obtain ⟨t, ge, _, bad⟩ := deadline hl hz i as ne ok T
  exact bad (h t ge)

/-- The word `0^16 111`, in every column of every row with a leftmost black cell. -/
theorem not_eventually_zeros_111_sixteen {x : Int → Bool} {lo : Int} (hl : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (i : Int) :
    ¬ EventuallyWord x i (List.replicate 16 false ++ List.replicate 3 true) := by
  intro h
  have rotated := Rule30WordRotation.eventuallyWord_swap (by simp) h
  exact no_mixture hl hz i [(3, 16)] (by simp) (by simp [Allowed])
    (by simpa [blocks, word] using rotated)

end Ruliology.CellularAutomata.Rule30WideRuns
