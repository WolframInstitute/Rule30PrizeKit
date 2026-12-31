module

public import Ruliology.CellularAutomata.Rule30Certificates.FixedLeftWords
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30FreeRightWords
public import Ruliology.CellularAutomata.Rule30HorizontalWords

/-!
# How much the center can vary beside a fixed left side

Fix the cells left of the center and leave the center and the right half free. At most
`7 (5/4)^n` words of length `n` can then be read down the center, for every `n`
(`center_words_le`). That is about `0.32193` bits per tick for large `n`. If instead column `-1` is
fixed during the `n` ticks, at most `9 (39/32)^n` words are possible, and if column `-1` is fixed
during `n + 1` ticks and column `-2` during `n` ticks, at most `7 (19/16)^n`.

Over all rows whose leftmost black cell is at `-m`, at most `2^m · 7 (5/4)^T` words `c(0), …, c(T)`
are read down the center (`edge_class_bound`).

**Proof.** Keep a set that covers the possible patches of six cells, the center and its five right
neighbors, with any color entering from the right at every tick. Split the set by the color of
the center and take the next set for each color. A thousand sets suffice. The two colors see
the same current cells on the left, so the choices on the left have to serve both at once: the next few
left cells are kept with the set, and one further cell is chosen before the split. An integer
weight for each set and each choice of the left cells grows by at most the stated factor per
tick, summed over both colors.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FixedLeftWords
open Rule30Jen Rule30Realization Rule30StripCertificates Rule30RunEnvelopes Rule30FastImage
open Rule30Certificates.HorizontalDiversity (segment)
open Rule30Certificates.FixedLeftWords
open Rule30StripTrees (force_eq)
open Rule30FiniteStrips (Enc enc_step enc_encRow encRow)

/-! ## The sets of patches -/

theorem withHead_mem {c : Bool} {r : Nat} (hr : r < 2 ^ 6) (h : r.testBit 0 = c) :
    (withHead c).testBit r = true := by
  cases c
  · rw [withHead, ite_eq_right (by decide), Nat.testBit_xor, testBit_fullSet, testBit_bm]; simp [hr, h]
  · rw [withHead, ite_eq_left rfl, testBit_bm]; simp [hr, h]

/-- One tick keeps the actual patch in the set reached by the move. -/
theorem move_mem {i r : Nat} {l : Bool} (hi : i < 1000) (hr : r < 2 ^ 6)
    (h : (setAt i).testBit r = true) (z : Bool) :
    (setAt (move i l (r.testBit 0))).testBit (stripStep 6 l z r) = true := by
  have hc := allBelow_spec moves_checked i hi
  have hm : movesOk i l (r.testBit 0) = true := by
    simp only [movesOkAt, Bool.and_eq_true] at hc
    cases l <;> cases r.testBit 0
    · exact hc.1.1.1
    · exact hc.1.1.2
    · exact hc.1.2
    · exact hc.2
  have hs : (setAt i &&& withHead (r.testBit 0)).testBit r = true := by
    rw [Nat.testBit_and, h, withHead_mem hr rfl]; rfl
  have he : fimage 6 l (setAt i &&& withHead (r.testBit 0)) &&& setAt (move i l (r.testBit 0)) =
      fimage 6 l (setAt i &&& withHead (r.testBit 0)) := by simpa [movesOk, force_eq, fcovers] using hm
  have hb := congrArg (fun n : Nat => n.testBit (stripStep 6 l z r)) he
  have hf := fimage_mem (a := l) hr hs z
  rw [Nat.testBit_and, hf, Bool.true_and] at hb
  exact hb

theorem lt_of_mem {i r : Nat} (hi : i < 1024) (h : (setAt i).testBit r = true) : i < 1000 := by
  apply Decidable.byContradiction
  intro hn
  have := sets_empty (i - 1000) (by omega)
  rw [show 1000 + (i - 1000) = i by omega] at this
  simp [this] at h

theorem move_lt (i : Nat) (l c : Bool) : move i l c < 1024 := Nat.mod_lt _ (by decide)

theorem setAt_zero {r : Nat} (hr : r < 2 ^ 6) : (setAt 0).testBit r = true := by
  rw [set_zero, testBit_fullSet]; simp [hr]

/-! ## Counting words -/

/-- The center at the times `t, …, t + n - 1`. -/
abbrev word (x : Int → Bool) (t n : Nat) : List Bool := segment (fun k => evol x k 0) t n

/-- What is known about the left side. `Fit n e x t` says that the history of `x` agrees
with the knowledge `e` during the `n` ticks from time `t` on. -/
structure Left (E : Type) where
  Fit : Nat → E → (Int → Bool) → Nat → Prop
  /-- The color of column `-1` now. -/
  head : E → Bool
  /-- The bits stored with the set. -/
  view : E → Nat
  /-- The knowledge one tick later, if the center is `c` now. -/
  next : E → Bool → E
  /-- Can the center be `c` now? -/
  can : E → Bool → Bool
  fit_head : ∀ {n e x t}, Fit (n + 1) e x t → evol x t (-1) = head e
  fit_can : ∀ {n e x t}, Fit (n + 1) e x t → can e (evol x t 0) = true
  fit_next : ∀ {n e x t}, Fit (n + 1) e x t → Fit n (next e (evol x t 0)) x (t + 1)

/-- Weights `h` for the sets and the stored bits that grow by at most `p / q` per tick. -/
structure Weights {E : Type} (L : Left E) (h : Nat → Nat → Nat) (D p q : Nat) : Prop where
  base : ∀ i e, i < 1000 → D ≤ h i (L.view e)
  step : ∀ i e, i < 1000 →
    q * ((if L.can e false then h (move i (L.head e) false) (L.view (L.next e false)) else 0) +
      (if L.can e true then h (move i (L.head e) true) (L.view (L.next e true)) else 0)) ≤
    p * h i (L.view e)

/-- One list of words serves every history that agrees with the knowledge `e`. -/
theorem cover {E : Type} {L : Left E} {h : Nat → Nat → Nat} {D p q : Nat} (H : Weights L h D p q) :
    ∀ (n i : Nat) (e : E), i < 1000 → ∃ W : List (List Bool),
      D * q ^ n * W.length ≤ p ^ n * h i (L.view e) ∧
      ∀ x t r, L.Fit n e x t → Enc x 6 t (-1) r → (setAt i).testBit r = true → word x t n ∈ W
  | 0, i, e, hi => ⟨[[]], by simpa using H.base i e hi, fun _ _ _ _ _ _ => by simp [segment]⟩
  | n + 1, i, e, hi => by
    have key : ∀ c : Bool, ∃ W : List (List Bool),
        D * q ^ n * W.length ≤
          p ^ n * (if L.can e c then h (move i (L.head e) c) (L.view (L.next e c)) else 0) ∧
        ∀ x t r, L.Fit (n + 1) e x t → Enc x 6 t (-1) r → (setAt i).testBit r = true →
          evol x t 0 = c → word x (t + 1) n ∈ W := by
      intro c
      by_cases hc : L.can e c = true
      · by_cases hj : move i (L.head e) c < 1000
        · obtain ⟨W, hW, hm⟩ := cover H n (move i (L.head e) c) (L.next e c) hj
          refine ⟨W, by simpa [hc] using hW, fun x t r hf he hr h0 => ?_⟩
          have hb : r.testBit 0 = c := by rw [he.2 0 (by decide), ← h0]; rfl
          have h1 := enc_step he
          rw [L.fit_head hf] at h1
          have h2 := move_mem (l := L.head e) hi he.1 hr (evol x t (-1 + 1 + (6 : Nat)))
          rw [hb] at h2
          exact hm x (t + 1) _ (h0 ▸ L.fit_next hf) h1 h2
        · refine ⟨[], by simp, fun x t r hf he hr h0 => ?_⟩
          have hb : r.testBit 0 = c := by rw [he.2 0 (by decide), ← h0]; rfl
          have h2 := move_mem (l := L.head e) hi he.1 hr false
          rw [hb] at h2
          exact absurd (lt_of_mem (move_lt _ _ _) h2) hj
      · exact ⟨[], by simp, fun x t r hf _ _ h0 => absurd (h0 ▸ L.fit_can hf) hc⟩
    obtain ⟨A, hA, mA⟩ := key false
    obtain ⟨B, hB, mB⟩ := key true
    refine ⟨A.map (false :: ·) ++ B.map (true :: ·), ?_, fun x t r hf he hr => ?_⟩
    · have hs := Nat.mul_le_mul_left (p ^ n) (H.step i e hi)
      have hab := Nat.mul_le_mul_left q (Nat.add_le_add hA hB)
      rw [List.length_append, List.length_map, List.length_map]
      calc D * q ^ (n + 1) * (A.length + B.length)
          = q * (D * q ^ n * A.length + D * q ^ n * B.length) := by
            rw [Nat.pow_succ]; simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ _ := hab
        _ = _ := by rw [← Nat.mul_add, Nat.mul_left_comm]
        _ ≤ _ := hs
        _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]
    · rw [word, segment, List.mem_append, List.mem_map, List.mem_map]
      cases h0 : evol x t 0
      · exact Or.inl ⟨_, mA x t r hf he hr h0, rfl⟩
      · exact Or.inr ⟨_, mB x t r hf he hr h0, rfl⟩

/-- The list from the set of all patches: it serves every history that agrees with `e`. -/
theorem exists_list {E : Type} {L : Left E} {h : Nat → Nat → Nat} {D p q : Nat} (H : Weights L h D p q)
    (e : E) (t n : Nat) : ∃ W : List (List Bool), D * q ^ n * W.length ≤ p ^ n * h 0 (L.view e) ∧
      ∀ x, L.Fit n e x t → word x t n ∈ W := by
  obtain ⟨W, hW, hm⟩ := cover H n 0 e (by decide)
  refine ⟨W, hW, fun x hx => ?_⟩
  have he := Rule30FiniteStrips.enc_encRow (x := x) 6 t (-1)
  exact hm x t _ hx he (setAt_zero he.1)

/-- The count, for a list without repetitions. -/
theorem count {E : Type} {L : Left E} {h : Nat → Nat → Nat} {D p q : Nat} (H : Weights L h D p q)
    (e : E) (t n : Nat) (l : List (List Bool)) (hl : l.Nodup)
    (hocc : ∀ w ∈ l, ∃ x, L.Fit n e x t ∧ word x t n = w) :
    D * q ^ n * l.length ≤ p ^ n * h 0 (L.view e) := by
  obtain ⟨W, hW, hm⟩ := exists_list H e t n
  refine Nat.le_trans (Nat.mul_le_mul_left _ (hl.length_le_of_subset fun w hw => ?_)) hW
  obtain ⟨x, hx, rfl⟩ := hocc w hw
  exact hm x hx

/-! ## The three kinds of knowledge -/

/-- The row left of the center is known. -/
def rowLeft : Left (Int → Bool) where
  Fit _ e x t := ∀ p : Int, p < 0 → evol x t p = e p
  head e := e (-1)
  view e := bits4 (e (-1)) (e (-2)) (e (-3)) (e (-4))
  next e c p := rule (e (p - 1)) (e p) (if p = -1 then c else e (p + 1))
  can _ _ := true
  fit_head h := h _ (by decide)
  fit_can _ := rfl
  fit_next {n e x t} h p hp := by
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = _
    rw [h (p - 1) (by omega), h p hp]
    by_cases h1 : p = -1
    · subst h1; rfl
    · rw [h (p + 1) (by omega)]
      show _ = rule (e (p - 1)) (e p) (if p = -1 then evol x t 0 else e (p + 1))
      rw [ite_eq_right h1]

/-- The next colors of column `-1` are known. -/
def columnLeft : Left (Nat → Bool) where
  Fit n e x t := ∀ s, s < n → evol x (t + s) (-1) = e s
  head e := e 0
  view e := bits5 (e 0) (e 1) (e 2) (e 3) (e 4)
  next e _ s := e (s + 1)
  can _ _ := true
  fit_head h := h 0 (Nat.succ_pos _)
  fit_can _ := rfl
  fit_next {n e x t} h s hs := by
    show _ = e (s + 1)
    rw [← h (s + 1) (by omega), show t + 1 + s = t + (s + 1) by omega]

/-- The next colors of the columns `-1` and `-2` are known. -/
def pairLeft : Left ((Nat → Bool) × (Nat → Bool)) where
  Fit n e x t := (∀ s, s ≤ n → evol x (t + s) (-1) = e.1 s) ∧ ∀ s, s < n → evol x (t + s) (-2) = e.2 s
  head e := e.1 0
  view e := bits5 (e.1 0) (e.1 1) (e.1 2) (e.1 3) (e.1 4)
  next e _ := (fun s => e.1 (s + 1), fun s => e.2 (s + 1))
  can e c := e.1 0 || (c == xor (e.1 1) (e.2 0))
  fit_head h := h.1 0 (Nat.zero_le _)
  fit_can {n e x t} h := by
    have h0 : evol x t (-1) = e.1 0 := h.1 0 (Nat.zero_le _)
    have h1 : evol x (t + 1) (-1) = e.1 1 := h.1 1 (by omega)
    have h2 : evol x t (-2) = e.2 0 := h.2 0 (Nat.succ_pos _)
    have hr : evol x (t + 1) (-1) = rule (evol x t (-2)) (evol x t (-1)) (evol x t 0) := rfl
    rw [← h0, ← h1, ← h2, hr]
    cases evol x t (-2) <;> cases evol x t (-1) <;> cases evol x t 0 <;> rfl
  fit_next {n e x t} h := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · show _ = e.1 (s + 1)
      rw [← h.1 (s + 1) (by omega), show t + 1 + s = t + (s + 1) by omega]
    · show _ = e.2 (s + 1)
      rw [← h.2 (s + 1) (by omega), show t + 1 + s = t + (s + 1) by omega]

theorem row_weights : Weights rowLeft (fun i v => pick (row startWeights 16 i) v) 400 5 4 := by
  have key := fun (i : Nat) (hi : i < 1000) (a b c d e : Bool) => by
    have h := allBelow_spec start_checked i hi
    simp only [startOk, withRows, force_eq] at h
    exact of_decide_eq_true h a b c d e
  refine ⟨fun i e hi => ?_, fun i e hi => ?_⟩
  · have h := key i hi (e (-1)) (e (-2)) (e (-3)) (e (-4)) false
    rw [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1
  · have h := key i hi (e (-1)) (e (-2)) (e (-3)) (e (-4)) (e (-5))
    rw [Bool.and_eq_true] at h
    have h2 := Nat.le_of_ble_eq_true h.2
    show 4 * (pick (row startWeights 16 (move i (e (-1)) false))
        (bits4 (rule (e (-2)) (e (-1)) false) (rule (e (-3)) (e (-2)) (e (-1)))
          (rule (e (-4)) (e (-3)) (e (-2))) (rule (e (-5)) (e (-4)) (e (-3)))) +
      pick (row startWeights 16 (move i (e (-1)) true))
        (bits4 (rule (e (-2)) (e (-1)) true) (rule (e (-3)) (e (-2)) (e (-1)))
          (rule (e (-4)) (e (-3)) (e (-2))) (rule (e (-5)) (e (-4)) (e (-3))))) ≤ _
    cases ha : e (-1) <;> rw [ha] at h2 <;> simpa [rowLeft, ha] using h2

theorem column_weights : Weights columnLeft (fun i v => pick (row columnWeights 32 i) v) 400 39 32 := by
  have key := fun (i : Nat) (hi : i < 1000) (a b c d e g : Bool) => by
    have h := allBelow_spec column_checked i hi
    simp only [columnOk, withRows, force_eq] at h
    exact of_decide_eq_true h a b c d e g
  refine ⟨fun i e hi => ?_, fun i e hi => ?_⟩
  · have h := key i hi (e 0) (e 1) (e 2) (e 3) (e 4) false
    rw [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1
  · have h := key i hi (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)
    rw [Bool.and_eq_true] at h
    have h2 := Nat.le_of_ble_eq_true h.2
    cases ha : e 0 <;> rw [ha] at h2 <;> simpa [columnLeft, ha] using h2

theorem pair_weights : Weights pairLeft (fun i v => pick (row pairWeights 32 i) v) 400 19 16 := by
  have key := fun (i : Nat) (hi : i < 1000) (a b c d e g : Bool) => by
    have h := allBelow_spec pair_checked i hi
    simp only [pairOk, withRows, force_eq] at h
    exact of_decide_eq_true h a b c d e g
  refine ⟨fun i e hi => ?_, fun i e hi => ?_⟩
  · have h := key i hi (e.1 0) (e.1 1) (e.1 2) (e.1 3) (e.1 4) false
    rw [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1
  · have h := key i hi (e.1 0) (e.1 1) (e.1 2) (e.1 3) (e.1 4) (e.1 5)
    rw [Bool.and_eq_true] at h
    have h2 := h.2
    cases ha : e.1 0
    · rw [ha, ite_eq_right (by decide), Bool.and_eq_true] at h2
      have hA := Nat.le_of_ble_eq_true h2.1
      have hB := Nat.le_of_ble_eq_true h2.2
      cases hx : xor (e.1 1) (e.2 0)
      · simpa [pairLeft, ha, hx] using hA
      · simpa [pairLeft, ha, hx] using hB
    · rw [ha, ite_eq_left rfl] at h2
      simpa [pairLeft, ha] using Nat.le_of_ble_eq_true h2

/-! ## The bounds -/

theorem finish {a b c w k : Nat} (h : 400 * a * c ≤ b * w) (hw : w ≤ k * 400) : c * a ≤ k * b := by
  have h1 := Nat.le_trans h (Nat.mul_le_mul_left b hw)
  have e1 : 400 * a * c = 400 * (c * a) := by rw [Nat.mul_assoc, Nat.mul_comm a c]
  have e2 : b * (k * 400) = 400 * (k * b) := by
    rw [← Nat.mul_assoc, Nat.mul_comm b k, Nat.mul_comm (k * b) 400]
  rw [e1, e2] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-- **The center beside a fixed left row.** Among all configurations with the same cells left of
the center, at most `7 (5/4)^n` words of length `n` are read down the center, from tick `0`. -/
theorem center_words_le (y : Int → Bool) (n : Nat) (l : List (List Bool)) (hl : l.Nodup)
    (hocc : ∀ w ∈ l, ∃ x : Int → Bool, (∀ p : Int, p < 0 → x p = y p) ∧ word x 0 n = w) :
    l.length * 4 ^ n ≤ 7 * 5 ^ n :=
  finish (count row_weights y 0 n l hl hocc) (root_start _ _ _ _)

theorem centreWord_eq (x : Int → Bool) (T : Nat) : Rule30FreeRightWords.centreWord x T = word x 1 T := by
  have h : ∀ T t, (List.range T).map (fun i => evol x (i + t) 0) = word x t T := by
    intro T
    induction T with
    | zero => intro t; rfl
    | succ T ih =>
      intro t
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, word, segment, ← word, ← ih (t + 1), Nat.zero_add]
      congr 1
      exact List.map_congr_left fun i _ => by simp only [Function.comp]; congr 1; omega
  exact h T 1

/-- The center is fixed too, and the words start at tick `1`: one list for each left half. -/
theorem centreWord_list (y : Int → Bool) (T : Nat) : ∃ W : List (List Bool), W.length * 4 ^ T ≤ 7 * 5 ^ T ∧
    ∀ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) → Rule30FreeRightWords.centreWord x T ∈ W := by
  obtain ⟨W, hW, hm⟩ := exists_list row_weights (evol y 1) 1 T
  refine ⟨W, finish hW (root_start _ _ _ _), fun x hx => ?_⟩
  rw [centreWord_eq]
  refine hm x fun p hp => ?_
  refine Rule30FreeRightWords.left_agree_of_centre (T := 1) (fun q hq => hx q (by omega)) (fun t ht => ?_) 1 (Nat.le_refl 1) p hp
  obtain rfl : t = 0 := by omega
  exact hx 0 (Int.le_refl 0)

/-- The same as a count, for the words of `Rule30FreeRightWords`. -/
theorem nodup_centreWord_le (y : Int → Bool) (T : Nat) (l : List (List Bool)) (hl : l.Nodup)
    (hocc : ∀ w ∈ l, ∃ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = y p) ∧
      Rule30FreeRightWords.centreWord x T = w) :
    l.length * 4 ^ T ≤ 7 * 5 ^ T := by
  obtain ⟨W, hW, hm⟩ := centreWord_list y T
  refine Nat.le_trans (Nat.mul_le_mul_right _ (hl.length_le_of_subset fun w hw => ?_)) hW
  obtain ⟨x, hx, rfl⟩ := hocc w hw
  exact hm x hx

/-- **A given left edge.** Over all configurations whose leftmost black cell is at `-m`, one list of
at most `2^m · 7 (5/4)^T` words holds every center column `c(0), …, c(T)`. -/
theorem edge_class_bound (m T : Nat) : ∃ W : List (List Bool), W.length * 4 ^ T ≤ 2 ^ m * (7 * 5 ^ T) ∧
    ∀ x : Int → Bool, (x (-(m : Int)) = true ∧ ∀ p : Int, p < -(m : Int) → x p = false) →
      Rule30FreeRightWords.columnWord x T ∈ W := by
  have h4 : 0 < 4 ^ T := Nat.pow_pos (by decide)
  obtain ⟨W, hW, hm⟩ := Rule30FreeRightWords.edge_class_of_left (T := T) (U := 7 * 5 ^ T / 4 ^ T) (fun y => by
    obtain ⟨W, hW, hm⟩ := centreWord_list y T
    exact ⟨W, (Nat.le_div_iff_mul_le h4).2 hW, hm⟩) m
  refine ⟨W, Nat.le_trans (Nat.mul_le_mul_right _ hW) ?_, hm⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- The same as a count. -/
theorem nodup_edge_class_le (m T : Nat) (l : List (List Bool)) (hl : l.Nodup)
    (hocc : ∀ w ∈ l, ∃ x : Int → Bool, (x (-(m : Int)) = true ∧ ∀ p : Int, p < -(m : Int) → x p = false) ∧
      Rule30FreeRightWords.columnWord x T = w) :
    l.length * 4 ^ T ≤ 2 ^ m * (7 * 5 ^ T) := by
  obtain ⟨W, hW, hm⟩ := edge_class_bound m T
  refine Nat.le_trans (Nat.mul_le_mul_right _ (hl.length_le_of_subset fun w hw => ?_)) hW
  obtain ⟨x, hx, rfl⟩ := hocc w hw
  exact hm x hx

/-- **The center beside a fixed column.** If column `-1` reads `s` during `n` ticks, from any time
on, at most `9 (39/32)^n` words are read down the center. The left row is free. -/
theorem center_words_beside_column_le (s : Nat → Bool) (t n : Nat) (l : List (List Bool))
    (hl : l.Nodup) (hocc : ∀ w ∈ l, ∃ x : Int → Bool,
      (∀ i, i < n → evol x (t + i) (-1) = s i) ∧ word x t n = w) :
    l.length * 32 ^ n ≤ 9 * 39 ^ n :=
  finish (count column_weights s t n l hl hocc) (root_column _ _ _ _ _)

/-- **The center beside two fixed columns.** If column `-1` reads `s` during `n + 1` ticks and
column `-2` reads `u` during `n` ticks, at most `7 (19/16)^n` words are read down the center. -/
theorem center_words_beside_two_columns_le (s u : Nat → Bool) (t n : Nat) (l : List (List Bool))
    (hl : l.Nodup) (hocc : ∀ w ∈ l, ∃ x : Int → Bool,
      ((∀ i, i ≤ n → evol x (t + i) (-1) = s i) ∧ ∀ i, i < n → evol x (t + i) (-2) = u i) ∧
        word x t n = w) :
    l.length * 16 ^ n ≤ 7 * 19 ^ n :=
  finish (count pair_weights (s, u) t n l hl hocc) (root_pair _ _ _ _ _)

end Ruliology.CellularAutomata.Rule30FixedLeftWords
