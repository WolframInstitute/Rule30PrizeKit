module

public import Rule30Equivalents.FrozenBoundaryCore

/-! A canonical cut of each positive pure Rule 30 seed onto the frozen generator b. -/

@[expose] public section

namespace Rule30Equivalents.FrozenBoundaryStripe

open Rule30Equivalents.TFunction (Phi testBit_Phi low)
open Rule30Equivalents.AutomatonGroup (PhiS PhiS_one)

local notation "bStep" => PhiS 1

/-- After the first black bit at `s`, the interval from `s+1` to `k` is alternating,
and the pair at `k,k+1` is equal. -/
structure Stripe (s k x : Nat) : Prop where
  depth : s < k
  zero : ∀ i, i < s → x.testBit i = false
  black : x.testBit s = true
  alternate : ∀ i, s < i → i < k → x.testBit (i+1) = !(x.testBit i)
  equal : x.testBit (k+1) = x.testBit k

/-- Every positive finite seed has the required first black bit and first equal pair. -/
theorem exists_stripe {x : Nat} (hx : x ≠ 0) : ∃ s k, Stripe s k x := by
  have black : ∃ s, x.testBit s = true := by
    by_contra h
    apply hx
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [not_exists, Bool.not_eq_true] at h
    simpa using h i
  let s := Nat.find black
  have repeatPair : ∃ k, s < k ∧ x.testBit (k+1) = x.testBit k := by
    use x+s+1
    have h1 : x < 2^(x+s+1) :=
      lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    have h2 : x < 2^(x+s+1+1) :=
      lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    simp [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  let k := Nat.find repeatPair
  refine ⟨s, k, (Nat.find_spec repeatPair).1, ?_, Nat.find_spec black, ?_,
    (Nat.find_spec repeatPair).2⟩
  · intro i hi
    exact Bool.eq_false_iff.mpr (Nat.find_min black hi)
  · intro i hsi hik
    apply Bool.eq_not_iff.mpr
    intro he
    exact Nat.find_min repeatPair hik ⟨hsi, he⟩

private theorem fixed_through {s k x : Nat} (h : Stripe s k x) {i : Nat} (hi : i ≤ s) :
    (Phi x).testBit i = x.testBit i := by
  rw [testBit_Phi]
  unfold low
  by_cases h1 : 1 ≤ i
  · simp only [h.zero (i-1) (by omega), Bool.and_false, Bool.false_or]
    by_cases h2 : 2 ≤ i
    · simp [h.zero (i-2) (by omega)]
    · simp [h2]
  · have : i = 0 := by omega
    subst i
    simp

private theorem flips_stripe {s k x : Nat} (h : Stripe s k x)
    {i : Nat} (hi : s < i) (hj : i ≤ k+1) :
    (Phi x).testBit i = !(x.testBit i) := by
  rw [testBit_Phi]
  unfold low
  rw [decide_eq_true (by omega : 1 ≤ i), Bool.true_and]
  by_cases h1 : i = s+1
  · simp [show i-1 = s by omega, h.black]
  · rw [decide_eq_true (by omega : 2 ≤ i), Bool.true_and]
    by_cases h2 : i = s+2
    · simp [show i-2 = s by omega, h.black]
    · rw [show i-1 = i-2+1 by omega, h.alternate (i-2) (by omega) (by omega)]
      cases x.testBit (i-2) <;> simp

/-- The cut position and its low alternating segment are preserved by every step. -/
theorem stripe_step {s k x : Nat} (h : Stripe s k x) : Stripe s k (Phi x) := by
  have hd := h.depth
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (fixed_through h (by omega)).trans (h.zero i hi)
  · exact (fixed_through h (by omega)).trans h.black
  · intro i hi hik
    rw [flips_stripe h (by omega : s < i+1) (by omega), flips_stripe h hi (by omega),
      h.alternate i hi hik]
  · rw [flips_stripe h (by omega : s < k+1) (by omega),
      flips_stripe h h.depth (by omega), h.equal]

/-- At the canonical cut, the dropped stripe produces exactly the mask of frozen generator b. -/
theorem stripe_tail_step {s k x : Nat} (h : Stripe s k x) :
    Phi x / 2^(k+1) = bStep (x / 2^(k+1)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hd := h.depth
  rw [Nat.testBit_div_two_pow, PhiS_one, Nat.testBit_xor,
    Rule30Equivalents.AutomatonGroup.testBit_one_eq]
  rcases i with _ | _ | i
  · have lowzero (z : Nat) : (Phi z).testBit 0 = z.testBit 0 := by
      rw [Nat.testBit_zero, Nat.testBit_zero, Rule30Equivalents.FrozenBoundary.Phi_mod_two]
    rw [lowzero, Nat.testBit_div_two_pow, Nat.zero_add]
    exact flips_stripe h (i := k+1) (by omega) (by omega)
  · simp only [testBit_Phi, low, Nat.testBit_div_two_pow]
    simp [show 1+(k+1)-1 = k+1 by omega, show 1+(k+1)-2 = k by omega,
      show 1 ≤ 1+(k+1) by omega, show 2 ≤ 1+(k+1) by omega, h.equal]
  · have h1 : i+2+(k+1)-1 = (i+2-1)+(k+1) := by omega
    have h2 : i+2+(k+1)-2 = (i+2-2)+(k+1) := by omega
    simp only [testBit_Phi, low, Nat.testBit_div_two_pow, h1, h2]
    simp [show 1 ≤ i+2+(k+1) by omega, show 2 ≤ i+2+(k+1) by omega,
      show 1 ≤ i+2 by omega, show 2 ≤ i+2 by omega]

/-- The same spatial cut intertwines all physical times. -/
theorem stripe_tail_iterate {s k x : Nat} (h : Stripe s k x) (t : Nat) :
    Stripe s k (Phi^[t] x) ∧ (Phi^[t] x) / 2^(k+1) = bStep^[t] (x / 2^(k+1)) := by
  induction t with
  | zero => exact ⟨h, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨stripe_step ih.1, (stripe_tail_step ih.1).trans (congrArg bStep ih.2)⟩

/-- The first black index and the first repeated alternating pair are unique. -/
theorem stripe_indices_unique {s k u v x : Nat} (h : Stripe s k x) (h' : Stripe u v x) :
    s = u ∧ k = v := by
  have hs : s = u := by
    rcases lt_trichotomy s u with hs | hs | hs
    · have eq := h'.zero s hs
      simp [h.black] at eq
    · exact hs
    · have eq := h.zero u hs
      simp [h'.black] at eq
  subst u
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy k v with hk | hk | hk
  · have eq := h'.alternate k h.depth hk
    rw [h.equal] at eq
    cases x.testBit k <;> simp at eq
  · exact hk
  · have eq := h.alternate v h'.depth hk
    rw [h'.equal] at eq
    cases x.testBit v <;> simp at eq

/-- The fixed cut loses no information on a given stripe class. -/
theorem stripe_tail_injective {s k x y : Nat} (hx : Stripe s k x) (hy : Stripe s k y)
    (tail : x / 2^(k+1) = y / 2^(k+1)) : x = y := by
  have suffix (i : Nat) (hi : k+1 ≤ i) : x.testBit i = y.testBit i := by
    have e := congrArg (fun z : Nat => z.testBit (i-(k+1))) tail
    simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi] using e
  have stripe (i : Nat) (hi : i ≤ k+1) : s < i → x.testBit i = y.testBit i := by
    refine Nat.decreasingInduction
      (motive := fun i _ => s < i → x.testBit i = y.testBit i) ?_ ?_ hi
    · intro j hj ih hsj
      by_cases hjk : j = k
      · subst j
        rw [← hx.equal, ← hy.equal]
        exact suffix _ (by omega)
      · have eq := ih (by omega)
        rw [hx.alternate j hsj (by omega), hy.alternate j hsj (by omega)] at eq
        simpa using eq
    · exact fun _ => suffix _ (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : s < i
  · by_cases hj : i ≤ k+1
    · exact stripe i hj hi
    · exact suffix i (by omega)
  · rcases Nat.lt_or_eq_of_le (show i ≤ s by omega) with hi' | rfl
    · exact (hx.zero i hi').trans (hy.zero i hi').symm
    · exact hx.black.trans hy.black.symm

open FrozenBoundary (FinConfRows genuineFrozen_iff_finConfRows)
open FrozenBoundaryCore (NoPeriodicReadout transfer)

/-- The single genuine boundary b suffices for the finite-configuration readout conjecture. -/
theorem finConfRows_iff_b : FinConfRows ↔ NoPeriodicReadout bStep := by
  refine ⟨fun h => genuineFrozen_iff_finConfRows.mpr h 1 (Or.inr (Or.inl rfl)), ?_⟩
  intro hb x d hx
  obtain ⟨s, k, hk⟩ := exists_stripe hx
  let e (t : Nat) := (Phi^[t] x) % 2^(k+1)
  have he (t : Nat) : e t < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have horbit (t : Nat) : Phi^[t] x = 2^(k+1)*bStep^[t] (x / 2^(k+1)) + e t := by
    rw [← (stripe_tail_iterate hk t).2]
    exact (Nat.div_add_mod _ _).symm
  apply transfer hb he horbit d
  intro K
  have growth := Rule30Equivalents.AutomatonGroup.le_iterate_Phi hx (K+1)
  exact ⟨K+1, by omega⟩

end Rule30Equivalents.FrozenBoundaryStripe
