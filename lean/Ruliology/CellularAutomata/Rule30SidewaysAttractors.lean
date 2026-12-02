module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Sideways Rule 30 attractors, `3^L` observer contraction, and vacuum identity isolation

For adjacent temporal columns `A, B : Nat -> Bool`, leftward sideways Rule 30 advances by
`sideNext A B t = xor (B (t + 1)) (B t || A t)`. Active observer readings `B t = true` erase `A t`
and contract state space onto non-vacuum spatial attractors, whereas silent readings `B t = false`
act reversibly and isolate the vacuum identity `(false, false)` backward:

- `sidePair_image_section_and_fiber`: exact one-step image criterion `ObserverAdmissible`,
  canonical right-inverse section `observerSection`, and preimage fiber parameterization.
- `sidewaysImagePairs_distinct_mem_and_card_pow_three`: exact `4^L -> 3^L` one-step contraction
  across all periodic observer spaces `L : Nat`.
- `sideOrbit_tail_vacuum_isolation_and_nonclosure`: backward/forward isolation of `(false, false)`
  on `t >= T0`, `zrow` conjugation, and universal initial-row non-closure for every non-silent
  tail-periodic boundary `(D, N)` of period `L >= 1`.
- `period_two_erasure_and_phase_formula`: universal `3`-step erasure of period-`2` temporal
  oscillation into time-constant spatially alternating columns and closed-form phase polynomial.
- `period_three_attractor_return_and_sharp`, `period_four_attractor_return_and_sharp`: sharp
  spatial return laws (`d + 12` from `d = 2` for period `3`, and `d + 14` from `d = 5` for period `4`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SidewaysAttractors

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! ### 1. General sideways operator, observer admissibility, canonical section, and fiber law -/

/-- One leftward sideways Rule 30 step from adjacent temporal columns `(A, B)` to the next column. -/
def sideNext (A B : Nat -> Bool) (t : Nat) : Bool :=
  xor (B (t + 1)) (B t || A t)

/-- Sideways column-pair shift `(A, B) |-> (B, sideNext A B)`. -/
def sidePair (p : (Nat -> Bool) × (Nat -> Bool)) : (Nat -> Bool) × (Nat -> Bool) :=
  (p.2, sideNext p.1 p.2)

/-- Full sideways spatial orbit generated from boundary columns `D` (`d = 0`) and `N` (`d = 1`). -/
def sideOrbit (D N : Nat -> Bool) : Nat -> Nat -> Bool
  | 0 => D
  | 1 => N
  | d + 2 => sideNext (sideOrbit D N d) (sideOrbit D N (d + 1))

/-- Canonical observer right-inverse section reconstructing `A` from `(B, C)`. -/
def observerSection (B C : Nat -> Bool) (t : Nat) : Bool :=
  xor (C t) (B (t + 1))

/-- `ObserverAdmissible B C`: whenever the observer sees `B t = true`, `A t` is erased and
`C t` is forced to equal `!B (t + 1)`. -/
def ObserverAdmissible (B C : Nat -> Bool) : Prop :=
  forall t, B t = true -> C t = !B (t + 1)

/-- **Observer Image Criterion, Canonical Section, and Preimage Fiber Law (`sidePair_image_section_and_fiber`):**
1. `(B2, C)` lies in the one-step image of `sidePair` from second component `B` iff `B2 = B` and
   `ObserverAdmissible B C`;
2. `ObserverAdmissible B C` holds iff `observerSection B C` is an exact preimage (`sideNext (observerSection B C) B = C`);
3. For any admissible `(B, C)`, `sideNext A B = C` iff `A` agrees with `observerSection B C` on
   all silent ticks `B t = false` (leaving `A t` completely free on all active ticks `B t = true`). -/
theorem sidePair_image_section_and_fiber (B B2 C : Nat -> Bool) :
    ((exists A, sidePair (A, B) = (B2, C)) ↔ (B2 = B ∧ ObserverAdmissible B C)) ∧
    (ObserverAdmissible B C ↔ sideNext (observerSection B C) B = C) ∧
    (ObserverAdmissible B C ->
      forall A, (sideNext A B = C ↔ forall t, B t = false -> A t = observerSection B C t)) := by
  have hsec : ObserverAdmissible B C ↔ sideNext (observerSection B C) B = C := by
    constructor
    · intro hadm
      funext t
      unfold sideNext observerSection
      cases hBt : B t
      · cases C t <;> cases B (t + 1) <;> rfl
      · rw [Bool.true_or, hadm t hBt]
        cases B (t + 1) <;> rfl
    · intro heq t hBt
      have ht := congrFun heq t
      unfold sideNext at ht
      rw [hBt, Bool.true_or] at ht
      rw [← ht]
      cases B (t + 1) <;> rfl
  refine ⟨?_, hsec, ?_⟩
  · constructor
    · rintro ⟨A, hp⟩
      change (B, sideNext A B) = (B2, C) at hp
      injection hp with hB hC
      refine ⟨hB.symm, fun t hBt => ?_⟩
      have ht := congrFun hC t
      unfold sideNext at ht
      rw [hBt, Bool.true_or] at ht
      rw [← ht]
      cases B (t + 1) <;> rfl
    · rintro ⟨hB2, hadm⟩
      rw [hB2]
      exact ⟨observerSection B C, congrArg (Prod.mk B) (hsec.mp hadm)⟩
  · intro hadm A
    constructor
    · intro heq t hBf
      have ht := congrFun heq t
      unfold sideNext at ht
      rw [hBf, Bool.false_or] at ht
      unfold observerSection
      rw [← ht]
      cases B (t + 1) <;> cases A t <;> rfl
    · intro hAf
      funext t
      unfold sideNext
      cases hBt : B t
      · rw [Bool.false_or, hAf t hBt]
        unfold observerSection
        cases C t <;> cases B (t + 1) <;> rfl
      · rw [Bool.true_or, hadm t hBt]
        cases B (t + 1) <;> rfl

/-! ### 2. Exact `4^L -> 3^L` one-step contraction across all periodic observer spaces `L : Nat` -/

/-- Inductive duplicate-free predicate on lists (self-contained in `Init`). -/
inductive DistinctList {α : Type} : List α -> Prop
  | nil : DistinctList []
  | cons {x : α} {xs : List α} : x ∉ xs -> DistinctList xs -> DistinctList (x :: xs)

private theorem distinctList_append {α : Type} {xs ys : List α}
    (hx : DistinctList xs) (hy : DistinctList ys) (hdis : forall a, a ∈ xs -> a ∉ ys) :
    DistinctList (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons x rest hnot _ ih =>
      refine DistinctList.cons ?_ (ih fun a ha => hdis a (List.Mem.tail x ha))
      intro hm
      simp only [List.append_eq, List.mem_append] at hm
      rcases hm with hm1 | hm2
      · exact hnot hm1
      · exact hdis x (List.Mem.head rest) hm2

private theorem distinctList_map {α β : Type} {f : α -> β}
    (hinj : forall x y, f x = f y -> x = y) {xs : List α} (hx : DistinctList xs) :
    DistinctList (xs.map f) := by
  induction hx with
  | nil => exact DistinctList.nil
  | @cons x rest hnot _ ih =>
      refine DistinctList.cons ?_ ih
      rw [List.mem_map]
      rintro ⟨y, hy, heq⟩
      exact hnot (hinj y x heq ▸ hy)

/-- All Boolean words of length `L`. -/
def allWords : Nat -> List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

private theorem mem_allWords_iff (L : Nat) : forall w : List Bool, w ∈ allWords L ↔ w.length = L := by
  induction L with
  | zero => intro w; cases w <;> simp [allWords]
  | succ n ih =>
      intro w
      cases w with
      | nil => simp [allWords]
      | cons b bs =>
          simp only [allWords, List.mem_append, List.mem_map, List.length_cons]
          cases b <;> simp [ih bs]

private theorem distinctList_allWords : forall L, DistinctList (allWords L)
  | 0 => DistinctList.cons (by simp) DistinctList.nil
  | n + 1 => by
      have ih := distinctList_allWords n
      refine distinctList_append
        (distinctList_map (fun x y h => by injection h) ih)
        (distinctList_map (fun x y h => by injection h) ih) ?_
      intro w hw1 hw2
      rw [List.mem_map] at hw1 hw2
      obtain ⟨u, _, rfl⟩ := hw1
      obtain ⟨v, _, heq⟩ := hw2
      exact Bool.noConfusion (List.cons.inj heq).1

/-- Cyclic left-shift by `1` on an `L`-periodic word. -/
def rotWord : List Bool -> List Bool
  | [] => []
  | b :: bs => bs ++ [b]

private theorem rotWord_length (w : List Bool) : (rotWord w).length = w.length := by
  cases w <;> simp [rotWord]

/-- Pointwise OR of two equal-length Boolean words. -/
def zipOr : List Bool -> List Bool -> List Bool
  | a :: as, b :: bs => (a || b) :: zipOr as bs
  | _, _ => []

/-- Pointwise XOR of two equal-length Boolean words. -/
def zipXor : List Bool -> List Bool -> List Bool
  | a :: as, b :: bs => xor a b :: zipXor as bs
  | _, _ => []

/-- One sideways step on `L`-periodic column words `(A, B) |-> sideWordNext A B`. -/
def sideWordNext (A B : List Bool) : List Bool :=
  zipXor (rotWord B) (zipOr B A)

/-- Number of silent (`false`) bits in `B`. -/
def countFalse : List Bool -> Nat
  | [] => 0
  | false :: bs => countFalse bs + 1
  | true :: bs => countFalse bs

/-- Exact list of admissible `C` words given `B` and shifted `Bnext`. -/
def admissibleWords : List Bool -> List Bool -> List (List Bool)
  | false :: bs, _ :: bns =>
      (admissibleWords bs bns).map (false :: ·) ++ (admissibleWords bs bns).map (true :: ·)
  | true :: bs, bn :: bns =>
      (admissibleWords bs bns).map ((!bn) :: ·)
  | _, _ => [[]]

private theorem distinctList_admissibleWords : forall B Bnext, DistinctList (admissibleWords B Bnext)
  | [], _ => DistinctList.cons (by simp) DistinctList.nil
  | b :: _, [] => by cases b <;> exact DistinctList.cons (by simp) DistinctList.nil
  | false :: bs, _ :: bns => by
      have ih := distinctList_admissibleWords bs bns
      refine distinctList_append
        (distinctList_map (fun x y h => by injection h) ih)
        (distinctList_map (fun x y h => by injection h) ih) ?_
      intro w hw1 hw2
      rw [List.mem_map] at hw1 hw2
      obtain ⟨u, _, rfl⟩ := hw1
      obtain ⟨v, _, heq⟩ := hw2
      exact Bool.noConfusion (List.cons.inj heq).1
  | true :: bs, bn :: bns =>
      distinctList_map (fun x y h => by injection h) (distinctList_admissibleWords bs bns)

private theorem admissibleWords_length : forall (L : Nat) (B Bnext : List Bool),
    B.length = L -> Bnext.length = L -> (admissibleWords B Bnext).length = 2 ^ countFalse B
  | 0, B, Bnext, hB, hBn => by
      cases B <;> cases Bnext <;> simp at hB hBn ⊢
      rfl
  | n + 1, b :: bs, bn :: bns, hB, hBn => by
      have ih := admissibleWords_length n bs bns (by simpa using hB) (by simpa using hBn)
      cases b
      · simp only [admissibleWords, countFalse, List.length_append, List.length_map, ih, Nat.pow_succ]
        omega
      · simp only [admissibleWords, countFalse, List.length_map, ih]

private theorem mem_admissibleWords_iff : forall (L : Nat) (B Bnext C : List Bool),
    B.length = L -> Bnext.length = L ->
    (C ∈ admissibleWords B Bnext ↔ exists A, A ∈ allWords L ∧ zipXor Bnext (zipOr B A) = C)
  | 0, B, Bnext, C, hB, hBn => by
      cases B <;> cases Bnext <;> simp at hB hBn
      simp only [admissibleWords, allWords, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨[], rfl, rfl⟩
      · rintro ⟨A, rfl, rfl⟩; rfl
  | n + 1, b :: bs, bn :: bns, C, hB, hBn => by
      have ih := fun cs => mem_admissibleWords_iff n bs bns cs (by simpa using hB) (by simpa using hBn)
      cases b
      · constructor
        · intro hmem
          simp only [admissibleWords, List.mem_append, List.mem_map] at hmem
          rcases hmem with (⟨cs, hcs, rfl⟩ | ⟨cs, hcs, rfl⟩)
          · obtain ⟨as, has, heq⟩ := (ih cs).mp hcs
            refine ⟨bn :: as, ?_, ?_⟩
            · rw [mem_allWords_iff]; simp [(mem_allWords_iff n as).mp has]
            · simp only [zipOr, zipXor, Bool.false_or, heq]; cases bn <;> rfl
          · obtain ⟨as, has, heq⟩ := (ih cs).mp hcs
            refine ⟨(!bn) :: as, ?_, ?_⟩
            · rw [mem_allWords_iff]; simp [(mem_allWords_iff n as).mp has]
            · simp only [zipOr, zipXor, Bool.false_or, heq]; cases bn <;> rfl
        · rintro ⟨A, hA, heq⟩
          cases A with
          | nil => rw [mem_allWords_iff] at hA; simp at hA
          | cons a as =>
              have has : as ∈ allWords n := by
                rw [mem_allWords_iff] at hA ⊢; simpa using hA
              subst heq
              simp only [zipOr, zipXor, Bool.false_or, admissibleWords, List.mem_append, List.mem_map]
              have hcs : zipXor bns (zipOr bs as) ∈ admissibleWords bs bns :=
                (ih _).mpr ⟨as, has, rfl⟩
              cases hxor : xor bn a
              · exact Or.inl ⟨_, hcs, rfl⟩
              · exact Or.inr ⟨_, hcs, rfl⟩
      · constructor
        · intro hmem
          simp only [admissibleWords, List.mem_map] at hmem
          obtain ⟨cs, hcs, rfl⟩ := hmem
          obtain ⟨as, has, heq⟩ := (ih cs).mp hcs
          refine ⟨false :: as, ?_, ?_⟩
          · rw [mem_allWords_iff]; simp [(mem_allWords_iff n as).mp has]
          · simp only [zipOr, zipXor, Bool.true_or, heq]; cases bn <;> rfl
        · rintro ⟨A, hA, heq⟩
          cases A with
          | nil => rw [mem_allWords_iff] at hA; simp at hA
          | cons a as =>
              have has : as ∈ allWords n := by
                rw [mem_allWords_iff] at hA ⊢; simpa using hA
              subst heq
              simp only [zipOr, zipXor, Bool.true_or, admissibleWords, List.mem_map]
              refine ⟨zipXor bns (zipOr bs as), (ih _).mpr ⟨as, has, rfl⟩, ?_⟩
              cases bn <;> rfl

/-- Collects `(B, C)` across a list of `B` words and their admissible `C` words. -/
def concatImagePairs : List (List Bool) -> List (List Bool × List Bool)
  | [] => []
  | B :: Bs => (admissibleWords B (rotWord B)).map (fun C => (B, C)) ++ concatImagePairs Bs

/-- Duplicate-free list of all one-step sideways image pairs `(B, C)` of period `L`. -/
def sidewaysImagePairs (L : Nat) : List (List Bool × List Bool) :=
  concatImagePairs (allWords L)

private def sumTwoPowFalse : List (List Bool) -> Nat
  | [] => 0
  | B :: Bs => 2 ^ countFalse B + sumTwoPowFalse Bs

private theorem sumTwoPowFalse_append (xs ys : List (List Bool)) :
    sumTwoPowFalse (xs ++ ys) = sumTwoPowFalse xs + sumTwoPowFalse ys := by
  induction xs with
  | nil => simp [sumTwoPowFalse]
  | cons x rest ih => simp only [List.cons_append, sumTwoPowFalse, ih]; omega

private theorem sumTwoPowFalse_map_false (xs : List (List Bool)) :
    sumTwoPowFalse (xs.map (false :: ·)) = 2 * sumTwoPowFalse xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, sumTwoPowFalse, countFalse, Nat.pow_succ, ih]
      omega

private theorem sumTwoPowFalse_map_true (xs : List (List Bool)) :
    sumTwoPowFalse (xs.map (true :: ·)) = sumTwoPowFalse xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, sumTwoPowFalse, countFalse, ih]

private theorem sumTwoPowFalse_allWords : forall L, sumTwoPowFalse (allWords L) = 3 ^ L
  | 0 => rfl
  | n + 1 => by
      simp only [allWords, sumTwoPowFalse_append, sumTwoPowFalse_map_false,
        sumTwoPowFalse_map_true, sumTwoPowFalse_allWords n, Nat.pow_succ]
      omega

private theorem mem_concatImagePairs_iff (Bs : List (List Bool)) (B C : List Bool) :
    (B, C) ∈ concatImagePairs Bs ↔ (B ∈ Bs ∧ C ∈ admissibleWords B (rotWord B)) := by
  induction Bs with
  | nil => simp [concatImagePairs]
  | cons X rest ih =>
      simp only [concatImagePairs, List.mem_append, List.mem_map, ih, List.mem_cons]
      constructor
      · rintro (⟨c, hc, heq⟩ | ⟨hB, hC⟩)
        · injection heq with h1 h2; subst h1; subst h2; exact ⟨Or.inl rfl, hc⟩
        · exact ⟨Or.inr hB, hC⟩
      · rintro ⟨rfl | hB, hC⟩
        · exact Or.inl ⟨C, hC, rfl⟩
        · exact Or.inr ⟨hB, hC⟩

private theorem distinctList_concatImagePairs {Bs : List (List Bool)} (hd : DistinctList Bs) :
    DistinctList (concatImagePairs Bs) := by
  induction hd with
  | nil => exact DistinctList.nil
  | @cons B rest hnot _ ih =>
      refine distinctList_append
        (distinctList_map (fun x y h => by injection h) (distinctList_admissibleWords B (rotWord B)))
        ih ?_
      intro p hp1 hp2
      rw [List.mem_map] at hp1
      obtain ⟨C, _, rfl⟩ := hp1
      have hm := (mem_concatImagePairs_iff rest B C).mp hp2
      exact hnot hm.1

private theorem concatImagePairs_length (L : Nat) : forall Bs : List (List Bool),
    (forall B, B ∈ Bs -> B.length = L) -> (concatImagePairs Bs).length = sumTwoPowFalse Bs
  | [], _ => rfl
  | B :: rest, hlen => by
      have hB : B.length = L := hlen B (List.Mem.head rest)
      have hrot : (rotWord B).length = L := (rotWord_length B).trans hB
      simp only [concatImagePairs, List.length_append, List.length_map,
        admissibleWords_length L B (rotWord B) hB hrot,
        concatImagePairs_length L rest (fun X hX => hlen X (List.Mem.tail B hX)),
        sumTwoPowFalse]

/-- **Exact `4^L -> 3^L` One-Step Contraction Law (`sidewaysImagePairs_distinct_mem_and_card_pow_three`):**
for every period `L : Nat`, `sidewaysImagePairs L` is duplicate-free, contains `(B, C)` iff
`B ∈ allWords L` and `C = sideWordNext A B` for some `A ∈ allWords L`, and has exact
cardinality `3 ^ L`. -/
theorem sidewaysImagePairs_distinct_mem_and_card_pow_three (L : Nat) :
    DistinctList (sidewaysImagePairs L) ∧
    (forall B C, (B, C) ∈ sidewaysImagePairs L ↔
      (B ∈ allWords L ∧ exists A, A ∈ allWords L ∧ sideWordNext A B = C)) ∧
    (sidewaysImagePairs L).length = 3 ^ L := by
  refine ⟨distinctList_concatImagePairs (distinctList_allWords L), fun B C => ?_, ?_⟩
  · rw [sidewaysImagePairs, mem_concatImagePairs_iff]
    constructor
    · rintro ⟨hB, hC⟩
      have hlen : B.length = L := (mem_allWords_iff L B).mp hB
      have hrot : (rotWord B).length = L := (rotWord_length B).trans hlen
      exact ⟨hB, (mem_admissibleWords_iff L B (rotWord B) C hlen hrot).mp hC⟩
    · rintro ⟨hB, hex⟩
      have hlen : B.length = L := (mem_allWords_iff L B).mp hB
      have hrot : (rotWord B).length = L := (rotWord_length B).trans hlen
      exact ⟨hB, (mem_admissibleWords_iff L B (rotWord B) C hlen hrot).mpr hex⟩
  · rw [sidewaysImagePairs, concatImagePairs_length L (allWords L) (fun B hB => (mem_allWords_iff L B).mp hB),
        sumTwoPowFalse_allWords]

/-! ### 3. Vacuum identity isolation, `zrow` conjugation, and universal arbitrary-driver non-closure -/

private theorem sideOrbit_zero_eq_zrow (Lrow : Nat -> Bool) : forall d t,
    sideOrbit (fun _ => false) (fun s => zrow Lrow s 1) d t = zrow Lrow t d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      rcases d with _ | _ | k
      · intro t; exact (zrow_wall Lrow t).symm
      · intro _; rfl
      · intro t
        change xor (sideOrbit (fun _ => false) (fun s => zrow Lrow s 1) (k + 1) (t + 1))
            (sideOrbit (fun _ => false) (fun s => zrow Lrow s 1) (k + 1) t ||
             sideOrbit (fun _ => false) (fun s => zrow Lrow s 1) k t) = zrow Lrow t (k + 2)
        rw [ih (k + 1) (by omega) (t + 1), ih (k + 1) (by omega) t, ih k (by omega) t,
            zrow_inv Lrow t k]

private theorem sideOrbit_tail_periodic {D N : Nat -> Bool} {T0 L : Nat}
    (hper : forall t, T0 ≤ t -> D (t + L) = D t ∧ N (t + L) = N t) :
    forall d t, T0 ≤ t -> sideOrbit D N d (t + L) = sideOrbit D N d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      rcases d with _ | _ | k
      · intro t ht; exact (hper t ht).1
      · intro t ht; exact (hper t ht).2
      · intro t ht
        change xor (sideOrbit D N (k + 1) (t + L + 1))
            (sideOrbit D N (k + 1) (t + L) || sideOrbit D N k (t + L)) =
          xor (sideOrbit D N (k + 1) (t + 1)) (sideOrbit D N (k + 1) t || sideOrbit D N k t)
        rw [show t + L + 1 = (t + 1) + L by omega,
            ih (k + 1) (by omega) (t + 1) (by omega),
            ih (k + 1) (by omega) t ht, ih k (by omega) t ht]

private theorem sideOrbit_cone_zero_of_finSupp {D N : Nat -> Bool} {W : Nat}
    (hW : forall d, W ≤ d -> sideOrbit D N d 0 = false) :
    forall t d, W + t ≤ d -> sideOrbit D N d t = false := by
  intro t
  induction t with
  | zero => intro d hd; exact hW d (by omega)
  | succ t ih =>
      intro d hd
      obtain ⟨k, rfl⟩ : exists k, d = k + 1 := ⟨d - 1, by omega⟩
      have hk0 : sideOrbit D N k t = false := ih k (by omega)
      have hk1 : sideOrbit D N (k + 1) t = false := ih (k + 1) (by omega)
      have hk2 : sideOrbit D N (k + 2) t = false := ih (k + 2) (by omega)
      have hstep : sideOrbit D N (k + 2) t =
          xor (sideOrbit D N (k + 1) (t + 1)) (sideOrbit D N (k + 1) t || sideOrbit D N k t) := rfl
      rw [hk2, hk1, hk0, Bool.false_or, Bool.xor_false] at hstep
      exact hstep.symm

/-- **Backward Isolation of the Vacuum Identity and Arbitrary-Driver Non-Closure (`sideOrbit_tail_vacuum_isolation_and_nonclosure`):**
1. At every depth `d` and horizon `T0`, `(sideOrbit D N d, sideOrbit D N (d + 1))` vanishes on
   `t >= T0` if and only if `(D, N)` vanishes on `t >= T0`;
2. `sideOrbit (fun _ => false) (fun s => zrow Lrow s 1)` agrees identically with `zrow Lrow`;
3. Whenever `(D, N)` is `L`-periodic (`1 <= L`) and non-silent on `t >= T0`, the reconstructed
   initial row `d |-> sideOrbit D N d 0` cannot be finitely supported. -/
theorem sideOrbit_tail_vacuum_isolation_and_nonclosure (D N : Nat -> Bool) (T0 : Nat) :
    (forall d, ((forall t, T0 ≤ t -> sideOrbit D N d t = false ∧ sideOrbit D N (d + 1) t = false) ↔
      (forall t, T0 ≤ t -> D t = false ∧ N t = false))) ∧
    (forall Lrow d t, sideOrbit (fun _ => false) (fun s => zrow Lrow s 1) d t = zrow Lrow t d) ∧
    (forall L, 1 ≤ L -> (forall t, T0 ≤ t -> D (t + L) = D t ∧ N (t + L) = N t) ->
      (exists t, T0 ≤ t ∧ (D t = true ∨ N t = true)) ->
      ¬ exists W, forall d, W ≤ d -> sideOrbit D N d 0 = false) := by
  have hvac : forall d, ((forall t, T0 ≤ t -> sideOrbit D N d t = false ∧ sideOrbit D N (d + 1) t = false) ↔
      (forall t, T0 ≤ t -> D t = false ∧ N t = false)) := by
    intro d
    induction d with
    | zero => exact Iff.rfl
    | succ k ih =>
        refine Iff.trans ?_ ih
        constructor
        · intro h t ht
          have h1 := (h t ht).1
          have h1s := (h (t + 1) (by omega)).1
          have h2 := (h t ht).2
          change xor (sideOrbit D N (k + 1) (t + 1)) (sideOrbit D N (k + 1) t || sideOrbit D N k t) = false at h2
          rw [h1s, h1, Bool.false_or, Bool.false_xor] at h2
          exact ⟨h2, h1⟩
        · intro h t ht
          have h0 := (h t ht).1
          have h1 := (h t ht).2
          have h1s := (h (t + 1) (by omega)).2
          refine ⟨h1, ?_⟩
          change xor (sideOrbit D N (k + 1) (t + 1)) (sideOrbit D N (k + 1) t || sideOrbit D N k t) = false
          rw [h1s, h1, h0]; rfl
  refine ⟨hvac, sideOrbit_zero_eq_zrow, ?_⟩
  intro L hL hper ⟨t_act, ht_act, hact⟩ ⟨W, hW⟩
  have hcone := sideOrbit_cone_zero_of_finSupp hW
  have hper_orb := sideOrbit_tail_periodic hper
  let K := W + T0 + L
  have hK_zero : forall q r, r < L ->
      sideOrbit D N K (T0 + r + q * L) = false ∧ sideOrbit D N (K + 1) (T0 + r + q * L) = false := by
    intro q
    induction q with
    | zero =>
        intro r hr
        simp only [Nat.zero_mul, Nat.add_zero]
        exact ⟨hcone (T0 + r) K (by dsimp [K]; omega), hcone (T0 + r) (K + 1) (by dsimp [K]; omega)⟩
    | succ q ih =>
        intro r hr
        rw [show T0 + r + (q + 1) * L = (T0 + r + q * L) + L by
          rw [Nat.succ_mul, ← Nat.add_assoc]]
        rw [hper_orb K _ (by omega), hper_orb (K + 1) _ (by omega)]
        exact ih r hr
  have hallK : forall t, T0 ≤ t -> sideOrbit D N K t = false ∧ sideOrbit D N (K + 1) t = false := by
    intro t ht
    let r := (t - T0) % L
    let q := (t - T0) / L
    have hr : r < L := Nat.mod_lt _ hL
    have heq : T0 + r + q * L = t := by
      have hdiv := Nat.div_add_mod (t - T0) L
      have hmc : q * L = L * q := Nat.mul_comm q L
      dsimp [r, q] at hmc ⊢; omega
    rw [← heq]
    exact hK_zero q r hr
  have hDN := (hvac K).mp hallK t_act ht_act
  rcases hact with hD | hN
  · rw [hDN.1] at hD; exact Bool.noConfusion hD
  · rw [hDN.2] at hN; exact Bool.noConfusion hN

/-! ### 4. Universal period-`2` temporal erasure in `3` steps and exact phase polynomial -/

/-- Exact closed-form Boolean phase reached at depth `3` by any `2`-periodic observer tail. -/
def periodTwoPhase3 (d0 d1 n0 n1 : Bool) : Bool :=
  (n0 && n1) || xor (!n0 && d0) (!n1 && d1)

/-- **Universal Period-`2` Temporal Erasure and Exact Phase Law (`period_two_erasure_and_phase_formula`):**
for every boundary pair `(D, N)` whose tail `t >= T0` has period `2`:
1. At depth `3`, `sideOrbit D N 3 t = periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1))`
   is strictly constant across all `t >= T0`;
2. Whenever `(D, N)` has at least one `true` bit on `[T0, T0 + 2)`, every column `d >= 3` is
   time-constant on `t >= T0` and strictly alternates in space (`sideOrbit D N (d + 1) t = !sideOrbit D N d t`). -/
theorem period_two_erasure_and_phase_formula (D N : Nat -> Bool) (T0 : Nat)
    (hper : forall t, T0 ≤ t -> D (t + 2) = D t ∧ N (t + 2) = N t) :
    (forall t, T0 ≤ t -> sideOrbit D N 3 t = periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1))) ∧
    ((D T0 || D (T0 + 1) || N T0 || N (T0 + 1)) = true ->
      forall d, 3 ≤ d -> forall t, T0 ≤ t ->
        sideOrbit D N d (t + 1) = sideOrbit D N d t ∧
        sideOrbit D N (d + 1) t = !sideOrbit D N d t) := by
  have hpo := sideOrbit_tail_periodic hper
  have hp0 : forall d, sideOrbit D N d (T0 + 2) = sideOrbit D N d T0 := fun d => hpo d T0 (Nat.le_refl _)
  have hbase3 : sideOrbit D N 3 T0 = periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) ∧
      sideOrbit D N 3 (T0 + 1) = periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) := by
    have e2_0 : sideOrbit D N 2 T0 = xor (N (T0 + 1)) (N T0 || D T0) := rfl
    have e2_1 : sideOrbit D N 2 (T0 + 1) = xor (N T0) (N (T0 + 1) || D (T0 + 1)) := by
      change xor (sideOrbit D N 1 (T0 + 2)) _ = _; rw [hp0 1]; rfl
    have e2_2 : sideOrbit D N 2 (T0 + 2) = sideOrbit D N 2 T0 := hp0 2
    have e3_0 : sideOrbit D N 3 T0 = xor (sideOrbit D N 2 (T0 + 1)) (sideOrbit D N 2 T0 || N T0) := rfl
    have e3_1 : sideOrbit D N 3 (T0 + 1) = xor (sideOrbit D N 2 (T0 + 2)) (sideOrbit D N 2 (T0 + 1) || N (T0 + 1)) := rfl
    rw [e3_0, e3_1, e2_2, e2_1, e2_0]
    unfold periodTwoPhase3
    cases D T0 <;> cases D (T0 + 1) <;> cases N T0 <;> cases N (T0 + 1) <;> decide
  have hall3 : forall t, T0 ≤ t ->
      sideOrbit D N 3 t = periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) := by
    intro t ht
    have hmod : forall q r, r < 2 ->
        sideOrbit D N 3 (T0 + r + q * 2) = periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) := by
      intro q
      induction q with
      | zero =>
          intro r hr
          rcases r with _ | _ | r
          · simpa using hbase3.1
          · simpa using hbase3.2
          · omega
      | succ q ih =>
          intro r hr
          rw [show T0 + r + (q + 1) * 2 = (T0 + r + q * 2) + 2 by omega,
              hpo 3 _ (by omega)]
          exact ih r hr
    have heq : T0 + (t - T0) % 2 + ((t - T0) / 2) * 2 = t := by
      have hd := Nat.div_add_mod (t - T0) 2; omega
    rw [← heq]
    exact hmod ((t - T0) / 2) ((t - T0) % 2) (Nat.mod_lt _ (by decide))
  refine ⟨hall3, fun hact => ?_⟩
  have hbase4 : sideOrbit D N 4 T0 = !periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) ∧
      sideOrbit D N 4 (T0 + 1) = !periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) := by
    have e2_0 : sideOrbit D N 2 T0 = xor (N (T0 + 1)) (N T0 || D T0) := rfl
    have e2_1 : sideOrbit D N 2 (T0 + 1) = xor (N T0) (N (T0 + 1) || D (T0 + 1)) := by
      change xor (sideOrbit D N 1 (T0 + 2)) _ = _; rw [hp0 1]; rfl
    have e4_0 : sideOrbit D N 4 T0 =
        xor (sideOrbit D N 3 (T0 + 1)) (sideOrbit D N 3 T0 || sideOrbit D N 2 T0) := rfl
    have e4_1 : sideOrbit D N 4 (T0 + 1) =
        xor (sideOrbit D N 3 (T0 + 2)) (sideOrbit D N 3 (T0 + 1) || sideOrbit D N 2 (T0 + 1)) := rfl
    rw [e4_0, e4_1, hp0 3, hbase3.1, hbase3.2, e2_0, e2_1]
    unfold periodTwoPhase3
    revert hact
    cases D T0 <;> cases D (T0 + 1) <;> cases N T0 <;> cases N (T0 + 1) <;> decide
  have hall4 : forall t, T0 ≤ t ->
      sideOrbit D N 4 t = !periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) := by
    intro t ht
    have hmod : forall q r, r < 2 ->
        sideOrbit D N 4 (T0 + r + q * 2) = !periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) := by
      intro q
      induction q with
      | zero =>
          intro r hr
          rcases r with _ | _ | r
          · simpa using hbase4.1
          · simpa using hbase4.2
          · omega
      | succ q ih =>
          intro r hr
          rw [show T0 + r + (q + 1) * 2 = (T0 + r + q * 2) + 2 by omega,
              hpo 4 _ (by omega)]
          exact ih r hr
    have heq : T0 + (t - T0) % 2 + ((t - T0) / 2) * 2 = t := by
      have hd := Nat.div_add_mod (t - T0) 2; omega
    rw [← heq]
    exact hmod ((t - T0) / 2) ((t - T0) % 2) (Nat.mod_lt _ (by decide))
  have hind : forall m, (forall t, T0 ≤ t -> sideOrbit D N (3 + m) t =
        xor (periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1))) (decide (m % 2 = 1))) ∧
      (forall t, T0 ≤ t -> sideOrbit D N (3 + m + 1) t =
        !xor (periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1))) (decide (m % 2 = 1))) := by
    intro m
    induction m with
    | zero =>
        simp only [Nat.add_zero, show (0 % 2 = 1) = False by decide, decide_false, Bool.xor_false]
        exact ⟨hall3, hall4⟩
    | succ m ih =>
        refine ⟨ fun t ht => ?_, fun t ht => ?_ ⟩
        · rw [show 3 + (m + 1) = 3 + m + 1 by omega, ih.2 t ht]
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm
          · have hm1 : (m + 1) % 2 = 1 := by omega
            rw [hm, hm1]; cases periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) <;> rfl
          · have hm1 : (m + 1) % 2 = 0 := by omega
            rw [hm, hm1]; cases periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) <;> rfl
        · rw [show 3 + (m + 1) + 1 = (3 + m) + 2 by omega]
          change xor (sideOrbit D N (3 + m + 1) (t + 1))
              (sideOrbit D N (3 + m + 1) t || sideOrbit D N (3 + m) t) = _
          rw [ih.2 (t + 1) (by omega), ih.2 t ht, ih.1 t ht]
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm
          · have hm1 : (m + 1) % 2 = 1 := by omega
            rw [hm, hm1]; cases periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) <;> rfl
          · have hm1 : (m + 1) % 2 = 0 := by omega
            rw [hm, hm1]; cases periodTwoPhase3 (D T0) (D (T0 + 1)) (N T0) (N (T0 + 1)) <;> rfl
  intro d hd t ht
  obtain ⟨m, rfl⟩ : exists m, d = 3 + m := ⟨d - 3, by omega⟩
  have hm0 := (hind m).1 t ht
  have hm0s := (hind m).1 (t + 1) (by omega)
  have hm1 := (hind m).2 t ht
  rw [hm0s, hm0, hm1]
  exact ⟨rfl, rfl⟩

/-! ### 5. Universal spatial attractor return laws on period-`3` and period-`4` observer tails -/

private abbrev Vec3 := Bool × Bool × Bool

private def stepVec3 (a b : Vec3) : Vec3 :=
  (xor b.2.1 (b.1 || a.1), xor b.2.2 (b.2.1 || a.2.1), xor b.1 (b.2.2 || a.2.2))

private def iterVec3 : Nat -> Vec3 × Vec3 -> Vec3 × Vec3
  | 0, p => p
  | n + 1, p => iterVec3 n (p.2, stepVec3 p.1 p.2)

private theorem iterVec3_add (m n : Nat) (p : Vec3 × Vec3) :
    iterVec3 (m + n) p = iterVec3 m (iterVec3 n p) := by
  induction n generalizing p with
  | zero => simp [iterVec3]
  | succ n ih => rw [Nat.add_succ]; simp only [iterVec3]; exact ih _

private theorem iterVec3_return_table :
    forall a0 a1 a2 b0 b1 b2 : Bool,
      iterVec3 14 ((a0, a1, a2), (b0, b1, b2)) = iterVec3 2 ((a0, a1, a2), (b0, b1, b2)) := by
  decide +kernel

private theorem sideOrbit_eq_iterVec3 {D N : Nat -> Bool} {T0 : Nat}
    (hper : forall t, T0 ≤ t -> D (t + 3) = D t ∧ N (t + 3) = N t) :
    forall d,
      ((sideOrbit D N d T0, sideOrbit D N d (T0 + 1), sideOrbit D N d (T0 + 2)),
       (sideOrbit D N (d + 1) T0, sideOrbit D N (d + 1) (T0 + 1), sideOrbit D N (d + 1) (T0 + 2))) =
      iterVec3 d ((D T0, D (T0 + 1), D (T0 + 2)), (N T0, N (T0 + 1), N (T0 + 2))) := by
  have hpo := sideOrbit_tail_periodic hper
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
      have hstep : iterVec3 (d + 1) ((D T0, D (T0 + 1), D (T0 + 2)), (N T0, N (T0 + 1), N (T0 + 2))) =
          iterVec3 1 (iterVec3 d ((D T0, D (T0 + 1), D (T0 + 2)), (N T0, N (T0 + 1), N (T0 + 2)))) := by
        rw [Nat.add_comm d 1, iterVec3_add 1 d]
      rw [hstep, ← ih]
      simp only [iterVec3, stepVec3]
      have h3 : sideOrbit D N (d + 1) (T0 + 3) = sideOrbit D N (d + 1) T0 := hpo (d + 1) T0 (Nat.le_refl _)
      change ((sideOrbit D N (d + 1) T0, sideOrbit D N (d + 1) (T0 + 1), sideOrbit D N (d + 1) (T0 + 2)),
        (xor (sideOrbit D N (d + 1) (T0 + 1)) (sideOrbit D N (d + 1) T0 || sideOrbit D N d T0),
         xor (sideOrbit D N (d + 1) (T0 + 2)) (sideOrbit D N (d + 1) (T0 + 1) || sideOrbit D N d (T0 + 1)),
         xor (sideOrbit D N (d + 1) (T0 + 3)) (sideOrbit D N (d + 1) (T0 + 2) || sideOrbit D N d (T0 + 2)))) = _
      rw [h3]

/-- **Universal Period-`3` Spatial Attractor Return Law (`period_three_attractor_return_and_sharp`):**
for every boundary pair `(D, N)` whose tail `t >= T0` has period `3`, `sideOrbit D N` is
`12`-periodic in space from depth `d = 2` onward (`sideOrbit D N (d + 12) t = sideOrbit D N d t`);
moreover depth `2` is sharp (`(D, N) = (t % 3 = 0, false)` differs between `d = 1` and `d = 13`). -/
theorem period_three_attractor_return_and_sharp :
    (forall (D N : Nat -> Bool) (T0 : Nat),
      (forall t, T0 ≤ t -> D (t + 3) = D t ∧ N (t + 3) = N t) ->
      forall d, 2 ≤ d -> forall t, T0 ≤ t -> sideOrbit D N (d + 12) t = sideOrbit D N d t) ∧
    sideOrbit (fun t => decide (t % 3 = 0)) (fun _ => false) 13 0 ≠
      sideOrbit (fun t => decide (t % 3 = 0)) (fun _ => false) 1 0 := by
  refine ⟨?_, ?_⟩
  · intro D N T0 hper d hd t ht
    have hpo := sideOrbit_tail_periodic hper
    obtain ⟨m, rfl⟩ : exists m, d = m + 2 := ⟨d - 2, by omega⟩
    let p0 : Vec3 × Vec3 := ((D T0, D (T0 + 1), D (T0 + 2)), (N T0, N (T0 + 1), N (T0 + 2)))
    have hvec : iterVec3 (m + 2 + 12) p0 = iterVec3 (m + 2) p0 := by
      rw [show m + 2 + 12 = m + 14 by omega, iterVec3_add m 14, iterVec3_add m 2,
          iterVec3_return_table (D T0) (D (T0 + 1)) (D (T0 + 2)) (N T0) (N (T0 + 1)) (N (T0 + 2))]
    have hsL := sideOrbit_eq_iterVec3 hper (m + 2 + 12)
    have hsR := sideOrbit_eq_iterVec3 hper (m + 2)
    rw [hvec, ← hsR] at hsL
    have c0 : sideOrbit D N (m + 2 + 12) T0 = sideOrbit D N (m + 2) T0 := congrArg (fun p => p.1.1) hsL
    have c1 : sideOrbit D N (m + 2 + 12) (T0 + 1) = sideOrbit D N (m + 2) (T0 + 1) := congrArg (fun p => p.1.2.1) hsL
    have c2 : sideOrbit D N (m + 2 + 12) (T0 + 2) = sideOrbit D N (m + 2) (T0 + 2) := congrArg (fun p => p.1.2.2) hsL
    have hmod : forall q r, r < 3 ->
        sideOrbit D N (m + 2 + 12) (T0 + r + q * 3) = sideOrbit D N (m + 2) (T0 + r + q * 3) := by
      intro q
      induction q with
      | zero =>
          intro r hr
          rcases r with _ | _ | _ | r
          · simpa using c0
          · simpa using c1
          · simpa using c2
          · omega
      | succ q ih =>
          intro r hr
          rw [show T0 + r + (q + 1) * 3 = (T0 + r + q * 3) + 3 by omega,
              hpo (m + 2 + 12) _ (by omega), hpo (m + 2) _ (by omega)]
          exact ih r hr
    have heq : T0 + (t - T0) % 3 + ((t - T0) / 3) * 3 = t := by
      have hdiv := Nat.div_add_mod (t - T0) 3; omega
    rw [← heq]
    exact hmod ((t - T0) / 3) ((t - T0) % 3) (Nat.mod_lt _ (by decide))
  · let D0 : Nat -> Bool := fun t => decide (t % 3 = 0)
    let N0 : Nat -> Bool := fun _ => false
    have hper0 : forall t, 0 ≤ t -> D0 (t + 3) = D0 t ∧ N0 (t + 3) = N0 t := fun t _ => by
      refine ⟨?_, rfl⟩; dsimp [D0]; rw [Nat.add_mod_right]
    have hs13 := sideOrbit_eq_iterVec3 (T0 := 0) hper0 13
    have hs1 := sideOrbit_eq_iterVec3 (T0 := 0) hper0 1
    intro heq
    have hv13 : (iterVec3 13 ((D0 0, D0 1, D0 2), (N0 0, N0 1, N0 2))).1.1 = true := by decide
    have hv1 : (iterVec3 1 ((D0 0, D0 1, D0 2), (N0 0, N0 1, N0 2))).1.1 = false := by decide
    have e13 : sideOrbit D0 N0 13 0 = (iterVec3 13 ((D0 0, D0 1, D0 2), (N0 0, N0 1, N0 2))).1.1 := by
      simpa using congrArg (fun p => p.1.1) hs13
    have e1 : sideOrbit D0 N0 1 0 = (iterVec3 1 ((D0 0, D0 1, D0 2), (N0 0, N0 1, N0 2))).1.1 := by
      simpa using congrArg (fun p => p.1.1) hs1
    rw [e13, e1, hv13, hv1] at heq
    exact Bool.noConfusion heq

private abbrev Vec4 := Bool × Bool × Bool × Bool

private def stepVec4 (a b : Vec4) : Vec4 :=
  (xor b.2.1 (b.1 || a.1),
   xor b.2.2.1 (b.2.1 || a.2.1),
   xor b.2.2.2 (b.2.2.1 || a.2.2.1),
   xor b.1 (b.2.2.2 || a.2.2.2))

private def iterVec4 : Nat -> Vec4 × Vec4 -> Vec4 × Vec4
  | 0, p => p
  | n + 1, p => iterVec4 n (p.2, stepVec4 p.1 p.2)

private theorem iterVec4_add (m n : Nat) (p : Vec4 × Vec4) :
    iterVec4 (m + n) p = iterVec4 m (iterVec4 n p) := by
  induction n generalizing p with
  | zero => simp [iterVec4]
  | succ n ih => rw [Nat.add_succ]; simp only [iterVec4]; exact ih _

private theorem iterVec4_return_table :
    forall a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      iterVec4 19 ((a0, a1, a2, a3), (b0, b1, b2, b3)) =
        iterVec4 5 ((a0, a1, a2, a3), (b0, b1, b2, b3)) := by
  decide +kernel

private theorem sideOrbit_eq_iterVec4 {D N : Nat -> Bool} {T0 : Nat}
    (hper : forall t, T0 ≤ t -> D (t + 4) = D t ∧ N (t + 4) = N t) :
    forall d,
      ((sideOrbit D N d T0, sideOrbit D N d (T0 + 1), sideOrbit D N d (T0 + 2), sideOrbit D N d (T0 + 3)),
       (sideOrbit D N (d + 1) T0, sideOrbit D N (d + 1) (T0 + 1), sideOrbit D N (d + 1) (T0 + 2), sideOrbit D N (d + 1) (T0 + 3))) =
      iterVec4 d ((D T0, D (T0 + 1), D (T0 + 2), D (T0 + 3)), (N T0, N (T0 + 1), N (T0 + 2), N (T0 + 3))) := by
  have hpo := sideOrbit_tail_periodic hper
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
      have hstep : iterVec4 (d + 1) ((D T0, D (T0 + 1), D (T0 + 2), D (T0 + 3)), (N T0, N (T0 + 1), N (T0 + 2), N (T0 + 3))) =
          iterVec4 1 (iterVec4 d ((D T0, D (T0 + 1), D (T0 + 2), D (T0 + 3)), (N T0, N (T0 + 1), N (T0 + 2), N (T0 + 3)))) := by
        rw [Nat.add_comm d 1, iterVec4_add 1 d]
      rw [hstep, ← ih]
      simp only [iterVec4, stepVec4]
      have h4 : sideOrbit D N (d + 1) (T0 + 4) = sideOrbit D N (d + 1) T0 := hpo (d + 1) T0 (Nat.le_refl _)
      change ((sideOrbit D N (d + 1) T0, sideOrbit D N (d + 1) (T0 + 1), sideOrbit D N (d + 1) (T0 + 2), sideOrbit D N (d + 1) (T0 + 3)),
        (xor (sideOrbit D N (d + 1) (T0 + 1)) (sideOrbit D N (d + 1) T0 || sideOrbit D N d T0),
         xor (sideOrbit D N (d + 1) (T0 + 2)) (sideOrbit D N (d + 1) (T0 + 1) || sideOrbit D N d (T0 + 1)),
         xor (sideOrbit D N (d + 1) (T0 + 3)) (sideOrbit D N (d + 1) (T0 + 2) || sideOrbit D N d (T0 + 2)),
         xor (sideOrbit D N (d + 1) (T0 + 4)) (sideOrbit D N (d + 1) (T0 + 3) || sideOrbit D N d (T0 + 3)))) = _
      rw [h4]

/-- **Universal Period-`4` Spatial Attractor Return Law (`period_four_attractor_return_and_sharp`):**
for every boundary pair `(D, N)` whose tail `t >= T0` has period `4`, `sideOrbit D N` is
`14`-periodic (`lcm(2, 7)`) in space from depth `d = 5` onward
(`sideOrbit D N (d + 14) t = sideOrbit D N d t`); moreover depth `5` is sharp (`(1, 12)`
differs between `d = 4` and `d = 18` at `r = 1`). -/
theorem period_four_attractor_return_and_sharp :
    (forall (D N : Nat -> Bool) (T0 : Nat),
      (forall t, T0 ≤ t -> D (t + 4) = D t ∧ N (t + 4) = N t) ->
      forall d, 5 ≤ d -> forall t, T0 ≤ t -> sideOrbit D N (d + 14) t = sideOrbit D N d t) ∧
    exists D0 N0 : Nat -> Bool,
      (forall t, D0 (t + 4) = D0 t ∧ N0 (t + 4) = N0 t) ∧
      (exists r, r < 4 ∧ sideOrbit D0 N0 18 r ≠ sideOrbit D0 N0 4 r) := by
  refine ⟨?_, ?_⟩
  · intro D N T0 hper d hd t ht
    have hpo := sideOrbit_tail_periodic hper
    obtain ⟨m, rfl⟩ : exists m, d = m + 5 := ⟨d - 5, by omega⟩
    let p0 : Vec4 × Vec4 :=
      ((D T0, D (T0 + 1), D (T0 + 2), D (T0 + 3)), (N T0, N (T0 + 1), N (T0 + 2), N (T0 + 3)))
    have hvec : iterVec4 (m + 5 + 14) p0 = iterVec4 (m + 5) p0 := by
      rw [show m + 5 + 14 = m + 19 by omega, iterVec4_add m 19, iterVec4_add m 5,
          iterVec4_return_table (D T0) (D (T0 + 1)) (D (T0 + 2)) (D (T0 + 3))
            (N T0) (N (T0 + 1)) (N (T0 + 2)) (N (T0 + 3))]
    have hsL := sideOrbit_eq_iterVec4 hper (m + 5 + 14)
    have hsR := sideOrbit_eq_iterVec4 hper (m + 5)
    rw [hvec, ← hsR] at hsL
    have c0 : sideOrbit D N (m + 5 + 14) T0 = sideOrbit D N (m + 5) T0 := congrArg (fun p => p.1.1) hsL
    have c1 : sideOrbit D N (m + 5 + 14) (T0 + 1) = sideOrbit D N (m + 5) (T0 + 1) := congrArg (fun p => p.1.2.1) hsL
    have c2 : sideOrbit D N (m + 5 + 14) (T0 + 2) = sideOrbit D N (m + 5) (T0 + 2) := congrArg (fun p => p.1.2.2.1) hsL
    have c3 : sideOrbit D N (m + 5 + 14) (T0 + 3) = sideOrbit D N (m + 5) (T0 + 3) := congrArg (fun p => p.1.2.2.2) hsL
    have hmod : forall q r, r < 4 ->
        sideOrbit D N (m + 5 + 14) (T0 + r + q * 4) = sideOrbit D N (m + 5) (T0 + r + q * 4) := by
      intro q
      induction q with
      | zero =>
          intro r hr
          rcases r with _ | _ | _ | _ | r
          · simpa using c0
          · simpa using c1
          · simpa using c2
          · simpa using c3
          · omega
      | succ q ih =>
          intro r hr
          rw [show T0 + r + (q + 1) * 4 = (T0 + r + q * 4) + 4 by omega,
              hpo (m + 5 + 14) _ (by omega), hpo (m + 5) _ (by omega)]
          exact ih r hr
    have heq : T0 + (t - T0) % 4 + ((t - T0) / 4) * 4 = t := by
      have hdiv := Nat.div_add_mod (t - T0) 4; omega
    rw [← heq]
    exact hmod ((t - T0) / 4) ((t - T0) % 4) (Nat.mod_lt _ (by decide))
  · let D0 : Nat -> Bool := fun t => decide (t % 4 = 0)
    let N0 : Nat -> Bool := fun t => decide (t % 4 = 2 ∨ t % 4 = 3)
    have hper0 : forall t, 0 ≤ t -> D0 (t + 4) = D0 t ∧ N0 (t + 4) = N0 t := fun t _ => by
      refine ⟨?_, ?_⟩
      · dsimp [D0]; rw [Nat.add_mod_right]
      · dsimp [N0]; rw [Nat.add_mod_right]
    refine ⟨D0, N0, fun t => hper0 t (Nat.zero_le _), ?_⟩
    have hs18 := sideOrbit_eq_iterVec4 (T0 := 0) hper0 18
    have hs4 := sideOrbit_eq_iterVec4 (T0 := 0) hper0 4
    refine ⟨1, by decide, ?_⟩
    intro heq
    have e18 : sideOrbit D0 N0 18 1 = (iterVec4 18 ((D0 0, D0 1, D0 2, D0 3), (N0 0, N0 1, N0 2, N0 3))).1.2.1 := by
      simpa using congrArg (fun p => p.1.2.1) hs18
    have e4 : sideOrbit D0 N0 4 1 = (iterVec4 4 ((D0 0, D0 1, D0 2, D0 3), (N0 0, N0 1, N0 2, N0 3))).1.2.1 := by
      simpa using congrArg (fun p => p.1.2.1) hs4
    have hdiff : (iterVec4 18 ((D0 0, D0 1, D0 2, D0 3), (N0 0, N0 1, N0 2, N0 3))).1.2.1 ≠
        (iterVec4 4 ((D0 0, D0 1, D0 2, D0 3), (N0 0, N0 1, N0 2, N0 3))).1.2.1 := by decide
    exact hdiff (e18.symm.trans (heq.trans e4))

end Ruliology.CellularAutomata.Rule30SidewaysAttractors
