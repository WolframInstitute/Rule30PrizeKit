module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30LocalConservation

/-!
# Integer local conservation for every positive Rule 30 iterate

`Rule30LocalConservation` classifies the integer densities conserved by exactly four Rule 30
steps. This module proves the same classification for every number of steps `S ≥ 1` and every
positive window width `m`.

For an input word `X` of length `m + 2S`, `Iterate.image S X` is exactly `S` shrinking Rule 30
updates of `X` (`Iterate.image_eq_iterate`), and `Word.crop S m X` is the old `m`-cell window at
offset `S`. `CyclicConserved S m h` says that the sum of `h (image S X) - h (crop S m X)` vanishes
along every closed walk of overlapping input windows; `LocalConserved S m h p` is the same
balance with an explicitly supplied local current `p`.

* `iterate_cyclic_conserved_iff_shift_coboundary`: for every `S ≥ 1` and `m ≥ 1`,
  `CyclicConserved S m h` holds iff `h v = c + B v.tail - B v.dropLast` for some integer `c`,
  some `B`, and every word `v` of length `m`.
* `iterate_local_conserved_iff_shift_coboundary`: the local-current form has the same
  classification.
* `four_step_image_eq`, `four_step_cyclic_iff`, `four_step_local_iff`: at `S = 4` the image and
  both conservation notions coincide with those of `Rule30LocalConservation`.

The proof follows the four-step one with `2S` extra input cells: constructive preimages with
`2S` trailing white cells, the two universal identities `q_S(a, x) = a xor q_S(false, x)` and
`q_S(a, 0^(2S-1), b) = a xor b`, zero mixed endpoint difference, a gauge that shortens the
density while keeping it conserved, induction down to one cell, and a closed-walk gradient that
supplies the local current.

The Lean theorems are stated over the integers. They make no claim about invariants that are
not additive, and they do not settle a Rule 30 Prize problem.
Additive conserved quantities of cellular automata have a substantial literature; no novelty is
claimed for the method.

References:
* T. Hattori and S. Takesue, Additive conserved quantities in discrete-time lattice dynamical
  systems, Physica D 49 (1991), 295-322. https://doi.org/10.1016/0167-2789(91)90150-8
* S. Takesue, Staggered Invariants in Cellular Automata, Complex Systems 9 (1995), 149-168.
* J. Kari and S. Taati, Statistical Mechanics of Surjective Cellular Automata.
  https://arxiv.org/abs/1311.2319
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30IterateConservation

open Ruliology.CellularAutomata

/-! ## S-step image and the two universal `q_S` identities -/
namespace Iterate

def shrink : List Bool → List Bool
  | a::b::c::xs => Rule30Jen.rule a b c :: shrink (b::c::xs)
  | _ => []

def iterate : Nat → List Bool → List Bool
  | 0, xs => xs
  | n+1, xs => iterate n (shrink xs)

theorem shrink_length (xs : List Bool) : (shrink xs).length = xs.length - 2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      cases xs with
      | nil => rfl
      | cons c xs =>
        change (shrink (b::c::xs)).length + 1 = (xs.length + 3) - 2
        have hh : (shrink (b::c::xs)).length = xs.length := by simpa using ih
        rw [hh]; omega

theorem iterate_length (S : Nat) (xs : List Bool) :
    (iterate S xs).length = xs.length - 2 * S := by
  induction S generalizing xs with
  | zero => simp [iterate]
  | succ S ih =>
    simp only [iterate, Nat.mul_succ]
    have h := shrink_length xs
    rw [ih, h]; omega

theorem rule_left (a b c : Bool) :
    Rule30Jen.rule a b c = xor a (Rule30Jen.rule false b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- After one shrink, apply IH to both `xor a r` and `r` to recover left-linearity. -/
theorem iterate_head_left (S : Nat) (a : Bool) (xs : List Bool)
    (hx : 2 * S ≤ xs.length) :
    (iterate S (a :: xs)).headD false =
      xor a ((iterate S (false :: xs)).headD false) := by
  induction S generalizing a xs with
  | zero =>
    simp only [iterate]
    cases a <;> rfl
  | succ S ih =>
    have ⟨b, xs1, hb⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by omega : 0 < xs.length))
    subst hb
    have ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by simp at hx; omega : 0 < xs1.length))
    subst hc
    simp only [iterate, shrink]
    have hys : 2 * S ≤ (shrink (b :: c :: rest)).length := by
      have hlen := shrink_length (b :: c :: rest)
      have hrest : (shrink (b :: c :: rest)).length = rest.length := by
        simpa [List.length_cons] using hlen
      rw [hrest]; simp only [List.length_cons] at hx; omega
    have hr := rule_left a b c
    rw [hr]
    have h1 := ih (xor a (Rule30Jen.rule false b c)) (shrink (b :: c :: rest)) hys
    have h2 := ih (Rule30Jen.rule false b c) (shrink (b :: c :: rest)) hys
    rw [h1, h2]
    cases a <;> cases (Rule30Jen.rule false b c : Bool) <;>
      cases ((iterate S (false :: shrink (b :: c :: rest))).headD false) <;> rfl

def qS (S : Nat) (a : Bool) (xs : List Bool) : Bool :=
  (iterate S (a :: xs)).headD false

theorem qS_left (S : Nat) (a : Bool) (xs : List Bool) (hx : 2 * S ≤ xs.length) :
    qS S a xs = xor a (qS S false xs) :=
  iterate_head_left S a xs hx

theorem shrink_white_suffix (k : Nat) (hk : 2 ≤ k) (b : Bool) :
    shrink (List.replicate k false ++ [b]) =
      List.replicate (k - 2) false ++ [b] := by
  match k, hk with
  | 0, h => omega
  | 1, h => omega
  | k + 2, _ =>
    induction k with
    | zero =>
      simp [List.replicate, shrink, Rule30Jen.rule]
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, shrink]
      have hr : Rule30Jen.rule false false false = false := rfl
      rw [hr]
      have hshape : false :: false :: (List.replicate k false ++ [b]) =
          List.replicate (k + 2) false ++ [b] := by
        simp [List.replicate_succ]
      rw [hshape, ih (by omega)]
      simp [List.replicate_succ]

theorem shrink_white_cone (k : Nat) (hk : 2 ≤ k) (a b : Bool) :
    shrink (a :: List.replicate k false ++ [b]) =
      a :: List.replicate (k - 2) false ++ [b] := by
  match k, hk with
  | 0, h => omega
  | 1, h => omega
  | k + 2, _ =>
    simp only [List.replicate_succ, List.cons_append, shrink]
    have h0 : Rule30Jen.rule a false false = a := by cases a <;> rfl
    rw [h0]
    have hshape : false :: false :: (List.replicate k false ++ [b]) =
        List.replicate (k + 2) false ++ [b] := by
      simp [List.replicate_succ]
    rw [hshape, shrink_white_suffix (k + 2) (by omega) b]

theorem iterate_white_cone (S : Nat) (hS : 0 < S) (a b : Bool) :
    iterate S (a :: List.replicate (2 * S - 1) false ++ [b]) = [xor a b] := by
  induction S with
  | zero => omega
  | succ S ih =>
    by_cases hz : S = 0
    · subst S
      change shrink [a, false, b] = [xor a b]
      simp [shrink, Rule30Jen.rule]
    · have hS' : 0 < S := by omega
      have heq : 2 * (S + 1) - 1 = 2 * S + 1 := by omega
      simp only [iterate, heq]
      have hs := shrink_white_cone (2 * S + 1) (by omega) a b
      have hsub : (2 * S + 1) - 2 = 2 * S - 1 := by omega
      rw [hs]
      simp only [hsub]
      exact ih hS'

theorem qS_right_zero (S : Nat) (hS : 0 < S) (a b : Bool) :
    qS S a (List.replicate (2 * S - 1) false ++ [b]) = xor a b := by
  unfold qS
  change (iterate S (a :: List.replicate (2 * S - 1) false ++ [b])).headD false = xor a b
  rw [iterate_white_cone S hS a b]
  rfl

theorem shrink_take (n : Nat) (w : List Bool) (hn : n + 2 ≤ w.length) :
    (shrink w).take n = shrink (w.take (n + 2)) := by
  induction n generalizing w with
  | zero =>
    simp only [List.take_zero]
    match w with
    | [] | [_] => rfl
    | _::_::_ => simp [List.take, shrink]
  | succ n ih =>
    have ⟨a, w1, ha⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by omega : 0 < w.length))
    subst ha
    have ⟨b, w2, hb⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by simp at hn; omega : 0 < w1.length))
    subst hb
    have ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by simp at hn; omega : 0 < w2.length))
    subst hc
    simp only [shrink, List.take]
    exact congrArg (fun t => Rule30Jen.rule a b c :: t)
      (ih (b :: c :: rest) (by simp at hn ⊢; omega))

/-- Head of `iterate S` depends only on a prefix of length `2S+1`. -/
theorem iterate_head_take (S : Nat) (w : List Bool) (hw : 2 * S + 1 ≤ w.length) :
    (iterate S w).headD false = (iterate S (w.take (2 * S + 1))).headD false := by
  induction S generalizing w with
  | zero =>
    cases w with
    | nil => simp at hw
    | cons x xs => simp [iterate, List.take]
  | succ S ih =>
    have ⟨x, w1, hx⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by omega : 0 < w.length))
    subst hx
    have ⟨y, w2, hy⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by simp at hw; omega : 0 < w1.length))
    subst hy
    have ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by simp at hw; omega : 0 < w2.length))
    subst hz
    -- LHS: iterate (S+1) w = iterate S (rule :: shrink (y::z::zs))
    simp only [iterate, shrink]
    have hw' : 2 * S + 1 ≤ (Rule30Jen.rule x y z :: shrink (y :: z :: zs)).length := by
      have hrest : (shrink (y :: z :: zs)).length = zs.length := by
        simpa [List.length_cons] using shrink_length (y :: z :: zs)
      simp only [List.length_cons, hrest] at hw ⊢; omega
    have hsk : (shrink (y :: z :: zs)).take (2 * S) =
        shrink ((y :: z :: zs).take (2 * S + 2)) :=
      shrink_take (2 * S) (y :: z :: zs) (by simp only [List.length_cons] at hw ⊢; omega)
    -- IH shortens LHS to a `take (2S+1)` of `rule :: shrink …`
    rw [ih _ hw']
    have htr : (Rule30Jen.rule x y z :: shrink (y :: z :: zs)).take (2 * S + 1) =
        Rule30Jen.rule x y z :: (shrink (y :: z :: zs)).take (2 * S) := rfl
    rw [htr, hsk]
    -- RHS uses `2*(S+1)+1`, not defeq to `2*S+3` under Nat mul.
    have htw : (x :: y :: z :: zs).take (2 * (S + 1) + 1) =
        x :: y :: z :: zs.take (2 * S) := by
      change (x :: y :: z :: zs).take (2 * S + 2 + 1) =
        x :: y :: z :: zs.take (2 * S)
      rfl
    have htw2 : (y :: z :: zs).take (2 * S + 2) = y :: z :: zs.take (2 * S) := rfl
    rw [htw, htw2]
    rfl

theorem iterate_head_prefix (S : Nat) (u v : List Bool) (hu : 2 * S + 1 ≤ u.length) :
    (iterate S (u ++ v)).headD false = (iterate S u).headD false := by
  have h1 : (iterate S (u ++ v)).headD false =
      (iterate S ((u ++ v).take (2 * S + 1))).headD false :=
    iterate_head_take S (u ++ v) (by simp; omega)
  have h2 : (iterate S u).headD false =
      (iterate S (u.take (2 * S + 1))).headD false :=
    iterate_head_take S u hu
  have htake : (u ++ v).take (2 * S + 1) = u.take (2 * S + 1) :=
    List.take_append_of_le_length hu
  rw [h1, h2, htake]

theorem qS_append (S : Nat) (a b : Bool) (xs : List Bool) (hx : 2 * S ≤ xs.length) :
    qS S a (xs ++ [b]) = qS S a xs := by
  unfold qS
  exact iterate_head_prefix S (a :: xs) [b] (by simp; omega)

def image (S : Nat) : List Bool → List Bool
  | [] => []
  | a::xs => if 2 * S ≤ xs.length then qS S a xs :: image S xs else []

def preimage (S : Nat) : List Bool → List Bool
  | [] => List.replicate (2 * S) false
  | b::xs =>
    let tail := preimage S xs
    xor b (qS S false tail) :: tail

theorem preimage_length (S : Nat) (xs : List Bool) :
    (preimage S xs).length = xs.length + 2 * S := by
  induction xs with
  | nil => simp [preimage]
  | cons b xs ih => simp [preimage, ih]; omega

theorem image_preimage (S : Nat) (hS : 0 < S) (xs : List Bool) :
    image S (preimage S xs) = xs := by
  induction xs with
  | nil =>
    simp only [preimage]
    obtain ⟨k, hk⟩ : ∃ k, 2 * S = k + 1 := ⟨2 * S - 1, by omega⟩
    have h : ¬ (k + 1 ≤ k) := by omega
    simp only [hk, List.replicate_succ, image, List.length_replicate, ite_eq_right h]
  | cons b xs ih =>
    have hp : 2 * S ≤ (preimage S xs).length := by
      rw [preimage_length]; omega
    have hq : qS S (xor b (qS S false (preimage S xs))) (preimage S xs) = b := by
      rw [qS_left S _ _ hp]
      cases b <;> cases qS S false (preimage S xs) <;> rfl
    simp only [preimage, image, ite_eq_left hp, hq, ih]

theorem preimage_suffix (S : Nat) (xs : List Bool) :
    ∃ u, preimage S xs = u ++ List.replicate (2 * S) false := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons b xs ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨xor b (qS S false (preimage S xs)) :: u,
      by simp only [preimage, hu, List.cons_append]⟩

theorem image_white_suffix (S : Nat) (hS : 0 < S) (u : List Bool) (b : Bool) :
    image S (u ++ List.replicate (2 * S) false ++ [b]) =
      image S (u ++ List.replicate (2 * S) false) ++ [b] := by
  induction u with
  | nil =>
    have hrep : List.replicate (2 * S) false =
        false :: List.replicate (2 * S - 1) false := by
      obtain ⟨k, hk⟩ : ∃ k, 2 * S = k + 1 := ⟨2 * S - 1, by omega⟩
      simp only [hk, List.replicate_succ, Nat.add_sub_cancel]
    simp only [List.nil_append]
    have hx : 2 * S ≤ (List.replicate (2 * S - 1) false ++ [b]).length := by
      simp; omega
    have hy : ¬ (2 * S ≤ (List.replicate (2 * S - 1) false).length) := by
      simp; omega
    -- LHS
    have hL : image S (List.replicate (2 * S) false ++ [b]) = [b] := by
      rw [hrep, List.cons_append, image, ite_eq_left hx]
      have hq : qS S false (List.replicate (2 * S - 1) false ++ [b]) = b := by
        simpa using qS_right_zero S hS false b
      have him : image S (List.replicate (2 * S - 1) false ++ [b]) = [] := by
        cases mid : List.replicate (2 * S - 1) false with
        | nil =>
          have : 2 * S - 1 = 0 := by
            simpa [List.length_replicate] using congrArg List.length mid
          omega
        | cons c cs =>
          rw [List.cons_append, image]
          have hlen : cs.length + 1 = 2 * S - 1 := by
            have := congrArg List.length mid
            simp [List.length_cons, List.length_replicate] at this
            omega
          have hc : ¬ (2 * S ≤ (cs ++ [b]).length) := by simp; omega
          rw [ite_eq_right hc]
      simp [hq, him]
    have hR : image S (List.replicate (2 * S) false) = [] := by
      rw [hrep, image, ite_eq_right hy]
    simpa [hR] using hL
  | cons a u ih =>
    have hx : 2 * S ≤ (u ++ List.replicate (2 * S) false).length := by
      simp [List.length_append, List.length_replicate]
    have hy : 2 * S ≤ (u ++ List.replicate (2 * S) false ++ [b]).length := by
      simp [List.length_append, List.length_replicate]; omega
    simp only [List.cons_append, image, ite_eq_left hx, ite_eq_left hy]
    rw [qS_append S a b _ hx, ih]

theorem image_rectangle (S : Nat) (hS : 0 < S) (a b : Bool) (ys : List Bool) :
    image S (a :: (preimage S ys ++ [b])) =
      xor a (qS S false (preimage S ys)) :: (ys ++ [b]) := by
  obtain ⟨u, hu⟩ := preimage_suffix S ys
  have hs := image_white_suffix S hS (a :: u) b
  simp only [List.cons_append, ← hu] at hs
  rw [hs]
  have hp : 2 * S ≤ (preimage S ys).length := by rw [preimage_length]; omega
  simp only [image, ite_eq_left hp, image_preimage S hS]
  exact congrArg (fun z => z :: (ys ++ [b])) (qS_left S a (preimage S ys) hp)

/-- Local conservation: input length `m+2S`, density window `m`, potential on `m+2S-1`. -/
def Conserved (S m : Nat) (h p : List Bool → Int) : Prop :=
  ∀ mid : List Bool, mid.length = m + 2 * S - 2 → ∀ a b : Bool,
    h (image S (a :: (mid ++ [b]))) =
      h ((mid.drop (S - 1)).take m) + p (a :: mid) - p (mid ++ [b])

theorem conserved_rectangle (S : Nat) (hS : 0 < S) (ys : List Bool)
    (h p : List Bool → Int)
    (hc : Conserved S (ys.length + 2) h p) :
    h (false :: (ys ++ [false])) + h (true :: (ys ++ [true])) =
      h (false :: (ys ++ [true])) + h (true :: (ys ++ [false])) := by
  have hl : (preimage S ys).length = ys.length + 2 + 2 * S - 2 := by
    rw [preimage_length]; omega
  have h00 := hc (preimage S ys) hl false false
  have h01 := hc (preimage S ys) hl false true
  have h10 := hc (preimage S ys) hl true false
  have h11 := hc (preimage S ys) hl true true
  rw [image_rectangle S hS] at h00 h01 h10 h11
  cases hh : qS S false (preimage S ys) <;> simp only [hh] at h00 h01 h10 h11 <;>
    change _ at h00 h01 h10 h11 <;> simp only [Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true] at h00 h01 h10 h11 <;> omega

def potential (h : List Bool → Int) (u : List Bool) : Int := h (false :: u)

def shorter (h : List Bool → Int) (u : List Bool) : Int :=
  h (u ++ [false]) - h (false :: (u.tail ++ [false])) + h (false :: u)

theorem shorten_density (S : Nat) (hS : 0 < S) (ys : List Bool)
    (h p : List Bool → Int) (hc : Conserved S (ys.length + 2) h p) (a b : Bool) :
    h (a :: (ys ++ [b])) =
      shorter h (a :: ys) + potential h (ys ++ [b]) - potential h (a :: ys) := by
  have hr := conserved_rectangle S hS ys h p hc
  unfold shorter potential
  simp only [List.cons_append, List.tail_cons]
  cases a <;> cases b <;> omega


theorem shrink_tail (ys : List Bool) : (shrink ys).tail = shrink ys.tail := by
  match ys with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => rfl

theorem iterate_tail (S : Nat) (ys : List Bool) :
    (iterate S ys).tail = iterate S ys.tail := by
  induction S generalizing ys with
  | zero => rfl
  | succ S ih =>
    change (iterate S (shrink ys)).tail = iterate S (shrink ys.tail)
    rw [ih, shrink_tail]

/-- The sliding image is exactly `S` shrinking Rule 30 updates of the whole input word. -/
theorem image_eq_iterate (S : Nat) (xs : List Bool) : image S xs = iterate S xs := by
  induction xs with
  | nil =>
    have hl := iterate_length S ([] : List Bool)
    simp only [List.length_nil, Nat.zero_sub] at hl
    exact (List.eq_nil_of_length_eq_zero hl).symm
  | cons a xs ih =>
    by_cases hx : 2 * S ≤ xs.length
    · rw [image, ite_eq_left hx, ih]
      have hl := iterate_length S (a :: xs)
      simp only [List.length_cons] at hl
      have hne : iterate S (a :: xs) ≠ [] := by
        intro he
        rw [he, List.length_nil] at hl
        omega
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
      have ht := iterate_tail S (a :: xs)
      rw [hc, List.tail_cons, List.tail_cons] at ht
      have hq : qS S a xs = c := by
        unfold qS
        rw [hc]
        rfl
      rw [hc, hq, ← ht]
    · rw [image, ite_eq_right hx]
      have hl := iterate_length S (a :: xs)
      simp only [List.length_cons] at hl
      exact (List.eq_nil_of_length_eq_zero (by omega)).symm

end Iterate

/-! ## Word semantics and the one-cell base case -/
namespace Word
open Iterate

def crop (S m : Nat) (xs : List Bool) : List Bool := (xs.drop S).take m

theorem crop_outer (S m : Nat) (hS : 0 < S) (mid : List Bool)
    (hm : mid.length = m + 2 * S - 2) (a b : Bool) :
    crop S m (a :: (mid ++ [b])) = (mid.drop (S - 1)).take m := by
  unfold crop
  cases S with
  | zero => omega
  | succ S =>
    simp only [Nat.add_sub_cancel]
    rw [List.drop_succ_cons]
    have hdrop : S ≤ mid.length := by omega
    rw [List.drop_append_of_le_length hdrop,
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

theorem conserved_word (S m : Nat) (hS : 0 < S) (h p : List Bool → Int)
    (hc : Conserved S m h p) (xs : List Bool) (hx : xs.length = m + 2 * S) :
    h (image S xs) = h (crop S m xs) + p xs.dropLast - p xs.tail := by
  cases xs with
  | nil =>
    simp only [List.length_nil] at hx
    omega
  | cons a xs =>
    have hn : xs ≠ [] := by intro he; simp [he] at hx; omega
    let b := xs.getLast hn
    let mid := xs.dropLast
    have he : mid ++ [b] = xs := List.dropLast_concat_getLast hn
    have hm : mid.length = m + 2 * S - 2 := by
      simp only [mid, List.length_dropLast, List.length_cons] at *; omega
    have hh := hc mid hm a b
    rw [← crop_outer S m hS mid hm a b] at hh
    simpa only [List.dropLast_concat, List.tail_cons,
      List.dropLast_cons_of_ne_nil hn, mid, he] using hh

theorem conserved_one_constant (S : Nat) (hS : 0 < S) (h p : List Bool → Int)
    (hc : Conserved S 1 h p) : h [false] = h [true] := by
  let mid : List Bool := List.replicate (2 * S - 1) false
  have hl : mid.length = 1 + 2 * S - 2 := by simp [mid]; omega
  have img : ∀ a b : Bool, image S (a :: (mid ++ [b])) = [xor a b] := by
    intro a b
    have hx : 2 * S ≤ (mid ++ [b]).length := by simp [mid]; omega
    rw [image, ite_eq_left hx]
    have hq : qS S a (mid ++ [b]) = xor a b := by
      simpa [mid] using qS_right_zero S hS a b
    have him : image S (mid ++ [b]) = [] := by
      have hm0 : mid ≠ [] := by
        intro he; simp [mid, he] at hl; omega
      obtain ⟨c, cs, H⟩ := List.exists_cons_of_ne_nil hm0
      rw [H, List.cons_append, image]
      have hlen : cs.length + 1 = 2 * S - 1 := by
        have := congrArg List.length H
        simp [mid, List.length_cons, List.length_replicate] at this
        omega
      have hc' : ¬ (2 * S ≤ (cs ++ [b]).length) := by simp; omega
      rw [ite_eq_right hc']
    simp [hq, him]
  have h00 := hc mid hl false false
  have h01 := hc mid hl false true
  have h10 := hc mid hl true false
  have h11 := hc mid hl true true
  rw [img] at h00 h01 h10 h11
  simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] at h00 h01 h10 h11
  omega

theorem image_length (S : Nat) (xs : List Bool) :
    (image S xs).length = xs.length - 2 * S := by
  induction xs with
  | nil => simp [image]
  | cons a xs ih =>
    by_cases hx : 2 * S ≤ xs.length
    · simp only [image, ite_eq_left hx, List.length_cons, ih]; omega
    · simp only [image, ite_eq_right hx, List.length_nil, List.length_cons]; omega

theorem image_tail (S : Nat) (xs : List Bool) :
    (image S xs).tail = image S xs.tail := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    by_cases hx : 2 * S ≤ xs.length
    · simp only [image, ite_eq_left hx, List.tail_cons]
    · have he : image S xs = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [image_length]; omega
      simp only [image, ite_eq_right hx, List.tail_cons, List.tail_nil, he]

theorem image_append_dropLast (S : Nat) (hS : 0 < S) (xs : List Bool) (b : Bool) :
    (image S (xs ++ [b])).dropLast = image S xs := by
  induction xs with
  | nil =>
    change (image S [b]).dropLast = image S []
    have h : ¬ (2 * S ≤ ([] : List Bool).length) := by simp; omega
    simp only [image, ite_eq_right h, List.dropLast]
  | cons a xs ih =>
    by_cases hx : 2 * S ≤ xs.length
    · have hy : 2 * S ≤ (xs ++ [b]).length := by simp; omega
      have hn : image S (xs ++ [b]) ≠ [] := by
        intro he
        have hl := image_length S (xs ++ [b])
        rw [he] at hl
        simp at hl; omega
      simp only [List.cons_append, image, ite_eq_left hx, ite_eq_left hy,
        qS_append S a b xs hx]
      rw [List.dropLast_cons_of_ne_nil hn, ih]
    · have he : (image S ((a :: xs) ++ [b])).dropLast = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_dropLast, image_length]
        simp; omega
      rw [he]
      simp only [image, ite_eq_right hx]

theorem image_dropLast (S : Nat) (hS : 0 < S) (xs : List Bool) :
    image S xs.dropLast = (image S xs).dropLast := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have he := List.dropLast_concat_getLast (List.cons_ne_nil a xs)
    have hh := image_append_dropLast S hS (a :: xs).dropLast
      ((a :: xs).getLast (List.cons_ne_nil a xs))
    rw [he] at hh
    exact hh.symm

end Word

/-! ## Gauge descent preserving conservation -/
namespace Descent
open Iterate Word

theorem crop_length (S m : Nat) (xs : List Bool) (hx : m + S ≤ xs.length) :
    (crop S m xs).length = m := by
  simp only [crop, List.length_take, List.length_drop]; omega

theorem tail_take_succ (m : Nat) (xs : List Bool) :
    (xs.take (m + 1)).tail = xs.tail.take m := by cases xs <;> simp

theorem crop_tail (S m : Nat) (xs : List Bool) :
    (crop S (m + 1) xs).tail = crop S m xs.tail := by
  unfold crop; rw [tail_take_succ, List.tail_drop, List.drop_tail]

theorem crop_dropLast (S m : Nat) (xs : List Bool) (hx : m + S + 1 ≤ xs.length) :
    (crop S (m + 1) xs).dropLast = crop S m xs := by
  unfold crop
  have hi : m < (xs.drop S).length := by simp [List.length_drop]; omega
  rw [List.take_succ_eq_append_getElem hi, List.dropLast_concat]

theorem crop_append (S m : Nat) (xs : List Bool) (hx : xs.length = m + 2 * S) (b : Bool) :
    crop S m (xs ++ [b]) = crop S m xs := by
  unfold crop
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp [List.length_drop]; omega)]

theorem conserved_of_word (S m : Nat) (hS : 0 < S) (h p : List Bool → Int)
    (hc : ∀ xs, xs.length = m + 2 * S →
      h (image S xs) = h (crop S m xs) + p xs.dropLast - p xs.tail) :
    Conserved S m h p := by
  intro mid hm a b
  have hx : (a :: (mid ++ [b])).length = m + 2 * S := by simp [hm]; omega
  have hh := hc (a :: (mid ++ [b])) hx
  have hp : (a :: (mid ++ [b])).dropLast = a :: mid := by
    change ((a :: mid) ++ [b]).dropLast = a :: mid
    exact List.dropLast_concat
  simpa only [crop_outer S m hS mid hm a b, hp, List.tail_cons] using hh

theorem shorten_word (S m : Nat) (hS : 0 < S) (hm : 1 ≤ m) (h p : List Bool → Int)
    (hc : Conserved S (m + 1) h p) (xs : List Bool) (hx : xs.length = m + 1) :
    h xs = shorter h xs.dropLast + potential h xs.tail - potential h xs.dropLast := by
  cases xs with
  | nil => simp at hx
  | cons a xs =>
    have hn : xs ≠ [] := by intro he; simp [he] at hx; omega
    let b := xs.getLast hn
    let ys := xs.dropLast
    have he : ys ++ [b] = xs := List.dropLast_concat_getLast hn
    have hl : ys.length + 2 = m + 1 := by
      simp only [ys, List.length_dropLast, List.length_cons] at *; omega
    have hc' : Conserved S (ys.length + 2) h p := by rw [hl]; exact hc
    have hh := shorten_density S hS ys h p hc' a b
    simpa only [List.dropLast_concat, List.tail_cons,
      List.dropLast_cons_of_ne_nil hn, ys, he] using hh

def transport (S m : Nat) (h p : List Bool → Int) (xs : List Bool) : Int :=
  p xs + potential h (image S xs) - potential h (crop S m xs)

theorem transport_identity (S m : Nat) (hS : 0 < S) (hm : 1 ≤ m)
    (h p : List Bool → Int) (hc : Conserved S (m + 1) h p)
    (xs : List Bool) (hx : xs.length = m + 2 * S) (b : Bool) :
    shorter h (image S xs) = shorter h (crop S m xs) +
      transport S m h p xs - transport S m h p (xs.tail ++ [b]) := by
  let w := xs ++ [b]
  have hw : w.length = (m + 1) + 2 * S := by simp [w, hx]; omega
  have hn : xs ≠ [] := by intro he; simp [he] at hx; omega
  have ht : w.tail = xs.tail ++ [b] := by cases xs <;> simp_all [w]
  have old := conserved_word S (m + 1) hS h p hc w hw
  have hi := shorten_word S m hS hm h p hc (image S w) (by rw [image_length, hw]; omega)
  have hcword := shorten_word S m hS hm h p hc (crop S (m + 1) w) (crop_length S _ _ (by omega))
  rw [hi, hcword] at old
  have ip : (image S w).dropLast = image S xs := image_append_dropLast S hS xs b
  have it : (image S w).tail = image S (xs.tail ++ [b]) := by rw [image_tail, ht]
  have cp : (crop S (m + 1) w).dropLast = crop S m xs := by
    rw [crop_dropLast S m w (by omega), crop_append S m xs hx b]
  have ct : (crop S (m + 1) w).tail = crop S m (xs.tail ++ [b]) := by rw [crop_tail, ht]
  have wp : w.dropLast = xs := List.dropLast_concat
  rw [ip, it, cp, ct, wp, ht] at old
  unfold transport; omega

theorem transport_last_independent (S m : Nat) (hS : 0 < S) (hm : 1 ≤ m)
    (h p : List Bool → Int) (hc : Conserved S (m + 1) h p)
    (xs : List Bool) (hx : xs.length = m + 2 * S - 1) :
    transport S m h p (xs ++ [false]) = transport S m h p (xs ++ [true]) := by
  have hl : (false :: xs).length = m + 2 * S := by simp [hx]; omega
  have h0 := transport_identity S m hS hm h p hc (false :: xs) hl false
  have h1 := transport_identity S m hS hm h p hc (false :: xs) hl true
  simp only [List.tail_cons] at h0 h1; omega

def reducedPotential (S m : Nat) (h p : List Bool → Int) (xs : List Bool) : Int :=
  transport S m h p (xs ++ [false])

theorem transport_reduced (S m : Nat) (hS : 0 < S) (hm : 1 ≤ m)
    (h p : List Bool → Int) (hc : Conserved S (m + 1) h p)
    (xs : List Bool) (hx : xs.length = m + 2 * S) :
    transport S m h p xs = reducedPotential S m h p xs.dropLast := by
  have hn : xs ≠ [] := by intro he; simp [he] at hx; omega
  let b := xs.getLast hn
  have he : xs.dropLast ++ [b] = xs := List.dropLast_concat_getLast hn
  have hl : xs.dropLast.length = m + 2 * S - 1 := by
    rw [List.length_dropLast, hx]
  have hi := transport_last_independent S m hS hm h p hc xs.dropLast hl
  unfold reducedPotential
  rw [← he]
  simp only [List.dropLast_concat]
  cases hb : b
  · rfl
  · exact hi.symm

theorem shorter_conserved (S m : Nat) (hS : 0 < S) (hm : 1 ≤ m)
    (h p : List Bool → Int) (hc : Conserved S (m + 1) h p) :
    Conserved S m (shorter h) (reducedPotential S m h p) := by
  apply conserved_of_word S m hS
  intro xs hx
  have hh := transport_identity S m hS hm h p hc xs hx false
  rw [transport_reduced S m hS hm h p hc xs hx] at hh
  exact hh

end Descent

namespace Triviality
open Iterate Word Descent

def Trivial (m : Nat) (h : List Bool → Int) : Prop :=
  ∃ c : Int, ∃ p : List Bool → Int, ∀ xs, xs.length = m →
    h xs = c + p xs.tail - p xs.dropLast

theorem trivial_one (S : Nat) (hS : 0 < S) (h p : List Bool → Int)
    (hc : Conserved S 1 h p) : Trivial 1 h := by
  have hh := conserved_one_constant S hS h p hc
  refine ⟨h [false], fun _ => 0, ?_⟩
  intro xs hx
  cases xs with
  | nil => simp at hx
  | cons a xs =>
    have he : xs = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hx; omega
    subst xs; cases a <;> simp [hh]

theorem conserved_trivial (S : Nat) (hS : 0 < S) : ∀ m : Nat, 0 < m →
    ∀ h p : List Bool → Int, Conserved S m h p → Trivial m h := by
  intro m; induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ h p hc
    by_cases hz : m = 0
    · subst m; exact trivial_one S hS h p hc
    have hm : 0 < m := by omega
    have hs := shorter_conserved S m hS (by omega) h p hc
    obtain ⟨c, b, hb⟩ := ih hm (shorter h) (reducedPotential S m h p) hs
    refine ⟨c, fun u => potential h u + b u.dropLast, ?_⟩
    intro xs hx
    have hh := shorten_word S m hS (by omega) h p hc xs hx
    have hl : xs.dropLast.length = m := by rw [List.length_dropLast, hx]; omega
    rw [hb xs.dropLast hl, List.tail_dropLast] at hh
    dsimp only; omega

end Triviality

namespace Cycle
open Iterate Word Descent Triviality

def shift (xs : List Bool) (b : Bool) : List Bool := (xs ++ [b]).drop 1
def run : List Bool → List Bool → List Bool
  | xs, [] => xs
  | xs, b::bs => run (shift xs b) bs
def weight (cost : List Bool → Int) : List Bool → List Bool → Int
  | _, [] => 0
  | xs, b::bs => cost (xs ++ [b]) + weight cost (shift xs b) bs

theorem shift_length (xs : List Bool) (b : Bool) : (shift xs b).length = xs.length := by simp [shift]
theorem run_append (xs bs cs : List Bool) : run xs (bs ++ cs) = run (run xs bs) cs := by
  induction bs generalizing xs with | nil => rfl | cons b bs ih => exact ih (shift xs b)
theorem weight_append (cost : List Bool → Int) (xs bs cs : List Bool) :
    weight cost xs (bs ++ cs) = weight cost xs bs + weight cost (run xs bs) cs := by
  induction bs generalizing xs with
  | nil => simp [weight, run]
  | cons b bs ih => simp only [List.cons_append, weight, run, ih]; omega
theorem run_formula (xs bs : List Bool) : run xs bs = (xs ++ bs).drop bs.length := by
  induction bs generalizing xs with
  | nil => simp [run]
  | cons b bs ih =>
    rw [run, ih]; unfold shift
    rw [← List.drop_append_of_le_length (by simp : 1 ≤ (xs ++ [b]).length), List.drop_drop]
    simp only [List.append_assoc, List.singleton_append, List.length_cons]; congr 1; omega
theorem run_reset (xs bs : List Bool) (hl : xs.length = bs.length) : run xs bs = bs := by
  rw [run_formula, ← hl, List.drop_append_length]

def Balanced (n : Nat) (cost : List Bool → Int) : Prop :=
  ∀ xs, xs.length = n → ∀ bs, run xs bs = xs → weight cost xs bs = 0

theorem balanced_gradient (n : Nat) (cost : List Bool → Int) (hc : Balanced n cost) :
    ∃ p : List Bool → Int, ∀ xs, xs.length = n → ∀ b,
      cost (xs ++ [b]) = p xs - p (shift xs b) := by
  let z := List.replicate n false
  let p := fun xs => weight cost xs z
  refine ⟨p, ?_⟩
  intro xs hl b
  have hz : z.length = n := List.length_replicate
  have hs : (shift xs b).length = n := by rw [shift_length, hl]
  have hr : run xs z = z := run_reset xs z (hl.trans hz.symm)
  have hsr : run (shift xs b) z = z := run_reset _ _ (hs.trans hz.symm)
  have hzx : run z xs = xs := run_reset _ _ (hz.trans hl.symm)
  have h0 : weight cost xs (z ++ xs) = 0 := hc xs hl _ (by rw [run_append, hr, hzx])
  have h1 : weight cost xs (b :: (z ++ xs)) = 0 := hc xs hl _ (by
    change run (shift xs b) (z ++ xs) = xs; rw [run_append, hsr, hzx])
  rw [weight_append, hr] at h0
  change cost (xs ++ [b]) + weight cost (shift xs b) (z ++ xs) = 0 at h1
  rw [weight_append, hsr] at h1; dsimp only [p]; omega

def change (S m : Nat) (h : List Bool → Int) (xs : List Bool) : Int :=
  h (image S xs) - h (crop S m xs)

def CyclicConserved (S m : Nat) (h : List Bool → Int) : Prop :=
  Balanced (m + 2 * S - 1) (change S m h)

theorem cyclic_conserved_local (S m : Nat) (hS : 0 < S) (h : List Bool → Int)
    (hc : CyclicConserved S m h) : ∃ p, Conserved S m h p := by
  obtain ⟨p, hp⟩ := balanced_gradient (m + 2 * S - 1) (change S m h) hc
  refine ⟨p, conserved_of_word S m hS h p ?_⟩
  intro xs hl
  have hn : xs ≠ [] := by intro he; simp [he] at hl; omega
  have hx := List.dropLast_concat_getLast hn
  have hlen : xs.dropLast.length = m + 2 * S - 1 := by
    rw [List.length_dropLast, hl]
  have hh := hp xs.dropLast hlen (xs.getLast hn)
  rw [hx] at hh; unfold shift at hh; rw [hx] at hh
  change h (image S xs) - h (crop S m xs) = p xs.dropLast - p (xs.drop 1) at hh
  simpa only [List.drop_one] using
    (show h (image S xs) = h (crop S m xs) + p xs.dropLast - p (xs.drop 1) by omega)

theorem cyclic_conserved_trivial (S m : Nat) (hS : 0 < S) (hm : 0 < m)
    (h : List Bool → Int) (hc : CyclicConserved S m h) : Trivial m h := by
  obtain ⟨p, hp⟩ := cyclic_conserved_local S m hS h hc
  exact conserved_trivial S hS m hm h p hp

end Cycle

namespace Classification
open Iterate Word Descent Triviality Cycle

theorem gradient_weight (n : Nat) (cost p : List Bool → Int)
    (hp : ∀ xs, xs.length = n → ∀ b, cost (xs ++ [b]) = p xs - p (shift xs b))
    (xs bs : List Bool) (hl : xs.length = n) :
    weight cost xs bs = p xs - p (run xs bs) := by
  induction bs generalizing xs with
  | nil => simp [weight, run]
  | cons b bs ih =>
    rw [weight, hp xs hl b, ih _ (by rw [shift_length, hl])]
    change p xs - p (shift xs b) + (p (shift xs b) - p (run (shift xs b) bs)) =
      p xs - p (run (shift xs b) bs); omega

theorem local_conserved_cyclic (S m : Nat) (hS : 0 < S) (h p : List Bool → Int)
    (hc : Conserved S m h p) : CyclicConserved S m h := by
  have hp : ∀ xs, xs.length = m + 2 * S - 1 → ∀ b,
      change S m h (xs ++ [b]) = p xs - p (shift xs b) := by
    intro xs hl b
    have hh := conserved_word S m hS h p hc (xs ++ [b]) (by simp [hl]; omega)
    rw [List.dropLast_concat] at hh; unfold change shift; rw [List.drop_one]; omega
  intro xs hl bs hb
  have hh := gradient_weight (m + 2 * S - 1) (change S m h) p hp xs bs hl
  rw [hb] at hh; omega

theorem trivial_conserved (S m : Nat) (hS : 0 < S) (hm : 0 < m) (h : List Bool → Int)
    (ht : Trivial m h) : ∃ p, Conserved S m h p := by
  obtain ⟨c, b, hb⟩ := ht
  let p := fun xs => b (crop S (m - 1) xs) - b (image S xs)
  refine ⟨p, conserved_of_word S m hS h p ?_⟩
  intro xs hl
  have hi : (image S xs).length = m := by rw [image_length, hl]; omega
  have hj : (crop S m xs).length = m := crop_length S m xs (by omega)
  have h1 := hb (image S xs) hi
  have h2 := hb (crop S m xs) hj
  have hit := image_tail S xs
  have hid := image_dropLast S hS xs
  have hct := crop_tail S (m - 1) xs
  have hcd := crop_dropLast S (m - 1) xs (by omega)
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1] at hct hcd
  have hn : xs ≠ [] := by intro he; simp [he] at hl; omega
  have hc0 := crop_append S (m - 1) xs.dropLast
    (by rw [List.length_dropLast, hl]; omega) (xs.getLast hn)
  rw [List.dropLast_concat_getLast hn] at hc0
  rw [h1, h2, hit, ← hid, hct, hcd]; dsimp only [p]; rw [← hc0]; omega

theorem cyclic_conserved_iff_trivial (S m : Nat) (hS : 0 < S) (hm : 0 < m)
    (h : List Bool → Int) : CyclicConserved S m h ↔ Trivial m h := by
  constructor
  · exact cyclic_conserved_trivial S m hS hm h
  · intro ht
    obtain ⟨p, hp⟩ := trivial_conserved S m hS hm h ht
    exact local_conserved_cyclic S m hS h p hp

theorem local_conserved_iff_trivial (S m : Nat) (hS : 0 < S) (hm : 0 < m)
    (h : List Bool → Int) : (∃ p, Conserved S m h p) ↔ Trivial m h := by
  constructor
  · rintro ⟨p, hp⟩; exact conserved_trivial S hS m hm h p hp
  · exact trivial_conserved S m hS hm h

end Classification

/-- Conservation by `S` steps on every closed walk of overlapping `m + 2S`-cell input words. -/
abbrev CyclicConserved := Cycle.CyclicConserved

/-- A constant plus a telescoping boundary difference on words of length `m`. -/
abbrev ShiftCoboundary := Triviality.Trivial

/-- The `S`-step local-current equation. -/
abbrev LocalConserved := Iterate.Conserved

theorem cyclic_conserved_iff_shift_coboundary (S m : Nat) (hS : 0 < S) (hm : 0 < m)
    (h : List Bool → Int) : CyclicConserved S m h ↔ ShiftCoboundary m h :=
  Classification.cyclic_conserved_iff_trivial S m hS hm h

theorem local_conserved_iff_shift_coboundary (S m : Nat) (hS : 0 < S) (hm : 0 < m)
    (h : List Bool → Int) : (∃ p, LocalConserved S m h p) ↔ ShiftCoboundary m h :=
  Classification.local_conserved_iff_trivial S m hS hm h

/-- **Local form.** For every number of Rule 30 steps `S ≥ 1` and every window width `m ≥ 1`,
an integer density `h` on `m`-cell words is locally conserved by `S` steps, with some local
current, exactly when it is a constant plus a shift coboundary. -/
theorem iterate_local_conserved_iff_shift_coboundary
    (S m : Nat) (hS : 0 < S) (hm : 0 < m) (h : List Bool → Int) :
    (∃ p, LocalConserved S m h p) ↔ ShiftCoboundary m h :=
  local_conserved_iff_shift_coboundary S m hS hm h

/-- **Cyclic form.** For every `S ≥ 1` and `m ≥ 1`, the change of `h` under `S` Rule 30 steps sums
to zero along every closed walk of overlapping input windows exactly when `h` is a constant plus a
shift coboundary. -/
theorem iterate_cyclic_conserved_iff_shift_coboundary
    (S m : Nat) (hS : 0 < S) (hm : 0 < m) (h : List Bool → Int) :
    CyclicConserved S m h ↔ ShiftCoboundary m h :=
  cyclic_conserved_iff_shift_coboundary S m hS hm h

theorem shrink_eq_four_step_shrink :
    ∀ xs : List Bool, Iterate.shrink xs = Rule30LocalConservation.Corner.shrink xs
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: xs => by
    rw [Iterate.shrink, Rule30LocalConservation.Corner.shrink,
      shrink_eq_four_step_shrink (b :: c :: xs)]

/-- At `S = 4` the sliding image is the four-step image of `Rule30LocalConservation`. -/
theorem four_step_image_eq (xs : List Bool) :
    Iterate.image 4 xs = Rule30LocalConservation.Corner.image xs := by
  rw [Iterate.image_eq_iterate, Rule30LocalConservation.Word.image_eq_four]
  change Iterate.shrink (Iterate.shrink (Iterate.shrink (Iterate.shrink xs))) = _
  simp only [shrink_eq_four_step_shrink]
  rfl

/-- At `S = 4`, cyclic conservation agrees with `Rule30LocalConservation.CyclicConserved`. -/
theorem four_step_cyclic_iff (m : Nat) (hm : 0 < m) (h : List Bool → Int) :
    CyclicConserved 4 m h ↔ Rule30LocalConservation.CyclicConserved m h :=
  (iterate_cyclic_conserved_iff_shift_coboundary 4 m (by decide) hm h).trans
    (Rule30LocalConservation.cyclic_conserved_iff_shift_coboundary m hm h).symm

/-- At `S = 4`, local conservation agrees with `Rule30LocalConservation.LocalConserved`. -/
theorem four_step_local_iff (m : Nat) (hm : 0 < m) (h : List Bool → Int) :
    (∃ p, LocalConserved 4 m h p) ↔ ∃ p, Rule30LocalConservation.LocalConserved m h p :=
  (iterate_local_conserved_iff_shift_coboundary 4 m (by decide) hm h).trans
    (Rule30LocalConservation.local_conserved_iff_shift_coboundary m hm h).symm

end Ruliology.CellularAutomata.Rule30IterateConservation
