module

public import Ruliology.CellularAutomata.Rule30MaskedClasses

/-!
# Cross swaps of masked class words

This file continues `Rule30MaskedClasses`. There `F κ β` is the class transducer and `doubles κ m`
are the class words `η` of length `m` such that `ηA` and `ηB` are both class words. For rule 30
(`κ = true`) we show four facts.

Reading the transducer letter by letter. Letter `t` of `F κ β ξ` is `phi κ ξ_t c`, where `c`
says whether `ξ_{t+1}` is `C`. The last letter is read with `c = β` (`F_cons`, `F_append`).

No double ends in `B` (`doubles_last_not_B`), for both masked values. For rule 30 this follows
from the image under `F_0`, and for rule 210 from the image under `F_1`. A double ending in `A`
stays a double when that `A` is replaced by `C` (`doubles_snoc_A_imp_C`).

`F_0` is injective on the words in which every `B` is followed by `C`
(`F0_inj_on_no_B_before_nonC`). The letter maps `phi true · true` are a bijection and
`phi true · false` only merges `B` and `C`. So two different words with the same image differ at
their rightmost difference in a `B` against a `C`, and that `B` is followed by a letter other than
`C` (`F0_collision`).

The prefixes of the cross swap are exactly `F_1(R_k) ∩ F_0(F_1(R_k))` (`swaps_iff`). Here
`u BCA` and `u ABB` are both class words of length `k + 3` exactly when `u = F_1(z)` and
`u = F_0(F_1(z'))` for class words `z, z'` of length `k`. Every double `q` of length `m` gives such
a prefix `F_0(q) C`, so `F_1(F_0(q)) CACA` and `F_1(F_0(q)) CACC` are doubles of length `m + 4`
(`F1_F0_doubles_CACA`).

An odd-length family of cross swaps (`odd_cross_swap_family`). For every `k ≥ 1` the suffixes
`B (CA)^k` and `A B^{2k}` have crossed images `A C^{2k-1} A` and `A C^{2k-1} C` under `F_0` and
`F_1`. If both `u B (CA)^k` and `u A B^{2k}` are class words, then `F_0(u) A C^{2k-1} A` and
`F_0(u) A C^{2k-1} C` are doubles. The case `k = 1` is `cross_swap_BCA_ABB`. For rule 210 the
images of the two suffixes already differ in their second letter (`odd_cross_swap_g210_split`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MaskedCrossSwapHierarchy

open Rule30MaskedClasses

/-! ### The transducer letter by letter -/

/-- The center bit seen by a letter followed by `ξ`: the class of the head of `ξ`, or `β` at the
end of the word. -/
def headC (β : Bool) : List Cls → Bool
  | [] => β
  | y :: _ => isC y

/-- The center bit seen at the end of a reversed word. -/
def lastC (c : Bool) : List Cls → Bool
  | [] => c
  | y :: r => lastC (isC y) r

theorem lastC_snoc (y : Cls) : ∀ (c : Bool) (r : List Cls), lastC c (r ++ [y]) = isC y
  | _, [] => rfl
  | _, z :: r => lastC_snoc y (isC z) r

theorem G_snoc (κ : Bool) (x : Cls) : ∀ (c : Bool) (r : List Cls),
    G κ c (r ++ [x]) = G κ c r ++ [phi κ x (lastC c r)]
  | _, [] => rfl
  | c, y :: r => by
    simp only [List.cons_append, G, G_snoc κ x (isC y) r, lastC]

theorem lastC_reverse (β : Bool) : ∀ ξ : List Cls, lastC β ξ.reverse = headC β ξ
  | [] => rfl
  | y :: ξ => by rw [List.reverse_cons, lastC_snoc]; rfl

/-- Letter `t` of `F κ β ξ` is `phi κ ξ_t c`, with `c` the center bit of the next letter. -/
theorem F_cons (κ β : Bool) (x : Cls) (ξ : List Cls) :
    F κ β (x :: ξ) = phi κ x (headC β ξ) :: F κ β ξ := by
  simp only [F, List.reverse_cons, G_snoc, List.reverse_append, lastC_reverse]
  rfl

theorem headC_append (β : Bool) (v : List Cls) :
    ∀ u : List Cls, headC β (u ++ v) = headC (headC β v) u
  | [] => rfl
  | _ :: _ => rfl

/-- The prefix of a word is read with the center bit of the suffix. -/
theorem F_append (κ β : Bool) (v : List Cls) :
    ∀ u : List Cls, F κ β (u ++ v) = F κ (headC β v) u ++ F κ β v
  | [] => rfl
  | x :: u => by
    rw [List.cons_append, F_cons, F_append κ β v u, F_cons, headC_append]
    rfl

theorem length_of_mem_classes {κ : Bool} {n : Nat} {ξ : List Cls} (h : ξ ∈ classes κ n) :
    ξ.length = n :=
  InR_length ((mem_classes (g := mask κ) (fun _ => rfl) (fun _ => rfl) n ξ).1 h)

/-! ### The last letter of a double -/

theorem F_snoc_last {κ β : Bool} {ζ η : List Cls} {y : Cls} (e : F κ β ζ = η ++ [y]) :
    ∃ ζ' x, ζ = ζ' ++ [x] ∧ F κ (isC x) ζ' = η ∧ phi κ x β = y := by
  rcases List.eq_nil_or_concat ζ with rfl | ⟨ζ', x, rfl⟩
  · simp [F_nil] at e
  · rw [List.concat_eq_append, F_snoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    exact ⟨ζ', x, List.concat_eq_append, e1, (List.cons.inj e2).1⟩

/-- No double ends in `B`, for rule 30 (`κ = true`) and rule 210 (`κ = false`). -/
theorem doubles_last_not_B (κ : Bool) {m : Nat} {ξ : List Cls} (h : ξ ∈ doubles κ m)
    (η : List Cls) : ξ ≠ η ++ [.B] := by
  intro e
  obtain ⟨⟨ζ, _, e0⟩, ζ', _, e1⟩ := mem_doubles_iff.1 h
  cases κ
  · obtain ⟨_, x, _, _, hx⟩ := F_snoc_last (e1.symm.trans e)
    cases x <;> simp [phi] at hx
  · obtain ⟨_, x, _, _, hx⟩ := F_snoc_last (e0.symm.trans e)
    cases x <;> simp [phi] at hx

/-- A double ending in `A` gives a double ending in `C`: the two witnesses swap roles. -/
theorem doubles_snoc_A_imp_C (κ : Bool) {m : Nat} {η : List Cls}
    (h : η ++ [.A] ∈ doubles κ (m + 1)) : η ++ [.C] ∈ doubles κ (m + 1) := by
  obtain ⟨⟨ζ, hζ, e0⟩, ζ', hζ', e1⟩ := mem_doubles_iff.1 h
  obtain ⟨z, x, rfl, ez, hx⟩ := F_snoc_last e0.symm
  obtain ⟨z', x', rfl, ez', hx'⟩ := F_snoc_last e1.symm
  have hxA : x = .A := by cases x <;> cases κ <;> simp_all [phi]
  have hxB : x' = .B := by cases x' <;> cases κ <;> simp_all [phi]
  subst hxA hxB
  refine mem_doubles_iff.2 ⟨⟨z' ++ [.B], hζ', ?_⟩, z ++ [.A], hζ, ?_⟩
  · rw [F_snoc, ← ez']; rfl
  · rw [F_snoc, ← ez]; rfl

/-! ### Injectivity of `F_0` -/

/-- Every `B` of the word is immediately followed by `C`. -/
def BFollowedByC : List Cls → Prop
  | [] => True
  | [x] => x ≠ .B
  | x :: y :: r => (x = .B → y = .C) ∧ BFollowedByC (y :: r)

theorem BFollowedByC.tail {x : Cls} : ∀ {ξ : List Cls}, BFollowedByC (x :: ξ) → BFollowedByC ξ
  | [], _ => trivial
  | _ :: _, h => h.2

theorem BFollowedByC.headC_of_B {ξ : List Cls} (h : BFollowedByC (.B :: ξ)) :
    headC false ξ = true := by
  cases ξ with
  | nil => exact absurd rfl h
  | cons y r => rw [h.1 rfl]; rfl

theorem phi_true_false_eq {x y : Cls} (e : phi true x false = phi true y false) :
    x = y ∨ x = .B ∨ y = .B := by
  cases x <;> cases y <;> simp_all [phi]

theorem phi_true_true_inj {x y : Cls} (e : phi true x true = phi true y true) : x = y := by
  cases x <;> cases y <;> simp_all [phi]

/-- `F_0` is injective on the words in which every `B` is followed by `C` (rule 30). -/
theorem F0_inj_on_no_B_before_nonC : ∀ {ξ η : List Cls}, ξ.length = η.length →
    BFollowedByC ξ → BFollowedByC η → F true false ξ = F true false η → ξ = η
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | x :: ξ, y :: η, hl, hξ, hη, e => by
    rw [F_cons, F_cons] at e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    have ih := F0_inj_on_no_B_before_nonC (by simpa using hl) hξ.tail hη.tail e2
    subst ih
    congr 1
    cases hc : headC false ξ
    · rw [hc] at e1
      rcases phi_true_false_eq e1 with h | rfl | rfl
      · exact h
      · exact absurd (BFollowedByC.headC_of_B hξ) (by rw [hc]; decide)
      · exact absurd (BFollowedByC.headC_of_B hη) (by rw [hc]; decide)
    · rw [hc] at e1
      exact phi_true_true_inj e1

/-- The shape of an `F_0` collision (rule 30): two different words of the same length with the
same image are `p B s` and `q C s` in some order, where `s` does not start with `C` and
`F_0(p) = F_1(q)`. -/
theorem F0_collision : ∀ {ξ η : List Cls}, ξ.length = η.length → F true false ξ = F true false η →
    ξ ≠ η → ∃ p q s, headC false s = false ∧ F true false p = F true true q ∧
      ((ξ = p ++ .B :: s ∧ η = q ++ .C :: s) ∨ (ξ = q ++ .C :: s ∧ η = p ++ .B :: s))
  | [], [], _, _, hne => absurd rfl hne
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | x :: ξ, y :: η, hl, e, hne => by
    rw [F_cons, F_cons] at e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    by_cases ht : ξ = η
    · subst ht
      have hxy : x ≠ y := fun h => hne (by rw [h])
      cases hc : headC false ξ
      · rw [hc] at e1
        rcases phi_true_false_eq e1 with h | rfl | rfl
        · exact absurd h hxy
        · have hy : y = .C := by cases y <;> simp_all [phi]
          subst hy
          exact ⟨[], [], ξ, hc, rfl, Or.inl ⟨rfl, rfl⟩⟩
        · have hx : x = .C := by cases x <;> simp_all [phi]
          subst hx
          exact ⟨[], [], ξ, hc, rfl, Or.inr ⟨rfl, rfl⟩⟩
      · rw [hc] at e1
        exact absurd (phi_true_true_inj e1) hxy
    · obtain ⟨p, q, s, hs, hpq, hcase⟩ := F0_collision (by simpa using hl) e2 ht
      have hhead : ∀ (u : List Cls) (z : Cls), headC false (u ++ z :: s) = headC (isC z) u :=
        fun u z => headC_append false (z :: s) u
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hhead, hhead] at e1
        refine ⟨x :: p, y :: q, s, hs, ?_, Or.inl ⟨rfl, rfl⟩⟩
        rw [F_cons, F_cons, hpq]
        exact congrArg (· :: F true true q) e1
      · rw [hhead, hhead] at e1
        refine ⟨y :: p, x :: q, s, hs, ?_, Or.inr ⟨rfl, rfl⟩⟩
        rw [F_cons, F_cons, hpq]
        exact congrArg (· :: F true true q) e1.symm

/-! ### The prefixes of the cross swap -/

theorem F_snoc2 (κ β : Bool) (u : List Cls) (x y : Cls) :
    F κ β (u ++ [x, y]) = F κ (isC x) u ++ [phi κ x (isC y), phi κ y β] := by
  rw [show u ++ [x, y] = u ++ [x] ++ [y] by simp, F_snoc, F_snoc]
  simp

theorem F_snoc2_eq {κ β : Bool} {ζ u : List Cls} {a b : Cls} (e : F κ β ζ = u ++ [a, b]) :
    ∃ ζ' x y, ζ = ζ' ++ [x, y] ∧ F κ (isC x) ζ' = u ∧ phi κ x (isC y) = a ∧ phi κ y β = b := by
  obtain ⟨ζ1, y, rfl, e1, hy⟩ := F_snoc_last (show F κ β ζ = (u ++ [a]) ++ [b] by simpa using e)
  obtain ⟨ζ', x, rfl, e2, hx⟩ := F_snoc_last e1
  exact ⟨ζ', x, y, by simp, e2, hx, hy⟩

theorem snoc_BCA_iff {k : Nat} {u : List Cls} :
    u ++ [.B, .C, .A] ∈ classes true (k + 3) ↔ ∃ z ∈ classes true k, u = F true true z := by
  rw [show u ++ [Cls.B, .C, .A] = (u ++ [.B, .C]) ++ [.A] by simp, snoc_A_mem_classes]
  constructor
  · rintro ⟨ζ, hζ, e⟩
    obtain ⟨z, x, y, rfl, ez, hx, hy⟩ := F_snoc2_eq e.symm
    have hyC : y = .C := by cases y <;> cases x <;> simp_all [phi, isC]
    subst hyC
    have hxC : x = .C := by cases x <;> simp_all [phi, isC]
    subst hxC
    rw [show z ++ [Cls.C, .C] = (z ++ [.C]) ++ [.C] by simp, snoc_C_mem_classes,
      snoc_C_mem_classes] at hζ
    exact ⟨z, hζ, ez.symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ++ [.C, .C], ?_, by rw [F_snoc2]; rfl⟩
    rw [show z ++ [Cls.C, .C] = (z ++ [.C]) ++ [.C] by simp, snoc_C_mem_classes,
      snoc_C_mem_classes]
    exact hz

theorem snoc_ABB_iff {k : Nat} {u : List Cls} :
    u ++ [.A, .B, .B] ∈ classes true (k + 3) ↔
      ∃ z ∈ classes true k, u = F true false (F true true z) := by
  rw [show u ++ [Cls.A, .B, .B] = (u ++ [.A, .B]) ++ [.B] by simp, snoc_B_mem_classes]
  constructor
  · rintro ⟨ζ, hζ, e⟩
    obtain ⟨z, x, y, rfl, ez, hx, hy⟩ := F_snoc2_eq e.symm
    have hyC : y = .C := by cases y <;> simp_all [phi]
    subst hyC
    have hxB : x = .B := by cases x <;> simp_all [phi, isC]
    subst hxB
    rw [show z ++ [Cls.B, .C] = (z ++ [.B]) ++ [.C] by simp, snoc_C_mem_classes,
      snoc_B_mem_classes] at hζ
    obtain ⟨z', hz', rfl⟩ := hζ
    exact ⟨z', hz', ez.symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨F true true z ++ [.B, .C], ?_, by rw [F_snoc2]; rfl⟩
    rw [show F true true z ++ [Cls.B, .C] = (F true true z ++ [.B]) ++ [.C] by simp,
      snoc_C_mem_classes, snoc_B_mem_classes]
    exact ⟨z, hz, rfl⟩

/-- `u BCA` and `u ABB` are both class words of length `k + 3`
exactly when `u ∈ F_1(R_k) ∩ F_0(F_1(R_k))`. -/
theorem swaps_iff (k : Nat) (u : List Cls) :
    (u ++ [.B, .C, .A] ∈ classes true (k + 3) ∧ u ++ [.A, .B, .B] ∈ classes true (k + 3)) ↔
      ((∃ z ∈ classes true k, u = F true true z) ∧
        ∃ z ∈ classes true k, u = F true false (F true true z)) := by
  rw [snoc_BCA_iff, snoc_ABB_iff]

/-- Every double `q` of length `m` yields the doubles `F_1(F_0(q)) CACA` and `F_1(F_0(q)) CACC`
of length `m + 4`. -/
theorem F1_F0_doubles_CACA {m : Nat} {q : List Cls} (hq : q ∈ doubles true m) :
    F true true (F true false q) ++ [.C, .A, .C, .A] ∈ doubles true (m + 4) ∧
      F true true (F true false q) ++ [.C, .A, .C, .C] ∈ doubles true (m + 4) := by
  have hu1 : ∃ z ∈ classes true (m + 1), F true false q ++ [.C] = F true true z := by
    obtain ⟨_, z, hz, e⟩ := mem_doubles_iff.1 (F0_doubles_subset true m q hq).2
    exact ⟨z, hz, e⟩
  have hu2 : ∃ z ∈ classes true (m + 1),
      F true false q ++ [.C] = F true false (F true true z) := by
    obtain ⟨_, z0, hz0, e⟩ := mem_doubles_iff.1 hq
    refine ⟨z0 ++ [.C], snoc_C_mem_classes.2 hz0, ?_⟩
    rw [F_snoc]
    show _ = F true false (F true true z0 ++ [Cls.B])
    rw [← e, F_snoc]
    rfl
  obtain ⟨h1, h2⟩ := (swaps_iff (m + 1) (F true false q ++ [.C])).2 ⟨hu1, hu2⟩
  have hF : F true false (F true false q ++ [.C]) = F true true (F true false q) ++ [.C] := by
    rw [F_snoc]; rfl
  obtain ⟨d1, d2⟩ := cross_swap_BCA_ABB (m + 4) _ h1 h2
  rw [hF] at d1 d2
  exact ⟨by simpa using d1, by simpa using d2⟩

/-! ### The odd-length family -/

/-- The word `(CA)^k`. -/
def alt : Nat → List Cls
  | 0 => []
  | k + 1 => .C :: .A :: alt k

/-- The suffix `B (CA)^k`. -/
def crossV (k : Nat) : List Cls := .B :: alt k

/-- The suffix `A B^{2k}`. -/
def crossW (k : Nat) : List Cls := .A :: List.replicate (2 * k) .B

theorem crossV_one : crossV 1 = [.B, .C, .A] := rfl

theorem crossW_one : crossW 1 = [.A, .B, .B] := rfl

theorem F_alt (β : Bool) : ∀ j : Nat,
    F true β (alt (j + 1)) = List.replicate (2 * j + 1) .C ++ [phi true .A β]
  | 0 => rfl
  | j + 1 => by
    rw [show alt (j + 1 + 1) = .C :: .A :: alt (j + 1) from rfl, F_cons, F_cons, F_alt β j,
      show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, List.replicate_succ,
      List.replicate_succ]
    rfl

theorem F_replicate_B (κ β : Bool) : ∀ n : Nat,
    F κ β (List.replicate (n + 1) .B) = List.replicate n .C ++ [phi κ .B β]
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, F_cons, F_replicate_B κ β n, List.replicate_succ]
    rfl

theorem F_crossV (β : Bool) (j : Nat) :
    F true β (crossV (j + 1)) = .A :: (List.replicate (2 * j + 1) .C ++ [phi true .A β]) := by
  rw [crossV, F_cons, F_alt]
  rfl

theorem F_crossW (κ β : Bool) (j : Nat) :
    F κ β (crossW (j + 1)) = .A :: (List.replicate (2 * j + 1) .C ++ [phi κ .B β]) := by
  rw [crossW, F_cons, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, F_replicate_B]
  rfl

theorem headC_crossV (β : Bool) (k : Nat) : headC β (crossV k) = false := rfl

theorem headC_crossW (β : Bool) (k : Nat) : headC β (crossW k) = false := rfl

/-- The odd-length cross swaps (rule 30): for every `k = j + 1 ≥ 1`, if `u B (CA)^k` and
`u A B^{2k}` are class words of length `n`, then `F_0(u) A C^{2k-1} A` and `F_0(u) A C^{2k-1} C`
are doubles of length `n`. -/
theorem odd_cross_swap_family (j n : Nat) (u : List Cls)
    (hv : u ++ crossV (j + 1) ∈ classes true n) (hw : u ++ crossW (j + 1) ∈ classes true n) :
    F true false u ++ .A :: (List.replicate (2 * j + 1) .C ++ [.A]) ∈ doubles true n ∧
      F true false u ++ .A :: (List.replicate (2 * j + 1) .C ++ [.C]) ∈ doubles true n := by
  have ev : ∀ β, F true β (u ++ crossV (j + 1)) =
      F true false u ++ .A :: (List.replicate (2 * j + 1) .C ++ [phi true .A β]) := by
    intro β; rw [F_append, headC_crossV, F_crossV]
  have ew : ∀ β, F true β (u ++ crossW (j + 1)) =
      F true false u ++ .A :: (List.replicate (2 * j + 1) .C ++ [phi true .B β]) := by
    intro β; rw [F_append, headC_crossW, F_crossW]
  exact ⟨mem_doubles_iff.2 ⟨⟨_, hv, (ev false).symm⟩, _, hw, (ew true).symm⟩,
    mem_doubles_iff.2 ⟨⟨_, hw, (ew false).symm⟩, _, hv, (ev true).symm⟩⟩

theorem F_crossV_g210 (β : Bool) (j : Nat) :
    ∃ r, F false β (crossV (j + 1)) = .A :: .B :: r := by
  rw [crossV, show alt (j + 1) = .C :: .A :: alt j from rfl, F_cons, F_cons]
  exact ⟨_, rfl⟩

/-- The images of `B (CA)^k` and `A B^{2k}`
differ in their second letter, `B` against `C`. -/
theorem odd_cross_swap_g210_split (j : Nat) (u : List Cls) (β β' : Bool) :
    F false β (u ++ crossV (j + 1)) ≠ F false β' (u ++ crossW (j + 1)) := by
  rw [F_append, F_append, headC_crossV, headC_crossW, F_crossW]
  obtain ⟨r, hr⟩ := F_crossV_g210 β j
  rw [hr]
  intro e
  have e2 := List.append_cancel_left e
  cases j with
  | zero => simp [phi] at e2
  | succ j =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, List.replicate_succ] at e2
    simp at e2

end Ruliology.CellularAutomata.Rule30MaskedCrossSwapHierarchy
