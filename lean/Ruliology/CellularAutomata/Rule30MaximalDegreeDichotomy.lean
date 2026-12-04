module

public import Ruliology.CellularAutomata.Rule30TopCoefficient

/-!
# ANF Degree Dichotomy and Top-Monomial Uniqueness for Left-Permutive Elementary Cellular Automata

Every left-permutive elementary cellular automaton rule has the form `a ⊕ g(b, c)` with
`g(b, c) = γ ⊕ α b ⊕ β c ⊕ κ bc` (`Rule30WedgeParity.Coef`). In `Rule30TopCoefficient`,
`top_coefficient_rows` computed the `𝔽₂` algebraic normal form (ANF) coefficient `1 ⊕ α ⊕ β`
of the degree-`(2n - 1)` monomial `x_{-n+2} ⋯ x_n` in the `n`-step center function
`x ↦ evolveC p n x 0` (`n ≥ 2`). In `Rule30AlgebraicDegree` (`#524`),
`leftPerm_subcube_vanish_of_ge_two_mul` proved vanishing of all subcube parities of degree `≥ 2n`,
and `rule30_exact_anf_degree_all_n` established ANF degree `2n - 1` when `κ = true` and
`1 ⊕ α ⊕ β = true`.

Using an iterated discrete Boolean derivative calculus (`derivList`) on `Int → Bool`, this module
adds three results beyond `Rule30TopCoefficient` and `Rule30AlgebraicDegree`:

1. Top-monomial uniqueness (`derivList_2n_minus_1_outside_rightWindow_zero`):
   For every `n ≥ 3`, any duplicate-free monomial `M` of degree `2n - 1` missing at least one
   coordinate of `[-n + 2, …, n]` vanishes identically. When `κ = true` and `1 ⊕ α ⊕ β = true`
   (Rules 30, 86, 135, 149), `x_{-n+2} ⋯ x_n` is the unique surviving monomial of degree `2n - 1`
   for all `n ≥ 3`.
2. Submaximal quadratic degree drop (`degree_drop_2n_minus_1_zero`,
   `rule180_degree_le_2n_minus_2`, `rule180_n2_degree_three`):
   When `κ = true` and `1 ⊕ α ⊕ β = false` (4 cancelled quadratic rules, including Rule 180),
   every duplicate-free monomial of degree `≥ 2n - 1` vanishes for all `n ≥ 3` (`deg ≤ 2n - 2`).
   At `n = 2`, Rule 180 attains degree 3 via `x_{-1} x_1 x_2` (`rule180_n2_degree_three`, checked
   by the kernel with `decide +kernel`).
3. Three-regime 16-rule ANF degree dichotomy (`left_permutive_degree_dichotomy`):
   Combining affine vanishing (`derivList_affine_ge_two_zero`, `deriv1_evolveC_leftmost`),
   `≥ 2n` vanishing via second-diagonal telescoping (`deriv1_evolveC_second_leftmost`,
   `derivList_second_leftmost_zero`, `derivList_evolveC_ge_two_mul_zero`), top-monomial
   uniqueness, and the submaximal degree drop classifies all 16 left-permutive rules for `n ≥ 3`:
   - `deg = 1` for the 8 affine rules (`κ = false`);
   - `deg ≤ 2n - 2` for the 4 cancelled quadratic rules (`κ = true`, `1 ⊕ α ⊕ β = false`);
   - `deg = 2n - 1` with unique top monomial `x_{-n+2} ⋯ x_n` for the 4 maximal quadratic rules
     (`κ = true`, `1 ⊕ α ⊕ β = true`, `maximal_degree_2n_minus_1`,
     `rule30_maximal_degree_2n_minus_1`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30MaximalDegreeDichotomy

open Rule30WedgeParity Rule30TopCoefficient

/-! ## Discrete Boolean derivatives on `Int → Bool` -/

/-- Update coordinate `q : Int` of a two-sided row `x : Int → Bool` to `b`. -/
def updI (x : Int → Bool) (q : Int) (b : Bool) : Int → Bool :=
  fun i => if i = q then b else x i

theorem updI_other (x : Int → Bool) {q i : Int} (h : i ≠ q) (b : Bool) : updI x q b i = x i := by
  simp [updI, h]

theorem updI_idem (x : Int → Bool) (q : Int) (b c : Bool) :
    updI (updI x q b) q c = updI x q c := by
  funext i
  by_cases h : i = q <;> simp [updI, h]

theorem updI_comm (x : Int → Bool) {p q : Int} (h : p ≠ q) (b c : Bool) :
    updI (updI x p b) q c = updI (updI x q c) p b := by
  funext i
  by_cases hq : i = q <;> by_cases hp : i = p <;> simp [updI, hq, hp] <;> omega

/-- First-order discrete Boolean derivative with respect to cell `q : Int`. -/
def deriv1 (q : Int) (F : (Int → Bool) → Bool) (x : Int → Bool) : Bool :=
  xor (F (updI x q false)) (F (updI x q true))

/-- Iterated discrete Boolean derivative along a list of coordinates `M : List Int`.
When `M.Nodup`, `derivList M F (fun _ => false)` is the `𝔽₂` ANF coefficient of `∏_{q ∈ M} x_q`. -/
def derivList : List Int → ((Int → Bool) → Bool) → (Int → Bool) → Bool
  | [], F => F
  | q :: M, F => deriv1 q (derivList M F)

/-- `F` is independent of cell `q`. -/
def IndepI (q : Int) (F : (Int → Bool) → Bool) : Prop :=
  ∀ x b, F (updI x q b) = F x

theorem deriv1_const (q : Int) (c : Bool) : deriv1 q (fun _ => c) = fun _ => false := by
  funext x
  simp [deriv1]

theorem deriv1_xor (q : Int) (F G : (Int → Bool) → Bool) :
    deriv1 q (fun x => xor (F x) (G x)) = fun x => xor (deriv1 q F x) (deriv1 q G x) := by
  funext x
  unfold deriv1
  dsimp only
  generalize F (updI x q false) = a
  generalize G (updI x q false) = b
  generalize F (updI x q true) = c
  generalize G (updI x q true) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem deriv1_and_const_left (q : Int) (c : Bool) (F : (Int → Bool) → Bool) :
    deriv1 q (fun x => c && F x) = fun x => c && deriv1 q F x := by
  funext x
  cases c <;> simp [deriv1]

theorem deriv1_of_indepI {q : Int} {F : (Int → Bool) → Bool} (h : IndepI q F) :
    deriv1 q F = fun _ => false := by
  funext x
  unfold deriv1
  rw [h x false, h x true, Bool.xor_self]

theorem deriv1_comm (p q : Int) (F : (Int → Bool) → Bool) :
    deriv1 p (deriv1 q F) = deriv1 q (deriv1 p F) := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · funext x
    unfold deriv1
    rw [updI_comm x hpq false false, updI_comm x hpq false true,
      updI_comm x hpq true false, updI_comm x hpq true true]
    generalize F (updI (updI x q false) p false) = a
    generalize F (updI (updI x q true) p false) = b
    generalize F (updI (updI x q false) p true) = c
    generalize F (updI (updI x q true) p true) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem derivList_deriv1_comm : ∀ (M : List Int) (q : Int) (F : (Int → Bool) → Bool),
    derivList M (deriv1 q F) = deriv1 q (derivList M F)
  | [], _, _ => rfl
  | p :: M, q, F => by
    show deriv1 p (derivList M (deriv1 q F)) = deriv1 q (deriv1 p (derivList M F))
    rw [derivList_deriv1_comm M q F, deriv1_comm]

theorem derivList_const_nonempty : ∀ {M : List Int}, M ≠ [] → ∀ (c : Bool),
    derivList M (fun _ => c) = fun _ => false
  | [], h, _ => absurd rfl h
  | [q], _, c => deriv1_const q c
  | q :: p :: M, _, c => by
    show deriv1 q (derivList (p :: M) (fun _ => c)) = fun _ => false
    rw [derivList_const_nonempty (List.cons_ne_nil p M) c, deriv1_const]

theorem derivList_xor : ∀ (M : List Int) (F G : (Int → Bool) → Bool),
    derivList M (fun x => xor (F x) (G x)) = fun x => xor (derivList M F x) (derivList M G x)
  | [], _, _ => rfl
  | q :: M, F, G => by
    show deriv1 q (derivList M (fun x => xor (F x) (G x))) = _
    rw [derivList_xor M F G, deriv1_xor]
    rfl

theorem derivList_and_const_left : ∀ (M : List Int) (c : Bool) (F : (Int → Bool) → Bool),
    derivList M (fun x => c && F x) = fun x => c && derivList M F x
  | [], _, _ => rfl
  | q :: M, c, F => by
    show deriv1 q (derivList M (fun x => c && F x)) = _
    rw [derivList_and_const_left M c F, deriv1_and_const_left]
    rfl

theorem indepI_deriv1 {p q : Int} {F : (Int → Bool) → Bool} (h : IndepI q F) :
    IndepI q (deriv1 p F) := by
  by_cases hpq : p = q
  · subst hpq
    rw [deriv1_of_indepI h]
    exact fun _ _ => rfl
  · intro x b
    unfold deriv1
    rw [updI_comm x (Ne.symm hpq) b false, updI_comm x (Ne.symm hpq) b true, h, h]

theorem indepI_derivList {q : Int} {F : (Int → Bool) → Bool} (h : IndepI q F) :
    ∀ (M : List Int), IndepI q (derivList M F)
  | [] => h
  | _ :: M => indepI_deriv1 (indepI_derivList h M)

theorem derivList_eq_false_of_mem_indepI {q : Int} {F : (Int → Bool) → Bool} (hI : IndepI q F) :
    ∀ {M : List Int}, q ∈ M → derivList M F = fun _ => false
  | [], hmem => nomatch hmem
  | a :: M, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact deriv1_of_indepI (indepI_derivList hI M)
    · show deriv1 a (derivList M F) = fun _ => false
      rw [derivList_eq_false_of_mem_indepI hI hm, deriv1_const]

/-! ## Extracting a coordinate from a `Nodup` list and integer interval pigeonhole -/

/-- Pull an element `q ∈ M` to the front of a duplicate-free list `M`, preserving `derivList`. -/
theorem extract_mem_nodup {q : Int} : ∀ {M : List Int}, M.Nodup → q ∈ M →
    ∃ R : List Int, R.Nodup ∧ q ∉ R ∧ R.length + 1 = M.length ∧
      (∀ z, z ∈ R ↔ z ∈ M ∧ z ≠ q) ∧
      (∀ F, derivList M F = deriv1 q (derivList R F))
  | [], _, hmem => nomatch hmem
  | a :: M', hnd, hmem => by
    obtain ⟨haM', hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hqa : q = a
    · subst hqa
      refine ⟨M', hnd', haM', rfl, fun z => ?_, fun _ => rfl⟩
      constructor
      · intro hz; exact ⟨List.mem_cons_of_mem _ hz, fun h => haM' (h ▸ hz)⟩
      · rintro ⟨hz, hne⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact absurd rfl hne
        · exact hz'
    · have hqM' : q ∈ M' := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact absurd rfl hqa
        · exact hm
      obtain ⟨R', hRnd, hqR', hRlen, hRmem, hRder⟩ := extract_mem_nodup hnd' hqM'
      have haR' : a ∉ R' := fun ha => haM' ((hRmem a).mp ha).1
      refine ⟨a :: R', List.nodup_cons.mpr ⟨haR', hRnd⟩, ?_, by simp [hRlen], fun z => ?_, fun F => ?_⟩
      · intro hq
        rcases List.mem_cons.mp hq with h1 | h2
        · exact hqa h1
        · exact hqR' h2
      · constructor
        · intro hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨List.mem_cons_self, Ne.symm hqa⟩
          · obtain ⟨hm, hne⟩ := (hRmem z).mp hz'
            exact ⟨List.mem_cons_of_mem _ hm, hne⟩
        · rintro ⟨hz, hne⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((hRmem z).mpr ⟨hz', hne⟩)
      · show deriv1 a (derivList M' F) = deriv1 q (deriv1 a (derivList R' F))
        rw [hRder F, deriv1_comm]

/-- Pigeonhole bound: a `Nodup` list inside `[lo, lo + N)` has length at most `N`. -/
theorem nodup_length_le_range : ∀ (N : Nat) (lo : Int) (L : List Int),
    L.Nodup → (∀ z ∈ L, lo ≤ z ∧ z < lo + (N : Int)) → L.length ≤ N
  | 0, lo, L, _, hrange => by
    cases L with
    | nil => exact Nat.le_refl 0
    | cons a _ =>
      have := hrange a List.mem_cons_self
      omega
  | N + 1, lo, L, hnd, hrange => by
    by_cases htop : (lo + (N : Int)) ∈ L
    · obtain ⟨R, hRnd, _, hRlen, hRmem, _⟩ := extract_mem_nodup hnd htop
      have ih := nodup_length_le_range N lo R hRnd (fun z hz => by
        obtain ⟨hzL, hne⟩ := (hRmem z).mp hz
        have h := hrange z hzL
        omega)
      omega
    · have ih := nodup_length_le_range N lo L hnd (fun z hz => by
        have h := hrange z hz
        have hne : z ≠ lo + (N : Int) := fun heq => htop (heq ▸ hz)
        omega)
      omega

/-- Pigeonhole surjectivity: a `Nodup` list of length `≥ N` inside `[lo, lo + N)` contains every
integer in `[lo, lo + N)`. -/
theorem nodup_mem_of_length_eq_range (N : Nat) (lo : Int) (L : List Int)
    (hnd : L.Nodup) (hrange : ∀ z ∈ L, lo ≤ z ∧ z < lo + (N : Int))
    (hlen : N ≤ L.length) {w : Int} (hw : lo ≤ w ∧ w < lo + (N : Int)) : w ∈ L := by
  by_cases hmem : w ∈ L
  · exact hmem
  · exfalso
    have hnd' : (w :: L).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
    have hle := nodup_length_le_range N lo (w :: L) hnd' (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hw
      · exact hrange z hz')
    simp only [List.length_cons] at hle
    omega

theorem exists_outside_or_all_in (lo hi : Int) : ∀ (L : List Int),
    (∃ z ∈ L, z < lo ∨ hi < z) ∨ (∀ z ∈ L, lo ≤ z ∧ z ≤ hi)
  | [] => Or.inr (fun _ h => nomatch h)
  | a :: L => by
    by_cases ha : lo ≤ a ∧ a ≤ hi
    · rcases exists_outside_or_all_in lo hi L with ⟨z, hz, hout⟩ | hall
      · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, hout⟩
      · exact Or.inr (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha
          · exact hall z hz')
    · exact Or.inl ⟨a, List.mem_cons_self, by omega⟩

/-! ## Light-cone locality, affine rules, and leftmost/second-leftmost diagonals -/

theorem evolveC_congr (p : Coef) : ∀ (t : Nat) (q : Int) (x y : Int → Bool),
    (∀ i, q - (t : Int) ≤ i → i ≤ q + (t : Int) → x i = y i) →
    evolveC p t x q = evolveC p t y q
  | 0, q, x, y, h => h q (by omega) (by omega)
  | t + 1, q, x, y, h => by
    show xor (evolveC p t x (q - 1)) (p.g (evolveC p t x q) (evolveC p t x (q + 1))) =
      xor (evolveC p t y (q - 1)) (p.g (evolveC p t y q) (evolveC p t y (q + 1)))
    rw [evolveC_congr p t (q - 1) x y (fun i h1 h2 => h i (by omega) (by omega)),
      evolveC_congr p t q x y (fun i h1 h2 => h i (by omega) (by omega)),
      evolveC_congr p t (q + 1) x y (fun i h1 h2 => h i (by omega) (by omega))]

theorem indepI_evolveC_outside (p : Coef) (t : Nat) (q z : Int)
    (hout : z < q - (t : Int) ∨ q + (t : Int) < z) :
    IndepI z (fun x => evolveC p t x q) := by
  intro x b
  apply evolveC_congr
  intro i h1 h2
  exact updI_other x (by omega) b

theorem derivList_evolveC_outside (p : Coef) (t : Nat) (q : Int) {M : List Int}
    (hout : ∃ z ∈ M, z < q - (t : Int) ∨ q + (t : Int) < z) :
    derivList M (fun x => evolveC p t x q) = fun _ => false := by
  obtain ⟨z, hz, hzout⟩ := hout
  exact derivList_eq_false_of_mem_indepI (indepI_evolveC_outside p t q z hzout) hz

/-- Left-permutivity on the leftmost light-cone diagonal `q - t`: its first derivative is `true`. -/
theorem deriv1_evolveC_leftmost (p : Coef) : ∀ (t : Nat) (q : Int),
    deriv1 (q - (t : Int)) (fun x => evolveC p t x q) = fun _ => true
  | 0, q => by
    funext x
    have e : q - ((0 : Nat) : Int) = q := by omega
    rw [e]
    show xor (updI x q false q) (updI x q true q) = true
    simp [updI]
  | t + 1, q => by
    have e1 : q - ((t + 1 : Nat) : Int) = (q - 1) - (t : Int) := by omega
    have hpg : IndepI (q - ((t + 1 : Nat) : Int))
        (fun x => p.g (evolveC p t x q) (evolveC p t x (q + 1))) := by
      intro x b
      have h0 : evolveC p t (updI x (q - ((t + 1 : Nat) : Int)) b) q = evolveC p t x q :=
        indepI_evolveC_outside p t q (q - ((t + 1 : Nat) : Int)) (by omega) x b
      have h1 : evolveC p t (updI x (q - ((t + 1 : Nat) : Int)) b) (q + 1) = evolveC p t x (q + 1) :=
        indepI_evolveC_outside p t (q + 1) (q - ((t + 1 : Nat) : Int)) (by omega) x b
      dsimp only
      rw [h0, h1]
    show deriv1 (q - ((t + 1 : Nat) : Int))
      (fun x => xor (evolveC p t x (q - 1)) (p.g (evolveC p t x q) (evolveC p t x (q + 1)))) = _
    rw [deriv1_xor, deriv1_of_indepI hpg, e1, deriv1_evolveC_leftmost p t (q - 1)]
    rfl

/-- Any `Nodup` monomial of length `≥ 2` containing the leftmost cell `q - t` vanishes. -/
theorem derivList_evolveC_leftmost_zero (p : Coef) (t : Nat) (q : Int) {M : List Int}
    (hnd : M.Nodup) (hmem : (q - (t : Int)) ∈ M) (hlen : 2 ≤ M.length) :
    derivList M (fun x => evolveC p t x q) = fun _ => false := by
  obtain ⟨R, _, _, hRlen, _, hRder⟩ := extract_mem_nodup hnd hmem
  rw [hRder, ← derivList_deriv1_comm, deriv1_evolveC_leftmost]
  apply derivList_const_nonempty
  intro hnil
  rw [hnil] at hRlen
  simp at hRlen
  omega

/-- Affine rules (`κ = false`): every monomial list `M` of length `≥ 2` vanishes identically. -/
theorem derivList_affine_ge_two_zero (p : Coef) (hκ : p.κ = false) :
    ∀ (t : Nat) (q : Int) {M : List Int}, 2 ≤ M.length →
      derivList M (fun x => evolveC p t x q) = fun _ => false
  | 0, q, M, hlen => by
    cases M with
    | nil => simp at hlen
    | cons a M1 =>
      cases M1 with
      | nil => simp at hlen
      | cons b R =>
        show deriv1 a (deriv1 b (derivList R (fun x => x q))) = fun _ => false
        rw [← derivList_deriv1_comm R b]
        by_cases hbq : b = q
        · subst hbq
          have h1 : deriv1 b (fun x : Int → Bool => x b) = fun _ => true := by
            funext x; simp [deriv1, updI]
          rw [h1]
          exact derivList_const_nonempty (List.cons_ne_nil a R) true
        · have h1 : deriv1 b (fun x : Int → Bool => x q) = fun _ => false :=
            deriv1_of_indepI (fun x c => updI_other x (Ne.symm hbq) c)
          rw [h1]
          exact derivList_const_nonempty (List.cons_ne_nil a R) false
  | t + 1, q, M, hlen => by
    have hg : ∀ b c : Bool, p.g b c = xor p.γ (xor (p.α && b) (p.β && c)) := by
      intro b c; simp [Coef.g, hκ]
    have hstep : (fun x => evolveC p (t + 1) x q) = fun x =>
        xor (evolveC p t x (q - 1))
          (xor p.γ (xor (p.α && evolveC p t x q) (p.β && evolveC p t x (q + 1)))) := by
      funext x; show xor _ (p.g _ _) = _; rw [hg]
    have hne : M ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [hstep, derivList_xor, derivList_xor, derivList_xor,
      derivList_const_nonempty hne p.γ,
      derivList_and_const_left, derivList_and_const_left,
      derivList_affine_ge_two_zero p hκ t (q - 1) hlen,
      derivList_affine_ge_two_zero p hκ t q hlen,
      derivList_affine_ge_two_zero p hκ t (q + 1) hlen]
    funext x
    simp

/-- Second-leftmost diagonal telescoping (`q - (t + 1) + 1`): for all `t : Nat`, taking the
derivative at `q - (t + 1) + 1 = q - t` shifts the second-diagonal derivative to `(t, q - 1)` plus
`α ⊕ (κ && evolveC p t x (q + 1))`. -/
theorem deriv1_evolveC_second_leftmost (p : Coef) (t : Nat) (q : Int) :
    deriv1 (q - ((t + 1 : Nat) : Int) + 1) (fun x => evolveC p (t + 1) x q)
      = fun x => xor (deriv1 ((q - 1) - (t : Int) + 1) (fun y => evolveC p t y (q - 1)) x)
                     (xor p.α (p.κ && evolveC p t x (q + 1))) := by
  let z : Int := q - ((t + 1 : Nat) : Int) + 1
  have hz1 : z = (q - 1) - (t : Int) + 1 := by omega
  have hz0 : z = q - (t : Int) := by omega
  show deriv1 z (fun x => xor (evolveC p t x (q - 1)) (p.g (evolveC p t x q) (evolveC p t x (q + 1)))) = _
  rw [deriv1_xor, ← hz1]
  funext x
  congr 1
  unfold deriv1
  dsimp only
  have hc0 : evolveC p t (updI x z false) (q + 1) = evolveC p t x (q + 1) :=
    indepI_evolveC_outside p t (q + 1) z (by omega) x false
  have hc1 : evolveC p t (updI x z true) (q + 1) = evolveC p t x (q + 1) :=
    indepI_evolveC_outside p t (q + 1) z (by omega) x true
  have hb : xor (evolveC p t (updI x z false) q) (evolveC p t (updI x z true) q) = true := by
    have := congrFun (deriv1_evolveC_leftmost p t q) x
    rwa [← hz0] at this
  have hbt : evolveC p t (updI x z true) q = !(evolveC p t (updI x z false) q) := by
    generalize evolveC p t (updI x z false) q = u at hb ⊢
    generalize evolveC p t (updI x z true) q = v at hb ⊢
    cases u <;> cases v <;> simp_all
  rw [hc0, hc1, hbt]
  exact g_diff p _ _

/-! ## Universal ANF degree upper bound `2n - 1` for `n ≥ 2` -/

theorem derivList_evolveC_one_ge_three_zero (p : Coef) (q : Int) {M : List Int}
    (hnd : M.Nodup) (hlen : 3 ≤ M.length) :
    derivList M (fun x => evolveC p 1 x q) = fun _ => false := by
  rcases exists_outside_or_all_in (q - 1) (q + 1) M with hout | hin
  · exact derivList_evolveC_outside p 1 q (by
      obtain ⟨z, hz, hzo⟩ := hout
      exact ⟨z, hz, by omega⟩)
  · have hmem : (q - 1) ∈ M := nodup_mem_of_length_eq_range 3 (q - 1) M hnd
      (fun z hz => by have := hin z hz; omega) hlen (by omega)
    exact derivList_evolveC_leftmost_zero p 1 q hnd (by simpa using hmem) (by omega)

/-- Second-leftmost vanishing: for `t = m + 2 ≥ 2`, any duplicate-free monomial
`q - t + 1 :: R` with `2t - 1 ≤ |R|` (total degree `≥ 2t`) vanishes identically. -/
theorem derivList_second_leftmost_zero (p : Coef) :
    ∀ (m : Nat) (q : Int) {R : List Int},
      ((q - ((m + 2 : Nat) : Int) + 1) :: R).Nodup →
      2 * m + 3 ≤ R.length →
      derivList ((q - ((m + 2 : Nat) : Int) + 1) :: R) (fun x => evolveC p (m + 2) x q) = fun _ => false
  | 0, q, R, hnd, hlen => by
    have hstep := deriv1_evolveC_second_leftmost p 1 q
    have hne : R ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have e1 : (q - 1) - ((1 : Nat) : Int) + 1 = q - ((2 : Nat) : Int) + 1 := by omega
    show deriv1 (q - ((2 : Nat) : Int) + 1) (derivList R (fun x => evolveC p (1 + 1) x q)) = fun _ => false
    rw [← derivList_deriv1_comm R, hstep, e1,
      derivList_xor, derivList_xor, derivList_const_nonempty hne p.α, derivList_and_const_left]
    have h1 : derivList R (deriv1 (q - ((2 : Nat) : Int) + 1) (fun y => evolveC p 1 y (q - 1))) =
        fun _ => false := by
      rw [derivList_deriv1_comm]
      exact derivList_evolveC_one_ge_three_zero p (q - 1) hnd (by simp; omega)
    have h2 : derivList R (fun x => evolveC p 1 x (q + 1)) = fun _ => false :=
      derivList_evolveC_one_ge_three_zero p (q + 1) (List.nodup_cons.mp hnd).2 (by omega)
    rw [h1, h2]
    funext x; simp
  | m + 1, q, R, hnd, hlen => by
    have hstep := deriv1_evolveC_second_leftmost p (m + 2) q
    have hne : R ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have e1 : (q - 1) - ((m + 2 : Nat) : Int) + 1 = q - ((m + 3 : Nat) : Int) + 1 := by omega
    have e2 : m + 1 + 2 = m + 3 := by omega
    show deriv1 (q - ((m + 1 + 2 : Nat) : Int) + 1)
      (derivList R (fun x => evolveC p ((m + 2) + 1) x q)) = fun _ => false
    rw [← derivList_deriv1_comm R, show q - ((m + 1 + 2 : Nat) : Int) + 1 = q - (((m + 2) + 1 : Nat) : Int) + 1 by omega,
      hstep, e1, derivList_xor, derivList_xor, derivList_const_nonempty hne p.α, derivList_and_const_left]
    have hnd1 : (((q - 1) - ((m + 2 : Nat) : Int) + 1) :: R).Nodup := by
      rw [e1, ← e2]; exact hnd
    have h1 : derivList R (deriv1 (q - ((m + 3 : Nat) : Int) + 1) (fun y => evolveC p (m + 2) y (q - 1))) =
        fun _ => false := by
      rw [derivList_deriv1_comm, ← e1]
      exact derivList_second_leftmost_zero p m (q - 1) hnd1 (by omega)
    have hRnd : R.Nodup := (List.nodup_cons.mp hnd).2
    have h2 : derivList R (fun x => evolveC p (m + 2) x (q + 1)) = fun _ => false := by
      rcases exists_outside_or_all_in ((q + 1) - ((m + 2 : Nat) : Int)) ((q + 1) + ((m + 2 : Nat) : Int)) R
        with hout | hin
      · exact derivList_evolveC_outside p (m + 2) (q + 1) hout
      · have hmem : ((q + 1) - ((m + 2 : Nat) : Int)) ∈ R :=
          nodup_mem_of_length_eq_range (2 * m + 5) ((q + 1) - ((m + 2 : Nat) : Int)) R hRnd
            (fun z hz => by have := hin z hz; omega) hlen (by omega)
        exact derivList_evolveC_leftmost_zero p (m + 2) (q + 1) hRnd hmem (by omega)
    rw [h1, h2]
    funext x; simp

/-- ANF degree upper bound `2n - 1`: for every left-permutive rule `p : Coef`,
every `n ≥ 2`, every column `q : Int`, and every duplicate-free coordinate list `M` of length
`2n ≤ M.length`, `derivList M (fun x => evolveC p n x q) = fun _ => false`. -/
theorem derivList_evolveC_ge_two_mul_zero (p : Coef) {n : Nat} (hn : 2 ≤ n) (q : Int)
    {M : List Int} (hnd : M.Nodup) (hlen : 2 * n ≤ M.length) :
    derivList M (fun x => evolveC p n x q) = fun _ => false := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases exists_outside_or_all_in (q - ((m + 2 : Nat) : Int)) (q + ((m + 2 : Nat) : Int)) M
    with hout | hin
  · exact derivList_evolveC_outside p (m + 2) q hout
  · by_cases hleft : (q - ((m + 2 : Nat) : Int)) ∈ M
    · exact derivList_evolveC_leftmost_zero p (m + 2) q hnd hleft (by omega)
    · have hin2 : ∀ z ∈ M, q - ((m + 2 : Nat) : Int) + 1 ≤ z ∧
          z < (q - ((m + 2 : Nat) : Int) + 1) + ((2 * m + 4 : Nat) : Int) := by
        intro z hz
        have h := hin z hz
        have hne : z ≠ q - ((m + 2 : Nat) : Int) := fun heq => hleft (heq ▸ hz)
        omega
      have hsec : (q - ((m + 2 : Nat) : Int) + 1) ∈ M :=
        nodup_mem_of_length_eq_range (2 * m + 4) (q - ((m + 2 : Nat) : Int) + 1) M hnd hin2
          (by omega) (by omega)
      obtain ⟨R, hRnd, hqR, hRlen, _, hRder⟩ := extract_mem_nodup hnd hsec
      rw [hRder]
      exact derivList_second_leftmost_zero p m q (List.nodup_cons.mpr ⟨hqR, hRnd⟩) (by omega)

/-! ## Uniqueness at degree `2n - 1` for `n ≥ 3` -/

/-- For `n ≥ 3`, any duplicate-free monomial `M` of length `2n - 1` containing the
second-leftmost cell `q - n + 1` vanishes identically. -/
theorem derivList_2n_minus_1_second_leftmost_zero (p : Coef) {n : Nat} (hn : 3 ≤ n) (q : Int)
    {M : List Int} (hnd : M.Nodup) (hmem : (q - (n : Int) + 1) ∈ M)
    (hlen : 2 * n - 1 ≤ M.length) :
    derivList M (fun x => evolveC p n x q) = fun _ => false := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  have ht : 2 ≤ t := by omega
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  obtain ⟨R, hRnd, hqR, hRlen, _, hRder⟩ := extract_mem_nodup hnd hmem
  have hne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
  have hstep := deriv1_evolveC_second_leftmost p (m + 2) q
  have e1 : (q - 1) - ((m + 2 : Nat) : Int) + 1 = q - ((m + 2 + 1 : Nat) : Int) + 1 := by omega
  rw [hRder, ← derivList_deriv1_comm, hstep, e1,
    derivList_xor, derivList_xor, derivList_const_nonempty hne p.α, derivList_and_const_left]
  have hnd1 : (((q - 1) - ((m + 2 : Nat) : Int) + 1) :: R).Nodup := by
    rw [e1]; exact List.nodup_cons.mpr ⟨hqR, hRnd⟩
  have h1 : derivList R (deriv1 (q - ((m + 2 + 1 : Nat) : Int) + 1) (fun y => evolveC p (m + 2) y (q - 1))) =
      fun _ => false := by
    rw [derivList_deriv1_comm, ← e1]
    exact derivList_second_leftmost_zero p m (q - 1) hnd1 (by omega)
  have h2 : derivList R (fun x => evolveC p (m + 2) x (q + 1)) = fun _ => false :=
    derivList_evolveC_ge_two_mul_zero p (by omega) (q + 1) hRnd (by omega)
  rw [h1, h2]
  funext x; simp

/-- Uniqueness at degree `2n - 1` (`n ≥ 3`): if `M.Nodup` has `2n - 1 ≤ M.length` and
`derivList M (fun x => evolveC p n x q)` is not identically `false`, then `M` has length `2n - 1`
and contains every cell of `[q - n + 2, q + n]`. Equivalently, if `∃ z ∈ M, z < q - n + 2 ∨ q + n < z`,
then `derivList M (fun x => evolveC p n x q) = fun _ => false`. -/
theorem derivList_2n_minus_1_outside_rightWindow_zero (p : Coef) {n : Nat} (hn : 3 ≤ n) (q : Int)
    {M : List Int} (hnd : M.Nodup) (hlen : 2 * n - 1 ≤ M.length)
    (hout : ∃ z ∈ M, z < q - (n : Int) + 2 ∨ q + (n : Int) < z) :
    derivList M (fun x => evolveC p n x q) = fun _ => false := by
  obtain ⟨z, hz, hzout⟩ := hout
  by_cases hcone : z < q - (n : Int) ∨ q + (n : Int) < z
  · exact derivList_evolveC_outside p n q ⟨z, hz, hcone⟩
  · by_cases hleft : z = q - (n : Int)
    · exact derivList_evolveC_leftmost_zero p n q hnd (hleft ▸ hz) (by omega)
    · have hsec : z = q - (n : Int) + 1 := by omega
      exact derivList_2n_minus_1_second_leftmost_zero p hn q hnd (hsec ▸ hz) hlen

/-! ## Bridge to `psum` and `Rule30TopCoefficient.top_coefficient_rows` -/

/-- The `k` rightmost window coordinates `[n - (k - 1), …, n]`. -/
def rightCoords (n : Int) : Nat → List Int
  | 0 => []
  | k + 1 => (n - (k : Int)) :: rightCoords n k

theorem rightCoords_length (n : Int) : ∀ k : Nat, (rightCoords n k).length = k
  | 0 => rfl
  | k + 1 => by simp [rightCoords, rightCoords_length n k]

theorem mem_rightCoords (n : Int) : ∀ (k : Nat) (z : Int),
    z ∈ rightCoords n k ↔ n - (k : Int) < z ∧ z ≤ n
  | 0, z => by
    simp only [rightCoords, List.not_mem_nil, false_iff]
    omega
  | k + 1, z => by
    simp only [rightCoords, List.mem_cons, mem_rightCoords n k z]
    omega

theorem rightCoords_nodup (n : Int) : ∀ k : Nat, (rightCoords n k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => List.nodup_cons.mpr ⟨by rw [mem_rightCoords]; omega, rightCoords_nodup n k⟩

theorem rowW_zero (n : Nat) : rowW n (fun _ => false) = (fun _ => false) := by
  funext i
  unfold rowW
  split <;> rfl

theorem rowW_upd (n k : Nat) (hk : k ≤ 2 * n) (c : Nat → Bool) (b : Bool) :
    rowW n (upd c k b) = updI (rowW n c) ((n : Int) - (k : Int)) b := by
  funext i
  unfold rowW updI upd
  by_cases hik : i = (n : Int) - (k : Int)
  · subst hik
    have hw : -(n : Int) ≤ (n : Int) - (k : Int) ∧ (n : Int) - (k : Int) ≤ (n : Int) := by omega
    have hnat : ((n : Int) - ((n : Int) - (k : Int))).toNat = k := by omega
    simp [hw, hnat]
  · simp only [hik, ↓reduceIte]
    by_cases hw : -(n : Int) ≤ i ∧ i ≤ (n : Int)
    · have hne : ((n : Int) - i).toNat ≠ k := by omega
      simp [hw, hne]
    · simp [hw]

/-- `psum 0 k` over `rowW n c` equals the `k`-fold discrete derivative `derivList (rightCoords n k)` at `0`. -/
theorem psum_rowW_eq_derivList (n : Nat) :
    ∀ (k : Nat), k ≤ 2 * n + 1 → ∀ (G : (Int → Bool) → Bool),
      psum 0 k (fun c => G (rowW n c)) = derivList (rightCoords (n : Int) k) G (fun _ => false)
  | 0, _, G => by
    show G (rowW n (fun _ => false)) = G (fun _ => false)
    rw [rowW_zero]
  | k + 1, hk, G => by
    have hk' : k ≤ 2 * n := by omega
    show xor (psum 0 k (fun c => G (rowW n (upd c (0 + k) false))))
             (psum 0 k (fun c => G (rowW n (upd c (0 + k) true)))) =
      deriv1 ((n : Int) - (k : Int)) (derivList (rightCoords (n : Int) k) G) (fun _ => false)
    simp only [Nat.zero_add, rowW_upd n k hk']
    rw [← psum_xor]
    have hfun : (fun c => xor (G (updI (rowW n c) ((n : Int) - (k : Int)) false))
                              (G (updI (rowW n c) ((n : Int) - (k : Int)) true))) =
        (fun c => deriv1 ((n : Int) - (k : Int)) G (rowW n c)) := rfl
    rw [hfun, psum_rowW_eq_derivList n k (by omega) (deriv1 ((n : Int) - (k : Int)) G),
      derivList_deriv1_comm]

theorem psum_congr_below : ∀ (k : Nat) (F G : (Nat → Bool) → Bool),
    (∀ c, (∀ j, k ≤ j → c j = false) → F c = G c) → psum 0 k F = psum 0 k G
  | 0, F, G, h => h (fun _ => false) (fun _ _ => rfl)
  | k + 1, F, G, h => by
    show xor (psum 0 k (fun c => F (upd c (0 + k) false)))
             (psum 0 k (fun c => F (upd c (0 + k) true))) =
         xor (psum 0 k (fun c => G (upd c (0 + k) false)))
             (psum 0 k (fun c => G (upd c (0 + k) true)))
    simp only [Nat.zero_add]
    have hsub : ∀ b : Bool, psum 0 k (fun c => F (upd c k b)) = psum 0 k (fun c => G (upd c k b)) := by
      intro b
      apply psum_congr_below k
      intro c hc
      apply h (upd c k b)
      intro j hj
      rw [upd_other c (by omega) b]
      exact hc j (by omega)
    rw [hsub false, hsub true]

theorem psum_peel_false (k : Nat) (hk : 1 ≤ k) (H : (Nat → Bool) → Bool) :
    psum 0 (k + 1) (fun c => (c k == false) && H c) = psum 0 k H := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  show xor (psum 0 (k' + 1) (fun c => (upd c (0 + (k' + 1)) false (k' + 1) == false) && H (upd c (0 + (k' + 1)) false)))
           (psum 0 (k' + 1) (fun c => (upd c (0 + (k' + 1)) true (k' + 1) == false) && H (upd c (0 + (k' + 1)) true))) = _
  simp only [Nat.zero_add, upd_same]
  have htrue : psum 0 (k' + 1) (fun c => ((true == false) && H (upd c (k' + 1) true))) = false := by
    simp only [beq_false, Bool.not_true, Bool.false_and]
    exact psum_const 0 k' false
  have hfalse : psum 0 (k' + 1) (fun c => ((false == false) && H (upd c (k' + 1) false))) =
      psum 0 (k' + 1) H := by
    apply psum_congr_below (k' + 1)
    intro c hc
    have hupd : upd c (k' + 1) false = c := by
      funext j
      by_cases hj : j = k' + 1
      · subst hj; simp [upd_same, hc _ (Nat.le_refl _)]
      · exact upd_other c hj false
    simp [hupd]
  rw [htrue, hfalse, Bool.xor_false]

/-- ANF coefficient of `rightCoords n (2n - 1)` via `derivList`: for every quadratic
left-permutive rule (`p.κ = true`) and `n ≥ 2`, the `(2n - 1)`-fold discrete derivative along
`[-n + 2, …, n]` at `0` equals `1 ⊕ α ⊕ β`. -/
theorem derivList_rightCoords_top (p : Coef) (hκ : p.κ = true) {n : Nat} (hn : 2 ≤ n) :
    derivList (rightCoords (n : Int) (2 * n - 1)) (fun x => evolveC p n x 0) (fun _ => false)
      = xor (xor true p.α) p.β := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hlen : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  rw [hlen, ← psum_rowW_eq_derivList (m + 2) (2 * m + 3) (by omega) (fun x => evolveC p (m + 2) x 0)]
  have htop := top_coefficient_rows p hκ m
  have hp1 := psum_peel_false (2 * m + 4) (by omega)
    (fun c => (c (2 * m + 3) == false) && evolveC p (m + 2) (rowW (m + 2) c) 0)
  have hp2 := psum_peel_false (2 * m + 3) (by omega)
    (fun c => evolveC p (m + 2) (rowW (m + 2) c) 0)
  have hassoc : (fun c : Nat → Bool => (c (2 * m + 4) == false) && (c (2 * m + 3) == false)
      && evolveC p (m + 2) (rowW (m + 2) c) 0) =
      (fun c => (c (2 * m + 4) == false) && ((c (2 * m + 3) == false)
      && evolveC p (m + 2) (rowW (m + 2) c) 0)) := by
    funext c; rw [Bool.and_assoc]
  rw [hassoc, show 2 * m + 5 = (2 * m + 4) + 1 from rfl, hp1,
    show 2 * m + 4 = (2 * m + 3) + 1 from rfl, hp2] at htop
  exact htop

/-- Any duplicate-free list `M` of length `2n - 1` contained in `[q - n + 2, q + n]` produces the
exact same `derivList` operator as `rightCoords (q + n) (2n - 1)`. -/
theorem derivList_eq_rightCoords_of_subset {K : Nat} {hi : Int} :
    ∀ {M : List Int}, M.Nodup → M.length = K →
      (∀ z ∈ M, hi - (K : Int) < z ∧ z ≤ hi) →
      ∀ (F : (Int → Bool) → Bool), derivList M F = derivList (rightCoords hi K) F := by
  induction K with
  | zero =>
    intro M _ hlen _ F
    cases M with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ K ih =>
    intro M hnd hlen hsub F
    have hlow : (hi - ((K + 1 : Nat) : Int) + 1) ∈ M :=
      nodup_mem_of_length_eq_range (K + 1) (hi - ((K + 1 : Nat) : Int) + 1) M hnd
        (fun z hz => by have := hsub z hz; omega) (by omega) (by omega)
    have heq : hi - ((K + 1 : Nat) : Int) + 1 = hi - (K : Int) := by omega
    rw [heq] at hlow
    obtain ⟨R, hRnd, _, hRlen, hRmem, hRder⟩ := extract_mem_nodup hnd hlow
    rw [hRder F, ih hRnd (by omega) (fun z hz => by
      obtain ⟨hzM, hne⟩ := (hRmem z).mp hz
      have h := hsub z hzM
      omega) F]
    rfl

/-! ## Headline Theorems: ANF Degree Classification -/

/-- Maximal ANF degree `2n - 1` (`1 ⊕ α ⊕ β = true`): for every quadratic left-permutive rule
`p : Coef` (`p.κ = true`) with `1 ⊕ α ⊕ β = true` and every `n ≥ 2`:
1. Every duplicate-free monomial `M` of degree `2n ≤ M.length` vanishes identically;
2. The monomial `rightCoords n (2n - 1) = [-n + 2, …, n]` of degree `2n - 1` has nonzero ANF
   coefficient `true`. -/
theorem maximal_degree_2n_minus_1 (p : Coef) (hκ : p.κ = true)
    (htop : xor (xor true p.α) p.β = true) {n : Nat} (hn : 2 ≤ n) :
    (∀ M : List Int, M.Nodup → 2 * n ≤ M.length →
      derivList M (fun x => evolveC p n x 0) = fun _ => false) ∧
    (rightCoords (n : Int) (2 * n - 1)).Nodup ∧
    (rightCoords (n : Int) (2 * n - 1)).length = 2 * n - 1 ∧
    derivList (rightCoords (n : Int) (2 * n - 1)) (fun x => evolveC p n x 0) (fun _ => false) = true :=
  ⟨fun _ hnd hlen => derivList_evolveC_ge_two_mul_zero p hn 0 hnd hlen,
   rightCoords_nodup (n : Int) (2 * n - 1),
   rightCoords_length (n : Int) (2 * n - 1),
   (derivList_rightCoords_top p hκ hn).trans htop⟩

/-- Maximal ANF degree `2n - 1` for Rule 30 via `derivList` for all `n ≥ 2`. -/
theorem rule30_maximal_degree_2n_minus_1 {n : Nat} (hn : 2 ≤ n) :
    (∀ M : List Int, M.Nodup → 2 * n ≤ M.length →
      derivList M (fun x => evolveC rule30Coef n x 0) = fun _ => false) ∧
    (rightCoords (n : Int) (2 * n - 1)).Nodup ∧
    (rightCoords (n : Int) (2 * n - 1)).length = 2 * n - 1 ∧
    derivList (rightCoords (n : Int) (2 * n - 1)) (fun x => evolveC rule30Coef n x 0) (fun _ => false) = true :=
  maximal_degree_2n_minus_1 rule30Coef rfl rfl hn

/-- Degree drop to `≤ 2n - 2` when `1 ⊕ α ⊕ β = false` and `n ≥ 3` (`degree_drop_2n_minus_1_zero`):
for every quadratic left-permutive rule `p : Coef` (`p.κ = true`) with `1 ⊕ α ⊕ β = false` and
every `n ≥ 3`, every duplicate-free monomial `M` of degree `2n - 1 ≤ M.length` has ANF
coefficient `false` at `0`. -/
theorem degree_drop_2n_minus_1_zero (p : Coef) (hκ : p.κ = true)
    (htop : xor (xor true p.α) p.β = false) {n : Nat} (hn : 3 ≤ n)
    {M : List Int} (hnd : M.Nodup) (hlen : 2 * n - 1 ≤ M.length) :
    derivList M (fun x => evolveC p n x 0) (fun _ => false) = false := by
  by_cases hgt : 2 * n ≤ M.length
  · exact congrFun (derivList_evolveC_ge_two_mul_zero p (by omega) 0 hnd hgt) (fun _ => false)
  · have heq : M.length = 2 * n - 1 := by omega
    rcases exists_outside_or_all_in (0 - (n : Int) + 2) (0 + (n : Int)) M with hout | hin
    · exact congrFun (derivList_2n_minus_1_outside_rightWindow_zero p hn 0 hnd hlen hout) (fun _ => false)
    · have hsub : ∀ z ∈ M, (n : Int) - ((2 * n - 1 : Nat) : Int) < z ∧ z ≤ (n : Int) := by
        intro z hz
        have h := hin z hz
        omega
      rw [derivList_eq_rightCoords_of_subset hnd heq hsub]
      exact (derivList_rightCoords_top p hκ (by omega)).trans htop

/-- Rule 180 degree drop (`rule180_degree_le_2n_minus_2` and `rule180_n2_degree_three`):
at `n = 2`, Rule 180 has a nonzero degree-3 monomial `x_{-1} x_1 x_2` (checked with
`decide +kernel`), whereas for every `n ≥ 3`, all monomials of degree `≥ 2n - 1` vanish. -/
theorem rule180_n2_degree_three :
    derivList [-1, 1, 2] (fun x => evolveC rule180Coef 2 x 0) (fun _ => false) = true := by
  decide +kernel

theorem rule180_degree_le_2n_minus_2 {n : Nat} (hn : 3 ≤ n)
    {M : List Int} (hnd : M.Nodup) (hlen : 2 * n - 1 ≤ M.length) :
    derivList M (fun x => evolveC rule180Coef n x 0) (fun _ => false) = false :=
  degree_drop_2n_minus_1_zero rule180Coef rfl rfl hn hnd hlen

/-- Three-regime 16-rule left-permutive ANF degree dichotomy (`left_permutive_degree_dichotomy`):
across all 16 left-permutive elementary rules `p : Coef` and all `n ≥ 3`:
- If `p.κ = false`, every monomial of degree `≥ 2` vanishes (`deg = 1`);
- If `p.κ = true` and `1 ⊕ p.α ⊕ p.β = false`, every duplicate-free monomial of degree `≥ 2n - 1`
  has zero ANF coefficient (`deg ≤ 2n - 2`);
- If `p.κ = true` and `1 ⊕ p.α ⊕ p.β = true`, the ANF degree is `2n - 1`, and
  `[-n + 2, …, n]` is the unique surviving support of size `2n - 1`. -/
theorem left_permutive_degree_dichotomy (p : Coef) {n : Nat} (hn : 3 ≤ n) :
    (p.κ = false → ∀ M : List Int, 2 ≤ M.length →
      derivList M (fun x => evolveC p n x 0) = fun _ => false) ∧
    (p.κ = true → xor (xor true p.α) p.β = false → ∀ M : List Int, M.Nodup → 2 * n - 1 ≤ M.length →
      derivList M (fun x => evolveC p n x 0) (fun _ => false) = false) ∧
    (p.κ = true → xor (xor true p.α) p.β = true →
      (∀ M : List Int, M.Nodup → 2 * n ≤ M.length →
        derivList M (fun x => evolveC p n x 0) = fun _ => false) ∧
      derivList (rightCoords (n : Int) (2 * n - 1)) (fun x => evolveC p n x 0) (fun _ => false) = true ∧
      (∀ M : List Int, M.Nodup → M.length = 2 * n - 1 →
        (∃ z ∈ M, z < -(n : Int) + 2 ∨ (n : Int) < z) →
        derivList M (fun x => evolveC p n x 0) = fun _ => false)) := by
  refine ⟨fun hκ _ hlen => derivList_affine_ge_two_zero p hκ n 0 hlen,
          fun hκ htop _ hnd hlen => degree_drop_2n_minus_1_zero p hκ htop hn hnd hlen,
          fun hκ htop => ⟨fun _ hnd hlen => derivList_evolveC_ge_two_mul_zero p (by omega) 0 hnd hlen,
            (derivList_rightCoords_top p hκ (by omega)).trans htop,
            fun _ hnd hlen hout => derivList_2n_minus_1_outside_rightWindow_zero p hn 0 hnd (by omega)
              (by obtain ⟨z, hz, hzo⟩ := hout; exact ⟨z, hz, by omega⟩)⟩⟩

end Rule30MaximalDegreeDichotomy
end Ruliology.CellularAutomata
