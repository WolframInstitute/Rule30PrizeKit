module

public import Ruliology.CellularAutomata.Rule30TwoColumnSeparation
public import Ruliology.CellularAutomata.Rule30VacuumHistoryImages

/-!
# Masked classes of two-column words

For a rule `left ⊕ g(center, right)` with `g false r = r` and `g true r = κ`, the right input of a
black center is masked: rule 30 has `κ = 1` and rule 210 has `κ = 0`. A letter `(c, r)` of two
adjacent columns then matters only through its class (`Cls`): `C` for `c = 1`, `A` for `(0, 0)` and
`B` for `(0, 1)`. The value of `g` at the letter depends only on its class (`hC_ofLetter`).

The transducer. Let `ξ` be the class word of the columns `a + 1, a + 2` over the ticks
`0, …, n - 1`, and `β` the cell of column `a + 1` at tick `n`. The class word of the columns
`a, a + 1` over the same ticks is `F κ β ξ`, computed letter by letter by `phi κ` from the class of
the next letter (`F_snoc`, `clsWord_psi`). A class word `ξ` and two bits `β, γ` determine exactly
one two-column word `psi κ ξ β γ` (`psi_inj`, `psi_range`).

The bijection. The two-column words of length `n + 1` are exactly the words `psi κ ξ β γ` with
`ξ` a class word of length `n` (`mem_lang_succ_iff`, `mem_classes`). So the two-column count is four
times the number `K(n)` of class words (`count_succ_eq_four_classes`). A double is a class word `η`
such that `ηA` and `ηB` are both class words. The open words (both extensions realizable) number
twice the doubles (`openCount_succ_eq_two_doubles`), so `K(n + 1) = 2 K(n) + D(n)`
(`classes_succ_eq`). Class words and doubles are computed by tries (`trie`, `dtrie`). The trie of
length `n + 1` is built from the images under `F κ 0` and `F κ 1` of the trie of length `n`
(`mem_doubles_iff`).

Generators. For every `κ`, `F_0(η) A` and `F_0(η) C` are doubles of length `m + 1` whenever `η`
is a double of length `m` (`F0_doubles_subset`). For rule 30 the suffixes `BCA` and `ABB` cross: if
`u BCA` and `u ABB` are class words then `F_0(u) ACA` and `F_0(u) ACC` are doubles
(`cross_swap_BCA_ABB`). For rule 210 the corresponding images differ (`cross_swap_g210_split`),
and the doubles number exactly `2^m` (`doubles_g210`).

On reversed class words encoded by `toPair`, the rule-30 transducer `G true` coincides with
`Rule30VacuumHistoryImages.quotientScan` (`map_toPair_G_eq_quotientScan`).

Reduction of the two-column spectrum to doubles. Evaluating `(dtrie true 3).size = 10` gives
`openCount g30 a 4 = 20`, discharging the length-four premise of
`Rule30TwoColumnSpectrum.spectrum_of_open`. Consequently, if `2^m ≤ (doubles true m).length` for
every `m`, then `count g210 a L < twoColCount a L` (`separation_of_doubles`) and the full ordering
`count g210 a L < count g30 a L < count g90 a L = count g150 a L` (`spectrum_of_doubles`) hold for
every column `a` and length `L ≥ 5`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MaskedClasses

open Rule30Jen Rule30PeriodThreeBackwardPreimage Rule30Realization Rule30TwoColumnEntropy Rule30TwoColumnSpectrum Rule30TwoColumnSeparation

/-! ### Classes, the masked value and the class transducer -/

/-- The three classes of a letter `(c, r)`: `C` for a black center, whose right input is masked,
and `A`, `B` for a white center with right input `0`, `1`. -/
inductive Cls
  | A
  | B
  | C
  deriving DecidableEq

/-- The class of a letter `(center, right)`. -/
def ofLetter : Letter → Cls
  | (true, _) => .C
  | (false, false) => .A
  | (false, true) => .B

/-- The class word of a word. -/
def clsWord (w : List Letter) : List Cls := w.map ofLetter

def isC : Cls → Bool
  | .C => true
  | _ => false

/-- The value `g(center, right)` on a class, for a rule with `g false r = r`, `g true r = κ`. -/
def hC (κ : Bool) : Cls → Bool
  | .A => false
  | .B => true
  | .C => κ

/-- One letter of the transducer: the class `x` read with the next center value `c`. -/
def phi (κ : Bool) : Cls → Bool → Cls
  | .A, c => if c then .C else .A
  | .B, c => if c then .A else .C
  | .C, c => if c then (if κ then .B else .C) else (if κ then .C else .B)

theorem ofLetter_step (κ : Bool) (x : Cls) (c : Bool) :
    ofLetter (xor c (hC κ x), isC x) = phi κ x c := by
  cases x <;> cases c <;> cases κ <;> rfl

theorem hC_ofLetter {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) (c r : Bool) : hC κ (ofLetter (c, r)) = g c r := by
  cases c
  · rw [h0]; cases r <;> rfl
  · rw [h1]; rfl

theorem isC_ofLetter (c r : Bool) : isC (ofLetter (c, r)) = c := by
  cases c <;> cases r <;> rfl

/-- The transducer on reversed class words: the head is read with the next center value `c`. -/
def G (κ : Bool) : Bool → List Cls → List Cls
  | _, [] => []
  | c, x :: r => phi κ x c :: G κ (isC x) r

/-- The transducer on class words: letter `t` is `phi κ ξ_t [ξ_{t+1} = C]`, and the last letter is
read with `β`. -/
def F (κ β : Bool) (ξ : List Cls) : List Cls := (G κ β ξ.reverse).reverse

theorem F_nil (κ β : Bool) : F κ β [] = [] := rfl

theorem F_snoc (κ β : Bool) (ξ : List Cls) (x : Cls) :
    F κ β (ξ ++ [x]) = F κ (isC x) ξ ++ [phi κ x β] := by
  simp [F, G]

theorem length_G (κ : Bool) : ∀ (c : Bool) (r : List Cls), (G κ c r).length = r.length
  | _, [] => rfl
  | c, x :: r => by simp [G, length_G κ (isC x) r]

theorem length_F (κ β : Bool) (ξ : List Cls) : (F κ β ξ).length = ξ.length := by
  simp [F, length_G]

/-- Encode a class by `(isC, isC || hC true)`: `A ↦ (false, false)`, `B ↦ (false, true)`,
`C ↦ (true, true)`. -/
def toPair : Cls → Bool × Bool
  | .A => (false, false)
  | .B => (false, true)
  | .C => (true, true)

/-- On reversed class words encoded by `toPair`, the rule-30 transducer `G true` coincides with
`Rule30VacuumHistoryImages.quotientScan`. -/
theorem map_toPair_G_eq_quotientScan (carry : Bool) : ∀ r : List Cls,
    (G true carry r).map toPair = Rule30VacuumHistoryImages.quotientScan carry (r.map toPair)
  | [] => rfl
  | x :: r => by
    cases x <;> cases carry <;>
      simpa [G, phi, isC, toPair, Rule30VacuumHistoryImages.quotientScan] using
        map_toPair_G_eq_quotientScan _ r

/-! ### The words of a class word -/

/-- The reversed two-column word with reversed class word `r` and last letter `(γ, β)`. -/
def psiRev (κ : Bool) : List Cls → Bool → Bool → List Letter
  | [], β, γ => [(γ, β)]
  | x :: r, β, γ => (γ, β) :: psiRev κ r (isC x) (xor β (hC κ x))

/-- The two-column word of length `ξ.length + 1` at `(a, a+1)` whose column `a+1` and the column
`a+2` east of it have class word `ξ`, with last letter `(γ, β)`. -/
def psi (κ : Bool) (ξ : List Cls) (β γ : Bool) : List Letter := (psiRev κ ξ.reverse β γ).reverse

theorem psi_nil (κ β γ : Bool) : psi κ [] β γ = [(γ, β)] := rfl

theorem psi_snoc (κ : Bool) (ξ : List Cls) (x : Cls) (β γ : Bool) :
    psi κ (ξ ++ [x]) β γ = psi κ ξ (isC x) (xor β (hC κ x)) ++ [(γ, β)] := by
  simp [psi, psiRev]

theorem length_psiRev (κ : Bool) :
    ∀ (r : List Cls) (β γ : Bool), (psiRev κ r β γ).length = r.length + 1
  | [], _, _ => rfl
  | x :: r, β, γ => by simp [psiRev, length_psiRev κ r]

theorem length_psi (κ : Bool) (ξ : List Cls) (β γ : Bool) :
    (psi κ ξ β γ).length = ξ.length + 1 := by
  simp [psi, length_psiRev]

theorem clsWord_psiRev (κ : Bool) : ∀ (r : List Cls) (β γ : Bool),
    clsWord (psiRev κ r β γ) = ofLetter (γ, β) :: G κ β r
  | [], _, _ => rfl
  | x :: r, β, γ => by
    have ih := clsWord_psiRev κ r (isC x) (xor β (hC κ x))
    simp only [clsWord] at ih ⊢
    simp only [psiRev, List.map_cons, ih, G, ofLetter_step]

/-- The class word of a word is the transducer image of the class word east of it. -/
theorem clsWord_psi (κ : Bool) (ξ : List Cls) (β γ : Bool) :
    clsWord (psi κ ξ β γ) = F κ β ξ ++ [ofLetter (γ, β)] := by
  have h := clsWord_psiRev κ ξ.reverse β γ
  simp only [clsWord] at h ⊢
  simp [psi, F, List.map_reverse, h]

theorem psiRev_inj (κ : Bool) : ∀ (r r' : List Cls) (β β' γ γ' : Bool),
    r.length = r'.length → psiRev κ r β γ = psiRev κ r' β' γ' → r = r' ∧ β = β' ∧ γ = γ'
  | [], [], β, β', γ, γ', _, e => by
    simp only [psiRev, List.cons.injEq, Prod.mk.injEq, and_true] at e
    exact ⟨rfl, e.2, e.1⟩
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | x :: r, x' :: r', β, β', γ, γ', hl, e => by
    simp only [psiRev, List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨eg, eb⟩, et⟩ := e
    obtain ⟨rr, ec, eh⟩ := psiRev_inj κ r r' _ _ _ _ (by simpa using hl) et
    subst eg eb rr
    refine ⟨?_, rfl, rfl⟩
    have eh' : hC κ x = hC κ x' := by
      revert eh
      cases β <;> cases hC κ x <;> cases hC κ x' <;> simp
    revert ec eh'
    cases x <;> cases x' <;> cases κ <;> simp [isC, hC]

theorem psi_inj (κ : Bool) {ξ ξ' : List Cls} {β β' γ γ' : Bool} (hl : ξ.length = ξ'.length)
    (e : psi κ ξ β γ = psi κ ξ' β' γ') : ξ = ξ' ∧ β = β' ∧ γ = γ' := by
  unfold psi at e
  obtain ⟨h1, h2, h3⟩ := psiRev_inj κ _ _ _ _ _ _ (by simpa using hl) (List.reverse_inj.1 e)
  exact ⟨List.reverse_inj.1 h1, h2, h3⟩

/-- If `u t = v(t+1) ⊕ g(v t, w t)` for `t < n`, the word
`(u t, v t)_{t ≤ n}` is the word of the class word of `(v t, w t)_{t < n}`. -/
theorem psi_range {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) (u v w : Nat → Bool) :
    ∀ n, (∀ t, t < n → u t = xor (v (t + 1)) (g (v t) (w t))) →
      (List.range (n + 1)).map (fun t => (u t, v t)) =
        psi κ (clsWord ((List.range n).map fun t => (v t, w t))) (v n) (u n)
  | 0, _ => rfl
  | n + 1, rel => by
    rw [List.range_succ, List.map_append, psi_range h0 h1 u v w n (fun t ht => rel t (by omega)),
      List.range_succ, List.map_append]
    simp only [clsWord, List.map_append, List.map_cons, List.map_nil]
    rw [show (List.map ofLetter (List.map (fun t => (v t, w t)) (List.range n)) ++
        [ofLetter (v n, w n)]) = (clsWord ((List.range n).map fun t => (v t, w t))) ++
          [ofLetter (v n, w n)] from rfl, psi_snoc, isC_ofLetter, hC_ofLetter h0 h1,
      ← rel n (by omega)]
    rfl

/-! ### The class language and the bijection -/

/-- `ξ` is the class word of a realizable two-column word of length `n` at the columns `0, 1`. -/
def InR (g : Bool → Bool → Bool) (n : Nat) (ξ : List Cls) : Prop :=
  ∃ y : Int → Bool, clsWord (colWord g 0 n y) = ξ

theorem InR_length {g : Bool → Bool → Bool} {n : Nat} {ξ : List Cls} (h : InR g n ξ) :
    ξ.length = n := by
  obtain ⟨y, rfl⟩ := h
  simp [clsWord, colWord_length]

theorem InR_col {g : Bool → Bool → Bool} {n : Nat} {ξ : List Cls} (b : Int) :
    InR g n ξ ↔ ∃ y : Int → Bool, clsWord (colWord g b n y) = ξ := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun q => y (q - b), ?_⟩
    rw [← colWord_shift g (fun q => y (q - b)) b n]
    congr 2
    funext q
    rw [show q + b - b = q by omega]
  · rintro ⟨y, rfl⟩
    exact ⟨fun q => y (q + b), by rw [colWord_shift]⟩

/-- The two-column words of length `n + 1` at `(a, a + 1)` are
exactly the words `psi κ ξ β γ` of the class words `ξ` of length `n`, with free last letter. -/
theorem mem_lang_succ_iff {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) (a : Int) (n : Nat) (w : List Letter) :
    w ∈ lang g a (n + 1) ↔ ∃ ξ, InR g n ξ ∧ ∃ β γ, w = psi κ ξ β γ := by
  constructor
  · intro hw
    obtain ⟨x, rfl⟩ := mem_lang.1 hw
    refine ⟨clsWord (colWord g (a + 1) n x), (InR_col (a + 1)).2 ⟨x, rfl⟩, evolG g x n (a + 1),
      evolG g x n a, ?_⟩
    exact psi_range h0 h1 (fun t => evolG g x t a) (fun t => evolG g x t (a + 1))
      (fun t => evolG g x t (a + 1 + 1)) n (fun t _ => by
        rw [evolG_succ, show a + 1 - 1 = a by omega]
        cases evolG g x t a <;> cases g (evolG g x t (a + 1)) (evolG g x t (a + 1 + 1)) <;> rfl)
  · rintro ⟨ξ, hξ, β, γ, rfl⟩
    obtain ⟨y, rfl⟩ := (InR_col (a + 1)).1 hξ
    let v : Nat → Bool := fun t => if t < n then evolG g y t (a + 1) else β
    let w' : Nat → Bool := fun t => evolG g y t (a + 1 + 1)
    let u : Nat → Bool := fun t => if t < n then xor (v (t + 1)) (g (v t) (w' t)) else γ
    obtain ⟨x, hx⟩ := column_recursion g a n y u v w'
      (fun t ht => ⟨by simp [v, ht], rfl⟩)
      (fun t ht => by
        simp only [u, ht, ↓reduceIte]
        cases v (t + 1) <;> cases g (v t) (w' t) <;> rfl)
    refine mem_lang.2 ⟨x, ?_⟩
    have e := psi_range h0 h1 u v w' n (fun t ht => by simp [u, ht])
    have hv : (List.range n).map (fun t => (v t, w' t)) = colWord g (a + 1) n y := by
      unfold colWord
      apply List.map_congr_left
      intro t ht
      simp [v, List.mem_range.1 ht, letterAt, w']
    have hvn : v n = β := by simp [v]
    have hun : u n = γ := by simp [u]
    rw [hv, hvn, hun] at e
    rw [← e]
    exact colWord_eq_iff.2 (fun t ht => by
      simp only [letterAt]
      rw [(hx t (by omega)).1, (hx t (by omega)).2])

theorem InR_succ_iff {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) (n : Nat) (η : List Cls) :
    InR g (n + 1) η ↔ ∃ ξ, InR g n ξ ∧ ∃ β γ, η = F κ β ξ ++ [ofLetter (γ, β)] := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨ξ, hξ, β, γ, e⟩ := (mem_lang_succ_iff h0 h1 0 n _).1 (colWord_mem g 0 (n + 1) y)
    exact ⟨ξ, hξ, β, γ, by rw [e, clsWord_psi]⟩
  · rintro ⟨ξ, hξ, β, γ, rfl⟩
    obtain ⟨y, hy⟩ := mem_lang.1 ((mem_lang_succ_iff h0 h1 0 n _).2 ⟨ξ, hξ, β, γ, rfl⟩)
    exact ⟨y, by rw [hy, clsWord_psi]⟩

theorem InR_snoc_iff {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) (n : Nat) (η : List Cls) (x : Cls) :
    InR g (n + 1) (η ++ [x]) ↔ ∃ ξ, InR g n ξ ∧ ∃ β γ, ofLetter (γ, β) = x ∧ η = F κ β ξ := by
  rw [InR_succ_iff h0 h1]
  constructor
  · rintro ⟨ξ, hξ, β, γ, e⟩
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    exact ⟨ξ, hξ, β, γ, (List.cons.inj e2).1.symm, e1⟩
  · rintro ⟨ξ, hξ, β, γ, rfl, rfl⟩
    exact ⟨ξ, hξ, β, γ, rfl⟩

theorem InR_prefix {g : Bool → Bool → Bool} {n : Nat} {η : List Cls} {x : Cls}
    (h : InR g (n + 1) (η ++ [x])) : InR g n η := by
  obtain ⟨y, hy⟩ := h
  rw [colWord_succ] at hy
  simp only [clsWord, List.map_append, List.map_cons, List.map_nil] at hy
  exact ⟨y, (List.append_inj' hy rfl).1⟩

/-- A black center can always be appended: flipping the cell `-n` toggles only the last center. -/
theorem InR_snoc_C {g : Bool → Bool → Bool} {n : Nat} {η : List Cls} (h : InR g n η) :
    InR g (n + 1) (η ++ [.C]) := by
  obtain ⟨y, rfl⟩ := h
  by_cases hb : evolG g y n 0 = true
  · refine ⟨y, ?_⟩
    rw [colWord_succ]
    simp [clsWord, letterAt, hb, ofLetter]
  · refine ⟨flip y (0 - (n : Int)), ?_⟩
    rw [flip_west_word]
    simp [clsWord, hb, ofLetter]

theorem InR_zero {g : Bool → Bool → Bool} {ξ : List Cls} : InR g 0 ξ ↔ ξ = [] := by
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · rintro rfl
    exact ⟨fun _ => false, rfl⟩

theorem nodup_flatMap_map {α β γ : Type} {l : List α} (hl : l.Nodup) {ks : List γ}
    (hk : ks.Nodup) (f : α → γ → β)
    (hf : ∀ a ∈ l, ∀ b ∈ l, ∀ p q, f a p = f b q → a = b ∧ p = q) :
    (l.flatMap fun a => ks.map (f a)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.nodup_append]
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    refine ⟨nodup_map_of_inj _ hk (fun p _ q _ e => (hf a List.mem_cons_self a List.mem_cons_self p q e).2),
      ih hl' (fun a' ha' b hb p q e => hf a' (List.mem_cons_of_mem _ ha') b
        (List.mem_cons_of_mem _ hb) p q e), ?_⟩
    intro u hu v hv e
    simp only [List.mem_map] at hu
    simp only [List.mem_flatMap, List.mem_map] at hv
    obtain ⟨p, _, rfl⟩ := hu
    obtain ⟨b, hb, q, _, rfl⟩ := hv
    exact ha ((hf a List.mem_cons_self b (List.mem_cons_of_mem _ hb) p q e).1 ▸ hb)

theorem length_flatMap_map {α β γ : Type} (l : List α) (ks : List γ) (f : α → γ → β) :
    (l.flatMap fun a => ks.map (f a)).length = ks.length * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons,
      Nat.mul_succ]
    omega

/-- `count g a (n+1) = 4 K(n)` for any duplicate-free list of the class words of length `n`. -/
theorem count_succ_eq_four_mul {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) (a : Int) (n : Nat) (cl : List (List Cls)) (hnd : cl.Nodup)
    (hm : ∀ ξ, ξ ∈ cl ↔ InR g n ξ) : count g a (n + 1) = 4 * cl.length := by
  have hlen : ∀ ξ ∈ cl, ξ.length = n := fun ξ h => InR_length ((hm ξ).1 h)
  have e := length_eq_of_subset (lang_nodup g a (n + 1))
    (nodup_flatMap_map hnd letters_nodup (fun ξ l => psi κ ξ l.2 l.1)
      (fun ξ hξ ξ' hξ' l l' e => by
        obtain ⟨r1, r2, r3⟩ := psi_inj κ (by rw [hlen ξ hξ, hlen ξ' hξ']) e
        exact ⟨r1, Prod.ext r3 r2⟩)) (fun w => by
      rw [mem_lang_succ_iff h0 h1, List.mem_flatMap]
      constructor
      · rintro ⟨ξ, hξ, β, γ, rfl⟩
        exact ⟨ξ, (hm ξ).2 hξ, List.mem_map.2 ⟨(γ, β), mem_letters _, rfl⟩⟩
      · rintro ⟨ξ, hξ, hw⟩
        obtain ⟨l, _, rfl⟩ := List.mem_map.1 hw
        exact ⟨ξ, (hm ξ).1 hξ, l.2, l.1, rfl⟩)
  rw [count, e, length_flatMap_map]
  rfl

/-! ### Finite sets of class words as tries -/

/-- A finite set of class words: `node e a b c` holds `[]` when `e`, and `A :: w`, `B :: w`,
`C :: w` for `w` in `a`, `b`, `c`. -/
inductive Trie
  | emp
  | node (e : Bool) (a b c : Trie)

namespace Trie

def Mem : Trie → List Cls → Prop
  | emp, _ => False
  | node e _ _ _, [] => e = true
  | node _ a _ _, .A :: w => Mem a w
  | node _ _ b _, .B :: w => Mem b w
  | node _ _ _ c, .C :: w => Mem c w

def union : Trie → Trie → Trie
  | emp, t => t
  | node e a b c, emp => node e a b c
  | node e a b c, node e' a' b' c' => node (e || e') (union a a') (union b b') (union c c')

def inter : Trie → Trie → Trie
  | emp, _ => emp
  | node _ _ _ _, emp => emp
  | node e a b c, node e' a' b' c' => node (e && e') (inter a a') (inter b b') (inter c c')

def size : Trie → Nat
  | emp => 0
  | node e a b c => (if e then 1 else 0) + size a + size b + size c

def words : Trie → List (List Cls)
  | emp => []
  | node e a b c => (if e then [[]] else []) ++
      ((words a).map (List.cons .A) ++
        ((words b).map (List.cons .B) ++ (words c).map (List.cons .C)))

/-- Insert the set `t` below the letter `y`. -/
def place : Cls → Trie → Trie → Trie
  | .A, t, node e a b c => node e (union a t) b c
  | .B, t, node e a b c => node e a (union b t) c
  | .C, t, node e a b c => node e a b (union c t)
  | .A, t, emp => node false t emp emp
  | .B, t, emp => node false emp t emp
  | .C, t, emp => node false emp emp t

theorem mem_union : ∀ (s t : Trie) (w : List Cls), (union s t).Mem w ↔ s.Mem w ∨ t.Mem w
  | emp, t, w => by simp [union, Mem]
  | node e a b c, emp, w => by simp [union, Mem]
  | node e a b c, node e' a' b' c', [] => by simp [union, Mem]
  | node e a b c, node e' a' b' c', .A :: w => by simp [union, Mem, mem_union a a' w]
  | node e a b c, node e' a' b' c', .B :: w => by simp [union, Mem, mem_union b b' w]
  | node e a b c, node e' a' b' c', .C :: w => by simp [union, Mem, mem_union c c' w]

theorem mem_inter : ∀ (s t : Trie) (w : List Cls), (inter s t).Mem w ↔ s.Mem w ∧ t.Mem w
  | emp, t, w => by simp [inter, Mem]
  | node e a b c, emp, w => by simp [inter, Mem]
  | node e a b c, node e' a' b' c', [] => by simp [inter, Mem]
  | node e a b c, node e' a' b' c', .A :: w => by simp [inter, Mem, mem_inter a a' w]
  | node e a b c, node e' a' b' c', .B :: w => by simp [inter, Mem, mem_inter b b' w]
  | node e a b c, node e' a' b' c', .C :: w => by simp [inter, Mem, mem_inter c c' w]

theorem mem_place (y : Cls) (t s : Trie) (w : List Cls) :
    (place y t s).Mem w ↔ s.Mem w ∨ ∃ r, w = y :: r ∧ t.Mem r := by
  cases y <;> cases s <;> cases w with
  | nil => simp [place, Mem]
  | cons x r => cases x <;> simp [place, Mem, mem_union]

theorem mem_words : ∀ (t : Trie) (w : List Cls), w ∈ t.words ↔ t.Mem w
  | emp, w => by simp [words, Mem]
  | node e a b c, [] => by cases e <;> simp [words, Mem]
  | node e a b c, .A :: w => by cases e <;> simp [words, Mem, mem_words a w]
  | node e a b c, .B :: w => by cases e <;> simp [words, Mem, mem_words b w]
  | node e a b c, .C :: w => by cases e <;> simp [words, Mem, mem_words c w]

theorem nodup_words : ∀ t : Trie, t.words.Nodup
  | emp => by simp [words]
  | node e a b c => by
    have hA :=
      nodup_map_of_inj (List.cons Cls.A) (nodup_words a) (fun _ _ _ _ h => (List.cons.inj h).2)
    have hB :=
      nodup_map_of_inj (List.cons Cls.B) (nodup_words b) (fun _ _ _ _ h => (List.cons.inj h).2)
    have hC' :=
      nodup_map_of_inj (List.cons Cls.C) (nodup_words c) (fun _ _ _ _ h => (List.cons.inj h).2)
    simp only [words]
    refine List.nodup_append.2 ⟨by cases e <;> simp, List.nodup_append.2 ⟨hA,
      List.nodup_append.2 ⟨hB, hC', ?_⟩, ?_⟩, ?_⟩
    · intro u hu v hv e; simp only [List.mem_map] at hu hv
      obtain ⟨_, _, rfl⟩ := hu; obtain ⟨_, _, rfl⟩ := hv; simp at e
    · intro u hu v hv e; simp only [List.mem_map, List.mem_append] at hu hv
      obtain ⟨_, _, rfl⟩ := hu
      rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at e
    · intro u hu v hv e
      have hu' : u = [] := by cases e <;> simp_all
      subst hu'
      simp only [List.mem_map, List.mem_append] at hv
      rcases hv with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [← e] at h <;> simp at h

theorem length_words : ∀ t : Trie, t.words.length = t.size
  | emp => rfl
  | node e a b c => by
    simp only [words, size, List.length_append, List.length_map, length_words a, length_words b,
      length_words c]
    cases e <;> simp <;> omega

end Trie

open Trie

/-- The image of a set of reversed class words under the transducer `G κ β`. -/
def img (κ : Bool) : Trie → Bool → Trie
  | .emp, _ => .emp
  | .node e a b c, β =>
    place (phi κ .A β) (img κ a false)
      (place (phi κ .B β) (img κ b false)
        (place (phi κ .C β) (img κ c true) (.node e .emp .emp .emp)))

theorem mem_img (κ : Bool) : ∀ (t : Trie) (β : Bool) (w : List Cls),
    (img κ t β).Mem w ↔ ∃ r, t.Mem r ∧ w = G κ β r
  | .emp, β, w => by simp [img, Mem]
  | .node e a b c, β, w => by
    simp only [img, mem_place, mem_img κ a, mem_img κ b, mem_img κ c]
    constructor
    · rintro (((hb | ⟨r, rfl, r', hr', rfl⟩) | ⟨r, rfl, r', hr', rfl⟩) | ⟨r, rfl, r', hr', rfl⟩)
      · cases w with
        | nil => exact ⟨[], hb, rfl⟩
        | cons x r => cases x <;> simp [Mem] at hb
      · exact ⟨.C :: r', hr', rfl⟩
      · exact ⟨.B :: r', hr', rfl⟩
      · exact ⟨.A :: r', hr', rfl⟩
    · rintro ⟨r, hr, rfl⟩
      cases r with
      | nil => exact Or.inl (Or.inl (Or.inl hr))
      | cons x r =>
        cases x
        · exact Or.inr ⟨_, rfl, r, hr, rfl⟩
        · exact Or.inl (Or.inr ⟨_, rfl, r, hr, rfl⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨_, rfl, r, hr, rfl⟩))

/-- The reversed class words of length `n`: the `A`-, `B`-, `C`-branches are the images under
`G κ false`, `G κ true` and the class words of length `n` themselves. -/
def trie (κ : Bool) : Nat → Trie
  | 0 => .node true .emp .emp .emp
  | n + 1 => .node false (img κ (trie κ n) false) (img κ (trie κ n) true) (trie κ n)

/-- The doubly extendable reversed class words. -/
def dtrie (κ : Bool) (n : Nat) : Trie := (img κ (trie κ n) false).inter (img κ (trie κ n) true)

/-- The class words of length `n`. -/
def classes (κ : Bool) (n : Nat) : List (List Cls) := (trie κ n).words.map List.reverse

/-- The class words of length `n` that extend by both `A` and `B`. -/
def doubles (κ : Bool) (n : Nat) : List (List Cls) := (dtrie κ n).words.map List.reverse

theorem mem_classes_trie {κ : Bool} {n : Nat} {ξ : List Cls} :
    ξ ∈ classes κ n ↔ (trie κ n).Mem ξ.reverse := by
  simp only [classes, List.mem_map, mem_words]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rwa [List.reverse_reverse]
  · intro h
    exact ⟨ξ.reverse, h, List.reverse_reverse ξ⟩

theorem mem_doubles_trie {κ : Bool} {n : Nat} {ξ : List Cls} :
    ξ ∈ doubles κ n ↔ (dtrie κ n).Mem ξ.reverse := by
  simp only [doubles, List.mem_map, mem_words]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rwa [List.reverse_reverse]
  · intro h
    exact ⟨ξ.reverse, h, List.reverse_reverse ξ⟩

theorem classes_nodup (κ : Bool) (n : Nat) : (classes κ n).Nodup :=
  nodup_map_of_inj List.reverse (nodup_words _) (fun _ _ _ _ h => List.reverse_inj.1 h)

theorem doubles_nodup (κ : Bool) (n : Nat) : (doubles κ n).Nodup :=
  nodup_map_of_inj List.reverse (nodup_words _) (fun _ _ _ _ h => List.reverse_inj.1 h)

theorem length_classes (κ : Bool) (n : Nat) : (classes κ n).length = (trie κ n).size := by
  simp [classes, length_words]

theorem length_doubles (κ : Bool) (n : Nat) : (doubles κ n).length = (dtrie κ n).size := by
  simp [doubles, length_words]

theorem img_mem_iff {κ β : Bool} {n : Nat} {η : List Cls} :
    (img κ (trie κ n) β).Mem η.reverse ↔ ∃ ζ ∈ classes κ n, η = F κ β ζ := by
  rw [mem_img]
  constructor
  · rintro ⟨r, hr, e⟩
    refine ⟨r.reverse, mem_classes_trie.2 (by rwa [List.reverse_reverse]), ?_⟩
    rw [F, List.reverse_reverse, ← e, List.reverse_reverse]
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨ζ.reverse, mem_classes_trie.1 hζ, by rw [F, List.reverse_reverse]⟩

theorem snoc_A_mem_classes {κ : Bool} {n : Nat} {η : List Cls} :
    η ++ [.A] ∈ classes κ (n + 1) ↔ ∃ ζ ∈ classes κ n, η = F κ false ζ := by
  rw [mem_classes_trie, List.reverse_append]
  exact img_mem_iff

theorem snoc_B_mem_classes {κ : Bool} {n : Nat} {η : List Cls} :
    η ++ [.B] ∈ classes κ (n + 1) ↔ ∃ ζ ∈ classes κ n, η = F κ true ζ := by
  rw [mem_classes_trie, List.reverse_append]
  exact img_mem_iff

theorem snoc_C_mem_classes {κ : Bool} {n : Nat} {η : List Cls} :
    η ++ [.C] ∈ classes κ (n + 1) ↔ η ∈ classes κ n := by
  rw [mem_classes_trie, mem_classes_trie, List.reverse_append]
  rfl

theorem nil_not_mem_classes {κ : Bool} {n : Nat} : [] ∉ classes κ (n + 1) := by
  rw [mem_classes_trie]
  exact fun h => Bool.noConfusion h

/-- A class word is double when it extends by both `A` and `B`. -/
theorem mem_doubles {κ : Bool} {n : Nat} {η : List Cls} :
    η ∈ doubles κ n ↔ η ++ [.A] ∈ classes κ (n + 1) ∧ η ++ [.B] ∈ classes κ (n + 1) := by
  rw [mem_doubles_trie, mem_classes_trie, mem_classes_trie, List.reverse_append,
    List.reverse_append]
  exact mem_inter _ _ _

theorem mem_doubles_iff {κ : Bool} {n : Nat} {η : List Cls} :
    η ∈ doubles κ n ↔ (∃ ζ ∈ classes κ n, η = F κ false ζ) ∧ ∃ ζ ∈ classes κ n, η = F κ true ζ := by
  rw [mem_doubles, snoc_A_mem_classes, snoc_B_mem_classes]

/-! ### The tries compute the class language -/

theorem ofLetter_eq_A {γ β : Bool} : ofLetter (γ, β) = .A ↔ γ = false ∧ β = false := by
  cases γ <;> cases β <;> simp [ofLetter]

theorem ofLetter_eq_B {γ β : Bool} : ofLetter (γ, β) = .B ↔ γ = false ∧ β = true := by
  cases γ <;> cases β <;> simp [ofLetter]

/-- The tries list exactly the class words of the realizable words. -/
theorem mem_classes {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) : ∀ (n : Nat) (ξ : List Cls), ξ ∈ classes κ n ↔ InR g n ξ
  | 0, ξ => by
    rw [InR_zero, mem_classes_trie]
    rcases List.eq_nil_or_concat ξ with rfl | ⟨η, x, rfl⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [List.concat_eq_append, List.reverse_append]
      cases x <;> simp [trie, Mem]
  | n + 1, ξ => by
    rcases List.eq_nil_or_concat ξ with rfl | ⟨η, x, rfl⟩
    · exact ⟨fun h => absurd h nil_not_mem_classes, fun h => absurd (InR_length h) (by simp)⟩
    · rw [List.concat_eq_append]
      cases x
      · rw [snoc_A_mem_classes, InR_snoc_iff h0 h1]
        constructor
        · rintro ⟨ζ, hζ, rfl⟩
          exact ⟨ζ, (mem_classes h0 h1 n ζ).1 hζ, false, false, rfl, rfl⟩
        · rintro ⟨ζ, hζ, β, γ, hx, rfl⟩
          obtain ⟨rfl, rfl⟩ := ofLetter_eq_A.1 hx
          exact ⟨ζ, (mem_classes h0 h1 n ζ).2 hζ, rfl⟩
      · rw [snoc_B_mem_classes, InR_snoc_iff h0 h1]
        constructor
        · rintro ⟨ζ, hζ, rfl⟩
          exact ⟨ζ, (mem_classes h0 h1 n ζ).1 hζ, true, false, rfl, rfl⟩
        · rintro ⟨ζ, hζ, β, γ, hx, rfl⟩
          obtain ⟨rfl, rfl⟩ := ofLetter_eq_B.1 hx
          exact ⟨ζ, (mem_classes h0 h1 n ζ).2 hζ, rfl⟩
      · rw [snoc_C_mem_classes, mem_classes h0 h1 n η]
        exact ⟨InR_snoc_C, InR_prefix⟩

/-- `count g a (n + 1) = 4 K(n)` for every masking rule (`g false r = r`, `g true r = κ`), in
particular for rules 30 (`κ = true`) and 210 (`κ = false`). -/
theorem count_succ_eq_four_classes {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) (a : Int) (n : Nat) :
    count g a (n + 1) = 4 * (classes κ n).length :=
  count_succ_eq_four_mul h0 h1 a n _ (classes_nodup κ n) (mem_classes h0 h1 n)

/-! ### Open words are the doubles -/

theorem mem_lang_snoc_psi {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) {a : Int} {n : Nat} {ξ : List Cls} {β γ : Bool} (hξ : InR g n ξ)
    (c d : Bool) :
    psi κ ξ β γ ++ [(c, d)] ∈ lang g a (n + 1 + 1) ↔
      ∃ x, InR g (n + 1) (ξ ++ [x]) ∧ isC x = β ∧ xor d (hC κ x) = γ := by
  rw [mem_lang_succ_iff h0 h1]
  constructor
  · rintro ⟨ξ', hξ', β', γ', e⟩
    rcases List.eq_nil_or_concat ξ' with rfl | ⟨ξ'', x, rfl⟩
    · exact absurd (InR_length hξ') (by simp)
    · rw [List.concat_eq_append] at hξ' e
      rw [psi_snoc] at e
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      have hl : ξ.length = ξ''.length := by
        have h2 := InR_length hξ'
        simp at h2
        rw [InR_length hξ]
        omega
      obtain ⟨r1, r2, r3⟩ := psi_inj κ hl e1
      subst r1
      have hd : d = β' := (Prod.mk.inj (List.cons.inj e2).1).2
      exact ⟨x, hξ', r2.symm, by rw [hd]; exact r3.symm⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨ξ ++ [x], hx, d, c, (psi_snoc κ ξ x d c).symm⟩

theorem open_logic (κ : Bool) (P : Cls → Prop) (β γ : Bool) :
    ((∃ x, P x ∧ isC x = β ∧ hC κ x = γ) ∧ ∃ x, P x ∧ isC x = β ∧ (!hC κ x) = γ) ↔
      β = false ∧ P .A ∧ P .B := by
  constructor
  · rintro ⟨⟨x, px, bx, gx⟩, y, py, by', gy⟩
    cases x <;> cases y <;> cases κ <;> cases β <;> cases γ <;> simp_all [isC, hC]
  · rintro ⟨rfl, pa, pb⟩
    cases γ
    · exact ⟨⟨.A, pa, rfl, rfl⟩, .B, pb, rfl, rfl⟩
    · exact ⟨⟨.B, pb, rfl, rfl⟩, .A, pa, rfl, rfl⟩

/-- A word is open exactly when its last center is white and its class word is double. -/
theorem isOpen_psi_iff {g : Bool → Bool → Bool} {κ : Bool} (h0 : ∀ r, g false r = r)
    (h1 : ∀ r, g true r = κ) {a : Int} {n : Nat} {ξ : List Cls} {β γ : Bool} (hξ : InR g n ξ) :
    isOpen g a (n + 1) (psi κ ξ β γ) = true ↔
      β = false ∧ InR g (n + 1) (ξ ++ [.A]) ∧ InR g (n + 1) (ξ ++ [.B]) := by
  rw [← open_logic κ (fun x => InR g (n + 1) (ξ ++ [x])) β γ]
  unfold isOpen
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, mem_lang_snoc_psi h0 h1 hξ,
    Bool.false_xor, Bool.true_xor, or_self]

/-- `openCount g a (n + 1) = 2 D(n)` for every masking rule. -/
theorem openCount_succ_eq_two_doubles {g : Bool → Bool → Bool} {κ : Bool}
    (h0 : ∀ r, g false r = r) (h1 : ∀ r, g true r = κ) (a : Int) (n : Nat) :
    openCount g a (n + 1) = 2 * (doubles κ n).length := by
  have hD : ∀ ξ ∈ doubles κ n,
      InR g n ξ ∧ InR g (n + 1) (ξ ++ [.A]) ∧ InR g (n + 1) (ξ ++ [.B]) := by
    intro ξ hξ
    obtain ⟨hA, hB⟩ := mem_doubles.1 hξ
    have hA' := (mem_classes h0 h1 (n + 1) _).1 hA
    exact ⟨InR_prefix hA', hA', (mem_classes h0 h1 (n + 1) _).1 hB⟩
  have e := length_eq_of_subset ((lang_nodup g a (n + 1)).filter (isOpen g a (n + 1)))
    (nodup_flatMap_map (doubles_nodup κ n) (ks := [false, true]) (by decide)
      (fun ξ γ => psi κ ξ false γ)
      (fun ξ hξ ξ' hξ' p q e => by
        obtain ⟨r1, _, r3⟩ :=
          psi_inj κ (by rw [InR_length (hD ξ hξ).1, InR_length (hD ξ' hξ').1]) e
        exact ⟨r1, r3⟩)) (fun w => by
      rw [List.mem_filter, List.mem_flatMap]
      constructor
      · rintro ⟨hw, ho⟩
        obtain ⟨ξ, hξ, β, γ, rfl⟩ := (mem_lang_succ_iff h0 h1 a n w).1 hw
        obtain ⟨rfl, hA, hB⟩ := (isOpen_psi_iff h0 h1 hξ).1 ho
        exact ⟨ξ, mem_doubles.2 ⟨(mem_classes h0 h1 _ _).2 hA, (mem_classes h0 h1 _ _).2 hB⟩,
          List.mem_map.2 ⟨γ, by cases γ <;> simp, rfl⟩⟩
      · rintro ⟨ξ, hξ, hw⟩
        obtain ⟨γ, _, rfl⟩ := List.mem_map.1 hw
        obtain ⟨h1', hA, hB⟩ := hD ξ hξ
        exact ⟨(mem_lang_succ_iff h0 h1 a n _).2 ⟨ξ, h1', false, γ, rfl⟩,
          (isOpen_psi_iff (a := a) h0 h1 h1').2 ⟨rfl, hA, hB⟩⟩)
  rw [openCount, e, length_flatMap_map]
  rfl

/-- The masking rule with masked value `κ`. -/
def mask (κ : Bool) (c r : Bool) : Bool := bif c then κ else r

/-- `K(n + 1) = 2 K(n) + D(n)`. -/
theorem classes_succ_eq (κ : Bool) (n : Nat) :
    (classes κ (n + 1)).length = 2 * (classes κ n).length + (doubles κ n).length := by
  have h0 : ∀ r, mask κ false r = r := fun _ => rfl
  have h1 : ∀ r, mask κ true r = κ := fun _ => rfl
  have e := count_succ_open (mask κ) 0 (n + 1)
  rw [count_succ_eq_four_classes h0 h1, count_succ_eq_four_classes h0 h1,
    openCount_succ_eq_two_doubles h0 h1] at e
  omega

theorem doubles_sub_classes {κ : Bool} {n : Nat} {η : List Cls} (h : η ∈ doubles κ n) :
    η ∈ classes κ n := by
  have h0 : ∀ r, mask κ false r = r := fun _ => rfl
  have h1 : ∀ r, mask κ true r = κ := fun _ => rfl
  exact (mem_classes h0 h1 n η).2 (InR_prefix ((mem_classes h0 h1 (n + 1) _).1 (mem_doubles.1 h).1))

/-! ### Rule 210: the doubles are `2^m` -/

theorem doubles_g210 (m : Nat) : (doubles false m).length = 2 ^ m := by
  have e := openCount_succ_eq_two_doubles (g := g210) (κ := false) (fun _ => rfl) (fun _ => rfl) 0 m
  rw [openCount_g210, Nat.pow_succ] at e
  omega

theorem classes_g210 (m : Nat) : 4 * (classes false m).length = (m + 2) * 2 ^ (m + 1) := by
  rw [← count_succ_eq_four_classes (g := g210) (fun _ => rfl) (fun _ => rfl) 0 m, count_g210]

/-! ### Generators of doubles -/

/-- `F_0(D_m) · {A, C} ⊆ D_{m+1}` for every masked value `κ`. -/
theorem F0_doubles_subset (κ : Bool) (m : Nat) (ξ : List Cls) (hξ : ξ ∈ doubles κ m) :
    F κ false ξ ++ [.A] ∈ doubles κ (m + 1) ∧ F κ false ξ ++ [.C] ∈ doubles κ (m + 1) := by
  obtain ⟨hA, hB⟩ := mem_doubles.1 hξ
  refine ⟨mem_doubles_iff.2 ⟨⟨ξ ++ [.A], hA, ?_⟩, ξ ++ [.B], hB, ?_⟩,
    mem_doubles_iff.2 ⟨⟨ξ ++ [.B], hB, ?_⟩, ξ ++ [.A], hA, ?_⟩⟩ <;> rw [F_snoc] <;> rfl

theorem F_snoc3 (κ β : Bool) (u : List Cls) (x y z : Cls) :
    F κ β (u ++ [x, y, z]) =
      F κ (isC x) u ++ [phi κ x (isC y), phi κ y (isC z), phi κ z β] := by
  rw [show u ++ [x, y, z] = u ++ [x] ++ [y] ++ [z] by simp, F_snoc, F_snoc, F_snoc]
  simp

/-- The images of the suffixes `BCA` and `ABB`: they agree in pairs exactly when
`phi κ C false = C`, that is `κ = true`. -/
theorem cross_swap_images (κ : Bool) (u : List Cls) :
    F κ false (u ++ [.B, .C, .A]) = F κ false u ++ [.A, phi κ .C false, .A] ∧
      F κ true (u ++ [.A, .B, .B]) = F κ false u ++ [.A, .C, .A] ∧
      F κ true (u ++ [.B, .C, .A]) = F κ false u ++ [.A, phi κ .C false, .C] ∧
      F κ false (u ++ [.A, .B, .B]) = F κ false u ++ [.A, .C, .C] := by
  simp only [F_snoc3]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- If `u BCA` and `u ABB` are class words, both `F_0(u) ACA` and
`F_0(u) ACC` are doubles. -/
theorem cross_swap_BCA_ABB (m : Nat) (u : List Cls) (h1 : u ++ [.B, .C, .A] ∈ classes true m)
    (h2 : u ++ [.A, .B, .B] ∈ classes true m) :
    F true false u ++ [.A, .C, .A] ∈ doubles true m ∧
      F true false u ++ [.A, .C, .C] ∈ doubles true m := by
  obtain ⟨e1, e2, e3, e4⟩ := cross_swap_images true u
  exact ⟨mem_doubles_iff.2 ⟨⟨_, h1, e1.symm⟩, _, h2, e2.symm⟩,
    mem_doubles_iff.2 ⟨⟨_, h2, e4.symm⟩, _, h1, e3.symm⟩⟩

/-- For rule 210 the same suffixes have different images (`ABA` against `ACA`). -/
theorem cross_swap_g210_split (u : List Cls) :
    F false false (u ++ [.B, .C, .A]) ≠ F false true (u ++ [.A, .B, .B]) ∧
      F false true (u ++ [.B, .C, .A]) ≠ F false false (u ++ [.A, .B, .B]) := by
  obtain ⟨e1, e2, e3, e4⟩ := cross_swap_images false u
  rw [e1, e2, e3, e4]
  constructor <;> intro h <;> have := (List.append_inj' h rfl).2 <;> simp [phi] at this

/-! ### Reduction of the two-column spectrum to doubles -/

theorem twoColCount_succ (a : Int) (n : Nat) : twoColCount a (n + 1) = 4 * (trie true n).size := by
  rw [← count_g30, count_succ_eq_four_classes (g := g30) (κ := true) (fun _ => rfl) (fun _ => rfl),
    length_classes]

theorem openCount_g30_succ (a : Int) (n : Nat) :
    openCount g30 a (n + 1) = 2 * (dtrie true n).size := by
  rw [openCount_succ_eq_two_doubles (g := g30) (κ := true) (fun _ => rfl) (fun _ => rfl),
    length_doubles]

private theorem dtrie_three_size : (dtrie true 3).size = 10 := by
  decide +kernel

private theorem openCount_g30_four (a : Int) : openCount g30 a 4 = 20 :=
  (openCount_g30_succ a 3).trans (by rw [dtrie_three_size])

/-- The two-column spectrum from the doubles, with the open-word hypothesis of
`Rule30TwoColumnSpectrum.spectrum_of_open` replaced by `2^m ≤ (doubles true m).length` and its
extra open word at length four discharged internally. -/
theorem spectrum_of_doubles (h : ∀ m, 2 ^ m ≤ (doubles true m).length) (a : Int) {L : Nat}
    (hL : 5 ≤ L) :
    count g210 a L < count g30 a L ∧ count g30 a L < count g90 a L ∧
      count g90 a L = count g150 a L := by
  refine spectrum_of_open a (fun n => ?_) (by rw [openCount_g30_four]; decide) hL
  cases n with
  | zero => exact one_le_openCount_g30 a 0
  | succ n =>
    rw [openCount_succ_eq_two_doubles (g := g30) (κ := true) (fun _ => rfl) (fun _ => rfl),
      Nat.pow_succ]
    have := h n
    omega

/-- If `2^m ≤ (doubles true m).length` for every `m`, rule 30 has strictly more two-column words
than rule 210 at every length `L ≥ 5`. -/
theorem separation_of_doubles (h : ∀ m, 2 ^ m ≤ (doubles true m).length) (a : Int) {L : Nat}
    (hL : 5 ≤ L) : count g210 a L < twoColCount a L := by
  rw [← count_g30]
  exact (spectrum_of_doubles h a hL).1

end Ruliology.CellularAutomata.Rule30MaskedClasses
