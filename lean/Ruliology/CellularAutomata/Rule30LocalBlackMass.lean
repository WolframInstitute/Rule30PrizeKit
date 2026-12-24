module

public import Mathlib
public import Ruliology.CellularAutomata.Rule30ConePacking

/-!
# Black-cell mass around an arbitrary occupied site

A radius-one binary rule with 000 mapped to white and 100 and 001 mapped
to black has at least 3^floor(log2 N) / 3^21 black cells in the
radius-N square around any occupied site of age at least N.

The buffered case uses Rule30ConePacking at a cropped, possibly reflected
tip. Otherwise, smaller occupied squares can be packed disjointly.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LocalBlackMass

open Finset

abbrev Diagram := Nat → Int → Bool
abbrev Rule := Bool → Bool → Bool → Bool

def Evolves (f : Rule) (a : Diagram) : Prop :=
  ∀ t x, a (t+1) x = f (a t (x-1)) (a t x) (a t (x+1))

def patch (f : Rule) (seed : Int → Bool) : Diagram
  | 0 => seed
  | t+1 => fun x => f (patch f seed t (x-1)) (patch f seed t x) (patch f seed t (x+1))

theorem patch_evolves (f : Rule) (seed : Int → Bool) : Evolves f (patch f seed) :=
  fun _ _ => rfl

theorem past_black {f : Rule} {a : Diagram} (ha : Evolves f a)
    (h0 : f false false false = false) (s d : Nat) (x : Int)
    (hx : a (s+d) x = true) :
    ∃ y : Int, x-d ≤ y ∧ y ≤ x+d ∧ a s y = true := by
  induction d generalizing x with
  | zero => exact ⟨x, by simp, by simp, hx⟩
  | succ d ih =>
    rw [Nat.add_succ, ha] at hx
    have hp : ∃ y : Int, x-1 ≤ y ∧ y ≤ x+1 ∧ a (s+d) y = true := by
      by_cases hl : a (s+d) (x-1) = true
      · exact ⟨x-1, le_rfl, by omega, hl⟩
      by_cases hm : a (s+d) x = true
      · exact ⟨x, by omega, by omega, hm⟩
      by_cases hr : a (s+d) (x+1) = true
      · exact ⟨x+1, by omega, le_rfl, hr⟩
      simp_all
    obtain ⟨y, hy₁, hy₂, hy⟩ := hp
    obtain ⟨z, hz₁, hz₂, hz⟩ := ih y hy
    exact ⟨z, by omega, by omega, hz⟩

theorem agree_left {f : Rule} {a b : Diagram}
    (ha : Evolves f a) (hb : Evolves f b) (cut : Int)
    (h : ∀ x ≤ cut, a 0 x = b 0 x) (t : Nat) (x : Int)
    (hx : x+t ≤ cut) : a t x = b t x := by
  induction t generalizing x with
  | zero => exact h x (by simpa using hx)
  | succ t ih =>
    rw [ha, hb, ih (x-1) (by omega), ih x (by omega), ih (x+1) (by omega)]

def blackbox (a : Diagram) (t : Nat) (x : Int) (r : Nat) : Finset (Nat × Int) :=
  ((Icc (t-r) (t+r)) ×ˢ (Icc (x-r) (x+r))).filter fun p => a p.1 p.2 = true

@[simp] theorem mem_blackbox {a : Diagram} {t r : Nat} {x : Int} {p : Nat × Int} :
    p ∈ blackbox a t x r ↔
    (t-r ≤ p.1 ∧ p.1 ≤ t+r) ∧ (x-r ≤ p.2 ∧ p.2 ≤ x+r) ∧ a p.1 p.2 = true := by
  simp [blackbox, and_assoc]

theorem box_subset {a : Diagram} {t s r R : Nat} {x y : Int}
    (h₁ : t - R ≤ s - r) (h₂ : s+r ≤ t+R)
    (h₃ : x-R ≤ y-r) (h₄ : y+r ≤ x+R) :
    blackbox a s y r ⊆ blackbox a t x R := by
  intro p hp
  simp only [mem_blackbox] at *
  exact ⟨⟨h₁.trans hp.1.1, hp.1.2.trans h₂⟩,
    ⟨h₃.trans hp.2.1.1, hp.2.1.2.trans h₄⟩, hp.2.2⟩

theorem box_positive {a : Diagram} {t r : Nat} {x : Int} (hx : a t x = true) :
    1 ≤ (blackbox a t x r).card := by
  apply Finset.card_pos.mpr
  exact ⟨(t,x), mem_blackbox.mpr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,hx⟩⟩

theorem buffered_scale (k m : Nat) (hk : 18 ≤ k)
    (h : 5 * 3^(k-18) ≤ 126*m) : 3^k ≤ 3^21*m := by
  have he : k = 18 + (k-18) := by omega
  have hp : 3^k = 3^18 * 3^(k-18) := by
    calc
      3^k = 3^(18+(k-18)) := congrArg (fun j : Nat => 3^j) he
      _ = 3^18 * 3^(k-18) := Nat.pow_add ..
  rw [hp]
  have h1 := Nat.mul_le_mul_right (3^(k-18)) (show 126 * 3^18 ≤ 3^21 * 5 by decide)
  have h2 := Nat.mul_le_mul_left (3^21) h
  apply Nat.le_of_mul_le_mul_left (c := 126) _ (by decide)
  calc
    126 * (3^18 * 3^(k-18)) = (126 * 3^18) * 3^(k-18) := by ring
    _ ≤ (3^21 * 5) * 3^(k-18) := h1
    _ = 3^21 * (5 * 3^(k-18)) := by ring
    _ ≤ 3^21 * (126*m) := h2
    _ = 126 * (3^21*m) := by ring

theorem packing_scale (k m : Nat) (hk : 18 ≤ k)
    (h : 2^30 * 3^(k-18) ≤ 3^21*m) : 3^k ≤ 3^21*m := by
  have he : k = 18 + (k-18) := by omega
  calc
    3^k = 3^(18+(k-18)) := congrArg (fun j : Nat => 3^j) he
    _ = 3^18 * 3^(k-18) := Nat.pow_add ..
    _ ≤ 2^30 * 3^(k-18) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := h

theorem separated (r j j' x x' : Int) (hr : 0 < r) (hjj : j < j')
    (hx : x ≤ 4*r*j+2*r-1) (hx' : 4*r*j' ≤ x') :
    x+r < x'-r := by
  have hnon : 0 ≤ j'-j-1 := by omega
  have hmul := mul_nonneg (show 0 ≤ 4*r by omega) hnon
  nlinarith only [hmul, hx, hx']


/-- A white interval and a black cell in one band produce a buffered black tip. -/
theorem white_tip {row : Int → Bool} {lo hi b w n : Int}
    (hb₁ : lo ≤ b) (hb₂ : b ≤ hi) (hb : row b = true)
    (hw₁ : lo ≤ w) (hw₂ : w+n-1 ≤ hi) (hn : 0 < n)
    (hw : ∀ y, w ≤ y → y < w+n → row y = false) :
    ∃ z, lo ≤ z ∧ z ≤ hi ∧ row z = true ∧
      ((∀ j, 0 < j → j ≤ n → row (z+j) = false) ∨
       (∀ j, 0 < j → j ≤ n → row (z-j) = false)) := by
  by_cases h : b < w
  · let S := (Icc lo (w-1)).filter (fun i => row i = true)
    have bS : b ∈ S := by simp [S, hb, hb₁]; omega
    let z := S.max' ⟨b,bS⟩
    have hz : z ∈ S := max'_mem S _
    have hz' : (lo ≤ z ∧ z ≤ w-1) ∧ row z = true := by simpa [S] using hz
    refine ⟨z, hz'.1.1, by omega, hz'.2, Or.inl ?_⟩
    intro j hj hj'
    by_cases hzw : w ≤ z+j
    · exact hw _ hzw (by omega)
    cases hval : row (z+j) with
    | false => rfl
    | true =>
      have H : z+j ∈ S := by simp [S, hval]; omega
      have := le_max' S _ H
      omega
  · have hb₃ : w+n ≤ b := by
      by_contra hn'
      have := hw b (by omega) (by omega)
      simp_all
    let S := (Icc (w+n) hi).filter (fun i => row i = true)
    have bS : b ∈ S := by simp [S, hb, hb₂, hb₃]
    let z := S.min' ⟨b,bS⟩
    have hz : z ∈ S := min'_mem S _
    have hz' : (w+n ≤ z ∧ z ≤ hi) ∧ row z = true := by simpa [S] using hz
    refine ⟨z, by omega, hz'.1.2, hz'.2, Or.inr ?_⟩
    intro j hj hj'
    by_cases hzw : z-j < w+n
    · exact hw _ (by omega) hzw
    cases hval : row (z-j) with
    | false => rfl
    | true =>
      have H : z-j ∈ S := by simp [S, hval]; omega
      have := min'_le S _ H
      omega

/-- A cone counted in time/offset coordinates. -/
def blackcone (a : Diagram) (r : Nat) : Finset (Nat × Nat) :=
  ( (range (r+1)).biUnion fun t =>
    ({t} ×ˢ (range (2*t+1)).filter (fun i : Nat => a t ((i:Int)-t) = true)) )

@[simp] theorem mem_blackcone {a : Diagram} {r : Nat} {p : Nat × Nat} :
    p ∈ blackcone a r ↔ p.1 ≤ r ∧ p.2 ≤ 2*p.1 ∧ a p.1 ((p.2:Int)-p.1) = true := by
  simp only [blackcone, mem_biUnion, mem_range, mem_product, mem_singleton, mem_filter]
  constructor
  · rintro ⟨t, ht, hp, hq, ha⟩
    subst t
    exact ⟨by omega, by omega, ha⟩
  · rintro ⟨ht, hq, ha⟩
    exact ⟨p.1, by omega, rfl, by omega, ha⟩

/-- Crop the initial tape at the tip, after choosing the direction of the white buffer. -/
def oriented (a : Diagram) (s : Nat) (z : Int) (rev : Bool) : Diagram :=
  fun t i => a (s+t) (if rev then z-i else z+i)

def orientedRule (f : Rule) (rev : Bool) : Rule :=
  fun l m r => if rev then f r m l else f l m r

theorem oriented_evolves {a : Diagram} {f : Rule} (ha : Evolves f a)
    (s : Nat) (z : Int) (rev : Bool) :
    Evolves (orientedRule f rev) (oriented a s z rev) := by
  intro t i
  cases rev
  · simp [oriented, orientedRule]
    rw [← Nat.add_assoc, ha]
    congr 2 <;> omega
  · simp [oriented, orientedRule]
    rw [← Nat.add_assoc, ha]
    congr 2 <;> omega

def cropped (b : Diagram) (f : Rule) : Diagram :=
  patch f (fun x => if x ≤ 0 then b 0 x else false)

theorem crop_agrees {b : Diagram} {f : Rule} (hb : Evolves f b) (r : Nat)
    (h : ∀ j : Int, 0 < j → j ≤ 2*(r:Int) → b 0 j = false)
    (t : Nat) (x : Int) (ht : t ≤ r) (hx : x ≤ t) :
    cropped b f t x = b t x := by
  refine agree_left (patch_evolves _ _) hb (2*(r:Int)) ?_ t x (by omega)
  intro y hy
  change (if y ≤ 0 then b 0 y else false) = b 0 y
  by_cases hy' : y ≤ 0
  · simp [hy']
  · simp [hy', h y (by omega) hy]


private abbrev Grid := Fin 16384 × Fin 65536

private def tim (base r : Nat) (i : Grid) := base + 4*r*i.1.val
private def col (base : Int) (r : Nat) (i : Grid) := base + 4*(r:Int)*i.2.val

private theorem time_bounds (t r : Nat) (ht : 262144*r ≤ t) (i : Grid) :
    t - 65536*r ≤ tim (t-65536*r) r i ∧ tim (t-65536*r) r i ≤ t := by
  have H := Nat.mul_le_mul_left (4*r) (Nat.le_of_lt i.1.isLt)
  dsimp [tim]
  have H' : 4*r*16384 = 65536*r := by ring
  rw [H'] at H
  omega

private theorem col_bounds (x : Int) (r : Nat) (i : Grid) :
    x-131072*(r:Int) ≤ col (x-131072*(r:Int)) r i ∧
    col (x-131072*(r:Int)) r i + 2*(r:Int) - 1 ≤ x+131072*(r:Int) := by
  have Hj : (i.2.val:Int) ≤ 65535 := by have := i.2.isLt; omega
  have Hj' : 0 ≤ (i.2.val:Int) := by positivity
  have Hr : 0 ≤ 4*(r:Int) := by positivity
  have H := mul_le_mul_of_nonneg_left Hj Hr
  have H' := mul_nonneg Hr Hj'
  dsimp [col]
  constructor <;> nlinarith only [H,H',show 0 ≤ (r:Int) by positivity]

private theorem sum_cards_le_of_disjoint {I A : Type} [Fintype I] [DecidableEq A]
    (boxes : I → Finset A) (B : Finset A) (contained : ∀ i, boxes i ⊆ B)
    (disj : ∀ i j, i ≠ j → Disjoint (boxes i) (boxes j)) :
    (∑ i : I, (boxes i).card) ≤ B.card := by
  classical
  have U : (univ.biUnion boxes) ⊆ B := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact contained i hi
  rw [← Finset.card_biUnion (fun i _ j _ hij => disj i j hij)]
  exact card_le_card U

private theorem dense_box {a : Diagram} {t r m : Nat} {x : Int}
    (hr : 0 < r) (ht : 262144*r ≤ t)
    (dense : ∀ i : Grid, ∃ y : Int,
      col (x-131072*(r:Int)) r i ≤ y ∧
      y ≤ col (x-131072*(r:Int)) r i + 2*(r:Int)-1 ∧
      a (tim (t-65536*r) r i) y = true)
    (ind : ∀ s y, r ≤ s → a s y = true → m ≤ 3^21*(blackbox a s y r).card) :
    2^30*m ≤ 3^21*(blackbox a t x (262144*r)).card := by
  classical
  choose y hyl hyu hy using dense
  let s : Grid → Nat := tim (t-65536*r) r
  let boxes : Grid → Finset (Nat × Int) := fun i => blackbox a (s i) (y i) r
  have sb : ∀ i, t-65536*r ≤ s i ∧ s i ≤ t := time_bounds t r ht
  have yb : ∀ i, x-131072*(r:Int) ≤ y i ∧ y i ≤ x+131072*(r:Int) := by
    intro i
    exact ⟨(col_bounds x r i).1.trans (hyl i), (hyu i).trans (col_bounds x r i).2⟩
  have local_low (i : Grid) : m ≤ 3^21*(boxes i).card :=
    ind (s i) (y i) (by have := (sb i).1; omega) (hy i)
  have contained (i : Grid) : boxes i ⊆ blackbox a t x (262144*r) := by
    obtain ⟨hs₁,hs₂⟩ := sb i
    obtain ⟨hy₁,hy₂⟩ := yb i
    apply box_subset <;> push_cast <;> omega
  have time_sep (i j : Grid) (hij : i.1.val < j.1.val) : s i + r < s j - r := by
    have H := Nat.mul_le_mul_left (4*r) (show i.1.val+1 ≤ j.1.val by omega)
    rw [Nat.mul_add, Nat.mul_one] at H
    dsimp [s,tim]
    omega
  have col_sep (i j : Grid) (hij : i.2.val < j.2.val) :
      y i + (r:Int) < y j - (r:Int) := by
    have H1 := hyu i
    have H2 := hyl j
    dsimp [col] at H1 H2
    have H := separated (r:Int) i.2.val j.2.val (y i-(x-131072*(r:Int)))
      (y j-(x-131072*(r:Int))) (by omega) (by omega) (by linarith) (by linarith)
    linarith
  have disj : ∀ i j : Grid, i ≠ j → Disjoint (boxes i) (boxes j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    simp only [boxes, mem_blackbox] at hi hj
    rcases lt_trichotomy i.1.val j.1.val with h | h | h
    · have := time_sep i j h; omega
    · rcases lt_trichotomy i.2.val j.2.val with h' | h' | h'
      · have := col_sep i j h'; omega
      · exact hij (Prod.ext (Fin.ext h) (Fin.ext h'))
      · have := col_sep j i h'; omega
    · have := time_sep j i h; omega
  have hcard := sum_cards_le_of_disjoint boxes _ contained disj
  calc
    2^30*m = ∑ _i : Grid, m := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      rfl
    _ ≤ ∑ i : Grid, 3^21*(boxes i).card := sum_le_sum (fun i _ => local_low i)
    _ = 3^21*(∑ i : Grid, (boxes i).card) := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hcard


private theorem sum_range_int (f : Nat → Int) (n : Nat) :
    ((List.range n).map f).sum = ∑ t ∈ range n, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

open Ruliology.CellularAutomata.Rule30ConePacking in
private theorem cone_count (a : Diagram) (r : Nat) :
    blacks r a = ((blackcone a r).card : Int) := by
  classical
  unfold blackcone
  rw [Finset.card_biUnion]
  · unfold blacks total
    rw [sum_range_int]
    simp only [Finset.card_product, Finset.card_singleton, one_mul, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    simp [List.toFinset_range]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p pi pj
    simp only [mem_product, mem_singleton] at pi pj
    exact hij (pi.1.symm.trans pj.1)

open Ruliology.CellularAutomata.Rule30ConePacking in
private theorem buffered_box {f : Rule} {a : Diagram} (ha : Evolves f a)
    (h0 : f false false false = false) (hL : f true false false = true)
    (hR : f false false true = true) {k t s : Nat} {x z : Int}
    (hk : 3 ≤ k) (hz : a s z = true) (rev : Bool)
    (hw : ∀ j : Int, 0 < j → j ≤ 2*((2^k : Nat):Int) →
      a s (if rev then z-j else z+j) = false)
    {N : Nat} (ht₁ : t-N ≤ s) (ht₂ : s+2^k ≤ t+N)
    (hx₁ : x-N ≤ z-((2^k : Nat):Int)) (hx₂ : z+((2^k : Nat):Int) ≤ x+N) :
    5*3^k ≤ 126*(blackbox a t x N).card := by
  let b := oriented a s z rev
  let g := orientedRule f rev
  let c := cropped b g
  have gh0 : g false false false = false := by cases rev <;> simp [g, orientedRule, h0]
  have ghL : g true false false = true := by cases rev <;> simp [g, orientedRule, hL, hR]
  have ghR : g false false true = true := by cases rev <;> simp [g, orientedRule, hL, hR]
  have ev : Evolves g c := patch_evolves _ _
  have cp : Cells c := by
    refine ⟨?_, ?_, ?_⟩
    · change (if (0:Int) ≤ 0 then b 0 0 else false) = true
      simpa [b, oriented] using hz
    · intro i hi
      change (if i ≤ 0 then b 0 i else false) = false
      simp [not_le.mpr hi]
    · intro u i hm
      rw [ev,hm]
      constructor
      · intro hl hr
        simpa [hl,hr] using gh0
      · intro hne
        cases hl : c u (i-1) <;> cases hr : c u (i+1) <;> simp_all
  have cone := cone_packing_lower cp k hk
  rw [cone_count] at cone
  have cone_nat : 5 * (3:Nat)^k ≤ 126*(blackcone c (2^k)).card := by
    have h : 5*(3:Int)^k ≤ 126*((blackcone c (2^k)).card:Int) := by
      have hnon : 0 ≤ (2:Int)^k := by positivity
      linarith only [cone, hnon]
    exact_mod_cast h
  have hc₂ : (blackcone c (2^k)).card ≤ (blackbox a t x N).card := by
    let m : Nat × Nat → Nat × Int := fun p =>
      (s+p.1, if rev then z-((p.2:Int)-p.1) else z+((p.2:Int)-p.1))
    apply Finset.card_le_card_of_injOn m
    · intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := mem_blackcone.mp hp
      have heq := crop_agrees (oriented_evolves ha s z rev) (2^k) hw p.1
        ((p.2:Int)-p.1) h₁ (by omega)
      have hb : b p.1 ((p.2:Int)-p.1) = true := heq.symm.trans h₃
      apply mem_blackbox.mpr
      refine ⟨⟨by dsimp [m]; omega, by dsimp [m]; omega⟩, ⟨?_,?_⟩, hb⟩
      all_goals cases rev <;> simp [m] <;> omega
    · intro p _ q _ e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      change s+p.1 = s+q.1 at e1
      have hh : p.1 = q.1 := by omega
      apply Prod.ext hh
      cases rev <;> simp [m,hh] at e2 <;> omega
  exact cone_nat.trans (Nat.mul_le_mul_left 126 hc₂)

/-- The dyadic black-cell mass bound around an arbitrary occupied site. -/
theorem black_mass_dyadic {a : Diagram} {f : Rule} (ha : Evolves f a)
    (h0 : f false false false = false) (hL : f true false false = true)
    (hR : f false false true = true) (k t : Nat) (x : Int)
    (ht : 2^k ≤ t) (hx : a t x = true) :
    3^k ≤ 3^21*(blackbox a t x (2^k)).card := by
  induction k using Nat.strong_induction_on generalizing t x with
  | h k ih =>
    by_cases hk : k < 21
    · calc
        3^k ≤ 3^21 := Nat.pow_le_pow_right (by decide : 0 < (3:Nat)) (by omega)
        _ ≤ 3^21*(blackbox a t x (2^k)).card := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3^21)
            (box_positive (r := 2^k) hx)
    let r : Nat := 2^(k-18)
    have hr : 0 < r := by unfold r; positivity
    have hN : 2^k = 262144*r := by
      calc
        2^k = 2^(18+(k-18)) := congrArg (fun j : Nat => 2^j) (by omega)
        _ = 262144*r := Nat.pow_add ..
    rw [hN] at ht ⊢
    by_cases hd : ∀ i : Grid, ∃ y : Int,
      col (x-131072*(r:Int)) r i ≤ y ∧
      y ≤ col (x-131072*(r:Int)) r i + 2*(r:Int)-1 ∧
      a (tim (t-65536*r) r i) y = true
    · apply packing_scale k _ (by omega)
      apply dense_box hr ht hd
      intro s y hs hy
      exact ih (k-18) (by omega) s y hs hy
    · push Not at hd
      obtain ⟨i,hi⟩ := hd
      let s := tim (t-65536*r) r i
      let w := col (x-131072*(r:Int)) r i
      have hs : t-65536*r ≤ s ∧ s ≤ t := time_bounds t r ht i
      have hw : x-131072*(r:Int) ≤ w ∧ w+2*(r:Int)-1 ≤ x+131072*(r:Int) :=
        col_bounds x r i
      have hf : ∀ y, w ≤ y → y < w+2*(r:Int) → a s y = false := by
        intro y hl hu
        have H : a s y ≠ true := hi y hl (by change y ≤ w + 2*(r:Int)-1; omega)
        cases h : a s y <;> simp_all
      have he : s+(t-s) = t := by omega
      have hxt : a (s+(t-s)) x = true := by rwa [he]
      obtain ⟨b,hb₁,hb₂,hb⟩ := past_black ha h0 s (t-s) x hxt
      obtain ⟨z,hz₁,hz₂,hz,buffer⟩ := white_tip
        (row := a s) (lo := x-131072*(r:Int)) (hi := x+131072*(r:Int))
        (by omega) (by omega) hb hw.1 hw.2 (by omega) hf
      obtain ⟨rev, hbfr⟩ : ∃ rev : Bool, ∀ j : Int, 0 < j → j ≤ 2*(r:Int) →
          a s (if rev then z-j else z+j) = false := by
        rcases buffer with h | h
        · exact ⟨false, by simpa using h⟩
        · exact ⟨true, by simpa using h⟩
      apply buffered_scale k _ (by omega)
      exact buffered_box ha h0 hL hR (k := k-18) (by omega) hz rev hbfr
        (by omega) (by change s+r ≤ t+262144*r; omega)
        (by change x-((262144*r : Nat):Int) ≤ z-(r:Int); push_cast; omega)
        (by change z+(r:Int) ≤ x+((262144*r : Nat):Int); push_cast; omega)

end Ruliology.CellularAutomata.Rule30LocalBlackMass





namespace Ruliology.CellularAutomata.Rule30LocalBlackMass



/-- Radius-N occupied-cell mass bound, using the largest dyadic radius at most N. -/
theorem black_mass {a : Diagram} {f : Rule} (ha : Evolves f a)
    (h0 : f false false false = false) (hL : f true false false = true)
    (hR : f false false true = true) (N t : Nat) (x : Int)
    (hN : 0 < N) (ht : N ≤ t) (hx : a t x = true) :
    3^(Nat.log2 N) ≤ 3^21*(blackbox a t x N).card := by
  have hr : 2^(Nat.log2 N) ≤ N := Nat.log2_self_le hN.ne'
  refine (black_mass_dyadic ha h0 hL hR _ t x (hr.trans ht) hx).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (box_subset ?_ ?_ ?_ ?_)))
  all_goals omega

/-- In the single-seed Rule 30 spacetime diagram, no black cell of age at least
the radius can sit in a square thinner than the general black-mass bound. -/
theorem rule30_singleton_black_mass (N t : Nat) (x : Int)
    (hN : 0 < N) (ht : N ≤ t) (hx : Ruliology.CellularAutomata.Rule30Jen.cell t x = true) :
    3^(Nat.log2 N) ≤
      3^21*(blackbox Ruliology.CellularAutomata.Rule30Jen.cell t x N).card :=
  black_mass (f := Ruliology.CellularAutomata.Rule30Jen.rule)
    (fun _ _ => rfl) rfl rfl rfl N t x hN ht hx

end Ruliology.CellularAutomata.Rule30LocalBlackMass
