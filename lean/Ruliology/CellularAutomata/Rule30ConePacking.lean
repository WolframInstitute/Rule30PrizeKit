module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# The Rule 90 exponent at a right tip

At any start age, the first 2^k moving right depths over the next
2^k dates contain at least 5 * 3^k / 189 black cells. In the cone
through date 2^k, 126 times the count is at least
5 * 3^k + 18 * 2^k + 45 for k ≥ 3.

The cone estimate applies to any initial tape with a rightmost black
and any evolution satisfying three local obligations. The proof converts
maximal white intervals to triangles. Slicing the corresponding cubes at
two scales gives the dyadic comparison. All area counts use open unit
triangles, encoded by the two neighboring integer planes of floors.

The last section specializes to Rule 30 and counts discrepancies from a
prescribed first wrong center date. No such first error is assumed or
inferred in the cone or moving-square estimates.
-/

@[expose] public section

/-! ## Basic types, local hypotheses and finite sums -/

namespace Ruliology.CellularAutomata.Rule30ConePacking

structure P where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def P.tot (p : P) := p.x + p.y + p.z
def side (n : Int) (h : P) := h.tot - n
def ok (n : Int) (h : P) : Prop :=
  0 ≤ h.x ∧ 0 ≤ h.y ∧ 0 ≤ h.z ∧ h.x ≤ n ∧ h.y ≤ n ∧ h.z ≤ n ∧
  h.x + h.z ≤ n ∧ 0 ≤ side n h
def apart (n : Int) (h k : P) : Prop :=
  min h.x k.x + min h.y k.y + min h.z k.z ≤ n
def inside (h p : P) : Prop :=
  p.x ≤ h.x ∧ p.y ≤ h.y ∧ p.z ≤ h.z
def cone (n : Int) (p : P) : Prop :=
  0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ p.tot = n
def good (n : Int) (L : List P) : Prop :=
  (∀ h ∈ L, ok n h) ∧ L.Pairwise (apart n)
def total {α} (L : List α) (f : α → Int) : Int := (L.map f).sum
def sqp (s : Int) : Int := max s 0 * max s 0
def clip (n : Int) (h : P) : Int :=
  sqp (side n h - h.x) + sqp (side n h - h.z)
def vis (n : Int) (h : P) : Int := side n h * side n h - clip n h

def Cells (a : Nat → Int → Bool) : Prop :=
  a 0 0 = true ∧ (∀ i : Int, 0 < i → a 0 i = false) ∧
  ∀ t : Nat, ∀ i : Int, a t i = false →
  (a t (i-1) = false → a t (i+1) = false → a (t+1) i = false) ∧
  (a t (i-1) ≠ a t (i+1) → a (t+1) i = true)
def blacks (n : Nat) (a : Nat → Int → Bool) : Int :=
  total (List.range (n+1)) (fun t =>
    (((List.range (2*t+1)).filter (fun i : Nat => a t ((i:Int) - t))).length : Int))
end Ruliology.CellularAutomata.Rule30ConePacking

namespace Ruliology.CellularAutomata.Rule30ConePacking
def remaining (n r : Int) (L : List P) :=
  n*n - total L (fun h => sqp (side n h - r) - clip n h)
def liftScore (n d : Int) (h : P) :=
  4 * sqp (side n h - d) - 3 * sqp (side n h - 2*d) - clip n h
def tri (n : Int) : List P :=
  (List.range (n+1).toNat).flatMap fun x : Nat =>
    (List.range (n+1-x).toNat).map fun y : Nat =>
      ⟨x,y,n-x-y⟩
end Ruliology.CellularAutomata.Rule30ConePacking

namespace Ruliology.CellularAutomata.Rule30ConePacking
variable {α : Type} {L : List α} {f g : α → Int}
@[simp] theorem total_nil (f : α → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (L : List α) (f : α → Int) :
    total (x::L) f = f x + total L f := by simp [total]
theorem total_add (L : List α) (f g : α → Int) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [total_cons, ih]; omega
theorem total_sub (L : List α) (f g : α → Int) :
    total L (fun x => f x - g x) = total L f - total L g := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [total_cons, ih]; omega
theorem total_mul (L : List α) (k : Int) (f : α → Int) :
    total L (fun x => k * f x) = k * total L f := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [total_cons, ih, Int.mul_add]
theorem total_le (h : ∀ x ∈ L, f x ≤ g x) : total L f ≤ total L g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.forall_mem_cons] at h
    simp only [total_cons]
    exact Int.add_le_add h.1 (ih h.2)
theorem total_congr (h : ∀ x ∈ L, f x = g x) : total L f = total L g :=
  Int.le_antisymm (total_le fun x hx => Int.le_of_eq (h x hx))
    (total_le fun x hx => Int.le_of_eq (h x hx).symm)
@[simp] theorem total_zero (L : List α) : total L (fun _ => 0) = 0 := by
  induction L <;> simp [*]
theorem total_comm {β : Type} (L : List α) (M : List β) (f : α → β → Int) :
    total L (fun a => total M (f a)) = total M (fun b => total L (fun a => f a b)) := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [total_cons, total_add, ih]
end Ruliology.CellularAutomata.Rule30ConePacking

/-! ## The integer simplex -/

namespace Ruliology.CellularAutomata.Rule30ConePacking

theorem mem_tri {n : Int} {p : P} : p ∈ tri n ↔ cone n p := by
  simp only [tri, List.mem_flatMap, List.mem_map, List.mem_range, cone, P.tot]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    dsimp
    omega
  · rintro ⟨hx,hy,hz,e⟩
    refine ⟨p.x.toNat, ?_,p.y.toNat, ?_, ?_⟩
    · omega
    · omega
    · cases p
      simp only [P.mk.injEq] at *
      omega

theorem nodup_tri (n : Int) : (tri n).Nodup := by
  unfold tri List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro a b ne e
    simp at e
    omega
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b ne v hv w hw e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    simp at e
    omega

private theorem arithmetic_length (n : Int) (k : Nat) (hk : (k:Int) ≤ n+1) :
    2 * ((((List.range k).map (fun x : Nat => (n+1-x).toNat)).sum : Nat) : Int) =
    (k:Int)*(2*n+3-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := ih (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Int.natCast_add, Int.natCast_succ, Int.toNat_of_nonneg (show 0 ≤ n+1-(k:Int) by omega)]
    grind

theorem length_tri (n : Int) :
    2 * ((tri n).length : Int) = max (n+1) 0 * max (n+2) 0 := by
  simp only [tri, List.length_flatMap, List.length_map, List.length_range]
  by_cases hn : n < -1
  · rw [show (n+1).toNat = 0 by omega, Int.max_eq_right (show n+1 ≤ 0 by omega)]
    simp
  rw [arithmetic_length _ _ (by omega), Int.toNat_of_nonneg (show 0 ≤ n+1 by omega),
    Int.max_eq_left (show n+1 ≥ 0 by omega), Int.max_eq_left (show n+2 ≥ 0 by omega)]
  grind

end Ruliology.CellularAutomata.Rule30ConePacking

/-!
A maximal white interval with endpoints on the sampled parity gives an
inverted triangle. A black cell within two sites of either endpoint protects
the interval as it contracts. The left endpoint may be clipped by the box.
At every active date the right protecting cells are distinct.
-/

namespace Ruliology.CellularAutomata.Rule30ConePacking
namespace WhiteGaps

set_option autoImplicit false

variable {a : Nat → Int → Bool} {n : Int} {h k : P}

theorem tip (ca : Cells a) (t : Nat) :
    a t t = true ∧ ∀ i : Int, (t : Int) < i → a t i = false := by
  induction t with
  | zero => exact ⟨ca.1, ca.2.1⟩
  | succ t ih =>
    constructor
    · apply (ca.2.2 t _ (ih.2 _ (by omega))).2
      rw [show ((t+1:Nat) : Int)-1 = t by omega, ih.1, ih.2 _ (by omega)]
      decide
    · intro i hi
      exact (ca.2.2 t _ (ih.2 _ (by omega))).1
        (ih.2 _ (by omega)) (ih.2 _ (by omega))

private def blank (a : Nat → Int → Bool) (h : P) (t : Nat) : Prop :=
  ∀ i : Int, (t : Int) - 2*h.y ≤ i → i ≤ 2*h.x - t → a t i = false

private def candidate (a : Nat → Int → Bool) (n : Int) (h : P) : Prop :=
  ok n h ∧ blank a h (n-h.z).toNat

private def maximal (a : Nat → Int → Bool) (n : Int) (h : P) : Prop :=
  candidate a n h ∧ ∀ k, candidate a n k → inside k h → k = h

private def guarded (a : Nat → Int → Bool) (n : Int) (h : P) (t : Nat) : Prop :=
  blank a h t ∧
  (a t (2*h.x - t + 1) = true ∨ a t (2*h.x - t + 2) = true) ∧
  (h.y < n → a t ((t : Int) - 2*h.y - 1) = true ∨
    a t ((t : Int) - 2*h.y - 2) = true)

private theorem strict (ca : Cells a) (H : candidate a n h) : h.x < n-h.z := by
  obtain ⟨ho, hb⟩ := H
  unfold ok side P.tot at ho
  by_cases p : h.x < n-h.z
  · exact p
  · have hw := hb ((n-h.z).toNat : Int) (by omega) (by omega)
    rw [(tip ca _).1] at hw
    contradiction

private theorem protect (ca : Cells a) (H : maximal a n h) :
    guarded a n h (n-h.z).toNat := by
  have x := strict ca H.1
  obtain ⟨⟨ho, hb⟩, hm⟩ := H
  unfold ok side P.tot at ho
  let t := (n-h.z).toNat
  change blank a h t at hb
  refine ⟨hb, ?_, ?_⟩
  · change a t (2*h.x - t + 1) = true ∨ a t (2*h.x - t + 2) = true
    by_cases b : a t (2*h.x - t + 1) = true
    · exact Or.inl b
    by_cases c : a t (2*h.x - t + 2) = true
    · exact Or.inr c
    let k : P := ⟨h.x+1,h.y,h.z⟩
    have e := hm k (by
      constructor
      · simp only [k, ok, side, P.tot]; omega
      · change blank a k t
        intro i il ir
        change i ≤ 2*(h.x+1) - t at ir
        change (t : Int) - 2*h.y ≤ i at il
        rcases show i ≤ 2*h.x-t ∨ i = 2*h.x-t+1 ∨ i = 2*h.x-t+2 by omega
          with w|rfl|rfl
        · exact hb i il w
        · exact Bool.eq_false_iff.mpr b
        · exact Bool.eq_false_iff.mpr c)
      (by simp only [inside,k]; omega)
    have z := congrArg P.x e
    change h.x + 1 = h.x at z
    omega
  · intro y
    change a t ((t : Int) - 2*h.y - 1) = true ∨ a t ((t : Int) - 2*h.y - 2) = true
    by_cases b : a t ((t : Int) - 2*h.y - 1) = true
    · exact Or.inl b
    by_cases c : a t ((t : Int) - 2*h.y - 2) = true
    · exact Or.inr c
    let k : P := ⟨h.x,h.y+1,h.z⟩
    have e := hm k (by
      constructor
      · simp only [k, ok, side, P.tot]; omega
      · change blank a k t
        intro i il ir
        change (t : Int) - 2*(h.y+1) ≤ i at il
        change i ≤ 2*h.x - t at ir
        rcases show (t : Int)-2*h.y ≤ i ∨ i = (t : Int)-2*h.y-1 ∨
            i = (t : Int)-2*h.y-2 by omega with w|rfl|rfl
        · exact hb i w ir
        · exact Bool.eq_false_iff.mpr b
        · exact Bool.eq_false_iff.mpr c)
      (by simp only [inside,k]; omega)
    have z := congrArg P.y e
    change h.y + 1 = h.y at z
    omega

private theorem evolve (ca : Cells a) {t : Nat} (H : guarded a n h t)
    (active : (t : Int) < h.x + h.y) : guarded a n h (t+1) := by
  obtain ⟨hb, hr, hl⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · intro i il ir
    exact (ca.2.2 t i (hb i (by omega) (by omega))).1
      (hb _ (by omega) (by omega)) (hb _ (by omega) (by omega))
  · let r := 2*h.x - t
    rw [show 2*h.x - ((t+1:Nat) : Int) + 1 = r by unfold r; omega,
        show 2*h.x - ((t+1:Nat) : Int) + 2 = r+1 by unfold r; omega]
    have br : a t r = false := hb r (by unfold r; omega) (by unfold r; omega)
    by_cases b : a t (r+1) = true
    · left
      apply (ca.2.2 t r br).2
      rw [b,hb (r-1) (by unfold r; omega) (by unfold r; omega)]
      decide
    · right
      apply (ca.2.2 t (r+1) (Bool.eq_false_iff.mpr b)).2
      have c : a t (r+2) = true := hr.resolve_left b
      rw [show r+1-1 = r by omega, br, show r+1+1 = r+2 by omega, c]
      decide
  · intro y
    let l := (t : Int) - 2*h.y
    rw [show ((t+1:Nat) : Int) - 2*h.y - 1 = l by unfold l; omega,
        show ((t+1:Nat) : Int) - 2*h.y - 2 = l-1 by unfold l; omega]
    have bl : a t l = false := hb l (by unfold l; omega) (by unfold l; omega)
    by_cases b : a t (l-1) = true
    · left
      apply (ca.2.2 t l bl).2
      rw [b,hb (l+1) (by unfold l; omega) (by unfold l; omega)]
      decide
    · right
      apply (ca.2.2 t (l-1) (Bool.eq_false_iff.mpr b)).2
      have c : a t (l-2) = true := (hl y).resolve_left b
      rw [show l-1+1 = l by omega, bl, show l-1-1 = l-2 by omega, c]
      decide

private theorem alive (ca : Cells a) (H : maximal a n h) {t : Nat}
    (low : n-h.z ≤ (t : Int)) (high : (t : Int) ≤ h.x+h.y) :
    guarded a n h t := by
  induction t with
  | zero =>
    have hz := H.1.1.2.2.2.2.2.1
    simpa only [show (n-h.z).toNat = 0 by omega] using protect ca H
  | succ t ih =>
    by_cases b : n-h.z ≤ (t : Int)
    · exact evolve ca (ih b (by omega)) (by omega)
    · simpa only [show (n-h.z).toNat = t+1 by omega] using protect ca H

/-- If the intervals meet then each unclipped endpoint of the first
prevents the second from extending any farther. -/
private theorem ordered {t : Nat} (u : guarded a n h t) (v : guarded a n k t)
    (okK : ok n k) (cross : (t : Int) ≤ h.x+k.y) (cross' : (t : Int) ≤ k.x+h.y) :
    k.x ≤ h.x ∧ k.y ≤ h.y := by
  constructor
  · by_cases x : k.x ≤ h.x
    · exact x
    rcases u.2.1 with b|b <;> rw [v.1 _ (by omega) (by omega)] at b <;> contradiction
  · by_cases y : k.y ≤ h.y
    · exact y
    have ky := okK.2.2.2.2.1
    rcases u.2.2 (by omega) with b|b <;> rw [v.1 _ (by omega) (by omega)] at b <;> contradiction

private theorem coincide (ca : Cells a) (H : maximal a n h) (K : maximal a n k)
    {t : Nat} (lowH : n-h.z ≤ (t : Int)) (highH : (t : Int) ≤ h.x+h.y)
    (lowK : n-k.z ≤ (t : Int)) (highK : (t : Int) ≤ k.x+k.y)
    (cross : (t : Int) ≤ h.x+k.y) (cross' : (t : Int) ≤ k.x+h.y) : h = k := by
  have u := alive ca H lowH highH
  have v := alive ca K lowK highK
  by_cases z : k.z ≤ h.z
  · have xy := ordered u v K.1.1 cross cross'
    exact K.2 h H.1 ⟨xy.1,xy.2,z⟩
  · have xy := ordered v u H.1.1 cross' cross
    exact (H.2 k K.1 ⟨xy.1,xy.2,by omega⟩).symm

private theorem separated (ca : Cells a) (H : maximal a n h) (K : maximal a n k)
    (neq : h ≠ k) : apart n h k := by
  have hz := H.1.1.2.2.2.2.2.1
  have kz := K.1.1.2.2.2.2.2.1
  unfold apart
  apply Int.le_of_not_gt
  intro bad
  let t := (n-min h.z k.z).toNat
  exact neq (coincide ca H K (t:=t) (by unfold t; omega) (by unfold t; omega)
    (by unfold t; omega) (by unfold t; omega) (by unfold t; omega) (by unfold t; omega))

/-- Finite ascent to a maximal triangle, ordered by its three coordinates. -/
private theorem extend (C : candidate a n h) :
    ∃ k, maximal a n k ∧ inside k h := by
  induction hd : (3*n-h.tot).toNat using Nat.strongRecOn generalizing h with
  | ind d ih =>
    by_cases m : maximal a n h
    · exact ⟨h,m,by simp [inside]⟩
    have bigger : ∃ k, candidate a n k ∧ inside k h ∧ k ≠ h := by
      apply Classical.byContradiction
      intro no
      apply m
      refine ⟨C,fun k ck sub => ?_⟩
      apply Classical.byContradiction
      exact fun ne => no ⟨k,ck,sub,ne⟩
    obtain ⟨k,ck,sub,ne⟩ := bigger
    have lt : (3*n-k.tot).toNat < d := by
      have b := ck.1
      have dif : k.x ≠ h.x ∨ k.y ≠ h.y ∨ k.z ≠ h.z := by
        apply Classical.byContradiction
        intro no
        apply ne
        have ex : k.x = h.x := by omega
        have ey : k.y = h.y := by omega
        have ez : k.z = h.z := by omega
        cases h; cases k
        simp_all
      unfold ok at b
      unfold inside at sub
      unfold P.tot at hd ⊢
      omega
    obtain ⟨r,mr,sr⟩ := ih _ lt ck rfl
    exact ⟨r,mr,by unfold inside at sub sr ⊢; omega⟩

private theorem cover (p : P) (cp : cone n p)
    (b : a (p.x+p.y).toNat (p.x-p.y) = false) :
    ∃ h, maximal a n h ∧ inside h p := by
  apply extend
  unfold cone P.tot at cp
  constructor
  · unfold ok side P.tot
    omega
  · intro i il ir
    rw [show (n-p.z).toNat = (p.x+p.y).toNat by omega,
        show i = p.x-p.y by omega]
    exact b

private theorem select (R : P → Prop) (L : List P) :
    ∃ M : List P, M.Nodup ∧ ∀ h, h ∈ M ↔ h ∈ L ∧ R h := by
  induction L with
  | nil => exact ⟨[],List.nodup_nil,by simp⟩
  | cons p L ih =>
    obtain ⟨M,nd,mem⟩ := ih
    by_cases a : p ∈ M
    · refine ⟨M,nd,fun h => ?_⟩
      rw [List.mem_cons]
      constructor
      · intro hm
        exact ⟨Or.inr ((mem h).mp hm).1, ((mem h).mp hm).2⟩
      · rintro ⟨rfl|u,v⟩
        · exact a
        · exact (mem h).mpr ⟨u,v⟩
    by_cases b : R p
    · refine ⟨p::M, List.nodup_cons.mpr ⟨a,nd⟩,fun h => ?_⟩
      rw [List.mem_cons,List.mem_cons,mem]
      constructor
      · rintro (rfl|⟨u,v⟩)
        · exact ⟨Or.inl rfl,b⟩
        · exact ⟨Or.inr u,v⟩
      · rintro ⟨u|u,v⟩
        · exact Or.inl u
        · exact Or.inr ⟨u,v⟩
    · refine ⟨M,nd,fun h => ?_⟩
      rw [List.mem_cons,mem]
      constructor
      · exact fun hv => ⟨Or.inr hv.1,hv.2⟩
      · rintro ⟨rfl|u,v⟩
        · contradiction
        · exact ⟨u,v⟩

private theorem enumerate (a : Nat → Int → Bool) (n : Nat) :
    ∃ L : List P, L.Nodup ∧ ∀ h, h ∈ L ↔ maximal a n h := by
  let box := (List.range (n+1)).flatMap fun x : Nat =>
    (List.range (n+1)).flatMap fun y : Nat =>
      (List.range (n+1)).map fun z : Nat => P.mk x y z
  obtain ⟨L,nd,mem⟩ := select (maximal a n) box
  refine ⟨L,nd,fun h => ?_⟩
  rw [mem]
  constructor
  · exact And.right
  · intro hyp
    refine ⟨?_,hyp⟩
    have b := hyp.1.1
    unfold ok at b
    unfold box
    refine List.mem_flatMap.mpr ⟨h.x.toNat,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨h.y.toNat,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨h.z.toNat,List.mem_range.mpr (by omega),?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ h.x),Int.toNat_of_nonneg (by omega : 0 ≤ h.y),
      Int.toNat_of_nonneg (by omega : 0 ≤ h.z)]

private def toll (n : Int) (h : P) (t : Nat) : Int :=
  if n-h.z ≤ (t : Int) ∧ (t : Int) ≤ h.x+h.y then 1 else 0

private theorem range_step (m : Nat) (f : Nat → Int) :
    total (List.range (m+1)) f = total (List.range m) f + f m := by
  simp [total,List.range_succ,List.map_append,List.sum_append]

private theorem toll_sum (n : Nat) (H : ok n h) :
    total (List.range (n+1)) (toll n h) = min (side n h) h.z + 1 := by
  unfold ok side P.tot at H
  have formula (m : Nat) :
      total (List.range m) (toll n h) =
        max 0 (min (m : Int) (h.x+h.y+1) - ((n : Int)-h.z)) := by
    induction m with
    | zero =>
      rw [List.range_zero,total_nil]
      omega
    | succ m ih =>
      rw [range_step,ih]
      unfold toll
      split <;> omega
  rw [formula]
  unfold side P.tot
  omega

private def blackIndices (a : Nat → Int → Bool) (t : Nat) : List Nat :=
  (List.range (2*t+1)).filter fun i : Nat => a t ((i : Int)-t)

private theorem witness (ca : Cells a) (H : maximal a n h) {t : Nat}
    (act : n-h.z ≤ (t : Int) ∧ (t : Int) ≤ h.x+h.y) :
    ∃ i ∈ blackIndices a t, 2*h.x < (i : Int) ∧ (i : Int) ≤ 2*h.x+2 := by
  have x := strict ca H.1
  have lo := H.1.1.1
  have guard := (alive ca H act.1 act.2).2.1
  rcases guard with b|b
  · refine ⟨(2*h.x+1).toNat,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,
        by omega,by omega⟩
    change a t (((2*h.x+1).toNat : Int)-t) = true
    rw [show ((2*h.x+1).toNat : Int)-t = 2*h.x-t+1 by omega]
    exact b
  · refine ⟨(2*h.x+2).toNat,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,
        by omega,by omega⟩
    change a t (((2*h.x+2).toNat : Int)-t) = true
    rw [show ((2*h.x+2).toNat : Int)-t = 2*h.x-t+2 by omega]
    exact b

private theorem count (ca : Cells a) (L : List P) (nd : L.Nodup)
    (H : ∀ h ∈ L, maximal a n h) (t : Nat) (S : List Nat)
    (wit : ∀ h ∈ L, n-h.z ≤ (t : Int) ∧ (t : Int) ≤ h.x+h.y →
      ∃ i ∈ S, 2*h.x < (i : Int) ∧ (i : Int) ≤ 2*h.x+2) :
    total L (fun h => toll n h t) ≤ (S.length : Int) := by
  induction L generalizing S with
  | nil => rw [total_nil]; omega
  | cons h L ih =>
    rw [List.nodup_cons] at nd
    simp only [List.forall_mem_cons] at H wit
    rw [total_cons]
    by_cases act : n-h.z ≤ (t : Int) ∧ (t : Int) ≤ h.x+h.y
    · obtain ⟨i,hi,li,ui⟩ := wit.1 act
      have pos : 0 < S.length := by
        cases S with
        | nil => contradiction
        | cons => simp
      have sub := ih nd.2 H.2 (S.erase i) (by
        intro k hk active
        obtain ⟨j,hj,lj,uj⟩ := wit.2 k hk active
        have ne : j ≠ i := by
          intro eq
          have xy : k.x = h.x := by omega
          have same := coincide ca H.1 (H.2 k hk) act.1 act.2 active.1 active.2
            (by omega) (by omega)
          exact nd.1 (same.symm ▸ hk)
        exact ⟨j,(List.mem_erase_of_ne ne).mpr hj,lj,uj⟩)
      rw [List.length_erase_of_mem hi] at sub
      rw [toll,ite_eq_left act]
      omega
    · rw [toll,ite_eq_right act,Int.zero_add]
      exact ih nd.2 H.2 S wit.2

private theorem budget (ca : Cells a) (n : Nat) (L : List P) (nd : L.Nodup)
    (H : ∀ h ∈ L, maximal a n h) :
    total L (fun h => min (side n h) h.z + 1) ≤ blacks n a := by
  have eq : total L (fun h => min (side n h) h.z + 1) =
      total L (fun h => total (List.range (n+1)) (toll n h)) :=
    total_congr fun h hm => (toll_sum n (H h hm).1.1).symm
  rw [eq,total_comm]
  unfold blacks
  apply total_le
  intro t _
  exact count ca L nd H t (blackIndices a t) (fun h hm => witness ca (H h hm))

end WhiteGaps

open WhiteGaps

/-- Maximal lattice gaps cover the white sites of the sampled parity. At
each date their right endpoints consume distinct black cells of the cone. -/
theorem cells_pack {a : Nat → Int → Bool} (ca : Cells a) (n : Nat) :
    ∃ L : List P, good n L ∧
      (∀ p : P, cone n p → a (p.x+p.y).toNat (p.x-p.y) = false → ∃ h ∈ L, inside h p) ∧
      total L (fun h => min (side n h) h.z + 1) ≤ blacks n a := by
  obtain ⟨L,nd,mem⟩ := enumerate a n
  have H := fun h hm => (mem h).mp hm
  refine ⟨L,⟨fun h hm => (H h hm).1.1,?_⟩,?_,budget ca n L nd H⟩
  · exact List.Pairwise.imp_of_mem (fun u v ne => separated ca (H _ u) (H _ v) ne) nd
  · intro p cp b
    obtain ⟨h,m,s⟩ := cover p cp b
    exact ⟨h,(mem h).mpr m,s⟩

end Ruliology.CellularAutomata.Rule30ConePacking

/-! Packing shrinking white intervals by cutting disjoint cubes.

The two types of open unit triangle in the plane of integer sum S
are indexed by floors with sum S−1 and S−2. Counting both gives exact
doubled area on all shapes used below, even on shared faces. -/
namespace Ruliology.CellularAutomata.Rule30ConePacking
namespace Sections
open Classical
noncomputable section

def unitPlanes (S : Int) (p : P) : Prop := S-2 ≤ p.tot ∧ p.tot < S
def above (a p : P) : Prop := a.x ≤ p.x ∧ a.y ≤ p.y ∧ a.z ≤ p.z
def below (a p : P) : Prop := p.x < a.x ∧ p.y < a.y ∧ p.z < a.z
def mesh (m : Int) := tri (m-1) ++ tri (m-2)
def addP (a p : P) : P := ⟨a.x+p.x, a.y+p.y, a.z+p.z⟩
def reflect (a p : P) : P := ⟨a.x-1-p.x, a.y-1-p.y, a.z-1-p.z⟩
def up (S : Int) (a : P) := (mesh (S - a.tot)).map (addP a)
def down (S : Int) (a : P) := (mesh (a.tot - S)).map (reflect a)

theorem mem_mesh {m : Int} {p : P} :
    p ∈ mesh m ↔ unitPlanes m p ∧ 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z := by
  simp only [mesh, List.mem_append, mem_tri, cone, unitPlanes]
  omega

theorem mem_up {S : Int} {a p : P} :
    p ∈ up S a ↔ unitPlanes S p ∧ above a p := by
  simp only [up, List.mem_map, mem_mesh, unitPlanes, P.tot, above]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simp only [addP]
    omega
  · intro h
    refine ⟨⟨p.x-a.x,p.y-a.y,p.z-a.z⟩,?_,?_⟩
    · dsimp
      omega
    · cases p
      simp only [addP, P.mk.injEq]
      omega

theorem mem_down {S : Int} {a p : P} :
    p ∈ down S a ↔ unitPlanes S p ∧ below a p := by
  simp only [down, List.mem_map, mem_mesh, unitPlanes, P.tot, below]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simp only [reflect]
    omega
  · intro h
    refine ⟨reflect a p,?_,?_⟩
    · simp only [reflect]
      omega
    · cases p
      simp only [reflect, P.mk.injEq]
      omega

theorem count_mesh (m : Int) : ((mesh m).length : Int) = sqp m := by
  have a := length_tri (m-1)
  have b := length_tri (m-2)
  simp only [mesh, List.length_append, Int.natCast_add, sqp]
  by_cases c : m ≤ 0
  · rw [show max (m-1+1) 0 = 0 by omega] at a
    rw [show max (m-2+1) 0 = 0 by omega] at b
    rw [show max m 0 = 0 by omega]
    simp only [Int.zero_mul] at a b ⊢
    omega
  rw [show max (m-1+1) 0 = m by omega, show max (m-1+2) 0 = m+1 by omega] at a
  rw [show max (m-2+1) 0 = m-1 by omega, show max (m-2+2) 0 = m by omega] at b
  rw [show max m 0 = m by omega]
  grind

theorem mesh_nodup (m : Int) : (mesh m).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨nodup_tri _,nodup_tri _,?_⟩
  intro x hx y hy e
  subst y
  have a := (mem_tri.mp hx).2.2.2
  have b := (mem_tri.mp hy).2.2.2
  omega

theorem up_nodup (S : Int) (a : P) : (up S a).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (mesh_nodup _)
  intro p q ne e
  apply ne
  cases p; cases q
  simp only [addP, P.mk.injEq] at *
  omega

theorem down_nodup (S : Int) (a : P) : (down S a).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (mesh_nodup _)
  intro p q ne e
  apply ne
  cases p; cases q
  simp only [reflect, P.mk.injEq] at *
  omega

def tick (p : Prop) : Int := if p then 1 else 0
def count (D : List P) (Q : P → Prop) := total D (fun p => tick (Q p))

theorem hits {q : P} {M : List P} (hM : M.Nodup) :
    total M (fun p => tick (p = q)) = tick (q ∈ M) := by
  induction M with
  | nil => simp [tick]
  | cons a M ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hM
    rw [total_cons, ih hs, List.mem_cons]
    by_cases e : a = q
    · subst a
      simp [tick,hn]
    · simp [tick,e,Ne.symm e]

theorem all_hits (M : List P) : total M (fun _ => 1) = (M.length : Int) := by
  induction M with
  | nil => simp
  | cons a M ih => simp [ih, Int.add_comm]

theorem count_list {Q : P → Prop} {D M : List P}
    (d : D.Nodup) (m : M.Nodup)
    (h : ∀ p, p ∈ M ↔ p ∈ D ∧ Q p) : count D Q = (M.length : Int) := by
  calc
    count D Q = total D (fun p => total M (fun q => tick (q=p))) := by
      apply total_congr
      intro p hp
      rw [hits m]
      simp [h p,hp]
    _ = total M (fun q => total D (fun p => tick (q=p))) := total_comm D M _
    _ = total M (fun _ => 1) := by
      apply total_congr
      intro q hq
      simp only [eq_comm (a:=q)]
      rw [hits d]
      simp [tick,((h q).mp hq).1]
    _ = _ := all_hits M

def domain (n r : Int) := up (n+2*r) ⟨-n,-n,-n⟩
theorem count_up {n r : Int} (a : P) (ha : above ⟨-n,-n,-n⟩ a) :
    count (domain n r) (above a) = sqp (n+2*r-a.tot) := by
  have c := @count_list (above a) (domain n r) (up (n+2*r) a)
    (up_nodup _ _) (up_nodup _ _) (by
      intro p
      simp only [domain, mem_up, above, unitPlanes, P.tot] at *
      omega)
  simpa only [up, List.length_map, count_mesh] using c

theorem count_down {n r : Int} (a : P)
    (ha : a.x ≤ n+r ∧ a.y ≤ n+r ∧ a.z ≤ n+r) :
    count (domain n r) (below a) = sqp (a.tot - (n+2*r)) := by
  have c := @count_list (below a) (domain n r) (down (n+2*r) a)
    (up_nodup _ _) (down_nodup _ _) (by
      intro p
      simp only [domain, mem_down, mem_up, above, below, unitPlanes, P.tot] at *
      omega)
  simpa only [down, List.length_map, count_mesh] using c

/-- Translate the cube [h−s,h] by a common r. Each unit cell is tested
using its three integer floors. -/
def base (n r : Int) (h : P) : P :=
  ⟨h.x+r-side n h,h.y+r-side n h,h.z+r-side n h⟩
def roof (r : Int) (h : P) : P := ⟨h.x+r,h.y+r,h.z+r⟩
def box (n r : Int) (h p : P) : Prop := above (base n r h) p ∧ below (roof r h) p
def visible (n r : Int) (h p : P) : Prop := box n r h p ∧ 0 ≤ p.x ∧ 0 ≤ p.z
def mass (n r : Int) (h : P) := count (domain n r) (visible n r h)

theorem tick_cover {q a b c d e f : Prop} (hc : q → a ∨ b ∨ c ∨ d ∨ e ∨ f) :
    tick q ≤ tick a + tick b + tick c + tick d + tick e + tick f := by
  unfold tick
  grind

/-- The lower cone of a cube is covered by its visible section, three
corner triangles and two exterior triangles. An upper bound on these
five losses is enough. -/
theorem raw_mass {n r : Int} (hr : 0 ≤ r) {h : P} (hv : ok n h) :
    sqp (2*side n h-r) ≤ mass n r h + 3*sqp (side n h-r) + clip n h := by
  let D := domain n r
  let l := base n r h
  let a : P := ⟨h.x+r, l.y, l.z⟩
  let b : P := ⟨l.x, h.y+r, l.z⟩
  let c : P := ⟨l.x, l.y, h.z+r⟩
  let e : P := ⟨0,h.y+r,h.z+r⟩
  let f : P := ⟨h.x+r,h.y+r,0⟩
  have cover : count D (above l) ≤ mass n r h +
      count D (above a) + count D (above b) + count D (above c) +
      count D (below e) + count D (below f) := by
    unfold mass count
    change _ ≤ total D _ + total D _ + total D _ + total D _ + total D _ + total D _
    simp only [← total_add]
    apply total_le
    intro p _
    apply tick_cover
    simp only [visible, box, a, b, c, e, f, l, above, below, roof]
    omega
  simp only [ok, side, P.tot] at hv
  have ml := count_up (n:=n) (r:=r) l (by
    simp only [l, above, base, side, P.tot]
    omega)
  have ma := count_up (n:=n) (r:=r) a (by
    simp only [a,l, above, base, side, P.tot]
    omega)
  have mb := count_up (n:=n) (r:=r) b (by
    simp only [b,l, above, base, side, P.tot]
    omega)
  have mc := count_up (n:=n) (r:=r) c (by
    simp only [c,l, above, base, side, P.tot]
    omega)
  have me := count_down (n:=n) (r:=r) e (by dsimp [e]; omega)
  have mf := count_down (n:=n) (r:=r) f (by dsimp [f]; omega)
  dsimp only [D] at cover
  rw [ml,ma,mb,mc,me,mf] at cover
  rw [show n+2*r-l.tot = 2*side n h-r by simp only [l,base,side,P.tot]; omega,
    show n+2*r-a.tot = side n h-r by simp only [a,l,base,side,P.tot]; omega,
    show n+2*r-b.tot = side n h-r by simp only [b,l,base,side,P.tot]; omega,
    show n+2*r-c.tot = side n h-r by simp only [c,l,base,side,P.tot]; omega,
    show e.tot-(n+2*r) = side n h-h.x by simp only [e,side,P.tot]; omega,
    show f.tot-(n+2*r) = side n h-h.z by simp only [f,side,P.tot]; omega] at cover
  unfold clip
  omega

/-- Disjointness of the original triangles already separates the cubes
in at least one coordinate. This uses three coordinates. -/
theorem separated {n r : Int} {h k p : P} (ha : apart n h k) :
    box n r h p → box n r k p → False := by
  simp only [apart, box, above, below, base, roof, side, P.tot] at *
  omega

theorem mass_top {n r : Int} {h p : P} (hv : ok n h)
    (hp : visible n r h p) : above ⟨0,r,0⟩ p := by
  simp only [ok,visible,box,above,base,side,P.tot] at *
  omega

theorem disjoint_sum {L : List P} {p : P} {n : Int} (r : Int)
    (hl : good n L) :
    total L (fun h => tick (visible n r h p)) ≤ tick (above ⟨0,r,0⟩ p) := by
  induction L with
  | nil =>
    rw [total_nil]
    unfold tick
    split <;> omega
  | cons h L ih =>
    obtain ⟨hok,ap⟩ := hl
    simp only [List.forall_mem_cons] at hok
    obtain ⟨a,hl⟩ := List.pairwise_cons.mp ap
    rw [total_cons]
    by_cases v : visible n r h p
    · have ht : total L (fun k => tick (visible n r k p)) = total L (fun _ => 0) := by
        apply total_congr
        intro k hk
        have vn : ¬ visible n r k p := fun u => separated (a k hk) v.1 u.1
        simp [tick,vn]
      rw [ht,total_zero]
      simp [tick,v,mass_top hok.1 v]
    · simpa [tick,v] using ih ⟨hok.2,hl⟩

theorem packing_bound {n r : Int} (hn : 0 ≤ n) (hr : 0 ≤ r)
    {L : List P} (hl : good n L) :
    total L (mass n r) ≤ (n+r)*(n+r) := by
  calc
    total L (mass n r) = total (domain n r)
        (fun p => total L (fun h => tick (visible n r h p))) := by
      exact total_comm L (domain n r) (fun h p => tick (visible n r h p))
    _ ≤ count (domain n r) (above ⟨0,r,0⟩) := total_le fun _ _ => disjoint_sum r hl
    _ = (n+r)*(n+r) := by
      rw [count_up (n:=n) (r:=r) ⟨0,r,0⟩ (by simp only [above];omega)]
      simp only [P.tot, sqp]
      rw [show max (n+2*r-(0+r+0)) 0 = n+r by omega]

theorem sqp_two (a : Int) : sqp (2*a) = 4 * sqp a := by
  unfold sqp
  rw [show max (2*a) 0 = 2 * max a 0 by omega]
  grind

end
end Sections
open Sections

/-- The discrete slice inequality. No continuum approximation is involved. -/
theorem slice_bound {n : Int} (hn : 0 ≤ n) {L : List P} (hl : good n L)
    (d : Int) (hd : 0 ≤ d) :
    total L (liftScore n d) ≤ (n+2*d)*(n+2*d) := by
  apply Int.le_trans _ (packing_bound hn (show 0 ≤ 2*d by omega) hl)
  apply total_le
  intro h hh
  have lo := raw_mass (r:=2*d) (by omega) (hl.1 h hh)
  rw [show 2*side n h-2*d = 2*(side n h-d) by omega, sqp_two] at lo
  unfold liftScore
  omega

theorem slice_zero {n : Int} (hn : 0 ≤ n) {L : List P} (hl : good n L) :
    total L (vis n) ≤ n*n := by
  have bound := slice_bound hn hl 0 (by decide)
  rw [show n+2*0=n by omega] at bound
  apply Int.le_trans _ bound
  apply total_le
  intro h hh
  have hs : 0 ≤ side n h := (hl.1 h hh).2.2.2.2.2.2.2
  simp only [vis,liftScore,sqp,Int.mul_zero,Int.sub_zero,Int.max_eq_left hs]
  omega
end Ruliology.CellularAutomata.Rule30ConePacking

/-! ## Full packings and comparison with the Sierpiński construction

In this section the downward triangles must be entirely inside the
outer triangle. The stronger bound is attained by subdividing into four
equal triangles and removing the central one recursively. -/
namespace Ruliology.CellularAutomata.Rule30ConePacking
open Sections

def enclosed (n : Int) (h : P) : Prop :=
  ok n h ∧ side n h ≤ h.x ∧ side n h ≤ h.z
def packing (n : Int) (L : List P) : Prop :=
  (∀ h ∈ L, enclosed n h) ∧ L.Pairwise (apart n)

private theorem packed_good {n : Int} {L : List P} (h : packing n L) : good n L :=
  ⟨fun x e => (h.1 x e).1,h.2⟩

private theorem packed_sum {n r : Int} {L : List P} (h : packing n L) (p : P) :
    total L (fun a => tick (visible n r a p)) ≤ tick (above ⟨r,r,r⟩ p) := by
  by_cases e : above ⟨r,r,r⟩ p
  · have b := disjoint_sum (p:=p) r (packed_good h)
    have c : tick (above ⟨0,r,0⟩ p) ≤ 1 := by unfold tick; split <;> omega
    exact Int.le_trans b (by simpa only [tick, ite_eq_left e] using c)
  · have t : total L (fun a => tick (visible n r a p)) = total L (fun _ => 0) := by
      apply total_congr
      intro a ha
      have hn : ¬ visible n r a p := by
        have m := h.1 a ha
        intro vp
        apply e
        simp only [enclosed,ok,visible,box,above,base,side,P.tot] at m vp ⊢
        omega
      simp [tick,hn]
    rw [t,total_zero]
    simp [tick,e]

theorem enclosed_slice {n d : Int} {L : List P} (hn : 0 ≤ n) (hd : 0 ≤ d)
    (h : packing n L) :
    total L (fun a => 4*sqp (side n a-d) - 3*sqp (side n a-2*d)) ≤ sqp (n-2*d) := by
  calc
    _ ≤ total L (mass n (2*d)) := by
      apply total_le
      intro a ha
      have good := h.1 a ha
      have lo := raw_mass (r:=2*d) (by omega) good.1
      have noclip : clip n a = 0 := by
        simp only [clip,sqp]
        rw [Int.max_eq_right (show side n a - a.x ≤ 0 by have := good.2.1;omega),
            Int.max_eq_right (show side n a - a.z ≤ 0 by have := good.2.2;omega)]
        decide
      rw [show 2*side n a-2*d=2*(side n a-d) by omega,sqp_two,noclip] at lo
      omega
    _ = total (domain n (2*d)) (fun p => total L (fun a => tick (visible n (2*d) a p))) :=
      total_comm L _ (fun a p => tick (visible n (2*d) a p))
    _ ≤ count (domain n (2*d)) (above ⟨2*d,2*d,2*d⟩) := total_le (fun p _ => packed_sum h p)
    _ = _ := by
      rw [count_up (n:=n) (r:=2*d) ⟨2*d,2*d,2*d⟩ (by simp only [above]; omega)]
      simp only [P.tot]
      rw [show n+2*(2*d)-(2*d+2*d+2*d)=n-2*d by omega]

def erosion (n d : Int) (L : List P) : Int := total L (fun a => sqp (side n a - d))

private def trimmedScore (n d : Int) (L : List P) :=
  2*(n*n-erosion n d L) + 4*n*d - d*d

private theorem packed_step {n d : Int} {L : List P} (hn : 0 ≤ n) (hd : 0 ≤ d)
    (h : packing n L) (hnd : 2*d ≤ n) :
    3*trimmedScore n (2*d) L ≤ 4*trimmedScore n d L := by
  have p := enclosed_slice hn hd h
  simp only [total_sub,total_mul] at p
  have b : sqp (n-2*d) = (n-2*d)*(n-2*d) := by
    simp only [sqp,Int.max_eq_left (show 0 ≤ n-2*d by omega)]
  rw [b] at p
  unfold trimmedScore erosion
  grind

private theorem packed_rec {n d : Int} {L : List P} (k : Nat) (hd : 0 < d)
    (h : packing n L) (hnd : 2^k*d ≤ n) :
    3^k * trimmedScore n (2^k*d) L ≤ 4^k * trimmedScore n d L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ (2:Int),Int.mul_comm ((2:Int)^k),Int.mul_assoc] at hnd ⊢
    have hd' : 0 < (2:Int)^k*d := Int.mul_pos (Int.pow_pos (by decide)) hd
    have p := packed_step (by omega) (Int.le_of_lt hd') h hnd
    have old := ih (by omega)
    rw [Int.pow_succ (3:Int),Int.pow_succ (4:Int)]
    calc
      _ = 3^k * (3*trimmedScore n (2*(2^k*d)) L) := by rw [Int.mul_assoc]
      _ ≤ 3^k * (4*trimmedScore n (2^k*d) L) :=
        Int.mul_le_mul_of_nonneg_left p (Int.pow_nonneg (by decide))
      _ = 4 * (3^k * trimmedScore n (2^k*d) L) := by grind
      _ ≤ 4 * (4^k * trimmedScore n d L) := Int.mul_le_mul_of_nonneg_left old (by decide)
      _ = _ := by grind

/-- At the dyadic scales the entire erosion profile of a packing is
bounded by the profile of the Sierpiński packing. Integer coordinates. -/
theorem sierpinski_bound (k : Nat) {n d : Int} (hd : 0 < d) (hnd : n = 2^k*d)
    {L : List P} (h : packing n L) :
    2 * erosion n d L + 5 * 3^k * (d*d) ≤ 2*(n*n) + 4*n*d - d*d := by
  have empty : erosion n n L = 0 := by
    unfold erosion
    rw [show total L (fun a => sqp (side n a-n)) = total L (fun _ => 0) by
      apply total_congr
      intro a ha
      have e := (h.1 a ha).1
      unfold ok at e
      have bound := (h.1 a ha).2.1
      change sqp (side n a - n) = _
      rw [sqp, Int.max_eq_right (show side n a - n ≤ 0 by omega)]
      decide]
    exact total_zero _
  have hh := packed_rec k hd h (Int.le_of_eq hnd.symm)
  rw [← hnd] at hh
  unfold trimmedScore at hh
  rw [empty] at hh
  have size : n*n = 4^k*(d*d) := by
    rw [hnd,show (4:Int) = 2*2 by decide, Int.mul_pow]
    grind
  have hq : 2*(n*n-0)+4*n*n-n*n = 5*(4^k*(d*d)) := by grind
  rw [hq] at hh
  have he : (4:Int)^k * (5*3^k*(d*d)) ≤ 4^k * (2*(n*n-erosion n d L)+4*n*d-d*d) := by
    apply Int.le_trans _ hh
    exact Int.le_of_eq (by ac_rfl)
  have hp := Int.le_of_mul_le_mul_left he (Int.pow_pos (by decide))
  omega

end Ruliology.CellularAutomata.Rule30ConePacking

/-! ## Iteration from the one-eighth scale -/

namespace Ruliology.CellularAutomata.Rule30ConePacking

private theorem square_nonneg (s : Int) : 0 ≤ s*s := by
  by_cases h : 0 ≤ s
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -s := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

private theorem scale_small (s d : Int) (hd : 0 ≤ d) (h1 : d ≤ s) (h2 : s ≤ 4*d) :
    3*(s*s) ≤ 8*(s*s-(s-d)*(s-d)) := by
  have h := Int.mul_nonneg (Int.sub_nonneg.mpr h1) (Int.sub_nonneg.mpr h2)
  have h' := Int.mul_nonneg hd (show 0 ≤ s+4*d by omega)
  grind

private theorem scale_large (s d x z : Int) (hxz : x+z ≤ 8*d) (hs : 4*d ≤ s) :
    3*(s*s-(sqp (s-x)+sqp (s-z))) ≤ 8*(s*s-(s-d)*(s-d)) := by
  let a := max (s-x) 0
  let b := max (s-z) 0
  have hab : 2*(s-4*d) ≤ a+b := by unfold a b; omega
  have h := Int.mul_nonneg (show 0 ≤ a+b-2*(s-4*d) by omega)
    (show 0 ≤ a+b+2*(s-4*d) by omega)
  have h' := square_nonneg (a-b)
  have hh := square_nonneg (3*s-16*d)
  have hh' := square_nonneg d
  change 3*(s*s-(a*a+b*b)) ≤ _
  grind

private theorem scale_each (n d : Int) (hd : 0 ≤ d) (hn : n ≤ 8*d)
    (p : P) (hp : ok n p) :
    8 * (sqp (side n p - d) - clip n p) ≤ 5 * vis n p := by
  have hxz : p.x+p.z ≤ 8*d := by unfold ok at hp; omega
  have hc : 0 ≤ clip n p := by
    unfold clip sqp
    exact Int.add_nonneg (square_nonneg _) (square_nonneg _)
  unfold vis
  by_cases h : d ≤ side n p
  · have h' : sqp (side n p-d) = (side n p-d)*(side n p-d) := by
      unfold sqp; rw [Int.max_eq_left (by omega)]
    rw [h']
    by_cases hm : side n p ≤ 4*d
    · have hm' := scale_small (side n p) d hd h hm
      omega
    · have hm' := scale_large (side n p) d p.x p.z hxz (by omega)
      unfold clip
      omega
  · have h' : sqp (side n p-d) = 0 := by
      unfold sqp; rw [Int.max_eq_right (by omega)]; decide
    have hs := square_nonneg (side n p)
    omega

private theorem scale_base (n d : Int) (L : List P) (hd : 0 ≤ d) (hn : n ≤ 8*d)
    (hg : good n L) (h0 : total L (vis n) ≤ n*n) :
    3 * (n*n) ≤ 8 * remaining n d L := by
  have hb := total_le (L := L)
    (f := fun p => 8 * (sqp (side n p - d) - clip n p))
    (g := fun p => 5 * vis n p)
    (fun p hp => scale_each n d hd hn p (hg.1 p hp))
  rw [total_mul, total_mul] at hb
  unfold remaining
  omega

private def credit (n d : Int) (L : List P) : Int :=
  2 * remaining n d L - 4*(n*d) - d*d

private theorem scale_step (n d : Int) (L : List P)
    (hl : total L (liftScore n d) ≤ (n+2*d)*(n+2*d)) :
    3 * credit n (2*d) L ≤ 4 * credit n d L := by
  unfold credit remaining
  unfold liftScore at hl
  simp only [total_sub, total_mul] at hl ⊢
  grind

private theorem scale_iter (n : Int) (L : List P)
    (lift : ∀ d : Int, 0 ≤ d → total L (liftScore n d) ≤ (n+2*d)*(n+2*d))
    (k : Nat) :
    3^k * credit n (2^k) L ≤ (2^k * 2^k) * credit n 1 L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := scale_step n (2^k) L (lift _ (Int.pow_nonneg (by decide)))
    have eqn : (2:Int)^k.succ = 2 * 2^k := by rw [Int.pow_succ, Int.mul_comm]
    rw [eqn, Int.pow_succ]
    calc
      _ = 3^k * (3 * credit n (2*2^k) L) := by rw [Int.mul_assoc]
      _ ≤ 3^k * (4 * credit n (2^k) L) :=
        Int.mul_le_mul_of_nonneg_left step (Int.pow_nonneg (by decide))
      _ = 4 * (3^k * credit n (2^k) L) := by grind
      _ ≤ 4 * ((2^k * 2^k) * credit n 1 L) :=
        Int.mul_le_mul_of_nonneg_left ih (by decide)
      _ = _ := by grind

private theorem scale_start (n d : Int) (L : List P) (hd : 0 ≤ d) (hn : n = 8*d)
    (hg : good n L) (h0 : total L (vis n) ≤ n*n) :
    15 * (d*d) ≤ credit n d L := by
  have hb := scale_base n d L hd (Int.le_of_eq hn) hg h0
  unfold credit
  subst n
  grind

theorem scale_lower (k : Nat) (L : List P) (n : Int) (hn : n = 2^k)
    (hg : good n L) (h0 : total L (vis n) ≤ n*n)
    (lift : ∀ d : Int, 0 ≤ d → total L (liftScore n d) ≤ (n+2*d)*(n+2*d))
    (hk : 3 ≤ k) :
    5*3^k + 36*n + 9 ≤ 18 * remaining n 1 L := by
  let m := k - 3
  have hkm : k = m+3 := by unfold m; omega
  have hn' : n = 8 * 2^m := by rw [hn, hkm, Int.pow_add, Int.mul_comm]; rfl
  have hd : (0:Int) < 2^m := Int.pow_pos (by decide)
  have hb := scale_start n (2^m) L (by omega) hn' hg h0
  have hi := scale_iter n L lift m
  have hc : (2^m * 2^m) * (15 * 3^m : Int) ≤ (2^m * 2^m) * credit n 1 L := by
    calc
      _ = 3^m * (15 * (2^m * 2^m) : Int) := by grind
      _ ≤ 3^m * credit n (2^m) L :=
        Int.mul_le_mul_of_nonneg_left hb (Int.pow_nonneg (by decide))
      _ ≤ _ := hi
  have hc' := Int.le_of_mul_le_mul_left hc (Int.mul_pos hd hd)
  unfold credit at hc'
  rw [hkm, Int.pow_add, show (3:Int)^3 = 27 by decide]
  omega

end Ruliology.CellularAutomata.Rule30ConePacking

namespace Ruliology.CellularAutomata.Rule30ConePacking

/-!
The parity sublattice uses coordinates (x,y,z) with t=x+y and i=x−y.
Each cap is counted by reflecting in its upper bounds, then subtracting
the two missing triangles. Its excess along z=0 is charged only once.
-/

private theorem upper_nodup_map {α β : Type} (f : α → β) {L : List α}
    (nd : L.Nodup) (inj : ∀ a b, f a = f b → a = b) : (L.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ nd
  exact fun {x y} h e => h (inj x y e)

private theorem upper_flat {α β : Type} (L : List α) (f : α → List β) :
    ((L.flatMap f).length : Int) = total L (fun h => ((f h).length : Int)) := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    rw [List.flatMap_cons, List.length_append, Int.natCast_add, ih]
    simp only [total, List.map_cons, List.sum_cons]

/-- The integer points in [n−h.y, h.x) register excess along z=0. -/
private def upper_edge (n : Int) (h : P) :=
  (List.range (side n h - h.z).toNat).map fun k : Nat => (n - h.y + k).toNat

private theorem upper_edge_mem {n : Int} {h : P} (ho : ok n h) {k : Nat}
    (hk : k ∈ upper_edge n h) : n - h.y ≤ k ∧ (k:Int) < h.x := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  have := List.mem_range.mp hj
  simp only [ok, side, P.tot] at *
  omega

private theorem upper_edges_nodup {n : Int} {L : List P} (hg : good n L) :
    (L.flatMap (upper_edge n)).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons h L ih =>
    have ho := hg.1 h (by simp)
    have he : ∀ k ∈ L, ok n k := fun k hk => hg.1 k (by simp [hk])
    obtain ⟨ap,ag⟩ := List.pairwise_cons.mp hg.2
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨?_, ih ⟨he,ag⟩, ?_⟩
    · apply upper_nodup_map _ List.nodup_range
      intro i j e
      unfold ok at ho
      omega
    · intro i hi j hj e
      obtain ⟨k,hk,hj'⟩ := List.mem_flatMap.mp hj
      have h1 := upper_edge_mem ho hi
      have h2 := upper_edge_mem (he k hk) hj'
      have h3 := ap k hk
      have h4 := he k hk
      unfold ok at ho h4
      unfold apart at h3
      omega

private theorem upper_edges (n : Nat) (L : List P) (hg : good n L) :
    total L (fun h => max (side n h - h.z) 0) ≤ n := by
  have hsub : L.flatMap (upper_edge n) ⊆ List.range n := by
    intro k hk
    obtain ⟨h,hh,hk'⟩ := List.mem_flatMap.mp hk
    have ho := hg.1 h hh
    have := upper_edge_mem ho hk'
    unfold ok at ho
    exact List.mem_range.mpr (by omega)
  have hb := (upper_edges_nodup hg).length_le_of_subset hsub
  rw [List.length_range] at hb
  have he : ((L.flatMap (upper_edge n)).length : Int) =
      total L (fun h => max (side n h - h.z) 0) := by
    rw [upper_flat]
    apply congrArg (total L)
    funext h
    simp only [upper_edge, List.length_map, List.length_range]
    omega
  omega

/-- Some off-parity black sites may share an image. Only coverage is needed. -/
private def upper_black (n : Nat) (a : Nat → Int → Bool) : List P :=
  (List.range (n+1)).flatMap fun t : Nat =>
    ((List.range (2*t+1)).filter (fun i : Nat => a t ((i:Int) - t))).map fun i : Nat =>
      ⟨(i:Int)/2, (t:Int) - (i:Int)/2, (n:Int)-t⟩

private theorem upper_black_length (n : Nat) (a : Nat → Int → Bool) :
    ((upper_black n a).length : Int) = blacks n a := by
  unfold upper_black blacks
  rw [upper_flat]
  simp only [List.length_map]

private theorem upper_black_mem {n : Nat} {a : Nat → Int → Bool} {p : P}
    (hp : cone n p) (hc : a (p.x+p.y).toNat (p.x-p.y) = true) :
    p ∈ upper_black n a := by
  unfold cone P.tot at hp
  apply List.mem_flatMap.mpr
  refine ⟨(p.x+p.y).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨(2*p.x).toNat, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · change a _ _ = true
    rw [show ((2*p.x).toNat : Int) - (p.x+p.y).toNat = p.x-p.y by omega]
    exact hc
  · cases p
    simp only [P.mk.injEq] at *
    omega


private def upper_piece (n : Int) (h : P) : List P :=
  (tri n).filter fun p => decide (p.x ≤ h.x ∧ p.y ≤ h.y ∧ p.z ≤ h.z)

private theorem upper_piece_mem {n : Int} {h p : P} :
    p ∈ upper_piece n h ↔ cone n p ∧ inside h p := by
  simp only [upper_piece, List.mem_filter, mem_tri, decide_eq_true_eq, inside]

private def upper_reverse (h p : P) : P := ⟨h.x-p.x,h.y-p.y,h.z-p.z⟩
private def upper_addX (h p : P) : P := ⟨p.x+h.x+1,p.y,p.z⟩
private def upper_addZ (h p : P) : P := ⟨p.x,p.y,p.z+h.z+1⟩

private theorem upper_rev_mem {n : Int} {h p : P}
    (hp : p ∈ (upper_piece n h).map (upper_reverse h)) :
    cone (side n h) p ∧ p.x ≤ h.x ∧ p.z ≤ h.z := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have := upper_piece_mem.mp hu
  simp only [cone, inside, side, P.tot, upper_reverse] at *
  omega

private theorem upper_addX_mem {n : Int} {h p : P}
    (hp : p ∈ (tri (side n h - h.x - 1)).map (upper_addX h))
    (ho : ok n h) : cone (side n h) p ∧ h.x < p.x ∧ p.z ≤ h.z := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have := mem_tri.mp hu
  simp only [ok, cone, side, P.tot, upper_addX] at *
  omega

private theorem upper_addZ_mem {n : Int} {h p : P}
    (hp : p ∈ (tri (side n h - h.z - 1)).map (upper_addZ h))
    (ho : ok n h) : cone (side n h) p ∧ h.z < p.z := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have := mem_tri.mp hu
  simp only [ok, cone, side, P.tot, upper_addZ] at *
  omega

private theorem upper_piece_pack {n : Int} {h : P} (ho : ok n h) :
    (upper_piece n h).length + (tri (side n h - h.x - 1)).length +
    (tri (side n h - h.z - 1)).length ≤ (tri (side n h)).length := by
  let A := (upper_piece n h).map (upper_reverse h)
  let B := (tri (side n h - h.x - 1)).map (upper_addX h)
  let C := (tri (side n h - h.z - 1)).map (upper_addZ h)
  have nda : A.Nodup := by
    apply upper_nodup_map
    · exact List.Pairwise.filter _ (nodup_tri _)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
    simp only [upper_reverse, P.mk.injEq] at *
    omega
  have ndb : B.Nodup := by
    apply upper_nodup_map _ (nodup_tri _)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
    simp only [upper_addX, P.mk.injEq] at *
    omega
  have ndc : C.Nodup := by
    apply upper_nodup_map _ (nodup_tri _)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
    simp only [upper_addZ, P.mk.injEq] at *
    omega
  have nd : (A ++ B ++ C).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨nda, ndb, ?_⟩, ndc, ?_⟩
    · rintro p hp q hq rfl
      have ha := (upper_rev_mem hp).2.1
      have hb := (upper_addX_mem hq ho).2.1
      omega
    · rintro p hp q hq rfl
      have hc := (upper_addZ_mem hq ho).2
      rcases List.mem_append.mp hp with ha | hb
      · have := (upper_rev_mem ha).2.2
        omega
      · have := (upper_addX_mem hb ho).2.2
        omega
  have sub : A ++ B ++ C ⊆ tri (side n h) := by
    intro p hp
    apply mem_tri.mpr
    rcases List.mem_append.mp hp with hp | hc
    · rcases List.mem_append.mp hp with ha | hb
      · exact (upper_rev_mem ha).1
      · exact (upper_addX_mem hb ho).1
    · exact (upper_addZ_mem hc ho).1
  have bound := nd.length_le_of_subset sub
  simpa only [List.length_append, A, B, C, List.length_map] using bound


private theorem upper_cut_length (d : Int) :
    2 * ((tri (d - 1)).length : Int) = sqp d + max d 0 := by
  rw [length_tri, show d - 1 + 1 = d by omega]
  unfold sqp
  by_cases hd : d ≤ 0
  · simp [Int.max_eq_right hd]
  rw [Int.max_eq_left (show 0 ≤ d by omega), Int.max_eq_left (show 0 ≤ d-1+2 by omega)]
  grind

private theorem upper_tri_length {d : Int} (hd : 0 ≤ d) :
    2 * ((tri d).length : Int) = d*d + 3*d + 2 := by
  rw [length_tri, Int.max_eq_left (show 0 ≤ d+1 by omega),
    Int.max_eq_left (show 0 ≤ d+2 by omega)]
  grind

private theorem upper_side_length {s : Int} (hs : 0 ≤ s) :
    s*s + 3*s + 2 ≤ sqp (s-1) + 5*(s+1) := by
  unfold sqp
  by_cases h : s = 0
  · subst s
    decide
  rw [Int.max_eq_left (show 0 ≤ s-1 by omega)]
  grind

private theorem upper_piece_length {n : Int} {h : P} (ho : ok n h) :
    2 * ((upper_piece n h).length : Int) ≤
      (sqp (side n h - 1) - clip n h) +
      5 * (min (side n h) h.z + 1) + 4 * max (side n h - h.z) 0 := by
  have b := upper_piece_pack ho
  have hs : 0 ≤ side n h := ho.2.2.2.2.2.2.2
  have h1 := upper_cut_length (side n h - h.x)
  have h2 := upper_cut_length (side n h - h.z)
  have h3 := upper_tri_length hs
  have h4 := upper_side_length hs
  unfold clip
  omega

private theorem upper_pieces_length (n : Int) (L : List P) (hg : good n L) :
    2 * ((L.flatMap (upper_piece n)).length : Int) ≤
      total L (fun h => sqp (side n h - 1) - clip n h) +
      5 * total L (fun h => min (side n h) h.z + 1) +
      4 * total L (fun h => max (side n h - h.z) 0) := by
  rw [upper_flat, ← total_mul, ← total_mul, ← total_mul, ← total_add, ← total_add]
  exact total_le fun h hh => upper_piece_length (hg.1 h hh)

theorem upper_sharp {a : Nat → Int → Bool} (n : Nat) (L : List P) (hg : good n L)
    (cov : ∀ p : P, cone n p → a (p.x+p.y).toNat (p.x-p.y) = false →
      ∃ h ∈ L, inside h p)
    (bill : total L (fun h => min (side n h) h.z + 1) ≤ blacks n a) :
    remaining n 1 L ≤ 7 * blacks n a + n - 2 := by
  have sub : tri n ⊆ upper_black n a ++ L.flatMap (upper_piece n) := by
    intro p hp
    have cp := mem_tri.mp hp
    apply List.mem_append.mpr
    cases hc : a (p.x+p.y).toNat (p.x-p.y) with
    | true => exact Or.inl (upper_black_mem cp hc)
    | false =>
      obtain ⟨h,hh,ph⟩ := cov p cp hc
      exact Or.inr (List.mem_flatMap.mpr ⟨h,hh,upper_piece_mem.mpr ⟨cp,ph⟩⟩)
  have bound := (nodup_tri _).length_le_of_subset sub
  rw [List.length_append] at bound
  have h1 := upper_tri_length (show 0 ≤ (n:Int) by omega)
  have h2 := upper_black_length n a
  have h3 := upper_pieces_length n L hg
  have h4 := upper_edges n L hg
  unfold remaining
  omega

end Ruliology.CellularAutomata.Rule30ConePacking

/-! ## Cone, moving squares and returning trial windows -/

namespace Ruliology.CellularAutomata.Rule30ConePacking
open Ruliology.CellularAutomata.Rule30Jen

/-- For 2^k + 1 dates, in a forward cone with its tip initially
the rightmost black. Only the response at a white middle cell with at
most one black parent is prescribed. -/
theorem cone_packing_lower {a : Nat → Int → Bool} (ca : Cells a) (k : Nat) (hk : 3 ≤ k) :
    5 * (3:Int)^k + 18 * 2^k + 45 ≤ 126 * blacks (2^k) a := by
  obtain ⟨L,hg,hc,hb⟩ := cells_pack ca (2^k)
  have nn : 0 ≤ ((2^k : Nat):Int) := Int.natCast_nonneg _
  have low := scale_lower k L _ (by simp) hg (slice_zero nn hg) (slice_bound nn hg) hk
  have high := upper_sharp (2^k) L hg hc hb
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at low high
  omega

def rebase (a : Nat → Int → Bool) (s : Nat) : Nat → Int → Bool :=
  fun t i => a (s+t) (s+i)

theorem later {a : Nat → Int → Bool} (ca : Cells a) (s : Nat) : Cells (rebase a s) := by
  have h := WhiteGaps.tip ca s
  refine ⟨by simpa [rebase] using h.1,?_,?_⟩
  · intro i hi
    simp only [rebase,Nat.add_zero]
    exact h.2 _ (by omega)
  intro t i e
  unfold rebase at *
  have hd := ca.2.2 (s+t) (s+i) e
  rw [show (s:Int)+i-1 = s+(i-1) by omega, show (s:Int)+i+1 = s+(i+1) by omega] at hd
  exact hd

def rowMass (a : Nat → Nat → Bool) (m t : Nat) : Int :=
  ((List.range m).filter (a t)).length

def window (a : Nat → Nat → Bool) (m s n : Nat) : Int :=
  total (List.range n) (fun t => rowMass a m (s+t))

def moving (a : Nat → Int → Bool) (t j : Nat) := a t ((t:Int)-j)

def squareMass (a : Nat → Nat → Bool) (m : Nat) := window a m 0 m

theorem window_succ (a : Nat → Nat → Bool) (m s n : Nat) :
    window a m s (n+1) = window a m s n + rowMass a m (s+n) := by
  simp [window,total,List.range_succ]

theorem split (a : Nat → Nat → Bool) (m s n q : Nat) :
    window a m s (n+q) = window a m s n + window a m (s+n) q := by
  induction q with
  | zero => simp [window,total]
  | succ q ih =>
    rw [← Nat.add_assoc, window_succ, ih, window_succ, Nat.add_assoc s]
    omega

theorem window_nonneg (a : Nat → Nat → Bool) (m s n : Nat) :
    0 ≤ window a m s n := by
  induction n with
  | zero => simp [window,total]
  | succ n ih =>
    rw [window_succ]
    unfold rowMass
    omega

private def coneRow (a : Nat → Int → Bool) (t : Nat) : Int :=
  ((List.range (2*t+1)).filter (fun i : Nat => a t ((i:Int)-t))).length

private theorem row_ub (a : Nat → Int → Bool) (t : Nat) :
    coneRow a t ≤ 2*(t:Int)+1 := by
  unfold coneRow
  have e := List.length_filter_le (fun i : Nat => a t ((i:Int)-t)) (List.range (2*t+1))
  rw [List.length_range] at e
  omega

private theorem compare_row (a : Nat → Int → Bool) (s t : Nat) :
    coneRow (rebase a s) t ≤ rowMass (moving a) (2*t+1) (s+t) := by
  let R := (List.range (2*t+1)).filter (fun i : Nat => rebase a s t ((i:Int)-t))
  let f (i : Nat) := 2*t-i
  have nd : (R.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show R.Nodup from List.nodup_range.filter _)
    intro i j hi hj ne e
    have a1 := List.mem_range.mp (List.mem_filter.mp hi).1
    have a2 := List.mem_range.mp (List.mem_filter.mp hj).1
    unfold f at e
    omega
  have sub : R.map f ⊆ (List.range (2*t+1)).filter (moving a (s+t)) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,w⟩ := List.mem_filter.mp hj
    have x := List.mem_range.mp l
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by unfold f;omega),?_⟩
    change a (s+t) ((s:Int)+((j:Int)-t)) = true at w
    unfold moving
    rw [show ((s+t:Nat):Int)-f j = (s:Int)+((j:Int)-t) by unfold f;omega]
    exact w
  have le := nd.length_le_of_subset sub
  rw [List.length_map] at le
  exact Int.ofNat_le.mpr le

private theorem row_inc (a : Nat → Nat → Bool) (t m n : Nat) (hm : m ≤ n) :
    rowMass a m t ≤ rowMass a n t := by
  apply Int.ofNat_le.mpr
  apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
  intro i hi
  rw [List.mem_filter, List.mem_range] at hi ⊢
  exact ⟨by omega,hi.2⟩

private theorem row_last (a : Nat → Nat → Bool) (t m : Nat) :
    rowMass a (m+1) t ≤ rowMass a m t + 1 := by
  unfold rowMass
  rw [List.range_succ,List.filter_append,List.length_append]
  have h := List.length_filter_le (a t) [m]
  simp only [List.length_cons,List.length_nil] at h
  omega

private theorem strip_part (a : Nat → Int → Bool) (s n : Nat) (hn : 2 ≤ n) :
    blacks n (rebase a s) ≤ window (moving a) (2*n) (s+2) (n-1) + 5 := by
  let f := coneRow (rebase a s)
  have be : blacks n (rebase a s) = total (List.range (n+1)) f := rfl
  rw [be, List.range_succ]
  have range : List.range n = [0,1] ++ (List.range (n-2)).map (fun i => 2+i) := by
    have he := List.range_add (n:=2) (m:=n-2)
    rw [show 2+(n-2) = n by omega] at he
    exact he
  have app (l m : List Nat) :
      total (l ++ m) f = total l f + total m f := by simp [total]
  rw [app,range,app]
  simp only [total_cons,total_nil]
  have mid : total ((List.range (n-2)).map (fun i => 2+i)) f ≤
      window (moving a) (2*n) (s+2) (n-2) := by
    have mt : total ((List.range (n-2)).map (fun i => 2+i)) f =
        total (List.range (n-2)) (fun i => f (2+i)) := by simp [total, Function.comp_def]
    rw [mt]
    apply total_le
    intro i hi
    have v := List.mem_range.mp hi
    rw [Nat.add_assoc s]
    exact Int.le_trans (compare_row a s (2+i))
      (row_inc _ _ _ _ (by omega))
  have z : f 0 ≤ 1 := by simpa using row_ub (rebase a s) 0
  have o : f 1 ≤ 3 := by exact row_ub (rebase a s) 1
  have l : f n ≤ rowMass (moving a) (2*n) (s+n) + 1 :=
    Int.le_trans (compare_row a s n) (row_last _ _ _)
  rw [show n-1=(n-2)+1 by omega, window_succ, show s+2+(n-2)=s+n by omega]
  omega

theorem first_row_tip {a : Nat → Int → Bool} (ca : Cells a) (m s n : Nat)
    (hm : 0 < m) : (n:Int) ≤ window (moving a) m s n := by
  induction n with
  | zero => simp [window,total]
  | succ n ih =>
    rw [window_succ]
    have e : 0 ∈ (List.range m).filter (moving a (s+n)) := by
      simpa [hm,moving] using (WhiteGaps.tip ca (s+n)).1
    have pos := List.length_pos_of_mem e
    unfold rowMass
    omega

private theorem two_parts (a : Nat → Nat → Bool) (s n : Nat) (hn : 2 ≤ n) :
    window a (2*n) (s+2) (n-1) + window a (2*n) (s+n+1) (n-1) ≤
    window a (2*n) s (2*n) := by
  have he := split a (2*n) s 2 ((n-1)+(n-1))
  have ht := split a (2*n) (s+2) (n-1) (n-1)
  rw [show 2+((n-1)+(n-1))=2*n by omega] at he
  rw [show s+2+(n-1)=s+n+1 by omega] at ht
  have hh := window_nonneg a (2*n) s 2
  omega

/-- In the next 2^k rows, among the first 2^k moving right depths
including the tip. No restrictions on the western continuation. -/
theorem edge_count {a : Nat → Int → Bool} (ca : Cells a) (s k : Nat) :
    5*(3:Int)^k ≤ 189 * window (moving a) (2^k) s (2^k) := by
  by_cases hk : k < 7
  · have num : 5*(3:Int)^k ≤ 189 * (2:Int)^k :=
      (by decide : ∀ j : Fin 7, 5*(3:Int)^j.val ≤ 189*(2:Int)^j.val) ⟨k,hk⟩
    have low := first_row_tip ca (2^k) s (2^k) (Nat.two_pow_pos _)
    rw [Int.natCast_pow, Int.cast_ofNat_Int] at low
    omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let n := 2^l
  have big : 64 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ l by omega)
  have each (u : Nat) :
      5*(3:Int)^l ≤ 126 * window (moving a) (2*n) (u+2) (n-1) := by
    have lo := cone_packing_lower (later ca u) l (by omega)
    have up := strip_part a u n (by omega)
    have eq : (n:Int) = (2:Int)^l := by simp [n]
    rw [← eq] at lo
    change _ ≤ 126 * blacks n (rebase a u) at lo
    omega
  have h1 := each s
  have h2 := each (s+n-1)
  rw [show s+n-1+2=s+n+1 by omega] at h2
  have add := two_parts (moving a) s n (by omega)
  rw [show (2:Nat)^l.succ = 2*n by unfold n;rw [Nat.pow_succ,Nat.mul_comm],
    Int.pow_succ]
  omega

theorem singleton_cells : Cells cell := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp [cell,show i ≠ 0 by omega]
  · intro t i h
    simp only [cell, rule,h]
    cases cell t (i-1) <;> cases cell t (i+1) <;> simp

theorem singleton_cone (k : Nat) (hk : 3 ≤ k) :
    5 * (3:Int)^k + 18 * 2^k + 45 ≤ 126 * blacks (2^k) cell :=
  cone_packing_lower singleton_cells k hk

theorem singleton_right (s k : Nat) :
    5*(3:Int)^k ≤ 189 * window (moving cell) (2^k) s (2^k) :=
  edge_count singleton_cells s k

open Ruliology.CellularAutomata Rule30Realization Rule30RightPeriods Rule30Diagonals

/-- This local comparison requires one vacuum only. The two evolutions
can be arbitrary outside the indicated strips. -/
def patches (a : Nat → Int → Bool) : Prop := ∀ t i, a (t+1) i =
  rule (a t (i-1)) (a t i) (a t (i+1))

def diff (a b : Nat → Int → Bool) (A : Nat) (c : Int) (t j : Nat) : Bool :=
  xor (a (A+t) (c+t-j)) (b (A+t) (c+t-j))

theorem launch_count {a b : Nat → Int → Bool} (ha : patches a) (hb : patches b)
    (k A : Nat) (c : Int) (tip : b A c = true)
    (wipe : ∀ i : Int, c - ((2^k:Nat):Int) < i → i ≤ c+2*(((2^k:Nat):Int)-1) →
       a A i = false)
    (lead : ∀ i : Int, c < i → i ≤ c+2*(((2^k:Nat):Int)-1) → b A i = false) :
    5*(3:Int)^k ≤ 189 * squareMass (diff a b A c) (2^k) := by
  let m := (2:Nat)^k
  let x (i : Int) := if i ≤ 0 then b A (c+i) else false
  have valid : Cells (evol x) := by
    refine ⟨by simp [evol,x,tip],?_,?_⟩
    · intro i hi
      simp [evol,x,show ¬ i ≤ 0 by omega]
    intro t i hh
    simp only [evol,rule,hh]
    cases evol x t (i-1) <;> cases evol x t (i+1) <;> simp
  have cone_eq (t : Nat) : ∀ i : Int, (t:Int)-m < i →
      i+(t:Int) ≤ 2*((m:Int)-1) →
      a (A+t) (c+i) = false ∧ b (A+t) (c+i) = evol x t i := by
    induction t with
    | zero =>
      intro i lo hi
      rw [Nat.add_zero,evol]
      refine ⟨wipe _ (by change (0:Nat) - (m:Int) < i at lo; omega) (by omega),?_⟩
      by_cases neg : i ≤ 0
      · simp [x,neg]
      simp [x,neg,lead _ (by omega : c < c+i) (by omega)]
    | succ t ih =>
      intro i lo hi
      obtain ⟨a1,b1⟩ := ih (i-1) (by omega) (by omega)
      obtain ⟨a2,b2⟩ := ih i (by omega) (by omega)
      obtain ⟨a3,b3⟩ := ih (i+1) (by omega) (by omega)
      rw [← Nat.add_assoc,ha,hb,evol, show c+i-1=c+(i-1) by omega,
        show c+i+1=c+(i+1) by omega,a1,a2,a3,b1,b2,b3]
      exact ⟨rfl,rfl⟩
  have same (t j : Nat) (ht : t < m) (hj : j < m) :
      diff a b A c t j = moving (evol x) t j := by
    obtain ⟨z,y⟩ := cone_eq t ((t:Int)-j) (by omega) (by omega)
    unfold diff moving
    rw [show c+t-(j:Int)=c+((t:Int)-j) by omega,z,y]
    simp
  have lower := edge_count valid 0 k
  change _ ≤ 189 * window (diff a b A c) m 0 m
  suffices eq : window (moving (evol x)) m 0 m = window (diff a b A c) m 0 m by
    rw [← eq]
    exact lower
  apply total_congr
  intro t ht
  have lt := List.mem_range.mp ht
  rw [Nat.zero_add]
  unfold rowMass
  rw [List.filter_congr (p:=diff a b A c t) (q:=moving (evol x) t)
    (fun j hj => same t j lt (List.mem_range.mp hj))]

/-- At a first center difference, a discrepancy is carried exactly
one step east at every subsequent tick. -/
private theorem east_of_first {b : Nat → Int → Bool} (hb : patches b)
    (w : ∀ i, 0 < i → b 0 i = false)
    {q : Nat} (same : ∀ t, t < q → b t 0 = cell t 0)
    (bad : b q 0 ≠ cell q 0)
    (A : Nat) (hq : q ≤ A) :
    (∀ i : Int, (A:Int)-q < i → b A i = cell A i) ∧
    b A ((A:Int)-q) ≠ cell A ((A:Int)-q) := by
  have start : ∀ t, t ≤ q → ∀ i : Int, 0 < i → b t i = cell t i := by
    intro t
    induction t with
    | zero =>
      intro _ i hi
      simp [cell,w i hi,show i ≠ 0 by omega]
    | succ t ih =>
      intro ht i hi
      have h : b t (i-1) = cell t (i-1) := by
        by_cases one : i = 1
        · rw [show i-1=0 by omega, same _ (by omega)]
        exact ih (by omega) _ (by omega)
      rw [hb,cell,h,ih (by omega) i hi,ih (by omega) (i+1) (by omega)]
  induction A with
  | zero =>
    have e : q = 0 := by omega
    subst q
    simpa using And.intro (start 0 (by omega)) bad
  | succ A ih =>
    by_cases e : q = A+1
    · subst q
      simpa using And.intro (start (A+1) (by omega)) bad
    obtain ⟨h,d⟩ := ih (by omega)
    constructor
    · intro i hi
      rw [hb,cell,h _ (by omega),h _ (by omega),h _ (by omega)]
    · rw [hb,cell,h (((A+1:Nat):Int)-q) (by omega),h _ (show (A:Int)-q <
        ((A+1:Nat):Int)-q+1 by omega),show ((A+1:Nat):Int)-q-1=(A:Int)-q by omega]
      exact fun ce => d ((rule_left _ _ _).trans
        ((congrArg (fun l => xor l (cell A (((A+1:Nat):Int)-q) ||
          cell A (((A+1:Nat):Int)-q+1))) ce).trans (rule_left _ _ _).symm))

def whiteStart (c : Nat → Bool) : Nat → Int → Bool := rh (fun _ => false) c

/-- Any imposed first wrong bit at q. The subsequent driver is arbitrary.
At each sufficiently late reset through depth q+2^k−1, measure a square
of width and duration 2^k in the moving frame with its first site at A−q. -/
theorem reset_count (c : Nat → Bool) (q k A : Nat)
    (prior : ∀ t, t < q → c t = Rule30Prize.center t)
    (bad : c q ≠ Rule30Prize.center q)
    (fit : 2*2^k ≤ q+1) (late : q+2^k ≤ A)
    (phase : 2^leastExp (q+2^k-1) ∣ A) :
    5*(3:Int)^k ≤ 189 * squareMass (diff cell (whiteStart c) A ((A:Int)-q)) (2^k) := by
  let b := evol (conf (fun _ => false) c)
  have hb : patches b := fun _ _ => by unfold b; rw [evol]
  have zero : ∀ t, b t 0 = c t := (realize _ _).2
  have w : ∀ i, 0 < i → b 0 i = false := by
    intro i hi
    exact (realize _ _).1 i (by omega)
  have mp := Nat.two_pow_pos k
  have left : ∀ i : Int, (A:Int)-q-((2^k:Nat):Int) < i →
      i ≤ (A:Int)-q+2*(((2^k:Nat):Int)-1) → cell A i = false := by
    intro i lo hi
    let j := ((A:Int)-i).toNat
    have j1 : 1 ≤ j := by unfold j; omega
    have j2 : j ≤ q+2^k-1 := by unfold j; omega
    have r : R j A = false := by
      obtain ⟨u,hu⟩ := phase
      rw [hu,(per_mono_le j2 (leastExp_spec _).1).at_mul u,R_init j1]
    unfold R at r
    rw [show (A:Int)-j=i by unfold j;omega] at r
    exact r
  obtain ⟨eq,neq⟩ := east_of_first hb w (q:=q)
    (fun t ht => (zero t).trans (prior t ht)) (by rw [zero];exact bad) A (by omega)
  have tip : b A ((A:Int)-q) = true := by
    rw [left _ (by omega) (by omega)] at neq
    exact (by cases e : b A ((A:Int)-q) with | true => rfl | false => exact False.elim (neq e))
  have lead : ∀ i : Int, (A:Int)-q < i →
      i ≤ (A:Int)-q+2*(((2^k:Nat):Int)-1) → b A i = false := by
    intro i hi hu
    rw [eq i hi,left _ (by omega) hu]
  have hc : patches cell := fun _ _ => by rw [cell]
  have lower := launch_count hc hb k A _ tip left lead
  suffices e : squareMass (diff cell (whiteStart c) A ((A:Int)-q)) (2^k) =
      squareMass (diff cell b A ((A:Int)-q)) (2^k) by rw [e]; exact lower
  apply total_congr
  intro t ht
  unfold rowMass
  have sub : ((List.range (2^k)).filter (diff cell (whiteStart c) A ((A:Int)-q) (0+t))) =
      ((List.range (2^k)).filter (diff cell b A ((A:Int)-q) (0+t))) := by
    apply List.filter_congr
    intro j hj
    have u := List.mem_range.mp hj
    unfold diff b whiteStart
    rw [evol_conf,ite_eq_left (by omega)]
  rw [sub]

theorem late_reset_count (c : Nat → Bool) (q k : Nat)
    (prior : ∀ t, t < q → c t = Rule30Prize.center t)
    (bad : c q ≠ Rule30Prize.center q)
    (fit : 2*2^k ≤ q+1) :
    ∀ T, ∃ A, T ≤ A ∧ q+2^k ≤ A ∧
    5*(3:Int)^k ≤ 189 * squareMass (diff cell (whiteStart c) A ((A:Int)-q)) (2^k) := by
  intro T
  let p := 2^leastExp (q+2^k-1)
  let A := p*(T+q+2^k)
  have lo : T+q+2^k ≤ A := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  exact ⟨A,by omega,by omega,reset_count c q k A prior bad fit (by omega) ⟨_, rfl⟩⟩

end Ruliology.CellularAutomata.Rule30ConePacking
