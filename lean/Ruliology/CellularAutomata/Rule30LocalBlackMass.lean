module

public import Ruliology.CellularAutomata.Rule30ConePacking

/-!
# Black-cell mass around an arbitrary occupied site

A radius-one binary rule taking `000` to white and `100` and `001` to black
has at least `3^floor(log2 N) / 3^8` black cells in the radius-`N` square
around any occupied site of age at least `N`.

The buffered case uses `Rule30ConePacking` at a cropped, possibly reflected
tip. Otherwise, a `16 × 16` grid packs disjoint smaller occupied squares.
-/


namespace Ruliology.CellularAutomata.Rule30LocalBlackMass


public abbrev Diagram := Nat → Int → Bool
public abbrev Rule := Bool → Bool → Bool → Bool

@[expose] public def Evolves (f : Rule) (a : Diagram) : Prop :=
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
      · exact ⟨x-1, by omega, by omega, hl⟩
      by_cases hm : a (s+d) x = true
      · exact ⟨x, by omega, by omega, hm⟩
      by_cases hr : a (s+d) (x+1) = true
      · exact ⟨x+1, by omega, by omega, hr⟩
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

private def sums (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n+1 => sums n f + f n

private theorem sums_le (n : Nat) {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sums n f ≤ sums n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change sums n f + f n ≤ sums n g + g n
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem sums_congr (n : Nat) {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sums n f = sums n g :=
  Nat.le_antisymm (sums_le n fun i hi => (by rw [h i hi]; exact Nat.le_refl _))
    (sums_le n fun i hi => (by rw [h i hi]; exact Nat.le_refl _))

private theorem sums_split (n m : Nat) (f : Nat → Nat) :
    sums (n+m) f = sums n f + sums m (fun j => f (n+j)) := by
  induction m with
  | zero => simp [sums]
  | succ m ih =>
    rw [Nat.add_succ]
    change sums (n+m) f + f (n+m) = sums n f + (sums m (fun j => f (n+j)) + f (n+m))
    rw [ih, Nat.add_assoc]

private theorem sums_add (n : Nat) (f g : Nat → Nat) :
    sums n (fun i => f i + g i) = sums n f + sums n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sums, ih]; omega

private theorem sums_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sums n (fun i => sums m (f i)) = sums m (fun j => sums n (fun i => f i j)) := by
  induction n with
  | zero =>
    change 0 = sums m (fun _ => 0)
    induction m with
    | zero => rfl
    | succ m ih => simpa [sums] using ih
  | succ n ih =>
    simp only [sums, ih, sums_add]

private theorem sums_const (n m : Nat) : sums n (fun _ => m) = n*m := by
  induction n with
  | zero => simp [sums]
  | succ n ih => simp only [sums, ih, Nat.succ_mul]

private theorem sums_reverse (n : Nat) (f : Nat → Nat) :
    sums n (fun i => f (n-1-i)) = sums n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : n+1 = 1+n := by omega
    change sums (n+1) (fun i => f (n-i)) = sums (n+1) f
    have h := sums_split 1 n (fun i => f (n-i))
    rw [← hs] at h
    rw [h]
    change (0 + f (n-0)) + sums n (fun j => f (n-(1+j))) = _
    rw [Nat.sub_zero, Nat.zero_add, sums_congr n (g := fun j => f (n-1-j)) (by
      intro i hi; congr 1; omega), ih]
    change f n + sums n f = sums n f + f n
    omega

private def seg (f : Int → Nat) (lo : Int) (n : Nat) : Nat :=
  sums n fun i => f (lo+(i:Int))

private theorem seg_split (f : Int → Nat) (lo : Int) (n m : Nat) :
    seg f lo (n+m) = seg f lo n + seg f (lo+n) m := by
  unfold seg
  rw [sums_split]
  congr 1
  apply sums_congr
  intro i _
  congr 1
  omega

private theorem seg_subset (f : Int → Nat) {a b : Int} {n m : Nat}
    (hl : a ≤ b) (hr : b+m ≤ a+n) : seg f b m ≤ seg f a n := by
  let d := (b-a).toNat
  have hd : b = a+(d:Int) := by dsimp [d]; omega
  have hn : n = d+m+(n-d-m) := by omega
  have e₁ := seg_split f a (d+m) (n-d-m)
  have e₂ := seg_split f a d m
  rw [← hn] at e₁
  rw [← hd] at e₂
  omega

private theorem seg_disjoint (f : Int → Nat) (n m : Nat) (start : Nat → Int)
    {a : Int} {N : Nat}
    (left : ∀ i, i < n → a ≤ start i)
    (right : ∀ i, i < n → start i + m ≤ a+N)
    (step : ∀ i j, i < j → j < n → start i + m ≤ start j) :
    sums n (fun i => seg f (start i) m) ≤ seg f a N := by
  induction n generalizing N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let d := (start n-a).toNat
    have hd : start n = a+(d:Int) := by
      have := left n (by omega)
      dsimp [d]; omega
    have bound := right n (by omega)
    have ihBound := ih (N := d)
      (fun i hi => left i (by omega))
      (fun i hi => by rw [← hd]; exact step i n hi (by omega))
      (fun i j hij hj => step i j hij (by omega))
    have sub := seg_subset f (a := a) (b := a) (m := d+m) (n := N) (by omega) (by omega)
    rw [seg_split, ← hd] at sub
    change sums n (fun i => seg f (start i) m) + seg f (start n) m ≤ seg f a N
    omega

private def bit (b : Bool) : Nat := if b then 1 else 0
private def rowMass (a : Diagram) (t : Int) (x : Int) (n : Nat) : Nat :=
  seg (fun y => bit (a t.toNat y)) x n

/-- Black-cell count of the inclusive radius-`r` square, with its lower date
truncated at zero. -/
@[expose] public def blackbox (a : Diagram) (t : Nat) (x : Int) (r : Nat) : Nat :=
  ((List.range (t+r-(t-r)+1)).map fun u =>
    ((List.range (2*r+1)).filter
      (fun v : Nat => a (t-r+u) (x-r+(v:Int)))).length).sum

private theorem length_filter_sum (n : Nat) (f : Nat → Bool) :
    ((List.range n).filter f).length = sums n (fun i => bit (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    cases h : f n <;> simp [sums, bit, h]

private theorem range_nat_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = sums n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [sums]

private theorem box_eq (a : Diagram) (t r : Nat) (x : Int) (ht : r ≤ t) :
    blackbox a t x r =
      seg (fun u => rowMass a u (x-r) (2*r+1)) ((t:Int)-r) (2*r+1) := by
  unfold blackbox
  have h₂ : t+r-(t-r)+1 = 2*r+1 := by omega
  rw [range_nat_sum, h₂]
  unfold seg
  apply sums_congr
  intro i _
  rw [length_filter_sum]
  unfold rowMass seg
  have he : ((t:Int)-r+(i:Int)).toNat = t-r+i := by omega
  dsimp only
  rw [he]

private theorem seg_le (lo : Int) (n : Nat) {f g : Int → Nat}
    (h : ∀ i : Int, lo ≤ i → i < lo+n → f i ≤ g i) : seg f lo n ≤ seg g lo n := by
  apply sums_le
  intro i hi
  exact h _ (by omega) (by omega)

private theorem box_mono {a : Diagram} {t r R : Nat} {x : Int}
    (hr : r ≤ R) (ht : R ≤ t) : blackbox a t x r ≤ blackbox a t x R := by
  rw [box_eq _ _ _ _ (by omega), box_eq _ _ _ _ ht]
  apply Nat.le_trans (seg_le _ _ fun u _ _ => ?_)
    (seg_subset _ (by omega) (by omega))
  exact seg_subset _ (by omega) (by omega)

private theorem box_positive {a : Diagram} {t r : Nat} {x : Int} (ht : r ≤ t)
    (hx : a t x = true) : 1 ≤ blackbox a t x r := by
  rw [box_eq _ _ _ _ ht]
  have h₁ := seg_subset (fun y => bit (a (Int.toNat (t:Int)) y))
    (a := x-(r:Int)) (b := x) (m := 1) (n := 2*r+1) (by omega) (by omega)
  have h₂ := seg_subset (fun u => rowMass a u (x-r) (2*r+1))
    (a := (t:Int)-r) (b := t) (m := 1) (n := 2*r+1) (by omega) (by omega)
  have h₃ : 1 ≤ rowMass a t (x-r) (2*r+1) := by
    simpa [rowMass, seg, sums, bit, hx] using h₁
  exact Nat.le_trans h₃ (by simpa [seg, sums] using h₂)

private theorem right_tip {row : Int → Bool} (w n : Int)
    (hw : ∀ y, w ≤ y → y < w+n → row y = false) (d : Nat) :
    ∀ b : Int, b < w → w-b = (d:Int) → row b = true →
      ∃ z, b ≤ z ∧ z < w ∧ row z = true ∧
        ∀ j : Int, 0 < j → j ≤ n → row (z+j) = false := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b hbw hbd hb
    by_cases h : ∃ j : Int, 0 < j ∧ j ≤ n ∧ row (b+j) = true
    · obtain ⟨j,hj,hjn,hv⟩ := h
      have hlt : b+j < w := by
        by_cases hww : w ≤ b+j
        · have := hw (b+j) hww (by omega)
          simp_all
        · omega
      let d' := (w-(b+j)).toNat
      have hEq : w-(b+j) = (d':Int) := by dsimp [d']; omega
      obtain ⟨z,hz,hzw,hzB,hzW⟩ := ih d' (by omega) (b+j) hlt hEq hv
      exact ⟨z,by omega,hzw,hzB,hzW⟩
    · refine ⟨b,by omega,hbw,hb,?_⟩
      intro j hj hjn
      cases e : row (b+j) with
      | false => rfl
      | true => exact False.elim (h ⟨j,hj,hjn,e⟩)

private theorem white_tip {row : Int → Bool} {lo hi b w n : Int}
    (hlo : lo ≤ b) (hhi : b ≤ hi) (hb : row b = true)
    (hwlo : lo ≤ w) (hwhi : w+n-1 ≤ hi) (hn : 0 < n)
    (hw : ∀ y, w ≤ y → y < w+n → row y = false) :
    (∃ z, lo ≤ z ∧ z ≤ hi ∧ row z = true ∧
      (∀ j, 0 < j → j ≤ n → row (z+j) = false)) ∨
    (∃ z, lo ≤ z ∧ z ≤ hi ∧ row z = true ∧
      (∀ j, 0 < j → j ≤ n → row (z-j) = false)) := by
  by_cases h : b < w
  · obtain ⟨z,hbz,hz,hzb,hzw⟩ := right_tip w n hw (w-b).toNat b h (by omega) hb
    exact Or.inl ⟨z,by omega,by omega,hzb,hzw⟩
  · have hR : w+n ≤ b := by
      by_cases hR : b < w+n
      · have := hw b (by omega) hR
        simp_all
      · omega
    let w' := -w-n+1
    have hw' : ∀ y, w' ≤ y → y < w'+n → row (-y) = false := by
      intro y hy₁ hy₂
      apply hw
      all_goals dsimp [w'] at *; omega
    obtain ⟨z,hbz,hz,hzb,hzw⟩ :=
      right_tip (row := fun x => row (-x)) w' n hw' (w'-(-b)).toNat (-b)
        (by dsimp [w']; omega) (by dsimp [w']; omega) (by simpa using hb)
    refine Or.inr ⟨-z,by dsimp [w'] at hz; omega,by omega,hzb,?_⟩
    intro j hj hjn
    have q := hzw j hj hjn
    have e : -(z+j) = -z-j := by omega
    rwa [e] at q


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


private theorem total_range_sum (n : Nat) (f : Nat → Nat) :
    Rule30ConePacking.total (List.range n) (fun u => (f u : Int)) = (sums n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ]
    have h : Rule30ConePacking.total (List.range n ++ [n]) (fun u => (f u : Int)) =
        Rule30ConePacking.total (List.range n) (fun u => (f u : Int)) + f n := by
      simp [Rule30ConePacking.total]
    rw [h,ih]
    simp [sums]

private theorem cone_row {a : Diagram} {f : Rule} (ha : Evolves f a)
    (s : Nat) (z : Int) (rev : Bool) (r u : Nat) (hu : u ≤ r)
    (hw : ∀ j : Int, 0 < j → j ≤ 2*(r:Int) →
        a s (if rev then z-j else z+j) = false) :
    sums (2*u+1) (fun i => bit (cropped (oriented a s z rev) (orientedRule f rev)
      u ((i:Int)-u))) = rowMass a ((s:Int)+u) (z-u) (2*u+1) := by
  have eq (i : Nat) (hi : i < 2*u+1) :
      cropped (oriented a s z rev) (orientedRule f rev) u ((i:Int)-u) =
        a (s+u) (if rev then z-((i:Int)-u) else z+((i:Int)-u)) :=
    crop_agrees (oriented_evolves ha s z rev) r hw u _ hu (by omega)
  rw [sums_congr (2*u+1) (g := fun i =>
      bit (a (s+u) (if rev then z-((i:Int)-u) else z+((i:Int)-u)))) (by
        intro i hi; rw [eq i hi])]
  have time : ((s:Int)+u).toNat = s+u := by omega
  unfold rowMass seg
  rw [time]
  cases rev
  · apply sums_congr
    intro i hi
    simp only [Bool.false_eq_true, ite_false]
    congr 2 <;> omega
  · rw [← sums_reverse (2*u+1) (fun i => bit (a (s+u) (z-u+(i:Int))))]
    apply sums_congr
    intro i hi
    simp only [ite_true]
    congr 2 <;> omega

open Rule30ConePacking in
private theorem cone_in_box {a : Diagram} {f : Rule} (ha : Evolves f a)
    (s : Nat) (z : Int) (rev : Bool) (r t N : Nat) (x : Int)
    (hw : ∀ j : Int, 0 < j → j ≤ 2*(r:Int) →
      a s (if rev then z-j else z+j) = false)
    (ht : N ≤ t) (htl : (t:Int)-N ≤ s) (htr : s+r ≤ t+N)
    (hxl : x-N ≤ z-r) (hxr : z+r ≤ x+N) :
    blacks r (cropped (oriented a s z rev) (orientedRule f rev)) ≤
      (blackbox a t x N : Int) := by
  let c := cropped (oriented a s z rev) (orientedRule f rev)
  have h : blacks r c =
      (sums (r+1) (fun u => sums (2*u+1) (fun i => bit (c u ((i:Int)-u)))) : Int) := by
    unfold blacks
    have eq := total_congr (L := List.range (r+1))
      (f := fun u => (((List.range (2*u+1)).filter
        (fun i : Nat => c u ((i:Int)-u))).length : Int))
      (g := fun u => (sums (2*u+1) (fun i => bit (c u ((i:Int)-u))) : Int))
      (by intro u _; rw [length_filter_sum])
    exact Eq.trans eq (total_range_sum _ _)
  rw [h,box_eq _ _ _ _ ht]
  have sub : seg (fun u => rowMass a u (x-N) (2*N+1)) s (r+1) ≤
      seg (fun u => rowMass a u (x-N) (2*N+1)) ((t:Int)-N) (2*N+1) :=
    seg_subset _ htl (by omega)
  have le₁ : sums (r+1) (fun u => sums (2*u+1) (fun i => bit (c u ((i:Int)-u)))) ≤
      seg (fun u => rowMass a u (x-N) (2*N+1)) s (r+1) := by
    apply sums_le
    intro u hu
    rw [cone_row ha s z rev r u (by omega) hw]
    exact seg_subset _ (by omega) (by omega)
  have := Nat.le_trans le₁ sub
  omega


private def tim (t r i : Nat) : Nat := t - 15*(2*r+1) + (2*r+1)*i
private def col (x : Int) (r j : Nat) : Int := x - 31*(r:Int) + 4*(r:Int)*j

private theorem time_bounds (t r i : Nat) (hr : 16 ≤ r) (ht : 32*r ≤ t) (hi : i < 16) :
    t-15*(2*r+1) ≤ tim t r i ∧ tim t r i ≤ t ∧ r ≤ tim t r i := by
  have H := Nat.mul_le_mul_left (2*r+1) (show i ≤ 15 by omega)
  have h₁ : (2*r+1)*15 = 15*(2*r+1) := Nat.mul_comm ..
  rw [h₁] at H
  unfold tim
  omega

private theorem col_bounds (x : Int) (r j : Nat) (hj : j < 16) :
    x-31*(r:Int) ≤ col x r j ∧ col x r j+2*(r:Int)-1 ≤ x+31*(r:Int)-1 := by
  have H := Int.mul_le_mul_of_nonneg_left (show (j:Int) ≤ 15 by omega) (show 0 ≤ 4*(r:Int) by omega)
  have H' : 0 ≤ 4*(r:Int)*(j:Int) := Int.mul_nonneg (by omega) (by omega)
  have h₁ : 4*(r:Int)*15 = 60*(r:Int) := by rw [Int.mul_comm (4*(r:Int)) 15, ← Int.mul_assoc]; rfl
  rw [h₁] at H
  unfold col
  omega

private theorem col_step (x : Int) (r i j : Nat) (h : i < j) :
    col x r i + 4*(r:Int) ≤ col x r j := by
  have H := Int.mul_le_mul_of_nonneg_left (show (i:Int)+1 ≤ j by omega)
    (show 0 ≤ 4*(r:Int) by omega)
  rw [Int.mul_add, Int.mul_one] at H
  unfold col
  omega

private theorem time_step (t r i j : Nat) (hi : i < j) :
    ((tim t r i:Int)-r)+(2*r+1 : Nat) ≤ (tim t r j:Int)-r := by
  have H := Nat.mul_le_mul_left (2*r+1) (show i+1 ≤ j by omega)
  rw [Nat.mul_add, Nat.mul_one] at H
  unfold tim
  omega

private theorem dense_box {a : Diagram} {t r m : Nat} {x : Int}
    (hr : 16 ≤ r) (ht : 32*r ≤ t)
    (dense : ∀ i j, i < 16 → j < 16 → ∃ y : Int,
      col x r j ≤ y ∧ y ≤ col x r j + 2*(r:Int)-1 ∧ a (tim t r i) y = true)
    (ind : ∀ s y, r ≤ s → a s y = true → m ≤ 3^8*blackbox a s y r) :
    256*m ≤ 3^8*blackbox a t x (32*r) := by
  classical
  let y (i j : Nat) : Int := if h : i < 16 ∧ j < 16 then
    Classical.choose (dense i j h.1 h.2) else 0
  have Y (i j : Nat) (hi : i < 16) (hj : j < 16) :
      col x r j ≤ y i j ∧ y i j ≤ col x r j+2*(r:Int)-1 ∧ a (tim t r i) (y i j) = true := by
    have h : i < 16 ∧ j < 16 := ⟨hi,hj⟩
    simpa only [y, dite_eq_left h] using Classical.choose_spec (dense i j hi hj)
  let tlo (i : Nat) := (tim t r i : Int)-r
  let ulen := 2*r+1
  let fullRow (u : Int) := rowMass a u (x-(32*r : Nat)) (2*(32*r)+1)
  let S (i j : Nat) := blackbox a (tim t r i) (y i j) r
  have small (i j : Nat) (hi : i < 16) (hj : j < 16) : m ≤ 3^8*S i j :=
    ind _ _ (time_bounds t r i hr ht hi).2.2 (Y i j hi hj).2.2
  have strip (i : Nat) (hi : i < 16) :
      sums 16 (S i) ≤ seg fullRow (tlo i) ulen := by
    let f (j k : Nat) := rowMass a (tlo i+k) (y i j-r) ulen
    have hs : sums 16 (S i) = sums 16 (fun j => sums ulen (f j)) := by
      apply sums_congr
      intro j hj
      exact box_eq _ _ _ _ (time_bounds t r i hr ht hi).2.2
    rw [hs,sums_swap]
    apply sums_le
    intro k hk
    apply seg_disjoint
    · intro j hj
      have h₁ := (col_bounds x r j hj).1
      have h₂ := (Y i j hi hj).1
      dsimp [fullRow, f, rowMass, ulen]
      omega
    · intro j hj
      have h₁ := (col_bounds x r j hj).2
      have h₂ := (Y i j hi hj).2.1
      dsimp [fullRow, f, rowMass, ulen]
      omega
    · intro j j' hj hj'
      have h₁ := col_step x r j j' hj
      have h₂ := (Y i j hi (by omega)).2.1
      have h₃ := (Y i j' hi hj').1
      dsimp [f, ulen]
      omega
  have all : sums 16 (fun i => sums 16 (S i)) ≤ blackbox a t x (32*r) := by
    apply Nat.le_trans (sums_le 16 strip)
    rw [box_eq _ _ _ _ ht]
    apply seg_disjoint
    · intro i hi
      have h := (time_bounds t r i hr ht hi).1
      dsimp [tlo]
      omega
    · intro i hi
      have h := (time_bounds t r i hr ht hi).2.1
      dsimp [tlo,ulen]
      omega
    · intro i j hij _
      exact time_step t r i j hij
  have mulSum (n m : Nat) (f : Nat → Nat) :
      sums n (fun i => m * f i) = m * sums n f := by
    induction n with
    | zero => simp [sums]
    | succ n ih => simp [sums, ih, Nat.mul_add]
  calc
    256*m = sums 16 (fun _ => sums 16 (fun _ => m)) := by rw [sums_const,sums_const,←Nat.mul_assoc]
    _ ≤ sums 16 (fun i => sums 16 (fun j => 3^8*S i j)) :=
      sums_le 16 fun i hi => sums_le 16 fun j hj => small i j hi hj
    _ = 3^8*sums 16 (fun i => sums 16 (S i)) := by simp only [mulSum]
    _ ≤ _ := Nat.mul_le_mul_left _ all


open Rule30ConePacking in
private theorem buffered {a : Diagram} {f : Rule} (ha : Evolves f a)
    (h0 : f false false false = false) (hL : f true false false = true)
    (hR : f false false true = true) (k s t N : Nat) (x z : Int)
    (hk : 3 ≤ k) (hz : a s z = true) (rev : Bool)
    (hw : ∀ j : Int, 0 < j → j ≤ 2*((2^k : Nat):Int) →
      a s (if rev then z-j else z+j) = false)
    (ht : N ≤ t) (htl : (t:Int)-N ≤ s) (htr : s+2^k ≤ t+N)
    (hxl : x-N ≤ z-((2^k : Nat):Int)) (hxr : z+((2^k : Nat):Int) ≤ x+N) :
    5*3^k ≤ 126*blackbox a t x N := by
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
      simp [show ¬ i ≤ 0 by omega]
    · intro u i hm
      rw [ev,hm]
      constructor
      · intro hl hr
        simpa [hl,hr] using gh0
      · intro hne
        cases hl : c u (i-1) <;> cases hr : c u (i+1) <;> simp_all
  have hcone := cone_packing_lower cp k hk
  have hbox : blacks (2^k) c ≤ (blackbox a t x N : Int) :=
    cone_in_box ha s z rev (2^k) t N x hw ht htl htr hxl hxr
  have hp : ((3^k : Nat):Int) = (3:Int)^k := by simp
  have hn : 0 ≤ (2:Int)^k := Int.pow_nonneg (by omega)
  omega

private theorem small_pow (k : Nat) (h : k ≤ 8) : 3^k ≤ 3^8 := by
  have hd : k+(8-k)=8 := by omega
  have hn : 0 < 3^(8-k) := Nat.pow_pos (by decide)
  calc
    3^k = 3^k * 1 := by simp
    _ ≤ 3^k * 3^(8-k) := Nat.mul_le_mul_left _ hn
    _ = 3^8 := by rw [←Nat.pow_add,hd]

/-- At any occupied site of age at least `2^k`, the radius-`2^k` square
has at least `3^k / 3^8` black cells. -/
public theorem black_mass_dyadic {a : Diagram} {f : Rule} (ha : Evolves f a)
    (h0 : f false false false = false) (hL : f true false false = true)
    (hR : f false false true = true) (k t : Nat) (x : Int)
    (ht : 2^k ≤ t) (hx : a t x = true) :
    3^k ≤ 3^8*blackbox a t x (2^k) := by
  induction k using Nat.strongRecOn generalizing t x with
  | ind k ih =>
    by_cases hk : k ≤ 8
    · have h := box_positive ht hx
      have h' := Nat.mul_le_mul_left (3^8) h
      rw [Nat.mul_one] at h'
      exact Nat.le_trans (small_pow k hk) h'
    let r : Nat := 2^(k-5)
    have hr : 16 ≤ r := by
      have he : 4+(k-9) = k-5 := by omega
      have hp : 0 < 2^(k-9) := Nat.pow_pos (by decide)
      dsimp [r]
      rw [← he,Nat.pow_add]
      omega
    have hN : 2^k = 32*r := by
      calc
        2^k = 2^(5+(k-5)) := congrArg (fun j : Nat => 2^j) (by omega)
        _ = 32*r := Nat.pow_add ..
    have hP : 3^k = 243*3^(k-5) := by
      calc
        3^k = 3^(5+(k-5)) := congrArg (fun j : Nat => 3^j) (by omega)
        _ = 243*3^(k-5) := Nat.pow_add ..
    rw [hN] at ht ⊢
    by_cases hd : ∀ i j, i < 16 → j < 16 → ∃ y : Int,
        col x r j ≤ y ∧ y ≤ col x r j+2*(r:Int)-1 ∧ a (tim t r i) y = true
    · have H := dense_box hr ht hd (fun s y hs hy => ih (k-5) (by omega) s y hs hy)
      omega
    · have hwhite : ∃ i j, i < 16 ∧ j < 16 ∧
        ∀ y : Int, col x r j ≤ y → y < col x r j+2*(r:Int) → a (tim t r i) y = false := by
        classical
        apply Classical.byContradiction
        intro hn
        apply hd
        intro i j hi hj
        apply Classical.byContradiction
        intro hblk
        apply hn
        refine ⟨i,j,hi,hj,?_⟩
        intro y hl hu
        cases hy : a (tim t r i) y with
        | false => rfl
        | true => exact False.elim (hblk ⟨y,hl,by omega,hy⟩)
      obtain ⟨i,j,hi,hj,hw⟩ := hwhite
      let s := tim t r i
      have hs := time_bounds t r i hr ht hi
      have hxt : a (s+(t-s)) x = true := by
        have he : s+(t-s) = t := by
          have hs' : s ≤ t := hs.2.1
          omega
        rwa [he]
      obtain ⟨b,hb₁,hb₂,hb⟩ := past_black ha h0 s (t-s) x hxt
      have hst : t-15*(2*r+1) ≤ s ∧ s ≤ t := ⟨hs.1,hs.2.1⟩
      have HC := col_bounds x r j hj
      have H := white_tip (row := a s) (lo := x-31*(r:Int)) (hi := x+31*(r:Int))
        (by omega : x-31*(r:Int) ≤ b) (by omega : b ≤ x+31*(r:Int)) hb HC.1
        (by omega) (by omega) hw
      have hbuf : ∃ (z : Int) (rev : Bool), x-31*(r:Int) ≤ z ∧ z ≤ x+31*(r:Int) ∧ a s z = true ∧
          ∀ j : Int, 0 < j → j ≤ 2*(r:Int) → a s (if rev then z-j else z+j) = false := by
        rcases H with ⟨z,h₁,h₂,h₃,h₄⟩ | ⟨z,h₁,h₂,h₃,h₄⟩
        · exact ⟨z,false,h₁,h₂,h₃,h₄⟩
        · exact ⟨z,true,h₁,h₂,h₃,h₄⟩
      obtain ⟨z,rev,hz₁,hz₂,hz,hbw⟩ := hbuf
      have hh := buffered ha h0 hL hR (k-5) s t (32*r) x z (by omega) hz rev hbw ht
        (by omega) (by change s+r ≤ t+32*r; omega)
        (by change x-((32*r : Nat):Int) ≤ z-(r:Int); omega)
        (by change z+(r:Int) ≤ x+((32*r : Nat):Int); omega)
      omega

/-- The occupied-site mass bound at every positive radius not exceeding the site's age. -/
public theorem black_mass {a : Diagram} {f : Rule} (ha : Evolves f a)
    (h0 : f false false false = false) (hL : f true false false = true)
    (hR : f false false true = true) (N t : Nat) (x : Int)
    (hN : 0 < N) (ht : N ≤ t) (hx : a t x = true) :
    3^(Nat.log2 N) ≤ 3^8*blackbox a t x N := by
  have hr : 2^(Nat.log2 N) ≤ N := Nat.log2_self_le (by omega)
  exact Nat.le_trans (black_mass_dyadic ha h0 hL hR _ t x (Nat.le_trans hr ht) hx)
    (Nat.mul_le_mul_left _ (box_mono hr ht))

/-- Specialization to the single-seed Rule 30 diagram. -/
public theorem rule30_singleton_black_mass (N t : Nat) (x : Int)
    (hN : 0 < N) (ht : N ≤ t) (hx : Rule30Jen.cell t x = true) :
    3^(Nat.log2 N) ≤ 3^8*blackbox Rule30Jen.cell t x N :=
  black_mass (f := Rule30Jen.rule) (fun _ _ => rfl) rfl rfl rfl N t x hN ht hx


end Ruliology.CellularAutomata.Rule30LocalBlackMass
