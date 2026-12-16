module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Diagonals

/-!
# A power lower bound on the number of black cells near the right edge

Take any 2^k consecutive ages of the singleton and the first 2^k right
diagonals, including the tip. If M is their total number of black cells
then 7^k ≤ M * (8 * 3^k). This also holds for any square with the same
local recurrence, a black first depth and an alternating second depth.

The induction splits the leading depths into two half-size squares.
Long gaps before black cells start smaller copies in the remaining
depths. Two thresholds give enough total side length. At any one scale,
bounded overlap turns the induction bounds on these copies into the
missing contribution. The estimate gives no fixed-column frequency.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightEdgeGrowth

/-! Local edge squares in moving coordinates. Time and depth are zero based. -/
open Classical

abbrev Grid := Nat → Nat → Bool

structure Box (a : Grid) (n : Nat) : Prop where
  tip : ∀ t, t < n → a t 0 = true
  one : ∀ t, t+1 < n → 1 < n → a (t+1) 1 = !a t 1
  step : ∀ t j, t+1 < n → j+2 < n →
    a (t+1) (j+2) = xor (a t (j+2)) (a t (j+1) || a t j)

def sub (a : Grid) (t j : Nat) : Grid := fun u k => a (t+u) (j+k)

def sum (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

noncomputable def bit (P : Prop) : Nat := if P then 1 else 0

def mass (a : Grid) (n : Nat) : Nat :=
  sum n fun t => sum n fun j => (a t j).toNat

def Good (a : Grid) (m t j : Nat) : Prop :=
  a t j = true ∧ ∀ i, i < j → j+2 ≤ i+2*m → a t i = false

def High (a : Grid) (q J t : Nat) : Prop := ∃ j, q ≤ j ∧ j ≤ J ∧ a t j = true

noncomputable def starts (a : Grid) (R J m : Nat) : Nat :=
  sum (J+1) fun t => sum (J-R) fun i => bit (Good a m t (R+1+i))

def tailMass (a : Grid) (n R : Nat) : Nat :=
  sum n fun t => sum (n-R) fun j => (a t (R+j)).toNat

theorem sum_zero (f : Nat → Nat) : sum 0 f = 0 := rfl

theorem sum_succ (n : Nat) (f : Nat → Nat) : sum (n+1) f = sum n f + f n := by
  simp [sum, List.range_succ]

theorem sum_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sum_succ, sum_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sum_const (n c : Nat) : sum n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum_succ, ih, Nat.succ_mul]

theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, sum_succ, sum_succ, ih]; omega

theorem sum_mul (n : Nat) (f : Nat → Nat) (c : Nat) :
    sum n (fun i => f i*c) = sum n f*c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum_succ, sum_succ, ih, Nat.add_mul]

theorem sum_comm (n m : Nat) (f : Nat → Nat → Nat) :
    (sum n fun i => sum m (f i)) = (sum m fun j => sum n fun i => f i j) := by
  induction n with
  | zero => simp only [sum_zero, sum_const, Nat.mul_zero]
  | succ n ih => simp only [sum_succ, ih, sum_add]

theorem sum_split (n m : Nat) (f : Nat → Nat) :
    sum (n+m) f = sum n f + sum m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [sum_zero]
  | succ m ih => rw [← Nat.add_assoc, sum_succ, ih, sum_succ, Nat.add_assoc]

/-! White predecessors let a black cell act as the tip of a smaller square. -/

theorem child {a : Grid} {n m t j : Nat} (h : Box a n) (ht : t+m ≤ n)
    (hj : j+m ≤ n) (g : Good a m t j) : Box (sub a t j) m := by
  have gap : 0 < j → 2*m < j+2 := by
    intro pos
    apply Classical.byContradiction
    intro bad
    have w := g.2 0 pos (by omega)
    rw [h.tip _ (by omega)] at w
    contradiction
  have whites (u : Nat) (hu : u < m) (i : Nat) (hi : i < j)
      (lo : j+2+2*u ≤ i+2*m) : a (t+u) i = false := by
    induction u generalizing i with
    | zero => exact g.2 i hi (by omega)
    | succ u ih =>
      have := gap (by omega)
      obtain ⟨k, rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
      rw [← Nat.add_assoc, h.step _ _ (by omega) (by omega),
          ih (by omega) (k+2) (by omega) (by omega),
          ih (by omega) (k+1) (by omega) (by omega),
          ih (by omega) k (by omega) (by omega)]
      rfl
  have tip (u : Nat) (hu : u < m) : a (t+u) j = true := by
    induction u with
    | zero => exact g.1
    | succ u ih =>
      by_cases hj0 : j = 0
      · rw [hj0]
        exact h.tip _ (by omega)
      have := gap (by omega)
      obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
      rw [← Nat.add_assoc, h.step _ _ (by omega) (by omega), ih (by omega),
          whites u (by omega) (k+1) (by omega) (by omega),
          whites u (by omega) k (by omega) (by omega)]
      rfl
  refine ⟨tip, ?_, ?_⟩
  · intro u hu hm
    unfold sub
    rw [← Nat.add_assoc]
    cases j with
    | zero => exact h.one (t+u) (by omega) (by omega)
    | succ k =>
      rw [h.step _ k (by omega) (by omega), tip u (by omega)]
      cases a (t+u) (k+2) <;> rfl
  · intro u k hu hk
    unfold sub
    simp only [← Nat.add_assoc]
    exact h.step (t+u) (j+k) (by omega) (by omega)

theorem split_mass (a : Grid) (m : Nat) :
    mass a (2*m) = mass (sub a 0 0) m + mass (sub a m 0) m + tailMass a (2*m) m := by
  simp only [mass, tailMass, sub, Nat.two_mul, Nat.add_sub_cancel, Nat.zero_add]
  have row (t : Nat) := sum_split m m (fun j => (a t j).toNat)
  simp only [row, sum_add]
  rw [sum_split m m]

theorem tip_mass {a : Grid} {n : Nat} (h : Box a n) : n ≤ mass a n := by
  have lb : sum n (fun _ => 1) ≤ mass a n := by
    apply sum_mono
    intro i hi
    have decomp := sum_split 1 (n-1) (fun j => (a i j).toNat)
    rw [show 1+(n-1)=n by omega, sum_succ 0, sum_zero, h.tip i hi] at decomp
    rw [decomp]
    simp
  simpa only [sum_const, Nat.mul_one] using lb

/-! Counting rows whose deepest black through depth J reaches q. -/

private def Last (a : Grid) (J t j : Nat) : Prop :=
  j ≤ J ∧ a t j = true ∧ ∀ k, j < k → k ≤ J → a t k = false

private theorem last {a : Grid} {n t : Nat} (h : Box a n) (ht : t < n) (J : Nat) :
    ∃ j, Last a J t j := by
  induction J with
  | zero => exact ⟨0, by omega, h.tip _ ht, fun _ _ _ => by omega⟩
  | succ J ih =>
    cases w : a t (J+1) with
    | true => exact ⟨J+1, by omega, w, fun _ _ _ => by omega⟩
    | false =>
      obtain ⟨j, hj, black, after⟩ := ih
      refine ⟨j, by omega, black, ?_⟩
      intro k hk hJ
      by_cases e : k = J+1
      · rwa [e]
      · exact after k hk (by omega)

/-- Before crossing the depth limit the last black advances by two. -/
private theorem travel {a : Grid} {n J t j : Nat} (h : Box a n) (hj : J < n)
    (start : Last a J t j) (i : Nat) (ht : t+i < n) (hi : j+2*i ≤ J) :
    Last a J (t+i) (j+2*i) := by
  induction i with
  | zero => simpa using start
  | succ i ih =>
    obtain ⟨_, black, after⟩ := ih (by omega) (by omega)
    rw [show j+2*(i+1) = j+2*i+2 by omega, ← Nat.add_assoc]
    refine ⟨by omega, ?_, ?_⟩
    · rw [h.step (t+i) (j+2*i) ht (by omega), black, after (j+2*i+2) (by omega) (by omega)]
      simp
    · intro k hk hJ
      obtain ⟨l, rfl⟩ : ∃ l, k = l+2 := ⟨k-2, by omega⟩
      rw [h.step (t+i) l ht (by omega), after l (by omega) (by omega),
        after (l+1) (by omega) (by omega), after (l+2) (by omega) hJ]
      rfl

private theorem segment {f : Nat → Nat} {L s w : Nat} (fit : s+w ≤ L)
    (full : ∀ i, i < w → f (s+i) = 1) : w ≤ sum L f := by
  have hw : w ≤ sum w (fun i => f (s+i)) := by
    have h := sum_mono (n := w) (f := fun _ => 1) (g := fun i => f (s+i))
      (fun i hi => Nat.le_of_eq (full i hi).symm)
    simpa [sum_const] using h
  rw [show L = s+w+(L-(s+w)) by omega, sum_split, sum_split s w]
  omega

/-- In a block of at most half the rows, at most q/2 are low. Remove
leading high rows. From a low start, follow the last black at depth j:
it visits depths q through J in the block for at least L−q/2 ticks. -/
private theorem block {a : Grid} {n J q : Nat} (h : Box a n) (hj : J < n)
    (even : q % 2 = 0) (L s : Nat) (len : 2*L ≤ J+1) (fit : s+L ≤ n) :
    L-q/2 ≤ sum L (fun i => bit (High a q J (s+i))) := by
  induction L generalizing s with
  | zero => omega
  | succ L ih =>
    obtain ⟨j, start⟩ := last h (t := s) (by omega) J
    by_cases hi : q ≤ j
    · have first : bit (High a q J s) = 1 :=
        ite_eq_left (show High a q J s from ⟨j, hi, start.1, start.2.1⟩)
      have tail := ih (s+1) (by omega) (by omega)
      rw [Nat.add_comm L 1, sum_split, sum_succ, sum_zero]
      simp only [Nat.add_zero, first, ← Nat.add_assoc]
      omega
    · by_cases short : L+1 ≤ q/2
      · omega
      apply segment (s := q/2-j/2) (by omega)
      intro i hit
      have endpt := travel h hj start (q/2-j/2+i) (by omega) (by omega)
      exact ite_eq_left (show High a q J (s+(q/2-j/2+i)) from
        ⟨_, by omega, endpt.1, endpt.2.1⟩)

theorem high {a : Grid} {n J q : Nat} (h : Box a n) (hj : J < n) (le : q ≤ J)
    (even : q % 2 = 0) : J - q ≤ sum (J+1) (fun t => bit (High a q J t)) := by
  let L := (J+1)/2
  have left := block h hj even L 0 (by omega) (by omega)
  simp only [Nat.zero_add] at left
  have right := block h hj even L L (by omega) (by omega)
  rw [show J+1 = L+L+(J+1-(L+L)) by omega, sum_split, sum_split L L]
  omega

/-! Count the dyadic squares that start at black sites in a single row. -/



private noncomputable def weight (a : Grid) (t k j : Nat) : Nat :=
  sum (k+1) fun i => bit (Good a (2^i) t j) * 2^i

/-- A black endpoint with a gap of length g admits every dyadic side m
with 2m ≤ g+1. The sum is truncated at the largest permitted scale. -/
private theorem single (a : Grid) (t j g k : Nat) (black : a t j = true)
    (gap : ∀ i, i < j → j < i+g → a t i = false) :
    min g (4*2^k-2) ≤ 2 * weight a t k j := by
  have full (m : Nat) (hm : 2*m ≤ g+1) : bit (Good a m t j) = 1 := by
    have h : Good a m t j := ⟨black, fun i hi hmi => gap i hi (by omega)⟩
    exact ite_eq_left h
  unfold weight
  induction k with
  | zero =>
    rw [sum_succ, sum_zero, Nat.pow_zero]
    by_cases hg : 2*1 ≤ g+1
    · rw [full 1 hg]
      omega
    · omega
  | succ k ih =>
    rw [sum_succ]
    by_cases hg : 2*2^(k+1) ≤ g+1
    · rw [full _ hg, Nat.pow_succ]
      rw [Nat.pow_succ] at hg
      have hp : 0 < 2^k := Nat.pow_pos (by decide)
      omega
    · rw [Nat.pow_succ] at hg
      omega

/-- After scanning n sites, d marks the last black offset, or zero if the
row has been white since the divider R. -/
private theorem scan (a : Grid) (R t k n : Nat) :
    ∃ d, d ≤ n ∧ (∀ i, R+d < i → i ≤ R+n → a t i = false) ∧
      min d (4*2^k-2) ≤ 2 * sum n (fun v => weight a t k (R+1+v)) := by
  induction n with
  | zero => exact ⟨0, by omega, fun _ _ _ => by omega, by omega⟩
  | succ n ih =>
    obtain ⟨d, hd, white, lower⟩ := ih
    rw [sum_succ]
    cases h : a t (R+1+n) with
    | false =>
      refine ⟨d, by omega, ?_, by omega⟩
      intro i hi hi'
      by_cases he : i = R+1+n
      · exact he ▸ h
      · exact white i hi (by omega)
    | true =>
      have s := single a t (R+1+n) (n+1-d) k h
        (fun i hi hg => white i (by omega) (by omega))
      exact ⟨n+1, by omega, fun _ _ _ => by omega, by omega⟩

theorem gaps (a : Grid) (R J t k q : Nat) (hi : High a q J t) (lo : R ≤ q) :
    min (q-R) (4*2^k-2) ≤ 2 * sum (k+1) (fun i =>
      (sum (J-R) (fun v => bit (Good a (2^i) t (R+1+v)))) * 2^i) := by
  obtain ⟨j, hj, hj', black⟩ := hi
  obtain ⟨d, _, white, lower⟩ := scan a R t k (J-R)
  have cover : q-R ≤ d := by
    by_cases bad : q-R ≤ d
    · exact bad
    have w := white j (by omega) (by omega)
    simp [black] at w
  unfold weight at lower
  rw [sum_comm] at lower
  simp only [sum_mul] at lower
  exact Nat.le_trans (by omega) lower

/-! Counting all dyadic edge squares in the trailing half by using
    two different thresholds for the deepest black in a row. -/

theorem supply (a : Grid) (k : Nat) (big : 64 ≤ 2^k) (h : Box a (64*2^k)) :
    3557 * (2^k * 2^k) ≤
      (sum (k+1) fun i => starts a (32*2^k) (63*2^k) (2^i) * 2^i) * 64 := by
  let D := 2^k
  let R := 32*D
  let J := 63*D
  let f := fun t i => (sum (J-R) fun v => bit (Good a (2^i) t (R+1+v))) * 2^i
  have per (t : Nat) : bit (High a (34*D) J t)*D + bit (High a (36*D) J t)*(D-1)
      ≤ sum (k+1) (f t) := by
    by_cases hi : High a (36*D) J t
    · have u : High a (34*D) J t := by
        obtain ⟨j,lo,up,b⟩ := hi
        exact ⟨j,by omega,up,b⟩
      simp only [bit, hi, u, ite_true, Nat.one_mul]
      have highrow := gaps a R J t k (36*D) hi (by unfold R; omega)
      unfold f R D at *
      omega
    simp only [bit, hi, ite_false, Nat.zero_mul, Nat.add_zero]
    by_cases lo : High a (34*D) J t
    · rw [ite_eq_left lo, Nat.one_mul]
      have midrow := gaps a R J t k (34*D) lo (by unfold R; omega)
      unfold f R D at *
      omega
    rw [ite_eq_right lo, Nat.zero_mul]
    omega
  have rows := sum_mono (n := J+1) (fun t _ => per t)
  rw [sum_add, sum_mul, sum_mul, sum_comm (J+1) (k+1) f] at rows
  have lo : 29*D ≤ sum (J+1) (fun t => bit (High a (34*D) J t)) := by
    have e := high (J := J) (q := 34*D) h (by unfold J D; omega)
      (by unfold J; omega) (by omega)
    unfold J at *
    omega
  have hi : 27*D ≤ sum (J+1) (fun t => bit (High a (36*D) J t)) := by
    have e := high (J := J) (q := 36*D) h (by unfold J D; omega)
      (by unfold J; omega) (by omega)
    unfold J at *
    omega
  have total := Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right D lo)
    (Nat.mul_le_mul_right (D-1) hi)) rows
  simp only [f, sum_mul] at total
  apply Nat.le_trans _ (Nat.mul_le_mul_right 64 total)
  · change 3557 * (D*D) ≤ (29*D*D + 27*D*(D-1))*64
    have enough := Nat.mul_le_mul_left D big
    change D*64 ≤ D*D at enough
    rw [Nat.mul_assoc 29, Nat.mul_assoc 27, Nat.mul_sub, Nat.mul_one]
    omega

/-! Packing squares at one scale. Distinct allowed depths in a common
starting row give disjoint blocks. A cell can occur at most once for
each of the m possible offsets from the starting row. -/

private theorem extend_sum (f : Nat → Nat) {r n : Nat} (le : r ≤ n) :
    sum r f ≤ sum n f := by
  have eq := sum_split r (n-r) f
  rw [show r+(n-r) = n by omega] at eq
  omega

/-- Index i represents the block [i+1,i+1+m). When the last block
is selected the preceding blocks fit to the left of its start. -/
private theorem blocks (g : Nat → Prop) (f : Nat → Nat) (m v w : Nat)
    (sep : ∀ i j, i < j → g i → g j → i+m ≤ j)
    (r d : Nat)
    (fit : ∀ i, i < r → g i → i+1+m ≤ d)
    (cost : ∀ i, i < r → g i → v ≤ (sum m fun j => f (i+1+j))*w) :
    (sum r fun i => bit (g i))*v ≤ sum d f*w := by
  induction r generalizing d with
  | zero => simp [sum_zero]
  | succ r ih =>
    rw [sum_succ]
    by_cases last : g r
    · have prior := ih (r+1) (fun i hi gi => by have := sep i r hi gi last; omega)
        (fun i hi => cost i (by omega))
      have pay := cost r (by omega) last
      have total := Nat.add_le_add prior pay
      rw [← Nat.add_mul, ← sum_split] at total
      rw [show bit (g r) = 1 by simp [bit, last], Nat.succ_mul]
      exact Nat.le_trans total (Nat.mul_le_mul_right w (extend_sum f (fit r (by omega) last)))
    · rw [show bit (g r) = 0 by simp [bit, last], Nat.add_zero]
      exact ih d (fun i hi => fit i (by omega)) (fun i hi => cost i (by omega))

private theorem fixed_start (a : Grid) (n R J m v w t : Nat)
    (pos : 0 < m) (lo : R ≤ J) (fit : J+m ≤ n)
    (bound : ∀ j, R < j → j ≤ J → Good a m t j → v ≤ mass (sub a t j) m * w) :
    (sum (J-R) fun i => bit (Good a m t (R+1+i)))*v ≤
    (sum m fun u => sum (n-R) fun j => (a (t+u) (R+j)).toNat)*w := by
  rw [sum_comm m (n-R) (fun u j => (a (t+u) (R+j)).toNat)]
  apply blocks (fun i => Good a m t (R+1+i))
    (fun j => sum m fun u => (a (t+u) (R+j)).toNat) m v w
  · intro i j less gi gj
    apply Classical.byContradiction
    intro near
    have white := gj.2 (R+1+i) (by omega) (by omega)
    exact Bool.noConfusion (gi.1.symm.trans white)
  · intro i hi _
    omega
  · intro i hi gi
    rw [sum_comm m m (fun j u => (a (t+u) (R+(i+1+j))).toNat)]
    have charge := bound (R+1+i) (by omega) (by omega) gi
    simpa only [mass, sub, Nat.add_assoc, Nat.add_comm 1 i, Nat.add_left_comm 1 i] using charge

theorem overlap (a : Grid) (n R J m v w : Nat)
    (pos : 0 < m) (lo : R ≤ J) (fit : J+m ≤ n)
    (bound : ∀ t j, t ≤ J → R < j → j ≤ J → Good a m t j →
      v ≤ mass (sub a t j) m * w) :
    starts a R J m * v ≤ m * tailMass a n R * w := by
  let f (t : Nat) := sum (n-R) fun j => (a t (R+j)).toNat
  have packed : starts a R J m * v ≤
      (sum (J+1) fun t => sum m fun u => f (t+u))*w := by
    rw [starts, ← sum_mul, ← sum_mul]
    apply sum_mono
    intro t ht
    exact fixed_start a n R J m v w t pos lo fit (fun j => bound t j (by omega))
  apply Nat.le_trans packed
  apply Nat.mul_le_mul_right
  rw [sum_comm (J+1) m (fun t u => f (t+u)), ← sum_const]
  apply sum_mono
  intro u hu
  change (sum (J+1) fun t => f (t+u)) ≤ sum n f
  rw [show (fun t => f (t+u)) = (fun t => f (u+t)) by
    funext t; rw [Nat.add_comm t u]]
  have all := extend_sum f (show u+(J+1) ≤ n by omega)
  rw [sum_split] at all
  omega

/-! Geometric series and constants for the dyadic induction, using only
    natural numbers. At scale i the lower bound is (7/3)^i / 8. -/

theorem small (k : Nat) (hk : k < 12) : 7^k ≤ 2^k * (8*3^k) :=
  (by decide : ∀ i : Fin 12, (7:Nat)^i.val ≤ 2^i.val * (8*3^i.val)) ⟨k,hk⟩

private theorem series (x : Nat → Nat) (k M : Nat)
    (bound : ∀ i, i ≤ k → x i * 7^i ≤ M * 12^i) :
    sum (k+1) x * 7^k * 5 ≤ M * 12^k * 12 := by
  induction k with
  | zero =>
    have h := bound 0 (by omega)
    simp only [sum_succ, sum_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at *
    omega
  | succ k ih =>
    have prev := ih (fun i hi => bound i (by omega))
    have last := bound (k+1) (by omega)
    rw [sum_succ, Nat.add_mul]
    rw [Nat.pow_succ, Nat.pow_succ 12, ← Nat.mul_assoc, ← Nat.mul_assoc] at *
    rw [← Nat.mul_assoc M (12^k) 12]
    omega

/-- Each scale charges its edge squares to the same trailing mass M.
    The lower bound on total side length then pays for the part of the
    next induction step not covered by the two leading half-squares. -/
theorem pay (L : Nat → Nat) (k M : Nat)
    (supply : 3557 * (2^k * 2^k) ≤ (sum (k+1) fun i => L i * 2^i) * 64)
    (bound : ∀ i, i ≤ k → L i * 7^i ≤ 2^i * M * (8*3^i)) :
    7^(k+5) ≤ M * (8*3^(k+6)) := by
  have h := series (fun i => L i * 2^i) k (M*8) (by
    intro i hi
    have s := Nat.mul_le_mul_right (2^i) (bound i hi)
    have tw : (12:Nat)^i = 2^i*2^i*3^i := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
    rw [tw]
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using s)
  have twelve : (12:Nat)^k = 2^k*2^k*3^k := by rw [← Nat.mul_pow, ← Nat.mul_pow]
  rw [twelve] at h
  have start := Nat.le_trans (Nat.mul_le_mul_right (7^k*5) supply) (show
      (sum (k+1) fun i => L i * 2^i) * 64 * (7^k*5) ≤
      M*8*(2^k*2^k*3^k)*12*64 by
    apply Nat.le_trans _ (Nat.mul_le_mul_right 64 h)
    exact Nat.le_of_eq (by ac_rfl))
  have cancel : 7^k * (3557*5) * (2^k*2^k) ≤ M * 3^k * (8*12*64) * (2^k*2^k) := by
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using start
  have core := Nat.le_of_mul_le_mul_right cancel
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  rw [Nat.pow_add, Nat.pow_add 3,
    show M * (8*(3^k*3^6)) = M * 3^k * (8*3^6) by ac_rfl]
  clear h supply bound cancel twelve start
  change 7^k * 16807 ≤ M * 3^k * 5832
  change 7^k * 17785 ≤ M * 3^k * 6144 at core
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 17785)
  rw [Nat.mul_assoc (7^k), Nat.mul_comm 16807, ← Nat.mul_assoc (7^k)]
  apply Nat.le_trans (Nat.mul_le_mul_right 16807 core)
  rw [Nat.mul_assoc, Nat.mul_assoc _ 5832]
  exact Nat.mul_le_mul_left _ (by decide)

theorem combine (k U V M : Nat) (u : 7^(k+5) ≤ U*(8*3^(k+5)))
    (v : 7^(k+5) ≤ V*(8*3^(k+5))) (m : 7^(k+5) ≤ M*(8*3^(k+6))) :
    7^(k+6) ≤ (U+V+M)*(8*3^(k+6)) := by
  rw [Nat.pow_succ 7 (k+5), Nat.add_mul, Nat.add_mul,
    show U*(8*3^(k+6)) = U*(8*3^(k+5))*3 by rw [Nat.pow_succ 3 (k+5)]; ac_rfl,
    show V*(8*3^(k+6)) = V*(8*3^(k+5))*3 by rw [Nat.pow_succ 3 (k+5)]; ac_rfl]
  omega

/-! A uniform superlinear lower bound in every dyadic edge square. -/

theorem local_edge_growth (k : Nat) (a : Grid) (h : Box a (2^k)) :
    7^k ≤ mass a (2^k) * (8*3^k) := by
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    by_cases little : k < 12
    · exact Nat.le_trans (small k little) (Nat.mul_le_mul_right _ (tip_mass h))
    obtain ⟨k,rfl⟩ : ∃ j, k = j+6 := ⟨k-6,by omega⟩
    let D := 2^k
    have big : 64 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ k by omega)
    have side : 2^(k+6) = 64*D := by rw [Nat.pow_add,Nat.mul_comm]
    have half : 2^(k+5) = 32*D := by rw [Nat.pow_add,Nat.mul_comm]
    rw [side] at h ⊢
    have leading (t : Nat) (limit : t ≤ 32*D) :
        7^(k+5) ≤ mass (sub a t 0) (32*D) * (8*3^(k+5)) := by
      rw [← half]
      apply ih (k+5) (by omega)
      apply child h (by omega) (by omega)
      exact ⟨h.tip t (by omega),fun _ _ _ => by omega⟩
    have trailing : 7^(k+5) ≤ tailMass a (64*D) (32*D) * (8*3^(k+6)) := by
      apply pay _ _ _ (supply a k big h)
      intro i hi
      have cap : 2^i ≤ D := Nat.pow_le_pow_right (by decide) hi
      apply overlap a _ _ _ _ _ _ (Nat.two_pow_pos _) (by omega) (by omega)
      intro t j ht _ hj g
      exact ih i (by omega) _ (child h (by omega) (by omega) g)
    have split := split_mass a (32*D)
    rw [show 2*(32*D) = 64*D by omega] at split
    rw [split]
    exact combine k _ _ _ (leading 0 (by omega)) (leading _ (by omega)) trailing

open Ruliology.CellularAutomata.Rule30Diagonals

/-- Count black cells in the moving right square starting at any age A.
The sum includes the tip and runs over depths zero through 2^k − 1. -/
theorem singleton_edge_growth (A k : Nat) :
    7^k ≤ (sum (2^k) fun t => sum (2^k) fun j => (R j (A+t)).toNat) * (8*3^k) := by
  apply local_edge_growth k (fun t j => R j (A+t))
  constructor
  · intro t _
    exact R_zero _
  · intro t _ _
    rw [← Nat.add_assoc]
    exact R_one_succ _
  · intro t j _ _
    rw [← Nat.add_assoc]
    exact R_step j _

end Ruliology.CellularAutomata.Rule30RightEdgeGrowth
