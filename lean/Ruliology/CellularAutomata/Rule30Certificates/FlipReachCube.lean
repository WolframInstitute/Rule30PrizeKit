module


/-! Finite fair cubes: fibre tables, the entropy-influence inequality in natural numbers, rotation of the free bits, and collision counts. -/

@[expose] public section

section

/-! The edge-isoperimetric inequality on binary cubes, in integer form so
the kernel check needs neither real logarithms nor analysis. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary

private theorem merge_left (a b : Nat) (h : a≤b) :
    2^(2*a) * a^a * b^b ≤ (a+b)^(a+b) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have square : 4*a*(a+j) ≤ (a+(a+j))^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    rw [Nat.mul_assoc 4 a]
    simp only [Nat.mul_add,Nat.add_mul, Nat.mul_comm j a]
    omega
  have small : a+j ≤ a+(a+j) := by omega
  have both := Nat.mul_le_mul (Nat.pow_le_pow_left square a) (Nat.pow_le_pow_left small j)
  rw [← Nat.pow_mul,← Nat.pow_add] at both
  rw [show a+(a+j)=2*a+j by omega]
  rw [Nat.pow_mul (a:=2), show 2^2=4 by decide, Nat.pow_add (a+j), Nat.mul_pow, Nat.mul_pow] at *
  rw [show a+(a+j)=2*a+j by omega] at both
  simpa only [Nat.mul_assoc] using both

/-- Merging two fibre counts produces at least two bits per minority count
when the resulting log mass is measured in base two. -/
theorem merge (a b : Nat) :
    2^(2*min a b) * a^a * b^b ≤ (a+b)^(a+b) := by
  by_cases h : a≤b
  · simpa [Nat.min_eq_left h] using merge_left a b h
  · have h' : b≤a := by omega
    simpa [Nat.min_eq_right h', Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using merge_left b a h'

/-- Indicator tree of a subset of the n-dimensional binary cube. -/
inductive Fibre : Nat → Type
  | leaf : Bool → Fibre 0
  | fork {n : Nat} : Fibre n → Fibre n → Fibre (n+1)

namespace Fibre

def mass : {n : Nat} → Fibre n → Nat
  | _,.leaf b => b.toNat
  | _,.fork l r => l.mass + r.mass

def inter : {n : Nat} → Fibre n → Fibre n → Fibre n
  | _,.leaf a,.leaf b => .leaf (a && b)
  | _,.fork l r,.fork s t => .fork (l.inter s) (r.inter t)

theorem mass_inter {n : Nat} (a b : Fibre n) :
    (a.inter b).mass ≤ a.mass ∧ (a.inter b).mass ≤ b.mass := by
  induction a with
  | leaf a => cases b with | leaf b => cases a <;> cases b <;> decide
  | fork l r hl hr =>
    cases b with | fork s t =>
      have := hl s
      have := hr t
      simp only [inter,mass]
      omega

/-- Number of directed single-bit flips internal to this fibre. -/
def edges : {n : Nat} → Fibre n → Nat
  | _,.leaf _ => 0
  | _,.fork l r => l.edges + r.edges + 2*(l.inter r).mass


/-- Sharp binary edge-isoperimetry: if a fibre has m vertices and e
directed internal edges, then e ≤ m log₂ m, here expressed as 2^e ≤ m^m. -/
theorem edge_isoperimetric {n : Nat} (a : Fibre n) : 2^a.edges ≤ a.mass^a.mass := by
  induction a with
  | leaf b => cases b <;> decide
  | fork l r hl hr =>
    have h := mass_inter l r
    have cross : 2*(l.inter r).mass ≤ 2*min l.mass r.mass := by omega
    have prod := Nat.mul_le_mul (Nat.mul_le_mul hl hr)
      (Nat.pow_le_pow_right (by decide : 0<2) cross)
    change 2^(l.edges+r.edges+2*(l.inter r).mass) ≤ (l.mass+r.mass)^(l.mass+r.mass)
    rw [Nat.pow_add 2, Nat.pow_add 2]
    apply Nat.le_trans prod
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using merge l.mass r.mass

end Fibre

def total : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | k+1,f => total k f + f k

def factors : Nat → (Nat → Nat) → Nat
  | 0,_ => 1
  | k+1,f => factors k f * f k

private theorem total_add (k : Nat) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih]; omega

private theorem total_twice (k : Nat) (f : Nat → Nat) :
    total k (fun i => 2*f i) = 2*(total k f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih]; omega

private theorem total_delta (k a : Nat) :
    total k (fun i => if a=i then 1 else 0) = if a<k then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [total,ih]
    split <;> split <;> split <;> omega

private theorem total_zero (k : Nat) : total k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [total,ih]

/-- A finite-valued observable on a binary cube, splitting the domain
coordinates in a fixed order. The leaf labels are any natural numbers. -/
inductive Table : Nat → Type
  | leaf : Nat → Table 0
  | fork {n : Nat} : Table n → Table n → Table (n+1)

namespace Table

def fibre (i : Nat) : {n : Nat} → Table n → Fibre n
  | _,.leaf j => .leaf (decide (j=i))
  | _,.fork l r => .fork (fibre i l) (fibre i r)

def covered (k : Nat) : {n : Nat} → Table n → Prop
  | _,.leaf j => j<k
  | _,.fork l r => covered k l ∧ covered k r

/-- Number of aligned inputs at which two output tables disagree. -/
def differ : {n : Nat} → Table n → Table n → Nat
  | _,.leaf i,.leaf j => if i=j then 0 else 1
  | _,.fork l r,.fork s t => differ l s + differ r t

/-- Sum, over coordinates, of the number of vertices whose single-bit flip
changes the label. Divide by 2^n to get total influence. -/
def changes : {n : Nat} → Table n → Nat
  | _,.leaf _ => 0
  | _,.fork l r => changes l + changes r + 2*differ l r

private theorem cross_partition {n : Nat} (k : Nat) (a b : Table n) (ha : covered k a) :
    total k (fun i => ((fibre i a).inter (fibre i b)).mass) + differ a b = 2^n := by
  induction a with
  | leaf x =>
    cases b with
    | leaf y =>
      change x<k at ha
      by_cases he : x=y
      · subst y
        have eqf : (fun i => ((fibre i (.leaf x)).inter (fibre i (.leaf x))).mass) =
            (fun i => if x=i then 1 else 0) := by
          funext i; by_cases h : x=i <;> simp [fibre,Fibre.inter,Fibre.mass,h]
        rw [eqf,total_delta,ite_eq_left ha]; simp [differ]
      · have eqf : (fun i => ((fibre i (.leaf x)).inter (fibre i (.leaf y))).mass) =
            (fun _ => 0) := by
          funext i
          by_cases h : x=i
          · subst i; simp [fibre,Fibre.inter,Fibre.mass,Ne.symm he]
          · simp [fibre,Fibre.inter,Fibre.mass,h]
        rw [eqf,total_zero]; simp [differ,he]
  | fork l r hl hr =>
    cases b with | fork s t =>
      have h1 := hl s ha.1
      have h2 := hr t ha.2
      simp only [fibre,Fibre.inter,Fibre.mass,differ,total_add,Nat.pow_succ]
      omega

theorem edge_partition {n : Nat} (k : Nat) (a : Table n) (h : covered k a) :
    total k (fun i => (fibre i a).edges) + changes a = n*2^n := by
  induction a with
  | leaf j =>
    change total k (fun _ => 0) + 0 = 0
    simp [total_zero]
  | @fork n l r hl hr =>
    have h1 := hl h.1
    have h2 := hr h.2
    have h3 := cross_partition k l r h.1
    simp only [fibre,Fibre.edges,changes,total_add,total_twice]
    rw [show (n+1)*2^(n+1) = 2*(n*2^n)+2*(2^n) by
      rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, ←Nat.mul_assoc]; omega]
    omega

private theorem fibre_product {n : Nat} (a : Table n) (k : Nat) :
    2^(total k (fun i => (fibre i a).edges)) ≤
    factors k (fun i => (fibre i a).mass^(fibre i a).mass) := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [total,Nat.pow_add,factors]
    exact Nat.mul_le_mul ih (Fibre.edge_isoperimetric (fibre k a))

/-- Uniform-cube Shannon entropy is bounded by total flip influence, exactly
in natural arithmetic. Take log₂ and divide by 2^n on both sides. -/
theorem entropy_influence {n : Nat} (a : Table n) (k : Nat) (h : covered k a) :
    2^(n*2^n) ≤ 2^(changes a) * factors k (fun i => (fibre i a).mass^(fibre i a).mass) := by
  rw [←edge_partition k a h, Nat.add_comm, Nat.pow_add]
  exact Nat.mul_le_mul_left _ (fibre_product a k)

end Table
end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary

end

section

/-! Tabulate a physical observable on finitely many free Boolean coordinates.
The directed label-changing edge count is exactly the sum of actual single-bit
pivotality indicators, including both orientations of each changed edge. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary

abbrev Row := Nat → Bool

def write (x : Row) (i : Nat) (b : Bool) : Row := fun q => if q=i then b else x q

def flipBit (x : Row) (i : Nat) : Row := write x i (!(x i))

def tab : (n : Nat) → Row → (Row → Nat) → Table n
  | 0,x,f => .leaf (f x)
  | n+1,x,f => .fork (tab n (write x n false) f) (tab n (write x n true) f)

def sumx : Nat → Row → (Row → Nat) → Nat
  | 0,x,f => f x
  | n+1,x,f => sumx n (write x n false) f + sumx n (write x n true) f

theorem sumx_add (n : Nat) (x : Row) (f g : Row → Nat) :
    sumx n x (fun u => f u+g u) = sumx n x f + sumx n x g := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [sumx,ih]; omega

theorem sumx_const (n : Nat) (x : Row) (c : Nat) :
    sumx n x (fun _ => c) = 2^n*c := by
  induction n generalizing x with
  | zero => simp [sumx]
  | succ n ih => simp [sumx,ih,Nat.pow_succ,Nat.mul_right_comm]; omega

theorem sumx_congr (n : Nat) (x : Row) {f g : Row → Nat} (h : ∀ u, f u = g u) :
    sumx n x f = sumx n x g := by rw [show f=g from funext h]

theorem sumx_le (n : Nat) (x : Row) {f g : Row → Nat} (h : ∀ u, f u ≤ g u) :
    sumx n x f ≤ sumx n x g := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact Nat.add_le_add (ih _) (ih _)

theorem tab_covered (n : Nat) (x : Row) (f : Row → Nat) (k : Nat) (h : ∀ u, f u<k) :
    Table.covered k (tab n x f) := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact ⟨ih _,ih _⟩

private theorem write_flip_comm (x : Row) (k j : Nat) (b : Bool) (h : k≠j) :
    write (flipBit x j) k b = flipBit (write x k b) j := by
  funext q
  by_cases a : q=k
  · subst q; simp [write,flipBit,h]
  · by_cases d : q=j
    · subst q; simp [write,flipBit,Ne.symm h]
    · simp [write,flipBit,a,d]

theorem flip_write_same (x : Row) (j : Nat) (b : Bool) :
    flipBit (write x j b) j = write x j (!b) := by
  funext q
  by_cases h : q=j <;> simp [write,flipBit,h]

private theorem differ_comm {n : Nat} (a b : Table n) : a.differ b = b.differ a := by
  induction a with
  | leaf i => cases b with | leaf j => simp [Table.differ,eq_comm]
  | fork l r hl hr => cases b with | fork s t => simp [Table.differ,hl s,hr t]

private theorem differ_flip (n j : Nat) (x : Row) (f : Row → Nat) (h : n≤j) :
    (tab n x f).differ (tab n (flipBit x j) f) =
      sumx n x (fun u => (decide (f (flipBit u j) ≠ f u)).toNat) := by
  induction n generalizing x with
  | zero =>
    by_cases eq : f (flipBit x j)=f x <;> simp [tab,sumx,Table.differ,eq,Ne.symm]
  | succ n ih =>
    simp only [tab,sumx,Table.differ,write_flip_comm _ n j _ (by omega), ih _ (by omega)]

theorem changes_tab (n : Nat) (x : Row) (f : Row → Nat) :
    (tab n x f).changes =
      sumx n x (fun u => total n (fun j => (decide (f (flipBit u j) ≠ f u)).toNat)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have left := differ_flip n n (write x n false) f (Nat.le_refl n)
    have right := differ_flip n n (write x n true) f (Nat.le_refl n)
    rw [flip_write_same] at left right
    change (tab n (write x n true) f).differ (tab n (write x n false) f) = _ at right
    rw [differ_comm] at right
    simp only [tab,Table.changes,ih,sumx,total,sumx_add]
    change (tab n (write x n false) f).differ (tab n (write x n true) f) = _ at left
    omega

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary

end

section

/-! Uniform cube expectations are unchanged by rotation of the free bits.
The exterior of the cube is held fixed. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary

def rot (n j : Nat) (u : Row) (i : Nat) :=
  if i<n then u ((i+j)%n) else u i

def points : Nat → Row → List Row
  | 0,x => [x]
  | n+1,x => points n (write x n false) ++ points n (write x n true)

theorem points_spec (n : Nat) (x u : Row) :
    u ∈ points n x ↔ ∀ i, n≤i → u i=x i := by
  induction n generalizing x with
  | zero =>
    simp only [points,List.mem_singleton]
    exact ⟨fun h i _ => congrFun h i, fun h => funext (fun i => h i (Nat.zero_le i))⟩
  | succ n ih =>
    simp only [points,List.mem_append,ih]
    constructor
    · rintro (h|h) i hi <;> simpa [write,show i≠n by omega] using h i (by omega)
    · intro h
      have base : ∀ i, n≤i → u i=write x n (u n) i := by
        intro i hi
        by_cases eq : i=n
        · simp [eq,write]
        · simpa [write,eq] using h i (by omega)
      cases b : u n
      · exact Or.inl (by simpa [b] using base)
      · exact Or.inr (by simpa [b] using base)

theorem points_nodup (n : Nat) (x : Row) : (points n x).Nodup := by
  induction n generalizing x with
  | zero => simp [points]
  | succ n ih =>
    rw [points,List.nodup_append]
    refine ⟨ih _,ih _,?_⟩
    intro a ha b hb e
    obtain aa := (points_spec n _ a).1 ha n (Nat.le_refl n)
    obtain bb := (points_spec n _ b).1 hb n (Nat.le_refl n)
    simp [write] at aa bb
    rw [e,bb] at aa
    contradiction

theorem points_sum (n : Nat) (x : Row) (f : Row → Nat) :
    ((points n x).map f).sum = sumx n x f := by
  induction n generalizing x with
  | zero => simp [points,sumx]
  | succ n ih => simp [points,sumx,List.map_append,ih]

private theorem compose (n i j : Nat) (x : Row) (hn : 0<n) :
    rot n i (rot n j x) = rot n (i+j) x := by
  funext q
  by_cases hq : q<n
  · simp [rot,hq,Nat.mod_lt _ hn,Nat.mod_add_mod,Nat.add_assoc]
  · simp [rot,hq]

private theorem cancel_rot (n j : Nat) (hn : 0<n) (x : Row) :
    rot n (n-j%n) (rot n j x) = x ∧ rot n j (rot n (n-j%n) x) = x := by
  rw [compose _ _ _ _ hn, compose _ _ _ _ hn, Nat.add_comm j]
  refine ⟨?_,?_⟩ <;> funext i <;> by_cases h : i<n
  all_goals try simp [rot,h]
  all_goals
    have calcmod : (i+(n-j%n+j))%n=i := by
      rw [←Nat.add_assoc,←Nat.add_mod_mod (i+(n-j%n)) j n]
      rw [show i+(n-j%n)+j%n=i+n by have := Nat.mod_lt j hn; omega,Nat.add_mod_right,Nat.mod_eq_of_lt h]
    rw [calcmod]

/-- Rotation permutes all completions of the n free sites at fixed exterior,
for every function on completed rows. -/
theorem sumx_rotate (n j : Nat) (x : Row) (f : Row → Nat) (hn : 0<n) :
    sumx n x (fun u => f (rot n j u)) = sumx n x f := by
  have inv := cancel_rot n j hn
  have dn : ((points n x).map (rot n j)).Nodup := by
    change List.Pairwise (· ≠ ·) ((points n x).map (rot n j))
    rw [List.pairwise_map]
    apply List.Pairwise.imp (l:=points n x) _ (points_nodup n x)
    intro a b h e
    apply h
    have h1 := congrArg (rot n (n-j%n)) e
    rwa [(inv a).1,(inv b).1] at h1
  have perm := (List.perm_ext_iff_of_nodup dn (points_nodup n x)).2 (by
    intro v
    rw [List.mem_map]
    constructor
    · rintro ⟨u,hu,rfl⟩
      apply (points_spec n _ _).2
      intro i hi
      simpa [rot,show ¬i<n by omega] using (points_spec n _ _).1 hu i hi
    · intro hv
      refine ⟨rot n (n-j%n) v, ?_,(inv v).2⟩
      apply (points_spec n _ _).2
      intro i hi
      simpa [rot, show ¬i<n by omega] using (points_spec n _ _).1 hv i hi)
  have sums := (perm.map f).sum_nat
  rw [List.map_map] at sums
  simpa only [Function.comp_def,points_sum] using sums

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary

end

section

/-! Counting an observable with its physical fibres. In particular the
sum of squared fibre sizes counts all ordered pairs with the same label. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeCollision
open CubeBoundary (Row sumx total tab Table Fibre)

private theorem total_plus (k : Nat) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih]; omega

private theorem point (k j : Nat) (g : Nat → Nat) :
    total k (fun i => (decide (j=i)).toNat * g i) = if j<k then g j else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih]
    by_cases eq : j=k
    · subst k; simp
    · by_cases h : j<k <;> simp [eq,h,show (j<k+1) ↔ j<k by omega]

/-- Sum an arbitrary nonnegative payoff by fibre multiplicity. -/
theorem sumx_payoff (n k : Nat) (x : Row) (f : Row → Nat) (g : Nat → Nat)
    (covered : ∀ u, f u<k) :
    sumx n x (fun u => g (f u)) = total k (fun i => ((tab n x f).fibre i).mass * g i) := by
  induction n generalizing x with
  | zero => simp only [sumx,tab,Table.fibre,Fibre.mass,point,ite_eq_left (covered x)]
  | succ n ih => simp only [sumx,tab,Table.fibre,Fibre.mass,Nat.add_mul,total_plus,ih]

/-- The size of the actual physical input fibre, with no support restriction. -/
theorem mass_indicator (n : Nat) (x : Row) (f : Row → Nat) (i : Nat) :
    ((tab n x f).fibre i).mass = sumx n x (fun u => (decide (f u=i)).toNat) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [tab,Table.fibre,Fibre.mass,sumx,ih]

/-- Exactly the ordered pair count; no independence assumptions concerning
different output labels enter this identity. -/
theorem squared_mass_collision (n k : Nat) (x : Row) (f : Row → Nat) (covered : ∀ u, f u<k) :
    total k (fun i => ((tab n x f).fibre i).mass * ((tab n x f).fibre i).mass) =
      sumx n x (fun u => sumx n x (fun v => (decide (f u=f v)).toNat)) := by
  rw [←sumx_payoff n k x f (fun i => ((tab n x f).fibre i).mass) covered]
  apply CubeBoundary.sumx_congr
  intro u
  rw [mass_indicator]
  apply CubeBoundary.sumx_congr
  intro v
  by_cases eq : f u=f v <;> simp [eq,Ne.symm]

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeCollision

end
