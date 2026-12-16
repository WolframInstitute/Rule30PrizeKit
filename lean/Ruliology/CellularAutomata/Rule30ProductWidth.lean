module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30GroupCocycle

/-!
# Ordered group products of Rule 30 rows: exact width growth and no conserved sequence

Let `G` be any group, possibly noncommutative (`GroupStruct`; any `Rule30GroupCocycle.GroupData`
group gives one by `GroupStruct.ofGroupData`). A width-`k` product observable `V` assigns to every
finitely supported row `x` the ordered product over sites `i` of a value `f i (window of x of
length k at i)`, with `f i` the identity on the white window (`WidthRep`, `HasWidth`); `V` has
exact width `k` if it has width `k` and no smaller one (`IsExactWidth`). The dynamics `rule30Step`
is the kit's Rule 30 update (`rule30Iter_eq_evol`).

* `exact_width_growth_one_step`: if `V` has exact width `k ≥ 1`, then `V ∘ rule30Step` has exact
  width `k + 2`, except when `k = 1` and every single-black-cell value of `V` squares to the
  identity, where it has exact width `2`.
* `exact_width_growth_iterated`: `V ∘ T^n` has exact width `k + 2 n`, or `k + 2 n - 1` in that
  exceptional case, for every `n ≥ 1`.
* `no_nontrivial_conserved_finite_width_sequence`: if `V_t` are finite-width observables with
  `V_t x = V_{t+1} (T^m x)` for every finitely supported `x`, every `t` and a fixed `m ≥ 1`,
  then every `V_t` is the identity on finitely supported rows. The sequence may change with `t`.
* `additive_ring_conservation_constant_background`: for an abelian group `A`, a width-`k` density
  whose cyclic sum is conserved by one Rule 30 step on every ring of every length is, after
  subtracting its value on the white window, zero in sum on every finitely supported row and on
  every ring. For integer densities, `Rule30IterateConservation` classifies the conserved ones
  (on closed walks of overlapping words) as constants plus shift coboundaries; this extends the
  zero-sum consequence to every abelian group.

`Rule30GroupCocycle` classifies one-step, time-independent zero-curvature connections, where a
spatial weight is transported by a temporal one. Here there is no temporal transport, and the
conserved quantity may change with time and step any `m ≥ 1` ticks.

The proofs are by hand: the width can only grow by `2` per step, and a left-permutive interior
preimage argument shows that the outermost dependence survives.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ProductWidth

/-- A monoid with two-sided cancellation, with its laws as fields. -/
structure CancellativeMonoid (M : Type) where
  mul : M → M → M
  one : M
  mul_assoc : ∀ a b c : M, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : M, mul one a = a
  mul_one : ∀ a : M, mul a one = a
  mul_left_cancel : ∀ a b c : M, mul a b = mul a c → b = c
  mul_right_cancel : ∀ a b c : M, mul b a = mul c a → b = c

/-- A group, with its laws as fields. -/
structure GroupStruct (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

/-- The cancellative monoid underlying a group. -/
def GroupStruct.toCancellativeMonoid {G : Type} (g : GroupStruct G) : CancellativeMonoid G where
  mul := g.mul
  one := g.one
  mul_assoc := g.mul_assoc
  one_mul := g.one_mul
  mul_one := g.mul_one
  mul_left_cancel := fun a b c h => by
    have h' := congrArg (g.mul (g.inv a)) h
    rw [← g.mul_assoc, ← g.mul_assoc, g.inv_mul_cancel, g.one_mul, g.one_mul] at h'
    exact h'
  mul_right_cancel := fun a b c h => by
    have h' := congrArg (fun z => g.mul z (g.inv a)) h
    rw [g.mul_assoc, g.mul_assoc, g.mul_inv_cancel, g.mul_one, g.mul_one] at h'
    exact h'

/-- Every `Rule30GroupCocycle.GroupData` group is a `GroupStruct`. -/
def GroupStruct.ofGroupData (G : Type) [Rule30GroupCocycle.GroupData G] : GroupStruct G where
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := Rule30GroupCocycle.mul_assoc
  one_mul := Rule30GroupCocycle.one_mul
  mul_one := Rule30GroupCocycle.mul_one
  inv_mul_cancel := Rule30GroupCocycle.inv_mul_cancel
  mul_inv_cancel := Rule30GroupCocycle.mul_inv_cancel

/-! ## Rule 30 on `Int → Bool` and Finite Support -/

/-- One Rule 30 step: `rule30Step x i = xor (x (i - 1)) (x i || x (i + 1))`. -/
def rule30Step (x : Int → Bool) : Int → Bool :=
  fun i => xor (x (i - 1)) (x i || x (i + 1))

/-- `n` steps of `rule30Step`. -/
def rule30Iter : Nat → (Int → Bool) → (Int → Bool)
  | 0, x => x
  | n + 1, x => rule30Step (rule30Iter n x)

/-- `rule30Iter` is the kit evolution `Rule30Realization.evol`. -/
theorem rule30Iter_eq_evol (n : Nat) (x : Int → Bool) :
    rule30Iter n x = fun i => Rule30Realization.evol x n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [rule30Iter, rule30Step, ih, Rule30Realization.evol, Rule30Jen.rule]

/-- `L ≤ R`, and `x` is white outside `[L, R)`. -/
def SupportedIn (x : Int → Bool) (L R : Int) : Prop :=
  L ≤ R ∧ ∀ i : Int, (i < L ∨ R ≤ i) → x i = false

/-- `x` has finite support. -/
def HasFinSupp (x : Int → Bool) : Prop :=
  ∃ L R : Int, SupportedIn x L R

/-- `x` with site `p` set to `b`. -/
def setAt (x : Int → Bool) (p : Int) (b : Bool) : Int → Bool :=
  fun i => if i = p then b else x i

theorem supportedIn_rule30Step {x : Int → Bool} {L R : Int} (h : SupportedIn x L R) :
    SupportedIn (rule30Step x) (L - 1) (R + 1) := by
  have hLR := h.1
  refine ⟨by omega, fun i hi => ?_⟩
  unfold rule30Step
  have h1 : x (i - 1) = false := h.2 (i - 1) (by omega)
  have h2 : x i = false := h.2 i (by omega)
  have h3 : x (i + 1) = false := h.2 (i + 1) (by omega)
  rw [h1, h2, h3]; rfl

theorem hasFinSupp_rule30Step {x : Int → Bool} (h : HasFinSupp x) :
    HasFinSupp (rule30Step x) := by
  obtain ⟨L, R, hLR⟩ := h
  exact ⟨L - 1, R + 1, supportedIn_rule30Step hLR⟩

theorem hasFinSupp_rule30Iter (n : Nat) {x : Int → Bool} (h : HasFinSupp x) :
    HasFinSupp (rule30Iter n x) := by
  induction n with
  | zero => exact h
  | succ n' ih => exact hasFinSupp_rule30Step ih

theorem hasFinSupp_setAt {x : Int → Bool} (h : HasFinSupp x) (p : Int) (b : Bool) :
    HasFinSupp (setAt x p b) := by
  obtain ⟨L, R, hle, hsupp⟩ := h
  refine ⟨min L p, max R (p + 1), by omega, fun i hi => ?_⟩
  unfold setAt
  have hne : i ≠ p := by omega
  simp only [hne, ite_false]
  exact hsupp i (by omega)

theorem hasFinSupp_allFalse : HasFinSupp (fun _ => false) :=
  ⟨0, 0, by omega, fun _ _ => rfl⟩

/-! ## Ordered Interval Products in Any Group -/

/-- The ordered product `h L * h (L + 1) * ⋯ * h (L + n - 1)`. -/
def intProd {G : Type} (g : GroupStruct G) (h : Int → G) (L : Int) : Nat → G
  | 0 => g.one
  | n + 1 => g.mul (h L) (intProd g h (L + 1) n)

private theorem intProd_ones {G : Type} (g : GroupStruct G) (h : Int → G) (L : Int) (n : Nat)
    (hall : ∀ i : Int, L ≤ i → i < L + (n : Int) → h i = g.one) :
    intProd g h L n = g.one := by
  induction n generalizing L with
  | zero => rfl
  | succ n' ih =>
    simp only [intProd]
    rw [hall L (by omega) (by omega), g.one_mul]
    exact ih (L + 1) (fun i h1 h2 => hall i (by omega) (by omega))

private theorem intProd_add {G : Type} (g : GroupStruct G) (h : Int → G) (L : Int) (a b : Nat) :
    intProd g h L (a + b) = g.mul (intProd g h L a) (intProd g h (L + (a : Int)) b) := by
  induction a generalizing L with
  | zero => simp only [Nat.zero_add, intProd, Int.ofNat_zero, Int.add_zero, g.one_mul]
  | succ a' ih =>
    rw [Nat.succ_add]
    simp only [intProd]
    rw [ih (L + 1), g.mul_assoc, show L + 1 + (a' : Int) = L + ((a' + 1 : Nat) : Int) by omega]

private theorem intProd_congr {G : Type} (g : GroupStruct G) (h₁ h₂ : Int → G) (L : Int) (n : Nat)
    (heq : ∀ i : Int, L ≤ i → i < L + (n : Int) → h₁ i = h₂ i) :
    intProd g h₁ L n = intProd g h₂ L n := by
  induction n generalizing L with
  | zero => rfl
  | succ n' ih =>
    simp only [intProd]
    rw [heq L (by omega) (by omega), ih (L + 1) (fun i h1 h2 => heq i (by omega) (by omega))]

private theorem intProd_extend {G : Type} (g : GroupStruct G) (h : Int → G)
    (L₁ L₂ : Int) (n₁ n₂ : Nat)
    (hL : L₂ ≤ L₁) (hR : L₁ + (n₁ : Int) ≤ L₂ + (n₂ : Int))
    (hout : ∀ i : Int, (i < L₁ ∨ L₁ + (n₁ : Int) ≤ i) → h i = g.one) :
    intProd g h L₁ n₁ = intProd g h L₂ n₂ := by
  let a : Nat := (L₁ - L₂).toNat
  let b : Nat := (L₂ + (n₂ : Int) - (L₁ + (n₁ : Int))).toNat
  have hn2 : n₂ = a + n₁ + b := by omega
  have hL1 : L₂ + (a : Int) = L₁ := by omega
  have hL2 : L₂ + ((a + n₁ : Nat) : Int) = L₁ + (n₁ : Int) := by omega
  rw [hn2, intProd_add, intProd_add, hL1, hL2]
  rw [intProd_ones g h L₂ a (fun i _ h2 => hout i (Or.inl (by omega))), g.one_mul,
      intProd_ones g h (L₁ + (n₁ : Int)) b (fun i h1 _ => hout i (Or.inr h1)), g.mul_one]

private theorem intProd_indep {G : Type} (g : GroupStruct G) (h : Int → G)
    (L₁ L₂ : Int) (n₁ n₂ : Nat)
    (h1 : ∀ i : Int, (i < L₁ ∨ L₁ + (n₁ : Int) ≤ i) → h i = g.one)
    (h2 : ∀ i : Int, (i < L₂ ∨ L₂ + (n₂ : Int) ≤ i) → h i = g.one) :
    intProd g h L₁ n₁ = intProd g h L₂ n₂ := by
  let L : Int := min L₁ L₂
  let R : Int := max (L₁ + (n₁ : Int)) (L₂ + (n₂ : Int))
  let n : Nat := (R - L).toNat
  have hLn : L + (n : Int) = R := by omega
  rw [intProd_extend g h L₁ L n₁ n (by omega) (by omega) h1,
      intProd_extend g h L₂ L n₂ n (by omega) (by omega) h2]

/-! ## Width-`k` Representations -/

/-- The `k` sites `i, i + 1, …, i + k - 1` of `x`. -/
def windowOf (k : Nat) (x : Int → Bool) (i : Int) : Fin k → Bool :=
  fun j => x (i + (j.val : Int))

/-- The white window of length `k`. -/
def allFalse (k : Nat) : Fin k → Bool :=
  fun _ => false

/-- Width-`k` factors: `f i w` is the factor at site `i` for the window `w`, and it is `g.one` on the white window. -/
structure WidthRep {G : Type} (g : GroupStruct G) (k : Nat) where
  f : Int → (Fin k → Bool) → G
  norm : ∀ i, f i (allFalse k) = g.one

/-- The ordered product of the factors at the sites `L - k, …, R - 1`. -/
def evalRep {G : Type} (g : GroupStruct G) {k : Nat} (rep : WidthRep g k)
    (x : Int → Bool) (L R : Int) : G :=
  intProd g (fun i => rep.f i (windowOf k x i)) (L - (k : Int)) ((R - (L - (k : Int))).toNat)

private theorem rep_factor_one_outside {G : Type} (g : GroupStruct G) {k : Nat}
    (rep : WidthRep g k) {x : Int → Bool} {L R : Int} (hs : SupportedIn x L R)
    (i : Int) (hi : i < L - ((k - 1 : Nat) : Int) ∨ R ≤ i) :
    rep.f i (windowOf k x i) = g.one := by
  have hw : windowOf k x i = allFalse k := by
    funext j
    have hj := j.isLt
    simp only [windowOf, allFalse]
    exact hs.2 (i + (j.val : Int)) (by omega)
  rw [hw, rep.norm]

private theorem evalRep_eq_intProd {G : Type} (g : GroupStruct G) {k : Nat}
    (rep : WidthRep g k) {x : Int → Bool} {L R : Int} (hs : SupportedIn x L R)
    (A : Int) (N : Nat) (hA : A ≤ L - ((k - 1 : Nat) : Int)) (hB : R ≤ A + (N : Int)) :
    evalRep g rep x L R = intProd g (fun i => rep.f i (windowOf k x i)) A N := by
  have hLR := hs.1
  unfold evalRep
  exact intProd_indep g (fun i => rep.f i (windowOf k x i)) (L - (k : Int)) A
    ((R - (L - (k : Int))).toNat) N
    (fun i hi => rep_factor_one_outside g rep hs i (by omega))
    (fun i hi => rep_factor_one_outside g rep hs i (by omega))

/-- `V` has width `k`: some width-`k` factors give `V x = evalRep g rep x L R` for every row `x` supported in `[L, R)`. -/
def HasWidth {G : Type} (g : GroupStruct G) (V : (Int → Bool) → G) (k : Nat) : Prop :=
  ∃ rep : WidthRep g k, ∀ x L R, SupportedIn x L R → V x = evalRep g rep x L R

/-- `V` has width `k` and no width `m < k`. -/
def IsExactWidth {G : Type} (g : GroupStruct G) (V : (Int → Bool) → G) (k : Nat) : Prop :=
  HasWidth g V k ∧ ∀ m < k, ¬ HasWidth g V m

theorem hasWidth_zero_iff {G : Type} (g : GroupStruct G) (V : (Int → Bool) → G) :
    HasWidth g V 0 ↔ ∀ x, HasFinSupp x → V x = g.one := by
  constructor
  · rintro ⟨rep, hrep⟩ x ⟨L, R, hs⟩
    rw [hrep x L R hs]
    unfold evalRep
    apply intProd_ones
    intro i _ _
    have hw : windowOf 0 x i = allFalse 0 := by funext j; exact Fin.elim0 j
    rw [hw, rep.norm]
  · intro hneutral
    refine ⟨{ f := fun _ _ => g.one, norm := fun _ => rfl }, fun x L R hs => ?_⟩
    rw [hneutral x ⟨L, R, hs⟩]
    unfold evalRep
    exact (intProd_ones g (fun _ => g.one) _ _ (fun _ _ _ => rfl)).symm

theorem hasWidth_mono {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G} {k : Nat}
    (h : HasWidth g V k) : HasWidth g V (k + 1) := by
  obtain ⟨rep, hrep⟩ := h
  let rep' : WidthRep g (k + 1) := {
    f := fun i w => rep.f i (fun j => w ⟨j.val, by omega⟩)
    norm := fun i => rep.norm i
  }
  refine ⟨rep', fun x L R hs => ?_⟩
  rw [hrep x L R hs]
  have h1 := evalRep_eq_intProd g rep hs (L - ((k + 1 : Nat) : Int)) ((R - (L - ((k + 1 : Nat) : Int))).toNat) (by omega) (by omega)
  rw [h1]
  unfold evalRep
  apply intProd_congr
  intro i _ _
  rfl

theorem hasWidth_mono_le {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G} {k m : Nat}
    (h : HasWidth g V k) (hkm : k ≤ m) : HasWidth g V m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  clear hkm
  induction d with
  | zero => exact h
  | succ d' ih => exact hasWidth_mono g ih

/-! ## Right-Change Independence and Local Splitting Converse -/

/-- The change `V(y)⁻¹ * V(y')` where `y` and `y'` are `x` with site `i` set to `a` and site `j` set to white and to black. -/
def rightChange {G : Type} (g : GroupStruct G) (V : (Int → Bool) → G)
    (x : Int → Bool) (i j : Int) (a : Bool) : G :=
  g.mul (g.inv (V (setAt (setAt x i a) j false))) (V (setAt (setAt x i a) j true))

private theorem group_inv_mul {G : Type} (g : GroupStruct G) (a b : G) :
    g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) := by
  apply g.toCancellativeMonoid.mul_left_cancel (g.mul a b)
  change g.mul (g.mul a b) (g.inv (g.mul a b)) = g.mul (g.mul a b) (g.mul (g.inv b) (g.inv a))
  rw [g.mul_inv_cancel, g.mul_assoc, ← g.mul_assoc b, g.mul_inv_cancel, g.one_mul, g.mul_inv_cancel]

private theorem group_inv_one {G : Type} (g : GroupStruct G) : g.inv g.one = g.one := by
  apply g.toCancellativeMonoid.mul_left_cancel g.one
  change g.mul g.one (g.inv g.one) = g.mul g.one g.one
  rw [g.mul_inv_cancel, g.one_mul]

private theorem group_inv_inv {G : Type} (g : GroupStruct G) (a : G) : g.inv (g.inv a) = a := by
  apply g.toCancellativeMonoid.mul_left_cancel (g.inv a)
  change g.mul (g.inv a) (g.inv (g.inv a)) = g.mul (g.inv a) a
  rw [g.mul_inv_cancel, g.inv_mul_cancel]

/-- If `V` has width `k` and `j - i ≥ k`, the change of `V` at site `j` does not depend on the color of site `i`. -/
theorem rightChange_indep_of_hasWidth {G : Type} (g : GroupStruct G)
    {V : (Int → Bool) → G} {k : Nat} (hw : HasWidth g V k)
    (x : Int → Bool) (hx : HasFinSupp x) (i j : Int) (hd : (k : Int) ≤ j - i) :
    rightChange g V x i j false = rightChange g V x i j true := by
  obtain ⟨rep, hrep⟩ := hw
  obtain ⟨Lx, Rx, hxs⟩ := hx
  let L : Int := min Lx (min i j)
  let R : Int := max Rx (max i j + 1)
  have hsupp : ∀ a b, SupportedIn (setAt (setAt x i a) j b) L R := fun a b =>
    ⟨by omega, fun m hm => by
      simp only [setAt, show m ≠ j by omega, show m ≠ i by omega, ite_false]
      exact hxs.2 m (by omega)⟩
  let A : Int := L - (k : Int)
  let nL : Nat := (i + 1 - A).toNat
  let nR : Nat := (R - (i + 1)).toNat
  have hN : (R - A).toNat = nL + nR := by omega
  have hA_add : A + (nL : Int) = i + 1 := by omega
  have hsplit : ∀ a b, V (setAt (setAt x i a) j b) =
      g.mul (intProd g (fun m => rep.f m (windowOf k (setAt (setAt x i a) j b) m)) A nL)
            (intProd g (fun m => rep.f m (windowOf k (setAt (setAt x i a) j b) m)) (i + 1) nR) := by
    intro a b
    rw [hrep _ L R (hsupp a b)]
    unfold evalRep
    change intProd g _ A (R - A).toNat = _
    rw [hN, intProd_add, hA_add]
  have hleft_indep_b : ∀ a,
      intProd g (fun m => rep.f m (windowOf k (setAt (setAt x i a) j false) m)) A nL =
      intProd g (fun m => rep.f m (windowOf k (setAt (setAt x i a) j true) m)) A nL := by
    intro a; apply intProd_congr; intro m _ hm
    congr 1; funext r; simp only [windowOf, setAt]
    have hr := r.isLt
    have hne : m + (r.val : Int) ≠ j := by omega
    simp [hne]
  have hright_indep_a : ∀ b,
      intProd g (fun m => rep.f m (windowOf k (setAt (setAt x i false) j b) m)) (i + 1) nR =
      intProd g (fun m => rep.f m (windowOf k (setAt (setAt x i true) j b) m)) (i + 1) nR := by
    intro b; apply intProd_congr; intro m hm _
    congr 1; funext r; simp only [windowOf, setAt]
    have hne : m + (r.val : Int) ≠ i := by omega
    by_cases hmj : m + (r.val : Int) = j <;> simp [hmj, hne]
  unfold rightChange
  rw [hsplit false false, hsplit false true, hsplit true false, hsplit true true]
  rw [hleft_indep_b false, hleft_indep_b true]
  rw [group_inv_mul, group_inv_mul]
  rw [g.mul_assoc, ← g.mul_assoc (g.inv (intProd g _ A nL)), g.inv_mul_cancel, g.one_mul]
  rw [g.mul_assoc, ← g.mul_assoc (g.inv (intProd g _ A nL)), g.inv_mul_cancel, g.one_mul]
  rw [hright_indep_a false, hright_indep_a true]

/-- Put `a` at index `0`, `u` at indices `1 .. k-2`, and `b` at index `k-1` (`k ≥ 2`). -/
def mkWin {k : Nat} (hk : 2 ≤ k) (a b : Bool) (u : Fin (k - 2) → Bool) : Fin k → Bool :=
  fun r =>
    if h0 : r.val = 0 then a
    else if h1 : r.val = k - 1 then b
    else u ⟨r.val - 1, by have := r.isLt; omega⟩

/-- Local splitting identity for a width-`k` factor (`k ≥ 2`). -/
def FactorSplits {G : Type} (g : GroupStruct G) {k : Nat} (hk : 2 ≤ k)
    (f : (Fin k → Bool) → G) : Prop :=
  ∀ (a b : Bool) (u : Fin (k - 2) → Bool),
    f (mkWin hk a b u) =
      g.mul (g.mul (f (mkWin hk a false u)) (g.inv (f (mkWin hk false false u))))
            (f (mkWin hk false b u))

private theorem factorSplits_iff_rightChange {G : Type} (g : GroupStruct G) {k : Nat} (hk : 2 ≤ k)
    (f : (Fin k → Bool) → G) :
    FactorSplits g hk f ↔
    ∀ u : Fin (k - 2) → Bool,
      g.mul (g.inv (f (mkWin hk false false u))) (f (mkWin hk false true u)) =
      g.mul (g.inv (f (mkWin hk true false u))) (f (mkWin hk true true u)) := by
  constructor
  · intro hsp u
    have h := hsp true true u
    have h1 := congrArg (g.mul (g.inv (f (mkWin hk true false u)))) h
    rw [← g.mul_assoc, ← g.mul_assoc, g.inv_mul_cancel, g.one_mul] at h1
    exact h1.symm
  · intro hrc a b u
    cases a <;> cases b
    · rw [g.mul_inv_cancel, g.one_mul]
    · rw [g.mul_inv_cancel, g.one_mul]
    · rw [g.mul_assoc, g.inv_mul_cancel, g.mul_one]
    · rw [g.mul_assoc, hrc u, ← g.mul_assoc, g.mul_inv_cancel, g.one_mul]

/-- Prefix/suffix merge: if every `rep.f i` splits, then `V` has width `k - 1` (`k ≥ 2`). -/
theorem hasWidth_pred_of_all_split {G : Type} (g : GroupStruct G) {k : Nat} (hk : 2 ≤ k)
    (rep : WidthRep g k)
    (hsplit : ∀ i : Int, FactorSplits g hk (rep.f i)) :
    ∃ rep' : WidthRep g (k - 1), ∀ x L R, SupportedIn x L R →
      evalRep g rep x L R = evalRep g rep' x L R := by
  let extRight (w : Fin (k - 1) → Bool) : Fin k → Bool :=
    fun r => if h : r.val < k - 1 then w ⟨r.val, h⟩ else false
  let extLeft (w : Fin (k - 1) → Bool) : Fin k → Bool :=
    fun r => if h : r.val = 0 then false else w ⟨r.val - 1, by have := r.isLt; omega⟩
  let pref (i : Int) (w : Fin (k - 1) → Bool) : G :=
    g.mul (rep.f i (extRight w)) (g.inv (rep.f i (extLeft (fun r => if h : r.val + 1 < k - 1 then w ⟨r.val + 1, h⟩ else false))))
  let suff (i : Int) (w : Fin (k - 1) → Bool) : G :=
    rep.f i (extLeft w)
  have hpref_norm : ∀ i, pref i (allFalse (k - 1)) = g.one := by
    intro i
    have h1 : extRight (allFalse (k - 1)) = allFalse k := by
      funext r; simp only [extRight, allFalse]; split <;> rfl
    have h2 : extLeft (fun r => if h : r.val + 1 < k - 1 then allFalse (k - 1) ⟨r.val + 1, h⟩ else false) = allFalse k := by
      funext r; simp only [extLeft, allFalse]; split <;> (try rfl); split <;> rfl
    simp only [pref, h1, h2, rep.norm, group_inv_one, g.one_mul]
  have hsuff_norm : ∀ i, suff i (allFalse (k - 1)) = g.one := by
    intro i
    have h1 : extLeft (allFalse (k - 1)) = allFalse k := by
      funext r; simp only [extLeft, allFalse]; split <;> rfl
    simp only [suff, h1, rep.norm]
  have hfactor_eq : ∀ i x, rep.f i (windowOf k x i) =
      g.mul (pref i (windowOf (k - 1) x i)) (suff i (windowOf (k - 1) x (i + 1))) := by
    intro i x
    let a := x i
    let b := x (i + ((k - 1 : Nat) : Int))
    let u : Fin (k - 2) → Bool := fun r => x (i + ((r.val + 1 : Nat) : Int))
    have hwin : windowOf k x i = mkWin hk a b u := by
      funext r; have hr := r.isLt; simp only [windowOf, mkWin, a, b, u]
      by_cases h0 : r.val = 0
      · simp only [h0, dite_true, Int.ofNat_zero, Int.add_zero]
      · simp only [h0, dite_false]
        by_cases h1 : r.val = k - 1
        · simp only [h1, dite_true]
        · simp only [h1, dite_false, show r.val - 1 + 1 = r.val by omega]
    have hL : extRight (windowOf (k - 1) x i) = mkWin hk a false u := by
      funext r; have hr := r.isLt; simp only [extRight, windowOf, mkWin, a, u]
      by_cases h0 : r.val = 0
      · simp only [h0, show 0 < k - 1 by omega, dite_true, Int.ofNat_zero, Int.add_zero]
      · simp only [h0, dite_false]
        by_cases h1 : r.val = k - 1
        · simp only [h1, show ¬(k - 1 < k - 1) by omega, dite_false, dite_true]
        · simp only [h1, show r.val < k - 1 by omega, dite_false, dite_true, show r.val - 1 + 1 = r.val by omega]
    have hM : extLeft (fun r => if h : r.val + 1 < k - 1 then windowOf (k - 1) x i ⟨r.val + 1, h⟩ else false) =
        mkWin hk false false u := by
      funext r; have hr := r.isLt; simp only [extLeft, windowOf, mkWin, u]
      by_cases h0 : r.val = 0
      · simp only [h0, dite_true]
      · simp only [h0, dite_false]
        by_cases h1 : r.val = k - 1
        · simp only [h1, show ¬(k - 1 - 1 + 1 < k - 1) by omega, dite_false, dite_true]
        · simp only [h1, show r.val - 1 + 1 < k - 1 by omega, dite_false, dite_true]
    have hR : extLeft (windowOf (k - 1) x (i + 1)) = mkWin hk false b u := by
      funext r; have hr := r.isLt; simp only [extLeft, windowOf, mkWin, b, u]
      by_cases h0 : r.val = 0
      · simp only [h0, dite_true]
      · simp only [h0, dite_false]
        by_cases h1 : r.val = k - 1
        · simp only [h1, dite_true, show i + 1 + ((k - 1 - 1 : Nat) : Int) = i + ((k - 1 : Nat) : Int) by omega]
        · simp only [h1, dite_false, show i + 1 + ((r.val - 1 : Nat) : Int) = i + ((r.val - 1 + 1 : Nat) : Int) by omega]
    rw [hwin, hsplit i a b u]
    simp only [pref, suff, hL, hM, hR]
  let rep' : WidthRep g (k - 1) := {
    f := fun i w => g.mul (suff (i - 1) w) (pref i w)
    norm := fun i => by rw [hsuff_norm, hpref_norm, g.one_mul]
  }
  refine ⟨rep', fun x L R hs => ?_⟩
  have hLR := hs.1
  let A : Int := L - (k : Int)
  let N : Nat := (R + 1 - A).toNat
  rw [evalRep_eq_intProd g rep hs A N (by omega) (by omega),
      evalRep_eq_intProd g rep' hs A N (by omega) (by omega)]
  have htele : ∀ (S : Int) (m : Nat),
      g.mul (suff (S - 1) (windowOf (k - 1) x S))
            (intProd g (fun i => g.mul (pref i (windowOf (k - 1) x i)) (suff i (windowOf (k - 1) x (i + 1)))) S m) =
      g.mul (intProd g (fun i => g.mul (suff (i - 1) (windowOf (k - 1) x i)) (pref i (windowOf (k - 1) x i))) S m)
            (suff (S + (m : Int) - 1) (windowOf (k - 1) x (S + (m : Int)))) := by
    intro S m
    induction m generalizing S with
    | zero =>
      simp only [intProd, Int.ofNat_zero, Int.add_zero, g.mul_one, g.one_mul]
    | succ m' ih =>
      simp only [intProd]
      have hsub : S + 1 - 1 = S := by omega
      have hstep := ih (S + 1)
      rw [hsub, show S + 1 + (m' : Int) = S + ((m' + 1 : Nat) : Int) by omega] at hstep
      rw [← g.mul_assoc, ← g.mul_assoc, g.mul_assoc (g.mul (suff (S - 1) _) (pref S _)), hstep, ← g.mul_assoc]
  have hleft_one : suff (A - 1) (windowOf (k - 1) x A) = g.one := by
    have hw : windowOf (k - 1) x A = allFalse (k - 1) := by
      funext r; exact hs.2 (A + (r.val : Int)) (by omega)
    rw [hw, hsuff_norm]
  have hright_one : suff (A + (N : Int) - 1) (windowOf (k - 1) x (A + (N : Int))) = g.one := by
    have hw : windowOf (k - 1) x (A + (N : Int)) = allFalse (k - 1) := by
      funext r; exact hs.2 (A + (N : Int) + (r.val : Int)) (by omega)
    rw [hw, hsuff_norm]
  have h0 := htele A N
  rw [hleft_one, hright_one, g.one_mul, g.mul_one] at h0
  rw [← h0]
  apply intProd_congr
  intro i _ _
  exact hfactor_eq i x

/-! ## Upper Bound: `HasWidth g V k → HasWidth g (V ∘ rule30Step) (k + 2)` -/

/-- If `V` has width `k`, then `V ∘ rule30Step` has width `k + 2`. -/
theorem hasWidth_comp_rule30Step {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G} {k : Nat}
    (hw : HasWidth g V k) : HasWidth g (fun x => V (rule30Step x)) (k + 2) := by
  obtain ⟨rep, hrep⟩ := hw
  let stepWin (w : Fin (k + 2) → Bool) : Fin k → Bool :=
    fun r => xor (w ⟨r.val, by omega⟩) (w ⟨r.val + 1, by omega⟩ || w ⟨r.val + 2, by omega⟩)
  let rep' : WidthRep g (k + 2) := {
    f := fun i w => rep.f (i + 1) (stepWin w)
    norm := fun i => by
      have h0 : stepWin (allFalse (k + 2)) = allFalse k := by funext r; rfl
      rw [h0, rep.norm]
  }
  refine ⟨rep', fun x L R hs => ?_⟩
  have hLR := hs.1
  dsimp only
  rw [hrep (rule30Step x) (L - 1) (R + 1) (supportedIn_rule30Step hs)]
  have hshift : ∀ (S : Int) (m : Nat),
      intProd g (fun i => rep.f (i + 1) (stepWin (windowOf (k + 2) x i))) S m =
      intProd g (fun i => rep.f i (windowOf k (rule30Step x) i)) (S + 1) m := by
    intro S m
    induction m generalizing S with
    | zero => rfl
    | succ m' ih =>
      simp only [intProd]
      have hwin : stepWin (windowOf (k + 2) x S) = windowOf k (rule30Step x) (S + 1) := by
        funext r
        simp only [stepWin, windowOf, rule30Step]
        rw [show S + 1 + (r.val : Int) - 1 = S + (r.val : Int) by omega,
            show S + 1 + (r.val : Int) = S + ((r.val + 1 : Nat) : Int) by omega,
            show S + ((r.val + 1 : Nat) : Int) + 1 = S + ((r.val + 2 : Nat) : Int) by omega]
      rw [hwin, ih (S + 1)]
  unfold evalRep
  have h1 : evalRep g rep (rule30Step x) (L - 1) (R + 1) =
      intProd g (fun i => rep.f i (windowOf k (rule30Step x) i)) (L - ((k + 2 : Nat) : Int) + 1)
        ((R - (L - ((k + 2 : Nat) : Int))).toNat) := by
    exact evalRep_eq_intProd g rep (supportedIn_rule30Step hs)
      (L - ((k + 2 : Nat) : Int) + 1) ((R - (L - ((k + 2 : Nat) : Int))).toNat) (by omega) (by omega)
  unfold evalRep at h1
  rw [h1, ← hshift]

/-! ## Lower Bound for `k ≥ 2`: `k → k + 2` -/

/-- Build a finite-support preimage row `x` whose `rule30Step x` agrees with `u` on `[i+1, i+k-2]`,
with `x(i+k-1) = false` and `x` supported in `[i, i+k-2]`. -/
private theorem exists_interior_preimage {k : Nat} (hk : 2 ≤ k) (i : Int) (u : Fin (k - 2) → Bool) :
    ∃ x : Int → Bool,
      SupportedIn x i (i + ((k - 1 : Nat) : Int)) ∧
      (∀ r : Fin (k - 2), rule30Step x (i + ((r.val + 1 : Nat) : Int)) = u r) := by
  -- Construct `x` from right to left (`j = k - 2` down to `1`) by left permutivity of Rule 30
  have hbuild : ∀ (m : Nat) (hm : m ≤ k - 2),
      ∃ x : Int → Bool,
        SupportedIn x (i + ((k - 2 - m : Nat) : Int)) (i + ((k - 1 : Nat) : Int)) ∧
        ∀ r : Fin (k - 2), k - 2 - m ≤ r.val → rule30Step x (i + ((r.val + 1 : Nat) : Int)) = u r := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => false, ⟨by omega, fun _ _ => rfl⟩, fun r hr => by omega⟩
    | succ m' ih =>
      obtain ⟨x, hx_supp, hx_eq⟩ := ih (by omega)
      let idx : Nat := k - 2 - (m' + 1)
      let p : Int := i + (idx : Int)
      let target : Bool := u ⟨idx, by omega⟩
      let val : Bool := xor target (x (p + 1) || x (p + 2))
      let x' : Int → Bool := setAt x p val
      refine ⟨x', ?_, ?_⟩
      · refine ⟨by omega, fun z hz => ?_⟩
        simp only [x', setAt, show z ≠ p by omega, ite_false]
        exact hx_supp.2 z (by omega)
      · intro r hr
        by_cases hgt : k - 2 - m' ≤ r.val
        · have hne1 : i + ((r.val + 1 : Nat) : Int) - 1 ≠ p := by omega
          have hne2 : i + ((r.val + 1 : Nat) : Int) ≠ p := by omega
          have hne3 : i + ((r.val + 1 : Nat) : Int) + 1 ≠ p := by omega
          have hstep : rule30Step x' (i + ((r.val + 1 : Nat) : Int)) =
              rule30Step x (i + ((r.val + 1 : Nat) : Int)) := by
            simp only [rule30Step, x', setAt, hne1, hne2, hne3, ite_false]
          rw [hstep]; exact hx_eq r hgt
        · have hreq : r.val = idx := by omega
          have hsite : i + ((r.val + 1 : Nat) : Int) = p + 1 := by omega
          rw [hsite]
          simp only [rule30Step, x', setAt, show p + 1 - 1 = p by omega, ite_true,
            show p + 1 ≠ p by omega, show p + 1 + 1 ≠ p by omega, ite_false]
          have hru : u r = target := by
            simp only [target]; congr 1; exact Fin.ext hreq
          rw [hru, show p + 1 + 1 = p + 2 by omega]
          simp only [val]
          cases target <;> cases (x (p + 1) || x (p + 2)) <;> rfl
  obtain ⟨x, hx_supp, hx_eq⟩ := hbuild (k - 2) (Nat.le_refl _)
  rw [Nat.sub_self, Int.ofNat_zero, Int.add_zero] at hx_supp
  exact ⟨x, hx_supp, fun r => hx_eq r (by omega)⟩

private theorem width_lower_ge2 {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G} {k : Nat}
    (hk : 2 ≤ k) (hw : HasWidth g V k) (hmin : ¬ HasWidth g V (k - 1)) :
    ¬ HasWidth g (fun x => V (rule30Step x)) (k + 1) := by
  intro hw_next
  obtain ⟨rep, hrep⟩ := hw
  -- Some factor `rep.f i` must fail `FactorSplits`
  have hnot_all : ¬ (∀ i : Int, FactorSplits g hk (rep.f i)) := by
    intro hall
    obtain ⟨rep', hrep'⟩ := hasWidth_pred_of_all_split g hk rep hall
    exact hmin ⟨rep', fun x L R hs => by rw [hrep x L R hs, hrep' x L R hs]⟩
  have hex : ∃ i : Int, ∃ u : Fin (k - 2) → Bool,
      g.mul (g.inv (rep.f i (mkWin hk false false u))) (rep.f i (mkWin hk false true u)) ≠
      g.mul (g.inv (rep.f i (mkWin hk true false u))) (rep.f i (mkWin hk true true u)) :=
    Classical.byContradiction fun hno =>
      hnot_all fun i => (factorSplits_iff_rightChange g hk (rep.f i)).mpr fun u =>
        Classical.byContradiction fun hne => hno ⟨i, u, hne⟩
  obtain ⟨i, u, hfail⟩ := hex
  obtain ⟨x, hx_supp, hx_int⟩ := exists_interior_preimage hk i u
  -- Vary `a` at `i - 1` and `b` at `i + k` (distance `k + 1`)
  have hrc_eq := rightChange_indep_of_hasWidth g hw_next x ⟨i, i + ((k - 1 : Nat) : Int), hx_supp⟩
    (i - 1) (i + (k : Int)) (by omega)
  let xab (a b : Bool) : Int → Bool := setAt (setAt x (i - 1) a) (i + (k : Int)) b
  let Tab (a b : Bool) : Int → Bool := rule30Step (xab a b)
  let L : Int := i - 2
  let R : Int := i + (k : Int) + 2
  have hTab_supp : ∀ a b, SupportedIn (Tab a b) L R := fun a b => by
    have hs : SupportedIn (xab a b) (i - 1) (i + (k : Int) + 1) :=
      ⟨by omega, fun z hz => by
        simp only [xab, setAt, show z ≠ i + (k : Int) by omega, show z ≠ i - 1 by omega, ite_false]
        exact hx_supp.2 z (by omega)⟩
    have hst := supportedIn_rule30Step hs
    exact ⟨by omega, fun z hz => hst.2 z (by omega)⟩
  -- Split `evalRep g rep (Tab a b) L R` into `< i`, `= i`, and `> i`
  let A : Int := L - (k : Int)
  let nL : Nat := (i - A).toNat
  let nR : Nat := (R - (i + 1)).toNat
  have hsplit : ∀ a b, V (Tab a b) =
      g.mul (intProd g (fun m => rep.f m (windowOf k (Tab a b) m)) A nL)
            (g.mul (rep.f i (windowOf k (Tab a b) i))
                   (intProd g (fun m => rep.f m (windowOf k (Tab a b) m)) (i + 1) nR)) := by
    intro a b
    rw [hrep (Tab a b) L R (hTab_supp a b)]
    unfold evalRep
    have hN : (R - A).toNat = nL + (1 + nR) := by omega
    have hA_add : A + (nL : Int) = i := by omega
    change intProd g _ A (R - A).toNat = _
    rw [hN, intProd_add, hA_add, intProd_add]
    simp only [intProd, g.mul_one, Int.ofNat_one]
  -- Left product (`m < i`) does not depend on `b` (since `m + r ≤ i + k - 2 < i + k - 1`)
  have hL_indep_b : ∀ a,
      intProd g (fun m => rep.f m (windowOf k (Tab a false) m)) A nL =
      intProd g (fun m => rep.f m (windowOf k (Tab a true) m)) A nL := by
    intro a; apply intProd_congr; intro m _ hm
    congr 1; funext r; simp only [windowOf, Tab, rule30Step, xab, setAt]
    have h1 : m + (r.val : Int) - 1 ≠ i + (k : Int) := by omega
    have h2 : m + (r.val : Int) ≠ i + (k : Int) := by omega
    have h3 : m + (r.val : Int) + 1 ≠ i + (k : Int) := by omega
    simp [h1, h2, h3]
  -- Right product (`m > i`) does not depend on `a` (since `m + r ≥ i + 1 > i`)
  have hR_indep_a : ∀ b,
      intProd g (fun m => rep.f m (windowOf k (Tab false b) m)) (i + 1) nR =
      intProd g (fun m => rep.f m (windowOf k (Tab true b) m)) (i + 1) nR := by
    intro b; apply intProd_congr; intro m hm _
    congr 1; funext r; simp only [windowOf, Tab, rule30Step, xab, setAt]
    have h1 : m + (r.val : Int) - 1 ≠ i - 1 := by omega
    have h2 : m + (r.val : Int) ≠ i - 1 := by omega
    have h3 : m + (r.val : Int) + 1 ≠ i - 1 := by omega
    simp [h1, h2, h3]
  -- Middle window at `i` is `mkWin hk (xor a cL) (xor cR b) u`
  let cL : Bool := x i || x (i + 1)
  let cR : Bool := x (i + ((k - 2 : Nat) : Int))
  have hmid : ∀ a b, windowOf k (Tab a b) i = mkWin hk (xor a cL) (xor cR b) u := by
    intro a b; funext r
    simp only [windowOf, Tab, rule30Step, mkWin, xab, setAt]
    by_cases h0 : r.val = 0
    · simp only [h0, dite_true, Int.ofNat_zero, Int.add_zero]
      have hne1 : i - 1 ≠ i + (k : Int) := by omega
      have hne2 : i ≠ i + (k : Int) := by omega
      have hne3 : i + 1 ≠ i + (k : Int) := by omega
      have hne4 : i ≠ i - 1 := by omega
      have hne5 : i + 1 ≠ i - 1 := by omega
      simp [hne1, hne2, hne3, hne4, hne5, cL]
    · simp only [h0, dite_false]
      by_cases h1 : r.val = k - 1
      · simp only [h1, dite_true]
        have hpos1 : i + ((k - 1 : Nat) : Int) - 1 = i + ((k - 2 : Nat) : Int) := by omega
        have hpos2 : i + ((k - 1 : Nat) : Int) + 1 = i + (k : Int) := by omega
        have hx0 : x (i + ((k - 1 : Nat) : Int)) = false := hx_supp.2 _ (by omega)
        rw [hpos1, hpos2]
        simp [show i + ((k - 2 : Nat) : Int) ≠ i + (k : Int) by omega,
              show i + ((k - 2 : Nat) : Int) ≠ i - 1 by omega,
              show i + ((k - 1 : Nat) : Int) ≠ i + (k : Int) by omega,
              show i + ((k - 1 : Nat) : Int) ≠ i - 1 by omega,
              hx0, cR]
      · simp only [h1, dite_false]
        have hne1 : i + (r.val : Int) - 1 ≠ i + (k : Int) := by omega
        have hne2 : i + (r.val : Int) - 1 ≠ i - 1 := by omega
        have hne3 : i + (r.val : Int) ≠ i + (k : Int) := by omega
        have hne4 : i + (r.val : Int) ≠ i - 1 := by omega
        have hne5 : i + (r.val : Int) + 1 ≠ i + (k : Int) := by omega
        have hne6 : i + (r.val : Int) + 1 ≠ i - 1 := by omega
        simp only [hne1, hne2, hne3, hne4, hne5, hne6, ite_false]
        have hr := hx_int ⟨r.val - 1, by omega⟩
        simpa [rule30Step, show r.val - 1 + 1 = r.val by omega] using hr
  -- Cancel left and right products from `hrc_eq`
  unfold rightChange at hrc_eq
  change g.mul (g.inv (V (Tab false false))) (V (Tab false true)) =
         g.mul (g.inv (V (Tab true false))) (V (Tab true true)) at hrc_eq
  rw [hsplit false false, hsplit false true, hsplit true false, hsplit true true] at hrc_eq
  rw [hL_indep_b false, hL_indep_b true, hR_indep_a false, hR_indep_a true] at hrc_eq
  rw [group_inv_mul, group_inv_mul, group_inv_mul, group_inv_mul] at hrc_eq
  simp only [g.mul_assoc] at hrc_eq
  rw [← g.mul_assoc (g.inv (intProd g _ A nL)), g.inv_mul_cancel, g.one_mul] at hrc_eq
  rw [← g.mul_assoc (g.inv (intProd g _ A nL)), g.inv_mul_cancel, g.one_mul] at hrc_eq
  have hmid_eq := g.toCancellativeMonoid.mul_left_cancel _ _ _ hrc_eq
  change g.mul (g.inv (rep.f i (windowOf k (Tab false false) i)))
               (g.mul (rep.f i (windowOf k (Tab false true) i)) (intProd g _ (i + 1) nR)) =
         g.mul (g.inv (rep.f i (windowOf k (Tab true false) i)))
               (g.mul (rep.f i (windowOf k (Tab true true) i)) (intProd g _ (i + 1) nR)) at hmid_eq
  rw [← g.mul_assoc, ← g.mul_assoc] at hmid_eq
  have hmid_eq2 := g.toCancellativeMonoid.mul_right_cancel _ _ _ hmid_eq
  change g.mul (g.inv (rep.f i (windowOf k (Tab false false) i))) (rep.f i (windowOf k (Tab false true) i)) =
         g.mul (g.inv (rep.f i (windowOf k (Tab true false) i))) (rep.f i (windowOf k (Tab true true) i)) at hmid_eq2
  rw [hmid false false, hmid false true, hmid true false, hmid true true] at hmid_eq2
  -- Handle the 4 sign flips `(cL, cR) ∈ Bool × Bool`
  cases hcL : cL <;> cases hcR : cR <;>
    simp only [hcL, hcR, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at hmid_eq2
  · exact hfail hmid_eq2
  · have hinv := congrArg g.inv hmid_eq2
    rw [group_inv_mul, group_inv_mul, group_inv_inv, group_inv_inv] at hinv
    exact hfail hinv
  · exact hfail hmid_eq2.symm
  · have hinv := congrArg g.inv hmid_eq2
    rw [group_inv_mul, group_inv_mul, group_inv_inv, group_inv_inv] at hinv
    exact hfail hinv.symm

/-! ## Exact `k = 1` Case (Including Involution Exception `δ = 1`) -/

/-- The value of `V` on the row with one black cell at site `i`. -/
def singleCellVal {G : Type} (V : (Int → Bool) → G) (i : Int) : G :=
  V (setAt (fun _ => false) i true)

private theorem width1_singleCellVal {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G}
    (rep : WidthRep g 1) (hrep : ∀ x L R, SupportedIn x L R → V x = evalRep g rep x L R)
    (i : Int) :
    singleCellVal V i = rep.f i (fun _ => true) := by
  unfold singleCellVal
  have hs : SupportedIn (setAt (fun _ => false) i true) i (i + 1) :=
    ⟨by omega, fun z hz => by simp [setAt, show z ≠ i by omega]⟩
  rw [hrep _ i (i + 1) hs, evalRep_eq_intProd g rep hs i 1 (by omega) (by omega)]
  simp only [intProd, g.mul_one]
  congr 1; funext r
  simp [windowOf, setAt]

private theorem width1_step_not_width1 {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G}
    (hw1 : HasWidth g V 1) (hne0 : ¬ HasWidth g V 0) :
    ¬ HasWidth g (fun x => V (rule30Step x)) 1 := by
  intro hw_next
  obtain ⟨rep, hrep⟩ := hw1
  -- Some `i` has `rep.f i (fun _ => true) ≠ g.one`
  have hex : ∃ i : Int, rep.f i (fun _ => true) ≠ g.one :=
    Classical.byContradiction fun hno =>
      hne0 ((hasWidth_zero_iff g V).mpr fun x ⟨L, R, hs⟩ => by
        rw [hrep x L R hs]
        unfold evalRep
        apply intProd_ones; intro m _ _
        cases hxm : x m
        · have hw : windowOf 1 x m = allFalse 1 := by
            funext r; simp [windowOf, allFalse, hxm]
          rw [hw, rep.norm]
        · have hw : windowOf 1 x m = (fun _ => true) := by
            funext r; simp [windowOf, hxm]
          rw [hw]; exact Classical.byContradiction fun hne => hno ⟨m, hne⟩)
  obtain ⟨i, hgi_ne⟩ := hex
  -- Fix `x` with only site `i + 2` black, and vary `i` (`a`) and `i + 1` (`b`) (distance `1`)
  let x : Int → Bool := setAt (fun _ => false) (i + 2) true
  have hx_supp : HasFinSupp x := hasFinSupp_setAt hasFinSupp_allFalse (i + 2) true
  have hrc := rightChange_indep_of_hasWidth g hw_next x hx_supp i (i + 1) (by omega)
  let xab (a b : Bool) : Int → Bool := setAt (setAt x i a) (i + 1) b
  let Tab (a b : Bool) : Int → Bool := rule30Step (xab a b)
  have hTab_supp : ∀ a b, SupportedIn (Tab a b) (i - 1) (i + 4) := fun a b => by
    have hs : SupportedIn (xab a b) i (i + 3) :=
      ⟨by omega, fun z hz => by simp [xab, x, setAt, show z ≠ i + 1 by omega, show z ≠ i by omega, show z ≠ i + 2 by omega]⟩
    have hst := supportedIn_rule30Step hs
    exact ⟨by omega, fun z hz => hst.2 z (by omega)⟩
  let val (m : Int) (c : Bool) : G := if c then rep.f m (fun _ => true) else g.one
  have hfac : ∀ a b m, rep.f m (windowOf 1 (Tab a b) m) = val m (Tab a b m) := by
    intro a b m
    cases hc : Tab a b m
    · have hw : windowOf 1 (Tab a b) m = allFalse 1 := by
        funext r; have hr : r.val = 0 := Nat.lt_one_iff.mp r.isLt
        simp only [windowOf, allFalse, hr, Int.ofNat_zero, Int.add_zero, hc]
      rw [hw, rep.norm]; rfl
    · have hw : windowOf 1 (Tab a b) m = (fun _ => true) := by
        funext r; have hr : r.val = 0 := Nat.lt_one_iff.mp r.isLt
        simp only [windowOf, hr, Int.ofNat_zero, Int.add_zero, hc]
      rw [hw]; rfl
  have hV_eq : ∀ a b, V (Tab a b) =
      g.mul (val (i - 1) a)
        (g.mul (val i (a || b))
          (g.mul (val (i + 1) (!a))
            (g.mul (val (i + 2) (!b)) (val (i + 3) true)))) := by
    intro a b
    rw [hrep (Tab a b) (i - 1) (i + 4) (hTab_supp a b),
        evalRep_eq_intProd g rep (hTab_supp a b) (i - 1) 5 (by omega) (by omega)]
    simp only [intProd, g.mul_one, hfac]
    have htm1 : Tab a b (i - 1) = a := by
      simp [Tab, rule30Step, xab, x, setAt, show i - 1 - 1 ≠ i + 1 by omega, show i - 1 - 1 ≠ i by omega,
        show i - 1 - 1 ≠ i + 2 by omega, show i - 1 ≠ i + 1 by omega, show i - 1 ≠ i by omega,
        show i - 1 ≠ i + 2 by omega, show i - 1 + 1 = i by omega, show i ≠ i + 1 by omega]
    have ht0 : Tab a b i = (a || b) := by
      simp [Tab, rule30Step, xab, x, setAt, show i - 1 ≠ i + 1 by omega, show i - 1 ≠ i by omega,
        show i - 1 ≠ i + 2 by omega, show i ≠ i + 1 by omega]
    have ht1 : Tab a b (i + 1) = !a := by
      simp [Tab, rule30Step, xab, x, setAt, show i + 1 - 1 = i by omega, show i ≠ i + 1 by omega,
        show i + 1 + 1 = i + 2 by omega, show i + 2 ≠ i + 1 by omega, show i + 2 ≠ i by omega]
    have ht2 : Tab a b (i + 2) = !b := by
      simp [Tab, rule30Step, xab, x, setAt, show i + 2 - 1 = i + 1 by omega,
        show i + 2 ≠ i + 1 by omega, show i + 2 ≠ i by omega,
        show i + 2 + 1 ≠ i + 1 by omega, show i + 2 + 1 ≠ i by omega, show i + 2 + 1 ≠ i + 2 by omega]
    have ht3 : Tab a b (i + 3) = true := by
      simp [Tab, rule30Step, xab, x, setAt, show i + 3 - 1 = i + 2 by omega,
        show i + 2 ≠ i + 1 by omega, show i + 2 ≠ i by omega,
        show i + 3 ≠ i + 1 by omega, show i + 3 ≠ i by omega, show i + 3 ≠ i + 2 by omega,
        show i + 3 + 1 ≠ i + 1 by omega, show i + 3 + 1 ≠ i by omega, show i + 3 + 1 ≠ i + 2 by omega]
    rw [show i - 1 + 1 = i by omega, show i + 1 + 1 = i + 2 by omega, show i + 2 + 1 = i + 3 by omega,
        htm1, ht0, ht1, ht2, ht3]
  unfold rightChange at hrc
  change g.mul (g.inv (V (Tab false false))) (V (Tab false true)) =
         g.mul (g.inv (V (Tab true false))) (V (Tab true true)) at hrc
  rw [hV_eq false false, hV_eq false true, hV_eq true false, hV_eq true true] at hrc
  simp only [Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    val, ite_true, ite_false, g.one_mul] at hrc
  -- Simplify RHS: `(f_{i-1} * f_i * f_{i+2} * f_{i+3})⁻¹ * (f_{i-1} * f_i * f_{i+3}) = f_{i+3}⁻¹ * f_{i+2}⁻¹ * f_{i+3}`
  -- Simplify LHS: `(f_{i+1} * f_{i+2} * f_{i+3})⁻¹ * (f_i * f_{i+1} * f_{i+3}) = f_{i+3}⁻¹ * f_{i+2}⁻¹ * f_{i+1}⁻¹ * f_i * f_{i+1} * f_{i+3}`
  repeat rw [group_inv_mul] at hrc
  simp only [g.mul_assoc] at hrc
  -- Cancel `f_{i-1}` and `f_i` on RHS
  rw [← g.mul_assoc (g.inv (rep.f (i - 1) (fun _ => true))), g.inv_mul_cancel, g.one_mul,
      ← g.mul_assoc (g.inv (rep.f i (fun _ => true))), g.inv_mul_cancel, g.one_mul] at hrc
  -- Left-cancel `f_{i+3}⁻¹`, then `f_{i+2}⁻¹`
  have h1 := g.toCancellativeMonoid.mul_left_cancel (g.inv (rep.f (i + 3) (fun _ => true))) _ _ hrc
  have h2 := g.toCancellativeMonoid.mul_left_cancel (g.inv (rep.f (i + 2) (fun _ => true))) _ _ h1
  change g.mul (g.inv (rep.f (i + 1) (fun _ => true)))
               (g.mul (rep.f i (fun _ => true))
                      (g.mul (rep.f (i + 1) (fun _ => true)) (rep.f (i + 3) (fun _ => true)))) =
         rep.f (i + 3) (fun _ => true) at h2
  -- Right-cancel `f_{i+3}`
  have h3 : g.mul (g.mul (g.inv (rep.f (i + 1) (fun _ => true)))
                         (g.mul (rep.f i (fun _ => true)) (rep.f (i + 1) (fun _ => true))))
                  (rep.f (i + 3) (fun _ => true)) =
            g.mul g.one (rep.f (i + 3) (fun _ => true)) := by
    rw [g.one_mul]; simpa only [g.mul_assoc] using h2
  have h4 := g.toCancellativeMonoid.mul_right_cancel (rep.f (i + 3) (fun _ => true)) _ _ h3
  change g.mul (g.inv (rep.f (i + 1) (fun _ => true)))
               (g.mul (rep.f i (fun _ => true)) (rep.f (i + 1) (fun _ => true))) = g.one at h4
  -- Multiply on left by `f_{i+1}` and right-cancel `f_{i+1}` to get `f_i = 1`
  have h5 := congrArg (g.mul (rep.f (i + 1) (fun _ => true))) h4
  rw [← g.mul_assoc, g.mul_inv_cancel, g.one_mul, g.mul_one] at h5
  have h6 : g.mul (rep.f i (fun _ => true)) (rep.f (i + 1) (fun _ => true)) =
      g.mul g.one (rep.f (i + 1) (fun _ => true)) := by rw [g.one_mul]; exact h5
  exact hgi_ne (g.toCancellativeMonoid.mul_right_cancel _ _ _ h6)

private theorem width1_step_width2_iff {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G}
    (hw1 : HasWidth g V 1) :
    HasWidth g (fun x => V (rule30Step x)) 2 ↔
    ∀ i : Int, g.mul (singleCellVal V i) (singleCellVal V i) = g.one := by
  obtain ⟨rep, hrep⟩ := hw1
  constructor
  · intro hw2 i
    rw [width1_singleCellVal g rep hrep i]
    -- Test `(i - 1, i + 1)` on `allFalse` (distance `2`)
    have hrc := rightChange_indep_of_hasWidth g hw2 (fun _ => false) hasFinSupp_allFalse (i - 1) (i + 1) (by omega)
    let xab (a b : Bool) : Int → Bool := setAt (setAt (fun _ => false) (i - 1) a) (i + 1) b
    let Tab (a b : Bool) : Int → Bool := rule30Step (xab a b)
    have hTab_supp : ∀ a b, SupportedIn (Tab a b) (i - 2) (i + 3) := fun a b => by
      have hs : SupportedIn (xab a b) (i - 1) (i + 2) :=
        ⟨by omega, fun z hz => by simp [xab, setAt, show z ≠ i + 1 by omega, show z ≠ i - 1 by omega]⟩
      have hst := supportedIn_rule30Step hs
      exact ⟨by omega, fun z hz => hst.2 z (by omega)⟩
    let val (m : Int) (c : Bool) : G := if c then rep.f m (fun _ => true) else g.one
    have hfac : ∀ a b m, rep.f m (windowOf 1 (Tab a b) m) = val m (Tab a b m) := by
      intro a b m; cases hc : Tab a b m
      · have hw : windowOf 1 (Tab a b) m = allFalse 1 := by
          funext r; simp [windowOf, allFalse, hc]
        rw [hw, rep.norm]; rfl
      · have hw : windowOf 1 (Tab a b) m = (fun _ => true) := by
          funext r; simp [windowOf, hc]
        rw [hw]; rfl
    have hV_eq : ∀ a b, V (Tab a b) =
        g.mul (val (i - 2) a)
          (g.mul (val (i - 1) a)
            (g.mul (val i (xor a b))
              (g.mul (val (i + 1) b) (val (i + 2) b)))) := by
      intro a b
      rw [hrep (Tab a b) (i - 2) (i + 3) (hTab_supp a b),
          evalRep_eq_intProd g rep (hTab_supp a b) (i - 2) 5 (by omega) (by omega)]
      simp only [intProd, g.mul_one, hfac]
      have hm2 : Tab a b (i - 2) = a := by
        simp [Tab, rule30Step, xab, setAt, show i - 2 - 1 ≠ i + 1 by omega, show i - 2 - 1 ≠ i - 1 by omega,
          show i - 2 ≠ i + 1 by omega, show i - 2 ≠ i - 1 by omega, show i - 2 + 1 = i - 1 by omega,
          show i - 1 ≠ i + 1 by omega]
      have hm1 : Tab a b (i - 1) = a := by
        simp [Tab, rule30Step, xab, setAt, show i - 1 - 1 ≠ i + 1 by omega, show i - 1 - 1 ≠ i - 1 by omega,
          show i - 1 ≠ i + 1 by omega, show i - 1 + 1 = i by omega, show i ≠ i + 1 by omega, show i ≠ i - 1 by omega]
      have h0 : Tab a b i = xor a b := by
        simp [Tab, rule30Step, xab, setAt, show i - 1 ≠ i + 1 by omega, show i ≠ i + 1 by omega, show i ≠ i - 1 by omega]
      have h1 : Tab a b (i + 1) = b := by
        simp [Tab, rule30Step, xab, setAt, show i + 1 - 1 = i by omega, show i ≠ i + 1 by omega, show i ≠ i - 1 by omega,
          show i + 1 + 1 ≠ i + 1 by omega, show i + 1 + 1 ≠ i - 1 by omega]
      have h2 : Tab a b (i + 2) = b := by
        simp [Tab, rule30Step, xab, setAt, show i + 2 - 1 = i + 1 by omega, show i + 2 ≠ i + 1 by omega,
          show i + 2 ≠ i - 1 by omega, show i + 2 + 1 ≠ i + 1 by omega, show i + 2 + 1 ≠ i - 1 by omega]
      rw [show i - 2 + 1 = i - 1 by omega, show i - 1 + 1 = i by omega, show i + 1 + 1 = i + 2 by omega,
          hm2, hm1, h0, h1, h2]
    unfold rightChange at hrc
    change g.mul (g.inv (V (Tab false false))) (V (Tab false true)) =
           g.mul (g.inv (V (Tab true false))) (V (Tab true true)) at hrc
    rw [hV_eq false false, hV_eq false true, hV_eq true false, hV_eq true true] at hrc
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      val, ite_true, ite_false, g.one_mul, g.mul_one, group_inv_one] at hrc
    repeat rw [group_inv_mul] at hrc
    simp only [g.mul_assoc] at hrc
    rw [← g.mul_assoc (g.inv (rep.f (i - 2) (fun _ => true))), g.inv_mul_cancel, g.one_mul,
        ← g.mul_assoc (g.inv (rep.f (i - 1) (fun _ => true))), g.inv_mul_cancel, g.one_mul] at hrc
    -- Now `f_i * (f_{i+1} * f_{i+2}) = f_i⁻¹ * (f_{i+1} * f_{i+2})`
    have h1 := g.toCancellativeMonoid.mul_right_cancel
      (g.mul (rep.f (i + 1) (fun _ => true)) (rep.f (i + 2) (fun _ => true))) _ _ hrc
    change rep.f i (fun _ => true) = g.inv (rep.f i (fun _ => true)) at h1
    have h2 := congrArg (g.mul (rep.f i (fun _ => true))) h1
    rw [g.mul_inv_cancel] at h2
    exact h2
  · intro hinv
    -- Build width-3 representation of `V ∘ rule30Step` and show every factor splits (→ width 2)!
    let stepWin (w : Fin 3 → Bool) : Fin 1 → Bool :=
      fun _ => xor (w ⟨0, by decide⟩) (w ⟨1, by decide⟩ || w ⟨2, by decide⟩)
    let rep3 : WidthRep g 3 := {
      f := fun i w => rep.f (i + 1) (stepWin w)
      norm := fun i => by
        have h0 : stepWin (allFalse 3) = allFalse 1 := by funext r; rfl
        rw [h0, rep.norm]
    }
    have hrep3 : ∀ x L R, SupportedIn x L R → V (rule30Step x) = evalRep g rep3 x L R := by
      intro x L R hs
      rw [hrep (rule30Step x) (L - 1) (R + 1) (supportedIn_rule30Step hs)]
      have hshift : ∀ (S : Int) (m : Nat),
          intProd g (fun i => rep.f (i + 1) (stepWin (windowOf 3 x i))) S m =
          intProd g (fun i => rep.f i (windowOf 1 (rule30Step x) i)) (S + 1) m := by
        intro S m; induction m generalizing S with
        | zero => rfl
        | succ m' ih =>
          simp only [intProd]
          have hwin : stepWin (windowOf 3 x S) = windowOf 1 (rule30Step x) (S + 1) := by
            funext r; have hr : r.val = 0 := by omega
            simp only [stepWin, windowOf, rule30Step, hr]
            rw [show S + 1 + ((0 : Nat) : Int) - 1 = S + ((0 : Nat) : Int) by omega,
                show S + 1 + ((0 : Nat) : Int) = S + ((1 : Nat) : Int) by omega,
                show S + ((1 : Nat) : Int) + 1 = S + ((2 : Nat) : Int) by omega]
          rw [hwin, ih (S + 1)]
      have h1 := evalRep_eq_intProd g rep (supportedIn_rule30Step hs)
        (L - ((3 : Nat) : Int) + 1) ((R - (L - ((3 : Nat) : Int))).toNat) (by omega) (by omega)
      rw [h1, ← hshift]; rfl
    have hsplit : ∀ i : Int, FactorSplits g (by omega : 2 ≤ 3) (rep3.f i) := by
      intro i
      rw [factorSplits_iff_rightChange]
      intro u
      have hsq : g.mul (rep.f (i + 1) (fun _ => true)) (rep.f (i + 1) (fun _ => true)) = g.one := by
        rw [← width1_singleCellVal g rep hrep (i + 1)]; exact hinv (i + 1)
      have hginv : g.inv (rep.f (i + 1) (fun _ => true)) = rep.f (i + 1) (fun _ => true) := by
        apply g.toCancellativeMonoid.mul_left_cancel (rep.f (i + 1) (fun _ => true))
        change g.mul (rep.f (i + 1) (fun _ => true)) (g.inv (rep.f (i + 1) (fun _ => true))) =
               g.mul (rep.f (i + 1) (fun _ => true)) (rep.f (i + 1) (fun _ => true))
        rw [g.mul_inv_cancel, hsq]
      have hwin_eq : ∀ a b, stepWin (mkWin (by omega : 2 ≤ 3) a b u) =
          (fun _ => xor a (u ⟨0, by decide⟩ || b)) := by
        intro a b; funext r; rfl
      simp only [rep3, hwin_eq]
      cases hu : u ⟨0, by decide⟩
      · simp only [Bool.false_or, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true]
        have hf0 : rep.f (i + 1) (fun _ => false) = g.one := rep.norm (i + 1)
        rw [hf0, group_inv_one, g.one_mul, g.mul_one, hginv]
      · simp only [Bool.true_or, Bool.false_xor, Bool.true_xor, Bool.not_true]
        rw [g.inv_mul_cancel, g.inv_mul_cancel]
    obtain ⟨rep2, hrep2⟩ := hasWidth_pred_of_all_split g (by omega : 2 ≤ 3) rep3 hsplit
    exact ⟨rep2, fun x L R hs => by dsimp only; rw [hrep3 x L R hs, hrep2 x L R hs]⟩

/-! ## Headline 1: Exact One-Step Width Growth -/

/-- If `V` has exact width `k ≥ 1`, then `V ∘ rule30Step` has exact width `2` when `k = 1` and every `singleCellVal V i` squares to `g.one`, and exact width `k + 2` otherwise. -/
theorem exact_width_growth_one_step {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G} {k : Nat}
    (hk : 1 ≤ k) (hexact : IsExactWidth g V k) :
    (k = 1 ∧ (∀ i : Int, g.mul (singleCellVal V i) (singleCellVal V i) = g.one) →
      IsExactWidth g (fun x => V (rule30Step x)) 2) ∧
    (¬(k = 1 ∧ (∀ i : Int, g.mul (singleCellVal V i) (singleCellVal V i) = g.one)) →
      IsExactWidth g (fun x => V (rule30Step x)) (k + 2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, hinv⟩
    refine ⟨(width1_step_width2_iff g hexact.1).mpr hinv, fun m hm => ?_⟩
    have hnot1 := width1_step_not_width1 g hexact.1 (hexact.2 0 (by omega))
    intro hwm
    exact hnot1 (hasWidth_mono_le g hwm (by omega))
  · intro hnot
    refine ⟨hasWidth_comp_rule30Step g hexact.1, fun m hm hwm => ?_⟩
    by_cases hk1 : k = 1
    · subst hk1
      have hnot2 : ¬ HasWidth g (fun x => V (rule30Step x)) 2 := by
        intro hw2; exact hnot ⟨rfl, (width1_step_width2_iff g hexact.1).mp hw2⟩
      exact hnot2 (hasWidth_mono_le g hwm (by omega))
    · have hk2 : 2 ≤ k := by omega
      have hnotk1 := width_lower_ge2 g hk2 hexact.1 (hexact.2 (k - 1) (by omega))
      exact hnotk1 (hasWidth_mono_le g hwm (by omega))

/-! ## Headline 2: Iterated Exact Width Growth (`w(V ∘ T^n) = k + 2n - δ`) -/

/-- If `V` has exact width `k ≥ 1` and `n ≥ 1`, then `V ∘ rule30Iter n` has exact width `k + 2 * n - 1` when `k = 1` and every `singleCellVal V i` squares to `g.one`, and exact width `k + 2 * n` otherwise. -/
theorem exact_width_growth_iterated {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G} {k : Nat}
    (hk : 1 ≤ k) (hexact : IsExactWidth g V k) (n : Nat) (hn : 1 ≤ n) :
    (k = 1 ∧ (∀ i : Int, g.mul (singleCellVal V i) (singleCellVal V i) = g.one) →
      IsExactWidth g (fun x => V (rule30Iter n x)) (k + 2 * n - 1)) ∧
    (¬(k = 1 ∧ (∀ i : Int, g.mul (singleCellVal V i) (singleCellVal V i) = g.one)) →
      IsExactWidth g (fun x => V (rule30Iter n x)) (k + 2 * n)) := by
  have hiter_ge2 : ∀ (W : (Int → Bool) → G) (w : Nat), 2 ≤ w → IsExactWidth g W w →
      ∀ r : Nat, IsExactWidth g (fun x => W (rule30Iter r x)) (w + 2 * r) := by
    intro W w hw hW r
    induction r with
    | zero => simpa [rule30Iter] using hW
    | succ r' ih =>
      have hstep := (exact_width_growth_one_step g (by omega) ih).2 (by intro h; omega)
      have heq : (fun x => W (rule30Iter (r' + 1) x)) = (fun x => (fun y => W (rule30Iter r' y)) (rule30Step x)) := by
        funext x; congr 1
        have hcomm : ∀ s y, rule30Iter (s + 1) y = rule30Iter s (rule30Step y) := by
          intro s y; induction s with
          | zero => rfl
          | succ s' ihs => change rule30Step (rule30Iter (s' + 1) y) = rule30Step (rule30Iter s' (rule30Step y)); rw [ihs]
        exact hcomm r' x
      rw [heq, show w + 2 * (r' + 1) = (w + 2 * r') + 2 by omega]
      exact hstep
  have hcomm1 : ∀ r x, rule30Iter (r + 1) x = rule30Step (rule30Iter r x) := fun _ _ => rfl
  have hcomm_fn : ∀ (r : Nat),
      (fun x => V (rule30Iter (r + 1) x)) = (fun x => (fun y => V (rule30Step y)) (rule30Iter r x)) := by
    intro r; funext x; rfl
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  rw [hcomm_fn r]
  refine ⟨?_, ?_⟩
  · intro hinv
    have h1 := (exact_width_growth_one_step g hk hexact).1 hinv
    have hr := hiter_ge2 (fun y => V (rule30Step y)) 2 (Nat.le_refl _) h1 r
    have hrew : k + 2 * (r + 1) - 1 = 2 + 2 * r := by omega
    rw [hrew]; exact hr
  · intro hnot
    have h1 := (exact_width_growth_one_step g hk hexact).2 hnot
    have hr := hiter_ge2 (fun y => V (rule30Step y)) (k + 2) (by omega) h1 r
    have hrew : k + 2 * (r + 1) = (k + 2) + 2 * r := by omega
    rw [hrew]; exact hr

/-! ## Headline 3: No Nontrivial Conserved Finite-Width Sequence -/

private theorem exists_exactWidth {G : Type} (g : GroupStruct G) {V : (Int → Bool) → G} {k : Nat}
    (hw : HasWidth g V k) : ∃ k' ≤ k, IsExactWidth g V k' := by
  induction k with
  | zero => exact ⟨0, Nat.le_refl _, hw, fun _ hm => by omega⟩
  | succ k' ih =>
    by_cases hprev : HasWidth g V k'
    · obtain ⟨w, hwk, hew⟩ := ih hprev
      exact ⟨w, by omega, hew⟩
    · refine ⟨k' + 1, Nat.le_refl _, hw, fun m hm hwm => ?_⟩
      exact hprev (hasWidth_mono_le g hwm (by omega))

/-- Let `m ≥ 1`. If every `V t` has some finite width and `V t x = V (t + 1) (rule30Iter m x)` for every `t` and every finitely supported `x`, then `V t x = g.one` for every `t` and every finitely supported `x`. -/
theorem no_nontrivial_conserved_finite_width_sequence
    {G : Type} (g : GroupStruct G) (m : Nat) (hm : 1 ≤ m)
    (V : Nat → (Int → Bool) → G)
    (hfin : ∀ t, ∃ k, HasWidth g (V t) k)
    (hcons : ∀ t x, HasFinSupp x → V t x = V (t + 1) (rule30Iter m x)) :
    ∀ t x, HasFinSupp x → V t x = g.one := by
  have hcons_n : ∀ n t x, HasFinSupp x → V t x = V (t + n) (rule30Iter (m * n) x) := by
    intro n
    induction n with
    | zero => intro t x _; simp [rule30Iter]
    | succ n' ih =>
      intro t x hx
      rw [ih t x hx, hcons (t + n') (rule30Iter (m * n') x) (hasFinSupp_rule30Iter _ hx)]
      have hadd : ∀ a b y, rule30Iter a (rule30Iter b y) = rule30Iter (b + a) y := by
        intro a b y; induction a with
        | zero => rfl
        | succ a' iha =>
          rw [Nat.add_succ]
          change rule30Step (rule30Iter a' (rule30Iter b y)) = rule30Step (rule30Iter (b + a') y)
          rw [iha]
      rw [hadd, ← Nat.mul_succ m n', show t + n' + 1 = t + (n' + 1) by omega]
  intro t
  rw [← hasWidth_zero_iff g (V t)]
  exact Classical.byContradiction fun hne0 => by
    obtain ⟨k, hwk⟩ := hfin t
    let n : Nat := k + 1
    obtain ⟨k_n, hwk_n⟩ := hfin (t + n)
    obtain ⟨w, _, hew⟩ := exists_exactWidth g hwk_n
    have hw_pos : 1 ≤ w := Classical.byContradiction fun hw0 => by
      have hw_eq : w = 0 := by omega
      subst hw_eq
      apply hne0
      rw [hasWidth_zero_iff]
      intro x hx
      rw [hcons_n n t x hx]
      exact (hasWidth_zero_iff g (V (t + n))).mp hew.1 _ (hasFinSupp_rule30Iter _ hx)
    have hmn : 1 ≤ m * n := Nat.mul_pos hm (by omega)
    have hgrowth := exact_width_growth_iterated g hw_pos hew (m * n) hmn
    have hsame : HasWidth g (fun x => V (t + n) (rule30Iter (m * n) x)) k := by
      obtain ⟨rep, hrep⟩ := hwk
      refine ⟨rep, fun x L R hs => ?_⟩
      dsimp only
      rw [← hcons_n n t x ⟨L, R, hs⟩, hrep x L R hs]
    have h2mn : k < w + 2 * (m * n) - 1 := by
      have hmn_ge : n ≤ m * n := Nat.le_mul_of_pos_left n hm
      omega
    by_cases hinv : w = 1 ∧ (∀ i : Int, g.mul (singleCellVal (V (t + n)) i) (singleCellVal (V (t + n)) i) = g.one)
    · exact (hgrowth.1 hinv).2 k h2mn hsame
    · exact (hgrowth.2 hinv).2 k (by omega) hsame

/-! ## Headline 4: All-Width Additive Ring Conservation Corollary -/

/-- A commutative `GroupStruct`. -/
structure AbelianGroup (A : Type) extends GroupStruct A where
  mul_comm : ∀ a b : A, mul a b = mul b a

/-- One Rule 30 step on the ring of length `N`. -/
def ringStep {N : Nat} (hN : 1 ≤ N) (r : Fin N → Bool) : Fin N → Bool :=
  fun i =>
    let l := r ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
    let c := r i
    let rt := r ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    xor l (c || rt)

/-- The window of length `k` at site `i` of the ring `r`. -/
def ringWindow {N : Nat} (hN : 1 ≤ N) (k : Nat) (r : Fin N → Bool) (i : Nat) : Fin k → Bool :=
  fun j => r ⟨(i + j.val) % N, Nat.mod_lt _ (by omega)⟩

/-- The product `h 0 * h 1 * ⋯ * h (n - 1)` in `A`. -/
def finSum {A : Type} (ag : AbelianGroup A) (h : Nat → A) : Nat → A
  | 0 => ag.one
  | m + 1 => ag.mul (finSum ag h m) (h m)

/-- The product, over the `N` sites of the ring `r`, of `d` on the window at that site. -/
def ringSum {A : Type} (ag : AbelianGroup A) {N : Nat} (hN : 1 ≤ N) (k : Nat)
    (d : (Fin k → Bool) → A) (r : Fin N → Bool) : A :=
  finSum ag (fun m => d (ringWindow hN k r m)) N

private theorem finSum_add {A : Type} (ag : AbelianGroup A) (h₁ h₂ : Nat → A) (n : Nat) :
    finSum ag (fun m => ag.mul (h₁ m) (h₂ m)) n = ag.mul (finSum ag h₁ n) (finSum ag h₂ n) := by
  induction n with
  | zero => simp only [finSum, ag.one_mul]
  | succ n' ih =>
    simp only [finSum, ih]
    calc
      ag.mul (ag.mul (finSum ag h₁ n') (finSum ag h₂ n')) (ag.mul (h₁ n') (h₂ n'))
        = ag.mul (finSum ag h₁ n') (ag.mul (ag.mul (finSum ag h₂ n') (h₁ n')) (h₂ n')) := by
          simp only [ag.mul_assoc]
      _ = ag.mul (finSum ag h₁ n') (ag.mul (ag.mul (h₁ n') (finSum ag h₂ n')) (h₂ n')) := by
          rw [ag.mul_comm (finSum ag h₂ n') (h₁ n')]
      _ = ag.mul (ag.mul (finSum ag h₁ n') (h₁ n')) (ag.mul (finSum ag h₂ n') (h₂ n')) := by
          simp only [ag.mul_assoc]

private theorem finSum_shift {A : Type} (ag : AbelianGroup A) {N : Nat} (_hN : 1 ≤ N) (h : Nat → A)
    (hper : ∀ m, h (m % N) = h m) :
    finSum ag (fun m => h (m + 1)) N = finSum ag h N := by
  have hshift : ∀ n, finSum ag (fun m => h (m + 1)) n =
      ag.mul (ag.inv (h 0)) (ag.mul (finSum ag h n) (h n)) := by
    intro n
    induction n with
    | zero => simp only [finSum, ag.one_mul, ag.inv_mul_cancel]
    | succ n' ih =>
      simp only [finSum]
      rw [ih, ag.mul_assoc, ag.mul_assoc]
  rw [hshift N]
  have hN0 : h N = h 0 := by rw [← hper N, Nat.mod_self]
  rw [hN0, ag.mul_comm (finSum ag h N) (h 0), ← ag.mul_assoc, ag.inv_mul_cancel, ag.one_mul]

/-- Shift-invariant splitting descent on periodic rings: if a normalized shift-invariant density `d`
has zero sum on all finite-support rows on `Int`, then its cyclic sum is `1` on EVERY finite ring! -/
private theorem shift_invariant_neutral_ringSum_one {A : Type} (ag : AbelianGroup A) :
    ∀ (k : Nat) (d : (Fin k → Bool) → A) (hd : d (allFalse k) = ag.one),
      (∀ x L R, SupportedIn x L R →
        evalRep ag.toGroupStruct { f := fun _ => d, norm := fun _ => hd } x L R = ag.one) →
      ∀ (N : Nat) (hN : 1 ≤ N) (r : Fin N → Bool), ringSum ag hN k d r = ag.one := by
  intro k
  induction k with
  | zero =>
    intro d hd _ N hN r
    unfold ringSum
    have hgo : ∀ m, finSum ag (fun i => d (ringWindow hN 0 r i)) m = ag.one := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih =>
        simp only [finSum, ih, ag.one_mul]
        have hw : ringWindow hN 0 r m' = allFalse 0 := by funext j; exact Fin.elim0 j
        rw [hw, hd]
    exact hgo N
  | succ k' ih =>
    intro d hd hzero N hN r
    by_cases hk0 : k' = 0
    · subst hk0
      have hd1 : d (fun _ => true) = ag.one := by
        let rep : WidthRep ag.toGroupStruct 1 := { f := fun _ => d, norm := fun _ => hd }
        have h0 := hzero (setAt (fun _ => false) 0 true) 0 1 ⟨by omega, fun z hz => by simp [setAt, show z ≠ 0 by omega]⟩
        have h1 : evalRep ag.toGroupStruct rep (setAt (fun _ => false) 0 true) 0 1 = d (fun _ => true) := by
          rw [evalRep_eq_intProd ag.toGroupStruct rep ⟨by omega, fun z hz => by simp [setAt, show z ≠ 0 by omega]⟩ 0 1 (by omega) (by omega)]
          simp only [intProd, ag.mul_one, rep]
          congr 1; funext j; simp [windowOf, setAt]
        exact h1.symm.trans h0
      unfold ringSum
      have hgo : ∀ m, finSum ag (fun i => d (ringWindow hN 1 r i)) m = ag.one := by
        intro m; induction m with
        | zero => rfl
        | succ m' ih' =>
          simp only [finSum, ih', ag.one_mul]
          cases hc : r ⟨(m' + 0) % N, Nat.mod_lt _ (by omega)⟩
          · have hw : ringWindow hN 1 r m' = allFalse 1 := by
              funext j; have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
              simp only [ringWindow, allFalse, hj]; exact hc
            rw [hw, hd]
          · have hw : ringWindow hN 1 r m' = (fun _ => true) := by
              funext j; have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
              simp only [ringWindow, hj]; exact hc
            rw [hw, hd1]
      exact hgo N
    · have hk2 : 2 ≤ k' + 1 := by omega
      let rep : WidthRep ag.toGroupStruct (k' + 1) := { f := fun _ => d, norm := fun _ => hd }
      have hsplit : FactorSplits ag.toGroupStruct hk2 d := by
        rw [factorSplits_iff_rightChange]
        intro u
        -- Build `x` with `u` on `[1, k'-1]` and `false` elsewhere; vary `0` and `k'`
        let x : Int → Bool := fun z =>
          if h : 1 ≤ z ∧ z < (k' : Int) then u ⟨(z - 1).toNat, by omega⟩ else false
        have hxs : ∀ a b, SupportedIn (setAt (setAt x 0 a) (k' : Int) b) 0 ((k' : Int) + 1) := fun a b =>
          ⟨by omega, fun z hz => by simp [setAt, x, show z ≠ (k' : Int) by omega, show z ≠ 0 by omega]; omega⟩
        -- Since `evalRep = 1` for all `a, b`, `rightChange = 1`!
        -- Split `evalRep` at `m < 0`, `m = 0`, `m > 0`
        let A : Int := -((k' + 1 : Nat) : Int)
        let nL : Nat := (0 - A).toNat
        let nR : Nat := ((k' : Int) + 1 - 1).toNat
        have hsp : ∀ a b,
            ag.mul (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 a) (k' : Int) b) m)) A nL)
              (ag.mul (d (mkWin hk2 a b u))
                (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 a) (k' : Int) b) m)) 1 nR)) =
            ag.one := by
          intro a b
          have hz := hzero _ 0 ((k' : Int) + 1) (hxs a b)
          rw [← hz]
          unfold evalRep
          have hN' : ((k' : Int) + 1 - A).toNat = nL + (1 + nR) := by omega
          have hA' : A + (nL : Int) = 0 := by omega
          change _ = intProd ag.toGroupStruct _ A ((k' : Int) + 1 - A).toNat
          rw [hN', intProd_add, hA', intProd_add]
          simp only [intProd, ag.mul_one, Int.ofNat_one, Int.zero_add]
          have hwin0 : windowOf (k' + 1) (setAt (setAt x 0 a) (k' : Int) b) 0 = mkWin hk2 a b u := by
            funext r; have hr := r.isLt; simp only [windowOf, mkWin, setAt, x, Int.zero_add, Nat.add_sub_cancel]
            by_cases h0 : r.val = 0
            · simp only [h0, dite_true, Int.ofNat_zero, show (0 : Int) ≠ (k' : Int) by omega, ite_false, ite_true]
            · simp only [h0, dite_false]
              by_cases h1 : r.val = k'
              · simp only [h1, dite_true, ite_true]
              · simp only [h1, dite_false, show ((r.val : Int) ≠ (k' : Int)) by omega,
                  show (r.val : Int) ≠ 0 by omega, ite_false]
                rw [dite_eq_left_of_eq_true (eq_true (show (1 : Int) ≤ (r.val : Int) ∧ (r.val : Int) < (k' : Int) by omega))]
                congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hwin0]
        have hL_eq : ∀ a,
            intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 a) (k' : Int) false) m)) A nL =
            intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 a) (k' : Int) true) m)) A nL := by
          intro a; apply intProd_congr; intro m _ hm
          congr 1; funext r; simp only [windowOf, setAt]
          have hne : m + (r.val : Int) ≠ (k' : Int) := by omega
          simp [hne]
        have hR_eq : ∀ b,
            intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 false) (k' : Int) b) m)) 1 nR =
            intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 true) (k' : Int) b) m)) 1 nR := by
          intro b; apply intProd_congr; intro m hm _
          congr 1; funext r; simp only [windowOf, setAt]
          have hne : m + (r.val : Int) ≠ 0 := by omega
          by_cases hmk : m + (r.val : Int) = (k' : Int) <;> simp [hmk, hne]
        -- Since `L(a) * d(a u b) * R(b) = 1`, we have `d(a u 0)⁻¹ * d(a u 1) = R(0) * R(1)⁻¹` (independent of `a`!)
        have hsolve : ∀ a,
            ag.mul (ag.inv (d (mkWin hk2 a false u))) (d (mkWin hk2 a true u)) =
            ag.mul (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 false) (k' : Int) false) m)) 1 nR)
                   (ag.inv (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 false) (k' : Int) true) m)) 1 nR)) := by
          intro a
          have h0 := hsp a false
          have h1 := hsp a true
          rw [hL_eq a] at h0
          have heq : ag.mul (d (mkWin hk2 a false u))
                            (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 a) (k' : Int) false) m)) 1 nR) =
                     ag.mul (d (mkWin hk2 a true u))
                            (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 a) (k' : Int) true) m)) 1 nR) := by
            apply ag.toCancellativeMonoid.mul_left_cancel
              (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 a) (k' : Int) true) m)) A nL)
            exact h0.trans h1.symm
          cases a
          · have h2 := congrArg (fun z => ag.mul (ag.inv (d (mkWin hk2 false false u)))
              (ag.mul z (ag.inv (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 false) (k' : Int) true) m)) 1 nR)))) heq
            simp only [ag.mul_assoc] at h2
            rw [← ag.mul_assoc (ag.inv (d (mkWin hk2 false false u))), ag.inv_mul_cancel, ag.one_mul] at h2
            rw [ag.mul_inv_cancel, ag.mul_one] at h2
            exact h2.symm
          · rw [← hR_eq false, ← hR_eq true] at heq
            have h2 := congrArg (fun z => ag.mul (ag.inv (d (mkWin hk2 true false u)))
              (ag.mul z (ag.inv (intProd ag.toGroupStruct (fun m => d (windowOf (k' + 1) (setAt (setAt x 0 false) (k' : Int) true) m)) 1 nR)))) heq
            simp only [ag.mul_assoc] at h2
            rw [← ag.mul_assoc (ag.inv (d (mkWin hk2 true false u))), ag.inv_mul_cancel, ag.one_mul] at h2
            rw [ag.mul_inv_cancel, ag.mul_one] at h2
            exact h2.symm
        rw [hsolve false, hsolve true]
      -- Construct shift-invariant `d' : (Fin k' → Bool) → A` via `pref`/`suff` merge!
      let extRight (w : Fin k' → Bool) : Fin (k' + 1) → Bool :=
        fun j => if h : j.val < k' then w ⟨j.val, h⟩ else false
      let extLeft (w : Fin k' → Bool) : Fin (k' + 1) → Bool :=
        fun j => if h : j.val = 0 then false else w ⟨j.val - 1, by have := j.isLt; omega⟩
      let pref (w : Fin k' → Bool) : A :=
        ag.mul (d (extRight w)) (ag.inv (d (extLeft (fun j => if h : j.val + 1 < k' then w ⟨j.val + 1, h⟩ else false))))
      let suff (w : Fin k' → Bool) : A := d (extLeft w)
      let d' (w : Fin k' → Bool) : A := ag.mul (suff w) (pref w)
      have hpref_norm : pref (allFalse k') = ag.one := by
        have h1 : extRight (allFalse k') = allFalse (k' + 1) := by funext j; simp only [extRight, allFalse]; split <;> rfl
        have h2 : extLeft (fun j => if h : j.val + 1 < k' then allFalse k' ⟨j.val + 1, h⟩ else false) = allFalse (k' + 1) := by
          funext j; simp only [extLeft, allFalse]; split <;> (try rfl); split <;> rfl
        simp only [pref, h1, h2, hd, group_inv_one, ag.one_mul]
      have hsuff_norm : suff (allFalse k') = ag.one := by
        have h1 : extLeft (allFalse k') = allFalse (k' + 1) := by funext j; simp only [extLeft, allFalse]; split <;> rfl
        simp only [suff, h1, hd]
      have hd'_norm : d' (allFalse k') = ag.one := by simp only [d', hsuff_norm, hpref_norm, ag.one_mul]
      have hring_fac : ∀ m, d (ringWindow hN (k' + 1) r m) =
          ag.mul (pref (ringWindow hN k' r m)) (suff (ringWindow hN k' r (m + 1))) := by
        intro m
        let a := r ⟨m % N, Nat.mod_lt _ (by omega)⟩
        let b := r ⟨(m + k') % N, Nat.mod_lt _ (by omega)⟩
        let u : Fin (k' + 1 - 2) → Bool := fun j => r ⟨(m + (j.val + 1)) % N, Nat.mod_lt _ (by omega)⟩
        have hwin : ringWindow hN (k' + 1) r m = mkWin hk2 a b u := by
          funext j; have hj := j.isLt; simp only [ringWindow, mkWin, a, b, u, Nat.add_sub_cancel]
          by_cases h0 : j.val = 0
          · simp only [h0, dite_true, Nat.add_zero]
          · simp only [h0, dite_false]
            by_cases h1 : j.val = k'
            · simp only [h1, dite_true]
            · simp only [h1, dite_false, show j.val - 1 + 1 = j.val by omega]
        have hL : extRight (ringWindow hN k' r m) = mkWin hk2 a false u := by
          funext j; have hj := j.isLt; simp only [extRight, ringWindow, mkWin, a, u, Nat.add_sub_cancel]
          by_cases h0 : j.val = 0
          · simp only [h0, show 0 < k' by omega, dite_true, Nat.add_zero]
          · simp only [h0, dite_false]
            by_cases h1 : j.val = k'
            · simp only [h1, show ¬(k' < k') by omega, dite_false, dite_true]
            · simp only [h1, show j.val < k' by omega, dite_false, dite_true, show j.val - 1 + 1 = j.val by omega]
        have hM : extLeft (fun j => if h : j.val + 1 < k' then ringWindow hN k' r m ⟨j.val + 1, h⟩ else false) =
            mkWin hk2 false false u := by
          funext j; have hj := j.isLt; simp only [extLeft, ringWindow, mkWin, u, Nat.add_sub_cancel]
          by_cases h0 : j.val = 0
          · simp only [h0, dite_true]
          · simp only [h0, dite_false]
            by_cases h1 : j.val = k'
            · simp only [h1, show ¬(k' - 1 + 1 < k') by omega, dite_false, dite_true]
            · simp only [h1, show j.val - 1 + 1 < k' by omega, dite_false, dite_true]
        have hR : extLeft (ringWindow hN k' r (m + 1)) = mkWin hk2 false b u := by
          funext j; have hj := j.isLt; simp only [extLeft, ringWindow, mkWin, b, u, Nat.add_sub_cancel]
          by_cases h0 : j.val = 0
          · simp only [h0, dite_true]
          · simp only [h0, dite_false]
            by_cases h1 : j.val = k'
            · simp only [h1, dite_true, show m + 1 + (k' - 1) = m + k' by omega]
            · simp only [h1, dite_false, show m + 1 + (j.val - 1) = m + (j.val - 1 + 1) by omega]
        rw [hwin, hsplit a b u]
        simp only [pref, suff, hL, hM, hR]
      have hring_eq : ringSum ag hN (k' + 1) d r = ringSum ag hN k' d' r := by
        unfold ringSum
        have h1 : finSum ag (fun m => d (ringWindow hN (k' + 1) r m)) N =
            ag.mul (finSum ag (fun m => pref (ringWindow hN k' r m)) N)
                   (finSum ag (fun m => suff (ringWindow hN k' r (m + 1))) N) := by
          have hfun : (fun m => d (ringWindow hN (k' + 1) r m)) =
              (fun m => ag.mul (pref (ringWindow hN k' r m)) (suff (ringWindow hN k' r (m + 1)))) :=
            funext hring_fac
          rw [hfun, finSum_add]
        have h2 : finSum ag (fun m => d' (ringWindow hN k' r m)) N =
            ag.mul (finSum ag (fun m => suff (ringWindow hN k' r m)) N)
                   (finSum ag (fun m => pref (ringWindow hN k' r m)) N) :=
          finSum_add ag (fun m => suff (ringWindow hN k' r m)) (fun m => pref (ringWindow hN k' r m)) N
        rw [h1, h2, ag.mul_comm]
        congr 1
        apply finSum_shift ag hN (fun m => suff (ringWindow hN k' r m))
        intro m; congr 1; funext j; simp only [ringWindow]
        congr 1; exact Fin.ext (by simp [Nat.add_mod])
      have hd'_zero : ∀ x L R, SupportedIn x L R →
          evalRep ag.toGroupStruct { f := fun _ => d', norm := fun _ => hd'_norm } x L R = ag.one := by
        intro x L R hs
        have hLR := hs.1
        have hfac_line : ∀ i : Int, d (windowOf (k' + 1) x i) =
            ag.mul (pref (windowOf k' x i)) (suff (windowOf k' x (i + 1))) := by
          intro i
          let a := x i; let b := x (i + (k' : Int))
          let u : Fin (k' + 1 - 2) → Bool := fun j => x (i + ((j.val + 1 : Nat) : Int))
          have hwin : windowOf (k' + 1) x i = mkWin hk2 a b u := by
            funext j; have hj := j.isLt; simp only [windowOf, mkWin, a, b, u, Nat.add_sub_cancel]
            by_cases h0 : j.val = 0
            · simp only [h0, dite_true, Int.ofNat_zero, Int.add_zero]
            · simp only [h0, dite_false]
              by_cases h1 : j.val = k'
              · simp only [h1, dite_true]
              · simp only [h1, dite_false, show j.val - 1 + 1 = j.val by omega]
          have hL : extRight (windowOf k' x i) = mkWin hk2 a false u := by
            funext j; have hj := j.isLt; simp only [extRight, windowOf, mkWin, a, u, Nat.add_sub_cancel]
            by_cases h0 : j.val = 0
            · simp only [h0, show 0 < k' by omega, dite_true, Int.ofNat_zero, Int.add_zero]
            · simp only [h0, dite_false]
              by_cases h1 : j.val = k'
              · simp only [h1, show ¬(k' < k') by omega, dite_false, dite_true]
              · simp only [h1, show j.val < k' by omega, dite_false, dite_true, show j.val - 1 + 1 = j.val by omega]
          have hM : extLeft (fun j => if h : j.val + 1 < k' then windowOf k' x i ⟨j.val + 1, h⟩ else false) =
              mkWin hk2 false false u := by
            funext j; have hj := j.isLt; simp only [extLeft, windowOf, mkWin, u, Nat.add_sub_cancel]
            by_cases h0 : j.val = 0
            · simp only [h0, dite_true]
            · simp only [h0, dite_false]
              by_cases h1 : j.val = k'
              · simp only [h1, show ¬(k' - 1 + 1 < k') by omega, dite_false, dite_true]
              · simp only [h1, show j.val - 1 + 1 < k' by omega, dite_false, dite_true]
          have hR : extLeft (windowOf k' x (i + 1)) = mkWin hk2 false b u := by
            funext j; have hj := j.isLt; simp only [extLeft, windowOf, mkWin, b, u, Nat.add_sub_cancel]
            by_cases h0 : j.val = 0
            · simp only [h0, dite_true]
            · simp only [h0, dite_false]
              by_cases h1 : j.val = k'
              · simp only [h1, dite_true, show i + 1 + ((k' - 1 : Nat) : Int) = i + (k' : Int) by omega]
              · simp only [h1, dite_false, show i + 1 + ((j.val - 1 : Nat) : Int) = i + ((j.val - 1 + 1 : Nat) : Int) by omega]
          rw [hwin, hsplit a b u]; simp only [pref, suff, hL, hM, hR]
        let A0 : Int := L - ((k' + 1 : Nat) : Int)
        let N0 : Nat := (R + 1 - A0).toNat
        have htele : ∀ (S : Int) (m : Nat),
            ag.mul (suff (windowOf k' x S))
              (intProd ag.toGroupStruct (fun i => ag.mul (pref (windowOf k' x i)) (suff (windowOf k' x (i + 1)))) S m) =
            ag.mul (intProd ag.toGroupStruct (fun i => d' (windowOf k' x i)) S m)
              (suff (windowOf k' x (S + (m : Int)))) := by
          intro S m; induction m generalizing S with
          | zero => simp only [intProd, Int.ofNat_zero, Int.add_zero, ag.mul_one, ag.one_mul]
          | succ m' ihm =>
            simp only [intProd, d']
            have hstep := ihm (S + 1)
            rw [show S + 1 + (m' : Int) = S + ((m' + 1 : Nat) : Int) by omega] at hstep
            rw [← ag.mul_assoc, ← ag.mul_assoc, ag.mul_assoc (ag.mul (suff (windowOf k' x S)) (pref (windowOf k' x S))),
                hstep, ← ag.mul_assoc]
        have hL1 : suff (windowOf k' x A0) = ag.one := by
          have hw : windowOf k' x A0 = allFalse k' := by funext j; have := j.isLt; exact hs.2 (A0 + (j.val : Int)) (by omega)
          rw [hw, hsuff_norm]
        have hR1 : suff (windowOf k' x (A0 + (N0 : Int))) = ag.one := by
          have hw : windowOf k' x (A0 + (N0 : Int)) = allFalse k' := by
            funext j; have := j.isLt; exact hs.2 (A0 + (N0 : Int) + (j.val : Int)) (by omega)
          rw [hw, hsuff_norm]
        have h0 := htele A0 N0
        rw [hL1, hR1, ag.one_mul, ag.mul_one] at h0
        have hz := hzero x L R hs
        rw [evalRep_eq_intProd ag.toGroupStruct { f := fun _ => d', norm := fun _ => hd'_norm } hs A0 N0 (by omega) (by omega),
            ← h0]
        rw [evalRep_eq_intProd ag.toGroupStruct rep hs A0 N0 (by omega) (by omega)] at hz
        rw [← hz]; apply intProd_congr; intro i _ _; exact (hfac_line i).symm
      rw [hring_eq]
      exact ih d' hd'_norm hd'_zero N hN r

/-- For an abelian group `A`, if the ring sum of the width-`k` density `d` is preserved by `ringStep` on every ring of length `N ≥ 1`, then `d' w = d w * (d (allFalse k))⁻¹` has product `ag.one` on every row supported in `[L, R)` and on every ring. -/
theorem additive_ring_conservation_constant_background {A : Type} (ag : AbelianGroup A)
    (k : Nat) (d : (Fin k → Bool) → A)
    (hcons_ring : ∀ (N : Nat) (hN : 1 ≤ N) (r : Fin N → Bool),
      ringSum ag hN k d r = ringSum ag hN k d (ringStep hN r)) :
    let d' : (Fin k → Bool) → A := fun w => ag.mul (d w) (ag.inv (d (allFalse k)))
    (∀ x L R, SupportedIn x L R →
      evalRep ag.toGroupStruct { f := fun _ => d', norm := fun _ => ag.mul_inv_cancel _ } x L R = ag.one) ∧
    (∀ (N : Nat) (hN : 1 ≤ N) (r : Fin N → Bool), ringSum ag hN k d' r = ag.one) := by
  let c0 : A := d (allFalse k)
  let d' : (Fin k → Bool) → A := fun w => ag.mul (d w) (ag.inv c0)
  have hd'_norm : d' (allFalse k) = ag.one := ag.mul_inv_cancel c0
  have hcons_ring' : ∀ (N : Nat) (hN : 1 ≤ N) (r : Fin N → Bool),
      ringSum ag hN k d' r = ringSum ag hN k d' (ringStep hN r) := by
    intro N hN r
    have hsplit : ∀ s : Fin N → Bool,
        ringSum ag hN k d' s =
        ag.mul (ringSum ag hN k d s) (finSum ag (fun _ => ag.inv c0) N) := fun s =>
      finSum_add ag (fun m => d (ringWindow hN k s m)) (fun _ => ag.inv c0) N
    rw [hsplit r, hsplit (ringStep hN r), hcons_ring N hN r]
  let rep' : WidthRep ag.toGroupStruct k := { f := fun _ => d', norm := fun _ => hd'_norm }
  have hcons_line : ∀ x L R, SupportedIn x L R →
      evalRep ag.toGroupStruct rep' x L R = evalRep ag.toGroupStruct rep' (rule30Step x) (L - 1) (R + 1) := by
    intro x L R hs
    have hLR := hs.1
    let B : Int := L - (k : Int) - 3
    let N : Nat := (R - L).toNat + 2 * k + 6
    have hN : 1 ≤ N := by omega
    let r : Fin N → Bool := fun j => x (B + (j.val : Int))
    have hr_step : ∀ j : Fin N, ringStep hN r j = rule30Step x (B + (j.val : Int)) := by
      intro j
      have hj := j.isLt
      simp only [ringStep, rule30Step, r]
      by_cases hj0 : j.val = 0
      · have h1 : (0 + N - 1) % N = N - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have h2 : (0 + 1) % N = 1 := by rw [Nat.mod_eq_of_lt (by omega)]
        simp only [hj0, h1, h2]
        rw [hs.2 (B + ((N - 1 : Nat) : Int)) (by omega), hs.2 (B + ((0 : Nat) : Int) - 1) (by omega),
            hs.2 (B + ((0 : Nat) : Int)) (by omega), hs.2 (B + ((1 : Nat) : Int)) (by omega),
            hs.2 (B + ((0 : Nat) : Int) + 1) (by omega)]
      · by_cases hjN : j.val = N - 1
        · have h1 : (N - 1 + N - 1) % N = N - 2 := by
            rw [show N - 1 + N - 1 = N + (N - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have h2 : (N - 1 + 1) % N = 0 := by rw [show N - 1 + 1 = N by omega, Nat.mod_self]
          simp only [hjN, h1, h2]
          rw [hs.2 (B + ((N - 2 : Nat) : Int)) (by omega), hs.2 (B + ((N - 1 : Nat) : Int) - 1) (by omega),
              hs.2 (B + ((N - 1 : Nat) : Int)) (by omega), hs.2 (B + ((0 : Nat) : Int)) (by omega),
              hs.2 (B + ((N - 1 : Nat) : Int) + 1) (by omega)]
        · have h1 : (j.val + N - 1) % N = j.val - 1 := by
            rw [show j.val + N - 1 = N + (j.val - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have h2 : (j.val + 1) % N = j.val + 1 := by rw [Nat.mod_eq_of_lt (by omega)]
          simp only [h1, h2]
          rw [show B + ((j.val - 1 : Nat) : Int) = B + (j.val : Int) - 1 by omega,
              show B + ((j.val + 1 : Nat) : Int) = B + (j.val : Int) + 1 by omega]
    have hmatch : ∀ (y : Int → Bool) (s : Fin N → Bool),
        SupportedIn y (L - 1) (R + 1) →
        (∀ j : Fin N, s j = y (B + (j.val : Int))) →
        intProd ag.toGroupStruct (fun i => d' (windowOf k y i)) B N = ringSum ag hN k d' s := by
      intro y s hys hsy
      have hwin_eq : ∀ m < N, windowOf k y (B + (m : Int)) = ringWindow hN k s m := by
        intro m hm; funext j
        have hj := j.isLt
        simp only [windowOf, ringWindow, hsy]
        by_cases hlt : m + j.val < N
        · rw [Nat.mod_eq_of_lt hlt,
              show B + (m : Int) + (j.val : Int) = B + ((m + j.val : Nat) : Int) by omega]
        · have hmod_lt : (m + j.val) % N < k := by
            have h1 : m + j.val - N < k := by omega
            have h2 : m + j.val = N + (m + j.val - N) := by omega
            rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact h1
          rw [hys.2 (B + (m : Int) + (j.val : Int)) (by omega),
              hys.2 (B + (((m + j.val) % N : Nat) : Int)) (by omega)]
      have hprod_go : ∀ n ≤ N,
          intProd ag.toGroupStruct (fun i => d' (windowOf k y i)) B n =
          finSum ag (fun m => d' (ringWindow hN k s m)) n := by
        intro n hn
        induction n with
        | zero => rfl
        | succ n' ih =>
          rw [intProd_add, ih (by omega)]
          simp only [intProd, ag.mul_one, finSum, hwin_eq n' (by omega)]
      exact hprod_go N (Nat.le_refl _)
    rw [evalRep_eq_intProd ag.toGroupStruct rep' hs B N (by omega) (by omega),
        evalRep_eq_intProd ag.toGroupStruct rep' (supportedIn_rule30Step hs) B N (by omega) (by omega)]
    rw [hmatch x r ⟨by omega, fun z hz => hs.2 z (by omega)⟩ (fun _ => rfl),
        hmatch (rule30Step x) (ringStep hN r) (supportedIn_rule30Step hs) hr_step]
    exact hcons_ring' N hN r
  letI : DecidablePred HasFinSupp := fun _ => Classical.propDecidable _
  let V : (Int → Bool) → A := fun x =>
    if h : HasFinSupp x then
      evalRep ag.toGroupStruct rep' x (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else ag.one
  have hV_eq : ∀ x L R, SupportedIn x L R → V x = evalRep ag.toGroupStruct rep' x L R := by
    intro x L R hs
    have hx : HasFinSupp x := ⟨L, R, hs⟩
    simp only [V, hx, dite_true]
    have hspec := Classical.choose_spec (Classical.choose_spec hx)
    have h1 := hspec.1
    have h2 := hs.1
    unfold evalRep
    exact intProd_indep ag.toGroupStruct (fun i => rep'.f i (windowOf k x i)) _ _ _ _
      (fun i hi => rep_factor_one_outside ag.toGroupStruct rep' hspec i (by omega))
      (fun i hi => rep_factor_one_outside ag.toGroupStruct rep' hs i (by omega))
  have hV_zero : ∀ x, HasFinSupp x → V x = ag.one :=
    no_nontrivial_conserved_finite_width_sequence ag.toGroupStruct 1 (Nat.le_refl _)
      (fun _ => V) (fun _ => ⟨k, rep', hV_eq⟩)
      (fun _ x hx => by
        obtain ⟨L, R, hs⟩ := hx
        change V x = V (rule30Step x)
        rw [hV_eq x L R hs, hV_eq (rule30Step x) (L - 1) (R + 1) (supportedIn_rule30Step hs)]
        exact hcons_line x L R hs) 0
  have heval_zero : ∀ x L R, SupportedIn x L R →
      evalRep ag.toGroupStruct rep' x L R = ag.one :=
    fun x L R hs => by rw [← hV_eq x L R hs]; exact hV_zero x ⟨L, R, hs⟩
  exact ⟨heval_zero, shift_invariant_neutral_ringSum_one ag k d' hd'_norm heval_zero⟩

end Ruliology.CellularAutomata.Rule30ProductWidth
