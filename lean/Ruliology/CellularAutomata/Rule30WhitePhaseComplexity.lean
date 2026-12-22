module

public import Ruliology.CellularAutomata.Rule30BerlekampMassey

/-!
# Simultaneous linear complexity on a white phase

Of any two distinct columns, one has complexity strictly above half the
prefix length infinitely often after each finite chain of XOR differences
with arbitrary positive lags. The choice of column is uniform in the chain.

For any eventually periodic column in the singleton Rule 30 orbit, a single
white phase forces both adjacent columns to attain linear complexity at least
floor(N/2) at the same arbitrarily large prefix lengths N. The phase
works after every finite deletion of samples. The result applies separately
to every positive multiple of a proposed period.

The proof uses Rule30Jen.periodic_column_unique and Rule30Jen.cell_left,
then the jump law and complement estimate from Rule30BerlekampMassey.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
open Rule30Jen Rule30BerlekampMassey

/-- Sample a stream at times T + r + p*k, with phase r relative to T. -/
def phase (f : Nat → Bool) (T p r : Nat) := fun k => f (T+r+p*k)

/-- A finite collection of eventually periodic phases has a common onset and period. -/
private theorem merge (f : Nat → Bool) (T p n : Nat) (h : ∀ r < n, EventuallyPeriodic (phase f T p r)) :
    ∃ q, 0 < q ∧ ∃ K, ∀ r < n, ∀ k ≥ K, phase f T p r (k+q) = phase f T p r k := by
  induction n with
  | zero => exact ⟨1,by decide,0,fun r hr => by omega⟩
  | succ n ih =>
    obtain ⟨q,hq,K,u⟩ := ih (fun r hr => h r (by omega))
    obtain ⟨V,d,hd,v⟩ := h n (by omega)
    refine ⟨q*d,Nat.mul_pos hq hd,K+V,fun r hr k hk => ?_⟩
    by_cases a : r=n
    · subst r
      have g (i : Nat) : phase f T p n (k+d*i) = phase f T p n k := by
        induction i with
        | zero => simp
        | succ i e => rw [Nat.mul_succ,← Nat.add_assoc,v _ (by omega),e]
      rw [Nat.mul_comm q d]; exact g q
    · have g (i : Nat) : phase f T p r (k+q*i) = phase f T p r k := by
        induction i with
        | zero => simp
        | succ i e => rw [Nat.mul_succ,← Nat.add_assoc,u r (by omega) _ (by omega),e]
      exact g d

/-- A nonperiodic tail has an aperiodic phase for every positive sampling stride. -/
private theorem split_phase (f : Nat → Bool) (T p : Nat) (hp : 0 < p) (h : ¬ EventuallyPeriodic f) :
    ∃ r < p, ¬ EventuallyPeriodic (phase f T p r) := by
  apply Classical.byContradiction
  intro hn
  have g (r : Nat) (hr : r < p) : EventuallyPeriodic (phase f T p r) :=
    Classical.byContradiction (fun u => hn ⟨r,hr,u⟩)
  obtain ⟨q,hq,K,e⟩ := merge f T p p g
  apply h
  refine ⟨T+p*K,p*q,Nat.mul_pos hp hq,fun t ht => ?_⟩
  let r := (t-T)%p
  let k := (t-T)/p
  have eq : T+r+p*k = t := by
    unfold r k
    rw [Nat.add_assoc,Nat.mod_add_div]; omega
  have hk : K ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; omega)
  have z := e r (Nat.mod_lt _ hp) k hk
  unfold phase at z
  rwa [Nat.mul_add,← Nat.add_assoc,eq] at z


/-- Gustavson's jump identity forces complexity strictly above N/2 at
arbitrarily large lengths on every aperiodic stream. -/
private theorem high (f : Nat → Bool) (h : ¬ EventuallyPeriodic f) (M : Nat) :
    ∃ n ≥ M, n < 2 * linComp f n := by
  apply Classical.byContradiction
  intro hn
  have stable (n : Nat) (a : M ≤ n) : linComp f n = linComp f M := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    clear a
    induction k with
    | zero => rfl
    | succ k ih =>
      let i := M+k
      have mono := (berlekamp_massey_exact_minimality f i).2.2.2
      by_cases e : linComp f (i+1) = linComp f i
      · exact e.trans ih
      have j := (gustavson_jump_sum_and_complement_stability f i).2.1 e
      exact False.elim (hn ⟨i+1,by omega,by omega⟩)
  apply h
  apply (unbounded_linear_complexity_iff_problem1.1 f).mp
  refine ⟨linComp f M,fun n => ?_⟩
  rcases Nat.le_total M n with a|a
  · exact Nat.le_of_eq (stable n a)
  · have mono (k : Nat) : linComp f n ≤ linComp f (n+k) := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans ih (berlekamp_massey_exact_minimality f (n+k)).2.2.2
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le a
    rw [hk]
    exact mono k

/-- Apply successive binary differences. An entry d represents lag d+1, so
zero entries give ordinary Newton differences. Each step XORs two translates,
giving the parity of the subset sums of the lags, with multiplicity. -/
def differences : List Nat → (Nat → Bool) → Nat → Bool
  | [], f => f
  | d :: ds, f => fun t => differences ds f t ^^ differences ds f (t + (d+1))

/-- If a lag difference repeats with period q, the q-difference repeats with
the lag as period. Summing over twice the lag cancels it in characteristic two.
Uses Rule30Jen.periodic_mul. -/
private theorem undo (f : Nat → Bool) (d : Nat)
    (h : EventuallyPeriodic (fun t => f t ^^ f (t+(d+1)))) : EventuallyPeriodic f := by
  obtain ⟨T,q,hq,u⟩ := h
  let g := fun t => f t ^^ f (t+q)
  have v (t : Nat) (ht : T ≤ t) : g (t+(d+1)) = g t := by
    have e := u t ht
    dsimp at e
    unfold g
    rw [show t+(d+1)+q = t+q+(d+1) by omega]
    revert e
    generalize f t = a, f (t+q) = b, f (t+(d+1)) = c, f (t+q+(d+1)) = z
    revert a b c z; decide
  let L := q*(d+1)
  have pair (i t : Nat) (ht : T ≤ t) :
      (f (t+i*q) ^^ f (t+L+i*q)) = (f t ^^ f (t+L)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := periodic_mul (f := g) v q (t+i*q) (by omega)
      change g (t+i*q+L) = g (t+i*q) at e
      rw [show t+i*q+L = t+L+i*q by omega] at e
      unfold g at e
      rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc,← ih]
      revert e
      generalize f (t+i*q) = a, f (t+i*q+q) = b, f (t+L+i*q) = c, f (t+L+i*q+q) = z
      revert a b c z; decide
  have pos : 0 < L := Nat.mul_pos hq (by omega)
  refine ⟨T,L+L,by omega,fun t ht => ?_⟩
  have e := pair (d+1) t ht
  rw [Nat.mul_comm (d+1) q] at e
  change (f (t+L) ^^ f (t+L+L)) = (f t ^^ f (t+L)) at e
  rw [← Nat.add_assoc]
  revert e
  generalize f t = a, f (t+L) = b, f (t+L+L) = c
  decide +revert

/-- No finite chain of positive-lag XOR differences can turn an aperiodic
stream into an eventually periodic stream, by repeated application of undo. -/
private theorem preserve (f : Nat → Bool) (h : ¬ EventuallyPeriodic f) (ds : List Nat) :
    ¬ EventuallyPeriodic (differences ds f) := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact fun e => ih (undo _ d e)

/-- For any two distinct columns of the singleton Rule 30 orbit, one fixed
column works for every finite list of positive lags. Its iterated differences
have linear complexity above half the length infinitely often. This combines
Rule30Jen.periodic_column_unique with the jump identity in
Rule30BerlekampMassey.gustavson_jump_sum_and_complement_stability. -/
theorem two_columns (x y : Int) (hne : x ≠ y) :
    ∃ z, (z = x ∨ z = y) ∧ ∀ ds : List Nat, ∀ M : Nat, ∃ n ≥ M,
      n < 2 * linComp (differences ds (fun t => cell t z)) n := by
  by_cases a : EventuallyPeriodic (fun t => cell t x)
  · have b : ¬ EventuallyPeriodic (fun t => cell t y) :=
      fun h => hne (periodic_column_unique x y a h)
    exact ⟨y,Or.inr rfl,fun ds => high _ (preserve _ b ds)⟩
  exact ⟨x,Or.inl rfl,fun ds => high _ (preserve _ a ds)⟩

/-- One positive-lag difference removes a constant XOR offset. Further
differences therefore coincide term by term. -/
private theorem cancel (f g : Nat → Bool) (b : Bool) (h : ∀ t, f t = (b ^^ g t))
    (d : Nat) (ds : List Nat) : differences (d::ds) f = differences (d::ds) g := by
  induction ds generalizing d with
  | nil =>
    funext t
    simp only [differences,h]
    cases b <;> simp
  | cons a ds ih =>
    funext t
    exact congrArg (fun u : Nat → Bool => u t ^^ u (t+(d+1))) (ih a)

/-- If column x repeats with positive period p from T, there is a fixed
white phase r where the two neighbors, sampled every p steps, agree up to
a constant XOR. After any shift s of this phase, arbitrarily long common
prefix lengths n satisfy n < 2L on the west and n ≤ 2L+1 on the east.
Every nonempty chain of differences gives identical streams with complexity
strictly above half the length infinitely often, on this same phase.
Uses Rule30Jen.periodic_column_unique, Rule30Jen.cell_left and
Rule30BerlekampMassey.gustavson_jump_sum_and_complement_stability. -/
theorem simultaneous (x : Int) (T p : Nat) (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) x = cell t x) :
    ∃ r < p, (∀ k, cell (T+r+p*k) x = false) ∧
      (∀ k, cell (T+r+p*k) (x-1) = (cell (T+r+1) x ^^ cell (T+r+p*k) (x+1))) ∧
      ∀ s : Nat,
        (∀ d ds, let W := differences (d::ds) (fun k => cell (T+r+p*(s+k)) (x-1))
                 let E := differences (d::ds) (fun k => cell (T+r+p*(s+k)) (x+1))
                 W = E ∧ ∀ M : Nat, ∃ n ≥ M, n < 2 * linComp W n) ∧
        ∀ M : Nat, ∃ n ≥ M,
        n < 2 * linComp (fun k => cell (T+r+p*(s+k)) (x-1)) n ∧
        n ≤ 2 * linComp (fun k => cell (T+r+p*(s+k)) (x+1)) n + 1 := by
  have w : ¬ EventuallyPeriodic (fun t => cell t (x-1)) := by
    intro h
    have := periodic_column_unique x (x-1) ⟨T,p,hp,per⟩ h
    omega
  obtain ⟨r,hr,h⟩ := split_phase _ T p hp w
  have fixed (k : Nat) : cell (T+r+p*k) x = cell (T+r) x ∧
      cell (T+r+p*k+1) x = cell (T+r+1) x := by
    rw [Nat.mul_comm p k, show T+r+k*p+1=T+r+1+k*p by omega]
    exact ⟨periodic_mul (f := fun t => cell t x) per k _ (by omega),
      periodic_mul (f := fun t => cell t x) per k _ (by omega)⟩
  have white : cell (T+r) x = false := by
    cases e : cell (T+r) x with
    | false => rfl
    | true =>
      exfalso
      apply h
      refine ⟨0,1,by decide,fun t _ => ?_⟩
      simp only [phase,cell_left (T+r+p*(t+1)) x,cell_left (T+r+p*t) x,
        (fixed _).1,(fixed _).2,e,Bool.true_or]
  have link (k : Nat) : cell (T+r+p*k) (x-1) =
      (cell (T+r+1) x ^^ cell (T+r+p*k) (x+1)) := by
    rw [cell_left _ x,(fixed k).1,(fixed k).2,white,Bool.false_or]
  refine ⟨r,hr,fun k => (fixed k).1.trans white,link,?_⟩
  intro s
  let W := fun k => cell (T+r+p*(s+k)) (x-1)
  let E := fun k => cell (T+r+p*(s+k)) (x+1)
  have hw : ¬ EventuallyPeriodic W := by
    rintro ⟨a,q,hq,u⟩
    apply h
    refine ⟨s+a,q,hq,fun t ht => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    rw [Nat.add_assoc]
    exact u k (by omega)
  constructor
  · intro d ds
    exact ⟨cancel W E _ (fun k => link (s+k)) d ds, high _ (preserve W hw (d::ds))⟩
  intro M
  obtain ⟨n,hn,hw'⟩ := high W hw M
  refine ⟨n,hn,hw',?_⟩
  change n ≤ 2 * linComp E n + 1
  cases e : cell (T+r+1) x with
  | false =>
    have eq : W = E := by funext k; simp [W,E,link,e]
    rw [eq] at hw'
    omega
  | true =>
    have eq : W = (fun k => !E k) := by funext k; simp [W,E,link,e]
    rw [eq] at hw'
    have v := (gustavson_jump_sum_and_complement_stability E n).2.2
    omega

end Ruliology.CellularAutomata.Rule30WhitePhaseComplexity


/-! ## The exit target

The white phase of a periodic center reduces Problem 1 to the exit signal on a frozen
phase (`strip`, `reduction`), which is equivalent to the column-one signal on that phase
(`exit_bound_iff_frozen_east`). These results reuse the private stream lemmas above. -/
namespace Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
open Rule30Jen Rule30BerlekampMassey Rule30Prize

/-- Last tick with white eastern neighbor in a white run, if there is one.
Only evaluated at white center ticks in the results below. -/
def exitBit (t : Nat) : Bool := !cell t 1 && (cell (t+1) 0 || cell t 2)

theorem exit_identity (t : Nat) (h : cell t 0 = false) :
    cell t (-2) = ((cell (t+1) 0 ^^ cell (t+2) 0) ^^ exitBit t) := by
  have a : cell t (-2) = (cell (t+1) (-1) ^^ (cell t (-1) || cell t 0)) :=
    by simpa using cell_left t (-1)
  have b : cell (t+1) (-1) = (cell (t+2) 0 ^^ (cell (t+1) 0 || cell (t+1) 1)) :=
    cell_left (t+1) 0
  have c : cell t (-1) = (cell (t+1) 0 ^^ (cell t 0 || cell t 1)) := cell_left t 0
  have d : cell (t+1) 1 = (cell t 0 ^^ (cell t 1 || cell t 2)) := rfl
  unfold exitBit
  rw [a,b,c,d,h]
  cases cell (t+1) 0 <;> cases cell (t+2) 0 <;> cases cell t 1 <;> cases cell t 2 <;> rfl

abbrev sampleAt (A p : Nat) (f : Nat → Bool) := fun k => f (A+p*k)
abbrev west (A p : Nat) := sampleAt A p (fun t => cell t (-1))

private theorem boundary (p a n : Nat) (h : ¬ EventuallyPeriodic (west a p))
    (e : EventuallyPeriodic (west (a+n) p)) :
    ∃ b ≥ a, ¬ EventuallyPeriodic (west b p) ∧ EventuallyPeriodic (west (b+1) p) := by
  induction n generalizing a with
  | zero => exact (h e).elim
  | succ n ih =>
    by_cases v : EventuallyPeriodic (west (a+1) p)
    · exact ⟨a,by omega,h,v⟩
    rw [show a+n.succ = a+1+n by omega] at e
    obtain ⟨b,hb,u,w⟩ := ih (a+1) v e
    exact ⟨b,by omega,u,w⟩

private theorem fixedAt {T p : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    {A : Nat} (ha : T ≤ A) (k i : Nat) :
    cell (A+p*k+i) 0 = cell (A+i) 0 := by
  rw [Nat.mul_comm p k, show A+k*p+i=A+i+k*p by omega]
  exact periodic_mul (f := center) per k _ (by omega)

private theorem blackWest {T p : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    {A : Nat} (ha : T ≤ A) (h : cell A 0 = true) : EventuallyPeriodic (west A p) := by
  have u (k : Nat) : west A p k = (cell (A+1) 0 ^^ true) := by
    change cell (A+p*k) (0-1) = _
    have z : cell (A+p*k) 0 = true := (fixedAt per ha k 0).trans h
    rw [cell_left _ 0,fixedAt per ha k 1,z,Bool.true_or]
  exact ⟨0,1,by decide,fun t _ => (u _).trans (u _).symm⟩

private theorem selectBoundary {T p : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    ∃ b ≥ T, ¬ EventuallyPeriodic (west b p) ∧ EventuallyPeriodic (west (b+1) p) := by
  obtain ⟨B,hB,black⟩ : ∃ B ≥ T, cell B 0 = true := by
    apply Classical.byContradiction
    intro hn
    apply no_column_eventually_constant 0
    refine ⟨T,false,fun t ht => ?_⟩
    cases u : cell t 0 with
    | false => rfl
    | true => exact (hn ⟨t,ht,u⟩).elim
  obtain ⟨r,hr,_,_,all⟩ := simultaneous 0 B p hp (fun t ht => per t (by omega))
  have h : ¬ EventuallyPeriodic (west (B+r) p) := by
    intro he
    obtain ⟨D,u⟩ := (unbounded_linear_complexity_iff_problem1.1 _).mpr he
    obtain ⟨n,hn,g,_⟩ := (all 0).2 (2*D)
    simp only [Nat.zero_add] at g
    change n < 2 * linComp (west (B+r) p) n at g
    have := u n
    omega
  have e := blackWest per (A := B+p) (by omega) ((per B hB).trans black)
  rw [show B+p=B+r+(p-r) by omega] at e
  obtain ⟨b,hb,v,w⟩ := boundary p (B+r) (p-r) h e
  exact ⟨b,by omega,v,w⟩

/-- Keep the original stride until the next western sample is periodic.
Refine by its period and select a surviving aperiodic residue. -/
theorem refineBoundary {T p : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    ∃ A ≥ T, ∃ q > 0, cell A 0 = false ∧ ¬ EventuallyPeriodic (west A (p*q)) ∧
      ∀ k, west (A+1) (p*q) k = west (A+1) (p*q) 0 := by
  obtain ⟨b,hb,h,K,q,hq,u⟩ := selectBoundary hp per
  obtain ⟨r,_,v⟩ := split_phase _ K q hq h
  let A := b+p*(K+r)
  have ha : T ≤ A := by unfold A; omega
  have white : cell b 0 = false := by
    cases z : cell b 0 with
    | false => rfl
    | true => exact (h (blackWest per hb z)).elim
  have e : phase (west b p) K q r = west A (p*q) := by
    funext k
    simp only [phase,west,sampleAt,A,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [e] at v
  refine ⟨A,ha,q,hq,(fixedAt per hb (K+r) 0).trans white,v,?_⟩
  intro k
  have z := periodic_mul (f := west (b+1) p) u k (K+r) (by omega)
  rw [Nat.mul_comm k q] at z
  simp only [west,sampleAt,A,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc] at z ⊢
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at z ⊢
  exact z

def dropSamples (s : Nat) (f : Nat → Bool) := fun k => f (s+k)

/-- A phase with a frozen successor. -/
def Frozen (A P : Nat) : Prop :=
  (∀ k, cell (A+P*k) 0 = false) ∧
  (∀ k, cell (A+P*k+1) (-1) = cell (A+1) (-1))

theorem strip {T p : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    ∃ A ≥ T, ∃ q > 0, let P := p*q
                      Frozen A P ∧
                      ∀ s d ds,
                        let D := fun f => differences (d::ds) (dropSamples s (sampleAt A P f))
                        let W := D (fun t => cell t (-1))
                        W = D (fun t => cell t 1) ∧ W = D (fun t => cell t (-2)) ∧
                        W = D exitBit ∧ ∀ M, ∃ n ≥ M, n < 2 * linComp W n := by
  obtain ⟨A,ha,q,hq,hw,h,u⟩ := refineBoundary hp per
  let P := p*q
  have fix (k i : Nat) : cell (A+P*k+i) 0 = cell (A+i) 0 := by
    unfold P
    rw [Nat.mul_assoc]
    exact fixedAt per ha _ _
  have white (k : Nat) : cell (A+P*k) 0 = false := (fix k 0).trans hw
  have frozen (k : Nat) : cell (A+P*k+1) (-1) = cell (A+1) (-1) := by
    rw [show A+P*k+1=A+1+P*k by omega]
    simpa only [west,sampleAt,Nat.mul_zero,Nat.add_zero] using u k
  have east (k : Nat) : west A P k = (cell (A+1) 0 ^^ cell (A+P*k) 1) := by
    change cell (A+P*k) (0-1) = _
    rw [cell_left _ 0,fix k 1,white,Bool.false_or]
    rfl
  have outer (k : Nat) : cell (A+P*k) (-2) = (cell (A+1) (-1) ^^ west A P k) := by
    have e := cell_left (A+P*k) (-1)
    rw [show (-1:Int)+1=0 by decide,white,Bool.or_false,frozen] at e
    simpa only [show (-1:Int)-1= -2 by decide] using e
  have event (k : Nat) : cell (A+P*k) (-2) =
      ((cell (A+1) 0 ^^ cell (A+2) 0) ^^ exitBit (A+P*k)) := by
    rw [exit_identity _ (white k),fix k 1,fix k 2]
  refine ⟨A,ha,q,hq,⟨white,frozen⟩,?_⟩
  intro s d ds
  have v : ¬ EventuallyPeriodic (dropSamples s (west A P)) := by
    rintro ⟨a,l,hl,z⟩
    apply h
    refine ⟨s+a,l,hl,fun t ht => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    rw [Nat.add_assoc]
    exact z k (by omega)
  let D := fun f => differences (d::ds) (dropSamples s (sampleAt A P f))
  have o : D (fun t => cell t (-2)) = D (fun t => cell t (-1)) :=
    cancel _ _ _ (fun k => outer (s+k)) d ds
  exact ⟨cancel _ _ _ (fun k => east (s+k)) d ds,o.symm,
    o.symm.trans (cancel _ _ _ (fun k => event (s+k)) d ds),
    high _ (preserve _ v (d::ds))⟩

/-- The proposed eventual half bound, even allowing a discarded prefix. -/
def Low (f : Nat → Bool) : Prop :=
  ∃ (s d : Nat) (ds : List Nat) (M : Nat), ∀ n ≥ M,
    2 * linComp (differences (d::ds) (dropSamples s f)) n ≤ n

theorem low_iff (f : Nat → Bool) : Low f ↔ EventuallyPeriodic f := by
  constructor
  · rintro ⟨s,d,ds,M,h⟩
    apply Classical.byContradiction
    intro hn
    have v : ¬ EventuallyPeriodic (dropSamples s f) := by
      rintro ⟨a,l,hl,z⟩
      apply hn
      refine ⟨s+a,l,hl,fun t ht => ?_⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
      rw [Nat.add_assoc]
      exact z k (by omega)
    obtain ⟨n,hu,hv⟩ := high _ (preserve _ v (d::ds)) M
    exact (Nat.not_lt_of_ge (h n hu)) hv
  · rintro ⟨a,l,hl,z⟩
    let g := differences [0] (dropSamples 0 f)
    have e : EventuallyPeriodic g := by
      refine ⟨a,l,hl,fun t ht => ?_⟩
      simp only [g,differences,dropSamples,Nat.zero_add]
      rw [z t ht,show t+l+1=t+1+l by omega,z (t+1) (by omega)]
    obtain ⟨B,h⟩ := (unbounded_linear_complexity_iff_problem1.1 g).mpr e
    refine ⟨0,0,[],2*B,fun n hn => ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (h n)) hn

/-- On a frozen white phase the event is exactly the complement of the east
bit unless the east neighbor is permanently white on this phase. -/
theorem exit_or_constant {A P : Nat} (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0)
    (fr : Frozen A P) :
    (∀ k, cell (A+P*k) 1 = false) ∨
    (∀ k, exitBit (A+P*k) = !cell (A+P*k) 1) := by
  by_cases b : cell (A+1) 0 = true
  · right
    intro k
    simp [exitBit,fixedAt per (Nat.le_refl A) k 1,b]
  have w : cell (A+1) 0 = false := by cases h : cell (A+1) 0 <;> simp_all
  have u (k : Nat) : (cell (A+P*k) 1 || cell (A+P*k) 2) =
      (cell (A+2) 0 ^^ cell (A+1) (-1)) := by
    have z := fr.2 k
    have c := cell_left (A+P*k+1) 0
    change cell (A+P*k+1) (-1) =
      (cell (A+P*k+2) 0 ^^ (cell (A+P*k+1) 0 || cell (A+P*k+1) 1)) at c
    have e : cell (A+P*k+1) 1 =
        (cell (A+P*k) 0 ^^ (cell (A+P*k) 1 || cell (A+P*k) 2)) := rfl
    rw [z,fixedAt per (Nat.le_refl A) k 2,fixedAt per (Nat.le_refl A) k 1,w,e,fr.1 k] at c
    rw [c]
    simp
  cases h : (cell (A+2) 0 ^^ cell (A+1) (-1)) with
  | false =>
    left
    intro k
    have z := (u k).trans h
    simp at z
    exact z.1
  | true =>
    right
    intro k
    have z := (u k).trans h
    unfold exitBit
    cases e : cell (A+P*k) 1 <;> simp_all

/-- The remaining local assertion. Only phases whose next western bit
is fixed need to be controlled. -/
def ExitBound : Prop :=
  ∀ A P : Nat, 0 < P → (∀ t ≥ A, cell (t+P) 0 = cell t 0) →
    Frozen A P → Low (sampleAt A P exitBit)

theorem reduction : Problem1 ↔ ExitBound := by
  constructor
  · intro hn A P hp per _
    exact (hn ⟨A,P,hp,per⟩).elim
  intro bound
  rintro ⟨T,p,hp,per⟩
  obtain ⟨A,ha,q,hq,fr,h⟩ := strip hp per
  have v : ∀ t ≥ A, cell (t+p*q) 0 = cell t 0 := by
    intro t ht
    rw [Nat.mul_comm p q]
    exact periodic_mul (f := center) per q t (by omega)
  obtain ⟨s,d,ds,M,u⟩ := bound A (p*q) (Nat.mul_pos hp hq) v fr
  obtain ⟨_,_,e,w⟩ := h s d ds
  obtain ⟨n,hn,z⟩ := w M
  rw [e] at z
  exact (Nat.not_lt_of_ge (u n hn)) z

end Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
open Rule30Jen

/-- On a white phase followed by white, a frozen western successor fixes the
OR of the first two eastern bits. If the event is aperiodic, that OR is one. -/
theorem frozen_east_or {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0) (fr : Frozen A P)
    (white : cell (A + 1) 0 = false)
    (nonper : ¬ EventuallyPeriodic (sampleAt A P exitBit)) :
    ∀ k, (cell (A + P*k) 1 || cell (A + P*k) 2) = true := by
  let v := cell (A+2) 0 ^^ cell (A+1) (-1)
  have constant (k : Nat) : (cell (A+P*k) 1 || cell (A+P*k) 2) = v := by
    have z := fr.2 k
    have c := cell_left (A+P*k+1) 0
    change cell (A+P*k+1) (-1) =
      (cell (A+P*k+2) 0 ^^ (cell (A+P*k+1) 0 || cell (A+P*k+1) 1)) at c
    have e : cell (A+P*k+1) 1 =
        (cell (A+P*k) 0 ^^ (cell (A+P*k) 1 || cell (A+P*k) 2)) := rfl
    rw [z, fixedAt per (Nat.le_refl A) k 2, fixedAt per (Nat.le_refl A) k 1,
      white, e, fr.1 k] at c
    change _ = (cell (A+2) 0 ^^ cell (A+1) (-1))
    rw [c]
    simp
  cases hv : v with
  | true => intro k; exact (constant k).trans hv
  | false =>
    exfalso
    apply nonper
    have zero (k : Nat) : sampleAt A P exitBit k = false := by
      have o := (constant k).trans hv
      have z := fixedAt per (Nat.le_refl A) k 1
      unfold sampleAt exitBit
      rw [z, white]
      have bits : cell (A + P*k) 1 = false ∧ cell (A + P*k) 2 = false := by
        simpa using o
      simp [bits.2]
    exact ⟨0, 1, by decide, fun k _ => (zero _).trans (zero k).symm⟩

/-- On the surviving white-to-white phase, the first eastern bit has already
switched on at the next tick. The second then equals zero only when the
exit event is zero at the current tick. -/
theorem frozen_east_successor {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0) (fr : Frozen A P)
    (white : cell (A + 1) 0 = false)
    (nonper : ¬ EventuallyPeriodic (sampleAt A P exitBit)) (k : Nat) :
    let t := A + P*k
    cell (t+1) 1 = true ∧
      (cell (t+1) 2 = false → exitBit t = false) ∧
      (cell (t+1) 2 = true →
        cell t 2 = !cell t 1 ∧ (cell t 1 = true → cell t 3 = false)) := by
  dsimp only
  have one := frozen_east_or per fr white nonper k
  have wc := fixedAt per (Nat.le_refl A) k 1
  have a : cell (A+P*k+1) 1 =
      (cell (A+P*k) 0 ^^ (cell (A+P*k) 1 || cell (A+P*k) 2)) := rfl
  have b : cell (A+P*k+1) 2 =
      (cell (A+P*k) 1 ^^ (cell (A+P*k) 2 || cell (A+P*k) 3)) := rfl
  rw [a, fr.1 k, one, b]
  unfold exitBit
  rw [wc, white]
  revert one
  cases cell (A+P*k) 1 <;> cases cell (A+P*k) 2 <;>
    cases cell (A+P*k) 3 <;> decide

/-- A periodic second eastern bit at successor ticks cannot simply absorb
an aperiodic exit signal. On a refined residue with this signal still
aperiodic it is black, and the two earlier eastern bits are complementary. -/
theorem aperiodic_exit_refines_to_complement {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0) (fr : Frozen A P)
    (white : cell (A + 1) 0 = false)
    (nonper : ¬ EventuallyPeriodic (sampleAt A P exitBit))
    (east2 : EventuallyPeriodic (fun k => cell (A+P*k+1) 2)) :
    ∃ K q r, 0 < q ∧ r < q ∧
      ¬ EventuallyPeriodic (phase (sampleAt A P exitBit) K q r) ∧
      ∀ k, let t := A+P*(K+r+q*k)
        cell (t+1) 2 = true ∧ cell t 2 = !cell t 1 ∧
          (cell t 1 = true → cell t 3 = false) := by
  obtain ⟨K,q,hq,h⟩ := east2
  obtain ⟨r,hr,bad⟩ := split_phase _ K q hq nonper
  have fixed (k : Nat) :
      cell (A+P*(K+r+q*k)+1) 2 = cell (A+P*(K+r)+1) 2 := by
    rw [Nat.mul_comm q k]
    exact periodic_mul (f := fun i => cell (A+P*i+1) 2) h k (K+r) (by omega)
  have black : cell (A+P*(K+r)+1) 2 = true := by
    cases b : cell (A+P*(K+r)+1) 2 with
    | true => rfl
    | false =>
      exfalso
      apply bad
      have zero (k : Nat) : phase (sampleAt A P exitBit) K q r k = false :=
        (frozen_east_successor per fr white nonper (K+r+q*k)).2.1 ((fixed k).trans b)
      exact ⟨0, 1, by decide, fun k _ => (zero _).trans (zero k).symm⟩
  refine ⟨K,q,r,hq,hr,bad,fun k => ?_⟩
  have b := (fixed k).trans black
  exact ⟨b, (frozen_east_successor per fr white nonper (K+r+q*k)).2.2 b⟩

end Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
open Rule30Jen

private theorem phase_of_periodic {f : Nat → Bool} (T q r : Nat) (hq : 0 < q)
    (periodic : EventuallyPeriodic f) : EventuallyPeriodic (phase f T q r) := by
  obtain ⟨K,p,hp,h⟩ := periodic
  refine ⟨K,p,hp,fun k hk => ?_⟩
  have le : k ≤ q*k := by simpa using Nat.mul_le_mul_right k hq
  unfold phase
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact periodic_mul h q (T + r + q*k) (by omega)

/-- On a frozen white-to-white phase, eventual periodicity of the second
east column at both ticks suffices to bound the exit signal. Thus an
aperiodic exit signal must also be visible at distance two, at one of
these two times; it cannot be confined to the first eastern cell. -/
theorem exit_bound_of_east_two {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0) (fr : Frozen A P)
    (white : cell (A + 1) 0 = false)
    (east2_now : EventuallyPeriodic (fun k => cell (A+P*k) 2))
    (east2_next : EventuallyPeriodic (fun k => cell (A+P*k+1) 2)) :
    Low (sampleAt A P exitBit) := by
  apply (low_iff _).2
  apply Classical.byContradiction
  intro bad
  obtain ⟨K,q,r,hq,_,hbad,h⟩ :=
    aperiodic_exit_refines_to_complement per fr white bad east2_next
  apply hbad
  have v := phase_of_periodic K q r hq east2_now
  have eq : phase (sampleAt A P exitBit) K q r =
      phase (fun k => cell (A+P*k) 2) K q r := by
    funext k
    unfold phase sampleAt exitBit
    have same := fixedAt per (Nat.le_refl A) (K+r+q*k) 1
    rw [same, white]
    have complement := (h k).2.1
    exact (show ∀ x y : Bool, y = !x → (!x && (false || y)) = y from by decide)
      _ _ complement
  rwa [eq]
end Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
open Rule30Jen

/-- At a white center, the exit event can be read using the second eastern
cell before and after the update, the first eastern cell after it, and
the next center. In particular, if the next center is white then it is
exactly the logical AND of the second eastern cell at the two ticks. -/
theorem exit_readout_two (t : Nat) (white : cell t 0 = false) :
    exitBit t = (if cell t 2 then cell (t+1) 2
      else !cell (t+1) 1 && cell (t+1) 0) := by
  have a : cell (t+1) 1 = (cell t 0 ^^ (cell t 1 || cell t 2)) := rfl
  have b : cell (t+1) 2 = (cell t 1 ^^ (cell t 2 || cell t 3)) := rfl
  unfold exitBit
  rw [a, b, white]
  exact (show ∀ x y z c : Bool, (!x && (c || y)) =
    (if y then (x ^^ (y || z)) else (!(false ^^ (x || y)) && c)) from by decide) _ _ _ _

private theorem ep_zip (op : Bool → Bool → Bool) {f g : Nat → Bool}
    (ef : EventuallyPeriodic f) (eg : EventuallyPeriodic g) :
    EventuallyPeriodic (fun k => op (f k) (g k)) := by
  obtain ⟨A,p,hp,hf⟩ := ef
  obtain ⟨B,q,hq,hg⟩ := eg
  refine ⟨A+B,p*q,Nat.mul_pos hp hq,fun k hk => ?_⟩
  have x : f (k+p*q) = f k := by
    simpa [Nat.mul_comm] using periodic_mul hf q k (by omega)
  have y : g (k+p*q) = g k := periodic_mul hg p k (by omega)
  simp only [x,y]

/-- A sufficient one-sided condition for the exit bound, including at the
last white tick before a black center. Separate near-east observations may
have different periods and different onsets. -/
theorem exit_bound_of_east_signals {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0)
    (white : ∀ k, cell (A+P*k) 0 = false)
    (east2_now : EventuallyPeriodic (fun k => cell (A+P*k) 2))
    (east2_next : EventuallyPeriodic (fun k => cell (A+P*k+1) 2))
    (east1_next : EventuallyPeriodic (fun k => cell (A+P*k+1) 1)) :
    Low (sampleAt A P exitBit) := by
  apply (low_iff _).2
  let c := cell (A+1) 0
  have active := ep_zip (fun x y => x && y) east2_now east2_next
  have masked := ep_zip (fun x y => !x && (!y && c)) east2_now east1_next
  have result := ep_zip (fun x y => x || y) active masked
  have eq : sampleAt A P exitBit = (fun k =>
      (cell (A+P*k) 2 && cell (A+P*k+1) 2) ||
      (!cell (A+P*k) 2 && (!cell (A+P*k+1) 1 && c))) := by
    funext k
    unfold sampleAt
    rw [exit_readout_two _ (white k), fixedAt per (Nat.le_refl A) k 1]
    cases cell (A+P*k) 2 <;> simp [c]
  rw [eq]
  exact result

end Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
open Rule30Jen

/-- All sampled temporal traces in the stated time band of one column
have eventual periods; they need not have the same period. -/
def PeriodicBand (A P : Nat) (x : Int) (w : Nat) : Prop :=
  ∀ i ≤ w, EventuallyPeriodic (fun k => cell (A + P*k + i) x)

/-- Two neighboring columns propagate eventual periodicity one cell
westward, at the cost of one time offset in the nearer column. -/
theorem periodicBand_step {A P w : Nat} {x : Int}
    (here : PeriodicBand A P x (w+1))
    (east : PeriodicBand A P (x+1) w) : PeriodicBand A P (x-1) w := by
  intro i hi
  have p := ep_zip (fun a b => a || b) (here i (by omega)) (east i hi)
  have z := ep_zip (fun a b => a ^^ b) (here (i+1) (by omega)) p
  have e : (fun k => cell (A+P*k+i) (x-1)) =
      (fun k => cell (A+P*k+(i+1)) x ^^
        (cell (A+P*k+i) x || cell (A+P*k+i) (x+1))) := by
    funext k
    simpa [Nat.add_assoc] using cell_left (A+P*k+i) x
  rwa [e]

/-- A pair of bands can be transported any distance westward. Only one
time offset is consumed per cell; the sampling stride does not change. -/
theorem periodicBands_back {A P : Nat} (d w : Nat) (x : Int)
    (left : PeriodicBand A P (x+(d:Int)) (w+d))
    (right : PeriodicBand A P (x+(d:Int)+1) (w+d)) :
    PeriodicBand A P x w ∧ PeriodicBand A P (x+1) w := by
  induction d with
  | zero => simpa using And.intro left right
  | succ d ih =>
    have hpos : x+((d+1:Nat):Int) = x+(d:Int)+1 := by omega
    rw [hpos] at left right
    have l := periodicBand_step (A := A) (P := P) (w := w+d)
      left (fun i hi => right i (by omega))
    rw [show x+(d:Int)+1-1 = x+(d:Int) by omega] at l
    exact ih l (fun i hi => left i (by omega))

/-- The exit bound on a white phase follows from periodic bands at any
two adjacent columns east of the center, with explicit bandwidth. -/
theorem exit_bound_of_east_bands {A P : Nat} (d : Nat)
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0)
    (white : ∀ k, cell (A+P*k) 0 = false)
    (left : PeriodicBand A P (1+(d:Int)) (1+d))
    (right : PeriodicBand A P (1+(d:Int)+1) (1+d)) :
    Low (sampleAt A P exitBit) := by
  obtain ⟨h1,h2⟩ := periodicBands_back d 1 1 left right
  exact exit_bound_of_east_signals per white (h2 0 (by decide)) (h2 1 (by decide))
    (h1 1 (by decide))

end Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

/-! Exact geometric form of the exit pulse: on a white central run, the
empty prefix to the east retracts one cell per tick. The exit observable
is determined by the capped gap in the right half at the start of the run.
No assumption of temporal periodicity or finite verification is used. -/
namespace Ruliology.CellularAutomata.Rule30WhiteGapExit
open Ruliology.CellularAutomata Rule30Jen

def EmptyEast (t r : Nat) : Prop :=
  ∀ j : Nat, 1 ≤ j → j ≤ r → cell t (j : Int) = false

theorem empty_step {t r : Nat} (hr : 1 ≤ r) (white : cell t 0 = false) :
    EmptyEast (t+1) r ↔ EmptyEast t (r+1) := by
  constructor
  · intro hn j hj hjr
    have initial : cell t 1 = false ∧ cell t 2 = false := by
      have o := hn 1 (by decide) hr
      change (cell t 0 ^^ (cell t 1 || cell t 2)) = false at o
      rw [white] at o
      simpa using o
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases sh : j ≤ 2
      · rcases (show j = 1 ∨ j = 2 by omega) with z|z
        · simpa [z] using initial.1
        · simpa [z] using initial.2
      · have a := ih (j-2) (by omega) (by omega) (by omega)
        have b := ih (j-1) (by omega) (by omega) (by omega)
        have o := hn (j-1) (by omega) (by omega)
        change (cell t (((j-1:Nat):Int)-1) ^^
          (cell t ((j-1:Nat):Int) || cell t (((j-1:Nat):Int)+1))) = false at o
        rw [show (((j-1:Nat):Int)-1) = ((j-2:Nat):Int) by omega,
          show (((j-1:Nat):Int)+1) = (j:Int) by omega, a, b] at o
        simpa using o
  · intro ho j hj hjr
    have a : cell t ((j:Int)-1) = false := by
      by_cases z : j=1
      · subst j; exact white
      · rw [show (j:Int)-1 = ((j-1:Nat):Int) by omega]
        exact ho (j-1) (by omega) (by omega)
    have b := ho j hj (by omega)
    have e := ho (j+1) (by omega) (by omega)
    change (cell t ((j:Int)-1) ^^ (cell t (j:Int) || cell t ((j:Int)+1))) = false
    rw [show (j:Int)+1 = ((j+1:Nat):Int) by omega, a,b,e]
    rfl

theorem empty_after_white (s i r : Nat) (hr : 1 ≤ r)
    (white : ∀ j < i, cell (s+j) 0 = false) :
    EmptyEast (s+i) r ↔ EmptyEast s (r+i) := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    rw [show s+(i+1) = (s+i)+1 by omega, empty_step hr (white i (by omega))]
    have h := ih (r+1) (by omega) (fun j hj => white j (by omega))
    simpa [show r+1+i = r+(i+1) by omega] using h

theorem east_zero_after_white (s i : Nat)
    (white : ∀ j < i, cell (s+j) 0 = false) :
    cell (s+i) 1 = false ↔ EmptyEast s (i+1) := by
  have one (t : Nat) : EmptyEast t 1 ↔ cell t 1 = false := by
    constructor
    · intro h; exact h 1 (by decide) (by decide)
    · intro h j hj h1
      have e : j = 1 := by omega
      simpa [e] using h
  exact (one _).symm.trans (by
    simpa [Nat.add_comm] using empty_after_white s i 1 (by decide) white)

def exitBit (t : Nat) : Bool := !cell t 1 && (cell (t+1) 0 || cell t 2)

/-- Interior white-phase pulses detect the exact moment when the initial
empty right prefix is exhausted. This uses all lengths symbolically. -/
theorem exit_before_white_iff_gap {s i : Nat}
    (white : ∀ j < i+1, cell (s+j) 0 = false)
    (next : cell (s+i+1) 0 = false) :
    exitBit (s+i) = true ↔ EmptyEast s (i+1) ∧ ¬EmptyEast s (i+2) := by
  have a := east_zero_after_white s i (fun j hj => white j (by omega))
  have b := east_zero_after_white s (i+1) white
  have current := white i (by omega)
  have read : cell (s+i+1) 1 = (cell (s+i) 0 ^^ (cell (s+i) 1 || cell (s+i) 2)) := rfl
  rw [current] at read
  rw [← a, ← b, show s+(i+1) = s+i+1 by omega, read]
  unfold exitBit
  rw [next]
  cases cell (s+i) 1 <;> cases cell (s+i) 2 <;> decide

/-- At the last white tick the unactivated right prefix produces the pulse. -/
theorem exit_before_black_iff_gap {s i : Nat}
    (white : ∀ j < i, cell (s+j) 0 = false)
    (next : cell (s+i+1) 0 = true) :
    exitBit (s+i) = true ↔ EmptyEast s (i+1) := by
  rw [← east_zero_after_white s i white]
  unfold exitBit
  rw [next]
  cases cell (s+i) 1 <;> simp

end Ruliology.CellularAutomata.Rule30WhiteGapExit

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
open Rule30Jen

/-- Boolean observation of whether the initial eastern gap reaches width r. -/
noncomputable def gapEmpty (t r : Nat) : Bool := by
  classical
  exact decide (Rule30WhiteGapExit.EmptyEast t r)

/-- Structural research target: under a proposed periodic center, the
capped eastern gap on a recurring white-run-start phase is eventually
periodic. We allow any recurring white suffix of a run as its start. -/
def RunGapTarget : Prop :=
  ∀ A P r : Nat, 0 < P → 0 < r →
    (∀ t ≥ A, cell (t + P) 0 = cell t 0) →
    (∀ j < r, cell (A+j) 0 = false) →
    EventuallyPeriodic (sampleAt A P (fun t => gapEmpty t r))

theorem exit_bound_of_run_gap (h : RunGapTarget) : ExitBound := by
  intro A P pos per fr
  apply (low_iff _).2
  have white0 : cell A 0 = false := by simpa using fr.1 0
  have p1 := h A P 1 pos (by decide) per (fun j hj => by
    have e : j = 0 := by omega
    simpa [e] using white0)
  by_cases next : cell (A+1) 0 = true
  · have eq : sampleAt A P exitBit = sampleAt A P (fun t => gapEmpty t 1) := by
      funext k
      have nc := (fixedAt per (Nat.le_refl A) k 1).trans next
      have s := Rule30WhiteGapExit.exit_before_black_iff_gap (s := A+P*k) (i := 0)
        (fun j hj => False.elim (by omega)) (by simpa using nc)
      change exitBit (A+P*k) = gapEmpty (A+P*k) 1
      unfold gapEmpty
      have e : exitBit (A+P*k) = true ↔ Rule30WhiteGapExit.EmptyEast (A+P*k) 1 := by
        simpa [exitBit, Rule30WhiteGapExit.exitBit] using s
      cases z : exitBit (A+P*k) <;> simp_all
    rwa [eq]
  · have nextWhite : cell (A+1) 0 = false := by
      cases z : cell (A+1) 0 <;> simp_all
    have p2 := h A P 2 pos (by decide) per (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with z|z
      · simpa [z] using white0
      · simpa [z] using nextWhite)
    have pair := ep_zip (fun a b => a && !b) p1 p2
    have eq : sampleAt A P exitBit =
        (fun k => gapEmpty (A+P*k) 1 && !gapEmpty (A+P*k) 2) := by
      funext k
      have nc := (fixedAt per (Nat.le_refl A) k 1).trans nextWhite
      have s := Rule30WhiteGapExit.exit_before_white_iff_gap (s := A+P*k) (i := 0)
        (fun j hj => by
          have z : j = 0 := by omega
          simpa [z] using fr.1 k)
        (by simpa using nc)
      change exitBit (A+P*k) = _
      unfold gapEmpty
      have e : exitBit (A+P*k) = true ↔ Rule30WhiteGapExit.EmptyEast (A+P*k) 1 ∧
          ¬Rule30WhiteGapExit.EmptyEast (A+P*k) 2 := by
        simpa [exitBit, Rule30WhiteGapExit.exitBit] using s
      cases z : exitBit (A+P*k) <;> simp_all
    rw [eq]
    exact pair

theorem problem1_of_run_gap (h : RunGapTarget) : Rule30Prize.Problem1 :=
  reduction.2 (exit_bound_of_run_gap h)

end Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
open Rule30Jen

private theorem complementary_ep {f g : Nat → Bool} (h : ∀ k, f k = !g k) :
    EventuallyPeriodic f ↔ EventuallyPeriodic g := by
  constructor
  · rintro ⟨T,P,hP,p⟩
    exact ⟨T,P,hP,fun k hk => by
      have e := congrArg Bool.not (p k hk)
      simpa only [h, Bool.not_not] using e⟩
  · rintro ⟨T,P,hP,p⟩
    exact ⟨T,P,hP,fun k hk => by rw [h, h, p k hk]⟩

/-- Exact, narrower target: periodicity of the first eastern column on
the selected frozen white phase, not periodicity of the whole column. -/
theorem frozen_exit_iff_east {A P : Nat}
    (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0) (fr : Frozen A P) :
    Low (sampleAt A P exitBit) ↔
      EventuallyPeriodic (sampleAt A P (fun t => cell t 1)) := by
  rw [low_iff]
  constructor
  · intro h
    rcases exit_or_constant per fr with white | comp
    · exact ⟨0,1,by decide,fun k _ => (white _).trans (white k).symm⟩
    · exact (complementary_ep (f := sampleAt A P exitBit)
        (g := sampleAt A P (fun t => cell t 1)) comp).1 h
  · intro p
    apply Classical.byContradiction
    intro bad
    have comp (k : Nat) :
        sampleAt A P exitBit k = !sampleAt A P (fun t => cell t 1) k := by
      change exitBit (A+P*k) = !cell (A+P*k) 1
      unfold exitBit
      rw [fixedAt per (Nat.le_refl A) k 1]
      cases nc : cell (A+1) 0 with
      | true => simp
      | false =>
        have one := frozen_east_or per fr nc bad k
        cases e : cell (A+P*k) 1 <;> cases g : cell (A+P*k) 2 <;> simp_all
    exact bad ((complementary_ep comp).2 p)

def FrozenEastTarget : Prop :=
  ∀ A P : Nat, 0 < P → (∀ t ≥ A, cell (t+P) 0 = cell t 0) →
    Frozen A P → EventuallyPeriodic (sampleAt A P (fun t => cell t 1))

theorem exit_bound_iff_frozen_east : ExitBound ↔ FrozenEastTarget := by
  constructor
  · exact fun h A P pos per fr => (frozen_exit_iff_east per fr).1 (h A P pos per fr)
  · exact fun h A P pos per fr => (frozen_exit_iff_east per fr).2 (h A P pos per fr)

end Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
