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
