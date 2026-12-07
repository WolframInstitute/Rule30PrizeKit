module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Mahler finite-difference degree dynamics and global tower-exponential doubling ceiling in Rule 30

Develops the unconditional mod-2 finite-difference (Mahler `Δ`-degree) theory for Rule 30
right-edge rays `ray x edge d t = evol x t (edge + t - d)` across every initial configuration
`x : Int → Bool` with a rightmost black cell (`x edge = true`, `∀ j > edge, x j = false`):

1. **Exact dyadic degree & non-cancellation (`dyadic_difference`, `anti_iff_degree`,
   `period_iff_degree_lt`, `degree_of_dyadic_period`, `or_difference`, `post_doubling_degree`,
   `post_doubling_constant`):** A trace `f` is `2^e`-anti-periodic iff it has exact Mahler degree
   `2^e`, and `2^e`-periodic iff its degree is `< 2^e`. Under `w (t + 1) = w t ^^ (u t || v t)`
   with `u` `2^e`-anti-periodic and `v` `2^e`-periodic of positive degree `r`, the next ray has
   exact degree `1 + 2^e + r` without any no-halving assumption.
2. **Deficit descent & third-doubling veto (`deficit_step`, `double_doubling_degree`,
   `moving_right_no_third`):** Along an alternating run, the deficit `2^e - deg(v)` drops by `1`
   per step, triggering the next doubling iff `gap = 1`; two consecutive dyadic doublings force
   exact degree `3 * 2^e + 1` and veto a third doubling for every `e ≥ 0` in the physical moving
   frame.
3. **Global record potential & tower ceiling (`jump`, `tower_ceiling`, `running_spec`,
   `physical_jump`, `physical_tower_ceiling`):** Letting `E(n) = running (physical x edge) n` be
   the least common dyadic period exponent of rays `0, …, n` and `Φ(n) = 2 * E(n) - n`,
   successive first hits `M ≥ 2` and `M + 1` of `Φ` satisfy exact tower-scale excursion jumps,
   yielding the uniform global ceiling `2 * E(n) - n ≤ k + 1` for every depth `n ≤ tower k`
   (`tower 0 = 1`, `tower (k + 1) = 2 ^ tower k`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics

open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)

/-- `f` is periodic with period `H`. -/
def Period (H : Nat) (f : Nat → Bool) : Prop := ∀ t, f (t + H) = f t

/-- `f` is anti-periodic with half-period `H`. -/
def AntiPeriod (H : Nat) (f : Nat → Bool) : Prop := ∀ t, f (t + H) = !f t

/-! ## Part 1: Finite-difference Mahler degree and exact post-doubling laws -/

abbrev Trace := Nat → Bool

def difference : Nat → Trace → Trace
  | 0, f => f
  | n+1, f => fun t => difference n f (t+1) ^^ difference n f t

/-- A difference of order `n` is identically one. Its next difference
vanishes, so this is exact (nonzero) Mahler degree `n`. -/
def HasDegree (f : Trace) (n : Nat) : Prop := ∀ t, difference n f t=true

private theorem diff_add (a b : Nat) (f : Trace) :
    difference (a+b) f=difference b (difference a f) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    funext t
    change (difference (a+b) f (t+1) ^^ difference (a+b) f t)=_
    rw [ih]
    rfl

private theorem diff_const_succ (n : Nat) (b : Bool) :
    difference (n+1) (fun _=>b)=(fun _=>false) := by
  induction n with
  | zero => funext t; cases b <;> rfl
  | succ n ih =>
    funext t
    change (difference (n+1) (fun _=>b) (t+1) ^^ difference (n+1) (fun _=>b) t)=false
    rw [ih]
    rfl

private theorem diff_zero (n : Nat) :
    difference n (fun _=>false)=(fun _=>false) := by
  cases n with
  | zero => rfl
  | succ n => exact diff_const_succ n false

private theorem diff_xor (n : Nat) (f g : Trace) :
    difference n (fun t=>f t ^^ g t)=
      (fun t=>difference n f t ^^ difference n g t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    change (difference n (fun s=>f s ^^ g s) (t+1) ^^
      difference n (fun s=>f s ^^ g s) t)=_
    rw [ih]
    simp only [difference]
    cases difference n f (t+1) <;> cases difference n f t <;>
      cases difference n g (t+1) <;> cases difference n g t <;> rfl

private theorem diff_not {n : Nat} (pos : 0<n) (f : Trace) :
    difference n (fun t=> !f t)=difference n f := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  have comp : (fun t=> !f t)=(fun t=>f t ^^ true) := by
    funext t
    cases f t <;> rfl
  rw [comp,diff_xor,diff_const_succ]
  funext t
  exact Bool.xor_false _

/-- In characteristic two a dyadic difference is exactly one time shift
XOR the original signal. -/
theorem dyadic_difference (e : Nat) (f : Trace) (t : Nat) :
    difference (2^e) f t=(f (t+2^e) ^^ f t) := by
  induction e generalizing f t with
  | zero => rfl
  | succ e ih =>
    let h := 2^e
    have twice : 2^(e+1)=h+h := by rw [Nat.pow_succ]; omega
    rw [twice,diff_add]
    change difference (2^e) (difference (2^e) f) t=_
    rw [ih,ih,ih]
    rw [show t+h+h=t+(h+h) by omega]
    cases f (t+(h+h)) <;> cases f (t+h) <;> cases f t <;> rfl

theorem anti_iff_degree (e : Nat) (f : Trace) :
    AntiPeriod (2^e) f ↔ HasDegree f (2^e) := by
  constructor <;> intro hyp t
  · rw [dyadic_difference,hyp t]
    cases f t <;> rfl
  · have bit := hyp t
    rw [dyadic_difference] at bit
    generalize f t=a at bit ⊢
    generalize f (t+2^e)=b at bit ⊢
    cases a <;> cases b <;> simp_all

theorem period_iff_degree_lt {d : Nat} {f : Trace} (degree : HasDegree f d) (e : Nat) :
    Period (2^e) f ↔ d<2^e := by
  constructor
  · intro per
    by_cases small : d<2^e
    · exact small
    have zero : difference (2^e) f=(fun _=>false) := by
      funext t
      rw [dyadic_difference,per t]
      exact Bool.xor_self _
    have dec := degree 0
    rw [show d=2^e+(d-2^e) by omega,diff_add,zero,diff_zero] at dec
    cases dec
  · intro small t
    have top : difference d f=(fun _=>true) := funext degree
    have sum : 2^e=d+((2^e-d-1)+1) := by omega
    have zero : difference (2^e) f t=false := by
      rw [sum,diff_add,top,diff_const_succ]
    rw [dyadic_difference] at zero
    have eq (a b : Bool) : (a^^b)=false → a=b := by
      cases a <;> cases b <;> decide
    exact eq _ _ zero

private theorem degree_before_zero {f : Trace} (nonzero : ∃ t,f t=true) :
    ∀ n, difference n f=(fun _=>false) → ∃ r<n,HasDegree f r
  | 0,zero => by
    obtain ⟨t,one⟩ := nonzero
    exact False.elim (Bool.noConfusion ((congrFun zero t).symm.trans one))
  | n+1,zero => by
    by_cases prior : difference n f=(fun _=>false)
    · obtain ⟨r,fit,val⟩ := degree_before_zero nonzero n prior
      exact ⟨r,by omega,val⟩
    · refine ⟨n,by omega,?_⟩
      have falls (t : Nat) : difference n f (t+1)=difference n f t := by
        have bit := congrFun zero t
        change (difference n f (t+1) ^^ difference n f t)=false at bit
        have eq (a b : Bool) : (a^^b)=false → a=b := by
          cases a <;> cases b <;> decide
        exact eq _ _ bit
      have constant (t : Nat) : difference n f t=difference n f 0 := by
        induction t with
        | zero => rfl
        | succ t ih => exact (falls t).trans ih
      intro t
      rw [constant t]
      cases initial : difference n f 0 with
      | true => rfl
      | false =>
        exact False.elim (prior (funext fun s=>(constant s).trans initial))

theorem degree_of_dyadic_period {f : Trace} {e : Nat} (periodic : Period (2^e) f)
    (nonzero : ∃ t,f t=true) : ∃ r<2^e,HasDegree f r := by
  apply degree_before_zero nonzero
  funext t
  rw [dyadic_difference,periodic t]
  exact Bool.xor_self _

/-- If the newer predecessor flips after `2^e` and the older predecessor
repeats, the dyadic difference of their OR is the complement of the older
predecessor. This is the exact noncancellation identity. -/
theorem or_difference (e : Nat) {u v : Trace}
    (anti : AntiPeriod (2^e) u) (periodic : Period (2^e) v) :
    difference (2^e) (fun t=>u t || v t)=(fun t=> !v t) := by
  funext t
  rw [dyadic_difference]
  change ((u (t+2^e) || v (t+2^e)) ^^ (u t || v t))= !v t
  rw [anti t,periodic t]
  cases u t <;> cases v t <;> rfl

private theorem difference_step {u v w : Trace}
    (step : ∀ t,w (t+1)=(w t ^^ (u t || v t))) :
    difference 1 w=(fun t=>u t || v t) := by
  funext t
  change (w (t+1) ^^ w t)=(u t || v t)
  rw [step]
  cases w t <;> cases u t <;> cases v t <;> rfl

/-- The older predecessor has positive degree `r`. The next ray has
exact degree `1 + 2^e + r`, without a no-halving assumption. -/
theorem post_doubling_degree (e : Nat) {u v w : Trace} {r : Nat} (pos : 0<r)
    (anti : AntiPeriod (2^e) u) (periodic : Period (2^e) v) (degree : HasDegree v r)
    (step : ∀ t,w (t+1)=(w t ^^ (u t || v t))) :
    HasDegree w (1+2^e+r) := by
  intro t
  rw [diff_add,diff_add,difference_step step,or_difference e anti periodic,diff_not pos]
  exact degree t

/-- Exact exceptional cases when the older predecessor is constant. -/
theorem post_doubling_constant (e : Nat) {u v w : Trace} {b : Bool}
    (anti : AntiPeriod (2^e) u) (constant : ∀ t,v t=b)
    (step : ∀ t,w (t+1)=(w t ^^ (u t || v t))) :
    HasDegree w (if b then 1 else 1+2^e) := by
  cases b with
  | false =>
    intro t
    change difference (1+2^e) w t=true
    have per : Period (2^e) v := fun t=>(constant _).trans (constant t).symm
    rw [diff_add,difference_step step,or_difference e anti per]
    simp [constant t]
  | true =>
    intro t
    change difference 1 w t=true
    rw [difference_step step]
    simp [constant t]

/-- Along an alternating run the positive deficit from the dyadic
top degree falls by one. A deficit of one produces a flip at the
next dyadic shift; larger deficits leave the next shift periodic. -/
theorem deficit_step (e : Nat) {u v w : Trace} {gap : Nat}
    (positive : 0<gap) (inside : gap<2^e)
    (anti : AntiPeriod (2^e) u) (degree : HasDegree v (2^e-gap))
    (step : ∀ t,w (t+1)=(w t ^^ (u t || v t))) :
    HasDegree w (2^(e+1)-(gap-1)) ∧
      (AntiPeriod (2^(e+1)) w ↔ gap=1) ∧
      (Period (2^(e+1)) w ↔ 1<gap) := by
  have per := (period_iff_degree_lt degree e).mpr (by omega)
  have exactDegree := post_doubling_degree e (by omega) anti per degree step
  rw [show 1+2^e+(2^e-gap)=2^(e+1)-(gap-1) by rw [Nat.pow_succ]; omega] at exactDegree
  have criterion := period_iff_degree_lt exactDegree (e+1)
  have equal : 2^(e+1)-(gap-1)<2^(e+1) ↔ 1<gap := by
    have cap : 2^e≤2^(e+1) := by rw [Nat.pow_succ]; omega
    omega
  refine ⟨exactDegree,?_,criterion.trans equal⟩
  constructor
  · intro flips
    by_cases one : gap=1
    · exact one
    have same := (criterion.trans equal).mpr (by omega) 0
    have clash := same.symm.trans (flips 0)
    generalize w 0=a at clash
    cases a <;> contradiction
  · intro one
    apply (anti_iff_degree (e+1) w).mpr
    simpa only [one,Nat.sub_self,Nat.sub_zero] using exactDegree

/-- Two successive flips at dyadic half-periods `2^e`, `2^(e+1)`
force the exact third-ray degree. For `e≥1` its period divides
`2^(e+2)`, ruling out a third doubling in that range. -/
theorem double_doubling_degree (e : Nat) {u v w : Trace}
    (first : AntiPeriod (2^e) v) (second : AntiPeriod (2^(e+1)) u)
    (step : ∀ t,w (t+1)=(w t ^^ (u t || v t))) :
    HasDegree w (3*2^e+1) ∧ (1≤e → Period (2^(e+2)) w) := by
  have per : Period (2^(e+1)) v := by
    intro t
    rw [show t+2^(e+1)=t+2^e+2^e by rw [Nat.pow_succ]; omega,
      first,first,Bool.not_not]
  have exactDegree := post_doubling_degree (e+1) (Nat.two_pow_pos e) second per
    ((anti_iff_degree e v).mp first) step
  rw [show 1+2^(e+1)+2^e=3*2^e+1 by rw [Nat.pow_succ]; omega] at exactDegree
  refine ⟨exactDegree,fun big=>(period_iff_degree_lt exactDegree (e+2)).mpr ?_⟩
  have power : 2^1≤2^e := Nat.pow_le_pow_right (by decide) big
  rw [Nat.pow_add]
  omega

private theorem base_double_impossible {s r q v u : Trace}
    (base : Period 1 q) (first : AntiPeriod 1 v) (second : AntiPeriod 2 u)
    (qstep : ∀ t,q (t+1)=(q t ^^ (r t || s t)))
    (vstep : ∀ t,v (t+1)=(v t ^^ (q t || r t)))
    (ustep : ∀ t,u (t+1)=(u t ^^ (v t || q t))) : False := by
  cases q0 : q 0 with
  | false =>
    have same : q 1=q 0 := base 0
    have ghost := qstep 0
    have rv : r 0=false := by
      rw [same,q0] at ghost
      have forced (a b : Bool) : false=(false^^(a||b)) → a=false := by
        cases a <;> cases b <;> decide
      exact forced _ _ ghost
    have clash := (first 0).symm.trans (vstep 0)
    rw [q0,rv] at clash
    generalize v 0=a at clash
    cases a <;> contradiction
  | true =>
    have q1 : q 1=true := (base 0).trans q0
    have cycle : u 2=u 0 := by
      have at1 := ustep 1
      have at0 := ustep 0
      simp only [q1,q0,Bool.or_true] at at1 at0
      rw [at1,at0]
      cases u 0 <;> rfl
    have clash := cycle.symm.trans (second 0)
    generalize u 0=a at clash
    cases a <;> contradiction


def ray (x : Int→Bool) (edge d : Int) (t : Nat) : Bool :=
  evol x t (edge+t-d)

theorem moving_ray_step (x : Int→Bool) (edge d : Int) (t : Nat) :
    ray x edge d (t+1)=
      (ray x edge d t ^^ (ray x edge (d-1) t || ray x edge (d-2) t)) := by
  unfold ray
  rw [evol,rule]
  rw [show edge+(↑(t+1):Int)-d-1=edge+t-d by omega,
    show edge+(↑(t+1):Int)-d=edge+t-(d-1) by omega,
    show edge+(↑t:Int)-(d-1)+1=edge+t-(d-2) by omega]

/-- For the physical moving frame, two consecutive dyadic doublings
never lead to a third. At period one the two-step doubling premise
already contradicts the recurrence of the preceding constant ray. -/
theorem moving_right_no_third (x : Int→Bool) (edge d : Int) (e : Nat)
    (base : Period (2^e) (ray x edge (d-2)))
    (first : AntiPeriod (2^e) (ray x edge (d-1)))
    (second : AntiPeriod (2^(e+1)) (ray x edge d)) :
    Period (2^(e+2)) (ray x edge (d+1)) := by
  cases e with
  | zero =>
    have qstep t := moving_ray_step x edge (d-2) t
    have vstep t := moving_ray_step x edge (d-1) t
    have ustep t := moving_ray_step x edge d t
    simp only [show d-2-1=d-3 by omega,show d-2-2=d-4 by omega] at qstep
    simp only [show d-1-1=d-2 by omega,show d-1-2=d-3 by omega] at vstep
    exact False.elim (base_double_impossible base first second qstep vstep ustep)
  | succ e =>
    have next t := moving_ray_step x edge (d+1) t
    simp only [show d+1-1=d by omega,show d+1-2=d-1 by omega] at next
    exact (double_doubling_degree (e+1) first second next).2 (by omega)

/-! ## Part 2: Abstract record potential, first-hit jumps, and tower ceiling -/

/-- The exponent records one common dyadic period for all rays so far.
    Only the local step laws and the first three exponents are needed
    for the first-hit estimate. -/
structure Record where
  v : Nat→Trace
  exp : Nat→Nat
  step : ∀ n t, v (n+2) (t+1)=(v (n+2) t ^^ (v (n+1) t || v n t))
  inc : ∀ n, exp (n+1)=exp n ∨ exp (n+1)=exp n+1
  periodic : ∀ n, exp (n+1)=exp n → Period (2^exp n) (v (n+1))
  anti : ∀ n, exp (n+1)=exp n+1 → AntiPeriod (2^exp n) (v (n+1))
  base : exp 0=0 ∧ exp 1=1 ∧ exp 2=1

def potential (r : Record) (n : Nat) : Int := 2*(r.exp n : Int)-n

def FirstHit (r : Record) (h n : Nat) : Prop :=
  potential r n=h ∧ ∀ j<n,potential r j<h

private theorem period_anti_clash {s : Trace} {h : Nat}
    (per : Period h s) (anti : AntiPeriod h s) : False := by
  have both := (per 0).symm.trans (anti 0)
  generalize s 0=b at both
  cases b <;> contradiction

private theorem periodic_step (r : Record) (n : Nat)
    (per : Period (2^r.exp n) (r.v (n+1))) : r.exp (n+1)=r.exp n := by
  rcases r.inc n with same|more
  · exact same
  · exact False.elim (period_anti_clash per (r.anti n more))

private theorem anti_step (r : Record) (n : Nat)
    (anti : AntiPeriod (2^r.exp n) (r.v (n+1))) : r.exp (n+1)=r.exp n+1 := by
  rcases r.inc n with same|more
  · exact False.elim (period_anti_clash (r.periodic n same) anti)
  · exact more

private theorem nondecreasing (r : Record) {m n : Nat} (le : m≤n) : r.exp m≤r.exp n := by
  induction n with
  | zero => simp [show m=0 by omega]
  | succ n ih =>
    by_cases eq : m=n+1
    · simp [eq]
    · have prior := ih (by omega)
      rcases r.inc n with same|more <;> omega

private theorem step_up (r : Record) (n : Nat)
    (more : r.exp (n+1)=r.exp n+1) : potential r (n+1)=potential r n+1 := by
  unfold potential
  omega

private theorem step_down (r : Record) (n : Nat)
    (same : r.exp (n+1)=r.exp n) : potential r (n+1)=potential r n-1 := by
  unfold potential
  omega

private theorem below_first_max (p : Nat→Prop) (bound : Nat) (hit : ∃ j≤bound,p j) :
    ∃ j≤bound,p j ∧ ∀ i, j<i → i≤bound → ¬p i := by
  classical
  induction bound with
  | zero =>
    obtain ⟨j,fit,atJ⟩ := hit
    exact ⟨j,fit,atJ,fun _ above below=>False.elim (by omega)⟩
  | succ bound ih =>
    by_cases top : p (bound+1)
    · exact ⟨bound+1,by omega,top,fun _ above below=>False.elim (by omega)⟩
    · have earlier : ∃ j≤bound,p j := by
        obtain ⟨j,fit,atJ⟩ := hit
        have ne : j≠bound+1 := fun eq=>top (eq ▸ atJ)
        exact ⟨j,by omega,atJ⟩
      obtain ⟨j,fit,atJ,none⟩ := ih earlier
      refine ⟨j,by omega,atJ,fun i above below atI=>?_⟩
      by_cases edge : i=bound+1
      · exact top (edge ▸ atI)
      · exact none i above (by omega) atI

private theorem prior_small (r : Record) {M d : Nat} (big : 2≤M) (hit : FirstHit r M d) :
    4≤d ∧ 3≤r.exp d ∧ potential r (d-2)=(M : Int)-2 ∧ r.exp (d-2)+2=r.exp d := by
  obtain ⟨atD,first⟩ := hit
  have base0 : potential r 0=0 := by simp [potential,r.base.1]
  have base1 : potential r 1=1 := by simp [potential,r.base.2.1]
  have base2 : potential r 2=0 := by simp [potential,r.base.2.2]
  have base3 : potential r 3≤1 := by
    rcases r.inc 2 with same|more
    · have p := step_down r 2 same
      change potential r 3=potential r 2-1 at p
      omega
    · have p := step_up r 2 more
      change potential r 3=potential r 2+1 at p
      omega
  have depth : 4≤d := by
    apply Classical.byContradiction
    intro early
    have choices : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases choices with h|h|h|h <;> rw [h] at atD <;> omega
  have dd : d-1+1=d := by omega
  have prev : r.exp d=r.exp (d-1)+1 := by
    have small := first (d-1) (by omega)
    rcases r.inc (d-1) with same|more
    · have fell := step_down r (d-1) same
      rw [dd] at fell
      omega
    · simpa only [dd] using more
  have prevP : potential r (d-1)=(M : Int)-1 := by
    have p := step_up r (d-1) (by rwa [dd])
    rw [dd] at p
    omega
  have dd2 : d-2+1=d-1 := by omega
  have prev2 : r.exp (d-1)=r.exp (d-2)+1 := by
    have small := first (d-2) (by omega)
    rcases r.inc (d-2) with same|more
    · have fell := step_down r (d-2) same
      rw [dd2] at fell
      omega
    · simpa only [dd2] using more
  have prevP2 := step_up r (d-2) (by rwa [dd2])
  rw [dd2] at prevP2
  unfold potential at atD
  omega

private theorem rigid {r : Record} {M lo stop : Nat} (first : FirstHit r (M+1) stop)
    (lower : lo<stop) (atLo : potential r lo=(M : Int)-2)
    (last : ∀ n,lo<n → n<stop → (M : Int)-2<potential r n)
    (expPos : 1≤r.exp lo) :
    stop=lo+2^(r.exp lo+1)+1 ∧ r.exp stop=r.exp lo+2^r.exp lo+2 := by
  let e := r.exp lo
  let q := 2^e
  have q2 : 2≤q := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) expPos
  have band (n : Nat) (above : lo<n) (below : n<stop) :
      potential r n=(M : Int)-1 ∨ potential r n=M := by
    have low := last n above below
    have high := first.2 n below
    omega
  have rise (n : Nat) (past : lo≤n) (before : n<stop)
      (low : potential r n≤(M : Int)-1) : r.exp (n+1)=r.exp n+1 := by
    rcases r.inc n with same|more
    · have fell := step_down r n same
      by_cases finish : n+1=stop
      · rw [finish,first.1] at fell
        omega
      · have stays := band (n+1) (by omega) (by omega)
        omega
    · exact more
  have jump1 := rise lo (by omega) lower (by omega)
  have p1 := step_up r lo jump1
  have l1 : lo+1<stop := by
    apply Classical.byContradiction
    intro endNow
    rw [show lo+1=stop by omega,first.1] at p1
    omega
  have jump2 := rise (lo+1) (by omega) l1 (by omega)
  have p2 := step_up r (lo+1) jump2
  rw [show lo+1+1=lo+2 by omega] at p2 jump2
  have l2 : lo+2<stop := by
    apply Classical.byContradiction
    intro endNow
    rw [show lo+2=stop by omega,first.1] at p2
    omega
  have e2 : r.exp (lo+2)=e+2 := by dsimp [e]; omega
  have double := double_doubling_degree e (r.anti lo jump1)
    (by simpa only [jump1] using r.anti (lo+1) jump2) (r.step (lo+1))
  have per3 : Period (2^r.exp (lo+2)) (r.v (lo+2+1)) := by
    rw [e2,show lo+2+1=lo+1+2 by omega]
    exact double.2 expPos
  have jump3 := periodic_step r (lo+2) per3
  have p3 := step_down r (lo+2) jump3
  rw [show lo+2+1=lo+3 by omega] at p3 jump3
  have l3 : lo+3<stop := by
    apply Classical.byContradiction
    intro endNow
    rw [show lo+3=stop by omega,first.1] at p3
    omega
  have baseDeg : HasDegree (r.v (lo+3)) (2^(e+2)-(q-1)) := by
    rw [show lo+3=lo+1+2 by omega,Nat.pow_add]
    have arithmetic : 2^e*2^2-(q-1)=3*2^e+1 := by dsimp [q] at *; omega
    rw [arithmetic]
    exact double.1
  have iterate : ∀ i≤q-2, let n := lo+3+2*i
      n<stop ∧ potential r n=(M : Int)-1 ∧ r.exp n=e+2+i ∧
        HasDegree (r.v n) (2^(e+2+i)-(q-1-i)) := by
    intro i fit
    induction i with
    | zero =>
      dsimp
      exact ⟨l3,by omega,by omega,baseDeg⟩
    | succ i ih =>
      let n := lo+3+2*i
      have state : n<stop ∧ potential r n=(M : Int)-1 ∧ r.exp n=e+2+i ∧
          HasDegree (r.v n) (2^(e+2+i)-(q-1-i)) := ih (by omega)
      obtain ⟨alive,pn,en,deg⟩ := state
      have dn := rise n (by dsimp [n]; omega) alive (by omega)
      have nn := step_up r n dn
      have alive1 : n+1<stop := by
        apply Classical.byContradiction
        intro done
        rw [show n+1=stop by omega,first.1] at nn
        omega
      have bound : q≤2^(e+2+i) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
      have anti : AntiPeriod (2^(e+2+i)) (r.v (n+1)) := by
        simpa only [en] using r.anti n dn
      have move := deficit_step (e+2+i) (gap:=q-1-i) (by omega) (by omega) anti deg (r.step n)
      have per : Period (2^r.exp (n+1)) (r.v (n+1+1)) := by
        rw [dn,en,show n+1+1=n+2 by omega]
        exact move.2.2.mpr (by omega)
      have nextEq := periodic_step r (n+1) per
      have pn2 := step_down r (n+1) nextEq
      rw [show n+1+1=n+2 by omega] at pn2 nextEq
      have alive2 : n+2<stop := by
        apply Classical.byContradiction
        intro done
        rw [show n+2=stop by omega,first.1] at pn2
        omega
      have offset : lo+3+2*(i+1)=n+2 := by dsimp [n]; omega
      dsimp only
      rw [offset]
      exact ⟨alive2,by rw [pn2,nn,pn]; omega,by rw [nextEq,dn,en]; omega,by
        simpa only [show q-1-i-1=q-1-(i+1) by omega,
          show e+2+i+1=e+2+(i+1) by omega] using move.1⟩
  let i := q-2
  let n := lo+3+2*i
  obtain ⟨alive,pn,en,deg⟩ : n<stop ∧ potential r n=(M : Int)-1 ∧ r.exp n=e+2+i ∧
      HasDegree (r.v n) (2^(e+2+i)-(q-1-i)) := iterate i (Nat.le_refl _)
  have dn := rise n (by dsimp [n]; omega) alive (by omega)
  have pn1 := step_up r n dn
  have alive1 : n+1<stop := by
    apply Classical.byContradiction
    intro done
    rw [show n+1=stop by omega,first.1] at pn1
    omega
  have bound : q≤2^(e+2+i) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
  have gap : q-1-i=1 := by dsimp [i]; omega
  have anti : AntiPeriod (2^(e+2+i)) (r.v (n+1)) := by
    simpa only [en] using r.anti n dn
  have move := deficit_step (e+2+i) (gap:=q-1-i) (by omega) (by omega) anti deg (r.step n)
  have flips : AntiPeriod (2^r.exp (n+1)) (r.v (n+1+1)) := by
    rw [dn,en,show n+1+1=n+2 by omega]
    exact move.2.1.mpr gap
  have dn2 := anti_step r (n+1) flips
  have stopP := step_up r (n+1) dn2
  rw [show n+1+1=n+2 by omega] at stopP dn2
  have stopped : n+2=stop := by
    by_cases equal : n+2=stop
    · exact equal
    · have tooEarly := first.2 (n+2) (by omega)
      omega
  change stop=lo+2^(e+1)+1 ∧ r.exp stop=e+q+2
  have power : 2^(e+1)=2*q := by rw [Nat.pow_succ]; dsimp [q]; omega
  rw [power,←stopped]
  dsimp [n,i] at stopped ⊢
  constructor
  · omega
  · rw [dn2,dn,en]
    dsimp [i]
    omega

/-- Successive positive records force tower-scale separation on the
    original ordered family of rays. `FirstHit` includes strictness at
    every earlier depth. -/
theorem jump (r : Record) {M d stop : Nat} (big : 2≤M)
    (first : FirstHit r M d) (next : FirstHit r (M+1) stop) :
    ∃ lo, d-2≤lo ∧ lo<stop ∧ potential r lo=(M : Int)-2 ∧
      stop=lo+2^(r.exp lo+1)+1 ∧ r.exp stop=r.exp lo+2^r.exp lo+2 ∧
      r.exp d+2^(r.exp d-2)≤r.exp stop ∧ d+2^(r.exp d-1)-1≤stop := by
  have forward : d<stop := by
    by_cases equal : d=stop
    · have a := first.1
      rw [equal,next.1] at a
      omega
    · apply Classical.byContradiction
      intro backward
      have prior := first.2 stop (by omega)
      rw [next.1] at prior
      omega
  obtain ⟨dd,exp3,twoBefore,steps⟩ := prior_small r big first
  obtain ⟨lo,inRange,atMost,last⟩ := below_first_max (fun j=>potential r j≤(M : Int)-2)
    (stop-1) ⟨d-2,by omega,by simp [twoBefore]⟩
  have last' (n : Nat) (above : lo<n) (below : n<stop) : (M : Int)-2<potential r n :=
    Int.lt_of_not_ge (last n above (by omega))
  have loPos : lo<stop := by omega
  have loEq : potential r lo=(M : Int)-2 := by
    have after : (M : Int)-2<potential r (lo+1) := by
      by_cases finish : lo+1=stop
      · rw [finish,next.1]; omega
      · exact last' (lo+1) (by omega) (by omega)
    rcases r.inc lo with same|more
    · have p := step_down r lo same
      omega
    · have p := step_up r lo more
      omega
  have beforeLo : d-2≤lo := by
    apply Classical.byContradiction
    intro wrong
    have high := last' (d-2) (by omega) (by omega)
    omega
  have expLo := nondecreasing r beforeLo
  obtain ⟨duration,height⟩ := rigid next loPos loEq last' (by omega)
  have lowerPower : 2^(r.exp d-2)≤2^r.exp lo := Nat.pow_le_pow_right (by decide) (by omega)
  have lowerDuration : 2^(r.exp d-1)≤2^(r.exp lo+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨lo,beforeLo,loPos,loEq,duration,height,by omega,by omega⟩

private theorem first_exists (r : Record) (M : Nat) :
    ∀ n,(∃ j≤n,(M : Int)≤potential r j) →
    ∃ j≤n,FirstHit r M j := by
  intro n
  induction n with
  | zero =>
    rintro ⟨j,fit,high⟩
    rw [show j=0 by omega] at high
    have p : potential r 0=0 := by simp [potential,r.base.1]
    exact ⟨0,Nat.le_refl _,by omega,fun i fit=>False.elim (by omega)⟩
  | succ n ih =>
    rintro ⟨j,fit,observed⟩
    by_cases previous : ∃ i≤n,(M : Int)≤potential r i
    · obtain ⟨j,fit,hit⟩ := ih previous
      exact ⟨j,by omega,hit⟩
    · have before (i : Nat) (earlier : i<n+1) : potential r i<M := by
        apply Int.lt_of_not_ge
        intro h
        exact previous ⟨i,by omega,h⟩
      have high : (M : Int)≤potential r (n+1) := by
        by_cases equal : j=n+1
        · simpa only [equal] using observed
        · have h := before j (by omega)
          omega
      have prior := before n (by omega)
      have equal : potential r (n+1)=M := by
        rcases r.inc n with same|more
        · have step := step_down r n same
          omega
        · have step := step_up r n more
          omega
      exact ⟨n+1,Nat.le_refl _,equal,before⟩

def threshold : Nat→Nat
  | 0 => 3
  | k+1 => threshold k+2^(threshold k-2)

def tower : Nat→Nat
  | 0 => 1
  | k+1 => 2^tower k

private theorem threshold_lower (k : Nat) : k+3≤threshold k ∧ tower k+2≤threshold k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have power : 2^tower k≤2^(threshold k-2) :=
      Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
    have positive := Nat.two_pow_pos (threshold k-2)
    rw [threshold,tower]
    omega

private theorem at_first_hit (r : Record) (k : Nat) : ∀ n,FirstHit r (k+2) n → threshold k≤r.exp n := by
  induction k with
  | zero =>
    intro n hit
    exact (prior_small r (by decide) hit).2.1
  | succ k ih =>
    intro n hit
    have high : (k+2:Int)≤potential r n := by have h := hit.1; omega
    obtain ⟨d,_,before⟩ := first_exists r (k+2) n ⟨n,Nat.le_refl _,by omega⟩
    have prior := ih d before
    obtain ⟨_,_,_,_,_,_,growth,_⟩ := jump r (by omega : 2≤k+2) before
      (by simpa only [Nat.add_assoc] using hit)
    have power : 2^(threshold k-2)≤2^(r.exp d-2) :=
      Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
    rw [threshold]
    omega

/-- Reaching potential `k+2`, even after the initial hit, requires a
    tower-scale minimum exponent and depth. -/
theorem threshold_of_high (r : Record) (k n : Nat) (high : (k : Int)+2≤potential r n) :
    threshold k≤r.exp n ∧ 2*threshold k-(k+2)≤n := by
  obtain ⟨d,fit,hit⟩ := first_exists r (k+2) n ⟨n,Nat.le_refl _,by omega⟩
  have lower := at_first_hit r k d hit
  have later := nondecreasing r fit
  have exactDepth := hit.1
  unfold potential at exactDepth
  omega

/-- At any depth below a height-`k` tower of twos, the record potential
    is at most `k+1`. This is a log-star ceiling with tower height zero
    interpreted as one. -/
theorem tower_ceiling (r : Record) (k n : Nat) (small : n≤tower k) :
    potential r n≤(k : Int)+1 := by
  apply Classical.byContradiction
  intro high
  have lower := (threshold_of_high r k n (by omega)).2
  have big := threshold_lower k
  omega

/-! ## Part 3: Global physical specialization to finite-East Rule 30 rays -/

private theorem period_or_anti {p : Nat} {u v w : Trace}
    (up : Period p u) (vp : Period p v) (step : ∀ t,w (t+1)=(w t ^^ (u t || v t))) :
    Period p w ∨ AntiPeriod p w := by
  let f (t : Nat) := w (t+p) ^^ w t
  have fixed (t : Nat) : f t=f 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change (w (t+1+p) ^^ w (t+1))=f 0
      rw [show t+1+p=t+p+1 by omega,step (t+p),step t,up t,vp t,←ih]
      change (_ ^^ _)=(w (t+p) ^^ w t)
      cases w (t+p) <;> cases w t <;> cases u t <;> cases v t <;> rfl
  cases sign : f 0 with
  | false =>
    left
    intro t
    have bit := (fixed t).trans sign
    change (w (t+p) ^^ w t)=false at bit
    generalize w (t+p)=a at bit ⊢
    generalize w t=b at bit ⊢
    cases a <;> cases b <;> simp_all
  | true =>
    right
    intro t
    have bit := (fixed t).trans sign
    change (w (t+p) ^^ w t)=true at bit
    generalize w (t+p)=a at bit ⊢
    generalize w t=b at bit ⊢
    cases a <;> cases b <;> simp_all

private theorem doubled {s : Trace} {e : Nat} (per : Period (2^e) s) : Period (2^(e+1)) s := by
  intro t
  rw [show t+2^(e+1)=t+2^e+2^e by rw [Nat.pow_succ]; omega,per (t+2^e),per t]

private theorem anti_doubled {s : Trace} {e : Nat} (anti : AntiPeriod (2^e) s) :
    Period (2^(e+1)) s := by
  intro t
  rw [show t+2^(e+1)=t+2^e+2^e by rw [Nat.pow_succ]; omega,anti (t+2^e),anti t,Bool.not_not]

private theorem period_excludes_anti {s : Trace} {p : Nat}
    (per : Period p s) (anti : AntiPeriod p s) : False := by
  have clash := (per 0).symm.trans (anti 0)
  generalize s 0=b at clash
  cases b <;> contradiction

noncomputable def running (v : Nat→Trace) : Nat→Nat
  | 0 => 0
  | n+1 => by
    classical
    exact if Period (2^running v n) (v (n+1)) then running v n else running v n+1

theorem running_step (v : Nat→Trace) (n : Nat) :
    running v (n+1)=running v n ∨ running v (n+1)=running v n+1 := by
  by_cases h : Period (2^running v n) (v (n+1))
  · left; rw [running,ite_eq_left h]
  · right; rw [running,ite_eq_right h]

theorem per_of_same {v : Nat→Trace} {n : Nat}
    (same : running v (n+1)=running v n) : Period (2^running v n) (v (n+1)) := by
  by_cases h : Period (2^running v n) (v (n+1))
  · exact h
  · rw [running,ite_eq_right h] at same
    omega

private theorem not_per_of_rise {v : Nat→Trace} {n : Nat}
    (more : running v (n+1)=running v n+1) : ¬Period (2^running v n) (v (n+1)) := by
  intro h
  rw [running,ite_eq_left h] at more
  omega

def common (v : Nat→Trace) (n e : Nat) : Prop := ∀ k≤n,Period (2^e) (v k)

private theorem propagate {v : Nat→Trace} (mode : ∀ n, common v n (running v n) →
    Period (2^running v n) (v (n+1)) ∨ AntiPeriod (2^running v n) (v (n+1)))
    (start : Period 1 (v 0)) (n : Nat) : common v n (running v n) := by
  induction n with
  | zero => intro k hk; simpa [show k=0 by omega,running] using start
  | succ n ih =>
    intro k hk
    rcases running_step v n with same|more
    · rw [same]
      by_cases new : k=n+1
      · subst k; exact per_of_same same
      · exact ih k (by omega)
    · rw [more]
      by_cases new : k=n+1
      · subst k
        rcases mode n ih with per|anti
        · exact False.elim (not_per_of_rise more per)
        · exact anti_doubled anti
      · exact doubled (ih k (by omega))

theorem running_le_of_common {v : Nat→Trace} {n e : Nat} (per : common v n e) :
    running v n≤e := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    have prior := ih (fun k hk=>per k (by omega))
    by_cases eq : running v n=e
    · have this := per (n+1) (Nat.le_refl _)
      rw [←eq] at this
      rw [running,ite_eq_left this,eq]
      exact Nat.le_refl _
    · rcases running_step v n with same|more <;> omega

private theorem right_ray {x : Int→Bool} {edge : Int} (black : x edge=true)
    (white : ∀ j>edge,x j=false) : ∀ t,
    evol x t (edge+(t:Int))=true ∧ ∀ j>edge+(t:Int),evol x t j=false := by
  intro t
  induction t with
  | zero => simpa [evol] using And.intro black white
  | succ t ih =>
    constructor
    · rw [evol,rule,show edge+(↑(t+1):Int)-1=edge+t by omega,ih.1,
        ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    · intro j hj
      rw [evol,rule,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl

def physical (x : Int→Bool) (edge : Int) (n : Nat) : Trace := ray x edge (n:Int)

private theorem edge_black {x : Int→Bool} {edge : Int} (black : x edge=true)
    (white : ∀ j>edge,x j=false) (t : Nat) : physical x edge 0 t=true := by
  simpa [physical,ray] using (right_ray black white t).1

theorem physical_step (x : Int→Bool) (edge : Int) (n t : Nat) :
    physical x edge (n+2) (t+1)=(physical x edge (n+2) t ^^
      (physical x edge (n+1) t || physical x edge n t)) := by
  have h := moving_ray_step x edge ((n:Int)+2) t
  simpa only [physical,Int.natCast_add,show ((2:Nat):Int)=2 by rfl,show ((1:Nat):Int)=1 by rfl,
    show (n:Int)+2-1=(n:Int)+1 by omega,show (n:Int)+2-2=n by omega] using h

private theorem one_step {x : Int→Bool} {edge : Int} (black : x edge=true)
    (white : ∀ j>edge,x j=false) (t : Nat) :
    physical x edge 1 (t+1)= !physical x edge 1 t := by
  have h := moving_ray_step x edge 1 t
  have off : ray x edge (-1) t=false := by
    apply (right_ray black white t).2
    omega
  have on : ray x edge 0 t=true := edge_black black white t
  simp only [show (1:Int)-1=0 by decide,show (1:Int)-2= -1 by decide,on,off,Bool.true_or] at h
  change ray x edge 1 (t+1)= !ray x edge 1 t
  rw [h]
  cases ray x edge 1 t <;> rfl

private theorem mode {x : Int→Bool} {edge : Int} (black : x edge=true)
    (white : ∀ j>edge,x j=false) (n : Nat) (per : common (physical x edge) n
      (running (physical x edge) n)) :
    Period (2^running (physical x edge) n) (physical x edge (n+1)) ∨
      AntiPeriod (2^running (physical x edge) n) (physical x edge (n+1)) := by
  cases n with
  | zero => exact Or.inr (one_step black white)
  | succ n =>
    exact period_or_anti (per (n+1) (Nat.le_refl _)) (per n (by omega))
      (physical_step x edge n)

theorem running_spec {x : Int→Bool} {edge : Int} (black : x edge=true)
    (white : ∀ j>edge,x j=false) (n e : Nat) :
    common (physical x edge) n (running (physical x edge) n) ∧
    (common (physical x edge) n e → running (physical x edge) n≤e) := by
  have start : Period 1 (physical x edge 0) := fun t=>
    (edge_black black white (t+1)).trans (edge_black black white t).symm
  exact ⟨propagate (mode black white) start n,running_le_of_common⟩

noncomputable def record {x : Int→Bool} {edge : Int} (black : x edge=true)
    (white : ∀ j>edge,x j=false) : Record where
  v := physical x edge
  exp := running (physical x edge)
  step := physical_step x edge
  inc := running_step _
  periodic := fun _=>per_of_same
  anti n more := by
    have family := (running_spec black white n 0).1
    rcases mode black white n family with per|anti
    · exact False.elim (not_per_of_rise more per)
    · exact anti
  base := by
    classical
    have one : running (physical x edge) 1=1 := by
      have anti : AntiPeriod 1 (physical x edge 1) := one_step black white
      have no : ¬Period 1 (physical x edge 1) := fun per=>period_excludes_anti per anti
      rw [show (1:Nat)=0+1 by rfl,running]
      change (if Period 1 (physical x edge 1) then 0 else 1)=1
      rw [ite_eq_right no]
    have two : Period 2 (physical x edge 2) := by
      have flips (t : Nat) : physical x edge 2 (t+1)= !physical x edge 2 t := by
        have step := physical_step x edge 0 t
        simp only [Nat.zero_add,edge_black black white t,Bool.or_true] at step
        rw [step]
        cases physical x edge 2 t <;> rfl
      intro t
      rw [show t+2=t+1+1 by omega,flips (t+1),flips t,Bool.not_not]
    refine ⟨rfl,one,?_⟩
    have ready : Period (2^running (physical x edge) 1) (physical x edge (1+1)) := by
      rw [one]
      exact two
    rw [show (2:Nat)=1+1 by rfl,running,ite_eq_left ready,one]

/-- First-hit separation for the least common dyadic period of the
    physical rays, with only a finite eastern edge assumption. -/
theorem physical_jump {x : Int→Bool} {edge : Int} (black : x edge=true)
    (white : ∀ j>edge,x j=false) {M d stop : Nat} (big : 2≤M)
    (first : FirstHit (record black white) M d)
    (next : FirstHit (record black white) (M+1) stop) :
    let E := running (physical x edge)
    ∃ lo, d-2≤lo ∧ lo<stop ∧ potential (record black white) lo=(M : Int)-2 ∧
      stop=lo+2^(E lo+1)+1 ∧ E stop=E lo+2^E lo+2 ∧
      E d+2^(E d-2)≤E stop ∧ d+2^(E d-1)-1≤stop :=
  jump (record black white) big first next

theorem physical_tower_ceiling {x : Int→Bool} {edge : Int} (black : x edge=true)
    (white : ∀ j>edge,x j=false) (k n : Nat) (small : n≤tower k) :
    (2 : Int)*running (physical x edge) n-(n : Int)≤(k : Int)+1 :=
  tower_ceiling (record black white) k n small

end Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics
