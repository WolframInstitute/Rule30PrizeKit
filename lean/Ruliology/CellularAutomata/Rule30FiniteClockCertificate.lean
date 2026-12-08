module

public import Ruliology.CellularAutomata.Rule30ControlledResponse

/-!
# Finite temporal-profile certificates for arbitrary finite spatial widths

A checked pool of temporal profile pairs is closed under adjoining a column
on the left. Starting from the finite zero tail therefore covers every finite
width at the specified full clock. A separately checked property can propagate
a shorter head clock to every spatial column. The clock size is explicit;
this module does not establish an arbitrary-clock induction or a prize result.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FiniteClockCertificate

open Rule30ControlledResponse

structure Node where
  b : Nat
  c : Nat
  a0 : Nat
  a1 : Nat
deriving DecidableEq, Repr

def pat (P a t : Nat) : Bool := a.testBit (t%P)

def accum (u : Nat → Bool) : Nat → Bool
  | 0 => false
  | t+1 => xor (accum u t) (u t)

def forcing (P b c t : Nat) : Bool := pat P b t || pat P c t

def pairMem (pool : List Node) (b c : Nat) : Bool :=
  pool.any fun e => decide (e.b=b ∧ e.c=c)

theorem pairMem_iff (pool : List Node) (b c : Nat) :
    pairMem pool b c=true ↔ ∃ e, e∈pool ∧ e.b=b ∧ e.c=c := by
  simp [pairMem,List.any_eq_true]

def nodeCheck (P : Nat) (pool : List Node) (e : Node) : Bool :=
  ((List.range P).all fun t => decide (pat P e.a0 t=accum (forcing P e.b e.c) t)) &&
  ((List.range P).all fun t => decide (pat P e.a1 t= !accum (forcing P e.b e.c) t)) &&
  (if accum (forcing P e.b e.c) P then true
   else pairMem pool e.a0 e.b && pairMem pool e.a1 e.b)

def poolCheck (P : Nat) (pool : List Node) : Bool :=
  pairMem pool 0 0 && pool.all (nodeCheck P pool)

def Covered (P : Nat) (pool : List Node) (f g : Nat → Bool) : Prop :=
  ∃ e, e∈pool ∧ (∀ t, f t=pat P e.b t) ∧ (∀ t, g t=pat P e.c t)

theorem periodic_mod {P : Nat} {f : Nat → Bool}
    (h : ∀ t, f (t+P)=f t) : ∀ t, f t=f (t%P) := by
  intro t
  have key : ∀ n r, f (r+P*n)=f r := by
    intro n
    induction n with
    | zero => intro r; simp
    | succ n ih =>
        intro r
        rw [show r+P*(n+1)=(r+P*n)+P by rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc],h,ih]
  simpa only [Nat.mod_add_div] using key (t/P) (t%P)

theorem periodic_add_mul {P : Nat} {f : Nat → Bool}
    (h : ∀ t, f (t+P)=f t) : ∀ n t, f (t+P*n)=f t := by
  intro n
  induction n with
  | zero => intro t; simp
  | succ n ih =>
      intro t
      rw [show t+P*(n+1)=(t+P*n)+P by rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc],h,ih]

/-- On a purely periodic sequence an eventual period already holds from time zero. -/
theorem eventual_period_is_period (P H T : Nat) (hP : 0<P) (f : Nat → Bool)
    (hp : ∀ t, f (t+P)=f t) (he : ∀ t, T≤t → f (t+H)=f t) :
    ∀ t, f (t+H)=f t := by
  have bound : ∀ n, n≤P*n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ]; omega
  intro t
  have h := he (t+P*T) (by have := bound T; omega)
  rw [show t+P*T+H=(t+H)+P*T by omega,periodic_add_mul hp,periodic_add_mul hp] at h
  exact h

theorem accum_solution (f u : Nat → Bool)
    (hf : ∀ t, f (t+1)=xor (f t) (u t)) :
    ∀ t, f t=xor (f 0) (accum u t) := by
  intro t
  induction t with
  | zero => simp [accum]
  | succ t ih =>
      rw [hf,accum,ih]
      cases f 0 <;> cases accum u t <;> cases u t <;> rfl

theorem accum_return_false (P : Nat) (f u : Nat → Bool)
    (hf : ∀ t, f (t+1)=xor (f t) (u t)) (hp : f P=f 0) :
    accum u P=false := by
  have h := accum_solution f u hf P
  rw [hp] at h
  cases ha : f 0 <;> cases hb : accum u P <;> simp [ha,hb] at h ⊢

theorem pat_mod (P a t : Nat) : pat P a (t%P)=pat P a t := by
  simp [pat]

theorem covered_zero (P : Nat) (pool : List Node) (h : pairMem pool 0 0=true) :
    Covered P pool (fun _ => false) (fun _ => false) := by
  obtain ⟨e,he,hb,hc⟩ := (pairMem_iff pool 0 0).mp h
  refine ⟨e,he,?_,?_⟩ <;> intro t
  · rw [hb]; simp [pat]
  · rw [hc]; simp [pat]

theorem covered_predecessor (P : Nat) (hP : 0<P) (pool : List Node)
    (hcheck : poolCheck P pool=true) (f g h : Nat → Bool)
    (hf : ∀ t, f (t+1)=xor (f t) (g t || h t))
    (hp : ∀ t, f (t+P)=f t) (hcover : Covered P pool g h) :
    Covered P pool f g := by
  obtain ⟨e,he,hg,hh⟩ := hcover
  have hchecks : pairMem pool 0 0=true ∧ pool.all (nodeCheck P pool)=true := by
    simpa only [poolCheck,Bool.and_eq_true] using hcheck
  have hall := hchecks.2
  have hc := List.all_eq_true.mp hall e he
  simp only [nodeCheck,Bool.and_eq_true] at hc
  have hforce : ∀ t, f (t+1)=xor (f t) (forcing P e.b e.c t) := by
    intro t
    rw [hf,hg,hh]
    rfl
  have hret : accum (forcing P e.b e.c) P=false :=
    accum_return_false P f _ hforce (by simpa using hp 0)
  have hclosed : pairMem pool e.a0 e.b=true ∧ pairMem pool e.a1 e.b=true := by
    simpa only [hret,Bool.false_eq_true,ite_false,Bool.and_eq_true] using hc.2
  have hsol := accum_solution f _ hforce
  cases hf0 : f 0 with
  | false =>
      obtain ⟨a,ha,ha0,hab⟩ := (pairMem_iff pool e.a0 e.b).mp hclosed.1
      refine ⟨a,ha,?_,?_⟩
      · intro t
        rw [ha0,periodic_mod hp t,hsol,hf0]
        have ht := List.all_eq_true.mp hc.1.1 (t%P) (List.mem_range.mpr (Nat.mod_lt _ hP))
        have heq := of_decide_eq_true ht
        simpa only [Bool.false_xor,pat_mod] using heq.symm
      · intro t; rw [hab,hg]
  | true =>
      obtain ⟨a,ha,ha1,hab⟩ := (pairMem_iff pool e.a1 e.b).mp hclosed.2
      refine ⟨a,ha,?_,?_⟩
      · intro t
        rw [ha1,periodic_mod hp t,hsol,hf0]
        have ht := List.all_eq_true.mp hc.1.2 (t%P) (List.mem_range.mpr (Nat.mod_lt _ hP))
        have heq := of_decide_eq_true ht
        simpa only [Bool.true_xor,pat_mod] using heq.symm
      · intro t; rw [hab,hg]

/-- Pool closure covers every spatial width; no width bound is part of the certificate. -/
theorem covers_finite_family (P : Nat) (hP : 0<P) (pool : List Node)
    (hcheck : poolCheck P pool=true) (x : Nat → Nat → Bool) (W : Nat)
    (hstep : ∀ k t, x k (t+1)=xor (x k t) (x (k+1) t || x (k+2) t))
    (hper : ∀ k t, x k (t+P)=x k t)
    (hzero : ∀ k, W≤k → ∀ t, x k t=false) :
    ∀ k, Covered P pool (x k) (x (k+1)) := by
  have descend : ∀ n k, W≤k+n → Covered P pool (x k) (x (k+1)) := by
    intro n
    induction n with
    | zero =>
        intro k hk
        have h0 : x k=(fun _ => false) := funext (hzero k (by omega))
        have h1 : x (k+1)=(fun _ => false) := funext (hzero (k+1) (by omega))
        rw [h0,h1]
        have hchecks : pairMem pool 0 0=true ∧ pool.all (nodeCheck P pool)=true := by
          simpa only [poolCheck,Bool.and_eq_true] using hcheck
        exact covered_zero P pool hchecks.1
    | succ n ih =>
        intro k hk
        apply covered_predecessor P hP pool hcheck (x k) (x (k+1)) (x (k+2))
          (hstep k) (hper k)
        simpa only [Nat.add_assoc] using ih (k+1) (by omega)
  intro k
  exact descend W k (by omega)

def periodCheck (P H a : Nat) : Bool :=
  (List.range P).all fun t => decide (pat P a (t+H)=pat P a t)

theorem periodCheck_iff (P H a : Nat) (hP : 0<P) :
    periodCheck P H a=true ↔ ∀ t, pat P a (t+H)=pat P a t := by
  constructor
  · intro h t
    have hh := List.all_eq_true.mp h (t%P) (List.mem_range.mpr (Nat.mod_lt _ hP))
    have heq := of_decide_eq_true hh
    simpa only [pat,Nat.add_mod,Nat.mod_mod] using heq
  · intro h
    apply List.all_eq_true.mpr
    intro t ht
    exact decide_eq_true (h t)

def detectionCheck (P H : Nat) (pool : List Node) : Bool :=
  pool.all fun e => if periodCheck P H e.b then periodCheck P H e.c else true

theorem periodCheck_mod_clock (P H a : Nat) :
    periodCheck P (H%P) a=periodCheck P H a := by
  simp [periodCheck,pat,Nat.add_mod]

theorem detectionCheck_mod_clock (P H : Nat) (pool : List Node) :
    detectionCheck P (H%P) pool=detectionCheck P H pool := by
  simp only [detectionCheck,periodCheck_mod_clock]

theorem covered_period_propagates (P H : Nat) (hP : 0<P) (pool : List Node)
    (hdetect : detectionCheck P H pool=true) {f g : Nat → Bool}
    (hcover : Covered P pool f g) (hf : ∀ t, f (t+H)=f t) :
    ∀ t, g (t+H)=g t := by
  obtain ⟨e,he,hfcode,hgcode⟩ := hcover
  have hb : periodCheck P H e.b=true := (periodCheck_iff P H e.b hP).mpr (by
    intro t
    rw [← hfcode,← hfcode,hf])
  have hc := List.all_eq_true.mp hdetect e he
  simp only [hb,ite_true] at hc
  have hcp := (periodCheck_iff P H e.c hP).mp hc
  intro t
  rw [hgcode,hgcode,hcp]

/-- A successful detection check turns one head clock into a clock for every column. -/
theorem finite_family_clock_detected (P H : Nat) (hP : 0<P) (pool : List Node)
    (hcheck : poolCheck P pool=true) (hdetect : detectionCheck P H pool=true)
    (x : Nat → Nat → Bool) (W : Nat)
    (hstep : ∀ k t, x k (t+1)=xor (x k t) (x (k+1) t || x (k+2) t))
    (hper : ∀ k t, x k (t+P)=x k t)
    (hzero : ∀ k, W≤k → ∀ t, x k t=false)
    (hhead : ∀ t, x 0 (t+H)=x 0 t) : ∀ k t, x k (t+H)=x k t := by
  have covered := covers_finite_family P hP pool hcheck x W hstep hper hzero
  intro k
  induction k with
  | zero => exact hhead
  | succ k ih => exact covered_period_propagates P H hP pool hdetect (covered k) ih

theorem iterate_restart (x : State) (a : Nat) :
    ∀ b, iterate (iterate x a) b=iterate x (a+b)
  | 0 => rfl
  | b+1 => by rw [iterate,iterate_restart x a b]; rfl

theorem iterate_period_of_return (x : State) (P : Nat) (hp : iterate x P=x) :
    ∀ t, iterate x (t+P)=iterate x t := by
  intro t
  rw [Nat.add_comm t P,← iterate_restart,hp]

theorem iterate_zero_tail (x : State) (W : Nat) (hx : ∀ k, W≤k → x k=false) :
    ∀ t k, W≤k → iterate x t k=false := by
  intro t
  induction t with
  | zero => exact hx
  | succ t ih =>
      intro k hk
      change xor (iterate x t k) (iterate x t (k+1) || iterate x t (k+2))=false
      rw [ih k hk,ih (k+1) (by omega),ih (k+2) (by omega)]
      rfl

/-- Specialization to the actual triangular map, with finite support and full clock explicit. -/
theorem finite_state_clock_detected (P H : Nat) (hP : 0<P) (pool : List Node)
    (hcheck : poolCheck P pool=true) (hdetect : detectionCheck P H pool=true)
    (x : State) (W : Nat) (hx : ∀ k, W≤k → x k=false)
    (hfull : iterate x P=x)
    (hhead : ∀ t, iterate x (t+H) 0=iterate x t 0) : iterate x H=x := by
  have hper := iterate_period_of_return x P hfull
  have hfin := iterate_zero_tail x W hx
  have hall := finite_family_clock_detected P H hP pool hcheck hdetect
    (fun k t => iterate x t k) W (fun _ _ => rfl)
    (fun k t => congrFun (hper t) k) (fun k hk t => hfin t k hk) hhead
  funext k
  simpa only [Nat.zero_add,iterate] using hall k 0

theorem finite_state_eventual_clock_detected (P H : Nat) (hP : 0<P) (pool : List Node)
    (hcheck : poolCheck P pool=true) (hdetect : detectionCheck P H pool=true)
    (x : State) (W T : Nat) (hx : ∀ k, W≤k → x k=false)
    (hfull : iterate x P=x)
    (hhead : ∀ t, T≤t → iterate x (t+H) 0=iterate x t 0) : iterate x H=x := by
  apply finite_state_clock_detected P H hP pool hcheck hdetect x W hx hfull
  exact eventual_period_is_period P H T hP (fun t => iterate x t 0)
    (fun t => congrFun (iterate_period_of_return x P hfull t) 0) hhead

/-! ## Multi-period shift invariance of `pat` and XOR-linearity of `accum` -/

/-- **Multi-Period Shift Invariance of `pat P a` and XOR-Linearity of `accum` (`pat_periodic_mul_and_accum_xor`).** -/
theorem pat_periodic_mul_and_accum_xor (P a t m : Nat) (u v : Nat → Bool) :
    pat P a (t + m * P) = pat P a t ∧
    accum (fun _ => false) t = false ∧
    accum (fun s => xor (u s) (v s)) t = xor (accum u t) (accum v t) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pat
    rw [Nat.add_mul_mod_self_right]
  · induction t with
    | zero => rfl
    | succ t ih => simp [accum, ih]
  · induction t with
    | zero => rfl
    | succ t ih =>
      simp only [accum, ih]
      cases accum u t <;> cases accum v t <;> cases u t <;> cases v t <;> rfl

/-! ## Pools reduced by rotation of time

The checker above finds each left extension by scanning the pool and compares profiles tick by
tick, and the pools grow fast with the clock: 68 pairs at clock 16, 2116 at clock 32 and 171780 at
clock 64. Shifting time by one tick is a symmetry of the right-diagonal recurrence, so one profile
pair per rotation class is enough. In the namespace `Rotated` each node names its two left
extensions by an index into the pool and a rotation (`Kids.live`), or carries the word of partial
sums that shows it has none (`Kids.dead`). `Rotated.poolCheck` checks each node with a fixed
number of operations on whole `P`-bit words (`rot`, `stepCheck`, `deadCheck`) and at most two
child lookups, in place of a scan of the pool and a tick-by-tick comparison. The pool is a list
of blocks of 14 rows of 14 nodes, and `Rotated.lookup` of node `i` walks `i / 196` blocks and then
at most 13 rows and 13 nodes, so a lookup still costs more in a larger pool.

Each node also carries a rank, a lower bound for the number of columns on its left. The check on
the ranks gives a second statement: if the full clock of a finite right half divides `P`, every
cell with `D` or more cells on its left has period one or two.

* `Rotated.covers_finite_family`, `Rotated.rank_lower`, `Rotated.deep_period_two`: soundness of a
  checked rotation-reduced pool, for any clock `P` and depth `D`.
* `Rotated.finite_state_clock_detected`, `Rotated.finite_state_eventual_clock_detected`: a head
  clock of a finite right half whose full clock divides `P` is a clock of the whole state, given a
  checked pool and a list of head clocks that `genCheck` shows to generate every residue mod `P`.
* `Rotated.finite_state_deep_period_two`: the depth statement for the triangular map itself.

No pool is checked here, so no statement at a particular clock is made.
-/

namespace Rotated

/-! ### Rotation of a profile -/

/-- Rotate a `P`-tick profile by `s` ticks: bit `t` of `rot P s a` is bit `(t + s) % P` of `a`. -/
def rot (P s a : Nat) : Nat := (a >>> s) ||| ((a % 2 ^ s) <<< (P - s))

theorem pat_rot (P s a t : Nat) (hs : s < P) (ha : a < 2 ^ P) :
    pat P (rot P s a) t = pat P a (t + s) := by
  have ht : t % P < P := Nat.mod_lt _ (by omega)
  unfold pat rot
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases h : t % P + s < P
  · have h1 : (t + s) % P = t % P + s := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hs]
      exact Nat.mod_eq_of_lt h
    have h2 : ¬ (t % P ≥ P - s) := by omega
    rw [h1, Nat.add_comm s (t % P)]
    simp [h2]
  · have h1 : (t + s) % P = t % P + s - P := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : t % P ≥ P - s := by omega
    have h3 : a.testBit (s + t % P) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h5 : t % P - (P - s) = t % P + s - P := by omega
    rw [h1, h3]
    simp [h2, h5]
    intro _
    omega

theorem pat_add_clock (P a t : Nat) : pat P a (t + P) = pat P a t := by
  simp [pat]

theorem pat_add_mod (P a t s : Nat) : pat P a (t + s % P) = pat P a (t + s) := by
  simp [pat, Nat.add_mod]

/-- A profile fixed by a rotation has that period. -/
theorem periodic_of_rot_eq (P H a : Nat) (hP : 0 < P) (ha : a < 2 ^ P)
    (h : rot P (H % P) a = a) : ∀ t, pat P a (t + H) = pat P a t := by
  intro t
  rw [← pat_add_mod, ← pat_rot P (H % P) a t (Nat.mod_lt _ hP) ha, h]

/-- A profile with a period is fixed by that rotation. -/
theorem rot_eq_of_periodic (P H a : Nat) (hP : 0 < P) (ha : a < 2 ^ P)
    (h : ∀ t, pat P a (t + H) = pat P a t) : rot P (H % P) a = a := by
  have hs : H % P < P := Nat.mod_lt _ hP
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < P
  · have e1 : (rot P (H % P) a).testBit i = pat P (rot P (H % P) a) i := by
      simp [pat, Nat.mod_eq_of_lt hi]
    have e2 : a.testBit i = pat P a i := by simp [pat, Nat.mod_eq_of_lt hi]
    rw [e1, e2, pat_rot P (H % P) a i hs ha, pat_add_mod, h i]
  · have h3 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h4 : a.testBit (H % P + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h5 : ¬ (i - (P - H % P) < H % P) := by omega
    rw [h3]
    unfold rot
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, h4]
    simp [h5]

/-! ### Pools reduced by rotation -/

/-- What stands on the left of a profile pair. `dead A`: nothing with the clock; `A` is the word of
partial sums that shows the return parity is odd. `live s0 i0 s1 i1`: the two left extensions are
`rot s0` of node `i0`, which begins white, and `rot s1` of node `i1`, which begins black. -/
inductive Kids where
  | dead (A : Nat)
  | live (s0 i0 s1 i1 : Nat)
deriving DecidableEq, Repr

/-- A profile pair `(b, c)` (a column and its right neighbor), a rank `r`, and its left side. -/
structure RNode where
  b : Nat
  c : Nat
  r : Nat
  kids : Kids
deriving DecidableEq, Repr

/-- The element of a list at an index, by recursion on the index. -/
def nth {α : Type} : Nat → List α → Option α
  | 0, l => l.head?
  | n + 1, l => nth n l.tail

theorem nth_mem {α : Type} (n : Nat) : ∀ (l : List α) (a : α), nth n l = some a → a ∈ l := by
  induction n with
  | zero =>
      intro l a h
      cases l with
      | nil => simp [nth] at h
      | cons b l =>
          simp [nth] at h
          subst h
          simp
  | succ n ih =>
      intro l a h
      cases l with
      | nil => exact ih [] a (by simpa [nth] using h)
      | cons b l => exact List.mem_cons_of_mem b (ih l a (by simpa [nth] using h))

/-- A pool is stored as a list of blocks of 14 rows of 14 nodes. A lookup of node `i` walks
`i / 196` blocks, then at most 13 rows and 13 nodes. -/
abbrev Pool := List (List (List RNode))

def lookup (pool : Pool) (i : Nat) : Option RNode :=
  match nth (i / 196) pool with
  | none => none
  | some block =>
      match nth (i / 14 % 14) block with
      | none => none
      | some row => nth (i % 14) row

def Mem (pool : Pool) (e : RNode) : Prop :=
  ∃ block, block ∈ pool ∧ ∃ row, row ∈ block ∧ e ∈ row

theorem lookup_mem (pool : Pool) (i : Nat) (e : RNode)
    (h : lookup pool i = some e) : Mem pool e := by
  unfold lookup at h
  cases hblock : nth (i / 196) pool with
  | none => rw [hblock] at h; exact absurd h (by simp)
  | some block =>
      rw [hblock] at h
      dsimp only at h
      cases hrow : nth (i / 14 % 14) block with
      | none => rw [hrow] at h; exact absurd h (by simp)
      | some row =>
          rw [hrow] at h
          exact ⟨block, nth_mem _ pool block hblock, row, nth_mem _ block row hrow,
            nth_mem _ row e h⟩

/-- `A` obeys the recurrence forced by `(b, c)` on the ticks `0, …, P - 2`, as one comparison of
words. -/
def stepCheck (P A b c : Nat) : Bool :=
  (A >>> 1) ^^^ (A % 2 ^ (P - 1)) == (b ||| c) % 2 ^ (P - 1)

theorem stepCheck_tick (P A b c : Nat) (h : stepCheck P A b c = true) (t : Nat)
    (ht : t + 1 < P) :
    A.testBit (t + 1) = xor (A.testBit t) (b.testBit t || c.testBit t) := by
  have heq : (A >>> 1) ^^^ (A % 2 ^ (P - 1)) = (b ||| c) % 2 ^ (P - 1) := by
    simpa [stepCheck] using h
  have hbit := congrArg (fun n => Nat.testBit n t) heq
  have hlt : t < P - 1 := by omega
  have e1 : 1 + t = t + 1 := by omega
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_or,
    hlt, decide_true, Bool.true_and, e1] at hbit
  rw [← hbit]
  cases A.testBit (t + 1) <;> cases A.testBit t <;> rfl

theorem stepCheck_solution (P A b c : Nat) (h : stepCheck P A b c = true) :
    ∀ t, t < P → A.testBit t = xor (A.testBit 0) (accum (forcing P b c) t) := by
  intro t
  induction t with
  | zero => intro _; simp [accum]
  | succ t ih =>
      intro ht
      rw [stepCheck_tick P A b c h t ht, ih (by omega), accum]
      have hf : forcing P b c t = (b.testBit t || c.testBit t) := by
        simp [forcing, pat, Nat.mod_eq_of_lt (show t < P by omega)]
      rw [hf]
      cases A.testBit 0 <;> cases accum (forcing P b c) t <;> cases b.testBit t <;>
        cases c.testBit t <;> rfl

/-- `A` is the word of partial sums of the forcing of `(b, c)`, and the sum over a full clock is
odd. -/
def deadCheck (P A b c : Nat) : Bool :=
  !A.testBit 0 && stepCheck P A b c && xor (A.testBit (P - 1)) ((b ||| c).testBit (P - 1))

theorem deadCheck_odd (P A b c : Nat) (hP : 0 < P) (h : deadCheck P A b c = true) :
    accum (forcing P b c) P = true := by
  simp only [deadCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h0, hstep⟩, hlast⟩ := h
  have hsol := stepCheck_solution P A b c hstep (P - 1) (by omega)
  have hP1 : P = (P - 1) + 1 := by omega
  have hf : forcing P b c (P - 1) = (b ||| c).testBit (P - 1) := by
    simp [forcing, pat, Nat.mod_eq_of_lt (show P - 1 < P by omega), Nat.testBit_or]
  rw [hsol, h0] at hlast
  rw [hP1, accum, ← hP1, hf]
  simpa using hlast

def childCheck (P D : Nat) (pool : Pool) (e : RNode) (init : Bool) (s i : Nat) :
    Bool :=
  match lookup pool i with
  | none => false
  | some e' =>
      decide (s < P) && decide (rot P s e'.c = e.b) &&
      ((rot P s e'.b).testBit 0 == init) && stepCheck P (rot P s e'.b) e.b e.c &&
      decide (min D (e'.r + 1) ≤ e.r)

def kidsCheck (P D : Nat) (pool : Pool) (e : RNode) : Bool :=
  match e.kids with
  | .dead A => deadCheck P A e.b e.c
  | .live s0 i0 s1 i1 => childCheck P D pool e false s0 i0 && childCheck P D pool e true s1 i1

def nodeCheck (P D : Nat) (pool : Pool) (e : RNode) : Bool :=
  decide (e.b < 2 ^ P) && decide (e.c < 2 ^ P) &&
  (decide (e.r < D) || rot P (2 % P) e.b == e.b) && kidsCheck P D pool e

def poolCheck (P D : Nat) (pool : Pool) : Bool :=
  (match lookup pool 0 with
   | none => false
   | some e => decide (e.b = 0) && decide (e.c = 0)) &&
  pool.all fun block => block.all fun row => row.all (nodeCheck P D pool)

/-- Node `e`, rotated by `s` ticks, is the pair of temporal profiles `(f, g)`. -/
def Covers (P : Nat) (e : RNode) (s : Nat) (f g : Nat → Bool) : Prop :=
  s < P ∧ (∀ t, f t = pat P e.b (t + s)) ∧ (∀ t, g t = pat P e.c (t + s))

def Covered (P : Nat) (pool : Pool) (f g : Nat → Bool) : Prop :=
  ∃ e, Mem pool e ∧ ∃ s, Covers P e s f g

theorem pool_all (P D : Nat) (pool : Pool) (hcheck : poolCheck P D pool = true) :
    ∀ e, Mem pool e → nodeCheck P D pool e = true := by
  have h : (pool.all fun block => block.all fun row => row.all (nodeCheck P D pool)) = true := by
    simp only [poolCheck, Bool.and_eq_true] at hcheck
    exact hcheck.2
  intro e ⟨block, hblock, row, hrow, he⟩
  exact List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h block hblock) row hrow) e he

theorem node_bounds (P D : Nat) (pool : Pool) (hcheck : poolCheck P D pool = true)
    (e : RNode) (he : Mem pool e) : e.b < 2 ^ P ∧ e.c < 2 ^ P := by
  have h := pool_all P D pool hcheck e he
  simp only [nodeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

/-- Adjoining a `P`-periodic column on the left of a covered pair gives a covered pair, and the
rank of the old node is at least one more than the rank of the new one, up to the cap `D`. -/
theorem covers_predecessor (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (f g h : Nat → Bool)
    (hf : ∀ t, f (t + 1) = xor (f t) (g t || h t)) (hp : ∀ t, f (t + P) = f t)
    (e : RNode) (he : Mem pool e) (s : Nat) (hc : Covers P e s g h) :
    ∃ e', Mem pool e' ∧ (∃ s', Covers P e' s' f g) ∧ min D (e'.r + 1) ≤ e.r := by
  obtain ⟨hs, hg, hh⟩ := hc
  -- the column read from tick `P - s` on
  have hforce : ∀ t, (fun u => f (u + (P - s))) (t + 1) =
      xor ((fun u => f (u + (P - s))) t) (forcing P e.b e.c t) := by
    intro t
    have e1 : t + 1 + (P - s) = t + (P - s) + 1 := by omega
    have e2 : t + (P - s) + s = t + P := by omega
    change f (t + 1 + (P - s)) = xor (f (t + (P - s))) (forcing P e.b e.c t)
    rw [e1, hf, hg, hh, e2, pat_add_clock, pat_add_clock]
    rfl
  have hper : ∀ v, (fun w => f (w + (P - s))) (v + P) = (fun w => f (w + (P - s))) v := by
    intro v
    have e2 : v + P + (P - s) = v + (P - s) + P := by omega
    change f (v + P + (P - s)) = f (v + (P - s))
    rw [e2, hp]
  have hret : accum (forcing P e.b e.c) P = false := by
    apply accum_return_false P (fun u => f (u + (P - s))) _ hforce
    have h0 := hper 0
    simpa using h0
  have hsol := accum_solution (fun u => f (u + (P - s))) _ hforce
  have hnode := pool_all P D pool hcheck e he
  simp only [nodeCheck, Bool.and_eq_true] at hnode
  have hkids := hnode.2
  -- the child selected by the value of the column at tick `P - s`
  have key : ∀ (init : Bool) (si ii : Nat), f (0 + (P - s)) = init →
      childCheck P D pool e init si ii = true →
      ∃ e', Mem pool e' ∧ (∃ s', Covers P e' s' f g) ∧ min D (e'.r + 1) ≤ e.r := by
    intro init si ii hinit hchild
    unfold childCheck at hchild
    cases hget : lookup pool ii with
    | none => rw [hget] at hchild; exact absurd hchild (by simp)
    | some e' =>
        rw [hget] at hchild
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchild
        obtain ⟨⟨⟨⟨hsi, hrotc⟩, hbit0⟩, hstep⟩, hrank⟩ := hchild
        have hmem : Mem pool e' := lookup_mem pool ii e' hget
        have hb := node_bounds P D pool hcheck e' hmem
        refine ⟨e', hmem, ⟨(s + si) % P, Nat.mod_lt _ hP, ?_, ?_⟩, hrank⟩
        · intro t
          have e1 : t + P = (t + s) + (P - s) := by omega
          have hA := stepCheck_solution P (rot P si e'.b) e.b e.c hstep
          have hphi : ∀ u, f (u + (P - s)) = pat P (rot P si e'.b) u := by
            intro u
            have hmod := periodic_mod (P := P) (f := fun w => f (w + (P - s))) hper u
            change f (u + (P - s)) = f (u % P + (P - s)) at hmod
            rw [hmod]
            have hsolu := hsol (u % P)
            change f (u % P + (P - s)) =
              xor (f (0 + (P - s))) (accum (forcing P e.b e.c) (u % P)) at hsolu
            rw [hsolu, hinit, ← hbit0, ← hA (u % P) (Nat.mod_lt _ hP)]
            rfl
          rw [← hp t, e1, hphi (t + s), pat_rot P si e'.b (t + s) hsi hb.1, pat_add_mod]
          congr 1
          omega
        · intro t
          rw [hg t, ← hrotc, pat_rot P si e'.c (t + s) hsi hb.2, pat_add_mod]
          congr 1
          omega
  unfold kidsCheck at hkids
  cases hk : e.kids with
  | dead A =>
      rw [hk] at hkids
      have hodd := deadCheck_odd P A e.b e.c hP hkids
      rw [hret] at hodd
      exact absurd hodd (by simp)
  | live s0 i0 s1 i1 =>
      rw [hk] at hkids
      simp only [Bool.and_eq_true] at hkids
      cases hinit : f (0 + (P - s)) with
      | false => exact key false s0 i0 hinit hkids.1
      | true => exact key true s1 i1 hinit hkids.2

theorem covered_zero (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) :
    Covered P pool (fun _ => false) (fun _ => false) := by
  simp only [poolCheck, Bool.and_eq_true] at hcheck
  have h0 := hcheck.1
  cases hget : lookup pool 0 with
  | none => rw [hget] at h0; exact absurd h0 (by simp)
  | some e =>
      rw [hget] at h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      refine ⟨e, lookup_mem pool 0 e hget, 0, hP, ?_, ?_⟩ <;> intro t
      · rw [h0.1]; simp [pat]
      · rw [h0.2]; simp [pat]

/-- A checked pool covers every column pair of every finite family at its clock. -/
theorem covers_finite_family (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (x : Nat → Nat → Bool) (W : Nat)
    (hstep : ∀ k t, x k (t + 1) = xor (x k t) (x (k + 1) t || x (k + 2) t))
    (hper : ∀ k t, x k (t + P) = x k t)
    (hzero : ∀ k, W ≤ k → ∀ t, x k t = false) :
    ∀ k, Covered P pool (x k) (x (k + 1)) := by
  have descend : ∀ n k, W ≤ k + n → Covered P pool (x k) (x (k + 1)) := by
    intro n
    induction n with
    | zero =>
        intro k hk
        have h0 : x k = (fun _ => false) := funext (hzero k (by omega))
        have h1 : x (k + 1) = (fun _ => false) := funext (hzero (k + 1) (by omega))
        rw [h0, h1]
        exact covered_zero P D hP pool hcheck
    | succ n ih =>
        intro k hk
        obtain ⟨e, he, s, hc⟩ := ih (k + 1) (by omega)
        obtain ⟨e', he', hc', _⟩ := covers_predecessor P D hP pool hcheck (x k) (x (k + 1))
          (x (k + 2)) (hstep k) (hper k) e he s hc
        exact ⟨e', he', hc'⟩
  intro k
  exact descend W k (by omega)

/-- Every node that covers the column pair at depth `k` has rank at least `min D k`. -/
theorem rank_lower (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (x : Nat → Nat → Bool)
    (hstep : ∀ k t, x k (t + 1) = xor (x k t) (x (k + 1) t || x (k + 2) t))
    (hper : ∀ k t, x k (t + P) = x k t) :
    ∀ k e, Mem pool e → ∀ s, Covers P e s (x k) (x (k + 1)) → min D k ≤ e.r := by
  intro k
  induction k with
  | zero => intro e _ s _; simp
  | succ k ih =>
      intro e he s hc
      obtain ⟨e', he', ⟨s', hc'⟩, hrank⟩ := covers_predecessor P D hP pool hcheck (x k)
        (x (k + 1)) (x (k + 2)) (hstep k) (hper k) e he s hc
      have := ih e' he' s' hc'
      omega

/-- At depth `D` or more from the head every column has period two. -/
theorem deep_period_two (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (x : Nat → Nat → Bool) (W : Nat)
    (hstep : ∀ k t, x k (t + 1) = xor (x k t) (x (k + 1) t || x (k + 2) t))
    (hper : ∀ k t, x k (t + P) = x k t)
    (hzero : ∀ k, W ≤ k → ∀ t, x k t = false) :
    ∀ k, D ≤ k → ∀ t, x k (t + 2) = x k t := by
  intro k hk t
  obtain ⟨e, he, s, hc⟩ := covers_finite_family P D hP pool hcheck x W hstep hper hzero k
  have hr := rank_lower P D hP pool hcheck x hstep hper k e he s hc
  have hDr : ¬ (e.r < D) := by omega
  have hb := node_bounds P D pool hcheck e he
  have hnode := pool_all P D pool hcheck e he
  simp only [nodeCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hnode
  have h2 : rot P (2 % P) e.b = e.b := hnode.1.2.resolve_left hDr
  have hp2 := periodic_of_rot_eq P 2 e.b hP hb.1 h2
  rw [hc.2.1, hc.2.1]
  have e1 : t + 2 + s = (t + s) + 2 := by omega
  rw [e1, hp2]

/-- Every node whose column has head clock `H` has a right neighbor with that clock. -/
def detectionCheck (P H : Nat) (pool : Pool) : Bool :=
  pool.all fun block => block.all fun row => row.all fun e =>
    !(rot P (H % P) e.b == e.b) || rot P (H % P) e.c == e.c

theorem covered_period_propagates (P D H : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true)
    (hdetect : detectionCheck P H pool = true) {f g : Nat → Bool}
    (hcover : Covered P pool f g) (hf : ∀ t, f (t + H) = f t) :
    ∀ t, g (t + H) = g t := by
  obtain ⟨e, he, s, hs, hfc, hgc⟩ := hcover
  have hbd := node_bounds P D pool hcheck e he
  have hbper : ∀ t, pat P e.b (t + H) = pat P e.b t := by
    intro t
    have e1 : t + H + P = (t + (P - s) + H) + s := by omega
    have e2 : t + P = (t + (P - s)) + s := by omega
    rw [← pat_add_clock P e.b (t + H), ← pat_add_clock P e.b t, e1, e2, ← hfc, ← hfc, hf]
  have hb : rot P (H % P) e.b = e.b := rot_eq_of_periodic P H e.b hP hbd.1 hbper
  obtain ⟨block, hblock, row, hrow, herow⟩ := he
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hdetect block hblock) row hrow) e herow
  simp only [hb, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
  have hcp := periodic_of_rot_eq P H e.c hP hbd.2 hc
  intro t
  have e1 : t + H + s = (t + s) + H := by omega
  rw [hgc, hgc, e1, hcp]

/-- A head clock of a finite family at clock `P` is a clock of every column. -/
theorem finite_family_clock_detected (P D H : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (hdetect : detectionCheck P H pool = true)
    (x : Nat → Nat → Bool) (W : Nat)
    (hstep : ∀ k t, x k (t + 1) = xor (x k t) (x (k + 1) t || x (k + 2) t))
    (hper : ∀ k t, x k (t + P) = x k t)
    (hzero : ∀ k, W ≤ k → ∀ t, x k t = false)
    (hhead : ∀ t, x 0 (t + H) = x 0 t) : ∀ k t, x k (t + H) = x k t := by
  have covered := covers_finite_family P D hP pool hcheck x W hstep hper hzero
  intro k
  induction k with
  | zero => exact hhead
  | succ k ih => exact covered_period_propagates P D H hP pool hcheck hdetect (covered k) ih

/-- The triangular map itself, for one head clock `G` that has been checked. -/
theorem checked_clock_detected (P D G : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true) (hdetect : detectionCheck P G pool = true)
    (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x P = x)
    (hhead : ∀ t, iterate x (t + G) 0 = iterate x t 0) : iterate x G = x := by
  have hper := iterate_period_of_return x P hfull
  have hfin := iterate_zero_tail x W hx
  have hall := finite_family_clock_detected P D G hP pool hcheck hdetect
    (fun k t => iterate x t k) W (fun _ _ => rfl)
    (fun k t => congrFun (hper t) k) (fun k hk t => hfin t k hk) hhead
  funext k
  simpa only [Nat.zero_add, iterate] using hall k 0

/-! ### Every head clock from a few checked ones

A sequence with the periods `H` and `P` has the period `gcd H P`. The table `genCheck` gives, for
every residue `h` of `H`, a checked clock `G` that divides `P` and `h`, and a multiplier `m` with
`h * m = G` modulo `P`. -/

def genCheck (P : Nat) (gens : List Nat) : Bool :=
  (List.range P).all fun h => gens.any fun G =>
    decide (P % G = 0) && decide (h % G = 0) &&
    (List.range P).any fun m => (h * m) % P == G % P

theorem generator_of_check (P : Nat) (hP : 0 < P) (gens : List Nat)
    (hgen : genCheck P gens = true) (H : Nat) :
    ∃ G m, G ∈ gens ∧ G ∣ H ∧ (H * m) % P = G % P := by
  have h := List.all_eq_true.mp hgen (H % P) (List.mem_range.mpr (Nat.mod_lt _ hP))
  obtain ⟨G, hG, hrest⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  obtain ⟨⟨hGP, hGh⟩, hm⟩ := hrest
  obtain ⟨m, _, hmeq⟩ := List.any_eq_true.mp hm
  have hmeq' : (H % P * m) % P = G % P := by simpa using hmeq
  refine ⟨G, m, hG, ?_, ?_⟩
  · have h1 : G ∣ P * (H / P) :=
      Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hGP) (Nat.dvd_mul_right P (H / P))
    have h2 : G ∣ H % P := Nat.dvd_of_mod_eq_zero hGh
    have h3 : P * (H / P) + H % P = H := Nat.div_add_mod H P
    rw [← h3]
    exact Nat.dvd_add h1 h2
  · rw [← hmeq', Nat.mul_mod H m P, Nat.mul_mod (H % P) m P, Nat.mod_mod]

theorem period_generator {f : Nat → Bool} (P H G m : Nat) (hp : ∀ t, f (t + P) = f t)
    (hH : ∀ t, f (t + H) = f t) (hgen : (H * m) % P = G % P) : ∀ t, f (t + G) = f t := by
  intro t
  have shift : ∀ n, f (t + n) = f (t + n % P) := by
    intro n
    have h1 := periodic_add_mul hp (n / P) (t + n % P)
    have h2 : t + n % P + P * (n / P) = t + n := by
      have := Nat.div_add_mod n P
      omega
    rw [h2] at h1
    exact h1
  rw [shift G, ← hgen, ← shift (H * m), periodic_add_mul hH m t]

/-- The triangular map itself: a head clock of a finite right half whose full clock divides `P`
is a clock of the whole state. -/
theorem finite_state_clock_detected (P D H : Nat) (hP : 0 < P) (pool : Pool)
    (gens : List Nat) (hcheck : poolCheck P D pool = true) (hgen : genCheck P gens = true)
    (hdetect : gens.all (fun G => detectionCheck P G pool) = true)
    (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x P = x)
    (hhead : ∀ t, iterate x (t + H) 0 = iterate x t 0) : iterate x H = x := by
  obtain ⟨G, m, hG, hdiv, hmod⟩ := generator_of_check P hP gens hgen H
  have hdG := List.all_eq_true.mp hdetect G hG
  have hper := iterate_period_of_return x P hfull
  have hheadG : ∀ t, iterate x (t + G) 0 = iterate x t 0 :=
    period_generator (f := fun t => iterate x t 0) P H G m (fun t => congrFun (hper t) 0)
      hhead hmod
  have hretG := checked_clock_detected P D G hP pool hcheck hdG x W hx hfull hheadG
  have hperG := iterate_period_of_return x G hretG
  obtain ⟨q, hq⟩ := hdiv
  funext k
  have h1 : iterate x (0 + G * q) k = iterate x 0 k :=
    periodic_add_mul (f := fun t => iterate x t k) (fun t => congrFun (hperG t) k) q 0
  rw [hq]
  simpa only [Nat.zero_add, iterate] using h1

/-- The same from a head clock that holds only from some time on. -/
theorem finite_state_eventual_clock_detected (P D H : Nat) (hP : 0 < P)
    (pool : Pool) (gens : List Nat) (hcheck : poolCheck P D pool = true)
    (hgen : genCheck P gens = true)
    (hdetect : gens.all (fun G => detectionCheck P G pool) = true)
    (x : State) (W T : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x P = x)
    (hhead : ∀ t, T ≤ t → iterate x (t + H) 0 = iterate x t 0) : iterate x H = x := by
  apply finite_state_clock_detected P D H hP pool gens hcheck hgen hdetect x W hx hfull
  exact eventual_period_is_period P H T hP (fun t => iterate x t 0)
    (fun t => congrFun (iterate_period_of_return x P hfull t) 0) hhead

/-- The triangular map itself: in a finite right half whose full clock divides `P`, every cell at
depth `D` or more has period two. -/
theorem finite_state_deep_period_two (P D : Nat) (hP : 0 < P) (pool : Pool)
    (hcheck : poolCheck P D pool = true)
    (x : State) (W : Nat) (hx : ∀ k, W ≤ k → x k = false)
    (hfull : iterate x P = x) :
    ∀ k, D ≤ k → ∀ t, iterate x (t + 2) k = iterate x t k := by
  have hper := iterate_period_of_return x P hfull
  have hfin := iterate_zero_tail x W hx
  exact deep_period_two P D hP pool hcheck (fun k t => iterate x t k) W (fun _ _ => rfl)
    (fun k t => congrFun (hper t) k) (fun k hk t => hfin t k hk)

end Rotated

end Ruliology.CellularAutomata.Rule30FiniteClockCertificate
