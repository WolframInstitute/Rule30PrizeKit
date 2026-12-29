module

public import Ruliology.CellularAutomata.Rule30SupportResidues
public import Ruliology.CellularAutomata.Rule30DyadicBandCrossing
public import Ruliology.CellularAutomata.Rule30PreimagePeriodExact
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
# Least eventual periods of the singleton residue supports

For every positive height, `qSeq_support_period` gives the least eventual
period of `Rule30SupportResidues.qSeq` up to permutation as `3 * 2^e`.
It divides every other period and exceeds the height by `period_gt_height`.
By `period_iff_zero`, membership of zero already detects all these periods.
`multipleParity_least` gives the same law for parity counts of multiples
of the modulus in `Rule30SingletonSupport.support` itself.

The Lucas reads form an inverse Rule 30 chain by `past_read`. Apply
`Rule30PreimagePeriodExact.inv_period_doubling_iff` and
`Rule30PreimagePeriodExact.no_consecutive_doublings` along the chain.
`ordered_period_exists` also proves eventual repetition with list order
retained. Whether that extra order can increase the least period remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30QuotientPeriods

open Rule30SupportResidues (qSeq qStep qSeq_nd project)
open Rule30SingletonSupport (sym_preserves_nodup orMul_nodup)
open Rule30MahlerLucasEastAlgebra
open Rule30PreimagePeriodExact
open Rule30DyadicBandCrossing (prefix_membership_iff_reads)

private def Bounded (h : Nat) (xs : List Nat) := ∀ a ∈ xs, a < 2^h

private theorem sym_bound {h : Nat} {xs ys : List Nat}
    (A : Bounded h xs) (B : Bounded h ys) : Bounded h (sym xs ys) := by
  induction xs with
  | nil => exact B
  | cons a xs ih =>
    have I := ih (fun x hx => A x (List.mem_cons_of_mem _ hx))
    intro x hx
    rw [sym, toggle] at hx
    split at hx
    · exact I x (List.mem_of_mem_erase hx)
    · rcases List.mem_cons.mp hx with rfl|e
      · exact A _ List.mem_cons_self
      · exact I x e

private theorem combined_bound {h : Nat} {xs ys : List Nat}
    (A : Bounded h xs) (B : Bounded h ys) : Bounded h (combined xs ys) := by
  apply sym_bound (sym_bound A B)
  induction xs with
  | nil => simp [Bounded, orMul]
  | cons x xs ih =>
    rw [orMul]
    apply sym_bound _ (ih (fun a ha => A a (List.mem_cons_of_mem _ ha)))
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact Nat.or_lt_two_pow (A x List.mem_cons_self) (B y hy)

private theorem project_bound (h : Nat) (xs : List Nat) : Bounded h (project h xs) := by
  apply sym_bound _ (by simp [Bounded])
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ (Nat.two_pow_pos h)

private theorem bounded (h k : Nat) : Bounded h (qSeq h k) := by
  cases k with
  | zero => exact project_bound _ _
  | succ k => cases k <;> exact project_bound _ _

private theorem eval_comb (t : Nat) (xs ys : List Nat) (nd : ys.Nodup) :
    eval (combined xs ys) t = (eval xs t || eval ys t) := by
  rw [combined,eval_sym _ (orMul_nodup _ _), eval_sym _ nd,eval_or_mul]
  cases eval xs t <;> cases eval ys t <;> rfl

private theorem eval_project (h t : Nat) (xs : List Nat) :
    eval (project h xs) t = eval (xs.map (· % 2^h)) t := by
  rw [project,eval_sym _ List.nodup_nil]
  simp [eval]

private theorem top_basis {h a : Nat} (ha : a < 2^h) :
    binom2 (2^h-1) a = true := by
  unfold binom2
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ha]
  exact decide_eq_true rfl

private theorem top_shift {h : Nat} {xs : List Nat} (H : Bounded h xs) :
    eval (project h (xs.map (·+1))) (2^h-1) = eval xs (2^h-1) := by
  rw [eval_project]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,eval,eval,
      top_basis (H x List.mem_cons_self),top_basis (Nat.mod_lt _ (Nat.two_pow_pos h)),
      ih (fun a ha => H a (List.mem_cons_of_mem _ ha))]

private theorem shifted_pascal {h t a : Nat} (ht : t+1 < 2^h) (ha : a < 2^h) :
    binom2 (t+1) ((a+1)%2^h) = (binom2 t ((a+1)%2^h) ^^ binom2 t a) := by
  by_cases e : a+1 = 2^h
  · rw [e,Nat.mod_self,degree_outside (show t<a by omega)]
    simp [binom2]
  · rw [Nat.mod_eq_of_lt (by omega : a+1 < 2^h),pascal]

private theorem shift_step {h t : Nat} {xs : List Nat} (ht : t+1 < 2^h) (H : Bounded h xs) :
    eval (project h (xs.map (·+1))) (t+1) =
      (eval (project h (xs.map (·+1))) t ^^ eval xs t) := by
  rw [eval_project,eval_project]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,eval,eval,eval,shifted_pascal ht (H x List.mem_cons_self),
      ih (fun a ha => H a (List.mem_cons_of_mem _ ha))]
    generalize binom2 t ((x+1)%2^h) = a
    generalize binom2 t x = b
    generalize eval ((xs.map (·+1)).map (· % 2^h)) t = c
    generalize eval xs t = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem top (h : Nat) : ∀ k, eval (qSeq h k) (2^h-1) = true
  | 0 => by rw [qSeq,eval_project,List.map_cons,List.map_nil,eval,
               top_basis (Nat.mod_lt _ (Nat.two_pow_pos h))]; rfl
  | 1 => by rw [qSeq,eval_project,List.map_cons,List.map_nil,eval,
               top_basis (Nat.mod_lt _ (Nat.two_pow_pos h))]; rfl
  | k+2 => by
    rw [qSeq,qStep,top_shift (combined_bound (bounded _ _) (bounded _ _)),
        eval_comb _ _ _ (qSeq_nd _ _),top h (k+1),top h k]
    rfl

private theorem forward {h t : Nat} (ht : t+1 < 2^h) (k : Nat) :
    eval (qSeq h (k+2)) (t+1) =
    (eval (qSeq h (k+2)) t ^^ (eval (qSeq h (k+1)) t || eval (qSeq h k) t)) := by
  rw [qSeq,qStep,shift_step ht (combined_bound (bounded _ _) (bounded _ _)),
    eval_comb _ _ _ (qSeq_nd _ _)]

/-- Start at a black row and take inverse steps with two white boundary cells. -/
def past : Nat → Nat → Bool
  | 0 => fun _ => true
  | d+1 => invSeq (past d) false false

private theorem past_step (d k : Nat) :
    past d (k+2) =
      (past (d+1) (k+2) ^^ (past (d+1) (k+1) || past (d+1) k)) :=
  invSeq_step_forward (past d) false false (k+2) (by omega)

private theorem inv_eval {h t : Nat} (ht : t+1 < 2^h) :
    invSeq (fun k => eval (qSeq h k) (t+1)) false false =
      fun k => eval (qSeq h k) t := by
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [invSeq,invState,nextPair,qSeq,eval_project,eval,binom2]
    | 1 =>
      have B : eval (qSeq h 1) (t+1) = !(eval (qSeq h 1) t) := by
        rw [qSeq,eval_project,eval_project]
        simp only [List.map_cons,List.map_nil,Nat.mod_eq_of_lt (by omega : 1 < 2^h),
          eval,Bool.xor_false,pascal t 0]
        simp [binom2]
      have C : eval (qSeq h 0) (t+1) = true := by
        simp [qSeq,eval_project,eval,binom2]
      change (eval (qSeq h 1) (t+1) ^^ (false || (eval (qSeq h 0) (t+1) ^^ (false || false)))) = _
      rw [B,C]
      cases eval (qSeq h 1) t <;> rfl
    | k+2 =>
      have E := invSeq_step_forward (fun k => eval (qSeq h k) (t+1)) false false (k+2) (by omega)
      simp only [Nat.add_sub_cancel, show k+2-1 = k+1 by omega, ih k (by omega),
        ih (k+1) (by omega), forward ht k] at E
      exact (Bool.xor_left_inj.mp E).symm

/-- All the Lucas reads of the quotient are consecutive inverse rows.
Reading times from the top down removes the wraparound at residue zero. -/
theorem past_read (h d : Nat) (hd : d < 2^h) :
    past d = fun k => eval (qSeq h k) (2^h-1-d) := by
  induction d with
  | zero =>
    funext k
    exact (top h k).symm
  | succ d ih =>
    rw [past,ih (by omega),show 2^h-1-d = 2^h-1-(d+1)+1 by omega]
    exact inv_eval (by omega)

private theorem three (k : Nat) : past 1 k = decide (k%3 = 0) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      have E := past_step 0 k
      rw [past,ih k (by omega), ih (k+1) (by omega)] at E
      cases B : past 1 (k+2) <;> rw [B] at E <;> simp at E ⊢ <;> omega

private theorem no_white (d T : Nat) (H : ∀ k ≥ T, past d k = false) : False := by
  induction d generalizing T with
  | zero => have E := H T (by omega); contradiction
  | succ d ih =>
    apply ih (T+2)
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
    rw [Nat.add_comm, past_step,H _ (by omega),H _ (by omega),H _ (by omega)]
    rfl

private theorem no_black (d T : Nat) (H : ∀ k ≥ T, past (d+1) k = true) : False := by
  apply no_white d (T+2)
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
  rw [Nat.add_comm, past_step,H _ (by omega),H _ (by omega),H _ (by omega)]
  rfl

/-- Two distinct depths of the inverse chain cannot agree on a tail.
A repetition would propagate to the all-black row, whose image is all white. -/
theorem past_distinct (i j T : Nat) (H : ∀ k ≥ T, past i k = past j k) : i = j := by
  induction i generalizing j T with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim (no_black j T fun k hk => (H k hk).symm)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (no_black i T H)
    | succ j =>
      apply congrArg Nat.succ
      apply ih j (T+2)
      intro k hk
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
      rw [Nat.add_comm,past_step i r,past_step j r,H _ (by omega),H _ (by omega),H _ (by omega)]

/-- Eventual period of the quotient as a support, independent of list order. -/
def SupportPeriod (h p : Nat) : Prop :=
  0 < p ∧ ∃ T, ∀ k ≥ T, (qSeq h (k+p)).Perm (qSeq h k)

private theorem all_reads (h a b : Nat) :
    (qSeq h a).Perm (qSeq h b) ↔ ∀ d < 2^h, past d a = past d b := by
  rw [List.perm_ext_iff_of_nodup (qSeq_nd _ _) (qSeq_nd _ _)]
  have E := prefix_membership_iff_reads (qSeq h a) (qSeq h b) (qSeq_nd _ _) (qSeq_nd _ _) (2^h-1)
  have N := Nat.two_pow_pos h
  constructor
  · intro H d hd
    rw [past_read h d hd]
    exact E.mp (fun j _ => H j) _ (by omega)
  · intro H x
    by_cases hx : x < 2^h
    · apply E.mpr _ x (by omega)
      intro t ht
      have A := H (2^h-1-t) (by omega)
      rw [past_read h _ (by omega), show 2^h-1-(2^h-1-t) = t by omega] at A
      exact A
    · exact ⟨fun h1 => False.elim (hx (bounded h a x h1)),
        fun h2 => False.elim (hx (bounded h b x h2))⟩

private theorem earlier {d p T : Nat} (H : ∀ k ≥ T, past d (k+p) = past d k) :
    ∀ i ≤ d, ∀ k ≥ T+2*d, past i (k+p) = past i k := by
  induction d generalizing T with
  | zero =>
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact H
  | succ d ih =>
    intro i hi k hk
    by_cases e : i = d+1
    · subst i; exact H k (by omega)
    apply ih (T:=T+2) _ i (by omega) k (by omega)
    intro a ha
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ a)
    rw [show 2+j+p = j+p+2 by omega, show 2+j = j+2 by omega, past_step d (j+p),past_step d j,
        show j+p+2 = j+2+p by omega, show j+p+1 = j+1+p by omega,
        H _ (by omega),H _ (by omega),H _ (by omega)]

/-- The residue-zero read alone has exactly the eventual periods of the
full quotient. Its forward images recover every other Lucas read. -/
theorem period_iff_last (h p : Nat) :
    SupportPeriod h p ↔ EventuallyPeriodic (past (2^h-1)) p := by
  have N := Nat.two_pow_pos h
  constructor
  · rintro ⟨hp,T,H⟩
    exact ⟨hp,T,fun k hk => (all_reads _ _ _).mp (H k hk) _ (by omega)⟩
  · rintro ⟨hp,T,H⟩
    exact ⟨hp,T+2*(2^h-1),fun k hk => (all_reads _ _ _).mpr
      (fun i hi => earlier H i (by omega) k hk)⟩

open Rule30SupportResidues (wread wread_congr singleton_quotient)
open Rule30SingletonSupport (support)

/-- The parity of the number of multiples of `2^h` in the original
singleton Newton support at depth `k`. -/
def multipleParity (h k : Nat) : Bool :=
  wread (fun a => decide (a % 2^h = 0)) (support k)

/-- The inverse row at depth `2^h-1` reads the original support directly. -/
theorem multipleParity_eq (h : Nat) : multipleParity h = past (2^h-1) := by
  have N := Nat.two_pow_pos h
  rw [past_read h _ (by omega), Nat.sub_self]
  funext k
  unfold multipleParity
  rw [singleton_quotient h k (fun x => decide (x = 0))]
  have E (xs : List Nat) : wread (fun x => decide (x = 0)) xs = eval xs 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [wread,eval,ih,binom2,eq_comm]
  rw [← E]
  exact wread_congr _ _ _ (fun x hx => by rw [Nat.mod_eq_of_lt (bounded h k x hx)])

/-- The eventual periods of membership of residue zero are precisely those
of the full support. The starting indices need not be the same. -/
theorem period_iff_zero (h p : Nat) :
    SupportPeriod h p ↔
      0 < p ∧ ∃ T, ∀ k ≥ T, (0 ∈ qSeq h (k+p) ↔ 0 ∈ qSeq h k) := by
  constructor
  · rintro ⟨hp,T,H⟩
    exact ⟨hp,T,fun k hk => (H k hk).mem_iff⟩
  · rintro ⟨hp,T,H⟩
    apply (period_iff_last h p).mpr
    refine ⟨hp,T,fun k hk => ?_⟩
    have N := Nat.two_pow_pos h
    rw [past_read h _ (by omega), Nat.sub_self]
    apply (prefix_membership_iff_reads _ _ (qSeq_nd h (k+p)) (qSeq_nd h k) 0).mp _ 0 (by decide)
    intro a ha
    have : a = 0 := by omega
    subst a
    exact H k hk

/-- An eventual support period survives every reduction of the modulus. -/
theorem period_of_le {h g p : Nat} (le : g ≤ h) (H : SupportPeriod h p) :
    SupportPeriod g p := by
  obtain ⟨hp,T,A⟩ := H
  have B := Nat.pow_le_pow_right (by decide : 0 < 2) le
  apply (period_iff_last g p).mpr
  have N := Nat.two_pow_pos g
  exact ⟨hp,T,fun k hk => (all_reads _ _ _).mp (A k hk) _ (by omega)⟩

open Rule30LeftUnbounded (code code_lt code_inj pigeonhole)

private theorem tail_code {f g : Nat → Bool} {T p : Nat} (hp : 0 < p)
    (A : ∀ k ≥ T, f (k+p) = f k) (B : ∀ k ≥ T, g (k+p) = g k)
    (C : code (fun r => f (T+r)) p = code (fun r => g (T+r)) p) :
    ∀ k ≥ T, f k = g k := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < T+p
    · have E : f (T+(k-T)) = g (T+(k-T)) := code_inj _ _ p C (k-T) (by omega)
      rwa [Nat.add_sub_of_le hk] at E
    · rw [show k = k-p+p by omega,A _ (by omega),B _ (by omega)]
      exact ih _ (by omega) (by omega)

/-- Every eventual period exceeds the exponent of the modulus. The `2^h`
inverse rows have distinct periodic tails, and none is the all-white tail. -/
theorem period_gt_height {h p : Nat} (H : SupportPeriod h p) : h < p := by
  obtain ⟨hp,T,H⟩ := H
  have rep (d : Nat) (hd : d < 2^h) : ∀ k ≥ T, past d (k+p) = past d k :=
    fun k hk => (all_reads _ _ _).mp (H k hk) d hd
  let c := fun d => code (fun r => past d (T+r)) p
  have nz (d : Nat) (hd : d < 2^h) : 0 < c d := by
    have Z : code (fun _ => false) p = 0 := by
      suffices ∀ n, code (fun _ => false) n = 0 from this p
      intro n
      induction n <;> simp [code, *]
    apply Nat.pos_of_ne_zero
    intro E
    exact no_white d T (tail_code (g:=fun _ => false) hp (rep d hd)
      (fun _ _ => rfl) (E.trans Z.symm))
  have small : 2^h ≤ 2^p-1 := by
    apply pigeonhole _ _ (fun d => c d - 1)
    · intro d hd
      have A : c d < 2^p := code_lt _ _
      have := nz d hd
      omega
    · intro i j hi hj E
      have A := nz i hi
      have B := nz j hj
      exact past_distinct i j T (tail_code hp (rep i hi) (rep j hj)
        (show c i = c j by omega))
  apply Classical.byContradiction
  intro hn
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p ≤ h)
  have := Nat.two_pow_pos h
  omega

private theorem least_divides {f : Nat → Bool} {q p : Nat}
    (L : LeastEventualPeriod f q) (H : EventuallyPeriodic f p) : q ∣ p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have le := L.2 p H
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact Nat.dvd_refl _
    obtain ⟨_,T,A⟩ := H
    obtain ⟨hq,U,B⟩ := L.1
    have D : EventuallyPeriodic f (p-q) := by
      refine ⟨by omega,max T U,fun k hk => ?_⟩
      rw [← B (k+(p-q)) (by omega),show k+(p-q)+q = k+p by omega,A k (by omega)]
    obtain ⟨a,E⟩ := ih (p-q) (by omega) D
    exact ⟨a+1,by rw [Nat.mul_succ]; omega⟩

private theorem first_least : LeastEventualPeriod (past 1) 3 := by
  constructor
  · refine ⟨by decide,0,fun k _ => ?_⟩
    rw [three,three, Nat.add_mod_right]
  · rintro p ⟨hp,T,H⟩
    have B := H (3*T) (by omega)
    rw [three,three,decide_eq_true (by omega : 3*T%3 = 0)] at B
    have := of_decide_eq_true B
    omega

-- If the exponent reaches the bound at even depth, the latest step
-- doubled the period. Remember the forced pause at the next depth.
private theorem depth_least (n : Nat) :
    ∃ e, 2*e ≤ n+1 ∧ LeastEventualPeriod (past (n+1)) (3*2^e) ∧
      (2*e = n+1 → LeastEventualPeriod (past (n+1+1)) (3*2^e)) := by
  induction n with
  | zero => exact ⟨0,by decide,first_least,by omega⟩
  | succ n ih =>
    obtain ⟨e,bd,L,next⟩ := ih
    let p := 3*2^e
    have pos : 0 < p := L.1.1
    obtain ⟨T,rep⟩ := L.1.2
    have Z : ∃ j ≥ T, past (n+1) j = false := by
      apply Classical.byContradiction
      intro N
      apply no_black n T
      intro k hk
      cases B : past (n+1) k with
      | false => exact False.elim (N ⟨k,hk,B⟩)
      | true => rfl
    obtain ⟨j,hj,h0⟩ := Z
    have K := inv_period_doubling_iff (past (n+1)) false false T p j L rep hj h0
    by_cases D : Doubles (onesRuns (sliceWord (past (n+1)) (j+1) p))
    · have L2 : LeastEventualPeriod (past (n+1+1)) (2*p) := (K.1 D).1
      have strict : 2*e ≠ n+1 := by
        intro E
        have : 2*p ≤ p := L2.2 _ (next E).1
        omega
      refine ⟨e+1,by omega,?_⟩
      rw [show 3*2^(e+1) = 2*p by dsimp [p]; rw [Nat.pow_succ]; omega]
      exact ⟨L2,fun _ => no_consecutive_doublings (past (n+1)) false false false false
        T p j L rep hj h0 D⟩
    · exact ⟨e,by omega,K.2 D,by omega⟩

/-- For every positive height the least eventual support period has odd
part three. It exceeds `h`, divides every other eventual period, and its
exponent is bounded by the spacing of inverse period doublings. -/
theorem qSeq_support_period (h : Nat) (hh : 1 ≤ h) :
    ∃ e, 2*e ≤ 2^h-1 ∧ h < 3*2^e ∧ SupportPeriod h (3*2^e) ∧
      ∀ p, SupportPeriod h p → 3*2^e ∣ p := by
  have B : 2 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  obtain ⟨e,bd,L,_⟩ := depth_least (2^h-2)
  rw [show 2^h-2+1 = 2^h-1 by omega] at bd L
  have H := (period_iff_last h _).mpr L.1
  exact ⟨e,bd,period_gt_height H,H,fun p P => least_divides L ((period_iff_last _ _).mp P)⟩

/-- On the original singleton supports, counting just the multiples of `2^h`
modulo two gives a stream whose least eventual period exceeds `h` and
has odd part three. -/
theorem multipleParity_least (h : Nat) (hh : 1 ≤ h) :
    ∃ e, h < 3*2^e ∧ LeastEventualPeriod (multipleParity h) (3*2^e) := by
  obtain ⟨e,_,gt,H,D⟩ := qSeq_support_period h hh
  rw [multipleParity_eq]
  exact ⟨e,gt,(period_iff_last h _).mp H,fun p P =>
    Nat.le_of_dvd P.1 (D p ((period_iff_last h p).mpr P))⟩

/-- The modulus one has constant support, so its least positive period is one. -/
theorem qSeq_support_period_zero : SupportPeriod 0 1 :=
  (period_iff_last 0 1).mpr ⟨by decide,0,fun _ _ => rfl⟩

/-- Every fixed positive period eventually fails at all sufficiently large
moduli, even if the only observation is membership of residue zero. -/
theorem zero_changes {h p : Nat} (hp : 0 < p) (le : p ≤ h) (T : Nat) :
    ∃ k ≥ T, ¬ (0 ∈ qSeq h (k+p) ↔ 0 ∈ qSeq h k) := by
  apply Classical.byContradiction
  intro N
  have P : SupportPeriod h p := (period_iff_zero h p).mpr
    ⟨hp,T,fun k hk => Classical.byContradiction fun E => N ⟨k,hk,E⟩⟩
  exact Nat.not_lt_of_ge le (period_gt_height P)

private def words (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => [] :: (List.range m).flatMap (fun x => (words m k).map (List.cons x))

private theorem mem_words {m : Nat} {xs : List Nat} (S : xs ⊆ List.range m)
    (n : Nat) (N : xs.length ≤ n) : xs ∈ words m n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using N
    simp [this, words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs =>
      simp only [List.length_cons] at N
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, S List.mem_cons_self,
        List.mem_map.mpr ⟨xs, ih (fun _ hx => S (List.mem_cons_of_mem _ hx)) (by omega),rfl⟩⟩)

/-- Even when list order is retained, consecutive pairs belong to a finite
set and the deterministic recurrence gives an eventual period. -/
theorem ordered_period_exists (h : Nat) :
    ∃ p, 0 < p ∧ ∃ T, ∀ k ≥ T, qSeq h (k+p) = qSeq h k := by
  let L := words (2^h) (2^h)
  have mem (k : Nat) : qSeq h k ∈ L := by
    have S : qSeq h k ⊆ List.range (2^h) :=
      fun {a} ha => List.mem_range.mpr (bounded h k a ha)
    apply mem_words S
    simpa using List.Nodup.length_le_of_subset (qSeq_nd h k) S
  obtain ⟨a,b,lt,_,E⟩ := Rule30ZeroBoundaryBarriers.pigeonhole_gen
    (L.flatMap fun x => L.map (Prod.mk x)) (fun k => (qSeq h k, qSeq h (k+1)))
    (fun k => List.mem_flatMap.mpr ⟨_,mem k,List.mem_map.mpr ⟨_,mem (k+1),rfl⟩⟩)
  have P (i : Nat) : qSeq h (a+i) = qSeq h (b+i) ∧
      qSeq h (a+i+1) = qSeq h (b+i+1) := by
    induction i with
    | zero => exact Prod.mk.inj E
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      change qStep h (qSeq h (a+i+1)) (qSeq h (a+i)) =
        qStep h (qSeq h (b+i+1)) (qSeq h (b+i))
      rw [ih.1,ih.2]
  refine ⟨b-a,by omega,a,fun k hk => ?_⟩
  have B := (P (k-a)).1.symm
  rwa [show b+(k-a) = k+(b-a) by omega, Nat.add_sub_of_le hk] at B

/-- Any literal list period at positive height exceeds `h` and is divisible
by three. List order may carry information beyond the support itself. -/
theorem ordered_period_constraints {h p : Nat} (hh : 1 ≤ h) (hp : 0 < p)
    (H : ∃ T, ∀ k ≥ T, qSeq h (k+p) = qSeq h k) : h < p ∧ 3 ∣ p := by
  obtain ⟨T,H⟩ := H
  have P : SupportPeriod h p := ⟨hp,T,fun k hk => List.Perm.of_eq (H k hk)⟩
  obtain ⟨e,_,_,_,D⟩ := qSeq_support_period h hh
  exact ⟨period_gt_height P,Nat.dvd_trans (Nat.dvd_mul_right 3 (2^e)) (D p P)⟩

end Ruliology.CellularAutomata.Rule30QuotientPeriods
