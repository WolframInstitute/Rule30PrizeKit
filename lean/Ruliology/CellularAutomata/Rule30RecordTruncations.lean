module

public import Std
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Binomial reconstruction and period transfer at left-diagonal records

All indices refer directly to Rule30Diagonals.D in the single-seed orbit.
The source at a site is the right bit AND the negated current bit. This
splits Rule 30 into a Pascal update plus a Boolean correction.
Starting from Rule30Jen.cell and Rule30Diagonals.D_step, binomialParity
reconstructs Rule30Prize.center as the parity of the weighted sources.
Slices.prefix_eq truncates this reconstruction at diagonal J through time J.

Q m is the largest least eventual period through left diagonal m.
Rule30Diagonals.D_periodic makes these periods dyadic and
Rule30Diagonals.transducer_periodic bounds each increase by doubling.
At a strict increase Rule30LeftReset.D_evper_or_evwhite forces the preceding
diagonal to settle to white. Slices.transfer extracts a spaced difference of
the truncated reconstruction with least period 6 * Q m. Applying the inverse
period bound gives leastAtRecord and periodShape for the truncation itself.
Finally recordTruncations uses Rule30LeftUnbounded.D_period_unbounded to
obtain arbitrarily long exact center prefixes with arbitrarily large least
eventual periods of their extensions. This leaves center periodicity open.

arbitrarily_deep_large_periods combines Rule30LeftUnbounded.D_least_period_unbounded
with Rule30RightPeriods.period_gt: at arbitrarily large depths j every positive
eventual period of D j and of R j exceeds any given bound. white_precedes_large_periods
takes j at a strict record, so D j is eventually white while every positive eventual
period of D (j + 1), R j and R (j + 1) exceeds the bound.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30RecordTruncations
open Rule30Diagonals Rule30LeftReset

/-- Eventual periodicity with the indicated period, as in Rule30LeftReset.EvPer. -/
abbrev Tail := Rule30LeftReset.EvPer

/-- Every multiple of an eventual period is an eventual period. -/
theorem multiple {f : Nat → Bool} {p : Nat} (h : Tail f p) (k : Nat) :
    Tail f (p*k) := Rule30LeftUnbounded.EvPer.of_dvd h (Nat.dvd_mul_right _ _)

/-- The least positive eventual period of a Boolean stream. -/
def Least (f : Nat → Bool) (p : Nat) :=
  0 < p ∧ Tail f p ∧ ∀ q, 0 < q → Tail f q → p ≤ q

/-- A positive eventual period guarantees a least positive eventual period. -/
theorem least_exists {f : Nat → Bool} (p : Nat) (hp : 0 < p) (e : Tail f p) :
    ∃ q, Least f q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : ∃ q < p, 0 < q ∧ Tail f q
    · obtain ⟨q,a,b,c⟩ := h; exact ih q a b c
    exact ⟨p,hp,e,fun q hq t => Nat.le_of_not_gt (fun lt => h ⟨q,lt,hq,t⟩)⟩

/-- The least eventual period divides every eventual period by division with remainder. -/
theorem least_dvd {f : Nat → Bool} {p q : Nat} (h : Least f p) (e : Tail f q) :
    p ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  have a := Nat.mod_lt q h.1
  by_cases b : q%p = 0
  · exact b
  obtain ⟨s,u⟩ := multiple h.2.1 (q/p)
  obtain ⟨t,v⟩ := e
  apply False.elim
  apply Nat.not_le_of_lt a
  apply h.2.2 _ (by omega)
  refine ⟨s+t,?_⟩
  intro i hi
  rw [← u (i+q%p) (by omega),Nat.add_assoc,Nat.mod_add_div,v _ (by omega)]

/-- Every natural divisor of a power of two is a power of two. -/
theorem dyadic {p : Nat} (n : Nat) (h : p ∣ 2^n) : ∃ k, p = 2^k := by
  induction n generalizing p with
  | zero =>
    rw [Nat.pow_zero] at h
    exact ⟨0,Nat.eq_one_of_dvd_one h⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    obtain ⟨q,e⟩ := h
    by_cases a : p%2 = 0
    · have hp : p = 2*(p/2) := by omega
      rw [hp,Nat.mul_assoc] at e
      obtain ⟨k,b⟩ := ih (p := p/2) ⟨q,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩
      exact ⟨k+1,by rw [hp,b,Nat.pow_succ,Nat.mul_comm]⟩
    · have eq := congrArg (fun x : Nat => x%2) e
      change 2*2^n % 2 = p*q % 2 at eq
      rw [Nat.mul_mod p q, Nat.mul_mod_right] at eq
      rw [show p%2 = 1 by omega,Nat.one_mul,Nat.mod_mod] at eq
      have hq : q = 2*(q/2) := by omega
      rw [hq,Nat.mul_left_comm] at e
      exact ih ⟨q/2,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩

/-- Rule30Diagonals.D_periodic implies a dyadic least eventual period on each left diagonal. -/
theorem leastDyadic (j : Nat) : ∃ k, Least (D j) (2^k) := by
  obtain ⟨p,h⟩ := least_exists _ (Nat.pow_pos (by decide : 0 < 2)) (D_periodic j)
  obtain ⟨k,e⟩ := dyadic j (least_dvd h (D_periodic j))
  exact ⟨k,e ▸ h⟩

/-- Base-two logarithm of the least eventual period of the specified left diagonal. -/
noncomputable def exponent (j : Nat) := Classical.choose (leastDyadic j)

/-- The chosen exponent realizes the least eventual period of the diagonal. -/
theorem minimal (j : Nat) : Least (D j) (2^exponent j) := Classical.choose_spec (leastDyadic j)

/-- Largest period exponent among left diagonals up to the given depth. -/
noncomputable def peak : Nat → Nat
| 0 => exponent 0
| j+1 => max (peak j) (exponent (j+1))

/-- The running maximum dominates each earlier period exponent. -/
theorem dominates (j i : Nat) (h : i ≤ j) : exponent i ≤ peak j := by
  induction j with
  | zero => have e : i = 0 := by omega
            simp [e,peak]
  | succ j ih =>
    rw [peak]
    by_cases e : i = j+1
    · subst i; omega
    have := ih (by omega); omega

/-- Every diagonal through depth j eventually repeats with period two to the peak exponent. -/
theorem shared (j i : Nat) (h : i ≤ j) : Tail (D i) (2^peak j) := by
  have a := multiple (minimal i).2.1 (2^(peak j-exponent i))
  rw [← Nat.pow_add,Nat.add_sub_of_le (dominates j i h)] at a
  exact a

/-- Maximum of the least eventual periods of D 0 through D m. -/
noncomputable def Q (m : Nat) := 2^peak m

/-- Rule30LeftUnbounded.D_period_unbounded bounds depth in terms of its period record. -/
theorem bound (m : Nat) : m < 2^(2*Q m) := by
  obtain ⟨j,hj,bad⟩ := Rule30LeftUnbounded.D_period_unbounded (Q m) (Nat.two_pow_pos _)
  exact Nat.lt_of_not_ge (fun h => bad (shared m j (Nat.le_trans hj h)))

/-- A strict increase in the running record is attained by the new diagonal. -/
theorem newLeast (m : Nat) (h : Q m < Q (m+1)) : Least (D (m+1)) (Q (m+1)) := by
  unfold Q at *
  rw [peak] at h ⊢
  cases Nat.le_total (exponent (m+1)) (peak m) with
  | inl a => rw [Nat.max_eq_left a] at h; omega
  | inr a => rw [Nat.max_eq_right a]; exact minimal _

/-- A record diagonal cannot eventually repeat with the previous record period. -/
theorem noOld (m : Nat) (h : Q m < Q (m+1)) : ¬ Tail (D (m+1)) (Q m) :=
  fun e => Nat.not_le_of_lt h ((newLeast m h).2.2 _ (Nat.two_pow_pos _) e)

/-- Rule30LeftReset.D_evper_or_evwhite forces white stabilization immediately before each
record. -/
theorem reset (m : Nat) (h : Q m < Q (m+1)) : EvWhite (D m) := by
  cases m with
  | zero => exact False.elim (noOld 0 h (D_one_evper _))
  | succ j => exact (D_evper_or_evwhite (shared (j+1) j (by omega))
      (shared (j+1) (j+1) (by omega))).resolve_left (noOld _ h)

/-- Every strict increase of Q doubles it, by Rule30Diagonals.transducer_periodic. -/
theorem record (m : Nat) (h : Q m < Q (m+1)) : Q (m+1) = Q m * 2 := by
  have t : Tail (D (m+1)) (Q m * 2) := by
    cases m with
    | zero => exact D_one_evper _
    | succ j =>
      obtain ⟨a,u⟩ := shared (j+1) j (by omega)
      obtain ⟨b,v⟩ := shared (j+1) (j+1) (by omega)
      rw [Nat.mul_comm]
      refine ⟨a+b+Q (j+1),transducer_periodic
        (F := fun t x => D j t ^^ (D (j+1) t || x))
        (fun t _ => D_step j t) (fun t ht => ?_)⟩
      funext x
      unfold Q
      rw [u _ (by omega), v _ (by omega)]
  have b := (newLeast m h).2.2 _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) t
  have lt : peak m < peak (m+1) := Nat.lt_of_not_ge
    (fun e => Nat.not_le_of_lt h (Nat.pow_le_pow_right (by decide : 0 < 2) e))
  exact Nat.le_antisymm b (by unfold Q; rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) lt)

/-- The depth bound forces a doubling beyond every prescribed depth. -/
theorem infinitely_many_doublings (N : Nat) :
    ∃ m ≥ N, Q m < Q (m+1) ∧ Q (m+1) = Q m * 2 := by
  apply Classical.byContradiction
  intro hn
  have b (k : Nat) : Q (N+k) ≤ Q N := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have h : Q (N+k+1) ≤ Q (N+k) := Nat.le_of_not_gt
        (fun a => hn ⟨N+k,by omega,a,record _ a⟩)
      exact Nat.le_trans h ih

  have e := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left 2 (b (2^(2*Q N))))
  have a := bound (N+2^(2*Q N))
  omega

/-- A positive eventual period of a right diagonal already holds from time
zero, since the right diagonal has a positive period from time zero. -/
private theorem rightTail_gt {j p : Nat} (hj : 1 ≤ j) (hp : 0 < p)
    (tail : Tail (R j) p) : (j + 1) / 2 < p := by
  apply Rule30RightPeriods.period_gt hj hp
  obtain ⟨onset, h⟩ := tail
  intro t
  have large : onset ≤ onset * 2 ^ j := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left onset (Nat.two_pow_pos j)
  have e := h (t + onset * 2 ^ j) (by omega)
  rw [show t + onset * 2 ^ j + p = (t + p) + onset * 2 ^ j by omega,
    Rule30RightPeriods.PerF.mul (R_periodic j) onset (t + p),
    Rule30RightPeriods.PerF.mul (R_periodic j) onset t] at e
  exact e

/-- At arbitrarily large common depths, all positive eventual periods of
both diagonals exceed any prescribed bound. -/
theorem arbitrarily_deep_large_periods (depth limit : Nat) :
    ∃ j ≥ depth, (∀ p, 0 < p → Tail (D j) p → limit < p) ∧
      ∀ p, 0 < p → Tail (R j) p → limit < p := by
  let cutoff := depth + 2 * limit + 1
  obtain ⟨j, noSmall⟩ :=
    Rule30LeftUnbounded.D_least_period_unbounded (max limit (2 ^ cutoff))
  have deep : cutoff < j := by
    apply Nat.lt_of_not_ge
    intro shallow
    exact noSmall _ (Nat.two_pow_pos _) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) shallow) (Nat.le_max_right _ _)) (D_periodic j)
  unfold cutoff at deep
  refine ⟨j, by omega, ?_, ?_⟩
  · intro p pos per
    exact Nat.lt_of_not_ge (fun small => noSmall p pos
      (Nat.le_trans small (Nat.le_max_left _ _)) per)
  · intro p pos per
    have low := rightTail_gt (by omega : 1 ≤ j) pos per
    omega

/-- Arbitrarily deep white left diagonals immediately precede left diagonals
with large least periods. Both corresponding right diagonals also have large
least periods. -/
theorem white_precedes_large_periods (depth limit : Nat) :
    ∃ j ≥ depth, EvWhite (D j) ∧
      (∀ p, 0 < p → Tail (D (j + 1)) p → limit < p) ∧
      ∀ p, 0 < p → (Tail (R j) p ∨ Tail (R (j + 1)) p) → limit < p := by
  obtain ⟨j, deep, recordStep, _⟩ :=
    infinitely_many_doublings (depth + 2 ^ (2 * limit) + 2 * limit + 2)
  have powPositive : 0 < 2 ^ (2 * limit) := Nat.two_pow_pos _
  have large : limit < Q j := by
    apply Nat.lt_of_not_ge
    intro small
    have monotone := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left 2 small)
    have depthBound := bound j
    omega
  refine ⟨j, by omega, reset j recordStep, ?_, ?_⟩
  · intro p pos per
    exact Nat.lt_of_le_of_lt (Nat.le_of_lt large)
      (Nat.lt_of_lt_of_le recordStep ((newLeast j recordStep).2.2 p pos per))
  · intro p pos per
    rcases per with h | h
    · have low := rightTail_gt (by omega : 1 ≤ j) pos h
      omega
    · have low := rightTail_gt (by omega : 1 ≤ j + 1) pos h
      omega

namespace Newton

/-- Periodicity starting at index zero. -/
def Per (f : Nat → Bool) (p : Nat) := ∀ t, f (t+p) = f t

/-- A Boolean stream indexed by natural numbers. -/
abbrev S := Nat → Bool

/-- Pointwise XOR of two streams. -/
def plus (f g : S) : S := fun i => f i ^^ g i

/-- Shift a stream forward by one sample. -/
def sh (f : S) : S := fun i => f (i+1)

/-- For a stream periodic from zero, every eventual period holds from zero. -/
theorem pure_tail {f : S} {p q : Nat} (hp : 0 < p) (h : Per f p) (t : Tail f q) : Per f q := by
  obtain ⟨τ,b⟩ := t
  have move (i k : Nat) : f (i+p*k) = f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  intro i
  have l := Nat.mul_le_mul_right τ hp
  rw [← move (i+q) τ,show i+q+p*τ=i+p*τ+q by omega,b _ (by omega),move]
end Newton
namespace Lift

/-- An integer local update on a three-cell neighborhood. -/
abbrev Rule := Nat → Nat → Nat → Nat

/-- Parity of a natural number. -/
def bit (a : Nat) := decide (a%2=1)

/-- Oriented Pascal update with a unit correction for a white center and black right cell. -/
def side (a b c : Nat) := a+b+(bit c && !bit b).toNat

/-- A local update is compatible when parity commutes with the Rule 30 update. -/
def Compatible (g : Rule) := ∀ a b c, bit (g a b c) = Rule30Jen.rule (bit a) (bit b) (bit c)

/-- Parity sends addition to XOR. -/
theorem bit_add (a b : Nat) : bit (a+b) = (bit a ^^ bit b) := by
  unfold bit
  rw [Nat.add_mod]
  rcases show a%2=0 ∨ a%2=1 by omega with h|h <;>
    rcases show b%2=0 ∨ b%2=1 by omega with j|j <;> rw [h,j] <;> decide

/-- Embedding a bit as a natural number preserves its parity. -/
theorem bit_bool (x : Bool) : bit x.toNat = x := by cases x <;> decide

/-- The oriented Pascal correction reproduces Rule30Jen.rule modulo two. -/
theorem side_ok : Compatible side := by
  intro a b c
  simp only [side,bit_add,bit_bool,Rule30Jen.rule]
  cases bit a <;> cases bit b <;> cases bit c <;> rfl

/-- Integer orbit with a single unit at the origin. -/
def run (g : Rule) : Nat → Int → Nat
| 0,x => if x=0 then 1 else 0
| t+1,x => g (run g t (x-1)) (run g t x) (run g t (x+1))

/-- Every compatible integer orbit reduces to Rule30Jen.cell at every site and time. -/
theorem reduction (g : Rule) (h : Compatible g) (t : Nat) (x : Int) :
    bit (run g t x) = Rule30Jen.cell t x := by
  induction t generalizing x with
  | zero => by_cases a : x=0 <;> simp [run,Rule30Jen.cell,a,bit]
  | succ t ih => rw [run,h,ih,ih,ih,Rule30Jen.cell]
end Lift

namespace Source
open Lift

/-- Source indicator on positive diagonal j at offset d from the center. -/
def mark (j d : Nat) := D j (j+d-1) && !(D (j-1) (j+d-1))

/-- Each positive-index source reads a white cell with a black eastern neighbor. -/
theorem physical (m d : Nat) :
    mark (m+1) d = (Rule30Jen.cell (m+d) (-(d:Int)+1) && !Rule30Jen.cell (m+d) (-(d:Int))) := by
  unfold mark
  rw [show m+1+d-1=m+d by omega,Nat.add_sub_cancel,D,D]
  rw [show (↑(m+1:Nat):Int)-↑(m+d:Nat) = -(d:Int)+1 by omega,
      show (m:Int)-↑(m+d:Nat) = -(d:Int) by omega]

/-- The oriented integer lift is a Pascal recurrence driven by the Boolean source. -/
theorem force (m d : Nat) :
    run side (m+d+1) (-(d:Int)) =
      run side (m+d) (-(d:Int)-1) + run side (m+d) (-(d:Int)) + (mark (m+1) d).toNat := by
  rw [run,side,reduction _ side_ok,reduction _ side_ok,physical]
end Source
namespace Slices
open Newton Source

/-- Left diagonal j starting when it meets the center. -/
def b (j d : Nat) := D j (j+d)

/-- Source streams with a unit boundary at diagonal zero. -/
def src : Nat → S
| 0 => fun _ => true
| j+1 => mark (j+1)

/-- Coefficients of f(z²/(1+z))/(1+z) in characteristic two. -/
def B (f : S) : Nat → Bool
| 0 => f 0
| 1 => f 0
| n+2 => B f (n+1) ^^ B (sh f) n

/-- XOR of delayed source transforms from diagonal zero through the truncation index. -/
def G : Nat → S
| 0 => B (src 0)
| j+1 => fun n => G j n ^^ (if j+1 ≤ n then B (src (j+1)) (n-(j+1)) else false)

/-- The source transform B is linear over binary streams. -/
theorem distrib (f g : S) (n : Nat) :
    B (plus f g) n = (B f n ^^ B g n) := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      rw [B,B.eq_3 f,B.eq_3 g,ih (n+1) (by omega),
          show sh (plus f g) = plus (sh f) (sh g) by rfl,ih n (by omega)]
      cases B f (n+1) <;> cases B g (n+1) <;> cases B (sh f) n <;> cases B (sh g) n <;> rfl

/-- The first sample of b j is the official center bit at time j. -/
theorem atCenter (j : Nat) : b j 0 = Rule30Prize.center j := by
  rw [b,D,Nat.add_zero,Int.sub_self]; rfl

/-- Rule30Diagonals.D_zero initializes the zeroth source. -/
theorem init0 : b 0 = src 0 := funext (fun d => by
  unfold b; rw [D_zero]; rfl)

/-- The first source is the XOR of the first two diagonal tails. -/
theorem init1 : src 1 = plus (b 1) (b 0) := by
  funext d
  change mark 1 d = _
  rw [mark,show 1+d-1=d by omega,show 1-1=0 by decide,D_zero]
  unfold plus b
  rw [show 1+d=d+1 by omega,D_one,D_zero]
  simp

/-- Rule30Diagonals.D_step expresses the source using three adjacent diagonal tails. -/
theorem source_step (j : Nat) :
    src (j+2) = plus (plus (b (j+2)) (b (j+1))) (sh (b j)) := by
  funext d
  rw [src,mark,Nat.add_sub_cancel,show j+1+1+d-1=j+1+d by omega]
  unfold plus sh b
  rw [show j+2+d=j+1+d+1 by omega,show j+(d+1)=j+1+d by omega,D_step j]
  generalize D j (j+1+d) = x
  generalize D (j+1) (j+1+d) = y
  generalize D (j+2) (j+1+d) = z
  cases x <;> cases y <;> cases z <;> rfl

/-- Adding the next source adds its transform with the appropriate delay. -/
theorem insert (j n : Nat) :
    G (j+1) (j+1+n) = (G j (j+1+n) ^^ B (src (j+1)) n) := by
  simp [G,Nat.le_add_right]

/-- Adjacent source terms cancel, leaving only two boundary diagonals after truncation. -/
theorem telescope (j n : Nat) :
    G (j+1) (j+1+n) =
      (B (b (j+1)) n ^^ B (b j) (n+1) ^^ B (b j) n) := by
  induction j generalizing n with
  | zero =>
    rw [insert,G,← init0,init1,distrib,show 0+1+n=n+1 by omega]
    cases B (b 0) (n+1) <;> cases B (b 1) n <;> cases B (b 0) n <;> rfl
  | succ j ih =>
    rw [insert,show j+1+1+n=j+1+(n+1) by omega,ih,source_step,
        distrib,distrib,B.eq_3 (b j) n]
    generalize B (b (j+1)) (n+1) = a
    generalize B (b j) (n+1) = c
    generalize B (sh (b j)) n = d
    generalize B (b (j+2)) n = e
    generalize B (b (j+1)) n = f
    cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- For every J, the truncated source sum G J agrees with Rule30Prize.center at all times
through J. -/
theorem prefix_eq (J t : Nat) (h : t ≤ J) : G J t = Rule30Prize.center t := by
  induction J with
  | zero =>
    have : t=0 := by omega
    subst t; rw [G,← init0,B,atCenter]
  | succ J ih =>
    by_cases q : t=J+1
    · subst t
      have a := telescope J 0
      simp only [Nat.add_zero,B,atCenter] at a
      simpa using a
    simp [G,show ¬ J+1 ≤ t by omega,ih (by omega)]
end Slices
namespace Slices
open Newton

/-- Discard the first d terms of a stream. -/
def dropN (f : S) (d : Nat) : S := fun i => f (i+d)

/-- XOR the two translates by d and twice d. -/
def M (f : S) (d : Nat) : S := fun i => f (i+d) ^^ f (i+d+d)

/-- Applying the spaced XOR twice doubles its lag. -/
theorem doubled (f : S) (d : Nat) : M (M f d) d = M f (d*2) := by
  funext i
  simp only [M, show i+d+d=i+d*2 by omega,show i+d*2+d+d=i+d*2+d*2 by omega]
  simp

/-- A dyadic spaced XOR of the transformed stream shifts the input by the same dyadic amount. -/
theorem jump (f : S) (k : Nat) :
    M (B f) (2^k) = B (dropN f (2^k)) := by
  induction k generalizing f with
  | zero =>
    funext i
    change (B f (i+1) ^^ B f (i+2)) = B (sh f) i
    rw [B.eq_3 f i]; simp
  | succ k ih =>
    rw [Nat.pow_succ,← doubled,ih,ih]
    congr 1
    funext i
    unfold dropN
    rw [show i+2^k+2^k=i+2^k*2 by omega]

/-- The source transform B determines the input stream uniquely. -/
theorem inject (f g : S) (h : B f = B g) : f=g := by
  have e (i : Nat) : B (dropN f i) = B (dropN g i) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have u := congrArg (fun s => M s (2^0)) ih
      rw [jump,jump] at u
      have l (s : S) : dropN (dropN s i) (2^0) = dropN s (i+1) := by
        funext t; unfold dropN; rw [show t+2^0+i=t+(i+1) by omega]
      rwa [l,l] at u
  funext i
  have u := congrFun (e i) 0
  simpa [B,dropN] using u

/-- An odd divisor of three times a power of two divides three. -/
theorem divides_aux (d k : Nat) (h : d ∣ 3*2^k) (a : d%2=1) : d ∣ 3 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    obtain ⟨m,e⟩ := h
    have v := congrArg (fun x : Nat => x%2) e
    rw [Nat.mul_mod d m,a] at v
    have z : m=2*(m/2) := by omega
    apply ih
    refine ⟨m/2,?_⟩
    rw [z,Nat.mul_left_comm] at e
    omega

/-- For a stream of period twice a dyadic lag but without that half-period, B triples the least
period. -/
theorem exact_B (f : S) (k : Nat)
    (periodic : Per f (2^k*2)) (short : ¬ Per f (2^k)) :
    Least (B f) (3*(2^k*2)) := by
  let r := 2^k
  let s := B f
  have rp : 0 < r := Nat.pow_pos (by decide)
  have full : M s (r*2) = s := by
    change M (B f) (2^k*2) = B f
    rw [← Nat.pow_succ,jump,show dropN f (2^(k+1))=f by
      funext i; rw [dropN,Nat.pow_succ]; exact periodic i]
  have low : M s r ≠ s := by
    intro e
    unfold s r at e
    rw [jump] at e
    exact short (fun t => congrFun (inject _ _ e) t)
  have rel (i : Nat) : (s (i+2*r) ^^ s (i+4*r)) = s i := by
    have := congrFun full i
    unfold M at this
    rwa [show i+r*2+r*2=i+4*r by omega,show i+r*2=i+2*r by omega] at this
  have all : Per s (3*(r*2)) := by
    intro i
    have a := rel i
    have b := rel (i+2*r)
    rw [show i+2*r+2*r=i+4*r by omega,show i+2*r+4*r=i+3*(r*2) by omega] at b
    rw [← a,← b]; cases s (i+4*r) <;> cases s (i+3*(r*2)) <;> rfl
  have big : ¬ Per s (r*2) := by
    intro w
    have a (i : Nat) : s i = false := by
      have b := congrFun full i
      unfold M at b
      rw [w (i+r*2),w i] at b; simpa using b.symm
    apply low; funext i; simp [M,a]
  have mid : ¬ Per s (3*r) := by
    intro w
    apply low; funext i
    have a := rel i
    rw [show i+4*r=i+r+3*r by omega,w,Bool.xor_comm,show i+2*r=i+r+r by omega] at a
    exact a
  have hp : 0 < 3*(r*2) := by omega
  have ht : Tail s (3*(r*2)) := ⟨0,fun i _ => all i⟩
  obtain ⟨p,hp'⟩ := least_exists _ hp ht
  obtain ⟨d,e⟩ := least_dvd hp' ht
  have pos := hp'.1
  have z : 0 < d := Nat.pos_of_ne_zero (by intro u; rw [u,Nat.mul_zero] at e; omega)
  have rep (l n : Nat) (hn : p*l=n) : Per s n := by
    subst n
    exact pure_tail hp all (multiple hp'.2.1 l)
  by_cases a : d%2=0
  · have b : d=d/2*2 := by omega
    rw [b,← Nat.mul_assoc p] at e
    exact False.elim (mid (rep (d/2) _ (by omega)))
  have u := divides_aux d (k+1) (by rw [Nat.pow_succ]; exact ⟨p,e.trans (Nat.mul_comm _ _)⟩)
    (by omega)
  obtain ⟨l,g⟩ := u
  have v := Nat.le_of_dvd (by decide : 0<3) (show d ∣ 3 from ⟨l,g⟩)
  have h : d=1 ∨ d=3 := by omega
  rcases h with h|h
  · rw [h,Nat.mul_one] at e
    change Least s (3*(r*2))
    rwa [e]
  rw [h] at e
  exact False.elim (big (rep 1 _ (by omega)))

/-- The transform of the zero stream vanishes. -/
theorem vanish (f : S) (h : ∀ i, f i = false) (n : Nat) : B f n = false := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 => exact h 0
    | n+2 =>
      rw [B,ih (n+1) (by omega) _ h,ih n (by omega) (sh f) (fun j => h (j+1))]
      rfl

/-- After the preceding diagonal settles to white, the dyadic difference isolates the next
diagonal. -/
theorem extract (m k : Nat) (off : ∀ i, b m (i+2^k)=false) :
    M (dropN (G (m+1)) (m+1)) (2^k) = B (dropN (b (m+1)) (2^k)) := by
  have z (i : Nat) : (B (b m) (i+2^k) ^^ B (b m) (i+2^k+2^k)) = false := by
    have e := congrFun (jump (b m) k) i
    exact e.trans (vanish _ off i)
  have a (i : Nat) : B (b m) (i+2^k) = B (b m) (i+2^k+2^k) := by
    have e := z i
    exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ e
  rw [← jump]
  funext i
  simp only [M,dropN,Nat.add_comm (i+2^k) (m+1),Nat.add_comm (i+2^k+2^k) (m+1),
     telescope,show i+2^k+1=i+1+2^k by omega,show i+2^k+2^k+1=i+1+2^k+2^k by omega]
  rw [a (i+1),a i]
  cases B (b m) (i+1+2^k+2^k) <;> cases B (b m) (i+2^k+2^k) <;>
    cases B (b (m+1)) (i+2^k) <;> cases B (b (m+1)) (i+2^k+2^k) <;> rfl

/-- At every left-diagonal record m+1, some dyadic spaced XOR of the truncated sum starting at
m+1 has least eventual period three times the new record. Uses
Rule30LeftReset.D_evper_or_evwhite via reset and the transform law exact_B. -/
theorem transfer (m : Nat) (h : Q m < Q (m+1)) :
    ∃ k, Least (M (dropN (G (m+1)) (m+1)) (2^k)) (3*(Q m*2)) := by
  have z := newLeast m h
  rw [record m h] at z
  obtain ⟨T,g⟩ := reset m h
  obtain ⟨U,u⟩ := z.2.1
  let k := T+U
  have high : T+U < 2^k := Nat.lt_two_pow_self
  refine ⟨k,?_⟩
  rw [extract _ _ (by intro i; unfold b; apply g; omega)]
  apply exact_B _ (peak m)
  · intro i
    change D (m+1) (m+1+(i+Q m*2+2^k)) = D (m+1) (m+1+(i+2^k))
    rw [show m+1+(i+Q m*2+2^k)=m+1+(i+2^k)+Q m*2 by omega,u _ (by omega)]
  · intro bad
    have pos : 0 < Q m := Nat.pow_pos (by decide)
    have v : Tail (D (m+1)) (Q m) := by
      refine ⟨m+1+2^k,fun i hi => ?_⟩
      have e := bad (i-(m+1+2^k))
      change D (m+1) (m+1+(i-(m+1+2^k)+Q m+2^k)) =
        D (m+1) (m+1+(i-(m+1+2^k)+2^k)) at e
      rwa [show m+1+(i-(m+1+2^k)+Q m+2^k)=i+Q m by omega,
        show m+1+(i-(m+1+2^k)+2^k)=i by omega] at e
    have := z.2.2 _ pos v
    omega

/-- Every eventual period of a record truncation is divisible by six times the previous record.
-/
theorem divisible (m p : Nat) (h : Q m < Q (m+1)) (hp : Tail (G (m+1)) p) :
    6 * Q m ∣ p := by
  obtain ⟨k,least⟩ := transfer m h
  rw [show 6*Q m=3*(Q m*2) by omega]
  apply least_dvd least
  obtain ⟨T,g⟩ := hp
  refine ⟨T,fun i hi => ?_⟩
  unfold M dropN
  rw [show i+p+2^k+(m+1)=i+2^k+(m+1)+p by omega,
    show i+p+2^k+2^k+(m+1)=i+2^k+2^k+(m+1)+p by omega,g _ (Nat.le_trans hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),g _ (Nat.le_trans hi (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)))]

end Slices
namespace IntegralSlices
open Lift Slices Source Newton

/-- The oriented integer lift in left-diagonal coordinates. -/
def Y (j d : Nat) := run side (j+d) (-(d:Int))

/-- The binary source embedded as a natural number. -/
def impulse (j d : Nat) := (src j d).toNat

/-- The oriented lift vanishes strictly west of the light cone. -/
theorem out (n : Nat) (i : Int) (h : i < -(n:Int)) : run side n i = 0 := by
  induction n generalizing i with
  | zero => simp [run,show i ≠ 0 by omega]
  | succ n ih =>
    rw [run,ih _ (by omega),ih i (by omega),ih _ (by omega)]; rfl

/-- The left boundary of the oriented lift is identically one. -/
theorem edge_val (d : Nat) : Y 0 d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold Y at *
    rw [Nat.zero_add] at *
    rw [run,side,out d _ (by omega),out d _ (by omega),
      show -(↑(d+1:Nat):Int)+1= -(d:Int) by omega,ih]; rfl

/-- The first inner diagonal adds its source to the boundary value. -/
theorem one_val (d : Nat) : Y 1 d = Y 0 d + impulse 1 d := by
  unfold Y impulse
  rw [show 1+d=0+d+1 by omega,force 0 d,
      out (0+d) (-(d:Int)-1) (by omega),Nat.zero_add (run side _ _)]
  rfl

/-- Interior lifted diagonals obey the driven Pascal recurrence in diagonal coordinates. -/
theorem recY (j d : Nat) : Y (j+2) d = Y (j+1) d + Y j (d+1) + impulse (j+2) d := by
  unfold Y impulse
  rw [show j+2+d=j+1+d+1 by omega,force (j+1) d, Nat.add_comm (run side _ _),
      show j+1+d=j+(d+1) by omega,show -(d:Int)-1= -(↑(d+1:Nat):Int) by omega]
  rfl

/-- Weighted paths with steps of length one and two, sampling f once per path according to its
number of double steps. -/
def paths (f : Nat → Nat) : Nat → Nat
 | 0 => f 0
 | 1 => f 0
 | n+2 => paths f (n+1) + paths (fun d => f (d+1)) n

/-- Sum the contributions of successive source diagonals up to the specified depth. -/
def partialSum (j d : Nat) : Nat → Nat
 | 0 => impulse j d
 | n+1 => paths (fun i => impulse j (d+i)) (n+1) + partialSum (j+1) d n

/-- Path summation modulo two gives the Boolean source transform B. -/
theorem readParity (f : S) (n : Nat) :
    bit (paths (fun d => (f d).toNat) n) = B f n := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 => exact bit_bool _
    | n+2 =>
      rw [paths,bit_add,ih (n+1) (by omega),B.eq_3]; exact congrArg (fun x => B f (n+1) ^^ x) (ih n (by omega) (sh f))

/-- The finite source sum obeys the same forced recurrence as the oriented lift. -/
theorem recSum (j d n : Nat) :
    partialSum j d (n+2) = partialSum j d (n+1) + partialSum j (d+1) n + impulse (j+n+2) d := by
  induction n generalizing j with
  | zero =>
    simp only [partialSum,paths,Nat.add_zero]
    ac_rfl
  | succ n ih =>
    rw [partialSum,paths,ih (j+1),partialSum.eq_2 j d (n+1),partialSum.eq_2 j (d+1) n]
    have eq : (fun i => impulse j (d+(i+1))) = (fun i => impulse j (d+1+i)) := by
      funext i; rw [show d+(i+1)=d+1+i by omega]
    rw [eq,show j+1+n+2=j+(n+1)+2 by omega]; omega

/-- The lifted diagonal equals the path sum of all contributing sources. -/
theorem decomposition (n d : Nat) : Y n d = partialSum 0 d n := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    match n with
    | 0 => rw [edge_val]; rfl
    | 1 => rw [one_val,edge_val,partialSum,paths,partialSum]; rfl
    | n+2 =>
      rw [recY,ih (n+1) (by omega),ih n (by omega),recSum,Nat.zero_add]

/-- The center of the oriented lift is a finite sum of source contributions. -/
theorem center (n : Nat) : run side n 0 = partialSum 0 0 n := by
  simpa [Y] using decomposition n 0
end IntegralSlices
namespace IntegralSlices

/-- Natural binomial coefficient defined by Pascal recursion. -/
def choose : Nat → Nat → Nat
 | _,0 => 1
 | 0,_+1 => 0
 | n+1,k+1 => choose n (k+1)+choose n k

/-- Binomial coefficients vanish above the row index. -/
theorem over (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih _ (by omega),ih _ (by omega)]

/-- Number of paths of length n with d double steps. -/
def weight (n d : Nat) := choose (n-d) d

/-- Paths with d double steps need at least twice d units of length. -/
theorem vanish (n d : Nat) (h : n < 2*d) : weight n d = 0 :=
  over _ _ (by omega)

/-- Partition paths by the length of the last step. -/
theorem identity (n d : Nat) : weight (n+2) (d+1) =
    weight (n+1) (d+1)+weight n d := by
  by_cases a : n<d
  · rw [vanish _ _ (by omega),vanish (n+1) _ (by omega),vanish _ _ (by omega)]
  unfold weight
  rw [show n+2-(d+1)=n-d+1 by omega,show n+1-(d+1)=n-d by omega,choose]

/-- Sum a function on the initial segment of the specified length. -/
def sum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => sum f k + f k

/-- Binomial path sum truncated to fewer than k double steps. -/
def formula (f : Nat → Nat) (n k : Nat) := sum (fun d => f d * weight n d) k

/-- The weighted sum splits into the two possible final step lengths. -/
theorem sumRule (f : Nat → Nat) (n k : Nat) :
    formula f (n+2) (k+1) = formula f (n+1) (k+1) + formula (fun i => f (i+1)) n k := by
  unfold formula
  induction k with
  | zero => simp [sum,weight,choose]
  | succ k ih =>
    rw [sum,ih,sum.eq_2 (fun d => f d * weight (n+1) d) (k+1),
      sum.eq_2 (fun d => f (d+1)*weight n d) k,identity,Nat.mul_add]
    dsimp only; omega

/-- At length zero or one the only path uses no double steps. -/
theorem tiny (f : Nat → Nat) (n k : Nat) (h : n≤1) :
    formula f n (k+1) = f 0 := by
  unfold formula
  induction k with
  | zero => simp [sum,weight,choose]
  | succ k ih => rw [sum,ih,vanish n _ (by omega),Nat.mul_zero,Nat.add_zero]

/-- Including all feasible double-step counts gives the exact path sum. -/
theorem expansion (f : Nat → Nat) (n k : Nat) (h : n<2*k) :
    paths f n = formula f n k := by
  induction n using Nat.strongRecOn generalizing k f with
  | ind n ih =>
    cases k with
    | zero => omega
    | succ k =>
      match n with
      | 0 | 1 => rw [tiny _ _ _ (by omega)]; rfl
      | n+2 =>
        rw [paths,ih (n+1) (by omega) _ _ (show n+1<2*(k+1) by omega),
          ih n (by omega) _ _ (show n<2*k by omega),sumRule]

/-- Sum the delayed binomial expansions of successive source diagonals. -/
def allSlices (j : Nat) : Nat → Nat
 | 0 => impulse j 0
 | n+1 => formula (impulse j) (n+1) ((n+1)/2+1) + allSlices (j+1) n

/-- Replacing path sums by their finite binomial formulas preserves the reconstruction. -/
theorem expand_all (n j : Nat) : partialSum j 0 n = allSlices j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [partialSum,allSlices,ih,show (fun i => impulse j (0+i)) = impulse j by simp,
        expansion _ _ ((n+1)/2+1) (by omega)]

/-- The oriented integer center is exactly the binomial sum over sources. -/
theorem binomial_center (n : Nat) : Lift.run Lift.side n 0 = allSlices 0 n := by
  rw [center,expand_all]
end IntegralSlices

open Lift

/-- At every time t, Rule30Prize.center t is the parity of the sum over j from 0 to t and d from
0 to floor((t-j)/2) of choose(t-j-d,d) times impulse(j,d). This uses Rule30Jen.cell through the
oriented Pascal update. -/
theorem binomialParity (t : Nat) :
    bit (IntegralSlices.allSlices 0 t) = Rule30Prize.center t := by
  rw [← IntegralSlices.binomial_center,reduction _ side_ok]
  rfl

/-- A periodic spaced Boolean difference gives an explicit period of the source. -/
theorem recoverPeriod (f : Nat → Bool) (a d p : Nat)
    (h : Tail (Slices.M (Slices.dropN f a) d) p) :
    Tail f (d*p + d*p) := by
  obtain ⟨T,hT⟩ := multiple h d
  rw [Nat.mul_comm p d] at hT
  let g := fun t => f (t+d*p) ^^ f t
  have move (t : Nat) (ht : T+d+a ≤ t) : g (t+d) = g t := by
    have e := hT (t-d-a) (by omega)
    simp only [Slices.M,Slices.dropN,
      show t-d-a+d*p+d+a = t+d*p by omega,
      show t-d-a+d*p+d+d+a = t+d+d*p by omega,
      show t-d-a+d+a = t by omega,
      show t-d-a+d+d+a = t+d by omega] at e
    unfold g
    cases b : f (t+d*p) <;> cases c : f (t+d+d*p) <;>
      cases u : f t <;> cases v : f (t+d) <;> simp_all
  obtain ⟨U,hU⟩ := multiple (show Tail g d from ⟨T+d+a,move⟩) p
  refine ⟨U,fun t ht => ?_⟩
  have e := hU t ht
  unfold g at e
  rw [← Nat.add_assoc]
  cases b : f (t+d*p+d*p) <;> cases c : f (t+d*p) <;> cases v : f t <;>
    simp [b,c,v] at e ⊢

/-- At every strict increase of Q, the least eventual period of G (m+1) is a multiple of 6 times
the previous record and divides that multiple of 6 times a power of two, by Slices.transfer and
recoverPeriod. -/
theorem leastAtRecord (m : Nat) (h : Q m < Q (m+1)) :
    ∃ k p, Least (Slices.G (m+1)) p ∧ 6 * Q m ∣ p ∧ p ∣ 6 * Q m * 2^(k+1) := by
  obtain ⟨k,w⟩ := Slices.transfer m h
  have t := recoverPeriod _ _ _ _ w.2.1
  rw [← Nat.mul_two, Nat.mul_comm (2^k), Nat.mul_assoc, ← Nat.pow_succ,
    show 3*(Q m*2)=6*Q m by omega] at t
  have pos : 0 < 6*Q m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 2))
  obtain ⟨p,hp⟩ := least_exists _ (Nat.mul_pos pos (Nat.pow_pos (by decide))) t
  exact ⟨k,p,hp,Slices.divisible m p h hp.2.1,least_dvd hp t⟩

/-- At every strict increase of the left-diagonal period record Q, the truncated source sum
G (m+1) has least eventual period 6 times Q m times a power of two. Its odd part is exactly
three, by leastAtRecord and Rule30Diagonals.D_periodic. -/
theorem periodShape (m : Nat) (h : Q m < Q (m+1)) :
    ∃ r, Least (Slices.G (m+1)) (6 * Q m * 2^r) := by
  obtain ⟨k,p,hp,⟨q,hq⟩,hu⟩ := leastAtRecord m h
  rw [hq] at hu hp
  have pos : 0 < 6*Q m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 2))
  have hd : q ∣ 2^(k+1) := by
    obtain ⟨c,hc⟩ := hu
    rw [Nat.mul_assoc (6 * Q m) q c] at hc
    exact ⟨c,Nat.eq_of_mul_eq_mul_left pos hc⟩
  obtain ⟨r,hr⟩ := dyadic _ hd
  rw [hr] at hp
  exact ⟨r,hp⟩

/-- For arbitrary depth N and bound K, there is a record m+1 with m at least N whose source sum
agrees with Rule30Prize.center through m+1 and has all positive eventual periods greater than K
and divisible by 6 times Q m. Uses Rule30LeftUnbounded.D_period_unbounded via bound. -/
theorem recordTruncations (N K : Nat) :
    ∃ m ≥ N, Q (m+1) = Q m * 2 ∧
      (∀ t ≤ m+1, Slices.G (m+1) t = Rule30Prize.center t) ∧
      (∃ p, Least (Slices.G (m+1)) p) ∧
      ∀ p > 0, Tail (Slices.G (m+1)) p → 6 * Q m ∣ p ∧ K < p := by
  obtain ⟨m,hm,hq,hd⟩ := infinitely_many_doublings (N+2^(2*K))
  obtain ⟨_,q,hmin,_⟩ := leastAtRecord m hq
  refine ⟨m,Nat.le_trans (Nat.le_add_right _ _) hm,hd,?_,⟨q,hmin⟩,?_⟩
  · intro t ht
    exact Slices.prefix_eq _ _ ht
  · intro p hp h
    have d := Slices.divisible m p hq h
    refine ⟨d,?_⟩
    have e := Nat.le_of_dvd hp d
    apply Classical.byContradiction
    intro a
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*Q m ≤ 2*K by omega)
    have v := bound m
    omega

end Ruliology.CellularAutomata.Rule30RecordTruncations
