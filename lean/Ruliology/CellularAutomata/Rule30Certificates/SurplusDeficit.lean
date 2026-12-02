module

public import Ruliology.CellularAutomata.Rule30BlackPhasePeriods
public import Ruliology.CellularAutomata.Rule30SparseWhitePeriods

/-! Pay an increasing deficit at even offsets, for the actual singleton. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.SurplusDeficit
open Rule30Prize Rule30Jen Rule30CenterRuns Rule30RunReadoutFactors
open PeriodBudget

/-- A convenient elementary bound on the explicit padding threshold `Rule30ArbitraryWhitePadding.paddingThreshold`.
Write s=2^(20n). The warmup is at most 2s²+s+9n and the other
entry threshold is 319n+20s. -/
theorem padding_size (n : Nat) : Rule30ArbitraryWhitePadding.paddingThreshold n ≤ 2^(40*n+6) := by
  open Rule30ArbitraryWhitePadding Physical in
    let s := 2^(20*n)
    have pos : 0<s := Nat.two_pow_pos _
    have large : 20*n<s := Nat.lt_two_pow_self
    have sq : s≤s*s := Nat.le_mul_of_pos_right s pos
    have pow : 2^(40*n+6)=s*s*64 := by
      rw [show 40*n+6=(20*n+20*n)+6 by omega,Nat.pow_add,Nat.pow_add]
    rw [pow]
    dsimp [paddingThreshold,warmup,age,Rule30AgedLeftDiagonals.resetAge,
      stripeWidth,bound,upper,lower]
    change max ((s-1+2*s*s)+9*n) (_+9*(n+_)) ≤ s*s*64
    rw [Nat.mul_assoc,show 2^(20*n+1)=s*2 by rw [Nat.pow_succ]]
    omega

private theorem count_one_before (f : Nat → Bool) {m q : Nat}
    (one : ∀ u, u<m → f u=true → u=q) (n : Nat) :
    (List.range n).countP f ≤ (if q<n then 1 else 0)+(n-m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append]
    cases bit : f n
    · simp [bit]; split at ih <;> split <;> omega
    · have forced : n<m → n=q := fun h => one n h bit
      simp [bit]; split at ih <;> split <;> omega

/-- If an even-offset eastern white interval comes within K ticks of an
entire proposed period after paying its distance, the period is bounded
by an explicit function of K alone, independently of onset and offset. -/
theorem even_near_period {a j L T p K : Nat} (hp : 0<p) (per : PeriodFrom T p)
    (late : T≤a) (even : j%2=0) (w : WhiteRun a j L) (near : j+p≤L+K) :
    p ≤ CyclicClusters.bound (K+1) := by
  apply Rule30BlackPhasePeriods.period_bound_of_count (a:=a) hp (fun t ht => per t (by omega))
  obtain ⟨l,profile⟩ := west_of_white a L j w
  have one (u : Nat) (hu : u<p-K) (on : center (a+u)=true) : u=l+1-j := by
    have eq := profile j u (by omega)
    rw [Int.sub_self] at eq
    change cell (a+u) 0=true at on
    have pRow := preRow_eq_true (eq.symm.trans on)
    omega
  have count := count_one_before (fun u => center (a+u)) one p
  split at count <;> omega

/-- Beyond the stated computable threshold, the deficit can be prescribed
in advance. The statement also covers sources whose interval is shorter
than their eastern distance. -/
theorem even_growing_deficit {a j L T p : Nat} (K : Nat) (hp : 0<p)
    (large : CyclicClusters.bound (K+1)<p) (per : PeriodFrom T p) (late : T≤a)
    (even : j%2=0) (w : WhiteRun a j L) : L+K<j+p := by
  apply Classical.byContradiction
  intro close
  exact (Nat.not_le_of_gt large) (even_near_period hp per late even w (by omega))

/-- Effective bounds from either colour, in the same complete period.
The white inequality is `Rule30SparseWhitePeriods.period_le_white_span`. -/
theorem both_colour_bounds {T p : Nat} (hp : 0<p) (per : PeriodFrom T p) :
    p ≤ CyclicClusters.bound (blackCount (T+p)-blackCount T) ∧
    p ≤ Rule30SparseWhitePeriods.whiteBound (Rule30SparseWhitePeriods.whiteCount T p) :=
  ⟨Rule30BlackPhasePeriods.period_bound_of_increment hp per (Nat.le_refl _),
   Rule30SparseWhitePeriods.period_le_white_span hp per⟩

end Ruliology.CellularAutomata.Rule30Certificates.SurplusDeficit
