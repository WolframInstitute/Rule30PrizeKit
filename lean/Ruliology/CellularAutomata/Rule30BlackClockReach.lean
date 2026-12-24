module
public import Ruliology.CellularAutomata.Rule30AlternatingPreimageSync
public import Ruliology.CellularAutomata.Rule30ClockReach
public import Ruliology.CellularAutomata.Rule30SuperluminalWaves

/-!
# Black runs limited by a settled western clock

Rows are read from their leftmost black cell. Let a black run of length L in a fixed physical column
start at distance m from the edge at age a. If diagonals k−1 and k repeat with period p ≤ 2^e from
T, then 5L + 3k ≤ 3m + 23 whenever 5(T + (2e+9)p) + m ≤ 5a + k and k + 10p + 10 ≤ m
(`black_run_of_pair`). Equal prefixes through k at T and T + p suffice (`black_run_of_return`).

A long black run makes the rows before it alternate (`black_tail`). The alternating stripe is black
at consecutive ticks on consecutive diagonals, so one period of the clock crosses many of them, and
the crossed distance doubles every two periods (`Rule30ClockReach.climb`). Once the clock has crossed
4p diagonals, two equal words of 2p cells, two apart, contradict `Rule30ClockReach.settled_tile`.

With the clocks of `Rule30ClockReach.boundary`, 5L + 84(⌊log₂ a⌋ − ⌊log₂⌊log₂ a⌋⌋) + 262699 ≤ 3m
in every column of every configuration with a leftmost black cell, when a ≤ 2m, m ≤ 2a and
m + 1048576 ≤ 5a (`every_column_black`), and at the centre of the single seed from a = 262144
(`seed_black_log`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30BlackClockReach
set_option autoImplicit false

open Rule30Realization Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30ClockReach
open Rule30AlternatingPreimageSync (alternate black_tail_sync)

variable {b : Nat → Nat → Bool}

/-- Before a black run the row alternates. s rows before the run starts at distance m from the edge,
the cells at distances m−s−d with 4s ≤ d < s+L read black exactly for even d. -/
theorem black_tail (law : Recurrence b) {a m L s d : Nat} (hs : s ≤ a) (near : 4*s ≤ d)
    (far : d < s+L) (fit : s+d ≤ m) (run : ∀ t, t < L → b (m+t) (a+t)=true) :
    b (m-s-d) (a-s) = alternate true d := by
  obtain ⟨x,left,row⟩ := Rule30ErrorEdge.exists_configuration law (a-s)
  have h := black_tail_sync (fun q => evol x 0 (q+(m-s:Nat))) s L d (by
    intro t lo hi
    have e := row (m-s+t) t
    unfold Ld at e
    rw [Rule30SuperluminalWaves.evol_shift, show (0:Int)+(m-s:Nat)=0-t+(m-s+t:Nat) by omega]
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    · rw [show m-s+t=m+(t-s) by omega,show a-s+t=a+(t-s) by omega]
      exact run _ (by omega)) near far
  have e := row (m-s-d) 0
  unfold Ld at e
  rw [show -(d:Int)+(m-s:Nat)=0-(0:Nat)+(m-s-d:Nat) by omega,e] at h
  exact h

private theorem alternate_congr {d e : Nat} (h : d%2=e%2) : alternate true d=alternate true e := by
  unfold alternate; rw [h]

/-- If wheels k−1 and k repeat with period p ≤ 2^e from T, a long black run at distance m reads out
an alternating stripe that carries the p-clock 4p wheels further, faster at each lap. -/
theorem black_run_of_pair (law : Recurrence b) (root : b 0 0=true) {k T p e a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (hpe : p ≤ 2^e) (start : Pair b k T p)
    (age : 5*(T+(2*e+9)*p)+m ≤ 5*a+k) (width : k+10*p+10 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=true) : 5*L+3*k ≤ 3*m+23 := by
  apply Nat.le_of_not_gt
  intro long
  obtain ⟨s,r,hr,hm⟩ : ∃ s r, r < 5 ∧ m=k+5*s+r := ⟨(m-k)/5,(m-k)%5,by omega,by omega⟩
  obtain ⟨A,ha⟩ : ∃ A, a=A+s := ⟨a-s,by omega⟩
  have stripe (j x : Nat) (h1 : j ≤ 5*x) (h2 : 2*x ≤ j+3) (h3 : x ≤ s) :
      b (k+j) (A+x)=alternate true (m-(s-x)-(k+j)) := by
    have h := black_tail law (s:=s-x) (d:=m-(s-x)-(k+j)) (by omega : s-x ≤ a)
      (by omega) (by omega) (by omega) run
    rwa [show m-(s-x)-(m-(s-x)-(k+j))=k+j by omega,show a-(s-x)=A+x by omega] at h
  have carried (J : Nat) (hJ : J ≤ 4*p) : Pair b (k+J) A p := by
    apply climb (g:=2) (c:=1) (E:=e+2) (by decide) start
    · rw [Nat.pow_add]; omega
    · rw [show 2*(e+2)+1=2*e+5 by omega]
      have : (2*e+9)*p=(2*e+5)*p+4*p := by rw [←Nat.add_mul]
      omega
    intro j q U hq fit old pair
    obtain ⟨x,h1,h2,h3⟩ : ∃ x, j ≤ 5*x ∧ 2*(x+q) ≤ j+q+4 ∧ (m-(s-x)-(k+j))%2=0 := by
      by_cases even : (m-(s-(j+4)/5)-(k+j))%2=0
      · exact ⟨(j+4)/5,by omega,by omega,even⟩
      · exact ⟨(j+4)/5+1,by omega,by omega,by omega⟩
    obtain ⟨y,hy,h⟩ := lap law (A:=A+x) (q:=q) (P:=fun v y => y=v) (by omega : 1 ≤ k+j) hp pair
      (by omega) rfl (by
        intro v y hv hy
        refine ⟨v,Nat.le_of_eq hy,?_,rfl⟩
        rw [Nat.add_assoc k,Nat.add_assoc A,stripe (j+v) (x+v) (by omega) (by omega) (by omega),
          alternate_congr (e:=0) (by omega)]
        rfl)
    rwa [hy,show U+p+q=U+p+1*q by omega] at h
  have hi := carried (4*p) (Nat.le_refl _)
  have lo := carried (4*p-2) (by omega)
  refine settled_tile law root (j:=k+(4*p-2)) (a:=A+p) (p:=p) (q:=2) (by omega) hp (by decide)
    ⟨period_mono lo.1 (by omega),period_mono lo.2 (by omega)⟩ ?_ ?_
  · rw [show k+(4*p-2)+2=k+4*p by omega]
    exact ⟨period_mono hi.1 (by omega),period_mono hi.2 (by omega)⟩
  · intro i l h
    obtain ⟨j,rfl⟩ : ∃ j, i=k+j := ⟨i-k,by omega⟩
    rw [Nat.add_assoc,stripe j p (by omega) (by omega) (by omega),
      stripe (j+2) p (by omega) (by omega) (by omega)]
    exact alternate_congr (by omega)

/-- Two equal western prefixes, one period apart, suffice. -/
theorem black_run_of_return (law : Recurrence b) (root : b 0 0=true) {k T p e a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (hpe : p ≤ 2^e) (eq : ∀ j, j ≤ k → b j (T+p)=b j T)
    (age : 5*(T+(2*e+9)*p)+m ≤ 5*a+k) (width : k+10*p+10 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=true) : 5*L+3*k ≤ 3*m+23 :=
  black_run_of_pair law root hk hp hpe (pair_of_return law eq) age width run

/-- A black run longer than that forces the two prefixes to differ. -/
theorem black_forced_disagreement (law : Recurrence b) (root : b 0 0=true) {k T p e a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (hpe : p ≤ 2^e)
    (age : 5*(T+(2*e+9)*p)+m ≤ 5*a+k) (width : k+10*p+10 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=true) (long : 3*m+23 < 5*L+3*k) :
    ∃ j, j ≤ k ∧ b j (T+p) ≠ b j T := by
  apply Classical.byContradiction
  intro no
  have := black_run_of_return law root hk hp hpe
    (fun j hj => Classical.byContradiction fun bad => no ⟨j,hj,bad⟩) age width run
  omega

/-- Black runs between half and twice the age inside the moving edge. -/
theorem black_run_log (law : Recurrence b) (root : b 0 0=true) {a m L : Nat}
    (lo : a ≤ 2*m) (hi : m ≤ 2*a) (old : m+1048576 ≤ 5*a)
    (run : ∀ t, t < L → b (m+t) (a+t)=true) :
    5*L+84*(a.log2-a.log2.log2)+262699 ≤ 3*m := by
  obtain ⟨n,hn,hl,hM,room,most⟩ := log_rung (a:=a) (c:=4) (by omega) (by decide)
  have h (age : 5*(onset (2^(4+n))+(2*(4+n)+9)*2^(4+n))+m ≤ 5*a+depth n)
      (width : depth n+10*2^(4+n)+10 ≤ m) := black_run_of_pair law root
    (by unfold depth; omega) (Nat.two_pow_pos _) (Nat.le_refl _) (boundary_pair law root n)
    age width run
  suffices fits : 5*(onset (2^(4+n))+(2*(4+n)+9)*2^(4+n))+m ≤ 5*a+depth n ∧
      depth n+10*2^(4+n)+10 ≤ m by
    have := h fits.1 fits.2
    unfold depth at this
    omega
  clear h run
  have small : a.log2=17 ∨ a.log2=18 ∨ 524288 ≤ a := by
    by_cases big : 19 ≤ a.log2
    · exact Or.inr (Or.inr ((Nat.le_log2 (by omega)).1 big))
    · omega
  rcases small with e | e | big
  · rw [e] at hn
    obtain rfl : n=4 := by rw [show Nat.log2 17=4 by decide +kernel] at hn; omega
    unfold onset depth; omega
  · rw [e] at hn
    obtain rfl : n=5 := by rw [show Nat.log2 18=4 by decide +kernel] at hn; omega
    unfold onset depth; omega
  · have pn : 2^8 ≤ 2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
    generalize 2^(4+n)=p at *
    have scale : a.log2*256 ≤ a.log2*p := Nat.mul_le_mul_left _ pn
    have cost : (2*(4+n)+9)*p ≤ (2*a.log2)*p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.mul_assoc] at cost
    rw [Nat.add_mul,Nat.one_mul] at room
    unfold onset depth
    omega

/-- Every column of every configuration with a leftmost black cell. -/
theorem every_column_black {x : Int → Bool} {lo i : Int} (left : ∀ j, j < lo → x j=false)
    (black : x lo=true) {a m L : Nat} (whereAt : (m:Int)=a+i-lo)
    (near : a ≤ 2*m) (far : m ≤ 2*a) (old : m+1048576 ≤ 5*a)
    (run : ∀ t, t < L → evol x (a+t) i=true) :
    5*L+84*(a.log2-a.log2.log2)+262699 ≤ 3*m := by
  have root : Ld x lo 0 0=true := by simpa [Ld,evol] using black
  apply black_run_log (Ld_recurrence left) root near far old
  intro t ht
  unfold Ld
  rw [show lo-↑(a+t:Nat)+↑(m+t:Nat)=i by omega]
  exact run t ht

/-- The single-seed centre. -/
theorem seed_black_log {a L : Nat} (ha : 262144 ≤ a)
    (run : ∀ i, i < L → Rule30Prize.center (a+i)=true) :
    5*L+84*(a.log2-a.log2.log2)+262699 ≤ 3*a := by
  refine every_column_black (x:=seed) (lo:=0) (i:=0) (fun j hj => ?_) rfl (by omega)
    (by omega) (by omega) (by omega) (fun t ht => ?_)
  · simp [seed,show j ≠ 0 by omega]
  · rw [evol_seed]; exact run t ht

end Ruliology.CellularAutomata.Rule30BlackClockReach
