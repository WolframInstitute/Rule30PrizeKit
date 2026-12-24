module
public import Ruliology.CellularAutomata.Rule30ClockReach
public import Ruliology.CellularAutomata.Rule30PeriodFourCoupled0011
public import Ruliology.CellularAutomata.Rule30PeriodThreeCoupled001

/-!
# Coupled period-three and period-four entry inside the settled western clock

Let c be white left of −W and black at −W. If left diagonals k−1 and k of c repeat with period p
from T, a row of c at a later date S cannot agree from column 0 to depth H with a row e that repeats
in space with period q and leaves no leftward diagonal white for more than w ticks, once
H + k ≥ W + S + 2w (`periodic_row_of_pair`, for any q, w and p). With the clocks of
`Rule30ClockReach.boundary`, q ≤ 12 and w ≤ 5 this reads
H + 28(⌊log₂ T⌋ − ⌊log₂⌊log₂ T⌋⌋) + 87546 < W + S + 2w for S ≥ T ≥ 262144 (`periodic_row_stop`).

The kit's coupled entry theorems force such a row on a miss. Counting from age T, and writing
B = 28(⌊log₂ T⌋ − ⌊log₂⌊log₂ T⌋⌋), the elapsed time N that suffices drops below W + T:

* `0011`: from the depth in `Rule30PeriodFourCoupled0011.coupled_enters_0011`, more than W + T, to
  W + T − B − 87536 (`coupled_enters_0011_log`, `centre_0011_coupled_log`,
  `skeleton_0011_coupled_log`).
* `001`: from W + T + 65 to W + T − B − 87480 (`coupled_enters_001_log`, `centre_001_coupled_log`,
  `centre_free_001_coupled_log`).
* `011`: from W + T + 461 to W + T − B − 87084 (`coupled_enters_011_log`, `centre_011_coupled_log`,
  `centre_free_011_coupled_log`), and a constant gate lasts r periods only if
  3r + B + 87541 ≤ W + T (`constant_gate_011_log`).

These are finite bounds. Excluding an eventual `001`, `011` or `0011` centre remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30CoupledClockEntry
set_option autoImplicit false

open Rule30Jen Rule30Realization Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30ClockReach

/-- Along every leftward diagonal the evolution of `e` waits at most w ticks for a black cell. -/
def Waits (e : Int → Bool) (w : Nat) : Prop :=
  ∀ (t : Nat) (p : Int), ∃ r, r ≤ w ∧ evol e (t+r) (p-r)=true

section
variable {c e : Int → Bool} {W S H : Nat}

/-- Suppose c is white left of −W, its left diagonals k−1 and k repeat with period p from T, and at
date S its cells at depths 0 to H are those of a q-periodic row e whose diagonals wait at most w
ticks. Then H + k < W + S + 2w: the match stops at most 2w cells beyond diagonal k. -/
theorem periodic_row_of_pair {k T p q w E : Nat}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true)
    (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) (pair : Pair (Ld c (-(W:Int))) k T p)
    (size : 2*p+q-1 ≤ 2^E) (age : T+((2*w+1)*E+1)*p+(w+1)*(2*p+q-1) ≤ S)
    (inside : k+(2*p+q-1) ≤ W+S) (period : ∀ p : Int, e (p+q)=e p) (wait : Waits e w)
    (row : ∀ d : Nat, d ≤ H → evol c S (-(d:Int))=e (-(d:Int))) : H+k < W+S+2*w := by
  apply Nat.lt_of_not_ge
  intro deep
  have law := Ld_recurrence white
  have root : Ld c (-(W:Int)) 0 0=true := by simpa [Ld,evol] using black
  have cone (j x : Nat) (h1 : 2*x ≤ j+2*w) (h2 : k+j ≤ W+S) :
      Ld c (-(W:Int)) (k+j) (S+x)=evol e x ((k+j:Nat)-(W:Int)-S-x) := by
    unfold Ld
    rw [show -(W:Int)-(S+x:Nat)+(k+j:Nat)=(k+j:Nat)-(W:Int)-S-x by omega,
      ←Rule30PeriodThreeCoupledEntry.evol_add]
    apply Rule30EvasivenessCertificate.evol_cone
    intro z l r
    have h := row (-z).toNat (by omega)
    rwa [show -((-z).toNat:Int)=z by omega] at h
  have carried (J : Nat) (hJ : J ≤ 2*p+q-1) : Pair (Ld c (-(W:Int))) (k+J) S p := by
    apply climb (g:=2*w+1) (c:=w+1) (E:=E) (by omega) pair (Nat.le_trans hJ size)
      (by have := Nat.mul_le_mul_left (w+1) hJ; omega)
    intro j n U hn fit old start
    obtain ⟨y,hy,h⟩ := lap law (q:=n) (P:=fun v y => y ≤ v*(w+1)) (by omega : 1 ≤ k+j) hp start old
      (Nat.zero_le _) (by
        intro v y hv hy
        obtain ⟨r,hr,hit⟩ := wait y ((k+j+v:Nat)-(W:Int)-S-y)
        have far : v*(2*w+1) ≤ j := Nat.le_trans
          (Nat.mul_le_mul_right _ (by omega : v ≤ j/(2*w+1))) (Nat.div_mul_le_self _ _)
        rw [Nat.mul_add,Nat.mul_left_comm] at far
        have next : (v+1)*(w+1)=v*w+v+(w+1) := by rw [Nat.succ_mul,Nat.mul_add,Nat.mul_one]
        rw [Nat.mul_add,Nat.mul_one] at hy
        refine ⟨y+r,Nat.le_add_right _ _,?_,by omega⟩
        rw [Nat.add_assoc k j v,cone _ _ (by omega) (by omega),←hit]
        congr 1; omega)
    have cost : n*(w+1)=(w+1)*n := Nat.mul_comm _ _
    exact ⟨period_mono h.1 (by omega),period_mono h.2 (by omega)⟩
  refine settled_tile law root (j:=k+(2*p-1)) (a:=S) (p:=p) (q:=q) (by omega) hp hq
    (carried _ (by omega)) ?_ ?_
  · rw [show k+(2*p-1)+q=k+(2*p+q-1) by omega]
    exact carried _ (Nat.le_refl _)
  · intro i l h
    obtain ⟨j,rfl⟩ : ∃ j, i=k+j := ⟨i-k,by omega⟩
    have a := cone j 0 (by omega) (by omega)
    have b := cone (j+q) 0 (by omega) (by omega)
    rw [Nat.add_zero] at a b
    rw [Nat.add_assoc,a,b]
    refine (period _).symm.trans ?_
    show e _=e _
    congr 1; omega

/-- For a leftmost black cell at −W and date S ≥ T ≥ 262144, a row that repeats with period at most
12 and waits at most 5 ticks on its diagonals cannot be matched further than this. -/
theorem periodic_row_stop {T q w : Nat}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true)
    (old : 262144 ≤ T) (since : T ≤ S) (hq : 0 < q) (hq' : q ≤ 12) (hw : w ≤ 5)
    (period : ∀ p : Int, e (p+q)=e p) (wait : Waits e w)
    (row : ∀ d : Nat, d ≤ H → evol c S (-(d:Int))=e (-(d:Int))) :
    H+28*(T.log2-T.log2.log2)+87546 < W+S+2*w := by
  obtain ⟨n,hn,hl,hM,room,most⟩ := log_rung (a:=T) (c:=5) (by omega) (by decide)
  have law := Ld_recurrence white
  have root : Ld c (-(W:Int)) 0 0=true := by simpa [Ld,evol] using black
  have reach : depth n+(2*2^(4+n)+q-1) ≤ T ∧
      onset (2^(4+n))+(11*(n+6)+1)*2^(4+n)+6*(2*2^(4+n)+q-1) ≤ T := by
    by_cases first : T.log2=18
    · rw [first] at hn
      obtain rfl : n=4 := by rw [show Nat.log2 18=4 by decide +kernel] at hn; omega
      unfold onset depth; omega
    · have big : 524288 ≤ T := by
        have : 18 ≤ T.log2 := (Nat.le_log2 (by omega)).2 old
        exact (Nat.le_log2 (by omega)).1 (by omega : 19 ≤ T.log2)
      have pn : 2^7 ≤ 2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
      generalize 2^(4+n)=p at *
      have scale : T.log2*128 ≤ T.log2*p := Nat.mul_le_mul_left _ pn
      have cost : (11*(n+6)+1)*p ≤ (11*T.log2)*p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.mul_assoc] at cost
      rw [Nat.add_mul,Nat.one_mul] at room
      unfold onset depth
      omega
  have h := periodic_row_of_pair (E:=n+6) white black (by unfold depth; omega) (Nat.two_pow_pos _) hq
    (boundary_pair law root n)
    (by
      have : 2^(n+6)=4*2^(4+n) := by rw [show n+6=2+(4+n) by omega,Nat.pow_add]
      have : 2^4 ≤ 2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    (by
      have a : ((2*w+1)*(n+6)+1)*2^(4+n) ≤ (11*(n+6)+1)*2^(4+n) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega)))
      have b : (w+1)*(2*2^(4+n)+q-1) ≤ 6*(2*2^(4+n)+q-1) := Nat.mul_le_mul_right _ (by omega)
      omega)
    (by omega) period wait row
  unfold depth at h
  omega
end

private theorem Waits.later {e : Int → Bool} {w : Nat} (h : Waits e w) (s : Nat) :
    Waits (evol e s) w := by
  intro t p
  obtain ⟨r,hr,hit⟩ := h (s+t) p
  exact ⟨r,hr,by rw [Rule30PeriodThreeCoupledEntry.evol_add,←Nat.add_assoc]; exact hit⟩

/-- The logarithmic budget is smaller than the date. -/
private theorem budget_small {T : Nat} (old : 262144 ≤ T) :
    28*(T.log2-T.log2.log2)+88000 ≤ T := by
  have hM : 18 ≤ T.log2 := (Nat.le_log2 (by omega)).2 old
  have below : 2^T.log2 ≤ T := Nat.log2_self_le (by omega)
  have grow := Nat.lt_two_pow_self (n:=T.log2-18)
  have split : 2^T.log2=2^(T.log2-18)*262144 := by
    conv => lhs; rw [show T.log2=T.log2-18+18 by omega,Nat.pow_add]
  omega

private theorem seed_white (p : Int) (hp : p < -((0:Nat):Int)) : seed p=false := by
  simp [seed,show p ≠ 0 by omega]

private theorem seed_black : seed (-((0:Nat):Int))=true := by simp [seed]

/-! ### The word `0011` -/

section
open Rule30Ether Rule30PeriodFourSkeleton Rule30PeriodFourCoupled0011

theorem reference_period (p : Int) : reference (p+(7:Nat))=reference p :=
  ether_congr (by omega) rfl

private theorem ether_wait : ∀ (j : Fin 7) (u : Fin 4),
    ∃ r : Fin 6, ether (j.val+7-r.val) (u.val+r.val)=true := by decide +kernel

theorem reference_waits : Waits reference 5 := by
  intro t p
  obtain ⟨r,hr⟩ := ether_wait ⟨((p+4)%7).toNat,by omega⟩ ⟨t%4,by omega⟩
  refine ⟨r.val,by omega,?_⟩
  rw [evol_reference,←hr]
  have := r.isLt
  exact ether_congr (by dsimp only; omega) (by dsimp only; omega)

/-- If the centre follows `0011` on [T,T+N] with T ≥ 262144 and N is a multiple of four at least the
western depth minus the logarithmic budget, then column 1 or column 2 is black at T+N. -/
theorem coupled_enters_0011_log {c : Int → Bool} {W T N : Nat}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true) (old : 262144 ≤ T)
    (phase : N%4=0) (late : W+T ≤ N+28*(T.log2-T.log2.log2)+87536)
    (clk : ∀ j, j ≤ N → evol c (T+j) 0=decide (2 ≤ j%4)) : gate c (T+N)=true := by
  cases h : gate c (T+N) with
  | true => rfl
  | false =>
    have row := miss_forces_ether (c:=evol c T) (N:=N)
      (fun j hj => by rw [Rule30PeriodThreeCoupledEntry.evol_add]; exact clk j hj) phase
      (by unfold gate at h ⊢; rwa [Rule30PeriodThreeCoupledEntry.evol_add,
            Rule30PeriodThreeCoupledEntry.evol_add])
    have := periodic_row_stop white black old (Nat.le_refl T) (q:=7) (w:=5) (by decide) (by decide)
      (by decide) reference_period reference_waits row
    omega

theorem centre_0011_coupled_log {T N : Nat} (old : 262144 ≤ T) (phase : N%4=0)
    (late : T ≤ N+28*(T.log2-T.log2.log2)+87536)
    (clk : ∀ j, j ≤ N → cell (T+j) 0=decide (2 ≤ j%4)) :
    (cell (T+N) 1 || cell (T+N) 2)=true := by
  have h := coupled_enters_0011_log (c:=seed) (W:=0) seed_white seed_black old phase (by omega)
    (fun j hj => by rw [evol_seed]; exact clk j hj)
  unfold gate at h
  rwa [evol_seed,evol_seed] at h

/-- `Rule30PeriodFourSkeleton.skeleton_0011` from an explicit age below 2T. -/
theorem skeleton_0011_coupled_log {T : Nat} (old : 262144 ≤ T)
    (h : ∀ t, T ≤ t → cell t 0=K0011.wAt ((t-T)%4)) :
    ∀ t, 2*T ≤ t+28*(T.log2-T.log2.log2)+87533 →
      ((t-T)%4=1 → cell t 1=true) ∧ ((t-T)%4=2 → cell t 1=true) ∧
      ((t-T)%4=3 → cell t 1=false) := by
  intro t ht
  have small := budget_small old
  obtain ⟨n,hn,le,near⟩ : ∃ n, n%4=0 ∧ T+n ≤ t ∧ t < T+n+4 :=
    ⟨t-T-(t-T)%4,by omega,by omega,by omega⟩
  have clk (j : Nat) : evol seed (T+j) 0=decide (2 ≤ j%4) := by
    rw [evol_seed,h (T+j) (by omega),Nat.add_sub_cancel_left,wAt_0011 _ (Nat.mod_lt _ (by decide))]
  have hit := coupled_enters_0011_log (c:=seed) (W:=0) seed_white seed_black old hn (by omega)
    (fun j _ => clk j)
  obtain ⟨one,two,off⟩ := response_0011 (c:=seed) (t:=T+n)
    ((clk n).trans (decide_eq_false (by omega)))
    ((clk (n+1)).trans (decide_eq_false (by omega)))
    ((clk (n+2)).trans (decide_eq_true (by omega))) hit
  rw [evol_seed] at one two off
  refine ⟨fun p => ?_,fun p => ?_,fun p => ?_⟩
  · rwa [show t=T+n+1 by omega]
  · rwa [show t=T+n+2 by omega]
  · rwa [show t=T+n+3 by omega]
end

/-! ### The words `001` and `011` -/

section
open Rule30Ether Rule30EtherThree Rule30PeriodThreeEntry Rule30PeriodThreeEntryTables
open Rule30PeriodThreeCoupledEntry Rule30PeriodThreeCoupled001

private theorem ether3_wait : ∀ (j : Fin 12) (u : Fin 3),
    ∃ r : Fin 4, ether3 (j.val+12-r.val) (u.val+r.val)=true := by decide +kernel

theorem etherConf_period (j s : Nat) (p : Int) :
    evol (etherConf j) s (p+(12:Nat))=evol (etherConf j) s p := by
  rw [evol_etherConf,evol_etherConf]
  exact ether3_congr (by omega) rfl

theorem etherConf_waits (j : Nat) : Waits (etherConf j) 3 := by
  intro t p
  obtain ⟨r,hr⟩ := ether3_wait ⟨((p+(j:Int))%12).toNat,by omega⟩ ⟨t%3,by omega⟩
  refine ⟨r.val,by omega,?_⟩
  rw [evol_etherConf,←hr]
  have := r.isLt
  exact ether3_congr (by dsimp only; omega) (by dsimp only; omega)

/-- A gate beside `011` cannot stay constant for r periods from age T ≥ 262144 unless 3r falls short
of the depth of the western edge by the logarithmic budget. -/
theorem constant_gate_011_log {c : Int → Bool} {W T r : Nat} {g : Bool}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true) (old : 262144 ≤ T)
    (clk : ∀ j, j ≤ 3*r → evol c (T+j) 0=wordAt3 w011 j)
    (same : ∀ k, k < r → evol c (T+3*k) 1=g) :
    3*r+28*(T.log2-T.log2.log2)+87541 ≤ W+T := by
  have row := constant_gate_forces_west_ether (c:=evol c T) (b:=g) (r:=r)
    (fun j hj => by rw [evol_add]; exact clk j hj) (fun k hk => by rw [evol_add]; exact same k hk)
  have := periodic_row_stop white black old (Nat.le_refl T) (q:=12) (w:=3) (by decide) (by decide)
    (by decide) (etherConf_period _ 0) (etherConf_waits _) row
  omega

theorem coupled_enters_001_log {c : Int → Bool} {W T N : Nat}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true) (old : 262144 ≤ T)
    (phase : N%3=1) (late : W+T ≤ N+28*(T.log2-T.log2.log2)+87480)
    (clk : ∀ j, j < N → evol c (T+j) 0=wordAt3 w001 j) :
    InTrap trap001 (rightFilm (evol c T)) N := by
  have small := budget_small old
  apply Classical.byContradiction
  intro no
  obtain ⟨b,row⟩ := coupled_outside_001_forces_west_ether (c:=evol c T)
    (fun j hj => by rw [evol_add]; exact clk j hj) phase (by omega) no
  have := periodic_row_stop (S:=T+25) white black old (Nat.le_add_right T 25) (q:=12) (w:=3)
    (by decide) (by decide) (by decide) (etherConf_period _ 25) ((etherConf_waits _).later 25)
    (fun d hd => by rw [←evol_add]; exact row d hd)
  omega

theorem coupled_enters_011_log {c : Int → Bool} {W T N : Nat}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true) (old : 262144 ≤ T)
    (phase : N%3=0) (late : W+T ≤ N+28*(T.log2-T.log2.log2)+87084)
    (clk : ∀ j, j < N → evol c (T+j) 0=wordAt3 w011 j) :
    InTrap trap011 (rightFilm (evol c T)) N := by
  have small := budget_small old
  apply Classical.byContradiction
  intro no
  have row := coupled_outside_011_forces_west_ether11 (c:=evol c T)
    (fun j hj => by rw [evol_add]; exact clk j hj) phase (by omega) no
  have := periodic_row_stop (S:=T+153) white black old (Nat.le_add_right T 153) (q:=12) (w:=3)
    (by decide) (by decide) (by decide) (etherConf_period _ 0) (etherConf_waits _)
    (fun d hd => by rw [←evol_add]; exact row d hd)
  omega

private theorem seed_trap {trap : List Nat} {T N : Nat} (h : InTrap trap (rightFilm (evol seed T)) N) :
    InTrap trap trueRight (T+N) := by
  refine trap_congr (fun p => ?_) h
  show cell (T+N) ((p+1:Nat):Int)=evol (evol seed T) N ((p+1:Nat):Int)
  rw [evol_add,evol_seed]

theorem centre_001_coupled_log {T N : Nat} (old : 262144 ≤ T) (phase : N%3=1)
    (late : T ≤ N+28*(T.log2-T.log2.log2)+87480)
    (clk : ∀ j, j < N → cell (T+j) 0=wordAt3 w001 j) : InTrap trap001 trueRight (T+N) :=
  seed_trap (coupled_enters_001_log (W:=0) seed_white seed_black old phase (by omega)
    (fun j hj => by rw [evol_seed]; exact clk j hj))

theorem centre_011_coupled_log {T N : Nat} (old : 262144 ≤ T) (phase : N%3=0)
    (late : T ≤ N+28*(T.log2-T.log2.log2)+87084)
    (clk : ∀ j, j < N → cell (T+j) 0=wordAt3 w011 j) : InTrap trap011 trueRight (T+N) :=
  seed_trap (coupled_enters_011_log (W:=0) seed_white seed_black old phase (by omega)
    (fun j hj => by rw [evol_seed]; exact clk j hj))

/-- Beside an eventual `001`, the gate avoids `words001` from an explicit age below 2T. -/
theorem centre_free_001_coupled_log {T t : Nat} (old : 262144 ≤ T)
    (h : ∀ t, T ≤ t → cell t 0=wordAt3 w001 (t-T))
    (late : 2*T ≤ t+28*(T.log2-T.log2.log2)+87480) (phase : (t-T)%3=1)
    {v : List Bool} (hv : v ∈ words001) :
    ¬ ∀ i, i < v.length → cell (t+3*i) 1=v.getD i false := by
  have small := budget_small old
  refine centre_free_001_of_trap h (by omega) phase ?_ hv
  have z := centre_001_coupled_log (N:=t-T) old phase (by omega)
    (fun j _ => by rw [h _ (by omega),Nat.add_sub_cancel_left])
  rw [Nat.add_sub_of_le (by omega)] at z
  exact z

/-- Beside an eventual `011`, the gate avoids `words011` from an explicit age below 2T. -/
theorem centre_free_011_coupled_log {T t : Nat} (old : 262144 ≤ T)
    (h : ∀ t, T ≤ t → cell t 0=wordAt3 w011 (t-T))
    (late : 2*T ≤ t+28*(T.log2-T.log2.log2)+87084) (phase : (t-T)%3=0)
    {v : List Bool} (hv : v ∈ words011) :
    ¬ ∀ i, i < v.length → cell (t+3*i) 1=v.getD i false := by
  have small := budget_small old
  refine centre_free_011_of_trap h (by omega) phase ?_ hv
  have z := centre_011_coupled_log (N:=t-T) old phase (by omega)
    (fun j _ => by rw [h _ (by omega),Nat.add_sub_cancel_left])
  rw [Nat.add_sub_of_le (by omega)] at z
  exact z
end

end Ruliology.CellularAutomata.Rule30CoupledClockEntry
