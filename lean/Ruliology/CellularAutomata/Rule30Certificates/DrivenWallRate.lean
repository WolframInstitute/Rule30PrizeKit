module

public import Ruliology.CellularAutomata.Rule30DrivenWindow

/-! A single-exponential age for masked periodic windows on a driven west.
The split between nearby settled walls and a bounded clock on a wall-free
prefix is inspired by Dusty Galindo's R30-20261206-b5fe6a. In the dense case
we retain the original many-wall restoration. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenWindow.WindowLog
open Ruliology.CellularAutomata Rule30EffectiveCyclicStrips
open Ruliology.CellularAutomata.Rule30DrivenWest.DrivenFront
variable {x y : History}

/-- An infinite agreement on adjacent moving columns can be inverted all the
way west, contradicting the black edge and the carpet's spatial period. -/
private theorem no_adjacent_agreement (hx : Rule30DrivenWest.West x) (hy : Law y)
    {q A j : Nat} (hq : 0 < q) (sp : ∀ t i, y t (i+q) = y t i) (room : j ≤ A)
    (match0 : ∀ t ≥ A, x t j = y t j)
    (match1 : ∀ t ≥ A, x t ((j:Int)+1) = y t ((j:Int)+1)) : False := by
  have west (s : Nat) (t : Nat) (ht : A ≤ t) :
      x t ((j:Int)-s) = y t ((j:Int)-s) ∧ x t ((j:Int)-s+1) = y t ((j:Int)-s+1) := by
    induction s generalizing t with
    | zero => simpa using And.intro (match0 t ht) (match1 t ht)
    | succ s ih =>
      have later := (ih (t+1) (by omega)).2
      rw [hx.step _ _ (by omega), hy] at later
      have old := ih t ht
      rw [show (j:Int)-s+1-1=j-s by omega, old.1,old.2] at later
      have bit := Bool.xor_left_inj.mp later
      simpa only [show (j:Int)-(s+1:Nat) = j-s+1-2 by omega,
        show (j:Int)-s+1-2+1 = j-s by omega] using And.intro bit old.1
  have edge := (west j A (Nat.le_refl _)).1
  have dark := (west (j+q) A (Nat.le_refl _)).1
  rw [show (j:Int)-j=0 by omega,hx.edge] at edge
  rw [show (j:Int)-(j+q:Nat) = -(q:Int) by omega,hx.dark _ _ (by omega)] at dark
  have e := sp A (-(q:Int))
  rw [show -(q:Int)+q=0 by omega,←edge,←dark] at e
  contradiction

/-- The rank, not the worst possible position of that rank, determines the
clock required to settle a wall. -/
theorem settled_at_wall (hx : Rule30DrivenWest.West x) {n N : Nat} (hn : n ≤ N)
    {t : Nat} (old : 1+(Rule30DrivenWest.wall hx n+2)*2^(N+1) ≤ t) :
    x t (Rule30DrivenWest.wall hx n) = false ∧ x t ((Rule30DrivenWest.wall hx n+2:Nat):Int) = true := by
  let w := Rule30DrivenWest.wall hx n
  let Q := 2^(N+1)
  have rank := Rule30DrivenWest.exact_rank hx n
  have ncount : Rule30DrivenWest.count x w = n+1 := rank.2
  obtain ⟨b,hb⟩ := Rule30DrivenWest.black_after_white hx rank.1
  have per (j : Nat) (hj : j ≤ w+2) : Rule30LeftReset.EvPer (Rule30DrivenWest.diag x j) Q := by
    by_cases left : j ≤ w
    · have cnt := Rule30DrivenWest.count_mono (x := x) left
      apply Rule30LeftUnbounded.EvPer.of_dvd (Rule30DrivenWest.D_evper_pow_whiteCount hx j)
      apply Nat.pow_dvd_pow
      omega
    · by_cases next : j = w+1
      · subst j
        apply Rule30LeftUnbounded.EvPer.of_dvd (Rule30DrivenWest.D_evper_pow_whiteCount_pair hx w).2
        apply Nat.pow_dvd_pow
        omega
      · obtain rfl : j = w+2 := by omega
        exact ⟨b,fun u hu => (hb (u+Q) (Nat.le_trans hu (Nat.le_add_right u Q))).trans (hb u hu).symm⟩
  have now (j : Nat) (hj : j ≤ w+2) (c : Bool)
      (late : ∃ s, ∀ u ≥ s, Rule30DrivenWest.diag x j u = c) : Rule30DrivenWest.diag x j t = c := by
    obtain ⟨s,hs⟩ := late
    have bound := Nat.mul_le_mul_right Q hj
    change 1+(w+2)*Q ≤ t at old
    have since : 1+j*Q ≤ t := by omega
    have shifted := Rule30LeftReset.periodic_iter (common_period hx (show 0<Q from Nat.two_pow_pos _) per j hj) s t since
    have := Nat.le_mul_of_pos_right s (show 0<Q from Nat.two_pow_pos _)
    rw [← shifted]
    exact hs _ (by omega)
  exact ⟨now w (by omega) false rank.1, now (w+2) (by omega) true ⟨b,hb⟩⟩

private theorem tail_from_period {f g : Nat → Bool} {A L : Nat} (hL : 0<L)
    (fp : ∀ t ≥ A, f (t+L)=f t) (gp : ∀ t ≥ A, g (t+L)=g t)
    (first : ∀ k < L, f (A+k)=g (A+k)) : ∀ t ≥ A, f t = g t := by
  suffices ∀ k, f (A+k)=g (A+k) from fun t ht => by simpa [Nat.add_sub_cancel' ht] using this (t-A)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k<L
    · exact first k small
    · have e := ih (k-L) (by omega)
      have e1 := fp (A+(k-L)) (by omega)
      have e2 := gp (A+(k-L)) (by omega)
      rw [show A+(k-L)+L = A+k by omega] at e1 e2
      exact e1.trans (e.trans e2.symm)

/-- For at most n+1 white walls through J the two adjacent columns at its far
end both have clock B = 2^(n+1). A match for PB ticks consequently persists. -/
theorem sparse (hx : Rule30DrivenWest.West x) (hy : Law y)
    {A q P N j : Nat} (hq : 0 < q) (hP : 0 < P) (sp : ∀ t i, y t (i+q)=y t i)
    (tm : ∀ t i, y (t+P) i=y t i)
    (few : Rule30DrivenWest.count x (j+1) ≤ N+1)
    (old : 1+(j+1)*2^(N+1) ≤ A) {l : Int}
    (wide : l + 2*(P*2^(N+1):Nat) ≤ j)
    (obs : Match l (j+1:Nat) (x A) (y A)) : False := by
  let B := 2^(N+1)
  let L := P*B
  have bpos : 0<B := Nat.two_pow_pos _
  have lp : 0 < L := Nat.mul_pos hP bpos
  have per (i : Nat) (hi : i ≤ j+1) : Rule30LeftReset.EvPer (Rule30DrivenWest.diag x i) B := by
    have cnt := Rule30DrivenWest.count_mono (x := x) hi
    apply Rule30LeftUnbounded.EvPer.of_dvd (Rule30DrivenWest.D_evper_pow_whiteCount hx i)
    apply Nat.pow_dvd_pow
    omega
  have enough : j+1 ≤ A := by have := Nat.le_mul_of_pos_right (j+1) bpos; change 1+(j+1)*B ≤ A at old; omega
  have same (i : Nat) (lo : j ≤ i) (hi : i ≤ j+1) : ∀ t ≥ A, x t i = y t i := by
    have pbound := Nat.mul_le_mul_right B hi
    have fp := common_period hx bpos per i hi
    apply tail_from_period (L:=L) lp
    · intro t ht
      exact Rule30LeftReset.periodic_iter fp P t (by change 1+(j+1)*B ≤ A at old; omega)
    · intro t ht
      rw [show L = B*P by dsimp [L]; rw [Nat.mul_comm]]
      exact Rule30LeftReset.periodic_iter (s:=0) (f:=fun t => y t i) (fun t _ => tm t i) B t (by omega)
    · intro k hk
      have cone := Rule30DrivenWest.copy_forward x y hx hy A k l (j+1:Nat) (by omega) obs
      exact cone i (by change l+2*(L:Nat) ≤ j at wide; omega) (by omega)
  exact no_adjacent_agreement hx hy hq sp (by omega) (same j (by omega) (by omega))
    (by simpa using same (j+1) (by omega) (by omega))

/-- Bounded depth sufficient for either many ranked walls or two diagonals
with a common short clock. Here P bounds the moving-frame carpet period. -/
def depthBudget (P k : Nat) := 2*k + 2*(P*2^(P+k+1)) + 3

private theorem strip (hx : Rule30DrivenWest.West x) (hy : Law y)
    {q P U k A : Nat} (hq : 0<q) (hP : 0<P) (leP : P ≤ U)
    (sp : ∀ t i, y t (i+q)=y t i) (tm : ∀ t i, y (t+P) i=y t i)
    (old : k+1+(depthBudget U k+5)*2^(U+k+1) ≤ A)
    (obs : Match (leftEnd q k) (depthBudget U k+4:Nat) (x A) (y A)) : False := by
  let N := U+k
  let B := 2^(N+1)
  let j := depthBudget U k
  change k+1+(j+5)*B ≤ A at old
  change Match (leftEnd q k) (j+4:Nat) (x A) (y A) at obs
  have bpos : 0<B := Nat.two_pow_pos _
  have jfit := Nat.le_mul_of_pos_right (j+5) bpos
  by_cases dense : Rule30DrivenWest.wall hx N ≤ j+1
  · let f := fun i => Rule30DrivenWest.wall hx (P+i)
    have loc (i : Nat) (hi : i<k) : f i ≤ j+1 := by
      have small : P+i ≤ N := by dsimp [N]; omega
      have ord : Rule30DrivenWest.wall hx (P+i) ≤ Rule30DrivenWest.wall hx N := by
        apply Nat.le_of_not_gt
        intro bad
        have c := Rule30DrivenWest.count_mono (x:=x) (Nat.le_of_lt bad)
        rw [(Rule30DrivenWest.exact_rank hx _).2, (Rule30DrivenWest.exact_rank hx _).2] at c
        have eq : P+i=N := by omega
        rw [eq] at bad
        omega
      exact Nat.le_trans ord dense
    apply Rule30DrivenWest.excludes hx y hy q P hq hP sp tm f k A (by omega)
      (fun i hi => by have := loc i hi; omega) ?_ ?_ ?_ ?_
    · intro i hi
      have := Rule30DrivenWest.wall_lower hx (P+i)
      dsimp [leftEnd,f]; omega
    · intro i hi
      have e := Rule30DrivenWest.separated hx (P+i)
      dsimp [f]; rw [←Nat.add_assoc]; omega
    · intro i hi t ht
      have loc' := loc i hi
      have mbound := Nat.mul_le_mul_right B (show f i+2 ≤ j+5 by omega)
      apply settled_at_wall hx (N:=N) (show P+i ≤ N by dsimp [N]; omega)
      change 1+(f i+2)*B ≤ t
      omega
    · intro i lo hi
      apply obs i lo
      cases k with
      | zero => simp [rightEnd] at hi; omega
      | succ k =>
        have := loc k (by omega)
        dsimp [rightEnd] at hi; omega
  · have few := Rule30DrivenWest.count_mono (x:=x) (show j+1 ≤ Rule30DrivenWest.wall hx N by omega)
    have rank := (Rule30DrivenWest.exact_rank hx N).2
    have mulP := Nat.mul_le_mul_right B leP
    have wide : leftEnd q k+2*(P*B:Nat) ≤ j := by
      change _ ≤ ((2*k+2*(U*B)+3:Nat):Int)
      unfold leftEnd; omega
    have sub := Nat.mul_le_mul_right B (show j+1 ≤ j+5 by omega)
    apply sparse hx hy hq hP sp tm (N:=N) (j:=j) (by omega)
      (by change 1+(j+1)*B ≤ A; omega) wide
    intro i lo hi
    exact obs i lo (by omega)

def deadline (p M : Nat) : Nat :=
  let Q := 2^(2*p)
  let U := p*Q
  let k := (M+Q+3)/2
  let j := depthBudget U k
  max (k+1+(j+5)*2^(U+k+1)) (j+Q+3)

theorem window_at {h : History} (west : Carpet.West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i=0)) {p a b M : Nat}
    (hp : 0<p) (old : deadline p M ≤ a)
    (east : Carpet.Window h 1 a b p) (centre : Carpet.Window h 0 a b p) :
    b+M<2*a := by
  let Q := 2^(2*p)
  let U := p*Q
  let k := (M+Q+3)/2
  let j := depthBudget U k
  change max (k+1+(j+5)*2^(U+k+1)) (j+Q+3) ≤ a at old
  apply Classical.byContradiction
  intro near
  obtain ⟨q,hq,size,y,hy,sp,tm,agree⟩ := Carpet.periodic_carpet west hp east centre
  change q≤Q at size
  have mulP : p*q ≤ U := Nat.mul_le_mul_left p size
  apply strip (movingWest west seed) hy (k:=k) (A:=a) hq (Nat.mul_pos hp hq) mulP sp tm (Nat.le_trans (Nat.le_max_left _ _) old)
  intro i lo hi
  apply agree i
  · unfold leftEnd at lo
    have : M+Q+2 ≤ 2*k := by dsimp [k]; omega
    omega
  · change i ≤ (a:Int)+1-(Q:Nat)
    change i ≤ (j+4:Nat) at hi
    omega

/-- The improved age is uniform in the actual, possibly nonlinear east. -/
theorem masked_window_at {h : History} (west : Carpet.West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i=0)) {p a b M : Nat}
    (hp : 0<p) (old : deadline p M ≤ a)
    (centre : Carpet.Window h 0 a b p)
    (aux : ∀ t, a≤t → t+p<b → (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) :
    b+M<2*a := by
  let g : History := fun t i => if i ≤ 0 then h t i else h t 0 || h t 1
  have gw : Carpet.West g := by
    intro t i hi
    by_cases hz : i=0
    · subst i
      simp [g,west t 0 (by decide), Rule30Jen.rule]
    · have left : i-1 ≤ 0 := by omega
      have right : i+1 ≤ 0 := by omega
      simpa [g,hi,left,right] using west t i hi
  exact window_at gw (by intro i hi; simpa [g,hi] using seed i hi) hp old
    (by simpa [Carpet.Window,g] using aux) (by simpa [Carpet.Window,g] using centre)

/-- Two extra ticks of margin cost at most a factor four in starting age. -/
theorem deadline_step (p M : Nat) : deadline p (M+2) ≤ 4*deadline p M := by
  let Q := 2^(2*p)
  let U := p*Q
  let k := (M+Q+3)/2
  let B := 2^(U+k+1)
  let j := depthBudget U k
  have kk : (M+2+Q+3)/2 = k+1 := by dsimp [k]; omega
  have dbl : 2^(U+(k+1)+1) = B*2 := by rw [show U+(k+1)+1 = (U+k+1)+1 by omega, Nat.pow_succ]
  have jj : depthBudget U (k+1) ≤ 2*j := by
    dsimp only [j,depthBudget]
    rw [dbl, ←Nat.mul_assoc U B 2]
    change 2*(k+1)+2*(U*B*2)+3 ≤ 2*(2*k+2*(U*B)+3)
    omega
  have stepBound := Nat.mul_le_mul (show depthBudget U (k+1)+5 ≤ 2*(j+5) by omega)
    (Nat.le_refl (B*2))
  have eqprod : 2*(j+5)*(B*2) = 4*((j+5)*B) := by
    rw [show 4 = 2*2 by rfl]
    ac_rfl
  rw [eqprod] at stepBound
  change max ((M+2+Q+3)/2+1+_) _ ≤ 4*max (k+1+(j+5)*B) (j+Q+3)
  rw [kk]
  change max (k+1+1+(depthBudget U (k+1)+5)*2^(U+(k+1)+1)) (depthBudget U (k+1)+Q+3) ≤ _
  rw [dbl]
  have lo := Nat.le_max_left (k+1+(j+5)*B) (j+Q+3)
  have hi := Nat.le_max_right (k+1+(j+5)*B) (j+Q+3)
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_trans _ (Nat.mul_le_mul_left 4 lo)
    rw [Nat.mul_add 4 (k+1)]
    exact Nat.add_le_add ((fun z : Nat => (show z+1+1 ≤ 4*(z+1) by omega)) k) stepBound
  · apply Nat.le_trans _ (Nat.mul_le_mul_left 4 hi)
    apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right jj Q) 3)
    exact (fun a b : Nat => (show 2*a+b+3 ≤ 4*(a+b+3) by omega)) j Q

theorem deadline_geometric (p s : Nat) : deadline p (2*s) ≤ deadline p 0 * 4^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Nat.pow_succ, ← Nat.mul_assoc]
    have one := deadline_step p (2*s)
    have mult := Nat.mul_le_mul_right 4 ih
    omega

/-- Uniform logarithmic deficit. For each positive p the term subtracted
from log₂ a is constant across all eastern histories. -/
theorem masked_margin_log {h : History} (west : Carpet.West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i=0)) {p a b : Nat} (hp : 0<p)
    (large : 2^((deadline p 0).log2+1) ≤ a)
    (centre : Carpet.Window h 0 a b p)
    (aux : ∀ t, a≤t → t+p<b → (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) :
    b + Nat.log2 a < 2*a + (deadline p 0).log2+2 := by
  let C := (deadline p 0).log2+1
  let s := (a.log2-C)/2
  have apos : 0<a := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large
  have csmall : C≤a.log2 := (Nat.le_log2 (Nat.ne_of_gt apos)).2 large
  have fit : C+2*s ≤ a.log2 := by dsimp only [s]; omega
  have pbound : deadline p 0 ≤ 2^C := Nat.le_of_lt (Nat.lt_log2_self)
  have prod := Nat.mul_le_mul_right (4^s) pbound
  have power : 2^C*4^s = 2^(C+2*s) := by
    rw [Nat.pow_add 2 C (2*s), Nat.pow_mul 2 2 s]
  rw [power] at prod
  have scale := deadline_geometric p s
  have expBound := Nat.pow_le_pow_right (by decide : 0<2) fit
  have upto : 2^a.log2 ≤ a := (Nat.le_log2 (Nat.ne_of_gt apos)).1 (Nat.le_refl _)
  have m := masked_window_at west seed (M:=2*s) hp (by omega) centre aux
  dsimp only [s,C] at m csmall
  omega

end Ruliology.CellularAutomata.Rule30DrivenWindow.WindowLog
