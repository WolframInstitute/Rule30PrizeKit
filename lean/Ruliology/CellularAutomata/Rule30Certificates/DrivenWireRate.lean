module

public import Ruliology.CellularAutomata.Rule30ReusableWire
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenWallRate

/-! Driven-west use of Dusty Galindo's reusable-step theorem (`Rule30ReusableWire`, R30-20261206-b5fe6a).
The strengthened rate formalizes the wall/clock dichotomy with explicit
uniform ages. The six-spacing argument follows the kit's Rule30WhiteSpacing. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenWindow.WireLog
open Ruliology.CellularAutomata Rule30EffectiveCyclicStrips
open Ruliology.CellularAutomata.Rule30DrivenWest (diag wall)
variable {x y : History}

private theorem six_spacing_seed (hw : Rule30DrivenWest.West x) {j : Nat}
    (white : Rule30LeftReset.EvWhite (diag x j)) (next : Rule30LeftReset.EvWhite (diag x (j+5))) :
    j=2 := by
  have hj := Rule30DrivenWest.white_index_ge_two hw white
  obtain ⟨B,hB⟩ := Rule30DrivenWest.black_after_white hw white
  obtain ⟨U,hU⟩ := next
  let s := max (j+8) (max B U)
  have eq (t : Nat) (ht : s ≤ t) : diag x (j+1) t = diag x (j+3) t := by
    have old : max (j+8) (max B U) ≤ t := ht
    have e3 := Rule30DrivenWest.D_step hw (j+1) t (by omega)
    have e4 := Rule30DrivenWest.D_step hw (j+2) t (by omega)
    have e0 := Rule30DrivenWest.equal_before_white hw (j:=j+3) hU t (by omega) (by omega)
    have e1 := Rule30DrivenWest.equal_before_white hw (j:=j+3) hU (t+1) (by omega) (by omega)
    rw [hB t (by omega)] at e3 e4
    rw [←e0,←e1] at e4
    cases a : diag x (j+1) t <;> cases b : diag x (j+3) t <;> simp_all
  have flip (t : Nat) (ht : s ≤ t) : diag x (j+1) (t+1) = !(diag x (j+1) t) := by
    have old : max (j+8) (max B U) ≤ t := ht
    have e := Rule30DrivenWest.D_step hw (j+1) t (by omega)
    rw [hB t (by omega),←eq (t+1) (by omega)] at e
    cases bit : diag x (j+1) t <;> simp_all
  by_cases small : j=2
  · exact small
  obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
  obtain ⟨T,hT⟩ := white
  have earlier : Rule30WhiteSpacing.EvBlack (diag x (k+2)) := by
    refine ⟨max T s, fun t ht => ?_⟩
    have valid : max (k+3+8) (max B U) ≤ t := Nat.le_trans (Nat.le_max_right T s) ht
    have e := Rule30DrivenWest.D_step hw (k+2) t (by omega)
    rw [hT t (by omega), flip t (by omega)] at e
    cases a : diag x (k+2) t <;> cases b : diag x (k+4) t <;> simp_all
  exact False.elim (Rule30DrivenWest.no_white_gap_three hw k ⟨Rule30DrivenWest.white_before_black hw earlier, ⟨T,hT⟩⟩)

private theorem wall_lower (hx : Rule30DrivenWest.West x) (n : Nat) : 6*n ≤ wall hx n+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have sep := Rule30DrivenWest.separated hx n
    by_cases hz : n=0
    · omega
    have lower := Rule30DrivenWest.wall_lower hx n
    by_cases eq : wall hx (n+1) = wall hx n+5
    · have w := Rule30DrivenWest.wall_white hx (n+1)
      rw [eq] at w
      have exceptional := six_spacing_seed hx (Rule30DrivenWest.wall_white hx n) w
      omega
    · omega

private def evolve (u : Int → Bool) : History
  | 0 => u
  | n+1 => fun i => Rule30Jen.rule (evolve u n (i-2)) (evolve u n (i-1)) (evolve u n i)

/-- Up to the western clipping line at the initial age, every future step
agrees with the unrestricted continuation of that row: moving updates read
only to their west. -/
private theorem continuation (hx : Rule30DrivenWest.West x) (t m : Nat) (i : Int) (hi : i≤(t:Int)+1) :
    evolve (x t) m i = x (t+m) i := by
  induction m generalizing i with
  | zero => simp [evolve]
  | succ m ih =>
    change Rule30Jen.rule _ _ _ = x (t+m+1) i
    rw [hx.step _ _ (by omega), ih _ (by omega), ih _ (by omega), ih _ hi]

/-- A permanently black moving wire in the clipped physical west suffices
for Galindo's backwards iteration. -/
private theorem driven_wire (hx : Rule30DrivenWest.West x) (hy : Law y) {q P : Nat}
    (hq : 0<q) (hP : 0<P) (sp : ∀ t i, y t (i+q)=y t i) (tm : ∀ t i, y (t+P) i=y t i)
    (t n : Nat) (j : Nat) {K H : Int} (black : ∀ u≥t, x u ((j:Int)+2)=true)
    (near : K+2*(P:Int) ≤ j) (far : j+3+4*(q:Int)*n ≤ H)
    (clip : H ≤ (t:Int)) (out : Match K H (x (t+n)) (y (t+n))) : 2*(n:Int)-q < K := by
  let X := evolve (x t)
  let Z := fun (m : Nat) => y (t+m)
  have sx (m : Nat) : Rule30ReusableWire.Step (X m) (X (m+1)) := by
    intro i
    simp only [X,evolve,show i+2-2=i by omega,show i+2-1=i+1 by omega]
  have sy (m : Nat) : Rule30ReusableWire.Step (Z m) (Z (m+1)) := by
    intro i
    simp only [Z,Nat.add_succ,hy (t+m) (i+2),show i+2-2=i by omega,show i+2-1=i+1 by omega]
  have out' : Rule30ReusableWire.Agree (X n) (Z n) K H :=
    fun i lo hi => (continuation hx t n i (by omega)).trans (out i lo hi)
  have nonneg := Int.mul_nonneg (show 0 ≤ 4*(q:Int) by omega) (show 0 ≤ (n:Int) by omega)
  have cone (k : Nat) := Rule30DrivenWest.copy_forward x y hx hy (t+n) k K H
    (by omega) out
  have common (m : Nat) (hm : m<n) : X m ((j:Int)+2)=true ∧ Z m ((j:Int)+2)=true := by
    refine ⟨(continuation hx t m _ (by omega)).trans (black _ (by omega)),?_⟩
    let k := (m+P-n%P)%P
    have hk : k<P := Nat.mod_lt _ hP
    have modEq : (n+k)%P=m%P := by
      dsimp [k]
      rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod, show n%P+(m+P-n%P)=m+P by have := Nat.mod_lt n hP; omega]
      simp
    have phase (v : Nat) : Z v ((j:Int)+2) = Z (v%P) ((j:Int)+2) := by
      have h := Rule30LeftReset.periodic_iter (f:=fun a=>Z a ((j:Int)+2)) (s:=0) (L:=P)
        (fun a _ => by simpa [Z,Nat.add_assoc] using tm (t+a) ((j:Int)+2)) (v/P) (v%P) (by omega)
      rwa [Nat.mul_comm (v/P) P, Nat.mod_add_div] at h
    have e := cone k ((j:Int)+2) (by omega) (by omega)
    rw [phase m,←modEq,←phase (n+k)]
    simpa [Z,Nat.add_assoc] using e.symm.trans (black (t+n+k) (by omega))
  have backwards := Rule30ReusableWire.iterate_one_anchor sx sy hq (fun m => sp (t+m))
    (A:=K-2*n) (B:=H-4*(q:Int)*n) (j:=(j:Int)) n (by omega) (by omega) common
    (by simpa using out')
  apply Classical.byContradiction
  intro bad
  have a := backwards (-(q:Int)) (by omega) (by omega)
  have b := backwards 0 (by omega) (by omega)
  change x t (-(q:Int)) = y (t+0) (-(q:Int)) at a
  change x t 0 = y (t+0) 0 at b
  rw [hx.dark t _ (by omega)] at a
  rw [hx.edge] at b
  have e := sp (t+0) (-(q:Int))
  rw [show -(q:Int)+q=0 by omega,←a,←b] at e
  contradiction

def budget (Q U s : Nat) : Nat :=
  let k := 3*s+Q+2
  let N := s+U+Q+2
  let B := 2^(N+1)
  let j := 2*k+2*(U*B)+3
  let H := j+4+4*Q*k
  max (k+H+Q+3) (k+1+(j+4)*B)

/-- At the explicitly bounded age a margin of 6s is forced. -/
theorem window_at {h : History} (west : Carpet.West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i=0)) {p a b s : Nat}
    (hp : 0<p) (old : budget (2^(2*p)) (p*2^(2*p)) s ≤ a)
    (east : Carpet.Window h 1 a b p) (centre : Carpet.Window h 0 a b p) :
    b+6*s<2*a := by
  let Q := 2^(2*p)
  let U := p*Q
  let k := 3*s+Q+2
  let N := s+U+Q+2
  let B := 2^(N+1)
  let j := 2*k+2*(U*B)+3
  let H := j+4+4*Q*k
  change max (k+H+Q+3) (k+1+(j+4)*B) ≤ a at old
  apply Classical.byContradiction
  intro near
  obtain ⟨q,hq,size,y,hy,sp,tm,agree⟩ := Carpet.periodic_carpet west hp east centre
  change q≤Q at size
  have leP : p*q ≤ U := Nat.mul_le_mul_left p size
  let x := moving h
  have hx : Rule30DrivenWest.West x := movingWest west seed
  have obs : Match (leftEnd q k) (H:Nat) (x a) (y a) := by
    intro i lo hi
    apply agree i
    · unfold leftEnd at lo
      dsimp only [k] at lo; omega
    · change i ≤ (a:Int)+1-(Q:Nat)
      omega
  have bpos : 0<B := Nat.two_pow_pos _
  let w := wall hx N
  by_cases found : w≤j+1
  · have low := wall_lower hx N
    have head : leftEnd q k+2*(p*q:Nat) ≤ w := by
      change 6*N ≤ w+1 at low
      dsimp only [N,k,leftEnd] at low ⊢
      omega
    have mulq := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 size)
    have far : (w:Int)+3+4*(q:Int)*k ≤ H := by
      rw [←show ((4*q*k:Nat):Int) = 4*(q:Int)*k by simp]
      dsimp only [H]; omega
    have ub := Nat.mul_le_mul_right B (show w+2≤j+4 by omega)
    have black (u : Nat) (hu : a-k≤u) : x u ((w:Int)+2)=true := by
      have ss := WindowLog.settled_at_wall hx (n:=N) (N:=N) (Nat.le_refl _) (t:=u)
        (by change 1+(w+2)*B ≤ u; omega)
      rw [←show ((w+2:Nat):Int) = (w:Int)+2 by omega]; exact ss.2
    have step := driven_wire hx hy hq (Nat.mul_pos hp hq) sp tm (a-k) k w (K:=leftEnd q k) (H:=(H:Nat)) black
      head far (by omega) (by rw [Nat.sub_add_cancel (by omega : k≤a)]; exact obs)
    unfold leftEnd at step
    omega
  · have c := Rule30DrivenWest.count_mono (x:=x) (show j+1≤w by omega)
    have rank := (Rule30DrivenWest.exact_rank hx N).2
    change Rule30DrivenWest.count x w = N+1 at rank
    have scr := Nat.mul_le_mul_right B leP
    have wide : leftEnd q k + 2*((p*q)*B:Nat) ≤ j := by dsimp only [j,leftEnd]; omega
    have ub := Nat.mul_le_mul_right B (show j+1≤j+4 by omega)
    apply WindowLog.sparse hx hy hq (Nat.mul_pos hp hq) sp tm (N:=N) (j:=j) (by omega)
      (by change 1+(j+1)*B ≤ a; omega) wide
    intro i lo hi
    apply obs i lo
    have e : j+1≤H := by dsimp [H]; omega
    omega

theorem masked_window_at {h : History} (west : Carpet.West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i=0)) {p a b s : Nat}
    (hp : 0<p) (old : budget (2^(2*p)) (p*2^(2*p)) s ≤ a)
    (centre : Carpet.Window h 0 a b p)
    (aux : ∀ t, a≤t → t+p<b → (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) :
    b+6*s<2*a := by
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

/-- Each factor four in the age budget permits six more ticks of deficit. -/
theorem budget_step (Q U s : Nat) (hQ : 0<Q) : budget Q U (s+1) ≤ 4*budget Q U s := by
  let k := 3*s+Q+2
  let k' := 3*(s+1)+Q+2
  let B := 2^(s+U+Q+2+1)
  let B' := 2^(s+1+U+Q+2+1)
  let j := 2*k+2*(U*B)+3
  let j' := 2*k'+2*(U*B')+3
  let H := j+4+4*Q*k
  let H' := j'+4+4*Q*k'
  have kpos : 3≤k := by dsimp only [k]; omega
  have kk : k'=k+3 := by dsimp only [k',k]; omega
  have kb : k'≤2*k := by omega
  have bb : B'=B*2 := by
    change 2^(s+1+U+Q+2+1)=2^(s+U+Q+2+1)*2
    rw [show s+1+U+Q+2+1 = (s+U+Q+2+1)+1 by omega, Nat.pow_succ]
  have jj : j'≤2*j := by
    change 2*k'+2*(U*B')+3 ≤ 2*(2*k+2*(U*B)+3)
    rw [kk,bb,←Nat.mul_assoc U B 2]; omega
  have hk := Nat.mul_le_mul_left (4*Q) kb
  rw [Nat.mul_left_comm (4*Q) 2 k] at hk
  have hh : H' ≤ 2*H := by change j'+4+4*Q*k' ≤ 2*(j+4+4*Q*k); omega
  have prod := Nat.mul_le_mul (show j'+4 ≤ 2*(j+4) by omega) (Nat.le_of_eq bb)
  have eqprod : 2*(j+4)*(B*2) = 4*((j+4)*B) := by
    rw [show 4 = 2*2 by rfl]; ac_rfl
  rw [eqprod] at prod
  change max (k'+H'+Q+3) (k'+1+(j'+4)*B') ≤ 4*max (k+H+Q+3) (k+1+(j+4)*B)
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_trans _ (Nat.mul_le_mul_left 4 (Nat.le_max_left _ _))
    exact (fun a b c d e : Nat => fun (s : a≤2*b) (t : c≤2*d) =>
      (show a+c+e+3 ≤ 4*(b+d+e+3) by omega)) _ _ _ _ Q kb hh
  · apply Nat.le_trans _ (Nat.mul_le_mul_left 4 (Nat.le_max_right _ _))
    rw [Nat.mul_add 4 (k+1)]
    exact Nat.add_le_add ((fun a b : Nat => fun (s : a≤2*b) =>
      (show a+1 ≤ 4*(b+1) by omega)) k' k kb) prod

theorem budget_geometric (Q U s : Nat) (hQ : 0<Q) : budget Q U s ≤ budget Q U 0*4^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    have st := budget_step Q U s hQ
    have mult := Nat.mul_le_mul_right 4 ih
    omega

def base (p : Nat) := budget (2^(2*p)) (p*2^(2*p)) 0

/-- For every driven west, a jointly masked p-periodic window at age a has
deficit at least 3 log₂(a) up to an explicit additive constant in p. -/
theorem masked_margin_log_three {h : History} (west : Carpet.West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i=0)) {p a b : Nat} (hp : 0<p)
    (large : 2^((base p).log2+1) ≤ a) (centre : Carpet.Window h 0 a b p)
    (aux : ∀ t, a≤t → t+p<b → (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) :
    b + 3*a.log2 < 2*a + 3*((base p).log2+2) := by
  let C := (base p).log2+1
  let s := (a.log2-C)/2
  have ap : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large)
  have csmall : C≤a.log2 := (Nat.le_log2 ap).2 large
  have fit : C+2*s ≤ a.log2 := by dsimp only [s]; omega
  have pbound : base p ≤ 2^C := Nat.le_of_lt Nat.lt_log2_self
  have prod := Nat.mul_le_mul_right (4^s) pbound
  have power : 2^C*4^s = 2^(C+2*s) := by rw [Nat.pow_add 2 C (2*s),Nat.pow_mul 2 2 s]
  rw [power] at prod
  have scale := budget_geometric (2^(2*p)) (p*2^(2*p)) s (Nat.two_pow_pos _)
  change _ ≤ base p * 4^s at scale
  have expBound := Nat.pow_le_pow_right (by decide : 0<2) fit
  have upto : 2^a.log2 ≤ a := (Nat.le_log2 ap).1 (Nat.le_refl _)
  have m := masked_window_at west seed (s:=s) hp (by omega) centre aux
  dsimp only [s,C] at m csmall
  omega

end Ruliology.CellularAutomata.Rule30DrivenWindow.WireLog
