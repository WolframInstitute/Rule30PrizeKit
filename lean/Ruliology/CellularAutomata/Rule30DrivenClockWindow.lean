module
public import Ruliology.CellularAutomata.Rule30ClockReach
public import Ruliology.CellularAutomata.Rule30DrivenLogWindow

/-!
# Masked periodic windows limited by a settled western clock

Drive the columns west of an interface at column 0 by any history to its east. Suppose the leftmost
black cell starts d cells west of column 0, and column 0 and its OR with column 1 repeat with period
p on [a, b). For a ≥ 2^(2p+18),
b + 14⌊log₂ a⌋ + 87558 ≤ 2a + 28p + 2p4^p + d (`leftmost_masked_margin_log_fourteen`).
`Rule30DrivenLogWindow.leftmost_masked_margin_log_three` has slope 3 and starts at an age whose
logarithm exceeds (p+1)4^p.

The masked window makes the row at a repeat in space with some period q ≤ 4^p
(`Rule30DrivenWindow.Carpet.periodic_carpet`). A clock of period B on diagonal k either crosses
2B + q − 1 diagonals, and then `Rule30ClockReach.settled_tile` ends the match, or leaves a
diagonal black for good (`Rule30ClockReach.prefix_or_anchor`), and then
`Rule30DrivenWindow.WireLog.driven_wire` ends it.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DrivenClockWindow
set_option autoImplicit false

open Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30ClockReach
open Rule30DrivenWindow (moving movingWest)
open Rule30DrivenWindow.Carpet (History Window periodic_carpet)
open Rule30DrivenLogWindow (LeftmostAt shift_to_edge)

/-- From any date S on, the wheels up to S+1 of a driven west are the wheels of a free one. -/
theorem free_wheels {x : History} (hx : Rule30DrivenWest.West x) (S : Nat) :
    ∃ b, Recurrence b ∧ b 0 0=true ∧ ∀ t i, i ≤ S+1 → b i t=x (S+t) i := by
  let z := fun p : Int => if p ≤ (S:Int)+1 then x S p else false
  have left (p : Int) (hp : p < 0) : z p=false := by simp [z,hx.dark S p hp]
  have start (i : Nat) (hi : i ≤ S+1) : Ld z 0 i 0=x S i := by
    simp [Ld,Rule30Realization.evol,z,show (i:Int) ≤ S+1 by omega]
  have law := Ld_recurrence left
  refine ⟨Ld z 0,law,by rw [start 0 (by omega)]; exact hx.edge S,fun t => ?_⟩
  induction t with
  | zero => exact start
  | succ t ih =>
    intro i hi
    match i with
    | 0 => exact (law.1 t).trans ((ih 0 hi).trans ((hx.edge _).trans (hx.edge _).symm))
    | 1 =>
      rw [law.2.1,ih 0 (by omega),ih 1 hi,←Nat.add_assoc,hx.step _ _ (by omega),
        hx.dark _ ((1:Nat)-2) (by omega)]
      exact (Bool.false_xor _).symm
    | i+2 =>
      rw [law.2.2,ih i (by omega),ih (i+1) (by omega),ih (i+2) hi,←Nat.add_assoc,
        hx.step _ _ (by omega),show ((i+2:Nat):Int)-2=i by omega,
        show ((i+2:Nat):Int)-1=(i+1:Nat) by omega]
      rfl

/-- A rung n of the ladder that fits age a ≥ 2^(2p+18) together with a carpet of width at most 4^p. -/
private theorem window_rung {p a : Nat} (hp : 0 < p) (large : 2^(2*p+18) ≤ a) :
    ∃ n B Q, B=2^(4+n) ∧ Q=2^(2*p) ∧ a.log2 ≤ 2*p+19+2*n ∧
      2*depth n+2*B+2*Q+onset B+(2*B+Q+3)*B ≤ a ∧
      (2*(p*Q) ≤ depth n+Q → depth n+2*B+2*Q+3+(4*Q+1)*((depth n+Q)/2) ≤ a) := by
  have pos : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large)
  have hC : 2*p+18 ≤ a.log2 := (Nat.le_log2 pos).2 large
  refine ⟨(a.log2-(2*p+18))/2,_,_,rfl,rfl,by omega,?_⟩
  have fit : 2^(10+(2*p+(4+(a.log2-(2*p+18))/2+(4+(a.log2-(2*p+18))/2)))) ≤ a :=
    (Nat.le_log2 pos).1 (by omega)
  generalize (a.log2-(2*p+18))/2=n at *
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add 2 (4+n)] at fit
  have small : n < 2^(4+n) := Nat.lt_of_le_of_lt (Nat.le_add_left n 4) Nat.lt_two_pow_self
  have b16 : 2^4 ≤ 2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
  have q4 : 2^(2*1) ≤ 2^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
  have q16 : 2 ≤ p → 2^(2*2) ≤ 2^(2*p) := fun h => Nat.pow_le_pow_right (by decide) (by omega)
  generalize 2^(4+n)=B at *
  have hk : depth n ≤ 87866+28*B := by unfold depth; omega
  generalize depth n=k at *
  have bb : 16*B ≤ B*B := Nat.mul_le_mul_right B b16
  have qb : 2^(2*p)*(16*B) ≤ 2^(2*p)*(B*B) := Nat.mul_le_mul_left _ bb
  have qbb : 4*(B*B) ≤ 2^(2*p)*(B*B) := Nat.mul_le_mul_right _ q4
  have q1 : 2^(2*p)*(16*16) ≤ 2^(2*p)*(B*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul b16 b16)
  rw [Nat.mul_left_comm] at qb
  constructor
  · unfold onset
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 B B]
    omega
  · intro short
    have qk : 2^(2*p)*k ≤ 2^(2*p)*(87866+28*B) := Nat.mul_le_mul_left _ hk
    rw [Nat.mul_add,Nat.mul_left_comm _ 28 B] at qk
    have half := Nat.mul_le_mul_left (2^(2*p)) (Nat.mul_div_le (k+2^(2*p)) 2)
    rw [Nat.mul_add,Nat.mul_left_comm] at half
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4]
    by_cases one : p=1
    · subst p; omega
    · have three : 4*2^(2*p) ≤ 2*(p*2^(2*p)) := by
        rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have qq : 2^(2*p)*(3*2^(2*p)) ≤ 2^(2*p)*k := Nat.mul_le_mul_left _ (by omega)
      have := q16 (by omega)
      have : 16*(B*B) ≤ 2^(2*p)*(B*B) := Nat.mul_le_mul_right _ this
      rw [Nat.mul_left_comm] at qq
      omega

/-- If column 0 and its OR with column 1 repeat with period p on [a,b), and the leftmost black cell
starts d cells west of column 0, then b falls short of 2a by 14⌊log₂ a⌋ up to a constant in p. -/
theorem leftmost_masked_margin_log_fourteen {h : History} (west : Rule30DrivenWindow.Carpet.West h)
    {d : Nat} (edge : LeftmostAt h 0 (-(d:Int))) {p a b : Nat} (hp : 0 < p)
    (large : 2^(2*p+18) ≤ a) (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b → (h (t+p) 0 || h (t+p) 1)=(h t 0 || h t 1)) :
    b+14*a.log2+87558 ≤ 2*a+28*p+2*(p*4^p)+d := by
  obtain ⟨f,fw,fs,east,mid⟩ := shift_to_edge west edge centre mask
  have hx := movingWest fw fs
  obtain ⟨n,B,Q,hB,hQ,hn,room,wide⟩ := window_rung hp large
  have Bpos : 0 < B := by rw [hB]; exact Nat.two_pow_pos _
  rw [show 4^p=Q by rw [hQ,Nat.pow_mul]]
  have hk : 87826+28*n ≤ depth n := by unfold depth; omega
  suffices main : b-d+depth n ≤ 2*a+2*(p*Q)+2 by omega
  apply Nat.le_of_not_gt
  intro near
  obtain ⟨q,hq,qQ,y,hy,sp,tm,agree⟩ := periodic_carpet fw hp east mid
  rw [←hQ] at qQ agree
  have pq : p*q ≤ p*Q := Nat.mul_le_mul_left p qQ
  have cells (i : Int) (l : 2*(a:Int)+2-(b-d:Nat) ≤ i) (r : i ≤ (a:Int)+1-Q) :
      moving f a i=y a i := agree i l r
  obtain ⟨g,law,root,free⟩ := free_wheels hx (depth n+2*B+Q)
  have ladder := boundary law root n
  rw [←hB] at ladder
  have step := Nat.mul_le_mul_right B (show 2*B+q-1 ≤ 2*B+Q+3 by omega)
  rcases prefix_or_anchor law root (by omega) Bpos ladder (2*B+q-1) with all | ⟨w,lo,hi,_,wire⟩
  · refine settled_tile law root (j:=depth n+2*B-1) (a:=a-(depth n+2*B+Q)) (p:=B) (q:=q)
      (by omega) Bpos hq ?_ ?_ ?_
    · exact ⟨period_mono (all _ (by omega)) (by omega),period_mono (all _ (by omega)) (by omega)⟩
    · exact ⟨period_mono (all _ (by omega)) (by omega),period_mono (all _ (by omega)) (by omega)⟩
    · intro i l r
      rw [free _ _ (by omega),free _ _ (by omega),Nat.add_sub_of_le (by omega),
        cells _ (by omega) (by omega),cells _ (by omega) (by omega)]
      exact (sp a i).symm
  by_cases long : 2*(p*Q) ≤ depth n+Q
  · have short : 2*(p*q) ≤ depth n+q := by
      have less := Nat.mul_le_mul_left (p-1) qQ
      have split (z : Nat) : p*z=(p-1)*z+z := by
        conv => lhs; rw [show p=p-1+1 by omega,Nat.succ_mul]
      rw [split] at long ⊢
      omega
    obtain ⟨m,m1,m2⟩ : ∃ m, 2*m+2*(p*q) ≤ depth n+q ∧ depth n+q ≤ 2*m+2*(p*q)+1 :=
      ⟨(depth n+q-2*(p*q))/2,by omega,by omega⟩
    have roomy := wide long
    have fit : 4*q*m ≤ 4*Q*((depth n+Q)/2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 qQ) (by omega)
    rw [Nat.add_mul,Nat.one_mul] at roomy
    have cost := Nat.mul_le_mul_right B (show w-depth n+4 ≤ 2*B+Q+3 by omega)
    have black (u : Nat) (hu : a-m ≤ u) : moving f u ((w:Int)+2)=true := by
      have e := wire (u-(depth n+2*B+Q)) (by omega)
      rw [free _ _ (by omega),Nat.add_sub_of_le (by omega)] at e
      exact e
    have := Rule30DrivenWindow.WireLog.driven_wire hx hy hq (Nat.mul_pos hp hq) sp tm (a-m) m w
      (K:=2*(m:Int)-q) (H:=(a-m-Q:Nat)) black (by omega)
      (by rw [show 4*(q:Int)*m=(4*q*m:Nat) by simp]; omega) (by omega)
      (by
        rw [Nat.sub_add_cancel (by omega)]
        exact fun i l r => cells i (by omega) (by omega))
    omega
  · have dark := (hx.dark a (-(q:Int)) (by omega)).symm.trans (cells _ (by omega) (by omega))
    have bright := (hx.edge a).symm.trans (cells 0 (by omega) (by omega))
    have e := sp a (-(q:Int))
    rw [show -(q:Int)+q=0 by omega,←dark,←bright] at e
    exact Bool.noConfusion e

/-- The single-seed case. -/
theorem free_masked_margin_log_fourteen {p a b : Nat} (hp : 0 < p) (large : 2^(2*p+18) ≤ a)
    (centre : Window Rule30Jen.cell 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b →
      (Rule30Jen.cell (t+p) 0 || Rule30Jen.cell (t+p) 1)=
        (Rule30Jen.cell t 0 || Rule30Jen.cell t 1)) :
    b+14*a.log2+87558 ≤ 2*a+28*p+2*(p*4^p) :=
  leftmost_masked_margin_log_fourteen (d:=0) (fun _ _ _ => rfl)
    ⟨rfl,fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩ hp large centre mask

end Ruliology.CellularAutomata.Rule30DrivenClockWindow
