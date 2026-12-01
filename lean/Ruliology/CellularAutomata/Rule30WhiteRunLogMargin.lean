module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30WhiteSpacing

/-!
# Logarithmic margins for white runs of the singleton Rule 30 center

If the center is white at all L ≥ 1 dates starting at age a ≥ 4096, then
5L + 6 floor(log₂ a) ≤ 5a + 40. At geometric scales a ≥ 16·4ᶜ, c ≥ 4,
the stronger bound is 5L + 12c ≤ 5a + 10. If b is the last black date
strictly before N ≥ 8192, this yields 5N + 6 floor(log₂ N) ≤ 10b + 56.

The proof combines the white-window and erosion bounds of Rule30CenterRuns
and Rule30BlackRunErosion with the spacing and settling estimates in
Rule30WhiteSpacing. A long white interval yields a black predecessor row
at a controlled age. The known periods of two neighboring left diagonals
exclude a black interval of the required width there.

The October 27 result [R30-20261027-e324b6](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261027-e324b6)
by @AIOvernight, Claude and OpenAI Codex proves L + 6 floor(log₂ floor(log₂ a)) ≤ a + 17 for a ≥ 256.
The present singleton bound makes that additive deficit logarithmic in a.
Jacob Dyer and collaborators' November 26 result [R30-20261126-19e94d](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-19e94d)
gives a linear bound for every fixed column of every source with a leftmost black cell.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteRunLogMargin

open Ruliology.CellularAutomata
open Rule30Diagonals Rule30AgedLeftDiagonals

/-- The two western inputs are free. Every later trace obeys the Rule 30 recurrence. -/
def Strip (b : Nat → Nat → Bool) : Prop :=
  ∀ i t, b (i+2) (t+1) = xor (b i t) (b (i+1) t || b (i+2) t)

/-- After two input traces have period L for 2L² ticks, their strip of 2L+1 sites cannot be entirely black. -/
theorem no_black_strip {b : Nat → Nat → Bool} (h : Strip b) {H L A : Nat}
    (hL : 0 < L) (hA : H+(2*L)*L ≤ A)
    (h0 : PeriodFrom (b 0) H L) (h1 : PeriodFrom (b 1) H L) :
    ¬ (∀ i, i ≤ 2*L → b i A = true) := by
  intro hb
  have pairs : ∀ i, i < 2*L → PeriodFrom (b i) (H+i*L) L ∧
      PeriodFrom (b (i+1)) (H+i*L) L := by
    intro i
    induction i with
    | zero => intro _; simpa using And.intro h0 h1
    | succ i ih =>
      intro hi
      obtain ⟨p,q⟩ := ih (by omega)
      have hm := Nat.mul_le_mul_right L (show i ≤ 2*L by omega)
      have hn := reset_first_period (x:=b (i+2)) (l:=b i) (g:=b (i+1))
        (fun t => h i t) p q hL (show H+i*L ≤ A by omega) (hb (i+1) (by omega))
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact ⟨period_mono q (by omega),hn⟩
  have e : ∀ n i, 2*(n+1) ≤ i → i ≤ 2*L → b i (A+(n+1)) = false := by
    intro n
    induction n with
    | zero =>
      intro i hi hiL
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [show A+(0+1)=A+1 by omega,h j A,hb _ (by omega),hb _ (by omega),hb _ hiL]
      rfl
    | succ n ih =>
      intro i hi hiL
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [show A+(n+1+1)=A+(n+1)+1 by omega,h,ih _ (by omega) (by omega),
          ih _ (by omega) (by omega),ih _ (by omega) hiL]
      rfl
  have hp := (pairs (2*L-1) (by omega)).2
  have hm := Nat.mul_le_mul_right L (show 2*L-1 ≤ 2*L by omega)
  have hx := hp A (by omega)
  rw [show 2*L-1+1=2*L by omega,hb _ (by omega)] at hx
  have he := e (L-1) (2*L) (by omega) (by omega)
  rw [show L-1+1=L by omega,hx] at he
  contradiction

/-- The singleton's proven spacing of eventual white diagonals pays for both
input clocks at a depth six times the period exponent. -/
theorem left_driver {i c : Nat} (hi : i ≤ 6*c) :
    PeriodFrom (D i) (1+6*c*2^c) (2^c) := by
  have hcount (j : Nat) (hj : j ≤ 6*c) : Rule30LeftReset.whiteCount j ≤ c := by
    have := Rule30WhiteSpacing.whiteCount_bound j
    omega
  obtain ⟨T,hT⟩ := Rule30LeftReset.D_evper_pow_whiteCount i
  have hp : PeriodFrom (D i) (Rule30FrontLaw.frontBound i)
      (2^Rule30LeftReset.whiteCount i) := Rule30FrontLaw.D_period_from_frontBound hT
  have hh := Rule30SettledBarrierEffective.frontBound_le_of_whiteCount_le
    (k:=i) (c:=c) (fun j hj => hcount j (by omega))
  have hm := Nat.mul_le_mul_right (2^c) hi
  have he : 2^c=2^(c-Rule30LeftReset.whiteCount i)*2^Rule30LeftReset.whiteCount i := by
    rw [← Nat.pow_add]
    have := hcount i hi
    congr 1
    omega
  intro t ht
  rw [he]
  exact period_mul hp _ t (by omega)

open Rule30Jen

/-- The OR of neighboring predecessor bits is constant as one reads west
through a white image interval. -/
theorem unroll_white {s : Nat} {u v : Int} (hu : u ≤ v)
    (hw : ∀ i, u ≤ i → i ≤ v → cell (s+1) i = false) :
    ∀ i, u ≤ i → i ≤ v → cell s (i-1) = (cell s v || cell s (v+1)) := by
  have h (n : Nat) (hn : u ≤ v-n) :
      (cell s (v-n) || cell s (v-n+1)) = (cell s v || cell s (v+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := ih (by omega)
      have eqn := cell_left s (v-(n:Int))
      rw [hw _ (by omega) (by omega)] at eqn
      rw [show v-((n+1:Nat):Int)=v-(n:Int)-1 by omega,
          show v-(n:Int)-1+1=v-(n:Int) by omega,eqn,←hp]
      cases cell s (v-(n:Int)) <;> cases cell s (v-(n:Int)+1) <;> rfl
  intro i hi hiv
  have hp := h (v-i).toNat (by omega)
  rw [show v-((v-i).toNat:Int)=i by omega] at hp
  rw [cell_left,hw _ hi hiv,hp]
  cases cell s v <;> cases cell s (v+1) <;> rfl

/-- The rightmost black edge bounds the number of backward white enlargements.
At the previous black row the coordinate counted from the left is fixed. -/
theorem black_before_vacuum (t : Nat) : ∀ (u v : Int), u ≤ v → 0 ≤ v →
    (∀ i, u ≤ i → i ≤ v → cell t i=false) → cell t (v+1)=true →
    ∃ s : Nat, s < t ∧ (t:Int)+v-1 ≤ 2*(s:Int) ∧
      (∀ j : Int, (t:Int)+u-2 ≤ j → j ≤ (t:Int)+v-2 → cell s (j-s)=true) := by
  induction t with
  | zero =>
    intro u v _ hv _ hm
    rw [cell_eq_false_of_gt 0 _ (by omega)] at hm
    contradiction
  | succ t ih =>
    intro u v huv hv hw hm
    have bound : v ≤ (t:Int) := by
      apply Int.le_of_not_gt
      intro hn
      rw [cell_eq_false_of_gt (t+1) _ (by omega)] at hm
      contradiction
    have hu := unroll_white huv hw
    cases hz : (cell t v || cell t (v+1)) with
    | true =>
      refine ⟨t,by omega,by omega,?_⟩
      intro j hj hk
      have hh := hu (j-t+1) (by omega) (by omega)
      rw [hz,show j-t+1-1=j-t by omega] at hh
      exact hh
    | false =>
      have hz0 : cell t v = false := by cases hh : cell t v <;> simp_all
      have hz1 : cell t (v+1) = false := by simpa [hz0] using hz
      have hw' (i : Int) (hli : u-1 ≤ i) (hri : i ≤ v+1) : cell t i=false := by
        by_cases he : i=v+1
        · simpa [he] using hz1
        by_cases he0 : i=v
        · simpa [he0] using hz0
        have hh := hu (i+1) (by omega) (by omega)
        rwa [hz,show i+1-1=i by omega] at hh
      have hh := cell_left t (v+1)
      rw [show v+1-1=v by omega,hz0,hm,hz1] at hh
      have hm' : cell t (v+1+1)=true := by
        cases h : cell t (v+1+1)
        · rw [h] at hh
          contradiction
        · rfl
      obtain ⟨s,hs,hm',wb⟩ := ih (u-1) (v+1) (by omega) (by omega) hw' hm'
      exact ⟨s,by omega,by omega,fun j h1 h2 => wb j (by omega) (by omega)⟩

open Rule30Prize Rule30CenterRuns Rule30BlackRuns Rule30BlackRunErosion

/-- Direct estimate for the length of *every* white run in the singleton
centre. For c proportional to log of the start age this pays a log margin. -/
theorem white_run_margin {a L c : Nat} (ha : 1 ≤ a) (hL : 0 < L) (hc : 1 ≤ c)
    (hbudget : 2*(1+6*c*2^c+(2*2^c)*2^c)+3 ≤ a)
    (hwidth : (6*c-1)+2*2^c+2 ≤ a)
    (hr : ∀ i, i < L → center (a+i)=false) : 5*L+12*c ≤ 5*a+10 := by
  have hl := white_run_le' a L ha hr
  obtain ⟨v,hw,hm⟩ := first_black a ha
  have he := (white_run_le_erosion_div a L v hr hw hm).1
  have hg : 2*a ≤ 2*v+5*(a-L)+14 := by
    by_cases hv : v+3 ≤ a
    · have := he hv
      omega
    · omega
  let n := min v (L-1)
  have zn : n ≤ v := Nat.min_le_left _ _
  have znL : n ≤ L-1 := Nat.min_le_right _ _
  have hrow (i : Int) (h1 : -(n:Int) ≤ i) (h2 : i ≤ (v:Int)) : cell a i=false := by
    by_cases hpos : 0 < i
    · have hh := hw i.toNat (by omega) (by omega)
      rwa [show (i.toNat:Int)=i by omega] at hh
    · let j := (-i).toNat
      have hj : j ≤ n := by dsimp [j]; omega
      have hh := pre_triangle a v L hr (col_one a v L hr hw hm)
        j a (by omega) (by omega)
      rw [show a+v-a=v by omega,show -(j:Int)=i by dsimp [j]; omega] at hh
      rw [hh]
      exact decide_eq_false (by omega : ¬(v<j ∧ (j%2=1 ∨ j=v+1)))
  obtain ⟨s,hs,hs2,blk⟩ := black_before_vacuum a (-(n:Int)) (v:Int) (by omega)
    (by omega) hrow (by simpa using hm)
  apply Nat.le_of_not_gt
  intro hcontra
  let z := 6*c-1
  have hspan : (a:Int)-(n:Int)-2 ≤ (z:Int) := by
    dsimp [z,n]
    omega
  let b := fun i => D (z+i)
  have hrec : Strip b := by intro i t; exact D_step (z+i) t
  have hbase0 : PeriodFrom (b 0) (1+6*c*2^c) (2^c) := by
    apply left_driver
    dsimp [z]
    omega
  have hbase1 : PeriodFrom (b 1) (1+6*c*2^c) (2^c) := by
    apply left_driver
    dsimp [z]
    omega
  apply no_black_strip hrec (Nat.two_pow_pos _) (show 1+6*c*2^c+(2*2^c)*2^c ≤ s by omega)
    hbase0 hbase1
  intro i hi
  change cell s (((z+i:Nat):Int)-(s:Int)) = true
  apply blk
  · omega
  · dsimp [z]
    omega

theorem three_mul_lt_pow {c : Nat} (h : 4 ≤ c) : 3*c+1 ≤ 2^c := by
  obtain ⟨n,rfl⟩ : ∃ n, c=4+n := ⟨c-4,by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 4+(n+1)=(4+n)+1 by omega,Nat.pow_succ]
    omega

/-- 5L + 12c ≤ 5a+10 whenever a ≥ 16*4^c and c ≥ 4. -/
theorem white_run_geometric {a L c : Nat} (hc : 4 ≤ c)
    (ha : 16*(2^c*2^c) ≤ a) (hL : 0 < L)
    (hr : ∀ i, i < L → center (a+i)=false) :
    5*L+12*c ≤ 5*a+10 := by
  have hq := Nat.two_pow_pos c
  have h3 := three_mul_lt_pow hc
  have h6 : 6*c ≤ 2*2^c := by omega
  have hprod := Nat.mul_le_mul_right (2^c) h6
  rw [Nat.mul_assoc 2] at hprod
  have hn : 2^c ≤ 2^c*2^c := by
    have hh := Nat.mul_le_mul_left (2^c) (show 1 ≤ 2^c by omega)
    simpa using hh
  apply white_run_margin (by omega) hL (by omega)
  · rw [Nat.mul_assoc 2]
    omega
  · omega
  · exact hr

/-- Every nonempty white centre run from age 4096 on has an explicit
logarithmic margin from its starting age. -/
theorem white_run_log {a L : Nat} (ha : 4096 ≤ a) (hL : 0 < L)
    (hr : ∀ i, i < L → center (a+i)=false) :
    5*L+6*Nat.log2 a ≤ 5*a+40 := by
  let c := (Nat.log2 a-4)/2
  have hk : 12 ≤ Nat.log2 a := (Nat.le_log2 (by omega)).2 (by simpa using ha)
  have hc : 4 ≤ c := by dsimp [c]; omega
  have he : 4+(c+c) ≤ Nat.log2 a := by dsimp [c]; omega
  have hpow := (Nat.le_log2 (show a ≠ 0 by omega)).1 he
  rw [Nat.pow_add,Nat.pow_add] at hpow
  have w := white_run_geometric hc (by exact hpow) hL hr
  dsimp [c] at w
  omega

/-- A temporal last-black bound for the actual singleton centre on [0,N).
It includes the case where the final date is itself black. -/
theorem last_black_log {N b : Nat} (hN : 8192 ≤ N) (hbN : b < N)
    (_hb : center b=true) (tail : ∀ t, b < t → t < N → center t=false) :
    5*N+6*Nat.log2 N ≤ 10*b+56 := by
  have hpow := (Nat.le_log2 (show N ≠ 0 by omega)).1 (Nat.le_refl (Nat.log2 N))
  by_cases he : b+1=N
  · have growth : ∀ k : Nat, 2*k ≤ 2^k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        cases k with
        | zero => decide
        | succ j =>
          rw [Nat.pow_succ]
          omega
    have := growth (Nat.log2 N)
    omega
  · have hr (i : Nat) (hi : i < N-(b+1)) : center (b+1+i)=false :=
      tail _ (by omega) (by omega)
    have hw := white_run_le' (b+1) (N-(b+1)) (by omega) hr
    have hx := white_run_log (a:=b+1) (L:=N-(b+1)) (by omega) (by omega) hr
    have hlog : Nat.log2 N ≤ Nat.log2 (2*(b+1)) :=
      (Nat.le_log2 (by omega)).2 (by omega)
    rw [Nat.log2_two_mul (by omega)] at hlog
    omega

end Ruliology.CellularAutomata.Rule30WhiteRunLogMargin
