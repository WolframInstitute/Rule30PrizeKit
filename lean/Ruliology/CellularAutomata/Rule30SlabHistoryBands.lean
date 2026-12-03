module

public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry
public import Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-!
# Black center visits before a solid eastern slab

A white center interval splits into adjacent pairs `00` and `01`. The latter
creates a stationary eastern checkerboard by the nine-black shield. For the
former, copy the eastern half and set the western half white. Agreement
persists in the east while the center stays white, and an aged left diagonal
supplies a white witness beyond the subsequent influence of the center.

Thus a white run ending `d` ticks before a solid eastern slab has bounded
length if the slab is wide enough (`white_run_before_black_slab`). Each
successive age band of the explicit scale sequence
`H(0) = 0`, `H(j+1) = resetAge (20 * H(j) + 16)` contains a black center
tick whenever the age and extent of the slab permit that band
(`black_tick_in_slab_history_band`). Both results hold from arbitrary
initial configurations.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SlabHistoryBands

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30VacuumGapAncestry (Uniform white_pair_run_forces_gap)
open Rule30ZeroBoundaryBarriers (evol_restart)
open Rule30AgedLeftDiagonals (resetAge)
open Rule30ArbitraryWhitePadding.EarlyCases (stripe stripe_stationary)

/-- A white left half advances at most one cell per step. -/
private theorem paddedSupport {x : Int → Bool} {anchor : Int}
    (h : ∀ p, p < anchor → x p = false) :
    ∀ (t : Nat) (p : Int), p + t < anchor → evol x t p = false := by
  intro t
  induction t with
  | zero => intro p hp; exact h p (by omega)
  | succ t ih =>
    intro p hp
    change rule (evol x t (p-1)) (evol x t p) (evol x t (p+1)) = false
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    rfl

/-- Two rows driven by the same white center agree east of it while
the center stays white, if they started with the same eastern half. -/
private theorem eastAgree {x y : Int → Bool} (u : Nat)
    (init : ∀ p, 1 ≤ p → evol y 0 p = evol x 0 p)
    (white : ∀ t, t < u → evol y t 0 = evol x t 0) :
    ∀ t, t ≤ u → ∀ p, 1 ≤ p → evol y t p = evol x t p := by
  intro t
  induction t with
  | zero => exact fun _ => init
  | succ t ih =>
    intro ht p hp
    have west : evol y t (p - 1) = evol x t (p - 1) := by
      by_cases he : p = 1
      · simpa [he] using white t (by omega)
      · exact ih (by omega) _ (by omega)
    change rule (evol y t (p-1)) (evol y t p) (evol y t (p+1)) =
      rule (evol x t (p-1)) (evol x t p) (evol x t (p+1))
    rw [west, ih (by omega) p hp, ih (by omega) _ (by omega)]

/-- A long adjacent `00` run supplies a white cell farther east after
any prescribed lag, uniformly over the row outside the original pair. -/
theorem white_east_after_vacuum_pair (x : Int → Bool) (a u d lo : Nat)
    (quiet : ∀ t, t < u → Uniform (evol x (a+t)) 0 1 false)
    (hlo : max 1 (2*d) ≤ lo) (hage : resetAge lo ≤ u+d) :
    ∃ p : Int, (d:Int)+1 ≤ p ∧ p ≤ 1-(d:Int)+(lo:Int)+(2^(lo+1):Nat) ∧
      evol x (a+u+d) p = false := by
  let y : Int → Bool := fun p => if p < 1 then false else evol x a p
  let anchor : Int := (u:Int)+1
  have source : ∀ p, p < anchor → y p = false := by
    intro p hp
    by_cases hz : p < 1
    · simp [y, hz]
    · have hpos : 0 < u := by dsimp [anchor] at hp; omega
      have gap := white_pair_run_forces_gap x 0 a (u-1)
        (fun t ht => quiet t (by omega))
      have h := gap p (by omega) (by dsimp [anchor] at hp; omega)
      simpa [y, hz] using h
  have atEnd : ∀ p, 1 ≤ p → evol y u p = evol x (a+u) p := by
    intro p hp
    rw [← evol_restart x a]
    apply eastAgree u (fun q hq => by
      change y q = evol x a q
      simp [y, show ¬ q < 1 by omega]) _ u (by omega) p hp
    intro t ht
    rw [paddedSupport source t 0 (by dsimp [anchor]; omega), evol_restart]
    exact (quiet t ht) 0 (by omega) (by omega) |>.symm
  obtain ⟨i, hi, hmax, hw⟩ :=
    Rule30AgedLeftDiagonals.evol_white_witness_after_reset source lo (u+d) (by omega) hage
  let p : Int := anchor-((u+d:Nat):Int)+(i:Int)
  have pl : (d:Int)+1 ≤ p := by
    dsimp [p, anchor]
    omega
  have pu : p ≤ 1-(d:Int)+(lo:Int)+(2^(lo+1):Nat) := by
    have hp : p = 1-(d:Int)+(i:Int) := by dsimp [p, anchor]; omega
    rw [hp, Int.add_assoc, ← Int.natCast_add]
    exact Int.add_le_add_left (Int.ofNat_le.mpr hmax) _
  refine ⟨p, pl, pu, ?_⟩
  have h := Rule30LightCone.evol_window (x := evol x (a+u)) (x' := evol y u)
    (t := d) (p := p) (fun q hq _ => atEnd q (by omega))
  rw [evol_restart, evol_restart] at h
  exact h ▸ hw

/-- A long black run one site east builds a checkerboard that still
contains a white site after an arbitrary additional `d` steps. -/
theorem white_east_after_black_shield (x : Int → Bool) (a d : Nat)
    (black : ∀ t, t < 9*(d+1) → evol x (a+t) 1 = true) :
    ∃ p : Int, (d:Int)+2 ≤ p ∧ p ≤ (d:Int)+3 ∧
      evol x (a+9*(d+1)+d) p = false := by
  let p : Int := (d:Int)+2+((d:Int)%2)
  have pe : p % 2 = 0 := by dsimp [p]; omega
  have pl : (d:Int)+2 ≤ p := by dsimp [p]; omega
  have pu : p ≤ (d:Int)+3 := by dsimp [p]; omega
  refine ⟨p, pl, pu, ?_⟩
  have eqs : ∀ q : Int, p-d ≤ q → q ≤ p+d →
      evol x (a+9*(d+1)) q = stripe q := by
    intro q ql qu
    have qlo : 2 ≤ q := by omega
    have qhi : q ≤ 2*(d:Int)+3 := by omega
    let i : Nat := (q/2).toNat
    have ic : (i:Int) = q/2 := by dsimp [i]; omega
    obtain ⟨w, b⟩ := Rule30FiniteBlackRuns.black_shield x 1 (d+1) a black
      i (by omega) (by omega)
    by_cases h : q % 2 = 0
    · have hq : 1 + 2*(i:Int)-1 = q := by omega
      rw [hq] at w
      simpa [stripe, h] using w
    · have hq : 1 + 2*(i:Int) = q := by omega
      rw [hq] at b
      simpa [stripe, show q % 2 = 1 by omega] using b
  have stable : ∀ t q, evol stripe t q = stripe q := by
    intro t
    induction t with
    | zero => intro q; rfl
    | succ t ih =>
      intro q
      change rule (evol stripe t (q-1)) (evol stripe t q) (evol stripe t (q+1)) = stripe q
      rw [ih,ih,ih,stripe_stationary]
  have h := Rule30LightCone.evol_window (x := stripe) (x' := evol x (a+9*(d+1)))
    (t := d) (p := p) eqs
  rw [evol_restart, stable] at h
  simpa [stripe, pe] using h

/-- Along a white run at the center, the eastern bit changes at most once. -/
private theorem whiteRunSplit (x : Int → Bool) (a m : Nat)
    (white : ∀ t, t < m → evol x (a+t) 0 = false) :
    ∃ u v : Nat, u+v=m ∧
      (∀ t, t < u → Uniform (evol x (a+t)) 0 1 false) ∧
      (∀ t, t < v → evol x (a+u+t) 1 = true) := by
  classical
  by_cases hit : ∃ t, t < m ∧ evol x (a+t) 1 = true
  · obtain ⟨k, hk⟩ := hit
    have first (j : Nat) (hj : j < m ∧ evol x (a+j) 1 = true) :
        ∃ u, (u < m ∧ evol x (a+u) 1 = true) ∧
          ∀ t, t < u → evol x (a+t) 1 = false := by
      induction j using Nat.strongRecOn with
      | ind j ih =>
        by_cases earlier : ∃ t, t < j ∧ evol x (a+t) 1 = true
        · obtain ⟨t, ht, hb⟩ := earlier
          exact ih t ht ⟨by omega, hb⟩
        · refine ⟨j, hj, fun t ht => ?_⟩
          cases h : evol x (a+t) 1
          · rfl
          · exact (earlier ⟨t, ht, h⟩).elim
    obtain ⟨u, hu, before⟩ := first k hk
    refine ⟨u, m-u, by omega, ?_, ?_⟩
    · intro t ht p pl pu
      have hp : p = 0 ∨ p = 1 := by omega
      rcases hp with rfl | rfl
      · exact white t (by omega)
      · exact before t ht
    · intro t ht
      induction t with
      | zero => simpa using hu.2
      | succ t ih =>
        rw [show a+u+(t+1)=a+(u+t)+1 by omega]
        change rule (evol x (a+(u+t)) (1-1)) (evol x (a+(u+t)) 1)
          (evol x (a+(u+t)) (1+1)) = true
        rw [show (1:Int)-1=0 by omega, white _ (by omega), ← Nat.add_assoc,
          ih (by omega)]
        rfl
  · refine ⟨m, 0, by omega, ?_, by omega⟩
    intro t ht p pl pu
    have hp : p = 0 ∨ p = 1 := by omega
    rcases hp with rfl | rfl
    · exact white t ht
    · cases h : evol x (a+t) 1
      · rfl
      · exact (hit ⟨t, ht, h⟩).elim

/-- A white-center interval ending `d` ticks before a solid black
eastern slab cannot have arbitrarily large length at fixed `d`. -/
theorem white_run_before_black_slab (x : Int → Bool) (a m d R : Nat)
    (white : ∀ t, t < m → evol x (a+t) 0 = false)
    (slab : Uniform (evol x (a+m+d)) 0 (R:Int) true)
    (width : max (d+3) (1+(20*d+16)+2^(20*d+17)) ≤ R) :
    m+d < resetAge (20*d+16) := by
  obtain ⟨u, v, huv, h00, h01⟩ := whiteRunSplit x a m white
  have vlim : v < 9*(d+1) := by
    apply Nat.lt_of_not_ge
    intro hv
    let b := a+m-9*(d+1)
    have hblack : ∀ t, t < 9*(d+1) → evol x (b+t) 1 = true := by
      intro t ht
      have he : b+t = a+u+(v-9*(d+1)+t) := by dsimp [b]; omega
      rw [he]
      exact h01 _ (by omega)
    obtain ⟨p, pl, pu, hw⟩ := white_east_after_black_shield x b d hblack
    rw [show b+9*(d+1)+d=a+m+d by dsimp [b]; omega,
      slab p (by omega) (by omega)] at hw
    contradiction
  apply Nat.lt_of_not_ge
  intro age
  obtain ⟨p, pl, pu, hw⟩ := white_east_after_vacuum_pair x a u (v+d) (20*d+16)
    h00 (by omega) (by omega)
  have limit : 1 + (20*d+16) + 2^(20*d+17) ≤ R := Nat.le_trans (Nat.le_max_right _ _) width
  have q : p ≤ ((1 + (20*d+16) + 2^(20*d+17) : Nat):Int) := by
    rw [show 20*d+16+1 = 20*d+17 by omega] at pu
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_one]
    exact Int.le_trans pu (Int.add_le_add_right (Int.add_le_add_right
      (show 1-((v+d:Nat):Int) ≤ 1 by omega) _) _)
  have dark := slab p (by omega) (Int.le_trans q (Int.ofNat_le.mpr limit))
  rw [show a+u+(v+d)=a+m+d by omega, dark] at hw
  exact Bool.noConfusion hw

/-- Ages defining disjoint backward bands before a large black slab. -/
def slabHistoryScale : Nat → Nat
  | 0 => 0
  | j+1 => resetAge (20*slabHistoryScale j+16)

private theorem slabRunWidth_le_age (d : Nat) :
    max (d+3) (1+(20*d+16)+2^(20*d+17)) ≤ resetAge (20*d+16) := by
  let lo := 20*d+16
  let P := 2^lo
  have lp : lo < P := Nat.lt_two_pow_self
  have pd : d+3 ≤ P := by dsimp [lo] at lp; omega
  have hP : 0 < P := by omega
  have many : 2*P < (2*P)*P :=
    Nat.mul_lt_mul_of_pos_right (show 2 < 2*P by omega) hP
  rw [show 20*d+17=lo+1 by rfl, Nat.pow_succ]
  change max (d+3) (1+lo+P*2) ≤ (P-1)+2*P*P
  omega

theorem slabHistoryScale_lt_succ (j : Nat) : slabHistoryScale j < slabHistoryScale (j+1) := by
  have h := slabRunWidth_le_age (slabHistoryScale j)
  change _ < resetAge (20*slabHistoryScale j+16)
  exact Nat.lt_of_lt_of_le (m := slabHistoryScale j+3) (by omega)
    (Nat.le_trans (Nat.le_max_left _ _) h)

/-- Each backward band that fits both the age and the eastern slab
contains a black center tick. Different bands give distinct ticks. -/
theorem black_tick_in_slab_history_band (x : Int → Bool) (s R j : Nat)
    (fits : slabHistoryScale (j+1) ≤ min s R)
    (slab : Uniform (evol x s) 0 (R:Int) true) :
    ∃ t, s-slabHistoryScale (j+1) ≤ t ∧ t < s-slabHistoryScale j ∧
      evol x t 0 = true := by
  let d := slabHistoryScale j
  let A := slabHistoryScale (j+1)
  have hd : d < A := slabHistoryScale_lt_succ j
  have hs : A ≤ s := Nat.le_trans fits (Nat.min_le_left _ _)
  have hR : A ≤ R := Nat.le_trans fits (Nat.min_le_right _ _)
  have hsum : A-d+d=A := Nat.sub_add_cancel (by omega)
  classical
  by_cases hit : ∃ t, s-A ≤ t ∧ t < s-d ∧ evol x t 0 = true
  · exact hit
  · have quiet : ∀ t, t < A-d → evol x (s-A+t) 0 = false := by
      intro t ht
      cases h : evol x (s-A+t) 0
      · rfl
      · exact (hit ⟨s-A+t, by omega, by omega, h⟩).elim
    have bounds := white_run_before_black_slab x (s-A) (A-d) d R quiet
      (by rwa [show s-A+(A-d)+d=s by omega]) (Nat.le_trans (slabRunWidth_le_age d) hR)
    rw [hsum] at bounds
    exact (Nat.lt_irrefl A bounds).elim

end Ruliology.CellularAutomata.Rule30SlabHistoryBands
