module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeCutoffs
import all Ruliology.CellularAutomata.Rule30MassCounterexamples

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenSpacedSpike


/-! Uniform failure bounds for whole cylinders of tails attached to the
    seven-spaced reference of AIOvernight. The recurrence and prefix comparison
    use Galindo's Rule30MassCounterexamples. -/

namespace SevenSpikeWindows

open Ruliology.CellularAutomata
open Rule30MassCounterexamples Rule30PeriodTwoMass SevenSpacedCutoffs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def test (pin : Bool) (n x i : Nat) :=
  if pin then localPin n x i else localG n x i

def physical (pin : Bool) (x t : Nat) :=
  if pin then pinned x t else gstep (tr x) t

private theorem local_sound (pin : Bool) (n q w i : Nat) (hn : 3 ≤ n) (hi : i < w) :
    physical pin (Suffix.row n q) (cut n + i) = test pin n (window n q w) i := by
  cases pin
  · exact localG_sound _ _ _ _ hn hi
  · exact localPin_sound _ _ _ _ hn hi

def hasBad (pin : Bool) (n x w : Nat) :=
  (List.range w).any (fun i => !(test pin n x i))

private theorem hasBad_shift (pin : Bool) (n q w m : Nat) (hn : 3 ≤ n)
    (ht : (7*m)%28=0) (hr : (7*m)%8=0) (ret : strip q w (7*m)=strip q w 0) :
    hasBad pin (n+m) (window (n+m) q w) w = hasBad pin n (window n q w) w := by
  obtain ⟨hp,hg⟩ := local_period n q w m hn ht hr ret
  cases pin <;> simp only [hasBad,test,Bool.false_eq_true,ite_false,ite_true,hg,hp]

def table (pin : Bool) (q w m : Nat) :=
  (List.range m).all (fun r => hasBad pin (3+r) (window (3+r) q w) w)

def seven (w t x : Nat) : Nat → Nat
  | 0 => x
  | u+1 => advance w (t+u) (seven w t x u)

private theorem seven_eq (q w t u : Nat) :
    seven w t (strip q w t) u = strip q w (t+u) := by
  induction u with
  | zero => rfl
  | succ u ih => rw [seven,ih]; rfl

def walk (pin : Bool) (w : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | m+1, n, x =>
    hasBad pin n (enc (ether (join n)) 16 ||| ((x >>> 2) <<< 16)) w &&
      walk pin w m (n+1) (seven w (join n) x 7)

private theorem walk_sound (pin : Bool) (q w len n : Nat) (hn : 3≤n)
    (ok : walk pin w len n (strip q w (join n)) = true) :
    ∀ i, i<len → hasBad pin (n+i) (window (n+i) q w) w = true := by
  induction len generalizing n with
  | zero => omega
  | succ m ih =>
    obtain ⟨here,more⟩ := Bool.and_eq_true_iff.mp ok
    intro i hi
    cases i with
    | zero => exact here
    | succ i =>
      have atNext : join (n+1)=join n+7 := by unfold join cut; omega
      rw [seven_eq,←atNext] at more
      simpa only [show n+(i+1)=(n+1)+i by omega] using ih (n+1) (by omega) more i (by omega)

def check (pin : Bool) (q w m : Nat) :=
  walk pin w m 3 (strip q w (join 3))

private theorem table_of_check (pin : Bool) (q w m : Nat) (ok : check pin q w m=true) :
    table pin q w m=true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact walk_sound pin q w m 3 (by decide) ok r (List.mem_range.mp hr)

/-- The table is one full period of seed lengths. A return of the strip
    makes the same defect exist for all larger lengths. -/
theorem window_deadline (pin : Bool) (q w m : Nat) (hm : 0 < m)
    (ht : (7*m)%28=0) (hr : (7*m)%8=0) (ret : strip q w (7*m)=strip q w 0)
    (ok : table pin q w m = true) (n : Nat) (hn : 3 ≤ n) :
    ∃ i, i < w ∧ physical pin (Suffix.row n q) (cut n+i) = false := by
  have good (s : Nat) (hs : 3 ≤ s) : hasBad pin s (window s q w) w = true := by
    induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases small : s < 3+m
      · obtain ⟨r, rfl⟩ : ∃ r, s=3+r := ⟨s-3, by omega⟩
        exact List.all_eq_true.mp ok _ (List.mem_range.mpr (by omega))
      · have eq := hasBad_shift pin (s-m) q w m (by omega) ht hr ret
        rw [show s-m+m=s by omega] at eq
        rw [eq]
        exact ih (s-m) (by omega) (by omega)
  obtain ⟨i,mem,fails⟩ := List.any_eq_true.mp (good n hn)
  have hi := List.mem_range.mp mem
  refine ⟨i,hi,?_⟩
  rw [local_sound pin n q w i hn hi]
  simpa using fails

/-- An arbitrary finite tail may replace the certified one once the low w
    suffix bits agree. The whole wall cone through the deadline agrees. -/
theorem cylinder (pin : Bool) (n a b w i : Nat) (hn : 0 < n) (hi : i < w)
    (same : a % 2^w = b % 2^w) :
    physical pin (Suffix.row n a) (cut n+i) = physical pin (Suffix.row n b) (cut n+i) := by
  have pre (j : Nat) (hj : j < cut n+w) :
      Suffix.read (Suffix.row n a) 0 j = Suffix.read (Suffix.row n b) 0 j := by
    change (Suffix.row n a).testBit j = (Suffix.row n b).testBit j
    by_cases h : j < cut n
    · rw [Suffix.row_before _ _ _ h,Suffix.row_before _ _ _ h]
    · obtain ⟨d,rfl⟩ : ∃ d, j = cut n+d := ⟨j-cut n, by omega⟩
      rw [Suffix.row_after _ _ _ hn,Suffix.row_after _ _ _ hn]
      have bits := congrArg (fun z : Nat => z.testBit d) same
      simpa [Nat.testBit_mod_two_pow, show d<w by omega] using bits
  have reads (t : Nat) (ht : t < cut n+w) :
      tr (Suffix.row n a) t = tr (Suffix.row n b) t := by
    simpa only [Nat.zero_add,tr,Suffix.read] using Suffix.propagate _ _ 0 0 _ pre t 0 (by omega)
  simp only [physical,pinned,gstep,reads 0 (by unfold cut; omega),reads _ (by omega : cut n+i<cut n+w),
    reads _ (by omega : cut n+i-2<cut n+w)]

theorem cylinder_deadline (pin : Bool) (q w m : Nat) (hm : 0 < m)
    (ht : (7*m)%28=0) (hr : (7*m)%8=0) (ret : strip q w (7*m)=strip q w 0)
    (ok : table pin q w m = true) (n tail : Nat) (hn : 3 ≤ n) (same : tail % 2^w=q%2^w) :
    ∃ i, i < w ∧ physical pin (Suffix.row n tail) (cut n+i) = false := by
  obtain ⟨i,hi,bad⟩ := window_deadline pin q w m hm ht hr ret ok n hn
  exact ⟨i,hi,(cylinder pin n tail q w i (by omega) hi same).trans bad⟩

theorem all_positive (pin : Bool) (q w m : Nat) (hm : 0 < m)
    (ht : (7*m)%28=0) (hr : (7*m)%8=0) (ret : strip q w (7*m)=strip q w 0)
    (ok : check pin q w m = true)
    (small : ∀ r : Fin 2, ∃ i : Fin w,
      physical pin (Suffix.row (r.val+1) q) (cut (r.val+1)+i.val)=false)
    (n tail : Nat) (hn : 0<n) (same : tail % 2^w=q%2^w) :
    ∃ i, i<w ∧ physical pin (Suffix.row n tail) (cut n+i)=false := by
  by_cases large : 3≤n
  · exact cylinder_deadline pin q w m hm ht hr ret (table_of_check _ _ _ _ ok) n tail large same
  · have eq : n-1+1=n := by omega
    obtain ⟨i,bad⟩ := small ⟨n-1,by omega⟩
    change physical pin (Suffix.row (n-1+1) q) (cut (n-1+1)+i.val)=false at bad
    rw [eq] at bad
    exact ⟨i.val,i.isLt,(cylinder pin n tail q w i.val hn i.isLt same).trans bad⟩

/-- Low suffix bits 0,1 suffice for prompt G failure at every width. -/
theorem second_bit (n q : Nat) (hn : 0 < n) (hq : q%4=2) :
    ∃ i, i < 2 ∧ gstep (tr (Suffix.row n q)) (cut n+i) = false :=
  all_positive false 2 2 8 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n q hn hq

/-- Every finite tail with twenty initial white bits fails its pinned test at
    some tick at most 19 after the first omitted reference spike. -/
theorem twenty_white (n q : Nat) (hn : 0 < n) (hq : q%2^20=0) :
    ∃ i, i < 20 ∧ pinned (Suffix.row n q) (cut n+i) = false :=
  all_positive true 0 20 1024 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n q hn hq

/-- Eighteen low white bits suffice for the full G deadline of 17. -/
theorem eighteen_white (n q : Nat) (hn : 0 < n) (hq : q%2^18=0) :
    ∃ i, i < 18 ∧ gstep (tr (Suffix.row n q)) (cut n+i) = false :=
  all_positive false 0 18 1024 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n q hn hq

/-- In particular every placement at depth at least twenty obeys both
    ordinary deadlines, independently of the seed length and the placement. -/
theorem far_spikes (n k : Nat) (hn : 0<n) (hk : 20≤k) :
    (∃ i, i<20 ∧ pinned (Suffix.row n (2^k)) (cut n+i)=false) ∧
    (∃ i, i<18 ∧ gstep (tr (Suffix.row n (2^k))) (cut n+i)=false) :=
  ⟨twenty_white n _ hn (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)),
   eighteen_white n _ hn (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega)))⟩

/-- An isolated third suffix bit, followed by white cells through bit 11,
    has a pin failure within eleven ticks, for every seed length. -/
theorem third_bit (n q : Nat) (hn : 0 < n) (hq : q%2^12=4) :
    ∃ i, i < 12 ∧ pinned (Suffix.row n q) (cut n+i) = false :=
  all_positive true 4 12 128 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n q hn hq

end SevenSpikeWindows

end Ruliology.CellularAutomata.Rule30SevenSpacedSpike
