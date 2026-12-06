module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenWireRate

/-! Moving the initial black edge away from the observed interface. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenLogWindow
open Rule30DrivenWindow
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30DrivenWindow.Carpet (History West Window)

/-- A black site with only white sites strictly to its west. -/
def LeftmostAt (h : History) (t : Nat) (z : Int) : Prop :=
  h t z = true ∧ ∀ i, i < z → h t i = false

private theorem recover_west {h : History} (west : West h)
    (t : Nat) (i : Int) (hi : i ≤ 0) :
    h t (i-1) = xor (h (t+1) i) (h t i || h t (i+1)) := by
  rw [west t i hi]
  simp [rule]

/-- Each step west preserves the observed period at the cost of one tick
from the right endpoint. Both columns refer to the same shortened window. -/
private theorem shift_pair {h : History} (west : West h) {a b p : Nat}
    (centre : Window h 0 a b p) (east : Window h 1 a b p) (d : Nat) :
    Window h (-(d:Int)) a (b-d) p ∧ Window h (1-(d:Int)) a (b-d) p := by
  induction d with
  | zero => simpa using And.intro centre east
  | succ d ih =>
    let i : Int := -(d:Int)
    have right : i+1 = 1-(d:Int) := by dsimp [i]; omega
    have here : i ≤ 0 := by dsimp [i]; omega
    constructor
    · intro t ht ht'
      rw [show (-((d+1:Nat):Int)) = i-1 by dsimp [i]; omega]
      rw [recover_west west (t+p) i here, recover_west west t i here,
        show t+p+1 = (t+1)+p by omega, ih.1 (t+1) (by omega) (by omega),
        ih.1 t ht (by omega), right, ih.2 t ht (by omega)]
    · intro t ht ht'
      rw [show 1-((d+1:Nat):Int) = -(d:Int) by omega]
      exact ih.1 t ht (by omega)

/-- Turn the masked pair into two periodic columns at the initial left edge. -/
private theorem shift_to_edge {h : History} (west : West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d:Int))) {p a b : Nat} (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b →
      (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) :
    ∃ f : History, West f ∧ (∀ i ≤ (0:Int), f 0 i = decide (i=0)) ∧
      Window f 1 a (b-d) p ∧ Window f 0 a (b-d) p := by
  let g : History := fun t i => if i ≤ 0 then h t i else h t 0 || h t 1
  have gw : West g := by
    intro t i hi
    by_cases hz : i = 0
    · subst i; simp [g, west t 0 (by decide), rule]
    · have hr : i+1 ≤ 0 := by omega
      have hl : i-1 ≤ 0 := by omega
      simpa [g, hi, hl, hr] using west t i hi
  obtain ⟨c,e⟩ := shift_pair gw (by simpa [g,Carpet.Window] using centre)
    (by simpa [g,Carpet.Window] using mask) d
  let f : History := fun t i => g t (i-d)
  have fw : West f := by
    intro t i hi
    simpa only [f, show i-1-d=i-d-1 by omega, show i+1-d=i-d+1 by omega] using
      gw t (i-d) (by omega)
  have fs (i : Int) (hi : i ≤ 0) : f 0 i = decide (i = 0) := by
    dsimp [f,g]
    simp only [ite_eq_left (show i-d ≤ 0 by omega)]
    by_cases eq : i = 0
    · simpa [eq] using edge.1
    · simpa [eq] using edge.2 (i-d) (by omega)
  exact ⟨f,fw,fs,by simpa only [f,Window] using e,by simpa [f,Window] using c⟩

/-- The initial black edge may be d sites west of the observed interface.
The translated window loses d ticks on the right. -/
theorem leftmost_masked_window_at {h : History} (west : West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d:Int))) {p M a b : Nat} (hp : 0 < p)
    (old : WindowLog.deadline p (M+d) ≤ a) (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b →
      (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) : b+M < 2*a := by
  obtain ⟨f,fw,fs,e,c⟩ := shift_to_edge west edge centre mask
  have bound := WindowLog.window_at fw fs hp old e c
  omega

/-- Logarithmic deficit for an arbitrary black left edge in the west and
arbitrary initial data and subsequent dynamics east of the interface. -/
theorem leftmost_masked_margin_log_three {h : History} (west : West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d:Int))) {p a b : Nat} (hp : 0 < p)
    (large : 2^((WireLog.base p).log2+1) ≤ a) (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b →
      (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) :
    b + 3*a.log2 < 2*a + 3*((WireLog.base p).log2+2) + d := by
  obtain ⟨f,fw,fs,e,c⟩ := shift_to_edge west edge centre mask
  have bound := WireLog.masked_margin_log_three fw fs hp large c (fun t lo hi => by
    rw [c t lo hi,e t lo hi])
  omega

/-- The same west can be observed after any restart time T at which a
leftmost black site is present in it. Age and endpoint shift together. -/
theorem restarted_masked_window_at {h : History} (west : West h) {T d : Nat}
    (edge : LeftmostAt h T (-(d:Int))) {p M a b : Nat} (hp : 0 < p)
    (old : T+WindowLog.deadline p (M+d) ≤ a) (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b →
      (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) : b+M+T < 2*a := by
  let f : History := fun t i => h (T+t) i
  have fw : West f := by
    intro t i hi
    simpa [f,Nat.add_assoc] using west (T+t) i hi
  have fe : LeftmostAt f 0 (-(d:Int)) := by simpa [LeftmostAt,f] using edge
  have bound := leftmost_masked_window_at fw fe (M:=M) (a:=a-T) (b:=b-T) hp (by omega)
    (fun t lo hi => by simpa only [f,← Nat.add_assoc] using centre (T+t) (by omega) (by omega))
    (fun t lo hi => by simpa only [f,← Nat.add_assoc] using mask (T+t) (by omega) (by omega))
  omega

end Ruliology.CellularAutomata.Rule30DrivenLogWindow
