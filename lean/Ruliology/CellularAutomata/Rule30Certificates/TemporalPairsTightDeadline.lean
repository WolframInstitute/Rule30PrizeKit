module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsSixDeadline

/-! Each of the six short masks has just one height at which an admitted
edge can keep its rank. A long finite path therefore has one central
constant-rank interval, irrespective of how many rank losses can occur. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace DoubletBand

open Rule30Jen Rule30Realization
open Rule30StripCertificates (stripStep)
open GenericStrip DoubletCertificate DoubletTables

private def oneLevel (c : Cert) (level : Nat) : Prop :=
  ∀ r : Fin (2^c.width), ∀ a z : Bool,
    let s := stripStep c.width a z r.val
    c.admits r.val s → c.height s = c.height r.val → c.height r.val = level

private instance (c : Cert) (level : Nat) : Decidable (oneLevel c level) := by
  unfold oneLevel
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem levels : ∀ h : Fin 6, ∃ level : Fin 6, oneLevel (cert h) level.val := by decide +kernel

private theorem bounds : ∀ h : Fin 6, 3≤(cert h).constrained ∧
    (cert h).pairs.length≤5 ∧ ∀ r : Fin (2^(cert h).width), (cert h).height r.val≤5 := by decide +kernel

private theorem equal_in_six {f : Nat → Nat} {a : Nat} (initial : f a≤5)
    (mono : ∀ s, a≤s → s<a+6 → f (s+1)≤f s) :
    ∃ t, a≤t ∧ t≤a+5 ∧ f (t+1)=f t := by
  apply Classical.byContradiction
  intro none
  have bound (k : Nat) (hk : k≤6) : f (a+k)+k≤5 := by
    induction k with
    | zero => exact initial
    | succ k ih =>
      have dec := mono (a+k) (by omega) (by omega)
      have ne : f (a+k+1)≠f (a+k) := fun eq => none ⟨a+k,by omega,by omega,eq⟩
      have prev := ih (by omega)
      change f (a+k+1)+(k+1)≤5
      omega
  have contradiction := bound 6 (Nat.le_refl _)
  omega

/-- Exclusive endpoint for the six-site search, measured in possible
starting ticks of a doublet. The largest possible submask offset is three. -/
def tightDeadline (i : Int) (T : Nat) : Nat :=
  2 * max (T+5) (i.natAbs+3) + (i.natAbs+3) + 18

theorem template_hit_evol {x : Int → Bool} {lo : Int}
    (black : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (h : Fin 6) (T J : Nat) (i : Int)
    (west : -(J:Int)≤i-lo) (east : i-lo≤(J:Int)) :
    ∃ (t : Nat) (j : Fin (cert h).constrained), T≤t ∧ t<2*max (T+5) J+J+18 ∧
      evol x t (i+j.val)=(cert h).mask.testBit j.val ∧
      evol x (t+1) (i+j.val)=(cert h).mask.testBit j.val := by
  classical
  let c := cert h
  let A := max (T+5) J
  let B := 2*A+J+12
  let f := fun t => c.height (stateFor x c i t)
  obtain ⟨level,one⟩ := levels h
  obtain ⟨_,period,maxHeight⟩ := bounds h
  obtain ⟨_,fits,_,certificate⟩ := checked h
  have tA : T+5≤A := Nat.le_max_left ..
  have jA : J≤A := Nat.le_max_right ..
  have aB : A≤B := by dsimp [B]; omega
  apply Classical.byContradiction
  intro miss
  have avoid (t : Nat) (lo : T≤t) (hi : t<B+6) (j : Fin c.constrained) :
      ¬(evol x t (i+j.val)=c.mask.testBit j.val ∧ evol x (t+1) (i+j.val)=c.mask.testBit j.val) :=
    fun p => miss ⟨t,j,lo,by change t<2*A+J+18; dsimp [B] at hi; omega,p⟩
  have good (t : Nat) (lo : T≤t) (hi : t<B+6) :
      c.admits (stateFor x c i t) (stateFor x c i (t+1)) := by
    intro j
    have valid : j.val<c.width := Nat.lt_of_lt_of_le j.isLt fits
    simpa only [stateFor,row_bit x c.width _ i j.val valid] using avoid t lo hi j
  have mono (t : Nat) (lo : T≤t) (hi : t<B+6) : f (t+1)≤f t := by
    have accepted := good t lo hi
    unfold stateFor at accepted
    rw [row_step] at accepted
    change c.height (row x c.width (t+1) i).val ≤ c.height (row x c.width t i).val
    rw [row_step]
    exact (certificate (row x c.width t i) _ _ accepted).1
  have common (t : Nat) (lo : T≤t) (hi : t<B+6) (eq : f (t+1)=f t) : f t=level.val := by
    have accepted := good t lo hi
    unfold stateFor at accepted
    rw [row_step] at accepted
    change c.height (row x c.width (t+1) i).val = c.height (row x c.width t i).val at eq
    rw [row_step] at eq
    exact one (row x c.width t i) _ _ accepted eq
  obtain ⟨u,hu,early,eu⟩ := equal_in_six (a:=T) (f:=f) (maxHeight (row x c.width T i))
    (fun t lo hi => mono t lo (by omega))
  obtain ⟨v,hv,late,ev⟩ := equal_in_six (a:=B) (f:=f) (maxHeight (row x c.width B i))
    (fun t lo hi => mono t (by omega) hi)
  have first := common u hu (by omega) eu
  have last := common v (by omega) (by omega) ev
  have upper := between (f:=f) mono hu (by omega : u≤A) (by omega)
  have lower := between (f:=f) mono (by omega) (hv : B≤v) (by omega)
  have drop : f B < f A := c.drop_evol (checked h) black white period west east jA
    (fun t lo hi j => avoid t (by omega) (by dsimp [B] at *; omega) j)
  omega

/-- Some one site in these six exhibits both colours in the same finite
interval. The choice of site need not persist between different onsets. -/
theorem both_colours_before_left_edge {x : Int → Bool} {lo : Int}
    (black : x lo=true) (white : ∀ p : Int, p<lo → x p=false) (i : Int) (T : Nat) : ∃ j : Fin 6,
    ∀ b : Bool, ∃ t, T≤t ∧ t<tightDeadline (i-lo) T ∧
      evol x t (i+j.val)=b ∧ evol x (t+1) (i+j.val)=b := by
  apply both_colours_before_of_history_mask_hits
  intro k h room
  have minWidth := (bounds h).1
  have shift : i + (k.val : Int) - lo = (i-lo)+k.val := by omega
  apply template_hit_evol black white h T ((i-lo).natAbs+3) (i+k.val)
  · rw [shift]; generalize (i-lo)=d; cases d <;> simp_all [Int.natAbs] <;> omega
  · rw [shift]; generalize (i-lo)=d; cases d <;> simp_all [Int.natAbs] <;> omega

theorem both_colours_before_tight (i : Int) (T : Nat) : ∃ j : Fin 6,
    ∀ b : Bool, ∃ t, T≤t ∧ t<tightDeadline i T ∧
      cell t (i+j.val)=b ∧ cell (t+1) (i+j.val)=b := by
  simpa only [Int.sub_zero,evol_seed] using both_colours_before_left_edge
    (x:=seed) (lo:=0) rfl (fun p hp => by simp [seed]; omega) i T

end DoubletBand

end Ruliology.CellularAutomata.Rule30TemporalPairs
