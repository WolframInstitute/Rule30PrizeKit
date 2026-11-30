module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsStrip
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsRepeats
public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-! A short coloured strip may force its first two columns to be periodic.
The rank decreases between components. On equal-rank edges the two cells
read a fixed pair word, advancing one phase per tick. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace DoubletCertificate

open Rule30Jen Rule30Realization Rule30StripCertificates
open GenericStrip RepeatBand

structure Cert where
  width : Nat
  constrained : Nat
  mask : Nat
  rank : List Nat
  phase : List Nat
  pairs : List Nat
  deriving Repr

def Cert.admits (c : Cert) (r s : Nat) : Prop :=
  ∀ j : Fin c.constrained,
    ¬(r.testBit j.val = c.mask.testBit j.val ∧ s.testBit j.val = c.mask.testBit j.val)

def Cert.label (c : Cert) (r : Nat) := c.phase.getD r 0
def Cert.height (c : Cert) (r : Nat) := c.rank.getD r 0

def Cert.check (c : Cert) : Prop :=
  2 ≤ c.width ∧ c.constrained ≤ c.width ∧ 0 < c.pairs.length ∧
  ∀ r : Fin (2^c.width), ∀ a z : Bool,
    let s := stripStep c.width a z r.val
    c.admits r.val s →
    c.height s ≤ c.height r.val ∧
    (c.height s = c.height r.val →
      c.label r.val < c.pairs.length ∧
      c.label s = (c.label r.val+1) % c.pairs.length ∧
      ∀ j : Fin 2, r.val.testBit j.val = (c.pairs.getD (c.label r.val) 0).testBit j.val)

instance (c : Cert) (r s : Nat) : Decidable (c.admits r s) := by
  unfold Cert.admits; infer_instance

instance (c : Cert) : Decidable c.check := by
  unfold Cert.check; infer_instance

theorem Cert.excludes (c : Cert) (checked : c.check) {x : Int → Bool} {lo : Int}
    (black : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ¬AvoidsMask (evol x) c.constrained i c.mask T := by
  rintro avoid
  obtain ⟨wide, fits, pos, certify⟩ := checked
  let q := fun t => (row x c.width t i).val
  have good (t : Nat) (ht : T≤t) : c.admits (q t) (q (t+1)) := by
    intro j
    simpa [q,row_bit x c.width t i j.val (by omega : j.val<c.width),
      row_bit x c.width (t+1) i j.val (by omega : j.val<c.width)] using avoid j t ht
  have step (t : Nat) (ht : T≤t) := certify (row x c.width t i)
      (evol x t (i-1)) (evol x t (i+c.width))
  simp only [← row_step] at step
  have mono (t : Nat) (ht : T≤t) := (step t ht (good t ht)).1
  obtain ⟨N,hN,stable⟩ := antitone_eventually_const (fun t => c.height (q t)) T mono
  have lab (t : Nat) (ht : N≤t) :=
    (step t (by omega) (good t (by omega))).2 ((stable (t+1) (by omega)).trans (stable t ht).symm)
  let p := c.pairs.length
  have advance (t : Nat) (ht : N≤t) (k : Nat) :
      c.label (q (t+k)) = (c.label (q t)+k)%p := by
    induction k with
    | zero => simpa [p] using (Nat.mod_eq_of_lt (lab t ht).1).symm
    | succ k ih =>
      change c.label (q (t+k+1)) = (c.label (q t)+k+1)%p
      rw [(lab (t+k) (by omega)).2.1,ih]
      exact Nat.mod_add_mod _ _ _
  have periodic (j : Fin 2) : EventuallyPeriodic (fun t => evol x t (i+j.val)) := by
    refine ⟨N,p,pos,fun t ht => ?_⟩
    have closed : c.label (q (t+p))=c.label (q t) := by
      rw [advance t ht p,Nat.add_mod_right,Nat.mod_eq_of_lt (lab t ht).1]
    have a := (lab t ht).2.2 j
    have b := (lab (t+p) (by omega)).2.2 j
    change (q (t+p)).testBit j.val = (c.pairs.getD (c.label (q (t+p))) 0).testBit j.val at b
    rw [closed] at b
    simpa only [q,row_bit x c.width _ i j.val (by omega : j.val<c.width)] using b.trans a.symm
  exact Rule30FiniteConfigs.not_adjacent black white i
    (by simpa using periodic 0) (by simpa using periodic 1)

end DoubletCertificate

end Ruliology.CellularAutomata.Rule30TemporalPairs
