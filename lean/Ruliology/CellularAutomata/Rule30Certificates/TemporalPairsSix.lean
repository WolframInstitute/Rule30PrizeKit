module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsTables

/-! Four recurring temporal doublets in one column of every six. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace DoubletBand

open Rule30Jen Rule30Realization
open RepeatBand DoubletCertificate DoubletTables

/-- A short forbidden-colour assignment begins at `k` within the band.
Only the constrained cells must fit. The eastern padding evolves normally. -/
def Covers (w mask k : Nat) (c : Cert) : Prop :=
  k+c.constrained ≤ w ∧
    ∀ j : Fin c.constrained, mask.testBit (k+j.val) = c.mask.testBit j.val

instance (w mask k : Nat) (c : Cert) : Decidable (Covers w mask k c) := by
  unfold Covers; infer_instance

theorem covers_six : ∀ m : Fin 64, ∃ k : Fin 6, ∃ h : Fin 6,
    Covers 6 m.val k.val (cert h) := by decide +kernel

/-- Reading west first, 01001 is integer 18. -/
theorem covers_five : ∀ m : Fin 32, m.val ≠ 18 → ∃ k : Fin 5, ∃ h : Fin 6,
    Covers 5 m.val k.val (cert h) := by decide +kernel

theorem avoids_subword {f : Nat → Int → Bool} {w m k T : Nat} {i : Int} {c : Cert}
    (cover : Covers w m k c) (h : AvoidsMask f w i m T) :
    AvoidsMask f c.constrained (i+k) c.mask T := by
  obtain ⟨bound, bits⟩ := cover
  intro j t ht
  have atSite := h ⟨k+j.val,by omega⟩ t ht
  simpa only [show i+((k+j.val : Nat):Int) = i+k+j.val by omega, bits j] using atSite

/-- The central result applies to all starts with a leftmost black cell. -/
theorem all_four_in_six {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) :
    ∃ j : Fin 6, ∀ a b, CofinalPair (evol x) (i+j.val) a b := by
  apply all_four_of_exclusions
  intro m hm T no
  obtain ⟨k,h,cov⟩ := covers_six ⟨m,hm⟩
  exact (cert h).excludes (checked h) black white (i+k.val) T (avoids_subword cov no)

theorem only_five_mask {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) {m T : Nat} (hm : m<32)
    (no : AvoidsMask (evol x) 5 i m T) : m=18 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,h,cov⟩ := covers_five ⟨m,hm⟩ ne
  exact (cert h).excludes (checked h) black white (i+k.val) T (avoids_subword cov no)

/-- If the exceptional five-site assignment ever holds forever, each of its
sites repeats the opposite colour cofinally. In particular none alternates. -/
theorem opposite_repeats_in_five {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) {T : Nat}
    (tail : AvoidsMask (evol x) 5 i 18 T) (k : Fin 5) :
    CofinalPair (evol x) (i+k.val) (!(18 : Nat).testBit k.val) (!(18 : Nat).testBit k.val) := by
  let changed := fun j : Fin 5 => 18 ^^^ (2^j.val : Nat)
  have table : ∀ a : Fin 5, changed a < 32 ∧ changed a ≠ 18 ∧ ∀ b : Fin 5,
      (changed a).testBit b.val = (if b=a then !(18 : Nat).testBit b.val else (18 : Nat).testBit b.val) := by
    decide +kernel
  intro B
  apply Classical.byContradiction
  intro missing
  apply (table k).2.1
  apply only_five_mask black white i (table k).1 (T:=T+B)
  intro j t ht
  rw [(table k).2.2 j]
  by_cases eq : j=k
  · subst j; simp only [ite_true]
    exact fun pair => missing ⟨t,by omega,pair⟩
  · simpa [eq] using tail j t (by omega)

/-- The same fixed singleton column has black-first restarts breaking at
depth one (11) and at depth two (100), each after every cutoff. -/
theorem both_break_depths_in_six (i : Int) : ∃ j : Fin 6,
    CofinalPair cell (i+j.val) true true ∧
    CofinalTriple cell (i+j.val) true false false := by
  obtain ⟨j,h⟩ := all_four_in_six (x:=seed) (lo:=0) rfl
    (fun p hp => by simp [seed]; omega) i
  have hs (a b : Bool) : CofinalPair cell (i+j.val) a b := by
    simpa only [CofinalPair,evol_seed] using h a b
  exact ⟨j,hs true true,(run_ends_of_doubles (fun b => hs b b) false).1⟩

end DoubletBand

end Ruliology.CellularAutomata.Rule30TemporalPairs
