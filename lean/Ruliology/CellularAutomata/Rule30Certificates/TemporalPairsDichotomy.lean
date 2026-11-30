module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsSixDeadline
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsCore

/-! If a five-site band omits a recurrent pair at each site, two of
its four western columns eventually repeat together with lag 45. This
implication uses no restriction on the initial configuration. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace FiveColumnDichotomy

open Rule30Jen Rule30Realization
open GenericStrip RepeatBand DoubletCertificate DoubletTables

def PairLag (x : Int → Bool) (i : Int) (p : Nat) :=
  ∃ T, ∀ t, T≤t → ∀ j : Fin 2, evol x (t+p) (i+j.val)=evol x t (i+j.val)

private theorem short_lag (c : Cert) (checked : c.check) (divides : 45%c.pairs.length=0)
    {x : Int → Bool} {i : Int} {T : Nat} (avoid : AvoidsMask (evol x) c.constrained i c.mask T) :
    PairLag x i 45 := by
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
  obtain ⟨N,hN,stable⟩ := Rule30StripCertificates.antitone_eventually_const (fun t => c.height (q t)) T mono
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
  refine ⟨N,fun t ht j => ?_⟩
  have closed : c.label (q (t+45))=c.label (q t) := by
    rw [advance t ht 45,Nat.add_mod]
    change 45 % p = 0 at divides
    rw [divides,Nat.add_zero,Nat.mod_eq_of_lt (lab t ht).1,Nat.mod_eq_of_lt (lab t ht).1]
  have a := (lab t ht).2.2 j
  have b := (lab (t+45) (by omega)).2.2 j
  change (q (t+45)).testBit j.val = (c.pairs.getD (c.label (q (t+45))) 0).testBit j.val at b
  rw [closed] at b
  simpa only [q,row_bit x c.width _ i _ (by omega : j.val<c.width)] using b.trans a.symm

private theorem long_lag {x i T} (ban : AvoidsMask (evol x) 5 i 18 T) : PairLag x i 45 := by
  refine ⟨T+32,fun t lo j => ?_⟩
  let N := t+77
  have valid : PairCore.Avoid x i T (T+N) := fun s l _ k => ban k s l
  obtain ⟨p,hp,agree⟩ := PairCore.interior_period (by dsimp [N]; omega) valid
  have repeated (k : Nat) (hi : t+k*p+32≤T+N) :
      evol x (t+k*p) (i+j.val)=evol x t (i+j.val) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul] at hi ⊢
      rw [show t+(k*p+p)=t+k*p+p by omega,← agree (t+k*p) (by omega) (by omega) j]
      exact ih (by omega)
  rcases hp with rfl|rfl
  · exact repeated 9 (by dsimp [N]; omega)
  · exact repeated 5 (by dsimp [N]; omega)

/-- Only the three indicated pairs and a single lag need to be excluded
for complete cofinal vocabulary, even on unrestricted whole-line rows. -/
theorem five_or_lag (x : Int → Bool) (i : Int) :
    (∃ j : Fin 5, ∀ a b, CofinalPair (evol x) (i+j.val) a b) ∨
    ∃ k : Fin 3, PairLag x (i+k.val) 45 := by
  classical
  by_cases has : ∃ k : Fin 3, PairLag x (i+k.val) 45
  · exact Or.inr has
  left
  apply all_four_of_exclusions
  intro m hm T ban
  by_cases exception : m=18
  · subst m; exact has ⟨0,by simpa using long_lag ban⟩
  · obtain ⟨k,h,cover⟩ := DoubletBand.covers_five ⟨m,hm⟩ exception
    have wide := (DoubletBand.table_bounds h).1
    have fits := cover.1
    have divs : ∀ h : Fin 6, 45%(cert h).pairs.length=0 := by decide
    exact has ⟨⟨k.val,by omega⟩,short_lag _ (checked h) (divs h) (DoubletBand.avoids_subword cover ban)⟩

end FiveColumnDichotomy

end Ruliology.CellularAutomata.Rule30TemporalPairs
