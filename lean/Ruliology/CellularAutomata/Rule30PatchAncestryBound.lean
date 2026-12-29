module

public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30DistinctionHorizons

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! A quantitative genuine-origin guard for local patches.
Uses the actual finite-span ancestry and eastern distinction laws,
not a new finite scan. -/
namespace Ruliology.CellularAutomata.Rule30PatchAncestryBound
open Rule30Realization (evol seed evol_seed)
open Rule30Jen (cell cell_eq_false_of_lt cell_left_edge)
open Rule30FiniteRoots
open Rule30DistinctionHorizons
open Rule30ZeroBoundaryBarriers (evol_restart c7 c7_center)
set_option maxHeartbeats 1000000

theorem singleton_span (a:Nat):Span (cell a) (-(a:Int)) (a:Int):=by
  refine ⟨by omega,cell_left_edge a,?_,cell_eq_false_of_lt a,?_⟩
  · exact Rule30Diagonals.R_zero a
  · exact Rule30Diagonals.cell_eq_false_of_gt a

/-- Finite rightmost discrepancy existence, with a prescribed lower bound. -/
private theorem rightmost_or_agree (x y:Int→Bool) (hi:Int)
    (out:∀p>hi,x p=y p):∀(n:Nat) (lo:Int),hi-lo≤(n:Int)→
      (∀p≥lo,x p=y p) ∨ ∃r≥lo,r≤hi ∧ HasRightmostDistinction x y r
  | 0,lo,h=>by
    by_cases C:hi<lo
    · exact Or.inl (fun p hp=>out p (by omega))
    · have E:lo=hi:=by omega
      subst lo
      by_cases D:x hi=y hi
      · refine Or.inl (fun p hp=>?_ )
        by_cases P:p=hi
        · simpa [P] using D
        · exact out p (by omega)
      · exact Or.inr ⟨hi,by omega,by omega,D,out⟩
  | n+1,lo,h=>by
    by_cases C:hi<lo
    · exact Or.inl (fun p hp=>out p (by omega))
    · obtain A|⟨r,hr,hR,D⟩:=rightmost_or_agree x y hi out n (lo+1) (by omega)
      · by_cases E:x lo=y lo
        · refine Or.inl (fun p hp=>?_ )
          by_cases P:p=lo
          · simpa [P] using E
          · exact A p (by omega)
        · exact Or.inr ⟨lo,by omega,by omega,E,fun p hp=>A p (by omega)⟩
      · exact Or.inr ⟨r,by omega,hR,D⟩

/-- A nontrivial modification confined west of K in an age-a row
with the real endpoints ±a cannot have a finite ancestor deeper
than floor((a+K-1)/2). This uses the genuine singleton comparison. -/
theorem patch_depth_bound (a s:Nat) (K:Int) (y x:Int→Bool)
    (hy:Span y (-(a:Int)) (a:Int)) (hx:FiniteNonzero x)
    (he:evol x s=y) (neq:y≠cell a) (out:∀p>K,y p=cell a p):
    2*(s:Int)+1≤(a:Int)+K:=by
  obtain ⟨lo,hi,hspan⟩:=hx
  obtain ⟨el,er⟩:=ancestor_endpoints hspan hy he
  have B:=hspan.ordered
  have hs:s≤a:=by omega
  let b:=a-s
  have L:lo= -(b:Int):=by dsimp [b];omega
  have R:hi=(b:Int):=by dsimp [b];omega
  have htrue:=singleton_span b
  have exterior:∀p>(b:Int),x p=cell b p:=by
    intro p hp
    rw [hspan.right_white p (by omega),htrue.right_white p hp]
  obtain agree|⟨r,hr,hR,D⟩:=rightmost_or_agree x (cell b) (b:Int) exterior (2*b) (-(b:Int)) (by omega)
  · exfalso
    have X:x=cell b:=by
      funext p
      by_cases P:-(b:Int)≤p
      · exact agree p P
      · rw [hspan.left_white p (by omega),htrue.left_white p (by omega)]
    apply neq
    rw [←he,X,←show evol seed b=cell b from funext (evol_seed b)]
    funext p
    rw [evol_restart seed b s p,show b+s=a by dsimp [b];omega,evol_seed]
  · have strict:-(b:Int)<r:=by
      by_cases E:r= -(b:Int)
      · rw [E,←L] at D
        exact False.elim (D.1 (by rw [hspan.left_black,L,htrue.left_black]))
      · omega
    have H:=((relational_distinction_and_east_horizon_invariance x (cell b)).2.1 r D s).2
    have P:r+(s:Int)≤K:=by
      by_cases C:r+(s:Int)≤K
      · exact C
      · exfalso
        have E:=out (r+s) (by omega)
        have V:evol (cell b) s (r+s)=cell a (r+s):=by
          rw [←show evol seed b=cell b from funext (evol_seed b),evol_restart seed b s,
            show b+s=a by dsimp [b];omega,evol_seed]
        unfold distinction at H
        rw [he,V,E,Bool.xor_self] at H
        contradiction
    dsimp [b] at *
    omega

/-- A direct uniqueness guard for a proposed age-a row. A sufficiently
deep finite ancestor and agreement east of K already force the
entire original singleton row. -/
theorem deep_ancestry_rigid (a s:Nat) (K:Int) (y x:Int→Bool)
    (hy:Span y (-(a:Int)) (a:Int)) (hx:FiniteNonzero x)
    (he:evol x s=y) (out:∀p>K,y p=cell a p)
    (deep:(a:Int)+K<2*(s:Int)+1):y=cell a:=by
  by_cases E:y=cell a
  · exact E
  · exact False.elim (Int.not_lt_of_ge (patch_depth_bound a s K y x hy hx he E out) deep)

end Ruliology.CellularAutomata.Rule30PatchAncestryBound
