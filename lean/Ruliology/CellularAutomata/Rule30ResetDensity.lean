module

public import Ruliology.CellularAutomata.Rule30Certificates.ResetDensity

/-!
# How often short inverse resets occur on the singleton's 2-adic phases

Every right diagonal has pure power-of-two period. The compatible residues of an
age thus determine its view at every depth. The theorem `outside_countable_family`
bounds the number of dates eventually avoiding both 010 and 011110 on every
interval of every phase outside an explicitly countable family. Integrating the
bound against uniform phase and letting the interval length tend to infinity
gives an exceptional measure of at most 2/7.

The formal bound is pointwise. It applies also to arbitrary streams with no
eventually periodic tails via `count_bound`. Ordinary finite rows themselves have
white tails, so the pointwise theorem does not apply directly at integer phases.
The ordinary-age density statement uses finite periodic windows as explained
in the accompanying essay. There is no conclusion about an eventual clock of
the center.

Each `v` lemma applies a checked edge simulation, and each `t` lemma
rules out a set of dry dates. `spatial` combines the exclusions and
`count_bound` applies the temporal potential.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ResetDensity
private theorem v1 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) : Walk g1 (s.row (t+1)) :=
  advance (initial_walk u0) (s.step (t+0)) (s.free (t+0)) ex1 (Or.inr ⟨rfl, u1⟩)

private theorem v2 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) : Walk g2 (s.row (t+1)) :=
  advance (initial_walk u0) (s.step (t+0)) (s.free (t+0)) ex2 (Or.inl rfl)

private theorem v3 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u2 : Dry (s.row (t+2))) : Walk g3 (s.row (t+2)) :=
  advance (v1 s t u0 u1) (s.step (t+1)) (s.free (t+1)) ex3 (Or.inr ⟨rfl, u2⟩)

private theorem v4 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) : Walk g4 (s.row (t+2)) :=
  advance (v1 s t u0 u1) (s.step (t+1)) (s.free (t+1)) ex4 (Or.inl rfl)

private theorem v5 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) : Walk g5 (s.row (t+2)) :=
  advance (v2 s t u0) (s.step (t+1)) (s.free (t+1)) ex5 (Or.inr ⟨rfl, u2⟩)

private theorem v6 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) : Walk g6 (s.row (t+2)) :=
  advance (v2 s t u0) (s.step (t+1)) (s.free (t+1)) ex6 (Or.inl rfl)

private theorem v7 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) : Walk g7 (s.row (t+3)) :=
  advance (v4 s t u0 u1) (s.step (t+2)) (s.free (t+2)) ex7 (Or.inr ⟨rfl, u3⟩)

private theorem v8 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) : Walk g8 (s.row (t+3)) :=
  advance (v4 s t u0 u1) (s.step (t+2)) (s.free (t+2)) ex8 (Or.inl rfl)

private theorem v9 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) : Walk g9 (s.row (t+3)) :=
  advance (v5 s t u0 u2) (s.step (t+2)) (s.free (t+2)) ex9 (Or.inr ⟨rfl, u3⟩)

private theorem v10 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) : Walk g10 (s.row (t+3)) :=
  advance (v5 s t u0 u2) (s.step (t+2)) (s.free (t+2)) ex10 (Or.inl rfl)

private theorem v11 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) : Walk g11 (s.row (t+3)) :=
  advance (v6 s t u0) (s.step (t+2)) (s.free (t+2)) ex11 (Or.inr ⟨rfl, u3⟩)

private theorem v12 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) : Walk g12 (s.row (t+3)) :=
  advance (v6 s t u0) (s.step (t+2)) (s.free (t+2)) ex12 (Or.inl rfl)

private theorem v13 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) : Walk g13 (s.row (t+4)) :=
  advance (v7 s t u0 u1 u3) (s.step (t+3)) (s.free (t+3)) ex13 (Or.inl rfl)

private theorem v14 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u4 : Dry (s.row (t+4))) : Walk g14 (s.row (t+4)) :=
  advance (v8 s t u0 u1) (s.step (t+3)) (s.free (t+3)) ex14 (Or.inr ⟨rfl, u4⟩)

private theorem v15 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) : Walk g15 (s.row (t+4)) :=
  advance (v8 s t u0 u1) (s.step (t+3)) (s.free (t+3)) ex15 (Or.inl rfl)

private theorem v16 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) : Walk g16 (s.row (t+4)) :=
  advance (v9 s t u0 u2 u3) (s.step (t+3)) (s.free (t+3)) ex16 (Or.inl rfl)

private theorem v17 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) : Walk g17 (s.row (t+4)) :=
  advance (v10 s t u0 u2) (s.step (t+3)) (s.free (t+3)) ex17 (Or.inr ⟨rfl, u4⟩)

private theorem v18 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) : Walk g18 (s.row (t+4)) :=
  advance (v10 s t u0 u2) (s.step (t+3)) (s.free (t+3)) ex18 (Or.inl rfl)

private theorem v19 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) : Walk g19 (s.row (t+4)) :=
  advance (v11 s t u0 u3) (s.step (t+3)) (s.free (t+3)) ex19 (Or.inr ⟨rfl, u4⟩)

private theorem v20 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) : Walk g20 (s.row (t+4)) :=
  advance (v11 s t u0 u3) (s.step (t+3)) (s.free (t+3)) ex20 (Or.inl rfl)

private theorem v21 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) : Walk g21 (s.row (t+4)) :=
  advance (v12 s t u0) (s.step (t+3)) (s.free (t+3)) ex21 (Or.inr ⟨rfl, u4⟩)

private theorem v22 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) : Walk g22 (s.row (t+4)) :=
  advance (v12 s t u0) (s.step (t+3)) (s.free (t+3)) ex22 (Or.inl rfl)

private theorem v23 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) : Walk g23 (s.row (t+5)) :=
  advance (v13 s t u0 u1 u3) (s.step (t+4)) (s.free (t+4)) ex23 (Or.inr ⟨rfl, u5⟩)

private theorem v24 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) : Walk g24 (s.row (t+5)) :=
  advance (v13 s t u0 u1 u3) (s.step (t+4)) (s.free (t+4)) ex24 (Or.inl rfl)

private theorem v25 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) : Walk g25 (s.row (t+5)) :=
  advance (v15 s t u0 u1) (s.step (t+4)) (s.free (t+4)) ex25 (Or.inr ⟨rfl, u5⟩)

private theorem v26 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) : Walk g26 (s.row (t+5)) :=
  advance (v15 s t u0 u1) (s.step (t+4)) (s.free (t+4)) ex26 (Or.inl rfl)

private theorem v27 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) : Walk g27 (s.row (t+5)) :=
  advance (v16 s t u0 u2 u3) (s.step (t+4)) (s.free (t+4)) ex27 (Or.inr ⟨rfl, u5⟩)

private theorem v28 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) : Walk g28 (s.row (t+5)) :=
  advance (v16 s t u0 u2 u3) (s.step (t+4)) (s.free (t+4)) ex28 (Or.inl rfl)

private theorem v29 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g29 (s.row (t+5)) :=
  advance (v17 s t u0 u2 u4) (s.step (t+4)) (s.free (t+4)) ex29 (Or.inr ⟨rfl, u5⟩)

private theorem v30 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) : Walk g30 (s.row (t+5)) :=
  advance (v17 s t u0 u2 u4) (s.step (t+4)) (s.free (t+4)) ex30 (Or.inl rfl)

private theorem v31 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) : Walk g31 (s.row (t+5)) :=
  advance (v18 s t u0 u2) (s.step (t+4)) (s.free (t+4)) ex31 (Or.inr ⟨rfl, u5⟩)

private theorem v32 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) : Walk g32 (s.row (t+5)) :=
  advance (v18 s t u0 u2) (s.step (t+4)) (s.free (t+4)) ex32 (Or.inl rfl)

private theorem v33 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) : Walk g33 (s.row (t+5)) :=
  advance (v19 s t u0 u3 u4) (s.step (t+4)) (s.free (t+4)) ex33 (Or.inl rfl)

private theorem v34 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) : Walk g34 (s.row (t+5)) :=
  advance (v20 s t u0 u3) (s.step (t+4)) (s.free (t+4)) ex34 (Or.inr ⟨rfl, u5⟩)

private theorem v35 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) : Walk g35 (s.row (t+5)) :=
  advance (v20 s t u0 u3) (s.step (t+4)) (s.free (t+4)) ex35 (Or.inl rfl)

private theorem v36 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g36 (s.row (t+5)) :=
  advance (v21 s t u0 u4) (s.step (t+4)) (s.free (t+4)) ex36 (Or.inr ⟨rfl, u5⟩)

private theorem v37 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) : Walk g37 (s.row (t+5)) :=
  advance (v21 s t u0 u4) (s.step (t+4)) (s.free (t+4)) ex37 (Or.inl rfl)

private theorem v38 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) : Walk g38 (s.row (t+5)) :=
  advance (v22 s t u0) (s.step (t+4)) (s.free (t+4)) ex38 (Or.inr ⟨rfl, u5⟩)

private theorem v39 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) : Walk g39 (s.row (t+5)) :=
  advance (v22 s t u0) (s.step (t+4)) (s.free (t+4)) ex39 (Or.inl rfl)

private theorem v40 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) : Walk g40 (s.row (t+6)) :=
  advance (v24 s t u0 u1 u3) (s.step (t+5)) (s.free (t+5)) ex40 (Or.inr ⟨rfl, u6⟩)

private theorem v41 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) : Walk g41 (s.row (t+6)) :=
  advance (v24 s t u0 u1 u3) (s.step (t+5)) (s.free (t+5)) ex41 (Or.inl rfl)

private theorem v42 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) : Walk g42 (s.row (t+6)) :=
  advance (v25 s t u0 u1 u5) (s.step (t+5)) (s.free (t+5)) ex42 (Or.inr ⟨rfl, u6⟩)

private theorem v43 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) : Walk g43 (s.row (t+6)) :=
  advance (v25 s t u0 u1 u5) (s.step (t+5)) (s.free (t+5)) ex43 (Or.inl rfl)

private theorem v44 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) : Walk g44 (s.row (t+6)) :=
  advance (v26 s t u0 u1) (s.step (t+5)) (s.free (t+5)) ex44 (Or.inr ⟨rfl, u6⟩)

private theorem v45 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) : Walk g45 (s.row (t+6)) :=
  advance (v26 s t u0 u1) (s.step (t+5)) (s.free (t+5)) ex45 (Or.inl rfl)

private theorem v46 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) : Walk g46 (s.row (t+6)) :=
  advance (v28 s t u0 u2 u3) (s.step (t+5)) (s.free (t+5)) ex46 (Or.inl rfl)

private theorem v47 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) : Walk g47 (s.row (t+6)) :=
  advance (v30 s t u0 u2 u4) (s.step (t+5)) (s.free (t+5)) ex47 (Or.inr ⟨rfl, u6⟩)

private theorem v48 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) : Walk g48 (s.row (t+6)) :=
  advance (v30 s t u0 u2 u4) (s.step (t+5)) (s.free (t+5)) ex48 (Or.inl rfl)

private theorem v49 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) : Walk g49 (s.row (t+6)) :=
  advance (v31 s t u0 u2 u5) (s.step (t+5)) (s.free (t+5)) ex49 (Or.inr ⟨rfl, u6⟩)

private theorem v50 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) : Walk g50 (s.row (t+6)) :=
  advance (v31 s t u0 u2 u5) (s.step (t+5)) (s.free (t+5)) ex50 (Or.inl rfl)

private theorem v51 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) : Walk g51 (s.row (t+6)) :=
  advance (v32 s t u0 u2) (s.step (t+5)) (s.free (t+5)) ex51 (Or.inr ⟨rfl, u6⟩)

private theorem v52 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) : Walk g52 (s.row (t+6)) :=
  advance (v32 s t u0 u2) (s.step (t+5)) (s.free (t+5)) ex52 (Or.inl rfl)

private theorem v53 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) : Walk g53 (s.row (t+6)) :=
  advance (v33 s t u0 u3 u4) (s.step (t+5)) (s.free (t+5)) ex53 (Or.inr ⟨rfl, u6⟩)

private theorem v54 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) : Walk g54 (s.row (t+6)) :=
  advance (v33 s t u0 u3 u4) (s.step (t+5)) (s.free (t+5)) ex54 (Or.inl rfl)

private theorem v55 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) : Walk g55 (s.row (t+6)) :=
  advance (v34 s t u0 u3 u5) (s.step (t+5)) (s.free (t+5)) ex55 (Or.inr ⟨rfl, u6⟩)

private theorem v56 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) : Walk g56 (s.row (t+6)) :=
  advance (v34 s t u0 u3 u5) (s.step (t+5)) (s.free (t+5)) ex56 (Or.inl rfl)

private theorem v57 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) : Walk g57 (s.row (t+6)) :=
  advance (v35 s t u0 u3) (s.step (t+5)) (s.free (t+5)) ex57 (Or.inr ⟨rfl, u6⟩)

private theorem v58 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) : Walk g58 (s.row (t+6)) :=
  advance (v35 s t u0 u3) (s.step (t+5)) (s.free (t+5)) ex58 (Or.inl rfl)

private theorem v59 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g59 (s.row (t+6)) :=
  advance (v36 s t u0 u4 u5) (s.step (t+5)) (s.free (t+5)) ex59 (Or.inl rfl)

private theorem v60 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) : Walk g60 (s.row (t+6)) :=
  advance (v37 s t u0 u4) (s.step (t+5)) (s.free (t+5)) ex60 (Or.inr ⟨rfl, u6⟩)

private theorem v61 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) : Walk g61 (s.row (t+6)) :=
  advance (v37 s t u0 u4) (s.step (t+5)) (s.free (t+5)) ex61 (Or.inl rfl)

private theorem v62 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) : Walk g62 (s.row (t+6)) :=
  advance (v38 s t u0 u5) (s.step (t+5)) (s.free (t+5)) ex62 (Or.inr ⟨rfl, u6⟩)

private theorem v63 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) : Walk g63 (s.row (t+6)) :=
  advance (v38 s t u0 u5) (s.step (t+5)) (s.free (t+5)) ex63 (Or.inl rfl)

private theorem v64 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) : Walk g64 (s.row (t+6)) :=
  advance (v39 s t u0) (s.step (t+5)) (s.free (t+5)) ex64 (Or.inr ⟨rfl, u6⟩)

private theorem v65 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g65 (s.row (t+7)) :=
  advance (v41 s t u0 u1 u3) (s.step (t+6)) (s.free (t+6)) ex65 (Or.inr ⟨rfl, u7⟩)

private theorem v66 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) : Walk g66 (s.row (t+7)) :=
  advance (v41 s t u0 u1 u3) (s.step (t+6)) (s.free (t+6)) ex66 (Or.inl rfl)

private theorem v67 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g67 (s.row (t+7)) :=
  advance (v43 s t u0 u1 u5) (s.step (t+6)) (s.free (t+6)) ex67 (Or.inr ⟨rfl, u7⟩)

private theorem v68 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) : Walk g68 (s.row (t+7)) :=
  advance (v43 s t u0 u1 u5) (s.step (t+6)) (s.free (t+6)) ex68 (Or.inl rfl)

private theorem v69 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) : Walk g69 (s.row (t+7)) :=
  advance (v44 s t u0 u1 u6) (s.step (t+6)) (s.free (t+6)) ex69 (Or.inr ⟨rfl, u7⟩)

private theorem v70 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) : Walk g70 (s.row (t+7)) :=
  advance (v44 s t u0 u1 u6) (s.step (t+6)) (s.free (t+6)) ex70 (Or.inl rfl)

private theorem v71 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) : Walk g71 (s.row (t+7)) :=
  advance (v45 s t u0 u1) (s.step (t+6)) (s.free (t+6)) ex71 (Or.inr ⟨rfl, u7⟩)

private theorem v72 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) : Walk g72 (s.row (t+7)) :=
  advance (v45 s t u0 u1) (s.step (t+6)) (s.free (t+6)) ex72 (Or.inl rfl)

private theorem v73 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g73 (s.row (t+7)) :=
  advance (v46 s t u0 u2 u3) (s.step (t+6)) (s.free (t+6)) ex73 (Or.inr ⟨rfl, u7⟩)

private theorem v74 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) : Walk g74 (s.row (t+7)) :=
  advance (v46 s t u0 u2 u3) (s.step (t+6)) (s.free (t+6)) ex74 (Or.inl rfl)

private theorem v75 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g75 (s.row (t+7)) :=
  advance (v48 s t u0 u2 u4) (s.step (t+6)) (s.free (t+6)) ex75 (Or.inr ⟨rfl, u7⟩)

private theorem v76 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) : Walk g76 (s.row (t+7)) :=
  advance (v48 s t u0 u2 u4) (s.step (t+6)) (s.free (t+6)) ex76 (Or.inl rfl)

private theorem v77 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g77 (s.row (t+7)) :=
  advance (v50 s t u0 u2 u5) (s.step (t+6)) (s.free (t+6)) ex77 (Or.inr ⟨rfl, u7⟩)

private theorem v78 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) : Walk g78 (s.row (t+7)) :=
  advance (v50 s t u0 u2 u5) (s.step (t+6)) (s.free (t+6)) ex78 (Or.inl rfl)

private theorem v79 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) : Walk g79 (s.row (t+7)) :=
  advance (v51 s t u0 u2 u6) (s.step (t+6)) (s.free (t+6)) ex79 (Or.inl rfl)

private theorem v80 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) : Walk g80 (s.row (t+7)) :=
  advance (v52 s t u0 u2) (s.step (t+6)) (s.free (t+6)) ex80 (Or.inr ⟨rfl, u7⟩)

private theorem v81 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) : Walk g81 (s.row (t+7)) :=
  advance (v54 s t u0 u3 u4) (s.step (t+6)) (s.free (t+6)) ex81 (Or.inl rfl)

private theorem v82 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g82 (s.row (t+7)) :=
  advance (v56 s t u0 u3 u5) (s.step (t+6)) (s.free (t+6)) ex82 (Or.inr ⟨rfl, u7⟩)

private theorem v83 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) : Walk g83 (s.row (t+7)) :=
  advance (v56 s t u0 u3 u5) (s.step (t+6)) (s.free (t+6)) ex83 (Or.inl rfl)

private theorem v84 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) : Walk g84 (s.row (t+7)) :=
  advance (v57 s t u0 u3 u6) (s.step (t+6)) (s.free (t+6)) ex84 (Or.inr ⟨rfl, u7⟩)

private theorem v85 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) : Walk g85 (s.row (t+7)) :=
  advance (v57 s t u0 u3 u6) (s.step (t+6)) (s.free (t+6)) ex85 (Or.inl rfl)

private theorem v86 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g86 (s.row (t+7)) :=
  advance (v58 s t u0 u3) (s.step (t+6)) (s.free (t+6)) ex86 (Or.inr ⟨rfl, u7⟩)

private theorem v87 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g87 (s.row (t+7)) :=
  advance (v59 s t u0 u4 u5) (s.step (t+6)) (s.free (t+6)) ex87 (Or.inr ⟨rfl, u7⟩)

private theorem v88 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g88 (s.row (t+7)) :=
  advance (v59 s t u0 u4 u5) (s.step (t+6)) (s.free (t+6)) ex88 (Or.inl rfl)

private theorem v89 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) : Walk g89 (s.row (t+7)) :=
  advance (v60 s t u0 u4 u6) (s.step (t+6)) (s.free (t+6)) ex89 (Or.inr ⟨rfl, u7⟩)

private theorem v90 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) : Walk g90 (s.row (t+7)) :=
  advance (v60 s t u0 u4 u6) (s.step (t+6)) (s.free (t+6)) ex90 (Or.inl rfl)

private theorem v91 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g91 (s.row (t+7)) :=
  advance (v61 s t u0 u4) (s.step (t+6)) (s.free (t+6)) ex91 (Or.inr ⟨rfl, u7⟩)

private theorem v92 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) : Walk g92 (s.row (t+7)) :=
  advance (v62 s t u0 u5 u6) (s.step (t+6)) (s.free (t+6)) ex92 (Or.inl rfl)

private theorem v93 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g93 (s.row (t+7)) :=
  advance (v63 s t u0 u5) (s.step (t+6)) (s.free (t+6)) ex93 (Or.inr ⟨rfl, u7⟩)

private theorem v94 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) : Walk g94 (s.row (t+7)) :=
  advance (v64 s t u0 u6) (s.step (t+6)) (s.free (t+6)) ex94 (Or.inr ⟨rfl, u7⟩)

private theorem v95 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) (u8 : Dry (s.row (t+8))) : Walk g95 (s.row (t+8)) :=
  advance (v66 s t u0 u1 u3) (s.step (t+7)) (s.free (t+7)) ex95 (Or.inr ⟨rfl, u8⟩)

private theorem v96 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) : Walk g96 (s.row (t+8)) :=
  advance (v66 s t u0 u1 u3) (s.step (t+7)) (s.free (t+7)) ex96 (Or.inl rfl)

private theorem v97 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g97 (s.row (t+8)) :=
  advance (v67 s t u0 u1 u5 u7) (s.step (t+7)) (s.free (t+7)) ex97 (Or.inl rfl)

private theorem v98 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g98 (s.row (t+8)) :=
  advance (v68 s t u0 u1 u5) (s.step (t+7)) (s.free (t+7)) ex98 (Or.inr ⟨rfl, u8⟩)

private theorem v99 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) : Walk g99 (s.row (t+8)) :=
  advance (v68 s t u0 u1 u5) (s.step (t+7)) (s.free (t+7)) ex99 (Or.inl rfl)

private theorem v100 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g100 (s.row (t+8)) :=
  advance (v70 s t u0 u1 u6) (s.step (t+7)) (s.free (t+7)) ex100 (Or.inr ⟨rfl, u8⟩)

private theorem v101 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) : Walk g101 (s.row (t+8)) :=
  advance (v70 s t u0 u1 u6) (s.step (t+7)) (s.free (t+7)) ex101 (Or.inl rfl)

private theorem v102 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) (u8 : Dry (s.row (t+8))) : Walk g102 (s.row (t+8)) :=
  advance (v71 s t u0 u1 u7) (s.step (t+7)) (s.free (t+7)) ex102 (Or.inr ⟨rfl, u8⟩)

private theorem v103 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) : Walk g103 (s.row (t+8)) :=
  advance (v71 s t u0 u1 u7) (s.step (t+7)) (s.free (t+7)) ex103 (Or.inl rfl)

private theorem v104 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u8 : Dry (s.row (t+8))) : Walk g104 (s.row (t+8)) :=
  advance (v72 s t u0 u1) (s.step (t+7)) (s.free (t+7)) ex104 (Or.inr ⟨rfl, u8⟩)

private theorem v105 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g105 (s.row (t+8)) :=
  advance (v73 s t u0 u2 u3 u7) (s.step (t+7)) (s.free (t+7)) ex105 (Or.inl rfl)

private theorem v106 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) : Walk g106 (s.row (t+8)) :=
  advance (v74 s t u0 u2 u3) (s.step (t+7)) (s.free (t+7)) ex106 (Or.inl rfl)

private theorem v107 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g107 (s.row (t+8)) :=
  advance (v75 s t u0 u2 u4 u7) (s.step (t+7)) (s.free (t+7)) ex107 (Or.inl rfl)

private theorem v108 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g108 (s.row (t+8)) :=
  advance (v76 s t u0 u2 u4) (s.step (t+7)) (s.free (t+7)) ex108 (Or.inr ⟨rfl, u8⟩)

private theorem v109 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) : Walk g109 (s.row (t+8)) :=
  advance (v76 s t u0 u2 u4) (s.step (t+7)) (s.free (t+7)) ex109 (Or.inl rfl)

private theorem v110 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g110 (s.row (t+8)) :=
  advance (v77 s t u0 u2 u5 u7) (s.step (t+7)) (s.free (t+7)) ex110 (Or.inl rfl)

private theorem v111 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g111 (s.row (t+8)) :=
  advance (v78 s t u0 u2 u5) (s.step (t+7)) (s.free (t+7)) ex111 (Or.inr ⟨rfl, u8⟩)

private theorem v112 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) : Walk g112 (s.row (t+8)) :=
  advance (v78 s t u0 u2 u5) (s.step (t+7)) (s.free (t+7)) ex112 (Or.inl rfl)

private theorem v113 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g113 (s.row (t+8)) :=
  advance (v79 s t u0 u2 u6) (s.step (t+7)) (s.free (t+7)) ex113 (Or.inr ⟨rfl, u8⟩)

private theorem v114 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) : Walk g114 (s.row (t+8)) :=
  advance (v79 s t u0 u2 u6) (s.step (t+7)) (s.free (t+7)) ex114 (Or.inl rfl)

private theorem v115 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) : Walk g115 (s.row (t+8)) :=
  advance (v80 s t u0 u2 u7) (s.step (t+7)) (s.free (t+7)) ex115 (Or.inl rfl)

private theorem v116 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g116 (s.row (t+8)) :=
  advance (v81 s t u0 u3 u4) (s.step (t+7)) (s.free (t+7)) ex116 (Or.inr ⟨rfl, u8⟩)

private theorem v117 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) : Walk g117 (s.row (t+8)) :=
  advance (v81 s t u0 u3 u4) (s.step (t+7)) (s.free (t+7)) ex117 (Or.inl rfl)

private theorem v118 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g118 (s.row (t+8)) :=
  advance (v82 s t u0 u3 u5 u7) (s.step (t+7)) (s.free (t+7)) ex118 (Or.inl rfl)

private theorem v119 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g119 (s.row (t+8)) :=
  advance (v83 s t u0 u3 u5) (s.step (t+7)) (s.free (t+7)) ex119 (Or.inr ⟨rfl, u8⟩)

private theorem v120 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) : Walk g120 (s.row (t+8)) :=
  advance (v83 s t u0 u3 u5) (s.step (t+7)) (s.free (t+7)) ex120 (Or.inl rfl)

private theorem v121 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g121 (s.row (t+8)) :=
  advance (v85 s t u0 u3 u6) (s.step (t+7)) (s.free (t+7)) ex121 (Or.inr ⟨rfl, u8⟩)

private theorem v122 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) : Walk g122 (s.row (t+8)) :=
  advance (v85 s t u0 u3 u6) (s.step (t+7)) (s.free (t+7)) ex122 (Or.inl rfl)

private theorem v123 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g123 (s.row (t+8)) :=
  advance (v86 s t u0 u3 u7) (s.step (t+7)) (s.free (t+7)) ex123 (Or.inl rfl)

private theorem v124 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g124 (s.row (t+8)) :=
  advance (v88 s t u0 u4 u5) (s.step (t+7)) (s.free (t+7)) ex124 (Or.inl rfl)

private theorem v125 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g125 (s.row (t+8)) :=
  advance (v90 s t u0 u4 u6) (s.step (t+7)) (s.free (t+7)) ex125 (Or.inr ⟨rfl, u8⟩)

private theorem v126 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) : Walk g126 (s.row (t+8)) :=
  advance (v90 s t u0 u4 u6) (s.step (t+7)) (s.free (t+7)) ex126 (Or.inl rfl)

private theorem v127 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g127 (s.row (t+8)) :=
  advance (v91 s t u0 u4 u7) (s.step (t+7)) (s.free (t+7)) ex127 (Or.inl rfl)

private theorem v128 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) : Walk g128 (s.row (t+8)) :=
  advance (v92 s t u0 u5 u6) (s.step (t+7)) (s.free (t+7)) ex128 (Or.inl rfl)

private theorem v129 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g129 (s.row (t+8)) :=
  advance (v93 s t u0 u5 u7) (s.step (t+7)) (s.free (t+7)) ex129 (Or.inl rfl)

private theorem v130 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) : Walk g130 (s.row (t+8)) :=
  advance (v94 s t u0 u6 u7) (s.step (t+7)) (s.free (t+7)) ex130 (Or.inl rfl)

private theorem v131 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) (u9 : Dry (s.row (t+9))) : Walk g131 (s.row (t+9)) :=
  advance (v96 s t u0 u1 u3) (s.step (t+8)) (s.free (t+8)) ex131 (Or.inr ⟨rfl, u9⟩)

private theorem v132 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) : Walk g132 (s.row (t+9)) :=
  advance (v96 s t u0 u1 u3) (s.step (t+8)) (s.free (t+8)) ex132 (Or.inl rfl)

private theorem v133 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g133 (s.row (t+9)) :=
  advance (v97 s t u0 u1 u5 u7) (s.step (t+8)) (s.free (t+8)) ex133 (Or.inl rfl)

private theorem v134 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g134 (s.row (t+9)) :=
  advance (v98 s t u0 u1 u5 u8) (s.step (t+8)) (s.free (t+8)) ex134 (Or.inl rfl)

private theorem v135 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g135 (s.row (t+9)) :=
  advance (v99 s t u0 u1 u5) (s.step (t+8)) (s.free (t+8)) ex135 (Or.inr ⟨rfl, u9⟩)

private theorem v136 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) : Walk g136 (s.row (t+9)) :=
  advance (v99 s t u0 u1 u5) (s.step (t+8)) (s.free (t+8)) ex136 (Or.inl rfl)

private theorem v137 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g137 (s.row (t+9)) :=
  advance (v101 s t u0 u1 u6) (s.step (t+8)) (s.free (t+8)) ex137 (Or.inr ⟨rfl, u9⟩)

private theorem v138 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) : Walk g138 (s.row (t+9)) :=
  advance (v101 s t u0 u1 u6) (s.step (t+8)) (s.free (t+8)) ex138 (Or.inl rfl)

private theorem v139 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g139 (s.row (t+9)) :=
  advance (v103 s t u0 u1 u7) (s.step (t+8)) (s.free (t+8)) ex139 (Or.inr ⟨rfl, u9⟩)

private theorem v140 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) : Walk g140 (s.row (t+9)) :=
  advance (v103 s t u0 u1 u7) (s.step (t+8)) (s.free (t+8)) ex140 (Or.inl rfl)

private theorem v141 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u8 : Dry (s.row (t+8))) (u9 : Dry (s.row (t+9))) : Walk g141 (s.row (t+9)) :=
  advance (v104 s t u0 u1 u8) (s.step (t+8)) (s.free (t+8)) ex141 (Or.inr ⟨rfl, u9⟩)

private theorem v142 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u8 : Dry (s.row (t+8))) : Walk g142 (s.row (t+9)) :=
  advance (v104 s t u0 u1 u8) (s.step (t+8)) (s.free (t+8)) ex142 (Or.inl rfl)

private theorem v143 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g143 (s.row (t+9)) :=
  advance (v105 s t u0 u2 u3 u7) (s.step (t+8)) (s.free (t+8)) ex143 (Or.inr ⟨rfl, u9⟩)

private theorem v144 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g144 (s.row (t+9)) :=
  advance (v105 s t u0 u2 u3 u7) (s.step (t+8)) (s.free (t+8)) ex144 (Or.inl rfl)

private theorem v145 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) : Walk g145 (s.row (t+9)) :=
  advance (v106 s t u0 u2 u3) (s.step (t+8)) (s.free (t+8)) ex145 (Or.inl rfl)

private theorem v146 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g146 (s.row (t+9)) :=
  advance (v107 s t u0 u2 u4 u7) (s.step (t+8)) (s.free (t+8)) ex146 (Or.inr ⟨rfl, u9⟩)

private theorem v147 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g147 (s.row (t+9)) :=
  advance (v107 s t u0 u2 u4 u7) (s.step (t+8)) (s.free (t+8)) ex147 (Or.inl rfl)

private theorem v148 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u9 : Dry (s.row (t+9))) : Walk g148 (s.row (t+9)) :=
  advance (v108 s t u0 u2 u4 u8) (s.step (t+8)) (s.free (t+8)) ex148 (Or.inr ⟨rfl, u9⟩)

private theorem v149 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g149 (s.row (t+9)) :=
  advance (v108 s t u0 u2 u4 u8) (s.step (t+8)) (s.free (t+8)) ex149 (Or.inl rfl)

private theorem v150 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) : Walk g150 (s.row (t+9)) :=
  advance (v109 s t u0 u2 u4) (s.step (t+8)) (s.free (t+8)) ex150 (Or.inr ⟨rfl, u9⟩)

private theorem v151 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) : Walk g151 (s.row (t+9)) :=
  advance (v109 s t u0 u2 u4) (s.step (t+8)) (s.free (t+8)) ex151 (Or.inl rfl)

private theorem v152 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g152 (s.row (t+9)) :=
  advance (v110 s t u0 u2 u5 u7) (s.step (t+8)) (s.free (t+8)) ex152 (Or.inr ⟨rfl, u9⟩)

private theorem v153 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g153 (s.row (t+9)) :=
  advance (v110 s t u0 u2 u5 u7) (s.step (t+8)) (s.free (t+8)) ex153 (Or.inl rfl)

private theorem v154 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g154 (s.row (t+9)) :=
  advance (v112 s t u0 u2 u5) (s.step (t+8)) (s.free (t+8)) ex154 (Or.inr ⟨rfl, u9⟩)

private theorem v155 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) : Walk g155 (s.row (t+9)) :=
  advance (v112 s t u0 u2 u5) (s.step (t+8)) (s.free (t+8)) ex155 (Or.inl rfl)

private theorem v156 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g156 (s.row (t+9)) :=
  advance (v113 s t u0 u2 u6 u8) (s.step (t+8)) (s.free (t+8)) ex156 (Or.inl rfl)

private theorem v157 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g157 (s.row (t+9)) :=
  advance (v114 s t u0 u2 u6) (s.step (t+8)) (s.free (t+8)) ex157 (Or.inr ⟨rfl, u9⟩)

private theorem v158 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) : Walk g158 (s.row (t+9)) :=
  advance (v114 s t u0 u2 u6) (s.step (t+8)) (s.free (t+8)) ex158 (Or.inl rfl)

private theorem v159 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g159 (s.row (t+9)) :=
  advance (v115 s t u0 u2 u7) (s.step (t+8)) (s.free (t+8)) ex159 (Or.inr ⟨rfl, u9⟩)

private theorem v160 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) : Walk g160 (s.row (t+9)) :=
  advance (v115 s t u0 u2 u7) (s.step (t+8)) (s.free (t+8)) ex160 (Or.inl rfl)

private theorem v161 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g161 (s.row (t+9)) :=
  advance (v116 s t u0 u3 u4 u8) (s.step (t+8)) (s.free (t+8)) ex161 (Or.inl rfl)

private theorem v162 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) : Walk g162 (s.row (t+9)) :=
  advance (v117 s t u0 u3 u4) (s.step (t+8)) (s.free (t+8)) ex162 (Or.inl rfl)

private theorem v163 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g163 (s.row (t+9)) :=
  advance (v118 s t u0 u3 u5 u7) (s.step (t+8)) (s.free (t+8)) ex163 (Or.inl rfl)

private theorem v164 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g164 (s.row (t+9)) :=
  advance (v119 s t u0 u3 u5 u8) (s.step (t+8)) (s.free (t+8)) ex164 (Or.inl rfl)

private theorem v165 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g165 (s.row (t+9)) :=
  advance (v120 s t u0 u3 u5) (s.step (t+8)) (s.free (t+8)) ex165 (Or.inr ⟨rfl, u9⟩)

private theorem v166 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g166 (s.row (t+9)) :=
  advance (v121 s t u0 u3 u6 u8) (s.step (t+8)) (s.free (t+8)) ex166 (Or.inl rfl)

private theorem v167 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g167 (s.row (t+9)) :=
  advance (v122 s t u0 u3 u6) (s.step (t+8)) (s.free (t+8)) ex167 (Or.inr ⟨rfl, u9⟩)

private theorem v168 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g168 (s.row (t+9)) :=
  advance (v123 s t u0 u3 u7) (s.step (t+8)) (s.free (t+8)) ex168 (Or.inr ⟨rfl, u9⟩)

private theorem v169 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g169 (s.row (t+9)) :=
  advance (v123 s t u0 u3 u7) (s.step (t+8)) (s.free (t+8)) ex169 (Or.inl rfl)

private theorem v170 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g170 (s.row (t+9)) :=
  advance (v124 s t u0 u4 u5) (s.step (t+8)) (s.free (t+8)) ex170 (Or.inr ⟨rfl, u9⟩)

private theorem v171 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g171 (s.row (t+9)) :=
  advance (v124 s t u0 u4 u5) (s.step (t+8)) (s.free (t+8)) ex171 (Or.inl rfl)

private theorem v172 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g172 (s.row (t+9)) :=
  advance (v125 s t u0 u4 u6 u8) (s.step (t+8)) (s.free (t+8)) ex172 (Or.inl rfl)

private theorem v173 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g173 (s.row (t+9)) :=
  advance (v126 s t u0 u4 u6) (s.step (t+8)) (s.free (t+8)) ex173 (Or.inr ⟨rfl, u9⟩)

private theorem v174 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) : Walk g174 (s.row (t+9)) :=
  advance (v126 s t u0 u4 u6) (s.step (t+8)) (s.free (t+8)) ex174 (Or.inl rfl)

private theorem v175 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g175 (s.row (t+9)) :=
  advance (v127 s t u0 u4 u7) (s.step (t+8)) (s.free (t+8)) ex175 (Or.inl rfl)

private theorem v176 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) : Walk g176 (s.row (t+9)) :=
  advance (v128 s t u0 u5 u6) (s.step (t+8)) (s.free (t+8)) ex176 (Or.inl rfl)

private theorem v177 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g177 (s.row (t+9)) :=
  advance (v129 s t u0 u5 u7) (s.step (t+8)) (s.free (t+8)) ex177 (Or.inr ⟨rfl, u9⟩)

private theorem v178 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g178 (s.row (t+9)) :=
  advance (v129 s t u0 u5 u7) (s.step (t+8)) (s.free (t+8)) ex178 (Or.inl rfl)

private theorem v179 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) : Walk g179 (s.row (t+9)) :=
  advance (v130 s t u0 u6 u7) (s.step (t+8)) (s.free (t+8)) ex179 (Or.inl rfl)

private theorem v180 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) (u10 : Dry (s.row (t+10))) : Walk g180 (s.row (t+10)) :=
  advance (v132 s t u0 u1 u3) (s.step (t+9)) (s.free (t+9)) ex180 (Or.inr ⟨rfl, u10⟩)

private theorem v181 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) : Walk g181 (s.row (t+10)) :=
  advance (v132 s t u0 u1 u3) (s.step (t+9)) (s.free (t+9)) ex181 (Or.inl rfl)

private theorem v182 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g182 (s.row (t+10)) :=
  advance (v133 s t u0 u1 u5 u7) (s.step (t+9)) (s.free (t+9)) ex182 (Or.inl rfl)

private theorem v183 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g183 (s.row (t+10)) :=
  advance (v134 s t u0 u1 u5 u8) (s.step (t+9)) (s.free (t+9)) ex183 (Or.inl rfl)

private theorem v184 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g184 (s.row (t+10)) :=
  advance (v135 s t u0 u1 u5 u9) (s.step (t+9)) (s.free (t+9)) ex184 (Or.inl rfl)

private theorem v185 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g185 (s.row (t+10)) :=
  advance (v136 s t u0 u1 u5) (s.step (t+9)) (s.free (t+9)) ex185 (Or.inr ⟨rfl, u10⟩)

private theorem v186 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) : Walk g186 (s.row (t+10)) :=
  advance (v136 s t u0 u1 u5) (s.step (t+9)) (s.free (t+9)) ex186 (Or.inl rfl)

private theorem v187 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g187 (s.row (t+10)) :=
  advance (v138 s t u0 u1 u6) (s.step (t+9)) (s.free (t+9)) ex187 (Or.inr ⟨rfl, u10⟩)

private theorem v188 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) : Walk g188 (s.row (t+10)) :=
  advance (v138 s t u0 u1 u6) (s.step (t+9)) (s.free (t+9)) ex188 (Or.inl rfl)

private theorem v189 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g189 (s.row (t+10)) :=
  advance (v140 s t u0 u1 u7) (s.step (t+9)) (s.free (t+9)) ex189 (Or.inr ⟨rfl, u10⟩)

private theorem v190 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) : Walk g190 (s.row (t+10)) :=
  advance (v140 s t u0 u1 u7) (s.step (t+9)) (s.free (t+9)) ex190 (Or.inl rfl)

private theorem v191 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g191 (s.row (t+10)) :=
  advance (v142 s t u0 u1 u8) (s.step (t+9)) (s.free (t+9)) ex191 (Or.inr ⟨rfl, u10⟩)

private theorem v192 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u8 : Dry (s.row (t+8))) : Walk g192 (s.row (t+10)) :=
  advance (v142 s t u0 u1 u8) (s.step (t+9)) (s.free (t+9)) ex192 (Or.inl rfl)

private theorem v193 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g193 (s.row (t+10)) :=
  advance (v144 s t u0 u2 u3 u7) (s.step (t+9)) (s.free (t+9)) ex193 (Or.inl rfl)

private theorem v194 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u10 : Dry (s.row (t+10))) : Walk g194 (s.row (t+10)) :=
  advance (v145 s t u0 u2 u3) (s.step (t+9)) (s.free (t+9)) ex194 (Or.inr ⟨rfl, u10⟩)

private theorem v195 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) : Walk g195 (s.row (t+10)) :=
  advance (v145 s t u0 u2 u3) (s.step (t+9)) (s.free (t+9)) ex195 (Or.inl rfl)

private theorem v196 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g196 (s.row (t+10)) :=
  advance (v147 s t u0 u2 u4 u7) (s.step (t+9)) (s.free (t+9)) ex196 (Or.inl rfl)

private theorem v197 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g197 (s.row (t+10)) :=
  advance (v149 s t u0 u2 u4 u8) (s.step (t+9)) (s.free (t+9)) ex197 (Or.inr ⟨rfl, u10⟩)

private theorem v198 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g198 (s.row (t+10)) :=
  advance (v149 s t u0 u2 u4 u8) (s.step (t+9)) (s.free (t+9)) ex198 (Or.inl rfl)

private theorem v199 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) (u10 : Dry (s.row (t+10))) : Walk g199 (s.row (t+10)) :=
  advance (v150 s t u0 u2 u4 u9) (s.step (t+9)) (s.free (t+9)) ex199 (Or.inr ⟨rfl, u10⟩)

private theorem v200 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) : Walk g200 (s.row (t+10)) :=
  advance (v150 s t u0 u2 u4 u9) (s.step (t+9)) (s.free (t+9)) ex200 (Or.inl rfl)

private theorem v201 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u10 : Dry (s.row (t+10))) : Walk g201 (s.row (t+10)) :=
  advance (v151 s t u0 u2 u4) (s.step (t+9)) (s.free (t+9)) ex201 (Or.inr ⟨rfl, u10⟩)

private theorem v202 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) : Walk g202 (s.row (t+10)) :=
  advance (v151 s t u0 u2 u4) (s.step (t+9)) (s.free (t+9)) ex202 (Or.inl rfl)

private theorem v203 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g203 (s.row (t+10)) :=
  advance (v153 s t u0 u2 u5 u7) (s.step (t+9)) (s.free (t+9)) ex203 (Or.inl rfl)

private theorem v204 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g204 (s.row (t+10)) :=
  advance (v154 s t u0 u2 u5 u9) (s.step (t+9)) (s.free (t+9)) ex204 (Or.inl rfl)

private theorem v205 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g205 (s.row (t+10)) :=
  advance (v155 s t u0 u2 u5) (s.step (t+9)) (s.free (t+9)) ex205 (Or.inr ⟨rfl, u10⟩)

private theorem v206 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) : Walk g206 (s.row (t+10)) :=
  advance (v155 s t u0 u2 u5) (s.step (t+9)) (s.free (t+9)) ex206 (Or.inl rfl)

private theorem v207 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g207 (s.row (t+10)) :=
  advance (v156 s t u0 u2 u6 u8) (s.step (t+9)) (s.free (t+9)) ex207 (Or.inr ⟨rfl, u10⟩)

private theorem v208 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g208 (s.row (t+10)) :=
  advance (v156 s t u0 u2 u6 u8) (s.step (t+9)) (s.free (t+9)) ex208 (Or.inl rfl)

private theorem v209 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g209 (s.row (t+10)) :=
  advance (v157 s t u0 u2 u6 u9) (s.step (t+9)) (s.free (t+9)) ex209 (Or.inl rfl)

private theorem v210 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g210 (s.row (t+10)) :=
  advance (v158 s t u0 u2 u6) (s.step (t+9)) (s.free (t+9)) ex210 (Or.inr ⟨rfl, u10⟩)

private theorem v211 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) : Walk g211 (s.row (t+10)) :=
  advance (v158 s t u0 u2 u6) (s.step (t+9)) (s.free (t+9)) ex211 (Or.inl rfl)

private theorem v212 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g212 (s.row (t+10)) :=
  advance (v159 s t u0 u2 u7 u9) (s.step (t+9)) (s.free (t+9)) ex212 (Or.inl rfl)

private theorem v213 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g213 (s.row (t+10)) :=
  advance (v160 s t u0 u2 u7) (s.step (t+9)) (s.free (t+9)) ex213 (Or.inr ⟨rfl, u10⟩)

private theorem v214 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g214 (s.row (t+10)) :=
  advance (v161 s t u0 u3 u4 u8) (s.step (t+9)) (s.free (t+9)) ex214 (Or.inl rfl)

private theorem v215 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u10 : Dry (s.row (t+10))) : Walk g215 (s.row (t+10)) :=
  advance (v162 s t u0 u3 u4) (s.step (t+9)) (s.free (t+9)) ex215 (Or.inr ⟨rfl, u10⟩)

private theorem v216 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) : Walk g216 (s.row (t+10)) :=
  advance (v162 s t u0 u3 u4) (s.step (t+9)) (s.free (t+9)) ex216 (Or.inl rfl)

private theorem v217 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g217 (s.row (t+10)) :=
  advance (v163 s t u0 u3 u5 u7) (s.step (t+9)) (s.free (t+9)) ex217 (Or.inr ⟨rfl, u10⟩)

private theorem v218 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g218 (s.row (t+10)) :=
  advance (v163 s t u0 u3 u5 u7) (s.step (t+9)) (s.free (t+9)) ex218 (Or.inl rfl)

private theorem v219 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g219 (s.row (t+10)) :=
  advance (v164 s t u0 u3 u5 u8) (s.step (t+9)) (s.free (t+9)) ex219 (Or.inr ⟨rfl, u10⟩)

private theorem v220 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g220 (s.row (t+10)) :=
  advance (v164 s t u0 u3 u5 u8) (s.step (t+9)) (s.free (t+9)) ex220 (Or.inl rfl)

private theorem v221 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g221 (s.row (t+10)) :=
  advance (v165 s t u0 u3 u5 u9) (s.step (t+9)) (s.free (t+9)) ex221 (Or.inl rfl)

private theorem v222 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g222 (s.row (t+10)) :=
  advance (v166 s t u0 u3 u6 u8) (s.step (t+9)) (s.free (t+9)) ex222 (Or.inr ⟨rfl, u10⟩)

private theorem v223 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g223 (s.row (t+10)) :=
  advance (v166 s t u0 u3 u6 u8) (s.step (t+9)) (s.free (t+9)) ex223 (Or.inl rfl)

private theorem v224 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g224 (s.row (t+10)) :=
  advance (v167 s t u0 u3 u6 u9) (s.step (t+9)) (s.free (t+9)) ex224 (Or.inl rfl)

private theorem v225 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g225 (s.row (t+10)) :=
  advance (v168 s t u0 u3 u7 u9) (s.step (t+9)) (s.free (t+9)) ex225 (Or.inl rfl)

private theorem v226 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g226 (s.row (t+10)) :=
  advance (v169 s t u0 u3 u7) (s.step (t+9)) (s.free (t+9)) ex226 (Or.inr ⟨rfl, u10⟩)

private theorem v227 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g227 (s.row (t+10)) :=
  advance (v171 s t u0 u4 u5) (s.step (t+9)) (s.free (t+9)) ex227 (Or.inl rfl)

private theorem v228 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g228 (s.row (t+10)) :=
  advance (v172 s t u0 u4 u6 u8) (s.step (t+9)) (s.free (t+9)) ex228 (Or.inl rfl)

private theorem v229 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g229 (s.row (t+10)) :=
  advance (v173 s t u0 u4 u6 u9) (s.step (t+9)) (s.free (t+9)) ex229 (Or.inl rfl)

private theorem v230 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g230 (s.row (t+10)) :=
  advance (v174 s t u0 u4 u6) (s.step (t+9)) (s.free (t+9)) ex230 (Or.inr ⟨rfl, u10⟩)

private theorem v231 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g231 (s.row (t+10)) :=
  advance (v175 s t u0 u4 u7) (s.step (t+9)) (s.free (t+9)) ex231 (Or.inr ⟨rfl, u10⟩)

private theorem v232 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g232 (s.row (t+10)) :=
  advance (v176 s t u0 u5 u6) (s.step (t+9)) (s.free (t+9)) ex232 (Or.inr ⟨rfl, u10⟩)

private theorem v233 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g233 (s.row (t+10)) :=
  advance (v177 s t u0 u5 u7 u9) (s.step (t+9)) (s.free (t+9)) ex233 (Or.inl rfl)

private theorem v234 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g234 (s.row (t+10)) :=
  advance (v178 s t u0 u5 u7) (s.step (t+9)) (s.free (t+9)) ex234 (Or.inr ⟨rfl, u10⟩)

private theorem v235 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) : Walk g235 (s.row (t+10)) :=
  advance (v179 s t u0 u6 u7) (s.step (t+9)) (s.free (t+9)) ex235 (Or.inl rfl)

private theorem v236 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u3 : Dry (s.row (t+3))) (u11 : Dry (s.row (t+11))) : Walk g236 (s.row (t+11)) :=
  advance (v181 s t u0 u1 u3) (s.step (t+10)) (s.free (t+10)) ex236 (Or.inr ⟨rfl, u11⟩)

private theorem v237 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g237 (s.row (t+11)) :=
  advance (v182 s t u0 u1 u5 u7) (s.step (t+10)) (s.free (t+10)) ex237 (Or.inl rfl)

private theorem v238 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g238 (s.row (t+11)) :=
  advance (v183 s t u0 u1 u5 u8) (s.step (t+10)) (s.free (t+10)) ex238 (Or.inl rfl)

private theorem v239 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) (u11 : Dry (s.row (t+11))) : Walk g239 (s.row (t+11)) :=
  advance (v184 s t u0 u1 u5 u9) (s.step (t+10)) (s.free (t+10)) ex239 (Or.inr ⟨rfl, u11⟩)

private theorem v240 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g240 (s.row (t+11)) :=
  advance (v184 s t u0 u1 u5 u9) (s.step (t+10)) (s.free (t+10)) ex240 (Or.inl rfl)

private theorem v241 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g241 (s.row (t+11)) :=
  advance (v185 s t u0 u1 u5 u10) (s.step (t+10)) (s.free (t+10)) ex241 (Or.inl rfl)

private theorem v242 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u11 : Dry (s.row (t+11))) : Walk g242 (s.row (t+11)) :=
  advance (v186 s t u0 u1 u5) (s.step (t+10)) (s.free (t+10)) ex242 (Or.inr ⟨rfl, u11⟩)

private theorem v243 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) : Walk g243 (s.row (t+11)) :=
  advance (v186 s t u0 u1 u5) (s.step (t+10)) (s.free (t+10)) ex243 (Or.inl rfl)

private theorem v244 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u11 : Dry (s.row (t+11))) : Walk g244 (s.row (t+11)) :=
  advance (v188 s t u0 u1 u6) (s.step (t+10)) (s.free (t+10)) ex244 (Or.inr ⟨rfl, u11⟩)

private theorem v245 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) : Walk g245 (s.row (t+11)) :=
  advance (v188 s t u0 u1 u6) (s.step (t+10)) (s.free (t+10)) ex245 (Or.inl rfl)

private theorem v246 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) : Walk g246 (s.row (t+11)) :=
  advance (v190 s t u0 u1 u7) (s.step (t+10)) (s.free (t+10)) ex246 (Or.inr ⟨rfl, u11⟩)

private theorem v247 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) : Walk g247 (s.row (t+11)) :=
  advance (v190 s t u0 u1 u7) (s.step (t+10)) (s.free (t+10)) ex247 (Or.inl rfl)

private theorem v248 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u8 : Dry (s.row (t+8))) (u11 : Dry (s.row (t+11))) : Walk g248 (s.row (t+11)) :=
  advance (v192 s t u0 u1 u8) (s.step (t+10)) (s.free (t+10)) ex248 (Or.inr ⟨rfl, u11⟩)

private theorem v249 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u8 : Dry (s.row (t+8))) : Walk g249 (s.row (t+11)) :=
  advance (v192 s t u0 u1 u8) (s.step (t+10)) (s.free (t+10)) ex249 (Or.inl rfl)

private theorem v250 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g250 (s.row (t+11)) :=
  advance (v193 s t u0 u2 u3 u7) (s.step (t+10)) (s.free (t+10)) ex250 (Or.inl rfl)

private theorem v251 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u11 : Dry (s.row (t+11))) : Walk g251 (s.row (t+11)) :=
  advance (v195 s t u0 u2 u3) (s.step (t+10)) (s.free (t+10)) ex251 (Or.inr ⟨rfl, u11⟩)

private theorem v252 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g252 (s.row (t+11)) :=
  advance (v196 s t u0 u2 u4 u7) (s.step (t+10)) (s.free (t+10)) ex252 (Or.inl rfl)

private theorem v253 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g253 (s.row (t+11)) :=
  advance (v197 s t u0 u2 u4 u8 u10) (s.step (t+10)) (s.free (t+10)) ex253 (Or.inl rfl)

private theorem v254 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g254 (s.row (t+11)) :=
  advance (v198 s t u0 u2 u4 u8) (s.step (t+10)) (s.free (t+10)) ex254 (Or.inl rfl)

private theorem v255 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) : Walk g255 (s.row (t+11)) :=
  advance (v200 s t u0 u2 u4 u9) (s.step (t+10)) (s.free (t+10)) ex255 (Or.inl rfl)

private theorem v256 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u10 : Dry (s.row (t+10))) : Walk g256 (s.row (t+11)) :=
  advance (v201 s t u0 u2 u4 u10) (s.step (t+10)) (s.free (t+10)) ex256 (Or.inl rfl)

private theorem v257 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u11 : Dry (s.row (t+11))) : Walk g257 (s.row (t+11)) :=
  advance (v202 s t u0 u2 u4) (s.step (t+10)) (s.free (t+10)) ex257 (Or.inr ⟨rfl, u11⟩)

private theorem v258 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) : Walk g258 (s.row (t+11)) :=
  advance (v203 s t u0 u2 u5 u7) (s.step (t+10)) (s.free (t+10)) ex258 (Or.inr ⟨rfl, u11⟩)

private theorem v259 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g259 (s.row (t+11)) :=
  advance (v203 s t u0 u2 u5 u7) (s.step (t+10)) (s.free (t+10)) ex259 (Or.inl rfl)

private theorem v260 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) (u11 : Dry (s.row (t+11))) : Walk g260 (s.row (t+11)) :=
  advance (v204 s t u0 u2 u5 u9) (s.step (t+10)) (s.free (t+10)) ex260 (Or.inr ⟨rfl, u11⟩)

private theorem v261 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g261 (s.row (t+11)) :=
  advance (v204 s t u0 u2 u5 u9) (s.step (t+10)) (s.free (t+10)) ex261 (Or.inl rfl)

private theorem v262 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) (u11 : Dry (s.row (t+11))) : Walk g262 (s.row (t+11)) :=
  advance (v205 s t u0 u2 u5 u10) (s.step (t+10)) (s.free (t+10)) ex262 (Or.inr ⟨rfl, u11⟩)

private theorem v263 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g263 (s.row (t+11)) :=
  advance (v205 s t u0 u2 u5 u10) (s.step (t+10)) (s.free (t+10)) ex263 (Or.inl rfl)

private theorem v264 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u11 : Dry (s.row (t+11))) : Walk g264 (s.row (t+11)) :=
  advance (v206 s t u0 u2 u5) (s.step (t+10)) (s.free (t+10)) ex264 (Or.inr ⟨rfl, u11⟩)

private theorem v265 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) : Walk g265 (s.row (t+11)) :=
  advance (v206 s t u0 u2 u5) (s.step (t+10)) (s.free (t+10)) ex265 (Or.inl rfl)

private theorem v266 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u11 : Dry (s.row (t+11))) : Walk g266 (s.row (t+11)) :=
  advance (v208 s t u0 u2 u6 u8) (s.step (t+10)) (s.free (t+10)) ex266 (Or.inr ⟨rfl, u11⟩)

private theorem v267 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g267 (s.row (t+11)) :=
  advance (v208 s t u0 u2 u6 u8) (s.step (t+10)) (s.free (t+10)) ex267 (Or.inl rfl)

private theorem v268 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u11 : Dry (s.row (t+11))) : Walk g268 (s.row (t+11)) :=
  advance (v209 s t u0 u2 u6 u9) (s.step (t+10)) (s.free (t+10)) ex268 (Or.inr ⟨rfl, u11⟩)

private theorem v269 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g269 (s.row (t+11)) :=
  advance (v209 s t u0 u2 u6 u9) (s.step (t+10)) (s.free (t+10)) ex269 (Or.inl rfl)

private theorem v270 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g270 (s.row (t+11)) :=
  advance (v210 s t u0 u2 u6 u10) (s.step (t+10)) (s.free (t+10)) ex270 (Or.inl rfl)

private theorem v271 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u11 : Dry (s.row (t+11))) : Walk g271 (s.row (t+11)) :=
  advance (v211 s t u0 u2 u6) (s.step (t+10)) (s.free (t+10)) ex271 (Or.inr ⟨rfl, u11⟩)

private theorem v272 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) (u11 : Dry (s.row (t+11))) : Walk g272 (s.row (t+11)) :=
  advance (v212 s t u0 u2 u7 u9) (s.step (t+10)) (s.free (t+10)) ex272 (Or.inr ⟨rfl, u11⟩)

private theorem v273 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g273 (s.row (t+11)) :=
  advance (v212 s t u0 u2 u7 u9) (s.step (t+10)) (s.free (t+10)) ex273 (Or.inl rfl)

private theorem v274 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g274 (s.row (t+11)) :=
  advance (v213 s t u0 u2 u7 u10) (s.step (t+10)) (s.free (t+10)) ex274 (Or.inl rfl)

private theorem v275 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g275 (s.row (t+11)) :=
  advance (v214 s t u0 u3 u4 u8) (s.step (t+10)) (s.free (t+10)) ex275 (Or.inl rfl)

private theorem v276 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) : Walk g276 (s.row (t+11)) :=
  advance (v216 s t u0 u3 u4) (s.step (t+10)) (s.free (t+10)) ex276 (Or.inl rfl)

private theorem v277 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) : Walk g277 (s.row (t+11)) :=
  advance (v218 s t u0 u3 u5 u7) (s.step (t+10)) (s.free (t+10)) ex277 (Or.inr ⟨rfl, u11⟩)

private theorem v278 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g278 (s.row (t+11)) :=
  advance (v220 s t u0 u3 u5 u8) (s.step (t+10)) (s.free (t+10)) ex278 (Or.inl rfl)

private theorem v279 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) (u11 : Dry (s.row (t+11))) : Walk g279 (s.row (t+11)) :=
  advance (v221 s t u0 u3 u5 u9) (s.step (t+10)) (s.free (t+10)) ex279 (Or.inr ⟨rfl, u11⟩)

private theorem v280 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g280 (s.row (t+11)) :=
  advance (v221 s t u0 u3 u5 u9) (s.step (t+10)) (s.free (t+10)) ex280 (Or.inl rfl)

private theorem v281 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u11 : Dry (s.row (t+11))) : Walk g281 (s.row (t+11)) :=
  advance (v223 s t u0 u3 u6 u8) (s.step (t+10)) (s.free (t+10)) ex281 (Or.inr ⟨rfl, u11⟩)

private theorem v282 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g282 (s.row (t+11)) :=
  advance (v223 s t u0 u3 u6 u8) (s.step (t+10)) (s.free (t+10)) ex282 (Or.inl rfl)

private theorem v283 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u11 : Dry (s.row (t+11))) : Walk g283 (s.row (t+11)) :=
  advance (v224 s t u0 u3 u6 u9) (s.step (t+10)) (s.free (t+10)) ex283 (Or.inr ⟨rfl, u11⟩)

private theorem v284 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g284 (s.row (t+11)) :=
  advance (v224 s t u0 u3 u6 u9) (s.step (t+10)) (s.free (t+10)) ex284 (Or.inl rfl)

private theorem v285 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) (u11 : Dry (s.row (t+11))) : Walk g285 (s.row (t+11)) :=
  advance (v225 s t u0 u3 u7 u9) (s.step (t+10)) (s.free (t+10)) ex285 (Or.inr ⟨rfl, u11⟩)

private theorem v286 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g286 (s.row (t+11)) :=
  advance (v225 s t u0 u3 u7 u9) (s.step (t+10)) (s.free (t+10)) ex286 (Or.inl rfl)

private theorem v287 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g287 (s.row (t+11)) :=
  advance (v226 s t u0 u3 u7 u10) (s.step (t+10)) (s.free (t+10)) ex287 (Or.inl rfl)

private theorem v288 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g288 (s.row (t+11)) :=
  advance (v227 s t u0 u4 u5) (s.step (t+10)) (s.free (t+10)) ex288 (Or.inl rfl)

private theorem v289 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u11 : Dry (s.row (t+11))) : Walk g289 (s.row (t+11)) :=
  advance (v228 s t u0 u4 u6 u8) (s.step (t+10)) (s.free (t+10)) ex289 (Or.inr ⟨rfl, u11⟩)

private theorem v290 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g290 (s.row (t+11)) :=
  advance (v228 s t u0 u4 u6 u8) (s.step (t+10)) (s.free (t+10)) ex290 (Or.inl rfl)

private theorem v291 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u11 : Dry (s.row (t+11))) : Walk g291 (s.row (t+11)) :=
  advance (v229 s t u0 u4 u6 u9) (s.step (t+10)) (s.free (t+10)) ex291 (Or.inr ⟨rfl, u11⟩)

private theorem v292 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g292 (s.row (t+11)) :=
  advance (v230 s t u0 u4 u6 u10) (s.step (t+10)) (s.free (t+10)) ex292 (Or.inl rfl)

private theorem v293 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g293 (s.row (t+11)) :=
  advance (v231 s t u0 u4 u7 u10) (s.step (t+10)) (s.free (t+10)) ex293 (Or.inl rfl)

private theorem v294 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g294 (s.row (t+11)) :=
  advance (v232 s t u0 u5 u6 u10) (s.step (t+10)) (s.free (t+10)) ex294 (Or.inl rfl)

private theorem v295 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g295 (s.row (t+11)) :=
  advance (v233 s t u0 u5 u7 u9) (s.step (t+10)) (s.free (t+10)) ex295 (Or.inl rfl)

private theorem v296 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g296 (s.row (t+11)) :=
  advance (v234 s t u0 u5 u7 u10) (s.step (t+10)) (s.free (t+10)) ex296 (Or.inl rfl)

private theorem v297 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) : Walk g297 (s.row (t+11)) :=
  advance (v235 s t u0 u6 u7) (s.step (t+10)) (s.free (t+10)) ex297 (Or.inr ⟨rfl, u11⟩)

private theorem v298 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g298 (s.row (t+12)) :=
  advance (v237 s t u0 u1 u5 u7) (s.step (t+11)) (s.free (t+11)) ex298 (Or.inl rfl)

private theorem v299 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g299 (s.row (t+12)) :=
  advance (v238 s t u0 u1 u5 u8) (s.step (t+11)) (s.free (t+11)) ex299 (Or.inl rfl)

private theorem v300 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) (u12 : Dry (s.row (t+12))) : Walk g300 (s.row (t+12)) :=
  advance (v240 s t u0 u1 u5 u9) (s.step (t+11)) (s.free (t+11)) ex300 (Or.inr ⟨rfl, u12⟩)

private theorem v301 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g301 (s.row (t+12)) :=
  advance (v241 s t u0 u1 u5 u10) (s.step (t+11)) (s.free (t+11)) ex301 (Or.inr ⟨rfl, u12⟩)

private theorem v302 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g302 (s.row (t+12)) :=
  advance (v241 s t u0 u1 u5 u10) (s.step (t+11)) (s.free (t+11)) ex302 (Or.inl rfl)

private theorem v303 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u11 : Dry (s.row (t+11))) : Walk g303 (s.row (t+12)) :=
  advance (v242 s t u0 u1 u5 u11) (s.step (t+11)) (s.free (t+11)) ex303 (Or.inl rfl)

private theorem v304 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u12 : Dry (s.row (t+12))) : Walk g304 (s.row (t+12)) :=
  advance (v243 s t u0 u1 u5) (s.step (t+11)) (s.free (t+11)) ex304 (Or.inr ⟨rfl, u12⟩)

private theorem v305 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u12 : Dry (s.row (t+12))) : Walk g305 (s.row (t+12)) :=
  advance (v245 s t u0 u1 u6) (s.step (t+11)) (s.free (t+11)) ex305 (Or.inr ⟨rfl, u12⟩)

private theorem v306 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) : Walk g306 (s.row (t+12)) :=
  advance (v245 s t u0 u1 u6) (s.step (t+11)) (s.free (t+11)) ex306 (Or.inl rfl)

private theorem v307 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u7 : Dry (s.row (t+7))) (u12 : Dry (s.row (t+12))) : Walk g307 (s.row (t+12)) :=
  advance (v247 s t u0 u1 u7) (s.step (t+11)) (s.free (t+11)) ex307 (Or.inr ⟨rfl, u12⟩)

private theorem v308 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g308 (s.row (t+12)) :=
  advance (v249 s t u0 u1 u8) (s.step (t+11)) (s.free (t+11)) ex308 (Or.inr ⟨rfl, u12⟩)

private theorem v309 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g309 (s.row (t+12)) :=
  advance (v250 s t u0 u2 u3 u7) (s.step (t+11)) (s.free (t+11)) ex309 (Or.inl rfl)

private theorem v310 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u12 : Dry (s.row (t+12))) : Walk g310 (s.row (t+12)) :=
  advance (v252 s t u0 u2 u4 u7) (s.step (t+11)) (s.free (t+11)) ex310 (Or.inr ⟨rfl, u12⟩)

private theorem v311 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) : Walk g311 (s.row (t+12)) :=
  advance (v252 s t u0 u2 u4 u7) (s.step (t+11)) (s.free (t+11)) ex311 (Or.inl rfl)

private theorem v312 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g312 (s.row (t+12)) :=
  advance (v253 s t u0 u2 u4 u8 u10) (s.step (t+11)) (s.free (t+11)) ex312 (Or.inl rfl)

private theorem v313 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g313 (s.row (t+12)) :=
  advance (v254 s t u0 u2 u4 u8) (s.step (t+11)) (s.free (t+11)) ex313 (Or.inr ⟨rfl, u12⟩)

private theorem v314 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g314 (s.row (t+12)) :=
  advance (v254 s t u0 u2 u4 u8) (s.step (t+11)) (s.free (t+11)) ex314 (Or.inl rfl)

private theorem v315 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) (u12 : Dry (s.row (t+12))) : Walk g315 (s.row (t+12)) :=
  advance (v255 s t u0 u2 u4 u9) (s.step (t+11)) (s.free (t+11)) ex315 (Or.inr ⟨rfl, u12⟩)

private theorem v316 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) : Walk g316 (s.row (t+12)) :=
  advance (v255 s t u0 u2 u4 u9) (s.step (t+11)) (s.free (t+11)) ex316 (Or.inl rfl)

private theorem v317 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g317 (s.row (t+12)) :=
  advance (v256 s t u0 u2 u4 u10) (s.step (t+11)) (s.free (t+11)) ex317 (Or.inr ⟨rfl, u12⟩)

private theorem v318 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u10 : Dry (s.row (t+10))) : Walk g318 (s.row (t+12)) :=
  advance (v256 s t u0 u2 u4 u10) (s.step (t+11)) (s.free (t+11)) ex318 (Or.inl rfl)

private theorem v319 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g319 (s.row (t+12)) :=
  advance (v259 s t u0 u2 u5 u7) (s.step (t+11)) (s.free (t+11)) ex319 (Or.inl rfl)

private theorem v320 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g320 (s.row (t+12)) :=
  advance (v261 s t u0 u2 u5 u9) (s.step (t+11)) (s.free (t+11)) ex320 (Or.inl rfl)

private theorem v321 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g321 (s.row (t+12)) :=
  advance (v263 s t u0 u2 u5 u10) (s.step (t+11)) (s.free (t+11)) ex321 (Or.inl rfl)

private theorem v322 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u11 : Dry (s.row (t+11))) : Walk g322 (s.row (t+12)) :=
  advance (v264 s t u0 u2 u5 u11) (s.step (t+11)) (s.free (t+11)) ex322 (Or.inl rfl)

private theorem v323 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u12 : Dry (s.row (t+12))) : Walk g323 (s.row (t+12)) :=
  advance (v265 s t u0 u2 u5) (s.step (t+11)) (s.free (t+11)) ex323 (Or.inr ⟨rfl, u12⟩)

private theorem v324 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) : Walk g324 (s.row (t+12)) :=
  advance (v265 s t u0 u2 u5) (s.step (t+11)) (s.free (t+11)) ex324 (Or.inl rfl)

private theorem v325 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g325 (s.row (t+12)) :=
  advance (v267 s t u0 u2 u6 u8) (s.step (t+11)) (s.free (t+11)) ex325 (Or.inl rfl)

private theorem v326 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u12 : Dry (s.row (t+12))) : Walk g326 (s.row (t+12)) :=
  advance (v269 s t u0 u2 u6 u9) (s.step (t+11)) (s.free (t+11)) ex326 (Or.inr ⟨rfl, u12⟩)

private theorem v327 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g327 (s.row (t+12)) :=
  advance (v269 s t u0 u2 u6 u9) (s.step (t+11)) (s.free (t+11)) ex327 (Or.inl rfl)

private theorem v328 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g328 (s.row (t+12)) :=
  advance (v270 s t u0 u2 u6 u10) (s.step (t+11)) (s.free (t+11)) ex328 (Or.inr ⟨rfl, u12⟩)

private theorem v329 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g329 (s.row (t+12)) :=
  advance (v270 s t u0 u2 u6 u10) (s.step (t+11)) (s.free (t+11)) ex329 (Or.inl rfl)

private theorem v330 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u11 : Dry (s.row (t+11))) : Walk g330 (s.row (t+12)) :=
  advance (v271 s t u0 u2 u6 u11) (s.step (t+11)) (s.free (t+11)) ex330 (Or.inl rfl)

private theorem v331 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g331 (s.row (t+12)) :=
  advance (v273 s t u0 u2 u7 u9) (s.step (t+11)) (s.free (t+11)) ex331 (Or.inl rfl)

private theorem v332 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g332 (s.row (t+12)) :=
  advance (v274 s t u0 u2 u7 u10) (s.step (t+11)) (s.free (t+11)) ex332 (Or.inr ⟨rfl, u12⟩)

private theorem v333 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g333 (s.row (t+12)) :=
  advance (v274 s t u0 u2 u7 u10) (s.step (t+11)) (s.free (t+11)) ex333 (Or.inl rfl)

private theorem v334 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g334 (s.row (t+12)) :=
  advance (v275 s t u0 u3 u4 u8) (s.step (t+11)) (s.free (t+11)) ex334 (Or.inl rfl)

private theorem v335 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u12 : Dry (s.row (t+12))) : Walk g335 (s.row (t+12)) :=
  advance (v276 s t u0 u3 u4) (s.step (t+11)) (s.free (t+11)) ex335 (Or.inr ⟨rfl, u12⟩)

private theorem v336 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g336 (s.row (t+12)) :=
  advance (v278 s t u0 u3 u5 u8) (s.step (t+11)) (s.free (t+11)) ex336 (Or.inl rfl)

private theorem v337 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g337 (s.row (t+12)) :=
  advance (v280 s t u0 u3 u5 u9) (s.step (t+11)) (s.free (t+11)) ex337 (Or.inl rfl)

private theorem v338 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g338 (s.row (t+12)) :=
  advance (v282 s t u0 u3 u6 u8) (s.step (t+11)) (s.free (t+11)) ex338 (Or.inr ⟨rfl, u12⟩)

private theorem v339 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g339 (s.row (t+12)) :=
  advance (v282 s t u0 u3 u6 u8) (s.step (t+11)) (s.free (t+11)) ex339 (Or.inl rfl)

private theorem v340 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u12 : Dry (s.row (t+12))) : Walk g340 (s.row (t+12)) :=
  advance (v284 s t u0 u3 u6 u9) (s.step (t+11)) (s.free (t+11)) ex340 (Or.inr ⟨rfl, u12⟩)

private theorem v341 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g341 (s.row (t+12)) :=
  advance (v284 s t u0 u3 u6 u9) (s.step (t+11)) (s.free (t+11)) ex341 (Or.inl rfl)

private theorem v342 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g342 (s.row (t+12)) :=
  advance (v286 s t u0 u3 u7 u9) (s.step (t+11)) (s.free (t+11)) ex342 (Or.inl rfl)

private theorem v343 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g343 (s.row (t+12)) :=
  advance (v287 s t u0 u3 u7 u10) (s.step (t+11)) (s.free (t+11)) ex343 (Or.inr ⟨rfl, u12⟩)

private theorem v344 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) : Walk g344 (s.row (t+12)) :=
  advance (v288 s t u0 u4 u5) (s.step (t+11)) (s.free (t+11)) ex344 (Or.inl rfl)

private theorem v345 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g345 (s.row (t+12)) :=
  advance (v290 s t u0 u4 u6 u8) (s.step (t+11)) (s.free (t+11)) ex345 (Or.inr ⟨rfl, u12⟩)

private theorem v346 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g346 (s.row (t+12)) :=
  advance (v292 s t u0 u4 u6 u10) (s.step (t+11)) (s.free (t+11)) ex346 (Or.inl rfl)

private theorem v347 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g347 (s.row (t+12)) :=
  advance (v293 s t u0 u4 u7 u10) (s.step (t+11)) (s.free (t+11)) ex347 (Or.inr ⟨rfl, u12⟩)

private theorem v348 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g348 (s.row (t+12)) :=
  advance (v293 s t u0 u4 u7 u10) (s.step (t+11)) (s.free (t+11)) ex348 (Or.inl rfl)

private theorem v349 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g349 (s.row (t+12)) :=
  advance (v294 s t u0 u5 u6 u10) (s.step (t+11)) (s.free (t+11)) ex349 (Or.inr ⟨rfl, u12⟩)

private theorem v350 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g350 (s.row (t+12)) :=
  advance (v294 s t u0 u5 u6 u10) (s.step (t+11)) (s.free (t+11)) ex350 (Or.inl rfl)

private theorem v351 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) : Walk g351 (s.row (t+12)) :=
  advance (v295 s t u0 u5 u7 u9) (s.step (t+11)) (s.free (t+11)) ex351 (Or.inl rfl)

private theorem v352 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g352 (s.row (t+12)) :=
  advance (v296 s t u0 u5 u7 u10) (s.step (t+11)) (s.free (t+11)) ex352 (Or.inr ⟨rfl, u12⟩)

private theorem v353 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) : Walk g353 (s.row (t+12)) :=
  advance (v297 s t u0 u6 u7 u11) (s.step (t+11)) (s.free (t+11)) ex353 (Or.inl rfl)

private theorem v354 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g354 (s.row (t+13)) :=
  advance (v298 s t u0 u1 u5 u7) (s.step (t+12)) (s.free (t+12)) ex354 (Or.inl rfl)

private theorem v355 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) (u13 : Dry (s.row (t+13))) : Walk g355 (s.row (t+13)) :=
  advance (v299 s t u0 u1 u5 u8) (s.step (t+12)) (s.free (t+12)) ex355 (Or.inr ⟨rfl, u13⟩)

private theorem v356 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g356 (s.row (t+13)) :=
  advance (v299 s t u0 u1 u5 u8) (s.step (t+12)) (s.free (t+12)) ex356 (Or.inl rfl)

private theorem v357 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) (u13 : Dry (s.row (t+13))) : Walk g357 (s.row (t+13)) :=
  advance (v302 s t u0 u1 u5 u10) (s.step (t+12)) (s.free (t+12)) ex357 (Or.inr ⟨rfl, u13⟩)

private theorem v358 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g358 (s.row (t+13)) :=
  advance (v302 s t u0 u1 u5 u10) (s.step (t+12)) (s.free (t+12)) ex358 (Or.inl rfl)

private theorem v359 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u11 : Dry (s.row (t+11))) (u13 : Dry (s.row (t+13))) : Walk g359 (s.row (t+13)) :=
  advance (v303 s t u0 u1 u5 u11) (s.step (t+12)) (s.free (t+12)) ex359 (Or.inr ⟨rfl, u13⟩)

private theorem v360 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u12 : Dry (s.row (t+12))) (u13 : Dry (s.row (t+13))) : Walk g360 (s.row (t+13)) :=
  advance (v304 s t u0 u1 u5 u12) (s.step (t+12)) (s.free (t+12)) ex360 (Or.inr ⟨rfl, u13⟩)

private theorem v361 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u12 : Dry (s.row (t+12))) : Walk g361 (s.row (t+13)) :=
  advance (v305 s t u0 u1 u6 u12) (s.step (t+12)) (s.free (t+12)) ex361 (Or.inl rfl)

private theorem v362 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u13 : Dry (s.row (t+13))) : Walk g362 (s.row (t+13)) :=
  advance (v306 s t u0 u1 u6) (s.step (t+12)) (s.free (t+12)) ex362 (Or.inr ⟨rfl, u13⟩)

private theorem v363 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u13 : Dry (s.row (t+13))) : Walk g363 (s.row (t+13)) :=
  advance (v309 s t u0 u2 u3 u7) (s.step (t+12)) (s.free (t+12)) ex363 (Or.inr ⟨rfl, u13⟩)

private theorem v364 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g364 (s.row (t+13)) :=
  advance (v309 s t u0 u2 u3 u7) (s.step (t+12)) (s.free (t+12)) ex364 (Or.inl rfl)

private theorem v365 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u13 : Dry (s.row (t+13))) : Walk g365 (s.row (t+13)) :=
  advance (v311 s t u0 u2 u4 u7) (s.step (t+12)) (s.free (t+12)) ex365 (Or.inr ⟨rfl, u13⟩)

private theorem v366 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g366 (s.row (t+13)) :=
  advance (v312 s t u0 u2 u4 u8 u10) (s.step (t+12)) (s.free (t+12)) ex366 (Or.inl rfl)

private theorem v367 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g367 (s.row (t+13)) :=
  advance (v313 s t u0 u2 u4 u8 u12) (s.step (t+12)) (s.free (t+12)) ex367 (Or.inl rfl)

private theorem v368 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u13 : Dry (s.row (t+13))) : Walk g368 (s.row (t+13)) :=
  advance (v314 s t u0 u2 u4 u8) (s.step (t+12)) (s.free (t+12)) ex368 (Or.inr ⟨rfl, u13⟩)

private theorem v369 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g369 (s.row (t+13)) :=
  advance (v314 s t u0 u2 u4 u8) (s.step (t+12)) (s.free (t+12)) ex369 (Or.inl rfl)

private theorem v370 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) (u13 : Dry (s.row (t+13))) : Walk g370 (s.row (t+13)) :=
  advance (v316 s t u0 u2 u4 u9) (s.step (t+12)) (s.free (t+12)) ex370 (Or.inr ⟨rfl, u13⟩)

private theorem v371 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) : Walk g371 (s.row (t+13)) :=
  advance (v316 s t u0 u2 u4 u9) (s.step (t+12)) (s.free (t+12)) ex371 (Or.inl rfl)

private theorem v372 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u10 : Dry (s.row (t+10))) (u13 : Dry (s.row (t+13))) : Walk g372 (s.row (t+13)) :=
  advance (v318 s t u0 u2 u4 u10) (s.step (t+12)) (s.free (t+12)) ex372 (Or.inr ⟨rfl, u13⟩)

private theorem v373 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u10 : Dry (s.row (t+10))) : Walk g373 (s.row (t+13)) :=
  advance (v318 s t u0 u2 u4 u10) (s.step (t+12)) (s.free (t+12)) ex373 (Or.inl rfl)

private theorem v374 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g374 (s.row (t+13)) :=
  advance (v319 s t u0 u2 u5 u7) (s.step (t+12)) (s.free (t+12)) ex374 (Or.inl rfl)

private theorem v375 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) (u13 : Dry (s.row (t+13))) : Walk g375 (s.row (t+13)) :=
  advance (v320 s t u0 u2 u5 u9) (s.step (t+12)) (s.free (t+12)) ex375 (Or.inr ⟨rfl, u13⟩)

private theorem v376 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) : Walk g376 (s.row (t+13)) :=
  advance (v320 s t u0 u2 u5 u9) (s.step (t+12)) (s.free (t+12)) ex376 (Or.inl rfl)

private theorem v377 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) (u13 : Dry (s.row (t+13))) : Walk g377 (s.row (t+13)) :=
  advance (v321 s t u0 u2 u5 u10) (s.step (t+12)) (s.free (t+12)) ex377 (Or.inr ⟨rfl, u13⟩)

private theorem v378 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g378 (s.row (t+13)) :=
  advance (v321 s t u0 u2 u5 u10) (s.step (t+12)) (s.free (t+12)) ex378 (Or.inl rfl)

private theorem v379 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u11 : Dry (s.row (t+11))) (u13 : Dry (s.row (t+13))) : Walk g379 (s.row (t+13)) :=
  advance (v322 s t u0 u2 u5 u11) (s.step (t+12)) (s.free (t+12)) ex379 (Or.inr ⟨rfl, u13⟩)

private theorem v380 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u13 : Dry (s.row (t+13))) : Walk g380 (s.row (t+13)) :=
  advance (v324 s t u0 u2 u5) (s.step (t+12)) (s.free (t+12)) ex380 (Or.inr ⟨rfl, u13⟩)

private theorem v381 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u13 : Dry (s.row (t+13))) : Walk g381 (s.row (t+13)) :=
  advance (v325 s t u0 u2 u6 u8) (s.step (t+12)) (s.free (t+12)) ex381 (Or.inr ⟨rfl, u13⟩)

private theorem v382 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g382 (s.row (t+13)) :=
  advance (v325 s t u0 u2 u6 u8) (s.step (t+12)) (s.free (t+12)) ex382 (Or.inl rfl)

private theorem v383 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u13 : Dry (s.row (t+13))) : Walk g383 (s.row (t+13)) :=
  advance (v327 s t u0 u2 u6 u9) (s.step (t+12)) (s.free (t+12)) ex383 (Or.inr ⟨rfl, u13⟩)

private theorem v384 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g384 (s.row (t+13)) :=
  advance (v327 s t u0 u2 u6 u9) (s.step (t+12)) (s.free (t+12)) ex384 (Or.inl rfl)

private theorem v385 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g385 (s.row (t+13)) :=
  advance (v328 s t u0 u2 u6 u10 u12) (s.step (t+12)) (s.free (t+12)) ex385 (Or.inl rfl)

private theorem v386 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u13 : Dry (s.row (t+13))) : Walk g386 (s.row (t+13)) :=
  advance (v329 s t u0 u2 u6 u10) (s.step (t+12)) (s.free (t+12)) ex386 (Or.inr ⟨rfl, u13⟩)

private theorem v387 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u11 : Dry (s.row (t+11))) (u13 : Dry (s.row (t+13))) : Walk g387 (s.row (t+13)) :=
  advance (v330 s t u0 u2 u6 u11) (s.step (t+12)) (s.free (t+12)) ex387 (Or.inr ⟨rfl, u13⟩)

private theorem v388 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u11 : Dry (s.row (t+11))) : Walk g388 (s.row (t+13)) :=
  advance (v330 s t u0 u2 u6 u11) (s.step (t+12)) (s.free (t+12)) ex388 (Or.inl rfl)

private theorem v389 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) (u13 : Dry (s.row (t+13))) : Walk g389 (s.row (t+13)) :=
  advance (v331 s t u0 u2 u7 u9) (s.step (t+12)) (s.free (t+12)) ex389 (Or.inr ⟨rfl, u13⟩)

private theorem v390 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) (u13 : Dry (s.row (t+13))) : Walk g390 (s.row (t+13)) :=
  advance (v333 s t u0 u2 u7 u10) (s.step (t+12)) (s.free (t+12)) ex390 (Or.inr ⟨rfl, u13⟩)

private theorem v391 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) : Walk g391 (s.row (t+13)) :=
  advance (v334 s t u0 u3 u4 u8) (s.step (t+12)) (s.free (t+12)) ex391 (Or.inl rfl)

private theorem v392 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g392 (s.row (t+13)) :=
  advance (v336 s t u0 u3 u5 u8) (s.step (t+12)) (s.free (t+12)) ex392 (Or.inl rfl)

private theorem v393 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) (u13 : Dry (s.row (t+13))) : Walk g393 (s.row (t+13)) :=
  advance (v337 s t u0 u3 u5 u9) (s.step (t+12)) (s.free (t+12)) ex393 (Or.inr ⟨rfl, u13⟩)

private theorem v394 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u13 : Dry (s.row (t+13))) : Walk g394 (s.row (t+13)) :=
  advance (v339 s t u0 u3 u6 u8) (s.step (t+12)) (s.free (t+12)) ex394 (Or.inr ⟨rfl, u13⟩)

private theorem v395 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g395 (s.row (t+13)) :=
  advance (v339 s t u0 u3 u6 u8) (s.step (t+12)) (s.free (t+12)) ex395 (Or.inl rfl)

private theorem v396 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u12 : Dry (s.row (t+12))) : Walk g396 (s.row (t+13)) :=
  advance (v340 s t u0 u3 u6 u9 u12) (s.step (t+12)) (s.free (t+12)) ex396 (Or.inl rfl)

private theorem v397 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u13 : Dry (s.row (t+13))) : Walk g397 (s.row (t+13)) :=
  advance (v341 s t u0 u3 u6 u9) (s.step (t+12)) (s.free (t+12)) ex397 (Or.inr ⟨rfl, u13⟩)

private theorem v398 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) : Walk g398 (s.row (t+13)) :=
  advance (v341 s t u0 u3 u6 u9) (s.step (t+12)) (s.free (t+12)) ex398 (Or.inl rfl)

private theorem v399 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) (u13 : Dry (s.row (t+13))) : Walk g399 (s.row (t+13)) :=
  advance (v342 s t u0 u3 u7 u9) (s.step (t+12)) (s.free (t+12)) ex399 (Or.inr ⟨rfl, u13⟩)

private theorem v400 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u5 : Dry (s.row (t+5))) (u13 : Dry (s.row (t+13))) : Walk g400 (s.row (t+13)) :=
  advance (v344 s t u0 u4 u5) (s.step (t+12)) (s.free (t+12)) ex400 (Or.inr ⟨rfl, u13⟩)

private theorem v401 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g401 (s.row (t+13)) :=
  advance (v345 s t u0 u4 u6 u8 u12) (s.step (t+12)) (s.free (t+12)) ex401 (Or.inl rfl)

private theorem v402 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g402 (s.row (t+13)) :=
  advance (v346 s t u0 u4 u6 u10) (s.step (t+12)) (s.free (t+12)) ex402 (Or.inl rfl)

private theorem v403 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) (u13 : Dry (s.row (t+13))) : Walk g403 (s.row (t+13)) :=
  advance (v348 s t u0 u4 u7 u10) (s.step (t+12)) (s.free (t+12)) ex403 (Or.inr ⟨rfl, u13⟩)

private theorem v404 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) : Walk g404 (s.row (t+13)) :=
  advance (v348 s t u0 u4 u7 u10) (s.step (t+12)) (s.free (t+12)) ex404 (Or.inl rfl)

private theorem v405 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) : Walk g405 (s.row (t+13)) :=
  advance (v350 s t u0 u5 u6 u10) (s.step (t+12)) (s.free (t+12)) ex405 (Or.inl rfl)

private theorem v406 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u9 : Dry (s.row (t+9))) (u13 : Dry (s.row (t+13))) : Walk g406 (s.row (t+13)) :=
  advance (v351 s t u0 u5 u7 u9) (s.step (t+12)) (s.free (t+12)) ex406 (Or.inr ⟨rfl, u13⟩)

private theorem v407 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) (u13 : Dry (s.row (t+13))) : Walk g407 (s.row (t+13)) :=
  advance (v353 s t u0 u6 u7 u11) (s.step (t+12)) (s.free (t+12)) ex407 (Or.inr ⟨rfl, u13⟩)

private theorem v408 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) : Walk g408 (s.row (t+13)) :=
  advance (v353 s t u0 u6 u7 u11) (s.step (t+12)) (s.free (t+12)) ex408 (Or.inl rfl)

private theorem v409 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g409 (s.row (t+14)) :=
  advance (v354 s t u0 u1 u5 u7) (s.step (t+13)) (s.free (t+13)) ex409 (Or.inl rfl)

private theorem v410 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g410 (s.row (t+14)) :=
  advance (v356 s t u0 u1 u5 u8) (s.step (t+13)) (s.free (t+13)) ex410 (Or.inr ⟨rfl, u14⟩)

private theorem v411 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) : Walk g411 (s.row (t+14)) :=
  advance (v356 s t u0 u1 u5 u8) (s.step (t+13)) (s.free (t+13)) ex411 (Or.inl rfl)

private theorem v412 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) (u14 : Dry (s.row (t+14))) : Walk g412 (s.row (t+14)) :=
  advance (v358 s t u0 u1 u5 u10) (s.step (t+13)) (s.free (t+13)) ex412 (Or.inr ⟨rfl, u14⟩)

private theorem v413 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g413 (s.row (t+14)) :=
  advance (v358 s t u0 u1 u5 u10) (s.step (t+13)) (s.free (t+13)) ex413 (Or.inl rfl)

private theorem v414 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u12 : Dry (s.row (t+12))) (u14 : Dry (s.row (t+14))) : Walk g414 (s.row (t+14)) :=
  advance (v361 s t u0 u1 u6 u12) (s.step (t+13)) (s.free (t+13)) ex414 (Or.inr ⟨rfl, u14⟩)

private theorem v415 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u12 : Dry (s.row (t+12))) : Walk g415 (s.row (t+14)) :=
  advance (v361 s t u0 u1 u6 u12) (s.step (t+13)) (s.free (t+13)) ex415 (Or.inl rfl)

private theorem v416 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u14 : Dry (s.row (t+14))) : Walk g416 (s.row (t+14)) :=
  advance (v364 s t u0 u2 u3 u7) (s.step (t+13)) (s.free (t+13)) ex416 (Or.inr ⟨rfl, u14⟩)

private theorem v417 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) : Walk g417 (s.row (t+14)) :=
  advance (v364 s t u0 u2 u3 u7) (s.step (t+13)) (s.free (t+13)) ex417 (Or.inl rfl)

private theorem v418 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g418 (s.row (t+14)) :=
  advance (v366 s t u0 u2 u4 u8 u10) (s.step (t+13)) (s.free (t+13)) ex418 (Or.inl rfl)

private theorem v419 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) (u14 : Dry (s.row (t+14))) : Walk g419 (s.row (t+14)) :=
  advance (v367 s t u0 u2 u4 u8 u12) (s.step (t+13)) (s.free (t+13)) ex419 (Or.inr ⟨rfl, u14⟩)

private theorem v420 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g420 (s.row (t+14)) :=
  advance (v367 s t u0 u2 u4 u8 u12) (s.step (t+13)) (s.free (t+13)) ex420 (Or.inl rfl)

private theorem v421 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g421 (s.row (t+14)) :=
  advance (v369 s t u0 u2 u4 u8) (s.step (t+13)) (s.free (t+13)) ex421 (Or.inr ⟨rfl, u14⟩)

private theorem v422 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u9 : Dry (s.row (t+9))) (u14 : Dry (s.row (t+14))) : Walk g422 (s.row (t+14)) :=
  advance (v371 s t u0 u2 u4 u9) (s.step (t+13)) (s.free (t+13)) ex422 (Or.inr ⟨rfl, u14⟩)

private theorem v423 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u10 : Dry (s.row (t+10))) (u14 : Dry (s.row (t+14))) : Walk g423 (s.row (t+14)) :=
  advance (v373 s t u0 u2 u4 u10) (s.step (t+13)) (s.free (t+13)) ex423 (Or.inr ⟨rfl, u14⟩)

private theorem v424 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) : Walk g424 (s.row (t+14)) :=
  advance (v374 s t u0 u2 u5 u7) (s.step (t+13)) (s.free (t+13)) ex424 (Or.inl rfl)

private theorem v425 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u9 : Dry (s.row (t+9))) (u14 : Dry (s.row (t+14))) : Walk g425 (s.row (t+14)) :=
  advance (v376 s t u0 u2 u5 u9) (s.step (t+13)) (s.free (t+13)) ex425 (Or.inr ⟨rfl, u14⟩)

private theorem v426 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) (u14 : Dry (s.row (t+14))) : Walk g426 (s.row (t+14)) :=
  advance (v378 s t u0 u2 u5 u10) (s.step (t+13)) (s.free (t+13)) ex426 (Or.inr ⟨rfl, u14⟩)

private theorem v427 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u13 : Dry (s.row (t+13))) : Walk g427 (s.row (t+14)) :=
  advance (v380 s t u0 u2 u5 u13) (s.step (t+13)) (s.free (t+13)) ex427 (Or.inl rfl)

private theorem v428 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g428 (s.row (t+14)) :=
  advance (v382 s t u0 u2 u6 u8) (s.step (t+13)) (s.free (t+13)) ex428 (Or.inr ⟨rfl, u14⟩)

private theorem v429 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) : Walk g429 (s.row (t+14)) :=
  advance (v382 s t u0 u2 u6 u8) (s.step (t+13)) (s.free (t+13)) ex429 (Or.inl rfl)

private theorem v430 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u14 : Dry (s.row (t+14))) : Walk g430 (s.row (t+14)) :=
  advance (v384 s t u0 u2 u6 u9) (s.step (t+13)) (s.free (t+13)) ex430 (Or.inr ⟨rfl, u14⟩)

private theorem v431 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g431 (s.row (t+14)) :=
  advance (v385 s t u0 u2 u6 u10 u12) (s.step (t+13)) (s.free (t+13)) ex431 (Or.inl rfl)

private theorem v432 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u11 : Dry (s.row (t+11))) (u14 : Dry (s.row (t+14))) : Walk g432 (s.row (t+14)) :=
  advance (v388 s t u0 u2 u6 u11) (s.step (t+13)) (s.free (t+13)) ex432 (Or.inr ⟨rfl, u14⟩)

private theorem v433 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g433 (s.row (t+14)) :=
  advance (v391 s t u0 u3 u4 u8) (s.step (t+13)) (s.free (t+13)) ex433 (Or.inr ⟨rfl, u14⟩)

private theorem v434 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g434 (s.row (t+14)) :=
  advance (v392 s t u0 u3 u5 u8) (s.step (t+13)) (s.free (t+13)) ex434 (Or.inr ⟨rfl, u14⟩)

private theorem v435 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g435 (s.row (t+14)) :=
  advance (v395 s t u0 u3 u6 u8) (s.step (t+13)) (s.free (t+13)) ex435 (Or.inr ⟨rfl, u14⟩)

private theorem v436 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u12 : Dry (s.row (t+12))) : Walk g436 (s.row (t+14)) :=
  advance (v396 s t u0 u3 u6 u9 u12) (s.step (t+13)) (s.free (t+13)) ex436 (Or.inl rfl)

private theorem v437 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u14 : Dry (s.row (t+14))) : Walk g437 (s.row (t+14)) :=
  advance (v398 s t u0 u3 u6 u9) (s.step (t+13)) (s.free (t+13)) ex437 (Or.inr ⟨rfl, u14⟩)

private theorem v438 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g438 (s.row (t+14)) :=
  advance (v401 s t u0 u4 u6 u8 u12) (s.step (t+13)) (s.free (t+13)) ex438 (Or.inl rfl)

private theorem v439 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u14 : Dry (s.row (t+14))) : Walk g439 (s.row (t+14)) :=
  advance (v402 s t u0 u4 u6 u10) (s.step (t+13)) (s.free (t+13)) ex439 (Or.inr ⟨rfl, u14⟩)

private theorem v440 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u7 : Dry (s.row (t+7))) (u10 : Dry (s.row (t+10))) (u14 : Dry (s.row (t+14))) : Walk g440 (s.row (t+14)) :=
  advance (v404 s t u0 u4 u7 u10) (s.step (t+13)) (s.free (t+13)) ex440 (Or.inr ⟨rfl, u14⟩)

private theorem v441 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u5 : Dry (s.row (t+5))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u14 : Dry (s.row (t+14))) : Walk g441 (s.row (t+14)) :=
  advance (v405 s t u0 u5 u6 u10) (s.step (t+13)) (s.free (t+13)) ex441 (Or.inr ⟨rfl, u14⟩)

private theorem v442 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) : Walk g442 (s.row (t+14)) :=
  advance (v408 s t u0 u6 u7 u11) (s.step (t+13)) (s.free (t+13)) ex442 (Or.inl rfl)

private theorem v443 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u15 : Dry (s.row (t+15))) : Walk g443 (s.row (t+15)) :=
  advance (v409 s t u0 u1 u5 u7) (s.step (t+14)) (s.free (t+14)) ex443 (Or.inr ⟨rfl, u15⟩)

private theorem v444 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u8 : Dry (s.row (t+8))) (u15 : Dry (s.row (t+15))) : Walk g444 (s.row (t+15)) :=
  advance (v411 s t u0 u1 u5 u8) (s.step (t+14)) (s.free (t+14)) ex444 (Or.inr ⟨rfl, u15⟩)

private theorem v445 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) (u15 : Dry (s.row (t+15))) : Walk g445 (s.row (t+15)) :=
  advance (v413 s t u0 u1 u5 u10) (s.step (t+14)) (s.free (t+14)) ex445 (Or.inr ⟨rfl, u15⟩)

private theorem v446 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) : Walk g446 (s.row (t+15)) :=
  advance (v413 s t u0 u1 u5 u10) (s.step (t+14)) (s.free (t+14)) ex446 (Or.inl rfl)

private theorem v447 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u6 : Dry (s.row (t+6))) (u12 : Dry (s.row (t+12))) (u15 : Dry (s.row (t+15))) : Walk g447 (s.row (t+15)) :=
  advance (v415 s t u0 u1 u6 u12) (s.step (t+14)) (s.free (t+14)) ex447 (Or.inr ⟨rfl, u15⟩)

private theorem v448 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u3 : Dry (s.row (t+3))) (u7 : Dry (s.row (t+7))) (u15 : Dry (s.row (t+15))) : Walk g448 (s.row (t+15)) :=
  advance (v417 s t u0 u2 u3 u7) (s.step (t+14)) (s.free (t+14)) ex448 (Or.inr ⟨rfl, u15⟩)

private theorem v449 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g449 (s.row (t+15)) :=
  advance (v418 s t u0 u2 u4 u8 u10) (s.step (t+14)) (s.free (t+14)) ex449 (Or.inl rfl)

private theorem v450 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g450 (s.row (t+15)) :=
  advance (v420 s t u0 u2 u4 u8 u12) (s.step (t+14)) (s.free (t+14)) ex450 (Or.inl rfl)

private theorem v451 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g451 (s.row (t+15)) :=
  advance (v421 s t u0 u2 u4 u8 u14) (s.step (t+14)) (s.free (t+14)) ex451 (Or.inl rfl)

private theorem v452 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u7 : Dry (s.row (t+7))) (u15 : Dry (s.row (t+15))) : Walk g452 (s.row (t+15)) :=
  advance (v424 s t u0 u2 u5 u7) (s.step (t+14)) (s.free (t+14)) ex452 (Or.inr ⟨rfl, u15⟩)

private theorem v453 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u13 : Dry (s.row (t+13))) : Walk g453 (s.row (t+15)) :=
  advance (v427 s t u0 u2 u5 u13) (s.step (t+14)) (s.free (t+14)) ex453 (Or.inl rfl)

private theorem v454 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g454 (s.row (t+15)) :=
  advance (v428 s t u0 u2 u6 u8 u14) (s.step (t+14)) (s.free (t+14)) ex454 (Or.inl rfl)

private theorem v455 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u15 : Dry (s.row (t+15))) : Walk g455 (s.row (t+15)) :=
  advance (v429 s t u0 u2 u6 u8) (s.step (t+14)) (s.free (t+14)) ex455 (Or.inr ⟨rfl, u15⟩)

private theorem v456 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g456 (s.row (t+15)) :=
  advance (v431 s t u0 u2 u6 u10 u12) (s.step (t+14)) (s.free (t+14)) ex456 (Or.inl rfl)

private theorem v457 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u3 : Dry (s.row (t+3))) (u6 : Dry (s.row (t+6))) (u9 : Dry (s.row (t+9))) (u12 : Dry (s.row (t+12))) (u15 : Dry (s.row (t+15))) : Walk g457 (s.row (t+15)) :=
  advance (v436 s t u0 u3 u6 u9 u12) (s.step (t+14)) (s.free (t+14)) ex457 (Or.inr ⟨rfl, u15⟩)

private theorem v458 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) : Walk g458 (s.row (t+15)) :=
  advance (v438 s t u0 u4 u6 u8 u12) (s.step (t+14)) (s.free (t+14)) ex458 (Or.inl rfl)

private theorem v459 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u6 : Dry (s.row (t+6))) (u7 : Dry (s.row (t+7))) (u11 : Dry (s.row (t+11))) (u15 : Dry (s.row (t+15))) : Walk g459 (s.row (t+15)) :=
  advance (v442 s t u0 u6 u7 u11) (s.step (t+14)) (s.free (t+14)) ex459 (Or.inr ⟨rfl, u15⟩)

private theorem v460 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u1 : Dry (s.row (t+1))) (u5 : Dry (s.row (t+5))) (u10 : Dry (s.row (t+10))) (u16 : Dry (s.row (t+16))) : Walk g460 (s.row (t+16)) :=
  advance (v446 s t u0 u1 u5 u10) (s.step (t+15)) (s.free (t+15)) ex460 (Or.inr ⟨rfl, u16⟩)

private theorem v461 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g461 (s.row (t+16)) :=
  advance (v449 s t u0 u2 u4 u8 u10) (s.step (t+15)) (s.free (t+15)) ex461 (Or.inl rfl)

private theorem v462 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) (u16 : Dry (s.row (t+16))) : Walk g462 (s.row (t+16)) :=
  advance (v450 s t u0 u2 u4 u8 u12) (s.step (t+15)) (s.free (t+15)) ex462 (Or.inr ⟨rfl, u16⟩)

private theorem v463 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) (u16 : Dry (s.row (t+16))) : Walk g463 (s.row (t+16)) :=
  advance (v451 s t u0 u2 u4 u8 u14) (s.step (t+15)) (s.free (t+15)) ex463 (Or.inr ⟨rfl, u16⟩)

private theorem v464 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u5 : Dry (s.row (t+5))) (u13 : Dry (s.row (t+13))) (u16 : Dry (s.row (t+16))) : Walk g464 (s.row (t+16)) :=
  advance (v453 s t u0 u2 u5 u13) (s.step (t+15)) (s.free (t+15)) ex464 (Or.inr ⟨rfl, u16⟩)

private theorem v465 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) (u16 : Dry (s.row (t+16))) : Walk g465 (s.row (t+16)) :=
  advance (v454 s t u0 u2 u6 u8 u14) (s.step (t+15)) (s.free (t+15)) ex465 (Or.inr ⟨rfl, u16⟩)

private theorem v466 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g466 (s.row (t+16)) :=
  advance (v454 s t u0 u2 u6 u8 u14) (s.step (t+15)) (s.free (t+15)) ex466 (Or.inl rfl)

private theorem v467 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g467 (s.row (t+16)) :=
  advance (v456 s t u0 u2 u6 u10 u12) (s.step (t+15)) (s.free (t+15)) ex467 (Or.inl rfl)

private theorem v468 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u4 : Dry (s.row (t+4))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u12 : Dry (s.row (t+12))) (u16 : Dry (s.row (t+16))) : Walk g468 (s.row (t+16)) :=
  advance (v458 s t u0 u4 u6 u8 u12) (s.step (t+15)) (s.free (t+15)) ex468 (Or.inr ⟨rfl, u16⟩)

private theorem v469 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) : Walk g469 (s.row (t+17)) :=
  advance (v461 s t u0 u2 u4 u8 u10) (s.step (t+16)) (s.free (t+16)) ex469 (Or.inl rfl)

private theorem v470 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) (u17 : Dry (s.row (t+17))) : Walk g470 (s.row (t+17)) :=
  advance (v466 s t u0 u2 u6 u8 u14) (s.step (t+16)) (s.free (t+16)) ex470 (Or.inr ⟨rfl, u17⟩)

private theorem v471 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) : Walk g471 (s.row (t+17)) :=
  advance (v466 s t u0 u2 u6 u8 u14) (s.step (t+16)) (s.free (t+16)) ex471 (Or.inl rfl)

private theorem v472 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) : Walk g472 (s.row (t+17)) :=
  advance (v467 s t u0 u2 u6 u10 u12) (s.step (t+16)) (s.free (t+16)) ex472 (Or.inl rfl)

private theorem v473 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u4 : Dry (s.row (t+4))) (u8 : Dry (s.row (t+8))) (u10 : Dry (s.row (t+10))) (u18 : Dry (s.row (t+18))) : Walk g473 (s.row (t+18)) :=
  advance (v469 s t u0 u2 u4 u8 u10) (s.step (t+17)) (s.free (t+17)) ex473 (Or.inr ⟨rfl, u18⟩)

private theorem v474 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u8 : Dry (s.row (t+8))) (u14 : Dry (s.row (t+14))) (u18 : Dry (s.row (t+18))) : Walk g474 (s.row (t+18)) :=
  advance (v471 s t u0 u2 u6 u8 u14) (s.step (t+17)) (s.free (t+17)) ex474 (Or.inr ⟨rfl, u18⟩)

private theorem v475 (s : Stream) (t : Nat) (u0 : Dry (s.row (t+0))) (u2 : Dry (s.row (t+2))) (u6 : Dry (s.row (t+6))) (u10 : Dry (s.row (t+10))) (u12 : Dry (s.row (t+12))) (u18 : Dry (s.row (t+18))) : Walk g475 (s.row (t+18)) :=
  advance (v472 s t u0 u2 u6 u10 u12) (s.step (t+17)) (s.free (t+17)) ex475 (Or.inr ⟨rfl, u18⟩)

private theorem t0 : Blocked patterns 0 1 := by
  apply leaf
  intro s t u
  exact s.free (t+2) (collapse (v3 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 2 (by decide +kernel))) (by decide +kernel))

private theorem t1 : Blocked patterns 1 2 := by
  apply leaf
  intro s t u
  exact s.free (t+5) (collapse (v23 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel))) (by decide +kernel))

private theorem t2 : Blocked patterns 2 3 := by
  apply leaf
  intro s t u
  exact s.free (t+6) (collapse (v40 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel))) (by decide +kernel))

private theorem t3 : Blocked patterns 3 4 := by
  apply leaf
  intro s t u
  exact s.free (t+7) (collapse (v65 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 3 (by decide +kernel)) (u 7 (by decide +kernel))) (by decide +kernel))

private theorem t4 : Blocked patterns 4 5 := by
  apply leaf
  intro s t u
  exact s.free (t+8) (collapse (v95 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 3 (by decide +kernel)) (u 8 (by decide +kernel))) (by decide +kernel))

private theorem t5 : Blocked patterns 5 6 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v131 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 3 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t6 : Blocked patterns 6 7 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v180 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 3 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t7 : Blocked patterns 7 8 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v236 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 3 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t8 : Blocked patterns 8 9 := by
  apply leaf
  intro s t u
  exact s.free (t+4) (collapse (v14 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 4 (by decide +kernel))) (by decide +kernel))

private theorem t9 : Blocked patterns 9 10 := by
  apply leaf
  intro s t u
  exact s.free (t+6) (collapse (v42 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 6 (by decide +kernel))) (by decide +kernel))

private theorem t10 : Blocked patterns 10 11 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v355 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 8 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t11 : Blocked patterns 11 12 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v410 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 8 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t12 : Blocked patterns 12 13 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v239 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 9 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t13 : Blocked patterns 13 14 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v300 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 9 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t14 : Blocked patterns 14 15 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v301 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 10 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t15 : Blocked patterns 15 16 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v357 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 10 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t16 : Blocked patterns 16 17 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v412 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 10 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t17 : Blocked patterns 17 18 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v445 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 10 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t18 : Blocked patterns 18 19 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v359 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 11 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t19 : Blocked patterns 19 20 := by
  apply leaf
  intro s t u
  exact s.free (t+7) (collapse (v69 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 6 (by decide +kernel)) (u 7 (by decide +kernel))) (by decide +kernel))

private theorem t20 : Blocked patterns 20 21 := by
  apply leaf
  intro s t u
  exact s.free (t+8) (collapse (v100 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel))) (by decide +kernel))

private theorem t21 : Blocked patterns 21 22 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v137 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t22 : Blocked patterns 22 23 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v187 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 6 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t23 : Blocked patterns 23 24 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v244 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 6 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t24 : Blocked patterns 24 25 := by
  apply leaf
  intro s t u
  exact s.free (t+8) (collapse (v102 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 7 (by decide +kernel)) (u 8 (by decide +kernel))) (by decide +kernel))

private theorem t25 : Blocked patterns 25 26 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v139 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t26 : Blocked patterns 26 27 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v189 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t27 : Blocked patterns 27 28 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v246 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 7 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t28 : Blocked patterns 28 29 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v307 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 7 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t29 : Blocked patterns 29 30 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v141 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 8 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t30 : Blocked patterns 30 31 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v191 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 8 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t31 : Blocked patterns 31 32 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v248 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 8 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t32 : Blocked patterns 32 33 := by
  apply leaf
  intro s t u
  exact s.free (t+5) (collapse (v27 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel))) (by decide +kernel))

private theorem t33 : Blocked patterns 33 34 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v143 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 3 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t34 : Blocked patterns 34 35 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v194 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 3 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t35 : Blocked patterns 35 36 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v251 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 3 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t36 : Blocked patterns 36 37 := by
  apply leaf
  intro s t u
  exact s.free (t+5) (collapse (v29 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 5 (by decide +kernel))) (by decide +kernel))

private theorem t37 : Blocked patterns 37 38 := by
  apply leaf
  intro s t u
  exact s.free (t+6) (collapse (v47 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 6 (by decide +kernel))) (by decide +kernel))

private theorem t38 : Blocked patterns 38 39 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v146 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t39 : Blocked patterns 39 40 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v310 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 7 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t40 : Blocked patterns 40 41 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v365 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 7 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t41 : Blocked patterns 41 42 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v148 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 8 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t42 : Blocked patterns 42 43 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v419 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 8 (by decide +kernel)) (u 12 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t43 : Blocked patterns 43 44 := by
  apply leaf
  intro s t u
  exact s.free (t+16) (collapse (v462 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 8 (by decide +kernel)) (u 12 (by decide +kernel)) (u 16 (by decide +kernel))) (by decide +kernel))

private theorem t44 : Blocked patterns 44 45 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v368 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 8 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t45 : Blocked patterns 45 46 := by
  apply leaf
  intro s t u
  exact s.free (t+16) (collapse (v463 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 8 (by decide +kernel)) (u 14 (by decide +kernel)) (u 16 (by decide +kernel))) (by decide +kernel))

private theorem t46 : Blocked patterns 46 47 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v199 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 9 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t47 : Blocked patterns 47 48 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v315 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 9 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t48 : Blocked patterns 48 49 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v370 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 9 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t49 : Blocked patterns 49 50 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v317 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 10 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t50 : Blocked patterns 50 51 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v372 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 10 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t51 : Blocked patterns 51 52 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v423 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 10 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t52 : Blocked patterns 52 53 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v257 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t53 : Blocked patterns 53 54 := by
  apply leaf
  intro s t u
  exact s.free (t+6) (collapse (v49 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 6 (by decide +kernel))) (by decide +kernel))

private theorem t54 : Blocked patterns 54 55 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v152 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t55 : Blocked patterns 55 56 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v258 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t56 : Blocked patterns 56 57 := by
  apply leaf
  intro s t u
  exact s.free (t+8) (collapse (v111 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 8 (by decide +kernel))) (by decide +kernel))

private theorem t57 : Blocked patterns 57 58 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v260 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 9 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t58 : Blocked patterns 58 59 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v375 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 9 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t59 : Blocked patterns 59 60 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v425 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 9 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t60 : Blocked patterns 60 61 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v262 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 10 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t61 : Blocked patterns 61 62 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v377 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 10 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t62 : Blocked patterns 62 63 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v426 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 10 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t63 : Blocked patterns 63 64 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v379 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 11 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t64 : Blocked patterns 64 65 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v323 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t65 : Blocked patterns 65 66 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v207 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t66 : Blocked patterns 66 67 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v266 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t67 : Blocked patterns 67 68 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v381 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t68 : Blocked patterns 68 69 := by
  apply leaf
  intro s t u
  exact s.free (t+16) (collapse (v465 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 14 (by decide +kernel)) (u 16 (by decide +kernel))) (by decide +kernel))

private theorem t69 : Blocked patterns 69 70 := by
  apply leaf
  intro s t u
  exact s.free (t+17) (collapse (v470 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 14 (by decide +kernel)) (u 17 (by decide +kernel))) (by decide +kernel))

private theorem t70 : Blocked patterns 70 71 := by
  apply leaf
  intro s t u
  exact s.free (t+18) (collapse (v474 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 14 (by decide +kernel)) (u 18 (by decide +kernel))) (by decide +kernel))

private theorem t71 : Blocked patterns 71 72 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v455 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t72 : Blocked patterns 72 73 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v268 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t73 : Blocked patterns 73 74 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v326 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t74 : Blocked patterns 74 75 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v383 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t75 : Blocked patterns 75 76 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v386 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 10 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t76 : Blocked patterns 76 77 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v387 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 11 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t77 : Blocked patterns 77 78 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v272 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t78 : Blocked patterns 78 79 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v389 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t79 : Blocked patterns 79 80 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v332 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t80 : Blocked patterns 80 81 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v390 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t81 : Blocked patterns 81 82 := by
  apply leaf
  intro s t u
  exact s.free (t+6) (collapse (v53 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 4 (by decide +kernel)) (u 6 (by decide +kernel))) (by decide +kernel))

private theorem t82 : Blocked patterns 82 83 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v215 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 4 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t83 : Blocked patterns 83 84 := by
  apply leaf
  intro s t u
  exact s.free (t+6) (collapse (v55 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel)) (u 6 (by decide +kernel))) (by decide +kernel))

private theorem t84 : Blocked patterns 84 85 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v217 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t85 : Blocked patterns 85 86 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v277 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t86 : Blocked patterns 86 87 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v219 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel)) (u 8 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t87 : Blocked patterns 87 88 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v434 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel)) (u 8 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t88 : Blocked patterns 88 89 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v279 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel)) (u 9 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t89 : Blocked patterns 89 90 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v393 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 5 (by decide +kernel)) (u 9 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t90 : Blocked patterns 90 91 := by
  apply leaf
  intro s t u
  exact s.free (t+7) (collapse (v84 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 7 (by decide +kernel))) (by decide +kernel))

private theorem t91 : Blocked patterns 91 92 := by
  apply leaf
  intro s t u
  exact s.free (t+10) (collapse (v222 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 10 (by decide +kernel))) (by decide +kernel))

private theorem t92 : Blocked patterns 92 93 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v281 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t93 : Blocked patterns 93 94 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v338 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t94 : Blocked patterns 94 95 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v394 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t95 : Blocked patterns 95 96 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v435 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t96 : Blocked patterns 96 97 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v283 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t97 : Blocked patterns 97 98 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v457 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 12 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t98 : Blocked patterns 98 99 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v397 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t99 : Blocked patterns 99 100 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v437 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t100 : Blocked patterns 100 101 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v285 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t101 : Blocked patterns 101 102 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v399 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t102 : Blocked patterns 102 103 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v343 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t103 : Blocked patterns 103 104 := by
  apply leaf
  intro s t u
  exact s.free (t+7) (collapse (v87 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel))) (by decide +kernel))

private theorem t104 : Blocked patterns 104 105 := by
  apply leaf
  intro s t u
  exact s.free (t+9) (collapse (v170 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 5 (by decide +kernel)) (u 9 (by decide +kernel))) (by decide +kernel))

private theorem t105 : Blocked patterns 105 106 := by
  apply leaf
  intro s t u
  exact s.free (t+7) (collapse (v89 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 6 (by decide +kernel)) (u 7 (by decide +kernel))) (by decide +kernel))

private theorem t106 : Blocked patterns 106 107 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v289 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t107 : Blocked patterns 107 108 := by
  apply leaf
  intro s t u
  exact s.free (t+11) (collapse (v291 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 11 (by decide +kernel))) (by decide +kernel))

private theorem t108 : Blocked patterns 108 109 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v439 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 6 (by decide +kernel)) (u 10 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t109 : Blocked patterns 109 110 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v347 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t110 : Blocked patterns 110 111 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v349 s t (u 0 (by decide +kernel)) (u 5 (by decide +kernel)) (u 6 (by decide +kernel)) (u 10 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t111 : Blocked patterns 111 112 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v441 s t (u 0 (by decide +kernel)) (u 5 (by decide +kernel)) (u 6 (by decide +kernel)) (u 10 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t112 : Blocked patterns 112 113 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v406 s t (u 0 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel)) (u 9 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t113 : Blocked patterns 113 114 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v352 s t (u 0 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t114 : Blocked patterns 114 115 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v407 s t (u 0 (by decide +kernel)) (u 6 (by decide +kernel)) (u 7 (by decide +kernel)) (u 11 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t115 : Blocked patterns 115 116 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v422 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 9 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t116 : Blocked patterns 116 117 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v360 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 12 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t117 : Blocked patterns 117 118 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v444 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 8 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t118 : Blocked patterns 118 119 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v363 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 3 (by decide +kernel)) (u 7 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t119 : Blocked patterns 119 120 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v432 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 11 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t120 : Blocked patterns 120 121 := by
  apply leaf
  intro s t u
  exact s.free (t+16) (collapse (v468 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 6 (by decide +kernel)) (u 8 (by decide +kernel)) (u 12 (by decide +kernel)) (u 16 (by decide +kernel))) (by decide +kernel))

private theorem t121 : Blocked patterns 121 122 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v414 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 6 (by decide +kernel)) (u 12 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t122 : Blocked patterns 122 123 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v443 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t123 : Blocked patterns 123 124 := by
  apply leaf
  intro s t u
  exact s.free (t+18) (collapse (v473 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 4 (by decide +kernel)) (u 8 (by decide +kernel)) (u 10 (by decide +kernel)) (u 18 (by decide +kernel))) (by decide +kernel))

private theorem t124 : Blocked patterns 124 125 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v430 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 9 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t125 : Blocked patterns 125 126 := by
  apply leaf
  intro s t u
  exact s.free (t+16) (collapse (v460 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 5 (by decide +kernel)) (u 10 (by decide +kernel)) (u 16 (by decide +kernel))) (by decide +kernel))

private theorem t126 : Blocked patterns 126 127 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v403 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t127 : Blocked patterns 127 128 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v452 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 7 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t128 : Blocked patterns 128 129 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v447 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 6 (by decide +kernel)) (u 12 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t129 : Blocked patterns 129 130 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v335 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 4 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t130 : Blocked patterns 130 131 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v362 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 6 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t131 : Blocked patterns 131 132 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v416 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 3 (by decide +kernel)) (u 7 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t132 : Blocked patterns 132 133 := by
  apply leaf
  intro s t u
  exact s.free (t+18) (collapse (v475 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 6 (by decide +kernel)) (u 10 (by decide +kernel)) (u 12 (by decide +kernel)) (u 18 (by decide +kernel))) (by decide +kernel))

private theorem t133 : Blocked patterns 133 134 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v448 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 3 (by decide +kernel)) (u 7 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t134 : Blocked patterns 134 135 := by
  apply leaf
  intro s t u
  exact s.free (t+12) (collapse (v308 s t (u 0 (by decide +kernel)) (u 1 (by decide +kernel)) (u 8 (by decide +kernel)) (u 12 (by decide +kernel))) (by decide +kernel))

private theorem t135 : Blocked patterns 135 136 := by
  apply leaf
  intro s t u
  exact s.free (t+13) (collapse (v400 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 5 (by decide +kernel)) (u 13 (by decide +kernel))) (by decide +kernel))

private theorem t136 : Blocked patterns 136 137 := by
  apply leaf
  intro s t u
  exact s.free (t+16) (collapse (v464 s t (u 0 (by decide +kernel)) (u 2 (by decide +kernel)) (u 5 (by decide +kernel)) (u 13 (by decide +kernel)) (u 16 (by decide +kernel))) (by decide +kernel))

private theorem t137 : Blocked patterns 137 138 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v440 s t (u 0 (by decide +kernel)) (u 4 (by decide +kernel)) (u 7 (by decide +kernel)) (u 10 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem t138 : Blocked patterns 138 139 := by
  apply leaf
  intro s t u
  exact s.free (t+15) (collapse (v459 s t (u 0 (by decide +kernel)) (u 6 (by decide +kernel)) (u 7 (by decide +kernel)) (u 11 (by decide +kernel)) (u 15 (by decide +kernel))) (by decide +kernel))

private theorem t139 : Blocked patterns 139 140 := by
  apply leaf
  intro s t u
  exact s.free (t+14) (collapse (v433 s t (u 0 (by decide +kernel)) (u 3 (by decide +kernel)) (u 4 (by decide +kernel)) (u 8 (by decide +kernel)) (u 14 (by decide +kernel))) (by decide +kernel))

private theorem spatial : Blocked patterns 0 140 :=
  (join (join (join (join (join (join (join t0 t1) (join t2 t3)) (join (join t4 t5) (join t6 t7))) (join (join (join t8 t9) (join t10 t11)) (join (join t12 t13) (join t14 (join t15 t16))))) (join (join (join (join t17 t18) (join t19 t20)) (join (join t21 t22) (join t23 (join t24 t25)))) (join (join (join t26 t27) (join t28 t29)) (join (join t30 t31) (join t32 (join t33 t34)))))) (join (join (join (join (join t35 t36) (join t37 t38)) (join (join t39 t40) (join t41 t42))) (join (join (join t43 t44) (join t45 t46)) (join (join t47 t48) (join t49 (join t50 t51))))) (join (join (join (join t52 t53) (join t54 t55)) (join (join t56 t57) (join t58 (join t59 t60)))) (join (join (join t61 t62) (join t63 t64)) (join (join t65 t66) (join t67 (join t68 t69))))))) (join (join (join (join (join (join t70 t71) (join t72 t73)) (join (join t74 t75) (join t76 t77))) (join (join (join t78 t79) (join t80 t81)) (join (join t82 t83) (join t84 (join t85 t86))))) (join (join (join (join t87 t88) (join t89 t90)) (join (join t91 t92) (join t93 (join t94 t95)))) (join (join (join t96 t97) (join t98 t99)) (join (join t100 t101) (join t102 (join t103 t104)))))) (join (join (join (join (join t105 t106) (join t107 t108)) (join (join t109 t110) (join t111 t112))) (join (join (join t113 t114) (join t115 t116)) (join (join t117 t118) (join t119 (join t120 t121))))) (join (join (join (join t122 t123) (join t124 t125)) (join (join t126 t127) (join t128 (join t129 t130)))) (join (join (join t131 t132) (join t133 t134)) (join (join t135 t136) (join t137 (join t138 t139))))))))

/-- The number of exceptional dates in any interval of a stream without periodic tails. -/
theorem count_bound (s : Stream) (t n : Nat) :
    7 * misses s.row t n ≤ 2*n + 16 :=
  temporal_bound spatial checked_time s t n
end Ruliology.CellularAutomata.Rule30ResetDensity

namespace Ruliology.CellularAutomata.Rule30ResetDensity
open Ruliology.CellularAutomata.Rule30Diagonals
open Ruliology.CellularAutomata.Rule30RightPeriods

/-- A 2-adic phase specified by the least nonnegative residues modulo successive powers of two. -/
structure Phase where
  atLevel : Nat → Nat
  start : atLevel 0 = 0
  lift : ∀ n, atLevel (n+1) = atLevel n ∨ atLevel (n+1) = atLevel n + 2^n

/-- The view of a phase t steps later, indexed inwards from the eastern tip. -/
def view (p : Phase) (t : Nat) : Row := fun j => R j (p.atLevel j + t)

private theorem unchanged (p : Phase) (t : Nat) {j k m : Nat} (hk : Per j (2^k)) (hm : k ≤ m) :
    R j (p.atLevel m + t) = R j (p.atLevel k + t) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [←Nat.add_assoc]
    rcases p.lift (k+a) with h|h
    · rw [h]; exact ih
    · rw [h, Nat.add_right_comm, hk.pow_mono (Nat.le_add_right k a)]; exact ih

private theorem view_at (p : Phase) (t : Nat) {j k : Nat} (hk : Per j (2^k)) :
    view p t j = R j (p.atLevel k + t) := by
  unfold view
  rcases Nat.le_total j k with h|h
  · exact (unchanged p t (per_R_periodic j) h).symm
  · exact unchanged p t hk h

private theorem view_step (p : Phase) (t : Nat) : Step (view p t) (view p (t+1)) := by
  intro i
  have h := per_R_periodic (i+2)
  rw [view_at p _ h,view_at p t h,
      view_at p t (per_mono h),view_at p t (per_mono (per_mono h)),← Nat.add_assoc, R_step]

private theorem flip (k : Nat) : ∃ j, Per j (2^(k+1)) ∧ ∀ t, R j (t + 2^k) = !R j t := by
  have first (n : Nat) (hn : ¬ Per n (2^k)) :
      ∃ i, Per i (2^k) ∧ ¬ Per (i+1) (2^k) := by
    induction n with
    | zero => exact False.elim (hn (per_zero _))
    | succ n ih =>
      by_cases h : Per n (2^k)
      · exact ⟨n,h,hn⟩
      · exact ih h
  obtain ⟨i,h,hn⟩ := first (2^(k+1)+1) (fun e => Nat.not_succ_le_self _ (Nat.le_trans (per_bound e) (Nat.sub_le _ _)))
  have f := antiperiod h hn
  refine ⟨i+1,?_,f⟩
  intro t
  rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc, f, f, Bool.not_not]

/-- At every fixed date the entire right-hand view determines every bit of the phase. -/
private theorem view_injective {p q : Phase} {t : Nat} (e : view p t = view q t) : p = q := by
  have eq (k : Nat) : p.atLevel k = q.atLevel k := by
    induction k with
    | zero => rw [p.start,q.start]
    | succ k ih =>
      obtain ⟨j,hj,f⟩ := flip k
      have h : view p t j = view q t j := congrFun e j
      rw [view_at p t hj,view_at q t hj] at h
      rcases p.lift k with hp|hp <;> rcases q.lift k with hq|hq <;>
        rw [hp,hq,ih] at h ⊢ <;> first | rfl | (rw [Nat.add_right_comm _ (2^k), f] at h; simp at h)
  cases p; cases q
  simp only [Phase.mk.injEq]
  exact funext eq

def Encodes (p : Phase) (t a b : Nat) (w : List Bool) : Prop :=
  a < b ∧ (∀ i, view p t (a+i) = view p t (b+i)) ∧
    ∀ i < b, w[i]? = some (view p t i)

private theorem one_phase_per_code {p q : Phase} {t a b : Nat} {w : List Bool}
    (h : Encodes p t a b w) (k : Encodes q t a b w) : p = q := by
  apply view_injective (t := t)
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < b
    · exact Option.some.inj ((h.2.2 i hi).symm.trans (k.2.2 i hi))
    · have lt := h.1
      have hp := h.2.1 (i-b)
      have hq := k.2.1 (i-b)
      rw [Nat.add_sub_of_le (by omega : b ≤ i)] at hp hq
      rw [←hp, ←hq]
      exact ih _ (by omega)

end Ruliology.CellularAutomata.Rule30ResetDensity


namespace Ruliology.CellularAutomata.Rule30ResetDensity

/-- On the singleton's 2-adic phases the bound is uniform in the starting date.
The alternative is a countable exceptional family. Each code describes at most one
phase by `one_phase_per_code`. -/
theorem singleton_phase_bound (p : Phase) :
    (∀ t n, 7 * misses (view p) t n ≤ 2*n + 16) ∨
    ∃ t a b w, Encodes p t a b w := by
  by_cases h : ∃ t, Rule30RayEntropyAndDryCollapse.Periodic (view p t)
  · obtain ⟨t,a,k,hk,e⟩ := h
    let b := a+k
    refine Or.inr ⟨t,a,b,List.ofFn (fun i : Fin b => view p t i.val),by unfold b; omega,?_,?_⟩
    · intro i
      have h := e (a+i) (by omega)
      simpa [b,Nat.add_assoc,Nat.add_comm i k] using h.symm
    · intro i hi
      simp [hi]
  · exact Or.inl (count_bound ⟨view p,view_step p,fun t ht => h ⟨t,ht⟩⟩)

/-- The starting point, period and finite initial word at a specified date
index the entire exceptional set. This version needs no aperiodicity hypothesis. -/
theorem outside_countable_family :
    ∃ exceptional : Nat → Nat → Nat → List Bool → Phase,
    ∀ p, (∀ t a b w, p ≠ exceptional t a b w) →
      ∀ t n, 7 * misses (view p) t n ≤ 2*n + 16 := by
  classical
  let zero : Phase := ⟨fun _ => 0,rfl,fun _ => Or.inl rfl⟩
  let pick (t a b : Nat) (w : List Bool) :=
    if h : ∃ p, Encodes p t a b w then Classical.choose h else zero
  refine ⟨pick,fun p hp => ?_⟩
  rcases singleton_phase_bound p with h|⟨t,a,b,w,e⟩
  · exact h
  · have h : ∃ q, Encodes q t a b w := ⟨p,e⟩
    apply False.elim
    apply hp t a b w
    unfold pick
    rw [dite_eq_left h]
    exact one_phase_per_code e (Classical.choose_spec h)
end Ruliology.CellularAutomata.Rule30ResetDensity
