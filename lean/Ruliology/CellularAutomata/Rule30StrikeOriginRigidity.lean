module

public import Ruliology.CellularAutomata.Rule30AlternatingStrikeArrival

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! General translation of the west recovery argument of Gareth Herbert
in Rule30StrikePeriods (pinned PR #865).
Unlike a returning prefix, the two copied strikes may have arbitrary
relative spatial displacement. Their actual finite western origins
determine a necessary bound on parallel travel. -/
namespace Ruliology.CellularAutomata.Rule30StrikeOriginRigidity
open Rule30Realization (evol seed evol_seed)
open Rule30Strikes
open Rule30StrikePeriods (diag)
open Rule30FiniteConfigs (evol_left evol_left_edge evol_eq_false_of_lt)
open Rule30AlternatingStrikeArrival (edge_arrival_parity)
open Rule30Diagonals (R)
open Rule30RightPeriods (Per per_mono_le antiperiod)

variable {x : Int → Bool}

/-- Copies of a black strike at any translation reconstruct the same
western row segment. No agreement on the eastern background is needed. -/
theorem recover_west_shift {q:Cell} (b:Black x q) (P d:Nat) (S:Int)
    (copy:∀k≤d,Black x ((strike x q k).1+P,(strike x q k).2+S)):
    ∀z,q.2-(d:Int)≤z→z≤q.2→evol x (q.1+P) (z+S)=evol x q.1 z:=by
  induction d generalizing q with
  | zero=>
    intro z lo hi
    have H:z=q.2:=by omega
    subst z
    exact (copy 0 (by omega)).trans b.symm
  | succ d ih=>
    intro z lo hi
    have now:=ih b (fun k hk=>copy k (by omega))
    by_cases near:q.2-(d:Int)≤z
    · exact now z near hi
    have after:=ih (next_black b) (fun k hk=>by
      have A:=copy (1+k) (by omega)
      rw [strike_add] at A
      exact A)
    unfold next at after
    split at after
    · exact after z (by simp only;omega) (by simp only;omega)
    · have down:=after (z+1) (by simp only;omega) (by simp only;omega)
      simp only at down
      have here:=now (z+1) (by omega) (by omega)
      have gate:(evol x (q.1+P) (z+1+S)||evol x (q.1+P) (z+1+S+1))=
          (evol x q.1 (z+1)||evol x q.1 (z+1+1)):=by
        rw [here]
        by_cases e:z+1=q.2
        · unfold Black at b
          rw [e,b];rfl
        · rw [show z+1+S+1=z+1+1+S by omega,now _ (by omega) (by omega)]
      have l:=evol_left x (q.1+P) (z+1+S)
      have r:=evol_left x q.1 (z+1)
      rw [show z+1+S-1=z+S by omega,gate,show q.1+P+1=q.1+1+P by omega,down] at l
      rw [show z+1-1=z by omega] at r
      exact l.trans r.symm

/-- The converse at arbitrary translation: a common western row
segment forces exact parallel travel for the same number of steps. -/
theorem parallel_of_west {q:Cell} (b:Black x q) (P d:Nat) (S:Int)
    (prefixEq:∀z,q.2-(d:Int)≤z→z≤q.2→evol x (q.1+P) (z+S)=evol x q.1 z):
    ∀k≤d,strike x (q.1+P,q.2+S) k=((strike x q k).1+P,(strike x q k).2+S):=by
  induction d generalizing q with
  | zero=>
    intro k hk
    have H:k=0:=by omega
    subst k
    rfl
  | succ d ih=>
    have H:=prefixEq (q.2-1) (by omega) (by omega)
    have E:next x (q.1+P,q.2+S)=((next x q).1+P,(next x q).2+S):=by
      unfold next
      simp only
      rw [show q.2+S-1=q.2-1+S by omega,H]
      split <;> simp only <;> congr 1 <;> omega
    have shifted:∀z,(next x q).2-(d:Int)≤z→z≤(next x q).2→
        evol x ((next x q).1+P) (z+S)=evol x (next x q).1 z:=by
      intro z lo hi
      unfold next at lo hi ⊢
      by_cases W:evol x q.1 (q.2-1)=true
      · rw [ite_eq_left W] at lo hi ⊢
        exact prefixEq z (by simp only at lo;omega) (by simp only at hi;omega)
      · rw [ite_eq_right W] at lo hi ⊢
        simp only at lo hi ⊢
        by_cases top:z=q.2
        · subst z
          have Bt:Black x (q.1+P,q.2+S):=prefixEq _ (by omega) (by omega) |>.trans b
          rw [show q.1+1+P=(q.1+P)+1 by omega,below_black Bt,below_black b,
            show q.2+S-1=q.2-1+S by omega,H]
        · rw [show q.1+1+P=(q.1+P)+1 by omega]
          show Rule30Jen.rule _ _ _ = Rule30Jen.rule _ _ _
          rw [show z+S-1=z-1+S by omega,show z+S+1=z+1+S by omega,
            prefixEq _ (by omega) (by omega),prefixEq _ (by omega) (by omega),
            prefixEq _ (by omega) (by omega)]
    intro k hk
    cases k with
    | zero=>rfl
    | succ k=>
      rw [Nat.add_comm k 1,strike_add,strike_add]
      change strike x (next x (q.1+P,q.2+S)) k=
        ((strike x (next x q) k).1+P,(strike x (next x q) k).2+S)
      rw [E]
      exact ih (next_black b) shifted k (by omega)

theorem parallel_iff_west {q:Cell} (b:Black x q) (P d:Nat) (S:Int)
    (B:Black x (q.1+P,q.2+S)):
    (∀k≤d,strike x (q.1+P,q.2+S) k=((strike x q k).1+P,(strike x q k).2+S)) ↔
      (∀z,q.2-(d:Int)≤z→z≤q.2→evol x (q.1+P) (z+S)=evol x q.1 z):=by
  constructor
  · intro H
    exact recover_west_shift b P d S fun k hk=>by
      rw [←H k hk]
      exact strike_black B k
  · exact parallel_of_west b P d S

/-- At the true western edge the reconstructed prefix cannot return at
a displacement different from minus the time lag. -/
theorem no_oblique_copy {lo:Int} (root:x lo=true) (left:∀z<lo,x z=false)
    {q:Cell} (b:Black x q) (P d:Nat) (S:Int)
    (reach:diag q-lo≤d) (reach':diag q-lo+(P:Int)+S≤d)
    (copy:∀k≤d,Black x ((strike x q k).1+P,(strike x q k).2+S)):
    S= -(P:Int):=by
  by_cases H:S= -(P:Int)
  · exact H
  have E := recover_west_shift b P d S copy
  unfold diag at reach reach'
  by_cases K:S< -(P:Int)
  · have Z:lo-(q.1:Nat)≤q.2:=by
      apply Classical.byContradiction; intro C
      unfold Black at b
      rw [evol_eq_false_of_lt left _ _ (by omega)] at b
      contradiction
    have F:=E (lo-(q.1:Nat)) (by omega) Z
    rw [evol_left_edge root left,
      evol_eq_false_of_lt left _ _ (by omega)] at F
    contradiction
  · have L:lo-(q.1:Nat)-(P:Nat)-S≤q.2:=by
      have Z:lo-(q.1:Nat)≤q.2:=by
        apply Classical.byContradiction; intro C
        unfold Black at b
        rw [evol_eq_false_of_lt left _ _ (by omega)] at b
        contradiction
      omega
    have F:=E (lo-(q.1:Nat)-(P:Nat)-S) (by omega) L
    rw [show lo-(q.1:Nat)-(P:Nat)-S+S=lo-((q.1+P:Nat):Int) by omega,
      evol_left_edge root left,
      evol_eq_false_of_lt left _ _ (by omega)] at F
    contradiction

private theorem seed_left : ∀z<0,seed z=false:=by
  intro z hz
  simp [seed,show z≠0 by omega]

/-- Every obliquely shifted copy of a real singleton strike fails at
or before the larger of the two western diagonal depths. -/
theorem singleton_copy_break {q:Cell} (b:Black seed q) (P:Nat) (S:Int)
    (off:S≠ -(P:Int)):
    ∃k≤(max (diag q) (diag q+(P:Int)+S)).toNat,
      ¬Black seed ((strike seed q k).1+P,(strike seed q k).2+S):=by
  apply Classical.byContradiction; intro H
  have all:∀k≤(max (diag q) (diag q+(P:Int)+S)).toNat,Black seed ((strike seed q k).1+P,(strike seed q k).2+S):=by
    intro k hk
    apply Classical.byContradiction; intro C
    exact H ⟨k,hk,C⟩
  exact off (no_oblique_copy (show seed 0=true by decide) seed_left b P _ S
    (by omega) (by omega) all)

/-- Same-level strikes that have not merged cannot stay parallel for
the entire remaining western depth of the later strike. -/
theorem same_level_gap_break {p q:Cell} (bp:Black seed p) (bq:Black seed q)
    (level:(p.1:Int)-p.2=q.1-q.2) (later:p.1<q.1):
    ∃k≤(diag q).toNat,
      (strike seed q k).1≠(strike seed p k).1+(q.1-p.1):=by
  let P:=q.1-p.1
  have hp:0<P:=by dsimp [P];omega
  have D:diag q=diag p+2*(P:Int):=by unfold diag P;omega
  obtain ⟨k,hk,C⟩:=singleton_copy_break bp P (P:Int) (by omega)
  have N: max (diag p) (diag p+(P:Int)+(P:Int))=diag q:=by omega
  rw [N] at hk
  refine ⟨k,hk,?_⟩
  intro H
  apply C
  have A:=strike_level (x:=seed) p k
  have B:=strike_level (x:=seed) q k
  have E:strike seed q k=((strike seed p k).1+P,(strike seed p k).2+P):=
    Prod.ext H (by omega)
  rw [←E]
  exact strike_black bq k

/-- If two edge strikes retain a strictly positive age gap at a given
level, that gap must change again within the true remaining depth.
This is uniform in the level, ages and gap. -/
theorem edge_gap_cannot_stabilize (a b n:Nat)
    (gap:(strike seed (a,a) n).1<(strike seed (b,b) n).1):
    ∃k≤(diag (strike seed (b,b) n)).toNat,
      (strike seed (b,b) (n+k)).1≠(strike seed (a,a) (n+k)).1+
        ((strike seed (b,b) n).1-(strike seed (a,a) n).1):=by
  have BA:Black seed (a,a):=by
    unfold Black
    rw [evol_seed]
    exact Rule30Diagonals.R_zero a
  have BB:Black seed (b,b):=by
    unfold Black
    rw [evol_seed]
    exact Rule30Diagonals.R_zero b
  have A:=strike_level (x:=seed) (a,(a:Int)) n
  have B:=strike_level (x:=seed) (b,(b:Int)) n
  obtain ⟨k,hk,H⟩:=same_level_gap_break (strike_black BA n) (strike_black BB n)
    (by simp only at A B;omega) gap
  exact ⟨k,hk,by rw [strike_add,strike_add];exact H⟩

def edgeRow (a n:Nat):Nat := (strike seed (a,(a:Int)) n).1

private theorem edge_black (a n:Nat):Black seed (strike seed (a,(a:Int)) n):=by
  apply strike_black
  unfold Black
  rw [evol_seed]
  exact Rule30Diagonals.R_zero a

/-- At any cut, subsequent constant gap is *equivalent* to a band
of right-diagonal reads at the two real current ages, without
simulating the intermediate strikes. These are precisely the R
diagonals used for the Newton supports. -/
theorem edge_parallel_iff_reads (a b n d:Nat) (ab:a≤b):
    (∀k≤d,edgeRow b (n+k)=edgeRow a (n+k)+(edgeRow b n-edgeRow a n)) ↔
      (∀i≤d,R (n+i) (edgeRow b n)=R (n+i) (edgeRow a n)):=by
  let p:=strike seed (a,(a:Int)) n
  let q:=strike seed (b,(b:Int)) n
  let P:=q.1-p.1
  have E:p.1≤q.1:=strike_order (x:=seed) (p:=(a,(a:Int))) (q:=(b,(b:Int))) (by simp) ab n
  have A: (p.1:Int)-p.2=n:=by
    have H:=strike_level (x:=seed) (a,(a:Int)) n
    simpa [p] using H
  have B: (q.1:Int)-q.2=n:=by
    have H:=strike_level (x:=seed) (b,(b:Int)) n
    simpa [q] using H
  have Q:q=(p.1+P,p.2+(P:Int)):=Prod.ext (by dsimp [P];omega) (by dsimp [P];omega)
  have BP:Black seed p:=edge_black a n
  have BQ:Black seed q:=edge_black b n
  have I:=parallel_iff_west BP P d (P:Int) (show Black seed (p.1+P,p.2+(P:Int)) from Q ▸ BQ)
  have matchEq:(∀k≤d,edgeRow b (n+k)=edgeRow a (n+k)+(edgeRow b n-edgeRow a n)) ↔
      (∀k≤d,strike seed q k=((strike seed p k).1+P,(strike seed p k).2+(P:Int))) :=by
    constructor
    · intro H k hk
      have W:=H k hk
      unfold edgeRow at W
      rw [strike_add,strike_add] at W
      change (strike seed q k).1=(strike seed p k).1+P at W
      have U:=strike_level (x:=seed) p k
      have V:=strike_level (x:=seed) q k
      exact Prod.ext W (by omega)
    · intro H k hk
      have W:=congrArg Prod.fst (H k hk)
      unfold edgeRow
      rw [strike_add,strike_add]
      exact W
  have W:(∀k≤d,strike seed q k=((strike seed p k).1+P,(strike seed p k).2+(P:Int))) ↔
        (∀z,p.2-(d:Int)≤z→z≤p.2→evol seed (p.1+P) (z+(P:Int))=evol seed p.1 z):=by
    rw [Q]
    exact I
  refine matchEq.trans (W.trans ?_)
  constructor
  · intro H i hi
    have F:=H (p.2-(i:Int)) (by omega) (by omega)
    rw [evol_seed,evol_seed] at F
    change Rule30Jen.cell q.1 ((q.1:Int)-(n+i:Nat))=Rule30Jen.cell p.1 ((p.1:Int)-(n+i:Nat))
    have U:q.1=p.1+P:=congrArg Prod.fst Q
    rw [←U] at F
    rw [show p.2-(i:Int)+(P:Int)=(q.1:Int)-(n+i:Nat) by omega,
      show p.2-(i:Int)=(p.1:Int)-(n+i:Nat) by omega] at F
    exact F
  · intro H z lo hi
    let i:=(p.2-z).toNat
    have hi':i≤d:=by dsimp [i];omega
    have F:=H i hi'
    change Rule30Jen.cell q.1 ((q.1:Int)-(n+i:Nat))=Rule30Jen.cell p.1 ((p.1:Int)-(n+i:Nat)) at F
    have U:q.1=p.1+P:=congrArg Prod.fst Q
    rw [evol_seed,evol_seed,←U]
    have V:(i:Int)=p.2-z:=by dsimp [i];omega
    rw [show (q.1:Int)-(n+i:Nat)=z+(P:Int) by omega,
      show (p.1:Int)-(n+i:Nat)=z by omega] at F
    exact F

/-- The diagonal level is the exact read index for an edge strike.
The next row increments iff the next right diagonal reads white. -/
theorem rim_step (a n:Nat):
    edgeRow a (n+1)=edgeRow a n+(if R (n+1) (edgeRow a n) then 0 else 1):=by
  have H:=strike_level (x:=seed) (a,(a:Int)) n
  let q:=strike seed (a,(a:Int)) n
  have E:q.2-1=(q.1:Int)-(n+1:Nat):=by
    change (q.1:Int)-q.2=(a:Int)-(a:Int)+n at H
    omega
  change (next seed q).1=q.1+(if R (n+1) q.1 then 0 else 1)
  unfold next
  rw [evol_seed,E]
  change (if R (n+1) q.1 then (q.1,(q.1:Int)-(n+1:Nat)) else (q.1+1,q.2)).1=_
  cases R (n+1) q.1 <;> simp

/-- All edge starts a period apart travel exactly in parallel up to
the last right diagonal sharing that period. -/
theorem rim_period_parallel (J H:Nat) (P:Per J H) (a:Nat):
    ∀n≤J,edgeRow (a+H) n=edgeRow a n+H:=by
  intro n
  induction n with
  | zero=>intro _;rfl
  | succ n ih=>
    intro hn
    rw [rim_step,rim_step,ih (by omega),(per_mono_le hn P)]
    omega

/-- At every doubling record of the right diagonal periods, the
synchronised strikes split with a gap H-1 or H+1. In particular at
every nontrivial dyadic record the gap becomes odd, without a
computation and uniformly for all edge starting ages. -/
theorem rim_record_gap (J H a:Nat) (P:Per J H) (N:¬Per (J+1) H):
    (R (J+1) (edgeRow a J)=true ∧ edgeRow (a+H) (J+1)=edgeRow a (J+1)+H+1) ∨
      (R (J+1) (edgeRow a J)=false ∧ edgeRow (a+H) (J+1)+1=edgeRow a (J+1)+H):=by
  have A:=rim_period_parallel J H P a J (by omega)
  rw [rim_step (a+H),rim_step a,A,antiperiod P N]
  cases R (J+1) (edgeRow a J) <;> simp <;> omega

theorem dyadic_record_odd_gap (J h a:Nat) (hh:1≤h)
    (P:Per J (2^h)) (N:¬Per (J+1) (2^h)):
    (edgeRow (a+2^h) (J+1)-edgeRow a (J+1))%2=1:=by
  have E:2^h%2=0:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hh
    rw [Nat.pow_add]
    omega
  have H:2≤2^h:=Nat.pow_le_pow_right (by decide:0<2) hh
  obtain ⟨_,A⟩|⟨_,A⟩:=rim_record_gap J (2^h) a P N
  · omega
  · omega

/-- The gap at a doubling record is odd. Alternation would therefore
force the two genuine trajectories to spend different parities of
additional downward time before their respective centre crossings.
This is a necessary cancellation of the record's odd displacement,
not a proof that such cancellation is impossible. -/
theorem record_requires_odd_correction {T:Nat}
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0= !Rule30Jen.cell t 0)
    (J h a:Nat) (hh:1≤h) (ha:T≤a) (early:J+1<a)
    (P:Per J (2^h)) (N:¬Per (J+1) (2^h)):
    ∃u v, strike seed (a,a) u=(u,0) ∧
      strike seed (a+2^h,a+2^h) v=(v,0) ∧
      u≥edgeRow a (J+1) ∧ v≥edgeRow (a+2^h) (J+1) ∧
      (u-edgeRow a (J+1))%2≠(v-edgeRow (a+2^h) (J+1))%2:=by
  obtain ⟨u,hu,_,A⟩:=Rule30AlternatingStrikeArrival.singleton_edge_arrival alt a ha
  obtain ⟨v,hv,_,B⟩:=Rule30AlternatingStrikeArrival.singleton_edge_arrival alt (a+2^h) (Nat.le_trans ha (Nat.le_add_right a (2^h)))
  have parity:=edge_arrival_parity alt a (a+2^h) u v ha (Nat.le_add_right a (2^h)) A B
  have K:=dyadic_record_odd_gap J h a hh P N
  have bound (b k t:Nat) (lt:k≤t) (C:strike seed (b,b) t=(t,0)):edgeRow b k≤t:=by
    have H:=strike_row (x:=seed) (strike seed (b,(b:Int)) k) (t-k)
    rw [←strike_add,show k+(t-k)=t by omega,C] at H
    exact H.1
  have M:=bound a (J+1) u (by omega) A
  have le:J+1≤v:=Nat.le_trans (by omega : J+1≤a) (Nat.le_trans (Nat.le_add_right a (2^h)) hv)
  have L:=bound (a+2^h) (J+1) v le B
  have O:edgeRow a (J+1)≤edgeRow (a+2^h) (J+1):=
    strike_order (x:=seed) (p:=(a,(a:Int))) (q:=(a+2^h,((a+2^h:Nat):Int))) (by simp) (by simp) _
  exact ⟨u,v,A,B,M,L,by omega⟩

end Ruliology.CellularAutomata.Rule30StrikeOriginRigidity
