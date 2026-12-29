module

public import Ruliology.CellularAutomata.Rule30StrikeParityCancellation

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! Exact inverse of the ordered edge-strike map. This tracks the
number of edge starts that have crossed the centre, without running
all the individual trajectories. Uses the pinned #865 geometry. -/
namespace Ruliology.CellularAutomata.Rule30StrikeInverseFrontier
open Rule30Realization (seed evol_seed)
open Rule30Strikes
open Rule30StrikePeriods (Follows follows_tail)
open Rule30StrikeOriginRigidity (edgeRow rim_step)
open Rule30StrikeParityCancellation (row_order row_bound row_step_bound distinct_period_positive_gap gap)
open Rule30Diagonals (R)
open Rule30Jen (cell)

/-- Inverse threshold. At level n, this is the earliest initial
edge age whose strike has row index at least t. -/
def cut : Nat→Nat→Nat
  | 0,t=>t
  | _+1,0=>0
  | n+1,t+1=> cut n (if R (n+1) t then t+1 else t)

theorem cut_spec : ∀n t a,cut n t≤a ↔ t≤edgeRow a n
  | 0,t,a=>by rfl
  | n+1,0,a=>by simp [cut]
  | n+1,t+1,a=>by
    simp only [cut,rim_step]
    have I:(if R (n+1) (edgeRow a n) then 0 else 1)≤1:=by split <;> decide
    by_cases C:R (n+1) t=true
    · rw [ite_eq_left C,cut_spec n]
      constructor
      · intro H
        omega
      · intro H
        by_cases E:edgeRow a n=t
        · rw [E,C] at H
          simp at H
          omega
        · omega
    · rw [ite_eq_right C,cut_spec n]
      constructor
      · intro H
        by_cases E:edgeRow a n=t
        · rw [E,ite_eq_right C];omega
        · omega
      · intro H
        omega

/-- Prefix inverse reconstructs the physical dual path: read
R_n(t-1) at each step and either stay in the same row (black)
or move up one row (white), moving toward the edge. -/
def frontier (n:Nat):Nat:=cut n (n+1)

theorem edge_col (a n:Nat):(strike seed (a,a) n).2=(edgeRow a n:Int)-n:=by
  have H:=strike_level (x:=seed) (a,(a:Int)) n
  change (edgeRow a n:Int)-(strike seed (a,a) n).2=(a:Int)-(a:Int)+n at H
  omega

theorem frontier_spec (a n:Nat):a<frontier n ↔ (strike seed (a,a) n).2≤0:=by
  have H:=cut_spec n (n+1) a
  rw [edge_col]
  unfold frontier
  omega

theorem frontier_le (n:Nat):frontier n≤n+1:=
  (cut_spec n (n+1) (n+1)).2 (row_bound (n+1) n)

/-- The frontier never goes backward. -/
theorem frontier_mono (n:Nat):frontier n≤frontier (n+1):=by
  by_cases H:frontier n=0
  · omega
  · let a:=frontier n-1
    have B:a<frontier n:=by dsimp [a];omega
    have C:=(frontier_spec a n).1 B
    have D:=Rule30AlternatingStrikeArrival.col_nonincreasing (a,(a:Int)) n 1
    have E:=(frontier_spec a (n+1)).2 (show (strike seed (a,a) (n+1)).2≤0 by omega)
    dsimp [a] at E
    omega

theorem frontier_le_later (n k:Nat):frontier n≤frontier (n+k):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have H:=frontier_mono (n+k)
    rw [show n+(k+1)=n+k+1 by omega]
    exact Nat.le_trans ih H

/-- A white central cell cannot add an edge-start age to the
frontier. Conversely, an increase certifies a central black cell,
but a black cell need not give an increase. -/
theorem frontier_white (n:Nat) (W:cell (n+1) 0=false):frontier (n+1)=frontier n:=by
  unfold frontier
  change cut n (if R (n+1) (n+1) then n+1+1 else n+1)=cut n (n+1)
  have E:R (n+1) (n+1)=false:=by
    unfold R
    rw [show ((n+1:Nat):Int)-(n+1:Nat)=0 by omega]
    exact W
  rw [E]
  rfl

theorem increase_black (n:Nat) (H:frontier n<frontier (n+1)):cell (n+1) 0=true:=by
  cases E:cell (n+1) 0
  · have V:=frontier_white n E
    omega
  · rfl

/-- Exactly the ages in the new half-open interval first reach the
centre at this tick. For the increment we need no alternation. -/
theorem arrival_interval (a n:Nat):
    (frontier n≤a ∧ a<frontier (n+1)) ↔
      (0<(strike seed (a,a) n).2 ∧ strike seed (a,a) (n+1)=(n+1,0)):=by
  have A:=frontier_spec a n
  have B:=frontier_spec a (n+1)
  have W:=row_step_bound a n
  rw [edge_col a n] at A
  rw [edge_col a (n+1)] at B
  constructor
  · intro H
    have L: (n:Int)<edgeRow a n:=by omega
    have U:edgeRow a (n+1)≤n+1:=by omega
    have F:edgeRow a (n+1)=n+1:=by omega
    refine ⟨by rw [edge_col];omega,Prod.ext F ?_⟩
    rw [edge_col,F]
    omega
  · rintro ⟨H,E⟩
    have F:edgeRow a (n+1)=n+1:=congrArg Prod.fst E
    rw [edge_col] at H
    omega

private theorem left_seed : ∀z<0,seed z=false:=by
  intro z hz
  simp [seed,show z≠0 by omega]

theorem edge_black (a:Nat):Black seed (a,a):=by
  unfold Black
  rw [evol_seed]
  exact Rule30Diagonals.R_zero a

/-- Every genuine edge trajectory hits the centre, WITHOUT any
hypothesis about eventual alternation. Use far-left finiteness. -/
theorem edge_reaches_center (a:Nat):
    ∃n,a≤n ∧ strike seed (a,a) n=(n,0):=by
  obtain ⟨n,C⟩:=reaches_column (x:=seed) (lo:=0) left_seed (edge_black a)
    (show (0:Int)≤(a:Int) by omega)
  have L:=strike_level (x:=seed) (a,(a:Int)) n
  have A:=row_bound a n
  change (edgeRow a n:Int)-(strike seed (a,a) n).2=(a:Int)-(a:Int)+n at L
  rw [C] at L
  have H:edgeRow a n=n:=by omega
  exact ⟨n,by omega,Prod.ext H C⟩

/-- The inverse frontier is unbounded, independent of periods
or any assumption on central bits. -/
theorem frontier_unbounded (A:Nat):∃n,A<frontier n:=by
  obtain ⟨n,_,C⟩:=edge_reaches_center A
  exact ⟨n,(frontier_spec A n).2 (by rw [C];simp)⟩

/-- A genuine global strike-period cutoff cannot be skipped by
the inverse frontier. The two adjacent edge trajectories have
different Follows status, so when the earlier one reaches the
centre the later one is still east. -/
theorem period_cut_attained (P E:Nat) (pos:0<E)
    (H:∀a,Follows seed (a,a) P ↔ a<E):
    ∃u,E-1≤u ∧ strike seed (E-1,((E-1:Nat):Int)) u=(u,0) ∧ frontier u=E:=by
  let a:=E-1
  have A:Follows seed (a,a) P:=(H a).2 (by dsimp [a];omega)
  have B:¬Follows seed (E,E) P:=fun C=>by have D: E<E:=(H E).1 C;omega
  have ab:a≤E:=by dsimp [a];omega
  obtain ⟨u,hu,C⟩:=edge_reaches_center a
  have L:0<gap a E u:=distinct_period_positive_gap ab A B u
  have R:edgeRow a u=u:=congrArg Prod.fst C
  have east:0<(strike seed (E,E) u).2:=by
    rw [edge_col]
    unfold gap at L
    omega
  have M:a<frontier u:=(frontier_spec a u).2 (by rw [C];simp)
  have N:frontier u≤E:=by
    have V:=frontier_spec E u
    omega
  refine ⟨u,hu,?_,by dsimp [a] at M;omega⟩
  exact C

/-- The first crossing time on the inverse frontier. -/
def FirstCross (a n:Nat):Prop:=a<frontier n ∧ ∀m<n,frontier m≤a

theorem first_cross_exists (a:Nat):∃n,FirstCross a n:=by
  obtain ⟨n,H⟩:=frontier_unbounded a
  have search:∀n,a<frontier n→∃m,FirstCross a m:=by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih=>
      intro H
      by_cases W:∀m<n,frontier m≤a
      · exact ⟨n,H,W⟩
      · have E:∃m<n,a<frontier m:=by
          apply Classical.byContradiction;intro C
          apply W
          intro m hm
          by_cases L:frontier m≤a
          · exact L
          · exact False.elim (C ⟨m,hm,by omega⟩)
        obtain ⟨m,hm,M⟩:=E
        exact ih m hm M
  exact search n H

theorem first_cross_iff {a u:Nat} (H:FirstCross a u) (n:Nat):
    a<frontier n ↔ u≤n:=by
  constructor
  · intro E
    by_cases C:u≤n
    · exact C
    · have L:=H.2 n (by omega)
      omega
  · intro E
    have M:=frontier_le_later u (n-u)
    rw [show u+(n-u)=n by omega] at M
    have U:=H.1
    omega

theorem first_cross_center {a u:Nat} (H:FirstCross a u):
    strike seed (a,a) u=(u,0):=by
  cases u with
  | zero=>
    have F:=H.1
    change a<1 at F
    have E:a=0:=by omega
    subst a
    rfl
  | succ n=>
    exact ((arrival_interval a n).1 ⟨H.2 n (by omega),H.1⟩).2

/-- All times at which the frontier is E form exactly the interval
between the first arrivals of ages E-1 and E. This interval is
empty if the two first arrivals coincide. -/
theorem plateau_exact (E u v:Nat) (pos:0<E)
    (U:FirstCross (E-1) u) (V:FirstCross E v) (n:Nat):
    frontier n=E ↔ u≤n ∧ n<v:=by
  have A:=first_cross_iff U n
  have B:=first_cross_iff V n
  omega

/-- If the centre eventually alternates, every sufficiently late
nonempty frontier plateau has an even positive length. The
assertion is about true crossings, not intermediate strike gaps. -/
theorem alternating_plateau_even {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (E u v:Nat) (late:T≤E-1) (pos:0<E)
    (U:FirstCross (E-1) u) (V:FirstCross E v):
    u%2=v%2:=by
  have A:=first_cross_center U
  have B:=first_cross_center V
  exact Rule30AlternatingStrikeArrival.edge_arrival_parity alt (E-1) E u v late (by omega) A B

/-- Every positive strike-period cutoff produces a nonempty exact
plateau. Under alternation, if the cut is late, its two endpoints
are separated by a positive even number of ticks. -/
theorem cutoff_even_plateau {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (P E:Nat) (late:T≤E-1) (pos:0<E)
    (H:∀a,Follows seed (a,a) P ↔ a<E):
    ∃u v,u<v ∧ (v-u)%2=0 ∧
      ∀n,frontier n=E ↔ u≤n ∧ n<v:=by
  obtain ⟨u,U⟩:=first_cross_exists (E-1)
  obtain ⟨v,V⟩:=first_cross_exists E
  obtain ⟨w,_,_,W⟩:=period_cut_attained P E pos H
  have Q:=(plateau_exact E u v pos U V w).1 W
  have C:=alternating_plateau_even alt E u v late pos U V
  exact ⟨u,v,by omega,by omega,plateau_exact E u v pos U V⟩

/-- A cofinal odd-length attained plateau would rule out eventual
alternation, by exact inverse thresholds. This target remains open. -/
theorem no_alt_of_cofinal_odd_plateau
    (H:∀T,∃E u v,T≤E-1 ∧ 0<E ∧ FirstCross (E-1) u ∧ FirstCross E v ∧
      (v-u)%2=1):
    ¬∃T,∀t≥T,cell (t+1) 0= !cell t 0:=by
  rintro ⟨T,alt⟩
  obtain ⟨E,u,v,late,pos,U,V,Q⟩:=H T
  have C:=alternating_plateau_even alt E u v late pos U V
  omega

/-- A merging pair cannot be separated by any later frontier
threshold. This imposes exact modular exclusions on the values of
the frontier using the periodic right-diagonal prefix. -/
theorem no_split_merged (a b k n:Nat) (kn:k≤n)
    (M:strike seed (a,a) k=strike seed (b,b) k):
    (a<frontier n ↔ b<frontier n):=by
  have E:strike seed (a,a) n=strike seed (b,b) n:=by
    rw [show n=k+(n-k) by omega,strike_add,strike_add,M]
  rw [frontier_spec,frontier_spec,E]

theorem row_ge_half (a n:Nat):n≤2*edgeRow a n:=by
  have B:=strike_black (edge_black a) n
  unfold Black at B
  have H:-(edgeRow a n:Int)≤(strike seed (a,a) n).2:=by
    apply Classical.byContradiction;intro C
    have V:=Rule30FiniteConfigs.evol_eq_false_of_lt (x:=seed) (lo:=0) left_seed
      (edgeRow a n) (strike seed (a,a) n).2 (by omega)
    change Rule30Realization.evol seed (edgeRow a n) (strike seed (a,a) n).2=true at B
    rw [V] at B
    contradiction
  rw [edge_col] at H
  omega

/-- The row of an edge strike passes every intermediate integer. -/
theorem row_realizes (a n k t:Nat) (lo:edgeRow a n≤t)
    (hi:t≤edgeRow a (n+k)):∃i≤k,edgeRow a (n+i)=t:=by
  induction k with
  | zero=>refine ⟨0,by omega,?_⟩;simpa using Nat.le_antisymm lo (by simpa using hi)
  | succ k ih=>
    by_cases H:t≤edgeRow a (n+k)
    · obtain ⟨i,hi,E⟩:=ih H
      exact ⟨i,by omega,E⟩
    · have B:=row_step_bound a (n+k)
      rw [show n+(k+1)=n+k+1 by omega] at hi
      refine ⟨k+1,by omega,?_⟩
      rw [show n+(k+1)=n+k+1 by omega]
      omega

/-- A settled left wall determines the eventual period class even
at earlier vertices on a sufficiently deep right diagonal.
If the vertex is too early, its strike reaches the settled time
strictly west of the wall, because it never moves east. -/
theorem follows_iff_wall_level (P J T n a:Nat) (depth:2*T≤n+J)
    (wall:∀q,Black seed q→T≤q.1→
      (Follows seed q P ↔ Rule30StrikePeriods.diag q<(J:Int))):
    Follows seed (a,a) P ↔ 2*edgeRow a n<n+J:=by
  let q:=strike seed (a,(a:Int)) n
  have B:Black seed q:=strike_black (edge_black a) n
  have U:(Follows seed q P ↔ Follows seed (a,a) P):=follows_tail n P
  by_cases L:T≤edgeRow a n
  · have H:=wall q B L
    rw [←U,H]
    unfold Rule30StrikePeriods.diag
    change (edgeRow a n:Int)+(strike seed (a,a) n).2<(J:Int) ↔ _
    rw [edge_col]
    omega
  · have H:edgeRow a n<T:=by omega
    have Q:T≤edgeRow a (n+2*T):=by
      have W:=row_ge_half a (n+2*T)
      omega
    obtain ⟨i,_,I⟩:=row_realizes a n (2*T) T (by omega) Q
    have C:=strike_black (edge_black a) (n+i)
    have col:=Rule30AlternatingStrikeArrival.col_nonincreasing (a,(a:Int)) n i
    rw [edge_col a n] at col
    have W:Rule30StrikePeriods.diag (strike seed (a,a) (n+i))<(J:Int):=by
      unfold Rule30StrikePeriods.diag
      change (edgeRow a (n+i):Int)+(strike seed (a,a) (n+i)).2<(J:Int)
      rw [I]
      omega
    have F: Follows seed (a,a) P:=(follows_tail (x:=seed) (q:=(a,(a:Int))) (n+i) P).1
      ((wall _ C (by change T≤edgeRow a (n+i);rw [I];exact Nat.le_refl T)).2 W)
    exact ⟨fun _=>by omega,fun _=>F⟩

/-- Exact east-west bridge: from a true eventual left-wall
certificate (J,T), recover its global right-edge period cutoff by
one inverse threshold on the original R-diagonals. No assumption
of centre alternation, and no search over edge starting ages. -/
theorem cutoff_from_wall (P E J T n:Nat) (depth:2*T≤n+J)
    (H:∀a,Follows seed (a,a) P ↔ a<E)
    (wall:∀q,Black seed q→T≤q.1→
      (Follows seed q P ↔ Rule30StrikePeriods.diag q<(J:Int))):
    cut n ((n+J+1)/2)=E:=by
  have equiv:∀a,a<E ↔ a<cut n ((n+J+1)/2):=by
    intro a
    have A:=H a
    have B:=follows_iff_wall_level P J T n a depth wall
    have C:=cut_spec n ((n+J+1)/2) a
    constructor
    · intro K
      have L:=B.1 (A.2 K)
      apply Classical.byContradiction;intro M
      have V:=C.1 (by omega : cut n ((n+J+1)/2) ≤ a)
      omega
    · intro K
      apply A.1
      apply B.2
      apply Classical.byContradiction;intro L
      have V:=C.2 (by omega : (n+J+1)/2≤edgeRow a n)
      omega
  have A:=equiv E
  have B:=equiv (cut n ((n+J+1)/2))
  omega

/-- A wall which has already become white when it reaches the
centre fixes the frontier there to its period cutoff. -/
theorem cutoff_at_white_crossing (P E J T:Nat) (early:T≤J)
    (H:∀a,Follows seed (a,a) P ↔ a<E)
    (wall:∀q,Black seed q→T≤q.1→
      (Follows seed q P ↔ Rule30StrikePeriods.diag q<(J:Int)))
    (white:cell J 0=false):frontier J=E:=by
  have A:=cutoff_from_wall P E J T J (by omega) H wall
  rw [show (J+J+1)/2=J by omega] at A
  have B:∀a,J≤edgeRow a J ↔ J+1≤edgeRow a J:=by
    intro a
    constructor
    · intro L
      by_cases EQ:edgeRow a J=J
      · have K:=strike_black (edge_black a) J
        unfold Black at K
        change Rule30Realization.evol seed (edgeRow a J) _=true at K
        rw [edge_col,EQ,evol_seed,show (J:Int)-J=0 by omega,white] at K
        contradiction
      · omega
    · omega
  have K:∀a,cut J J≤a ↔ frontier J≤a:=by
    intro a
    unfold frontier
    rw [cut_spec,cut_spec,B]
  have C:=K (cut J J)
  have D:=K (frontier J)
  omega

theorem cut_le_target (n t:Nat):cut n t≤t:=
    (cut_spec n t t).2 (row_bound t n)

/-- Start the inverse at the earliest right-diagonal level allowed
by the wall certificate. This is one explicit formula for E. -/
theorem cutoff_at_first_wall_level (P E J T:Nat)
    (H:∀a,Follows seed (a,a) P ↔ a<E)
    (wall:∀q,Black seed q→T≤q.1→
      (Follows seed q P ↔ Rule30StrikePeriods.diag q<(J:Int))):
    E=cut (2*T-J) (max T ((J+1)/2)):=by
  have B:2*T≤(2*T-J)+J:=by omega
  have C:=cutoff_from_wall P E J T (2*T-J) B H wall
  have D:((2*T-J)+J+1)/2=max T ((J+1)/2):=by omega
  rw [D] at C
  exact C.symm

/-- In particular the old existence bound for the edge cutoff
can be replaced by max(T,ceil(J/2)). If the white wall settles
before its half-depth, the cutoff is exactly ceil(J/2). -/
theorem cutoff_wall_bound (P E J T:Nat)
    (H:∀a,Follows seed (a,a) P ↔ a<E)
    (wall:∀q,Black seed q→T≤q.1→
      (Follows seed q P ↔ Rule30StrikePeriods.diag q<(J:Int))):
    E≤max T ((J+1)/2):=by
  rw [cutoff_at_first_wall_level P E J T H wall]
  exact cut_le_target _ _

theorem cutoff_early_exact (P E J T:Nat) (early:2*T≤J)
    (H:∀a,Follows seed (a,a) P ↔ a<E)
    (wall:∀q,Black seed q→T≤q.1→
      (Follows seed q P ↔ Rule30StrikePeriods.diag q<(J:Int))):
    E=(J+1)/2:=by
  have C:=cutoff_from_wall P E J T 0 (by omega) H wall
  simpa [cut] using C.symm

/-- Use a certified wall alone, without checking two separate
edge-strike landing certificates. -/
theorem cert_cut_inverse (T J P:Nat) (ht:1≤T) (hj:1≤J) (pos:0<P)
    (C:Rule30StrikeCutoffFixture.WallCert T J P):
    ∀a,Follows seed (a,a) P ↔ a<cut (2*T-J) (max T ((J+1)/2)):=by
  obtain ⟨per,white,anti⟩:=Rule30StrikeCutoffFixture.cert_wall T J P ht hj pos C
  obtain ⟨E,H⟩:=Rule30StrikePeriods.edge_cut pos
  have K:=cutoff_at_first_wall_level P E J T H
    (Rule30StrikeCutoffFixture.wall_classifier T J P pos per white anti)
  intro a
  rw [←K]
  exact H a

/-- Kernel-checkable implementation for the already known
fixed certificates; the theorem above does not depend on these. -/
def packedR (j t:Nat):Bool:=
  if j≤2*t then (Rule30StrikeCutoffFixture.packed t).testBit (2*t-j) else false

theorem packedR_exact (j t:Nat):packedR j t=R j t:=by
  unfold packedR
  by_cases H:j≤2*t
  · rw [ite_eq_left H,Rule30StrikeCutoffFixture.packed_bit]
    unfold Rule30Diagonals.D R
    congr 1
    omega
  · rw [ite_eq_right H,Rule30RightPeriods.R_lt (by omega)]

def packedCut : Nat→Nat→Nat
  | 0,t=>t
  | _+1,0=>0
  | n+1,t+1=>packedCut n (if packedR (n+1) t then t+1 else t)

theorem packedCut_exact:∀n t,packedCut n t=cut n t
  | 0,t=>rfl
  | n+1,0=>rfl
  | n+1,t+1=>by rw [packedCut,packedR_exact,packedCut_exact n,cut]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem existing_cutoff_checks:
    cut 2 2=2 ∧ cut 1 4=4 ∧ cut 34 31=16 ∧ cut 603 501=196:=by
  rw [←packedCut_exact,←packedCut_exact,←packedCut_exact,←packedCut_exact]
  decide +kernel

/-- Already-small witness: an isolated black central cell need
not increase the edge frontier. Thus its plateau parity alone
is not a characterization of all central bits. -/
theorem isolated_black_not_new_edge:
    cell 12 0=false ∧ cell 13 0=true ∧ cell 14 0=false ∧ frontier 12=frontier 13:=by
  have c12:cell 12 0=false:=by
    change Rule30Diagonals.D 12 12=false
    rw [←Rule30StrikeCutoffFixture.packed_bit]
    decide
  have c13:cell 13 0=true:=by
    change Rule30Diagonals.D 13 13=true
    rw [←Rule30StrikeCutoffFixture.packed_bit]
    decide
  have c14:cell 14 0=false:=by
    change Rule30Diagonals.D 14 14=false
    rw [←Rule30StrikeCutoffFixture.packed_bit]
    decide
  refine ⟨c12,c13,c14,?_⟩
  unfold frontier
  rw [←packedCut_exact,←packedCut_exact]
  decide +kernel

end Ruliology.CellularAutomata.Rule30StrikeInverseFrontier
