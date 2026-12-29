module

public import Ruliology.CellularAutomata.Rule30StrikeInverseFrontier

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! Exact dyadic phase transport of the edge-origin fibre partition.
This links right-diagonal period records to global strike cutoffs
and to inverse-frontier plateaus, without scanning larger horizons. -/
namespace Ruliology.CellularAutomata.Rule30StrikeRecordFibres
open Rule30Realization (seed)
open Rule30Strikes
open Rule30StrikePeriods (Follows follows_tail)
open Rule30StrikeOriginRigidity (edgeRow rim_step rim_period_parallel)
open Rule30StrikeParityCancellation (gap row_order row_bound distinct_period_positive_gap)
open Rule30StrikeInverseFrontier (cut cut_spec frontier no_split_merged cutoff_from_wall)
open Rule30RightPeriods (Per antiperiod)
open Rule30Diagonals (R R_step)

/-- The cardinality of the preimage of a row at a fixed level.
It is an interval of edge-start ages, including all mergers. -/
def fibre (n t:Nat):Nat:=cut n (t+1)-cut n t

theorem cut_mono (n t:Nat):cut n t≤cut n (t+1):=by
  let a:=cut n (t+1)
  have V: t+1≤edgeRow a n:=(cut_spec n (t+1) a).1 (Nat.le_refl _)
  exact (cut_spec n t a).2 (by omega)

theorem fibre_exact (n t a:Nat):
    edgeRow a n=t ↔ cut n t≤a ∧ a<cut n (t+1):=by
  have P:=cut_spec n t a
  have Q:=cut_spec n (t+1) a
  omega

theorem fibre_sum (n t:Nat):cut n (t+1)=cut n t+fibre n t:=by
  unfold fibre
  have V:=cut_mono n t
  omega

/-- A common period of the right diagonals gives a translated
inverse threshold as soon as the original threshold is positive.
The positivity proviso handles the actual edge-origin boundary. -/
theorem inverse_translate (J H t:Nat) (P:Per J H) (pos:0<cut J t):
    cut J (t+H)=cut J t+H:=by
  let c:=cut J t
  have A: t≤edgeRow c J:=(cut_spec J t c).1 (Nat.le_refl _)
  have B: edgeRow (c+H) J=edgeRow c J+H:=rim_period_parallel J H P c J (by omega)
  have L:cut J (t+H)≤c+H:=(cut_spec J (t+H) (c+H)).2 (by omega)
  have M:edgeRow (c-1) J<t:=by
    apply Classical.byContradiction;intro C
    have V:cut J t≤c-1:=(cut_spec J t (c-1)).2 (by omega)
    dsimp [c] at V
    omega
  have W:edgeRow ((c-1)+H) J=edgeRow (c-1) J+H:=
    rim_period_parallel J H P (c-1) J (by omega)
  have U:(c-1)+H<cut J (t+H):=by
    apply Classical.byContradiction;intro C
    have V:t+H≤edgeRow ((c-1)+H) J:=(cut_spec J (t+H) ((c-1)+H)).1 (by omega)
    omega
  change cut J (t+H)=c+H
  dsimp [c] at L U ⊢
  omega

/-- At the next doubling record, the inverse threshold gap changes
by the size of precisely ONE occupied fibre (not merely one cell).
The sign is fixed by the original turn bit. -/
theorem inverse_record_gap (J H t:Nat) (P:Per J H) (N:¬Per (J+1) H)
    (pos:0<cut J t):
    (R (J+1) t=true ∧
      cut (J+1) (t+1+H)+fibre J t=cut (J+1) (t+1)+H) ∨
    (R (J+1) t=false ∧
      cut (J+1) (t+1+H)=cut (J+1) (t+1)+H+fibre J t):=by
  have pp:0<cut J (t+1):=Nat.lt_of_lt_of_le pos (cut_mono J t)
  have A:=inverse_translate J H t P pos
  have B:=inverse_translate J H (t+1) P pp
  rw [show t+1+H=t+H+1 by omega] at B
  have C:=antiperiod P N t
  have E:=fibre_sum J t
  rw [show t+1+H=t+H+1 by omega,cut,cut,C]
  cases K:R (J+1) t <;> simp <;> omega

/-- The gap at the first new period has an exact mean over its
two dyadic phase lifts, for arbitrary ordered edge-start ages. -/
theorem record_gap_mean (J H a b:Nat) (ab:a≤b) (P:Per J H) (N:¬Per (J+1) H):
    gap a b (J+1)+gap (a+H) (b+H) (J+1)=2*gap a b J:=by
  have A:=rim_period_parallel J H P a J (by omega)
  have B:=rim_period_parallel J H P b J (by omega)
  have C:=row_order ab J
  have D:=row_order ab (J+1)
  have E:=row_order (Nat.add_le_add_right ab H) (J+1)
  unfold gap
  rw [rim_step a J,rim_step b J] at D ⊢
  rw [rim_step (a+H) J,rim_step (b+H) J,A,B,
    antiperiod P N,antiperiod P N] at E ⊢
  cases U:R (J+1) (edgeRow a J) <;> cases V:R (J+1) (edgeRow b J) <;>
    simp [U,V] at D E ⊢ <;> omega

private theorem edge_black (a n:Nat):Black seed (strike seed (a,a) n):=by
  apply strike_black
  unfold Black
  rw [Rule30Realization.evol_seed]
  exact Rule30Diagonals.R_zero a

/-- Every occupied edge-origin row is a genuinely black R cell. -/
theorem row_black (a n:Nat):R n (edgeRow a n)=true:=by
  have B:=edge_black a n
  unfold Black at B
  rw [Rule30Realization.evol_seed,Rule30StrikeInverseFrontier.edge_col] at B
  exact B

/-- For a unit gap at a doubling record, exactly one of the two
phase lifts merges and the other expands to gap two. -/
theorem unit_record_split (J H a b:Nat) (hj:1≤J) (ab:a≤b)
    (P:Per J H) (N:¬Per (J+1) H) (unit:gap a b J=1):
    (R (J+1) (edgeRow a J)=true ∧ gap a b (J+1)=2 ∧
      gap (a+H) (b+H) (J+1)=0) ∨
    (R (J+1) (edgeRow a J)=false ∧ gap a b (J+1)=0 ∧
      gap (a+H) (b+H) (J+1)=2):=by
  have O:=row_order ab J
  have V:edgeRow b J=edgeRow a J+1:=by unfold gap at unit;omega
  have E:R (J+1) (edgeRow b J)= !R (J+1) (edgeRow a J):=by
    rw [V]
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hj
    rw [show 1+j+1=j+2 by omega,R_step]
    have B:=row_black a (1+j)
    rw [show j+1=1+j by omega,B]
    cases R j (edgeRow a (1+j)) <;> cases R (j+2) (edgeRow a (1+j)) <;> rfl
  have M:=record_gap_mean J H a b ab P N
  rw [unit] at M
  have L:gap a b (J+1)=if R (J+1) (edgeRow a J) then 2 else 0:=by
    unfold gap
    rw [rim_step a J,rim_step b J,E,V]
    cases R (J+1) (edgeRow a J) <;> simp <;> omega
  cases K:R (J+1) (edgeRow a J) with
  | false=>simp [K] at L ⊢;omega
  | true=>simp [K] at L ⊢;omega

/-- The gap vanishes iff the actual two strikes have merged. -/
theorem merge_iff_zero {a b k:Nat} (ab:a≤b):
    gap a b k=0 ↔ strike seed (a,a) k=strike seed (b,b) k:=by
  constructor
  · intro G
    have O:=row_order ab k
    unfold gap at G
    have E:edgeRow a k=edgeRow b k:=by omega
    have U:=strike_level (x:=seed) (a,(a:Int)) k
    have V:=strike_level (x:=seed) (b,(b:Int)) k
    refine Prod.ext E ?_
    unfold edgeRow at E
    simp only at U V
    omega
  · intro M
    have E:edgeRow a k=edgeRow b k:=congrArg Prod.fst M
    unfold gap
    omega

/-- A positive global period cutoff can never split a merged
pair of adjacent edge-start ages. -/
theorem cutoff_gap_positive (P a k:Nat)
    (H:∀b,Follows seed (b,b) P ↔ b<a+1):
    0<gap a (a+1) k:=
  distinct_period_positive_gap (by omega)
    ((H a).2 (by omega))
    (fun Q=> by
      have V: a+1<a+1:=(H (a+1)).1 Q
      omega) k

/-- A frontier at or after a merger cannot split that pair either. -/
theorem frontier_gap_positive (a k n:Nat) (kn:k≤n)
    (F:frontier n=a+1):0<gap a (a+1) k:=by
  by_cases Z:gap a (a+1) k=0
  · have M:=(merge_iff_zero (show a≤a+1 by omega)).1 Z
    have E:=no_split_merged a (a+1) k n kn M
    rw [F] at E
    omega
  · omega

/-- At a unit-gap record, the next dyadic phase bit of any global
cutoff splitting this pair is forced. The other phase is excluded
for ALL strike periods, not only the current one. -/
theorem unit_record_cut_selector (J H a P Q:Nat) (hj:1≤J)
    (per:Per J H) (notper:¬Per (J+1) H) (unit:gap a (a+1) J=1):
    ¬((∀b,Follows seed (b,b) P ↔ b<a+1) ∧
      (∀b,Follows seed (b,b) Q ↔ b<(a+H)+1)):=by
  rintro ⟨A,B⟩
  have E:=cutoff_gap_positive P a (J+1) A
  have F:=cutoff_gap_positive Q (a+H) (J+1) B
  rw [show a+H+1=a+1+H by omega] at F
  obtain ⟨_,_,G⟩|⟨_,G,_⟩:=unit_record_split J H a (a+1) hj (by omega) per notper unit
  · omega
  · omega

theorem unit_record_frontier_selector (J H a n m:Nat) (hj:1≤J)
    (per:Per J H) (notper:¬Per (J+1) H) (unit:gap a (a+1) J=1)
    (hn:J+1≤n) (hm:J+1≤m):
    ¬(frontier n=a+1 ∧ frontier m=(a+H)+1):=by
  rintro ⟨A,B⟩
  have E:=frontier_gap_positive a (J+1) n hn A
  have F:=frontier_gap_positive (a+H) (J+1) m hm B
  rw [show a+H+1=a+1+H by omega] at F
  obtain ⟨_,_,G⟩|⟨_,G,_⟩:=unit_record_split J H a (a+1) hj (by omega) per notper unit
  · omega
  · omega

/-- A merged pair excludes the entire congruence class of
candidate cutoffs translated by a genuine right-prefix period. -/
theorem translated_merge_excludes_cut (k H a r P:Nat) (per:Per k H)
    (merge:gap a (a+1) k=0):
    ¬(∀b,Follows seed (b,b) P ↔ b<a+1+r*H):=by
  intro F
  have E:=Rule30StrikeParityCancellation.gap_translate a (a+1) k (r*H)
    (per.mul r) k (by omega)
  rw [merge] at E
  have L:=cutoff_gap_positive P (a+r*H) k (by
    intro b
    rw [F]
    omega)
  rw [show a+r*H+1=a+1+r*H by omega] at L
  omega

theorem translated_merge_excludes_frontier (k H a r n:Nat) (per:Per k H)
    (merge:gap a (a+1) k=0) (kn:k≤n):
    frontier n≠a+1+r*H:=by
  intro F
  have E:=Rule30StrikeParityCancellation.gap_translate a (a+1) k (r*H)
    (per.mul r) k (by omega)
  rw [merge] at E
  have L:=frontier_gap_positive (a+r*H) k n kn (by omega : frontier n=(a+r*H)+1)
  rw [show a+r*H+1=a+1+r*H by omega] at L
  omega

/-- Initial pairs merge by the first step, uniformly in age. -/
theorem first_pair_merge (m:Nat):gap (2*m) (2*m+1) 1=0:=by
  unfold gap
  rw [show (1:Nat)=0+1 by rfl,rim_step (2*m),rim_step (2*m+1)]
  change (2*m+1+(if R 1 (2*m+1) then 0 else 1))-
    (2*m+(if R 1 (2*m) then 0 else 1))=0
  rw [Rule30RightPeriods.R_one_eq,Rule30RightPeriods.R_one_eq]
  have E:(2*m+1)%2=1:=by omega
  have F:(2*m)%2=0:=by omega
  rw [E,F]
  simp

/-- Every global period cutoff is even, independent of the
central-column hypothesis. -/
theorem cutoff_even (P E:Nat) (H:∀a,Follows seed (a,a) P ↔ a<E):E%2=0:=by
  by_cases Z:E%2=0
  · exact Z
  · have W:E=2*(E/2)+1:=by omega
    have L:=cutoff_gap_positive P (2*(E/2)) 1 (by intro a;rw [←W];exact H a)
    rw [first_pair_merge] at L
    omega

/-- Same necessary condition for the entire forward frontier
after the first edge pair merge. -/
theorem frontier_even (n:Nat) (late:1≤n):frontier n%2=0:=by
  by_cases Z:frontier n%2=0
  · exact Z
  · have W:frontier n=2*(frontier n/2)+1:=by omega
    have L:=frontier_gap_positive (2*(frontier n/2)) 1 n late W
    rw [first_pair_merge] at L
    omega

/-- The same initial-pair constraint applies to every inverse
threshold, not just the central frontier. -/
theorem inverse_even (n t:Nat) (late:1≤n):cut n t%2=0:=by
  by_cases Z:cut n t%2=0
  · exact Z
  · let m:=cut n t/2
    have W:cut n t=2*m+1:=by dsimp [m];omega
    have E:=(merge_iff_zero (show 2*m≤2*m+1 by omega)).1 (first_pair_merge m)
    have M:strike seed (2*m,(2*m:Nat)) n=strike seed (2*m+1,((2*m+1:Nat):Int)) n:=by
      rw [show n=1+(n-1) by omega,strike_add,strike_add,E]
    have Q:edgeRow (2*m) n=edgeRow (2*m+1) n:=congrArg Prod.fst M
    have L:=(cut_spec n t (2*m)).2
    have R:=(cut_spec n t (2*m+1)).1 (by omega)
    rw [←Q] at R
    omega

theorem fibre_even (n t:Nat) (late:1≤n):fibre n t%2=0:=by
  have E:=inverse_even n t late
  have F:=inverse_even n (t+1) late
  have B:=cut_mono n t
  unfold fibre
  omega

/-- Fixed small regression: the pair of ages 5,6 merges by level
four, excluding residue 6 modulo 8 at every later level.
This is one illustration of the general periodic merge theorem. -/
private theorem merge_five_six:gap 5 6 4=0:=by decide +kernel

private theorem right_four_per:Per 4 8:=by
  exact Rule30RightPeriods.per_upper 4 (by decide)

theorem cutoff_not_six (P E:Nat) (F:∀a,Follows seed (a,a) P ↔ a<E):E%8≠6:=by
  intro H
  have V:E=6+(E/8)*8:=by omega
  apply translated_merge_excludes_cut 4 8 5 (E/8) P right_four_per merge_five_six
  intro a
  change Follows seed (a,a) P ↔ a<6+E/8*8
  rw [←V]
  exact F a

theorem frontier_not_six (n:Nat) (late:4≤n):frontier n%8≠6:=by
  intro H
  have V:frontier n=6+(frontier n/8)*8:=by omega
  exact translated_merge_excludes_frontier 4 8 5 (frontier n/8) n
    right_four_per merge_five_six late V

def allowed (e:Nat):Prop:=e%8=0 ∨ e%8=2 ∨ e%8=4

theorem cutoff_allowed (P E:Nat) (F:∀a,Follows seed (a,a) P ↔ a<E):allowed E:=by
  have A:=cutoff_even P E F
  have B:=cutoff_not_six P E F
  unfold allowed
  omega

theorem frontier_allowed (n:Nat) (late:4≤n):allowed (frontier n):=by
  have A:=frontier_even n (by omega)
  have B:=frontier_not_six n late
  unfold allowed
  omega

/-- Rank among only the allowed boundary values 0,2,4 mod 8.
A strict frontier increase spends at least one unit of this rank. -/
def boundaryRank (e:Nat):Nat:=3*(e/8)+(e%8)/2

theorem rank_strict {a b:Nat} (A:allowed a) (B:allowed b) (ab:a<b):
    boundaryRank a<boundaryRank b:=by
  unfold allowed at A B
  unfold boundaryRank
  omega

theorem rank_upper {e:Nat} (A:allowed e):8*boundaryRank e≤3*e+4:=by
  unfold allowed at A
  unfold boundaryRank
  omega

/-- Count strict frontier jumps, starting immediately after row s. -/
def jumps (s:Nat):Nat→Nat
  | 0=>0
  | k+1=>jumps s k+(if frontier (s+k)<frontier (s+k+1) then 1 else 0)

theorem jumps_rank (s:Nat) (late:4≤s):∀k,
    jumps s k+boundaryRank (frontier s)≤boundaryRank (frontier (s+k))
  | 0=>by simp [jumps]
  | k+1=>by
    have I:=jumps_rank s late k
    have M:=Rule30StrikeInverseFrontier.frontier_mono (s+k)
    have A:=frontier_allowed (s+k) (by omega)
    have B:=frontier_allowed (s+k+1) (by omega)
    rw [jumps,show s+(k+1)=s+k+1 by omega]
    by_cases C:frontier (s+k)<frontier (s+k+1)
    · rw [ite_eq_left C]
      have R:=rank_strict A B C
      omega
    · rw [ite_eq_right C]
      have E:frontier (s+k)=frontier (s+k+1):=by omega
      rw [←E]
      omega

theorem jumps_upper (s:Nat) (late:4≤s) (k:Nat):
    8*jumps s k≤3*(s+k+1)+4:=by
  have H:=jumps_rank s late k
  have B:=rank_upper (frontier_allowed (s+k) (by omega))
  have C:=Rule30StrikeInverseFrontier.frontier_le (s+k)
  omega

/-- Count black central cells and the subset not accompanied
by a new edge arrival. No finite-horizon assumption. -/
def blacks (s:Nat):Nat→Nat
  | 0=>0
  | k+1=>blacks s k+(if Rule30Jen.cell (s+k+1) 0 then 1 else 0)

def missed (s:Nat):Nat→Nat
  | 0=>0
  | k+1=>missed s k+(if Rule30Jen.cell (s+k+1) 0 &&
      decide (frontier (s+k)=frontier (s+k+1)) then 1 else 0)

theorem count_split (s:Nat):∀k,blacks s k=jumps s k+missed s k
  | 0=>rfl
  | k+1=>by
    rw [blacks,jumps,missed,count_split s k]
    cases C:Rule30Jen.cell (s+k+1) 0 with
    | false=>
      have E:=Rule30StrikeInverseFrontier.frontier_white (s+k) C
      simp [E]
    | true=>
      have M:=Rule30StrikeInverseFrontier.frontier_mono (s+k)
      by_cases W:frontier (s+k)=frontier (s+k+1)
      · simp [W];omega
      · have L:frontier (s+k)<frontier (s+k+1):=by omega
        simp [W,L];omega

theorem alternating_black_lower {T:Nat}
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0= !Rule30Jen.cell t 0)
    (s:Nat) (late:T≤s):∀k,k≤2*blacks s k+1:=by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih=>
    cases k with
    | zero=>simp [blacks]
    | succ k=>
      cases k with
      | zero=>simp [blacks]
      | succ k=>
        have I:=ih k (by omega)
        have E:=alt (s+k+1) (by omega)
        rw [blacks,blacks,show s+(k+1)+1=s+k+1+1 by omega,E]
        cases Rule30Jen.cell (s+k+1) 0 <;> simp <;> omega

/-- Necessary density obstruction under hypothetical alternation:
at least 1/8 of late time indices must be black centres with no
new edge origin arriving. This is a uniform theorem, not an
empirical density estimate. -/
theorem alternating_missed_lower {T:Nat}
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0= !Rule30Jen.cell t 0)
    (s:Nat) (late:T≤s) (four:4≤s) (k:Nat):
    k≤8*missed s k+3*s+11:=by
  have A:=alternating_black_lower alt s late k
  have B:=count_split s k
  have C:=jumps_upper s four k
  omega

/-- If the previous centre is white, a black centre missed by
the inverse frontier contains no actual right-edge strike. -/
theorem missed_not_on_edge (n:Nat)
    (white:Rule30Jen.cell n 0=false) (no:frontier n=frontier (n+1)):
    ∀a,strike seed (a,a) (n+1)≠(n+1,0):=by
  intro a H
  have C:0<(strike seed (a,a) n).2:=by
    have L:=Rule30AlternatingStrikeArrival.col_nonincreasing (a,(a:Int)) n 1
    rw [H] at L
    by_cases E:(strike seed (a,a) n).2=0
    · have R:=strike_level (x:=seed) (a,(a:Int)) n
      rw [E] at R
      have P:strike seed (a,a) n=(n,0):=Prod.ext (by simp only at R;omega) E
      have B:=edge_black a n
      rw [P] at B
      unfold Black at B
      rw [Rule30Realization.evol_seed,white] at B
      contradiction
    · simp only at L
      omega
  have W:=(Rule30StrikeInverseFrontier.arrival_interval a n).2 ⟨C,H⟩
  omega

/-- The interior birth pattern of the black forest: 1000 in the
previous row. The new black cell has no incoming black strike
from the right or from above. -/
def Born (q:Cell):Prop:=
  0<q.1 ∧ Rule30Jen.cell (q.1-1) (q.2-1)=true ∧
  Rule30Jen.cell (q.1-1) q.2=false ∧
  Rule30Jen.cell (q.1-1) (q.2+1)=false ∧
  Rule30Jen.cell (q.1-1) (q.2+2)=false

theorem birth_iff_root (t:Nat) (p:Int):
    Born (t+1,p) ↔ Black seed (t+1,p) ∧ ¬Black seed (t+1,p+1) ∧ ¬Black seed (t,p):=by
  simp only [Born,Black,Rule30Realization.evol_seed,Nat.add_sub_cancel]
  change ((0<t+1) ∧ Rule30Jen.cell t (p-1)=true ∧
    Rule30Jen.cell t p=false ∧ Rule30Jen.cell t (p+1)=false ∧ Rule30Jen.cell t (p+2)=false) ↔
    Rule30Jen.rule (Rule30Jen.cell t (p-1)) (Rule30Jen.cell t p) (Rule30Jen.cell t (p+1))=true ∧
      ¬Rule30Jen.rule (Rule30Jen.cell t ((p+1)-1)) (Rule30Jen.cell t (p+1))
        (Rule30Jen.cell t ((p+1)+1))=true ∧ ¬Rule30Jen.cell t p=true
  rw [show p+1-1=p by omega,show p+1+1=p+2 by omega]
  cases Rule30Jen.cell t (p-1) <;> cases Rule30Jen.cell t p <;>
    cases Rule30Jen.cell t (p+1) <;> cases Rule30Jen.cell t (p+2) <;>
    simp [Rule30Jen.rule]

/-- Every black vertex can be traced back either to the actual
right edge or to a genuine interior birth, by decreasing its
right-diagonal level. There is no assumption of a free exterior. -/
theorem edge_or_birth (q:Cell) (B:Black seed q):
    (∃a n,strike seed (a,a) n=q) ∨ ∃r n,Born r ∧ strike seed r n=q:=by
  have inside (q:Cell) (B:Black seed q):(q.2:Int)≤q.1:=by
    apply Classical.byContradiction;intro C
    unfold Black at B
    rw [Rule30Realization.evol_seed,Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega)] at B
    contradiction
  have main:∀(k:Nat) (q:Cell),Black seed q→(q.1:Int)-q.2=k→
      ((∃a n,strike seed (a,a) n=q) ∨ ∃r n,Born r ∧ strike seed r n=q):=by
    intro k
    induction k with
    | zero=>
      intro q B K
      exact Or.inl ⟨q.1,0,by change (q.1,(q.1:Int))=q; exact Prod.ext rfl (by omega)⟩
    | succ k ih=>
      intro q B K
      have stepback (r:Cell) (R:Black seed r) (S:next seed r=q)
          (L:(r.1:Int)-r.2=k):
          (∃a n,strike seed (a,a) n=q) ∨ ∃r n,Born r ∧ strike seed r n=q:=by
        obtain ⟨a,n,E⟩|⟨z,n,Z,E⟩:=ih r R L
        · exact Or.inl ⟨a,n+1,by rw [strike,E,S]⟩
        · exact Or.inr ⟨z,n+1,Z,by rw [strike,E,S]⟩
      by_cases W:Black seed (q.1,q.2+1)
      · apply stepback (q.1,q.2+1) W
        · unfold next
          simp only
          rw [show q.2+1-1=q.2 by omega]
          have C:Rule30Realization.evol seed q.1 q.2=true:=B
          rw [C];simp
        · simp only;omega
      · have rowpos:0<q.1:=by
          by_cases E:q.1=0
          · unfold Black at B
            rw [E,Rule30Realization.evol_seed] at B
            have Z:q.2=0:=by
              change decide (q.2=0)=true at B
              exact of_decide_eq_true B
            omega
          · omega
        by_cases U:Black seed (q.1-1,q.2)
        · apply stepback (q.1-1,q.2) U
          · have C:=below_black U
            have D:Rule30Realization.evol seed (q.1-1+1) q.2=true:=by
              rw [show q.1-1+1=q.1 by omega];exact B
            rw [D] at C
            have V:Rule30Realization.evol seed (q.1-1) (q.2-1)=false:=by
              cases H:Rule30Realization.evol seed (q.1-1) (q.2-1) <;> simp [H] at C ⊢
            unfold next
            simp only
            rw [V]
            simp
            exact Prod.ext (by omega) rfl
          · simp only;omega
        · refine Or.inr ⟨q,0,?_,rfl⟩
          have E:q=(q.1-1+1,q.2):=Prod.ext (by omega) rfl
          rw [E]
          apply (birth_iff_root (q.1-1) q.2).2
          rw [show q.1-1+1=q.1 by omega]
          exact ⟨B,W,U⟩
  have E:0≤(q.1:Int)-q.2:=by have M:=inside q B;omega
  exact main ((q.1:Int)-q.2).toNat q B (by omega)

theorem missed_has_interior_birth (n:Nat) (white:Rule30Jen.cell n 0=false)
    (black:Rule30Jen.cell (n+1) 0=true) (no:frontier n=frontier (n+1)):
    ∃r k,Born r ∧ 0≤r.2 ∧ r.2<r.1 ∧ r.1≤n+1 ∧ strike seed r k=(n+1,0):=by
  have B:Black seed (n+1,0):=by unfold Black;rw [Rule30Realization.evol_seed];exact black
  obtain ⟨a,k,E⟩|⟨r,k,R,E⟩:=edge_or_birth (n+1,0) B
  · have L:=strike_level (x:=seed) (a,(a:Int)) k
    rw [E] at L
    simp only at L
    have H:k=n+1:=by omega
    rw [H] at E
    exact False.elim (missed_not_on_edge n white no a E)
  · have U:=Rule30AlternatingStrikeArrival.col_nonincreasing r 0 k
    rw [Nat.zero_add,E] at U
    change 0≤r.2 at U
    have V:=strike_row (x:=seed) r k
    rw [E] at V
    have C:r.2<r.1:=by
      have BB:Black seed r:=by
        have W: r=(r.1-1+1,r.2):=Prod.ext (by have P:=R.1;omega) rfl
        rw [W]
        exact ((birth_iff_root _ _).1 (W ▸ R)).1
      by_cases K:r.2<(r.1:Int)
      · exact K
      · have L:r.2=(r.1:Int):=by
          apply Classical.byContradiction;intro N
          unfold Black at BB
          rw [Rule30Realization.evol_seed,Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega)] at BB
          contradiction
        have W:r=(r.1,(r.1:Int)):=Prod.ext rfl L
        rw [W] at E
        have H:=strike_level (x:=seed) (r.1,(r.1:Int)) k
        rw [E] at H
        simp only at H
        have N:k=n+1:=by omega
        rw [N] at E
        exact False.elim (missed_not_on_edge n white no r.1 E)
    exact ⟨r,k,R,U,C,V.1,E⟩

theorem missed_nonzero {s k:Nat} (H:0<missed s k):
    ∃n,s≤n ∧ n<s+k ∧ Rule30Jen.cell (n+1) 0=true ∧ frontier n=frontier (n+1):=by
  induction k with
  | zero=>simp [missed] at H
  | succ k ih=>
    by_cases M:0<missed s k
    · obtain ⟨n,L,U,B,F⟩:=ih M
      exact ⟨n,L,by omega,B,F⟩
    · rw [missed,show missed s k=0 by omega] at H
      cases B:Rule30Jen.cell (s+k+1) 0 with
      | false=>simp [B] at H
      | true=>
        by_cases E:frontier (s+k)=frontier (s+k+1)
        · exact ⟨s+k,by omega,by omega,B,E⟩
        · simp [B,E] at H

/-- A black strike crosses every intermediate row on its actual
downward path. -/
theorem strike_intermediate_row (q:Cell) (k A:Nat)
    (lo:q.1≤A) (hi:A≤(strike seed q k).1):
    ∃i≤k,(strike seed q i).1=A:=by
  induction k with
  | zero=>
    refine ⟨0,by omega,?_⟩
    change q.1≤A at lo
    change A≤q.1 at hi
    change q.1=A
    omega
  | succ k ih=>
    by_cases E:A≤(strike seed q k).1
    · obtain ⟨i,hi,U⟩:=ih E
      exact ⟨i,by omega,U⟩
    · have C:=strike_row (x:=seed) (strike seed q k) 1
      rw [←strike_add] at C
      refine ⟨k+1,by omega,?_⟩
      omega

theorem tri_mono {a b:Nat} (ab:a≤b):
    Rule30AlternatingStrikeArrival.tri a≤Rule30AlternatingStrikeArrival.tri b:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ab
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [show a+(k+1)=a+k+1 by omega,Rule30AlternatingStrikeArrival.tri]
    omega

/-- Under centre alternation, any strike born no later than A
which visits the centre at or after A does so by A+tri(A).
This is uniform in its original position and birth time. -/
theorem old_strike_arrival_bound {T:Nat}
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0= !Rule30Jen.cell t 0)
    (q:Cell) (B:Black seed q) (A k u:Nat) (late:T≤A)
    (old:q.1≤A) (arr:A≤u) (E:strike seed q k=(u,0)):
    u≤A+Rule30AlternatingStrikeArrival.tri A:=by
  obtain ⟨i,ik,I⟩:=strike_intermediate_row q k A old (by rw [E];exact arr)
  let r:=strike seed q i
  have Bq:Black seed r:=strike_black B i
  have west:=Rule30AlternatingStrikeArrival.col_nonincreasing q i (k-i)
  rw [show i+(k-i)=k by omega,E] at west
  have R:0≤r.2:=west
  let p:=r.2.toNat
  have S:r=(A,(p:Int)):=Prod.ext I (by dsimp [p];omega)
  have P:p≤A:=by
    by_cases H:p≤A
    · exact H
    · rw [S] at Bq
      unfold Black at Bq
      rw [Rule30Realization.evol_seed,Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega)] at Bq
      contradiction
  have Br:Black seed (A,(p:Int)):=S ▸ Bq
  obtain ⟨v,hv,hV,m,M,_⟩:=Rule30AlternatingStrikeArrival.arrival_bound alt p A late Br
  have F:strike seed (A,(p:Int)) (k-i)=(u,0):=by
    rw [←S]
    dsimp [r]
    rw [←strike_add,show i+(k-i)=k by omega]
    exact E
  have K:=Rule30AlternatingStrikeArrival.center_visit_unique alt (A,(p:Int)) Br late
    (show (strike seed (A,(p:Int)) m).2=0 by rw [M])
    (show (strike seed (A,(p:Int)) (k-i)).2=0 by rw [F])
  rw [K,F] at M
  have UV:u=v:=congrArg Prod.fst M
  have L:=tri_mono P
  omega

/-- Consequently an infinite alternating centre would require
genuine 1000 interior births arbitrarily late, whose black
strikes reach a centre cell not visited by any edge-origin
strike. This is still a necessary condition, not a contradiction. -/
theorem cofinal_interior_births {T:Nat}
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0= !Rule30Jen.cell t 0):
    ∀A≥T,∃r n k,A<r.1 ∧ Born r ∧ 0≤r.2 ∧ r.2<r.1 ∧
      strike seed r k=(n+1,0) ∧ frontier n=frontier (n+1):=by
  intro A late
  let s:=max 4 (A+Rule30AlternatingStrikeArrival.tri A)
  have st:T≤s:=by dsimp [s];omega
  have sf:4≤s:=by dsimp [s];omega
  let k:=3*s+12
  have lower:=alternating_missed_lower alt s st sf k
  have K:k=3*s+12:=rfl
  have P:0<missed s k:=by omega
  obtain ⟨n,hn,_,B,F⟩:=missed_nonzero P
  have an:T≤n:=by omega
  have W:Rule30Jen.cell n 0=false:=by
    have H:=alt n an
    rw [B] at H
    cases C:Rule30Jen.cell n 0 <;> simp [C] at H ⊢
  obtain ⟨r,j,R,N,M,_,E⟩:=missed_has_interior_birth n W B F
  have fresh:A<r.1:=by
    by_cases old:r.1≤A
    · have BB:Black seed r:=by
        have U:r=(r.1-1+1,r.2):=Prod.ext (by have P:=R.1;omega) rfl
        rw [U]
        exact ((birth_iff_root _ _).1 (U ▸ R)).1
      have H:=old_strike_arrival_bound alt r BB A j (n+1) late old (by dsimp [s] at hn;omega) E
      dsimp [s] at hn
      omega
    · omega
  exact ⟨r,n,j,fresh,R,N,M,E,F⟩

end Ruliology.CellularAutomata.Rule30StrikeRecordFibres
