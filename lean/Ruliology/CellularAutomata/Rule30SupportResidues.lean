module

public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! Exact residue and clipped-support carry calculus for Rule 30's singleton.
Private review draft. Based on Tigran Nersissian's support-set research and
previous AI-assisted Lean formalizations, using the Kit's Mahler–Lucas East
Algebra (credit in upstream README). No claim of P1 or P3 resolution. -/
namespace Ruliology.CellularAutomata.Rule30SupportResidues
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals
open Rule30Jen (cell)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def support (k:Nat):List Nat:=U Rule30Realization.seed 0 k

private theorem seed_right (p:Int) (h:0<p):Rule30Realization.seed p=false:=by
  simp [Rule30Realization.seed,show p≠0 by omega]

theorem support_read (k t:Nat):eval (support k) t=R k t:=by
  have H:=diagonal_recurrence Rule30Realization.seed 0 seed_right t k
  simpa [support,R,Rd,Rule30Realization.evol_seed] using H

theorem support_step (k:Nat):
    support (k+2)=(combined (support (k+1)) (support k)).map (·+1) := by
  unfold support
  rw [U]
  have z:Rule30Realization.seed (0-(k+2:Nat))=false:=by
    simp [Rule30Realization.seed,show (k:Int)+2≠0 by omega]
  rw [z]
  rfl

def wread (w:Nat→Bool):List Nat→Bool
  | []=>false
  | a::xs=>xor (w a) (wread w xs)

theorem wread_map (w:Nat→Bool) (f:Nat→Nat) (xs:List Nat):
    wread w (xs.map f)=wread (fun x=>w (f x)) xs:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [wread,ih]

theorem wread_congr (w v:Nat→Bool) (xs:List Nat)
    (h:∀x∈xs,w x=v x):wread w xs=wread v xs:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>rw [wread,wread,h a (by simp),ih (fun x hx=>h x (by simp [hx]))]

private theorem wread_xor (w v:Nat→Bool) (xs:List Nat):
    wread (fun x=>xor (w x) (v x)) xs=xor (wread w xs) (wread v xs):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [wread,ih,wread,wread]
    cases w a <;> cases v a <;> cases wread w xs <;> cases wread v xs <;> rfl

private theorem wread_append (w:Nat→Bool) (xs ys:List Nat):
    wread w (xs++ys)=xor (wread w xs) (wread w ys):=by
  induction xs with
  | nil=>simp [wread]
  | cons a xs ih=>
    simp only [List.cons_append,wread,ih]
    cases w a <;> cases wread w xs <;> cases wread w ys <;> rfl

private theorem toggle_nd (a:Nat) (xs:List Nat) (h:xs.Nodup):
    (toggle a xs).Nodup:=by
  unfold toggle;split
  · exact h.erase a
  · exact List.nodup_cons.mpr ⟨by assumption,h⟩

private theorem sym_nd (xs ys:List Nat) (h:ys.Nodup):(sym xs ys).Nodup:=by
  induction xs with
  | nil=>exact h
  | cons a xs ih=>exact toggle_nd a _ ih

private theorem mul_nd (xs ys:List Nat):(orMul xs ys).Nodup:=by
  induction xs with
  | nil=>simp [orMul]
  | cons a xs ih=>exact sym_nd _ _ ih

private theorem wread_erase (w:Nat→Bool) (a:Nat) (xs:List Nat)
    (nd:xs.Nodup) (h:a∈xs):
    wread w (xs.erase a)=xor (w a) (wread w xs):=by
  induction xs with
  | nil=>simp at h
  | cons b xs ih=>
    by_cases e:b=a
    · subst b
      simp only [List.erase_cons_head,wread]
      cases w a <;> cases wread w xs <;> rfl
    · have h':a∈xs:=by simpa [List.mem_cons,Ne.symm e] using h
      rw [List.erase_cons_tail (by simpa using e),wread,ih (List.nodup_cons.mp nd).2 h',wread]
      cases w a <;> cases w b <;> cases wread w xs <;> rfl

private theorem wread_toggle (w:Nat→Bool) (a:Nat) (xs:List Nat)
    (h:xs.Nodup):wread w (toggle a xs)=xor (w a) (wread w xs):=by
  unfold toggle;split
  · exact wread_erase w a xs h (by assumption)
  · rfl

private theorem wread_sym (w:Nat→Bool) (xs ys:List Nat) (h:ys.Nodup):
    wread w (sym xs ys)=xor (wread w xs) (wread w ys):=by
  induction xs with
  | nil=>simp [sym,wread]
  | cons a xs ih=>
    rw [sym,wread_toggle _ _ _ (sym_nd _ _ h),ih,wread]
    cases w a <;> cases wread w xs <;> cases wread w ys <;> rfl

private theorem wread_product (w:Nat→Bool) (xs ys:List Nat):
    wread w (orMul xs ys)=wread (fun x=>wread (fun y=>w (x|||y)) ys) xs:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [orMul,wread_sym _ _ _ (mul_nd _ _),wread_map,ih,wread]

private theorem wread_combined (w:Nat→Bool) (xs ys:List Nat) (nd:ys.Nodup):
    wread w (combined xs ys)=
      xor (xor (wread w xs) (wread w ys)) (wread (fun x=>wread (fun y=>w (x|||y)) ys) xs):=by
  rw [combined,wread_sym _ _ _ (mul_nd _ _),wread_sym _ _ _ nd,wread_product]

private theorem shift_nodup {xs:List Nat} (h:xs.Nodup) : (xs.map (·+1)).Nodup := by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons j xs ih=>
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp h).2⟩
    intro N
    obtain ⟨k,hk,E⟩:=List.mem_map.mp N
    have eq:k=j:=by change k+1=j+1 at E; omega
    exact (List.nodup_cons.mp h).1 (eq ▸ hk)

theorem U_nodup_all (x : Int→Bool) (M:Int) (j:Nat) : (U x M j).Nodup := by
  cases j with
  | zero=>change (constant (x M)).Nodup;cases x M <;> decide
  | succ j=>
    cases j with
    | zero=>
      unfold U
      apply sym_nd
      apply shift_nodup
      change (constant (x M)).Nodup
      cases x M <;> decide
    | succ j=>
      unfold U
      apply sym_nd
      apply shift_nodup
      unfold combined
      exact sym_nd _ _ (mul_nd _ _)

/-- Every weighted parity of residue classes is preserved, not just
a particular Lucas evaluation. -/
def ResidueEq (h:Nat) (xs ys:List Nat):Prop:=
  ∀w:Nat→Bool,wread (fun x=>w (x%2^h)) xs=wread (fun x=>w (x%2^h)) ys

def project (h:Nat) (xs:List Nat):List Nat:=sym (xs.map (·%2^h)) []

theorem project_nd (h:Nat) (xs:List Nat):(project h xs).Nodup:=
  sym_nd _ _ List.nodup_nil

theorem project_residue (h:Nat) (xs:List Nat):ResidueEq h xs (project h xs):=by
  intro w
  unfold project
  rw [wread_sym _ _ _ List.nodup_nil,wread_map]
  simp [wread]

theorem residue_step (h:Nat) {a b c d:List Nat}
    (hb:b.Nodup) (hd:d.Nodup) (A:ResidueEq h a c) (B:ResidueEq h b d):
    ResidueEq h ((combined a b).map (·+1)) ((combined c d).map (·+1)):=by
  intro w
  simp only [wread_map,wread_combined _ _ _ hb,wread_combined _ _ _ hd]
  have shift (x:Nat): w ((x+1)%2^h)=w (((x%2^h)+1)%2^h):=by rw [Nat.mod_add_mod]
  have left (xs:List Nat):wread (fun x=>w ((x+1)%2^h)) xs=
      wread (fun x=>w (((x%2^h)+1)%2^h)) xs:=wread_congr _ _ _ (fun x _=>shift x)
  rw [left a,left b,left c,left d,A (fun x=>w ((x+1)%2^h)),B (fun x=>w ((x+1)%2^h))]
  have prod (xs ys:List Nat):
      wread (fun x=>wread (fun y=>w (((x|||y)+1)%2^h)) ys) xs=
      wread (fun x=>wread (fun y=>w ((((x%2^h)|||(y%2^h))+1)%2^h)) ys) xs:=by
    apply wread_congr
    intro x _
    apply wread_congr
    intro y _
    rw [←Nat.or_mod_two_pow,Nat.mod_add_mod]
  rw [prod a b,prod c d]
  congr 1
  calc
    _ = wread (fun x=>wread (fun y=>w ((((x%2^h)|||(y%2^h))+1)%2^h)) d) a := by
      apply wread_congr
      intro x _
      exact B (fun y=>w ((((x%2^h)|||y)+1)%2^h))
    _ = _ := A (fun x=>wread (fun y=>w (((x|||(y%2^h))+1)%2^h)) d)

/-- Finite quotient rule. It has at most 2^(2^(h+1)) pair states
when represented by membership bits. -/
def qStep (h:Nat) (a b:List Nat):List Nat:=project h ((combined a b).map (·+1))

def qSeq (h:Nat):Nat→List Nat
  | 0=>project h [0]
  | 1=>project h [1]
  | k+2=>qStep h (qSeq h (k+1)) (qSeq h k)

theorem qSeq_nd (h k:Nat):(qSeq h k).Nodup:=by
  cases k with
  | zero=>exact project_nd _ _
  | succ k=>cases k with
    | zero=>exact project_nd _ _
    | succ k=>exact project_nd _ _

theorem singleton_quotient (h:Nat):∀k,ResidueEq h (support k) (qSeq h k)
  | 0=>by change ResidueEq h [0] (project h [0]);exact project_residue _ _
  | 1=>by change ResidueEq h [1] (project h [1]);exact project_residue _ _
  | k+2=>by
    rw [support_step,qSeq]
    unfold qStep
    have H:=residue_step h (U_nodup_all _ _ _) (qSeq_nd _ _)
        (singleton_quotient h (k+1)) (singleton_quotient h k)
    intro w
    exact (H w).trans (project_residue _ _ w)


/-- The order-sensitive normalized lists themselves enter a 12-cycle
after index one in the sixteen-residue quotient. -/
theorem qSeq_period_pair : ∀n, qSeq 4 (n+13)=qSeq 4 (n+1) ∧
    qSeq 4 (n+14)=qSeq 4 (n+2)
  | 0=>by decide
  | n+1=>by
    obtain ⟨A,B⟩:=qSeq_period_pair n
    constructor
    · exact B
    · change qStep 4 (qSeq 4 (n+14)) (qSeq 4 (n+13)) =
        qStep 4 (qSeq 4 (n+2)) (qSeq 4 (n+1))
      rw [A,B]

theorem qSeq_period (n:Nat) (hn:1≤n):qSeq 4 (n+12)=qSeq 4 n:=by
  obtain ⟨A,_⟩:=qSeq_period_pair (n-1)
  simpa only [show n-1+13=n+12 by omega,show n-1+1=n by omega] using A

private theorem eval_count (xs:List Nat) (r:Nat):
    eval xs r=decide ((xs.filter (fun z=>binom2 r z)).length%2=1):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [eval,ih]
    cases h:binom2 r a with
    | false=>simp [h]
    | true=>
      simp only [List.filter_cons,h,ite_true,List.length_cons]
      by_cases E:(xs.filter (fun z=>binom2 r z)).length%2=1
      · simp [E,show ((xs.filter (fun z=>binom2 r z)).length+1)%2≠1 by omega]
      · simp [E,show ((xs.filter (fun z=>binom2 r z)).length+1)%2=1 by omega]

/-- At the seam H, the integrated series reads only rank H−1
of the integrand, not a whole prefix parity. -/
theorem seam_rank (m:Nat) (xs:List Nat):
    eval (xs.map (·+1)) (2^m)=
      decide ((xs.filter (fun z=>decide (z=2^m-1))).length%2=1):=by
  rw [eval_count]
  have E:∀z:Nat,binom2 (2^m) (z+1)=decide (z=2^m-1):=by
    intro z
    have H:0<2^m:=Nat.two_pow_pos m
    cases B:binom2 (2^m) (z+1) with
    | false=>
      have NE:z≠2^m-1:=by
        intro e
        have K:binom2 (2^m) (z+1)=true:=(power_two_support m (z+1)).2 (Or.inr (by omega))
        rw [B] at K;contradiction
      simp [NE]
    | true=>
      have K: z+1=0∨z+1=2^m:=(power_two_support m (z+1)).1 B
      simp [show z=2^m-1 by omega]
  rw [List.filter_map]
  simp only [Function.comp_def,E,List.length_map]

private theorem wread_filter (w p:Nat→Bool) (xs:List Nat):
    wread w (xs.filter p)=wread (fun x=>p x && w x) xs:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>cases P:p a <;> simp [P,wread,ih]

private theorem wread_count (w:Nat→Bool) (xs:List Nat):
    wread w xs=decide ((xs.filter w).length%2=1):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [wread,ih]
    cases h:w a with
    | false=>simp [h]
    | true=>
      simp only [List.filter_cons,h,ite_true,List.length_cons]
      by_cases E:(xs.filter w).length%2=1
      · simp [E,show ((xs.filter w).length+1)%2≠1 by omega]
      · simp [E,show ((xs.filter w).length+1)%2=1 by omega]

def below (m:Nat) (xs:List Nat):List Nat:=xs.filter (fun a=>decide (a<2^m))

private theorem below_nd (m:Nat) (xs:List Nat) (nd:xs.Nodup):(below m xs).Nodup:=
  nd.filter _

private theorem or_cut (m x y:Nat):
    decide ((x|||y)<2^m)=(decide (x<2^m)&&decide (y<2^m)):=by
  by_cases X:x<2^m <;> by_cases Y:y<2^m
  · simp [X,Y,Nat.or_lt_two_pow X Y]
  · have K:¬(x|||y)<2^m:=by have L:=Nat.right_le_or (n:=x) (m:=y);omega
    simp [X,Y,K]
  · have K:¬(x|||y)<2^m:=by have L:=Nat.left_le_or (n:=x) (m:=y);omega
    simp [X,Y,K]
  · have K:¬(x|||y)<2^m:=by have L:=Nat.left_le_or (n:=x) (m:=y);omega
    simp [X,Y,K]

private theorem wread_false (xs:List Nat):wread (fun _=>false) xs=false:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [wread,ih]

/-- Clipping before OR multiplication is exact for every weighted
parity below the cutoff, not just for a single Lucas evaluation. -/
theorem clipped_combined (m:Nat) (w:Nat→Bool) (a b:List Nat) (nd:b.Nodup):
    wread w (below m (combined a b))=
      wread w (combined (below m a) (below m b)):=by
  unfold below
  rw [wread_filter,wread_combined _ _ _ nd,
    wread_combined _ _ _ (nd.filter _),wread_filter,wread_filter]
  congr 1
  rw [wread_filter]
  apply wread_congr
  intro x _
  rw [wread_filter]
  by_cases X:x<2^m
  · simp only [X,decide_true,Bool.true_and]
    apply wread_congr
    intro y _
    rw [or_cut]
    simp [X]
  · simp only [X,decide_false,Bool.false_and]
    have H:wread (fun y=>decide ((x|||y)<2^m)&&w (x|||y)) b=
        wread (fun _=>false) b:=by
      apply wread_congr
      intro y _
      rw [or_cut];simp [X]
    rw [H,wread_false]

/-- The project-and-carry state contains only residues < 2^h, but
uses the genuine singleton supports clipped at 2^m. -/
def clippedState (m h j:Nat):List Nat:=project h (below m (support j))

def carry (m j:Nat):Bool:=Rule30Diagonals.R j (2^m)

/-- Exactly one coefficient is lost when increment crosses the cutoff.
The omitted coefficient equals the physical read at the seam. -/
theorem singleton_carry (m j:Nat):
    carry m (j+2)=decide (((combined (support (j+1)) (support j)).filter
      (fun z=>decide (z=2^m-1))).length%2=1):=by
  unfold carry
  rw [←support_read (j+2),support_step]
  exact seam_rank _ _

private theorem seam_identity (m h:Nat) (hm:h≤m) (w:Nat→Bool) (x:Nat):
    (decide (x+1<2^m) && w ((x+1)%2^h)) =
      xor (decide (x<2^m)&&w ((x+1)%2^h))
          (decide (x=2^m-1)&&w 0):=by
  have P:0<2^m:=Nat.two_pow_pos _
  by_cases E:x=2^m-1
  · have K:x+1=2^m:=by omega
    have D:2^h∣2^m:=Nat.pow_dvd_pow _ hm
    have Z:2^m%2^h=0:=Nat.mod_eq_zero_of_dvd D
    rw [K,Z]
    have X:x<2^m:=by omega
    rw [show decide (x<2^m)=true by simp [X],show decide (x=2^m-1)=true by simp [E]]
    simp
  · by_cases X:x<2^m
    · simp [X,E,show x+1<2^m by omega]
    · simp [X,E,show ¬x+1<2^m by omega]

private theorem wread_const_and (w:Nat→Bool) (b:Bool) (xs:List Nat):
    wread (fun x=>w x&&b) xs=(wread w xs&&b):=by
  induction xs with
  | nil=>simp [wread]
  | cons x xs ih=>
    cases b
    · simp [wread,wread_false]
    · simp [wread]

/-- Arbitrary weighted residue reads of the clipped state obey the
finite quotient recurrence with one true carry bit at residue zero. -/
theorem clipped_recurrence (m h j:Nat) (hm:h≤m) (w:Nat→Bool):
    wread (fun x=>w (x%2^h)) (clippedState m h (j+2))=
      xor (wread (fun x=>w (x%2^h))
        (qStep h (clippedState m h (j+1)) (clippedState m h j)))
        (carry m (j+2)&&w 0):=by
  have nd:=U_nodup_all Rule30Realization.seed 0 j
  unfold clippedState
  rw [←project_residue h _ w, support_step]
  unfold below
  rw [wread_filter,wread_map]
  rw [wread_congr _ _ _ (fun x _=>seam_identity m h hm w x),wread_xor,wread_const_and]
  rw [wread_count (fun x=>decide (x=2^m-1)),←singleton_carry]
  have C:=clipped_combined m (fun x=>w ((x+1)%2^h)) (support (j+1)) (support j) nd
  unfold below at C
  rw [←wread_filter,C]
  have E:=residue_step h (below_nd m (support j) nd)
    (project_nd h (below m (support j)))
    (project_residue h (below m (support (j+1))))
    (project_residue h (below m (support j))) w
  unfold below at E
  rw [wread_map] at E
  unfold qStep
  rw [←project_residue h _ w]
  congr 1

/-- Extract the carry bit using three consecutive compressed states.
No rank at or above the cutoff occurs in these inputs. -/
theorem recover_carry (m h j:Nat) (hm:h≤m):
    carry m (j+2)=xor (wread (fun x=>decide (x%2^h=0)) (clippedState m h (j+2)))
      (wread (fun x=>decide (x%2^h=0))
        (qStep h (clippedState m h (j+1)) (clippedState m h j))) := by
  have E:=clipped_recurrence m h j hm (fun x=>decide (x=0))
  simp only [decide_true,Bool.and_true] at E
  rw [E]
  cases carry m (j+2) <;> cases wread (fun x=>decide (x%2^h=0))
    (qStep h (clippedState m h (j+1)) (clippedState m h j)) <;> rfl

theorem dyadic_center_from_profiles (m h:Nat) (hm:1≤m) (hh:h≤m):
    cell (2^m) 0=xor (wread (fun x=>decide (x%2^h=0)) (clippedState m h (2^m)))
      (wread (fun x=>decide (x%2^h=0))
        (qStep h (clippedState m h (2^m-1)) (clippedState m h (2^m-2)))):=by
  have H:2≤2^m:=Nat.pow_le_pow_right (by decide:0<2) hm
  have E:=recover_carry m h (2^m-2) hh
  rw [show 2^m-2+2=2^m by omega,show 2^m-2+1=2^m-1 by omega] at E
  exact (Rule30Diagonals.center_eq_R (2^m)).trans E


end Ruliology.CellularAutomata.Rule30SupportResidues
