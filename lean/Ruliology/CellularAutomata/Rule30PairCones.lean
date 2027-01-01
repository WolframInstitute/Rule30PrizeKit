module

public import Ruliology.CellularAutomata.Rule30PairReadings
public import Ruliology.CellularAutomata.Rule30FiniteDiagonals
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# A strict light-cone bound on prediction from adjacent bits

On each nonempty finite Rule 30 seed, even on late deep interiors in any one
odd-modulus time phase, a predictor at lag k must reach at least k reports
in each direction from the target. If the reading uses both bits, it must
reach strictly farther west, however far east it looks. In particular no
genuine pair reading works on the entire natural cone at any positive lag.

The proof uses a first disagreement at a return, the end of a black interval
copied from Trevor Cappallo's negative-time construction, and a comparison
three ticks apart for parity. Wider windows remain open.

Trevor Cappallo with OpenAI Codex.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PairCones

open Rule30PairReadings Rule30FiniteDiagonals Rule30FiniteConfigs
open Rule30ZeroWallDiagonals
open Rule30Realization (evol)
open Rule30Jen (rule)

set_option autoImplicit false

/-- Only the indicated interval of offsets matters to the predictor. -/
def Uses (g : Row → Bool) (lo hi : Int) :=
  ∀ u v : Row, (∀ j : Int, lo ≤ j → j ≤ hi → u j = v j) → g u = g v

/-- The table depends on each coordinate. -/
def Genuine (C : Code) :=
  (∃ b, C false b ≠ C true b) ∧ (∃ a, C a false ≠ C a true)

variable {x : Row} {L R e i j d lo hi : Int} {a q T D r k t : Nat} {C : Code} {g : Row → Bool}

private theorem fzero (x : Row) : frame x 0 = x := by funext i; simp [frame,evol]

private theorem later {u v : Nat} (x : Row) (i : Int) :
    frame x (u+v) i = evol (evol x u) v (i+u+v) := by
  have aux : evol x (u+v) = evol (evol x u) v := by
    induction v with
    | zero => rfl
    | succ v ih => rw [Nat.add_succ]; funext j; simp only [evol,ih]
  unfold frame
  rw [aux,show i+↑(u+v : Nat) = i+u+v by omega]

private theorem advance {y : Row} {s : Nat} (h : ∀ p, i ≤ p → frame x s p = y p)
    (m : Nat) : ∀ p, i ≤ p → frame x (s+m) p = frame y m p := by
  induction m with
  | zero => rw [Nat.add_zero,fzero]; exact h
  | succ m ih =>
    intro p hp
    rw [Nat.add_succ,step,step]
    unfold A
    rw [ih p hp,ih (p+1) (by omega),ih (p+2) (by omega)]

/-- The extra black cell can be arbitrarily far east of the test, below the tip. -/
private def Mark (x : Row) (R M : Int) (t : Nat) (i : Int) :=
  ∃ b, i+M < b ∧ b < R ∧ frame x t b = true

private def Compare (x : Row) (R M : Int) (C : Code) (k : Nat) (l h : Int) :=
  ∀ t u i j, Mark x R M t i → Mark x R M u j →
    (∀ z : Int, l ≤ z → z ≤ h →
      readAt C (frame x t) (i+z) = readAt C (frame x u) (j+z)) →
    readAt C (frame x (t+k)) i = readAt C (frame x (u+k)) j

private theorem compare_of_works (s : Seed x L R) (loc : Uses g lo hi)
    (w : Works x L R a q T D r C k d g) :
    ∃ M : Int, 0 ≤ M ∧ Compare x R M C k (k-d+lo) (k-d+hi) := by
  let M : Int := (k:Int) + d.natAbs + r + D + 3
  have h0 : 0 ≤ M := by unfold M; omega
  have anc : Anc x R x := ⟨⟨s.tip,s.east⟩,0,fzero x⟩
  have test (t : Nat) (i : Int) (hm : Mark x R M t i) :
      readAt C (frame x (t+k)) i =
        g (fun j => readAt C (frame x t) (i+((k:Int)-d+j))) := by
    obtain ⟨b,hb,br,bc⟩ := hm
    let B := min i (i+((k:Int)-d+lo))
    obtain ⟨v,hv,⟨n,hn⟩,h⟩ := copy_prefix anc (a+2*q*t) q
      (T+(L+D-i+d+r+1).toNat) B
    have copy := advance h t
    have out := advance h (t+k)
    have ph : v+t = a+(2*q+1)*(t+n) := by
      rw [hn,Nat.mul_add (2*q+1),Nat.add_mul (2*q) 1 t,Nat.one_mul]; omega
    let p := i+↑(v+t : Nat)+k-d
    have inside : Interior x L R D r (v+t) p := by
      refine ⟨by unfold p; omega,b+((v+t : Nat) : Int),by unfold M at hb; unfold p; omega,
        by omega,(copy b (by unfold B; omega)).trans bc⟩
    have law := w (v+t) (by omega) ⟨t+n,ph⟩ p inside
    unfold Law at law
    have eq (z : Int) (hz : 0 ≤ z) :
        frame x (t+k) (i+z) = evol (evol x (v+t)) k (p+d+z) := by
      rw [← out (i+z) (by unfold B; omega),← Nat.add_assoc,later]
      congr 1; unfold p; omega
    unfold readAt at law ⊢
    have eq0 := eq 0 (by omega)
    simp only [Int.add_zero] at *
    rw [eq0,eq 1 (by omega),law]
    apply loc
    intro j hj _
    have c (z : Int) (hz : lo ≤ z) :
        evol x (v+t) (p+z) = frame x t (i+((k:Int)-d+z)) := by
      rw [← copy _ (by unfold B; omega)]
      unfold frame; congr 1; unfold p; omega
    rw [c j hj,show p+j+1=p+(j+1) by omega,c (j+1) (by omega)]
    congr 2; omega
  refine ⟨M,h0,fun t u i j mi mj inputs => ?_⟩
  rw [test t i mi,test u j mj]
  exact loc _ _ (fun z hz cz => inputs _ (by omega) (by omega))

private theorem left (s : Seed x L R) :
    ∃ e, x e = true ∧ ∀ i, i < e → x i = false := by
  have fin : Rule30PeriodTwoSideways.FinConfig x := by
    refine ⟨L.natAbs+R.natAbs,fun i hi => ?_⟩
    by_cases h : i < L
    · exact s.west i h
    exact s.east i (by omega)
  exact exists_leftmost fin ⟨R,s.tip⟩

/-- The left diagonals of a row with leftmost black cell at `e` form a `TailLeft` array. -/
theorem tailLeft_Ld (be : x e = true) (he : ∀ i, i < e → x i = false) :
    TailLeft (Ld x e) := by
  have z (t : Nat) : Ld x e 0 t = true := by
    simpa [Ld] using evol_left_edge be he t
  refine ⟨⟨0,fun t _ => z t⟩,⟨1,fun t ht => ?_⟩,fun j => ⟨0,fun t _ => Ld_step j t⟩⟩
  obtain ⟨r,rfl⟩ : ∃ r, t = r+1 := ⟨t-1,by omega⟩
  rw [Ld_one_succ he,z]; rfl

private theorem anchors (be : x e = true) (he : ∀ i, i < e → x i = false)
    (R M F : Int) : ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ i, i ≤ e-2*t+F → Mark x R M t i := by
  obtain ⟨b,hb,B,hB⟩ := tail_black_unbounded (tailLeft_Ld be he) (M+F).toNat
  refine ⟨B+b+e.natAbs+R.natAbs+1,fun t ht i hi =>
    ⟨e-2*t+b,by omega,by omega,?_⟩⟩
  unfold frame
  rw [show e-2*t+b+t=e-t+b by omega]
  exact hB t (by omega)


private theorem head3 (be : x e = true) (he : ∀ i, i < e → x i = false)
    (ht : 2 ≤ t) :
    let p := e-2*t
    (∀ i, i < p → frame x t i = false) ∧ frame x t p = true ∧
      frame x t (p+1) = true ∧ frame x t (p+2) = false := by
  have z (a : Nat) : Ld x e 0 a = true := by
    simpa [Ld] using evol_left_edge be he a
  have one (a : Nat) (ha : 1 ≤ a) : Ld x e 1 a = true := by
    obtain ⟨m,rfl⟩ : ∃ m, a = m+1 := ⟨a-1,by omega⟩
    rw [Ld_one_succ he,z]; rfl
  have two : Ld x e 2 t = false := by
    obtain ⟨m,rfl⟩ : ∃ m, t = m+1 := ⟨t-1,by omega⟩
    rw [Ld_step 0 m,z,one m (by omega)]; rfl
  refine ⟨fun i hi => evol_eq_false_of_lt he t _ (by omega),?_,?_,?_⟩ <;> unfold frame
  · rw [show e-2*t+t=e-t by omega]; exact evol_left_edge be he t
  · rw [show e-2*t+1+t=e-t+1 by omega]; exact one t (by omega)
  · rw [show e-2*t+2+t=e-t+2 by omega]; exact two

private theorem front (nc : ¬ Constant C) :
    ∃ m : Int, -1 ≤ m ∧ m ≤ 1 ∧ ∀ (y : Row) (p : Int),
      (∀ i, i < p → y i = false) → y p = true → y (p+1) = true → y (p+2) = false →
      readAt C y (p+m) ≠ C false false ∧ ∀ i, i < p+m → readAt C y i = C false false := by
  have base (y : Row) (p : Int) (h : ∀ i, i < p → y i = false) (i : Int) (le : i < p-1) :
      readAt C y i = C false false := by unfold readAt; rw [h _ (by omega),h _ (by omega)]
  by_cases a : C false true = C false false
  · by_cases b : C true true = C false false
    · have c : C true false ≠ C false false := by
        intro c; apply nc; exact ⟨C false false,fun i j => by cases i <;> cases j <;> first | rfl | assumption⟩
      refine ⟨1,by omega,by omega,fun y p h u v w => ⟨?_,fun i hi => ?_⟩⟩
      · unfold readAt; rw [v,show p+1+1=p+2 by omega,w]; exact c
      by_cases h0 : i < p-1
      · exact base y p h i h0
      rcases (show i=p-1 ∨ i=p by omega) with rfl | rfl
      · unfold readAt; rw [h _ (by omega),show p-1+1=p by omega,u,a]
      · unfold readAt; rw [u,v,b]
    refine ⟨0,by omega,by omega,fun y p h u v _ => ⟨?_,fun i hi => ?_⟩⟩
    · simpa [readAt,u,v] using b
    by_cases h0 : i < p-1
    · exact base y p h i h0
    rw [show i=p-1 by omega]; unfold readAt; rw [h _ (by omega),show p-1+1=p by omega,u,a]
  refine ⟨-1,by omega,by omega,fun y p h u _ _ => ⟨?_,fun i hi => base y p h i (by omega)⟩⟩
  unfold readAt; rw [h _ (by omega),show p+ -1+1=p by omega,u]; exact a

variable {M l h : Int}

private theorem east (s : Seed x L R) (nc : ¬ Constant C)
    (cmp : Compare x R M C k l h) : 2*(k:Int) ≤ h := by
  obtain ⟨e,be,he⟩ := left s
  obtain ⟨T,mark⟩ := anchors be he R M 1
  let t := T+2
  obtain ⟨m,_,hm,first⟩ := front nc
  obtain ⟨a,b,c,f⟩ := head3 be he (show 2 ≤ t by unfold t; omega)
  obtain ⟨a',b',c',f'⟩ := head3 be he (show 2 ≤ t+k by unfold t; omega)
  have before := (first _ _ a b c f).2
  obtain ⟨diff,after⟩ := first _ _ a' b' c' f'
  by_cases enough : 2*(k:Int) ≤ h
  · exact enough
  let p := e-2*↑(t+k : Nat)+m
  have ok := mark t (by unfold t; omega)
  apply False.elim
  apply diff
  exact (cmp t t p (p-1) (ok _ (by unfold p; omega)) (ok _ (by unfold p; omega))
    (fun z _ hz => (before _ (by unfold p; omega)).trans (before _ (by unfold p; omega)).symm)).trans
      (after _ (by unfold p; omega))

/-! ## A rightmost difference reaches the last input of the cone. -/

private theorem least (P : Nat → Prop) : ∀ m, P m → ∃ a, P a ∧ ∀ b, b < a → ¬ P b := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases h : ∃ b, b < m ∧ P b
    · obtain ⟨b,l,p⟩ := h; exact ih b l p
    exact ⟨m,hm,fun b l p => h ⟨b,l,p⟩⟩

private theorem split (s : Seed x L R) (B : Int) :
    ∃ n : Nat, ∃ j : Int, j < B ∧ frame x n j ≠ x j ∧ ∀ p, j < p → frame x n p = x p := by
  obtain ⟨e,be,he⟩ := left s
  obtain ⟨n,hn,_,copy⟩ := copy_prefix (x:=x) (R:=R) ⟨⟨s.tip,s.east⟩,0,fzero x⟩
    0 0 (e.natAbs+B.natAbs+2) B
  have edge : frame x n (e-2*n) = true := by
    unfold frame; rw [show e-2*n+n=e-n by omega]; exact evol_left_edge be he n
  let P (m : Nat) := frame x n (B-m) ≠ x (B-m)
  have someP : ∃ m, P m := by
    refine ⟨(B-e+2*n).toNat,?_⟩
    unfold P
    rw [show B-↑(B-e+2*n).toNat=e-2*n by omega,edge,he _ (by omega)]
    decide
  obtain ⟨m,hm⟩ := someP
  obtain ⟨a,pa,earlier⟩ := least P m hm
  refine ⟨n,B-a,?_,pa,fun p hp => ?_⟩
  · by_cases h : B-a < B
    · exact h
    exact False.elim (pa (copy _ (by omega)))
  by_cases h : B ≤ p
  · exact copy _ h
  have eq := earlier (B-p).toNat (by omega)
  unfold P at eq
  rw [show B-↑(B-p).toNat=p by omega] at eq
  exact Classical.byContradiction eq

private theorem persistent {n : Nat} (ne : frame x n j ≠ x j)
    (agree : ∀ p, j < p → frame x n p = x p) (t : Nat) :
    frame x (n+t) j ≠ frame x t j ∧ ∀ p, j < p → frame x (n+t) p = frame x t p := by
  induction t with
  | zero => rw [Nat.add_zero,fzero]; exact ⟨ne,agree⟩
  | succ t ih =>
    rw [Nat.add_succ,step,step]
    refine ⟨?_,fun p hp => ?_⟩
    · unfold A rule
      rw [ih.2 (j+1) (by omega),ih.2 (j+2) (by omega)]
      exact fun eq => ih.1 (by simpa using congrArg (fun b => xor b
        (frame x t (j+1) || frame x t (j+2))) eq)
    · unfold A
      rw [ih.2 p hp,ih.2 (p+1) (by omega),ih.2 (p+2) (by omega)]


private theorem flip_test {u v a : Bool} (ne : u ≠ v) (s : C false a ≠ C true a) :
    C u a ≠ C v a := by
  cases u <;> cases v <;> first | exact s | exact Ne.symm s | contradiction

/-- At first contact with the left edge the common right neighbor turns black. -/
private theorem rising (s : Seed x L R) (pos : 0 < k) (cmp : Compare x R M C k l h)
    (nonneg : 0 ≤ M) (on : C false true ≠ C true true) :
    l ≤ 0 ∧ (l = 0 → C false false ≠ C true false) := by
  obtain ⟨e,be,he⟩ := left s
  obtain ⟨T,mark⟩ := anchors be he R M 1
  obtain ⟨n,j,hj,ne,eq⟩ := split s (e-2*((T:Int)+k+4))
  let t := (e-j-1).toNat / 2 - k + ((e-j-1).toNat % 2)
  have time : T ≤ t ∧ 2 ≤ t+k ∧ j+1 < e-2*t ∧
      (j+1=e-2*↑(t+k : Nat) ∨ j+1=e-2*↑(t+k : Nat)+1) := by unfold t; omega
  have witness := mark t time.1 j (by omega)
  obtain ⟨b,hb,br,bc⟩ := witness
  have mn : Mark x R M (n+t) j := ⟨b,hb,br,by
    have jb : j < b := by omega
    rw [(persistent ne eq t).2 _ jb,bc]⟩
  have white : frame x t (j+1) = false := evol_eq_false_of_lt he t _ (by omega)
  obtain ⟨_,one,two,_⟩ := head3 be he time.2.1
  have black : frame x (t+k) (j+1) = true := by
    rcases time.2.2.2 with a|a <;> rw [a] <;> assumption
  have bad (hl : 0 ≤ l) (mask : l = 0 → C false false = C true false) : False := by
    apply flip_test (persistent ne eq (t+k)).1 on
    have result := cmp (n+t) t j j mn ⟨b,hb,br,bc⟩ (by
      intro z hz _
      unfold readAt
      have same := (persistent ne eq t).2
      rw [same (j+z+1) (by omega)]
      by_cases p : 0 < z
      · rw [same (j+z) (by omega)]
      rw [show z=0 by omega,Int.add_zero,white]
      have mm := mask (by omega)
      cases frame x (n+t) j <;> cases frame x t j <;> simp [mm])
    unfold readAt at result
    rw [Nat.add_assoc,(persistent ne eq (t+k)).2 (j+1) (by omega),black] at result
    exact result
  exact ⟨by by_cases hl : l ≤ 0
            · exact hl
            exact False.elim (bad (by omega) (by intro hl'; omega)),
    fun hl m => bad (by omega) (fun _ => m)⟩


/-! ## The western end of a long black interval -/

private def Wall (x : Row) (t : Nat) (j B : Int) :=
  frame x t j = false ∧ ∀ p, j < p → p ≤ B → frame x t p = true

private theorem wall (s : Seed x L R) (M H : Int) :
    ∃ t j B, Wall x t j B ∧ j+H ≤ B ∧ Mark x R M t (j+1) ∧ Mark x R M (t+3) j := by
  obtain ⟨Y,⟨u,hu⟩,_,hy⟩ := get_layers s
  have anc := (hy 0).1
  have tip : frame (Y 0) 1 R = true := by
    rw [step,fzero]
    simp [A,rule,anc.1.1,anc.1.2 (R+1) (by omega),anc.1.2 (R+2) (by omega)]
  have seed : Seed (frame (Y 0) 1) (u-1) R := by
    refine ⟨tip,fun i hi => ?_,fun i hi => ?_⟩ <;> rw [step,fzero] <;> unfold A rule
    · rw [anc.1.2 i hi,anc.1.2 _ (by omega),anc.1.2 _ (by omega)]; rfl
    · rw [hu _ (by omega),hu _ (by omega),hu _ (by omega)]; rfl
  obtain ⟨a,ba,ha⟩ := left seed
  have ar : a ≤ R := by
    by_cases h : a ≤ R
    · exact h
    have := ha R (by omega); simp [tip] at this
  have b3 : frame (Y 0) 3 (a-4) = true := by
    rw [show 3=1+2 by rfl,advance (i:=a-4) (s:=1) (y:=frame (Y 0) 1)
      (fun _ _ => rfl) 2 _ (by omega)]
    unfold frame
    rw [show a-4+↑(2:Nat)=a-↑(2:Nat) by omega]
    exact evol_left_edge ba ha 2
  let B := min (min u (R-1)) (a-4)
  let stop := B-H.natAbs-M.natAbs-4
  obtain ⟨t,_,_,copy⟩ := copy_prefix anc 0 0 0 stop
  obtain ⟨e,be,he⟩ := left s
  let P (m : Nat) := frame x t (stop-m) = false
  have hit : P (stop-e+2*t+1).toNat := evol_eq_false_of_lt he t _ (by omega)
  obtain ⟨m,hm,first⟩ := least P _ hit
  have bound : B ≤ u ∧ B < R ∧ B ≤ a-4 ∧ stop ≤ B := by unfold stop B; omega
  refine ⟨t,stop-m,B,⟨hm,fun p hp ph => ?_⟩,by unfold stop; omega,
    ⟨B,by unfold stop; omega,by omega,(copy B (by omega)).trans (hu B (by omega))⟩,
    ⟨a-4,by unfold stop; omega,by omega,(advance copy 3 _ (by omega)).trans b3⟩⟩
  by_cases h : stop ≤ p
  · exact (copy p h).trans (hu p (by omega))
  have hh := first (stop-p).toNat (by omega)
  unfold P at hh
  rw [show stop-↑(stop-p).toNat=p by omega] at hh
  cases f : frame x t p with
  | true => rfl
  | false => exact False.elim (hh f)

/-- The first white turns black and holds. Its western neighbor flips every tick. -/
private theorem switch {B : Int} (w : Wall x t j B) (n : Nat) (pos : 0 < n)
    (room : j+2*n ≤ B) :
    frame x (t+n) j = true ∧
    (∀ i, j < i → i+2*n ≤ B → frame x (t+n) i = false) ∧
    frame x (t+n) (j-1) = (!(frame x (t+n-1) (j-1))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.add_succ, Nat.succ_sub_one, step]
    by_cases h : n = 0
    · subst n
      simp only [Nat.add_zero]
      refine ⟨?_,fun i hi hb => ?_,?_⟩ <;> unfold A rule
      · rw [w.1,w.2 (j+1) (by omega) (by omega)]; rfl
      · rw [w.2 i hi (by omega),w.2 (i+1) (by omega) (by omega)]; rfl
      · rw [show j-1+2=j+1 by omega,w.2 (j+1) (by omega) (by omega)]
        simp
    obtain ⟨on,off,_⟩ := ih (by omega) (by omega)
    refine ⟨?_,fun i hi hb => ?_,?_⟩ <;> unfold A rule
    · rw [on,off (j+1) (by omega) (by omega),off (j+2) (by omega) (by omega)]; rfl
    · rw [off i hi (by omega),off (i+1) (by omega) (by omega),
        off (i+2) (by omega) (by omega)]; rfl
    · rw [show j-1+1=j by omega,on]; simp


private theorem three {B : Int} (w : Wall x t j B) (n : Nat)
    (room : j+2*(n+3 : Nat) ≤ B) :
    frame x (t+3+n) (j-1) = (!(frame x (t+n) (j-1))) := by
  have f (m : Nat) (hm : m ≤ n+2) :
      frame x (t+(m+1)) (j-1) = (!(frame x (t+m) (j-1))) := by
    rw [(switch w (m+1) (by omega) (by omega)).2.2,show t+(m+1)-1=t+m by omega]
  rw [show t+3+n=t+(n+2+1) by omega,f (n+2) (by omega),f (n+1) (by omega),
    f n (by omega),Bool.not_not]

private theorem earlierMark {u : Int} (m : Mark x R M t i) (le : u ≤ i) : Mark x R M t u := by
  obtain ⟨b,hb,br,bc⟩ := m
  exact ⟨b,by omega,br,bc⟩

private theorem falling (s : Seed x L R) (pos : 0 < k) (cmp : Compare x R M C k l h)
    (on : C false false ≠ C true false) :
    l ≤ 0 ∧ (l = 0 → C false true ≠ C true true) := by
  obtain ⟨t,j,B,w,room,m,_⟩ := wall s M (h.natAbs+2*k+6)
  obtain ⟨a,b,_⟩ := switch w k pos (by omega)
  have bad (hl : 0 ≤ l) (mask : l = 0 → C false true = C true true) : False := by
    have out := cmp t t j (j+1) (earlierMark m (by omega)) m (by
      intro z hz zh
      unfold readAt
      rw [w.2 (j+z+1) (by omega) (by omega),w.2 (j+1+z) (by omega) (by omega),
        w.2 (j+1+z+1) (by omega) (by omega)]
      by_cases h : 0 < z
      · rw [w.2 (j+z) (by omega) (by omega)]
      rw [show z=0 by omega,Int.add_zero,w.1,mask (by omega)])
    unfold readAt at out
    rw [a,b (j+1) (by omega) (by omega),b (j+1+1) (by omega) (by omega)] at out
    exact on out.symm
  exact ⟨by by_cases hl : l ≤ 0
            · exact hl
            exact False.elim (bad (by omega) (by intro hl'; omega)),
    fun hl m => bad (by omega) (fun _ => m)⟩

private theorem last_bit (s : Seed x L R) (pos : 0 < k) (cmp : Compare x R M C k l h)
    (ign : ∀ b, C false b = C true b) (nc : ¬ Constant C) : l ≤ 0 := by
  by_cases good : l ≤ 0
  · exact good
  have val (a b : Bool) : C a b = C false b := by cases a; rfl; exact (ign b).symm
  obtain ⟨t,j,B,w,room,m,_⟩ := wall s M (h.natAbs+2*k+6)
  obtain ⟨a,b,_⟩ := switch w k pos (by omega)
  have out := cmp t t (j-1) j (earlierMark m (by omega)) (earlierMark m (by omega)) (by
    intro z hz zh
    unfold readAt
    rw [val (frame x t (j-1+z)),val (frame x t (j+z)),
      w.2 (j-1+z+1) (by omega) (by omega),w.2 (j+z+1) (by omega) (by omega)])
  unfold readAt at out
  rw [show j-1+1=j by omega,a,b (j+1) (by omega) (by omega),val _ true,val true false] at out
  exact False.elim (nc ⟨C false false,fun a b => by rw [val]; cases b; rfl; exact out⟩)

/-- XOR and its complement see the same reports from j-1 eastward three ticks
apart. After any positive lag the two bits at j agree, but those at j-1 differ. -/
private theorem parity (s : Seed x L R) (pos : 0 < k) (cmp : Compare x R M C k l h)
    (inv : ∀ a b, C a b = C (!a) (!b)) (diff : C false true ≠ C true true) : l < 0 := by
  by_cases good : l < 0
  · exact good
  obtain ⟨t,j,B,w,room,m,m3⟩ := wall s M (h.natAbs+2*k+10)
  obtain ⟨on,off,_⟩ := switch w 3 (by omega) (by omega)
  have comp (i : Int) (hi : j-1 ≤ i) (hb : i+6 ≤ B) :
      frame x (t+3) i = (!(frame x t i)) := by
    by_cases u : i = j-1
    · rw [u]; exact three w 0 (by omega)
    by_cases v : i = j
    · rw [v,on,w.1]; rfl
    rw [w.2 i (by omega) (by omega),off i (by omega) (by omega)]; rfl
  have out := cmp t (t+3) (j-1) (j-1) (earlierMark m (by omega)) (earlierMark m3 (by omega)) (by
    intro z hz zh
    unfold readAt
    rw [comp (j-1+z) (by omega) (by omega),comp (j-1+z+1) (by omega) (by omega)]
    exact inv _ _)
  unfold readAt at out
  rw [show j-1+1=j by omega,(switch w k pos (by omega)).1,three w k (by omega),
    Nat.add_assoc t 3 k,(switch w (3+k) (by omega) (by omega)).1] at out
  exact False.elim (flip_test (by cases frame x (t+k) (j-1) <;> decide) diff out)

private theorem west (s : Seed x L R) (pos : 0 < k) (cmp : Compare x R M C k l h)
    (nonneg : 0 ≤ M) (nc : ¬ Constant C) : l ≤ 0 ∧ (Genuine C → l < 0) := by
  by_cases b : C false true = C true true
  · by_cases a : C false false = C true false
    · have ign (i : Bool) : C false i = C true i := by cases i; exact a; exact b
      refine ⟨last_bit s pos cmp ign nc,fun ⟨⟨i,ne⟩,_⟩ => False.elim (ne (ign i))⟩
    obtain ⟨le,lt⟩ := falling s pos cmp a
    exact ⟨le,fun _ => by have : l ≠ 0 := fun eq => lt eq b; omega⟩
  obtain ⟨le,lt⟩ := rising s pos cmp nonneg b
  refine ⟨le,fun gen => ?_⟩
  by_cases eq : l = 0
  · have classify : ∀ a b c d : Bool, a ≠ c → b ≠ d → (a ≠ b ∨ c ≠ d) →
        a = d ∧ b = c := by decide
    obtain ⟨⟨_,_⟩,⟨i,ne⟩⟩ := gen
    obtain ⟨u,v⟩ := classify _ _ _ _ (lt eq) b (by cases i; exact .inl ne; exact .inr ne)
    apply parity s pos cmp _ b
    intro p q
    cases p <;> cases q <;> first | exact u | exact v | exact u.symm | exact v.symm
  omega

/-- Relative to the target, the window must span the natural cone.
A genuine pair reading needs at least one further report to the west. -/
theorem window_bound (s : Seed x L R) (pos : 0 < k) (nc : ¬ Constant C)
    (loc : Uses g lo hi) (w : Works x L R a q T D r C k d g) :
    lo ≤ d-k ∧ d+k ≤ hi ∧ (Genuine C → lo < d-k) := by
  obtain ⟨_,nonneg,cmp⟩ := compare_of_works s loc w
  obtain ⟨le,lt⟩ := west s pos cmp nonneg nc
  have right := east s nc cmp
  exact ⟨by omega,by omega,fun gen => by have := lt gen; omega⟩

/-- Sharp for coordinate readings, for which the original evolution suffices. -/
theorem radius_bound (s : Seed x L R) (pos : 0 < k) (nc : ¬ Constant C)
    (loc : Local g r) (w : Works x L R a q T D r C k d g) :
    k+d.natAbs ≤ r ∧ (Genuine C → k < r) := by
  obtain ⟨a,b,c⟩ := window_bound s pos nc (lo := -(r:Int)) (hi := r) loc w
  exact ⟨by omega,fun gen => by have := c gen; omega⟩

/-! ## Exact classification at or below the natural radius -/

private theorem insensitive (nc : ¬ Constant C) (ng : ¬ Genuine C) : ∃ f, Pick C f := by
  have unary (u : Bool → Bool) (h : u false ≠ u true) : ∀ i, u i = xor i (u false) := by
    intro i
    cases i
    · simp
    cases a : u false <;> cases b : u true <;> simp_all
  refine ⟨C false false,?_⟩
  by_cases h : ∃ b, C false b ≠ C true b
  · have ign (a b : Bool) : C a b = C a false := by
      cases b; rfl; exact Eq.symm (Classical.byContradiction fun ne => ng ⟨h,a,ne⟩)
    have ne : C false false ≠ C true false := by
      obtain ⟨b,ne⟩ := h
      rw [ign false b,ign true b] at ne; exact ne
    exact .inl fun a b => (ign a b).trans (unary (fun i => C i false) ne a)
  have ign (a b : Bool) : C a b = C false b := by
    cases a; rfl; exact Eq.symm (Classical.byContradiction fun ne => h ⟨b,ne⟩)
  have ne : C false false ≠ C false true := by
    intro eq; apply nc; exact ⟨C false false,fun a b => by rw [ign]; cases b; rfl; exact eq.symm⟩
  exact .inr fun a b => (ign a b).trans (unary (C false) ne b)

/-- The ordinary light cone, also allowing a translation between the two rows. -/
private theorem cone {y : Row} (k : Nat) (i j : Int)
    (h : ∀ z : Int, -(k:Int) ≤ z → z ≤ k → x (i+z) = y (j+z)) :
    evol x k i = evol y k j := by
  induction k generalizing i j with
  | zero => simpa [evol] using h 0 (by omega) (by omega)
  | succ k ih =>
    rw [evol,evol]
    congr 1
    · apply ih; intro z lo hi
      rw [show i-1+z=i+(z-1) by omega,show j-1+z=j+(z-1) by omega]
      exact h _ (by omega) (by omega)
    · exact ih _ _ (fun z lo hi => h z (by omega) (by omega))
    · apply ih; intro z lo hi
      rw [show i+1+z=i+(z+1) by omega,show j+1+z=j+(z+1) by omega]
      exact h _ (by omega) (by omega)

/-- Even at the full radius k, a genuine reading has no update at lag k.
The coordinate readings and their complements attain radius k exactly. -/
theorem natural_iff (s : Seed x L R) (pos : 0 < k) (nc : ¬ Constant C)
    (small : r ≤ k) (a q T D : Nat) (d : Int) :
    (∃ g, Local g r ∧ Works x L R a q T D r C k d g) ↔
      r = k ∧ d = 0 ∧ ∃ f, Pick C f := by
  constructor
  · rintro ⟨g,loc,w⟩
    obtain ⟨le,lt⟩ := radius_bound s pos nc loc w
    exact ⟨by omega,by omega,insensitive nc (fun gen => by have := lt gen; omega)⟩
  rintro ⟨rfl,rfl,f,pick⟩
  have proj : ∃ m : Int, ∀ y i, readAt C y i = xor (y (i+m)) f := by
    rcases pick with first | second
    · exact ⟨0,fun y i => by simp only [readAt,first,Int.add_zero]⟩
    exact ⟨1,fun y i => second _ _⟩
  obtain ⟨m,p⟩ := proj
  refine ⟨fun u => xor (evol (fun z => xor (u z) f) r 0) f,fun u v eq => ?_,
    fun t _ _ i _ => ?_⟩
  · exact congrArg (fun b => xor b f) (cone r 0 0 (fun z hz zh => by simp [eq z hz zh]))
  unfold Law
  rw [p]
  apply congrArg (fun b => xor b f)
  apply cone
  intro z _ _
  simp only [p,Int.zero_add,Int.add_zero,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  rw [show i+m+z=i+z+m by omega]

end Ruliology.CellularAutomata.Rule30PairCones
