module

public import Ruliology.CellularAutomata.Rule30OverlappingFactors
public import Ruliology.CellularAutomata.Rule30Centralizer

/-!
# Elementary factors of Rule 30

On every binary input row, allow arbitrary window width, positive stride, positive
time step and frame displacement. An autonomous nonconstant observation can never
be right-closing on its image. For elementary binary targets the entire list is
Rule 30 and its color conjugate, with shifted iterates as observations up to color.
The statement concerns all source rows. Encodings of a restricted family of rows
as in Rule30BlockRigidity have a different direction.

Trevor Cappallo and OpenAI Codex. Dot proposed an obstruction for affine factors.
The proof combines Rule30OverlappingFactors and Rule30Centralizer. The inverse
argument uses the isolated-black observation of the kit's Preimages development.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ElementaryFactors
open Rule30Centralizer Rule30OverlappingFactors Rule30CurtisHedlundShift
open Rule30Realization (evol)
open Rule30Jen (rule)

variable {β : Type} {s w t : Nat} {d : Int} {P : List Bool → β}

/-- The actual grid of observations. -/
def observe (s w : Nat) (P : List Bool → β) (x : Row) (i : Int) :=
  P (strip x (i*s) w)

/-- Two rows agree on some western half-line. -/
def West {α : Type} (x y : Int → α) := ∃ a, ∀ i ≤ a, x i = y i

private theorem evo (x : Row) (n : Nat) : evol x n = evolOp n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stepCfg (evol x n) = _
    rw [ih,evolOp_add]
    rfl

private theorem strip_agree (x y : Row) (a : Int) (n : Nat)
    (h : ∀ j : Nat, j < n → x (a+j) = y (a+j)) : strip x a n = strip y a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [strip,strip,show x a=y a by simpa using h 0 (by omega),ih]
    intro j hj
    rw [show a+1+j=a+↑(j+1:Nat) by omega]; exact h _ (by omega)

private theorem reports_west {x y : Row} (hs : 0 < s) (h : West x y) :
    West (observe s w P x) (observe s w P y) := by
  obtain ⟨a,u⟩ := h
  refine ⟨min 0 (a-w), fun i hi => congrArg P (strip_agree _ _ _ _ ?_)⟩
  intro j hj
  have e := Int.mul_le_mul_of_nonpos_left (show i ≤ 0 by omega) (show (1:Int) ≤ s by omega)
  rw [Int.mul_one] at e
  apply u; omega

private theorem west_jump {x y : Row} (h : West x y) : West (jump t d x) (jump t d y) := by
  obtain ⟨a,u⟩ := h
  refine ⟨a-d-t,fun i hi => ?_⟩
  rw [jump,jump,evo,evo]
  exact evolOp_local _ _ _ _ (fun j _ hj => u _ (by omega))

/-! ### Extending finite inverse scans -/

private def solve (y : Row) (b : Int) (c : Bool) : Nat → Bool
  | 0 => c
  | 1 => c
  | n+2 => y (b-n) ^^ (solve y b c (n+1) || solve y b c n)

private def pre (y : Row) (b : Int) (c : Bool) (i : Int) := solve y b c (b+1-i).toNat

private theorem pre_ok (y : Row) (b : Int) (c : Bool) (i : Int) (hi : i ≤ b) :
    stepCfg (pre y b c) i = y i := by
  let n := (b-i).toNat
  unfold stepCfg rule pre
  rw [show (b+1-(i-1)).toNat=n+2 by omega,show (b+1-i).toNat=n+1 by omega,
    show (b+1-(i+1)).toNat=n by omega,solve,show b-n=i by omega]
  simp

private theorem pre_const (y : Row) (b : Int) (c : Bool) (i : Int) (hi : b ≤ i) :
    pre y b c i = c := by
  unfold pre
  rcases (show (b+1-i).toNat=0 ∨ (b+1-i).toNat=1 by omega) with h|h <;> rw [h] <;> rfl

private def White (y : Row) := ∃ b, ∀ i ≥ b, y i = false

private theorem fork {y : Row} (h : White y) :
    ∃ x z, stepCfg x = y ∧ stepCfg z = y ∧ White x ∧ x ≠ z := by
  obtain ⟨b,a⟩ := h
  have eq (c : Bool) : stepCfg (pre y b c) = y := by
    funext i
    by_cases hi : i ≤ b
    · exact pre_ok y b c i hi
    rw [stepCfg,pre_const _ _ _ _ (by omega),pre_const _ _ _ _ (by omega),
      pre_const _ _ _ _ (by omega),a i (by omega)]
    cases c <;> rfl
  refine ⟨_,_,eq false,eq true,⟨b,pre_const _ _ _⟩,?_⟩
  intro e
  have q := congrFun e b
  rw [pre_const _ _ _ _ (by omega),pre_const _ _ _ _ (by omega)] at q
  contradiction

/- The finite-prefix compactness argument of Rule30ResetCompactness, specialized to bits. -/
private def Often (P : Nat → Prop) := ∀ bound, ∃ i, bound ≤ i ∧ P i

private theorem split_often {P : Nat → Prop} (h : Often P) (f : Nat → Bool) :
    ∃ b, Often (fun i => P i ∧ f i = b) := by
  classical
  by_cases ht : Often (fun i => P i ∧ f i = true)
  · exact ⟨true, ht⟩
  · simp only [Often, Classical.not_forall, not_exists, not_and] at ht
    obtain ⟨u, hu⟩ := ht
    refine ⟨false, fun bound => ?_⟩
    obtain ⟨i, hi, pi⟩ := h (max bound u)
    exact ⟨i, by omega, pi, Bool.eq_false_iff.mpr (hu i (by omega) pi)⟩

private structure Pool where
  pred : Nat → Prop
  often : Often pred

private noncomputable def pools (bits : Nat → Nat → Bool) : Nat → Pool
  | 0 => ⟨fun _ => True, fun n => ⟨n, Nat.le_refl _, trivial⟩⟩
  | n+1 =>
    let p := pools bits n
    let pick := split_often p.often (fun i => bits i n)
    ⟨_, pick.choose_spec⟩

private theorem limit_prefix (bits : Nat → Nat → Bool) :
    ∃ x : Nat → Bool, ∀ n, Often (fun i => ∀ j, j < n → bits i j = x j) := by
  let x := fun n => (split_often (pools bits n).often (fun i => bits i n)).choose
  have matchBits (n i) (h : (pools bits n).pred i) : ∀ j, j < n → bits i j = x j := by
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      change (pools bits n).pred i ∧ bits i n = x n at h
      intro j hj
      by_cases eq : j = n
      · exact eq ▸ h.2
      · exact ih h.1 j (by omega)
  exact ⟨x, fun n bound => by
    obtain ⟨i,hi,h⟩ := (pools bits n).often bound
    exact ⟨i,hi,matchBits n i h⟩⟩



private def pack (j : Int) := if j < 0 then 2*j.natAbs+1 else 2*j.natAbs
private def unpack (n : Nat) : Int := if n%2=0 then ↑(n/2) else -↑(n/2)
private theorem onto (y : Row) : ∃ x, stepCfg x = y := by
  let bits := fun (b i : Nat) => pre y b false (unpack i)
  obtain ⟨x,h⟩ := limit_prefix bits
  refine ⟨fun i => x (pack i),?_⟩
  funext i
  obtain ⟨b,hb,hx⟩ := h (pack (i-1)+pack i+pack (i+1)+1) i.natAbs
  have eq (j : Int) (hj : pack j < pack (i-1)+pack i+pack (i+1)+1) :
      x (pack j) = pre y b false j := by
    rw [← hx _ hj]
    unfold bits
    rw [show unpack (pack j)=j by unfold pack; split <;> unfold unpack <;> split <;> omega]
  simp only [stepCfg]
  rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]
  exact pre_ok _ _ _ _ (by omega)

private theorem many (n : Nat) (y : Row) (h : White y) :
    ∃ X : Nat → Row, (∀ i, i ≤ n → evolOp n (X i) = y) ∧
      (∀ i j, i < j → j ≤ n → X i ≠ X j) := by
  induction n generalizing y with
  | zero => exact ⟨fun _ => y,fun _ _ => rfl,fun i j hi hj => by omega⟩
  | succ n ih =>
    obtain ⟨x,z,hx,hz,hw,hn⟩ := fork h
    obtain ⟨X,a,b⟩ := ih x hw
    have full (m : Nat) (u : Row) : ∃ v, evolOp m v = u := by
      induction m with
      | zero => exact ⟨u,rfl⟩
      | succ m im =>
        obtain ⟨v,hv⟩ := im
        obtain ⟨w',hw'⟩ := onto v
        exact ⟨w',by rw [evolOp,hw',hv]⟩
    obtain ⟨v,hv⟩ := full n z
    refine ⟨fun i => if i ≤ n then X i else v,?_,?_⟩
    · intro i _
      simp only [evolOp_add]
      split
      · next e => rw [a _ e]; exact hx
      · rw [hv]; exact hz
    · intro i j hi hj
      simp only [ite_eq_left (show i ≤ n by omega)]
      split
      · next u => exact b _ _ hi u
      · intro q; apply hn; rw [← a i (by omega),q,hv]

private def Alternates (y : Row) := ∃ b, ∀ i ≤ b, y (i+1) = !y i

private theorem pinned (a b c d' e f g : Bool)
    (u : rule b c d' = !rule a b c) (v : rule c d' e = !rule b c d')
    (w' : rule d' e f = !rule c d' e) (z : rule e f g = !rule d' e f) :
    a = rule a b c → False := by
  revert a b c d' e f g
  decide +kernel

private theorem back {x : Row} (h : Alternates (stepCfg x)) :
    West x (stepCfg x) ∧ Alternates x := by
  obtain ⟨b,u⟩ := h
  have a (i : Int) (hi : i ≤ b-4) : x i = stepCfg x i := by
    have ne : x i ≠ stepCfg x (i+1) := by
      have a1 := u (i+1) (by omega)
      have a2 := u (i+2) (by omega)
      have a3 := u (i+3) (by omega)
      have a4 := u (i+4) (by omega)
      simp only [stepCfg, Int.add_sub_cancel, show i+2-1=i+1 by omega,show i+3-1=i+2 by omega,
        show i+4-1=i+3 by omega,show i+5-1=i+4 by omega, Int.add_assoc, Int.reduceAdd] at a1 a2 a3 a4
      simpa only [stepCfg,Int.add_sub_cancel,show i+1+1=i+2 by omega] using pinned _ _ _ _ _ _ _ a1 a2 a3 a4
    rw [u _ (by omega)] at ne
    simpa using ne
  exact ⟨⟨b-4,a⟩,b-5,fun i hi => by rw [a _ (by omega),a _ (by omega),u _ (by omega)]⟩

private theorem past (x : Row) (n : Nat) (h : Alternates (evolOp n x)) :
    West x (evolOp n x) ∧ Alternates x := by
  induction n generalizing x with
  | zero => exact ⟨⟨0,fun _ _ => rfl⟩,h⟩
  | succ n ih =>
    obtain ⟨⟨a,u⟩,ha⟩ := ih (stepCfg x) h
    obtain ⟨⟨b,v⟩,hb⟩ := back ha
    exact ⟨⟨min a b,fun i hi => (v i (by omega)).trans (u i (by omega))⟩,hb⟩

/-- An exact rule on the image must identify distinct left-asymptotic observed rows. -/
theorem not_right_closing (hs : 0 < s) (ht : 0 < t) (nc : Nonconstant w P)
    (exactObs : Exact s w t d P) :
    ∃ x y : Row, West (observe s w P x) (observe s w P y) ∧
      ¬ Same s w P x y ∧ Same s w P (jump t d x) (jump t d y) := by
  apply Classical.byContradiction
  intro no
  have pull (x y : Row) (a : West x y) (u : Same s w P (jump t d x) (jump t d y)) :
      Same s w P x y := by
    exact Classical.byContradiction fun ne => no ⟨x,y,reports_west hs a,ne,u⟩
  have recover (n : Nat) (x y : Row) (a : West x y)
      (b : evolOp (n*t) x = evolOp (n*t) y) : Same s w P x y := by
    induction n generalizing x y with
    | zero =>
      rw [Nat.zero_mul] at b
      change x=y at b
      subst y; intro _; rfl
    | succ n ih =>
      apply pull x y a
      apply ih _ _ (west_jump a)
      have eq (z : Row) : jump t d z = shiftCfg d (evolOp t z) := by
        funext i; rw [jump,evo]; rfl
      rw [eq,eq,evolOp_shiftCfg,evolOp_shiftCfg,← evolOp_add,← evolOp_add]
      rw [Nat.succ_mul,Nat.add_comm] at b
      rw [b]
  let K := 2^(w-s)
  let y : Row := fun i => if i < 0 then decide (i%2=0) else false
  have wy : White y := ⟨0,fun i hi => ite_eq_right (by omega)⟩
  have ay : Alternates y := by
    refine ⟨-2,fun i hi => ?_⟩
    simp only [y,ite_eq_left (show i+1 < 0 by omega),ite_eq_left (show i < 0 by omega)]
    by_cases b : i%2=0
    · simp [b,show (i+1)%2≠0 by omega]
    · simp [b,show (i+1)%2=0 by omega]
  obtain ⟨X,pair,diff⟩ := many (K*t) y wy
  have big : K ≤ K*t := by simpa using Nat.mul_le_mul_left K ht
  have both (i : Nat) (hi : i ≤ K) : West (X i) y := by
    have e := pair i (Nat.le_trans hi big)
    have v := (past (X i) (K*t) (by rwa [e])).1
    rwa [e] at v
  obtain ⟨i,j,hij,hj,q⟩ := fiber_bound hs ht exactObs nc X (by
    intro i j hij hj
    obtain ⟨a,u⟩ := both i (by unfold K; omega)
    obtain ⟨b,v⟩ := both j hj
    exact recover K _ _ ⟨min a b,fun l hl => (u l (by omega)).trans (v l (by omega)).symm⟩
      ((pair i (by unfold K at *; omega)).trans (pair j (Nat.le_trans hj big)).symm))
  exact diff i j hij (Nat.le_trans hj big) q

/-- A causal update with a permutive last input can propagate agreement east. -/
def RightPermutive (U : (Int → β) → Int → β) (r : Int) : Prop :=
  ∀ x y i, (∀ j < i, x j = y j) → U x (i-r) = U y (i-r) → x i = y i

def Factor (s w t : Nat) (d : Int) (P : List Bool → β) (U : (Int → β) → Int → β) :=
  ∀ x, observe s w P (jump t d x) = U (observe s w P x)

theorem is_exact {U : (Int → β) → Int → β} (h : Factor s w t d P U) :
    Exact s w t d P := by
  intro x y hx
  have e : observe s w P x = observe s w P y := funext hx
  exact congrFun ((h x).trans ((congrArg U e).trans (h y).symm))

theorem no_right_permutive (hs : 0 < s) (ht : 0 < t) (nc : Nonconstant w P)
    {U : (Int → β) → Int → β} (r : Int) (hr : RightPermutive U r) :
    ¬ Factor s w t d P U := by
  intro f
  obtain ⟨x,y,⟨a,u⟩,ne,e⟩ := not_right_closing hs ht nc (is_exact f)
  have z : U (observe s w P x) = U (observe s w P y) := by
    rw [← f,← f]; exact funext e
  have ext (n : Nat) (j : Int) (hj : j ≤ a+n) : observe s w P x j = observe s w P y j := by
    induction n generalizing j with
    | zero => exact u _ (by omega)
    | succ n ih => exact hr _ _ _ (fun i hi => ih i (by omega)) (congrFun z _)
  exact ne (fun i => ext (i-a).toNat i (by omega))

/-- Includes any nonconstant scalar affine rule by separating its rightmost tap. -/
theorem no_xor_last {B : List Bool → Bool} (hs : 0 < s) (ht : 0 < t)
    (nc : Nonconstant w B) (r : Int) (g : Row → Row)
    (earlier : ∀ x y i, (∀ j < i+r, x j = y j) → g x i = g y i) :
    ¬ Factor s w t d B (fun x i => g x i ^^ x (i+r)) := by
  apply no_right_permutive hs ht nc r
  intro x y i u e
  simp only [Int.sub_add_cancel,earlier x y (i-r) (by simpa using u)] at e
  simpa using e

/-! ### Minimal windows and their two extremes -/

private abbrev Ray := Nat → Bool
private abbrev Table := Ray → Bool
abbrev Rule := Bool → Bool → Bool → Bool

private def ray (x : Row) (i : Int) : Ray := fun n => x (i+n)
private def embed (x : Ray) : Row := fun i => x i.toNat

private theorem on_ray (x : Ray) (i : Nat) : ray (embed x) i = shN i x := by
  funext j; rw [shN_apply]; unfold ray embed; congr 1; omega

private def Tight (p : Table) (m : Nat) := LocalOn (m+1) p ∧
    (∃ x, sens 0 p x = true) ∧ (∃ x, sens m p x = true)

private theorem trim (n : Nat) (q : Table) (hl : LocalOn n q)
    (nc : ∃ x y, q x ≠ q y) :
    ∃ a m : Nat, ∃ p, Tight p m ∧ ∀ x, q x = p (shN a x) := by
  induction n generalizing q with
  | zero =>
    obtain ⟨x,y,h⟩ := nc
    exact False.elim (h (hl _ _ (by intro; omega)))
  | succ n ih =>
    by_cases short : LocalOn n q
    · exact ih q short nc
    by_cases first : ∃ x, sens 0 q x = true
    · exact ⟨0,n,q,⟨hl,first,dep_of_not_local short hl⟩,fun _ => rfl⟩
    let q' : Table := fun v => q (cons false v)
    have eq (x : Ray) : q x = q' (sh x) := by
      have h : sens 0 q x = false := Bool.eq_false_iff.mpr fun e => first ⟨x,e⟩
      have a : q x = q (flipAt 0 x) := by simpa [sens] using h
      unfold q'
      cases b : x 0 with
      | false => exact congrArg q (funext fun i => by cases i <;> simp [cons,sh,b])
      | true =>
        rw [a]
        exact congrArg q (funext fun i => by cases i <;> simp [cons,sh,flipAt,b])
    have loc : LocalOn n q' := by
      intro x y h
      apply hl
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact h i (by omega)
    obtain ⟨x,y,h⟩ := nc
    rw [eq,eq y] at h
    obtain ⟨a,m,p,u,b⟩ := ih q' loc ⟨_,_,h⟩
    refine ⟨a+1,m,p,u,fun v => ?_⟩
    rw [eq,b]
    exact congrArg p (funext fun j => by rw [shN_apply,shN_apply];unfold sh;congr 1)

private theorem window {B : List Bool → Bool} (h : Nonconstant w B) :
    ∃ a m : Nat, ∃ p, Tight p m ∧ ∀ (x : Row) (i : Int),
      B (strip x i w) = p (ray x (i+a)) := by
  let q := fun v => B (strip (embed v) 0 w)
  have loc : LocalOn w q := by
    intro u v e
    apply congrArg B
    apply strip_agree
    intro j hj; simpa [embed] using e j hj
  have read (x : Row) (i : Int) : q (ray x i) = B (strip x i w) := by
    apply congrArg B
    have gen (u v : Row) (a b : Int) (n : Nat) (g : ∀ j : Nat, u (a+j) = v (b+j)) :
        strip u a n = strip v b n := by
      induction n generalizing a b with
      | zero => rfl
      | succ n ih =>
        rw [strip,strip,show u a = v b by simpa using g 0,ih (a+1) (b+1) (fun j => by
          simpa [Int.add_assoc,Int.add_comm,Int.add_left_comm] using g (j+1))]
    exact gen _ _ _ _ _ (by intro j; simp [embed,ray])
  have get (l : List Bool) (x : Row) (i : Int)
      (e : ∀ j : Nat, j < l.length → x (i+j) = l[j]?.getD false) : strip x i l.length = l := by
    induction l generalizing i with
    | nil => rfl
    | cons b l ih =>
      have a := e 0 (by simp)
      simp at a
      rw [List.length_cons,strip,a,ih]
      intro j hj
      simpa [Int.add_assoc,Int.add_comm,Int.add_left_comm] using e (j+1) (by simp [hj])
  have onto' (l : List Bool) (e : l.length=w) : ∃ v, q v = B l := by
    refine ⟨fun i => l[i]?.getD false,?_⟩
    unfold q
    rw [← e,get l _ _ (by intro; intros; simp [embed])]
  obtain ⟨u,v,hu,hv,ne⟩ := h
  obtain ⟨x,hx⟩ := onto' u hu
  obtain ⟨y,hy⟩ := onto' v hv
  obtain ⟨a,m,p,tight,r⟩ := trim w q loc ⟨x,y,by rwa [hx,hy]⟩
  refine ⟨a,m,p,tight,fun z i => ?_⟩
  rw [← read,r]
  exact congrArg p (funext fun j => by rw [shN_apply];unfold ray;congr 1;omega)

/- Local inverse and extreme-path lemmas from Rule30LocalOperations. -/
private theorem backwards (t m : Nat) (u : Ray) :
    ∃ x, (∀ i, i < m → phiN t x i = u i) ∧ ∀ i, m ≤ i → x i = false := by
  induction t with
  | zero =>
    exact ⟨fun i => if i < m then u i else false, fun _ h => ite_eq_left h,
      fun _ h => ite_eq_right (by omega)⟩
  | succ t ih =>
    obtain ⟨v,hv,v0⟩ := ih
    obtain ⟨f,z⟩ := canon_spec m v
    have w : phi (canon m v) = v := by
      funext i
      by_cases hi : i < m
      · exact f i hi
      · unfold phi; rw [z i (by omega), z (i+1) (by omega), z (i+2) (by omega), v0 i (by omega)]; rfl
    exact ⟨canon m v, by rw [phiN,w]; exact hv, z⟩

private theorem first_flip (t : Nat) (x : Ray) :
    phiN t (flipAt 0 x) = flipAt 0 (phiN t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [phiN,phi_flip0,ih]; rfl

private def Split (x y : Ray) (m : Nat) : Prop :=
  (∀ i, i < m → x i = y i) ∧ x m ≠ y m

private theorem split_step {x y : Ray} {m : Nat} (d : Split x y (m+2)) (w : x (m+1) = false) :
    Split (phi x) (phi y) m := by
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold phi; rw [d.1 i (by omega), d.1 (i+1) (by omega), d.1 (i+2) (by omega)]
  · unfold phi; rw [← d.1 m (by omega), ← d.1 (m+1) (by omega),w]
    simpa using d.2

private theorem open_path (t m : Nat) {x y : Ray} (d : Split x y (m+2*t))
    (w : ∀ i, m ≤ i → i < m+2*t → x i = false) : Split (phiN t x) (phiN t y) m := by
  induction t generalizing x y with
  | zero => exact d
  | succ t ih =>
    rw [show m+2*(t+1) = m+2*t+2 by omega] at d
    apply ih (split_step d (w _ (by omega) (by omega)))
    intro i il iu
    unfold phi; rw [w i il (by omega),w (i+1) (by omega) (by omega),w (i+2) (by omega) (by omega)]
    rfl

private theorem flip_split (x : Ray) (m : Nat) : Split x (flipAt m x) m :=
  ⟨fun i hi => by simp [flipAt,Nat.ne_of_lt hi], by simp [flipAt]⟩



private theorem last_sensitive {m : Nat} {p : Table} (h : Tight p m) (t : Nat) :
    ∃ x y : Ray, Split x y (m+2*t) ∧ (∀ i ≥ m, x i = false) ∧
          p (phiN t x) ≠ p (phiN t y) := by
  obtain ⟨hl,_,u,hu⟩ := h
  obtain ⟨x,hx,z⟩ := backwards t m u
  let y := flipAt (m+2*t) x
  have a : Split x y (m+2*t) := flip_split _ _
  have b := open_path t m a (fun i hi _ => z i hi)
  refine ⟨x,y,a,z,?_⟩
  have q : sens m p (phiN t x) = true := by
    cases m with
    | succ m => exact (rho_local hl _ _ hx).trans hu
    | zero =>
      have e (v : Ray) : sens 0 p v = sens 0 p u := by
        by_cases w' : v 0 = u 0
        · apply sens_local hl
          intro i hi
          rwa [show i=0 by omega]
        · have v1 : p v = p (flipAt 0 u) :=
            hl _ _ (fun i hi => by rw [show i=0 by omega]; simp [flipAt]; exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ w')
          have v2 : p (flipAt 0 v) = p u :=
            hl _ _ (fun i hi => by rw [show i=0 by omega]; simp [flipAt]; exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ w')
          rw [sens,sens,v1,v2,Bool.xor_comm]
      exact (e _).trans hu
  have eq : p (flipAt m (phiN t x)) = p (phiN t y) := by
    apply hl
    intro i hi
    by_cases e : i=m
    · subst i
      have u' := b.2
      simp [flipAt]; exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ u'
    · simpa [flipAt,e] using b.1 i (by omega)
  intro e
  simp [sens,eq,e] at q

private def Rel (t : Nat) (d : Int) (p : Table) (g : Rule) :=
  ∀ x : Row, p (phiN t (ray x 0)) =
    g (p (ray x (t-d-1))) (p (ray x (t-d))) (p (ray x (t-d+1)))

private theorem rel {B : List Bool → Bool} {g : Rule} (h : Factor 1 w t d B (eca g))
    (a : Nat) (p : Table) (e : ∀ x i, B (strip x i w) = p (ray x (i+a))) : Rel t d p g := by
  intro x
  have q := congrFun (h x) ((t:Int)-d-a)
  simp only [observe,eca,Int.natCast_one,Int.mul_one,e] at q
  rw [show (t:Int)-d-a-1+a=t-d-1 by omega,show (t:Int)-d-a+1+a=t-d+1 by omega,
    show (t:Int)-d-a+a=t-d by omega] at q
  refine Eq.trans (congrArg p ?_) q
  funext j
  rw [phiN_evolOp t x (ray x 0) 0 (fun _ => rfl),ray,jump,evo]
  exact congrArg (evolOp _ _) (by omega)

private theorem left_edge {m : Nat} {p : Table} {g : Rule} (h : Tight p m)
    (e : Rel t d p g) : (t:Int)-d ≤ 1 := by
  obtain ⟨hl,⟨u,hu⟩,_⟩ := h
  obtain ⟨x,r,_⟩ := backwards t (m+1) u
  have a := (sens_local (k:=0) hl _ _ r).trans hu
  apply Int.le_of_not_gt
  intro gt
  let y := flipAt 0 x
  have b (i : Int) (hi : 0 < i) : ray (embed x) i = ray (embed y) i := by
    funext j
    simp [ray,embed,y,flipAt,show (i+j).toNat ≠ 0 by omega]
  have ex := e (embed x)
  have ey := e (embed y)
  rw [b (t-d-1) (by omega),b (t-d) (by omega),b (t-d+1) (by omega),show ray (embed x) 0=x by
    funext j; simp [ray,embed]] at ex
  rw [show ray (embed y) 0=y by funext j; simp [ray,embed]] at ey
  have same := ex.trans ey.symm
  unfold y at same
  rw [first_flip] at same
  simp [sens,same] at a

private theorem right_edge (ht : 0<t) {m : Nat} {p : Table} {g : Rule} (h : Tight p m)
    (e : Rel t d p g) : (2:Int)*t ≤ t-d+1 := by
  obtain ⟨x,y,sp,_,ne⟩ := last_sensitive h t
  apply Int.le_of_not_gt
  intro gt
  have b (i : Int) (hi : i < 2*t) : p (ray (embed x) i) = p (ray (embed y) i) := by
    apply h.1
    intro j hj
    unfold ray embed
    exact sp.1 _ (by omega)
  have ex := e (embed x)
  have ey := e (embed y)
  rw [b (t-d-1) (by omega),b (t-d) (by omega),b (t-d+1) (by omega),show ray (embed x) 0=x by
    funext j; simp [ray,embed]] at ex
  rw [show ray (embed y) 0=y by funext j; simp [ray,embed]] at ey
  exact ne (ex.trans ey.symm)

/-- Stride, sampling time and drift are forced before identifying the truth table. -/
theorem geometry {B : List Bool → Bool} {g : Rule} (hs : 0 < s) (ht : 0 < t)
    (nc : Nonconstant w B) (h : Factor s w t d B (eca g)) :
    s=1 ∧ t=1 ∧ d=0 := by
  have q := alphabet_bound hs ht (is_exact h) nc [false,true] (fun u _ => by cases B u <;> simp)
  have u := (Nat.pow_le_pow_iff_right (a:=2) (n:=s) (m:=1) (by decide)).mp q
  have s1 : s=1 := by omega
  subst s
  obtain ⟨a,m,p,r,e⟩ := window nc
  have b := rel h a p e
  have l := left_edge r b
  have v := right_edge ht r b
  omega

private def Law (p : Table) (g : Rule) :=
  ∀ x, p (phi x) = g (p x) (p (sh x)) (p (sh (sh x)))

private theorem ray_law {p : Table} {g : Rule} (h : Rel 1 0 p g) : Law p g := by
  intro x
  have e := h (embed x)
  rw [show (↑(1:Nat):Int)-0-1=↑(0:Nat) by decide,show (↑(1:Nat):Int)-0=↑(1:Nat) by decide,
      show (↑(1:Nat):Int)+1=↑(2:Nat) by decide] at e
  simp only [show (0:Int)=↑(0:Nat) by rfl,on_ray] at e
  exact e

private theorem compose (m n : Nat) (v : Ray) : phiN (m+n) v = phiN n (phiN m v) := by
  induction m generalizing v with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add];exact ih (phi v)

private theorem returns (n : Nat) (x : Ray) (z : ∀ i ≥ n, x i = false) :
    ∃ k, 0 < k ∧ phiN k x = x := by
  induction n generalizing x with
  | zero =>
    exact ⟨1,by decide,funext fun i => by change phi x i = _;simp [phi,z _ (Nat.zero_le _)]⟩
  | succ n ih =>
    obtain ⟨k,hk,a⟩ := ih (sh x) (fun i hi => z (i+1) (by omega))
    rw [phiN_sh] at a
    by_cases e : phiN k x 0 = x 0
    · refine ⟨k,hk,funext fun i => ?_⟩
      cases i with
      | zero => exact e
      | succ i => exact congrFun a i
    have b : phiN k x = flipAt 0 x := by
      funext i
      cases i with
      | zero =>
        simp [flipAt]
        exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ e
      | succ i => rw [flipAt,ite_eq_right (by omega)]; exact congrFun a i
    refine ⟨k+k,by omega,?_⟩
    rw [compose,b,first_flip,b]
    funext i; unfold flipAt; split <;> simp

/-- A local Boolean quantity which cannot turn on in the moving frame is constant. -/
private theorem monotone_constant {n : Nat} {q : Table} (a : LocalOn n q)
    (b : ∀ x, q (phi x) = true → q x = true) : ∀ x y, q x = q y := by
  apply inv_const n q a
  intro x
  have down (k : Nat) (v : Ray) (h : q (phiN k v) = true) : q v = true := by
    induction k generalizing v with
    | zero => exact h
    | succ k ih => exact b v (ih (phi v) h)
  let v : Ray := fun i => if i<n+2 then x i else false
  have e (i : Nat) (hi : i<n+2) : v i = x i := ite_eq_left hi
  have left : q (phi v) = q (phi x) := by
    apply a
    intro i hi; rw [phi,phi,e _ (by omega),e _ (by omega),e _ (by omega)]
  have right := a v x (fun i hi => e i (by omega))
  obtain ⟨k,hk,g⟩ := returns (n+2) v (fun _ h => ite_eq_right (by omega))
  rw [← left,← right]
  cases k with
  | zero => omega
  | succ k =>
    have rev (u : q v = true) : q (phi v) = true :=
      down k (phi v) (show q (phiN (k+1) v) = true by rw [g,u])
    have f := b v
    revert rev f
    generalize q (phi v) = l
    generalize q v = r
    cases l <;> cases r <;> decide

private theorem linear {m : Nat} {p : Table} {g : Rule} (h : Tight p m) (e : Law p g) :
    ∀ x, p (flipAt 0 x) = !p x := by
  have u (x : Ray) (hh : sens 0 p (phi x) = true) : sens 0 p x = true := by
    have eq : sh (flipAt 0 x) = sh x := funext fun i => by simp [sh,flipAt]
    unfold sens at *
    rw [← phi_flip0,e,e,eq] at hh
    by_cases b : p x = p (flipAt 0 x)
    · rw [b] at hh; simp at hh
    · revert b; generalize p x = a;generalize p (flipAt 0 x) = c;cases a <;> cases c <;> decide
  obtain ⟨y,hy⟩ := h.2.1
  intro x
  have a := (monotone_constant (sens_local h.1) u x y).trans hy
  unfold sens at a
  revert a
  generalize p x = b
  generalize p (flipAt 0 x) = c
  cases b <;> cases c <;> decide

private theorem prepend {p : Table} (lp : ∀ x, p (flipAt 0 x) = !p x) (u : Ray) (a : Bool) :
    ∃ x, p x = a ∧ sh x = u := by
  obtain ⟨b,h⟩ := exists_cons_white lp u
  cases a with
  | false => exact ⟨cons b u,h,rfl⟩
  | true =>
    exact ⟨flipAt 0 (cons b u),by rw [lp,h]; rfl,funext fun i => by simp [flipAt,sh,cons]⟩

private theorem coded_cone {p : Table} {g : Rule} (e : Law p g) (x y : Ray) (n : Nat)
    (h : ∀ i ≤ 2*n, p (shN i x) = p (shN i y)) : p (phiN n x) = p (phiN n y) := by
  induction n generalizing x y with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    apply ih (phi x) (phi y)
    intro i hi
    rw [← shN_phi,← shN_phi,e,e,h i (by omega)]
    change g _ (p (shN (i+1) x)) (p (shN (i+2) x)) =
      g _ (p (shN (i+1) y)) (p (shN (i+2) y))
    rw [h (i+1) (by omega),h (i+2) (by omega)]

private theorem white_end {p : Table} {m : Nat} {g : Rule} (h : Tight p m)
    (e : Law p g) : p (cst false) ≠ p (flipAt m (cst false)) := by
  let n := m+1
  obtain ⟨x,y,sp,z,ne⟩ := last_sensitive h n
  intro same
  apply ne
  apply coded_cone e
  intro i hi
  by_cases b : i=2*n
  · subst i
    have u : shN (2*n) x = cst false := by
      funext i; rw [shN_apply];exact z _ (by unfold n;omega)
    have v : p (shN (2*n) y) = p (flipAt m (cst false)) := by
      apply h.1
      intro i il
      rw [shN_apply,flipAt]
      split
      · next a =>
        subst i
        have off := z (m+2*n) (by omega)
        have q := sp.2
        rw [off] at q
        cases r : y (m+2*n) <;> simp_all [cst]
      · rw [← sp.1 _ (by omega)];exact z _ (by unfold n;omega)
    rw [u,v,same]
  apply h.1
  intro j hj
  rw [shN_apply,shN_apply]; exact sp.1 _ (by omega)

private theorem on_impulse {p : Table} {g : Rule} {m : Nat}
    (h : Tight p m) (e : Law p g) (z : p (cst false) = false) :
    g false false true = true := by
  have v := white_end h e
  rw [z] at v
  have a : p (flipAt m (cst false)) = true := by cases r : p _ <;> simp_all
  let x := flipAt (m+2) (cst false)
  have u : p x = false := by
    rw [← z]; apply h.1
    intro i hi; simp [x,flipAt,show i≠m+2 by omega]
  have b : p (sh x) = false := by
    rw [← z]; apply h.1
    intro i hi; simp [sh,x,flipAt,cst,show i≠m+1 by omega]
  have c : sh (sh x) = flipAt m (cst false) := by
    funext i
    simp [x,sh,flipAt,cst]
  have w' : p (phi x) = true := by
    rw [← a];apply h.1
    intro i hi
    simp [x,phi,flipAt,cst,show i≠m+2 by omega,show i≠m+1 by omega]
  rw [e,u,b,c,a] at w'
  exact w'

private theorem truth {p : Table} {g : Rule} {m : Nat}
    (h : Tight p m) (e : Law p g) (z : p (cst false) = false) :
    g = rule ∨ g = fun a b c => a ^^ b ^^ c := by
  have lp := linear h e
  have l (b c : Bool) : g true b c = !g false b c := by
    obtain ⟨u,hu,_⟩ := prepend lp (cst false) c
    obtain ⟨v,hv,sv⟩ := prepend lp u b
    obtain ⟨x,hx,sx⟩ := prepend lp v false
    have a := e (flipAt 0 x)
    have s' : sh (flipAt 0 x) = sh x := funext fun i => by simp [flipAt,sh]
    rw [phi_flip0,lp,e,s',lp,hx,sx,sv,hv,hu] at a
    exact a.symm
  have on := on_impulse h e z
  have off : g false false false = false := by
    have a := e (cst false)
    change p (cst false) = g (p (cst false)) (p (cst false)) (p (cst false)) at a
    rw [z] at a; exact a.symm
  have middle : g false true false = true := by
    let u := flipAt 0 (cst false)
    have hu : p u = true := by unfold u;rw [lp,z]; rfl
    obtain ⟨x,hx,sx⟩ := prepend lp u false
    have su : sh u = cst false := funext fun i => by simp [u,sh,flipAt,cst]
    have a : phi x = flipAt 0 x := by
      funext i
      cases i with
      | zero =>
        have q : x 1 = true := congrFun sx 0
        simp [phi,flipAt,q]
      | succ i =>
        have b (j : Nat) : x (j+1+1) = false := congrFun (show sh (sh x) = cst false by rw [sx,su]) j
        simp [phi,flipAt,b i,b (i+1)]
    have q := e x
    rw [a,lp,hx,sx,su,hu,z] at q
    exact q.symm
  cases both : g false true true with
  | true =>
    left;funext a b c
    cases a <;> cases b <;> cases c <;> simp [l,off,on,middle,both,rule]
  | false =>
    right;funext a b c
    cases a <;> cases b <;> cases c <;> simp [l,off,on,middle,both]

/-- Color conjugation of an elementary rule. -/
def conjugate (g : Rule) : Rule := fun a b c => !g (!a) (!b) (!c)

/-- Wolfram rule 135, the conjugate of Rule 30. -/
def rule135 : Rule := conjugate rule

private theorem conjugate_twice (g : Rule) : conjugate (conjugate g) = g := by
  funext a b c; simp [conjugate]

private theorem possible {p : Table} {m : Nat} {g : Rule} (h : Tight p m) (e : Law p g) :
    g = rule ∨ g = rule135 ∨ g = fun a b c => a ^^ b ^^ c := by
  cases z : p (cst false) with
  | false =>
    rcases truth h e z with a|a
    · exact .inl a
    · exact .inr (.inr a)
  | true =>
    let q := fun x => !p x
    have tq : Tight q m := by
      have dep (i : Nat) (a : ∃ x, sens i p x = true) : ∃ x, sens i q x = true := by
        obtain ⟨x,r⟩ := a
        exact ⟨x,by simpa [sens,q] using r⟩
      exact ⟨fun x y a => congrArg not (h.1 x y a),dep _ h.2.1,dep _ h.2.2⟩
    have eq : Law q (conjugate g) := by
      intro x; simp [q,conjugate,e x]
    have a := truth tq eq (by simp [q,z])
    rcases a with a|a
    · right;left;rw [← conjugate_twice g,a];rfl
    · right;right;rw [← conjugate_twice g,a]
      funext x y k
      cases x <;> cases y <;> cases k <;> rfl

theorem no_rule150 {B : List Bool → Bool} (hs : 0 < s) (ht : 0 < t) (nc : Nonconstant w B) :
    ¬ Factor s w t d B (eca fun a b c => a ^^ b ^^ c) := by
  apply no_right_permutive hs ht nc 1
  intro x y i u e
  simp only [eca,Int.sub_add_cancel,u (i-1-1) (by omega),u (i-1) (by omega)] at e
  simpa using e

/-- No elementary truth table other than Rule 30 or its color conjugate works. -/
theorem two_rules {B : List Bool → Bool} {g : Rule} (hs : 0 < s) (ht : 0 < t)
    (nc : Nonconstant w B) (h : Factor s w t d B (eca g)) :
    g = rule ∨ g = rule135 := by
  obtain ⟨rfl,rfl,rfl⟩ := geometry hs ht nc h
  obtain ⟨a,m,p,r,e⟩ := window nc
  rcases possible r (ray_law (rel h a p e)) with u|u|u
  · exact .inl u
  · exact .inr u
  · subst g; exact False.elim (no_rule150 hs ht nc h)

/-- A translated iterate in the ordinary frame. -/
def Translated (C : Row → Row) :=
  ∃ (a : Int) (k : Nat), ∀ x i, C x i = shiftCfg a (evolOp k x) i

/-- Complement the reported colors. -/
def swap (C : Row → Row) (x : Row) (i : Int) := !C x i

private theorem normalized {B : List Bool → Bool} (nc : Nonconstant w B)
    (h : Factor 1 w 1 0 B (eca rule)) : Translated (observe 1 w B) := by
  obtain ⟨a,m,p,r,e⟩ := window nc
  have comm : Commutes p := ray_law (rel h a p e)
  rcases centralizer_one_sided _ p r.1 comm with u|⟨i,k,_,u⟩
  · obtain ⟨x,b⟩ := r.2.1
    simp [sens,u] at b
  refine ⟨(a:Int)+i+k,k,fun x j => ?_⟩
  simp only [observe,Int.natCast_one,Int.mul_one,e,u]
  rw [phiN_evolOp k x (ray x (j+a)) (j+a) (fun _ => rfl),shiftCfg]
  exact congrArg (evolOp _ _) (by omega)

private theorem tick (x : Row) : jump 1 0 x = stepCfg x := by
  funext i; rw [jump,Int.add_zero];rfl

private theorem swap_rule (x : Row) :
    (fun i => !(eca rule135 x i)) = stepCfg (fun i => !x i) := by
  funext i; simp [rule135,conjugate,eca,stepCfg]

private theorem commutes_of_translated {C : Row → Row} (a : Translated C) (x : Row) :
    C (stepCfg x) = stepCfg (C x) := by
  obtain ⟨d',k,u⟩ := a
  have e (y : Row) : C y = shiftCfg d' (evolOp k y) := funext (u y)
  rw [e,e,shift_evol_commutes]

/-- Complete factor classification, including the converse and the observation map.
The table need only be nonconstant. No surjectivity assumption is made. -/
theorem classification {B : List Bool → Bool} {g : Rule} (hs : 0 < s) (ht : 0 < t)
    (nc : Nonconstant w B) :
    Factor s w t d B (eca g) ↔
      s=1 ∧ t=1 ∧ d=0 ∧ ((g = rule ∧ Translated (observe s w B)) ∨
        (g = rule135 ∧ Translated (swap (observe s w B)))) := by
  constructor
  · intro h
    have u := two_rules hs ht nc h
    obtain ⟨rfl,rfl,rfl⟩ := geometry hs ht nc h
    refine ⟨rfl,rfl,rfl,?_⟩
    rcases u with rfl|rfl
    · exact .inl ⟨rfl,normalized nc h⟩
    right
    let B' := fun l => !B l
    have nc' : Nonconstant w B' := by
      obtain ⟨x,y,a,b,c⟩ := nc
      exact ⟨x,y,a,b,by simpa [B'] using c⟩
    refine ⟨rfl,normalized nc' ?_⟩
    intro x
    change (fun i => !(observe 1 w B (jump 1 0 x) i)) = stepCfg (fun i => !(observe 1 w B x i))
    rw [h];exact swap_rule _
  · rintro ⟨rfl,rfl,rfl,⟨rfl,a⟩|⟨rfl,a⟩⟩ x
    · rw [tick];exact commutes_of_translated a x
    · rw [tick]
      funext i
      have e := congrFun (commutes_of_translated a x) i
      have u := congrFun (swap_rule (observe 1 w B x)) i
      have q : (!(observe 1 w B (stepCfg x) i)) = !(eca rule135 (observe 1 w B x) i) := e.trans u.symm
      simpa using q

end Ruliology.CellularAutomata.Rule30ElementaryFactors
