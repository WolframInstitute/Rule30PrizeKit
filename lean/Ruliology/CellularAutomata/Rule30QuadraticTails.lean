module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30BlackRunErosion
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30LeftUnbounded

/-!
# Total-degree-two relations for shifted Rule 30 columns

For the singleton let C(z) have coefficients given by a fixed column from age S.
Use all six monomials in 1, z, z², y, zy, y² and the ordinary Cauchy product.

* At every fixed site and every start, P(z,C)=0 for nonzero P of total
  degree at most two is possible exactly in characteristic two
  with the doubled valuation pattern from relative age two. At each site at
  most one starting age can work across all fields.
* At the center, even agreement modulo z^N for N ≥ 6S+193 forces, from
  relative age two, the repeated pairs 11 or 00 according to even or odd
  valuation of the pair number. Two such starts S < U require U ≥ 4S+97.
* At the center a global fit would imply Problem1 and the negation of Problem2.
  Its existence remains open.

The algebra uses nine initial coefficients and a first-difference argument.
The physical step combines a local isolation certificate with the kit's
white-run erosion theorem, in the spirit of the black-time gap argument of
@AIOvernight, Claude and OpenAI Codex (R30-20261103-452bbf).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30QuadraticTails

namespace QSeries

variable {K : Type} [Lean.Grind.Field K]
abbrev S (K : Type) := Nat→K

def addUp (f : S K) : Nat→K
  | 0=>0
  | n+1=>addUp f n+f n

theorem sum_eq (f g : S K) (n : Nat) (h : ∀i,i<n→f i=g i) : addUp f n=addUp g n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [addUp,addUp,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem sum_zero (f : S K) (n : Nat) (h : ∀i,i<n→f i=0) : addUp f n=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [addUp,ih (fun i hi=>h i (by omega)),h n (by omega)];grind

theorem sum_head (f : S K) (n : Nat) : addUp f (n+1)=f 0+addUp (fun i=>f (i+1)) n := by
  induction n with
  | zero=>simp [addUp];grind
  | succ n ih=>rw [addUp,ih,addUp];grind

private theorem sum_reverse (f : S K) (n : Nat) :
    addUp (fun i=>f (n-i)) (n+1)=addUp f (n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [sum_head,show n+1-0=n+1 by omega]
    have eq:=sum_eq (K:=K) (fun i=>f (n+1-(i+1))) (fun i=>f (n-i)) (n+1) (fun i _=>by simp)
    rw [eq,ih,show addUp f (n+1+1)=addUp f (n+1)+f (n+1) by rfl];grind

def mul (f g : S K) (n : Nat) := addUp (fun i=>f i*g (n-i)) (n+1)

theorem comm (f g : S K) (n : Nat) : mul f g n=mul g f n := by
  unfold mul
  rw [←sum_reverse (fun i=>f i*g (n-i)) n]
  apply sum_eq;intro i hi
  rw [show n-(n-i)=i by omega];grind

theorem sum_one (f : S K) (n j : Nat) (hj:j<n) (h : ∀i,i<n→i≠j→f i=0) :
    addUp f n=f j := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [addUp]
    by_cases same:n=j
    · subst j;rw [sum_zero _ _ (fun i hi=>h i (by omega) (by omega))];grind
    · rw [ih (by omega) (fun i hi=>h i (by omega)),h n (by omega) same];grind

theorem least (P : Nat→Prop) (w : ∃i,P i) : ∃m,P m ∧ ∀i,i<m→¬P i := by
  obtain ⟨n,yes⟩:=w
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases earlier:∃i,i<n ∧ P i
    · obtain ⟨i,lo,h⟩:=earlier;exact ih i lo h
    · exact ⟨n,yes,fun i low hi=>earlier ⟨i,low,hi⟩⟩

/-- The first product coefficient of two nonzero formal series is nonzero. -/
theorem domain (f g : S K) (zero : ∀n,mul f g n=0) : (∀n,f n=0) ∨ (∀n,g n=0) := by
  by_cases fz:∀n,f n=0
  · exact Or.inl fz
  right;apply Classical.byContradiction;intro gz
  have nf:∃n,f n≠0:=by exact Classical.byContradiction (fun no=>fz (fun n=>Classical.byContradiction (fun bad=>no ⟨n,bad⟩)))
  have ng:∃n,g n≠0:=by exact Classical.byContradiction (fun no=>gz (fun n=>Classical.byContradiction (fun bad=>no ⟨n,bad⟩)))
  obtain ⟨a,fa,first⟩:=least _ nf
  obtain ⟨b,gb,second⟩:=least _ ng
  have eq:=zero (a+b)
  unfold mul at eq
  rw [sum_one _ _ a (by omega) (by
    intro i hi ne
    by_cases lt:i<a
    · have fi:f i=0:=Classical.byContradiction (first i lt)
      rw [fi];grind
    · have gi:g (a+b-i)=0:=Classical.byContradiction (second _ (by omega))
      rw [gi];grind),show a+b-a=b by omega] at eq
  have inv:=Lean.Grind.Field.mul_inv_cancel fa
  have inv2:=Lean.Grind.Field.mul_inv_cancel gb
  grind

/-- Kronecker series supported at the exponent k. -/
def oneAt (k : Nat) (n : Nat) : K := if n=k then 1 else 0

theorem spike (f : S K) (k n : Nat) : mul (oneAt k) f n=(if k≤n then f (n-k) else 0) := by
  unfold mul
  split
  next h=>rw [sum_one _ _ k (by omega) (fun i hi ne=>by simp [oneAt,ne];grind)];simp [oneAt];grind
  next h=>apply sum_zero;intro i hi;simp [oneAt,show i≠k by omega];grind

theorem zeros_beyond (f g : S K) (a b : Nat)
    (zf:∀i,a<i→f i=0) (zg:∀i,b<i→g i=0) (n : Nat) (far:a+b<n) : mul f g n=0 := by
  apply sum_zero
  intro i hi;by_cases l:a<i
  · rw [zf _ l];grind
  · rw [zg _ (by omega)];grind

/-- Binary data are embedded using the distinguished zero and one in K. -/
def lift (f : Nat→Bool) (n : Nat) : K := if f n then 1 else 0

/-- All six coefficients of an ordinary bivariate relation of degree at most two,
in the basis 1,z,z²,y,zy,y². -/
structure Eqn (K : Type) where
  p : Nat→K
  b : K
  c : K
  a : K

def eval (e : Eqn K) (f : S K) (n : Nat) : K :=
  (if n≤2 then e.p n else 0)+ e.b*f n+
  e.c*(if 0<n then f (n-1) else 0)+e.a*mul f f n

def Nonzero (e : Eqn K) : Prop :=
  (∃i,i≤2 ∧ e.p i≠0) ∨ e.b≠0 ∨ e.c≠0 ∨ e.a≠0

/-- Swapping two roots in a quadratic uses only the ordinary Cauchy product. -/
theorem root_factor (e : Eqn K) (f r : S K) (n : Nat) :
  mul (fun i=>f i-r i) (fun i=>e.a*(f i+r i)+e.b*oneAt 0 i+e.c*oneAt 1 i) n =
   eval e f n-eval e r n := by
  have expand (k : Nat) :
      addUp (fun i=>(f i-r i)*(e.a*(f (n-i)+r (n-i))+e.b*oneAt 0 (n-i)+e.c*oneAt 1 (n-i))) k =
       e.a*(addUp (fun i=>f i*f (n-i)) k-addUp (fun i=>r i*r (n-i)) k+
             addUp (fun i=>f i*r (n-i)) k-addUp (fun i=>r i*f (n-i)) k)+
       e.b*(addUp (fun i=>f i*oneAt 0 (n-i)) k-addUp (fun i=>r i*oneAt 0 (n-i)) k)+
       e.c*(addUp (fun i=>f i*oneAt 1 (n-i)) k-addUp (fun i=>r i*oneAt 1 (n-i)) k) := by
    induction k with
    | zero=>simp [addUp];grind
    | succ k ih=>simp only [addUp,ih];grind
  have result:=expand (n+1)
  change mul (fun i=>f i-r i) (fun i=>e.a*(f i+r i)+e.b*oneAt 0 i+e.c*oneAt 1 i) n=e.a*(mul f f n-mul r r n+mul f r n-mul r f n)+
    e.b*(mul f (oneAt 0) n-mul r (oneAt 0) n)+e.c*(mul f (oneAt 1) n-mul r (oneAt 1) n) at result
  rw [comm f r,comm f (oneAt 0),comm r (oneAt 0),comm f (oneAt 1),comm r (oneAt 1),spike,spike,spike,spike] at result
  rw [result];unfold eval
  cases n with
  | zero=>simp;grind
  | succ n=>simp;grind

theorem constant_of_root (e : Eqn K) (nz : Nonzero e) (f r : S K)
    (ef : ∀n,eval e f n=0) (er : ∀n,eval e r n=0) (T : Nat) (v : K)
    (rc : ∀n,T≤n→r n=v) : ∀n,max T 2≤n→f n=f (max T 2) := by
  have prod (n : Nat):=root_factor e f r n
  have split_:=domain (fun i=>f i-r i)
    (fun i=>e.a*(f i+r i)+e.b*oneAt 0 i+e.c*oneAt 1 i)
    (fun n=>by rw [prod,ef,er];grind)
  rcases split_ with same|z
  · intro n hi;have one:=same n;have base:=same (max T 2)
    rw [rc n (by omega)] at one;rw [rc _ (by omega)] at base;grind
  · have an:e.a≠0:=by
      intro az
      have z0:=z 0;have z1:=z 1;simp [az,oneAt] at z0 z1
      have pb (i : Nat) (h:i≤2) : e.p i=0:=by
        have w:=ef i; unfold eval at w;rw [ite_eq_left h] at w;grind
      rcases nz with ⟨i,lo,contra⟩|be|ce|ae
      · exact contra (pb _ lo)
      · grind
      · grind
      · exact ae az
    intro n hn;have zz (k : Nat) (bound:max T 2≤k) : e.a*(f k+v)=0 := by
      have line:=z k
      simp [oneAt,show k≠0 by omega,show k≠1 by omega,rc k (by omega)] at line
      grind
    have x:=zz n hn;have y:=zz (max T 2) (by omega)
    have inv:=Lean.Grind.Field.mul_inv_cancel an;grind

end QSeries

namespace QSeries
variable {K : Type} [Lean.Grind.Field K]

def prev (f : S K) : S K
  | 0=>0
  | n+1=>f n

def diff (f : S K) (n : Nat) : K := f n-prev f n

theorem prev_mul (f g : S K) (n : Nat) : mul (prev f) g n=prev (mul f g) n := by
  cases n with
  | zero=>simp [mul,prev,addUp];grind
  | succ n=>
    unfold mul
    rw [sum_head]
    simp only [prev]
    have eq:=sum_eq (K:=K) (fun i=>f i*g (n+1-(i+1))) (fun i=>f i*g (n-i)) (n+1) (fun i _=>by simp)
    rw [eq];grind

theorem diff_mul (f g : S K) (n : Nat) : mul (diff f) g n=diff (mul f g) n := by
  have add (k : Nat) : addUp (fun i=>(f i-prev f i)*g (n-i)) k=
      addUp (fun i=>f i*g (n-i)) k-addUp (fun i=>prev f i*g (n-i)) k := by
    induction k with
    | zero=>simp [addUp];grind
    | succ k ih=>simp only [addUp,ih];grind
  unfold diff
  rw [←prev_mul];exact add _

theorem double_diff (f : S K) (n : Nat) : diff (diff (mul f f)) n=mul (diff f) (diff f) n := by
  have e : diff (mul f f)=mul f (diff f) := funext fun i=>(diff_mul f f i).symm.trans (comm (diff f) f i)
  rw [e,←diff_mul]

theorem finite_candidate (e : Eqn K) (r : S K) (empty : ∀i,2<i→r i=0)
    (first : ∀n,n<5→eval e r n=0) : ∀n,eval e r n=0 := by
  intro n;by_cases early:n<5
  · exact first _ early
  · have m:=zeros_beyond r r 2 2 empty empty n (by omega)
    simp only [eval,ite_eq_right (by omega : ¬n≤2),ite_eq_left (by omega : 0<n),empty n (by omega),empty (n-1) (by omega),m];grind

theorem constant_candidate (e : Eqn K) (r : S K) (v : K) (fixed : ∀i,2≤i→r i=v)
    (first : ∀n,n<5→eval e r n=0) : ∀n,eval e r n=0 := by
  have zd (i : Nat) (late:2<i) : diff r i=0 := by
    cases i with
    | zero=>omega
    | succ i=>simp [diff,prev,fixed i (by omega),fixed (i+1) (by omega)];grind
  intro n;induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases hi:n<5
    · exact first n hi
    · obtain ⟨k,rfl⟩ : ∃k,n=k+2 := ⟨n-2,by omega⟩
      have a:=ih k (by omega);have b:=ih (k+1) (by omega)
      have z:=zeros_beyond (diff r) (diff r) 2 2 zd zd (k+2) (by omega)
      rw [←double_diff] at z
      simp only [diff,prev] at z
      have val (j : Nat) (bound : 3≤j) : eval e r j=e.b*v+e.c*v+e.a*mul r r j := by
        simp only [eval,ite_eq_right (by omega:¬j≤2),ite_eq_left (by omega:0<j),fixed j (by omega),fixed (j-1) (by omega)];grind
      rw [val k (by omega)] at a;rw [val (k+1) (by omega)] at b
      rw [val (k+2) (by omega)];grind
end QSeries

namespace QPrefix
open QSeries

variable {K : Type} [Lean.Grind.Field K]
attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast

def flat (w : Nat→Bool) : Bool :=
  (w 3 == w 4) && (!(w 3) || w 2)

def shaped (w : Nat→Bool) : Bool := w 2 && (w 3 != w 4)

/-- The first three columns of 1,z,z² vanish at every tested age. -/
def row (w : Nat→Bool) (t : Nat) : Int×Int×Int :=
  (w t |>.toNat, w (t-1) |>.toNat,
  ((List.range (t+1)).filter (fun i=>w i && w (t-i))).length)

def det (u v w : Int×Int×Int) : Int :=
 u.1*(v.2.1*w.2.2-v.2.2*w.2.1)-
 u.2.1*(v.1*w.2.2-v.2.2*w.1)+u.2.2*(v.1*w.2.1-v.2.1*w.1)

def minorTest (w : Nat→Bool) (ok : Int→Bool) : Bool := (List.range 6).any fun i=>
  (List.range 6).any fun j=>(List.range 6).any fun k=>
    ok (det (row w (3+i)) (row w (3+j)) (row w (3+k)))

def awayTwo (d : Int) : Bool := d==1 || d== -1 || d==2 || d== -2
def atTwo (d : Int) : Bool := d==1 || d== -1 || d==3 || d== -3

def bits (n : Nat) (i : Nat) := n.testBit i

set_option maxRecDepth 10000 in
theorem nine : ∀n:Fin 512,
    (flat (bits n.val) || minorTest (bits n.val) awayTwo) &&
    (flat (bits n.val) || shaped (bits n.val) || minorTest (bits n.val) atTwo) := by decide +kernel

private theorem count_lift (w : Nat→Bool) (t k : Nat) :
   (↑(Int.ofNat (((List.range k).filter (fun i=>w i && w (t-i))).length)) : K)=
    addUp (fun i=>lift w i * lift w (t-i)) k := by
  induction k with
  | zero=>simp [addUp];grind
  | succ k ih=>
    rw [List.range_succ,List.filter_append,List.length_append,addUp]
    cases l:w k <;> cases r:w (t-k) <;> simp [l,r,lift] at * <;> grind

/-- The integer determinant constraints are homogeneous in the three surviving
coefficient slots. -/
def Line (e : Eqn K) (u : Int×Int×Int) : K := (u.1:K)*e.b+(u.2.1:K)*e.c+(u.2.2:K)*e.a

theorem line_of_fit (e : Eqn K) (f : Nat→Bool) (t : Nat) (high:3≤t)
    (fit:eval e (lift f) t=0) : Line e (row f t)=0 := by
  have bit (i : Nat) : (↑(Int.ofNat (f i).toNat) : K)=lift f i := by
    cases h:f i <;> simp [h,lift] <;> grind
  change (↑(Int.ofNat (f t).toNat) :K)*e.b+(↑(Int.ofNat (f (t-1)).toNat):K)*e.c+
    (↑(Int.ofNat (((List.range (t+1)).filter (fun i=>f i && f (t-i))).length)):K)*e.a=0
  rw [bit,bit,count_lift];simp only [eval,ite_eq_right (by omega:¬t≤2),ite_eq_left (by omega:0<t),mul] at fit
  grind

theorem det_annihilates (e : Eqn K) (u v w : Int×Int×Int)
    (hu:Line e u=0) (hv:Line e v=0) (hw:Line e w=0) :
    (↑(det u v w):K)*e.b=0 ∧ (↑(det u v w):K)*e.c=0 ∧ (↑(det u v w):K)*e.a=0 := by
  simp only [det,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul]
  unfold Line at hu hv hw
  constructor
  · have q : (v.2.1:K)*(w.2.2:K)*((u.1:K)*e.b+(u.2.1:K)*e.c+(u.2.2:K)*e.a)=0 :=by rw [hu];grind
    grind
  constructor <;> grind

theorem from_test_before (e : Eqn K) (nz:Nonzero e) (f : Nat→Bool) (fit:∀t,t<9→eval e (lift f) t=0)
    (ok:Int→Bool) (unit:∀d,ok d=true→(↑d:K)≠0) : minorTest f ok=false := by
  cases h:minorTest f ok with
  | false=>rfl
  | true=>
    obtain ⟨i,hi,rest⟩:=List.any_eq_true.mp h
    obtain ⟨j,hj,rest⟩:=List.any_eq_true.mp rest
    obtain ⟨k,hk,yes⟩:=List.any_eq_true.mp rest
    have i6:=List.mem_range.mp hi;have j6:=List.mem_range.mp hj;have k6:=List.mem_range.mp hk
    have z:=det_annihilates e _ _ _ (line_of_fit e f (3+i) (by omega) (fit _ (by omega)))
      (line_of_fit e f (3+j) (by omega) (fit _ (by omega))) (line_of_fit e f (3+k) (by omega) (fit _ (by omega)))
    have inv:=Lean.Grind.Field.mul_inv_cancel (unit _ yes)
    have bz:e.b=0:=by grind
    have cz:e.c=0:=by grind
    have az:e.a=0:=by grind
    have pz (t : Nat) (small:t≤2) : e.p t=0:=by
      have eq:=fit t (by omega);simp [eval,small,bz,cz,az] at eq;grind
    exfalso;rcases nz with ⟨t,ht,bad⟩|bad|bad|bad
    · exact bad (pz _ ht)
    all_goals contradiction

end QPrefix

namespace QPrefix
open QSeries
variable {K : Type} [Lean.Grind.Field K]
attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast

def pack (f : Nat→Bool) : Nat→Nat
  | 0=>0
  | k+1=>(f 0).toNat+2*pack (fun i=>f (i+1)) k

theorem pack_bound (f : Nat→Bool) (k : Nat) : pack f k<2^k := by
  induction k generalizing f with
  | zero=>simp [pack]
  | succ k ih=>rw [pack,Nat.pow_succ];have a:=ih (fun i=>f (i+1));have b:=(f 0).toNat_lt;omega

theorem pack_read (f : Nat→Bool) (k i : Nat) (lo:i<k) : bits (pack f k) i=f i := by
  induction k generalizing f i with
  | zero=>omega
  | succ k ih=>
    cases i with
    | zero=>simp only [bits,pack,Nat.testBit_zero];cases f 0 <;> simp <;> omega
    | succ i=>
      rw [bits,pack,Nat.testBit_succ,show ((f 0).toNat+2*pack (fun i=>f (i+1)) k)/2=pack (fun i=>f (i+1)) k by
        have :=(f 0).toNat_lt;omega]
      exact ih _ _ (by omega)

private theorem row_congr (f g : Nat→Bool) (t : Nat) (ok : ∀i,i≤t→f i=g i) : row f t=row g t := by
  have shape:=List.filter_congr (l:=List.range (t+1)) (p:=fun i=>f i && f (t-i)) (q:=fun i=>g i && g (t-i)) (fun i mem=>by
    have :=List.mem_range.mp mem;rw [ok i (by omega),ok (t-i) (by omega)])
  simp only [row,ok t (by omega),ok (t-1) (by omega),shape]

private theorem any_mem (l : List Nat) (f g : Nat→Bool) (same:∀i∈l,f i=g i) : l.any f=l.any g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [List.any_cons,same a (by simp),ih (fun i h=>same i (by simp [h]))]

private theorem test_congr (f g : Nat→Bool) (ok : ∀i,i<9→f i=g i) (test:Int→Bool) :
    minorTest f test=minorTest g test := by
  unfold minorTest
  apply any_mem;intro i hi
  apply any_mem;intro j hj
  apply any_mem;intro k hk
  have r (i :Nat) (h:i∈List.range 6):row f (3+i)=row g (3+i):=by
    apply row_congr;intro x hx;have :=List.mem_range.mp h;exact ok x (by omega)
  rw [r i hi,r j hj,r k hk]

theorem split_word (f : Nat→Bool) :
    (flat f || minorTest f awayTwo) && (flat f || shaped f || minorTest f atTwo) := by
  have fit : pack f 9<512:=pack_bound f 9
  let g:=bits (pack f 9)
  have same:=fun i (hi:i<9)=>pack_read f 9 i hi
  have eq1 : flat g=flat f:=by simp [flat,g,same]
  have eq2 : shaped g=shaped f:=by simp [shaped,g,same]
  have th:=nine ⟨_,fit⟩
  change (flat g || minorTest g awayTwo) && (flat g || shaped g || minorTest g atTwo) at th
  simpa only [eq1,eq2,test_congr g f same awayTwo,test_congr g f same atTwo] using th

theorem field_split_before (e : Eqn K) (nz : Nonzero e) (f : Nat→Bool) (fit : ∀n,n<9→eval e (lift f) n=0) :
    flat f=true ∨ ((2:K)=0 ∧ shaped f=true) := by
  have dec:=split_word f
  simp only [Bool.and_eq_true,Bool.or_eq_true] at dec
  by_cases fl:flat f=true
  · exact Or.inl fl
  right
  have d2:=dec.1.resolve_left fl
  have ch : (2:K)=0:=by
    apply Classical.byContradiction;intro ne
    have unt (d : Int) (h : awayTwo d=true) : (↑d:K)≠0 := by
      simp [awayTwo] at h;rcases h with ((h|h)|h)|h <;> subst d <;> grind
    rw [from_test_before e nz f fit awayTwo unt] at d2;contradiction
  refine ⟨ch,?_⟩
  rcases dec.2 with (h|h)|h
  · contradiction
  · exact h
  · have unt (d : Int) (hyp : atTwo d=true) : (↑d:K)≠0 := by
      have base: (0:K)≠1:=Lean.Grind.Field.zero_ne_one
      have eq : (3:K)=2+1:=by grind
      simp [atTwo] at hyp;rcases hyp with ((h|h)|h)|h <;> subst d <;> grind
    rw [from_test_before e nz f fit atTwo unt] at h;contradiction

theorem field_split (e : Eqn K) (nz : Nonzero e) (f : Nat→Bool) (fit : ∀n,eval e (lift f) n=0) :
    flat f=true ∨ ((2:K)=0 ∧ shaped f=true) :=
  field_split_before e nz f (fun n _=>fit n)

end QPrefix

namespace QRoots
open QSeries QPrefix
variable {K : Type} [Lean.Grind.Field K]

def initial (f : Nat→Bool) (n : Nat) : Bool := if n<3 then f n else f 3

theorem candidate_root (e : Eqn K) (f : Nat→Bool) (fit:∀n,n<5→eval e (lift f) n=0)
    (fl:flat f=true) : ∀n,eval e (lift (initial f)) n=0 := by
  let r:=initial f
  have ff : f 3=f 4 ∧ (f 3=false ∨ f 2=true):=by simpa [flat] using fl
  have f34:=ff.1
  have match_ (i :Nat) (hi:i<5) : r i=f i := by
    by_cases early:i<3
    · simp [r,initial,early]
    · rcases (show i=3 ∨ i=4 by omega) with rfl|rfl <;> simp [r,initial,f34]
  have same (n:Nat) (hn:n<5) : eval e (lift r) n=0 :=by
    have bit (k:Nat) (lo:k<5) : lift (K:=K) r k=lift f k:= by simp [lift,match_ _ lo]
    have product : mul (K:=K) (lift r) (lift r) n=mul (lift f) (lift f) n := by
      apply sum_eq;intro i lo;rw [bit i (by omega),bit (n-i) (by omega)]
    simpa only [eval,bit _ hn,bit (n-1) (by omega),product] using fit n hn
  have er : ∀n,eval e (lift r) n=0 :=by
    cases v:f 3 with
    | false=>apply finite_candidate e _ _ same
             intro i hi;simp [r,initial,lift,show ¬ i<3 by omega,v]
    | true=>
      have u:f 2=true:=by simpa [v] using ff.2
      apply constant_candidate e _ 1 _ same
      intro i hi;by_cases small:i<3
      · have id:i=2:=by omega
        subst i;simp [lift,r,initial,u]
      · simp [lift,r,initial,small,v]
  exact er

theorem flat_constant (e : Eqn K) (nz:Nonzero e) (f : Nat→Bool)
    (fit:∀n,eval e (lift f) n=0) (fl:flat f=true) :
    ∀n,3≤n → f n=f 3 := by
  let r:=initial f
  have er:=candidate_root e f (fun n _=>fit n) fl
  have rc (n : Nat) (hi:3≤n) : lift (K:=K) r n=lift f 3:=by simp [lift,r,initial,show ¬n<3 by omega]
  have fixed:=constant_of_root e nz (lift f) (lift r) fit er 3 (lift f 3) rc
  intro n hn
  have eq:=fixed n (by omega)
  change lift (K:=K) f n=lift f 3 at eq
  have nz01 : (0:K)≠1:=Lean.Grind.Field.zero_ne_one
  cases a:f n <;> cases b:f 3 <;> simp [lift,a,b] at * <;> grind

theorem frob (ch : (2:K)=0) (f : S K) (n : Nat) :
    mul f f n=(if n%2=0 then f (n/2)*f (n/2) else 0) := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih=>
    match n with
    | 0=>simp [mul,addUp];grind
    | 1=>simp [mul,addUp];grind
    | k+2=>
      have middle:=ih k (by omega) (fun i=>f (i+1))
      have form : mul f f (k+2)=f 0*f (k+2)+mul (fun i=>f (i+1)) (fun i=>f (i+1)) k+f (k+2)*f 0:=by
        unfold mul
        rw [sum_head];simp only [Nat.sub_zero]
        rw [show addUp (fun i=>f (i+1)*f (k+2-(i+1))) (k+2)=
          addUp (fun i=>f (i+1)*f (k+2-(i+1))) (k+1)+f (k+2)*f 0 by
            rw [addUp,show k+2-(k+1+1)=0 by omega]]
        have same:=sum_eq (fun i=>f (i+1)*f (k+2-(i+1))) (fun i=>f (i+1)*f (k-i+1)) (k+1)
          (fun i hi=>by rw [show k+2-(i+1)=k-i+1 by omega])
        rw [same];grind
      rw [form,middle,show (k+2)%2=k%2 by omega,show (k+2)/2=k/2+1 by omega]
      split <;> grind

/-- A nonconstant quadratic fitting a binary series is a characteristic-two
equation with exactly one of two recurrences after the free first two bits. -/
theorem recur_before (N : Nat) (enough : 5≤N) (e : Eqn K) (nz : Nonzero e) (f : Nat→Bool)
    (fit : ∀n,n<N→eval e (lift f) n=0) (ch : (2:K)=0) (sh : shaped f=true) :
    f 2=true ∧ ∀n,3≤n→n<N→
      f n = ((f 3 && f (n-1)) ^^ (decide (n%2=0) && f (n/2))) := by
  simp [shaped] at sh
  obtain ⟨f2,next⟩:=sh
  refine ⟨f2,?_⟩
  have eq (n : Nat) (hn:3≤n) (before:n<N) :
    e.b*lift f n+e.c*lift f (n-1)+e.a*(if n%2=0 then lift f (n/2)*lift f (n/2) else 0)=0 :=by
    have v:=fit n before
    simp only [eval,ite_eq_right (by omega:¬n≤2),ite_eq_left (by omega:0<n),frob ch] at v
    grind
  have a3:=eq 3 (by decide) (by omega)
  have a4:=eq 4 (by decide) (by omega)
  have bc : e.b=e.a ∧ e.c=(if f 3 then e.a else 0) :=by
    cases f3:f 3 <;> cases f4:f 4 <;> simp [lift,f2,f3,f4] at * <;> grind
  have an:e.a≠0:=by
    intro az
    have bz:e.b=0:=by rw [bc.1,az]
    have cz:e.c=0:=by simp [bc.2,az]
    have pz (t:Nat) (lo:t≤2) :e.p t=0:=by have w:=fit t (by omega);simp [eval,lo,bz,cz,az] at w;grind
    rcases nz with ⟨i,lo,ne⟩|be|ce|ae
    · exact ne (pz _ lo)
    all_goals contradiction
  have inv:=Lean.Grind.Field.mul_inv_cancel an
  have nz01:(0:K)≠1:=Lean.Grind.Field.zero_ne_one
  intro n hn before
  have line:=eq n hn before
  rw [bc.1,bc.2] at line
  by_cases even:n%2=0 <;> cases d:f 3 <;> cases now:f n <;> cases pr:f (n-1) <;> cases half:f (n/2) <;>
    simp [even,d,now,pr,half,lift] at * <;> grind

theorem recur (e : Eqn K) (nz : Nonzero e) (f : Nat→Bool)
    (fit : ∀n,eval e (lift f) n=0) (ch : (2:K)=0) (sh : shaped f=true) :
    f 2=true ∧ ∀n,3≤n→f n=((f 3 && f (n-1)) ^^ (decide (n%2=0) && f (n/2))) :=
  ⟨(recur_before 5 (by decide) e nz f (fun n _=>fit n) ch sh).1,fun n lo=>
    (recur_before (n+5) (by omega) e nz f (fun n _=>fit n) ch sh).2 n lo (by omega)⟩

end QRoots

namespace QWords

/-- Parity of the exponent of two, true for an even exponent. Values at
positive odd arguments form the leaves of the recursion. -/
def ruler (n : Nat) : Bool := if n<2 then true else if n%2=1 then true else !(ruler (n/2))
termination_by n
decreasing_by omega

theorem odd (m : Nat) : ruler (2*m+1)=true := by
  rw [ruler];split <;> simp [show (2*m+1)%2=1 by omega]

theorem even (m : Nat) (pos:0<m) : ruler (2*m)= !ruler m := by
  rw [ruler];simp [show ¬2*m<2 by omega,show 2*m/2=m by omega]

def doubled (n : Nat) := ruler (n/2)

def power (n : Nat) : Bool := if n<2 then decide (n=1) else decide (n%2=0) && power (n/2)
termination_by n
decreasing_by omega

theorem power_iff (n : Nat) : power n=true ↔ ∃i,n=2^i := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    rw [power]
    by_cases small:n<2
    · simp only [ite_eq_left small,decide_eq_true_eq]
      constructor
      · rintro rfl;exact ⟨0,rfl⟩
      · rintro ⟨i,rfl⟩;have:=Nat.two_pow_pos i;omega
    · rw [ite_eq_right small,Bool.and_eq_true,decide_eq_true_eq,ih (n/2) (by omega)]
      constructor
      · rintro ⟨h,i,hi⟩;exact ⟨i+1,by rw [Nat.pow_succ,←hi];omega⟩
      · rintro ⟨i,rfl⟩
        cases i with
        | zero=>simp at small
        | succ i=>rw [Nat.pow_succ];constructor;omega;exact ⟨i,by omega⟩

theorem twice_recur (n : Nat) (late:3≤n) : doubled n =
    (doubled (n-1) ^^ (decide (n%2=0) && doubled (n/2))) := by
  by_cases od:n%2=1
  · simp [doubled,show ¬n%2=0 by omega,show (n-1)/2=n/2 by omega]
  · let m:=n/2
    have id:n=2*m:=by dsimp [m];omega
    have pp:2≤m:=by omega
    have goal : ruler m=(ruler (m-1) ^^ ruler (m/2)):=by
      by_cases evenM:m%2=0
      · have one:m=2*(m/2):=by omega
        rw [show ruler m= !ruler (m/2) by simpa only [←one] using even (m/2) (by omega)]
        have two:m-1=2*(m/2-1)+1:=by omega
        rw [two,odd];cases ruler (m/2) <;> decide
      · have one:m=2*(m/2)+1:=by omega
        rw [show ruler m=true by simpa only [←one] using odd (m/2),show m-1=2*(m/2) by omega,even _ (by omega)]
        cases ruler (m/2) <;> decide
    simpa only [doubled,show (n-1)/2=m-1 by omega,show n/2=m by rfl,
      show n%2=0 by omega,decide_true,Bool.true_and] using goal

theorem sparse_recur (n : Nat) (late:3≤n) : power n=(decide (n%2=0) && power (n/2)) := by
  rw [power];simp [show ¬n<2 by omega]

theorem identify_before (N:Nat) (f : Nat→Bool) (two:f 2=true)
    (step:∀n,3≤n→n<N→f n=((f 3 && f (n-1)) ^^ (decide (n%2=0) && f (n/2)))) :
    ∀n,2≤n→n<N→f n=(if f 3 then doubled n else power n) := by
  intro n;induction n using Nat.strongRecOn with
  | ind n ih=>
    intro late under
    by_cases base:n=2
    · subst n;rw [two];cases f 3 <;> simp [doubled,ruler,power]
    · by_cases tie:n=3
      · subst n;cases f 3 <;> simp [doubled,ruler,power]
      · rw [step n (by omega) under,ih (n-1) (by omega) (by omega) (by omega),ih (n/2) (by omega) (by omega) (by omega)]
        cases v:f 3 <;> simp [sparse_recur n (by omega),twice_recur n (by omega)]

theorem identify (f : Nat→Bool) (two:f 2=true)
    (step:∀n,3≤n→f n=((f 3 && f (n-1)) ^^ (decide (n%2=0) && f (n/2)))) :
    ∀n,2≤n→f n=(if f 3 then doubled n else power n) :=
  fun n lo=>identify_before (n+1) f two (fun n hn _=>step n hn) n lo (by omega)

end QWords

namespace QContact
open QSeries QRoots QPrefix
variable {K : Type} [Lean.Grind.Field K]

/-- An integral-domain convolution with a given first nonzero term determines
the other factor one coefficient at a time, at finite precision. -/
theorem divide_prefix (f g : S K) (a N : Nat) (lead : f a≠0)
    (low : ∀i,i<a→f i=0) (zero : ∀n,n<N→mul f g n=0) :
    ∀j,a+j<N→g j=0 := by
  intro j;induction j using Nat.strongRecOn with
  | ind j ih=>
    intro high
    have z:=zero (a+j) high;unfold mul at z
    rw [sum_one _ _ a (by omega) (by
      intro i lo ne
      by_cases early:i<a
      · rw [low _ early];grind
      · rw [ih (a+j-i) (by omega) (by omega)];grind),show a+j-a=j by omega] at z
    have inv:=Lean.Grind.Field.mul_inv_cancel lead;grind

/-- If the first five bits have the rational shape, any nonzero quadratic
relation fitting N coefficients forces its first ceiling(N/2) bits. -/
theorem flat_contact (N : Nat) (enough:5≤N) (e : Eqn K) (nz:Nonzero e) (f : Nat→Bool)
    (fit:∀n,n<N→eval e (lift f) n=0) (fl:flat f=true) :
    ∀n,2*n<N → f n=initial f n := by
  let r:=initial f
  let delta:=fun i=>lift (K:=K) f i-lift r i
  let g:=fun i=>e.a*(lift f i+lift r i)+e.b*oneAt 0 i+e.c*oneAt 1 i
  have er:=candidate_root e f (fun i lo=>fit i (by omega)) fl
  have prod (n : Nat) (small:n<N) : mul delta g n=0 :=by
    rw [show mul delta g n=eval e (lift f) n-eval e (lift r) n by exact root_factor e _ _ _,fit n small,er];grind
  intro n hn
  apply Classical.byContradiction;intro neq
  have nz01:(0:K)≠1:=Lean.Grind.Field.zero_ne_one
  have witness : ∃i,i≤n ∧ delta i≠0 :=by
    refine ⟨n,by omega,?_⟩
    change lift (K:=K) f n-lift r n≠0
    change f n≠r n at neq
    cases c:f n <;> cases d:r n <;> simp [lift,c,d] at * <;> grind
  obtain ⟨a,⟨an,ne⟩,least_⟩:=least _ witness
  have first (i:Nat) (lo:i<a) :delta i=0:=by
    exact Classical.byContradiction (fun h=>least_ i lo ⟨by omega,h⟩)
  have zeros:=divide_prefix delta g a N ne first prod
  have early (i : Nat) (lo:i<4) : delta i=0:=by
    dsimp [delta,r,lift,initial]
    by_cases low:i<3
    · simp [low];grind
    · have id:i=3:=by omega
      subst i;simp;grind
  have high : 4≤a:=by exact Nat.le_of_not_gt (fun lo=>ne (early a lo))
  have both (i : Nat) (lo:3≤i) (bound:i≤a) :
      e.a*(lift f i+lift f 3)=0:=by
    have z:=zeros i (by omega)
    have rr:lift (K:=K) r i=lift f 3:=by simp [r,initial,lift,show ¬i<3 by omega]
    dsimp only [g] at z
    simp [oneAt,show i≠0 by omega,show i≠1 by omega,rr] at z;grind
  have az:e.a=0:=by
    apply Classical.byContradiction;intro no
    have inv:=Lean.Grind.Field.mul_inv_cancel no
    have za:=both a (by omega) (by omega);have z3:=both 3 (by omega) (by omega)
    have rc:lift (K:=K) r a=lift f 3:=by simp [r,initial,lift,show ¬a<3 by omega]
    dsimp [delta] at ne;grind
  have z0:=zeros 0 (by omega);have z1:=zeros 1 (by omega)
  have bz:e.b=0:=by simp [g,oneAt,az] at z0;grind
  have cz:e.c=0:=by simp [g,oneAt,az] at z1;grind
  have pz (i : Nat) (small:i≤2) : e.p i=0:=by
    have z:=fit i (by omega);simp [eval,small,az,bz,cz] at z;grind
  rcases nz with ⟨i,lo,bad⟩|be|ce|ae
  · exact bad (pz _ lo)
  all_goals contradiction

end QContact

namespace QPhysical
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
open QSeries QPrefix QRoots QWords

variable {K : Type} [Lean.Grind.Field K]

def column (i : Int) (S t : Nat) := cell (S+t) i

/-- All time origins at all fixed singleton sites. -/
theorem nowhere_flat (i : Int) (S : Nat) (e : Eqn K) (nz:Nonzero e)
    (fit:∀n,eval e (lift (column i S)) n=0) : flat (column i S)=false := by
  cases h:flat (column i S) with
  | false=>rfl
  | true=>
    exfalso
    have fixed:=flat_constant e nz _ fit h
    apply no_column_eventually_constant i
    refine ⟨S+3,column i S 3,fun t ht=>?_⟩
    have eq:=fixed (t-S) (by omega)
    simpa only [column,show S+(t-S)=t by omega] using eq

theorem no_odd_quadratic (i : Int) (S : Nat) (odd:(2:K)≠0) (e : Eqn K) (nz:Nonzero e) :
    ¬∀n,eval e (lift (column i S)) n=0 := by
  intro fits
  rcases field_split e nz _ fits with f|⟨ch,_⟩
  · rw [nowhere_flat i S e nz fits] at f;contradiction
  · contradiction

theorem shapes (i : Int) (S : Nat) (e : Eqn K) (nz:Nonzero e) (fit:∀n,eval e (lift (column i S)) n=0) :
    (2:K)=0 ∧ ∀n,2≤n→column i S n=(if column i S 3 then doubled n else power n) := by
  rcases field_split e nz _ fit with w|⟨ch,sh⟩
  · rw [nowhere_flat i S e nz fit] at w;contradiction
  have terms:=recur e nz _ fit ch sh
  exact ⟨ch,identify _ terms.1 terms.2⟩

theorem no_intermediate (j u : Nat) (lo:2^j<u) (hi:u<2^(j+1)) : power u=false := by
  cases eq:power u with
  | false=>rfl
  | true=>
    obtain ⟨a,rfl⟩:=(power_iff _).mp eq
    by_cases ab:a≤j
    · have :=Nat.pow_le_pow_right (by decide:0<2) ab;omega
    · have :=Nat.pow_le_pow_right (by decide:0<2) (show j+1≤a by omega);omega

end QPhysical

namespace Renewal

def window (u : Int → Bool) (a : Int) : Nat → List Bool
  | 0 => []
  | n+1 => u a :: window u (a+1) n

theorem window_snoc (u : Int → Bool) (a : Int) (n : Nat) :
    window u a (n+1) = window u a n ++ [u (a+n)] := by
  induction n generalizing a with
  | zero => simp [window]
  | succ n ih =>
    change u a :: window u (a+1) (n+1) = u a :: (window u (a+1) n ++ [u (a+(n+1 : Nat))])
    rw [ih (a+1)]
    have h : a+1+n = a + ((n+1 : Nat) : Int) := by omega
    rw [h]

/-- Invert one Rule 30 row from right to left, given its two outer right bits. -/
def recover (u v : Bool) : List Bool → List Bool
  | [] => [u,v]
  | y::ys =>
    match recover u v ys with
    | b::c::rest => xor y (b || c) :: b :: c :: rest
    | other => other

def Evolution (X : Nat → Int → Bool) : Prop :=
  ∀ t i, X (t+1) i = xor (X t (i-1)) (X t i || X t (i+1))

theorem recover_window (X : Nat → Int → Bool) (H : Evolution X)
    (a : Int) (t n : Nat) :
    recover (X t (a+n)) (X t (a+n+1)) (window (X (t+1)) (a+1) n) =
      window (X t) a (n+2) := by
  induction n generalizing a with
  | zero => simp [recover, window]
  | succ n ih =>
    have hx : a + ((n+1 : Nat) : Int) = a+1+n := by omega
    rw [window, recover, hx, ih (a+1)]
    simp only [window]
    rw [H, show a+1-1 = a by omega]
    cases X t a <;> cases (X t (a + 1) || X t (a + 1 + 1)) <;> rfl

def backOne (y : List Bool) : List (List Bool) :=
  [false,true].flatMap fun u => [false,true].filterMap fun v =>
    match recover u v y with
    | false::z => some z.dropLast
    | _ => none

theorem backOne_mem (X : Nat → Int → Bool) (H : Evolution X)
    (n t : Nat) (h0 : X t 0 = false) :
    window (X t) 1 n ∈ backOne (window (X (t+1)) 1 n) := by
  unfold backOne
  apply List.mem_flatMap.mpr
  refine ⟨X t (0+(n : Int)), ?_, ?_⟩
  · cases X t (0+(n : Int)) <;> simp
  apply List.mem_filterMap.mpr
  refine ⟨X t (0+(n : Int)+1), ?_, ?_⟩
  · cases X t (0+(n : Int)+1) <;> simp
  have hrec : recover (X t (0+(n : Int))) (X t (0+(n : Int)+1))
      (window (X (t+1)) 1 n) = window (X t) 0 (n+2) := by
    simpa using recover_window X H 0 t n
  rw [hrec, show window (X t) 0 (n+2) = X t 0 :: window (X t) 1 (n+1) by rfl, h0]
  change some (window (X t) 1 (n+1)).dropLast = some (window (X t) 1 n)
  rw [window_snoc (X t) 1 n, List.dropLast_concat]

def back (s : List (List Bool)) : Nat → List (List Bool)
  | 0 => s
  | n+1 => (back s n).flatMap backOne

theorem back_mem (X : Nat → Int → Bool) (H : Evolution X) (s : List (List Bool))
    (w n t : Nat) (hz : ∀ j, t ≤ j → j < t+n → X j 0=false)
    (hf : window (X (t+n)) 1 w ∈ s) :
    window (X t) 1 w ∈ back s n := by
  induction n generalizing t with
  | zero => simpa [back] using hf
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨window (X (t+1)) 1 w, ?_, backOne_mem X H w t (hz t (by omega) (by omega))⟩
    apply ih (t+1) (fun j lo hi => hz j (by omega) (by omega))
    simpa [show t+1+n=t+(n+1) by omega] using hf

def terminal : List (List Bool) :=
  [List.replicate 8 true ++ [true,true],
   List.replicate 8 true ++ [true,false],
   List.replicate 8 true ++ [false,true]]

-- The search generates 3, 8, 12, 48, 80, 108, 63, 84, and then zero paths.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem enumeration : back terminal 8 = [] := by rfl

/-- Two zero columns for n+1 ticks determine the n+2 right inputs. -/
theorem vacuumTriangle (X : Nat → Int → Bool) (H : Evolution X) (t n : Nat)
    (hv : ∀ j, j ≤ n → X (t+j) 0=false ∧ X (t+j) 1=false) :
    ∀ i : Nat, i ≤ n+1 → X t i = false := by
  induction n generalizing t with
  | zero =>
    intro i hi
    have h := hv 0 (by decide)
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;> simp_all
  | succ n ih =>
    have hnow := ih t fun j h => hv j (by omega)
    have hnext := ih (t+1) fun j h => by
      have he : t+1+j = t+(j+1) := by omega
      rw [he]
      exact hv (j+1) (by omega)
    intro i hi
    by_cases hp : i ≤ n+1
    · exact hnow i hp
    have he : i=n+2 := by omega
    subst i
    have rule := H t ((n+1 : Nat) : Int)
    rw [hnext (n+1) (by omega), hnow (n+1) (by omega),
      show ((n+1 : Nat):Int)-1 = (n : Int) by omega, hnow n (by omega),
      show ((n+1 : Nat):Int)+1 = ((n+2:Nat):Int) by omega] at rule
    simpa using rule.symm

/-- A white output interval at a black anchor forces the black input prefix,
with its last pair containing a black. -/
theorem black_prefix (X : Nat → Int → Bool) (H : Evolution X) (T R : Nat)
    (ha : X T 0 = true) (hwhite : ∀ i : Nat, i ≤ R → X (T+1) i = false) :
    (∀ i : Nat, i < R → X T i = true) ∧ (X T R || X T (R+1 : Nat)) = true := by
  have backwardEq (i : Nat) (hi : 0 < i) (hj : i ≤ R) :
      X T ((i-1 : Nat) : Int) = (X T i || X T (i+1 : Nat)) := by
    have eqn := H T (i : Int)
    rw [hwhite i hj] at eqn
    rw [show (i:Int)-1 = ((i-1 : Nat) : Int) by omega,
      show (i : Int)+1 = ((i+1 : Nat) : Int) by omega] at eqn
    have aux (p q : Bool) (h : false = xor p q) : p=q := by
      cases p <;> cases q <;> first | rfl | contradiction
    exact aux _ _ eqn
  have blackAt (i : Nat) (hi : i < R) : X T i = true := by
    induction i with
    | zero => exact ha
    | succ i ih =>
      have hprev := ih (by omega)
      have h1 := backwardEq (i+1) (by omega) (by omega)
      have h2 := backwardEq (i+2) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      rw [show i+2-1 =i+1 by omega] at h2
      change X T i = (X T (i+1 : Nat) || X T (i+2 : Nat)) at h1
      change X T (i+1 : Nat) = (X T (i+2 : Nat) || X T (i+3 : Nat)) at h2
      cases h : X T (i+1 : Nat) with
      | true => rfl
      | false =>
        have hnext : X T (i+2 : Nat) = true := by
          rw [hprev,h] at h1
          exact h1.symm
        rw [h,hnext] at h2
        exact h2
  refine ⟨blackAt, ?_⟩
  cases R with
  | zero => simp [ha]
  | succ R =>
    have hh := backwardEq (R+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hh
    rw [←hh]
    exact blackAt _ (by omega)

theorem window_constant (u : Int → Bool) (a : Int) (n : Nat) (v : Bool)
    (h : ∀ i : Nat, i<n → u (a+i)=v) : window u a n = List.replicate n v := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [window, List.replicate_succ]
    have first := h 0 (by omega)
    simp only [Int.natCast_zero, Int.add_zero] at first
    rw [first, ih (a+1)]
    intro i hi
    rw [show a+1+i=a+(i+1 : Nat) by omega]
    exact h (i+1) (by omega)

theorem physical_one_exclusion (X : Nat → Int → Bool) (H : Evolution X) (start : Nat)
    (past : ∀ t, start ≤ t → t < start+8 → X t 0=false)
    (anchor : X (start+8) 0=true)
    (future : ∀ j, j<9 → X (start+9+j) 0=false ∧ X (start+9+j) 1=false) : False := by
  have hw := vacuumTriangle X H (start+9) 8 (fun j hj => future j (by omega))
  have ⟨hp, hpair⟩ := black_prefix X H (start+8) 9 anchor (by
    intro i hi; exact hw i hi)
  have h8 : window (X (start+8)) 1 8 = List.replicate 8 true := by
    apply window_constant
    intro i hi
    rw [show (1 : Int)+i = ((i+1 : Nat):Int) by omega]
    exact hp (i+1) (by omega)
  have hw10 : window (X (start+8)) 1 10 = List.replicate 8 true ++
      [X (start+8) 9, X (start+8) 10] := by
    rw [window_snoc (X (start+8)) 1 9, window_snoc (X (start+8)) 1 8, h8]
    rfl
  have ht : window (X (start+8)) 1 10 ∈ terminal := by
    rw [hw10]
    change (X (start+8) 9 || X (start+8) 10)=true at hpair
    cases h1 : X (start+8) 9 <;> cases h2 : X (start+8) 10 <;>
      simp_all [terminal]
  have h := back_mem X H terminal 10 8 start past ht
  rw [enumeration] at h
  exact List.not_mem_nil h

open Rule30Jen Rule30Prize Rule30BlackRunErosion

def Consecutive (a b : Nat) : Prop :=
  a < b ∧ center a=true ∧ center b=true ∧ ∀t,a<t→t<b→center t=false

/-- A long preceding wait forces an early black eastern neighbor just
after the isolated hit. Erosion then shortens the next white interval. -/
theorem regular_or_cluster {a b c : Nat} (prev : Consecutive a b) (next : Consecutive b c) :
    5*(c+32)≤8*(b+32) ∨ b≤a+8 := by
  obtain ⟨ab,_,hb,past⟩ := prev
  obtain ⟨bc,_,_,future⟩ := next
  by_cases short : b≤a+8
  · exact Or.inr short
  left
  by_cases soon : c≤b+9
  · omega
  by_cases on : ∃ s,b+1≤s ∧ s≤b+9 ∧ cell s 1=true
  · obtain ⟨s,lo,hi,hr⟩ := on
    have cap := (white_run_le_erosion_div s (c-s) 0
      (fun i h=>future (s+i) (by omega) (by omega))
      (fun p l u=>by omega) hr).1 (by omega)
    omega
  exfalso
  apply physical_one_exclusion cell (fun _ _=>rfl) (b-8)
  · intro t lo hi
    exact past t (by omega) (by omega)
  · change center (b-8+8)=true
    simpa only [show b-8+8=b by omega] using hb
  · intro j hj
    refine ⟨future _ (by omega) (by omega),?_⟩
    cases bit : cell (b-8+9+j) 1 with
    | false => rfl
    | true => exact False.elim (on ⟨_,by omega,by omega,bit⟩)

end Renewal

namespace QWindow
open Ruliology.CellularAutomata Rule30Prize Rule30CenterRuns
open QSeries QPrefix QRoots QWords QContact QPhysical

/-- A finite window already contains three forbidden successive alleged dyadic
visits. The scale q is the first power of two above (3S+96)/4. -/
theorem no_sparse_window (S N : Nat) (long:6*S+193≤N) :
    ¬∀n,2≤n→n<N→center (S+n)=power n := by
  intro law
  let H:=(3*S+96)/4
  let j:=H.log2+1
  let q:=2^j
  have pos:0<H:=by dsimp [H];omega
  have low:H<q:=(Nat.log2_lt (by omega: H≠0)).mp (Nat.lt_succ_self _)
  have up:q≤2*H:=by
    have small:=Nat.log2_self_le (by omega:H≠0)
    dsimp [q,j];rw [Nat.pow_succ];omega
  have inside:4*q<N:=by dsimp [H] at up;omega
  have q8:8<q:=by dsimp [H] at low;omega
  have twice:2^(j+1)=2*q:=by dsimp [q];rw [Nat.pow_succ];omega
  have four:2^(j+1+1)=4*q:=by rw [Nat.pow_succ,twice];omega
  have gap (i : Nat) (hi:2≤2^i) (end_:2^(i+1)<N) : Renewal.Consecutive (S+2^i) (S+2^(i+1)) := by
    have next:2^i<2^(i+1):=by rw [Nat.pow_succ];omega
    have black (k:Nat) (small:2≤2^k) (valid:2^k<N) : center (S+2^k)=true:=by
      rw [law _ small valid];exact (power_iff _).mpr ⟨_,rfl⟩
    refine ⟨by omega,black _ hi (by omega),black _ (by omega) end_,fun t lo bound=>?_⟩
    rw [show t=S+(t-S) by omega,law (t-S) (by omega) (by omega)]
    exact no_intermediate i _ (by omega) (by omega)
  have a:=gap j (by change 2≤q;omega) (by rw [twice];omega)
  have b:=gap (j+1) (by rw [twice];omega) (by rw [four];omega)
  have ban:=Renewal.regular_or_cluster a b
  rw [four,twice] at ban
  change 5*(S+4*q+32)≤8*(S+2*q+32) ∨ S+2*q≤S+q+8 at ban
  dsimp [H] at low;omega

variable {K : Type} [Lean.Grind.Field K]

/-- All finite windows of length at least 6S+193. The field may be chosen
independently for each onset and horizon. -/
theorem window_shape (S N : Nat) (long:6*S+193≤N) (e : Eqn K) (nz:Nonzero e)
    (fit:∀n,n<N→eval e (lift (fun t=>center (S+t))) n=0) :
    (2:K)=0 ∧ ∀n,2≤n→n<N→center (S+n)=doubled n := by
  let f:=fun t=>center (S+t)
  have before:=field_split_before e nz f (fun n hn=>fit n (by omega))
  rcases before with fl|⟨ch,sh⟩
  · exfalso
    have agree:=flat_contact N (by omega) e nz f fit fl
    have all_ (i : Nat) (small:i<S+4) : center ((S+3)+i)=f 3 := by
      have obs:=agree (3+i) (by omega)
      simpa only [f,initial,ite_eq_right (by omega:¬3+i<3),Nat.add_assoc] using obs
    cases col:f 3
    · have z:=white_run_le' (S+3) (S+4) (by omega) (fun i hi=>(all_ i hi).trans col);omega
    · have z:=black_run_le (S+3) (S+4) (by omega) (fun i hi=>(all_ i hi).trans col);omega
  · have step:=recur_before N (by omega) e nz f fit ch sh
    have model:=identify_before N f step.1 step.2
    cases bit:f 3
    · exfalso;apply no_sparse_window S N long;intro n lo hi
      change f n=power n;simpa only [bit,Bool.false_eq_true,↓reduceIte] using model n lo hi
    · refine ⟨ch,?_⟩;intro n lo hi;change f n=doubled n
      simpa only [bit,↓reduceIte] using model n lo hi

theorem center_quadratic (S : Nat) (e : Eqn K) (nz:Nonzero e)
    (fit:∀n,eval e (lift (fun t=>center (S+t))) n=0) :
    (2:K)=0 ∧ ∀n,2≤n→center (S+n)=doubled n := by
  refine ⟨(window_shape S (6*S+193) (by omega) e nz (fun n _=>fit n)).1,?_⟩
  exact fun n hn=>(window_shape S (6*S+193+n) (by omega) e nz (fun i _=>fit i)).2 n hn (by omega)

/-- The putative template disagrees with its shift within p+1 relative ages.
For p>1 the witness is p or p−1. -/
theorem first_mismatch (p : Nat) (pos:0<p) :
    ∃n,2≤n ∧ n≤max p 3 ∧ doubled n≠doubled (n+p) := by
  by_cases one:p=1
  · subst p;exact ⟨3,by decide,by decide,by simp [doubled,ruler]⟩
  have big:0<p/2:=by omega
  let m:=p/2
  by_cases ev:p%2=0
  · have id:p=2*m:=by dsimp [m];omega
    refine ⟨p,by omega,by omega,?_⟩
    simp only [doubled,show (p+p)/2=p by omega]
    rw [show ruler p= !ruler (p/2) by simpa only [←id] using even m big]
    cases ruler (p/2) <;> decide
  · refine ⟨p-1,by omega,by omega,?_⟩
    have one:(p-1)/2=m:=by dsimp [m];omega
    have two:(p-1+p)/2=2*m:=by dsimp [m];omega
    rw [doubled,doubled,one,two,even _ big];cases ruler m <;> decide

/-- Two independently fitted windows, even over different fields and with
different horizons, force a fourfold spacing of their starting ages. -/
theorem spaced {K' : Type} [Lean.Grind.Field K'] (S U N M : Nat) (order:S<U)
    (first:6*S+193≤N) (second:6*U+193≤M)
    (e : Eqn K) (nz:Nonzero e) (f : Eqn K') (nz':Nonzero f)
    (c:∀n,n<N→eval e (lift (fun t=>center (S+t))) n=0)
    (r:∀n,n<M→eval f (lift (fun t=>center (U+t))) n=0) : 4*S+97≤U := by
  apply Classical.byContradiction;intro early
  let p:=U-S
  have pos:0<p:=by dsimp [p];omega
  obtain ⟨n,atLeast,bound,differ⟩:=first_mismatch p pos
  have high : n+p<N:=by dsimp [p] at *;omega
  have low : n<M:=by dsimp [p] at *;omega
  have a:=(window_shape S N first e nz c).2 (n+p) (by omega) high
  have b:=(window_shape U M second f nz' r).2 n atLeast low
  apply differ
  rw [←b,←a];dsimp [p];congr 1;omega

end QWindow

namespace QPrizes
open Ruliology.CellularAutomata Rule30Prize Rule30Jen
open QWords QWindow QSeries QPhysical

def plusOne (n : Nat) := ruler (n+1)
def base (n : Nat) := plusOne (n/2)

theorem ruler_mismatch (p T : Nat) (pos:0<p) : ∃n,T≤n ∧ ruler (n+p)≠ruler n := by
  induction p using Nat.strongRecOn generalizing T with
  | ind p ih=>
    by_cases ev:p%2=0
    · obtain ⟨n,lo,ne⟩:=ih (p/2) (by omega) (T+1) (by omega)
      refine ⟨2*n,by omega,?_⟩
      rw [show 2*n+p=2*(n+p/2) by omega,even _ (by omega),even _ (by omega)]
      simpa using ne
    · let m:=2*T+1
      have oddm:ruler m=true:=odd T
      have shifted:ruler (2*m+p)=true:=by rw [show 2*m+p=2*(m+p/2)+1 by omega];exact odd _
      refine ⟨2*m,by dsimp [m];omega,?_⟩
      rw [shifted,even _ (by dsimp [m];omega),oddm];decide

theorem aperiodic_of_doubled (f : Nat→Bool) (S:Nat) (fits:∀n,2≤n→f (S+n)=doubled n) :
    ¬EventuallyPeriodic f := by
  rintro ⟨T,p,pos,per⟩
  obtain ⟨n,late,diff⟩:=ruler_mismatch p (T+1) pos
  have a:=per (S+2*n) (by omega);have b:=per (S+2*n+p) (by omega)
  have eq:=b.trans a
  rw [show S+2*n+p+p=S+2*(n+p) by omega,fits _ (by omega),fits _ (by omega)] at eq
  simp [doubled] at eq
  exact diff eq

def count (f : Nat→Bool) : Nat→Nat
  | 0=>0
  | n+1=>count f n+(f n).toNat

theorem double_count (f : Nat→Bool) (n : Nat) :
    count f (2*n)=count (fun i=>f (2*i)) n+count (fun i=>f (2*i+1)) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [show 2*(n+1)=2*n+1+1 by omega,count,count,ih,count,count];omega

theorem count_not (f : Nat→Bool) (n : Nat) : count (fun i=> !f i) n + count f n=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [count,count];cases f n <;> simp <;> omega

theorem count_true (n : Nat) : count (fun _=>true) n=n := by induction n with
  | zero=>rfl
  | succ n ih=>simp [count,ih]

theorem plus_double (n : Nat) : count plusOne (2*n)+count plusOne n=2*n := by
  rw [double_count]
  have eq0 : (fun i=>plusOne (2*i))=fun _=>true:=funext odd
  have eq1 : (fun i=>plusOne (2*i+1))=fun i=> !plusOne i:=by
    funext i;unfold plusOne;rw [show 2*i+1+1=2*(i+1) by omega,even _ (by omega)]
  rw [eq0,eq1,count_true];have :=count_not plusOne n;omega

theorem quartic_count (k : Nat) : 3*count plusOne (4^k) = 2*4^k+1 := by
  induction k with
  | zero=>simp [Nat.pow_zero,count,plusOne,ruler]
  | succ k ih=>
    have a:=plus_double (4^k);have b:=plus_double (2*4^k)
    rw [Nat.pow_succ]
    rw [show 2*(2*4^k)=4^k*4 by omega] at b;omega

theorem base_count (n : Nat) : count base (2*n)=2*count plusOne n := by
  rw [double_count]
  have e0 : (fun i=>base (2*i))=plusOne:=by funext;simp [base]
  have e1 : (fun i=>base (2*i+1))=plusOne:=by funext i;unfold base;rw [show (2*i+1)/2=i by omega]
  rw [e0,e1];omega

theorem translated (f g : Nat→Bool) (s n : Nat) (law:∀t,f (s+t)=g t) :
    count f (s+n)=count f s+count g n := by
  induction n with
  | zero=>simp [count]
  | succ n ih=>rw [←Nat.add_assoc,count,ih,law,count];omega

theorem black_is_count (n : Nat) : blackCount n=count center n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [blackCount,List.range_succ,List.filter_append,List.length_append,←blackCount,ih,count]
    cases h:center n <;> simp [h]

theorem quartic_center (S k : Nat) (law:∀n,2≤n→center (S+n)=doubled n) :
    3*blackCount (S+2+2*4^k)=3*blackCount (S+2)+4*4^k+2 := by
  have paired (t : Nat) : center (S+2+t)=base t:=by
    rw [show S+2+t=S+(t+2) by omega,law _ (by omega)];unfold doubled base plusOne
    rw [show (t+2)/2=t/2+1 by omega]
  rw [black_is_count,translated center base (S+2) _ paired,base_count,black_is_count]
  have bound:=quartic_count k;omega

theorem unbalanced_of_doubled (S : Nat) (law:∀n,2≤n→center (S+n)=doubled n) : ¬Problem2 := by
  intro bal
  obtain ⟨T,enough⟩:=bal 4 (by decide)
  let k:=10*(T+S+10)
  let N:=4^k
  have lower:k<N := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide:2≤4) _)
  let t:=S+2+2*N
  have big:T≤t:=by dsimp [t,N,k] at *;omega
  have hi:=enough t big
  have exact_:=quartic_center S k law
  change 3*blackCount t=3*blackCount (S+2)+4*N+2 at exact_
  have bound : t < 4*(2*(blackCount t:Int)-(t:Int)) := by dsimp [t,k] at *;omega
  have plus : 0≤2*(blackCount t:Int)-(t:Int) :=by omega
  have cast :=Int.natAbs_of_nonneg plus
  omega

variable {K : Type} [Lean.Grind.Field K]

theorem prize_consequences (S : Nat) (e : Eqn K) (nz:Nonzero e)
    (fit:∀n,eval e (lift (fun t=>center (S+t))) n=0) :
    Problem1 ∧ ¬Problem2 := by
  have c:=(center_quadratic S e nz fit).2
  exact ⟨aperiodic_of_doubled _ S c,unbalanced_of_doubled S c⟩

end QPrizes

namespace ReturnDeficit
open Ruliology.CellularAutomata Rule30Diagonals Rule30CenterRuns Rule30LeftUnbounded Rule30Prize

/-- A white-run starting row has at most one same-parity drop from black to white. -/
theorem unique_drop (k m : Nat) (b : preRow k m=true) (w : preRow (k+2) m=false) : k=m+1 := by
  have b' := preRow_eq_true b
  have w' := preRow_eq_false w
  omega
end ReturnDeficit


namespace AnyColumnSparse
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30CenterRuns Rule30LeftUnbounded

/-- Throughout a white run the right neighbor can change only from white to black. -/
private theorem right_phase (i : Int) (T L : Nat) (run : ∀u,u<L→cell (T+u) i=false) :
    ∃ m, ∀ u,u<L→cell (T+u) (i+1)=decide (m≤u) := by
  let good := fun u : Nat => u<L ∧ cell (T+u) (i+1)=true
  by_cases some : ∃u, good u
  · have pick : ∀v, good v → ∃m, good m ∧ ∀u,u<m→¬good u := by
      intro v
      induction v using Nat.strongRecOn with
      | ind v ih =>
        intro hv
        by_cases lower : ∃u,u<v ∧ good u
        · obtain ⟨u,lt,hu⟩ := lower
          exact ih u lt hu
        · exact ⟨v,hv,fun u h hu => lower ⟨u,h,hu⟩⟩
    obtain ⟨v,hv⟩ := some
    obtain ⟨m,hm,minimal⟩ := pick v hv
    have keep : ∀ u, m≤u → u<L → cell (T+u) (i+1)=true := by
      intro u
      induction u with
      | zero =>
        intro bound _
        have : m=0 := by omega
        simpa [this] using hm.2
      | succ u ih =>
        intro lower bound
        by_cases le : m≤u
        · have old := ih le (by omega)
          change rule (cell (T+u) ((i+1)-1)) (cell (T+u) (i+1)) _=true
          rw [show i+1-1=i by omega, run u (by omega), old]
          rfl
        · have eq : m=u+1 := by omega
          simpa [eq] using hm.2
    refine ⟨m,?_⟩
    intro u h
    by_cases le : m≤u
    · rw [decide_eq_true le]
      exact keep u le h
    · rw [decide_eq_false le]
      cases eq : cell (T+u) (i+1) with
      | false => rfl
      | true => exact False.elim (minimal u (by omega) ⟨h,eq⟩)
  · refine ⟨L,?_⟩
    intro u h
    rw [decide_eq_false (by omega)]
    cases eq : cell (T+u) (i+1) with
    | false => rfl
    | true => exact False.elim (some ⟨u,h,eq⟩)

/-- The forced left row has the same single transition at every observation site. -/
theorem row_at_start (i : Int) (T L : Nat) (run : ∀u,u<L→cell (T+u) i=false) :
    ∃m, ∀k,k<L→cell T (i-(k:Int))=preRow k m := by
  obtain ⟨m,right⟩ := right_phase i T L run
  have triangle : ∀ k u,u+k<L → cell (T+u) (i-(k:Int))=preRow k (m-u) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u small
      cases k with
      | zero => simpa [preRow] using run u (by omega)
      | succ k =>
        have left := cell_left (T+u) (i-k)
        rw [show i-(k:Int)-1=i-((k+1:Nat):Int) by omega] at left
        rw [left,show T+u+1=T+(u+1) by omega,ih k (by omega) (u+1) (by omega),
          ih k (by omega) u (by omega)]
        cases k with
        | zero =>
          rw [show i-((0:Nat):Int)+1=i+1 by omega]
          rw [right u (by omega)]
          by_cases h : m≤u
          · simp [preRow,h,show m-u=0 by omega]
          · simp [preRow,h,show ¬m-u<1 by omega]
        | succ a =>
          rw [show i-((a+1:Nat):Int)+1=i-(a:Int) by omega,ih a (by omega) u (by omega),
            show m-(u+1)=m-u-1 by omega]
          exact (preRow_step a (m-u)).symm
  exact ⟨m,fun k hk => by simpa using triangle k 0 (by omega)⟩

private theorem pin (i : Int) (T L m r : Nat) (lo : (r:Int)+2≤(T:Int)+i)
    (hi : (T:Int)+i-r < (L:Int)) (phase : ∀k,k<L→cell T (i-(k:Int))=preRow k m)
    (w : D r T=false) (b : D (r+2) T=true) : (T:Int)+i-r-2=(m:Int)+1 := by
  let k := ((T:Int)+i-r-2).toNat
  have eq : (k:Int)=(T:Int)+i-r-2 := by dsimp [k];omega
  have a := phase k (by omega)
  have h := phase (k+2) (by omega)
  change cell T ((r:Int)-T)=false at w
  change cell T (((r+2:Nat):Int)-T)=true at b
  rw [show i-(k:Int)=((r+2:Nat):Int)-T by omega,b] at a
  rw [show i-((k+2:Nat):Int)=(r:Int)-T by omega,w] at h
  have := ReturnDeficit.unique_drop k m a.symm h.symm
  omega

/-- Every fixed column eventually saves every fixed additive amount on its white-run bound. -/
theorem white_deficit (i : Int) (C : Nat) : ∃ N, ∀ T L, N≤T →
    (∀u,u<L→cell (T+u) i=false) → L+C<T := by
  obtain ⟨r,cr,wr⟩:=D_infinitely_many_white (C+i.natAbs)
  obtain ⟨s,rs,ws⟩:=D_infinitely_many_white r
  obtain ⟨rb,br⟩:=D_black_after_white wr
  obtain ⟨sb,bs⟩:=D_black_after_white ws
  obtain ⟨rw_,fr⟩:=wr
  obtain ⟨sw,fs⟩:=ws
  have hpos : i≤(i.natAbs:Int) := Int.le_natAbs
  have hneg : -i≤(i.natAbs:Int) := by simpa using (Int.le_natAbs (a:=-i))
  refine ⟨s+2+i.natAbs+rb+sb+rw_+sw,?_⟩
  intro T L late run
  apply Classical.byContradiction;intro bad
  obtain ⟨m,phase⟩:=row_at_start i T L run
  have a:=pin i T L m r (by omega) (by omega) phase (fr T (by omega)) (br T (by omega))
  have b:=pin i T L m s (by omega) (by omega) phase (fs T (by omega)) (bs T (by omega))
  omega

theorem black_before_double (i : Int) (C : Nat) :
    ∃ N,∀ T,N≤T→∃ t,T≤t ∧ t+C<2*T ∧ cell t i=true := by
  obtain ⟨N,deficit⟩:=white_deficit i C
  refine ⟨N+C,?_⟩
  intro T late
  apply Classical.byContradiction;intro bad
  have run : ∀j,j<T-C→cell (T+j) i=false := by
    intro j small;cases h:cell (T+j) i with
    | false=>rfl
    | true=>exact False.elim (bad ⟨T+j,by omega,by omega,h⟩)
  have :=deficit T (T-C) (by omega) run
  omega

/-- Every late dyadic gap contains a physical black site, even after trimming or translating
both endpoints by arbitrary fixed signed offsets. -/
theorem black_between_shifted_powers (i a b : Int) : ∃K, ∀k,K≤k → ∃t : Nat,
    ((2^k:Nat):Int)+a < t ∧ (t:Int) < ((2^(k+1):Nat):Int)+b ∧ cell t i=true := by
  obtain ⟨N,hit⟩ := black_before_double i (2*a.natAbs+b.natAbs+2)
  refine ⟨N+a.natAbs+1,?_⟩
  intro k hk
  let T := (((2^k:Nat):Int)+a+1).toNat
  have pow := Nat.lt_two_pow_self (n:=k)
  have ha : a≤(a.natAbs:Int) := Int.le_natAbs
  have na : -a≤(a.natAbs:Int) := by simpa using (Int.le_natAbs (a:=-a))
  have nb : -b≤(b.natAbs:Int) := by simpa using (Int.le_natAbs (a:=-b))
  have pos : (0:Int) ≤ ((2^k:Nat):Int)+a+1 := by omega
  have hT : (T:Int) = ((2^k:Nat):Int)+a+1 := Int.toNat_of_nonneg pos
  obtain ⟨u,lo,hi,bit⟩ := hit T (by omega)
  refine ⟨u,by omega,?_,bit⟩
  rw [Nat.pow_succ]
  omega

/-- The black support of any one stationary column escapes every fixed-radius union of
neighborhoods of translated powers of two, after every prescribed onset. -/
theorem outside_power_tubes (i s : Int) (B N : Nat) : ∃t, N≤t ∧ cell t i=true ∧
    ∀j : Nat, ((2^j:Nat):Int)+s+B < t ∨ (t:Int)+B < ((2^j:Nat):Int)+s := by
  obtain ⟨K,hit⟩ := black_between_shifted_powers i (s+B) (s-B)
  let k := K+N+s.natAbs
  have pow := Nat.lt_two_pow_self (n:=k)
  have ns : -s≤(s.natAbs:Int) := by simpa using (Int.le_natAbs (a:=-s))
  obtain ⟨t,lo,hi,black⟩ := hit k (by dsimp [k];omega)
  have size : N+s.natAbs≤k := by dsimp [k];omega
  refine ⟨t,by omega,black,?_⟩
  intro j
  by_cases small : j≤k
  · left
    have := Nat.pow_le_pow_right (n:=2) (by decide) small
    omega
  · right
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤j by omega)
    omega

end AnyColumnSparse

open Rule30Jen Rule30Prize QSeries QWords QPhysical QWindow QRoots


def Trace (i : Int) (S : Nat) := ∀n≥2,cell (S+n) i=doubled n

theorem only_doubled {K : Type} [Lean.Grind.Field K] (i : Int) (S : Nat) (e : Eqn K)
    (ne : Nonzero e) (fit : ∀n,eval e (lift (column i S)) n=0) : Trace i S := by
  have sh:=(shapes i S e ne fit).2
  cases h:column i S 3 with
  | true => exact fun n hn=>by change column i S n=doubled n;simpa only [h,↓reduceIte] using sh n hn
  | false =>
    obtain ⟨t,late,on,away⟩:=AnyColumnSparse.outside_power_tubes i (S:Int) 0 (S+2)
    let u:=t-S
    have eq:S+u=t:=by dsimp [u];omega
    have phys:column i S u=true:=by unfold column;rw [eq,on]
    have pow : power u=true:=by simpa [h,phys] using (sh u (by dsimp [u];omega)).symm
    obtain ⟨k,hk⟩:=(power_iff u).mp pow
    rcases away k with l|r <;> omega


variable {K : Type} [Lean.Grind.Field K]

/-- The polynomial y² + (1+z)y corrected by its first three coefficients
gives the reverse implication, even if the first two bits are arbitrary. -/
theorem doubled_fits (ch : (2:K)=0) (f : Nat → Bool) (h : ∀n, 2≤n → f n=doubled n) :
    ∃ e : Eqn K, Nonzero e ∧ ∀n, eval e (lift f) n=0 := by
  let g : Nat → K := lift f
  let c := fun n => -(g n + (if 0<n then g (n-1) else 0) + mul g g n)
  refine ⟨⟨c,1,1,1⟩, Or.inr (Or.inl (Ne.symm Lean.Grind.Field.zero_ne_one)), ?_⟩
  intro n
  by_cases low : n ≤ 2
  · simp only [eval, ite_eq_left low, c, g]
    grind
  have step : f n = (f (n-1) ^^ (decide (n%2=0) && f (n/2))) := by
    rw [h n (by omega), twice_recur n (by omega), h (n-1) (by omega)]
    by_cases ev : n%2=0
    · rw [h (n/2) (by omega)]
    · simp [ev]
  simp only [eval,ite_eq_right low, ite_eq_left (show 0<n by omega), frob ch]
  by_cases ev : n%2=0 <;> cases p : f (n-1) <;> cases q : f (n/2) <;>
    simp [lift,step,ev,p,q] <;> grind

/-- Complete classification at each stationary site for the singleton.
No claim of the actual occurrence of the exceptional tail is made. -/
theorem quadratic_iff (K : Type) [Lean.Grind.Field K] (i : Int) (S : Nat) :
    (∃ e : Eqn K, Nonzero e ∧ ∀n, eval e (lift (column i S)) n=0) ↔
      (2:K)=0 ∧ Trace i S := by
  constructor
  · rintro ⟨e,ne,fit⟩
    exact ⟨(shapes i S e ne fit).1,only_doubled i S e ne fit⟩
  · rintro ⟨ch,word⟩
    exact doubled_fits ch (column i S) word

private theorem no_shift {i : Int} {S U : Nat} (order : S<U)
    (a : Trace i S) (b : Trace i U) : False := by
  obtain ⟨n,lo,_,ne⟩ := first_mismatch (U-S) (by omega)
  apply ne
  rw [←b n lo,←a (n+(U-S)) (by omega),show S+(n+(U-S))=U+n by omega]

/-- Different fields and nonzero equations still give the same start
if both describe the entire future of this column. -/
theorem unique_start {F : Type} [Lean.Grind.Field F] (i : Int) (S U : Nat)
    (e : Eqn K) (ne : Nonzero e) (d : Eqn F) (nd : Nonzero d)
    (a : ∀n,eval e (lift (column i S)) n=0)
    (b : ∀n,eval d (lift (column i U)) n=0) : S=U := by
  have x := only_doubled i S e ne a
  have y := only_doubled i U d nd b
  rcases Nat.lt_trichotomy S U with l|eq|r
  · exact False.elim (no_shift l x y)
  · exact eq
  · exact False.elim (no_shift r y x)

end Ruliology.CellularAutomata.Rule30QuadraticTails
