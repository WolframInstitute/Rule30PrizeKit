module

public import Ruliology.CellularAutomata.Rule30BinaryLimits
public import Ruliology.CellularAutomata.Rule30EtherTiles
public import Ruliology.CellularAutomata.Rule30InverseSpatialPeriod
public import Ruliology.CellularAutomata.Rule30FiniteRoots

/-!
# Block returns on the repeating 0001 background

If a pair of distinct words admits the background and its free concatenations
are closed under any positive number of Rule 30 ticks, the word length divides
a power of two. We extract arbitrarily deep periodic ancestors inside the code
from a returning eastern suffix of a single disturbance. The ancestor bound in
`Rule30InverseSpatialPeriod` gives dyadic spatial periods. An off-grid period forces a two-word
tiling to repeat in at most two blocks.

No conclusion about the singleton center.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherReturns

open Rule30BinaryLimits (limit_prefix)
open Rule30EtherTiles
open Rule30Realization (evol)
open Rule30FiniteRoots (evol_add translate evol_translate)
open Rule30InverseSpatialPeriod (Period period_ancestor)

def move (t : Nat) (x : Row) : Row := fun i => evol x t (i+t)
def Closed (N : Nat) (w : Words) (g : Int) (t : Nat) : Prop :=
  ∀ x, Tiled N w g x → Tiled N w g (evol x t)

variable {x y : Row} {N s t : Nat} {c g r : Int} {w : Words}

private theorem move_eq_translate (t : Nat) (z : Row) :
    move t z = translate (-(t:Int)) (evol z t) := by
  funext i
  simp only [move,translate,Int.sub_neg]

private theorem plus (a b : Nat) (z : Row) :
    move b (move a z) = move (a+b) z := by
  rw [move_eq_translate b,move_eq_translate a]
  rw [evol_translate,evol_add]
  funext i
  simp only [translate,Int.sub_neg,move,show i+b+a = i+↑(a+b : Nat) by omega]

private theorem move_slide (a : Int) (z : Row) (n : Nat) :
    move n (translate (-a) z) = translate (-a) (move n z) := by
  funext i
  simp only [move,evol_translate]
  simp only [translate,Int.sub_neg,move,show i+n+a = i+a+n by omega]

private theorem shift_grid (u : Tiled N w g x) {a : Int} (ha : (N:Int) ∣ a) :
    Tiled N w g (translate (-a) x) := by
  intro b hb
  obtain ⟨v,hv⟩ := u (b+a) (by rw [show b+a-g=b-g+a by omega]; exact Int.dvd_add hb ha)
  exact ⟨v,fun i hi hj => by simp only [translate,Int.sub_neg]; rw [show b+i+a=b+a+i by omega]; exact hv i hi hj⟩

private theorem shift_ref (a c : Int) (ha : 4 ∣ a) : translate (-a) (ether c) = ether c := by
  funext i
  obtain ⟨b,hb⟩ := ha
  simp only [translate,Int.sub_neg,ether,show (i+a-c)%4=(i-c)%4 by omega]

private theorem eight (c : Int) : move 8 (ether c) = ether c := by
  have h := shift (shift (shift (shift (t:=0) (x:=ether c) (c:=c) rfl)))
  funext i
  unfold move
  rw [h]
  simp only [ether,show (i+↑(8:Nat)-(c-1-1-1-1))%4=(i-c)%4 by omega]

private theorem zero (z : Row) : move 0 z = z := by funext i; simp [move,evol]

private theorem fix_mul (h : move s x = x) (k : Nat) : move (k*s) x = x := by
  induction k with
  | zero => rw [Nat.zero_mul,zero]
  | succ k ih => rw [Nat.succ_mul,← plus,ih,h]

private theorem block_mul (h : ∀ z, Tiled N w g z → Tiled N w g (move s z))
    (u : Tiled N w g x) (k : Nat) : Tiled N w g (move (k*s) x) := by
  induction k with
  | zero => rw [Nat.zero_mul,zero]; exact u
  | succ k ih => rw [Nat.succ_mul,← plus]; exact h _ ih

private theorem cone (b : Int) (n : Nat) (h : ∀ i : Int, b ≤ i → i ≤ b+2*n → x i = y i) :
    move n x b = move n y b := by
  suffices ∀ (a : Int) (k : Nat), b ≤ a-k → a+k ≤ b+2*n → evol x k a = evol y k a from
    this (b+n) n (by omega) (by omega)
  intro a k
  induction k generalizing a with
  | zero => intro u v; exact h a (by omega) (by omega)
  | succ k ih =>
    intro u v
    rw [evol,evol,ih (a-1) (by omega) (by omega),ih a (by omega) (by omega),
      ih (a+1) (by omega) (by omega)]

private theorem suffix (h : ∀ i > r, x i = y i) (n : Nat) :
    ∀ i > r, move n x i = move n y i :=
  fun i hi => cone i n (fun j hj _ => h j (by omega))

private theorem twice (h : ∀ i > r, move t x i = x i) :
    ∀ i > r-1, move (2*t) x i = x i := by
  intro i hi
  rw [Nat.two_mul,← plus]
  by_cases e : x i = move t x i
  · exact cone i t (x:=move t x) (y:=x)
      (fun j hj _ => by by_cases p : i = j; exact p ▸ e.symm; exact h j (by omega)) |>.trans e.symm
  have d : Last x (move t x) i := ⟨e,fun j hj => (h j (by omega)).symm⟩
  have ne : move t x i ≠ move t (move t x) i := (east d t).1
  revert e ne
  generalize x i = a, move t x i = b, move t (move t x) i = d'
  cases a <;> cases b <;> cases d' <;> decide

/-- Every interval beside an intact eastern tail returns at dyadic multiples
of any time step fixing the reference in the moving frame. -/
theorem suffix_return (h : ∀ i > r, x i = y i) (f : move s y = y) (k : Nat) :
    ∀ i > r-k, move (2^k*s) x i = x i := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Int.ofNat_zero,Int.sub_zero]
    intro i hi
    rw [suffix h s i hi,f,h i hi]
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,show r-↑(k+1 : Nat) = r-k-1 by omega]
    exact twice ih


private theorem inverse_odd {q : Nat} (odd : q%2 = 1) (k : Nat) :
    ∃ a b : Nat, a*q = 1+b*2^k := by
  induction k with
  | zero => exact ⟨1,q-1,by simp; omega⟩
  | succ k ih =>
    obtain ⟨a,b,h⟩ := ih
    by_cases e : b%2 = 0
    · refine ⟨a,b/2,?_⟩
      rw [Nat.pow_succ',← Nat.mul_assoc,show b/2*2 = b by omega,h]
    refine ⟨a+2^k,(b+q)/2,?_⟩
    rw [Nat.add_mul,h,Nat.pow_succ',← Nat.mul_assoc,
      show (b+q)/2*2 = b+q by omega,Nat.add_mul,Nat.mul_comm (2^k) q,Nat.add_assoc]

private theorem cut (hn : 0 < N) (tx : Tiled N w g x) (ty : Tiled N w g y) (b : Int) :
    ∃ z r, Tiled N w g z ∧ (∀ i < r, z i = x i) ∧ (∀ i ≥ r, z i = y i) ∧ b < r := by
  let a := (b-g).natAbs + 1
  let r := g+(N:Int)*a
  have big : (a:Int) ≤ (N:Int)*a := by
    simpa using Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ N by omega) (show (0:Int) ≤ a by omega)
  have dv : (N:Int) ∣ r-g := by
    unfold r
    rw [show g+(N:Int)*a-g=(N:Int)*a by omega]
    exact Int.dvd_mul_right _ _
  refine ⟨fun i => if i < r then x i else y i,r,?_,fun i hi => ite_eq_left hi,
    fun i hi => ite_eq_right (by omega),by unfold r; unfold a at big ⊢; omega⟩
  intro j hj
  by_cases h : j < r
  · have d := Int.dvd_sub dv hj
    have := Int.le_of_dvd (show 0 < r-g-(j-g) by omega) d
    obtain ⟨v,hv⟩ := tx j hj
    exact ⟨v, fun i hi hi' => by dsimp only; rw [ite_eq_left (by omega),hv i hi hi']⟩
  obtain ⟨v,hv⟩ := ty j hj
  exact ⟨v, fun i hi hi' => by dsimp only; rw [ite_eq_right (by omega),hv i hi hi']⟩

/-- With a fixed moving-frame reference, every odd multiplier can be
removed from a return time on the entire free dictionary. -/
theorem remove_odd (hn : 0 < N) {q : Nat} (odd : q%2 = 1)
    (u : Tiled N w g y) (f : move s y = y)
    (h : ∀ z, Tiled N w g z → Tiled N w g (move (q*s) z))
    (v : Tiled N w g x) : Tiled N w g (move s x) := by
  intro b hb
  obtain ⟨z,r,tz,hx,hy,hr⟩ := cut hn v u (b+N+2*s)
  let k := (r-b).natAbs+1
  obtain ⟨a,d,eq⟩ := inverse_odd odd k
  have back : ∀ i ≥ b, move (2^k*s) z i = z i := by
    intro i hi
    apply suffix_return (r:=r) (fun i hi => hy i (by omega)) f k
    unfold k
    omega
  have rep (j : Nat) : ∀ i ≥ b, move (j*(2^k*s)) z i = z i := by
    induction j with
    | zero => rw [Nat.zero_mul,zero]; exact fun _ _ => rfl
    | succ j ih =>
      rw [Nat.succ_mul,← plus]
      intro i hi
      exact (cone i _ (fun a ha _ => ih a (by omega))).trans (back i hi)
  have ta := block_mul h tz a
  rw [← Nat.mul_assoc,eq,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.add_comm,← plus] at ta
  obtain ⟨j,hj⟩ := ta b hb
  refine ⟨j,?_⟩
  intro i hi hi'
  rw [← hj i hi hi']
  exact cone _ _ (fun p hp hp' => (hx p (by omega)).symm.trans (rep d p (by omega)).symm)

private def pack (j : Int) := if j < 0 then 2*j.natAbs+1 else 2*j.natAbs
private def unpack (n : Nat) : Int := if n%2=0 then ↑(n/2) else -↑(n/2)

private def Near (z : Nat → Row) (v : Row) := ∀ k : Nat,
  ∃ n ≥ k, ∀ i : Int, i.natAbs ≤ k → z n i = v i

private theorem compact (z : Nat → Row) (hz : ∀ n, Tiled N w g (z n)) :
    ∃ v, Tiled N w g v ∧ Near z v := by
  obtain ⟨a,ha⟩ := limit_prefix (fun n j => z n (unpack j))
  let v : Row := fun i => a (pack i)
  have hv : Near z v := by
    intro k
    obtain ⟨n,hn,e⟩ := ha (2*k+2) k
    refine ⟨n,hn,fun i hi => ?_⟩
    unfold v
    rw [← e (pack i) (by unfold pack; split <;> omega)]
    change _ = z n (unpack (pack i))
    rw [show unpack (pack i) = i by unfold pack; split <;> unfold unpack <;> split <;> omega]
  refine ⟨v,?_,hv⟩
  intro b hb
  obtain ⟨n,_,e⟩ := hv (b.natAbs+N)
  obtain ⟨j,hj⟩ := hz n b hb
  exact ⟨j,fun i hi hi' => (e (b+i) (by omega)).symm.trans (hj i hi hi')⟩

private theorem lift_row (hn : 0 < N) (u : Tiled N w g (ether c))
    (f : move s (ether c) = ether c)
    (h : ∀ z, Tiled N w g z → Tiled N w g (move s z))
    (tx : Tiled N w g x) : ∃ z, Tiled N w g z ∧ move s z = x ∧
      ∀ r : Int, (∀ i > r, x i = ether c i) → ∀ i > r, z i = ether c i := by
  have approx (n : Nat) : ∃ z, Tiled N w g z ∧
      (∀ i : Int, i.natAbs ≤ n → move s z i = x i) ∧
      ∀ r : Int, (∀ i > r, x i = ether c i) → ∀ i > r, z i = ether c i := by
    obtain ⟨z,r,tz,hx,hy,hr⟩ := cut hn tx u n
    let k := r.natAbs+n+1
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    refine ⟨_,block_mul h tz (2^k-1),?_,?_⟩
    case refine_2 =>
      intro b hb j hj
      rw [← congrFun (fix_mul f (2^k-1)) j]
      apply cone
      intro i hi _
      by_cases e : i < r
      · exact (hx i e).trans (hb i (by omega))
      exact hy i (by omega)
    intro i hi
    rw [plus,show (2^k-1)*s+s=2^k*s by
      rw [← Nat.succ_mul, show ((2:Nat)^k-1).succ=2^k by omega]]
    exact (suffix_return (r:=r) (fun j h => hy j (by omega)) f k i (by unfold k; omega)).trans (hx i (by omega))
  let z := fun n => (approx n).choose
  obtain ⟨v,tv,hv⟩ := compact z (fun n => (approx n).choose_spec.1)
  refine ⟨v,tv,?_,?_⟩
  case refine_2 =>
    intro b hb i hi
    obtain ⟨n,_,e⟩ := hv i.natAbs
    exact (e i (by omega)).symm.trans ((approx n).choose_spec.2.2 b hb i hi)
  funext i
  obtain ⟨n,hn',e⟩ := hv (i.natAbs+2*s)
  exact (cone i s (x:=v) (y:=z n) (fun j hj hj' => (e j (by omega)).symm)).trans
    ((approx n).choose_spec.2.1 i (by omega))

private theorem unbounded {l : Int} (h : Damage c x l r) (f : move s (ether c) = ether c)
    (agree : ∀ j > r, y j = ether c j) (hs : 4 ≤ s) (long : 2*(r-l)+16 < 3*(s:Int)) (eq : move s y = x) :
    ∀ b : Int, ∃ j < b, y j ≠ ether c j := by
  have er : Last y (ether c) r := by
    have post : Last (move s y) (move s (ether c)) r := by rw [eq,f]; exact h.2
    refine ⟨fun e => ?_,agree⟩
    exact post.1 (cone _ _ (fun j hj _ => by
      by_cases b : r = j
      · exact b ▸ e
      exact agree j (by omega)))
  intro b
  by_cases e : r < b
  · exact ⟨r,e,er.1⟩
  by_cases z : ∃ j < b, y j ≠ ether c j
  · exact z
  obtain ⟨k,d,m⟩ := least (P:=fun n => y (b+n) ≠ ether c (b+n)) (n:=(r-b).toNat)
    (by rw [show b+↑(r-b).toNat = r by omega]; exact er.1)
  have left : First y (ether c) (b+k) := by
    refine ⟨d,fun j hj => Classical.byContradiction fun ne => ?_⟩
    by_cases jlt : j < b
    · exact z ⟨j,jlt,ne⟩
    apply m (j-b).toNat (by omega)
    rw [show b+↑(j-b).toNat = j by omega]
    exact ne
  obtain ⟨A,hA⟩ := front_strip left
  obtain ⟨a,ha,la,_⟩ := hA 4 (by decide)
  obtain ⟨p,hp,_,up⟩ := hA s hs
  have bound : a ≤ r+↑(4:Nat) := by
    apply Int.le_of_not_gt
    intro gt
    exact ha.1 ((east er 4).2 a gt)
  have before : p ≥ l+s := by
    apply Int.le_of_not_gt
    intro gt
    have a' := h.1.2 (p-s) (by omega)
    rw [← eq,← f] at a'
    unfold move at a'
    rw [Int.sub_add_cancel] at a'
    exact hp.1 a'
  omega


private theorem predecessor (hn : 0 < N) (u : Tiled N w g (ether c))
    (f : move s (ether c) = ether c)
    (h : ∀ z, Tiled N w g z → Tiled N w g (move s z))
    {l : Int} (tx : Tiled N w g x) (d : Damage c x l r) (hs : 4 ≤ s)
    (long : 2*(r-l)+16 < 3*(s:Int)) :
    ∃ y, Tiled N w g y ∧ move s y = ether c ∧ y ≠ ether c := by
  obtain ⟨v,tv,e,tail⟩ := lift_row hn u f h tx
  have left := unbounded d f (tail r d.2.2) hs long e
  let m := 4*(N:Int)
  have pos : 0 < m := by unfold m; omega
  let j := fun n : Nat => (left (l-n)).choose
  let a := fun n : Nat => m*(j n / m)
  let z := fun n : Nat => translate (-(a n)) v
  have low (n : Nat) : 0 ≤ j n-a n ∧ j n-a n < m := by
    have := Int.mul_ediv_add_emod (j n) m
    have := Int.emod_nonneg (j n) (by omega : m ≠ 0)
    have := Int.emod_lt_of_pos (j n) pos
    unfold a
    omega
  have per (n : Nat) : translate (-(a n)) (ether c) = ether c := by
    apply shift_ref
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_right 4 _)
  obtain ⟨y,ty,hy⟩ := compact z (fun n => shift_grid tv
    (Int.dvd_mul_of_dvd_left (Int.dvd_mul_left 4 (N:Int))))
  refine ⟨y,ty,?_,?_⟩
  · funext i
    obtain ⟨n,hn',en⟩ := hy (i.natAbs+2*s+1)
    have lt : j n < l-n := (left (l-n)).choose_spec.1
    have := low n
    rw [cone i s (x:=y) (y:=z n) (fun b hb hb' => (en b (by omega)).symm)]
    unfold z
    rw [move_slide,e]
    simp only [translate,Int.sub_neg]
    exact (d.1.2 (i+a n) (by omega)).trans (by simpa only [translate,Int.sub_neg] using congrFun (per n) i)
  intro eq
  obtain ⟨n,_,en⟩ := hy m.toNat
  have := low n
  have key := en (j n-a n) (by omega)
  rw [eq,← per n] at key
  simp only [z,translate,Int.sub_neg] at key
  rw [Int.sub_add_cancel] at key
  exact (left (l-n)).choose_spec.2 key

/-- In a closed code with an expanding disturbance the background has
coded ancestors with arbitrarily long first return times. -/
theorem deep_ancestors (hn : 0 < N) (u : Tiled N w g (ether c))
    (f : move s (ether c) = ether c)
    (h : ∀ z, Tiled N w g z → Tiled N w g (move s z))
    {l : Int} (tx : Tiled N w g x) (d : Damage c x l r) (hs : 4 ≤ s)
    (long : 2*(r-l)+16 < 3*(s:Int)) (k : Nat) :
    ∃ y, Tiled N w g y ∧ move ((k+1)*s) y = ether c ∧ move (k*s) y ≠ ether c := by
  induction k with
  | zero =>
    rw [Nat.zero_mul,Nat.one_mul]
    obtain ⟨v,a,b,e⟩ := predecessor hn u f h tx d hs long
    exact ⟨v,a,b,by rw [zero];exact e⟩
  | succ k ih =>
    obtain ⟨v,a,b,e⟩ := ih
    obtain ⟨z,tz,hz,_⟩ := lift_row hn u f h a
    have step (j : Nat) : move ((j+1)*s) z = move (j*s) v := by
      rw [Nat.succ_mul,Nat.add_comm,← plus,hz]
    exact ⟨z,tz,by rw [step];exact b,by rw [step];exact e⟩


/-! On two grids a change from equal to unequal consecutive blocks
would locate the first differing offset on both grids. A change in the
other direction locates the last one. -/

private def Align (x : Row) (w : Words) (N : Nat) (b : Int) :=
  ∃ a : Bool, ∀ i : Int, 0 ≤ i → i < N → x (b+i) = w a i

private theorem mask {b : Int} (a : Align x w N b) (d : Align x w N (b+N))
    {i : Int} (hi : 0 ≤ i) (hi' : i < N) (ne : x (b+i) ≠ x (b+i+N)) :
    ∀ j : Int, 0 ≤ j → j < N → (x (b+j) = x (b+j+N) ↔ w false j = w true j) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := d
  rw [show b+i+N=b+N+i by omega,hp i hi hi',hq i hi hi'] at ne
  intro j hj hj'
  rw [show b+j+N=b+N+j by omega,hp j hj hj',hq j hj hj']
  cases p <;> cases q <;> first | exact Iff.rfl | exact eq_comm | contradiction

private theorem locate (hn : 0 < N) (tx : Tiled N w g x) (p : Int) :
    ∃ b i : Int, (N:Int) ∣ b-g ∧ 0 ≤ i ∧ i < N ∧ p=b+i ∧
      Align x w N b ∧ Align x w N (b+N) := by
  let b := g+N*((p-g)/N)
  have dv : (N:Int) ∣ b-g := ⟨(p-g)/N,by unfold b; omega⟩
  have := Int.mul_ediv_add_emod (p-g) N
  exact ⟨b,(p-g)%N,dv,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),
    by unfold b;omega,tx b dv,tx (b+N) (by
      rw [show b+N-g=b-g+N by omega];exact Int.dvd_add dv (Int.dvd_refl _))⟩

private theorem mark (hn : 0 < N) (tx : Tiled N w g x) {p : Int}
    (ne : x p ≠ x (p+N)) {dir : Bool}
    (clear : ∀ j : Int, 0 < j → j < N →
      let i := if dir then p-j else p+j
      x i = x (i+N)) :
    ∃ i : Int, (N:Int) ∣ p-i-g ∧ 0 ≤ i ∧ i < N ∧ w false i ≠ w true i ∧
      ∀ j : Int, 0 ≤ j → j < N → (if dir then j < i else i < j) → w false j = w true j := by
  obtain ⟨b,i,dv,hi,hi',e,u,v⟩ := locate hn tx p
  subst p
  have m := mask u v hi hi' ne
  refine ⟨i,by rw [Int.add_sub_cancel];exact dv,hi,hi',fun h => ne ((m i hi hi').mpr h),?_⟩
  intro j hj hj' lt
  apply (m j hj hj').mp
  cases dir
  · simp only [Bool.false_eq_true,↓reduceIte] at lt clear
    have := clear (j-i) (by omega) (by omega)
    rwa [show b+i+(j-i)=b+j by omega] at this
  · simp only [↓reduceIte] at lt clear
    have := clear (i-j) (by omega) (by omega)
    rwa [show b+i-(i-j)=b+j by omega] at this

private theorem marked_period (hn : 0 < N) (tx : Tiled N w g x) {P : Nat}
    (per : Period x P) {p : Int} (ne : x p ≠ x (p+N)) (dir : Bool)
    (clear : ∀ j : Int, 0 < j → j < N →
      let i := if dir then p-j else p+j
      x i = x (i+N)) : N ∣ P := by
  obtain ⟨i,di,hi,hi',ni,mi⟩ := mark hn tx ne clear
  have ne' : x (p+P) ≠ x (p+P+N) := by
    rw [show p+P+N=p+N+P by omega, per,per]; exact ne
  have next : ∀ j : Int, 0 < j → j < N →
      let a := if dir then p+P-j else p+P+j
      x a = x (a+N) := by
    intro j hj hj'
    let a := if dir then p-j else p+j
    have eq : (if dir then p+P-j else p+P+j) = a+P := by unfold a; split <;> omega
    dsimp only
    rw [eq,show a+P+N=a+N+P by omega,per,per]
    exact clear j hj hj'
  obtain ⟨j,dj,hj,hj',nj,mj⟩ := mark hn tx ne' next
  have same : i = j := by
    have a : ¬(if dir then i < j else j < i) := fun e => ni (mj i hi hi' e)
    have b : ¬(if dir then j < i else i < j) := fun e => nj (mi j hj hj' e)
    cases dir <;> simp at a b <;> omega
  apply Int.natCast_dvd_natCast.mp
  rw [show (P:Int)=(p+P-j-g)-(p-i-g) by omega]
  exact Int.dvd_sub dj di


/-- A period off the grid forces a row made from two words to repeat
within two blocks. This part is independent of the cellular automaton. -/
theorem off_grid (hn : 0 < N) (tx : Tiled N w g x) {P : Nat}
    (per : Period x P) (off : ¬ N ∣ P) : Period x (2*N) := by
  intro p
  rw [show p+↑(2*N:Nat)=p+N+N by omega]
  obtain ⟨b,i,dv,hi,hi',e,u,v⟩ := locate hn tx p
  subst p
  have nxt : Align x w N (b+N+N) := tx _ (by
    rw [show b+N+N-g=b-g+N+N by omega]
    exact Int.dvd_add (Int.dvd_add dv (Int.dvd_refl _)) (Int.dvd_refl _))
  by_cases a : x (b+i) = x (b+i+N)
  · by_cases h : x (b+i+N) = x (b+i+N+N)
    · exact h.symm.trans a.symm
    rw [show b+i+N=b+N+i by omega] at h
    have m := mask v nxt hi hi' h
    have all (j : Int) (hj : 0 ≤ j) (hj' : j < N) : x (b+j) = x (b+j+N) := by
      apply Classical.byContradiction
      intro ne
      exact h ((m i hi hi').mpr ((mask u v hj hj' ne i hi hi').mp a))
    obtain ⟨k,dk,mk⟩ := least (P:=fun k => x (b+N+k) ≠ x (b+N+k+N))
      (n:=i.toNat) (by rw [Int.toNat_of_nonneg hi];exact h)
    have bound : k ≤ i.toNat := by
      apply Nat.le_of_not_gt
      intro lt
      exact mk i.toNat lt (by rw [Int.toNat_of_nonneg hi];exact h)
    exfalso
    apply off (marked_period hn tx per dk true ?_)
    intro j hj hj'
    simp only [↓reduceIte]
    by_cases lt : k < j
    · rw [show b+N+k-j=b+(N+k-j) by omega]
      exact all _ (by omega) (by omega)
    rw [show b+N+k-j=b+N+↑((k-j:Int).toNat) by omega]
    exact Classical.byContradiction (mk _ (by omega))
  by_cases h : x (b+i+N) = x (b+i+N+N)
  · rw [show b+i+N=b+N+i by omega] at h
    have m := mask u v hi hi' a
    have all (j : Int) (hj : 0 ≤ j) (hj' : j < N) : x (b+N+j) = x (b+N+j+N) := by
      apply Classical.byContradiction
      intro ne
      exact a ((m i hi hi').mpr ((mask v nxt hj hj' ne i hi hi').mp h))
    obtain ⟨k,dk,mk⟩ := least (P:=fun k => x (b+N-1-k) ≠ x (b+N-1-k+N))
      (n:=((N:Int)-1-i).toNat) (by rw [show b+N-1-↑((N:Int)-1-i).toNat=b+i by omega];exact a)
    have bound : k ≤ ((N:Int)-1-i).toNat := by
      apply Nat.le_of_not_gt
      intro lt
      exact mk _ lt (by rw [show b+N-1-↑((N:Int)-1-i).toNat=b+i by omega];exact a)
    exfalso
    apply off (marked_period hn tx per dk false ?_)
    intro j hj hj'
    simp only [Bool.false_eq_true,↓reduceIte]
    by_cases lt : k < j
    · rw [show b+N-1-k+j=b+N+(j-k-1) by omega]
      exact all _ (by omega) (by omega)
    rw [show b+N-1-k+j=b+N-1-↑((k-j:Int).toNat) by omega]
    exact Classical.byContradiction (mk _ (by omega))
  revert a h
  generalize x (b+i) = z, x (b+i+N) = y, x (b+i+N+N) = q
  cases z <;> cases y <;> cases q <;> decide


private theorem read_two (hn : 0 < N) (tx : Tiled N w g x)
    (h : Period x (2*N)) :
    ∃ a b : Bool, ∀ i : Int,
      let j := (i-g)%(2*(N:Int))
      x i = if j < N then w a j else w b (j-N) := by
  obtain ⟨a,ha⟩ := tx g (by rw [Int.sub_self]; exact Int.dvd_zero _)
  obtain ⟨b,hb⟩ := tx (g+N) (by rw [show g+N-g = (N:Int) by omega]; exact Int.dvd_refl _)
  have per (i k : Int) : x (i+2*N*k) = x i := by
    have step (j : Int) : x (j+2*N) = x j := by
      rw [show j+2*N=j+↑(2*N:Nat) by omega]; exact h j
    have nat (l : Nat) (j : Int) : x (j+2*N*l) = x j := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Int.natCast_succ,Int.mul_add,Int.mul_one,← Int.add_assoc,step,ih]
    by_cases e : 0 ≤ k
    · simpa [Int.toNat_of_nonneg e] using nat k.toNat i
    have back := nat (-k).toNat (i+2*N*k)
    rw [Int.toNat_of_nonneg (by omega),Int.mul_neg,
      show i+2*N*k+ -(2*(N:Int)*k)=i by omega] at back
    exact back.symm
  refine ⟨a,b,?_⟩
  intro i
  let j := (i-g)%(2*(N:Int))
  have dj := Int.mul_ediv_add_emod (i-g) (2*N)
  have lo : 0 ≤ j := Int.emod_nonneg _ (by omega)
  have hi : j < 2*N := Int.emod_lt_of_pos _ (by omega)
  have atj : x i = x (g+j) := by
    have e := per (g+j) ((i-g)/(2*N))
    rw [show g+j+2*N*((i-g)/(2*N))=i by unfold j; omega] at e
    exact e
  rw [atj]
  dsimp only
  split
  · exact ha j lo (by unfold j;omega)
  · rw [show g+j=g+N+(j-N) by omega]
    exact hb _ (by unfold j;omega) (by unfold j; omega)

private theorem dyadic {k : Nat} (e : move k x = ether c) :
    Period x (2^(k+2)) := by
  have eq : evol x k = ether (c+k) := by
    funext i
    have v := congrFun e (i-k)
    unfold move at v
    rw [Int.sub_add_cancel] at v
    rw [v]
    simp only [ether,show i-k-c=i-(c+k) by omega]
  rw [Nat.pow_add]
  apply period_ancestor x k (p:=4) (by decide)
  · rw [eq]
    intro i
    simp only [ether,show (i+↑(4:Nat)-(c+k))%4=(i-(c+k))%4 by omega]
  rw [eq]
  exact ⟨c+k,c+k+1,by simp [ether,show c+k+1-(c+k)=1 by omega]⟩

private theorem force_width (hn : 0 < N) (f : move s (ether c) = ether c)
    (h : ∀ z, Tiled N w g z → Tiled N w g (move s z))
    (tx : Tiled N w g x) (finish : move (5*s) x = ether c)
    (late : move (4*s) x ≠ ether c) : ∃ d : Nat, N ∣ 2^d := by
  by_cases ans : ∃ d : Nat, N ∣ 2^d
  · exact ans
  let z := fun i : Nat => move (i*s) x
  have step (i k : Nat) : move (k*s) (z i) = z (i+k) := by
    unfold z
    rw [plus,Nat.add_mul]
  have rest (j : Nat) (hj : 5 ≤ j) : z j = ether c := by
    rw [show j=5+(j-5) by omega,← step]
    have e : z 5 = ether c := finish
    rw [e,fix_mul f]
  have sep (i j : Nat) (lt : i < j) (le : j ≤ 4) : z i ≠ z j := by
    intro eq
    have a := congrArg (move ((4-i)*s)) eq
    rw [step,step,show i+(4-i)=4 by omega,rest (j+(4-i)) (by omega)] at a
    exact late a
  have short (i : Nat) : Period (z i) (2*N) := by
    have dy := dyadic (show move (5*s) (z i) = ether c by rw [step,rest _ (by omega)])
    exact off_grid hn (block_mul h tx i) dy (fun d => ans ⟨_,d⟩)
  let rep := fun i => read_two hn (block_mul h tx i) (short i)
  let a := fun i => (rep i).choose
  let b := fun i => (rep i).choose_spec.choose
  let val := fun i => (if a i then 2 else 0) + (if b i then 1 else 0)
  have bounds (i) : val i ≤ 3 := by unfold val; split <;> split <;> decide
  have diff (i j : Nat) (lt : i < j) (le : j ≤ 4) : val i ≠ val j := by
    intro eq
    have bits : a i = a j ∧ b i = b j := by
      unfold val at eq
      revert eq
      generalize a i = u, a j = v, b i = r, b j = t
      cases u <;> cases v <;> cases r <;> cases t <;> decide
    apply sep i j lt le
    funext q
    have vi := (rep i).choose_spec.choose_spec q
    have vj := (rep j).choose_spec.choose_spec q
    unfold z
    rw [vi,vj]
    dsimp only
    split
    · exact congrArg (fun z => w z ((q-g)%(2*N))) bits.1
    · exact congrArg (fun z => w z ((q-g)%(2*N)-N)) bits.2
  have := bounds 0; have := bounds 1; have := bounds 2; have := bounds 3; have := bounds 4
  have := diff 0 1 (by decide) (by decide)
  have := diff 0 2 (by decide) (by decide)
  have := diff 1 2 (by decide) (by decide)
  have := diff 0 3 (by decide) (by decide)
  have := diff 1 3 (by decide) (by decide)
  have := diff 2 3 (by decide) (by decide)
  have := diff 0 4 (by decide) (by decide)
  have := diff 1 4 (by decide) (by decide)
  have := diff 2 4 (by decide) (by decide)
  have := diff 3 4 (by decide) (by decide)
  omega


private theorem iter (h : Closed N w g t) {m : Nat} (ht : t ∣ m) : Closed N w g m := by
  obtain ⟨k,rfl⟩ := ht
  intro z tz
  induction k with
  | zero => rw [Nat.mul_zero]; exact tz
  | succ k ih =>
    rw [Nat.mul_succ,← evol_add]
    exact h _ ih

private theorem aligned (h : Closed N w g t) (hn : N ∣ t) :
    ∀ z, Tiled N w g z → Tiled N w g (move t z) :=
  fun z tz => by
    rw [move_eq_translate]
    exact shift_grid (h z tz) (Int.natCast_dvd_natCast.mpr hn)

/-- The width of any closed pair containing any spatial phase of the
repeating word 0001 divides a power of two, at every positive time step. -/
theorem dyadic_width (hn : 1 < N) (ht : 0 < t)
    (diff : ∃ i : Int, 0 ≤ i ∧ i < N ∧ w false i ≠ w true i)
    (u : Tiled N w g (ether c)) (h : Closed N w g t) : ∃ d : Nat, N ∣ 2^d := by
  obtain ⟨z,l,b,tz,hz⟩ := change_word hn u diff
  let k := (b-l).natAbs+10
  let m := k*N*t
  let a := m*8
  have big : k ≤ m := Nat.le_trans (Nat.le_mul_of_pos_right k (by omega : 0 < N))
    (Nat.le_mul_of_pos_right _ ht)
  have dt : t ∣ a := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  have dn : N ∣ a := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) _
  have f : move a (ether c) = ether c := fix_mul (eight c) m
  have cl := aligned (iter h dt) dn
  obtain ⟨y,ty,fin,late⟩ := deep_ancestors (by omega) u f cl tz hz
    (by unfold a; unfold k at big; omega) (by unfold a; unfold k at big; omega) 4
  exact force_width (by omega) f cl ty fin late

/-- For a width dividing s, whenever s is a multiple of eight, closing
after q*s ticks with q odd is equivalent to closing after s ticks. -/
theorem odd_time_iff (hn : 0 < N) (u : Tiled N w g (ether c))
    (ns : N ∣ s) (es : 8 ∣ s) {q : Nat} (odd : q%2 = 1) :
    Closed N w g (q*s) ↔ Closed N w g s := by
  refine ⟨fun h z tz => ?_,fun h => iter h (Nat.dvd_mul_left _ _)⟩
  have f : move s (ether c) = ether c := by
    obtain ⟨k,eq⟩ := es
    rw [eq,Nat.mul_comm]; exact fix_mul (eight c) k
  have m := remove_odd hn odd u f (aligned h (Nat.dvd_mul_left_of_dvd ns q)) tz
  have ret := shift_grid m (Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr ns))
  have eq : translate (s:Int) (move s z) = evol z s := by
    funext i
    simp only [translate,move,show i-(s:Int)+s=i by omega]
  rwa [Int.neg_neg,eq] at ret

end Ruliology.CellularAutomata.Rule30EtherReturns
