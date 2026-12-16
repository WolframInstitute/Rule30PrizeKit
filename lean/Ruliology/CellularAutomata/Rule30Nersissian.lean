module

public import Std
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Dyadic records, support transforms and graded layers for Rule 30

Tigran Nersissian, U1–U6 and supporting lemmas. Formalization with ChatGPT.

U1 treats Boolean zeta transforms on cubes. U2 proves unbounded cumulative
left-diagonal periods with infinitely many exact doublings by bounding
profiles. U3 classifies triangular rules with a fixed black origin.
U4 treats graded convolution layers, U5 binomial inversion and U6 branch
rigidity. The remaining sections develop support transport and applications.
The final lemmas identify the orbits and diagonal coordinates with the kit.
These results do not assert eventual aperiodicity of the center.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Nersissian

/-! ## U1 -/

namespace U1
-- A mask is a word, least significant digit first. Functions on a cube
-- are read only at words of the given length.
abbrev F := List Bool → Bool
def zeta (f : F) : F
| [] => f []
| t::ts => zeta (fun s => f (false::s) ^^ (t && f (true::s))) ts

theorem linear (f g : F) (ts : List Bool) :
    zeta (fun s => f s ^^ g s) ts = (zeta f ts ^^ zeta g ts) := by
  induction ts generalizing f g with
  | nil => rfl
  | cons t ts ih =>
    rw [zeta, zeta, zeta, ← ih]
    congr 1; funext s
    cases t <;> cases f (false::s) <;> cases f (true::s) <;>
      cases g (false::s) <;> cases g (true::s) <;> rfl

theorem involution (f : F) (ts : List Bool) : zeta (zeta f) ts = f ts := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    rw [zeta]
    have h : (fun s => zeta f (false::s) ^^ (t && zeta f (true::s))) =
        zeta (fun s => f (t::s)) := by
      funext s
      cases t with
      | false => simp [zeta]
      | true =>
        rw [zeta, zeta, Bool.true_and, ← linear]
        congr 1; funext u; cases f (false::u) <;> cases f (true::u) <;> rfl
    rw [h, ih]
theorem unique (f g : F) (h : zeta f = zeta g) : f = g := by
  funext t; rw [← involution f t, h, involution]

-- fixed 0, fixed 1, or free: exactly the valid disjoint (v,M) bits.
inductive D where | lo | hi | free
def bit : D → Bool → Bool
| .lo, b => !b
| .hi, b => b
| .free, _ => true
def dual : D → D
| .lo => .free
| .hi => .hi
| .free => .lo
def block : List D → F
| [], [] => true
| d::ds, b::bs => bit d b && block ds bs
| _, _ => false
theorem scale (a : Bool) (f : F) (t : List Bool) :
    zeta (fun s => a && f s) t = (a && zeta f t) := by
  induction t generalizing f with
  | nil => rfl
  | cons b t ih =>
    rw [zeta, zeta, ← ih]
    congr 1; funext s; cases a <;> simp
theorem zetablock (ds : List D) (t : List Bool) (h : ds.length = t.length) :
    zeta (block ds) t = block (ds.map dual) t := by
  induction t generalizing ds with
  | nil => cases ds <;> simp_all [zeta,block]
  | cons b t ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [zeta, List.map_cons, block, ← ih ds h, ← scale]
      congr 1; funext s; rw [block,block]
      cases d <;> cases b <;> cases block ds s <;> rfl
def slice (f : F) (b : Bool) : F := fun s => f (b::s)
-- Split all pairs (a,b) by their first digit, retaining a OR b = t.
def conv (f g : F) : F
| [] => f [] && g []
| false::ts => conv (slice f false) (slice g false) ts
| true::ts => conv (slice f false) (slice g true) ts ^^
    conv (slice f true) (slice g false) ts ^^ conv (slice f true) (slice g true) ts
theorem head0 (f : F) (ts : List Bool) :
    zeta f (false::ts) = zeta (slice f false) ts := by simp [zeta]; rfl
theorem head1 (f : F) (ts : List Bool) :
    zeta f (true::ts) = (zeta (slice f false) ts ^^ zeta (slice f true) ts) := by
  rw [zeta,← linear]; simp [slice]
theorem multiplicative (f g : F) (ts : List Bool) :
    zeta (conv f g) ts = (zeta f ts && zeta g ts) := by
  induction ts generalizing f g with
  | nil => rfl
  | cons b ts ih =>
    cases b with
    | false =>
      rw [head0,head0,head0,show slice (conv f g) false =
        conv (slice f false) (slice g false) by funext s; rfl,ih]
    | true =>
      have one : slice (conv f g) true = fun s =>
          conv (slice f false) (slice g true) s ^^ conv (slice f true) (slice g false) s ^^
          conv (slice f true) (slice g true) s := by funext s; rfl
      have zero : slice (conv f g) false = conv (slice f false) (slice g false) := by funext s; rfl
      rw [head1,head1,head1,zero,one,linear,linear,ih,ih,ih,ih]
      cases zeta (slice f false) ts <;> cases zeta (slice f true) ts <;>
        cases zeta (slice g false) ts <;> cases zeta (slice g true) ts <;> rfl
theorem dual_twice (ds : List D) : (ds.map dual).map dual = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => cases d <;> simp [dual,ih]
def blocks : List (List D) → F
| [] => fun _ => false
| d::ds => fun s => block d s ^^ blocks ds s
theorem zeroZ (t : List Bool) : zeta (fun _ => false) t = false := by
  induction t with
  | nil => rfl
  | cons b t ih => simp [zeta,ih]
theorem locality (f g : F) (t : List Bool) (h : ∀ s, s.length = t.length → f s = g s) :
    zeta f t = zeta g t := by
  induction t generalizing f g with
  | nil => exact h [] rfl
  | cons b t ih =>
    rw [zeta,zeta]
    apply ih
    intro s hs
    rw [h _ (by simp [hs]),h (true::s) (by simp [hs])]
def cover (f : F) (k n : Nat) := ∃ ds : List (List D),
  ds.length = n ∧ (∀ d ∈ ds, d.length = k) ∧ ∀ t, t.length = k → blocks ds t = f t
theorem transform (f : F) (k n : Nat) (h : cover f k n) : cover (zeta f) k n := by
  obtain ⟨ds,rfl,hv,he⟩ := h
  refine ⟨ds.map (List.map dual),by simp,?_,?_⟩
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    simp [hv u hu]
  · intro t ht
    rw [← locality (blocks ds) f t (by intro s hs; exact he s (hs.trans ht))]
    clear he
    induction ds with
    | nil => exact (zeroZ t).symm
    | cons d ds ih =>
      rw [List.map_cons,blocks,blocks,linear,zetablock d t ((hv d (by simp)).trans ht.symm)]
      dsimp only
      rw [
          ih (fun a ha => hv a (by simp [ha]))]
theorem complexity (f : F) (k n : Nat) : cover f k n ↔ cover (zeta f) k n := by
  constructor
  · exact transform f k n
  · intro h
    have e := transform _ _ _ h
    rw [show zeta (zeta f) = f by funext t; exact involution f t] at e
    exact e
end U1

/-! ## U2 -/

namespace U2
def orbit (g : Bool → Bool → Bool → Bool) : Nat → Int → Bool
| 0, i => decide (i = 0)
| t+1, i => g (orbit g t (i-1)) (orbit g t i) (orbit g t (i+1))
def r30 (a b c : Bool) := a ^^ (b || c)
def r86 (a b c : Bool) := r30 c b a
def r135 (a b c : Bool) := !(a ^^ (b && c))
theorem mirror (t : Nat) (i : Int) : orbit r86 t i = orbit r30 t (-i) := by
  induction t generalizing i with
  | zero => simp [orbit]
  | succ t ih =>
    simp only [orbit, r86, ih, show -(i+1) = -i-1 by omega, show -(i-1) = -i+1 by omega]
theorem conjugate (a b c : Bool) : r135 (!a) (!b) (!c) = !(r30 a b c) := by decide +revert
theorem seedconjugacy (t : Nat) (i : Int) :
    orbit r135 (t+1) i = !(orbit r30 t (i-1)) := by
  induction t generalizing i with
  | zero =>
    simp only [orbit, r135]
    by_cases h : i = 0
    · subst i; decide
    simp [h]
  | succ t ih =>
    rw [orbit, ih, ih, ih, conjugate, orbit, show i+1-1 = i-1+1 by omega]
theorem outside (t : Nat) (i : Int) (h : i < -(t:Int)) : orbit r30 t i = false := by
  induction t generalizing i with
  | zero => simp [orbit, show i ≠ 0 by omega]
  | succ t ih => rw [orbit, ih _ (by omega), ih i (by omega), ih (i+1) (by omega)]; rfl
theorem edge (t : Nat) : orbit r30 t (-(t:Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit, outside t _ (by omega), outside t _ (by omega),
      show -((t+1:Nat):Int)+1 = -(t:Int) by omega, ih]; rfl
theorem second (t : Nat) : orbit r30 (t+1) (-(t:Int)) = true := by
  rw [orbit, outside t _ (by omega), edge]; rfl
def diag (m t : Nat) := orbit r30 t ((t:Int)-m+1)
theorem floor (m : Nat) (hm : 0 < m) :
    diag m (m/2) = true ∧ ∀ t < m/2, diag m t = false := by
  constructor
  · unfold diag
    by_cases h : m%2 = 1
    · rw [show ((m/2:Nat):Int)-m+1 = -((m/2:Nat):Int) by omega, edge]
    have e := second (m/2-1)
    rw [show m/2-1+1 = m/2 by omega, show -((m/2-1:Nat):Int) = ((m/2:Nat):Int)-m+1 by omega] at e
    exact e
  · intro t h; exact outside t _ (by omega)
theorem period_bound (m p : Nat) (hm : m > 0) (hp : p > 0)
    (per : ∀ t, diag m (t+p) = diag m t) : m/2+1 ≤ p := by
  apply Classical.byContradiction; intro h
  have e := per (m/2-p)
  rw [show m/2-p+p = m/2 by omega, (floor m hm).1, (floor m hm).2 _ (by omega)] at e
  contradiction

def Per (f : Nat → Bool) (p : Nat) := ∀ t, f (t+p) = f t
theorem double {f u : Nat → Bool} {p : Nat}
    (h : ∀ t, f (t+1) = (f t ^^ u t)) (hu : Per u p) :
    Per f (p+p) := by
  have inv (t : Nat) : (f (t+p) ^^ f t) = (f p ^^ f 0) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show t+1+p = t+p+1 by omega, h, h t, hu, ← ih]
      cases f (t+p) <;> cases f t <;> cases u t <;> rfl
  intro t
  have eq := (inv (t+p)).trans (inv t).symm
  rw [← Nat.add_assoc]
  cases a : f (t+p+p) <;> cases b : f (t+p) <;> cases c : f t <;> simp_all
theorem right (t : Nat) (i : Int) (h : i > t) : orbit r30 t i = false := by
  induction t generalizing i with
  | zero => simp [orbit,show i ≠ 0 by omega]
  | succ t ih => rw [orbit, ih _ (by omega), ih i (by omega), ih (i+1) (by omega)]; rfl
theorem recurrence (m t : Nat) : diag (m+2) (t+1) =
    (diag (m+2) t ^^ (diag (m+1) t || diag m t)) := by
  unfold diag
  rw [orbit, r30]
  congr 2 <;> try omega
  all_goals congr 1 <;> omega
theorem periodic (m : Nat) :
    Per (diag m) (2^m) ∧ Per (diag (m+1)) (2^m) := by
  induction m with
  | zero =>
    have z (t : Nat) : diag 0 t = false := right t _ (by omega)
    constructor
    · intro t; rw [z,z]
    · intro t
      change diag 1 (t+1) = diag 1 t
      unfold diag
      rw [orbit, r30, right t _ (by omega : ((t+1:Nat):Int)-((1:Nat):Int)+1 > (t:Int)),
          right t _ (by omega : ((t+1:Nat):Int)-((1:Nat):Int)+1+1 > (t:Int))]
      simp
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    constructor
    · intro t; rw [← Nat.add_assoc, ih.2, ih.2]
    · apply double (u := fun t => diag (m+1) t || diag m t) (recurrence m)
      intro t; dsimp; rw [ih.1, ih.2]

-- j = 0,1 correspond to the exterior D_{-2}, D_{-1}.
def D (j t : Nat) := orbit r86 t ((t:Int)+2-j)
theorem regrec (j t : Nat) :
    D (j+2) (t+1) = (D j t ^^ (D (j+1) t || D (j+2) t)) := by
  unfold D
  rw [orbit, r86, r30]
  congr 2 <;> try omega
  all_goals congr 1 <;> omega
theorem boundary (j t : Nat) (h : j < 2) : D j t = false := by
  unfold D; rw [mirror, outside _ _ (by omega)]
theorem leading (t : Nat) : D 2 t = true := by
  unfold D; rw [mirror, show -((t:Int)+2-((2:Nat):Int)) = -(t:Int) by omega, edge]

theorem active (u v w : Nat → Bool) (p t : Nat)
    (hu : ∀ i ≥ t, u (i+p) = u i) (hv : ∀ i ≥ t, v (i+p) = v i)
    (h : ∀ i, w (i+1) = (u i ^^ (v i || w i))) (r : v t = true) :
    ∀ k, w (t+1+k+p) = w (t+1+k) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [show t+1+p=t+p+1 by omega,h,h t,hu _ (by omega),hv _ (by omega),r]
    simp
  | succ k ih =>
    rw [show t+1+(k+1)+p=t+1+k+p+1 by omega, ← Nat.add_assoc t.succ k 1,
        h, h (t+1+k),hu _ (by omega),hv _ (by omega),ih]

abbrev Pair := Nat → Bool × Bool
def pair (τ j : Nat) : Pair := fun t => (D j (τ+t),D (j+1) (τ+t))
def back (f : Pair) : Pair := fun t =>
  ((f (t+1)).2 ^^ ((f t).1 || (f t).2), (f t).1)
theorem prev (τ j : Nat) : back (pair τ (j+1)) = pair τ j := by
  funext t
  simp only [back,pair,← Nat.add_assoc,regrec]
  simp
theorem fixed (τ : Nat) : back (pair τ 0) = pair τ 0 := by
  funext t; simp [back,pair,boundary 0 _ (by decide),boundary 1 _ (by decide)]
theorem nonzero (τ j : Nat) : pair τ (j+1) ≠ pair τ 0 := by
  induction j with
  | zero =>
    intro h
    have e := congrArg Prod.snd (congrFun h 0)
    change D 2 (τ+0) = D 1 (τ+0) at e
    rw [leading,boundary _ _ (by decide)] at e; contradiction
  | succ j ih =>
    intro h; apply ih; rw [← prev τ (j+1), h, fixed]
theorem distinct (τ i j : Nat) (h : i < j) : pair τ i ≠ pair τ j := by
  induction i generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => exact Ne.symm (nonzero τ j)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro e; apply ih j (by omega); rw [← prev τ i, ← prev τ j,e]
def code (f : Pair) : Nat → Nat
| 0 => 0
| n+1 => 4*code f n + 2*(f n).1.toNat + (f n).2.toNat
theorem small (f : Pair) (n : Nat) : code f n < 4^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code,Nat.pow_succ]
    cases (f n).1 <;> cases (f n).2 <;> simp <;> omega
theorem decode (f g : Pair) (n : Nat) (h : code f n = code g n) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [code,code] at h
    have a : code f n = code g n ∧ f n = g n := by
      cases hf : f n with
      | mk x y =>
        cases hg : g n with
        | mk u v =>
          rw [hf,hg] at h
          cases x <;> cases y <;> cases u <;> cases v <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> first | omega | exact ⟨by omega, trivial⟩
    intro i hi
    by_cases b : i = n
    · subst i; exact a.2
    exact ih a.1 i (by omega)
theorem capacity (n k : Nat) (f : Nat → Nat) (h : ∀ i < n, f i < k)
    (inj : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ k := by
  induction n generalizing f k with
  | zero => omega
  | succ n ih =>
    have a := h n (by omega)
    let g := fun i => if f i < f n then f i else f i - 1
    have b : n ≤ k-1 := by
      apply ih (k-1) g
      · intro i hi
        have := h i (by omega)
        have := inj i n hi (by omega)
        unfold g; split <;> omega
      · intro i j hij hj
        have u := inj i n (by omega) (by omega)
        have v := inj j n hj (by omega)
        have w := inj i j hij (by omega)
        unfold g; split <;> split <;> omega
    omega
theorem profile (m τ p : Nat) (hp : 0 < p)
    (h : ∀ j ≤ m+2, ∀ t, D j (τ+t+p) = D j (τ+t)) :
    m+2 ≤ 4^p := by
  apply capacity _ _ (fun j => code (pair τ j) p) (fun _ _ => small _ _)
  intro i j hij hj e
  apply distinct τ i j hij
  funext t
  have shift (k : Nat) (hk : k < m+2) (s : Nat) : pair τ k (s+p) = pair τ k s := by
    unfold pair
    rw [← Nat.add_assoc, h k (by omega), h (k+1) (by omega)]
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < p
    · exact decode _ _ p e t ht
    · have a := ih (t-p) (by omega)
      have b := shift i (by omega) (t-p)
      have c := shift j hj (t-p)
      rw [Nat.sub_add_cancel (by omega)] at b c
      exact b.trans (a.trans c.symm)

def Tail (f : Nat → Bool) (p : Nat) := ∃ τ, ∀ t ≥ τ, f (t+p) = f t
theorem multiple {f : Nat → Bool} {p : Nat} (h : Tail f p) (k : Nat) :
    Tail f (p*k) := by
  obtain ⟨τ,h⟩ := h
  refine ⟨τ,fun t ht => ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]

theorem common (n p : Nat) (h : ∀ i ≤ n, Tail (D i) p) :
    ∃ τ, ∀ i ≤ n, ∀ t, D i (τ+t+p) = D i (τ+t) := by
  induction n with
  | zero =>
    obtain ⟨τ,hτ⟩ := h 0 (by omega)
    refine ⟨τ,?_⟩
    intro i hi t
    have : i = 0 := by omega
    subst i; apply hτ; omega
  | succ n ih =>
    obtain ⟨s,a⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨τ,b⟩ := h (n+1) (by omega)
    refine ⟨s+τ,?_⟩
    intro i hi t
    by_cases q : i = n+1
    · subst i; apply b; omega
    rw [Nat.add_assoc s τ t]; exact a i (by omega) _
def fact : Nat → Nat
| 0 => 1
| n+1 => fact n * (n+1)
theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [fact]; exact Nat.mul_pos ih (by omega)
theorem extend_period {f : Nat → Bool} {p : Nat} (hp : 0 < p) (h : Tail f p)
    (n : Nat) (hn : p ≤ n) : Tail f (fact n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fact]
    by_cases q : p = n+1
    · rw [← q,Nat.mul_comm]; exact multiple h _
    exact multiple (ih (by omega)) _
theorem unbounded86 (B : Nat) :
    ∃ j, ∀ p, 0 < p → Tail (D (j+2)) p → B < p := by
  apply Classical.byContradiction
  intro hn
  have all : ∀ j, Tail (D j) (fact B) := by
    intro j
    by_cases hj : j < 2
    · exact ⟨0,fun t _ => by rw [boundary j _ hj,boundary j _ hj]⟩
    apply Classical.byContradiction
    intro he
    apply hn
    refine ⟨j-2,?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    intro p hp h
    exact Nat.lt_of_not_ge (fun hle => he (extend_period hp h B hle))
  obtain ⟨τ,h⟩ := common (4^(fact B)+2) (fact B) (fun j _ => all j)
  have := profile (4^(fact B)) τ (fact B) (fact_pos B) h
  omega

theorem drive {u v w : Nat → Bool} {p : Nat} (hu : Tail u p) (hv : Tail v p)
    (recw : ∀ i, w (i+1) = (u i ^^ (v i || w i))) : Tail w (p*2) := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨r,hr⟩ := hv
  let τ := s+r
  by_cases a : ∃ t ≥ τ, v t = true
  · obtain ⟨t,ht,atv⟩ := a
    apply multiple
    have e := active u v w p t (fun i hi => hs i (by unfold τ at ht; omega))
      (fun i hi => hr i (by unfold τ at ht; omega)) recw atv
    refine ⟨t+1,?_⟩
    intro i hi
    have b := e (i-(t+1))
    rw [Nat.add_sub_of_le hi] at b
    exact b
  · have off (i : Nat) : v (τ+i) = false := by
      cases h : v (τ+i) with
      | false => rfl
      | true => exact False.elim (a ⟨_,by omega,h⟩)
    have e : Per (fun i => w (τ+i)) (p+p) := by
      apply double (u := fun i => u (τ+i))
      · intro i; rw [← Nat.add_assoc,recw,off]; simp [Bool.xor_comm]
      · intro i; dsimp; rw [← Nat.add_assoc]; apply hs; unfold τ; omega
    refine ⟨τ,?_⟩
    intro t ht
    have b := e (t-τ)
    dsimp at b
    rw [← Nat.add_assoc, Nat.add_sub_of_le ht] at b
    rw [Nat.mul_two]; exact b
theorem periodic86 (j : Nat) : Tail (D j) (2^j) ∧ Tail (D (j+1)) (2^j) := by
  induction j with
  | zero =>
    constructor <;> exact ⟨0,fun i _ => by rw [boundary _ _ (by decide),boundary _ _ (by decide)]⟩
  | succ j ih =>
    rw [Nat.pow_succ]
    exact ⟨multiple ih.2 2,drive ih.1 ih.2 (regrec j)⟩
theorem large86 (B : Nat) :
    ∃ j p, 0 < p ∧ Tail (D (j+2)) p ∧ ∀ q, 0 < q → Tail (D (j+2)) q → B < q := by
  obtain ⟨j,h⟩ := unbounded86 B
  exact ⟨j,_,Nat.pow_pos (by decide : 0 < 2), (periodic86 (j+2)).1,h⟩
theorem diagonal135 (m t : Nat) :
    orbit r135 (t+1) (((t+1:Nat):Int)-m+1) = !(diag m t) := by
  rw [seedconjugacy,diag,show ((t+1:Nat):Int)-m+1-1=(t:Int)-m+1 by omega]
theorem first86 (t : Nat) : D 3 (t+1) = true := by
  rw [regrec 1, boundary 1 _ (by decide),leading]; rfl

-- Forward differences over F₂ give Newton coefficients at zero.
def delta (f : Nat → Bool) : Nat → Bool := fun i => f (i+1) ^^ f i
def newton (f : Nat → Bool) : Nat → Bool
| 0 => f 0
| k+1 => newton (delta f) k
theorem initial (f : Nat → Bool) (k : Nat) (h : ∀ i < k, f i = false) :
    newton f k = f k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [newton,ih _ (by intro i hi; unfold delta; rw [h _ (by omega),h _ (by omega)]; rfl)]
    simp [delta,h k (by omega)]
theorem min_support (m : Nat) (hm : 0 < m) :
    newton (diag m) (m/2) = true ∧ ∀ k < m/2, newton (diag m) k = false := by
  obtain ⟨a,b⟩ := floor m hm
  constructor
  · rw [initial _ _ b,a]
  · intro k hk; rw [initial _ _ (by intro i hi; apply b; omega),b k hk]
def Least (f : Nat → Bool) (p : Nat) :=
  0 < p ∧ Tail f p ∧ ∀ q, 0 < q → Tail f q → p ≤ q
theorem least_exists {f : Nat → Bool} (p : Nat) (hp : 0 < p) (e : Tail f p) :
    ∃ q, Least f q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : ∃ q < p, 0 < q ∧ Tail f q
    · obtain ⟨q,a,b,c⟩ := h; exact ih q a b c
    exact ⟨p,hp,e,fun q hq t => Nat.le_of_not_gt (fun lt => h ⟨q,lt,hq,t⟩)⟩
theorem least_dvd {f : Nat → Bool} {p q : Nat} (h : Least f p) (e : Tail f q) :
    p ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  have a := Nat.mod_lt q h.1
  by_cases b : q%p = 0
  · exact b
  obtain ⟨s,u⟩ := multiple h.2.1 (q/p)
  obtain ⟨t,v⟩ := e
  apply False.elim
  apply Nat.not_le_of_lt a
  apply h.2.2 _ (by omega)
  refine ⟨s+t,?_⟩
  intro i hi
  rw [← u (i+q%p) (by omega),Nat.add_assoc,Nat.mod_add_div,v _ (by omega)]
theorem dyadic {p : Nat} (n : Nat) (h : p ∣ 2^n) : ∃ k, p = 2^k := by
  induction n generalizing p with
  | zero =>
    rw [Nat.pow_zero] at h
    exact ⟨0,Nat.eq_one_of_dvd_one h⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    obtain ⟨q,e⟩ := h
    by_cases a : p%2 = 0
    · have hp : p = 2*(p/2) := by omega
      rw [hp,Nat.mul_assoc] at e
      obtain ⟨k,b⟩ := ih (p := p/2) ⟨q,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩
      exact ⟨k+1,by rw [hp,b,Nat.pow_succ,Nat.mul_comm]⟩
    · have eq := congrArg (fun x : Nat => x%2) e
      change 2*2^n % 2 = p*q % 2 at eq
      rw [Nat.mul_mod p q, Nat.mul_mod_right] at eq
      rw [show p%2 = 1 by omega,Nat.one_mul,Nat.mod_mod] at eq
      have hq : q = 2*(q/2) := by omega
      rw [hq,Nat.mul_left_comm] at e
      exact ih ⟨q/2,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩
theorem least86 (j : Nat) : ∃ k, Least (D j) (2^k) := by
  obtain ⟨p,h⟩ := least_exists _ (Nat.pow_pos (by decide : 0 < 2)) (periodic86 j).1
  obtain ⟨k,e⟩ := dyadic j (least_dvd h (periodic86 j).1)
  exact ⟨k,e ▸ h⟩
noncomputable def exponent (j : Nat) := Classical.choose (least86 j)
theorem minimal (j : Nat) : Least (D j) (2^exponent j) := Classical.choose_spec (least86 j)
noncomputable def peak : Nat → Nat
| 0 => exponent 0
| j+1 => max (peak j) (exponent (j+1))
theorem dominates (j i : Nat) (h : i ≤ j) : exponent i ≤ peak j := by
  induction j with
  | zero => have e : i = 0 := by omega
            simp [e,peak]
  | succ j ih =>
    rw [peak]
    by_cases e : i = j+1
    · subst i; omega
    have := ih (by omega); omega
theorem shared (j i : Nat) (h : i ≤ j) : Tail (D i) (2^peak j) := by
  have a := multiple (minimal i).2.1 (2^(peak j-exponent i))
  rw [← Nat.pow_add,Nat.add_sub_of_le (dominates j i h)] at a
  exact a
noncomputable def Q (m : Nat) := 2^peak (m+2)
theorem profile_bound (m : Nat) : m+2 ≤ 4^Q m := by
  obtain ⟨τ,h⟩ := common _ _ (shared (m+2))
  exact profile m τ (Q m) (Nat.pow_pos (by decide)) h
theorem record (m : Nat) (h : Q m < Q (m+1)) : Q (m+1) = Q m * 2 := by
  have t := drive (shared (m+2) (m+1) (by omega)) (shared (m+2) (m+2) (by omega)) (regrec (m+1))
  have b := (minimal (m+1+2)).2.2 _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) t
  unfold Q at *
  rw [peak.eq_2 (m+2)] at h ⊢
  cases Nat.le_total (exponent (m+2+1)) (peak (m+2)) with
  | inl a => rw [Nat.max_eq_left a] at h; omega
  | inr a =>
    rw [Nat.max_eq_right a] at h ⊢
    have lt : peak (m+2) < exponent (m+2+1) := by
      apply Nat.lt_of_le_of_ne a
      intro e; rw [e] at h; omega
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) lt
    rw [Nat.pow_succ] at z
    exact Nat.le_antisymm b z
theorem infinitely_many_doublings (N : Nat) :
    ∃ m ≥ N, Q m < Q (m+1) ∧ Q (m+1) = Q m * 2 := by
  apply Classical.byContradiction
  intro hn
  have b (k : Nat) : Q (N+k) ≤ Q N := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have h : Q (N+k+1) ≤ Q (N+k) := Nat.le_of_not_gt
        (fun a => hn ⟨N+k,by omega,a,record _ a⟩)
      exact Nat.le_trans h ih
  have e := Nat.pow_le_pow_right (by decide : 0 < 4) (b (4^Q N))
  have a := profile_bound (N+4^Q N)
  omega
end U2

/-! ## U3 -/

namespace U3
abbrev Rule := Bool → Bool → Bool → Bool
def a (g : Rule) : Nat → Int → Bool
| 0,i => decide (i = 0)
| t+1,i => g (a g t (i-1)) (a g t i) (a g t (i+1))
def tri (g : Rule) := ∀ t i, i < 0 → a g t i = false
def univ (g : Rule) := tri g ∧ ∀ t, a g t 0 = true
theorem triangular (g : Rule) :
    tri g ↔ g false false false = false ∧ g false false true = false := by
  constructor
  · intro h
    constructor
    · simpa [a] using h 1 (-2) (by decide)
    · simpa [a] using h 1 (-1) (by decide)
  · rintro ⟨h,k⟩ t
    induction t with
    | zero => intro i hi; simp [a, show i ≠ 0 by omega]
    | succ t ih =>
      intro i hi
      rw [a, ih _ (by omega), ih i hi]
      cases a g t (i+1) <;> assumption
theorem stationary (g : Rule) (h : tri g) (b : g false true false = true)
    (d : g true false false = false) (t : Nat) (i : Int) :
    a g t i = decide (i = 0) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [a, ih, ih, ih]
    obtain ⟨u,v⟩ := (triangular g).mp h
    by_cases h0 : i = 0
    · subst i; exact b
    by_cases h1 : i = 1
    · subst i; exact d
    by_cases h2 : i = -1
    · subst i; exact v
    simp [h0, show i-1 ≠ 0 by omega, show i+1 ≠ 0 by omega, u]
theorem classification (g : Rule) :
    univ g ↔ tri g ∧ g false true false = true ∧
      (g false true true = true ∨ g true false false = false) := by
  constructor
  · rintro ⟨h,k⟩
    have b : g false true false = true := k 1
    refine ⟨h,b,?_⟩
    have e := k 2
    rw [a, h 1 _ (by decide), k 1] at e
    change g false true (g true false false) = true at e
    cases q : g true false false with
    | false => exact Or.inr rfl
    | true => rw [q] at e; exact Or.inl e
  · rintro ⟨h,b,c⟩
    refine ⟨h,?_⟩
    intro t
    rcases c with c|c
    · induction t with
      | zero => rfl
      | succ t ih =>
        rw [a, h t _ (by decide), ih]
        cases a g t (0+1) <;> assumption
    · exact stationary g h b c t 0

def rule (r : Nat) : Rule := fun l m q => r.testBit (4*l.toNat+2*m.toNat+q.toNat)
def good (r : Nat) := decide (r%16 = 12 ∨ r%32 = 4)
theorem congruence (r : Nat) : univ (rule r) ↔ good r = true := by
  rw [classification, triangular]
  unfold rule good
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_false_iff_not]
  simp
  omega
set_option maxRecDepth 4096 in
theorem count : ((List.range 256).filter good).length = 24 := by decide
end U3

/-! ## U4 -/

namespace U4
abbrev Series := Nat → Int
abbrev Row := Int → Series
def source (b c : Series) (k : Nat) :=
  ((List.range k).map (fun i => b i * c (k-1-i))).sum
def step (r : Row) (x : Int) (k : Nat) :=
  r (x-1) k + r x k + r (x+1) k + source (r x) (r (x+1)) k
def agree (K : Nat) (r s : Row) := ∀ x k, k ≤ K → r x k = s x k
theorem lower (b c d e : Series) (k : Nat)
    (h : ∀ i < k, b i = d i) (j : ∀ i < k, c i = e i) :
    source b c k = source d e k := by
  unfold source
  congr 1
  apply List.map_congr_left
  intro i hi
  have a := List.mem_range.mp hi
  rw [h i a, j _ (by omega)]
theorem closed (K : Nat) (r s : Row) (h : agree K r s) : agree K (step r) (step s) := by
  intro x k hk
  unfold step
  rw [h _ _ hk,h _ _ hk,h _ _ hk]
  congr 1
  apply lower <;> intro i hi <;> apply h <;> omega
def cut (K : Nat) (r : Row) : Row := fun x k => if k ≤ K then r x k else 0
def run (f : Row → Row) (r : Row) : Nat → Row
| 0 => r
| t+1 => f (run f r t)
theorem tower (K : Nat) (r : Row) (t : Nat) :
    agree K (run step r t) (run (fun s => cut K (step s)) (cut K r) t) := by
  induction t with
  | zero => intro x k hk; simp [run,cut,hk]
  | succ t ih =>
    intro x k hk
    simpa [run,cut,hk] using closed K _ _ ih x k hk
theorem layer0 (r : Row) (x : Int) :
    step r x 0 = r (x-1) 0 + r x 0 + r (x+1) 0 := by simp [step,source]
def coeff : Nat → Nat → Nat
| 0,0 => 1
| 0,_+1 => 0
| _+1,0 => 0
| k+1,r+1 => coeff k r + (if k = 0 then 0 else coeff (k-1) r)
def bin : Nat → Nat → Nat
| _,0 => 1
| 0,_+1 => 0
| n+1,k+1 => bin n k + bin n (k+1)
theorem diagonal (r : Nat) : coeff r r = 1 ∧ ∀ k < r, coeff k r = 0 := by
  induction r with
  | zero => exact ⟨rfl,by omega⟩
  | succ r ih =>
    constructor
    · rw [coeff,ih.1]; split
      · rfl
      · rw [ih.2 _ (by omega)]
    · intro k h
      cases k with
      | zero => rfl
      | succ k =>
        rw [coeff, ih.2 _ (by omega), ih.2 _ (by omega)]
        simp
theorem closedForm (r d : Nat) : coeff (r+d) r = bin r d := by
  induction r generalizing d with
  | zero => cases d <;> rfl
  | succ r ih =>
    cases d with
    | zero => exact (diagonal (r+1)).1
    | succ d =>
      rw [show r+1+(d+1) = (r+d+1)+1 by omega, coeff, ite_eq_right (by omega),
          Nat.add_sub_cancel, ih, bin, Nat.add_comm, Nat.add_assoc r d 1, ih]
end U4

/-! ## U5 -/

namespace U5
abbrev Seq := Nat → Int
def bin : Nat → Nat → Int
| _,0 => 1
| 0,_+1 => 0
| n+1,k+1 => bin n k + bin n (k+1)
def delta (u : Seq) : Seq := fun i => u (i+1) - u i
def diff (u : Seq) : Nat → Seq
| 0 => u
| k+1 => delta (diff u k)
theorem uniqueness (b : Nat → Seq) (b0 : ∀ i, b 0 i = 1)
    (init : ∀ k, b (k+1) 0 = 0) (h : ∀ k, delta (b (k+1)) = b k)
    (k i : Nat) : b k i = bin i k := by
  induction k generalizing i with
  | zero => rw [b0,bin]
  | succ k ih =>
    induction i with
    | zero => exact init k
    | succ i e =>
      have q := congrFun (h k) i
      unfold delta at q
      rw [ih] at q
      rw [bin]; omega
def sum (f : Seq) : Nat → Int
| 0 => 0
| n+1 => sum f n + f n
def eval (u : Seq) (n : Nat) := sum (fun k => bin n k * u k) (n+1)
theorem vanish (n : Nat) : bin n (n+1) = 0 := by
  suffices ∀ k > n, bin n k = 0 from this _ (by omega)
  induction n with
  | zero => intro k hk; cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [bin, ih k (by omega), ih (k+1) (by omega)]; rfl
theorem pascal (u : Seq) (n m : Nat) :
    sum (fun k => bin (n+1) k * u k) (m+1) =
    sum (fun k => bin n k * u k) (m+1) + sum (fun k => bin n k * u (k+1)) m := by
  induction m with
  | zero => simp [sum,bin]
  | succ m ih =>
    rw [sum, ih,  sum.eq_2 (fun k => bin n k * u k) (m+1),  sum.eq_2 (fun k => bin n k * u (k+1)) m,
        bin, Int.add_mul]; omega
theorem next (u : Seq) (n : Nat) :
    eval u (n+1) = eval u n + eval (fun k => u (k+1)) n := by
  unfold eval
  rw [pascal, sum.eq_2 (fun k => bin n k * u k) (n+1), vanish, Int.zero_mul, Int.add_zero]
theorem newton (u : Seq) (n j : Nat) :
    eval (fun k => diff u k j) n = u (j+n) := by
  induction n generalizing u with
  | zero => simp [eval,sum,bin,diff]
  | succ n ih =>
    have e (k : Nat) : diff u (k+1) = diff (delta u) k := by
      induction k with
      | zero => rfl
      | succ k hk => rw [diff, hk, diff.eq_2 (delta u)]
    rw [next, ih, show (fun k => diff u (k+1) j) = (fun k => diff (delta u) k j) by
      funext k; rw [e], ih]
    unfold delta; rw [← Nat.add_assoc]; omega
end U5

/-! ## U6 -/

namespace U6
def wolfram (r : Nat) (a b c : Bool) :=
  r.testBit (4*a.toNat+2*b.toNat+c.toNat)
theorem anf (a b c : Bool) :
    wolfram 110 a b c = (b ^^ c ^^ (b && c) ^^ (a && b && c)) := by decide +revert
theorem switch (a b c : Bool) :
    wolfram 110 a b c = (if a then b ^^ c else b || c) := by decide +revert
abbrev V (n : Nat) := Fin n → Bool
def zero : V n := fun _ => false
def unit (j : Fin n) : V n := fun i => decide (i = j)
def le (u v : V n) := ∀ j, u j = true → v j = true
def parity : (n : Nat) → V n → Bool
| 0, _ => false
| n+1, v => v 0 ^^ parity n (fun i => v i.succ)
theorem parity_zero (n : Nat) : parity n zero = false := by
  induction n with
  | zero => rfl
  | succ n ih => change (false ^^ parity n zero) = false; rw [ih]; rfl
theorem parity_unit {n : Nat} (j : Fin n) : parity n (unit j) = true := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have e : (fun i : Fin n => unit (0 : Fin (n+1)) i.succ) = zero := by
        funext i; simp [unit, zero]; exact Fin.succ_ne_zero _
      rw [parity, e, parity_zero]; rfl
    | succ j =>
      have e : (fun i : Fin n => unit j.succ i.succ) = unit j := by
        funext i; simp [unit]
      rw [parity, e, ih]; simp [unit]; exact Ne.symm (Fin.succ_ne_zero _)
def mixed (g : Bool → V n → Bool) (j : Fin n) :=
  g false zero ^^ g false (unit j) ^^ g true zero ^^ g true (unit j)
open Classical
noncomputable def family (x : Bool) (v : V n) :=
  if x then parity n v else decide (v ≠ zero)
def conditions (g : Bool → V n → Bool) :=
  (∀ v, g true v = parity n v) ∧
  (∀ u v, le u v → g false u = true → g false v = true) ∧
  ∀ j, mixed g j = false
theorem unit_ne (j : Fin n) : unit j ≠ zero := by
  intro h; have e := congrFun h j; simp [unit, zero] at e
theorem rigidity (hn : 0 < n) (g : Bool → V n → Bool) :
    conditions g ↔ g = family := by
  constructor
  · rintro ⟨hp, hm, hc⟩
    have hu (j : Fin n) : g false zero = false ∧ g false (unit j) = true := by
      have e := hc j
      rw [mixed, hp, hp, parity_zero, parity_unit] at e
      have f := hm zero (unit j) (by simp [le, zero])
      cases a : g false zero <;> cases b : g false (unit j) <;> simp_all only [Bool.false_xor, Bool.xor_false, Bool.true_xor, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, and_self]
    funext x v
    cases x with
    | true => exact hp v
    | false =>
      by_cases h : v = zero
      · subst v; simp [family, (hu ⟨0, hn⟩).1]
      have ex : ∃ j, v j = true := by
        apply Classical.byContradiction; intro he
        apply h; funext j; cases e : v j with
        | false => rfl
        | true => exact False.elim (he ⟨j,e⟩)
      obtain ⟨j, hj⟩ := ex
      have e : le (unit j) v := by
        intro i hi; simp [unit] at hi; subst i; exact hj
      simpa [family,h] using hm _ _ e (hu j).2
  · rintro rfl
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro u v huv
      simp only [family, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      intro h e; subst v; apply h; funext j
      have a := huv j; simp [zero] at a; exact a
    · intro j; simp [mixed, family, unit_ne, parity_zero, parity_unit]
theorem nonpermutivity :
    wolfram 110 false false false = wolfram 110 true false false ∧
    wolfram 110 false true false = wolfram 110 false true true ∧
    wolfram 110 false false true = wolfram 110 false true true ∧
    wolfram 110 false false true ≠ wolfram 110 true false false ∧
    (∀ b c, wolfram 30 false b c ≠ wolfram 30 true b c) ∧
    (∀ a, wolfram 22 a true true = false ∧ wolfram 22 true a true = false ∧
      wolfram 22 true true a = false) := by decide
end U6

/-! ## Newton -/

namespace Newton
open U2
abbrev S := Nat → Bool
def plus (f g : S) : S := fun i => f i ^^ g i
def sh (f : S) : S := fun i => f (i+1)
def nilS : S := fun _ => false
def inc (f : S) : S
| 0 => false
| i+1 => f i
def pre (f : S) : S
| 0 => false
| i+1 => pre f i ^^ f i
theorem add (f g : S) (k : Nat) :
    newton (plus f g) k = (newton f k ^^ newton g k) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have e : delta (plus f g) = plus (delta f) (delta g) := by
      funext i; simp only [delta,plus]
      cases f i <;> cases f (i+1) <;> cases g i <;> cases g (i+1) <;> rfl
    rw [newton,e,ih,newton.eq_2 f,newton.eq_2 g]
theorem zero : newton nilS = nilS := by
  funext i; induction i with
  | zero => rfl
  | succ i ih => rw [newton,show delta nilS = nilS by rfl,ih]; rfl
theorem exchange (f : S) : delta (newton f) = newton (sh f) := by
  funext i
  have e : sh f = plus (delta f) f := by funext j; simp [plus,delta,sh]
  rw [e,add]; rfl
theorem inverse (f : S) (k : Nat) : newton (newton f) k = f k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [newton,exchange,ih]; rfl
theorem inv (f : S) : newton (newton f) = f := funext (inverse f)
theorem localN (f g : S) (n : Nat) (h : ∀ i ≤ n, f i = g i) :
    newton f n = newton g n := by
  induction n generalizing f g with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    rw [newton,newton.eq_2 g]; apply ih; intro i hi
    unfold delta; rw [h _ (by omega),h i (by omega)]
theorem window (f g : S) (n : Nat) :
    (∀ i < n, newton g i = f i) ↔ (∀ i < n, g i = newton f i) := by
  constructor
  · intro h i hi; rw [← inverse g i]; exact localN _ _ _ (fun j hj => h j (by omega))
  · intro h i hi; rw [← inverse f i]; exact localN _ _ _ (fun j hj => h j (by omega))
theorem increment (f : S) : newton (inc f) = pre (newton f) := by
  funext k
  have e := exchange (inc f)
  rw [show sh (inc f) = f by rfl] at e
  induction k with
  | zero => rfl
  | succ k ih =>
    have a := congrFun e k
    unfold delta at a
    rw [pre,← ih,← a]
    cases newton (inc f) k <;> cases newton (inc f) (k+1) <;> rfl
theorem carry (f : S) : newton (inc (newton f)) = pre f := by rw [increment,inv]
def ev (f : S) : S := fun n => f (2*n)
def od (f : S) : S := fun n => f (2*n+1)
theorem even (f : S) (n : Nat) : newton f (2*n) = newton (ev f) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,newton,newton,ih,newton.eq_2 (ev f)]
    have a : ev (delta (delta f)) = delta (ev f) := by
      funext i; simp only [ev,delta,Nat.mul_succ]
      change ((f (2*i+2) ^^ f (2*i+1)) ^^ (f (2*i+1) ^^ f (2*i))) = _
      cases f (2*i+2) <;> cases f (2*i+1) <;> cases f (2*i) <;> rfl
    rw [a]
theorem odd (f : S) (n : Nat) :
    newton f (2*n+1) = (newton (ev f) n ^^ newton (od f) n) := by
  rw [newton,even,show ev (delta f) = plus (od f) (ev f) by rfl,add,Bool.xor_comm]
def below (f : S) (p : Nat) := ∀ i ≥ p, f i = false
theorem halve (f : S) (p : Nat) : Per f (2*p) ↔ Per (ev f) p ∧ Per (od f) p := by
  constructor
  · intro h
    constructor <;> intro i <;> simp only [ev,od,Nat.mul_add,show 2*i+2*p+1=2*i+1+2*p by omega] <;> apply h
  · rintro ⟨a,b⟩ i
    have e := a (i/2)
    have d := b (i/2)
    unfold ev at e; unfold od at d
    by_cases h : i%2=0
    · rwa [show 2*(i/2+p)=i+2*p by omega,show 2*(i/2)=i by omega] at e
    · rwa [show 2*(i/2+p)+1=i+2*p by omega,show 2*(i/2)+1=i by omega] at d
theorem period (f : S) (n : Nat) : Per f (2^n) ↔ below (newton f) (2^n) := by
  induction n generalizing f with
  | zero =>
    constructor
    · intro h i hi
      have a : delta f = nilS := by funext j; simp [delta,h j,nilS]
      cases i with
      | zero => simp at hi
      | succ i => rw [newton,a,zero];rfl
    · intro h i
      have a : newton (delta f) = nilS := funext fun j => h (j+1) (by simp)
      have b : delta f = nilS := by rw [← inv (delta f),a,zero]
      have e := congrFun b i
      simp only [delta,nilS] at e
      rw [Nat.pow_zero]
      cases x : f (i+1) <;> cases y : f i <;> simp [x,y] at e ⊢
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm,halve,ih,ih]
    generalize 2^n = p
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases h : i%2=0
      · rw [show i=2*(i/2) by omega,even,a _ (by omega)]
      · rw [show i=2*(i/2)+1 by omega,odd,a _ (by omega),b _ (by omega)];rfl
    · intro h
      constructor
      · intro i hi; rw [← even,h _ (by omega)]
      · intro i hi
        have e := h (2*i+1) (by omega)
        rw [odd,← even,h _ (by omega),Bool.false_xor] at e;exact e
theorem pure_tail {f : S} {p q : Nat} (hp : 0 < p) (h : Per f p) (t : Tail f q) : Per f q := by
  obtain ⟨τ,b⟩ := t
  have move (i k : Nat) : f (i+p*k) = f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  intro i
  have l := Nat.mul_le_mul_right τ hp
  rw [← move (i+q) τ,show i+q+p*τ=i+p*τ+q by omega,b _ (by omega),move]
theorem exact_period (f : S) (n : Nat) (h : below (newton f) (2^n))
    (least : ∀ j < n, ¬ below (newton f) (2^j)) :
    Per f (2^n) ∧ Least f (2^n) := by
  have a := (period f n).mpr h
  have b : Tail f (2^n) := ⟨0,fun i _ => a i⟩
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  obtain ⟨p,hp⟩ := least_exists _ pos b
  obtain ⟨k,rfl⟩ := dyadic n (least_dvd hp b)
  have l : n ≤ k := Nat.le_of_not_gt (fun lt =>
    least k lt ((period f k).mp (pure_tail pos a hp.2.1)))
  exact ⟨a,pos,b,fun q hq t => Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (hp.2.2 q hq t)⟩
theorem finite_support (s : S) (n : Nat) (h : below s (2^n))
    (least : ∀ j < n, ¬ below s (2^j)) :
    Per (newton s) (2^n) ∧ Least (newton s) (2^n) := by
  apply exact_period <;> rw [inv] <;> assumption
def pulse (q : Nat) : S := fun i => decide (i=q)
def total (u : S) : Nat → Bool
| 0 => false
| n+1 => total u n ^^ u n
def bin : Nat → Nat → Bool
| _,0 => true
| 0,_+1 => false
| n+1,k+1 => bin n k ^^ bin n (k+1)
theorem outsideBin (n k : Nat) (h : n < k) : bin n k = false := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [bin,ih k (by omega),ih (k+1) (by omega)]; rfl
def eval (u : S) (n : Nat) := total (fun k => bin n k && u k) (n+1)
theorem dot (u : S) (n m : Nat) :
    total (fun k => bin (n+1) k && u k) (m+1) =
    (total (fun k => bin n k && u k) (m+1) ^^ total (fun k => bin n k && u (k+1)) m) := by
  induction m with
  | zero => simp [total,bin]
  | succ m ih =>
    rw [total,ih,total.eq_2 (fun k => bin n k && u k) (m+1),
        total.eq_2 (fun k => bin n k && u (k+1)) m,bin]
    generalize total _ (m+1) = a
    generalize total _ m = b
    cases bin n m <;> cases bin n (m+1) <;> cases u (m+1) <;> cases a <;> cases b <;> rfl
theorem binomial (u : S) (n : Nat) : eval u n = newton u n := by
  induction n generalizing u with
  | zero => simp [eval,total,bin,newton]
  | succ n ih =>
    have e : eval u (n+1) = (eval u n ^^ eval (sh u) n) := by
      unfold eval sh
      rw [dot,total.eq_2 (fun k => bin n k && u k) (n+1),outsideBin n _ (by omega)]
      simp
    rw [e,ih,ih,← exchange]; simp [delta,Bool.xor_comm]
theorem singleton (q n : Nat) : newton (pulse q) n = bin n q := by
  rw [← binomial]; unfold eval
  have e (k : Nat) : total (fun r => bin n r && pulse q r) k =
      if q < k then bin n q else false := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [total,ih]
      by_cases a : k=q
      · subst k; simp [pulse]
      · simp [pulse,a,show q < k+1 ↔ q < k by omega]
  rw [e];split
  · rfl
  · exact (outsideBin _ _ (by omega)).symm
end Newton

/-! ## Algebra -/

namespace Algebra
open Newton U2
theorem sub_even (n k : Nat) :
    (k &&& (2*n) = k) ↔ k%2=0 ∧ (k/2 &&& n = k/2) := by
  have a := Nat.and_div_two (a:=k) (b:=2*n)
  have b := Nat.and_mod_two_eq_one (a:=k) (b:=2*n)
  rw [show 2*n/2=n by omega] at a
  omega
theorem sub_odd (n k : Nat) :
    (k &&& (2*n+1) = k) ↔ (k/2 &&& n = k/2) := by
  have a := Nat.and_div_two (a:=k) (b:=2*n+1)
  have b := Nat.and_mod_two_eq_one (a:=k) (b:=2*n+1)
  rw [show (2*n+1)/2=n by omega] at a; omega
theorem bitLucas (n k : Nat) : newton (pulse k) n = decide (k &&& n = k) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    have a : ev (pulse k) = if k%2=0 then pulse (k/2) else nilS := by
      funext i; split <;> simp [ev,pulse,nilS] <;> omega
    have b : od (pulse k) = if k%2=0 then nilS else pulse (k/2) := by
      funext i; split <;> simp [od,pulse,nilS] <;> omega
    by_cases hz : n=0
    · subst n; simp [newton,pulse,eq_comm]
    by_cases h : n%2=0
    · obtain ⟨j,rfl⟩ : ∃ j,n=2*j := ⟨n/2,by omega⟩
      rw [even,a]
      have e := ih j (by omega) (k/2)
      split <;> simp_all only [sub_even,zero,nilS,decide_false,true_and,false_and]
    · obtain ⟨j,rfl⟩ : ∃ j,n=2*j+1 := ⟨n/2,by omega⟩
      rw [odd,a,b]
      simp only [sub_odd]
      split <;> simp [ih j (by omega),zero,nilS]
theorem lucas (n k : Nat) : bin n k = decide (k &&& n = k) := by rw [← singleton,bitLucas]
def prod (f g : S) : S := fun i => f i && g i
def conv (f g : S) : S := newton (prod (newton f) (newton g))
theorem diagonal (f g : S) : newton (conv f g) = prod (newton f) (newton g) := inv _
theorem unionSub (i j n : Nat) :
    (i ||| j) &&& n = i ||| j ↔ i &&& n = i ∧ j &&& n = j := by
  have absorb (x y : Nat) : x &&& (x ||| y) = x := by
    apply Nat.eq_of_testBit_eq; intro k; simp; exact Or.inl
  constructor
  · intro h
    constructor
    · calc
        _ = (i &&& (i ||| j)) &&& n := by rw [absorb]
        _ = i := by rw [Nat.and_assoc,h,absorb]
    · rw [Nat.or_comm] at h
      calc
        _ = (j &&& (j ||| i)) &&& n := by rw [absorb]
        _ = j := by rw [Nat.and_assoc,h,absorb]
  · rintro ⟨a,b⟩; rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm n i,Nat.and_comm n j,a,b]
theorem singleton_or (i j : Nat) : conv (pulse i) (pulse j) = pulse (i ||| j) := by
  suffices h : newton (conv (pulse i) (pulse j)) = newton (pulse (i ||| j)) by rw [← inv (conv _ _),h,inv]
  rw [diagonal]; funext n; simp [prod,bitLucas,unionSub]
theorem nonmultiplicative :
    inc (conv (pulse 1) (pulse 2)) = pulse 4 ∧
    conv (inc (pulse 1)) (inc (pulse 2)) = pulse 3 ∧ pulse 4 ≠ pulse 3 := by
  have e (k : Nat) : inc (pulse k) = pulse (k+1) := by
    funext j; cases j <;> simp [inc,pulse]
  rw [singleton_or,e,e,e,singleton_or]
  exact ⟨rfl,rfl,fun h => by have := congrFun h 4; contradiction⟩
theorem source_factor (f g : S) (n : Nat) :
    (!newton (plus (plus f g) (conv f g)) n) =
    ((!newton f n) && (!newton g n)) := by
  rw [add,add,diagonal]; unfold prod
  cases newton f n <;> cases newton g n <;> rfl
def terms (f : Nat → S) : List Nat → S
| [] => pulse 0
| i::is => conv (f i) (terms f is)
def anf (f : Nat → S) : List (List Nat) → S
| [] => nilS
| l::ls => plus (terms f l) (anf f ls)
def value (f : Nat → S) (t : Nat) : List (List Nat) → Bool
| [] => false
| l::ls => l.all (fun i => f i t) ^^ value f t ls
theorem mono (f : Nat → S) (t : Nat) (l : List Nat) :
    newton (terms (fun i => newton (f i)) l) t = l.all (fun i => f i t) := by
  induction l with
  | nil => simp [terms,bitLucas]
  | cons i l ih => rw [terms,diagonal,List.all_cons]; unfold prod; rw [inverse,ih]
theorem polynomial (f : Nat → S) (t : Nat) (ls : List (List Nat)) :
    newton (anf (fun i => newton (f i)) ls) t = value f t ls := by
  induction ls with
  | nil => rw [anf,zero]; rfl
  | cons l ls ih => rw [anf,add,mono,ih,value]
def start (b : Bool) : S := fun k => b && pulse 0 k
theorem universal (f : Nat → S) (d : S) (ls : List (List Nat))
    (h : ∀ t, delta d t = value f t ls) :
    newton d = plus (start (d 0)) (inc (anf (fun i => newton (f i)) ls)) := by
  have a : delta d = newton (anf (fun i => newton (f i)) ls) := by
    funext i; rw [polynomial,h]
  funext k
  cases k with
  | zero => simp [newton,plus,start,inc,pulse]
  | succ k => rw [newton,a,inverse];simp [plus,start,inc,pulse]
theorem rotated (v : Int) (g : (Nat → Bool) → Bool) (a : Nat → Int → Bool)
    (e : ∀ n x, a (n+1) x = g (fun j => a n (x-v+j))) (m : Int) (n : Nat) :
    let b := fun (i : Int) (t : Nat) => a t (t*v-i+1)
    b m (n+1) = g (fun j => b (m-j) n) := by
  dsimp; rw [e]; congr 1; funext j; congr 1
  rw [Int.add_mul,Int.one_mul]; omega
theorem extinction (N : Nat) (h : 0 < N) :
    (∀ m ≥ 2*N, ∀ k < N, newton (diag m) k = false) ∧
    newton (diag (2*N-1)) (N-1) = true := by
  constructor
  · intro m hm k hk; exact (min_support m (by omega)).2 _ (by omega)
  · rw [show N-1=(2*N-1)/2 by omega]; exact (min_support _ (by omega)).1
end Algebra

/-! ## Drivers -/

namespace Drivers
open U2 Newton
def From (f : S) (p t : Nat) := ∀ i ≥ t, f (i+p) = f i
def Off (f : S) := ∃ t, ∀ i ≥ t, f i = false
def oddTail (f : S) (p : Nat) := ∃ t, From f p t ∧ total (fun i => f (t+i)) p = true
theorem integrate (u w : S) (t : Nat) (recw : ∀ i ≥ t, w (i+1) = (u i ^^ w i)) (k : Nat) :
    w (t+k) = (total (fun i => u (t+i)) k ^^ w t) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [← Nat.add_assoc,recw _ (by omega),ih,total]
    generalize total _ k = x
    cases u (t+k) <;> cases w t <;> cases x <;> rfl
theorem transport (u w : S) (t p : Nat) (hu : From u p t)
    (recw : ∀ i ≥ t, w (i+1) = (u i ^^ w i)) (j : Nat) (hj : t ≤ j) :
    w (j+p) = (total (fun i => u (t+i)) p ^^ w j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero => exact integrate u w t recw p
  | succ k ih =>
    let j := t+k
    change w (j+1+p) = (_ ^^ w (j+1))
    rw [show j+1+p=j+p+1 by omega,recw _ (by omega),hu _ (by omega),ih,recw j (by omega)]
    generalize total _ p = x
    cases x <;> cases u j <;> cases w j <;> rfl
theorem inactive (u w : S) (t p : Nat) (hp : Least u p) (hu : From u p t)
    (recw : ∀ i ≥ t, w (i+1) = (u i ^^ w i)) :
    Least w (if total (fun i => u (t+i)) p then 2*p else p) := by
  have backw (q : Nat) (h : Tail w q) : p ∣ q := by
    obtain ⟨s,a⟩ := h
    apply least_dvd hp
    refine ⟨s+t,?_⟩
    intro i hi
    have e := a (i+1) (by omega)
    rw [show i+1+q=i+q+1 by omega,recw _ (by omega),recw i (by omega),a i (by omega)] at e
    cases b : u (i+q) <;> cases c : u i <;> cases d : w i <;> simp [b,c,d] at e ⊢
  have pos := hp.1
  have a := transport u w t p hu recw
  split
  next b =>
    rw [b] at a
    refine ⟨by omega,⟨t,?_⟩,?_⟩
    · intro i hi; rw [show i+2*p=i+p+p by omega,a _ (by omega),a i hi]; simp
    · intro q hq h
      obtain ⟨k,e⟩ := backw q h
      by_cases c : k = 1
      · rw [c,Nat.mul_one] at e
        subst q
        obtain ⟨s,g⟩ := h
        have f := g (s+t) (by omega)
        rw [a _ (by omega)] at f
        cases d : w (s+t) <;> simp [d] at f
      have nz : 0 < k := Nat.pos_of_ne_zero (by intro l; rw [l,Nat.mul_zero] at e; omega)
      rw [e,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  next b =>
    simp at b
    rw [b] at a
    exact ⟨pos,⟨t,fun i hi => by simpa using a i hi⟩,
      fun q hq h => Nat.le_of_dvd hq (backw q h)⟩
theorem recover (j t : Nat) :
    D j t = (D (j+2) (t+1) ^^ (D (j+1) t || D (j+2) t)) := by rw [regrec]; simp
theorem earlier (j p : Nat) (a : Tail (D (j+1)) p) (b : Tail (D (j+2)) p) :
    Tail (D j) p := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  refine ⟨s+t,?_⟩
  intro i hi
  rw [recover j (i+p),recover j i,show i+p+1=i+1+p by omega,
    v (i+1) (by omega),u _ (by omega),v _ (by omega)]
theorem allEarlier (j p : Nat) (a : Tail (D j) p) (b : Tail (D (j+1)) p) :
    ∀ i ≤ j+1, Tail (D i) p := by
  induction j with
  | zero =>
    intro i hi
    cases i with
    | zero => exact a
    | succ i => have h : i = 0 := by omega
                subst i; exact b
  | succ j ih =>
    intro i hi
    by_cases h : i=j+2
    · subst i; exact b
    exact ih (earlier _ _ a b) a i (by omega)
noncomputable def π (j : Nat) := 2^exponent j
theorem minπ (j : Nat) : Least (D j) (π j) := minimal j
theorem raises (i k : Nat) (h : exponent i ≤ k) : Tail (D i) (2^k) := by
  have e := multiple (minimal i).2.1 (2^(k-exponent i))
  rw [← Nat.pow_add,Nat.add_sub_of_le h] at e; exact e
theorem peak_attained (j : Nat) : ∃ i ≤ j, peak j = exponent i := by
  induction j with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ j ih =>
    rw [peak]
    obtain ⟨i,a,b⟩ := ih
    by_cases h : peak j ≤ exponent (j+1)
    · exact ⟨j+1,by omega,Nat.max_eq_right h⟩
    exact ⟨i,by omega,by omega⟩
theorem pair_max (j : Nat) : 2^peak (j+1) = max (π j) (π (j+1)) := by
  let k := max (exponent j) (exponent (j+1))
  have a := allEarlier j _ (raises j k (Nat.le_max_left _ _)) (raises (j+1) k (Nat.le_max_right _ _))
  have b : 2^k = max (π j) (π (j+1)) := by
    unfold k π
    rcases Nat.le_total (exponent j) (exponent (j+1)) with c|c
    · rw [Nat.max_eq_right c,Nat.max_eq_right (Nat.pow_le_pow_right (by decide) c)]
    · rw [Nat.max_eq_left c,Nat.max_eq_left (Nat.pow_le_pow_right (by decide) c)]
  apply Nat.le_antisymm
  · obtain ⟨i,h,e⟩ := peak_attained (j+1)
    rw [← b,e]; exact (minimal i).2.2 _ (Nat.pow_pos (by decide)) (a i h)
  · exact Nat.max_le.mpr ⟨Nat.pow_le_pow_right (by decide) (dominates _ j (by omega)),
        Nat.pow_le_pow_right (by decide) (dominates _ (j+1) (by omega))⟩
theorem peak_step (j : Nat) : 2^peak (j+1) = max (2^peak j) (π (j+1)) := by
  rw [peak]; unfold π
  rcases Nat.le_total (peak j) (exponent (j+1)) with c|c
  · rw [Nat.max_eq_right c,Nat.max_eq_right (Nat.pow_le_pow_right (by decide) c)]
  · rw [Nat.max_eq_left c,Nat.max_eq_left (Nat.pow_le_pow_right (by decide) c)]
theorem reset (j p : Nat) (a : Tail (D j) p) (b : Tail (D (j+1)) p)
    (h : ¬ Off (D (j+1))) : Tail (D (j+2)) p := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  have ex : ∃ i ≥ s+t, D (j+1) i = true := by
    apply Classical.byContradiction; intro q
    apply h; refine ⟨s+t,?_⟩; intro i hi
    cases e : D (j+1) i with
    | false => rfl
    | true => exact False.elim (q ⟨i,hi,e⟩)
  obtain ⟨i,hi,one⟩ := ex
  have e := active _ _ _ p i (fun k hk => u k (by omega))
    (fun k hk => v k (by omega)) (regrec j) one
  refine ⟨i+1,?_⟩; intro k hk
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk; exact e l
theorem no_growth (j : Nat) (h : ¬ Off (D (j+1))) :
    π (j+2) ∣ Nat.lcm (π j) (π (j+1)) ∧ 2^peak (j+2) = 2^peak (j+1) := by
  have raiseD (i P : Nat) (d : π i ∣ P) : Tail (D i) P := by
    obtain ⟨k,rfl⟩ := d; exact multiple (minπ i).2.1 _
  constructor
  · exact least_dvd (minπ _) (reset j _ (raiseD _ _ (Nat.dvd_lcm_left _ _))
        (raiseD _ _ (Nat.dvd_lcm_right _ _)) h)
  · have a := reset j _ (shared (j+1) j (by omega)) (shared (j+1) (j+1) (by omega)) h
    exact (peak_step (j+1)).trans (Nat.max_eq_left ((minπ _).2.2 _ (Nat.pow_pos (by decide)) a))
theorem dormant (j t : Nat) (off : ∀ i ≥ t, D (j+1) i = false)
    (per : From (D j) (π j) t) :
    π (j+2) = (if total (fun i => D j (t+i)) (π j) then 2*π j else π j) := by
  have e := inactive (D j) (D (j+2)) t _ (minπ j) per (by
    intro i hi; rw [regrec,off i hi,Bool.false_or])
  have a := minπ (j+2)
  exact Nat.le_antisymm (a.2.2 _ e.1 e.2.1) (e.2.2 _ a.1 a.2.1)
theorem odd_shift (u : S) (p t : Nat) (a : From u p t) (k : Nat) :
    total (fun i => u (t+k+i)) p = total (fun i => u (t+i)) p := by
  let w := pre u
  have h (s : Nat) (i : Nat) (_ : i ≥ s) : w (i+1) = (u i ^^ w i) := by
    unfold w; rw [pre,Bool.xor_comm]
  have e := transport u w t p a (h t) (t+k) (by omega)
  rw [integrate u w (t+k) (h _) p] at e
  generalize total _ p = x at e ⊢
  generalize total _ p = y at e ⊢
  cases x <;> cases y <;> cases c : w (t+k) <;> simp [c] at e ⊢
theorem criterion (j : Nat) :
    2^peak (j+1) < 2^peak (j+2) ↔ Off (D (j+1)) ∧ oddTail (D j) (π j) := by
  by_cases a : Off (D (j+1))
  · obtain ⟨s,hs⟩ := a
    have low : 2^peak (j+1) = π j := by
      have u : Tail (D (j+1)) (π j) := ⟨s,fun i hi => by rw [hs _ (by omega),hs _ hi]⟩
      rw [pair_max,Nat.max_eq_left ((minπ _).2.2 _ (minπ j).1 u)]
    rw [peak_step (j+1),low]
    have pos := (minπ j).1
    constructor
    · intro lt
      obtain ⟨t,ht⟩ := (minπ j).2.1
      have p : From (D j) (π j) (t+s) := fun i hi => ht i (by omega)
      refine ⟨⟨s,hs⟩,t+s,p,?_⟩
      rw [dormant j (t+s) (fun i hi => hs i (by omega)) p] at lt
      split at lt <;> first | assumption | omega
    · rintro ⟨_,t,ht,par⟩
      rw [dormant j (t+s) (fun i hi => hs i (by omega)) (fun i hi => ht i (by omega)),
        odd_shift _ _ _ ht s,par,ite_eq_left rfl]
      omega
  · rw [(no_growth j a).2]; simp [a]
theorem transient (m p t : Nat) (hp : 0 < p) (h : From (D (m+2)) p t)
    (nz : ∃ i ≥ t, D (m+2) i = true) : m ≤ 2*(t+p-1) := by
  have zeroPart (i : Nat) (hi : 2*i < m) : D (m+2) i = false := by
    unfold D; rw [mirror,right _ _ (by omega)]
  have e (i : Nat) (hi : t ≤ i) (a : D (m+2) i = true) :
      ∃ s ≥ t, s < t+p ∧ D (m+2) s = true := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases b : i < t+p
      · exact ⟨i,hi,b,a⟩
      apply ih (i-p) (by omega) (by omega)
      rw [← h (i-p) (by omega),Nat.sub_add_cancel (by omega),a]
  obtain ⟨i,hi,one⟩ := nz
  obtain ⟨s,_,lt,act⟩ := e i hi one
  apply Nat.le_of_not_gt; intro q
  rw [zeroPart s (by omega)] at act; contradiction
end Drivers

/-! ## Blocks -/

namespace Blocks
open U2 Newton Algebra
def B (v m : Nat) : S := fun x => decide ((x ^^^ (x &&& m)) = v)
def G (v m : Nat) : S := fun n => decide (v &&& n = v ∧ m &&& n = 0)
theorem chop (x y : Nat) : x = y ↔ x/2 = y/2 ∧ x%2 = y%2 := by omega
theorem bbit (v m x : Nat) :
    B v m x = (decide ((if m%2=1 then 0 else x%2) = v%2) && B (v/2) (m/2) (x/2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [B,decide_eq_true_eq,Bool.and_eq_true]
  rw [chop (x ^^^ _),Nat.xor_div_two,Nat.and_div_two]
  have h := Nat.xor_mod_two_eq_one (a:=x) (b:=x &&& m)
  rw [Nat.and_mod_two_eq_one] at h; split <;> omega
theorem gbit (v m x : Nat) :
    G v m x = (decide ((v%2=0 ∨ x%2=1) ∧ (m%2=0 ∨ x%2=0)) &&
      G (v/2) (m/2) (x/2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [G,decide_eq_true_eq,Bool.and_eq_true]
  rw [chop (v &&& x),chop (m &&& x),Nat.and_div_two,Nat.and_div_two]
  have a := Nat.and_mod_two_eq_one (a:=v) (b:=x)
  have b := Nat.and_mod_two_eq_one (a:=m) (b:=x)
  omega
theorem scale (b : Bool) (f : S) (n : Nat) :
    newton (fun i => b && f i) n = (b && newton f n) := by
  cases b with
  | false => exact congrFun zero n
  | true => rfl
theorem evaluate (v m n : Nat) : newton (B v m) n = G v m n := by
  induction n using Nat.strongRecOn generalizing v m with
  | ind n ih =>
    have a : ev (B v m) = fun i => decide (0 = v%2) && B (v/2) (m/2) i := by
      funext i; rw [ev,bbit]; simp
    have b : od (B v m) = fun i => decide ((if m%2=1 then 0 else 1) = v%2) && B (v/2) (m/2) i := by
      funext i; rw [od,bbit,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega]
    by_cases h : n=0
    · subst n; simp [newton,B,G,eq_comm]
    have e := ih (n/2) (by omega) (v/2) (m/2)
    rw [gbit]
    by_cases hn : n%2=0
    · conv => lhs; arg 2; rw [show n=2*(n/2) by omega]
      rw [even,a,scale,e]; simp [hn,eq_comm]
    · conv => lhs; arg 2; rw [show n=2*(n/2)+1 by omega]
      rw [odd,a,b,scale,scale,e]
      rcases (show v%2=0 ∨ v%2=1 by omega) with u|u <;>
        rcases (show m%2=0 ∨ m%2=1 by omega) with w|w <;>
        simp [u,w,show n%2=1 by omega]
theorem unionZero (i j n : Nat) :
    (i ||| j) &&& n = 0 ↔ i &&& n = 0 ∧ j &&& n = 0 := by
  rw [Nat.and_comm, Nat.and_or_distrib_left,Nat.and_comm n i,Nat.and_comm n j]
  constructor
  · intro h
    have e (x y : Nat) (a : x ||| y = 0) : x = 0 := by
      have u : (x ||| y) &&& 0 = x ||| y := by rw [a]; rfl
      simpa using ((unionSub _ _ _).mp u).1.symm
    exact ⟨e _ _ h,e _ _ ((Nat.or_comm _ _).trans h)⟩
  · rintro ⟨a,b⟩; rw [a,b]; rfl
theorem product (v m w r : Nat) :
    Algebra.conv (B v m) (B w r) = B (v ||| w) (m ||| r) := by
  rw [← inv (Algebra.conv _ _),diagonal]
  have a : prod (newton (B v m)) (newton (B w r)) = newton (B (v ||| w) (m ||| r)) := by
    funext n; unfold prod
    rw [evaluate,evaluate,evaluate]
    apply Bool.eq_iff_iff.mpr
    simp only [G,Bool.and_eq_true,decide_eq_true_eq,unionSub,unionZero]
    constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨a,c⟩,b,d⟩
  rw [a,inv]
theorem empty (v m : Nat) : B v m = nilS ↔ v &&& m ≠ 0 := by
  constructor
  · intro e h
    have a := congrFun e v; simp [B,h,nilS] at a
  · intro h
    funext x
    have a : (x ^^^ (x &&& m)) &&& m = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and,Nat.testBit_xor]
      cases m.testBit k <;> cases x.testBit k <;> simp
    simp only [B,nilS,decide_eq_false_iff_not]
    intro e; rw [e] at a; exact h a
theorem nocarry (x y : Nat) (a : x &&& y = 0) : x+y = x ||| y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h : x=0
    · simp [h]
    have b := congrArg (fun z : Nat => z/2) a
    change (x &&& y)/2 = 0 at b
    rw [Nat.and_div_two] at b
    have e := ih (x/2) (by omega) (y/2) b
    have c := Nat.and_mod_two_eq_one (a:=x) (b:=y)
    have d := Nat.or_mod_two_eq_one (a:=x) (b:=y)
    rw [chop,Nat.or_div_two]; omega
theorem noOverflow (x y : Nat) : x &&& (x+y) = x ↔ x &&& y = 0 := by
  constructor
  · intro h
    induction x using Nat.strongRecOn generalizing y with
    | ind x ih =>
      by_cases z : x=0
      · simp [z]
      have a := Nat.and_mod_two_eq_one (a:=x) (b:=x+y)
      have b := Nat.and_div_two (a:=x) (b:=x+y)
      rw [h] at a b
      have c := Nat.and_mod_two_eq_one (a:=x) (b:=y)
      have d := Nat.and_div_two (a:=x) (b:=y)
      rw [show (x+y)/2=x/2+y/2 by omega] at b
      have e := ih (x/2) (by omega) (y/2) b.symm
      omega
  · intro h
    rw [nocarry _ _ h]
    apply Nat.eq_of_testBit_eq; intro k; simp; exact Or.inl
theorem vl (v m n : Nat) (h : v &&& m = 0) : newton (B v m) n = bin (n+m) (v+m) := by
  rw [evaluate,lucas,nocarry _ _ h]
  apply Bool.eq_iff_iff.mpr
  simp only [G,decide_eq_true_eq,unionSub]
  rw [Nat.add_comm n m,noOverflow m n]
  constructor
  · rintro ⟨b,c⟩
    rw [nocarry _ _ c,Nat.and_or_distrib_left,h,b]; simp [c]
  · rintro ⟨b,c⟩
    rw [nocarry _ _ c,Nat.and_or_distrib_left,h,Nat.zero_or] at b
    exact ⟨b,c⟩
def co (v c : Nat) : S := fun x => decide (x &&& c = v)
theorem pointEq (x y : Nat) : x = y ↔ ∀ k, x.testBit k = y.testBit k :=
  ⟨fun h k => by rw [h],Nat.eq_of_testBit_eq⟩
theorem dual (v c : Nat) (hv : v &&& c = v) :
    newton (B v (c ^^^ v)) = co v c := by
  funext n; rw [evaluate]
  apply Bool.eq_iff_iff.mpr
  simp only [G,co,decide_eq_true_eq]
  rw [pointEq (v &&& n),pointEq ((c ^^^ v) &&& n),pointEq (n &&& c),← forall_and]
  apply forall_congr'; intro k
  have a := (pointEq _ _).mp hv k
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
  cases u : v.testBit k <;> cases b : c.testBit k <;> cases e : n.testBit k <;>
    simp [u,b] at a ⊢
theorem coEval (v c n : Nat) (hv : v &&& c = v) :
    newton (co v c) n = decide (v &&& n = v ∧ n &&& c = n) := by
  rw [← dual v c hv,inverse]
  apply Bool.eq_iff_iff.mpr
  simp only [B,decide_eq_true_eq]
  rw [pointEq (_ ^^^ _),pointEq (v &&& n),pointEq (n &&& c),← forall_and]
  apply forall_congr'; intro k
  have a := (pointEq _ _).mp hv k
  simp only [Nat.testBit_and,Nat.testBit_xor] at *
  cases u : v.testBit k <;> cases b : c.testBit k <;> cases e : n.testBit k <;>
    simp [u,b] at a ⊢
theorem residue (v k n : Nat) (h : v < 2^k) :
    newton (fun x => decide (x%2^k=v)) n = decide (v &&& n = v ∧ n < 2^k) := by
  have e : (fun x => decide (x%2^k=v)) = co v (2^k-1) := by funext i; simp [co]
  rw [e,coEval _ _ _ (by simp [Nat.mod_eq_of_lt h]), Nat.and_two_pow_sub_one_eq_mod]
  have iff' : n%2^k=n ↔ n < 2^k :=
    ⟨fun a => a ▸ Nat.mod_lt n (Nat.pow_pos (by decide : 0 < 2)),Nat.mod_eq_of_lt⟩
  simp only [iff']
end Blocks

/-! ## Orbits -/

namespace Orbits
open Newton U2 Algebra U6
abbrev Rule := Bool → Bool → Bool → Bool
abbrev Row := Int → Bool
def step (g : Rule) (a : Row) : Row := fun i => g (a (i-1)) (a i) (a (i+1))
def run (g : Rule) (a : Row) : Nat → Row
| 0 => a
| n+1 => step g (run g a n)
theorem cone (g : Rule) (a b : Row) (t : Nat) (i : Int)
    (h : ∀ j, i-t ≤ j → j ≤ i+t → a j = b j) : run g a t i = run g b t i := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    rw [run,run.eq_2 g b]; unfold step
    congr 1 <;> apply ih <;> intro j hl hu <;> apply h <;> omega
theorem diagonalCone (g : Rule) (a b : Row) (k : Int) (T : Nat)
    (h : ∀ j, -k ≤ j → j ≤ 2*T-k → a j = b j) (t : Nat) (ht : t ≤ T) :
    run g a t (t-k) = run g b t (t-k) := by
  apply cone; intro j hl hu; apply h <;> omega
theorem factor (a b c : Bool) :
    (wolfram 110 a b c ^^ b) = (c && !(b && !a)) := by decide +revert
theorem outsideCone (g : Rule) (hz : g false false false = false)
    (n : Nat) (i : Int) (hi : i < -(n:Int) ∨ (n:Int) < i) : orbit g n i = false := by
  induction n generalizing i with
  | zero => simp [orbit,show i ≠ 0 by omega]
  | succ n ih => rw [orbit,ih _ (by omega),ih i (by omega),ih (i+1) (by omega),hz]
theorem left (g : Rule) (hz : g false false false = false)
    (hl : g false false true = true) (t : Nat) : orbit g t (-(t:Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,outsideCone g hz t _ (by omega),outsideCone g hz t _ (by omega),
        show -((t+1:Nat):Int)+1 = -(t:Int) by omega,ih,hl]
theorem rightEdge (g : Rule) (hz : g false false false = false)
    (hr : g true false false = true) (t : Nat) : orbit g t t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,show ((t+1:Nat):Int)-1=(t:Int) by omega,ih,
        outsideCone g hz t _ (by omega),outsideCone g hz t _ (by omega),hr]
theorem right110 (t : Nat) :
    orbit (wolfram 110) t 0 = true ∧ ∀ x > 0, orbit (wolfram 110) t x = false := by
  induction t with
  | zero => exact ⟨rfl,fun x hx => by simp [orbit,show x ≠ 0 by omega]⟩
  | succ t ih =>
    constructor
    · rw [orbit,ih.1,ih.2 (0+1) (by decide)]
      cases orbit (wolfram 110) t (0-1) <;> rfl
    · intro x hx; rw [orbit,ih.2 x hx,ih.2 (x+1) (by omega)]
      cases orbit (wolfram 110) t (x-1) <;> rfl
def ends (g : Rule) (t : Nat) (a b : Int) :=
  orbit g t a = true ∧ orbit g t b = true ∧ ∀ i, i < a ∨ b < i → orbit g t i = false
theorem endpoints (t : Nat) :
    ends (wolfram 110) t (-(t:Int)) 0 ∧ ends (wolfram 30) t (-(t:Int)) t ∧
    ends (wolfram 22) t (-(t:Int)) t := by
  refine ⟨⟨left _ rfl rfl _,(right110 t).1,?_⟩,
    ⟨left _ rfl rfl _,rightEdge _ rfl rfl _,outsideCone _ rfl _⟩,
    ⟨left _ rfl rfl _,rightEdge _ rfl rfl _,outsideCone _ rfl _⟩⟩
  intro i h; rcases h with l|r
  · exact outsideCone _ rfl _ _ (Or.inl l)
  exact (right110 t).2 i r
def pairs (a : Row) : Row := fun i => a i && a (i+1)
def bits (a b c d : Bool) := r30 a b c && r30 b c d
theorem polynomial (a b c d : Bool) :
    bits a b c d = (b ^^ c ^^ (a && b) ^^ (a && c) ^^ (a && d) ^^ (b && d) ^^
      (a && c && d) ^^ (b && c && d)) ∧
    bits a b c d = (540:Nat).testBit (8*a.toNat+4*b.toNat+2*c.toNat+d.toNat) := by decide +revert
theorem induced (a : Row) (i : Int) :
    pairs (step r30 a) i = bits (a (i-1)) (a i) (a (i+1)) (a (i+2)) := by
  simp [pairs,step,bits,show i+1+1=i+2 by omega]
theorem nonautonomous : ¬ ∃ F : Row → Row, ∀ a, F (pairs a) = pairs (step r30 a) := by
  rintro ⟨F,h⟩
  let z : Row := fun _ => false
  let s : Row := fun i => decide (i=0)
  have e : pairs z = pairs s := by funext i; simp [pairs,z,s]; omega
  have b := h z
  rw [e,h] at b
  have a := congrFun b 0
  contradiction
theorem isolate (a b c : Bool) :
    b = (((a && b) || (b && c)) ^^ (b && !a && !c)) ∧
    ((a && b) || (b && c)) = ((a && b) ^^ (b && c) ^^ (a && b && c)) := by decide +revert
def col (r k : Nat) : S := fun t => orbit (wolfram r) t ((t:Int)-k)
theorem init (r k : Nat) : col r k 0 = decide (k=0) := by simp [col,orbit]
theorem edgeR (r : Nat) (z : wolfram r false false false = false)
    (a : wolfram r true false false = true) (t : Nat) : col r 0 t = true := by
  simp [col,rightEdge _ z a]
theorem one (r : Nat) (z : wolfram r false false false = false) (t : Nat) :
    col r 1 (t+1) = wolfram r (col r 1 t) (col r 0 t) false := by
  unfold col
  rw [orbit,outsideCone _ z t (((t+1:Nat):Int)-((1:Nat):Int)+1) (by omega)]
  simp
theorem rec2 (r k t : Nat) :
    col r (k+2) (t+1) = wolfram r (col r (k+2) t) (col r (k+1) t) (col r k t) := by
  unfold col; rw [orbit]; congr 2 <;> omega
theorem binary90 (t j : Nat) :
    col 90 (2*j) t = bin t j ∧ col 90 (2*j+1) t = false := by
  have a (x y z : Bool) : wolfram 90 x y z = (x ^^ z) := by decide +revert
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j => simp [init,bin]
  | succ t ih =>
    cases j with
    | zero =>
      rw [show 2*0=0 by rfl,edgeR 90 rfl rfl,one 90 rfl,a,(ih 0).2,bin]
      exact ⟨rfl,rfl⟩
    | succ j =>
      rw [Nat.mul_succ,rec2,show 2*j+2+1=2*j+1+2 by omega,rec2,a,a,bin]
      have h := ih (j+1)
      rw [Nat.mul_succ] at h
      rw [h.1,show 2*j+1+2=2*j+2+1 by omega,h.2,(ih j).1,(ih j).2,Bool.xor_comm]
      exact ⟨rfl,rfl⟩
theorem support90 (j : Nat) : newton (col 90 (2*j)) = pulse j ∧ newton (col 90 (2*j+1)) = nilS := by
  have a : col 90 (2*j) = newton (pulse j) := by funext t; rw [(binary90 t j).1,singleton]
  have b : col 90 (2*j+1) = nilS := funext (fun t => (binary90 t j).2)
  rw [a,b,inv,Newton.zero]; exact ⟨rfl,rfl⟩
def A (k : Nat) := newton (col 150 k)
theorem base150 (n : Nat) : A 0 (n+1) = false := by
  have e : delta (col 150 0) = nilS := by funext t; simp [delta,edgeR 150 rfl rfl,nilS]
  rw [A,newton,e,Newton.zero];rfl
theorem layer (k n : Nat) :
    A (k+1) (n+1) = (A k n ^^ if k=0 then false else A (k-1) n) := by
  have a (x y z : Bool) : wolfram 150 x y z = (x ^^ y ^^ z) := by decide +revert
  cases k with
  | zero =>
    have e : delta (col 150 1) = col 150 0 := by
      funext t; rw [delta,one 150 rfl,a]; cases col 150 1 t <;> cases col 150 0 t <;> rfl
    unfold A;rw [newton,e];simp
  | succ k =>
    have e : delta (col 150 (k+2)) = plus (col 150 (k+1)) (col 150 k) := by
      funext t; rw [delta,rec2,a,plus]
      cases col 150 (k+2) t <;> cases col 150 (k+1) t <;> cases col 150 k t <;> rfl
    unfold A; rw [newton,e,add];simp
theorem xorParity (x y : Nat) : decide ((x+y)%2=1) = (decide (x%2=1) ^^ decide (y%2=1)) := by
  rcases (show x%2=0 ∨ x%2=1 by omega) with a|a <;> rcases (show y%2=0 ∨ y%2=1 by omega) with b|b <;> rw [Nat.add_mod,a,b] <;> rfl
theorem coeff150 (k n : Nat) : A k n = decide (U4.coeff k n % 2 = 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [A,newton,init,U4.coeff]
  | succ n ih =>
    cases k with
    | zero => simp [base150,U4.coeff]
    | succ k =>
      rw [layer,U4.coeff,ih,ih]; split
      · simp
      · exact (xorParity _ _).symm
theorem parity (n k : Nat) : decide (U4.bin n k % 2 = 1) = bin n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [U4.bin,bin,← ih,← ih]; exact xorParity _ _
theorem formula (k r : Nat) : A k r = decide (r ≤ k ∧ ((k-r) &&& r = k-r)) := by
  rw [coeff150]
  by_cases a : r ≤ k
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [U4.closedForm,parity,lucas,Nat.add_sub_cancel_left];simp
  · rw [(U4.diagonal r).2 k (by omega)];simp [a]
theorem mersenne (j : Nat) : A (2^j-1) = pulse (2^j-1) := by
  funext r
  rw [formula,pulse]
  have pos := Nat.pow_pos (n:=j) (by decide : 0 < 2)
  by_cases h : r ≤ 2^j-1
  · have a : (2^j-1-r) &&& r = 0 := by
      rw [Nat.and_comm,← Blocks.noOverflow, Nat.add_sub_of_le h,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    rw [a]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  · simp [h]; omega
theorem diagonal150 (k j : Nat) :
    newton (Algebra.conv (A k) (A j)) = prod (col 150 k) (col 150 j) := by
  rw [Algebra.diagonal];simp [A,inv]
end Orbits

/-! ## Bases -/

namespace Bases
open U2 Newton Algebra U6 Orbits
def pas (N : Nat) : Nat → Int → Nat
| 0,i => (if i=0 then 1 else 0)%N
| t+1,i => (pas N t (i-1)+pas N t i)%N
def reflected (N : Nat) : Nat → Int → Nat
| 0,i => (if i=0 then 1 else 0)%N
| t+1,i => (reflected N t i+reflected N t (i+1))%N
theorem mirror (N t : Nat) (i : Int) : reflected N t i = pas N t (-i) := by
  induction t generalizing i with
  | zero => simp [reflected,pas]
  | succ t ih => rw [reflected,pas,ih,ih,show -(i+1)= -i-1 by omega,Nat.add_comm]
theorem outside (N t : Nat) (i : Int) (h : i > t) : pas N t i = 0 := by
  induction t generalizing i with
  | zero => simp [pas,show i ≠ 0 by omega]
  | succ t ih => rw [pas,ih _ (by omega),ih i (by omega)];simp
theorem pascal (N t k : Nat) : pas N t (t-k) = U4.bin t k % N := by
  induction t generalizing k with
  | zero => cases k <;> simp [pas,U4.bin] <;> split <;> first | omega | rfl
  | succ t ih =>
    rw [pas,show ((t+1:Nat):Int)-k-1=t-k by omega,ih]
    cases k with
    | zero => rw [outside _ _ _ (by omega),Nat.add_zero,Nat.mod_mod,U4.bin,U4.bin]
    | succ k =>
      rw [show ((t+1:Nat):Int)-((k+1:Nat):Int)=t-k by omega,ih,U4.bin,Nat.add_comm,← Nat.add_mod]
theorem mirrorPascal (N t k : Nat) : reflected N t (k-t) = U4.bin t k % N := by
  rw [mirror,show -((k:Int)-t)=t-k by omega,pascal]
theorem pascalBits (t k : Nat) :
    decide (pas 2 t (t-k) = 1) = decide (k &&& t = k) := by
  simp only [pascal,Orbits.parity,lucas]
theorem coords (y x : S) (n : Nat) :
    (∀ i < n, total (fun k => decide (pas 2 i (i-k) = 1) && x k) (i+1) = y i) ↔
      (∀ i < n, x i = newton y i) := by
  simp only [pascal,Orbits.parity]
  change (∀ i < n, eval x i = y i) ↔ _
  simp only [binomial,window]
theorem binary170 (t j : Nat) :
    col 170 (2*j) t = pulse j t ∧ col 170 (2*j+1) t = false := by
  have a (x y z : Bool) : wolfram 170 x y z = z := by decide +revert
  induction t generalizing j with
  | zero => simp [init,pulse]; omega
  | succ t ih =>
    cases j with
    | zero =>
      unfold col
      rw [orbit,a,outsideCone _ (by decide : wolfram 170 false false false=false) t _ (by omega)]
      exact ⟨rfl,by rw [orbit,a]; apply outsideCone _ rfl; omega⟩
    | succ j =>
      rw [Nat.mul_succ,rec2,show 2*j+2+1=2*j+1+2 by omega,rec2,a,a,(ih j).1,(ih j).2]
      simp [pulse]
theorem support170 (j n : Nat) : newton (col 170 (2*j)) n = decide (j &&& n = j) ∧
    newton (col 170 (2*j+1)) = nilS := by
  have a : col 170 (2*j) = pulse j := funext fun t => (binary170 t j).1
  have b : col 170 (2*j+1) = nilS := funext fun t => (binary170 t j).2
  rw [a,b,Newton.zero,bitLucas];exact ⟨rfl,rfl⟩
def pattern (t j : Nat) := col 22 (4*j) t = bin t (2*j) ∧
  col 22 (4*j+1) t = bin t (2*j+1) ∧
  col 22 (4*j+2) t = bin t (2*j+1) ∧ col 22 (4*j+3) t = false
theorem evenzero (s j : Nat) : bin (2*s) (2*j+1) = false := by
  rw [lucas];simp [sub_even]
theorem duplicate (s j : Nat) : bin (2*s+1) (2*j+1) = bin (2*s+1) (2*j) := by
  simp only [lucas,sub_odd,show (2*j+1)/2=j by omega,show 2*j/2=j by omega]
theorem rules (t j : Nat) :
    wolfram 22 (bin t (2*j+1)) (bin t (2*j)) false = bin (t+1) (2*j+1) ∧
    wolfram 22 (bin t (2*j+1)) (bin t (2*j+1)) (bin t (2*j)) = bin (t+1) (2*j+1) ∧
    wolfram 22 false (bin t (2*j+1)) (bin t (2*j+1)) = false := by
  rw [bin]
  by_cases a : t%2=0
  · obtain ⟨s,rfl⟩ : ∃ s,t=2*s := ⟨t/2,by omega⟩
    rw [evenzero]; cases bin (2*s) (2*j) <;> decide
  · obtain ⟨s,rfl⟩ : ∃ s,t=2*s+1 := ⟨t/2,by omega⟩
    rw [duplicate]; cases bin (2*s+1) (2*j) <;> decide
theorem rows (t j : Nat) : pattern t j := by
  induction t generalizing j with
  | zero =>
    unfold pattern; simp only [init,bin]
    cases j with
    | zero => decide
    | succ j => simp [Nat.mul_succ,bin]
  | succ t ih =>
    obtain ⟨a,b,c,d⟩ := ih j
    obtain ⟨u,v,w⟩ := rules t j
    have e : col 22 (4*j+1) (t+1) = bin (t+1) (2*j+1) := by
      cases j with
      | zero => rw [one 22 rfl,b,a]; exact u
      | succ j =>
        rw [show 4*(j+1)+1=(4*j+3)+2 by omega,rec2,(ih j).2.2.2,
            show 4*j+3+2=4*(j+1)+1 by omega,show 4*j+3+1=4*(j+1) by omega,b,a]; exact u
    refine ⟨?_,e,?_,?_⟩
    · cases j with
      | zero => rw [edgeR 22 rfl rfl,bin]
      | succ j =>
        rw [show 4*(j+1)=4*j+2+2 by omega,rec2,(ih j).2.2.2,(ih j).2.2.1,
            show 4*j+2+2=4*(j+1) by omega,a,Nat.mul_succ,bin]
        cases bin t (2*j+2) <;> cases bin t (2*j+1) <;> rfl
    · rw [rec2,c,b,a];exact v
    · rw [show 4*j+3=4*j+1+2 by omega,rec2,d,c,b];exact w
theorem support22 (m : Nat) (hm : 0 < m) :
    newton (col 22 (m-1)) = if m%4=0 then nilS else pulse (m/2) := by
  have e : col 22 (m-1) = newton (if m%4=0 then nilS else pulse (m/2)) := by
    funext t
    let j := (m-1)/4
    obtain ⟨a,b,c,d⟩ := rows t j
    split
    · rw [Newton.zero,show m-1=4*j+3 by unfold j;omega,d];rfl
    · rw [singleton]
      rcases (show m%4=1 ∨ m%4=2 ∨ m%4=3 by omega) with h|h|h
      · rw [show m-1=4*j by unfold j;omega,show m/2=2*j by unfold j;omega,a]
      · rw [show m-1=4*j+1 by unfold j;omega,show m/2=2*j+1 by unfold j;omega,b]
      · rw [show m-1=4*j+2 by unfold j;omega,show m/2=2*j+1 by unfold j;omega,c]
  rw [e,inv]
end Bases

/-! ## Integral -/

namespace Integral
open U5
def tail (u : Seq) : Seq := fun i => u (i+1)
def neg (u : Seq) : Seq := fun i => -u i
def sign : Nat → Int
| 0 => 1
| n+1 => -sign n
def twist (u : Seq) : Seq := fun n => sign n * u n
theorem signPow (n : Nat) : sign n = (-1:Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sign,ih,Int.pow_succ]; simp
theorem evalNeg (u : Seq) (n : Nat) : eval (neg u) n = -eval u n := by
  induction n generalizing u with
  | zero => simp [eval,sum,neg,bin]
  | succ n ih =>
    rw [next,next u,ih,show (fun k => neg u (k+1)) = neg (tail u) by rfl,ih]
    unfold tail; omega
theorem liftDelta (u : Seq) : delta (eval u) = eval (tail u) := by
  funext i; rw [delta,next]; unfold tail; omega
theorem lower (u : Seq) (k i : Nat) : diff (eval u) k i = eval (fun j => u (j+k)) i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [diff,show diff (eval u) k = eval (fun j => u (j+k)) by funext j; exact ih j,liftDelta]
    congr 2; funext j; dsimp [tail]; rw [show j+1+k=j+(k+1) by omega]
def coeff (u : Seq) : Seq := fun k => diff u k 0
theorem recover (u : Seq) : coeff (eval u) = u := by
  funext k; rw [coeff,lower]; simp [eval,sum,bin]
theorem expand (u : Seq) : eval (coeff u) = u := by
  funext n; unfold coeff; rw [newton,Nat.zero_add]
theorem signed (u : Seq) (k i : Nat) :
    diff u k i = sign k * eval (twist (fun j => u (i+j))) k := by
  induction k generalizing i with
  | zero => simp [diff,eval,sum,bin,sign,twist]
  | succ k ih =>
    rw [diff,delta,ih (i+1),ih i,sign,next]
    have a : (fun j => twist (fun r => u (i+r)) (j+1)) =
        neg (twist (fun j => u (i+1+j))) := by
      funext j; simp [twist,neg,sign,Int.neg_mul,show i+1+j=i+(j+1) by omega]
    rw [a,evalNeg,Int.neg_mul,Int.mul_add,Int.mul_neg];omega
def Cong (m : Int) (u v : Seq) (n : Nat) := ∀ j < n, u j % m = v j % m
theorem congrCoeff (m : Int) (u v : Seq) (n : Nat) (h : Cong m u v n) :
    Cong m (coeff u) (coeff v) n := by
  have a (k i : Nat) (e : i+k < n) : diff u k i % m = diff v k i % m := by
    induction k generalizing i with
    | zero => exact h i e
    | succ k ih =>
      rw [diff,diff.eq_2 v,delta,delta,Int.sub_emod,Int.sub_emod (diff v k (i+1)),
          ih _ (by omega),ih i (by omega)]
  exact fun k hk => a k 0 (by omega)
theorem congrEval (m : Int) (u v : Seq) (n : Nat) (h : Cong m u v n) :
    Cong m (eval u) (eval v) n := by
  intro j hj
  have e (k : Nat) (hk : k ≤ n) :
      sum (fun i => bin j i * u i) k % m = sum (fun i => bin j i * v i) k % m := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sum,sum.eq_2 (fun i => bin j i * v i),Int.add_emod,
          Int.add_emod (sum (fun i => bin j i * v i) k),ih (by omega),
          Int.mul_emod,Int.mul_emod (bin j k) (v k),h k (by omega)]
  exact e (j+1) hj
theorem spectrum (m : Int) (u v : Seq) (n : Nat) :
    Cong m (eval v) u n ↔ Cong m v (coeff u) n := by
  constructor
  · intro h; simpa only [recover] using congrCoeff m _ _ n h
  · intro h; simpa only [expand] using congrEval m _ _ n h
def red (u : Seq) : Newton.S := fun j => decide (u j % 2 = 1)
theorem mod2 (u : Seq) (k : Nat) : red (coeff u) k = U2.newton (red u) k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have e (i : Nat) : diff u (i+1) = diff (delta u) i := by
      induction i with
      | zero => rfl
      | succ i a => rw [diff,a,diff.eq_2 (delta u)]
    have b : red (delta u) = U2.delta (red u) := by
      funext j; simp only [red,delta,U2.delta]
      rcases (show u j%2=0 ∨ u j%2=1 by omega) with a|a <;>
        rcases (show u (j+1)%2=0 ∨ u (j+1)%2=1 by omega) with c|c <;>
          simp only [Int.sub_emod (u (j+1)) (u j),a,c] <;> decide
    rw [U2.newton,← b,← ih]; simp only [red,coeff,e]; rfl
theorem parityEval (u : Seq) : red (eval u) = U2.newton (red u) := by
  have a : U2.newton (red (eval u)) = red u := by funext j; rw [← mod2,recover]
  rw [← Newton.inv (red (eval u)),a]
theorem constantParity (u : Seq) :
    (∀ n, red (eval u) n = red (eval u) 0) ↔ (∀ k > 0, u k % 2 = 0) := by
  rw [parityEval]
  have z (f : Newton.S) : U2.Per f 1 ↔ ∀ i, f i = f 0 := by
    constructor
    · intro h i; induction i with
      | zero => rfl
      | succ i ih => rw [h,ih]
    · intro h i; rw [h (i+1),h i]
  rw [← z, show 1=2^0 by rfl, Newton.period,Newton.inv]
  simp only [Newton.below,red,decide_eq_false_iff_not]
  constructor <;> intro h k hk <;> have a := h k hk <;> omega
theorem evenWitness (u : Seq) (n : Nat) (h : ∀ i ≥ n, u i % 2 = 0)
    (a : ∃ k > 0, u k % 2 ≠ 0) : ∃ j < n, eval u j % 2 = 0 := by
  obtain ⟨k,hk,b⟩ := a
  apply Classical.byContradiction; intro q
  have e : ∀ i < n, U2.newton (red u) i = true := by
    intro i hi; rw [← parityEval,red,decide_eq_true_eq]
    have l : eval u i % 2 ≠ 0 := fun x => q ⟨i,hi,x⟩
    omega
  have lt : k < n := Nat.lt_of_not_ge (fun ge => b (h _ ge))
  have p := (Newton.window (fun _ => true) (red u) n).mp e k lt
  cases k with
  | zero => omega
  | succ k =>
    rw [U2.newton,show U2.delta (fun _ => true) = Newton.nilS by rfl,Newton.zero] at p
    simp [red,Newton.nilS] at p; omega
theorem quadratic (a b c : Int) (h0 : a%2=1) (h1 : (a+b)%2=1)
    (h2 : (a+2*b+c)%2=1) : b%2=0 ∧ c%2=0 ∧ ∃ u v : Int, b=2*u ∧ c=2*v := by
  refine ⟨by omega,by omega,b/2,c/2,by omega,by omega⟩
def fib : Seq
| 0 => 0
| 1 => 1
| n+2 => fib (n+1) + fib n
theorem fibDiff (k i : Nat) : diff fib k (i+k) = fib i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [diff,delta,show i+(k+1)+1=i+2+k by omega,show i+(k+1)=i+1+k by omega,ih,ih,fib];omega
theorem noFinite (m : Int) (hm : 2 ≤ m) (u : Seq) (k : Nat) (hu : ∀ j ≥ k, u j % m = 0) :
    ¬ ∀ i, eval u i % m = fib i % m := by
  intro h
  have a (n i : Nat) : diff (eval u) n i % m = diff fib n i % m := by
    induction n generalizing i with
    | zero => exact h i
    | succ n ih =>
      rw [diff,diff.eq_2 fib,delta,delta,Int.sub_emod,Int.sub_emod (diff fib n (i+1)),ih,ih]
  have e := a k (1+k)
  rw [lower,fibDiff,fib,Int.emod_eq_of_lt (by decide : (0:Int) ≤ 1) (by omega)] at e
  have z := congrEval m (fun j => u (j+k)) (fun _ => 0) (1+k+1)
    (by intro j _; simp [hu (j+k) (by omega)]) (1+k) (by omega)
  have f (i : Nat) : eval (fun _ => 0) i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [next,ih];simp
  rw [f,Int.zero_emod,e] at z;contradiction
def poly : List Int → Seq
| [],_ => 0
| c::cs,i => c + (i:Int)*poly cs i
theorem leibniz (a : Int) (f : Seq) (k i : Nat) :
    diff (fun n => a + n*f n) (k+1) i =
    (i:Int)*diff f (k+1) i + ((k:Int)+1)*diff f k (i+1) := by
  induction k generalizing i with
  | zero =>
    simp only [diff,delta,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.zero_add,
      Int.natCast_zero,Int.mul_sub]; omega
  | succ k ih =>
    rw [diff,delta,ih,ih i]
    rw [diff.eq_2 f (k+1),delta,diff.eq_2 f k]; simp only [delta]
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_sub]; omega
theorem killed (cs : List Int) (k i : Nat) (h : cs.length ≤ k) :
    diff (poly cs) k i = 0 := by
  induction cs generalizing k i with
  | nil =>
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [diff,delta,ih (i+1) (by simp),ih i (by simp)];rfl
  | cons c cs ih =>
    simp only [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k =>
      rw [show poly (c::cs) = fun n => c + n*poly cs n by rfl,leibniz,
          ih (k+1) _ (by omega),ih k _ (by omega)];simp
theorem noPolynomial (m : Int) (hm : 2 ≤ m) (cs : List Int) :
    ¬ ∀ i, poly cs i % m = fib i % m := by
  intro h
  apply noFinite m hm (coeff (poly cs)) cs.length
  · intro j hj; rw [coeff,killed _ _ _ hj,Int.zero_emod]
  · rw [expand]; exact h
end Integral

/-! ## Physical -/

namespace Physical
open U2 Newton Algebra
def phys (m : Nat) : S := fun t => orbit r135 t ((t:Int)-m+1)
theorem init135 (m : Nat) : phys m 0 = decide (m=1) := by simp [phys,orbit]; omega
theorem next135 (m t : Nat) : phys m (t+1) = !(diag m t) := diagonal135 m t
theorem samePeriod (m p : Nat) : Tail (phys m) p ↔ Tail (diag m) p := by
  constructor
  · rintro ⟨t,a⟩; refine ⟨t,?_⟩; intro i hi
    have e := a (i+1) (by omega)
    rw [show i+1+p=i+p+1 by omega,next135,next135] at e
    simpa using e
  · rintro ⟨t,a⟩; refine ⟨t+1,?_⟩; intro i hi
    cases i with
    | zero => omega
    | succ i => rw [show i+1+p=i+p+1 by omega,next135,next135,a _ (by omega)]
def tailSum (s : S) (L j : Nat) := total s L ^^ total s j
theorem stopped (s : S) (L : Nat) (h : below s L) (j : Nat) (hj : L ≤ j) :
    tailSum s L j = false := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  unfold tailSum
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc,total.eq_2 s (L+k),h _ (by omega),Bool.xor_false,ih]
theorem support135 (m L : Nat) (_h : below (newton (diag m)) L) (j : Nat) :
    let s := newton (diag m)
    let correction := decide (m=1) ^^ true ^^ total s L
    newton (phys m) j = (pulse 0 j ^^ tailSum s L j ^^ correction) := by
  dsimp only
  have a : sh (phys m) = plus (newton (pulse 0)) (diag m) := by
    funext i; simp [sh,next135,plus,bitLucas]
  have e := exchange (phys m)
  rw [a] at e
  induction j with
  | zero =>
    simp [newton,init135,pulse,tailSum,total]
    cases decide (m=1) <;> cases total (newton (diag m)) L <;> rfl
  | succ j ih =>
    have b := congrFun e j
    rw [add,inverse,delta] at b
    rw [ih] at b
    unfold tailSum at *
    rw [total.eq_2 _ j]
    have z : pulse 0 (j+1) = false := by simp [pulse]
    rw [z]
    simp only [Bool.xor_assoc,Bool.false_xor] at *
    revert b
    generalize newton (phys m) (j+1) = x
    generalize pulse 0 j = y
    generalize total _ L = v
    generalize total _ j = w
    generalize newton (diag m) j = r
    generalize decide (m=1) = b
    decide +revert
theorem dichotomy (m : Nat) :
    ∃ c : Bool, ∀ i ≥ 2^m, newton (phys m) i = c := by
  refine ⟨decide (m=1) ^^ true ^^ total (newton (diag m)) (2^m),?_⟩
  intro i hi
  have h := (period _ _).mp (periodic m).1
  have a := Nat.pow_pos (n:=m) (by decide : 0 < 2)
  rw [support135 _ _ h,stopped _ _ h _ hi]
  simp [pulse,show i ≠ 0 by omega]
def correction (d p : S) (t : Nat) : S := fun n =>
  total (fun i => (d i ^^ p i) && decide (i &&& n = i)) t
theorem tailCertificate (d p : S) (t k : Nat) (a : Per p (2^k))
    (h : ∀ i ≥ t, d i = p i) :
    below (newton p) (2^k) ∧ newton d = plus (newton p) (correction d p t) := by
  refine ⟨(period _ _).mp a,?_⟩
  funext n
  let f := fun i => (d i ^^ p i) && decide (i &&& n = i)
  have cut (m : Nat) (ht : m ≥ min t (n+1)) :
      total f m = total f (min t (n+1)) := by
    induction m with
    | zero => rw [show min t (n+1)=0 by omega]
    | succ m ih =>
      by_cases q : m+1 = min t (n+1)
      · rw [q]
      have z : f m = false := by
        by_cases b : t ≤ m
        · simp [f,h _ b]
        · simp [f,← lucas,outsideBin n m (by omega)]
      rw [total,z,Bool.xor_false,ih (by omega)]
  have e : newton (plus d p) n = correction d p t n := by
    rw [← binomial]; unfold eval correction
    simp only [lucas,plus,Bool.and_comm (decide _)]
    exact (cut (n+1) (by omega)).trans (cut t (by omega)).symm
  rw [plus,← e,add]; cases newton d n <;> cases newton p n <;> rfl
theorem extend (d : S) (t P : Nat) (hp : P > 0) (h : ∀ i ≥ t, d (i+P) = d i) :
    ∃ p, Per p P ∧ ∀ i ≥ t, d i = p i := by
  refine ⟨fun i => d (i+P*t),?_,?_⟩
  · intro i; dsimp
    have a := Nat.mul_le_mul_right t hp
    rw [show i+P+P*t=i+P*t+P by omega,h _ (by omega)]
  · intro i hi
    have e (k : Nat) : d (i+P*k) = d i := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]
    exact (e t).symm
theorem supports86 (j : Nat) :
    ∃ t p, below (newton p) (2^j) ∧ newton (D j) = plus (newton p) (correction (D j) p t) := by
  obtain ⟨t,a⟩ := (periodic86 j).1
  obtain ⟨p,h,b⟩ := extend _ _ _ (Nat.pow_pos (by decide : 0 < 2)) a
  exact ⟨t,p,tailCertificate _ _ _ _ h b⟩
theorem noFrame (n : Nat) (hn : 2 ≤ n) (B : S → S) (d : S)
    (inj : ∀ f g, (∀ i < n, B f i = B g i) → ∀ i < n, f i = g i)
    (diagonalizes : ∀ f i, i < n → B (inc f) i = (d i && B f i)) : False := by
  have h := inj (inc (inc (pulse 0))) (inc (pulse 0)) (by
    intro i hi; rw [diagonalizes _ _ hi,diagonalizes _ _ hi];simp) 1 (by omega)
  contradiction
end Physical

/-! ## Transport -/

namespace Transport
open Newton U2 Algebra Blocks
theorem conv_local (f g a b : S) (n : Nat) (h : ∀ i ≤ n, f i = a i)
    (j : ∀ i ≤ n, g i = b i) : Algebra.conv f g n = Algebra.conv a b n := by
  apply localN
  intro i hi
  unfold prod
  rw [localN f a i (fun k hk => h k (by omega)),localN g b i (fun k hk => j k (by omega))]
theorem bilinear (f g u : S) : Algebra.conv (plus f g) u = plus (Algebra.conv f u) (Algebra.conv g u) := by
  funext n
  unfold Algebra.conv
  rw [plus,← add]
  congr 2
  funext i; simp only [prod,plus,add]
  cases newton u i <;> simp
def pD (m : Nat) : S := prod (diag (m+1)) (diag m)
def bD (m : Nat) : S := fun t => pD m t || pD (m+1) t
def iD (m : Nat) : S := fun t => diag (m+1) t && !diag (m+2) t && !diag m t
def sumOr (f g : S) := plus (plus f g) (Algebra.conv f g)
theorem orT (f g : S) : newton (fun i => f i || g i) = sumOr (newton f) (newton g) := by
  have e : (fun i => f i || g i) = plus (plus f g) (prod f g) := by
    funext i; simp only [plus,prod]; cases f i <;> cases g i <;> rfl
  funext k; rw [e,add,add]; simp only [sumOr,Algebra.conv,inv,plus]
theorem rule30 (m : Nat) :
    newton (diag (m+2)) = inc (sumOr (newton (diag (m+1))) (newton (diag m))) := by
  have h : delta (diag (m+2)) = fun i => diag (m+1) i || diag m i := by
    funext i; rw [delta,recurrence]; cases diag (m+2) i <;> simp
  funext k
  cases k with
  | zero => simp [newton,inc,diag,orbit]; omega
  | succ k => rw [newton,h,orT,inc]
theorem derived (m : Nat) :
    newton (pD m) = Algebra.conv (newton (diag (m+1))) (newton (diag m)) ∧
    newton (bD m) = sumOr (newton (pD m)) (newton (pD (m+1))) ∧
    newton (iD m) = plus (newton (diag (m+1))) (newton (bD m)) := by
  refine ⟨by simp [pD,Algebra.conv,inv],orT _ _,?_⟩
  have e : iD m = plus (diag (m+1)) (bD m) := by
    funext i; simp only [iD,bD,pD,plus,prod]
    cases diag m i <;> cases diag (m+1) i <;> cases diag (m+2) i <;> rfl
  funext k; rw [e,add]; rfl
theorem same_tail (f g : S) (t : Nat) (h : ∀ i ≥ t, f i = g i) (p : Nat) :
    Tail f p ↔ Tail g p := by
  constructor <;> rintro ⟨s,a⟩ <;> refine ⟨s+t,?_⟩ <;> intro i hi
  · rw [← h _ (by omega),← h i (by omega),a _ (by omega)]
  · rw [h _ (by omega),h i (by omega),a _ (by omega)]
theorem split (s g : S) (t n : Nat) (h : below s (2^n))
    (least : ∀ j < n, ¬ below s (2^j)) (gone : below g t) :
    Least (plus (newton s) g) (2^n) ∧ ∀ i ≥ t, plus (newton s) g (i+2^n) = plus (newton s) g i := by
  obtain ⟨a,b⟩ := finite_support s n h least
  have e (i : Nat) (hi : i ≥ t) : plus (newton s) g i = newton s i := by simp [plus,gone i hi]
  exact ⟨⟨b.1,(same_tail _ _ t e _).mpr b.2.1,fun p hp u =>
    b.2.2 p hp ((same_tail _ _ t e p).mp u)⟩,fun i hi => by rw [e _ (Nat.le_trans hi (Nat.le_add_right _ _)),e i hi,a]⟩
theorem membership (x v m : Nat) (h : v &&& m = 0) :
    B v m x = true ↔ ∃ s, s &&& m = s ∧ x = v ||| s := by
  simp only [B,decide_eq_true_eq]
  constructor
  · intro e; subst v; refine ⟨x &&& m,?_,?_⟩
    · rw [Nat.and_assoc,Nat.and_self]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
      cases x.testBit k <;> cases m.testBit k <;> rfl
  · rintro ⟨s,a,rfl⟩
    rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm m v,h,Nat.and_comm m s,a,Nat.zero_or]
    apply Nat.eq_of_testBit_eq; intro k
    have e := congrArg (fun z : Nat => z.testBit k) h
    have b := congrArg (fun z : Nat => z.testBit k) a
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor] at *
    cases u : v.testBit k <;> cases w : s.testBit k <;> cases j : m.testBit k <;> simp [u,w,j] at e b ⊢
theorem maxBound (x v m : Nat) (h : v &&& m = 0) (e : B v m x = true) :
    v ≤ x ∧ x ≤ v+m := by
  obtain ⟨s,a,rfl⟩ := (membership _ _ _ h).mp e
  have b : v &&& s = 0 := by rw [← a,Nat.and_comm s m,← Nat.and_assoc,h,Nat.zero_and]
  rw [← nocarry _ _ b]
  have c := Nat.and_le_right (n:=s) (m:=m)
  omega
theorem finitePeriod (v m k : Nat) (h : v &&& m = 0) (lt : v ||| m < 2^k) :
    Per (newton (B v m)) (2^k) := by
  apply (period _ _).mpr; rw [inv]
  intro i hi
  cases e : B v m i with
  | false => rfl
  | true =>
    have a := maxBound _ _ _ h e
    rw [nocarry _ _ h] at a; omega
theorem coExtinction (v c k : Nat) (hv : v &&& c = v) (hc : c < 2^k) :
    below (newton (co v c)) (2^k) := by
  intro i hi
  have a := Nat.and_le_right (n:=i) (m:=c)
  rw [coEval _ _ _ hv]; simp; omega
theorem mask (j L : Nat) (h : j ≤ L) : 2^L-2^j = (2^L-1) ^^^ (2^j-1) := by
  have a : (2^j-1) &&& (2^L-1) = 2^j-1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have := Nat.pow_pos (n:=j) (by decide : 0 < 2)
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  have b : ((2^L-1) ^^^ (2^j-1)) &&& (2^j-1) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    have e := (pointEq _ _).mp a k
    simp only [Nat.testBit_xor,Nat.testBit_and] at *
    cases u : (2^j-1).testBit k <;> cases w : (2^L-1).testBit k <;> simp [u,w] at e ⊢
  have c := nocarry _ _ b
  have d : ((2^L-1) ^^^ (2^j-1)) ||| (2^j-1) = 2^L-1 := by
    apply Nat.eq_of_testBit_eq; intro k
    have e := (pointEq _ _).mp a k
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or] at *
    cases u : (2^j-1).testBit k <;> cases w : (2^L-1).testBit k <;> simp [u,w] at e ⊢
  rw [d] at c
  have := Nat.pow_pos (n:=j) (by decide : 0 < 2)
  have := Nat.pow_pos (n:=L) (by decide : 0 < 2)
  omega
def res (v k : Nat) : S := fun n => decide (n%2^k=v)
theorem truncate (v j L x : Nat) (h : j ≤ L) (hx : x < 2^L) :
    B v (2^L-2^j) x = res v j x := by
  rw [mask j L h]
  have a : x &&& (2^L-1) = x := by simp [Nat.mod_eq_of_lt hx]
  simp [B,res,Nat.and_xor_distrib_left,a,← Nat.xor_assoc]
theorem limitVL (v j L n : Nat) (hv : v < 2^j) (h : j ≤ L) (hn : n < 2^L) :
    newton (res v j) n = bin (n+(2^L-2^j)) (v+(2^L-2^j)) := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have b : v &&& (2^L-2^j) = 0 := by
    rw [mask j L h,Nat.and_xor_distrib_left]
    simp [Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv a)]
  rw [← vl v _ n b]
  exact localN _ _ _ fun i hi => (truncate v j L i h (by omega)).symm
end Transport

/-! ## Records -/

namespace Records
open Newton U2
-- Count a record precisely when the previous common period fails.
open Classical
noncomputable def count : Nat → Nat
| 0 => 0
| m+1 => if Per (diag (m+1)) (2^count m) then count m else count m + 1
def Common (m p : Nat) := ∀ j ≤ m, Per (diag j) p
theorem zeroD (t : Nat) : diag 0 t = false := right t _ (by omega)
theorem once : Per (diag 1) 1 := (periodic 0).2
theorem twice (f : S) (p : Nat) (h : Per f p) : Per f (p*2) := by
  intro i; rw [Nat.mul_two,← Nat.add_assoc,h,h]
theorem periods (m : Nat) : Common m (2^count m) := by
  induction m with
  | zero =>
    intro i hi t; have a : i=0 := by omega
    rw [a,zeroD,zeroD]
  | succ m ih =>
    rw [count]
    split
    next h =>
      intro j hj; by_cases a : j=m+1
      · subst j;exact h
      exact ih j (by omega)
    next h =>
      intro j hj; rw [Nat.pow_succ]
      by_cases a : j=m+1
      · subst j
        cases m with
        | zero => exact False.elim (h once)
        | succ m =>
          rw [Nat.mul_two]
          apply double (u:= fun i => diag (m+1) i || diag m i) (recurrence m)
          intro i; dsimp; rw [ih _ (by omega),ih m (by omega)]
      exact twice _ _ (ih _ (by omega))
theorem powerLeast (j : Nat) : ∃ k, Least (diag j) (2^k) ∧ Per (diag j) (2^k) := by
  have a := (periodic j).1
  have b : Tail (diag j) (2^j) := ⟨0,fun t _ => a t⟩
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  obtain ⟨p,hp⟩ := least_exists _ pos b
  obtain ⟨k,rfl⟩ := dyadic j (least_dvd hp b)
  exact ⟨k,hp,pure_tail pos a hp.2.1⟩
theorem liftPer (f : S) (k n : Nat) (p : Per f (2^k)) (h : k ≤ n) : Per f (2^n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact p
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.pow_succ];exact twice _ _ ih
theorem attained (m : Nat) : ∃ j ≤ m, Least (diag j) (2^count m) := by
  induction m with
  | zero => exact ⟨0,by omega,Nat.zero_lt_one,⟨0,fun i _ => by rw [zeroD,zeroD]⟩,fun _ h _ => h⟩
  | succ m ih =>
    have a := periods (m+1) (m+1) (by omega)
    rw [count] at a ⊢
    split at a
    next h =>
      rw [ite_eq_left h]; obtain ⟨j,hj,b⟩ := ih; exact ⟨j,by omega,b⟩
    next h =>
      rw [ite_eq_right h]
      obtain ⟨k,b,c⟩ := powerLeast (m+1)
      have e : count m < k := Nat.lt_of_not_ge (fun l => h (liftPer _ _ _ c l))
      refine ⟨m+1,by omega,Nat.pow_pos (by decide),⟨0,fun i _ => a i⟩,?_⟩
      intro q hq t
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) e) (b.2.2 q hq t)
theorem bound (m : Nat) (hm : 0 < m) : m/2+1 ≤ 2^count m :=
  period_bound m _ hm (Nat.pow_pos (by decide)) (periods m m (by omega))
theorem record (m : Nat) (h : 2^count m < 2^count (m+1)) :
    2^count (m+1) = 2^count m * 2 := by
  rw [count] at h ⊢
  split
  next a => rw [ite_eq_left a] at h; exact False.elim (Nat.lt_irrefl _ h)
  next => exact Nat.pow_succ _ _
theorem infinitely (N : Nat) : ∃ m ≥ N, 2^count m < 2^count (m+1) := by
  apply Classical.byContradiction; intro h
  have b (k : Nat) : 2^count (N+k) ≤ 2^count N := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have a : 2^count (N+k+1) ≤ 2^count (N+k) := Nat.le_of_not_gt
        (fun l => h ⟨N+k,by omega,l⟩)
      exact Nat.le_trans a ih
  have p := Nat.pow_pos (n:=count N) (by decide : 0 < 2)
  have := bound (N+2*2^count N) (by omega)
  have := b (2*2^count N)
  omega
theorem count_step (m : Nat) :
    count (m+1) = count m + (if 2^count m < 2^count (m+1) then 1 else 0) := by
  rw [count]
  have := Nat.pow_pos (n:=count m) (by decide : 0 < 2)
  split
  · simp
  · rw [Nat.pow_succ,ite_eq_left (by omega)]
theorem positive_attained (m : Nat) (hm : 0 < m) :
    ∃ j, 1 ≤ j ∧ j ≤ m ∧ Least (diag j) (2^count m) := by
  obtain ⟨j,hj,b⟩ := attained m
  cases j with
  | zero =>
    have e := b.2.2 1 (by decide) ⟨0,fun i _ => by rw [zeroD,zeroD]⟩
    exact ⟨1,by omega,hm,b.1,⟨0,fun i _ => periods _ _ hm i⟩,fun q hq _ => by omega⟩
  | succ j => exact ⟨j+1,by omega,hj,b⟩
theorem leastSupport (m : Nat) (hm : 0 < m) :
    ∃ k, Least (diag m) (2^k) ∧ Per (diag m) (2^k) ∧
      m/2+1 ≤ 2^k ∧ below (newton (diag m)) (2^k) ∧
      ∀ j < k, ¬ below (newton (diag m)) (2^j) := by
  obtain ⟨k,a,b⟩ := powerLeast m
  refine ⟨k,a,b,period_bound _ _ hm a.1 b,(period _ _).mp b,?_⟩
  intro j hj low
  have p := (period _ _).mpr low
  have x := a.2.2 _ (Nat.pow_pos (by decide : 0 < 2)) ⟨0,fun i _ => p i⟩
  have y := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [Nat.pow_succ] at y; have := a.1; omega
end Records

/-! ## Lists -/

namespace Lists
open Newton Algebra Blocks Transport U2
def fold (xs : List S) : S := xs.foldr plus nilS
theorem transform (xs : List S) : newton (fold xs) = fold (xs.map newton) := by
  induction xs with
  | nil => exact Newton.zero
  | cons x xs ih =>
    change newton (plus x (fold xs)) = plus (newton x) (fold (xs.map newton))
    rw [← ih];funext i; exact add _ _ _
theorem extinct (xs : List S) (t : Nat) (h : ∀ x ∈ xs, below (newton x) t) :
    below (newton (fold xs)) t := by
  induction xs with
  | nil => rw [show fold [] = nilS by rfl,Newton.zero]; exact fun _ _ => rfl
  | cons x xs ih =>
    intro i hi
    change newton (plus x (fold xs)) i = false
    rw [add,h x (by simp) i hi,ih (by intro a ha; exact h a (by simp [ha])) i hi]; rfl
theorem combine (s : S) (xs : List S) (t n : Nat)
    (h : below s (2^n)) (a : ∀ j < n, ¬ below s (2^j))
    (e : ∀ x ∈ xs, below (newton x) t) :
    Least (newton (plus s (fold xs))) (2^n) ∧
    ∀ i ≥ t, newton (plus s (fold xs)) (i+2^n) = newton (plus s (fold xs)) i := by
  rw [show newton (plus s (fold xs)) = plus (newton s) (newton (fold xs)) by
    funext i; exact add _ _ _]
  exact Transport.split s _ t n h a (extinct _ t e)
theorem finitePart (s : S) (xs : List (Nat × Nat)) (t n : Nat)
    (h : below s (2^n)) (a : ∀ j < n, ¬ below s (2^j))
    (e : ∀ x ∈ xs, x.1 &&& x.2 = x.1 ∧ x.2 < t) :
    let d := newton (plus s (fold (xs.map (fun x => co x.1 x.2))))
    Least d (2^n) ∧ ∀ i ≥ t, d (i+2^n) = d i := by
  apply combine _ _ _ _ h a
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  obtain ⟨b,c⟩ := e x hx
  intro i hi
  have := Nat.and_le_right (n:=i) (m:=x.2)
  rw [coEval _ _ _ b];simp;omega
theorem residuePart (s : S) (xs : List (Nat × Nat)) (t n : Nat)
    (h : below s (2^n)) (a : ∀ j < n, ¬ below s (2^j))
    (e : ∀ x ∈ xs, x.1 < 2^x.2 ∧ 2^x.2 ≤ t) :
    let d := newton (plus s (fold (xs.map (fun x => res x.1 x.2))))
    Least d (2^n) ∧ ∀ i ≥ t, d (i+2^n) = d i := by
  apply combine _ _ _ _ h a
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  obtain ⟨b,c⟩ := e x hx
  intro i hi
  unfold res
  rw [residue _ _ _ b];simp;omega
def twice (f : S) : S := fun x => decide (x%2=0) && f (x/2)
theorem incOdd (v m : Nat) (h : m%2=0) :
    inc (B (2*v+1) m) = twice (inc (B v (m/2))) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [inc,bbit,twice,show (2*v+1)/2=v by omega,show (2*v+1)%2=1 by omega]
    by_cases b : i%2=0
    · simp [h,b,show (i+1)%2=1 by omega]
    · rw [show (i+1)/2=i/2+1 by omega,inc];simp [h,show i%2=1 by omega,show (i+1)%2=0 by omega]
theorem incLow (v m : Nat) : inc (B (2*v) (2*m)) = B (2*v+1) (2*m) := by
  funext i
  cases i with
  | zero => simp [inc,B]
  | succ i =>
    rw [inc,bbit,bbit (2*v+1)]
    by_cases h : i%2=0
    · simp [h,show (i+1)%2=1 by omega,show (i+1)/2=i/2 by omega,show (2*v+1)/2=v by omega]
    · simp [show i%2=1 by omega,show (i+1)%2=0 by omega]
theorem incFree (v m : Nat) :
    inc (B (2*v) (2*m+1)) = plus (B (2*v+1) (2*m)) (twice (inc (B v m))) := by
  funext i
  cases i with
  | zero => simp [inc,plus,B,twice]
  | succ i =>
    rw [inc,bbit,plus,bbit (2*v+1),twice]
    by_cases h : i%2=0
    · simp [show (i+1)%2=1 by omega,show (i+1)/2=i/2 by omega,show (2*v+1)/2=v by omega,
        show (2*m+1)/2=m by omega,show (2*m+1)%2=1 by omega]
    · rw [show (i+1)/2=i/2+1 by omega,inc];simp [show (i+1)%2=0 by omega,
        show (2*m+1)/2=m by omega,show (2*m+1)%2=1 by omega]
end Lists

/-! ## Kernel -/

namespace Kernel
open U2 Newton Algebra Transport
def H : Nat → S
| 0 => nilS
| 1 => pulse 0
| 2 => pulse 1
| m+3 => inc (plus (pulse 0) (Algebra.conv (H (m+2)) (H (m+1))))
theorem unique (f : Nat → S) (a : f 1 = pulse 0) (b : f 2 = pulse 1)
    (r : ∀ m, f (m+3) = inc (plus (pulse 0) (Algebra.conv (f (m+2)) (f (m+1)))))
    (j : Nat) (hj : 0 < j) : f j = H j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => omega
    | 1 => exact a
    | 2 => exact b
    | m+3 => rw [r,ih (m+2) (by omega) (by omega),ih (m+1) (by omega) (by omega),H]
theorem closed (f g : S) (k : Nat) (a : below f (2^k)) (b : below g (2^k)) :
    below (Algebra.conv f g) (2^k) := by
  have p (s : S) (e : below s (2^k)) : Per (newton s) (2^k) :=
    (period _ _).mpr (by rw [inv];exact e)
  apply (period _ _).mp
  intro i; unfold prod; rw [p f a,p g b]
theorem upper (m k : Nat) (a : below (H (m+2)) (2^k)) (b : below (H (m+1)) (2^k)) :
    below (H (m+3)) (2^k+1) := by
  intro i hi
  have h := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  cases i with
  | zero => omega
  | succ i =>
    rw [H,inc,plus,closed _ _ k a b i (by omega)]
    simp [pulse, show i ≠ 0 by omega]
theorem finite (m : Nat) : below (H m) (2^m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => exact fun _ _ => rfl
    | 1 => intro i hi; simp [H,pulse];omega
    | 2 => intro i hi; simp [H,pulse];omega
    | n+3 =>
      intro i hi
      have z := Nat.pow_pos (n:=n+1) (by decide : 0 < 2)
      rw [Nat.pow_succ] at hi
      apply upper n (n+2) (ih _ (by omega))
      · intro j hj; apply ih (n+1) (by omega);rw [Nat.pow_succ] at hj;omega
      · have := Nat.pow_pos (n:=n+2) (by decide : 0 < 2);omega
def positive : S := fun i => decide (i ≠ 0)
theorem fixed : newton positive = positive := by
  have a : positive = plus (newton (pulse 0)) (pulse 0) := by
    funext i; simp [positive,plus,bitLucas,pulse]
  funext i;rw [a,add,inverse,plus,Bool.xor_comm]
theorem unit (g : S) (h : g 0 = false) : Algebra.conv positive g = g := by
  have a : prod positive (newton g) = newton g := by
    funext i; cases i with
    | zero => simp [prod,newton,h]
    | succ i => rfl
  unfold Algebra.conv;rw [fixed,a,inv]
theorem atZero (j : Nat) (hj : 2 ≤ j) : H j 0 = false := by
  match j with
  | 0 | 1 => omega
  | 2 => rfl
  | _+3 => rfl
theorem first (j : Nat) (hj : 2 ≤ j) : H j 1 = true := by
  match j with
  | 0 | 1 => omega
  | 2 => rfl
  | m+3 => rw [H,inc,plus,Algebra.conv,newton,prod,newton,atZero _ (by omega)];rfl
theorem three : H 3 2 = true := by
  change inc (plus (pulse 0) (Algebra.conv (pulse 1) (pulse 0))) 2 = true
  rw [singleton_or]; rfl
theorem propagate (m c : Nat) (hc : 0 < c)
    (full : ∀ j, 1 ≤ j → j ≤ c → H (m+3) j = true) :
    H (m+4) (c+1) = H (m+2) c := by
  have a (i : Nat) (hi : i ≤ c) : H (m+3) i = positive i := by
    by_cases z : i=0
    · subst i; rfl
    · rw [full _ (by omega) hi];simp [positive,z]
  rw [H,inc,plus,conv_local _ _ positive (H (m+2)) c a (fun _ _ => rfl),unit _ (atZero _ (by omega))]
  simp [pulse,show c ≠ 0 by omega]
theorem kernel (m : Nat) (hm : 2 ≤ m) (e : Nat) (he : 1 ≤ e) (h : 2*e ≤ m+1) : H m e = true := by
  induction m using Nat.strongRecOn generalizing e with
  | ind m ih =>
    by_cases q : e=1
    · subst e;exact first m hm
    by_cases b : m=3
    · subst m;rw [show e=2 by omega];exact three
    obtain ⟨j,rfl⟩ : ∃ j,m=j+4 := ⟨m-4,by omega⟩
    obtain ⟨c,rfl⟩ : ∃ c,e=c+1 := ⟨e-1,by omega⟩
    rw [propagate j c (by omega) (fun i l u => ih _ (by omega) (by omega) i l (by omega))]
    apply ih <;> omega
theorem absence (e : Nat) (he : 2 ≤ e) : H (2*e-2) e = false := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases b : e=1
    · subst e; rfl
    let j := 2*e-4
    have r : 2*(e+1)-2=j+4 := by unfold j;omega
    rw [r,propagate j e (by omega) (fun i l u => kernel _ (by omega) i l (by unfold j;omega)),
        show j+2=2*e-2 by unfold j;omega,ih (by omega)]
theorem stabilization (e m : Nat) (he : 1 ≤ e) (hm : 2 ≤ m) :
    (∀ i ≥ m, H i e = true) ↔ max 2 (2*e-1) ≤ m := by
  constructor
  · intro a;apply Nat.le_of_not_gt; intro l
    have h := a (2*e-2) (by omega)
    rw [absence _ (by omega)] at h; contradiction
  · intro a i hi;exact kernel _ (by omega) _ he (by omega)
theorem firstFail (P : Nat → Prop) (n : Nat) (h : ¬ P n) :
    ∃ i ≤ n, ¬ P i ∧ ∀ j < i, P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∀ j < n, P j
    · exact ⟨n,by omega,h,b⟩
    have e : ∃ j < n, ¬ P j := by
      apply Classical.byContradiction; intro q
      exact b (fun j hj => Classical.byContradiction (fun u => q ⟨j,hj,u⟩))
    obtain ⟨j,hj,u⟩ := e
    obtain ⟨i,hi,c,d⟩ := ih j hj u
    exact ⟨i,by omega,c,d⟩
theorem crossing (k : Nat) :
    ∃ m, 2 ≤ m ∧ m ≤ max 2 (2^(k+1)-1) ∧ H m (2^k) = true ∧
      below (H m) (2^k+1) ∧ ∀ j < m, below (H j) (2^k) := by
  let n := max 2 (2^(k+1)-1)
  have p := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  have a : ¬ below (H n) (2^k) := by
    intro b
    have z := b (2^k) (by omega)
    rw [kernel n (by unfold n;omega) _ p (by unfold n;rw [Nat.pow_succ];omega)] at z
    contradiction
  obtain ⟨m,hm,u,v⟩ := firstFail (fun j => below (H j) (2^k)) n a
  change ¬ below (H m) (2^k) at u
  have b : 2 ≤ m := by
    apply Nat.le_of_not_gt; intro l
    apply u; intro i hi
    match m with
    | 0 => rfl
    | 1 => simp [H,pulse];omega
    | _+2 => omega
  have c : below (H m) (2^k+1) := by
    match m with
    | 0 | 1 => omega
    | 2 => intro i hi; simp [H,pulse];omega
    | j+3 => exact upper j k (v _ (by omega)) (v _ (by omega))
  refine ⟨m,b,hm,?_,c,v⟩
  cases e : H m (2^k) with
  | true => rfl
  | false =>
    apply False.elim;apply u;intro i hi
    by_cases r : i=2^k
    · subst i;exact e
    exact c _ (by omega)
end Kernel

/-! ## Census -/

namespace Census
open U6 U2 Newton Orbits
def coeff (a b c d : Bool) := a ^^ b ^^ c ^^ d
def table (a b c d x y : Bool) := if x then (if y then d else c) else (if y then b else a)
theorem expansion (a b c d x y : Bool) :
    table a b c d x y = (a ^^ ((a ^^ c) && x) ^^ ((a ^^ b) && y) ^^
      (coeff a b c d && x && y)) := by decide +revert
def affine (a b c d : Bool) :=
  ∃ e f g : Bool, ∀ x y, table a b c d x y = (e ^^ (f && x) ^^ (g && y))
def speed (a b c d : Bool) (u : Int) : Int :=
  (a ^^ c).toNat + 2*((a ^^ b).toNat:Int) + 3*((coeff a b c d).toNat:Int)*u
theorem affineTest (a b c d : Bool) : affine a b c d ↔ coeff a b c d = false := by
  unfold affine; decide +revert
theorem constant (a b c d : Bool) :
    (∀ u, speed a b c d u = speed a b c d 0) ↔ affine a b c d := by
  rw [affineTest]
  constructor
  · intro h
    have e := h 1
    cases t : coeff a b c d with
    | false => rfl
    | true => simp [speed,t] at e; omega
  · intro h u; simp [speed,h]
def branch (n : Nat) (x : Bool) := coeff (wolfram n x false false)
  (wolfram n x false true) (wolfram n x true false) (wolfram n x true true)
def weight (n : Nat) := (branch n false).toNat + (branch n true).toNat
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem census :
    ((List.range 256).filter (fun n => weight n == 0)).length = 64 ∧
    ((List.range 256).filter (fun n => weight n == 1)).length = 128 ∧
    ((List.range 256).filter (fun n => weight n == 2)).length = 64 := by decide
def response (a b c d : Bool) (u : Int) : Int :=
  (a.toNat:Int) + ((a ^^ c).toNat:Int)*u + ((a ^^ b).toNat:Int)*u +
    ((coeff a b c d).toNat:Int)*u*u - u
theorem switch110 (u : Int) :
    response false true true true u = u*(u+1) ∧ speed false true true true u = 3*(u+1) ∧
    response false true true false u = u ∧ speed false true true false u = 3 := by
  simp [response,speed,coeff,Int.mul_add];omega

def symmTest (r : Nat) := (r.testBit 1 == r.testBit 4) && (r.testBit 3 == r.testBit 6)
theorem reversal (r : Nat) : (∀ x y z, wolfram r x y z = wolfram r z y x) ↔ symmTest r = true := by
  constructor
  · intro h
    simp only [symmTest,Bool.and_eq_true,beq_iff_eq]
    exact ⟨h false false true,h false true true⟩
  · intro h
    simp only [symmTest,Bool.and_eq_true,beq_iff_eq] at h
    intro x y z
    cases x <;> cases y <;> cases z <;> first | rfl | exact h.1 | exact h.1.symm | exact h.2 | exact h.2.symm
set_option maxRecDepth 8192 in
theorem symmetricCount : ((List.range 256).filter symmTest).length = 64 := by decide
def centered (a b c d e f : Bool) (u : Int) : Int :=
  ((a ^^ b).toNat:Int) - ((a ^^ e).toNat:Int) +
  (((coeff a b c d).toNat:Int)-((coeff a e c f).toNat:Int))*u
theorem converse (a b c d e f : Bool) :
    (∀ u, centered a b c d e f u = 0) ↔ b=e ∧ d=f := by
  constructor
  · intro h
    have x := h 0
    have y := h 1
    clear h; revert y x; decide +revert
  · rintro ⟨rfl,rfl⟩ u;simp [centered]
def five (a b c d e : Bool) := (a && c) ^^ (b && e) ^^ (c && d)
theorem counterexample (u : Int) :
    (-2+0)*u + (-1+2)*u + (0+1)*u = 0 ∧
    five true false true false false ≠ five false false true false true := by
  exact ⟨by omega,by decide⟩
def moment (r : Nat) := centered (r.testBit 0) (r.testBit 1) (r.testBit 2)
  (r.testBit 3) (r.testBit 4) (r.testBit 6)
theorem symmetry (r : Nat) : (∀ u, moment r u = 0) ↔
    ∀ x y z, wolfram r x y z = wolfram r z y x := by
  unfold moment
  rw [converse,reversal]; simp [symmTest]
theorem lift110 (x y : Bool) :
    wolfram 110 false x y = table false true true true x y ∧
    wolfram 110 true x y = table false true true false x y := by decide +revert
end Census

/-! ## Named -/

namespace Named
open U2 U6 Newton Orbits
theorem delta (t : Nat) (i : Int) : orbit (wolfram 204) t i = decide (i=0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : ∀ a b c, wolfram 204 a b c = b := by decide
    rw [orbit,h,ih]
theorem interval (t : Nat) (i : Int) (r : Nat) (hr : r=220 ∨ r=252) :
    orbit (wolfram r) t i = decide (0≤i ∧ i≤t) := by
  induction t generalizing i with
  | zero => apply Bool.eq_iff_iff.mpr; simp [orbit];omega
  | succ t ih =>
    have h : ∀ a b c, wolfram r a b c = (b || (a && (!c || decide (r=252)))) := by
      rcases hr with rfl|rfl <;> decide
    rw [orbit,h,ih,ih,ih]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
theorem alternating (t : Nat) (i : Int) (r : Nat) (hr : r=28 ∨ r=156) :
    orbit (wolfram r) t i = decide (i=t ∨ (0≤i ∧ i<t ∧ i%2=0)) := by
  induction t generalizing i with
  | zero => simp [orbit];omega
  | succ t ih =>
    have h : ∀ a b c, wolfram r a b c =
        ((!a && b) || (a && !b && !c) || (a && b && c && decide (r=156))) := by
      rcases hr with rfl|rfl <;> decide
    rw [orbit,h,ih,ih,ih]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
theorem matrices (t k : Nat) :
    col 204 k t = decide (t=k) ∧ col 220 k t = decide (k≤t) ∧
    col 28 k t = (decide (k=0) ^^ decide (1≤k ∧ k≤t ∧ t%2=k%2)) := by
  unfold col
  rw [delta,interval _ _ _ (Or.inl rfl),alternating _ _ _ (Or.inl rfl)]
  by_cases hk : k=0
  · simp [hk]
  · refine ⟨?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr <;> simp [hk] <;> omega
def diff (y : S) : S
| 0 => y 0
| k+1 => y (k+1) ^^ y k
theorem inverse (x y : S) : (∀ t, total x (t+1) = y t) ↔ x = diff y := by
  constructor
  · intro h;funext k
    cases k with
    | zero => simpa [diff,total] using h 0
    | succ k =>
      rw [diff,←h,←h,total.eq_2 x (k+1)]
      simp [Bool.xor_comm, Bool.xor_left_comm]
  · rintro rfl t
    induction t with
    | zero => simp [total,diff]
    | succ t ih =>
      rw [total.eq_2 _ (t+1),ih,diff]
      simp [Bool.xor_comm]
end Named

/-! ## Green -/

namespace Green
open U4
def seed : Row := fun i k => if i=0 ∧ k=0 then 1 else 0
def B := run step seed
def S (t k : Nat) (i : Int) := source (B t i) (B t (i+1)) k
-- Coefficients by successive multiplication by 1 + x + x².
def tri : Nat → Int → Int
| 0,j => if j=0 then 1 else 0
| t+1,j => tri t j + tri t (j-1) + tri t (j-2)
def T (t : Nat) (i : Int) := tri t (i+t)
theorem kernelStep (t : Nat) (i : Int) :
    T (t+1) i = T t (i-1) + T t i + T t (i+1) := by
  unfold T;rw [tri]
  rw [show i+↑(t+1:Nat)-2=i-1+t by omega,show i+↑(t+1:Nat)-1=i+t by omega,
      show i+↑(t+1:Nat)=i+1+t by omega];omega
theorem even (t : Nat) (i : Int) : T t (-i) = T t i := by
  induction t generalizing i with
  | zero => simp [T,tri]
  | succ t ih =>
    rw [kernelStep,kernelStep,show -i-1=-(i+1) by omega,show -i+1=-(i-1) by omega,ih,ih,ih];omega
theorem zeroLayer (t : Nat) (i : Int) : B t i 0 = T t i := by
  induction t generalizing i with
  | zero => simp [B,run,seed,T,tri]
  | succ t ih =>
    change step (B t) i 0 = _
    rw [layer0,ih,ih,ih,kernelStep]
theorem column (t : Nat) (k : Int) : B t (t-k) 0 = tri t k := by
  rw [zeroLayer,←even];unfold T;rw [show -((t:Int)-k)+t=k by omega]
theorem vanishes (b c : Series) (k : Nat) (h : ∀ j, b j=0) : source b c k=0 := by
  unfold source
  generalize List.range k = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.sum_cons,h,Int.zero_mul,Int.zero_add,ih]
theorem cone (t : Nat) (i : Int) (h : i < -(t:Int) ∨ t < i) (k : Nat) : B t i k = 0 := by
  induction t generalizing i k with
  | zero => simp [B,run,seed,show i≠0 by omega]
  | succ t ih =>
    change step (B t) i k = _
    unfold step
    rw [vanishes _ _ _ (ih i (by omega)),ih _ (by omega),ih i (by omega),ih _ (by omega)]
    rfl
def shell (f : Int → Int) : Nat → Int
| 0 => f 0
| n+1 => shell f n + f (n+1:Nat) + f (-(↑(n+1:Nat):Int))
theorem impulse (f : Int → Int) (n : Nat) (i : Int) :
    shell (fun p => T 0 (i-p)*f p) n = if -(n:Int) ≤ i ∧ i ≤ n then f i else 0 := by
  have e (p : Int) : T 0 (i-p)*f p = if i=p then f i else 0 := by
    by_cases h : i=p
    · simp [T,tri,h]
    · simp [T,tri,show i-p≠0 by omega,h]
  induction n with
  | zero => rw [shell,e];repeat' first | split | omega
  | succ n ih => rw [shell,ih,e,e];repeat' first | split | omega
def wave (s k m : Nat) (i : Int) := shell (fun p => T m (i-p) * S s k p) s
theorem start (s k : Nat) (i : Int) : wave s k 0 i = S s k i := by
  unfold wave;rw [impulse];split
  · rfl
  · exact (vanishes _ _ _ (cone s i (by omega))).symm
theorem advance (s k m : Nat) (i : Int) :
    wave s k (m+1) i = wave s k m (i-1) + wave s k m i + wave s k m (i+1) := by
  unfold wave
  suffices ∀ n : Nat, shell (fun p => T (m+1) (i-p)*S s k p) n =
      shell (fun p => T m (i-1-p)*S s k p) n + shell (fun p => T m (i-p)*S s k p) n +
      shell (fun p => T m (i+1-p)*S s k p) n from this s
  have e (p : Int) : T (m+1) (i-p)*S s k p =
      T m (i-1-p)*S s k p + T m (i-p)*S s k p + T m (i+1-p)*S s k p := by
    rw [kernelStep,Int.add_mul,Int.add_mul,show i-p-1=i-1-p by omega,show i-p+1=i+1-p by omega]
  intro n
  induction n with
  | zero => exact e 0
  | succ n ih => simp only [shell,ih];rw [e,e];omega
def history (k t : Nat) (i : Int) : Nat → Int
| 0 => 0
| s+1 => history k t i s + wave s k (t-1-s) i
theorem propagate (k t n : Nat) (i : Int) (h : n ≤ t) :
    history k (t+1) i n = history k t (i-1) n + history k t i n + history k t (i+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [history,ih (by omega),show t+1-1-n=t-1-n+1 by omega,advance]
    omega
theorem duhamel (k t : Nat) (i : Int) : B t i (k+1) = history (k+1) t i t := by
  induction t generalizing i with
  | zero => simp [B,run,seed,history]
  | succ t ih =>
    change step (B t) i (k+1) = _
    unfold step
    rw [history,propagate _ t t i (by omega),show t+1-1-t=0 by omega,start,ih,ih,ih]
    rfl
end Green

/-! ## Digits -/

namespace Digits
open U4
-- Euclid's prime element definition in the natural numbers.
def Prime (p : Nat) := 1 < p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b
theorem above (n j : Nat) (h : n < j) : bin n j = 0 := by
  induction n generalizing j with
  | zero => cases j with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [bin,ih j (by omega),ih (j+1) (by omega)]
theorem top (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin,ih,above _ _ (by omega)]
theorem mark (n k : Nat) : (k+1)*bin (n+1) (k+1) = (n+1)*bin n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [bin]
  | succ n ih =>
    rw [bin,Nat.mul_add,ih]
    cases k with
    | zero => simp [bin];omega
    | succ k =>
      have e := ih k
      rw [Nat.succ_mul (k+1),e,bin]
      simp only [Nat.succ_mul,Nat.mul_add]
      omega
theorem vanish (p : Nat) (hp : Prime p) (j : Nat) (a : 0<j) (b : j<p) :
    bin p j % p = 0 := by
  apply Nat.dvd_iff_mod_eq_zero.mp
  apply (hp.2 j (bin p j) ?_).resolve_left
  · intro h; exact Nat.not_le.mpr b (Nat.le_of_dvd a h)
  · cases p with
    | zero => omega
    | succ n => cases j with
      | zero => omega
      | succ k => rw [mark]; exact Nat.dvd_mul_right _ _
theorem addCong {a b c d p : Nat} (h : a%p=c%p) (g : b%p=d%p) :
    (a+b)%p=(c+d)%p := by rw [Nat.add_mod,h,g,←Nat.add_mod]
theorem mulCong {a b c p : Nat} (h : a%p=b%p) : (a*c)%p=(b*c)%p := by
  rw [Nat.mul_mod,h,←Nat.mul_mod]
def Row (p n r : Nat) := ∀ q j, j<p →
  bin (p*n+r) (p*q+j) % p = bin r j * bin n q % p
theorem advance (p n r : Nat) (a : r+1<p) (h : Row p n r) : Row p n (r+1) := by
  intro q j hj
  rw [←Nat.add_assoc]
  cases j with
  | succ j =>
    rw [←Nat.add_assoc,bin,bin,Nat.add_mul]
    exact addCong (h q j (by omega)) (h q _ hj)
  | zero =>
    simp only [Nat.add_zero,bin.eq_1,Nat.one_mul]
    cases q with
    | zero => simp [bin]
    | succ q =>
      have u := h q (p-1) (by omega)
      have v := h (q+1) 0 (by omega)
      rw [above r _ (by omega),Nat.zero_mul] at u
      rw [Nat.add_zero,bin.eq_1,Nat.one_mul] at v
      rw [Nat.mul_succ,show p*q+p=p*q+(p-1)+1 by omega,bin]
      rw [Nat.mul_succ,show p*q+p=p*q+(p-1)+1 by omega] at v
      simpa using addCong u v
theorem carry (p n : Nat) (hp : Prime p) (h : Row p n (p-1)) : Row p (n+1) 0 := by
  have a := hp.1
  intro q j hj
  rw [Nat.add_zero,Nat.mul_succ,show p*n+p=p*n+(p-1)+1 by omega]
  cases j with
  | succ j =>
    rw [←Nat.add_assoc,bin.eq_3]
    have e := addCong (h q j (by omega)) (h q (j+1) hj)
    rw [←Nat.add_mul,←bin.eq_3,show (p-1).succ=p by omega] at e
    rw [Nat.add_assoc (p*q) j 1,e,bin.eq_2,Nat.zero_mul,←Nat.zero_mul (bin n q)]
    exact mulCong (by rw [vanish p hp _ (by omega) hj,Nat.zero_mod])
  | zero =>
    rw [Nat.add_zero,bin.eq_1,Nat.one_mul]
    cases q with
    | zero => simp [bin]
    | succ q =>
      have u := h q (p-1) (by omega)
      have v := h (q+1) 0 (by omega)
      rw [top,Nat.one_mul] at u
      rw [Nat.add_zero,bin.eq_1,Nat.one_mul] at v
      rw [Nat.mul_succ,show p*q+p=p*q+(p-1)+1 by omega,bin,bin]
      rw [Nat.mul_succ,show p*q+p=p*q+(p-1)+1 by omega] at v
      exact addCong u v
theorem decimate (p : Nat) (hp : Prime p) (n r : Nat) (hr : r<p) : Row p n r := by
  have a := hp.1
  have all (m : Nat) (h : Row p m 0) : ∀ i, i<p → Row p m i := by
    intro i hi
    induction i with
    | zero => exact h
    | succ i ih => exact advance _ _ _ hi (ih (by omega))
  apply all _ _ _ hr
  induction n with
  | zero =>
    intro q j hj
    cases q with
    | zero => simp [bin]
    | succ q =>
      simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_succ,bin.eq_2,Nat.mul_zero]
      rw [above 0 _ (by omega)]
  | succ n ih => exact carry p n hp (all _ ih _ (by omega))
theorem shift (p : Nat) (hp : Prime p) (x r k : Nat) (hr : r<p) :
    bin (p*x+r) k % p = bin r (k%p) * bin x (k/p) % p := by
  have e := decimate p hp x r hr (k/p) (k%p) (Nat.mod_lt k (by omega))
  rwa [Nat.add_comm (p*(k/p)),Nat.mod_add_div] at e
def product (p : Nat) : Nat → Nat → Nat → Nat
| 0,_,_ => 1
| t+1,m,k => bin (m%p) (k%p) * product p t (m/p) (k/p)
theorem lucas (p : Nat) (hp : Prime p) (t m k : Nat) (hm : m < p^t) (hk : k < p^t) :
    bin m k % p = product p t m k % p := by
  have a := hp.1
  induction t generalizing m k with
  | zero =>
    simp only [Nat.pow_zero] at hm hk
    rw [show m=0 by omega,show k=0 by omega];rfl
  | succ t ih =>
    rw [Nat.pow_succ] at hm hk
    have e := shift p hp (m/p) (m%p) k (Nat.mod_lt _ (by omega))
    rw [Nat.add_comm (p*(m/p)),Nat.mod_add_div] at e
    rw [e,product,Nat.mul_mod,ih _ _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hm)
      ((Nat.div_lt_iff_lt_mul (by omega)).mpr hk),←Nat.mul_mod]
end Digits

/-! ## PrimePeriod -/

namespace PrimePeriod
open U5 Integral Digits
theorem cast (n k : Nat) : bin n k = (U4.bin n k : Int) := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [bin,U4.bin,ih,ih,Int.natCast_add]
theorem sparse (p : Nat) (hp : Prime p) (t k : Nat) (a : 0<k) (b : k<p^t) :
    U4.bin (p^t) k % p = 0 := by
  have pos := hp.1
  induction t generalizing k with
  | zero => simp at b;omega
  | succ t ih =>
    rw [Nat.pow_succ] at b
    rw [Nat.pow_succ,Nat.mul_comm,←Nat.add_zero (p*p^t),shift p hp _ _ _ (by omega)]
    by_cases h : k%p=0
    · have g := Nat.div_pos (Nat.le_of_dvd a (Nat.dvd_of_mod_eq_zero h)) (by omega)
      rw [h,U4.bin,Nat.one_mul,ih _ g ((Nat.div_lt_iff_lt_mul (by omega)).mpr b)]
    · rw [above 0 _ (by omega),Nat.zero_mul,Nat.zero_mod]
def Per (p : Nat) (f : Seq) (d : Nat) := ∀ n, f (n+d) % (p:Int) = f n % (p:Int)
theorem jump (p : Nat) (hp : Prime p) (t : Nat) (f : Seq) (i : Nat) :
    f (i+p^t) % (p:Int) = (f i + diff f (p^t) i) % (p:Int) := by
  have pos := hp.1
  have q : 0<p^t := Nat.pow_pos (by omega)
  have e (k : Nat) (a : 0<k) (b : k≤p^t) :
      sum (fun j => bin (p^t) j * diff f j i) k % (p:Int) = f i % (p:Int) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k;simp [sum,bin,diff]
      have z : bin (p^t) k % (p:Int)=0 := by
        rw [cast,←Int.natCast_emod,sparse p hp t k (by omega) (by omega)];rfl
      rw [sum,Int.add_emod,ih (by omega) (by omega),Int.mul_emod,z]
      simp
  rw [←newton f (p^t) i,eval,sum,Int.add_emod,e _ q (by omega),cast,top]
  rw [Int.add_emod (f i) (diff f (p^t) i)];simp
theorem period (p : Nat) (hp : Prime p) (t : Nat) (u : Seq) :
    Per p (eval u) (p^t) ↔ ∀ k ≥ p^t, u k % (p:Int) = 0 := by
  let v : Seq := fun i => u (i+p^t)
  let z : Seq := fun _ => 0
  have zero (n : Nat) : eval z n = 0 := by
    unfold eval
    generalize n+1=m
    induction m with
    | zero => rfl
    | succ m ih => rw [sum,ih];simp [z]
  have e (i : Nat) : eval u (i+p^t) % (p:Int) = eval u i % (p:Int) ↔
      eval v i % (p:Int) = 0 := by
    rw [jump p hp,lower,Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.add_comm (eval u i),Int.add_sub_cancel]
  constructor
  · intro h k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    have g : Cong p (eval v) (eval z) (j+1) := by
      intro i _;rw [zero,(e i).mp (h i),Int.zero_emod]
    have w := congrCoeff _ _ _ _ g
    rw [recover,recover] at w
    have r := w j (by omega)
    simpa [v,z,Nat.add_comm] using r
  · intro h i
    apply (e i).mpr
    have g : Cong p v z (i+1) := by
      intro j _;simp [v,z,h _ (show p^t ≤ j+p^t by omega)]
    have w := congrEval _ _ _ _ g i (by omega)
    rwa [zero,Int.zero_emod] at w
theorem divisor (p : Nat) (hp : Prime p) (t q : Nat) (h : q ∣ p^t) :
    ∃ j ≤ t, q = p^j := by
  have pos := hp.1
  induction t generalizing q with
  | zero => rw [Nat.pow_zero] at h;exact ⟨0,by omega,Nat.eq_one_of_dvd_one h⟩
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    obtain ⟨r,e⟩ := h
    rcases hp.2 q r (by rw [←e];exact Nat.dvd_mul_right _ _) with a|a
    · obtain ⟨d,rfl⟩ := a
      rw [Nat.mul_assoc] at e
      obtain ⟨j,hj,rfl⟩ := ih d ⟨r,Nat.mul_left_cancel (by omega) e⟩
      exact ⟨j+1,by omega,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    · obtain ⟨d,rfl⟩ := a
      rw [Nat.mul_left_comm q p d] at e
      obtain ⟨j,hj,b⟩ := ih q ⟨d,Nat.mul_left_cancel (by omega) e⟩
      exact ⟨j,by omega,b⟩
theorem least (p : Nat) (f : Seq) (m : Nat) (hm : 0<m) (h : Per p f m) :
    ∃ q, 0<q ∧ Per p f q ∧ (∀ r, 0<r → Per p f r → q≤r) ∧ q ∣ m := by
  obtain ⟨q,_,a,b⟩ := Kernel.firstFail (fun x => ¬(0<x ∧ Per p f x)) m (fun n => n ⟨hm,h⟩)
  obtain ⟨hq,g⟩ := Classical.byContradiction a
  refine ⟨q,hq,g,fun r hr gr => Nat.le_of_not_gt (fun l => b r l ⟨hr,gr⟩),?_⟩
  apply Nat.dvd_of_mod_eq_zero
  have mul (n k : Nat) : f (n+q*k) % (p:Int) = f n % (p:Int) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,g,ih]
  by_cases z : m%q=0
  · exact z
  apply False.elim
  apply b _ (Nat.mod_lt m hq)
  refine ⟨Nat.pos_of_ne_zero z,?_⟩
  intro n
  rw [←mul (n+m%q) (m/q),Nat.add_assoc,Nat.mod_add_div,h]
theorem exactPeriod (p : Nat) (hp : Prime p) (u : Seq) (d t : Nat)
    (hd : u d % (p:Int) ≠ 0) (hu : ∀ i>d, u i % (p:Int) = 0)
    (ht : d < p^t) (lo : ∀ j<t, p^j ≤ d) :
    Per p (eval u) (p^t) ∧ ∀ r, 0<r → Per p (eval u) r → p^t ≤ r := by
  have a := hp.1
  have g := (period p hp t u).mpr (fun i hi => hu i (by omega))
  obtain ⟨q,_,b,c,e⟩ := least p _ _ (Nat.pow_pos (by omega)) g
  obtain ⟨j,hj,rfl⟩ := divisor _ hp t q e
  have he : j=t := by
    suffices ¬ j<t by omega
    intro l;exact hd ((period p hp j u).mp b d (lo j l))
  subst j;exact ⟨g,c⟩
theorem localDigits (p : Nat) (hp : Prime p) (t k : Nat) (hk : k<p^t) (n : Nat) :
    U4.bin n k % p = U4.bin (n%p^t) k % p := by
  have a := hp.1
  induction t generalizing k n with
  | zero => rw [Nat.pow_zero] at hk;rw [show k=0 by omega,U4.bin,U4.bin]
  | succ t ih =>
    have e (x : Nat) : U4.bin x k % p = U4.bin (x%p) (k%p) * U4.bin (x/p) (k/p) % p := by
      have g := shift p hp (x/p) (x%p) k (Nat.mod_lt _ (by omega))
      rwa [Nat.add_comm (p*(x/p)),Nat.mod_add_div] at g
    rw [Nat.pow_succ] at hk
    rw [e,e (n%p^(t+1)),Nat.pow_succ,Nat.mul_comm (p^t),Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd n (Nat.dvd_mul_right _ _),Nat.mul_mod,
        ih _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hk),←Nat.mul_mod]
end PrimePeriod

/-! ## Ceiling -/

namespace Ceiling
open Newton Algebra U2
def bound (f : S) (a : Nat) := below (newton f) a
theorem dec (f : S) (a : Nat) (h : bound f (a+1)) : bound (delta f) a :=
  fun i hi => h (i+1) (by omega)
theorem shift (f : S) (a : Nat) (h : bound f a) : bound (sh f) a := by
  intro i hi
  rw [←exchange,delta,h _ (by omega),h i hi];rfl
theorem empty (f : S) (h : bound f 0) : f=nilS := by
  have e : newton f = nilS := funext (fun i => h i (by omega))
  rw [←inv f,e,Newton.zero]
theorem product (n a b : Nat) (f g : S) (s : a+b=n) (u : bound f a) (v : bound g b) :
    bound (prod f g) (n-1) := by
  induction n using Nat.strongRecOn generalizing f g a b with
  | ind n ih =>
    cases a with
    | zero =>
      rw [empty f u,show prod nilS g = nilS by rfl]
      intro i _;rw [Newton.zero];rfl
    | succ a =>
      cases b with
      | zero =>
        rw [empty g v,show prod f nilS = nilS by funext i;simp [prod,nilS]]
        intro i _;rw [Newton.zero];rfl
      | succ b =>
        have d : delta (prod f g) = plus (prod (delta f) (sh g)) (prod f (delta g)) := by
          funext i;simp only [delta,prod,plus,sh]
          cases f i <;> cases f (i+1) <;> cases g i <;> cases g (i+1) <;> rfl
        intro i hi
        cases i with
        | zero => omega
        | succ i =>
          rw [newton,d,Newton.add,ih (n-1) (by omega) a (b+1) _ _ (by omega) (dec _ _ u) (shift _ _ v) i (by omega),
            ih (n-1) (by omega) (a+1) b _ _ (by omega) u (dec _ _ v) i (by omega)]
          rfl
def F : Nat → Nat
| 0 => 0
| 1 => 1
| n+2 => F (n+1) + F n
theorem pos (n : Nat) : 0 < F (n+1) := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [F];omega
theorem fibonacci (m : Nat) : bound (diag m) (F (m+1)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      rw [show diag 0=nilS from funext (fun t => right t _ (by omega))]
      intro i _;rw [Newton.zero];rfl
    | 1 => exact (period _ 0).mp (periodic 0).2
    | 2 => exact (period _ 1).mp (periodic 1).2
    | m+3 =>
      have u := ih (m+2) (by omega)
      have v := ih (m+1) (by omega)
      have p := pos (m+1)
      have q := pos (m+2)
      have e : delta (diag (m+3)) =
          plus (plus (diag (m+2)) (diag (m+1))) (prod (diag (m+2)) (diag (m+1))) := by
        funext i;rw [delta,recurrence (m+1)]
        simp only [plus,prod]
        cases diag (m+3) i <;> cases diag (m+2) i <;> cases diag (m+1) i <;> rfl
      have z := product _ _ _ _ _ rfl u v
      intro i hi
      change F (m+2+1) + F (m+1+1) ≤ i at hi
      cases i with
      | zero => omega
      | succ i =>
        rw [newton,e,Newton.add,Newton.add,u i (by omega),v i (by omega),z i (by omega)];rfl
theorem reflected (m : Nat) :
    newton (fun t => orbit r86 t ((m:Int)-1-t)) = newton (diag m) := by
  apply congrArg newton; funext t; simp only [mirror,diag];congr 1;omega
theorem source (a b c : Bool) : r86 a b c = (a ^^ b ^^ c ^^ (a && b)) := by decide +revert
theorem depends : (r86 true true false ^^ true) ≠ (r86 false true false ^^ false) := by decide
end Ceiling

/-! ## Cubes -/

namespace Cubes
open U1
def literal (d : D) (x : Bool) : List Bool :=
  match d with
  | .lo => [!x]
  | .hi => [x]
  | .free => []
def cube (ds : List D) (xs : List Bool) :=
  ((ds.zip xs).flatMap (fun p => literal p.1 p.2)).all id
theorem indicator (ds : List D) (xs : List Bool) (h : ds.length=xs.length) :
    block ds xs = cube ds xs := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp_all [block,cube]
  | cons d ds ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [block,ih xs h]
      cases d <;> simp [cube,literal,bit]
def esop (ds : List (List D)) (xs : List Bool) :=
  (ds.map (fun d => cube d xs)).foldr Bool.xor false
theorem evaluate (ds : List (List D)) (xs : List Bool) (h : ∀ d ∈ ds, d.length=xs.length) :
    blocks ds xs = esop ds xs := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [blocks]; rw [indicator _ _ (h d (by simp)),ih (fun u hu => h u (by simp [hu]))]
    rfl
theorem minimization (f : F) (k n : Nat) :
    cover f k n ↔ ∃ ds : List (List D), ds.length=n ∧ (∀ d ∈ ds,d.length=k) ∧
        ∀ x, x.length=k → esop ds x = f x := by
  constructor
  · rintro ⟨ds,a,b,c⟩
    refine ⟨ds,a,b,?_⟩; intro x h
    rw [←evaluate ds x (fun d hd => (b d hd).trans h.symm),c x h]
  · rintro ⟨ds,a,b,c⟩
    refine ⟨ds,a,b,?_⟩; intro x h
    rw [evaluate ds x (fun d hd => (b d hd).trans h.symm),c x h]
theorem splitBlock (d : List D) (a b : List Bool) :
    block d (a++b) = (block (d.take a.length) a && block (d.drop a.length) b) := by
  induction a generalizing d with
  | nil => simp [block]
  | cons x a ih =>
    cases d with
    | nil => simp [block]
    | cons y d => simp [block,ih,Bool.and_assoc]
def matrix : List (F × F) → List Bool → List Bool → Bool
| [],_,_ => false
| (u,v)::l,a,b => (u a && v b) ^^ matrix l a b
def factors (h : Nat) (ds : List (List D)) :=
  ds.map (fun d => (block (d.take h),block (d.drop h)))
theorem factorization (ds : List (List D)) (a b : List Bool) :
    blocks ds (a++b) = matrix (factors a.length ds) a b := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [blocks]; rw [splitBlock,ih];rfl
-- Rank bounded by n means a decomposition into at most n outer products.
def rankLE (f : F) (h l n : Nat) := ∃ L : List (F × F), L.length ≤ n ∧
  ∀ a b, a.length=h → b.length=l → matrix L a b = f (a++b)
theorem rankBound (f : F) (k n : Nat) (c : cover f k n) (h : Nat) (u : h≤k) :
    rankLE f h (k-h) n := by
  obtain ⟨ds,rfl,_,a⟩ := c
  refine ⟨factors h ds,by simp [factors],?_⟩
  intro x y hx hy
  rw [←hx,←factorization,a _ (by rw [List.length_append];omega)]
end Cubes

open U2

theorem sameCell (t : Nat) (x : Int) :
    orbit r30 t x = Rule30Jen.cell t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [orbit,Rule30Jen.cell,ih,ih,ih]; rfl

theorem left (m t : Nat) : D (m+2) t = orbit r30 t ((m:Int)-t) := by
  unfold D
  rw [mirror]
  congr 1
  omega

theorem leftKit (m t : Nat) : D (m+2) t = Rule30Diagonals.D m t := by
  rw [left,sameCell]; rfl

theorem rightKit (m t : Nat) : diag (m+1) t = Rule30Diagonals.R m t := by
  rw [diag,sameCell,Rule30Diagonals.R]
  congr 1; omega

theorem kitLeastLeft (m : Nat) :
    Least (Rule30Diagonals.D m) (2^exponent (m+2)) := by
  rw [← funext (leftKit m)]
  exact minimal _

end Ruliology.CellularAutomata.Rule30Nersissian
