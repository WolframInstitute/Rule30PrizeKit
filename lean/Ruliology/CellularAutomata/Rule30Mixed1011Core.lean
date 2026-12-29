module

public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30FastImage

/-!
# Strip comparisons for mixed 1011 words

A pass propagates a six-cell set under arbitrary exterior inputs. In the
synchronized case it also equates the masked outputs of two traversals.
Each piece contracts four nested sets except that one piece can stay in V.
The final set A synchronizes the outputs. Contracts compose under append.

For the exceptional single words a nonincreasing rank bounds the number of
windows without synchronization. Both arguments use window_jen_col.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30Realization Rule30FiniteStrips Rule30FastImage Rule30FiniteMaskedJen
abbrev Word := List Bool

def reads (x : Int → Bool) (i : Int) (t : Nat) (w : Word) :=
  ∀ j, j < w.length → evol x (t+j) i = w.getD j false

def sees (x : Int → Bool) (i : Int) (t S : Nat) :=
  ∃ r, Enc x 6 t i r ∧ S.testBit r = true

def Pass (sync : Bool) (X Y : Nat) (w : Word) : Prop :=
  ∀ (x : Int → Bool) (i : Int) (t : Nat), reads x i t w → sees x i t X →
    sees x i (t+w.length) Y ∧
    (sync = true → ∀ u, reads x i u w → sees x i u X →
      ∀ j, j < w.length → orCol x i (t+j) = orCol x i (u+j))

theorem splitRead {x i t} {a b : Word} (h : reads x i t (a++b)) :
    reads x i t a ∧ reads x i (t+a.length) b := by
  constructor
  · intro j hj
    rw [h j (by simp;omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]
  · intro j hj
    rw [Nat.add_assoc,h _ (by simp;omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem Pass.join {s X Y Z} {a b : Word} (f : Pass s X Y a) (g : Pass s Y Z b) :
    Pass s X Z (a++b) := by
  intro x i t h ht
  obtain ⟨ha,hb⟩ := splitRead h
  obtain ⟨mid,p⟩ := f x i t ha ht
  obtain ⟨en,q⟩ := g x i _ hb mid
  rw [List.length_append,← Nat.add_assoc]
  refine ⟨en,?_⟩
  intro hs u hu su j hj
  obtain ⟨ua,ub⟩ := splitRead hu
  by_cases e : j<a.length
  · exact p hs u ua su j e
  · have v := q hs _ ub (f x i u ua su).1 (j-a.length) (by omega)
    rwa [Nat.add_assoc,Nat.add_assoc u, Nat.add_sub_of_le (by omega : a.length ≤ j)] at v

def sub (X Y : Nat) := X &&& Y == X
theorem incl {X Y r : Nat} (e : sub X Y = true) (h : X.testBit r = true) : Y.testBit r = true := by
  have a : X &&& Y = X := eq_of_beq e
  have := congrArg (fun z : Nat => z.testBit r) a
  simpa [Nat.testBit_and,h] using this

theorem weaken {x i t X Y} (e : sub X Y = true) (h : sees x i t X) : sees x i t Y := by
  obtain ⟨r,v,a⟩ := h
  exact ⟨r,v,incl e a⟩

def constantBit (X : Nat) : Bool :=
  sub X (bm 0 6) || (X &&& bm 0 6 == 0)

theorem same {X : Nat} (h : constantBit X = true) {x i t u}
    (a : sees x i t X) (b : sees x i u X) : evol x t (i+1) = evol x u (i+1) := by
  obtain ⟨r,e,hr⟩ := a
  obtain ⟨s,f,hs⟩ := b
  have v := e.2 0 (by decide)
  have w := f.2 0 (by decide)
  have rr := e.1
  have ss := f.1
  simp only [Int.natCast_zero,Int.add_zero] at v w
  rcases Bool.or_eq_true_iff.mp h with l|l
  · have ra := incl l hr
    have sa := incl l hs
    simp [testBit_bm,rr,ss,v,w] at ra sa
    exact ra.trans sa.symm
  · have z : X &&& bm 0 6 = 0 := eq_of_beq l
    have ra := congrArg (fun n : Nat => n.testBit r) z
    have sa := congrArg (fun n : Nat => n.testBit s) z
    simp [Nat.testBit_and,testBit_bm,rr,ss,hr,hs,v,w] at ra sa
    exact ra.trans sa.symm

def check (s : Bool) (X Y : Nat) : Word → Bool
  | [] => sub X Y
  | c::w => (!s || c || constantBit X) && check s (fimage 6 c X) Y w

theorem checked {s X Y} {w : Word} (h : check s X Y w = true) : Pass s X Y w := by
  induction w generalizing X with
  | nil =>
    intro x i t _ ht
    exact ⟨weaken h ht, by simp⟩
  | cons c w ih =>
    simp only [check,Bool.and_eq_true] at h
    have step : Pass s X (fimage 6 c X) [c] := by
      intro x i t ht a
      have e : evol x t i = c := by simpa using ht 0 (by simp)
      constructor
      · obtain ⟨r,v,z⟩ := a
        have next := enc_step v
        rw [e] at next
        exact ⟨_, next, fimage_mem v.1 z _⟩
      · intro hs u hu b j hj
        have eu : evol x u i = c := by simpa using hu 0 (by simp)
        have je : j=0 := by simpa using hj
        subst j
        cases c
        · have cc : constantBit X = true := by simpa [hs] using h.1
          simp [orCol,e,eu,same cc a b]
        · simp [orCol,e,eu]
    exact step.join (ih h.2)

end Ruliology.CellularAutomata.Rule30Mixed1011

namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30StripCertificates

def U : Nat := 0xe7c6e5c66684e5c6
def V : Nat := 0x6746654666006546
def D : Nat := 0x6646644666006446
def A : Nat := 0x4444444444004444
def top : Nat := fullSet 6

structure Scheme where
  pre : Word
  loop1 : Word
  mid : Word
  loop2 : Word
  post : Word
  strong : Bool
  bridge : List (Nat × Nat)

def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ copies w n

def expand (b : Scheme) (m n : Nat) : Word :=
  b.pre ++ copies b.loop1 m ++ b.mid ++ copies b.loop2 n ++ b.post

def link (b : Scheme) (k : Nat) (s : Bool) (X Y : Nat) : Bool :=
  let p := b.bridge.getD k (0,0)
  check s X p.1 b.pre && check s p.1 p.1 b.loop1 && check s p.1 p.2 b.mid &&
  check s p.2 p.2 b.loop2 && check s p.2 Y b.post

def valid (b : Scheme) : Bool :=
  link b 0 false top U && link b 1 false U V &&
  link b 2 false V (if b.strong then D else V) &&
  link b 3 false D A && link b 4 true A A && !b.post.isEmpty

theorem copiesPass {s X w} (f : Pass s X X w) (n : Nat) : Pass s X X (copies w n) := by
  induction n with
  | zero => apply checked; simp [copies,check,sub]
  | succ n ih => exact f.join ih

theorem linkPass {b k s X Y} (h : link b k s X Y = true) (m n : Nat) :
    Pass s X Y (expand b m n) := by
  simp only [link,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨p,l⟩,u⟩,r⟩,v⟩ := h
  exact ((((checked p).join (copiesPass (checked l) m)).join (checked u)).join
    (copiesPass (checked r) n)).join (checked v)

structure Contracts (b : Bool) (w : Word) : Prop where
  pos : 0 < w.length
  first : Pass false top U w
  second : Pass false U V w
  third : Pass false V (if b then D else V) w
  fourth : Pass false D A w
  sync : Pass true A A w

theorem valid_contracts (b : Scheme) (h : valid b = true) (m n : Nat) :
    Contracts b.strong (expand b m n) := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,t⟩,z⟩ := h
  refine ⟨?_,linkPass p m n,linkPass q m n,linkPass r m n,linkPass s m n,linkPass t m n⟩
  have pos : 0 < b.post.length := by cases he : b.post <;> simp_all
  simp only [expand,List.length_append];omega

theorem Pass.widen {s X Y Z w} (h : Pass s X Y w) (inc : sub Y Z = true) :
    Pass s X Z w := by
  intro x i t r e
  exact ⟨weaken inc (h x i t r e).1,(h x i t r e).2⟩

theorem Contracts.join {a b u v} (f : Contracts a u) (g : Contracts b v) :
    Contracts (a || b) (u++v) := by
  have fv : Pass false V V u := f.third.widen (by cases a <;> decide)
  refine ⟨by rw [List.length_append];have := f.pos;omega,
    (f.first.join g.second).widen (by decide), f.second.join (g.third.widen (by cases b <;> decide)),
    ?_,?_,f.sync.join g.sync⟩
  · cases a
    · exact fv.join g.third
    · exact (f.third.join g.fourth).widen (by cases b <;> decide)
  · have ga : Pass false A A v := by
      intro x i t r e
      exact ⟨(g.sync x i t r e).1,by simp⟩
    exact f.fourth.join ga
end Ruliology.CellularAutomata.Rule30Mixed1011

namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30Realization Rule30FiniteStrips Rule30FiniteMaskedJen Rule30FastImage

def distance (i lo : Int) := (i-lo).toNat + (lo-i).toNat

/-- Any strong contract forces a discrepancy by absolute time 2T + 11P + |i-lo|. -/
theorem contract_deadline {w : Word} (c : Contracts true w)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hz : ∀ j, j < lo → x j = false)
    (i : Int) (T : Nat) :
    ∃ d, d ≤ T + 11*w.length + distance i lo ∧
      evol x (T+d) i ≠ w.getD (d % w.length) false := by
  apply Classical.byContradiction
  intro no
  let P := w.length
  let L := (lo-i).toNat
  let R := (i-lo).toNat
  let endAt := 2*T+11*P+(R+L)
  have pos : 0<P := c.pos
  have hit (t : Nat) (lo' : T ≤ t) (hi : t ≤ endAt) :
      evol x t i = w.getD ((t-T)%P) false := by
    have h : t-T ≤ T+11*w.length+distance i lo := by
      change t-T ≤ T+11*P+(R+L)
      unfold endAt at hi;omega
    have e : evol x (T+(t-T)) i = w.getD ((t-T)%P) false :=
      Classical.byContradiction fun n => no ⟨t-T,h,n⟩
    rwa [Nat.add_sub_of_le lo'] at e
  let B := fun n => T+n*P
  have succB (n : Nat) : B (n+1) = B n + P := by unfold B;rw [Nat.add_mul];omega
  have start : B 0 = T := by simp [B]
  have read (n : Nat) (hn : B n + P ≤ endAt) : reads x i (B n) w := by
    intro j hj
    change j<P at hj
    rw [hit _ (by unfold B;omega) (by omega)]
    rw [show B n + j - T = j + n * P by unfold B;omega,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  have move {X Y n} {s : Bool} (g : Pass s X Y w)
      (init : sees x i (B n) X) (lim : B (n+1) ≤ endAt) : sees x i (B (n+1)) Y := by
    rw [succB] at lim ⊢
    exact (g x i _ (read n lim) init).1
  have first : sees x i (B 0) top := by
    have h := enc_encRow (x:=x) 6 (B 0) i
    exact ⟨_,h,by rw [top,testBit_fullSet];exact decide_eq_true h.1⟩
  have fourth : sees x i (B 4) A := by
    have a := move c.first first (by unfold B endAt;omega)
    have b := move c.second a (by unfold B endAt;omega)
    have d := move c.third b (by unfold B endAt;omega)
    exact move c.fourth d (by unfold B endAt;omega)
  have stuck (n : Nat) (hn : 4 ≤ n) (lim : B n ≤ endAt) : sees x i (B n) A := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : n=3
      · subst n;exact fourth
      exact move c.sync (ih (by omega) (by rw [succB] at lim;omega)) lim
  let a := T+4*P+L
  let m := T+5*P+R
  apply window_jen_col hlo hz (i:=i) (t₁:=a) (t₂:=a+P) m (by omega)
  · unfold a m L R;omega
  · intro j hj
    rw [hit (a+j) (by unfold a;omega) (by unfold a m endAt at *;omega),
        hit (a+P+j) (by unfold a;omega) (by unfold a m endAt at *;omega),
        show a+P+j-T = a+j-T+P by unfold a;omega, Nat.add_mod_right]
  · intro j hj
    let n := (a+j-T)/P
    let s := (a+j-T)%P
    have ns : 4 ≤ n := (Nat.le_div_iff_mul_le pos).mpr (by unfold a;omega)
    have ls : s<P := Nat.mod_lt _ pos
    have eq : B n + s = a+j := by
      have h := Nat.div_add_mod (a+j-T) P
      rw [Nat.mul_comm] at h
      unfold B n s; unfold a at *;omega
    have eq' : B (n+1) + s = a+P+j := by rw [succB];omega
    have fin : B (n+1) + P ≤ endAt := by unfold a m endAt at *;omega
    have fin' : B n + P ≤ endAt := by rw [succB] at fin;omega
    have same := (c.sync x i _ (read n fin') (stuck n ns (by omega))).2 rfl
      _ (read (n+1) fin) (stuck (n+1) (by omega) (by omega)) s ls
    rwa [eq,eq'] at same

theorem exclude {w : Word} (c : Contracts true w)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hz : ∀ j, j < lo → x j = false)
    (i : Int) : ¬ EventuallyWord x i w := by
  rintro ⟨T,h⟩
  obtain ⟨d,_,ne⟩ := contract_deadline c hlo hz i T
  exact ne (by simpa using h (T+d) (by omega))

end Ruliology.CellularAutomata.Rule30Mixed1011

namespace Ruliology.CellularAutomata.Rule30Mixed1011.RankDeadline
open Rule30Jen Rule30MaskedJen Rule30StripCertificates Rule30FastImage

def flow (k : Nat) (w : Nat → Bool) (S : Nat) : Nat → Nat
  | 0 => S
  | n+1 => fimage k (w n) (flow k w S n)

def oneBit (k : Nat) (b : Bool) : Nat :=
  if b then bm 0 k else fullSet k ^^^ bm 0 k

end Ruliology.CellularAutomata.Rule30Mixed1011.RankDeadline

namespace Ruliology.CellularAutomata.Rule30Mixed1011.EdgeRank
open Rule30Realization Rule30FiniteMaskedJen Rule30FiniteConfigs

/-- Absolute time by which k allowed drops of a natural rank are exhausted. -/
def bound (R p : Nat) : Nat → Nat → Nat
  | 0, a => (2*(a+p)+R)
  | k+1, a => bound R p k ((2*(a+p)+R)-1)

theorem large (R p k a : Nat) : (2*(a+p)+R) ≤ bound R p k a := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [bound]; have := ih ((2*(a+p)+R)-1); omega

/-- A finite window cannot sustain a periodic center if the masked neighbor
also repeats after p ticks whenever a nonincreasing natural rank has not fallen.
Only comparisons at distance p are needed for the output. -/
theorem deadline {p a k R : Nat} {X : Int → Bool} {J lo : Int}
    (hlo : X lo = true) (hz : ∀ j, j < lo → X j = false)
    (hr : R = (J-lo).toNat) (edge : lo ≤ J + (a: Int) + (p:Int)) (hp : 0 < p) (r : Nat → Nat)
    (start : r a ≤ k)
    (down : ∀ x y, a ≤ x → x ≤ y → y < bound R p k a → r y ≤ r x)
    (center : ∀ x, a ≤ x → x+p ≤ bound R p k a → evol X x J = evol X (x+p) J)
    (mask : ∀ x, a ≤ x → x+p < bound R p k a → r x = r (x+p) →
       orCol X J x = orCol X J (x+p)) : False := by
  have descent (x : Nat) (hx : a ≤ x) (hl : (2*(x+p)+R) ≤ bound R p k a) :
      r ((2*(x+p)+R)-1) < r x := by
    apply Classical.byContradiction
    intro hn
    let m := (J - lo + ((x+p:Nat):Int)).toNat
    have ml : m ≤ x+p+R := by unfold m;omega
    apply window_jen_col hlo hz (i:=J) (t₁ := x) (t₂ := x+p) m (by omega) (by unfold m;omega)
    · intro s hs
      rw [show x+p+s = x+s+p by omega]
      exact center _ (by omega) (by omega)
    · intro s hs
      rw [show x+p+s = x+s+p by omega]
      apply mask _ (by omega) (by omega)
      have h1 := down x (x+s) hx (by omega) (by omega)
      have h2 := down (x+s) (x+s+p) (by omega) (by omega) (by omega)
      have h3 := down (x+s+p) ((2*(x+p)+R)-1) (by omega) (by omega) (by omega)
      omega
  clear mask center down
  induction k generalizing a with
  | zero =>
    have := descent a (by omega) (large R p 0 a)
    omega
  | succ k ih =>
    have h := descent a (by omega) (large R p (k+1) a)
    refine ih (a := (2*(a+p)+R)-1) (by omega) ?_ ?_
    · omega
    intro x hx hl
    exact descent x (by omega) hl

end Ruliology.CellularAutomata.Rule30Mixed1011.EdgeRank

namespace Ruliology.CellularAutomata.Rule30Mixed1011.EdgeRank
open Rule30Realization Rule30FiniteMaskedJen Rule30FiniteConfigs
open Rule30FiniteStrips Rule30FastImage
open Rule30StripCertificates (fullSet)
open Rule30Mixed1011.RankDeadline (oneBit flow)
variable (X : Int → Bool) (J : Int)

def row (k t : Nat) := encRow X t J k
theorem row_lt (k t : Nat) : row X J k t < 2^k := (enc_encRow (x:=X) k t J).1
theorem first (k t : Nat) (hk : 0 < k) : (row X J k t).testBit 0 = evol X t (J+1) := by
  simpa [row,hk] using testBit_encRow (x:=X) t J k 0
theorem eq_row {k t r : Nat} (e : Enc X k t J r) : r = row X J k t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < k
  · exact (e.2 i h).trans ((enc_encRow (x:=X) k t J).2 i h).symm
  · have a : r < 2^i := Nat.lt_of_lt_of_le e.1 (Nat.pow_le_pow_right (by decide) (by omega))
    have b : row X J k t < 2^i := Nat.lt_of_lt_of_le (row_lt X J _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow a, Nat.testBit_lt_two_pow b]
theorem trace_mem {k T S : Nat} {w : Nat → Bool} (n : Nat)
    (h : ∀ i, i < n → evol X (T+i) J = w i) (init : S.testBit (row X J k T) = true) :
    (flow k w S n).testBit (row X J k (T+n)) = true := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have e := enc_step (enc_encRow (x:=X) k (T+n) J)
    rw [h n (by omega)] at e
    rw [← Nat.add_assoc, ← eq_row X J e]
    exact fimage_mem (row_lt X J _ _) (ih (fun i hi => h i (by omega))) _

theorem member_full (k t : Nat) : (fullSet k).testBit (row X J k t) = true := by
  rw [testBit_fullSet]; exact decide_eq_true (row_lt X J _ _)

theorem oneBit_iff (k t : Nat) (hk : 0 < k) (b : Bool) :
    (oneBit k b).testBit (row X J k t) = true ↔ evol X t (J+1) = b := by
  cases b <;> simp [oneBit,Nat.testBit_xor,testBit_bm, testBit_fullSet,row_lt,first X J k t hk]

end Ruliology.CellularAutomata.Rule30Mixed1011.EdgeRank
