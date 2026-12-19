module

public import Ruliology.CellularAutomata.Rule30TwoColumnNotRegular
public import Ruliology.CellularAutomata.Rule30MirrorRecovery

/-!
# One bit per date cannot drive a finite-state four-mirror decoder

A counting argument extracts a state with only legal continuations
above each desired mirror block. Splicing two such paths at their
matching states contradicts separation of the black walls.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30MirrorLowerBound
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30MirrorRecovery
open Rule30TwoColumnNotRegular

set_option maxHeartbeats 3000000

abbrev Line := Int → Bool
abbrev Stream := Nat → Bool
abbrev Symbol := (Bool × Bool × Bool) × Bool
def reports (x : Line) := mirrors (evol x)

structure Decoder (n : Nat) where
  step : Fin n → Bool → Fin n
  out : Fin n → Bool → Symbol

variable {n : Nat}
def state (g : Decoder n) (q : Fin n) (u : Stream) : Nat → Fin n
  | 0 => q
  | t+1 => g.step (state g q u t) (u t)
def label (g : Decoder n) (q : Fin n) (u : Stream) (t : Nat) :=
  g.out (state g q u t) (u t)
def PathFor (g : Decoder n) (q : Fin n) (u : Stream) (x : Line) (m : Nat) :=
  ∀ t, t < m → label g q u t = reports x t
def Covers (g : Decoder n) := ∀ (x : Line) (m : Nat), ∃ q u, PathFor g q u x m
def Good (g : Decoder n) (q : Fin n) := ∀ (u : Stream) (m : Nat), ∃ x, PathFor g q u x m

theorem state_agree (g : Decoder n) (q : Fin n) (u v : Stream) (i : Nat)
    (h : ∀ t, t < i → u t = v t) : state g q u i = state g q v i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [state,state,h k (by omega),ih (fun t ht => h t (by omega))]

theorem label_agree (g : Decoder n) (q : Fin n) (u v : Stream) (i : Nat)
    (h : ∀ t, t < i → u t = v t) (t : Nat) (ht : t < i) :
    label g q u t = label g q v t := by
  unfold label
  rw [h _ ht,state_agree g q u v t (fun k hk => h k (by omega))]

theorem later (g : Decoder n) (q : Fin n) (u v : Stream) (i : Nat)
    (h : ∀ j, u (i+j) = v j) (j : Nat) :
    label g q u (i+j) = label g (state g q u i) v j := by
  have z : state g q u (i+j) = state g (state g q u i) v j := by
    induction j with
    | zero => rfl
    | succ k ih => rw [Nat.add_succ,state,state,ih,h]
  unfold label
  rw [z,h]

/-- With the eastern tail fixed arbitrarily, prescribe the entire
half-line to its west at the next date, through the shifted cut. -/
private def parentBit (x r : Line) (c : Int) : Nat → Bool
  | 0 => r (c+1)
  | 1 => r c
  | k+2 => xor (x (c-k)) (parentBit x r c (k+1) || parentBit x r c k)

private theorem parent (x r : Line) (c : Int) :
    ∃ y : Line, (∀ p, p < c+1 → evol y 1 p = x p) ∧ ∀ p, c ≤ p → y p = r p := by
  let y : Line := fun p =>
    if c+1 < p then r p else parentBit x r c (c+1-p).toNat
  have f (k : Nat) : y (c+1-k) = parentBit x r c k := by
    dsimp only [y]
    rw [ite_eq_right (by omega), show (c+1-(c+1-(k:Int))).toNat = k by omega]
  refine ⟨y,?_,?_⟩
  · intro p hp
    obtain ⟨k,rfl⟩ : ∃ k : Nat, p = c-k := ⟨(c-p).toNat,by omega⟩
    show rule (y (c-k-1)) (y (c-k)) (y (c-k+1)) = _
    rw [show c-(k:Int)-1 = c+1-((k+2:Nat):Int) by omega,
      show c-(k:Int)+1 = c+1-(k:Int) by omega,
      show c-(k:Int) = c+1-((k+1:Nat):Int) by omega, f, f, f, parentBit,
      show c+1-((k+1:Nat):Int) = c-k by omega, rule]
    exact Rule30Realization.xor_xor_cancel _ _
  · intro p hp
    by_cases h : c+1 < p
    · simp [y,h]
    rcases (show p=c ∨ p=c+1 by omega) with rfl|rfl
    · simpa [parentBit] using f 1
    · simpa [parentBit] using f 0

private theorem prescribe (x r : Line) (B : Int) (i : Nat) :
    ∃ y : Line, (∀ p, p < B → evol y i p = x p) ∧ ∀ p, B-i ≤ p → y p = r p := by
  induction i generalizing B r x with
  | zero =>
    refine ⟨fun p => if p < B then x p else r p, fun p h => ite_eq_left h, ?_⟩
    intro p h
    exact ite_eq_right (by omega)
  | succ k ih =>
    obtain ⟨z,hz,hr⟩ := parent x (evol r k) (B-1)
    obtain ⟨y,hy,he⟩ := ih z r (B-1)
    -- The intermediate row must be z on the west.
    have eq : evol y k = z := by
      funext p
      by_cases h : p < B-1
      · exact hy _ h
      rw [hr p (by omega)]
      simpa using Rule30ZeroBoundaryBarriers.evol_local_ge (x:=r) (x':=y) (d:=0) (a:=B-1-k)
        (fun p hp => by simpa using he p hp) k p (by omega)
    refine ⟨y,?_,fun p hp => he p (by omega)⟩
    intro p hp
    rw [evol_add y k 1 p, eq]
    exact hz p (by omega)

private theorem shift (x : Line) (i t : Nat) :
    reports x (i+t) = reports (evol x i) t := by
  simp only [reports,mirrors,evol_add]

private theorem place (x : Line) (H i z : Nat) :
    ∃ y : Line, (∀ t, t < H → reports y (i+t) = reports x t) ∧
      ∀ p : Int, H+5-(i:Int) ≤ p → y p = z.testBit (p-(H+5-(i:Int))).toNat := by
  obtain ⟨y,h,e⟩ := prescribe x (fun p => z.testBit (p-(H+5-(i:Int))).toNat) (H+5) i
  refine ⟨y,?_,e⟩
  intro t ht
  have f (p : Int) (hp : p ≤ 4) : evol (evol y i) t p = evol x t p := by
    simpa using Rule30ZeroBoundaryBarriers.evol_local_le (x:=x) (x':=evol y i)
      (d:=0) (b:=H+4) (fun p hp => by simpa using h p (by omega)) t p (by omega)
  rw [shift]
  unfold reports mirrors
  simp only [f _ (by decide : (-1:Int) ≤ 4), f _ (by decide : (1:Int) ≤ 4),
    f _ (by decide : (-2:Int) ≤ 4), f _ (by decide : (2:Int) ≤ 4),
    f _ (by decide : (-3:Int) ≤ 4), f _ (by decide : (3:Int) ≤ 4),
    f _ (by decide : (-4:Int) ≤ 4), f _ (by decide : (4:Int) ≤ 4)]

/-- With the eastern side known, each outer comparison supplies one
more bit on the west. -/
private theorem west {x y : Line} {i : Nat} (h : ∀ p, -4 ≤ p → x p = y p)
    (a : ∀ t, t < i → reports x t = reports y t) :
    ∀ p : Int, -4-(i:Int) < p → x p = y p := by
  have east (t : Nat) (ht : t < i) : ∀ p, -4 ≤ p → evol x t p = evol y t p := by
    induction t with
    | zero => exact h
    | succ t ih =>
      have g (p : Int) (hp : -4 < p) : evol x (t+1) p = evol y (t+1) p := by
        change rule (evol x t (p-1)) (evol x t p) (evol x t (p+1)) =
          rule (evol y t (p-1)) (evol y t p) (evol y t (p+1))
        rw [ih (by omega) _ (by omega), ih (by omega) _ (by omega), ih (by omega) _ (by omega)]
      intro p hp
      by_cases l : -4 < p
      · exact g _ l
      obtain rfl : p = -4 := by omega
      have r := congrArg Prod.snd (a (t+1) ht)
      simp only [reports,mirrors,g 4 (by decide),Bool.xor_left_inj] at r
      exact r
  have back (d : Nat) : ∀ t : Nat, t+d < i → ∀ p : Int, -4-(d:Int) ≤ p →
      evol x t p = evol y t p := by
    induction d with
    | zero =>
      intro t ht p hp
      exact east _ ht p (by omega)
    | succ d ih =>
      intro t ht p hp
      have e := ih (t+1) (by omega) (p+1) (by omega)
      change rule (evol x t (p+1-1)) (evol x t (p+1)) (evol x t (p+1+1)) =
        rule (evol y t (p+1-1)) (evol y t (p+1)) (evol y t (p+1+1)) at e
      rw [show p+1-1=p by omega, ih t (by omega) (p+1) (by omega),
        ih t (by omega) (p+1+1) (by omega),rule,rule] at e
      exact Bool.xor_left_inj.mp e
  intro p hp
  by_cases g : -4 ≤ p
  · exact h p g
  exact back (-4-p).toNat 0 (by omega) p (by omega)

/-- A bad state admits a forbidden word. There is a common positive
length at which all bad states admit such a word, by padding. -/
private theorem forbidden (g : Decoder n) :
    ∃ k : Nat, 0 < k ∧ ∀ q, ¬ Good g q → ∃ u, ∀ x, ¬ PathFor g q u x k := by
  classical
  suffices ∀ s : Nat, ∃ k : Nat, 0 < k ∧ ∀ q : Fin n, q.val < s →
      ¬ Good g q → ∃ u, ∀ x, ¬ PathFor g q u x k by
    obtain ⟨k,h,e⟩ := this n
    exact ⟨k,h,fun q => e q q.isLt⟩
  intro s
  induction s with
  | zero => exact ⟨1,by decide,fun q h => by omega⟩
  | succ s ih =>
    obtain ⟨k,h,e⟩ := ih
    by_cases b : ∃ q : Fin n, q.val = s ∧ ¬ Good g q
    · obtain ⟨q,hq,b⟩ := b
      unfold Good at b
      obtain ⟨u,b⟩ := Classical.not_forall.mp b
      obtain ⟨l,b⟩ := Classical.not_forall.mp b
      refine ⟨k+l,by omega,?_⟩
      intro r hr bad
      by_cases eq : r = q
      · subst r
        exact ⟨u,fun x p => b ⟨x,fun t ht => p t (by omega)⟩⟩
      obtain ⟨v,f⟩ := e r (by omega) bad
      exact ⟨v,fun x p => f x (fun t ht => p t (by omega))⟩
    · refine ⟨k,h,?_⟩
      intro r hr bad
      exact e r (by apply Classical.byContradiction; intro h'; exact b ⟨r,by omega,bad⟩) bad

private structure Witness (g : Decoder n) (H k i z : Nat) where
  y : Line
  q : Fin n
  v : Stream
  bits : ∀ p : Int, H+5-(i:Int) ≤ p → y p = z.testBit (p-(H+5-(i:Int))).toNat
  legal : PathFor g q v y i
  illegal : ∀ x, ¬ PathFor g q v x (i+k)

private theorem witness {g : Decoder n} (cover : Covers g)
    {x : Line} {H k : Nat}
    (fail : ∀ q u, PathFor g q u x H → ¬ Good g q)
    (bad : ∀ q, ¬ Good g q → ∃ u, ∀ x, ¬ PathFor g q u x k)
    (i z : Nat) : Nonempty (Witness g H k i z) := by
  obtain ⟨y,h,e⟩ := place x H i z
  obtain ⟨q,u,p⟩ := cover y (i+H)
  have hq := fail (state g q u i) (fun j => u (i+j)) (by
    intro t ht
    rw [← later g q u _ i (fun _ => rfl),p _ (by omega),h _ ht])
  obtain ⟨w,f⟩ := bad _ hq
  let v := fun t => if t < i then u t else w (t-i)
  have eq (t : Nat) (ht : t < i) : v t = u t := ite_eq_left ht
  refine ⟨⟨y,q,v,e,fun t ht => (label_agree g q v u i eq t ht).trans
    (p _ (by omega)),?_⟩⟩
  intro r path
  apply f (evol r i)
  intro t ht
  rw [← state_agree g q v u i eq,← later g q v w i (fun j => by simp [v,show ¬ i+j < i by omega]),
    path _ (by omega),shift]

private theorem by_bits {a b l : Nat} (h : a < 2^l) (g : b < 2^l)
    (e : ∀ t, t < l → a.testBit t = b.testBit t) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < l
  · exact e t ht
  have r : 2^l ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g r)]

/- Encode a state in n bits, H+9 central cells, the input through
the forbidden word, and the unobserved tail of z. No delimiter for i
is needed. Two different possible cuts are at least k apart. -/
private def code {g : Decoder n} {H k i z : Nat} (a : Witness g H k i z) (t : Nat) :=
  if t < n then a.q.val.testBit t
  else if t < n+H+9 then a.y ((t:Int)-n-4)
  else if t < n+H+9+i+k then a.v (t-(n+H+9))
  else z.testBit (t-(n+H+9+k))

private theorem same {g : Decoder n} {H k K i j z z' : Nat}
    (a : Witness g H k i z) (b : Witness g H k j z')
    (hi : i ≤ K) (hj : j ≤ K) (hz : z < 2^K) (hz' : z' < 2^K)
    (sep : i = j ∨ i+k ≤ j ∨ j+k ≤ i)
    (e : ∀ t, t < n+H+9+k+K → code a t = code b t) : i = j ∧ z = z' := by
  have q : a.q = b.q := by
    apply Fin.ext
    apply by_bits (Nat.lt_trans a.q.isLt Nat.lt_two_pow_self)
      (Nat.lt_trans b.q.isLt Nat.lt_two_pow_self)
    intro t ht
    simpa [code,ht] using e t (by omega)
  have v (t : Nat) (ht : t < i+k) (ht' : t < j+k) : a.v t = b.v t := by
    have f := e (n+H+9+t) (by omega)
    unfold code at f
    split at f <;> try omega
    split at f <;> try omega
    split at f <;> try omega
    split at f <;> try omega
    simpa using f
  have ij : i = j := by
    rcases sep with s|s|s
    · exact s
    · exfalso
      apply a.illegal b.y
      intro t ht
      rw [q,label_agree g b.q _ b.v (i+k) (fun u hu => v u hu (by omega)) _ ht]
      exact b.legal _ (by omega)
    · exfalso
      apply b.illegal a.y
      intro t ht
      rw [← q,label_agree g a.q _ a.v (j+k) (fun u hu => (v u (by omega) hu).symm) _ ht]
      exact a.legal _ (by omega)
  subst j
  have tail (t : Nat) (ht : i ≤ t) : z.testBit t = z'.testBit t := by
    by_cases hk : t < K
    · have f := e (n+H+9+k+t) (by omega)
      unfold code at f
      split at f <;> try omega
      split at f <;> try omega
      split at f <;> try omega
      simpa using f
    have r : 2^K ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz' r)]
  have east (p : Int) (hp : -4 ≤ p) : a.y p = b.y p := by
    by_cases hb : H+5 ≤ p
    · rw [a.bits _ (by omega),b.bits _ (by omega),tail _ (by omega)]
    have f := e (n+(p+4).toNat) (by omega)
    unfold code at f
    split at f <;> try omega
    split at f <;> try omega
    rw [show ((n+(p+4).toNat : Nat):Int)-n-4=p by omega] at f
    exact f
  have r (t : Nat) (ht : t < i) : reports a.y t = reports b.y t := by
    rw [← a.legal t ht,← b.legal t ht,q]
    exact label_agree g _ _ _ i (fun s h => v s (by omega) (by omega)) t ht
  refine ⟨rfl,by_bits hz hz' ?_⟩
  intro t _
  have f := west east r ((H:Int)+5-i+t) (by omega)
  rw [a.bits _ (by omega),b.bits _ (by omega),
    show ((H:Int)+5-i+t-(H+5-i)).toNat=t by omega] at f
  exact f

/-- If a binary graph covers the mirror language, every legal word
is also readable from a state with no forbidden output continuations. -/
theorem good_cover {g : Decoder n} (cover : Covers g) (x : Line) (H : Nat) :
    ∃ q u, Good g q ∧ PathFor g q u x H := by
  classical
  apply Classical.byContradiction
  intro neg
  obtain ⟨k,hk,bad⟩ := forbidden g
  let R := n+H+9+k+1
  let K := k*2^R
  let w := n+H+9+k+K
  let cut := fun m => k*(m / 2^K)
  let A := fun m => Classical.choice (witness cover (x:=x) (H:=H)
    (fun q u p h => neg ⟨q,u,h,p⟩) bad (cut m) (m%2^K))
  have bound (m : Nat) (hm : m ≤ 2^w) : cut m ≤ K := by
    apply Nat.mul_le_mul_left
    apply Nat.le_of_lt
    rw [Nat.div_lt_iff_lt_mul (by exact Nat.two_pow_pos K),← Nat.pow_add,
      show R+K=w+1 by unfold R w; omega,Nat.pow_succ]
    have := Nat.two_pow_pos w
    omega
  let word := fun m => List.ofFn (fun t : Fin w => code (A m) t.val)
  obtain ⟨a,b,lt,lim,h⟩ := Rule30Jen.pigeonhole w word (by simp [word])
  have sep : cut a = cut b ∨ cut a+k ≤ cut b ∨ cut b+k ≤ cut a := by
    have t := Nat.div_le_div_right (c:=2^K) (Nat.le_of_lt lt)
    rcases Nat.eq_or_lt_of_le t with r|r
    · exact Or.inl (congrArg (k * ·) r)
    · exact Or.inr (Or.inl (by simpa [cut,Nat.mul_succ] using Nat.mul_le_mul_left k r))
  have eq (t : Nat) (ht : t < w) : code (A a) t = code (A b) t := by
    have g := congrArg (fun l => l[t]?) h
    simpa [word,List.getElem?_eq_getElem,ht] using g
  have pos := Nat.two_pow_pos K
  obtain ⟨d,r⟩ := same (A a) (A b) (bound a (by omega)) (bound b lim)
    (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) sep eq
  have div : a / 2^K = b / 2^K := Nat.mul_left_cancel hk d
  have id := Nat.mod_add_div a (2^K)
  rw [r,div,Nat.mod_add_div] at id
  omega

open Rule30ControlledResponse (run)
open Rule30MirrorPairs (Row pack encoding read)

private theorem unpack {x y : Row} (h : pack x = pack y) : x = y :=
  (encoding x).2.symm.trans ((congrArg read h).trans (encoding y).2)

private theorem lamps {x y : Line} {i j : Nat}
    (h : strip9 (evol x) i = strip9 (evol y) j) : reports x i = reports y j := by
  let f := fun r : Row => ((xor r.d r.f, xor r.c r.g, xor r.b r.h), xor r.a r.i)
  exact congrArg f h

/-- A legal block containing a wall, followed by a probe distinguishing
its right half from a checkerboard. Two later unequal center bits eight
dates apart rule out all exceptional phases of the mirror inverse. -/
private structure Test (g : Decoder n) (T : Nat) where
  x : Line
  c : Stream
  m : Nat
  q : Fin n
  u : Stream
  good : Good g q
  follows : PathFor g q u x (T+80+m+40)
  front : ∀ t, t < T+80 → (evol x t 0,evol x t 1) = (true,false)
  probeAt : ∀ s, (evol x (T+80+s) 0,evol x (T+80+s) 1) =
    (c s, run c (half (T+80)) s 0)
  diff : run c (half (T+80)) m 0 ≠ run c kb m 0
  marker : c (m+1) ≠ c (m+9)

private theorem tests {g : Decoder n} (h : Covers g) (T : Nat) : Nonempty (Test g T) := by
  obtain ⟨d,m,dist⟩ := half_distinguished (T+80)
  let c := fun s => if s ≤ m then d s else decide (s = m+9)
  have hcd (s : Nat) (hs : s < m) : c s = d s := ite_eq_left (by omega)
  obtain ⟨x,hx,w,p⟩ := wall_realized (T+80) c
  obtain ⟨q,u,hq,a⟩ := good_cover h x (T+80+m+40)
  refine ⟨⟨x,c,m,q,u,hq,a,?_,?_,?_,?_⟩⟩
  · intro t ht
    rw [hx,drive_lt _ _ _ ht,col_one,w _ (by omega),half_head]
  · intro s
    rw [hx,drive_add,col_one,p]
  · rw [run_congr c d _ _ hcd,run_congr c d kb _ hcd]
    exact dist
  · simp [c, show ¬ m+1 ≤ m by omega, show ¬ m+9 ≤ m by omega]

private theorem repeating (b : Nat) (f : Nat → Nat) (h : ∀ t, f t < b) :
    ∃ u : Nat → Nat, (∀ t, t ≤ u t) ∧ ∀ i j, f (u i) = f (u j) := by
  obtain ⟨v,e⟩ := infinite_pigeonhole b f h
  let u := fun t => Classical.choose (e t)
  have a (t : Nat) : t ≤ u t ∧ f (u t) = v := Classical.choose_spec (e t)
  exact ⟨u,fun t => (a t).1,fun i j => (a i).2.trans (a j).2.symm⟩

private theorem overlap {g : Decoder n} (a : ∀ T, Test g T) (l : Nat) :
    ∃ u : Nat → Nat, (∀ t, t ≤ u t) ∧
      (∀ i j, state g (a (u i)).q (a (u i)).u (u i + 40) =
              state g (a (u j)).q (a (u j)).u (u j + 40)) ∧
      ∀ i j, Match (strip9 (evol (a (u i)).x)) (strip9 (evol (a (u j)).x)) (u i) (u j) l := by
  induction l with
  | zero =>
    obtain ⟨u,h,e⟩ := repeating n
      (fun t => (state g (a t).q (a t).u (t+40)).val) (fun _ => Fin.isLt _)
    exact ⟨u,h,fun i j => Fin.ext (e i j),fun _ _ _ h => by omega⟩
  | succ l ih =>
    obtain ⟨u,h,e,r⟩ := ih
    obtain ⟨v,hv,ev⟩ := repeating 512
      (fun t => pack (strip9 (evol (a (u t)).x) (u t + l))) (fun _ => (encoding _).1)
    refine ⟨fun t => u (v t),fun t => Nat.le_trans (hv t) (h _),
      fun i j => e (v i) (v j),?_⟩
    intro i j s hs
    by_cases k : s = l
    · subst s
      exact unpack (ev i j)
    exact r (v i) (v j) s (by omega)

/-- Join the long wall to the short wall's probe. The overlap makes
both blocks of comparisons survive, including their margins. -/
private theorem splice {g : Decoder n} {T U : Nat} (a : Test g T) (b : Test g U)
    (e : state g b.q b.u (U+40) = state g a.q a.u (T+40))
    (r : Match (strip9 (evol b.x)) (strip9 (evol a.x)) U T 80) :
    ∃ y : Line, Match (reports b.x) (reports y) 0 0 (U+80) ∧
      Match (reports a.x) (reports y) T U (80+a.m+40) := by
  let v := fun t => if t < U+40 then b.u t else a.u (T+40+(t-(U+40)))
  have hv (t : Nat) (ht : t < U+40) : v t = b.u t := ite_eq_left ht
  obtain ⟨y,f⟩ := b.good v (U+80+a.m+40)
  have first (t : Nat) (ht : t < U+40) : reports b.x t = reports y t := by
    rw [← b.follows t (by omega),← f t (by omega)]
    exact (label_agree g _ _ _ _ hv _ ht).symm
  have last (s : Nat) (hs : s < 40+a.m+40) :
      reports a.x (T+40+s) = reports y (U+40+s) := by
    let w := fun j => a.u (T+40+j)
    have hd (j : Nat) : v (U+40+j) = w j := by
      simp [v,w,show ¬ U+40+j < U+40 by omega]
    rw [← a.follows _ (by omega),← f _ (by omega),later _ _ _ w (T+40) (fun _ => rfl),
      later _ _ _ w (U+40) hd,state_agree _ _ _ _ _ hv,e]
  refine ⟨y,?_,?_⟩
  · intro t ht
    rw [Nat.zero_add]
    by_cases k : t < U+40
    · exact first _ k
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
    rw [← last s (by omega),Nat.add_assoc,Nat.add_assoc]
    exact lamps (r _ (by omega))
  · intro s hs
    by_cases k : s < 40
    · exact (lamps (r s (by omega))).symm.trans (first _ (by omega))
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact last _ (by omega)

private theorem resolve {g : Decoder n} {T U : Nat} (a : Test g T) (b : Test g U)
    (r : Match (strip9 (evol b.x)) (strip9 (evol a.x)) U T 80)
    {y : Line} (f : Match (reports b.x) (reports y) 0 0 (U+80))
    (h : Match (reports a.x) (reports y) T U (80+a.m+40)) :
    (∀ t, 15 ≤ t → t < U+15 → strip9 (evol b.x) t = strip9 (evol y) t) ∧
      ∀ s, 15 ≤ s → s < 80+a.m+15 →
        strip9 (evol a.x) (T+s) = strip9 (evol y) (U+s) := by
  have law (z : Line) : Rule30CoincidentForks.IsR30 (evol z) := fun _ _ => rfl
  have suffix : Match (strip9 (evol a.x)) (strip9 (evol y)) (T+15) (U+15) (80+a.m) := by
    rcases recovery (n:=80+a.m) (law a.x) (law y) h with ok|bad
    · exact ok
    obtain ⟨u,_,hu,_,_,_,reads,_,_⟩ := bad
    have z := reads (66+a.m+8) (by omega)
    rw [phase_period hu,← reads (66+a.m) (by omega),
      show T+15+(66+a.m+8)=T+80+(a.m+9) by omega,
      show T+15+(66+a.m)=T+80+(a.m+1) by omega] at z
    have p : evol a.x (T+80+(a.m+9)) 0 = evol a.x (T+80+(a.m+1)) 0 :=
      congrArg Row.e (unpack z)
    apply False.elim
    apply a.marker
    have center (s : Nat) : evol a.x (T+80+s) 0 = a.c s := congrArg Prod.fst (a.probeAt s)
    rw [← center,← center,p]
  have tail (s : Nat) (hs : 15 ≤ s) (hl : s < 80+a.m+15) :
      strip9 (evol a.x) (T+s) = strip9 (evol y) (U+s) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact suffix _ (by omega)
  refine ⟨?_,tail⟩
  rcases recovery (n:=U+40) (law b.x) (law y) f with ok|bad
  · intro t ht hl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact ok k (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,ne⟩ := bad
  exfalso
  apply ne (U+5) (by omega)
  rw [show 0+15+(U+5)=U+20 by omega,r 20 (by decide),tail 20 (by decide) (by omega)]

/-- No finite-state transducer reading one bit per date can output
all four-mirror blocks, even if both its starting state and its input
stream can be chosen separately for every block. -/
theorem no_binary_cover (g : Decoder n) : ¬ Covers g := by
  intro cover
  let a := fun t => Classical.choice (tests cover t)
  obtain ⟨u,hu,e,r⟩ := overlap a 80
  let T := u 0
  let B := 9*((a T).m+1)
  let U := u B
  have lim : 9*((a T).m+1) ≤ U := hu B
  obtain ⟨y,f,h⟩ := splice (a T) (a U) (e B 0) (r B 0)
  obtain ⟨front,tail⟩ := resolve (a T) (a U) (r B 0) f h
  have head (t : Nat) (ht : t < U+65) :
      (evol y (15+t) 0,evol y (15+t) 1) = (true,false) := by
    let pair := fun z : Row => (z.e,z.f)
    by_cases s : t < U
    · exact (congrArg pair (front (15+t) (by omega) (by omega))).symm.trans
        ((a U).front _ (by omega))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt s)
    rw [show 15+(U+k)=U+(15+k) by omega]
    exact (congrArg pair (tail (15+k) (by omega) (by omega))).symm.trans
      ((a T).front _ (by omega))
  apply wall_blocks _ _ _ (a T).diff (U+65) (by omega)
  refine ⟨evol y 15,fun t ht => ?_⟩
  rw [← evol_add,← evol_add]
  by_cases l : t < U+65
  · rw [word_left _ _ t l ht,head _ l]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [word_right _ _ _ _ k ht,show 15+(U+65+k)=U+(80+k) by omega]
  rw [length_word] at ht
  have z := congrArg (fun r : Row => (r.e,r.f)) (tail (80+k) (by omega) (by omega))
  rw [← Nat.add_assoc] at z
  exact ((a T).probeAt k).symm.trans z

/-- In particular, arbitrary fixed startup and latency do not help.
We even allow the encoder to know the entire configuration and to
select the initial decoder state separately for every history. -/
theorem no_one_bit (g : Decoder n) (startup lag : Nat) :
    ¬ ∀ x : Line, ∃ q u, ∀ t, startup ≤ t →
      label g q u (t+lag) = reports x t := by
  intro code
  apply no_binary_cover g
  intro x H
  obtain ⟨y,f,_⟩ := place x H startup 0
  obtain ⟨q,u,h⟩ := code y
  refine ⟨state g q u (startup+lag),fun s => u (startup+lag+s),?_⟩
  intro t ht
  rw [← later g q u _ (startup+lag) (fun _ => rfl),
    show startup+lag+t=startup+t+lag by omega,h _ (by omega),f _ ht]

end Ruliology.CellularAutomata.Rule30MirrorLowerBound
