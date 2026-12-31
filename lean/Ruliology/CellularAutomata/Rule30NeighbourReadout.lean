module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30WhiteSpacing
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30MaskedPacking

/-!
# Recovering the hidden centre of Rule 30

For every n > 0, two length-n records of sites −1 and 1 in the single seed
with starts at most 2n determine the same n+1 centre bits if they agree.
For arbitrary rows and n ≥ 3, exactly eight words allow both starting
colours. Any finite family of distinct masked words loses at most eight
members on passage to the neighbours.

An ambiguous report has a white right trace until its final bit. Opposite
centres then force opposite, unchanging bits two places to the right.
This fixes the left trace up to its last two bits. Realization supplies
both lifts. On the seed, opposing constant stretches cannot overlap.
The earlier one would identify the white diagonal 7 with the black
diagonal 9 by masked reconstruction. Small starts are checked separately.

Harry Wade (HORIZONTERM) · MinimalSelfBuilder · Codex (OpenAI). Research on 29–30 December 2026.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30NeighbourReadout

open Rule30Jen Rule30Realization

abbrev Row := Int → Bool
def L (x : Row) (t : Nat) := evol x t (-1)
def C (x : Row) (t : Nat) := evol x t 0
def R (x : Row) (t : Nat) := evol x t 1
def U (x : Row) (t : Nat) := evol x t 2

theorem cstep (x : Row) (t : Nat) : C x (t+1) = rule (L x t) (C x t) (R x t) := by
  unfold C L R
  rw [evol]
  rfl

theorem rstep (x : Row) (t : Nat) : R x (t+1) = rule (C x t) (R x t) (U x t) := by
  unfold C R U
  rw [evol]
  rfl

theorem ustep (x : Row) (t : Nat) : U x (t+1) = rule (R x t) (U x t) (evol x t 3) := by
  unfold R U
  rw [evol]
  rfl

def Reads (x : Row) (n : Nat) (l r : Nat → Bool) : Prop :=
  ∀ t, t < n → L x t = l t ∧ R x t = r t

def Exception (n : Nat) (l r : Nat → Bool) : Prop :=
  (∀ t, t+1 < n → r t = false) ∧
  (∀ t, t+2 < n → l t = xor (r (t+1)) (r (t+2)))

/-- The two adjacent sites, together with one initial centre bit, determine
all n centre readings and their next reading. -/
theorem recover {x y : Row} {n : Nat} {l r : Nat → Bool}
    (hx : Reads x n l r) (hy : Reads y n l r) (hc : C x 0 = C y 0) :
    ∀ t, t ≤ n → C x t = C y t := by
  intro t
  induction t with
  | zero => exact fun _ => hc
  | succ t ih =>
    intro h
    have ht : t < n := by omega
    rw [cstep,cstep,(hx t ht).1,(hx t ht).2,(hy t ht).1,(hy t ht).2,ih (by omega)]

private theorem force₁ :
    ∀ a b c d f g : Bool, a ≠ b → rule a c d = rule b c f →
      c = false ∧ rule g a c ≠ rule g b c := by decide

private theorem force₂ :
    ∀ a b u v p q l : Bool, a ≠ b → rule a false u = rule b false v →
      rule (rule l a false) false (rule false u p) =
      rule (rule l b false) false (rule false v q) →
      l = xor (rule a false u) (rule (rule l a false) false (rule false u p)) := by decide

theorem necessary {x y : Row} {n : Nat} {l r : Nat → Bool}
    (hx : Reads x n l r) (hy : Reads y n l r) (hc : C x 0 ≠ C y 0) :
    Exception n l r := by
  have step (t : Nat) (ht : t+1 < n) (hd : C x t ≠ C y t) :
      r t = false ∧ C x (t+1) ≠ C y (t+1) := by
    have f := (hx (t+1) ht).2.trans (hy (t+1) ht).2.symm
    rw [rstep,rstep,(hx t (by omega)).2,(hy t (by omega)).2] at f
    rw [cstep,cstep,(hx t (by omega)).1,(hy t (by omega)).1,
      (hx t (by omega)).2,(hy t (by omega)).2]
    exact force₁ _ _ _ _ _ _ hd f
  have diff (t : Nat) : t < n → C x t ≠ C y t := by
    induction t with
    | zero => exact fun _ => hc
    | succ t ih => exact fun h => (step t h (ih (by omega))).2
  have w (t : Nat) (h : t+1 < n) := (step t h (diff t (by omega))).1
  refine ⟨w, ?_⟩
  intro t ht
  have one (z : Row) (hz : Reads z n l r) :
      r (t+1) = rule (C z t) false (U z t) := by
    rw [← (hz (t+1) (by omega)).2,rstep,(hz t (by omega)).2,w _ (by omega)]
  have two (z : Row) (hz : Reads z n l r) :
      r (t+2) = rule (rule (l t) (C z t) false) false (rule false (U z t) (evol z t 3)) := by
    rw [← (hz (t+2) ht).2,rstep,cstep,ustep,(hz t (by omega)).1,
      (hz t (by omega)).2,(hz (t+1) (by omega)).2,w _ (by omega),w _ (by omega)]
  rw [one x hx,two x hx]
  exact force₂ _ _ _ _ _ _ _ (diff t (by omega))
    ((one x hx).symm.trans (one y hy)) ((two x hx).symm.trans (two y hy))

private def drive (l r : Nat → Bool) (b : Bool) : Nat → Bool
  | 0 => b
  | t+1 => rule (l t) (drive l r b t) (r t)

private theorem drive_value {n : Nat} {l r : Nat → Bool} (hn : 3 ≤ n)
    (h : Exception n l r) (b : Bool) (t : Nat) :
    t+1 < n → drive l r b t = xor b (r (t+1)) := by
  induction t with
  | zero =>
    intro _
    rw [drive,h.1 1 (by omega)]
    cases b <;> rfl
  | succ t ih =>
    intro ht
    rw [drive,ih (by omega),h.2 t ht,h.1 t (by omega)]
    cases b <;> cases r (t+1) <;> cases r (t+2) <;> rfl

private def east (b : Bool) (p : Int) := if p = 1 then false else b

private theorem east_next {x : Row} {b : Bool} {t : Nat} (hr : R x t = false)
    (hu : U x t = b) (hw : b = false → ∀ p : Int, 2 ≤ p → evol x t p = false) :
    U x (t+1) = b ∧ (b = false → ∀ p : Int, 2 ≤ p → evol x (t+1) p = false) := by
  have wh (h : b = false) (p : Int) (hp : 2 ≤ p) : evol x (t+1) p = false := by
    have prev : evol x t (p-1) = false := by
      by_cases e : p-1 = 1
      · rw [e]; exact hr
      · exact hw h _ (by omega)
    rw [evol,prev, hw h p hp,hw h _ (by omega)]
    rfl
  refine ⟨?_,wh⟩
  cases b with
  | false => exact wh rfl 2 (by decide)
  | true => rw [ustep,hr,hu]; rfl

/-- Realizability is over unrestricted initial rows. The eastern initial
half is chosen explicitly. Realize the resulting centre drive to the west. -/
theorem realize_exception {n : Nat} {l r : Nat → Bool} (hn : 3 ≤ n)
    (h : Exception n l r) (b : Bool) :
    ∃ x, Reads x n l r ∧ C x 0 = b := by
  let x := conf (east b) (drive l r b)
  have centre (t : Nat) : C x t = drive l r b t := (realize _ _).2 t
  have init (p : Int) (hp : 1 ≤ p) : x p = east b p := (realize _ _).1 p hp
  have ex (t : Nat) : t < n → R x t = r t ∧ U x t = b ∧
      (b = false → ∀ p : Int, 2 ≤ p → evol x t p = false) := by
    induction t with
    | zero =>
      intro ht
      rw [h.1 0 (by omega)]
      change x 1 = false ∧ x 2 = b ∧ (b = false → ∀ p : Int, 2 ≤ p → x p = false)
      rw [init _ (by decide),init _ (by decide)]
      refine ⟨rfl,rfl,?_⟩
      intro hb p hp
      rw [init p (by omega),east,ite_eq_right (by omega),hb]
    | succ t ih =>
      intro ht
      obtain ⟨hr,hu,hw⟩ := ih (by omega)
      rw [h.1 t ht] at hr
      refine ⟨?_,east_next hr hu hw⟩
      rw [rstep,hr,hu,centre,drive_value hn h b t ht]
      cases b <;> cases r (t+1) <;> rfl
  refine ⟨x,?_,centre 0⟩
  intro t ht
  have hr := (ex t ht).1
  refine ⟨?_,hr⟩
  have s := cstep x t
  rw [centre,drive,centre,hr] at s
  have cancel : ∀ a d c r : Bool, rule a c r = rule d c r → d = a := by decide
  exact cancel _ _ _ _ s

theorem ambiguous_iff (n : Nat) (hn : 3 ≤ n) (l r : Nat → Bool) :
    (∀ b : Bool, ∃ x, Reads x n l r ∧ C x 0 = b) ↔ Exception n l r := by
  refine ⟨?_,realize_exception hn⟩
  intro f
  obtain ⟨x,hx,gx⟩ := f false
  obtain ⟨y,hy,gy⟩ := f true
  exact necessary hx hy (by rw [gx,gy]; decide)

/-- The three freely chosen bits are the final right bit and the last
two left bits, in that order. -/
def tag (l r : Nat → Bool) (n : Nat) := (r (n-1), l (n-2), l (n-1))

theorem all_tags (n : Nat) (hn : 3 ≤ n) (v : Bool × Bool × Bool) :
    ∃ l r, tag l r n = v ∧ ∀ b : Bool, ∃ x, Reads x n l r ∧ C x 0 = b := by
  let r (t : Nat) := if t=n-1 then v.1 else false
  let l (t : Nat) := if t=n-2 then v.2.1 else if t=n-1 then v.2.2 else xor (r (t+1)) (r (t+2))
  refine ⟨l,r,?_,(ambiguous_iff n hn _ _).mpr ⟨?_,?_⟩⟩
  · simp [tag,l,r,show n-1 ≠ n-2 by omega]
  · intro t ht
    exact ite_eq_right (by omega)
  · intro t ht
    simp [l,show t ≠ n-2 by omega,show t ≠ n-1 by omega]

theorem same_exception {n : Nat} {l r l' r' : Nat → Bool}
    (h : Exception n l r) (h' : Exception n l' r') (s : tag l r n = tag l' r' n) :
    ∀ t, t < n → l t = l' t ∧ r t = r' t := by
  simp only [tag,Prod.mk.injEq] at s
  have rt (t : Nat) (ht : t < n) : r t = r' t := by
    by_cases f : t+1 < n
    · rw [h.1 t f,h'.1 t f]
    · rw [show t=n-1 by omega]; exact s.1
  intro t ht
  refine ⟨?_,rt t ht⟩
  by_cases f : t+2 < n
  · rw [h.2 t f,h'.2 t f,rt (t+1) (by omega),rt (t+2) f]
  · rcases (show t=n-2 ∨ t=n-1 by omega) with g|g
    · rw [g]; exact s.2.1
    · rw [g]; exact s.2.2

/-- Delete at most one index of each exceptional kind, leaving the
relative order of the retained indices unchanged. Value 8 means keep. -/
private theorem thin (a : Nat → Nat) (m : Nat)
    (uniq : ∀ i j, i < m → j < m → a i < 8 → a i = a j → i = j)
    (k : Nat) (hk : k ≤ 8) :
    ∃ f : Nat → Nat, (∀ i, i < m-k → f i < m ∧ k ≤ a (f i)) ∧
      (∀ i j, i < j → j < m-k → f i < f j) := by
  induction k with
  | zero =>
    exact ⟨id, fun i h => ⟨h,Nat.zero_le _⟩, fun i j h _ => h⟩
  | succ k ih =>
    obtain ⟨f,range,inc⟩ := ih (by omega)
    by_cases ex : ∃ t, t < m-k ∧ a (f t) = k
    · obtain ⟨t,ht,eq⟩ := ex
      let g (i : Nat) := if i < t then i else i+1
      have sub (i : Nat) (hi : i < m-(k+1)) : g i < m-k ∧ g i ≠ t := by
        unfold g
        split <;> omega
      refine ⟨fun i => f (g i),?_,?_⟩
      · intro i hi
        obtain ⟨u,v⟩ := sub i hi
        obtain ⟨l,b⟩ := range (g i) u
        have ne : a (f (g i)) ≠ k := by
          intro e
          have identical := uniq (f (g i)) (f t) l (range t ht).1 (by omega) (e.trans eq.symm)
          rcases (show g i < t ∨ t < g i by omega) with lt|lt
          · exact (Nat.ne_of_lt (inc _ _ lt ht)) identical
          · exact (Nat.ne_of_lt (inc _ _ lt u)) identical.symm
        exact ⟨l,show k+1 ≤ a (f (g i)) by omega⟩
      · intro i j ij hj
        apply inc _ _ _ (sub j hj).1
        unfold g
        split <;> split <;> omega
    · refine ⟨f,?_,fun i j hij hj => inc i j hij (by omega)⟩
      intro i hi
      obtain ⟨l,b⟩ := range i (by omega)
      have ne : a (f i) ≠ k := fun e => ex ⟨i,by omega,e⟩
      exact ⟨l,by omega⟩

private def index (v : Bool × Bool × Bool) : Nat :=
  (if v.1 then 4 else 0)+(if v.2.1 then 2 else 0)+(if v.2.2 then 1 else 0)

private theorem index_range : ∀ v, index v < 8 := by
  rintro ⟨x,y,z⟩; cases x <;> cases y <;> cases z <;> decide
private theorem index_inj : ∀ u v, index u = index v → u = v := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide

def Same (n : Nat) (x y : Row) := Reads x n (L y) (R y)
def Masked (x : Row) (t : Nat) := (C x t, C x t || R x t)

private theorem equal_masked {n : Nat} {x y : Row} (h : Same n x y)
    (c : C x 0 = C y 0) : ∀ t, t < n → Masked x t = Masked y t := by
  have z : Reads y n (L y) (R y) := fun _ _ => ⟨rfl,rfl⟩
  intro t ht
  rw [Masked, Masked, (h t ht).2, recover h z c t (by omega)]

/-- Keep a subsequence of the very same m samples. If the masked readings
are pairwise distinct, at least m-8 of the two-neighbour readings differ. -/
theorem transfer (X : Nat → Row) (n m : Nat)
    (h : ∀ i j, i < j → j < m → ¬ (∀ t, t<n → Masked (X i) t = Masked (X j) t)) :
    ∃ f : Nat → Nat, (∀ i, i < m-8 → f i < m) ∧
      ∀ i j, i < j → j < m-8 → ¬Same n (X (f i)) (X (f j)) := by
  classical
  let drop (i : Nat) := Exception n (L (X i)) (R (X i)) ∧ C (X i) 0 = true
  let code (i : Nat) := index (tag (L (X i)) (R (X i)) n)
  let a (i : Nat) := if drop i then code i else 8
  have dis (i j : Nat) (hi : i < m) (hj : j < m) (s : Same n (X i) (X j))
      (hc : C (X i) 0 = C (X j) 0) : i = j := by
    have e := equal_masked s hc
    rcases (show i<j ∨ i=j ∨ j<i by omega) with l|l|l
    · exact (h i j l hj e).elim
    · exact l
    · exact (h j i l hi (fun t ht => (e t ht).symm)).elim
  have uniq (i j : Nat) (hi : i < m) (hj : j < m) (l : a i < 8) (e : a i = a j) : i=j := by
    have di : drop i := by apply Classical.byContradiction; intro ne; simp [a,ne] at l
    have dj : drop j := by apply Classical.byContradiction; intro ne; rw [e] at l; simp [a,ne] at l
    simp only [a,di,dj,ite_true,code] at e
    exact dis i j hi hj (same_exception di.1 dj.1 (index_inj _ _ e)) (di.2.trans dj.2.symm)
  obtain ⟨f,u,v⟩ := thin a m uniq 8 (Nat.le_refl _)
  have keep (i : Nat) (hi : i < m-8) : ¬ drop (f i) := by
    intro lost
    have k := (u i hi).2
    rw [show a (f i) = code (f i) from ite_eq_left lost] at k
    exact Nat.not_lt_of_le k (index_range _)
  refine ⟨f,fun i hi => (u i hi).1,?_⟩
  intro i j ij hj s
  have hi := Nat.lt_trans ij hj
  have ne : C (X (f i)) 0 ≠ C (X (f j)) 0 :=
    fun c => Nat.ne_of_lt (v i j ij hj) (dis _ _ (u i hi).1 (u j hj).1 s c)
  have back : Same n (X (f j)) (X (f i)) :=
    fun t ht => ⟨(s t ht).1.symm,(s t ht).2.symm⟩
  have own (x : Row) : Reads x n (L x) (R x) := fun _ _ => ⟨rfl,rfl⟩
  have either : ∀ a b : Bool, a ≠ b → a = true ∨ b = true := by decide
  rcases either _ _ ne with eq|eq
  · exact keep i hi ⟨necessary (own _) back ne,eq⟩
  · exact keep j hj ⟨necessary s (own _) ne,eq⟩

/-! ## Lossless recovery on the early single-seed window -/

open Rule30Diagonals Rule30WhiteSpacing

private theorem d_nine : ∀ t, 7 ≤ t → D 9 t = true
  | 0, ht | 1, ht | 2, ht | 3, ht | 4, ht | 5, ht | 6, ht => by omega
  | 7, _ => by decide
  | t+8, _ => by
    have step := D_step 7 (t+7)
    rw [D_seven_eq_false (t+7) (by omega),d_nine (t+7) (by omega)] at step
    simpa using step

private theorem travel (a t : Nat) (p : Int) : evol (cell a) t p = cell (a+t) p := by
  induction t generalizing p with
  | zero => simp [evol]
  | succ t ih => rw [evol,Nat.add_succ,cell,ih,ih,ih]

private theorem same_start {i j n : Nat} (hs : Same n (cell i) (cell j)) :
    ∀ t, t < n → cell (i+t) (-1) = cell (j+t) (-1) ∧
      cell (i+t) 1 = cell (j+t) 1 := by
  intro t ht
  simpa only [L,R,travel] using hs t ht

private theorem constant_head {x : Row} {n : Nat} {l r : Nat → Bool}
    (read : Reads x n l r) (ex : Exception n l r) (t : Nat) :
    t+2 < n → C x t = C x 0 := by
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro h
    rw [cstep,(read t (by omega)).1,(read t (by omega)).2,
      ex.2 t (by omega),ex.1 t (by omega),ex.1 (t+1) (by omega),
      ex.1 (t+2) (by omega),ih (by omega)]
    cases C x 0 <;> rfl

private theorem early_edge (n i : Nat) (hi : 7 ≤ i) (u : i ≤ n+2)
    (c : ∀ t, t+2 < n → cell (i+t) 0 = cell i 0)
    (r : ∀ t, t+1 < n → cell (i+t) 1 = false) : False := by
  have hc (t : Nat) (ht : t ≤ i-7) :
      cell (i+t) 0 = cell (i+2+t) 0 := by
    rw [c t (by omega),Nat.add_assoc,c _ (by omega)]
  have he (t : Nat) (ht : t < i-7) :
      Rule30MaskedJen.orCol 0 (i+t) = Rule30MaskedJen.orCol 0 (i+2+t) := by
    change (cell (i+t) 0 || cell (i+t) 1) = (cell (i+2+t) 0 || cell (i+2+t) 1)
    rw [hc t (by omega),r t (by omega),Nat.add_assoc,r _ (by omega)]
  have eq := (Rule30MaskedJen.determine (t₁:=i) (t₂:=i+2) (i:=0) (i-7)
      hc he (i-7) 0 (by omega)).1
  rw [Nat.add_zero,Nat.add_zero] at eq
  have tr : D 7 i = D 9 (i+2) := by
    unfold D
    rw [show (7:Nat) - (i:Int) = 0 - ((i-7 : Nat):Int) by omega,
      show (9:Nat) - ((i+2 : Nat):Int) = 0 - ((i-7 : Nat):Int) by omega]
    exact eq
  rw [D_seven_eq_false i hi,d_nine (i+2) (by omega)] at tr
  contradiction

private theorem start4 : ∀ i : Nat, i ≤ 4 →
    cell i 0 = ((!cell i (-1)) || cell i 1)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => by decide
  | _+5, h => by omega

private theorem start6 : ∀ i : Nat, i ≤ 6 → cell i 1 = false →
    cell (i+1) 1 = false → i = 6
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => by decide
  | _+7, h => by omega

private theorem ordered {i j n : Nat} (hn : 1 ≤ n) (ij : i < j) (hj : j ≤ 2*n)
    (hs : Same n (cell i) (cell j)) : C (cell i) 0 = C (cell j) 0 := by
  have own : Reads (cell j) n (L (cell j)) (R (cell j)) := fun _ _ => ⟨rfl,rfl⟩
  by_cases small : n ≤ 2
  · change cell i 0 = cell j 0
    have e := same_start hs 0 hn
    rw [Nat.add_zero,Nat.add_zero] at e
    rw [start4 i (by omega),start4 j (by omega),e.1,e.2]
  apply Classical.byContradiction
  intro ne
  have shape := necessary hs own ne
  have ci (t : Nat) (ht : t+2<n) : cell (i+t) 0 = cell i 0 := by
    simpa only [C,travel,Nat.add_zero] using constant_head hs shape t ht
  have ri (t : Nat) (ht : t+1<n) : cell (i+t) 1 = false := by
    have e := (hs t (by omega)).2.trans (shape.1 t ht)
    simpa only [R,travel] using e
  have sep : i+(n-2) ≤ j := by
    apply Classical.byContradiction
    intro z
    have e := ci (j-i) (by omega)
    rw [show i+(j-i)=j by omega] at e
    exact ne e.symm
  by_cases h : 7 ≤ i
  · exact (early_edge n i h (by omega) ci ri).elim
  have k := start6 i (by omega) (ri 0 (by omega)) (ri 1 (by omega))
  subst i
  have f := ri 2 (by omega)
  exact (show cell (6+2) 1 ≠ false by decide) f

/-- In the true seed orbit, comparison at any two starts through 2n is
lossless on the entire centre word including its very next tick. -/
theorem seed_recovery (n : Nat) (hn : 1 ≤ n) (i j : Nat) (hi : i ≤ 2*n) (hj : j ≤ 2*n)
    (h : ∀ t, t<n → (cell (i+t) (-1),cell (i+t) 1) = (cell (j+t) (-1),cell (j+t) 1)) :
    ∀ t, t ≤ n → Rule30Prize.center (i+t) = Rule30Prize.center (j+t) := by
  have s : Same n (cell i) (cell j) := by
    intro t ht
    simpa only [L,R,travel,Prod.mk.injEq] using h t ht
  have c : C (cell i) 0 = C (cell j) 0 := by
    rcases (show i<j ∨ i=j ∨ j<i by omega) with lt|lt|lt
    · exact ordered hn lt hj s
    · rw [lt]
    · exact (ordered hn lt hi (show Same n (cell j) (cell i) from
        fun t ht => ⟨(s t ht).1.symm,(s t ht).2.symm⟩)).symm
  intro t ht
  have e := recover s (show Reads (cell j) n (L (cell j)) (R (cell j)) from
    fun _ _ => ⟨rfl,rfl⟩) c t ht
  simpa only [C,travel,Rule30Prize.center] using e


/-- The first n+1 words of length n at the two neighbours are distinct. -/
theorem first_words (n : Nat) (hn : 1 ≤ n) (i j : Nat) (ij : i < j) (hj : j ≤ n) :
    ¬ (∀ t, t<n → (cell (i+t) (-1),cell (i+t) 1) = (cell (j+t) (-1),cell (j+t) 1)) := by
  intro h
  have c := seed_recovery n hn i j (by omega) (by omega) h
  unfold Rule30Prize.center at c
  refine Rule30MaskedJen.window_jen ij (fun t ht => c t (by omega)) ?_
  intro t ht
  have r := (Prod.mk.inj (h t (by omega))).2
  change (cell (i+t) 0 || cell (i+t) 1) = (cell (j+t) 0 || cell (j+t) 1)
  rw [c t (by omega),r]

open Rule30RepeatRecurrence Rule30MaskedPacking

def neighbours (t : Nat) := (cell t (-1),cell t 1)

/-- Preserve any count witnessed by the same start indices through 2n. -/
theorem preserve {n m B : Nat} (hb : B ≤ 2*n) (p : Packed gamma n m B) :
    Packed neighbours n m B := by
  obtain ⟨f,r,dis⟩ := p
  refine ⟨f,r,?_⟩
  intro i j ij hj h
  apply dis i j ij hj
  intro t ht
  have hi := r i (by omega)
  have he := r j hj
  have cent := seed_recovery n (by omega) (f i) (f j) (by omega) (by omega) h t (by omega)
  have flank := (Prod.mk.inj (h t ht)).2
  unfold Rule30Prize.center at cent
  unfold gamma Rule30FiniteMaskedJen.orCol
  simp only [evol_seed]
  change (cell (f i+t) 0, cell (f i+t) 0 || cell (f i+t) 1) =
    (cell (f j+t) 0, cell (f j+t) 0 || cell (f j+t) 1)
  rw [cent,flank]

/-- At least floor(6n/5) distinct two-neighbour words begin by time 2n. -/
theorem neighbour_packing (n : Nat) :
    Packed neighbours n (n+n/5) (2*n) :=
  preserve (Nat.le_refl _) (observed_packing n)

end Ruliology.CellularAutomata.Rule30NeighbourReadout
