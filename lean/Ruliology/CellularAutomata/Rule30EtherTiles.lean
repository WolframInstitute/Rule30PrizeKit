module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Two-word tilings of a damaged 0001 background

No two snapshots N ticks apart, from time four on and at any width N ≥ 4,
can both be tiled with the same two N-bit words. The grids may be chosen
independently. On a common grid the time difference must be divisible by 2N.
Only the damaged row has to be tiled. No local rule on the tiles is assumed.

The exact four-tick law comes from observing the first disagreement every two
ticks. Related front calculations are in Rule30EtherEpisode (Gareth Herbert
and collaborators, black right edge) and Rule30EtherExpansion (Mateo Molina
and collaborators, a lower bound on the growth of finite defects).
Dot suggested combining expansion with Rule30BlockRigidity.

Trevor Cappallo with OpenAI Codex and Dot. This leaves the singleton center open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherTiles

open Rule30Jen (rule)
open Rule30Realization (evol)

abbrev Row := Int → Bool

/-- Black at c modulo four. -/
def ether (c i : Int) : Bool := (i - c) % 4 == 0

def First (x y : Row) (l : Int) : Prop :=
  x l ≠ y l ∧ ∀ i < l, x i = y i

def Last (x y : Row) (r : Int) : Prop :=
  x r ≠ y r ∧ ∀ i > r, x i = y i

/-- A nonempty finite disturbance, with both endpoints included. -/
def Damage (c : Int) (x : Row) (l r : Int) : Prop :=
  First x (ether c) l ∧ Last x (ether c) r

private theorem east {x y : Row} {r : Int} (h : Last x y r) (t : Nat) :
    Last (evol x t) (evol y t) (r+t) := by
  induction t with
  | zero => simpa [evol] using h
  | succ t ih =>
    rw [show r+↑(t+1 : Nat) = r+t+1 by omega]
    constructor
    · rw [evol, evol, Int.add_sub_cancel, ih.2 (r+t+1) (by omega), ih.2 (r+t+1+1) (by omega)]
      intro eq
      apply ih.1
      unfold rule at eq
      exact Bool.xor_left_inj.mp eq
    · intro i hi
      rw [evol, evol, ih.2 _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega)]

private def two (a b c d e : Bool) : Bool :=
  rule (rule a b c) (rule b c d) (rule c d e)

private theorem tick2 (x : Row) (t : Nat) (i : Int) :
    evol x (t+2) i = two (evol x t (i-2)) (evol x t (i-1))
      (evol x t i) (evol x t (i+1)) (evol x t (i+2)) := by
  simp only [evol, two, show i-1-1 = i-2 by omega, Int.sub_add_cancel,
    Int.add_sub_cancel, show i+1+1 = i+2 by omega]

private theorem shift {x : Row} {t : Nat} {c : Int} (hx : evol x t = ether c) :
    evol x (t+2) = ether (c-1) := by
  funext i
  rw [tick2, hx]
  simp only [ether, show (i-2-c)%4 = ((i-c)%4-2)%4 by omega,
    show (i-1-c)%4 = ((i-c)%4-1)%4 by omega,
    show (i+1-c)%4 = ((i-c)%4+1)%4 by omega,
    show (i+2-c)%4 = ((i-c)%4+2)%4 by omega,
    show (i-(c-1))%4 = ((i-c)%4+1)%4 by omega]
  have h : (i-c)%4 = 0 ∨ (i-c)%4 = 1 ∨ (i-c)%4 = 2 ∨ (i-c)%4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

/-- In two ticks the first discrepancy moves by -2, 0 or +1. Only phase
one needs any information to its east. -/
private theorem hop {x y : Row} {t : Nat} {c l : Int}
    (hy : evol y t = ether c) (h : First (evol x t) (evol y t) l) :
    ((l-c)%4 = 0 ∧ First (evol x (t+2)) (evol y (t+2)) (l-2)) ∨
    ((l-c)%4 = 1 ∧ First (evol x (t+2)) (evol y (t+2)) (l+1)) ∨
    ((l-c)%4 ≠ 0 ∧ First (evol x (t+2)) (evol y (t+2)) l) := by
  have lo : ∀ i < l-2, evol x (t+2) i = evol y (t+2) i := by
    intro i hi
    rw [tick2, tick2, h.2 _ (by omega), h.2 _ (by omega), h.2 _ (by omega),
      h.2 _ (by omega), h.2 _ (by omega)]
  -- Evaluate the only four possible sites for the new front.
  have localStep :
      ((l-c)%4 = 0 ∧ evol x (t+2) (l-2) ≠ evol y (t+2) (l-2)) ∨
      ((l-c)%4 ≠ 0 ∧ evol x (t+2) (l-2) = evol y (t+2) (l-2) ∧
        evol x (t+2) (l-1) = evol y (t+2) (l-1) ∧
        (evol x (t+2) l ≠ evol y (t+2) l ∨
          ((l-c)%4 = 1 ∧ evol x (t+2) (l+1) ≠ evol y (t+2) (l+1)))) := by
    have flip : evol x t l = !ether c l := by
      have ne := h.1
      rw [hy] at ne
      cases a : evol x t l <;> cases b : ether c l <;> simp_all
    rw [shift hy]
    simp only [tick2, show l-2-2 = l-4 by omega, show l-2-1 = l-3 by omega,
      show l-2+1 = l-1 by omega, show l-1-2 = l-3 by omega, show l-1-1 = l-2 by omega,
      show l-1+2 = l+1 by omega, show l+1-2 = l-1 by omega, show l+1+1 = l+2 by omega,
      show l+1+2 = l+3 by omega, Int.sub_add_cancel, Int.add_sub_cancel,
      h.2 (l-4) (by omega), h.2 (l-3) (by omega), h.2 (l-2) (by omega),
      h.2 (l-1) (by omega), flip, hy]
    generalize evol x t (l+1) = a, evol x t (l+2) = b, evol x t (l+3) = d
    have hm : (l-c)%4 = 0 ∨ (l-c)%4 = 1 ∨ (l-c)%4 = 2 ∨ (l-c)%4 = 3 := by omega
    simp only [ether, show (l-4-c)%4 = (l-c)%4 by omega,
      show (l-3-c)%4 = ((l-c)%4+1)%4 by omega, show (l-2-c)%4 = ((l-c)%4+2)%4 by omega,
      show (l-1-c)%4 = ((l-c)%4-1)%4 by omega, show (l-2-(c-1))%4 = ((l-c)%4-1)%4 by omega,
      show (l-1-(c-1))%4 = (l-c)%4 by omega, show (l-(c-1))%4 = ((l-c)%4+1)%4 by omega,
      show (l+1-(c-1))%4 = ((l-c)%4+2)%4 by omega]
    rcases hm with hm|hm|hm|hm <;> rw [hm] <;>
      (revert a b d; decide)
  rcases localStep with ⟨hz,hd⟩ | ⟨hn,h2,h1,hd⟩
  · exact .inl ⟨hz,hd,lo⟩
  have pre : ∀ i < l, evol x (t+2) i = evol y (t+2) i := by
    intro i hi
    rcases (show i < l-2 ∨ i = l-2 ∨ i = l-1 by omega) with lt|rfl|rfl
    · exact lo _ lt
    · exact h2
    · exact h1
  by_cases d : evol x (t+2) l = evol y (t+2) l
  · obtain ⟨ph,ne⟩ := hd.resolve_left (by exact fun ne => ne d)
    refine .inr (.inl ⟨ph,ne,?_⟩)
    intro i hi
    rcases (show i < l ∨ i = l by omega) with lt|rfl
    · exact pre _ lt
    · exact d
  exact .inr (.inr ⟨hn,d,pre⟩)

/-- The two recurrent phases, with a common integer A. -/
private def Lane (x y : Row) (A : Int) (t : Nat) : Prop :=
  ∃ c l : Int, evol y t = ether c ∧ First (evol x t) (evol y t) l ∧
    (((l-c)%4 = 0 ∧ 2*l+t = A) ∨ ((l-c)%4 = 3 ∧ 2*l+t = A-2))

private theorem enter {x : Row} {c l : Int} (h : First x (ether c) l) :
    ∃ A, Lane x (ether c) A 4 := by
  have h0 : evol (ether c) 0 = ether c := rfl
  have next : ∃ m, First (evol x 2) (evol (ether c) 2) m ∧ (m-(c-1))%4 ≠ 1 := by
    rcases hop (x:=x) h0 h with ⟨e,he⟩|⟨e,he⟩|⟨e,he⟩ <;> exact ⟨_,he,by omega⟩
  obtain ⟨m,h2,ph⟩ := next
  have h4 := shift (shift h0)
  rcases hop (shift h0) h2 with ⟨e,he⟩|⟨e,he⟩|⟨e,he⟩
  · exact ⟨2*(m-2)+6,_,_,h4,he,.inr ⟨by omega,by omega⟩⟩
  · omega
  · by_cases b : (m-(c-1-1))%4 = 0
    · exact ⟨2*m+4,_,_,h4,he,.inl ⟨b,by omega⟩⟩
    exact ⟨2*m+6,_,_,h4,he,.inr ⟨by omega,by omega⟩⟩

private theorem advance {x y : Row} {A : Int} {t : Nat} (h : Lane x y A t) :
    Lane x y A (t+2) := by
  obtain ⟨c,l,hy,hl,ph⟩ := h
  rcases hop hy hl with ⟨e,he⟩|⟨e,he⟩|⟨e,he⟩
  · exact ⟨_,_,shift hy,he,.inr ⟨by omega,by omega⟩⟩
  · omega
  exact ⟨_,_,shift hy,he,.inl ⟨by omega,by omega⟩⟩

private theorem alternate {x y : Row} {t : Nat} {c l : Int} (hy : evol y t = ether c)
    (hl : First (evol x t) (evol y t) l) (ph : (l-c)%4 = 0 ∨ (l-c)%4 = 3) :
    First (evol x (t+1)) (evol y (t+1)) (l-1) := by
  have wh : evol y t (l-1) = false := by
    rw [hy,ether]
    simp only [beq_eq_false_iff_ne]
    omega
  constructor
  · rw [evol,evol,hl.2 (l-1-1) (by omega),hl.2 (l-1) (by omega),wh,Int.sub_add_cancel]
    intro eq
    apply hl.1
    exact Bool.xor_right_inj.mp eq
  · intro i hi
    rw [evol,evol,hl.2 _ (by omega),hl.2 _ (by omega),hl.2 _ (by omega)]

private theorem lane_all {x y : Row} {A : Int} (h : Lane x y A 4) (k : Nat) :
    Lane x y A (4+2*k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show 4+2*(k+1) = 4+2*k+2 by omega]
    exact advance ih

/-- No eastern bound is needed. From time four the entire first-disagreement
trajectory lies in a strip of width three in the coordinate 2L + t. -/
theorem front_strip {x : Row} {c l : Int} (h : First x (ether c) l) :
    ∃ A : Int, ∀ t : Nat, 4 ≤ t → ∃ p : Int,
      First (evol x t) (evol (ether c) t) p ∧ A-3 ≤ 2*p+t ∧ 2*p+t ≤ A := by
  obtain ⟨A,hA⟩ := enter h
  refine ⟨A,?_⟩
  intro t ht
  let k := (t-4)/2
  obtain ⟨b,m,hy,hm,ph⟩ := lane_all hA k
  rcases (show t = 4+2*k ∨ t = 4+2*k+1 by omega) with e|e <;> rw [e]
  · exact ⟨m,hm,by omega,by omega⟩
  exact ⟨m-1,alternate hy hm (by omega),by omega,by omega⟩

private theorem unique {x y : Row} {a b : Int} (ha : First x y a) (hb : First x y b) :
    a = b := by
  have u : ¬ a < b := fun lt => ha.1 (hb.2 a lt)
  have v : ¬ b < a := fun lt => hb.1 (ha.2 b lt)
  omega

/-- A step of four ticks moves the left edge two cells west. -/
theorem four_ticks {x : Row} {c l : Int} (h : First x (ether c) l)
    {t : Nat} (ht : 4 ≤ t) {p : Int} (hp : First (evol x t) (evol (ether c) t) p) :
    First (evol x (t+4)) (evol (ether c) (t+4)) (p-2) := by
  obtain ⟨A,hA⟩ := enter h
  let k := (t-4)/2
  let u := 4+2*k
  obtain ⟨b,m,hy,hm,ph⟩ := lane_all hA k
  have after : First (evol x (u+4)) (evol (ether c) (u+4)) (m-2) := by
    rcases hop hy hm with ⟨e,he⟩|⟨e,he⟩|⟨e,he⟩ <;>
      rcases hop (shift hy) he with ⟨f,hf⟩|⟨f,hf⟩|⟨f,hf⟩ <;>
      first | omega | exact hf
  rcases (show t = u ∨ t = u+1 by omega) with e|e <;> rw [e] at hp ⊢
  · rw [unique hp hm]; exact after
  have eq := unique hp (alternate hy hm (by omega))
  rw [eq,show m-1-2 = m-2-1 by omega]
  exact alternate (shift (shift hy)) after (by omega)


/-- Exact growth of the interval of disagreement, including any holes. -/
theorem span_six {x : Row} {c l r : Int} (h : Damage c x l r)
    {t : Nat} (ht : 4 ≤ t) :
    ∃ p q : Int, First (evol x t) (evol (ether c) t) p ∧
      Last (evol x t) (evol (ether c) t) q ∧
      First (evol x (t+4)) (evol (ether c) (t+4)) (p-2) ∧
      Last (evol x (t+4)) (evol (ether c) (t+4)) (q+4) ∧
      (q+4)-(p-2)+1 = (q-p+1)+6 := by
  obtain ⟨_,ha⟩ := front_strip h.1
  obtain ⟨p,hp,_⟩ := ha t ht
  exact ⟨p,r+t,hp,east h.2 t,four_ticks h.1 ht hp,by
    rw [show r+t+4 = r+↑(t+4 : Nat) by omega]; exact east h.2 _,by omega⟩

/-! ## The two offsets in a pair of words -/

abbrev Words := Bool → Int → Bool

/-- Every block starting at g modulo N is one of the two words.
Only indices 0 through N-1 in each word matter. -/
def Tiled (N : Nat) (w : Words) (g : Int) (x : Row) : Prop :=
  ∀ b : Int, (N:Int) ∣ b-g → ∃ a : Bool, ∀ i : Int, 0 ≤ i → i < N → x (b+i) = w a i

variable {N : Nat} {w : Words} {x y : Row} {c l r g : Int}

private theorem spatial (c k : Int) (t : Nat) (i : Int) :
    evol (ether c) t (i+4*k) = evol (ether c) t i := by
  induction t generalizing i with
  | zero =>
    rw [evol,evol,ether,ether,show (i+4*k-c)%4 = (i-c)%4 by omega]
  | succ t ih =>
    rw [evol,evol,show i+4*k-1 = i-1+4*k by omega,show i+4*k+1 = i+1+4*k by omega,
      ih,ih,ih]

private theorem reference (hn : 0 < N) {t : Nat} (h : Last x (evol (ether c) t) r)
    (tx : Tiled N w g x) : Tiled N w g (evol (ether c) t) := by
  intro b hb
  let a := (r-b).natAbs + 1
  let k := (N:Int)*a
  -- Reuse the block sufficiently far east that the perturbation is absent.
  have big : (a:Int) ≤ k := by
    have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ N by omega) (show (0:Int) ≤ a by omega)
    simpa [k] using this
  have dk : (N:Int) ∣ k := Int.dvd_mul_right _ _
  obtain ⟨v,hv⟩ := tx (b+4*k) (by
    rw [show b+4*k-g = b-g+4*k by omega]
    exact Int.dvd_add hb (Int.dvd_mul_of_dvd_right dk))
  refine ⟨v,?_⟩
  intro i hi hi'
  rw [← spatial c k t (b+i),show b+i+4*k = b+4*k+i by omega,
      ← h.2 _ (by unfold a at big; omega),hv i hi hi']

private theorem offset (hn : 0 < N) (tx : Tiled N w g x) (ty : Tiled N w g y)
    {p : Int} (d : x p ≠ y p) :
    ∃ i : Int, 0 ≤ i ∧ i < N ∧ (N:Int) ∣ (p-g-i) ∧ w false i ≠ w true i ∧
      ∀ j : Int, 0 ≤ j → j < N → x (p-i+j) = y (p-i+j) → w false j = w true j := by
  let i := (p-g)%N
  have hi := Int.emod_nonneg (p-g) (show (N:Int) ≠ 0 by omega)
  have hi' := Int.emod_lt_of_pos (p-g) (show (0:Int) < N by omega)
  have hdiv : (N:Int) ∣ (p-i-g) := by
    refine ⟨(p-g)/N,?_⟩
    have := Int.mul_ediv_add_emod (p-g) N
    unfold i
    omega
  obtain ⟨a,ha⟩ := tx _ hdiv
  obtain ⟨b,hb⟩ := ty _ hdiv
  have diff : w a i ≠ w b i := by
    rw [← ha i hi hi',← hb i hi hi',Int.sub_add_cancel]
    exact d
  refine ⟨i,hi,hi',by rw [show p-g-i = p-i-g by omega]; exact hdiv,?_,?_⟩
  · cases a <;> cases b <;> first | exact diff | exact Ne.symm diff | exact False.elim (diff rfl)
  intro j hj hj' eq
  rw [ha _ hj hj',hb _ hj hj'] at eq
  cases a <;> cases b <;> simp_all

private theorem first_offset (hn : 0 < N) {p : Int} (hp : First x y p)
    (tx : Tiled N w g x) (ty : Tiled N w g y) :
    ∃ i : Int, (N:Int) ∣ (p-g-i) ∧ 0 ≤ i ∧ i < N ∧ w false i ≠ w true i ∧
      ∀ j, 0 ≤ j → j < i → w false j = w true j := by
  obtain ⟨i,hi,hi',di,ne,he⟩ := offset hn tx ty hp.1
  exact ⟨i,di,hi,hi',ne,fun j a b => he j a (by omega) (hp.2 _ (by omega))⟩

private theorem last_offset (hn : 0 < N) {p : Int} (hp : Last x y p)
    (tx : Tiled N w g x) (ty : Tiled N w g y) :
    ∃ i : Int, (N:Int) ∣ (p-g-i) ∧ 0 ≤ i ∧ i < N ∧ w false i ≠ w true i ∧
      ∀ j : Int, i < j → j < N → w false j = w true j := by
  obtain ⟨i,hi,hi',di,ne,he⟩ := offset hn tx ty hp.1
  exact ⟨i,di,hi,hi',ne,fun j a b => he j (by omega) b (hp.2 _ (by omega))⟩


/-- Differences of the first and last changed sites track the displacement
of the grid modulo N, even if only the perturbed snapshots are tiled. -/
theorem offsets (hn : 0 < N) (h : Damage c x l r)
    {s t : Nat} {g' p q : Int}
    (hs : First (evol x s) (evol (ether c) s) p)
    (ht : First (evol x t) (evol (ether c) t) q)
    (u : Tiled N w g (evol x s)) (v : Tiled N w g' (evol x t)) :
    (N:Int) ∣ q-p-(g'-g) ∧ (N:Int) ∣ (t:Int)-s-(g'-g) := by
  have a := east h.2 s
  have b := east h.2 t
  have ua := reference hn a u
  have vb := reference hn b v
  constructor
  · obtain ⟨i,di,hi,_,ni,ui⟩ := first_offset hn hs u ua
    obtain ⟨j,dj,hj,_,nj,uj⟩ := first_offset hn ht v vb
    have e : i = j := by
      have : ¬ i < j := fun lt => ni (uj i hi lt)
      have : ¬ j < i := fun lt => nj (ui j hj lt)
      omega
    rw [show q-p-(g'-g) = (q-g'-j)-(p-g-i) by omega]
    exact Int.dvd_sub dj di
  obtain ⟨i,di,_,hi,ni,ui⟩ := last_offset hn a u ua
  obtain ⟨j,dj,_,hj,nj,uj⟩ := last_offset hn b v vb
  have e : i = j := by
    have : ¬ i < j := fun lt => nj (ui j lt hj)
    have : ¬ j < i := fun lt => ni (uj i lt hi)
    omega
  rw [show (t:Int)-s-(g'-g) = (r+t-g'-j)-(r+s-g-i) by omega]
  exact Int.dvd_sub dj di

/-- The same pair of blocks at two late dates on a fixed grid requires
the dates to agree modulo twice the width. -/
theorem sampling_divisibility (hn : 4 ≤ N) (h : Damage c x l r)
    {s t : Nat} (hs : 4 ≤ s) (ht : 4 ≤ t)
    (u : Tiled N w g (evol x s)) (v : Tiled N w g (evol x t)) :
    2*(N:Int) ∣ (t:Int)-s := by
  obtain ⟨A,ha⟩ := front_strip h.1
  obtain ⟨p,hp,_,_⟩ := ha s hs
  obtain ⟨q,hq,_,_⟩ := ha t ht
  obtain ⟨dl,dr⟩ := offsets (by omega) h hp hq u v
  simp only [Int.sub_self,Int.sub_zero] at dl dr
  have small := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.dvd_add (Int.dvd_add dl dl) dr) (by omega)
  rw [show (t:Int)-s = 2*(p-q) by omega]
  exact Int.mul_dvd_mul (Int.dvd_refl _) (by
    rw [show p-q = -(q-p) by omega]; exact Int.dvd_neg.mpr dl)

/-- No common pair of N-bit words can tile the two snapshots, even if
each snapshot chooses its own origin. -/
theorem no_two_samples (hn : 4 ≤ N) (h : Damage c x l r) {t : Nat} (ht : 4 ≤ t)
    {g' : Int} (u : Tiled N w g (evol x t)) :
    ¬ Tiled N w g' (evol x (t+N)) := by
  intro v
  obtain ⟨A,ha⟩ := front_strip h.1
  obtain ⟨p,hp,_,_⟩ := ha t ht
  obtain ⟨q,hq,_,_⟩ := ha (t+N) (by omega)
  obtain ⟨dl,dr⟩ := offsets (by omega) h hp hq u v
  -- The right edge has advanced exactly one block, fixing the grid modulo N.
  have d : (N:Int) ∣ p-q := by
    rw [show p-q = (↑(t+N : Nat)-t-(g'-g))-(q-p-(g'-g))-(N:Int) by omega]
    exact Int.dvd_sub (Int.dvd_sub dr dl) (Int.dvd_refl _)
  have := Int.le_of_dvd (show 0 < p-q by omega) d
  omega


/-- At width three a single row already needs three words. At width two
the first and third rows together need three. -/
private theorem small (hn : N = 2 ∨ N = 3) (u : Tiled N w g (ether c))
    (v : N = 2 → Tiled N w g (ether (c-1))) : False := by
  have pair (a : Int) : ∃ z, w z 0 = ether 0 a ∧ w z 1 = ether 0 (a+1) := by
    have place : ∃ b d : Int, Tiled N w g (ether d) ∧ (N:Int) ∣ b-g ∧
        (b-d)%4 = a%4 := by
      rcases hn with h|h <;> subst N
      · by_cases e : (c+a-g)%2 = 0
        · exact ⟨c+a,c,u,Int.dvd_iff_emod_eq_zero.mpr (by omega),by omega⟩
        exact ⟨c-1+a,c-1,v rfl,Int.dvd_iff_emod_eq_zero.mpr (by omega),by omega⟩
      exact ⟨g+3*(g-c-a),c,u,Int.dvd_iff_emod_eq_zero.mpr (by omega),by omega⟩
    obtain ⟨b,d,hb,dv,e⟩ := place
    obtain ⟨z,hz⟩ := hb b dv
    refine ⟨z,?_⟩
    rw [← hz 0 (by omega) (by omega),← hz 1 (by omega) (by omega)]
    simp only [ether,show (b+0-d)%4 = (a-0)%4 by omega,
      show (b+1-d)%4 = (a+1-0)%4 by omega, and_self]
  obtain ⟨a,ha⟩ := pair 0
  obtain ⟨b,hb⟩ := pair 1
  obtain ⟨d,hd⟩ := pair 3
  change w a 0 = true ∧ w a 1 = false at ha
  change w b 0 = false ∧ w b 1 = false at hb
  change w d 0 = false ∧ w d 1 = true at hd
  cases a <;> cases b <;> cases d <;> simp_all

/-- Not even a single nonempty finite perturbation can stay encoded every
N ticks on the same grid by two N-bit words, at any nontrivial width. -/
theorem no_binary_orbit (hn : 1 < N) (h : Damage c x l r) :
    ¬ ∀ k : Nat, Tiled N w g (evol x (k*N)) := by
  intro all
  by_cases big : 4 ≤ N
  · have v := all 3
    rw [show 3*N = 2*N+N by omega] at v
    exact no_two_samples big h (by omega) (all 2) v
  have u := all 0
  rw [Nat.zero_mul] at u
  apply small (N:=N) (c:=c) (w:=w) (g:=g) (by omega)
  · exact reference (by omega) (east h.2 0) u
  intro e
  subst N
  have hv := reference (by omega) (east h.2 2) (all 1)
  rw [shift (x:=ether c) (c:=c) (t:=0) rfl] at hv
  exact hv

private theorem least {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ i, P i ∧ ∀ j < i, ¬ P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j < n, P j
    · obtain ⟨j,hj,pj⟩ := e
      exact ih j hj pj
    exact ⟨n,h,fun j hj pj => e ⟨j,hj,pj⟩⟩

private theorem change_word (hn : 1 < N) (u : Tiled N w g (ether c))
    (diff : ∃ i : Int, 0 ≤ i ∧ i < N ∧ w false i ≠ w true i) :
    ∃ z l r, Tiled N w g z ∧ Damage c z l r := by
  obtain ⟨a,ha⟩ := u g (by rw [Int.sub_self]; exact Int.dvd_zero _)
  let z : Row := fun p => if g ≤ p ∧ p < g+N then w (!a) (p-g) else ether c p
  have tz : Tiled N w g z := by
    intro b hb
    by_cases e : b = g
    · subst b
      refine ⟨!a,fun i hi hi' => ?_⟩
      unfold z
      rw [ite_eq_left (by omega),show g+i-g = i by omega]
    have sep : ¬ (b-g).natAbs < (N:Int).natAbs := by
      intro lt
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hb lt
      omega
    obtain ⟨v,hv⟩ := u b hb
    refine ⟨v,fun i hi hi' => ?_⟩
    unfold z
    rw [ite_eq_right (by omega),hv i hi hi']
  have out (p : Int) (h : p < g ∨ g+N ≤ p) : z p = ether c p := by
    unfold z
    rw [ite_eq_right (by omega)]
  obtain ⟨i,hi,hi',di⟩ := diff
  have d : z (g+i) ≠ ether c (g+i) := by
    unfold z
    rw [ite_eq_left (by omega),show g+i-g = i by omega,ha i hi hi']
    cases a
    · exact Ne.symm di
    · exact di
  obtain ⟨j,dj,mj⟩ := least (P:=fun n => z (g+n) ≠ ether c (g+n))
    (n:=i.toNat) (by simpa [Int.toNat_of_nonneg hi] using d)
  obtain ⟨k,dk,mk⟩ := least (P:=fun n => z (g+N-1-n) ≠ ether c (g+N-1-n))
    (n:=((N:Int)-1-i).toNat) (by
      rw [show g+N-1-↑((N:Int)-1-i).toNat = g+i by omega]; exact d)
  refine ⟨z,_,_,tz,⟨dj,?_⟩,⟨dk,?_⟩⟩
  · intro p hp
    by_cases b : p < g
    · exact out p (.inl b)
    have eq := Classical.byContradiction (mj (p-g).toNat (by omega))
    rwa [show g+↑(p-g).toNat = p by omega] at eq
  intro p hp
  by_cases b : g+N ≤ p
  · exact out p (.inr b)
  have eq := Classical.byContradiction (mk (g+N-1-p).toNat (by omega))
  rwa [show g+N-1-↑(g+N-1-p).toNat = p by omega] at eq

private theorem add_time (x : Row) (s t : Nat) :
    evol (evol x s) t = evol x (s+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [evol,← Nat.add_assoc,evol,ih]

/-- The free concatenations of two distinct words cannot both contain
the background and be closed under N ticks of Rule 30. This excludes
every equal-scale elementary emulation containing any phase of 0001. -/
theorem no_closed_pair (hn : 1 < N)
    (diff : ∃ i : Int, 0 ≤ i ∧ i < N ∧ w false i ≠ w true i)
    (u : Tiled N w g (ether c)) :
    ¬ ∀ z, Tiled N w g z → Tiled N w g (evol z N) := by
  intro closed
  obtain ⟨z,l,r,tz,h⟩ := change_word hn u diff
  apply no_binary_orbit (w:=w) (g:=g) hn h
  intro k
  induction k with
  | zero => rw [Nat.zero_mul]; exact tz
  | succ k ih =>
    rw [Nat.succ_mul,← add_time]
    exact closed _ ih

end Ruliology.CellularAutomata.Rule30EtherTiles
