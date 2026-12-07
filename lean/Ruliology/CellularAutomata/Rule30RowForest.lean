module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Row suffixes and their clearance times

For the singleton, marking the eastern suffix of the interior whites on a row gives
a computable first clearance at each column. Two suffixes delimit a slab. A shared
row segment bounds the discrepancy of any union of slabs (collar_mass).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RowForest

open Rule30Jen

/-- A clearance front advances across a black cell immediately and waits one tick on white. -/
def advance (z : Int) (t : Nat) : Nat := if cell t z then t else t+1

/-- A white inside the light cone; exterior vacuum never supplies a parent. -/
def live (t : Nat) (x : Int) : Prop :=
  -(t : Int) ≤ x ∧ x ≤ (t : Int) ∧ cell t x = false

/-- Select a suffix of the whites on row v. At each later age a white inherits
the suffix if an eligible white of the preceding row belongs to it. -/
def marked (v : Nat) (k : Int) : Nat → Int → Prop
  | 0, x => live v x ∧ k ≤ x
  | n+1, x => live (v+n+1) x ∧ ∃ y < x, marked v k n y

def seen (v : Nat) (k : Int) (n : Nat) (x : Int) : Prop :=
  ∃ y ≤ x, marked v k n y

private theorem marked_live {v n k x} (h : marked v k n x) : live (v+n) x := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1

/-- The transported set is an eastern suffix on the whites of each row. -/
theorem suffix {v k n x y} (m : marked v k n x) (h : x ≤ y)
    (w : live (v+n) y) : marked v k n y := by
  cases n with
  | zero => exact ⟨w,Int.le_trans m.2 h⟩
  | succ n =>
    obtain ⟨p,hp,mp⟩ := m.2
    exact ⟨w,p,by omega,mp⟩

/-- The existential propagation is precisely inheritance from the rightmost
eligible interior white, whenever there is one. -/
theorem rightmost_parent {v k n x p} (w : live (v+n+1) x)
    (wp : live (v+n) p) (px : p < x)
    (last : ∀ y, live (v+n) y → y < x → y ≤ p) :
    marked v k (n+1) x ↔ marked v k n p := by
  constructor
  · rintro ⟨_,y,hy,hm⟩
    exact suffix hm (last y (marked_live hm) hy) wp
  · exact fun hm => ⟨w,p,px,hm⟩

private theorem speed {v k n x} (m : marked v k n x) : k+(n:Int) ≤ x := by
  induction n generalizing x with
  | zero => simpa using m.2
  | succ n ih =>
    obtain ⟨p,hp,hm⟩ := m.2
    have := ih hm
    omega

private theorem seen_west {v k n x y} (s : seen v k n x) (h : x ≤ y) :
    seen v k n y := by
  obtain ⟨p,hp,hm⟩ := s
  exact ⟨p,Int.le_trans hp h,hm⟩

private theorem prior {v k n x} (s : seen v k (n+1) x) :
    seen v k n (x-1) := by
  obtain ⟨p,hp,_,q,hq,hm⟩ := s
  exact ⟨q,by omega,hm⟩

/-- Sweep a specified number of columns eastward, beginning just before k. -/
def cut (v : Nat) (k : Int) : Nat → Nat
  | 0 => v
  | j+1 => advance (k+(j:Int)) (cut v k j)

private theorem cut_start (v : Nat) (k : Int) (j : Nat) : v ≤ cut v k j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => simp only [cut,advance]; split <;> omega

/-- Before the swept age there is a marked white somewhere at or west
of the observer. From that age onward there is none. -/
theorem first_clearance (v : Nat) (k : Int) (j n : Nat)
    (lo : -(v:Int) ≤ k) (hi : k+(j:Int)-1 ≤ (v:Int)) :
    seen v k n (k+(j:Int)-1) ↔ v+n < cut v k j := by
  induction j generalizing n with
  | zero =>
    change seen v k n (k+(0:Nat)-1) ↔ v+n < v
    constructor
    · rintro ⟨y,hy,hm⟩
      have := speed hm
      omega
    · omega
  | succ j ih =>
    let x := k+(j:Int)
    let a := cut v k j
    have va : v ≤ a := cut_start v k j
    have bounds : -(v:Int) ≤ x ∧ x ≤ (v:Int) := by dsimp [x]; omega
    have west (m : Nat) : seen v k m (x-1) ↔ v+m < a := ih m (by omega)
    have pos : k+((j+1:Nat):Int)-1=x := by dsimp [x]; omega
    rw [pos]
    change seen v k n x ↔ v+n < advance x a
    by_cases early : v+n < a
    · have m := seen_west ((west n).mpr early) (show x-1 ≤ x by omega)
      simp only [advance]; split <;> exact ⟨fun _ => by omega, fun _ => m⟩
    by_cases late : a < v+n
    · have stop : ¬seen v k n x := by
        cases n with
        | zero => omega
        | succ n =>
          intro h
          have prev := (west n).mp (prior h)
          omega
      simp only [advance]; split <;> constructor <;> intro h <;> (first | contradiction | omega)
    have eq : v+n=a := by omega
    have same : seen v k n x ↔ cell a x = false := by
      constructor
      · rintro ⟨p,hp,hm⟩
        by_cases e : p=x
        · subst p; simpa only [eq] using (marked_live hm).2.2
        · have h := (west n).mp ⟨p,by omega,hm⟩
          omega
      · intro white
        have wl : live (v+n) x := ⟨by omega,by omega,eq ▸ white⟩
        refine ⟨x,Int.le_refl _,?_⟩
        cases n with
        | zero => exact ⟨wl,by dsimp [x]; omega⟩
        | succ n =>
          obtain ⟨p,hp,hm⟩ := (west n).mpr (by omega)
          exact ⟨wl,p,by omega,hm⟩
    rw [same, eq]
    cases h : cell a x <;> simp [advance,h]

private theorem nested {v n l r x} (lr : l ≤ r) (m : marked v r n x) : marked v l n x := by
  induction n generalizing x with
  | zero => exact ⟨m.1,Int.le_trans lr m.2⟩
  | succ n ih =>
    obtain ⟨p,hp,hm⟩ := m.2
    exact ⟨m.1,p,hp,ih hm⟩

/-- The eastern source suffix clears first, including when the two cutoffs
coalesce. Thus adjacent source slabs concatenate with a common endpoint. -/
theorem cuts_ordered (v : Nat) (l r x : Int) (wl wr : Nat)
    (lo : -(v:Int) ≤ l) (lr : l ≤ r) (hi : x ≤ (v:Int))
    (pl : l+(wl:Int)-1=x) (pr : r+(wr:Int)-1=x) : cut v r wr ≤ cut v l wl := by
  have va := cut_start v l wl
  let n := cut v l wl-v
  have eq : v+n=cut v l wl := by dsimp [n]; omega
  have west := first_clearance v l wl n lo (by omega)
  have east := first_clearance v r wr n (by omega) (by omega)
  rw [pl] at west
  rw [pr] at east
  by_cases b : cut v l wl < cut v r wr
  · obtain ⟨y,hy,hm⟩ := east.mpr (by omega)
    have h := west.mp ⟨y,hy,nested lr hm⟩
    omega
  · omega

/-- At the fixed observer the marked readings are exactly the white readings
from the snapshot age up to the crossing. -/
theorem suffix_interval (v n : Nat) (k x : Int) (width : Nat)
    (lo : -(v:Int) ≤ k) (hi : x ≤ (v:Int)) (pos : k+(width:Int)-1=x)
    (inside : -(v:Int) ≤ x) :
    marked v k n x ↔ cell (v+n) x = false ∧ v+n < cut v k width := by
  have front := first_clearance v k width n lo (by omega)
  rw [pos] at front
  constructor
  · intro m
    exact ⟨(marked_live m).2.2,front.mp ⟨x,Int.le_refl _,m⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨p,hp,m⟩ := front.mpr h
    exact suffix m hp ⟨by omega,by omega,w⟩

/-- Subtraction of two suffixes on the same row gives a temporal interval at x.
Each white within it is accounted for, at all later ages. -/
theorem slab_interval (v n : Nat) (l r x : Int) (wl wr : Nat)
    (lo : -(v:Int) ≤ l) (lr : l ≤ r) (inside : -(v:Int) ≤ x) (hi : x ≤ (v:Int))
    (pl : l+(wl:Int)-1=x) (pr : r+(wr:Int)-1=x) :
    (marked v l n x ∧ ¬marked v r n x) ↔
      cell (v+n) x = false ∧ cut v r wr ≤ v+n ∧ v+n < cut v l wl := by
  rw [suffix_interval v n l x wl lo hi pl inside,
      suffix_interval v n r x wr (by omega) hi pr inside]
  constructor
  · rintro ⟨⟨w,h⟩,neg⟩
    have stop : ¬v+n < cut v r wr := fun b => neg ⟨w,b⟩
    exact ⟨w,by omega,h⟩
  · rintro ⟨w,b,h⟩
    exact ⟨⟨w,h⟩,fun ⟨_,a⟩ => by omega⟩

/-- Translating the snapshot age preserves a queried cell when its entire
backward cone on the snapshot row agrees. -/
theorem row_cone (v u d : Nat) (z : Int)
    (same : ∀ y, z-(d:Int) ≤ y → y ≤ z+(d:Int) → cell v y = cell u y) :
    cell (v+d) z = cell (u+d) z := by
  induction d generalizing z with
  | zero => exact same z (by omega) (by omega)
  | succ d ih =>
    change rule (cell (v+d) (z-1)) (cell (v+d) z) (cell (v+d) (z+1)) =
      rule (cell (u+d) (z-1)) (cell (u+d) z) (cell (u+d) (z+1))
    rw [ih (z-1) (fun y a b => same y (by omega) (by omega)),
        ih z (fun y a b => same y (by omega) (by omega)),
        ih (z+1) (fun y a b => same y (by omega) (by omega))]

private theorem cut_limit (v : Nat) (k : Int) (j : Nat) : cut v k j ≤ v+j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => simp only [cut,advance]; split <;> omega

/-- One horizontal row comparison determines all delimiter sweeps up to the
same time cap. Sweeps which passed the cap need no further comparisons. -/
theorem clipped_cut (v u n : Nat) (l x k : Int) (j : Nat)
    (left : l ≤ k) (right : k+(j:Int)-1 ≤ x)
    (same : ∀ y, l ≤ y → y ≤ x+(n:Int) → cell v y = cell u y) :
    min (cut v k j-v) (n+1) = min (cut u k j-u) (n+1) := by
  induction j with
  | zero => simp [cut]
  | succ j ih =>
    have prev := ih (by omega)
    let a := cut v k j
    let b := cut u k j
    have va : v ≤ a := cut_start v k j
    have ub : u ≤ b := cut_start u k j
    have bound : a ≤ v+j := cut_limit v k j
    change min (a-v) (n+1) = min (b-u) (n+1) at prev
    change min (advance (k+(j:Int)) a-v) (n+1) =
      min (advance (k+(j:Int)) b-u) (n+1)
    by_cases active : a-v ≤ n
    · have eq : a-v=b-u := by omega
      let d := a-v
      have aa : v+d=a := by dsimp [d]; omega
      have bb : u+d=b := by dsimp [d]; omega
      have dd : d ≤ j ∧ d ≤ n := by dsimp [d]; omega
      have bit := row_cone v u d (k+(j:Int)) (fun y yl yr => same y (by omega) (by omega))
      rw [aa,bb] at bit
      simp only [advance,bit]
      split <;> omega
    · simp only [advance]
      split <;> split <;> omega

/-- Shared rows on [l,x+n] match the entire marked time prefix at x for each
source suffix starting at k≥l, independently of the number of delimiters. -/
theorem prefix_marked (v u n t : Nat) (l x k : Int) (width : Nat)
    (left : l ≤ k) (pos : k+(width:Int)-1=x) (tk : t ≤ n)
    (lo : -(v:Int) ≤ k ∧ -(u:Int) ≤ k)
    (inside : -(v:Int) ≤ x ∧ x ≤ (v:Int) ∧ -(u:Int) ≤ x ∧ x ≤ (u:Int))
    (cone : l ≤ x-(t:Int))
    (same : ∀ y, l ≤ y → y ≤ x+(n:Int) → cell v y = cell u y) :
    marked v k t x ↔ marked u k t x := by
  rw [suffix_interval v t k x width lo.1 inside.2.1 pos inside.1,
      suffix_interval u t k x width lo.2 inside.2.2.2 pos inside.2.2.1]
  have cutEq := clipped_cut v u n l x k width left (by omega) same
  have cellEq := row_cone v u t x (fun y a b => same y (by omega) (by omega))
  rw [cellEq]
  have a := cut_start v k width
  have b := cut_start u k width
  exact and_congr_right fun _ => by omega

/-- White readings assigned to the union of the half-open source slabs.
Overlapping bands, if supplied, still count their common readings only once. -/
def inBands (v t : Nat) (x : Int) (bands : List (Int × Int)) : Prop :=
  ∃ band ∈ bands, marked v band.1 t x ∧ ¬marked v band.2 t x

private theorem bands_prefix {v u n t : Nat} {l x : Int} {bands : List (Int × Int)}
    (fit : ∀ b ∈ bands, l ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ x+1)
    (inside : -(v:Int) ≤ l ∧ -(u:Int) ≤ l ∧ x ≤ (v:Int) ∧ x ≤ (u:Int))
    (cone : l ≤ x-(t:Int)) (tn : t ≤ n)
    (same : ∀ y, l ≤ y → y ≤ x+(n:Int) → cell v y = cell u y) :
    inBands v t x bands ↔ inBands u t x bands := by
  have eq (k : Int) (lk : l ≤ k) (kx : k ≤ x+1) : marked v k t x ↔ marked u k t x :=
    prefix_marked v u n t l x k ((x+1-k).toNat) lk (by omega) tn
      ⟨by omega,by omega⟩ ⟨by omega,by omega,by omega,by omega⟩ cone same
  unfold inBands
  constructor
  · rintro ⟨b,hb,ws,ns⟩
    obtain ⟨a,b',c⟩ := fit b hb
    exact ⟨b,hb,(eq b.1 a (by omega)).mp ws,fun m => ns ((eq b.2 (by omega) c).mpr m)⟩
  · rintro ⟨b,hb,ws,ns⟩
    obtain ⟨a,b',c⟩ := fit b hb
    exact ⟨b,hb,(eq b.1 a (by omega)).mpr ws,fun m => ns ((eq b.2 (by omega) c).mp m)⟩

noncomputable def mass (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => by
    classical
    exact mass p n + if p n then 1 else 0

private theorem mass_bound {p q : Nat → Prop} (n h : Nat)
    (same : ∀ t, t < h → (p t ↔ q t)) : mass p n ≤ mass q n + (n-h) := by
  classical
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass]
    by_cases eq : n < h
    · rw [propext (same n eq)]
      split <;> omega
    · split <;> split <;> omega

/-- Clipping q eastern sites from the determining row segment permits at most
q units of discrepancy over an entire union of assigned reading sets. The
bound is independent of the number of bands and is symmetric in v and u. -/
theorem collar_mass (v u D h : Nat) (l x : Int) (bands : List (Int × Int))
    (dist : x-l=(D:Int)) (cap : h ≤ D)
    (fit : ∀ b ∈ bands, l ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ x+1)
    (inside : -(v:Int) ≤ l ∧ -(u:Int) ≤ l ∧ x ≤ (v:Int) ∧ x ≤ (u:Int))
    (same : ∀ y, l ≤ y → y ≤ x+(h:Int) → cell v y = cell u y) :
    mass (fun t => inBands v t x bands) (D+1) ≤
      mass (fun t => inBands u t x bands) (D+1) + (D-h) := by
  have bound := mass_bound (p := fun t => inBands v t x bands)
    (q := fun t => inBands u t x bands) (D+1) (h+1)
    (fun t ht => bands_prefix fit inside (by omega) (by omega) same)
  omega

/-- No additional assigned readings occur past the finite sum in collar_mass. -/
theorem bands_clear {v D t : Nat} {l x : Int} {bands : List (Int × Int)}
    (dist : x-l=(D:Int)) (fit : ∀ b ∈ bands, l ≤ b.1) (late : D < t) :
    ¬inBands v t x bands := by
  rintro ⟨b,hb,ws,_⟩
  have := speed ws
  have := fit b hb
  omega

/-- If the westernmost cut has elapsed by h in the first window, the same
row segment fixes its entire clearance in the second. -/
theorem completed_cut (v u h : Nat) (l x k : Int) (j : Nat)
    (left : l ≤ k) (right : k+(j:Int)-1 ≤ x) (short : cut v k j-v ≤ h)
    (same : ∀ y, l ≤ y → y ≤ x+(h:Int) → cell v y = cell u y) :
    cut v k j-v = cut u k j-u := by
  have := clipped_cut v u h l x k j left right same
  omega

/-- Fixed-center clearance time of the suffix of all interior whites on row s.
The sweep visits the physical columns from the western tip up to and including zero. -/
def clearance (s : Nat) : Nat := cut s (-(s:Int)) (s+1)

theorem center_clearance (s n : Nat) :
    seen s (-(s:Int)) n 0 ↔ s+n < clearance s := by
  have h := first_clearance s (-(s:Int)) (s+1) n (by omega) (by omega)
  rw [show -(s:Int)+((s+1:Nat):Int)-1 = 0 by omega] at h
  exact h

end Ruliology.CellularAutomata.Rule30RowForest
