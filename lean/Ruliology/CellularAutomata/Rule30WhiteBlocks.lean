module

public import Ruliology.CellularAutomata.Rule30Emulation

/-!
# Rule 30 block alphabets containing the white word

For every width, a subalgebra containing white and any other word is full.
In fact it suffices to use triples with a white middle and the single triple
with a lone black cell at the end of the middle word and white exterior.

If the middle must always be white, every closed dictionary containing
white consists of exactly the words with a fixed initial stretch of white.
The cut need not be zero at even widths. At odd widths it is zero for any
nontrivial dictionary, recovering the earlier odd-width result.

The key asymmetry is between a rightmost difference, which always travels
at full speed, and a leftmost one, which can be masked. When the latter
does make the whole trip, the cell behind it must be black in the run
that started that difference with black. Counting preimages under two
permutations then leaves no gaps among attainable first black positions.

These results concern free composition, not occurrence in a single orbit.
The block operation and subalgebras are those of Rule30Emulation (PR 616).
This extends the original odd-width argument in PR 724.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteBlocks

open Rule30Jen (rule)
open Rule30Emulation (stepRow stepsRow superRule Subalgebra length_stepRow)
set_option autoImplicit false

private abbrev Row := List Bool
private abbrev white (n : Nat) : Row := List.replicate n false
private def bit (x : Row) (i : Nat) : Bool := x[i]?.getD false

private theorem blank (n i : Nat) : bit (white n) i = false := by
  simp [bit, white, List.getElem?_replicate]; split <;> rfl

private theorem ext {x y : Row} (h : x.length = y.length)
    (e : ∀ i, i < x.length → bit x i = bit y i) : x = y := by
  apply List.ext_getElem h
  intro i hi hi'
  simpa [bit, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using e i hi

private def D (x y : Row) (i : Nat) : Prop :=
  bit x i ≠ bit y i ∧ ∀ j, i < j → bit x j = bit y j

private theorem lastAt {x y : Row} {k : Nat} (e : ∀ j, k ≤ j → bit x j = bit y j)
    (d : ∃ i, bit x i ≠ bit y i) : ∃ i, i < k ∧ D x y i := by
  induction k with
  | zero => obtain ⟨i,h⟩ := d; exact (h (e i (Nat.zero_le _))).elim
  | succ k ih =>
    by_cases h : bit x k = bit y k
    · obtain ⟨i,hi,hd⟩ := ih (by
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · exact h
        · exact e j hj)
      exact ⟨i,by omega,hd⟩
    · exact ⟨k,by omega,h,e⟩

private theorem beyond (x : Row) {i : Nat} (h : x.length ≤ i) : bit x i = false := by
  simp [bit, List.getElem?_eq_none h]

private theorem diff {x y : Row} (h : x.length = y.length) (ne : x ≠ y) :
    ∃ i, i < x.length ∧ D x y i := by
  apply lastAt
  · intro j hj; rw [beyond x hj, beyond y (by omega)]
  · apply Classical.byContradiction
    intro he
    exact ne (ext h (fun i _ => Classical.byContradiction (fun hh => he ⟨i, hh⟩)))

/-! Evaluate a cell in the shrinking window. Positions are counted from
the left edge of the remaining row at each time. -/

private def val : Nat → Row → Nat → Bool
  | 0, w, i => bit w i
  | t+1, w, i => rule (val t w i) (val t w (i+1)) (val t w (i+2))

private theorem evalOne (w : Row) (i : Nat) (h : i + 2 < w.length) :
    bit (stepRow rule w) i = rule (bit w i) (bit w (i+1)) (bit w (i+2)) := by
  induction i generalizing w with
  | zero =>
    match w,h with
    | _ :: _ :: _ :: _, _ => rfl
  | succ i ih =>
    match w,h with
    | _ :: b :: c :: w, h =>
      exact ih (b :: c :: w) (by simp at h ⊢; omega)

private theorem stepsLength (t : Nat) (w : Row) :
    (stepsRow rule t w).length = w.length - 2*t := by
  induction t with
  | zero => simp [stepsRow]
  | succ t ih => rw [Rule30Emulation.stepsRow_succ, length_stepRow, ih]; omega

private theorem evalRow (t : Nat) (w : Row) (i : Nat) (h : i + 2*t < w.length) :
    bit (stepsRow rule t w) i = val t w i := by
  have hs := Rule30Emulation.stepsRow_succ rule
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [hs, evalOne _ _ (by rw [stepsLength]; omega), val, ih _ (by omega), ih _ (by omega),
        ih _ (by omega)]

private theorem agree {w v : Row} {k : Nat} (e : ∀ j, k ≤ j → bit w j = bit v j)
    (t i : Nat) (hi : k ≤ i) : val t w i = val t v i := by
  induction t generalizing i with
  | zero => exact e _ hi
  | succ t ih =>
    rw [val, val, ih _ hi, ih _ (by omega), ih _ (by omega)]

private theorem persists {w v : Row} {i : Nat} (d : D w v i) (t : Nat) :
    val t w i ≠ val t v i := by
  induction t with
  | zero => exact d.1
  | succ t ih =>
    rw [val, val, agree (k:=i+1) d.2 t (i+1) (by omega),
        agree (k:=i+1) d.2 t (i+2) (by omega)]
    revert ih
    generalize val t w i = a, val t v i = b, val t v (i+1) = c, val t v (i+2) = d'
    cases a <;> cases b <;> cases c <;> cases d' <;> decide

private theorem appL {u : Row} (v : Row) {i : Nat} (h : i < u.length) :
    bit (u ++ v) i = bit u i := by simp [bit, List.getElem?_append_left h]

private theorem appR {u : Row} (v : Row) {i : Nat} (h : u.length ≤ i) :
    bit (u ++ v) i = bit v (i-u.length) := by simp [bit, List.getElem?_append_right h]

private theorem appD {x y : Row} {i : Nat} (d : D x y i) (h : x.length = y.length)
    (hi : i < x.length) (v : Row) : D (x ++ v) (y ++ v) i := by
  constructor
  · rw [appL v hi, appL v (by omega)]
    exact d.1
  · intro j hj
    by_cases hj' : j < x.length
    · rw [appL v hj', appL v (by omega)]
      exact d.2 j hj
    · rw [appR v (by omega), appR v (by omega), h]

private def slot (n : Nat) (c x : Row) := superRule rule n x (white n) c

private theorem readSlot {n i : Nat} {c x : Row} (hx : x.length = n)
    (hc : c.length = n) (hi : i < n) :
    bit (slot n c x) i = val n (x ++ white n ++ c) i := by
  apply evalRow
  simp [white,hx,hc]; omega

private structure Space (n : Nat) (S : List Row) : Prop where
  len : ∀ x ∈ S, x.length = n
  zero : white n ∈ S
  closed : ∀ c ∈ S, ∀ x ∈ S, slot n c x ∈ S

private structure Good (S : List Row) (f : Row → Row) : Prop where
  mem : ∀ x ∈ S, f x ∈ S
  dist : ∀ x ∈ S, ∀ y ∈ S, ∀ i, D x y i → D (f x) (f y) i

variable {n : Nat} {S : List (List Bool)} {f : List Bool → List Bool}

private theorem goodSlot (A : Space n S) {c : Row} (hc : c ∈ S) : Good S (slot n c) := by
  refine ⟨A.closed c hc, ?_⟩
  intro x hx y hy i d
  have lx := A.len _ hx
  have ly := A.len _ hy
  have lc := A.len _ hc
  have hi : i < n := by
    apply Nat.lt_of_not_ge
    intro hi
    apply d.1
    rw [beyond x (by omega), beyond y (by omega)]
  have de := appD d (by omega) (by omega) (white n ++ c)
  constructor
  · rw [readSlot lx lc hi, readSlot ly lc hi, List.append_assoc, List.append_assoc]
    exact persists de n
  · intro j hj
    by_cases hj' : j < n
    · rw [readSlot lx lc hj', readSlot ly lc hj', List.append_assoc, List.append_assoc]
      exact agree (k:=i+1) de.2 n j hj
    · rw [beyond _ (by rw [A.len _ (A.closed _ hc _ hx)]; omega),
          beyond _ (by rw [A.len _ (A.closed _ hc _ hy)]; omega)]

private def power (f : Row → Row) : Nat → Row → Row
  | 0 => id
  | k+1 => fun x => f (power f k x)


private theorem injective (A : Space n S) (hf : Good S f)
    {x y : Row} (hx : x ∈ S) (hy : y ∈ S) (e : f x = f y) : x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,_,d⟩ := diff ((A.len _ hx).trans (A.len _ hy).symm) ne
  exact (hf.dist _ hx _ hy p d).1 (congrArg (fun x => bit x p) e)

/-- An injective self-map of a finite list is onto, ignoring multiplicity. -/
private theorem onto (cl : ∀ x ∈ S, f x ∈ S)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) {z : Row} (hz : z ∈ S) :
    ∃ a ∈ S, f a = z := by
  have mem : ∀ k, power f k z ∈ S := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih => exact cl _ ih
  have rep : ∃ i j, i < j ∧ power f i z = power f j z := by
    apply Classical.byContradiction
    intro h
    let L := (List.range (S.length+1)).map (fun i => power f i z)
    have nd : L.Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [L, List.getElem_map, List.getElem_range]
      exact fun he => h ⟨i,j,hij,he⟩
    have sub : L ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact mem i
    have := nd.length_le_of_subset sub
    simp [L] at this <;> omega
  obtain ⟨i,j,hij,e⟩ := rep
  have cyc : ∃ k, power f (k+1) z = z := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact ⟨j,e.symm⟩
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => exact ih j (by omega) (inj _ (mem i) _ (mem j) e)
  obtain ⟨k,hk⟩ := cyc
  exact ⟨_,mem k,hk⟩

private theorem preimage (A : Space n S) (hf : Good S f) {z : Row} (hz : z ∈ S) :
    ∃ a ∈ S, f a = z :=
  onto hf.mem (fun _ hx _ hy => injective A hf hx hy) hz

private theorem quiet (w : Row) (t i : Nat)
    (h : ∀ j, i ≤ j → j ≤ i+2*t → bit w j = false) : val t w i = false := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    rw [val, ih _ (by intros; apply h <;> omega), ih _ (by intros; apply h <;> omega),
      ih _ (by intros; apply h <;> omega)]
    rfl

private theorem front (w : Row) (t i : Nat)
    (h : ∀ j, j < i + 2*t → bit w j = false) (b : bit w (i + 2*t) = true) :
    val t w i = true ∧ (0 < t → val t w (i+1) = true) := by
  induction t generalizing i with
  | zero => exact ⟨b,by omega⟩
  | succ t ih =>
    have he : i+2*(t+1) = i+2+2*t := by omega
    rw [he] at h b
    have hb := (ih (i+2) h b).1
    have h0 := quiet w t i (by intros; apply h; omega)
    have h1 := quiet w t (i+1) (by intros; apply h; omega)
    rw [val,val,h0,h1,hb]
    exact ⟨rfl,fun _ => rfl⟩

private theorem leftEdge {c : Row} {i : Nat} (hc : c.length = n) (hi : i < n)
    (h : ∀ j, j < i → bit c j = false) (b : bit c i = true) :
    bit (slot n c (white n)) i = true ∧
      (i+1 < n → bit (slot n c (white n)) (i+1) = true) := by
  have len : (white n).length = n := by simp [white]
  have ww : white n ++ white n = white (n+n) := List.replicate_append_replicate
  have ll : (white (n+n)).length = n+n := by simp [white]
  have e := front (white (n+n) ++ c) n i (by
    intro j hj
    by_cases hj' : j < n+n
    · rw [appL _ (by omega),blank]
    · rw [appR _ (by omega)]; apply h; omega)
    (by rw [appR _ (by omega),show i+2*n-(white (n+n)).length = i by omega,b])
  rw [readSlot len hc hi,ww]
  refine ⟨e.1,fun hh => ?_⟩
  rw [readSlot len hc hh,ww]
  exact e.2 (by omega)

private def Starts (S : List Row) (i : Nat) : Prop :=
  ∃ c ∈ S, bit c i = true ∧ ∀ j, j < i → bit c j = false

private theorem common {w v : Row} (t i : Nat)
    (h : ∀ j, j ≤ i+2*t → bit w j = bit v j) :
    val t w i = val t v i := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [val,val,ih _ (by intros; apply h; omega),ih _ (by intros; apply h; omega),
      ih _ (by intros; apply h; omega)]

/-- If an incoming change from the right survives at maximum speed,
the site behind it in the initially black run is black. -/
private theorem behind {w v : Row} (t i : Nat)
    (h : ∀ j, j < i+2*t → bit w j = bit v j) (b : bit w (i+2*t) = true)
    (d : val t w i ≠ val t v i) : 0 < t → val t w (i+1) = true := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    intro _
    rw [val,val,← common (w:=w) (v:=v) t i (by intros; apply h; omega),
      ← common (w:=w) (v:=v) t (i+1) (by intros; apply h; omega)] at d
    have hw : val t w (i+1) = false := by
      cases he : val t w (i+1) with
      | false => rfl
      | true => rw [he] at d; exact (d rfl).elim
    have du : val t w (i+2) ≠ val t v (i+2) := by
      intro e; apply d; rw [e]
    rw [show i+2*(t+1) = i+2+2*t by omega] at h b
    rw [val,hw]
    by_cases ht : 0 < t
    · rw [ih (i+2) h b du ht]
      simp [rule]
    · obtain rfl : t = 0 := by omega
      change rule false (bit w (i+2)) _ = true
      rw [show bit w (i+2) = true from b]
      rfl

private theorem comparison (A : Space n S) {c : Row} (hc : c ∈ S) {i : Nat}
    (hi : i < n) (b : bit c i = true) (w : ∀ j, j < i → bit c j = false)
    {a : Row} (ha : a ∈ S) :
    (∀ j, j < i → bit (slot n c a) j = bit (slot n (white n) a) j) ∧
    (i+1 < n → bit (slot n c a) i ≠ bit (slot n (white n) a) i →
      bit (slot n c a) (i+1) = true) := by
  have la := A.len _ ha
  have lc := A.len _ hc
  have lz := A.len _ A.zero
  have ll : (a ++ white n).length = n+n := by simp only [List.length_append,la,lz]
  have h : ∀ j, j < i+2*n →
      bit (a ++ white n ++ c) j = bit (a ++ white n ++ white n) j := by
    intro j hj
    by_cases hj' : j < n+n
    · rw [appL c (by omega),appL (u:=a ++ white n) (white n) (by omega)]
    · rw [appR _ (by omega),appR _ (by omega),w _ (by omega),blank]
  constructor
  · intro j hj
    rw [readSlot la lc (by omega),readSlot la lz (by omega)]
    apply common; intros; apply h; omega
  · intro hj d
    rw [readSlot la lc hi,readSlot la lz hi] at d
    rw [readSlot la lc hj]
    apply behind n i h _ d (by omega)
    rw [appR _ (by omega),show i+2*n-(a ++ white n).length = i by omega,b]

private theorem fixed (A : Space n S) : slot n (white n) (white n) = white n := by
  have lz := A.len _ A.zero
  have ls := A.len _ (A.closed _ A.zero _ A.zero)
  apply ext (ls.trans lz.symm)
  intro i hi
  rw [readSlot lz lz (by omega), blank]
  apply quiet
  intro j _ _
  rw [show white n ++ white n = white (n+n) from List.replicate_append_replicate,
      show white (n+n) ++ white n = white (n+n+n) from List.replicate_append_replicate,blank]

/-- Two permutations have equally many preimages of any property.
Apply surjectivity to the induced injection on the subset. -/
private theorem transfer (A : Space n S) {g : Row → Row} (hf : Good S f) (hg : Good S g)
    (P : Row → Prop) (step : ∀ a ∈ S, P (f a) → P (g a)) {a : Row} (ha : a ∈ S)
    (hp : P (g a)) : P (f a) := by
  classical
  have get : ∀ x, ∃ y, x ∈ S → y ∈ S ∧ f y = x := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y,hy,e⟩ := preimage A hf hx
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  let u := fun x => Classical.choose (get x)
  have inv : ∀ x ∈ S, u x ∈ S ∧ f (u x) = x := fun x => Classical.choose_spec (get x)
  let W := S.filter (fun x => decide (P x))
  have mem : ∀ x, x ∈ W ↔ x ∈ S ∧ P x := by simp [W]
  have cl : ∀ x ∈ W, g (u x) ∈ W := by
    intro x hx
    obtain ⟨hs,px⟩ := (mem _).mp hx
    obtain ⟨hu,e⟩ := inv x hs
    exact (mem _).mpr ⟨hg.mem _ hu, step _ hu (e.symm ▸ px)⟩
  have inj : ∀ x ∈ W, ∀ y ∈ W, g (u x) = g (u y) → x = y := by
    intro x hx y hy e
    obtain ⟨hu,ex⟩ := inv x ((mem _).mp hx).1
    obtain ⟨hv,ey⟩ := inv y ((mem _).mp hy).1
    exact ex.symm.trans ((congrArg f (injective A hg hu hv e)).trans ey)
  obtain ⟨x,hx,e⟩ := onto (f:=fun x => g (u x)) cl inj ((mem _).mpr ⟨hg.mem _ ha,hp⟩)
  obtain ⟨hs,px⟩ := (mem _).mp hx
  obtain ⟨hu,ex⟩ := inv x hs
  rw [← injective A hg hu ha e,ex]
  exact px

private theorem nextStart (A : Space n S) {i : Nat} (s : Starts S i) (hi : i+1 < n) :
    Starts S (i+1) := by
  obtain ⟨c,hc,b,w⟩ := s
  apply Classical.byContradiction
  intro gap
  let W := fun x => ∀ j, j ≤ i+1 → bit x j = false
  have step : ∀ a ∈ S, W (slot n c a) → W (slot n (white n) a) := by
    intro a ha h
    obtain ⟨pre,tail⟩ := comparison A hc (by omega) b w ha
    have through : ∀ j, j < i+1 → bit (slot n (white n) a) j = false := by
      intro j hj
      by_cases he : j = i
      · subst j
        by_cases e : bit (slot n c a) i = bit (slot n (white n) a) i
        · exact e.symm.trans (h i (by omega))
        · have := tail hi e
          rw [h _ (by omega)] at this
          contradiction
      · exact (pre j (by omega)).symm.trans (h _ (by omega))
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hl
    · cases e : bit (slot n (white n) a) (i+1)
      · rfl
      · exact (gap ⟨_,A.closed _ A.zero _ ha,e,through⟩).elim
    · exact through _ hl
  have h := transfer A (goodSlot A hc) (goodSlot A A.zero) W step A.zero
    (by rw [fixed A]; exact fun j _ => blank n j)
  have he := h i (by omega)
  rw [(leftEdge (A.len _ hc) (by omega) w b).1] at he
  contradiction

private theorem later (A : Space n S) {p i : Nat} (s : Starts S p)
    (lo : p ≤ i) (hi : i < n) : Starts S i := by
  induction i with
  | zero =>
    obtain rfl : p = 0 := by omega
    exact s
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le lo with e | h
    · exact e ▸ s
    · exact nextStart A (ih (by omega) (by omega)) hi

/-- With a white tail after i in the baseline output, changing the
right input to a word starting at i must flip i. -/
private theorem flip (A : Space n S) {c a : Row} (hc : c ∈ S) (ha : a ∈ S)
    {i : Nat} (hi : i < n) (b : bit c i = true) (w : ∀ j, j < i → bit c j = false)
    (tail : ∀ j, i < j → bit (slot n (white n) a) j = false) :
    bit (slot n c a) i ≠ bit (slot n (white n) a) i := by
  have black := (leftEdge (A.len _ hc) hi w b).1
  by_cases h : a = white n
  · rw [h,fixed A,blank,black]; decide
  obtain ⟨k,_,d⟩ := diff ((A.len _ ha).trans (A.len _ A.zero).symm) h
  have dc := (goodSlot A hc).dist _ ha _ A.zero _ d
  have dz := (goodSlot A A.zero).dist _ ha _ A.zero _ d
  rw [fixed A] at dz
  rcases Nat.lt_trichotomy k i with lt | rfl | gt
  · rw [dc.2 _ lt,dz.2 _ lt,black,blank]; decide
  · have u := dc.1
    have v := dz.1
    rw [black] at u
    rw [blank] at v
    simp_all only [Bool.not_eq_true, Bool.not_eq_false]
  · exact (dz.1 ((tail _ gt).trans (blank _ _).symm)).elim

private theorem truncate (x : Row) (lx : x.length = n) {k : Nat} (hk : k ≤ n) :
    ∃ y : Row, y.length = n ∧ (∀ j, j < k → bit y j = bit x j) ∧
      ∀ j, k ≤ j → bit y j = false := by
  have ll : (x.take k).length = k := by simp [lx,Nat.min_eq_left hk]
  refine ⟨x.take k ++ white (n-k),by simp [ll,white]; omega,?_,?_⟩
  · intro j hj
    rw [appL _ (by omega)]
    simp [bit,hj]
  · intro j hj
    rw [appR _ (by omega),blank]

/-- Once all bits after i are free, clear them, lift through the white
permutation and use the second permutation to choose bit i. -/
private theorem fill (A : Space n S) {p : Nat} (s : Starts S p) (k : Nat)
    (lo : p ≤ k) (hi : k ≤ n) (x : Row) (hx : x ∈ S) (y : Row) (ly : y.length = n)
    (pre : ∀ j, j < k → bit x j = bit y j) : y ∈ S := by
  induction h : n-k generalizing k x y with
  | zero =>
    have lx := A.len _ hx
    have e := ext (lx.trans ly.symm) (fun j hj => pre j (by omega))
    exact e ▸ hx
  | succ m ih =>
    have lt : k < n := by omega
    have useNext := ih (k+1) (by omega) (by omega)
    by_cases eq : bit x k = bit y k
    · apply useNext x hx y ly _ (by omega)
      intro j hj
      rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl | e
      · exact eq
      · exact pre j e
    obtain ⟨z,lz,hz,tail⟩ := truncate x (A.len _ hx) (k:=k+1) (by omega)
    have mz := useNext x hx z lz (fun j hj => (hz j hj).symm) (by omega)
    obtain ⟨a,ha,e⟩ := preimage A (goodSlot A A.zero) mz
    obtain ⟨c,hc,b,w⟩ := later A s lo lt
    have d := flip A hc ha lt b w (by rw [e]; exact tail)
    have u := (comparison A hc lt b w ha).1
    rw [e] at u d
    apply useNext _ (A.closed _ hc _ ha) y ly _ (by omega)
    intro j hj
    rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl | le
    · rw [hz _ (by omega)] at d
      revert d eq
      generalize bit (slot n c a) j = r, bit x j = t, bit y j = v
      cases r <;> cases t <;> cases v <;> decide
    · exact (u _ le).trans ((hz _ hj).trans (pre _ le))

private theorem cut (_A : Space n S) :
    ∃ p, p ≤ n ∧ (∀ x ∈ S, ∀ j, j < p → bit x j = false) ∧ (p = n ∨ Starts S p) := by
  have aux : ∀ k, k ≤ n →
      ∃ p, p ≤ k ∧ (∀ x ∈ S, ∀ j, j < p → bit x j = false) ∧ (p = k ∨ Starts S p) := by
    intro k hk
    induction k with
    | zero => exact ⟨0,by omega,by intros; omega,Or.inl rfl⟩
    | succ k ih =>
      obtain ⟨p,hp,w,e | s⟩ := ih (by omega)
      · subst p
        by_cases b : ∃ x ∈ S, bit x k = true
        · obtain ⟨x,hx,h⟩ := b
          exact ⟨k,by omega,w,Or.inr ⟨x,hx,h,w x hx⟩⟩
        · refine ⟨k+1,by omega,?_,Or.inl rfl⟩
          intro x hx j hj
          by_cases he : j = k
          · subst j
            cases e : bit x k
            · rfl
            · exact (b ⟨x,hx,e⟩).elim
          · exact w x hx j (by omega)
      · exact ⟨p,by omega,w,Or.inr s⟩
  exact aux n (by omega)

private theorem nonemptyCut (A : Space n S) (other : ∃ x ∈ S, x ≠ white n) :
    ∃ p, p < n ∧ (∀ x ∈ S, ∀ j, j < p → bit x j = false) ∧ Starts S p := by
  obtain ⟨p,hp,w,t⟩ := cut A
  obtain ⟨x,hx,ne⟩ := other
  have lt : p < n := by
    have lx := A.len _ hx
    apply Nat.lt_of_not_ge; intro he
    exact ne (ext (lx.trans (A.len _ A.zero).symm)
      (fun j hj => (w _ hx _ (by omega)).trans (blank _ _).symm))
  exact ⟨p,lt,w,t.resolve_left (by omega)⟩

/-- Every dictionary closed with white middle and containing white is
a suffix cube. All positions before a cut are white and all others free. -/
theorem white_middle_suffix (N : Nat) (words : List (List Bool))
    (len : ∀ x ∈ words, x.length = N)
    (zero : List.replicate N false ∈ words)
    (closed : ∀ a ∈ words, ∀ c ∈ words,
      superRule rule N a (List.replicate N false) c ∈ words) :
    ∃ p ≤ N, ∀ x : List Bool, x ∈ words ↔ x.length = N ∧
      ∀ j, j < p → x[j]?.getD false = false := by
  have A : Space N words := ⟨len,zero,fun c hc x hx => closed x hx c hc⟩
  obtain ⟨p,hp,w,t⟩ := cut A
  refine ⟨p,hp,fun x => ⟨fun hx => ⟨len _ hx,w _ hx⟩,?_⟩⟩
  rintro ⟨lx,hx⟩
  have e : ∀ j, j < p → bit (white N) j = bit x j :=
    fun j hj => (blank _ _).trans (hx _ hj).symm
  rcases t with rfl | s
  · have lz := A.len _ A.zero
    exact ext (lz.trans lx.symm) (fun j hj => e _ (by omega)) ▸ A.zero
  · exact fill A s p (by omega) hp _ A.zero x lx e


private theorem alternating (w : Row) (i : Nat) (b : bit w (i+1) = true)
    (h : ∀ j, i+1 < j → bit w j = false) (t : Nat) :
    val t w (i+1) = true ∧ val t w i = (if t%2=1 then !(bit w i) else bit w i) := by
  induction t with
  | zero => exact ⟨b,rfl⟩
  | succ t ih =>
    have ht : ∀ j, i+1 < j → val t w j = false := fun j hj =>
      quiet w t j (by intros; apply h; omega)
    rw [val,val,ih.1,ih.2,ht (i+2) (by omega),ht (i+3) (by omega)]
    by_cases he : t%2=1
    · rw [ite_eq_left he, ite_eq_right (by omega)]
      cases bit w i <;> decide
    · rw [ite_eq_right he, ite_eq_left (by omega)]
      cases bit w i <;> decide

/-! The all-width obstruction and a test on the single seed. -/

private def spike (n i : Nat) : Row := white i ++ true :: white (n-i-1)

private theorem spikeLen {i : Nat} (hi : i < n) : (spike n i).length = n := by
  simp [spike,white]; omega

private theorem spikeBit (n i j : Nat) : bit (spike n i) j = decide (j = i) := by
  unfold spike
  have l : (white i).length = i := by simp [white]
  by_cases hj : j < i
  · rw [appL _ (by omega),blank]
    simp [show j ≠ i by omega]
  · rw [appR _ (by omega),l]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hj) with rfl | h
    · rw [Nat.sub_self]; simp [bit]
    · obtain ⟨k,hk⟩ : ∃ k, j-i = k+1 := ⟨j-i-1,by omega⟩
      rw [hk,show bit (true :: white (n-i-1)) (k+1) = bit (white (n-i-1)) k from rfl, blank]
      simp [show j ≠ i by omega]

private theorem unitMem (A : Space n S) {p i : Nat} (s : Starts S p) (lo : p ≤ i)
    (hi : i < n) : spike n i ∈ S := by
  apply fill A s p (by omega) (by omega) _ A.zero _ (spikeLen hi)
  intro j hj
  simp [blank,spikeBit,show j ≠ i by omega]

private theorem full (A : Space n S) (s : Starts S 0) :
    ∀ x : Row, x.length = n → x ∈ S :=
  fun x lx => fill A s 0 (by omega) (by omega) _ A.zero x lx (by intros; omega)

/-- Placing the last-position singleton in the middle brings the site
behind its advancing left edge to the first output position. -/
private theorem restart (hn : 0 < n) :
    bit (superRule rule n (white n) (spike n (n-1)) (white n)) 0 = true := by
  let x := white n ++ spike n (n-1) ++ white n
  have lz : (white n).length = n := by simp [white]
  have le := spikeLen (show n-1 < n by omega)
  have ll : (white n ++ spike n (n-1)).length = n+n := by simp only [List.length_append,lz,le]
  have lx : x.length = n+n+n := by unfold x; rw [List.length_append,ll,lz]
  have b : ∀ j, j < n+n → bit x j = decide (j = 1+2*(n-1)) := by
    intro j hj
    unfold x
    rw [appL _ (by omega)]
    by_cases low : j < n
    · rw [appL _ (by omega),blank]
      simp [show j ≠ 1+2*(n-1) by omega]
    · rw [appR _ (by omega),spikeBit,lz]
      simp [show j-n = n-1 ↔ j = 1+2*(n-1) by omega]
  have e := (front x (n-1) 1 (by
    intro j hj; rw [b j (by omega)]; simp [show j ≠ 1+2*(n-1) by omega])
    (by rw [b _ (by omega)]; simp)).1
  have z := quiet x (n-1) 0 (by
    intro j _ hj; rw [b j (by omega)]; simp [show j ≠ 1+2*(n-1) by omega])
  change bit (stepsRow rule n x) 0 = true
  rw [evalRow _ _ _ (by omega)]
  conv => lhs; arg 1; rw [show n = n-1+1 by omega]
  rw [val,z,e]
  rfl

/-- Besides the white-middle triples, only a single extra triple is needed. -/
theorem one_middle_generates (N : Nat) (words : List (List Bool))
    (len : ∀ x ∈ words, x.length = N)
    (zero : List.replicate N false ∈ words)
    (other : ∃ x ∈ words, x ≠ List.replicate N false)
    (closed : ∀ a ∈ words, ∀ c ∈ words,
      superRule rule N a (List.replicate N false) c ∈ words)
    (extra : superRule rule N (List.replicate N false) (List.replicate (N-1) false ++ [true])
      (List.replicate N false) ∈ words) :
    ∀ x : List Bool, x.length = N → x ∈ words := by
  have A : Space N words := ⟨len,zero,fun c hc x hx => closed x hx c hc⟩
  obtain ⟨p,hp,_,_⟩ := nonemptyCut A other
  have e := restart (n:=N) (by omega)
  rw [show spike N (N-1) = List.replicate (N-1) false ++ [true] by
    unfold spike; rw [show N-(N-1)-1 = 0 by omega]; rfl] at e
  exact full A ⟨_,extra,e,by intros; omega⟩

/-- At every width the only nontrivial Rule 30 block subalgebra containing
the white word is the entire alphabet. -/
theorem white_subalgebra (N : Nat) (words : List (List Bool))
    (sub : Subalgebra rule N words)
    (zero : List.replicate N false ∈ words)
    (other : ∃ x ∈ words, x ≠ List.replicate N false) :
    ∀ w : List Bool, w.length = N → w ∈ words := by
  have cl := fun a ha c hc => sub.2 a ha _ zero c hc
  have A : Space N words := ⟨sub.1,zero,fun c hc a ha => cl a ha c hc⟩
  obtain ⟨p,hp,_,s⟩ := nonemptyCut A other
  have e := unitMem A s (i:=N-1) (by omega) (by omega)
  rw [show spike N (N-1) = List.replicate (N-1) false ++ [true] by
    unfold spike; rw [show N-(N-1)-1 = 0 by omega]; rfl] at e
  exact one_middle_generates N words sub.1 zero other cl (sub.2 _ zero _ e _ zero)

private theorem translate {w v : Row} {d : Nat} (h : ∀ j, bit w j = bit v (j+d))
    (t i : Nat) : val t w i = val t v (i+d) := by
  induction t generalizing i with
  | zero => exact h i
  | succ t ih =>
    rw [val,val,ih,ih,ih,show i+1+d = i+d+1 by omega,show i+2+d = i+d+2 by omega]

private theorem isolated {k : Nat} (hk : k < n) (i : Nat) :
    bit (spike n k ++ white n ++ white n) i = decide (i = k) := by
  have l := spikeLen hk
  rw [List.append_assoc,show white n ++ white n = white (n+n) from List.replicate_append_replicate]
  by_cases hi : i < n
  · rw [appL _ (by omega),spikeBit]
  · rw [appR _ (by omega),blank]; simp [show i ≠ k by omega]

private def Gap (n : Nat) : Prop :=
  ∀ j, j+1 < n → bit (slot n (white n) (spike n (n-1))) j = false

private theorem mustGap (A : Space n S) (other : ∃ x ∈ S, x ≠ white n)
    (proper : ¬ ∀ w : Row, w.length = n → w ∈ S) : Gap n := by
  obtain ⟨p,hp,w,s⟩ := nonemptyCut A other
  have pos : p ≠ 0 := by intro e; subst p; exact proper (full A s)
  intro j hj
  let d := min j (n-1-p)
  have hd : d ≤ j ∧ d ≤ n-1-p ∧ j-d < p := by unfold d; omega
  have hk : n-1-d < n := by omega
  have lt : n-1 < n := by omega
  have e := unitMem A s (i:=n-1-d) (by omega) hk
  have z := w _ (A.closed _ A.zero _ e) (j-d) hd.2.2
  have lz := A.len _ A.zero
  rw [readSlot (spikeLen hk) lz (by omega)] at z
  rw [readSlot (spikeLen lt) lz (by omega)]
  have h : ∀ i, bit (spike n (n-1-d) ++ white n ++ white n) i =
      bit (spike n (n-1) ++ white n ++ white n) (i+d) := by
    intro i
    rw [isolated hk,isolated lt]
    simp [show i = n-1-d ↔ i+d = n-1 by omega]
  rw [translate h,show j-d+d = j by omega] at z
  exact z

private theorem singletonCell (hn : 0 < n) {j : Nat} (hj : j < n) :
    bit (slot n (white n) (spike n (n-1))) j = Rule30Jen.cell n (↑j+1) := by
  have lt : n-1 < n := by omega
  have lz : (white n).length = n := by simp [white]
  have ev : ∀ t i : Nat, val t (spike n (n-1) ++ white n ++ white n) i =
      Rule30Jen.cell t (↑i + ↑t - ↑(n-1)) := by
    intro t i
    induction t generalizing i with
    | zero =>
      rw [val,isolated lt,Rule30Jen.cell]
      simp [show i = n-1 ↔ (i : Int) + ↑(0 : Nat) - ↑(n-1) = 0 by omega]
    | succ t ih =>
      rw [val,Rule30Jen.cell,ih,ih,ih]
      congr 2 <;> omega
  rw [readSlot (spikeLen lt) lz hj,ev,show (j : Int) + ↑n - ↑(n-1) = ↑j+1 by omega]

private theorem slotLength {a c : Row} (la : a.length = n) (lc : c.length = n) :
    (slot n c a).length = n := by
  unfold slot superRule
  rw [stepsLength]
  simp [white,la,lc]; omega

private theorem pairClosed (hn : 0 < n) (h : Gap n) :
    ∀ a ∈ [white n, spike n (n-1)], ∀ c ∈ [white n, spike n (n-1)],
      slot n c a ∈ [white n, spike n (n-1)] := by
  let E := spike n (n-1)
  have he : n-1 < n := by omega
  have lz : (white n).length = n := by simp [white]
  have le : E.length = n := spikeLen he
  have len : ∀ a ∈ [white n,E], a.length = n := by
    intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
  have pre : ∀ c ∈ [white n,E], ∀ j, j+1 < n → bit c j = false := by
    intro c hc j hj
    simp at hc
    rcases hc with rfl | rfl
    · exact blank _ _
    · simp [E,spikeBit,show j ≠ n-1 by omega]
  intro a ha c hc
  have la := len _ ha
  have lc := len _ hc
  have ls := slotLength la lc
  have w : ∀ j, j+1 < n → bit (slot n c a) j = false := by
    intro j hj
    have e : bit (slot n c a) j = bit (slot n (white n) a) j := by
      rw [readSlot la lc (by omega),readSlot la lz (by omega)]
      have ll : (a ++ white n).length = n+n := by simp only [List.length_append,la,lz]
      apply common
      intro k hk
      by_cases low : k < n+n
      · rw [appL c (by omega),appL (u:=a ++ white n) (white n) (by omega)]
      · rw [appR _ (by omega),appR _ (by omega),pre _ hc _ (by omega),blank]
    rw [e]
    simp at ha
    rcases ha with rfl | rfl
    · rw [readSlot lz lz (by omega)]
      apply quiet
      intro i _ _
      rw [show white n ++ white n = white (n+n) from List.replicate_append_replicate,
        show white (n+n) ++ white n = white (n+n+n) from List.replicate_append_replicate,blank]
    · exact h j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  cases b : bit (slot n c a) (n-1)
  · left
    apply ext (ls.trans lz.symm)
    intro i hi
    rw [blank]
    by_cases e : i = n-1
    · exact e.symm ▸ b
    · exact w _ (by omega)
  · right
    apply ext (ls.trans le.symm)
    intro i hi
    by_cases e : i = n-1
    · subst i; simp [E,b,spikeBit]
    · simp [E,w i (by omega),spikeBit,e]

/-- The white-middle exception is precisely an empty open interval
between the seed column and the right tip at time N. -/
theorem white_middle_iff_gap (N : Nat) (hN : 1 < N) :
    (∃ words : List (List Bool),
      (∀ x ∈ words, x.length = N) ∧ List.replicate N false ∈ words ∧
      (∃ x ∈ words, x ≠ List.replicate N false) ∧
      (∀ a ∈ words, ∀ c ∈ words,
        superRule rule N a (List.replicate N false) c ∈ words) ∧
      ¬ (∀ x : List Bool, x.length = N → x ∈ words)) ↔
    ∀ i : Nat, 0 < i → i < N → Rule30Jen.cell N ↑i = false := by
  constructor
  · rintro ⟨words,len,z,other,cl,proper⟩ i hi lt
    have A : Space N words := ⟨len,z,fun c hc x hx => cl x hx c hc⟩
    have e := mustGap A other proper (i-1) (by omega)
    rw [singletonCell (by omega) (by omega),show (↑(i-1) : Int)+1 = ↑i by omega] at e
    exact e
  · intro h
    have lt : N-1 < N := by omega
    have gap : Gap N := by
      intro j hj
      rw [singletonCell (by omega) (by omega)]
      exact_mod_cast h (j+1) (by omega) hj
    refine ⟨[white N,spike N (N-1)],?_,by simp [white],⟨spike N (N-1),by simp,?_⟩,
      pairClosed (by omega) gap,?_⟩
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · simp [white]
      · exact spikeLen lt
    · intro eq
      have e := congrArg (fun x => bit x (N-1)) eq
      change bit (spike N (N-1)) (N-1) = bit (white N) (N-1) at e
      simp [spikeBit,blank] at e
    · intro all
      have e := all (spike N 0) (spikeLen (by omega))
      simp at e
      rcases e with e | e <;> have r := congrArg (fun x => bit x 0) e <;>
        simp [blank,spikeBit,show 0 ≠ N-1 by omega] at r

/-- At width two the pair 00 and 01 is closed with white middle. -/
theorem white_middle_pair_two :
    ∀ a ∈ [[false,false],[false,true]], ∀ c ∈ [[false,false],[false,true]],
      superRule rule 2 a [false,false] c ∈ [[false,false],[false,true]] := by
  decide +kernel

/-- The earlier odd-width theorem. The bit immediately behind the tip
flips after an odd number of ticks, so a gap is impossible. -/
theorem white_middle_generates (N : Nat) (odd : N % 2 = 1) (words : List (List Bool))
    (len : ∀ x ∈ words, x.length = N)
    (zero : List.replicate N false ∈ words)
    (other : ∃ x ∈ words, x ≠ List.replicate N false)
    (closed : ∀ a ∈ words, ∀ c ∈ words,
      superRule rule N a (List.replicate N false) c ∈ words) :
    ∀ w : List Bool, w.length = N → w ∈ words := by
  have A : Space N words := ⟨len,zero,fun c hc x hx => closed x hx c hc⟩
  obtain ⟨p,hp,_,s⟩ := nonemptyCut A other
  by_cases h : p = 0
  · subst p; exact full A s
  apply Classical.byContradiction
  intro proper
  have gap := mustGap A other proper (N-2) (by omega)
  have lt : N-1 < N := by omega
  rw [readSlot (spikeLen lt) (A.len _ A.zero) (by omega)] at gap
  have e := (alternating (spike N (N-1) ++ white N ++ white N) (N-2)
    (by rw [isolated lt]; simp [show N-2+1 = N-1 by omega])
    (by intro j hj; rw [isolated lt]; simp [show j ≠ N-1 by omega]) N).2
  rw [e,ite_eq_left odd,isolated lt] at gap
  simp [show N-2 ≠ N-1 by omega] at gap

theorem odd_white_subalgebra (N : Nat) (_odd : N % 2 = 1) (words : List (List Bool))
    (sub : Subalgebra rule N words)
    (zero : List.replicate N false ∈ words)
    (other : ∃ x ∈ words, x ≠ List.replicate N false) :
    ∀ w : List Bool, w.length = N → w ∈ words :=
  white_subalgebra N words sub zero other


end Ruliology.CellularAutomata.Rule30WhiteBlocks
