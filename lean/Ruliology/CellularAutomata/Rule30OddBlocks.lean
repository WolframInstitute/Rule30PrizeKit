module

public import Ruliology.CellularAutomata.Rule30Emulation

/-!
# Odd supercells of Rule 30 containing the white block

A nontrivial subalgebra of the equal-space, equal-time block rule of odd width
that contains the all-white word contains every word. The middle input can
even be kept white throughout the generation. This concerns freely composable
blocks. It does not assert that every block occurs in a single evolution.

Fix the two other inputs. The map on the left input preserves the position
of the rightmost difference, as in Rule30Emulation. Consider the orbit of
white under these maps. An odd number of steps into white flips the bit just
behind the rightmost black cell. Transporting this difference back to white
gives the next position to the left. Thus an accessible position gives the
entire cube to its left. A single black cell at its right endpoint, now used
in the right input, sends a second black cell just inside the advancing left
edge. This enlarges the cube until there are no positions left.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OddBlocks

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

private theorem evalRow (t : Nat) (w : Row) (i : Nat) (h : i + 2*t < w.length) :
    bit (stepsRow rule t w) i = val t w i := by
  have hs := Rule30Emulation.stepsRow_succ rule
  have hl : ∀ s : Nat, (stepsRow rule s w).length = w.length - 2*s := by
    intro s; induction s with
    | zero => simp [stepsRow]
    | succ s ih => rw [hs, length_stepRow, ih]; omega
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [hs, evalOne _ _ (by rw [hl]; omega), val, ih _ (by omega), ih _ (by omega),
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

variable {n : Nat} {S : List (List Bool)} {f g : List Bool → List Bool}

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

private theorem chain (hg : Good S g) (hf : Good S f) : Good S (fun x => g (f x)) :=
  ⟨fun x hx => hg.mem _ (hf.mem x hx), fun x hx y hy i d =>
    hg.dist _ (hf.mem x hx) _ (hf.mem y hy) _ (hf.dist _ hx _ hy i d)⟩

private theorem ident (s : List Row) : Good s id := ⟨fun _ h => h, fun _ _ _ _ _ d => d⟩

private def power (f : Row → Row) : Nat → Row → Row
  | 0 => id
  | k+1 => fun x => f (power f k x)

private theorem powGood (hf : Good S f) (k : Nat) : Good S (power f k) := by
  induction k with
  | zero => exact ident _
  | succ k ih => rw [power]; exact chain hf ih

/-- A finite orbit under an isometry comes back to its starting point. -/
private theorem back (A : Space n S) (hf : Good S f) :
    ∃ g, Good S g ∧ g (f (white n)) = white n := by
  have mem := fun k => (powGood hf k).mem _ A.zero
  have inj : ∀ i j, power f (i+1) (white n) = power f (j+1) (white n) →
      power f i (white n) = power f j (white n) := by
    intro i j eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,_,d⟩ := diff ((A.len _ (mem i)).trans (A.len _ (mem j)).symm) ne
    exact (hf.dist _ (mem i) _ (mem j) p d).1 (congrArg (fun x => bit x p) eq)
  have rep : ∃ i j, i < j ∧ power f i (white n) = power f j (white n) := by
    apply Classical.byContradiction
    intro h
    let L := (List.range (S.length+1)).map (fun i => power f i (white n))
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
  have cyc : ∃ k, power f (k+1) (white n) = white n := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact ⟨j,e.symm⟩
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => exact ih j (by omega) (inj _ _ e)
  obtain ⟨k,hk⟩ := cyc
  have he : power f k (f (white n)) = power f (k+1) (white n) := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg f ih
  exact ⟨_,powGood hf k,he.trans hk⟩

/-! Two edges. The second cell from the right alternates, and the second
cell from the left is black as soon as the front has advanced one step. -/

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

private theorem shiftDiff (A : Space n S) (odd : n%2=1) {x : Row} (hx : x ∈ S)
    {i : Nat} (d : D (white n) x (i+1)) :
    D x (slot n (white n) x) i := by
  have lx := A.len _ hx
  have lz := A.len _ A.zero
  have b : bit x (i+1) = true := by
    have := d.1
    rw [blank] at this
    cases e : bit x (i+1)
    · exact (this e.symm).elim
    · rfl
  have hi : i+1 < n := by
    apply Nat.lt_of_not_ge; intro hn
    rw [beyond x (by omega)] at b; contradiction
  have tail : ∀ j, i+1 < j → bit x j = false :=
    fun j hj => (d.2 j hj).symm.trans (blank n j)
  have ww : white n ++ white n = white (n+n) := List.replicate_append_replicate
  have tail' : ∀ j, i+1 < j → bit (x ++ white (n+n)) j = false := by
    intro j hj
    by_cases hh : j < n
    · rw [appL _ (by omega),tail j hj]
    · rw [appR _ (by omega),blank]
  have e := alternating (x ++ white (n+n)) i (by rw [appL _ (by omega),b]) tail' n
  constructor
  · rw [readSlot lx lz (by omega), List.append_assoc,ww,e.2,ite_eq_left odd,appL _ (by omega)]
    cases bit x i <;> decide
  · intro j hj
    by_cases hj' : j < n
    · rw [readSlot lx lz hj',List.append_assoc,ww]
      rcases Nat.eq_or_lt_of_le hj with h | h
      · rw [← h,b,e.1]
      · rw [tail j h, quiet _ _ _ (by intros; apply tail'; omega)]
    · rw [beyond x (by omega),beyond _ (by rw [A.len _ (A.closed _ A.zero _ hx)];omega)]

/-! Branching positions of the orbit of white. -/

private def Active (n : Nat) (S : List Row) (i : Nat) :=
  ∃ f, Good S f ∧ D (white n) (f (white n)) i

private theorem lower (A : Space n S) (odd : n%2=1) {i : Nat}
    (act : Active n S (i+1)) : Active n S i := by
  obtain ⟨f,hf,d⟩ := act
  obtain ⟨g,hg,r⟩ := back A hf
  have hx := hf.mem _ A.zero
  have d' := hg.dist _ hx _ (A.closed _ A.zero _ hx) i (shiftDiff A odd hx d)
  rw [r] at d'
  exact ⟨_,chain hg (chain (goodSlot A A.zero) hf),d'⟩

private theorem lowerAll (A : Space n S) (odd : n%2=1) {i j : Nat}
    (act : Active n S j) (le : i ≤ j) : Active n S i := by
  induction j with
  | zero => have h : i = 0 := by omega
            exact h.symm ▸ act
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with rfl | h
    · exact act
    · exact ih (lower A odd act) (by omega)

/-- Correct the bits from right to left. Composing on the inside changes
the desired bit and preserves every bit already corrected. -/
private theorem fill (A : Space n S) (k : Nat) (target : Row) (lt : target.length = n)
    (active : ∀ i, i < k → Active n S i) (hf : Good S f)
    (matchTail : ∀ i, k ≤ i → bit (f (white n)) i = bit target i) : target ∈ S := by
  induction k generalizing f with
  | zero =>
    have hm := hf.mem _ A.zero
    have eq := ext ((A.len _ hm).trans lt.symm) (fun i _ => matchTail i (by omega))
    exact eq ▸ hm
  | succ k ih =>
    have ha := fun i (hi : i < k) => active i (by omega)
    by_cases h : bit (f (white n)) k = bit target k
    · apply ih ha hf
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | he
      · exact h
      · exact matchTail _ he
    · obtain ⟨g,hg,d⟩ := active k (by omega)
      have hd := hf.dist _ A.zero _ (hg.mem _ A.zero) k d
      apply ih ha (chain hf hg)
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | he
      · have h' := hd.1
        revert h' h
        generalize bit (f (white n)) k = x, bit (f (g (white n))) k = y, bit target k = z
        cases x <;> cases y <;> cases z <;> decide
      · exact (hd.2 _ he).symm.trans (matchTail _ he)

private theorem seed (A : Space n S) {x : Row} (hx : x ∈ S) (ne : x ≠ white n) :
    ∃ j, j < n ∧ Active n S j := by
  have lx := A.len _ hx
  have lz := A.len _ A.zero
  have first : ∃ i, i < n ∧ bit x i = true ∧ ∀ j, j < i → bit x j = false := by
    have aux : ∀ k, k ≤ n → (∃ i, i < k ∧ bit x i = true) →
        ∃ i, i < k ∧ bit x i = true ∧ ∀ j, j < i → bit x j = false := by
      intro k
      induction k with
      | zero => rintro _ ⟨i,h,_⟩; omega
      | succ k ih =>
        rintro hk ⟨i,hi,he⟩
        by_cases hh : ∃ i, i < k ∧ bit x i = true
        · obtain ⟨j,hj,hb,hw⟩ := ih (by omega) hh
          exact ⟨j,by omega,hb,hw⟩
        · refine ⟨i,hi,he,fun j hj => ?_⟩
          cases e : bit x j with
          | true => exact (hh ⟨j,by omega,e⟩).elim
          | false => rfl
    obtain ⟨i,hi,d⟩ := diff (lx.trans lz.symm) ne
    apply aux n (by omega)
    refine ⟨i,by omega,?_⟩
    cases e : bit x i with
    | true => rfl
    | false => exact (d.1 (e.trans (blank n i).symm)).elim
  obtain ⟨i,hi,b,w⟩ := first
  have e := (leftEdge lx hi w b).1
  have h : white n ≠ slot n x (white n) := by
    intro he; rw [← he,blank] at e; contradiction
  obtain ⟨j,hj,hd⟩ := diff (lz.trans (A.len _ (A.closed _ hx _ A.zero)).symm) h
  exact ⟨j,by omega,_,goodSlot A hx,hd⟩

private theorem grow (A : Space n S) (odd : n%2=1) {i : Nat}
    (act : Active n S i) (hi : i+1 < n) : Active n S (i+1) := by
  let c := white i ++ true :: white (n-i-1)
  have lc : c.length = n := by simp [c,white]; omega
  have bits : ∀ j, bit c j = decide (j = i) := by
    intro j
    by_cases hj : j < i
    · rw [show c = _ from rfl, appL _ (by simp [white]; omega),blank]
      simp [show j ≠ i by omega]
    · have l : (white i).length = i := by simp [white]
      unfold c
      rw [appR _ (by omega),l]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hj) with rfl | h
      · rw [Nat.sub_self]; simp [bit]
      · obtain ⟨k,hk⟩ : ∃ k, j-i = k+1 := ⟨j-i-1,by omega⟩
        rw [hk,show bit (true :: white (n-i-1)) (k+1) = bit (white (n-i-1)) k from rfl, blank]
        simp [show j ≠ i by omega]
  have hc : c ∈ S := by
    apply fill A (i+1) c lc (fun j hj => lowerAll A odd act (by omega)) (ident S)
    intro j hj
    simp [blank,bits,show j ≠ i by omega]
  have e := (leftEdge lc (i:=i) (by omega) (fun j hj => by
    simp [bits,show j ≠ i by omega]) (by simp [bits])).2 hi
  have he : white n ≠ slot n c (white n) := by
    intro h; rw [← h,blank] at e; contradiction
  obtain ⟨j,_,hd⟩ := diff ((A.len _ A.zero).trans (A.len _ (A.closed _ hc _ A.zero)).symm) he
  have hj : i+1 ≤ j := Nat.le_of_not_gt (by
    intro h; have u := hd.2 (i+1) h; rw [blank,e] at u; contradiction)
  exact lowerAll A odd ⟨_,goodSlot A hc,hd⟩ hj


/-- At odd width the white row and any other row generate every row,
even if only triples with a white middle row may be used. -/
theorem white_middle_generates (N : Nat) (odd : N % 2 = 1) (words : List (List Bool))
    (len : ∀ x ∈ words, x.length = N)
    (zero : List.replicate N false ∈ words)
    (other : ∃ x ∈ words, x ≠ List.replicate N false)
    (closed : ∀ a ∈ words, ∀ c ∈ words,
      superRule rule N a (List.replicate N false) c ∈ words) :
    ∀ w : List Bool, w.length = N → w ∈ words := by
  have A : Space N words := ⟨len,zero,fun c hc x hx => closed x hx c hc⟩
  obtain ⟨x,hx,ne⟩ := other
  obtain ⟨j,_,hj⟩ := seed A hx ne
  have active : ∀ i, i < N → Active N words i := by
    intro i hi
    induction i with
    | zero => exact lowerAll A odd hj (Nat.zero_le _)
    | succ i ih => exact grow A odd (ih (by omega)) hi
  intro w hw
  apply fill A N w hw active (ident words)
  intro i hi
  exact (blank N i).trans (beyond w (by omega)).symm

/-- Every nontrivial odd-width Rule 30 subalgebra containing the white
word is the entire alphabet. In particular an odd-width block encoding
of a nonempty finite seed with blank exterior cannot omit a word. -/
theorem odd_white_subalgebra (N : Nat) (odd : N % 2 = 1) (words : List (List Bool))
    (sub : Subalgebra rule N words)
    (zero : List.replicate N false ∈ words)
    (other : ∃ x ∈ words, x ≠ List.replicate N false) :
    ∀ w : List Bool, w.length = N → w ∈ words :=
  white_middle_generates N odd words sub.1 zero other
    (fun a ha c hc => sub.2 a ha _ zero c hc)

end Ruliology.CellularAutomata.Rule30OddBlocks
