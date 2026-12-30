module

public import Ruliology.CellularAutomata.Rule30StripCertificates

/-!
# The threshold for ambiguity on a free eastern strip

Start with any known strip and drive its left edge alternately white and black.
At each tick the input beyond its right edge is free. At the next white phase
after `n` pairs of ticks we observe the first cell of the strip.

`ambiguity_iff` gives the exact positive widths for which both colours can
always be obtained at every sufficiently late observation. At width 18,
`width18_iff` gives the sharp horizon of 72 pairs. A backwards calculation
uses conditional swaps of bits in a packed truth table. At width 19 a
four-phase invariant forces a single colour forever. Projection to a prefix
transfers the two results to all widths. This concerns the free strip only.
-/

@[expose] public section

-- The kernel checks run one after another, so that their memory does not add up.
set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30FreeStripAmbiguity
open Rule30StripCertificates

/-- Two ticks with independently chosen eastern inputs. -/
def pairStep (w s : Nat) (u : Bool × Bool) : Nat :=
  stripStep w true u.2 (stripStep w false u.1 s)

/-- The first cell can be made colour `b` after exactly `n` pairs. -/
def Can (w : Nat) (b : Bool) : Nat → Nat → Prop
  | 0, s => s.testBit 0 = b
  | n+1, s => ∃ u, Can w b n (pairStep w s u)

/-- Every initial strip admits both final colours at this horizon. -/
def Both (w n : Nat) : Prop := ∀ s < 2^w, ∀ b, Can w b n s

/-- A longer run can use an arbitrary first pair. -/
theorem Both.later {w n : Nat} (h : Both w n) {k : Nat} (le : n ≤ k) : Both w k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact h
  | succ k ih =>
    intro s _ b
    exact ⟨(false,false), ih _ (stripStep_lt _ _ _ _) b⟩

/-! ## A packed backwards step

An address has 19 bits in cyclic order. The first 18 output coordinates
start at offset p. Input coordinates start at p+1, leaving slot p for the
driver. To read a predecessor at this address, write the driver and then
replace coordinates from left to right. Rule 30 flips the left bit when
either of the two bits to its right is set. This acts on predicates by
exchanging the corresponding pairs of truth-table entries.
-/

namespace Packed

def full (n : Nat) := (1 <<< n) - 1

def stripeAux (i : Nat) : Nat → Nat
  | 0 => full (2^i)
  | j+1 => let m := stripeAux i j; m ||| (m <<< (2^(i+j+1)))

/-- The mask of addresses whose bit i is clear. -/
def stripe (i : Nat) : Nat := stripeAux i (18-i)

def slot (p i : Nat) := (p+i)%19

/-- For each selected pair, XOR its difference into both entries. The
lower address of a pair has coordinate i clear. -/
def exchange (i cond m : Nat) : Nat :=
  let f := (m ^^^ (m >>> (2^i))) &&& (stripe i &&& cond)
  m ^^^ f ^^^ (f <<< (2^i))

def ones : Nat := full (2^19)

/-- The two eastern bits control the swap. Only the last gate sees the free input. -/
def control (p i : Nat) (e : Bool) : Nat :=
  let c := stripe (slot p (i+1))
  if i = 17 then (if e then ones else ones ^^^ c)
  else ones ^^^ (c &&& stripe (slot p (i+2)))

def gate (p i m : Nat) (e : Bool) : Nat :=
  exchange (slot p i) (control p i e) m

def sweep (p : Nat) (m : Nat) : Nat → Nat
  | 0 => m
  | i+1 => sweep p (gate p i m false) i

/-- Copy the half selected by the driver to the other half. -/
def forceBit (i : Nat) (b : Bool) (m : Nat) : Nat :=
  if b then
    let v := m &&& (ones ^^^ stripe i)
    v ||| (v >>> (2^i))
  else
    let v := m &&& stripe i
    v ||| (v <<< (2^i))

/-- Union over the two free inputs, then pull the predicate back through
the remaining gates and fix the driver bit. -/
def pre (p : Nat) (a : Bool) (m : Nat) :=
  let last := gate p 17 m false ||| gate p 17 m true
  forceBit (slot p 0) a (sweep p last 17)

/-- Backwards reachability by pairs. Starting at slot 8 aligns the result
with the ordinary strip encoding after 144 ticks, since 19 divides 152. -/
def reach (b : Bool) : Nat → Nat
  | 0 => if b then ones ^^^ stripe 8 else stripe 8
  | i+1 => pre (8+2*i+1) false (pre (8+2*i) true (reach b i))

private theorem full_bit (n x : Nat) :
    (full n).testBit x = decide (x < n) := by
  simp [full, Nat.shiftLeft_eq]

private theorem stripeAux_bit (i j x : Nat) :
    (stripeAux i j).testBit x = (decide (x < 2^(i+j+1)) && !x.testBit i) := by
  induction j generalizing x with
  | zero =>
    rw [stripeAux, full_bit, Nat.add_zero]
    by_cases h : x < 2^i
    · have h' : x < 2^(i+1) := by rw [Nat.pow_succ]; omega
      simp [h, h', Nat.testBit_lt_two_pow h]
    · by_cases h' : x < 2^(i+1)
      · simp [h, h', Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt h) h']
      · simp [h, h']
  | succ j ih =>
    rw [stripeAux, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih,
        show i+j.succ+1 = i+j+1+1 by omega, Nat.pow_succ 2 (i+j+1)]
    by_cases h : x < 2^(i+j+1)
    · simp [h, show ¬ x ≥ 2^(i+j+1) by omega, show x < 2^(i+j+1)*2 by omega]
    · have he : (x-2^(i+j+1)).testBit i = x.testBit i := by
        have E := Nat.testBit_two_pow_add_gt (show i < i+j+1 by omega) (x-2^(i+j+1))
        rwa [Nat.add_sub_of_le (by omega), eq_comm] at E
      simp [h, he, show x ≥ 2^(i+j+1) by omega,
        show x - 2^(i+j+1) < 2^(i+j+1) ↔ x < 2^(i+j+1)*2 by omega]

private theorem stripe_bit {i x : Nat} (hi : i < 19) (hx : x < 2^19) :
    (stripe i).testBit x = !x.testBit i := by
  simp [stripe, stripeAux_bit, show i+(18-i)+1 = 19 by omega, hx]

private theorem ones_bit {x : Nat} (hx : x < 2^19) : ones.testBit x = true := by
  rw [ones, full_bit, decide_eq_true hx]

private theorem flip_add {i x : Nat} (h : x.testBit i = false) :
    x ^^^ 2^i = 2^i + x := by
  induction i generalizing x with
  | zero =>
    have H := Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero => simp [Nat.testBit_zero, show (1+x)%2 = 1 by omega, H]
    | succ k =>
      rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega), Bool.xor_false,
          Nat.testBit_succ, Nat.testBit_succ, Nat.pow_zero, show (1+x)/2 = x/2 by omega]
  | succ i ih =>
    rw [Nat.testBit_succ] at h
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega), Bool.xor_false,
          Nat.testBit_two_pow_add_gt (by omega)]
    | succ k =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.xor_div_two, Nat.pow_succ]
      rw [show 2^i*2/2 = 2^i by omega, ih h, show (2^i*2+x)/2 = 2^i+x/2 by omega]


private theorem xor_bound {i x : Nat} (hi : i < 19) (hx : x < 2^19) :
    x ^^^ 2^i < 2^19 :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hi)

private theorem flip_sub {i x : Nat} (h : x.testBit i = true) :
    2^i ≤ x ∧ x ^^^ 2^i = x-2^i := by
  have E : (x ^^^ 2^i).testBit i = false := by simp [Nat.testBit_xor, h]
  have F := flip_add E
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at F
  omega

private theorem exchange_bit (m c i x : Nat) (hi : i < 19) (hx : x < 2^19)
    (hc : c.testBit (x ^^^ 2^i) = c.testBit x) :
    (exchange i c m).testBit x = m.testBit (if c.testBit x then x ^^^ 2^i else x) := by
  have H := xor_bound hi hx
  simp only [exchange, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, stripe_bit hi hx]
  cases h : x.testBit i with
  | false =>
    rw [flip_add h]
    by_cases le : 2^i ≤ x
    · have e := Nat.testBit_two_pow_add_eq (x-2^i) i
      rw [Nat.add_sub_of_le le, h] at e
      have g : (x-2^i).testBit i = true := by cases Hx : (x-2^i).testBit i <;> simp [Hx] at e ⊢
      rw [stripe_bit hi (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx : x-2^i < 2^19), g]
      cases c.testBit x <;> simp
    · rw [decide_eq_false le]
      cases c.testBit x <;> simp
  | true =>
    obtain ⟨le,E⟩ := flip_sub h
    have g : (x-2^i).testBit i = false := by rw [← E]; simp [Nat.testBit_xor,h]
    rw [E] at hc ⊢
    rw [decide_eq_true le, stripe_bit hi (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx : x-2^i < 2^19), g, hc, Nat.add_sub_of_le le]
    cases c.testBit x <;> simp
    cases m.testBit x <;> cases m.testBit (x-2^i) <;> rfl

def put (i : Nat) (b : Bool) (x : Nat) : Nat :=
  if x.testBit i = b then x else x ^^^ 2^i

private theorem put_bit (i : Nat) (b : Bool) (x j : Nat) :
    (put i b x).testBit j = if j = i then b else x.testBit j := by
  unfold put
  by_cases e : j = i
  · subst j
    cases h : x.testBit i <;> cases b <;> simp [h, Nat.testBit_xor]
  · split <;> simp [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm e)]

private theorem put_lt {i x : Nat} (hi : i < 19) (hx : x < 2^19) (b : Bool) :
    put i b x < 2^19 := by
  unfold put
  split
  · exact hx
  · exact xor_bound hi hx

private theorem force_bit (m i x : Nat) (b : Bool) (hi : i < 19) (hx : x < 2^19) :
    (forceBit i b m).testBit x = m.testBit (put i b x) := by
  have H := xor_bound hi hx
  cases h : x.testBit i with
  | false =>
    have g : (2^i+x).testBit i = true := by rw [Nat.testBit_two_pow_add_eq,h]; rfl
    rw [flip_add h] at H
    cases b
    · by_cases le : 2^i ≤ x
      · have e := Nat.testBit_two_pow_add_eq (x-2^i) i
        rw [Nat.add_sub_of_le le,h] at e
        have t : (x-2^i).testBit i = true := by cases Hx : (x-2^i).testBit i <;> simp [Hx] at e ⊢
        simp [forceBit, put, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
          stripe_bit hi hx, stripe_bit hi (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx : x-2^i < 2^19), t, h]
      · simp [forceBit, put, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
          stripe_bit hi hx, h, le]
    · simp [forceBit, put, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_xor, ones_bit hx, ones_bit H, stripe_bit hi hx, stripe_bit hi H, g,h,flip_add h]
  | true =>
    obtain ⟨le,E⟩ := flip_sub h
    have g : (x-2^i).testBit i = false := by rw [← E]; simp [Nat.testBit_xor,h]
    cases b
    · simp [forceBit, put, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        stripe_bit hi hx, stripe_bit hi (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx : x-2^i < 2^19), g, h, E, le]
    · have z : ((ones ^^^ stripe i).testBit (2^i+x)) = false := by
        rw [Nat.testBit_xor, ones, full_bit, stripe, stripeAux_bit,
            show i+(18-i)+1 = 19 by omega, Nat.testBit_two_pow_add_eq, h]
        simp
      simp only [forceBit, put, h, ite_true, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftRight, z, Bool.and_false, Bool.or_false, Nat.testBit_xor,
        ones_bit hx, stripe_bit hi hx]
      simp


private theorem slot_lt (p i : Nat) : slot p i < 19 := Nat.mod_lt _ (by decide)

private theorem separate {i j : Nat} (p : Nat) (hi : i < 19) (hj : j < 19) (ne : i ≠ j) :
    slot p i ≠ slot p j := by unfold slot; omega

private theorem ctrl_bit {p i x : Nat} (e : Bool) (hx : x < 2^19) :
    (control p i e).testBit x =
      (x.testBit (slot p (i+1)) || if i = 17 then e else x.testBit (slot p (i+2))) := by
  by_cases h : i = 17
  · cases e <;> simp [control,h,Nat.testBit_xor,ones_bit hx,stripe_bit (slot_lt _ _) hx]
  · simp [control,h,Nat.testBit_xor,ones_bit hx,Nat.testBit_and,stripe_bit (slot_lt _ _) hx]

def update (p i x : Nat) (e : Bool) : Nat :=
  if (control p i e).testBit x then x ^^^ 2^(slot p i) else x

private theorem gate_bit {p i x : Nat} (m : Nat) (e : Bool) (hi : i < 18) (hx : x < 2^19) :
    (gate p i m e).testBit x = m.testBit (update p i x e) := by
  apply exchange_bit m _ _ _ (slot_lt _ _) hx
  rw [ctrl_bit e (xor_bound (slot_lt _ _) hx), ctrl_bit e hx, Nat.testBit_xor,
    Nat.testBit_two_pow_of_ne (separate p (by omega : i < 19) (by omega : i+1 < 19)
      (by omega)), Bool.xor_false]
  split
  · rfl
  · rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne
      (separate p (by omega : i < 19) (by omega : i+2 < 19) (by omega)), Bool.xor_false]

/-- At stage i, the first i slots hold output bits and the remaining
slots still hold the driver and strip bits at their original offsets. -/
def Mixed (p : Nat) (a e : Bool) (s i x : Nat) : Prop :=
  ∀ j < 19, x.testBit (slot p j) =
    if j < i then (stripStep 18 a e s).testBit j else
      if j = 0 then a else s.testBit (j-1)

private theorem advance {p i x s : Nat} {a e : Bool}
    (hi : i < 18) (hx : x < 2^19) (hs : s < 2^18) (H : Mixed p a e s i x) :
    Mixed p a e s (i+1) (update p i x e) := by
  intro j hj
  by_cases eq : j = i
  · subst j
    rw [ite_eq_left (by omega : i < i+1), testBit_stripStep _ _ _ _ hs _ hi]
    have C : (control p i e).testBit x =
        (s.testBit i || if i+1 = 18 then e else s.testBit (i+1)) := by
      rw [ctrl_bit e hx, H (i+1) (by omega), ite_eq_right (by omega : ¬ i+1 < i),
        ite_eq_right (by omega : i+1 ≠ 0), Nat.add_sub_cancel]
      by_cases last : i = 17
      · subst i; rfl
      · rw [ite_eq_right last, ite_eq_right (by omega : i+1 ≠ 18), H (i+2) (by omega),
          ite_eq_right (by omega : ¬ i+2 < i), ite_eq_right (by omega : i+2 ≠ 0),show i+2-1 = i+1 by omega]
    unfold update Rule30Jen.rule
    rw [← C]
    have E := H i hj
    rw [ite_eq_right (Nat.lt_irrefl i)] at E
    split
    · rename_i h
      rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_true rfl, E,h]
    · rename_i h
      rw [E, Bool.eq_false_iff.mpr h, Bool.xor_false]
  · have ne := separate p (by omega : i < 19) hj (Ne.symm eq)
    have E : (update p i x e).testBit (slot p j) = x.testBit (slot p j) := by
      unfold update
      split
      · rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne ne, Bool.xor_false]
      · rfl
    simp only [E,H j hj,show j < i+1 ↔ j < i by omega]

private theorem sweep_spec {p s x : Nat} {a e : Bool}
    (hx : x < 2^19) (hs : s < 2^18) (H : Mixed p a e s 0 x) :
    ∀ i ≤ 17, ∃ y < 2^19, Mixed p a e s i y ∧
      ∀ m, (sweep p m i).testBit x = m.testBit y
  | 0, _ => ⟨x,hx,H,fun _ => rfl⟩
  | i+1, hi => by
    obtain ⟨y,hy,A,B⟩ := sweep_spec hx hs H i (by omega)
    have L : update p i y e < 2^19 := by
      unfold update
      split
      · exact xor_bound (slot_lt _ _) hy
      · exact hy
    refine ⟨_,L,advance (by omega) hy hs A,fun m => ?_⟩
    rw [sweep,B,gate_bit _ _ (by omega) hy]
    simp [update,control,show i ≠ 17 by omega]


/-- Mask m represents predicate P for every address encoding the strip at offset p. -/
def Holds (p m : Nat) (P : Nat → Prop) : Prop :=
  ∀ s < 2^18, ∀ x < 2^19, (∀ j < 18, x.testBit (slot p j) = s.testBit j) →
    (m.testBit x = true ↔ P s)

private theorem pre_spec {p m : Nat} {P : Nat → Prop} (M : Holds p m P) (a : Bool) :
    Holds (p+1) (pre p a m) (fun s => ∃ e, P (stripStep 18 a e s)) := by
  intro s hs x hx E
  let z := put (slot p 0) a x
  have hz : z < 2^19 := put_lt (slot_lt _ _) hx _
  have init : Mixed p a false s 0 z := by
    intro j hj
    dsimp [z]
    rw [put_bit]
    by_cases h : j = 0
    · subst j; simp
    · rw [ite_eq_right (Ne.symm (separate p (by decide : 0 < 19) hj (Ne.symm h))),
        ite_eq_right h, ← E (j-1) (by omega)]
      unfold slot
      rw [show p+1+(j-1) = p+j by omega]
  obtain ⟨y,hy,A,B⟩ := sweep_spec hz hs init 17 (by decide)
  have last (e : Bool) : (gate p 17 m e).testBit y = true ↔ P (stripStep 18 a e s) := by
    have mix : Mixed p a e s 17 y := by
      intro j hj
      rw [A j hj]
      split
      · rename_i h
        rw [testBit_stripStep _ _ _ _ hs _ (by omega), testBit_stripStep _ _ _ _ hs _ (by omega),
          ite_eq_right (by omega : j+1 ≠ 18), ite_eq_right (by omega : j+1 ≠ 18)]
      · rfl
    have U : update p 17 y e < 2^19 := by
      unfold update
      split
      · exact xor_bound (slot_lt _ _) hy
      · exact hy
    rw [gate_bit _ _ (by decide) hy]
    apply M _ (stripStep_lt _ _ _ _) _ U
    intro j hj
    exact (advance (by decide) hy hs mix j (by omega)).trans (ite_eq_left hj)
  unfold pre
  rw [force_bit _ _ _ _ (slot_lt _ _) hx, B, Nat.testBit_or, Bool.or_eq_true, last, last]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨e,h⟩
    cases e
    · exact Or.inl h
    · exact Or.inr h

/-- After n pairs the mask starts at slot `8+2*n` modulo 19. -/
theorem reach_spec (b : Bool) (n : Nat) : Holds (8+2*n) (reach b n) (Can 18 b n) := by
  induction n with
  | zero =>
    intro s _ x hx E
    have h : x.testBit 8 = s.testBit 0 := E 0 (by decide)
    cases b <;> simp [reach, Can, Nat.testBit_xor, ones_bit hx, stripe_bit (by decide : 8 < 19) hx,h]
  | succ n ih =>
    intro s hs x hx E
    rw [show 8+2*(n+1) = 8+2*n+1+1 by omega] at E
    rw [reach, pre_spec (pre_spec ih true) false s hs x hx E, Can]
    exact ⟨fun ⟨u,v,h⟩ => ⟨(u,v),h⟩,fun ⟨⟨u,v⟩,h⟩ => ⟨u,v,h⟩⟩


end Packed
open Packed

/-! ## Projection to a narrower strip -/

private theorem project_step {w v s : Nat} (le : w ≤ v) (hs : s < 2^v) (a e : Bool) :
    ∃ z, stripStep w a z (s % 2^w) = stripStep v a e s % 2^w := by
  refine ⟨if w = v then e else s.testBit w, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · rw [decide_eq_true hj, Bool.true_and,
      testBit_stripStep _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos w)) _ hj,
      testBit_stripStep _ _ _ _ hs _ (by omega)]
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hj,
      decide_eq_true (by omega : j-1 < w), Bool.true_and]
    by_cases last : j+1 = w
    · rw [ite_eq_left last, last]
    · rw [ite_eq_right last, ite_eq_right (by omega : j+1 ≠ v),
        decide_eq_true (by omega : j+1 < w), Bool.true_and]
  · rw [decide_eq_false hj, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stripStep_lt _ _ _ _)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

/-- A wider trajectory supplies legal outer inputs to every positive prefix. -/
theorem Can.project {w v s n : Nat} {b : Bool} (pos : 0 < w) (le : w ≤ v)
    (hs : s < 2^v) (H : Can v b n s) : Can w b n (s % 2^w) := by
  induction n generalizing s with
  | zero =>
    rw [Can, Nat.testBit_mod_two_pow, decide_eq_true pos, Bool.true_and]
    exact H
  | succ n ih =>
    obtain ⟨⟨u,z⟩,h⟩ := H
    obtain ⟨u',E⟩ := project_step le hs false u
    obtain ⟨z',F⟩ := project_step le (stripStep_lt v false u s) true z
    refine ⟨(u',z'),?_⟩
    change Can w b n (stripStep w true z' (stripStep w false u' (s % 2^w)))
    rw [E,F]
    exact ih (stripStep_lt _ _ _ _) h

/-- Extending an initial strip by white cells and projecting back transfers
any uniform horizon from a wider strip to a narrower one. -/
theorem Both.narrow {w v n : Nat} (pos : 0 < w) (le : w ≤ v) (H : Both v n) : Both w n := by
  intro s hs b
  have hv := Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  simpa only [Nat.mod_eq_of_lt hs] using Can.project pos le hv (H s hv b)

/-! ## A persistent obstruction at width 19 -/

private def images (s : Nat) : List Nat :=
  [pairStep 19 s (false,false), pairStep 19 s (false,true),
   pairStep 19 s (true,false), pairStep 19 s (true,true)]

private def front : Nat → List Nat
  | 0 => [6809]
  | n+1 => ((front n).flatMap images).eraseDups

private theorem next_mem {s n : Nat} (h : s ∈ front n) (u : Bool × Bool) :
    pairStep 19 s u ∈ front (n+1) := by
  rw [front, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨s,h,?_⟩
  rcases u with ⟨u,v⟩
  cases u <;> cases v <;> simp [images]

/-- At stages 8 through 11 all reachable states agree on the observed
bit within each stage. The twelfth image is contained in the eighth. -/
private theorem cycle_check :
    6809 ∈ front 8 ∧
    (front 12).all (fun s => decide (s ∈ front 8)) = true ∧
    ∀ i : Fin 4, (front (8+i.val)).all
      (fun s => decide (s.testBit 0 = !(i.val.testBit 0))) = true := by
  decide +kernel

private theorem cycle_step {s i : Nat} (h : s ∈ front (8+i%4)) (u : Bool × Bool) :
    pairStep 19 s u ∈ front (8+(i+1)%4) := by
  have A := next_mem h u
  by_cases last : i%4 = 3
  · rw [last] at A
    rw [show 8+(i+1)%4 = 8 by omega]
    exact of_decide_eq_true (List.all_eq_true.mp cycle_check.2.1 _ A)
  · rwa [show 8+(i+1)%4 = 8+i%4+1 by omega]

private theorem forced {s n : Nat} {b : Bool} (H : Can 19 b n s) (i : Nat)
    (h : s ∈ front (8+i%4)) : b = !((i+n).testBit 0) := by
  induction n generalizing i s with
  | zero =>
    have E := of_decide_eq_true (List.all_eq_true.mp (cycle_check.2.2
      ⟨i%4,by omega⟩) s h)
    rw [Can] at H
    change s.testBit 0 = !((i%4).testBit 0) at E
    rw [← H,E,Nat.testBit_zero,Nat.testBit_zero,show i%4%2 = (i+0)%2 by omega]
  | succ n ih =>
    obtain ⟨u,H⟩ := H
    rw [show i+n.succ = i+1+n by omega]
    exact ih H _ (cycle_step h u)

/-- At width 19, starting at strip 6809, the first bit is black after
every even number of pairs and white after every odd number, for all inputs. -/
theorem width19_forced (n : Nat) (b : Bool) (H : Can 19 b n 6809) :
    b = !(n.testBit 0) := by
  simpa only [Nat.zero_add] using forced H 0 cycle_check.1

/-- The same initial pattern, extended by white cells, forces the same
colour at every fixed horizon for all widths at least 19. -/
theorem wide_forced {w : Nat} (hw : 19 ≤ w) (n : Nat) (b : Bool) (H : Can w b n 6809) :
    b = !(n.testBit 0) := by
  have hs : 6809 < 2^w := Nat.lt_of_lt_of_le (by decide : 6809 < 2^19)
    (Nat.pow_le_pow_right (by decide) hw)
  exact width19_forced n b (Can.project (by decide) hw hs H)

/-! ## The sharp width and time bounds -/

namespace Packed

/- At 72 pairs the offset is zero. At 71 it is 17, so address
436963 encodes the exceptional strip 174991 in cyclic order. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem white_full : reach false 72 = ones := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem black_check :
    reach true 72 = ones ∧ (reach true 71).testBit 436963 = false := by decide +kernel

/-- The mask covers both colours at the first universal horizon. -/
theorem full72 : Both 18 72 := by
  intro s hs b
  have hx : s < 2^19 := by omega
  have h : ∀ j < 18, s.testBit (slot (8+2*72) j) = s.testBit j := by
    intro j hj
    unfold slot
    rw [show (8+2*72+j)%19 = j by omega]
  apply (reach_spec b 72 s hs s hx h).mp
  have E : reach b 72 = ones := by
    cases b
    · exact white_full
    · exact black_check.1
  rw [E,ones_bit hx]

/-- At 71 pairs the strip 174991 cannot end with a black first cell. -/
theorem missing71 : ¬ Can 18 true 71 174991 := by
  have E : ∀ j : Fin 18, Nat.testBit 436963 (slot (8+2*71) j.val) =
      Nat.testBit 174991 j.val := by decide
  intro h
  have H := (reach_spec true 71 174991 (by decide) 436963 (by decide)
    (fun j hj => E ⟨j,hj⟩)).mpr h
  rw [black_check.2] at H
  contradiction

end Packed

/-- At width 18 both first-cell colours are reachable from every initial
strip exactly at horizons of at least 72 white-black pairs. -/
theorem width18_iff (n : Nat) : Both 18 n ↔ 72 ≤ n := by
  constructor
  · intro H
    by_cases h : 72 ≤ n
    · exact h
    · exact False.elim (missing71 (H.later (by omega : n ≤ 71) 174991 (by decide) true))
  · exact fun h => full72.later h

private theorem positive_of_both {w n : Nat} (h : Both w n) : 0 < w := by
  cases w with
  | succ w => omega
  | zero =>
    have H := h 0 (by decide) true
    clear h
    induction n with
    | zero => rw [Can] at H; contradiction
    | succ n ih =>
      obtain ⟨u,U⟩ := H
      have E : pairStep 0 0 u = 0 := by
        have B : pairStep 0 0 u < 1 := stripStep_lt 0 _ _ _
        omega
      rw [E] at U
      exact ih U

/-- Widths 1 through 18 have a common horizon of 72 pairs. At every
larger width there is an obstruction at every horizon. -/
theorem both_iff_of_late (w n : Nat) (hn : 72 ≤ n) :
    Both w n ↔ 1 ≤ w ∧ w ≤ 18 := by
  constructor
  · intro H
    refine ⟨positive_of_both H,?_⟩
    by_cases h : 19 ≤ w
    · have h19 := Both.narrow (by decide) h H
      have E := width19_forced n _ (h19 6809 (by decide) (n.testBit 0))
      cases hbit : n.testBit 0 <;> rw [hbit] at E <;> contradiction
    · omega
  · rintro ⟨pos,le⟩
    exact Both.narrow pos le ((width18_iff n).mpr hn)

/-- Starting with a known strip, arbitrary boundary inputs can realize
either observed colour at every sufficiently late white phase precisely
for the positive widths at most 18. -/
theorem ambiguity_iff (w : Nat) :
    (∃ N, ∀ n ≥ N, Both w n) ↔ 1 ≤ w ∧ w ≤ 18 := by
  constructor
  · rintro ⟨N,H⟩
    exact (both_iff_of_late w (max N 72) (by omega)).mp (H _ (by omega))
  · exact fun h => ⟨72,fun n hn => (both_iff_of_late w n hn).mpr h⟩

end Ruliology.CellularAutomata.Rule30FreeStripAmbiguity
