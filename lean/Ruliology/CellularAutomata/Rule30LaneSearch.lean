module

public import Ruliology.CellularAutomata.Rule30CenterLayer
public import Ruliology.CellularAutomata.Rule30FastImage

/-!
# Diagonals outside a black diagonal that close again after fewer than 36 lanes

Let a left-moving diagonal of a Rule 30 history be black, and let the next diagonal to the west read the
word `d`. Then `d` determines all diagonals farther out: `lane d k` is the one `k` places out,
`lane d 0` is the black one and `lane d 1` is `d`. If two neighbouring columns repeat after `p` ticks,
the black diagonal comes back `p` lanes farther out, `p` ticks later: `lane d p` is black and
`lane d (p+1)` is `d` from the letter `p` on. The same holds for every multiple of `p`.

* `lane_of_two`: if `d` has the period one or two, no lane from the fifth on is black, so the lanes
  never close.
* `closing`: if the lanes close after `p < 36` lanes, then `p = 14` or `p = 28`, and after 120 letters
  `d` reads black, black, black, white again and again.

`closing` needs a search for each `p` from 18 to 35. The word `d` is read through a window of
`q = p/2+1` letters, which decides whether lane `p` is black at a tick. A number with `2^q` bits has one
bit for every window. Shifts of such numbers find the windows that can stand between `8 q` black cells
on either side (`past`, `ahead`). The few windows that are left go on letter by letter (`search`). Then
nothing is left, except for `p = 28` the four shifts of black, black, black, white.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LaneSearch

open Rule30CenterLayer (exists_bits)
open Rule30FastImage (bm testBit_bm shl_mem shr_mem)
open Rule30RunEnvelopes (checkMask checkMask_spec)

/-- The diagonal `k` places outside a black left-moving diagonal, if the first one reads `d`. -/
def lane (d : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | 1, t => d t
  | k+2, t => xor (lane d k (t+1)) (lane d k t || lane d (k+1) t)

/-- Lane `k` at the tick `t` reads the letters `t, …, t + (k+1)/2 - 1`. -/
theorem lane_congr {d d' : Nat → Bool} : ∀ k t u, (∀ i, i < (k+1)/2 → d (t+i) = d' (u+i)) →
    lane d k t = lane d' k u
  | 0, _, _, _ => rfl
  | 1, _, _, h => h 0 (by omega)
  | k+2, t, u, h => by
    rw [lane, lane, lane_congr k (t+1) (u+1) fun i hi => by
        rw [Nat.add_right_comm, Nat.add_right_comm u]; exact h (i+1) (by omega),
      lane_congr k t u fun i hi => h i (by omega), lane_congr (k+1) t u fun i hi => h i (by omega)]

/-- The lanes of a word that begins `s` letters later. -/
private theorem lane_add (d : Nat → Bool) (s k t : Nat) :
    lane (fun i => d (s+i)) k t = lane d k (s+t) :=
  lane_congr _ _ _ fun i _ => by rw [Nat.add_assoc]

/-- If the first lane has the period one or two, no lane from the fifth on is black. -/
theorem lane_of_two {d : Nat → Bool} {T : Nat} (b : ∀ t, T ≤ t → d (t+2) = d t) :
    ∀ k t, T ≤ t → lane d (k+5) t = false := by
  have l3 (t : Nat) : lane d 3 t = xor (d (t+1)) (d t) := by simp [lane]
  have l4 (t : Nat) : lane d 4 t = xor (d (t+1)) (d t) := by simp [lane]
  have turn (t : Nat) (ht : T ≤ t) : xor (d (t+1+1)) (d (t+1)) = xor (d (t+1)) (d t) := by
    rw [b t ht, Bool.xor_comm]
  have l5 (t : Nat) (ht : T ≤ t) : lane d 5 t = false := by rw [lane, l3, l3, l4, turn t ht]; simp
  have l6 (t : Nat) (ht : T ≤ t) : lane d 6 t = false := by rw [lane, l4, l4, l5 t ht, turn t ht]; simp
  intro k
  suffices h : ∀ t, T ≤ t → lane d (k+5) t = false ∧ lane d (k+6) t = false from fun t ht => (h t ht).1
  induction k with
  | zero => exact fun t ht => ⟨l5 t ht, l6 t ht⟩
  | succ k ih =>
    refine fun t ht => ⟨(ih t ht).2, ?_⟩
    rw [lane, (ih (t+1) (by omega)).1, (ih t ht).1, (ih t ht).2]; rfl

/-! ### Many words in one number -/

/-- Lanes `k+1` and `k+2` of all words packed in `x`. Letter `i` of word `r` is bit `i*w+r`. -/
private def rows (w x : Nat) : Nat → Nat × Nat
  | 0 => (x, 0)
  | k+1 => ((rows w x k).2, (rows w x k).1 >>> w ^^^ ((rows w x k).1 ||| (rows w x k).2))

private theorem rows_ok (w x r k : Nat) : ∀ i,
    (rows w x k).1.testBit (i*w+r) = lane (fun j => x.testBit (j*w+r)) (k+1) i ∧
    (rows w x k).2.testBit (i*w+r) = lane (fun j => x.testBit (j*w+r)) (k+2) i := by
  induction k with
  | zero => intro i; simp [rows, lane]
  | succ k ih =>
    intro i
    refine ⟨(ih i).2, ?_⟩
    rw [rows, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
      show w+(i*w+r) = (i+1)*w+r by rw [Nat.succ_mul]; omega, (ih _).1, (ih i).1, (ih i).2, ← lane]

/-- The numbers of a list, each in a field of `w` bits. -/
private def pack (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => x % 2^w ||| pack w l <<< w

private theorem pack_ok {w r : Nat} (hr : r < w) : ∀ {l : List Nat} {j x : Nat}, l[j]? = some x →
    (pack w l).testBit (j*w+r) = x.testBit r
  | y :: l, 0, x, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    rw [pack, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, e]
    simp [hr, show ¬ w ≤ r by omega]
  | y :: l, j+1, x, e => by
    have g : (j+1)*w+r = w+(j*w+r) := by rw [Nat.succ_mul]; omega
    rw [pack, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, g,
      Nat.add_sub_cancel_left,
      pack_ok hr (by simpa using e), decide_eq_false (by omega), decide_eq_true (by omega)]
    rfl

/-! ### One bit for every window -/

/-- The window of `q` letters at the tick `t`, letter `j` in the place `j % q`. -/
private def place (d : Nat → Bool) (q : Nat) : Nat → Nat → Bool
  | 0, r => d r
  | t+1, r => if r = t%q then d (t+q) else place d q t r

private theorem place_mod (d : Nat → Bool) (q : Nat) : ∀ t j, j < q → place d q t ((t+j)%q) = d (t+j)
  | 0, j, hj => by rw [place, Nat.zero_add, Nat.mod_eq_of_lt hj]
  | t+1, j, hj => by
    by_cases l : j+1 = q
    · rw [place, show t+1+j = t+q by omega, Nat.add_mod_right, ite_eq_left rfl]
    · rw [place, show t+1+j = t+(j+1) by omega, ite_eq_right, place_mod d q t (j+1) (by omega)]
      intro c
      have := Nat.sub_mod_eq_zero_of_mod_eq c
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)] at this
      omega

/-- Lanes `p` and `p+1`: bit `i*2^q+w` is their colour at a tick `t` with `t % q = i` and the window
`w`. -/
private def table (p q : Nat) : Nat × Nat :=
  rows (2^q) (pack (2^q) ((List.range (2*q)).map fun j => bm (j%q) q)) (p-1)

private theorem table_ok {p q t w : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q) (hw : w < 2^q)
    (e : ∀ j, j < q → w.testBit ((t+j)%q) = d (t+j)) :
    (table p q).1.testBit (t%q*2^q+w) = lane d p t ∧
        (table p q).2.testBit (t%q*2^q+w) = lane d (p+1) t := by
  obtain ⟨p, rfl⟩ : ∃ k, p = k+1 := ⟨p-1, by omega⟩
  have m := Nat.mod_lt t (show 0 < q by omega)
  have same (k : Nat) (hk : (k+1)/2 ≤ q) : lane (fun j => (pack (2^q) ((List.range (2*q)).map fun j =>
      bm (j%q) q)).testBit (j*2^q+w)) k (t%q) = lane d k t := by
    refine lane_congr _ _ _ fun j hj => ?_
    have a : ((List.range (2*q)).map fun j => bm (j%q) q)[t%q+j]? = some (bm ((t%q+j)%q) q) := by
      rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
    rw [pack_ok hw a, testBit_bm, Nat.mod_add_mod, e j (by omega), decide_eq_true hw, Bool.true_and]
  have r := rows_ok (2^q) (pack (2^q) ((List.range (2*q)).map fun j => bm (j%q) q)) w p (t%q)
  rw [table, Nat.add_sub_cancel, r.1, r.2, same _ (by omega), same _ (by omega)]
  exact ⟨rfl, rfl⟩

/-- Letter `i` may have been anything: the windows that differ from one in `x` at most there. -/
private def join (q i x : Nat) : Nat := x ||| (x &&& bm i q) >>> 2^i ||| x <<< 2^i &&& bm i q

private theorem join_ok {q i x v w : Nat} (hv : v < 2^q) (hw : w < 2^q)
    (e : ∀ j, j < q → j ≠ i → v.testBit j = w.testBit j) (h : x.testBit w = true) :
    (join q i x).testBit v = true := by
  have e' : ∀ j, j ≠ i → v.testBit j = w.testBit j := fun j hj => by
    by_cases c : j < q
    · exact e j c hj
    · have m := Nat.pow_le_pow_right (n := 2) (by omega) (show q ≤ j by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  by_cases s : v.testBit i = w.testBit i
  · rw [show v = w from Nat.eq_of_testBit_eq fun j => by
      by_cases c : j = i
      · rw [c, s]
      · exact e' j c]
    simp [join, h]
  · have f : w ^^^ 2^i = v := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases c : j = i
      · rw [c, decide_eq_true rfl, Bool.xor_true, Bool.eq_not_of_ne s]
      · rw [e' j c, decide_eq_false (Ne.symm c), Bool.xor_false]
    cases b : w.testBit i
    · have g := shl_mem i b h
      rw [b, Bool.not_eq_false] at s
      rw [f] at g; simp [join, g, testBit_bm, hv, s]
    · have g := shr_mem (A := x &&& bm i q) i b (by simp [testBit_bm, h, hw, b])
      rw [f] at g; simp only [join, Nat.testBit_or, g, Bool.or_true, Bool.true_or]

/-- The windows that can stand at the tick `t` if lane `p` has been black for `t` ticks. -/
private def past (b q : Nat) : Nat → Nat
  | 0 => 2^2^q-1
  | t+1 => join q (t%q) (past b q t) &&& b >>> ((t+1)%q*2^q)

private theorem past_ok {p q : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q)
    (b : ∀ t, lane d p t = true) :
    ∀ t w, w < 2^q → (∀ r, r < q → w.testBit r = place d q t r) →
        (past (table p q).1 q t).testBit w = true
  | 0, w, hw, _ => by rw [past, Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  | t+1, w, hw, e => by
    obtain ⟨v, hv, f⟩ := exists_bits (place d q t) q
    have m (s : Nat) := Nat.mod_lt s (show 0 < q by omega)
    rw [past, Nat.testBit_and, Nat.testBit_shiftRight, join_ok hw hv (fun j hj ne => by
        rw [e j hj, f j hj, place, ite_eq_right ne]) (past_ok hp hq b t v hv f),
      (table_ok hp hq hw fun j hj => by rw [e _ (m _), place_mod d q (t+1) j hj]).1, b]
    rfl

/-- The windows that can stand at the tick `t` if lane `p` is black for `n` ticks from there on. -/
private def ahead (b q : Nat) : Nat → Nat → Nat
  | 0, _ => 2^2^q-1
  | n+1, t => join q (t%q) (ahead b q n (t+1)) &&& b >>> (t%q*2^q)

private theorem ahead_ok {p q : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q)
    (b : ∀ t, lane d p t = true) :
    ∀ n t w, w < 2^q → (∀ r, r < q → w.testBit r = place d q t r) →
        (ahead (table p q).1 q n t).testBit w = true
  | 0, t, w, hw, _ => by rw [ahead, Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  | n+1, t, w, hw, e => by
    obtain ⟨v, hv, f⟩ := exists_bits (place d q (t+1)) q
    have m (s : Nat) := Nat.mod_lt s (show 0 < q by omega)
    rw [ahead, Nat.testBit_and, Nat.testBit_shiftRight, join_ok hw hv (fun j hj ne => by
        rw [e j hj, f j hj, place, ite_eq_right ne]) (ahead_ok hp hq b n (t+1) v hv f),
      (table_ok hp hq hw fun j hj => by rw [e _ (m _), place_mod d q t j hj]).1, b]
    rfl

/-- The windows with many black cells of lane `p` on both sides, letter `j` in the place `j`. -/
private def both (p q : Nat) : Nat := past (table p q).1 q (q*8) &&& ahead (table p q).1 q (q*8) 0

private theorem both_ok {p q : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q)
    (b : ∀ t, lane d p t = true)
    {t w : Nat} (ht : q*8 ≤ t) (hw : w < 2^q) (e : ∀ j, j < q → w.testBit j = d (t+j)) :
    (both p q).testBit w = true := by
  have b' (s t : Nat) : lane (fun i => d (s+i)) p t = true := by rw [lane_add, b]
  rw [both, Nat.testBit_and, past_ok hp hq (b' (t-q*8)) _ w hw fun r hr => ?_,
    ahead_ok hp hq (b' t) _ 0 w hw fun r hr => e r hr]
  · rfl
  · have := place_mod (fun i => d (t-q*8+i)) q (q*8) r hr
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at this
    rw [this, e r hr]; congr 1; omega

/-! ### The windows that are left, letter by letter -/

/-- Words `u` of `l` letters go on for `n` letters. Each window of `q` letters is in the table `b`, and
from the letter `p` on the word is lane `p+1`, `p` letters later. The words that do so to the end are
`good`. -/
private def search (good : Nat → Bool) (b c p q : Nat) : Nat → Nat → Nat → Bool
  | 0, _, u => good u
  | n+1, l, u => [u, 2^l+u].all fun v => !(b.testBit (v >>> (l+1-q)) &&
      (decide (l < p) || c.testBit ((v >>> (l-p)) % 2^q) == v.testBit l)) ||
          search good b c p q n (l+1) v

private theorem search_ok {good : Nat → Bool} {p q : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q)
    (qp : q ≤ p)
    (b : ∀ t w, w < 2^q → (∀ j, j < q → w.testBit j = d (t+j)) → (both p q).testBit w = true)
    (f : ∀ t, lane d (p+1) t = d (t+p)) : ∀ n l u, q ≤ l → u < 2^l → (∀ i, i < l → u.testBit i = d i) →
    search good (both p q) ((table p q).2 % 2^2^q) p q n l u = true → ∃ v, good v = true ∧ ∀ i, i < l+n →
        v.testBit i = d i
  | 0, _, u, _, _, e, h => ⟨u, h, e⟩
  | n+1, l, u, hl, hu, e, h => by
    obtain ⟨v, hv, lv, ev⟩ : ∃ v ∈ [u, 2^l+u], v < 2^(l+1) ∧ ∀ i, i < l+1 → v.testBit i = d i := by
      cases s : d l with
      | false =>
        refine ⟨u, by simp, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
        by_cases g : i = l
        · rw [g, s, Nat.testBit_lt_two_pow hu]
        · exact e i (by omega)
      | true =>
        refine ⟨2^l+u, by simp, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
        by_cases g : i = l
        · rw [g, s, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu]; rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega)]; exact e i (by omega)
    have := List.all_eq_true.1 h v hv
    rw [b (l+1-q) _ (by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          show q+(l+1-q) = l+1 by omega]; exact lv)
      (fun j hj => by rw [Nat.testBit_shiftRight]; exact ev _ (by omega)), Bool.true_and] at this
    have back : (decide (l < p) ||
      ((table p q).2 % 2^2^q).testBit ((v >>> (l-p)) % 2^q) == v.testBit l) = true := by
      by_cases s : l < p
      · simp [s]
      · have := (table_ok (d := fun i => d (l-p+i)) hp hq (t := 0) (w := (v >>> (l-p)) % 2^q)
          (Nat.mod_lt _ (Nat.two_pow_pos q)) fun j hj => by
            rw [Nat.zero_add, Nat.mod_eq_of_lt hj, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
              decide_eq_true hj, ev _ (by omega)]; rfl).2
        rw [Nat.zero_mod, Nat.zero_mul, Nat.zero_add, lane_add, f, show l-p+0+p = l by omega] at this
        rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos q)), this,
          ev l (by omega)]; simp
    rw [back] at this
    obtain ⟨w, g, ew⟩ := search_ok hp hq qp b f n (l+1) v (by omega) lv ev this
    exact ⟨w, g, fun i hi => ew i (by omega)⟩

/-- Every word of `q+n` letters that is left for `p` is `good`, for the windows of `q = p/2+1` letters.
-/
private def settled (p n : Nat) (good : Nat → Bool) : Bool :=
  checkMask (search good (both p (p/2+1)) ((table p (p/2+1)).2 % 2^2^(p/2+1)) p (p/2+1) n (p/2+1))
    (p/2+1) 0 (both p (p/2+1))

private theorem settled_ok {p n : Nat} {good : Nat → Bool} (h : settled p n good = true) (hp : 1 < p)
    {d : Nat → Bool} (b : ∀ t, lane d p t = true ∧ lane d (p+1) t = d (t+p)) (s : Nat)
        (hs : (p/2+1)*8 ≤ s) :
    ∃ u, good u = true ∧ ∀ i, i < p/2+1+n → u.testBit i = d (s+i) := by
  have b' (t w : Nat) (hw : w < 2^(p/2+1)) (e : ∀ j, j < p/2+1 → w.testBit j = d (s+(t+j))) :
      (both p (p/2+1)).testBit w = true :=
    both_ok (by omega) (by omega) (fun t => (b t).1) (t := s+t) (by omega) hw fun j hj => by
        rw [e j hj, Nat.add_assoc]
  obtain ⟨w, hw, e⟩ := exists_bits (fun i => d (s+i)) (p/2+1)
  exact search_ok (d := fun i => d (s+i)) (by omega) (by omega) (by omega) b'
    (fun t => by rw [lane_add, (b _).2, Nat.add_assoc])
    n _ w (by omega) hw e (by
      have := checkMask_spec _ _ _ _ h w hw (b' 0 w hw fun j hj => by rw [e j hj, Nat.zero_add])
      rwa [Nat.zero_add] at this)

/-- No word is left for these `p`. Each is checked on its own, which keeps the memory low. -/
private theorem dead {p : Nat} (lt : p < 36) (ge : 18 ≤ p) (ne : p ≠ 28) :
    settled p 36 (fun _ => false) = true := by
  rcases (show p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨
      p = 27 ∨ p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> decide +kernel

private theorem left28 : settled 28 36 (fun u => (List.range 4).any fun r => (List.range 5).all fun i =>
    u.testBit i == decide ((i+r)%4 ≠ 0)) = true := by decide +kernel

/-- If the lanes close after `p < 36` lanes and after every multiple of `p`, then `p = 14` or `p = 28`,
and after 120 letters the first lane reads black, black, black, white again and again. -/
theorem closing {d : Nat → Bool} {p : Nat} (hp : 0 < p) (lt : p < 36)
    (e : ∀ k t, lane d (k*p) t = true ∧ lane d (k*p+1) t = d (t+k*p)) :
    (p = 14 ∨ p = 28) ∧ ∃ r, ∀ t, 120 ≤ t → d t = decide ((t+r)%4 ≠ 0) := by
  have c : p = 14 ∨ p = 28 := Decidable.byContradiction fun c => by
    have : ∀ p, p < 36 → 0 < p → ¬ (p = 14 ∨ p = 28) → ∃ k, k < 19 ∧ 18 ≤ k*p ∧ k*p < 36 ∧
      k*p ≠ 28 := by
      decide +kernel
    obtain ⟨k, -, x, y, z⟩ := this p lt hp c
    obtain ⟨u, g, -⟩ := settled_ok (dead y x z) (by omega) (e k) _ (Nat.le_refl _)
    simp at g
  refine ⟨c, ?_⟩
  have e28 : ∀ t, lane d 28 t = true ∧ lane d 29 t = d (t+28) := by
    rcases c with rfl | rfl
    · exact e 2
    · exact e 1
  have near (s : Nat) : ∃ r, ∀ i, i < 5 → d (s+120+i) = decide ((i+r)%4 ≠ 0) := by
    obtain ⟨u, g, f⟩ := settled_ok left28 (by omega) e28 (s+120) (by omega)
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at g
    obtain ⟨r, -, g⟩ := g
    exact ⟨r, fun i hi => by rw [← g i hi, f i (by omega)]⟩
  obtain ⟨r, h⟩ := near 0
  have all : ∀ s i, i < 5 → d (s+120+i) = decide ((s+i+r)%4 ≠ 0) := fun s => by
    induction s with
    | zero => simpa using h
    | succ s ih =>
      obtain ⟨r', h'⟩ := near (s+1)
      have same : ∀ a, a < 4 → ∀ b, b < 4 → (∀ i, i < 4 →
          decide ((i+a)%4 ≠ 0) = decide ((i+b)%4 ≠ 0)) → a = b := by decide +kernel
      have := same (r'%4) (by omega) ((s+1+r)%4) (by omega) fun i hi => by
        have a := h' i (by omega)
        rw [show s+1+120+i = s+120+(i+1) by omega, ih (i+1) (by omega)] at a
        rw [Nat.add_mod_mod, Nat.add_mod_mod, ← a]
        congr 2; omega
      intro i hi
      rw [h' i hi]
      congr 2; omega
  refine ⟨r, fun t ht => ?_⟩
  have := all (t-120) 0 (by omega)
  rwa [show t-120+120+0 = t by omega, show (t-120+0+r)%4 = (t+r)%4 by omega] at this

end Ruliology.CellularAutomata.Rule30LaneSearch
