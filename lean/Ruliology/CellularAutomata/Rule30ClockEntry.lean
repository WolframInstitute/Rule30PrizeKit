module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Rule 30 and a last error on the first tick of a periodic column

On each of four travelling backgrounds there is a full-line orbit with one
western error at the onset of the center clock and perfect agreement thereafter.
The first spatial discrepancy follows an exact itinerary forever. The proof
checks finite inverse scans and then passes to a limit of initial conditions.

For the singleton with any proposed center period, arbitrarily long runs of
successful lag comparisons to the west are equivalent to a last western error
in a two-sided limit of late singleton windows. A finite backward extension
test yields quantitative gap bounds. Only this last implication requires
certificate hypotheses. No period of the center is excluded here.

Trevor Cappallo and OpenAI Codex. The eight-site front and the compactness
argument in Rule30EtherThreeSharpSlope inspired the construction.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ClockEntry

open Rule30Jen

abbrev Row := Int → Bool

def step (x : Row) (i : Int) := rule (x (i-1)) (x i) (x (i+1))

abbrev run (x : Row) (n : Nat) : Row := Rule30Realization.evol x n

private theorem run_from_step (x : Row) (n : Nat) : run x (n+1) = run (step x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (run x (n+1)) = step (run (step x) n)
    rw [ih]

private theorem cancel (a b c : Bool) : rule (rule a b c) b c = a := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ### A finite certificate for an inverse step -/

def readRow (x : Row) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x i :: readRow x (i+1) n

private theorem index_read (x : Row) (i : Int) (n j : Nat) (hj : j < n) :
    (readRow x i n)[j]? = some (x (i+j)) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [readRow]
    | succ j =>
      rw [readRow, List.getElem?_cons_succ, ih _ _ (by omega)]
      congr 2
      omega

private theorem combine (x : Row) (i : Int) (n k : Nat) :
    readRow x i (n+k) = readRow x i n ++ readRow x (i+n) k := by
  induction n generalizing i with
  | zero => simp [readRow]
  | succ n ih =>
    rw [Nat.succ_add, readRow, readRow, ih, List.cons_append]
    rw [show i+1+↑n = i+↑(n+1 : Nat) by omega]

private theorem take_read (x : Row) (i : Int) (n l : Nat) (h : l ≤ n) :
    (readRow x i n).take l = readRow x i l := by
  induction l generalizing i n with
  | zero => simp [readRow]
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n => simp [readRow, ih (i+1) n (by omega)]

private theorem read_congr {x y : Row} {i : Int} {n : Nat}
    (h : ∀ j : Int, i ≤ j → j < i+n → x j = y j) :
    readRow x i n = readRow y i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [readRow, readRow, h i (by omega) (by omega), ih (i := i+1) (by
      intro j hj hj'
      exact h j (by omega) (by omega))]

def scan (a b : Bool) : List Bool → List Bool
  | [] => [a,b]
  | c :: cs =>
    let r := scan a b cs
    rule c (r.headD false) (r.tail.headD false) :: r

private theorem scan_correct (x : Row) (i : Int) (n : Nat) :
    scan (x (i+n)) (x (i+n+1)) (readRow (step x) (i+1) n) = readRow x i (n+2) := by
  induction n generalizing i with
  | zero => simp [readRow, scan]
  | succ n ih =>
    rw [readRow, scan, show i+↑(n+1 : Nat) = i+1+n by omega, ih]
    simp [readRow, step, cancel]

/-- A row class given by a left half and a finite word at its first discrepancy. -/
def Fits (x y : Row) (v : List Bool) :=
  (∀ i : Int, i < 0 → x i = y i) ∧ readRow x 0 v.length = v

/-- At an offset strictly inside the jump, the site matches and its west neighbor differs. -/
def Inside (x y : Row) (d : Nat) :=
  ∃ j : Nat, 0 < j ∧ j < d ∧ x j = y j ∧ x (↑j-1) ≠ y (↑j-1)

def test (y z : Row) (v w : List Bool) (d : Nat) (a b : Bool) : Bool :=
  let r := scan a b (readRow z (-↑d-1) (d+1) ++ w)
  (r.take (2+v.length) == [y (-2),y (-1)] ++ v) &&
    (List.range d).any fun j => decide (0 < j) &&
      (r[j+2]? == some (y j)) && (r[j+1]? != some (y (↑j-1)))

private theorem force {x u y z : Row} {v w : List Bool} {d : Nat}
    (e : ∀ i, step x i = u (i-d)) (f : ∀ i, step y i = z (i-d))
    (child : Fits u z w) (size : v.length ≤ d+1+w.length)
    (ok : ∀ a b, test y z v w d a b = true) :
    Fits x y v ∧ Inside x y d := by
  let n := d+1+w.length
  have r : readRow (step x) (-2+1) n = readRow z (-↑d-1) (d+1) ++ w := by
    have shift (i : Int) (k : Nat) : readRow (step x) i k = readRow u (i-d) k := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih =>
        rw [readRow, readRow, e, ih, show i+1-d = i-d+1 by omega]
    rw [shift, show (-2 : Int)+1-d = -↑d-1 by omega, combine,
      show -↑d-1+↑(d+1 : Nat) = (0 : Int) by omega, child.2]
    rw [read_congr (x := u) (y := z) (by
      intro j hj hj'
      exact child.1 j (by omega))]
  have h := ok (x (-2+n)) (x (-2+n+1))
  unfold test at h
  rw [← r, scan_correct] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨pre,j,hj,⟨hpos,eq⟩,ne⟩ := h
  rw [take_read _ _ _ _ (by unfold n; omega), combine] at pre
  have bits : x (-2) = y (-2) ∧ x (-1) = y (-1) ∧ readRow x 0 v.length = v := by
    simpa only [show (-2 : Int)+↑(2 : Nat) = 0 by decide, readRow,
      show (-2 : Int)+1 = -1 by decide, List.cons_append, List.nil_append,
      List.cons.injEq] using pre
  have west (k : Nat) : x (-2-k) = y (-2-k) ∧ x (-1-k) = y (-1-k) := by
    induction k with
    | zero => simpa using And.intro bits.1 bits.2.1
    | succ k ih =>
      let i : Int := -2-k
      have he : step x i = step y i := (e i).trans ((child.1 _ (by unfold i; omega)).trans (f i).symm)
      unfold step at he
      have h0 : x i = y i := ih.1
      have h1 : x (i+1) = y (i+1) := by rw [show i+1 = -1-↑k by unfold i; omega]; exact ih.2
      rw [h0,h1] at he
      have hz := congrArg (fun b => rule b (y i) (y (i+1))) he
      simp only [cancel] at hz
      rw [show (-2 : Int)-↑(k+1 : Nat) = i-1 by unfold i; omega,
          show (-1 : Int)-↑(k+1 : Nat) = i by unfold i; omega]
      exact ⟨hz,h0⟩
  refine ⟨⟨fun i hi => ?_, bits.2.2⟩, j, hpos, hj, ?_, ?_⟩
  · simpa only [show (-1 : Int)-↑(-1-i).toNat = i by omega] using (west (-1-i).toNat).2
  · rw [index_read _ _ _ _ (by unfold n; omega), show (-2 : Int)+↑(j+2 : Nat) = j by omega] at eq
    exact Option.some.inj eq
  · rw [index_read _ _ _ _ (by unfold n; omega), show (-2 : Int)+↑(j+1 : Nat) = ↑j-1 by omega] at ne
    exact fun h => ne (congrArg some h)

/-! ### From a finite inverse scan to an infinite itinerary -/

private def back (u : Row) (B i : Int) : Bool :=
  if i < B then rule (u (i+1)) (back u B (i+1)) (back u B (i+2)) else false
termination_by (B-i).toNat
decreasing_by all_goals omega

private def White (x : Row) := ∃ B : Int, ∀ i, B ≤ i → x i = false

private theorem parent {u : Row} (h : White u) (d : Nat) :
    ∃ x, White x ∧ ∀ i, step x i = u (i-d) := by
  obtain ⟨B,hB⟩ := h
  let z : Row := fun i => u (i-d)
  let b := B + d
  have endBit (i : Int) (hi : b ≤ i) : back z b i = false := by
    rw [back, ite_eq_right (by omega)]
  refine ⟨back z b, ⟨b,endBit⟩, fun i => ?_⟩
  unfold step
  by_cases hi : i-1 < b
  · rw [back, ite_eq_left hi, show i-1+1=i by omega, show i-1+2=i+1 by omega, cancel]
  · rw [endBit _ (by omega),endBit _ (by omega),endBit _ (by omega),hB _ (by unfold b at hi; omega)]
    rfl

private theorem terminal (y : Row) (v : List Bool) : ∃ x, White x ∧ Fits x y v := by
  let x : Row := fun i => if i < 0 then y i else v[i.toNat]?.getD false
  refine ⟨x, ⟨v.length, fun i hi => ?_⟩, (by intro i hi; simp [x,hi]), ?_⟩
  · simp [x, show ¬i < 0 by omega, List.getElem?_eq_none (show v.length ≤ i.toNat by omega)]
  · have len (i : Int) (n : Nat) : (readRow x i n).length = n := by
      induction n generalizing i <;> simp_all [readRow]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < v.length
    · rw [index_read _ _ _ _ hj]
      simp [x,List.getElem?_eq_getElem hj]; omega
    · rw [List.getElem?_eq_none (by rw [len]; omega), List.getElem?_eq_none (by omega)]

/-- A certificate may use any index type. Each state gives the current background,
the next state, the jump of the first error and a finite prefix at that error. -/
structure Schedule (α : Type) where
  sky : α → Row
  next : α → α
  jump : α → Nat
  word : α → List Bool

namespace Schedule

variable {α : Type} (s : Schedule α)

def position (a : α) : Nat → Nat
  | 0 => 0
  | t+1 => s.jump a + position (s.next a) t

def Valid : Prop :=
  ∀ a, let b := s.next a
       let d := s.jump a
       (∀ i, step (s.sky a) i = s.sky b (i-d)) ∧
       (s.word a)[0]? = some (!(s.sky a 0)) ∧
       (s.word a).length ≤ d+1+(s.word b).length ∧
       ∀ x y, test (s.sky a) (s.sky b) (s.word a) (s.word b) d x y = true

/-- Exactly the first site of disagreement, with no condition farther east. -/
def Front (x y : Row) (k : Nat) :=
  (∀ i : Int, i < k → x i = y i) ∧ x k ≠ y k

private theorem front_of_fits (valid : s.Valid) {a : α} {x : Row}
    (h : Fits x (s.sky a) (s.word a)) : Front x (s.sky a) 0 := by
  have hh := (valid a).2.1
  have pos : 0 < (s.word a).length := by
    apply Classical.byContradiction
    intro h'
    rw [List.getElem?_eq_none (by omega)] at hh
    contradiction
  rw [← h.2, index_read _ _ _ _ pos] at hh
  simp at hh
  refine ⟨by simpa using h.1, ?_⟩
  simp [hh]

private theorem translated (x y : Row) (d : Nat) (h : ∀ i, step x i = y (i-d))
    (t : Nat) (i : Int) : run x (t+1) i = run y t (i-d) := by
  rw [run_from_step]
  generalize step x = z at *
  induction t generalizing z y i with
  | zero => exact h i
  | succ t ih =>
    rw [run_from_step, run_from_step]
    apply ih
    intro j
    unfold step
    rw [h,h,h,show j-1-d = j-d-1 by omega,show j+1-d=j-d+1 by omega]

private theorem finite (valid : s.Valid) (n : Nat) (a : α) :
    ∃ x, White x ∧ Fits x (s.sky a) (s.word a) ∧
      (0 < n → Inside x (s.sky a) (s.jump a)) ∧
      ∀ t, t ≤ n → Front (run x t) (run (s.sky a) t) (s.position a t) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨x,h,hx⟩ := terminal (s.sky a) (s.word a)
    refine ⟨x,h,hx,by omega,fun t ht => ?_⟩
    rw [show t=0 by omega]
    exact s.front_of_fits valid hx
  | succ n ih =>
    obtain ⟨u,hw,hu,_,hs⟩ := ih (s.next a)
    obtain ⟨x,hx,e⟩ := parent hw (s.jump a)
    obtain ⟨f,_,size,ok⟩ := valid a
    obtain ⟨fit,inside⟩ := force e f hu size ok
    refine ⟨x,hx,fit,fun _ => inside, fun t ht => ?_⟩
    cases t with
    | zero => exact s.front_of_fits valid fit
    | succ t =>
      obtain ⟨eq,ne⟩ := hs t (by omega)
      rw [position]
      constructor
      · intro i hi
        rw [translated _ _ _ e, translated _ _ _ f]
        exact eq _ (by omega)
      · rw [translated _ _ _ e, translated _ _ _ f, Int.natCast_add,
          show (↑(s.jump a) : Int) + ↑(s.position (s.next a) t) - ↑(s.jump a) =
            ↑(s.position (s.next a) t) by omega]
        exact ne

-- Diagonal argument adapted from the private lemmas of Rule30EtherThreeSharpSlope.
private def Often (P : Nat → Prop) : Prop := ∀ n, ∃ i, n ≤ i ∧ P i

private theorem often_split {P : Nat → Prop} (h : Often P) (b : Nat → Bool) :
    ∃ v, Often fun i => P i ∧ b i = v := by
  by_cases h1 : Often fun i => P i ∧ b i = true
  · exact ⟨true, h1⟩
  · refine ⟨false, fun n => ?_⟩
    unfold Often at h1
    simp only [Classical.not_forall, not_exists] at h1
    obtain ⟨u, hu⟩ := h1
    obtain ⟨i, hi, pi⟩ := h (max n u)
    exact ⟨i, by omega, pi, Bool.eq_false_iff.mpr fun e => hu i ⟨by omega, pi, e⟩⟩

private structure Pool where
  pred : Nat → Prop
  often : Often pred

private noncomputable def pools (bits : Nat → Nat → Bool) : Nat → Pool
  | 0 => ⟨fun _ => True, fun n => ⟨n, Nat.le_refl _, trivial⟩⟩
  | n+1 => ⟨_, (often_split (pools bits n).often (fun i => bits i n)).choose_spec⟩

private theorem limit (bits : Nat → Nat → Bool) :
    ∃ x : Nat → Bool, ∀ n, Often fun i => ∀ p, p < n → bits i p = x p := by
  let x := fun n => (often_split (pools bits n).often (fun i => bits i n)).choose
  have fits (n i : Nat) (h : (pools bits n).pred i) : ∀ p, p < n → bits i p = x p := by
    induction n with
    | zero => intro p hp; omega
    | succ n ih =>
      change (pools bits n).pred i ∧ bits i n = x n at h
      intro p hp
      by_cases eq : p = n
      · exact eq ▸ h.2
      · exact ih h.1 p (by omega)
  exact ⟨x, fun n bound => by
    obtain ⟨i,hi,h⟩ := (pools bits n).often bound
    exact ⟨i,hi,fits n i h⟩⟩

private theorem cone {x y : Row} (t : Nat) (i : Int)
    (h : ∀ j : Int, j ≤ i+t → x j = y j) : run x t i = run y t i := by
  induction t generalizing x y with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [run_from_step, run_from_step]
    apply ih
    intro j hj
    unfold step
    rw [h _ (by omega), h _ (by omega), h _ (by omega)]

/-- A finite inverse scan for each transition suffices to realize all the jumps
on a single full-line orbit. Even the observation site can depend on the limit row. -/
theorem itinerary (valid : s.Valid) (a : α) :
    ∃ x, Inside x (s.sky a) (s.jump a) ∧
      ∀ t, Front (run x t) (run (s.sky a) t) (s.position a t) := by
  let rows := fun n => (s.finite valid n a).choose
  have spec := fun n => (s.finite valid n a).choose_spec
  obtain ⟨bits,h⟩ := limit fun n j => rows n j
  let x : Row := fun i => if i < 0 then s.sky a i else bits i.toNat
  have approx (k t : Nat) : ∃ n, t ≤ n ∧ ∀ i : Int, i ≤ k → rows n i = x i := by
    obtain ⟨n,hn,agree⟩ := h (k+1) t
    refine ⟨n,hn,fun i hi => ?_⟩
    by_cases neg : i < 0
    · simpa only [x,ite_eq_left neg] using (spec n).2.1.1 i neg
    · have e := agree i.toNat (by omega)
      change rows n i.toNat = bits i.toNat at e
      simpa only [x,ite_eq_right neg,show (↑i.toNat : Int) = i by omega] using e
  refine ⟨x, ?_, fun t => ?_⟩
  · obtain ⟨n,hn,hx⟩ := approx (s.jump a) 1
    obtain ⟨j,hpos,hj,e,ne⟩ := (spec n).2.2.1 hn
    refine ⟨j,hpos,hj,?_,?_⟩
    · exact (hx _ (by omega)).symm.trans e
    · exact fun h' => ne ((hx _ (by omega)).trans h')
  · obtain ⟨n,hn,hx⟩ := approx (s.position a t + t) t
    obtain ⟨agree,ne⟩ := (spec n).2.2.2 t hn
    constructor
    · intro i hi
      exact (cone t i (fun j hj => hx j (by omega))).symm.trans (agree i hi)
    · exact fun e => ne ((cone t _ (fun j hj => hx j (by omega))).trans e)

/-- The western neighbor can be wrong just once, on the very first date
of a center that always agrees with the prescribed background. -/
theorem last_at_onset (valid : s.Valid) (a : α) :
    ∃ (x : Row) (j : Int), (∀ t, run x t j = run (s.sky a) t j) ∧
      x (j-1) ≠ s.sky a (j-1) ∧ (∀ t, 0 < t → run x t (j-1) = run (s.sky a) t (j-1)) ∧
      ∀ t, Front (run x t) (run (s.sky a) t) (s.position a t) := by
  obtain ⟨x,⟨j,_,hj,e,ne⟩,hs⟩ := s.itinerary valid a
  refine ⟨x,j,?_,ne,?_,hs⟩
  · intro t
    cases t with
    | zero => exact e
    | succ t => exact (hs (t+1)).1 _ (by rw [position]; omega)
  · intro t ht
    cases t with
    | zero => omega
    | succ t => exact (hs (t+1)).1 _ (by rw [position]; omega)

end Schedule

/-! ### Four travelling backgrounds

Each label names a spatial period and the phase at the front. The rows are
stored in western-to-eastern order, with the low bit at the front. -/

inductive Phase where
  | e12_2 | e15_1 | e15_9 | e25_7 | e80_23 | e80_79 | e80_66 | e80_44

def width : Phase → Nat
  | .e12_2 => 12
  | .e15_1 => 15
  | .e15_9 => 15
  | .e25_7 => 25
  | .e80_23 => 80
  | .e80_79 => 80
  | .e80_66 => 80
  | .e80_44 => 80

def period : Phase → Nat
  | .e12_2 => 3
  | .e15_1 => 5
  | .e15_9 => 5
  | .e25_7 => 5
  | .e80_23 => 8
  | .e80_79 => 8
  | .e80_66 => 8
  | .e80_44 => 8

def speed : Phase → Int
  | .e12_2 => 4
  | .e15_1 => 3
  | .e15_9 => 3
  | .e25_7 => 10
  | .e80_23 => 10
  | .e80_79 => 10
  | .e80_66 => 10
  | .e80_44 => 10

def packed : Phase → Nat
  | .e12_2 => 3873 -- 100001001111
  | .e15_1 => 29393 -- 100010110100111
  | .e15_9 => 26866 -- 010011110001011
  | .e25_7 => 24087105 -- 1000001001010001111101101
  | .e80_23 => 1203190529703685259294729 -- 10010000000111100000110001000110101110110010100010111011011010001001001101111111
  | .e80_79 => 1044027879961788004878614 -- 01101000100100110111111110010000000111100000110001000110101110110010100010111011
  | .e80_66 => 735144693080554094123938 -- 01000101110110110100010010011011111111001000000011110000011000100011010111011001
  | .e80_44 => 622177545990799448533777 -- 10001000110101110110010100010111011011010001001001101111111100100000001111000001

def bg (a : Phase) (i : Int) : Bool :=
  (packed a).testBit (i % (width a : Int)).toNat

def clocks : Schedule Phase where
  sky := bg
  next
    | .e12_2 => .e12_2
    | .e15_1 => .e15_9
    | .e15_9 => .e15_1
    | .e25_7 => .e25_7
    | .e80_23 => .e80_44
    | .e80_79 => .e80_23
    | .e80_66 => .e80_79
    | .e80_44 => .e80_66
  jump
    | .e12_2 => 8
    | .e15_1 => 5
    | .e15_9 => 4
    | .e25_7 => 15
    | .e80_23 => 11
    | .e80_79 => 14
    | .e80_66 => 3
    | .e80_44 => 12
  word
    | .e12_2 => [false,true]
    | .e15_1 => [false,true,true,false,false,true,true,false,true,false,true,true,true,true,false,true,false]
    | .e15_9 => [true,false,false,true,false,true,false,false,false,false,true,false,true,false,true,false,false]
    | .e25_7 => [false,true]
    | .e80_23 => [false,true,false,false,true,true,true,true,true]
    | .e80_79 => [true,false,false,false,false,true,false,true,false]
    | .e80_66 => [true,false,false,true,true,true,true,false,true]
    | .e80_44 => [false,true,true,false,false,true,false,true,false]

set_option maxHeartbeats 2000000 in
private theorem local_step (a : Phase) : ∀ i : Fin (width a),
    step (bg a) i.val = bg a (↑i.val + speed a) ∧
    step (bg a) i.val = bg (clocks.next a) (↑i.val - clocks.jump a) := by
  cases a <;> decide +kernel

theorem travelling (a : Phase) (i : Int) :
    step (bg a) i = bg a (i + speed a) ∧
    step (bg a) i = bg (clocks.next a) (i - clocks.jump a) := by
  have pos : 0 < width a := by cases a <;> decide
  have w : width (clocks.next a) = width a := by cases a <;> rfl
  let q : Int := width a
  have pq : 0 < q := by unfold q; omega
  have lo := Int.emod_nonneg i (Int.ne_of_gt pq)
  have hi := Int.emod_lt_of_pos i pq
  let j : Fin (width a) := ⟨(i % q).toNat, by unfold q at *; omega⟩
  have eq : (↑j.val : Int) = i % q := by simp [j]; omega
  have h := local_step a j
  unfold step bg at h ⊢
  simp only [w,Int.sub_eq_add_neg] at h ⊢
  simpa only [← show q = ↑(width a) from rfl,eq,Int.emod_add_emod,Int.emod_emod] using h

set_option maxHeartbeats 1000000 in
theorem clocks_valid : clocks.Valid := by
  intro a
  refine ⟨fun i => (travelling a i).2, ?_⟩
  cases a <;> refine ⟨by decide +kernel,by decide +kernel,?_⟩ <;>
    intro x y <;> cases x <;> cases y <;> decide +kernel

private theorem run_succ (x : Row) (t : Nat) : run x (t+1) = step (run x t) := rfl

/-- Full-line evolution of the reference pattern. -/
theorem background (a : Phase) (t : Nat) (i : Int) :
    run (bg a) t i = bg a (i + ↑t * speed a) := by
  induction t generalizing i with
  | zero => simp [run, Rule30Realization.evol]
  | succ t ih =>
    rw [run_succ]
    unfold step
    rw [ih,ih,ih,show i-1+↑t*speed a = i+↑t*speed a-1 by omega,
      show i+1+↑t*speed a = i+↑t*speed a+1 by omega]
    rw [Int.natCast_add,Int.add_mul,Int.natCast_one,Int.one_mul,← Int.add_assoc]
    exact (travelling a _).1

set_option maxHeartbeats 1000000 in
private theorem early (a : Phase) : ∀ k : Fin (period a), k.val = 0 ∨
    (List.range (width a)).any (fun j => bg a (↑j + ↑k.val * speed a) != bg a j) = true := by
  cases a <;> decide +kernel

/-- Least temporal period of the reference row as a whole. -/
theorem clock_period (a : Phase) :
    run (bg a) (period a) = bg a ∧
    ∀ k, 0 < k → k < period a → run (bg a) k ≠ bg a := by
  constructor
  · funext i
    rw [background]
    have shift : ↑(period a) * speed a % (width a : Int) = 0 := by cases a <;> decide
    unfold bg
    rw [Int.add_emod,shift,Int.add_zero,Int.emod_emod]
  · intro k hk hlt e
    have h := (early a ⟨k,hlt⟩).resolve_left (Nat.ne_of_gt hk)
    simp only [List.any_eq_true,bne_iff_ne] at h
    obtain ⟨j,_,ne⟩ := h
    exact ne ((background a k j).symm.trans (congrFun e j))

/-- Arbitrarily long perfect futures can follow one western error. This is
a single infinite history for each phase, with exact front positions. -/
theorem four_clocks (a : Phase) :
    ∃ (x : Row) (j : Int), (∀ t, run x t j = run (bg a) t j) ∧
      x (j-1) ≠ bg a (j-1) ∧ (∀ t, 0 < t → run x t (j-1) = run (bg a) t (j-1)) ∧
      ∀ t, Schedule.Front (run x t) (run (bg a) t) (clocks.position a t) :=
  clocks.last_at_onset clocks_valid a

/-! ### The single black seed

Write an error at date n for a failure of lag p in the western column.
A long error-free interval far out in the evolution admits a last preceding
error, as late as required. The quantitative reason is the moving left edge.
-/

def Center (T p : Nat) := ∀ t, T ≤ t → cell (t+p) 0 = cell t 0

def West (p t : Nat) := cell (t+p) (-1) = cell t (-1)

private theorem edge {T p s : Nat} (hp : 0 < p) (c : Center T p) (hs : T ≤ s) :
    ∃ n, s ≤ n ∧ n < 2*s+p ∧ ¬ West p n := by
  apply Classical.byContradiction
  intro h
  have recov (k t : Nat) (lo : s ≤ t) (hi : t+k ≤ 2*s+p) :
      cell (t+p) (-↑k) = cell t (-↑k) ∧ cell (t+p) (-↑k+1) = cell t (-↑k+1) ∨ k = 0 := by
    induction k generalizing t with
    | zero => exact Or.inr rfl
    | succ k ih =>
      left
      cases k with
      | zero =>
        have e : West p t := Classical.byContradiction (fun ne => h ⟨t,lo,by omega,ne⟩)
        exact ⟨e,by simpa using c t (by omega)⟩
      | succ k =>
        obtain ⟨a,b⟩ := (ih t lo (by omega)).resolve_right (by omega)
        have a1 := ((ih (t+1) (by omega) (by omega)).resolve_right (by omega)).1
        let i : Int := -↑(k+1 : Nat)
        rw [show -(↑(k+1+1 : Nat) : Int) = i-1 by unfold i; omega,
          show i-1+1 = i by omega]
        refine ⟨?_,a⟩
        rw [cell_left,cell_left t,show t+p+1=t+1+p by omega,a1,a,b]
  have e := ((recov (s+p) s (by omega) (by omega)).resolve_right (by omega)).1
  rw [cell_left_edge,cell_eq_false_of_lt s _ (by omega)] at e
  contradiction

private theorem last_before {p s t : Nat} (h : ∃ n, s ≤ n ∧ n < t ∧ ¬ West p n) :
    ∃ n, s ≤ n ∧ n < t ∧ ¬ West p n ∧ ∀ k, n < k → k < t → West p k := by
  induction t with
  | zero => obtain ⟨_,_,h',_⟩ := h; omega
  | succ t ih =>
    obtain ⟨n,lo,hi,ne⟩ := h
    by_cases e : West p t
    · have lt : n < t := by
        have : n ≠ t := by intro eq; exact ne (eq.symm ▸ e)
        omega
      obtain ⟨m,hm,hm',err,rest⟩ := ih ⟨n,lo,lt,ne⟩
      refine ⟨m,hm,by omega,err,fun k hk hk' => ?_⟩
      by_cases he : k = t
      · exact he.symm ▸ e
      exact rest k hk (by omega)
    · exact ⟨t,by omega,by omega,e,by intro k hk hk'; omega⟩

/-- A distant return to the center period forces a late entry of
at least the same duration, even if the original block starts mid-run. -/
theorem late_entry {T p s t H : Nat} (hp : 0 < p) (c : Center T p)
    (hs : T ≤ s) (ht : 2*s+p ≤ t) (block : ∀ k, t ≤ k → k < t+H → West p k) :
    ∃ n, s ≤ n ∧ n < t ∧ ¬ West p n ∧ ∀ k, n < k → k ≤ n+H → West p k := by
  obtain ⟨m,h1,h2,h3⟩ := edge hp c hs
  obtain ⟨n,lo,hi,ne,rest⟩ := last_before (t := t) ⟨m,h1,by omega,h3⟩
  refine ⟨n,lo,hi,ne,fun k hk hk' => ?_⟩
  by_cases a : k < t
  · exact rest k hk a
  · exact block k (by omega) (by omega)

/-- A cover by periodic western targets and a one-date backward extension
test imply a gap bound. A block of H comparisons has H+p readings. -/
theorem singleton_gaps {T p s H N : Nat} (hp : 0 < p) (c : Center T p)
    (hs : T ≤ s) (hN : N ≤ H+p) (targets : (Nat → Bool) → Prop)
    (cover : ∀ n, s ≤ n → (∀ k, n < k → k ≤ n+H → West p k) →
      ∃ y, targets y ∧ (∀ k, y (k+p) = y k) ∧
        ∀ k, n < k → k ≤ n+(H+p) → cell k (-1) = y k)
    (extend : ∀ y, targets y → ∀ n, s ≤ n →
      (∀ k, n < k → k ≤ n+N → cell k (-1) = y k) → cell n (-1) = y n)
    (t : Nat) (ht : 2*s+p ≤ t) : ∃ k, t ≤ k ∧ k < t+H ∧ ¬ West p k := by
  apply Classical.byContradiction
  intro h
  have block : ∀ k, t ≤ k → k < t+H → West p k :=
    fun k lo hi => Classical.byContradiction (fun ne => h ⟨k,lo,hi,ne⟩)
  obtain ⟨n,lo,_,ne,rest⟩ := late_entry hp c hs ht block
  obtain ⟨y,hy,per,eq⟩ := cover n lo rest
  have prev := extend y hy n lo (fun k hk hk' => eq k hk (by omega))
  apply ne
  unfold West
  rw [eq (n+p) (by omega) (by omega),per,prev]

/-! ### Two-sided limits of late singleton windows -/

/-- Every centered square appears at arbitrarily late times at the same site. -/
def SeedLimit (X : Int → Row) :=
  ∀ r : Nat, ∃ n : Nat, r ≤ n ∧ ∀ t i : Int, -↑r ≤ t → t ≤ r → -↑r ≤ i → i ≤ r →
    X t i = cell (↑n+t).toNat i

def LastError (p : Nat) (X : Int → Row) :=
  (∀ t, X (t+1) = step (X t)) ∧
  (∀ t, X (t+p) 0 = X t 0) ∧
  X p (-1) ≠ X 0 (-1) ∧
  ∀ t : Int, 0 < t → X (t+p) (-1) = X t (-1)

/-- No eventual bound on the length of runs of successful comparisons. -/
def LongReturns (p : Nat) :=
  ∀ H B : Nat, ∃ t, B ≤ t ∧ ∀ k, t ≤ k → k < t+H → West p k

private def index (i : Int) := if i < 0 then 2*(-i).toNat-1 else 2*i.toNat
private def key (t i : Int) :=
  (index t + index i) * (index t + index i) + index t

private theorem smaller {a b x y : Nat} (h : a+b < x+y) :
    (a+b)*(a+b)+a < (x+y)*(x+y)+x := by
  have e := Nat.mul_le_mul h h
  simp only [Nat.succ_mul,Nat.mul_succ] at e
  omega

private theorem unique {t i u j : Int} (h : key t i = key u j) : (t,i) = (u,j) := by
  unfold key at h
  have sum : index t + index i = index u + index j := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun e => (Nat.ne_of_lt (smaller e)) h.symm)
    · exact Nat.le_of_not_gt (fun e => (Nat.ne_of_lt (smaller e)) h)
  rw [sum] at h
  have inj (a b : Int) (e : index a = index b) : a = b := by
    unfold index at e
    split at e <;> split at e <;> omega
  exact Prod.ext (inj t u (by omega)) (inj i j (by omega))

private theorem compact (f : Nat → Int → Row) :
    ∃ X : Int → Row, ∀ r : Nat, ∃ m : Nat, r ≤ m ∧
      ∀ t i : Int, -↑r ≤ t → t ≤ r → -↑r ≤ i → i ≤ r → X t i = f m t i := by
  classical
  let dec := fun k : Nat =>
    if h : ∃ z : Int × Int, key z.1 z.2 = k then h.choose else (0,0)
  have inv (t i : Int) : dec (key t i) = (t,i) := by
    have h : ∃ z : Int × Int, key z.1 z.2 = key t i := ⟨(t,i),rfl⟩
    unfold dec
    rw [dite_eq_left h]
    exact unique h.choose_spec
  obtain ⟨x,hx⟩ := Schedule.limit fun n k => f n (dec k).1 (dec k).2
  refine ⟨fun t i => x (key t i),fun r => ?_⟩
  obtain ⟨m,hm,h⟩ := hx ((4*r)*(4*r)+2*r+1) r
  refine ⟨m,hm,fun t i ht ht' hi hi' => ?_⟩
  have bd : key t i < (4*r)*(4*r)+2*r+1 := by
    have b1 : index t ≤ 2*r := by unfold index; split <;> omega
    have b2 : index i ≤ 2*r := by unfold index; split <;> omega
    have b : index t + index i ≤ 4*r := by omega
    have := Nat.mul_le_mul b b
    unfold key
    omega
  have e := h (key t i) bd
  rw [inv] at e
  exact e.symm

theorem SeedLimit.evolution {X : Int → Row} (h : SeedLimit X) (t : Int) :
    X (t+1) = step (X t) := by
  funext i
  let r := t.natAbs + i.natAbs + 1
  obtain ⟨n,hn,w⟩ := h r
  unfold r at *
  unfold step
  rw [w _ _ (by omega) (by omega) (by omega) (by omega),
      w _ _ (by omega) (by omega) (by omega) (by omega),
      w _ _ (by omega) (by omega) (by omega) (by omega),
      w _ _ (by omega) (by omega) (by omega) (by omega),
      show (↑n+(t+1)).toNat = (↑n+t).toNat+1 by omega, cell]

/-- For every proposed period of the singleton center, the exact obstruction
to eventually bounded gaps between western errors is a two-sided last error
in the local limits of the singleton itself. -/
theorem returns_iff_last_error {T p : Nat} (hp : 0 < p) (c : Center T p) :
    LongReturns p ↔ ∃ X, SeedLimit X ∧ LastError p X := by
  constructor
  · intro h
    have ends (r : Nat) : ∃ n, T+r ≤ n ∧ ¬ West p n ∧
        ∀ k, n < k → k ≤ n+r → West p k := by
      obtain ⟨t,ht,block⟩ := h r (2*(T+r)+p)
      obtain ⟨n,lo,_,ne,w⟩ := late_entry hp c (by omega) ht block
      exact ⟨n,lo,ne,w⟩
    let time := fun r => (ends r).choose
    obtain ⟨X,hX⟩ := compact fun m t i => cell (↑(time m)+t).toNat i
    have windows (r : Nat) : ∃ n, T+r ≤ n ∧ ¬ West p n ∧
        (∀ k, n < k → k ≤ n+r → West p k) ∧
        ∀ t i : Int, -↑r ≤ t → t ≤ r → -↑r ≤ i → i ≤ r →
          X t i = cell (↑n+t).toNat i := by
      obtain ⟨m,hm,w⟩ := hX r
      have e : T+m ≤ time m ∧ ¬ West p (time m) ∧
          ∀ k, time m < k → k ≤ time m+m → West p k := (ends m).choose_spec
      exact ⟨time m,by omega,e.2.1,fun k lo hi => e.2.2 k lo (by omega),w⟩
    have seed : SeedLimit X := by
      intro r
      obtain ⟨n,hn,_,_,w⟩ := windows r
      exact ⟨n,by omega,w⟩
    refine ⟨X,seed,seed.evolution,?_,?_,?_⟩
    · intro t
      obtain ⟨n,hn,_,_,w⟩ := windows (t.natAbs+p)
      rw [w _ _ (by omega) (by omega) (by omega) (by omega),
          w _ _ (by omega) (by omega) (by omega) (by omega),
          show (↑n+(t+p)).toNat = (↑n+t).toNat+p by omega]
      exact c _ (by omega)
    · obtain ⟨n,_,ne,_,w⟩ := windows p
      rw [w _ _ (by omega) (by omega) (by omega) (by omega),
          w _ _ (by omega) (by omega) (by omega) (by omega),
          show ((↑n : Int)+p).toNat = n+p by omega,
          show ((↑n : Int)+0).toNat = n by omega]
      exact ne
    · intro t ht
      obtain ⟨n,hn,_,rest,w⟩ := windows (t.natAbs+p)
      rw [w _ _ (by omega) (by omega) (by omega) (by omega),
          w _ _ (by omega) (by omega) (by omega) (by omega),
          show (↑n+(t+p)).toNat = (↑n+t).toNat+p by omega]
      exact rest _ (by omega) (by omega)
  · rintro ⟨X,seed,_,_,_,rest⟩ H B
    obtain ⟨n,hn,w⟩ := seed (B+H+p)
    refine ⟨n+1,by omega,fun k lo hi => ?_⟩
    have e := rest (↑k-n) (by omega)
    rw [w _ _ (by omega) (by omega) (by omega) (by omega),
        w _ _ (by omega) (by omega) (by omega) (by omega),
        show ((↑n : Int)+(↑k-n+p)).toNat = k+p by omega,
        show ((↑n : Int)+(↑k-n)).toNat = k by omega] at e
    exact e

end Ruliology.CellularAutomata.Rule30ClockEntry
