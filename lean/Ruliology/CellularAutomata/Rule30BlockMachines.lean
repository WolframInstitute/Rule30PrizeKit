module

public import Ruliology.CellularAutomata.Rule30BlockComputer
public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# A block in a Rule 90 world that computes any cellular automaton

A block of special cells in a Rule 90 world, as in `Rule30BlockComputer`. This world is not Rule 30, and nothing here decides Problem 1.

* `computes`: **every automaton.** For every cellular automaton `f` with colors of `b` bits, for which white stays white, one block of `5b+7` cells computes `f` from every first row
  with finitely many cells that are not white. The cell `5b+6` shows every later row, one after another, from a start with finitely many black cells (`start_finite`).
* `periodic_iff`: **when does one column repeat?** The column `1` of this block is eventually periodic if and only if only finitely many rows of `f` contain a marked color. Any set
  of colors without white can be marked.
* `periodic_iff_halts`: for every Turing machine `M` of `Rule30Problem3` and every input `n`: the column `1` of the block `machineBlock M` is eventually periodic from the start
  `machineStart M n` if and only if `M` halts on `n`.

**What it means.** No program decides whether a Turing machine halts (Turing 1936). So no program decides, from such a block and its start, whether one column repeats in the end. This
last step is not formalized here. So there is no general method for the question whether one column of such a block repeats. The question for the whole block is easier: for a given
word with a power of two as period it is a finite check (`Rule30SpecialBlock.reach_pow_iff`).

**Method.**
1. A color is written bit by bit, and each row two cells further to the right, so that the three cells that decide the next color are the last three colors that were read. The
   control bits keep the last `4b` letters and the number of the letter inside its color (`computer`, `memory`).
2. The pages are then the rows of `f` (`pages_eq`), and each is white from its middle on (`page_white`).
3. A control bit remembers whether the page contains a marked color, and the cell `1` shows it during the first three ticks of the next page (`pulse`). The pages become longer and
   longer, so infinitely many such pulses never fit one period.
4. A Turing machine is a cellular automaton whose colors tell the symbol and, under the head, the state (`tmRule`, `run_row`). Mark the colors with a head. When the machine halts,
   the head disappears.

**Related work.** For cellular automata in general, questions about one column are undecidable: J. Cervelle, E. Formenti, P. Guillon, *Ultimate traces of cellular automata*, STACS 2010
(arXiv:1001.0251). Here almost all cells follow a linear rule. For linear automata with finitely many changed cells some properties of all rows at once are decidable: X. K. Phung,
*Some pointwise and decidable properties of non-uniform cellular automata* (arXiv:2210.00676).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlockMachines

open Rule30BlockComputer
open Rule30PeriodTwoSideways (FinConfig)
open Rule30Jen (EventuallyPeriodic)
open Rule30Problem3 (Machine Cfg Move)

/-! ### Numbers and bits -/

/-- the number with the bits `g 0, …, g (b-1)` -/
def value : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | b+1, g => (g 0).toNat + 2 * value b fun i => g (i+1)

theorem value_congr {b : Nat} {g h : Nat → Bool} (e : ∀ i, i < b → g i = h i) : value b g = value b h := by
  induction b generalizing g h with
  | zero => rfl
  | succ b ih => rw [value, value, e 0 (by omega), ih fun i hi => e (i+1) (by omega)]

theorem value_white {b : Nat} : value b (fun _ => false) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [value, ih]; rfl

theorem value_testBit {b x : Nat} (h : x < 2^b) : value b x.testBit = x := by
  induction b generalizing x with
  | zero => have : x = 0 := by simpa using h
            subst this; rfl
  | succ b ih =>
    have e := pow_succ' b
    have : (fun i => x.testBit (i+1)) = (x/2).testBit := by funext i; rw [Nat.testBit_succ]
    rw [value, this, ih (by omega), Nat.testBit_zero]
    by_cases c : x % 2 = 1
    · simp [c]; omega
    · simp [c]; omega

/-- the letter `v j` at the only `j < b` with `u j` -/
def pick : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => false
  | b+1, u, v => pick b u v || (u b && v b)

theorem pick_none {b : Nat} {u v : Nat → Bool} (h : ∀ j, j < b → u j = false) : pick b u v = false := by
  induction b with
  | zero => rfl
  | succ b ih => rw [pick, ih fun j hj => h j (by omega), h b (by omega)]; rfl

theorem pick_one {b i : Nat} {u v : Nat → Bool} (hi : i < b) (h : ∀ j, j < b → u j = decide (j = i)) : pick b u v = v i := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [pick, h b (by omega)]
    by_cases c : i = b
    · subst c
      rw [pick_none fun j hj => by rw [h j (by omega)]; exact decide_eq_false (by omega)]; simp
    · rw [ih (by omega) fun j hj => h j (by omega), decide_eq_false (by omega)]; simp

/-! ### A cellular automaton with any number of colors -/

/-- The cellular automaton `f` from the first row `s`. The colors are numbers, and `0` is white. -/
def run (f : Nat → Nat → Nat → Nat) (s : Int → Nat) : Nat → Int → Nat
  | 0, p => s p
  | k+1, p => f (run f s k (p-1)) (run f s k p) (run f s k (p+1))

variable {f : Nat → Nat → Nat → Nat} {s : Int → Nat} {b M : Nat} {hit : Nat → Bool}

theorem run_lt (small : ∀ l c r, f l c r < 2^b) (colors : ∀ p, s p < 2^b) (k : Nat) (p : Int) : run f s k p < 2^b := by
  cases k with
  | zero => exact colors p
  | succ k => exact small _ _ _

theorem run_far (quiet : f 0 0 0 = 0) (fin : ∀ p : Int, M < p.natAbs → s p = 0) {k : Nat} {p : Int} (h : k + M < p.natAbs) : run f s k p = 0 := by
  induction k generalizing p with
  | zero => exact fin p (by omega)
  | succ k ih => rw [run, ih (by omega), ih (by omega), ih (by omega), quiet]

/-- The color `a` places back, seen from a letter with the number `j`. The control bits `3, …, 4b+2` show the last `4b` letters. -/
def back (b : Nat) (g : Nat → Bool) (j a : Nat) : Nat := value b fun i => g (3 + (a*b + j - i - 1))

/-- **The sweeping machine for the automaton `f`** with colors of `b` bits. Each color is written bit by bit, and each row two cells further to the right. The control bits:
`0` a pulse at the beginning of a page, if the page read last had a color with `hit`; `1` such a color was seen on this page; `2` a pulse waits; `3, …, 4b+2` the last `4b` letters;
`4b+3, …, 5b+2` the number of the letter inside its color. -/
def computer (b : Nat) (f : Nat → Nat → Nat → Nat) (hit : Nat → Bool) : Sweeper where
  c := 5*b+3
  start g j := if j = 2 then g 1 else decide (j = 4*b+3)
  next g r j :=
    if j = 0 then g 2
    else if j = 1 then g 1 || (g (4*b+3) && hit (back b g 0 1))
    else if j = 2 then false
    else if j = 3 then r
    else if j = 4*b+3 then g (5*b+2)
    else g (j-1)
  out g _ := pick b (fun j => g (4*b+3+j)) fun j => (f (back b g j 3) (back b g j 2) (back b g j 1)).testBit j

theorem next_mod (hb : 1 ≤ b) (l : Nat) : (l+1) % b = if l % b + 1 = b then 0 else l % b + 1 := by
  have m := Nat.mod_lt l (show 0 < b by omega)
  have e := Nat.div_add_mod l b
  by_cases c : l % b + 1 = b
  · rw [ite_eq_left c, show l + 1 = b * (l/b + 1) by rw [Nat.mul_add]; omega, Nat.mul_mod_right]
  · rw [ite_eq_right c]
    conv => lhs; rw [← e, Nat.add_assoc, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)

/-- what the control bits remember -/
theorem memory (hb : 1 ≤ b) (g T : Nat → Bool) (l : Nat) :
    (∀ v, v < 4*b → (computer b f hit).state g T l (3+v) = (decide (v < l) && T (l-1-v))) ∧
    ∀ j, j < b → (computer b f hit).state g T l (4*b+3+j) = decide (j = l % b) := by
  induction l with
  | zero =>
    refine ⟨fun v hv => ?_, fun j hj => ?_⟩
    · show (if 3+v = 2 then _ else decide (3+v = 4*b+3)) = _
      rw [ite_eq_right (by omega), decide_eq_false (by omega)]; simp
    · show (if 4*b+3+j = 2 then _ else decide (4*b+3+j = 4*b+3)) = _
      rw [ite_eq_right (by omega), Nat.zero_mod]; exact decide_eq_decide.2 (by omega)
  | succ l ih =>
    have step : ∀ j, j < 5*b+3 → (computer b f hit).state g T (l+1) j = (computer b f hit).next ((computer b f hit).state g T l) (T l) j := fun j hj => mask_at hj
    refine ⟨fun v hv => ?_, fun j hj => ?_⟩
    · rw [step _ (by omega)]
      show (if 3+v = 0 then _ else if 3+v = 1 then _ else if 3+v = 2 then _ else if 3+v = 3 then T l else if 3+v = 4*b+3 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases z : v = 0
      · subst z; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show 3+v-1 = 3+(v-1) by omega, ih.1 (v-1) (by omega), show l-1-(v-1) = l+1-1-v by omega,
          decide_eq_decide.2 (show v-1 < l ↔ v < l+1 by omega)]
    · have m := Nat.mod_lt l (show 0 < b by omega)
      rw [step _ (by omega), next_mod hb]
      show (if 4*b+3+j = 0 then _ else if 4*b+3+j = 1 then _ else if 4*b+3+j = 2 then _ else if 4*b+3+j = 3 then _ else if 4*b+3+j = 4*b+3 then
        (computer b f hit).state g T l (5*b+2) else (computer b f hit).state g T l (4*b+3+j-1)) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases z : j = 0
      · rw [ite_eq_left (by omega), show 5*b+2 = 4*b+3+(b-1) by omega, ih.2 (b-1) (by omega)]
        apply decide_eq_decide.2; split <;> omega
      · rw [ite_eq_right (by omega), show 4*b+3+j-1 = 4*b+3+(j-1) by omega, ih.2 (j-1) (by omega)]
        apply decide_eq_decide.2; split <;> omega

/-- The colors `X 0, X 1, …` are written on `T` bit by bit. -/
def Written (b : Nat) (X : Nat → Nat) (T : Nat → Bool) : Prop := ∀ i j, j < b → T (b*i+j) = (X i).testBit j

theorem back_eq {X : Nat → Nat} {T : Nat → Bool} (small : ∀ i, X i < 2^b) (w : Written b X T) (g : Nat → Bool) {i j a : Nat} (hj : j < b) (a1 : 1 ≤ a) (a3 : a ≤ 3) :
    back b ((computer b f hit).state g T (b*i+j)) j a = if a ≤ i then X (i-a) else 0 := by
  have mem := (memory (f := f) (hit := hit) (b := b) (by omega) g T (b*i+j)).1
  have lo : b ≤ a*b := Nat.le_mul_of_pos_left b (by omega)
  have up : a*b ≤ 3*b := Nat.mul_le_mul_right b a3
  by_cases c : a ≤ i
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le c
    have m : b*(a+e) = a*b + b*e := by rw [Nat.mul_add, Nat.mul_comm b a]
    rw [ite_eq_left c, show a+e-a = e by omega, back, ← value_testBit (small e)]
    refine value_congr fun n hn => ?_
    rw [mem _ (by omega), decide_eq_true (by omega), Bool.true_and, show b*(a+e)+j-1-(a*b+j-n-1) = b*e+n by omega, w e n hn]
  · have m : b*i + b ≤ a*b := by rw [Nat.mul_comm a b]; exact Nat.mul_le_mul_left b (show i+1 ≤ a by omega)
    rw [ite_eq_right c, back, ← value_white (b := b)]
    refine value_congr fun n hn => ?_
    rw [mem _ (by omega), decide_eq_false (by omega)]; rfl

/-- **One sweep is one step** of the automaton. -/
theorem sweep_eq {X : Nat → Nat} {T : Nat → Bool} (small : ∀ i, X i < 2^b) (w : Written b X T) (g : Nat → Bool) {i j : Nat} (hj : j < b) :
    (computer b f hit).page g T (b*i+j) =
      (f (if 3 ≤ i then X (i-3) else 0) (if 2 ≤ i then X (i-2) else 0) (if 1 ≤ i then X (i-1) else 0)).testBit j := by
  have mem := (memory (f := f) (hit := hit) (b := b) (by omega) g T (b*i+j)).2
  show pick b _ _ = _
  rw [pick_one hj fun n hn => by rw [mem n hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]]
  show (f _ _ _).testBit j = _
  rw [back_eq small w g hj (by omega) (by omega), back_eq small w g hj (by omega) (by omega), back_eq small w g hj (by omega) (by omega)]

/-- the bit `1` tells if a marked color was seen -/
theorem seen {X : Nat → Nat} {T : Nat → Bool} (hb : 1 ≤ b) (white : hit 0 = false) (small : ∀ i, X i < 2^b) (w : Written b X T) (g : Nat → Bool) (l : Nat) :
    (computer b f hit).state g T l 1 = true ↔ ∃ i, b*(i+1) < l ∧ hit (X i) = true := by
  induction l with
  | zero =>
    have : (computer b f hit).state g T 0 1 = decide (1 = 4*b+3) := rfl
    rw [this, decide_eq_false (by omega)]
    exact ⟨fun h => absurd h (by decide), fun ⟨i, h, _⟩ => by omega⟩
  | succ l ih =>
    have step : (computer b f hit).state g T (l+1) 1 = ((computer b f hit).state g T l 1 || ((computer b f hit).state g T l (4*b+3) &&
        hit (back b ((computer b f hit).state g T l) 0 1))) := mask_at (show 1 < 5*b+3 by omega)
    have place := (memory (f := f) (hit := hit) hb g T l).2 0 (by omega)
    rw [Nat.add_zero] at place
    rw [step, place, Bool.or_eq_true, ih, Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro (⟨i, h, e⟩ | ⟨h0, e⟩)
      · exact ⟨i, by omega, e⟩
      · have d := Nat.div_add_mod l b
        have := back_eq (f := f) (hit := hit) small w g (i := l/b) (j := 0) (a := 1) (by omega) (by omega) (by omega)
        rw [Nat.add_zero, show b*(l/b) = l by omega] at this
        rw [this] at e
        by_cases c : 1 ≤ l/b
        · rw [ite_eq_left c] at e
          exact ⟨l/b-1, by rw [show l/b-1+1 = l/b by omega]; omega, e⟩
        · rw [ite_eq_right c, white] at e; exact absurd e (by decide)
    · rintro ⟨i, h, e⟩
      by_cases c : b*(i+1) < l
      · exact Or.inl ⟨i, c, e⟩
      · have l' : l = b*(i+1) := by omega
        refine Or.inr ⟨by rw [l', Nat.mul_mod_right], ?_⟩
        have := back_eq (f := f) (hit := hit) small w g (i := i+1) (j := 0) (a := 1) (by omega) (by omega) (by omega)
        rw [Nat.add_zero, ← l', ite_eq_left (by omega)] at this
        rw [this]; exact e

/-- The first page: the first row, bit by bit. The cell `-M` stands at the left end. -/
def firstPage (b M : Nat) (s : Int → Nat) (l : Nat) : Bool := (s (((l/b : Nat) : Int) - M)).testBit (l % b)

section
variable (small : ∀ l c r, f l c r < 2^b) (quiet : f 0 0 0 = 0) (colors : ∀ p, s p < 2^b) (fin : ∀ p : Int, M < p.natAbs → s p = 0)
include small quiet colors fin

/-- **The pages are the rows of the automaton,** bit by bit, and each row stands two cells further to the right. -/
theorem pages_eq (hb : 1 ≤ b) (n k : Nat) : Written b (fun i => run f s k ((i:Int) - 2*k - M)) ((computer b f hit).pages n (firstPage b M s) k).1 := by
  induction k with
  | zero =>
    intro i j hj
    show (s ((((b*i+j)/b : Nat) : Int) - M)).testBit ((b*i+j) % b) = (s _).testBit j
    rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.add_zero]; congr 2
  | succ k ih =>
    intro i j hj
    have shift : ∀ a : Nat, (if a ≤ i then run f s k (((i-a : Nat):Int) - 2*k - M) else 0) = run f s k ((i:Int) - a - 2*k - M) := fun a => by
      by_cases c : a ≤ i
      · rw [ite_eq_left c]; congr 1; omega
      · rw [ite_eq_right c, run_far quiet fin (by omega)]
    refine (sweep_eq (fun i => run_lt small colors k _) ih _ hj).trans ?_
    rw [shift 3, shift 2, shift 1]
    show _ = (f (run f s k _) (run f s k _) (run f s k _)).testBit j
    congr 2 <;> congr 1 <;> omega

theorem page_white (hb : 1 ≤ b) {d : Nat} (deep : ∀ k, 3*(b*(3*k+2*M+1)) ≤ 2^(d+k)) (n k l : Nat) (h : 2^(d+k) ≤ 3*l) :
    ((computer b f hit).pages n (firstPage b M s) k).1 l = false := by
  have m := Nat.mod_lt l (show 0 < b by omega)
  have big : 3*k+2*M+1 ≤ l/b := (Nat.le_div_iff_mul_le (by omega)).2 (by have := deep k; rw [Nat.mul_comm]; omega)
  have := pages_eq (hit := hit) small quiet colors fin hb n k (l/b) (l % b) m
  rw [Nat.div_add_mod] at this
  rw [this]
  show (run f s k _).testBit _ = false
  rw [run_far quiet fin (by omega), Nat.zero_testBit]

/-- The bit `1` at the end of a page: was there a marked color in the row that was read? -/
theorem end_bit (hb : 1 ≤ b) (white : hit 0 = false) {d : Nat} (deep : ∀ k, 3*(b*(3*k+2*M+1)) ≤ 2^(d+k)) (k : Nat) :
    ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).2 1 = true ↔ ∃ p, hit (run f s k p) = true := by
  have e := seen (f := f) (hit := hit) hb white (fun i => run_lt small colors k _) (pages_eq (hit := hit) small quiet colors fin hb (d+1) k)
    ((computer b f hit).pages (d+1) (firstPage b M s) k).2 (Sweeper.places (d+1+k+1))
  refine Iff.trans e ⟨fun ⟨i, _, h⟩ => ⟨_, h⟩, fun ⟨p, h⟩ => ?_⟩
  have near : p.natAbs ≤ k + M := by
    rcases Nat.lt_or_ge (k+M) p.natAbs with c | c
    · rw [run_far quiet fin c, white] at h; exact absurd h (by decide)
    · exact c
  refine ⟨(p + 2*k + M).toNat, ?_, by show hit (run f s k _) = true; rw [show (((p + 2*k + M).toNat : Nat):Int) - 2*k - M = p by omega]; exact h⟩
  have a : b*((p + 2*k + M).toNat + 1) ≤ b*(3*k+2*M+1) := Nat.mul_le_mul_left b (by omega)
  have q := deep k
  have g : 2^(d+1+k+1) = 4*2^(d+k) := by rw [show d+1+k+1 = d+k+2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
  have := Nat.two_pow_pos (d+k)
  unfold Sweeper.places
  omega

end

/-- there is always room enough -/
theorem deep_enough (b M k : Nat) : 3*(b*(3*k+2*M+1)) ≤ 2^(9*b*(M+1)+k) := by
  have a : 3*k+2*M+1 ≤ 3*((M+1)*(k+1)) := by
    have : (M+1)*(k+1) = M*k + M + k + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  have c : 9*b*(M+1)*(k+1) ≤ 2^(9*b*(M+1)) * 2^k := Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) Nat.lt_two_pow_self
  rw [Nat.pow_add]
  refine Nat.le_trans ?_ c
  have := Nat.mul_le_mul_left b a
  rw [show 9*b*(M+1)*(k+1) = 3*(b*(3*((M+1)*(k+1)))) by
    rw [show b*(3*((M+1)*(k+1))) = 3*(b*((M+1)*(k+1))) by rw [Nat.mul_left_comm], ← Nat.mul_assoc 3 3, Nat.mul_assoc (9*b), Nat.mul_assoc 9]]
  omega

/-- **The block** of `5b+7` cells for the automaton `f` with colors of `b` bits. -/
def blockOf (b : Nat) (f : Nat → Nat → Nat → Nat) (hit : Nat → Bool) : Bool → (Nat → Bool) → Bool → Nat → Bool := (computer b f hit).rule

/-- **The start** for the first row `s`, which is white outside `-M, …, M`. The number `d` has to be large enough, for example `9*b*(M+1)` (`deep_enough`). -/
def startOf (b : Nat) (f : Nat → Nat → Nat → Nat) (hit : Nat → Bool) (d M : Nat) (s : Int → Nat) : Int → Bool := (computer b f hit).first d (firstPage b M s)

theorem start_finite (d : Nat) : FinConfig (startOf b f hit d M s) := first_finite _ _ _

section
variable (small : ∀ l c r, f l c r < 2^b) (quiet : f 0 0 0 = 0) (colors : ∀ p, s p < 2^b) (fin : ∀ p : Int, M < p.natAbs → s p = 0)
include small quiet colors fin

/-- **A finite block in a Rule 90 world computes every cellular automaton.** The automaton `f` has colors of `b` bits, and white stays white. The block `blockOf b f hit` has
`5b+7` cells, and it does not depend on the first row. From the start `startOf b f hit d M s`, which has finitely many black cells, the cell `5b+6` shows every later row of the
automaton, one after another: the bit `j` of the color of the cell `p` in the row `k` at the tick `2^(d+k+1) + 3*(b*(p+2k+M) + j) + 1 - 2^(d+2)`. -/
theorem computes (hb : 1 ≤ b) {d : Nat} (deep : ∀ k, 3*(b*(3*k+2*M+1)) ≤ 2^(d+k)) {k j t : Nat} {p : Int} (hk : 1 ≤ k) (hp : p.natAbs ≤ k + M) (hj : j < b)
    (ht : t + 2^(d+2) = 2^(d+k+1) + 3*(b*(p + 2*k + M).toNat + j) + 1) :
    evolve (5*b+6) (blockOf b f hit) (startOf b f hit d M s) t ((5*b+6 : Nat):Int) = (run f s k p).testBit j := by
  obtain ⟨k, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  have a : b*(p + 2*((k+1 : Nat):Int) + M).toNat + b ≤ b*(3*(k+1)+2*M+1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left b (by omega)
  have q := deep (k+1)
  have g : 2^(d+(k+1)) * 2 = 2^(d+k+2) := (Nat.pow_succ 2 (d+k+1)).symm
  have sh := (sweeps (computer b f hit) d (firstPage b M s) (fun k l h => page_white small quiet colors fin hb deep _ _ _ h)
    (k := k) (u := 3*(b*(p + 2*((k+1 : Nat):Int) + M).toNat + j)) (t := t) (by omega) (by rw [show d+k+2 = d+(k+1)+1 by omega]; omega)).tape
  refine Eq.trans sh ?_
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide)]
  show (decide (0 = 0) && ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).1 _) = _
  rw [pages_eq small quiet colors fin hb (d+1) (k+1) _ _ hj, decide_eq_true rfl, Bool.true_and]
  show (run f s (k+1) _).testBit j = _
  congr 2; omega

/-- The column `1`: a pulse of three ticks at the beginning of a page, if there was a marked color in the last row that was read. -/
theorem pulse (hb : 1 ≤ b) (white : hit 0 = false) {d : Nat} (deep : ∀ k, 3*(b*(3*k+2*M+1)) ≤ 2^(d+k)) {k u t : Nat} (hu : u < 2^(d+k+3))
    (ht : t + 2^(d+2) = 2^(d+k+3) + u + 1) :
    evolve (5*b+6) (blockOf b f hit) (startOf b f hit d M s) t 1 = true ↔ u < 3 ∧ ∃ p, hit (run f s k p) = true := by
  have sh := (sweeps (computer b f hit) d (firstPage b M s) (fun k l h => page_white small quiet colors fin hb deep _ _ _ h)
    (k := k+1) (u := u) (t := t) hu ht).control 0 (show 0 < 5*b+3 by omega)
  have e : evolve (5*b+6) (blockOf b f hit) (startOf b f hit d M s) t 1 = (computer b f hit).state ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).2
      ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).1 (u/3) 2 := Eq.trans sh (mask_at (show 0 < 5*b+3 by omega))
  rw [e, ← end_bit (hit := hit) small quiet colors fin hb white deep k]
  rcases Nat.eq_zero_or_pos (u/3) with z | z
  · rw [z]
    have : (computer b f hit).state ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).2 ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).1 0 2 =
      ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).2 1 := by
      show mask (5*b+3) ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).2 1 = _
      exact mask_at (by omega)
    rw [this]; exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · obtain ⟨i, hi⟩ : ∃ i, u/3 = i+1 := ⟨u/3-1, by omega⟩
    rw [hi]
    have : (computer b f hit).state ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).2 ((computer b f hit).pages (d+1) (firstPage b M s) (k+1)).1 (i+1) 2 = false :=
      mask_at (show 2 < 5*b+3 by omega)
    rw [this]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩

/-- **When does one column repeat?** The column `1` of the block is eventually periodic if and only if only finitely many rows of the automaton contain a marked color. -/
theorem periodic_iff (hb : 1 ≤ b) (white : hit 0 = false) {d : Nat} (deep : ∀ k, 3*(b*(3*k+2*M+1)) ≤ 2^(d+k)) :
    EventuallyPeriodic (fun t => evolve (5*b+6) (blockOf b f hit) (startOf b f hit d M s) t 1) ↔ ∃ K, ∀ k, K ≤ k → ∀ p, hit (run f s k p) = false := by
  constructor
  · rintro ⟨T, P, hP, h⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨k, hk, p, hp⟩ : ∃ k, T+P+1 ≤ k ∧ ∃ p, hit (run f s k p) = true := by
      apply Classical.byContradiction
      intro c
      exact no ⟨T+P+1, fun k hk p => by
        cases e : hit (run f s k p) with
        | false => rfl
        | true => exact (c ⟨k, hk, p, e⟩).elim⟩
    have a := @Nat.lt_two_pow_self k
    have g : 2^(d+k+3) = 2^(d+2) * (2*2^k) := by rw [show d+k+3 = (d+2)+(k+1) by omega, Nat.pow_add, pow_succ' k]
    have one := Nat.two_pow_pos (d+2)
    have m : 2^(d+2) + 2*2^k ≤ 2^(d+2) * (2*2^k) + 1 := by
      obtain ⟨u, hu⟩ : ∃ u, 2^(d+2) = u+1 := ⟨2^(d+2)-1, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, 2*2^k = v+1 := ⟨2*2^k-1, by omega⟩
      rw [hu, hv, Nat.add_mul, Nat.mul_add]; omega
    have four : 4 ≤ 2^(d+2) := by rw [Nat.pow_add]; have := Nat.two_pow_pos d; omega
    have big : 4*(2*2^k) ≤ 2^(d+2) * (2*2^k) := Nat.mul_le_mul_right _ four
    obtain ⟨t, ht⟩ : ∃ t, t + 2^(d+2) = 2^(d+k+3) + 0 + 1 := ⟨2^(d+k+3) + 1 - 2^(d+2), by omega⟩
    have yes := (pulse small quiet colors fin hb white deep (k := k) (u := 0) (by omega) ht).2 ⟨by omega, p, hp⟩
    have same : evolve (5*b+6) (blockOf b f hit) (startOf b f hit d M s) (t+3*P) 1 = true := by
      have h1 := h t (by omega)
      have h2 := h (t+P) (by omega)
      have h3 := h (t+P+P) (by omega)
      simp only at h1 h2 h3
      rw [show t+3*P = t+P+P+P by omega, h3, h2, h1]; exact yes
    have := ((pulse small quiet colors fin hb white deep (k := k) (u := 3*P) (by omega) (by omega)).1 same).1
    omega
  · rintro ⟨K, h⟩
    have dark : ∀ t, 2^(d+K+4) ≤ t → evolve (5*b+6) (blockOf b f hit) (startOf b f hit d M s) t 1 = false := fun t ht => by
      have pos := Nat.two_pow_pos (d+2)
      have pos' := Nat.two_pow_pos (d+K+4)
      obtain ⟨lo, up⟩ := (Nat.log2_eq_iff (n := t + 2^(d+2) - 1) (by omega)).1 rfl
      have big : d+K+4 ≤ (t + 2^(d+2) - 1).log2 := (Nat.le_log2 (by omega)).2 (by omega)
      obtain ⟨k, hk⟩ : ∃ k, (t + 2^(d+2) - 1).log2 = d+k+3 := ⟨(t + 2^(d+2) - 1).log2 - d - 3, by omega⟩
      rw [hk] at lo up
      have e : 2^(d+k+3+1) = 2*2^(d+k+3) := pow_succ' _
      cases c : evolve (5*b+6) (blockOf b f hit) (startOf b f hit d M s) t 1 with
      | false => rfl
      | true =>
        obtain ⟨_, p, hp⟩ := (pulse small quiet colors fin hb white deep (k := k) (u := t + 2^(d+2) - 1 - 2^(d+k+3)) (by omega) (by omega)).1 c
        rw [h k (by omega) p] at hp; exact absurd hp (by decide)
    exact ⟨2^(d+K+4), 1, by decide, fun t ht => by show evolve _ _ _ (t+1) 1 = evolve _ _ _ t 1; rw [dark t ht, dark (t+1) (by omega)]⟩

end

/-! ### Turing machines -/

section
variable (M : Machine)

/-- The color of a cell of the tape with the symbol `a`: it also tells the state, if the head is here. -/
def colorOf (h : Option (Fin (M.q+1))) (a : Fin (M.s+3)) : Nat := (M.s+3) * (match h with | none => 0 | some p => p.val+1) + a.val

def symbolOf (c : Nat) : Fin (M.s+3) := ⟨c % (M.s+3), Nat.mod_lt _ (by omega)⟩

def headOf (c : Nat) : Option (Fin (M.q+1)) := if h : 1 ≤ c/(M.s+3) ∧ c/(M.s+3) ≤ M.q+1 then some ⟨c/(M.s+3)-1, by omega⟩ else none

theorem symbolOf_colorOf (h : Option (Fin (M.q+1))) (a : Fin (M.s+3)) : symbolOf M (colorOf M h a) = a := by
  apply Fin.ext
  show (_ + a.val) % (M.s+3) = a.val
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]

theorem headOf_colorOf (h : Option (Fin (M.q+1))) (a : Fin (M.s+3)) : headOf M (colorOf M h a) = h := by
  have e : colorOf M h a / (M.s+3) = match h with | none => 0 | some p => p.val+1 := by
    show (_ + a.val) / (M.s+3) = _
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  cases h with
  | none => exact dite_eq_right (by rw [e]; simp)
  | some p =>
    have := p.isLt
    have c : 1 ≤ colorOf M (some p) a / (M.s+3) ∧ colorOf M (some p) a / (M.s+3) ≤ M.q+1 := by rw [e]; simp; omega
    unfold headOf
    rw [dite_eq_left c]; congr 1; apply Fin.ext
    show colorOf M (some p) a / (M.s+3) - 1 = p.val
    rw [e]; simp

/-- What the head on this cell does: the next state, the new symbol and the move. There is nothing to do without a head, and nothing if the machine halts. -/
def act (c : Nat) : Option (Fin (M.q+1) × Fin (M.s+3) × Move) :=
  match headOf M c with
  | none => none
  | some p => match M.δ p (symbolOf M c) with
    | .inl _ => none
    | .inr r => some r

/-- the next state, if the head leaves this cell in the direction `d` -/
def leaves (c : Nat) (d : Move) : Option (Fin (M.q+1)) :=
  match act M c, d with
  | some (p, _, .left), .left => some p
  | some (p, _, .stay), .stay => some p
  | some (p, _, .right), .right => some p
  | _, _ => none

/-- the symbol on this cell after the step -/
def leftBehind (c : Nat) : Fin (M.s+3) := match act M c with
  | none => symbolOf M c
  | some (_, a, _) => a

/-- **A Turing machine as a cellular automaton:** the head comes from the left, stays, or comes from the right. When the machine halts, the head disappears. -/
def tmRule (l c r : Nat) : Nat := colorOf M ((leaves M l .right).or ((leaves M c .stay).or (leaves M r .left))) (leftBehind M c)

/-- the configuration as a row of colors -/
def rowOf (c : Cfg M) (p : Int) : Nat := colorOf M (if p = c.head then some c.state else none) (c.tape p)

/-- the number of bits of a color -/
def bits : Nat := ((M.s+3)*(M.q+2)).log2 + 1

theorem colorOf_lt (h : Option (Fin (M.q+1))) (a : Fin (M.s+3)) : colorOf M h a < 2^(bits M) := by
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt Nat.lt_log2_self)
  have ha := a.isLt
  have : (M.s+3) * (match h with | none => 0 | some p => p.val+1) ≤ (M.s+3)*(M.q+1) := Nat.mul_le_mul_left _ (by
    cases h with
    | none => exact Nat.zero_le _
    | some p => exact p.isLt)
  have e : (M.s+3)*(M.q+2) = (M.s+3)*(M.q+1) + (M.s+3) := Nat.mul_succ _ _
  unfold colorOf
  omega

theorem act_none {h : Option (Fin (M.q+1))} {a : Fin (M.s+3)} (e : h = none) : act M (colorOf M h a) = none := by
  unfold act; rw [headOf_colorOf, e]

theorem act_some {p : Fin (M.q+1)} {a : Fin (M.s+3)} {o : Fin (M.q+1) × Fin (M.s+3) × Move} (e : M.δ p a = .inr o) : act M (colorOf M (some p) a) = some o := by
  unfold act; rw [headOf_colorOf, symbolOf_colorOf]; simp only [e]

theorem act_halt {p : Fin (M.q+1)} {a : Fin (M.s+3)} {b : Bool} (e : M.δ p a = .inl b) : act M (colorOf M (some p) a) = none := by
  unfold act; rw [headOf_colorOf, symbolOf_colorOf]; simp only [e]

theorem leaves_none {c : Nat} (d : Move) (e : act M c = none) : leaves M c d = none := by unfold leaves; rw [e]

theorem leftBehind_none {c : Nat} (e : act M c = none) : leftBehind M c = symbolOf M c := by unfold leftBehind; rw [e]

theorem act_zero : act M 0 = none := act_none M (h := none) (a := ⟨0, by omega⟩) rfl

theorem symbolOf_zero : colorOf M none (symbolOf M 0) = 0 := congrArg (colorOf M none) (symbolOf_colorOf M none ⟨0, by omega⟩)

/-- without a head nothing changes -/
theorem rest {l c r : Nat} (hl : act M l = none) (hc : act M c = none) (hr : act M r = none) : tmRule M l c r = colorOf M none (symbolOf M c) := by
  unfold tmRule; rw [leaves_none M _ hl, leaves_none M _ hc, leaves_none M _ hr, leftBehind_none M hc]; rfl

/-- **One step of the machine is one step of the automaton.** -/
theorem step_row {c c' : Cfg M} (h : c.step = .inr c') (p : Int) : tmRule M (rowOf M c (p-1)) (rowOf M c p) (rowOf M c (p+1)) = rowOf M c' p := by
  have away : ∀ i, i ≠ c.head → act M (rowOf M c i) = none := fun i hi => act_none M (ite_eq_right hi)
  unfold Cfg.step at h
  cases e : M.δ c.state (c.tape c.head) with
  | inl b => simp only [e] at h; cases h
  | inr o =>
    obtain ⟨q, a, d⟩ := o
    simp only [e] at h
    cases h
    have here : act M (rowOf M c c.head) = some (q, a, d) := by unfold rowOf; rw [ite_eq_left rfl]; exact act_some M e
    have sym : ∀ i, i ≠ c.head → leftBehind M (rowOf M c i) = c.tape i := fun i hi => by
      rw [leftBehind_none M (away i hi)]; exact symbolOf_colorOf M _ _
    have symh : leftBehind M (rowOf M c c.head) = a := by unfold leftBehind; rw [here]
    have out : ∀ i m, i ≠ c.head → leaves M (rowOf M c i) m = none := fun i m hi => leaves_none M m (away i hi)
    have outh : ∀ m, leaves M (rowOf M c c.head) m = leaves M (rowOf M c c.head) m := fun _ => rfl
    unfold tmRule
    show _ = colorOf M (if p = d.apply c.head then some q else none) (if p = c.head then a else c.tape p)
    by_cases h0 : p = c.head
    · subst h0
      rw [out _ _ (by omega), out (c.head+1) _ (by omega), symh, ite_eq_left rfl]
      unfold leaves; rw [here]
      cases d
      · rw [ite_eq_right (by show ¬ c.head = c.head - 1; omega)]; rfl
      · rw [ite_eq_left (show c.head = Move.stay.apply c.head from rfl)]; rfl
      · rw [ite_eq_right (by show ¬ c.head = c.head + 1; omega)]; rfl
    · rw [out p _ h0, sym p h0, ite_eq_right h0]
      by_cases h1 : p - 1 = c.head
      · rw [out (p+1) _ (by omega), h1]
        unfold leaves; rw [here]
        cases d
        · rw [ite_eq_right (by show ¬ p = c.head - 1; omega)]; rfl
        · rw [ite_eq_right (by show ¬ p = c.head; omega)]; rfl
        · rw [ite_eq_left (by show p = c.head + 1; omega)]; rfl
      · rw [out (p-1) _ h1]
        by_cases h2 : p + 1 = c.head
        · rw [h2]
          unfold leaves; rw [here]
          cases d
          · rw [ite_eq_left (by show p = c.head - 1; omega)]; rfl
          · rw [ite_eq_right (by show ¬ p = c.head; omega)]; rfl
          · rw [ite_eq_right (by show ¬ p = c.head + 1; omega)]; rfl
        · rw [out (p+1) _ h2, ite_eq_right (by cases d <;> simp only [Move.apply] <;> omega)]; rfl

/-- when the machine halts, the head disappears -/
theorem halt_row {c : Cfg M} {b : Bool} (h : c.step = .inl b) (p : Int) : tmRule M (rowOf M c (p-1)) (rowOf M c p) (rowOf M c (p+1)) = colorOf M none (c.tape p) := by
  have none_acts : ∀ i, act M (rowOf M c i) = none := fun i => by
    by_cases hi : i = c.head
    · unfold Cfg.step at h
      cases e : M.δ c.state (c.tape c.head) with
      | inl b => unfold rowOf; rw [hi, ite_eq_left rfl]; exact act_halt M e
      | inr o => simp only [e] at h; cases h
    · exact act_none M (ite_eq_right hi)
  rw [rest M (none_acts _) (none_acts _) (none_acts _)]; congr 1; exact symbolOf_colorOf M _ _

/-- the marked colors: a head is here -/
def headHere (c : Nat) : Bool := (headOf M c).isSome

/-- the automaton shows the run of the machine, and after the halt a row without a head -/
theorem run_row (n k : Nat) : (∃ c, M.run n k = .inr c ∧ ∀ p, run (tmRule M) (rowOf M (M.init n)) k p = rowOf M c p) ∨
    ∃ (b : Bool) (tape : Int → Fin (M.s+3)), M.run n k = .inl b ∧ ∀ p, run (tmRule M) (rowOf M (M.init n)) k p = colorOf M none (tape p) := by
  induction k with
  | zero => exact Or.inl ⟨_, rfl, fun p => rfl⟩
  | succ k ih =>
    rcases ih with ⟨c, r, h⟩ | ⟨b, tape, r, h⟩
    · cases e : c.step with
      | inl b => exact Or.inr ⟨b, c.tape, by rw [Machine.run, r]; exact e, fun p => by rw [run, h, h, h]; exact halt_row M e p⟩
      | inr c' => exact Or.inl ⟨c', by rw [Machine.run, r]; exact e, fun p => by rw [run, h, h, h]; exact step_row M e p⟩
    · exact Or.inr ⟨b, tape, by rw [Machine.run, r], fun p => by
        rw [run, h, h, h, rest M (act_none M rfl) (act_none M rfl) (act_none M rfl), symbolOf_colorOf]⟩

/-- **The block for the Turing machine `M`.** It has `5 * bits M + 7` cells. -/
def machineBlock : Bool → (Nat → Bool) → Bool → Nat → Bool := blockOf (bits M) (tmRule M) (headHere M)

/-- **The start for the input `n`.** -/
def machineStart (n : Nat) : Int → Bool := startOf (bits M) (tmRule M) (headHere M) (9 * bits M * (n+1)) n (rowOf M (M.init n))

theorem machineStart_finite (n : Nat) : FinConfig (machineStart M n) := start_finite _

/-- **Halting is a question about one column.** For every Turing machine `M` of Problem 3 and every input `n`: the column `1` of the block `machineBlock M` is eventually periodic
from the start `machineStart M n`, which has finitely many black cells, if and only if `M` halts on `n`. The block does not depend on the input. -/
theorem periodic_iff_halts (n : Nat) :
    EventuallyPeriodic (fun t => evolve (5 * bits M + 6) (machineBlock M) (machineStart M n) t 1) ↔ ∃ t a, M.run n t = .inl a := by
  have quiet : tmRule M 0 0 0 = 0 := (rest M (act_zero M) (act_zero M) (act_zero M)).trans (symbolOf_zero M)
  have white : headHere M 0 = false := congrArg Option.isSome (headOf_colorOf M none ⟨0, by omega⟩)
  have fin : ∀ p : Int, n < p.natAbs → rowOf M (M.init n) p = 0 := fun p hp => by
    show colorOf M (if p = 0 then _ else none) (if 0 ≤ p ∧ 2^p.toNat ≤ n then _ else ⟨0, by omega⟩) = 0
    have a := @Nat.lt_two_pow_self p.toNat
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  have law := periodic_iff (f := tmRule M) (s := rowOf M (M.init n)) (b := bits M) (M := n) (hit := headHere M) (fun l c r => colorOf_lt M _ _) quiet
    (fun p => colorOf_lt M _ _) fin (Nat.le_add_left 1 _) white (d := 9 * bits M * (n+1)) (deep_enough (bits M) n)
  refine Iff.trans law ⟨fun ⟨K, h⟩ => ?_, fun ⟨t, a, h⟩ => ⟨t, fun k hk p => ?_⟩⟩
  · rcases run_row M n K with ⟨c, _, r⟩ | ⟨b, _, r, _⟩
    · have := h K (Nat.le_refl _) c.head
      rw [r] at this
      unfold headHere rowOf at this
      rw [headOf_colorOf, ite_eq_left rfl] at this; exact Bool.noConfusion this
    · exact ⟨K, b, r⟩
  · have stays : ∀ j, M.run n (t+j) = .inl a := fun j => by
      induction j with
      | zero => exact h
      | succ j ih => rw [← Nat.add_assoc, Machine.run, ih]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rcases run_row M n (t+j) with ⟨c, r, _⟩ | ⟨b, tape, _, r⟩
    · rw [stays j] at r; cases r
    · rw [r]; unfold headHere; rw [headOf_colorOf]; rfl

end

end Ruliology.CellularAutomata.Rule30BlockMachines
