module

public import Ruliology.CellularAutomata.Rule30FarFolds
public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30FiniteStrips

/-!
# Checks for the folds beside one repeated word

Take a row with a leftmost black cell in which column `i` repeats a word `w` from some tick on. Three finite checks give that XORs of the
cell `i + b` with cells on the left are not eventually periodic. The right side is arbitrary.

* **The strips that remain** (`Late`, `late_mem`). Start with all strips of `H` cells right of the column and apply the letters of the word,
  with both values for the cell beyond the strip. Every late row has one of the strips that remain. The outer cells are then forgotten.
* **Any function in between** (`not_periodic_of_follows`). The cells `i - a` are a function of the place in the word and the first `a` cells
  on the right (`west`). If beside the strips that remain the cells `i - b` and `i - b - 1` depend only on the first `b - 1` of them, the XOR
  of the cell `i + b` with a function of the cells `i - b - 1, …, i + b - 1` is not eventually periodic
  (`Rule30FarFolds.not_periodic_of_west`). If no white diagonal of `K` cells remains, this holds for every `b > K` (`not_periodic_of_noDiag`).
* **One pair of cells** (`not_periodic_of_ranked`). Compare the strips at the ticks `t` and `t + d`, for a common period `d` of the word and of
  the XOR of the cells `i - a` and `i + b`. A rank of the pair never rises. Once it is constant, it tells at each white letter whether the
  cells `i + 1` at `t` and `t + d` differ. So they have the period `2 d` at the white letters, against `Rule30FiniteMaskedJen.masked_jen`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ShortFolds
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30FastImage
open Rule30StripCertificates (fullSet stripStep stripStep_lt testBit_stripStep allBelow allBelow_spec antitone_eventually_const)
open Rule30FiniteStrips (encRow enc_encRow enc_step testBit_encRow)
open Rule30CoincidentForks (liveDiag)
open Rule30FarFolds (hist)

/-! ### The right side after a long time -/

/-- The letter of the repeated word `w` at tick `t`. -/
def letter (w : List Bool) (t : Nat) : Bool := w.getD (t % w.length) false

/-- The strips of `H` cells that are possible after `n` letters of the word. -/
def run (w : List Bool) (H : Nat) : Nat → Nat
  | 0 => fullSet H
  | n + 1 => fimage H (letter w n) (run w H n)

/-- Forget the outer `d` cells of the strips of a set. -/
def proj (k : Nat) : Nat → Nat → Nat
  | 0, S => S
  | d + 1, S => proj k d (S ||| S >>> 2 ^ (k + d))

theorem proj_mem {k : Nat} : ∀ {d S r : Nat}, r < 2 ^ (k + d) → S.testBit r = true → (proj k d S).testBit (r % 2 ^ k) = true
  | 0, S, r, hr, h => by rw [Nat.mod_eq_of_lt (by simpa using hr)]; exact h
  | d + 1, S, r, hr, h => by
    have e : r % 2 ^ (k + d) % 2 ^ k = r % 2 ^ k := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_right k d))
    rw [← e]
    show (proj k d _).testBit _ = true
    refine proj_mem (d := d) (Nat.mod_lt _ (Nat.two_pow_pos _)) ?_
    rw [Nat.testBit_or, Nat.testBit_shiftRight]
    rw [← Nat.add_assoc, Nat.pow_succ] at hr
    by_cases l : r < 2 ^ (k + d)
    · rw [Nat.mod_eq_of_lt l, h, Bool.true_or]
    · rw [show 2 ^ (k + d) + r % 2 ^ (k + d) = r by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega, h, Bool.or_true]

theorem encRow_mod (x : Int → Bool) (t : Nat) (j : Int) {k n : Nat} (h : k ≤ n) : encRow x t j n % 2 ^ k = encRow x t j k := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_mod_two_pow, testBit_encRow, testBit_encRow, ← Bool.and_assoc]
  congr 1
  simp only [← Bool.decide_and, decide_eq_decide]
  omega

variable {x : Int → Bool} {i : Int} {w : List Bool} {T : Nat}

theorem run_mem {H t : Nat} : ∀ n, (∀ s, s < n → evol x (t + s) i = letter w s) →
    (run w H n).testBit (encRow x (t + n) i H) = true
  | 0, _ => by rw [run, testBit_fullSet]; exact decide_eq_true (enc_encRow H _ i).1
  | n + 1, h => by
    have ih := run_mem (H := H) n fun s hs => h s (by omega)
    have e := enc_step (enc_encRow (x := x) H (t + n) i)
    have same : encRow x (t + (n + 1)) i H = stripStep H (letter w n) (evol x (t + n) (i + 1 + H)) (encRow x (t + n) i H) := by
      rw [← h n (by omega)]
      apply Nat.eq_of_testBit_eq
      intro m
      by_cases hm : m < H
      · rw [e.2 m hm, (enc_encRow H _ i).2 m hm]; rfl
      · have p : 2 ^ H ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (enc_encRow H _ i).1 p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e.1 p)]
    rw [run, same]
    exact fimage_mem (enc_encRow H _ i).1 ih _

/-- Column `i` reads the word `w` from tick `T` on. -/
def Reads (x : Int → Bool) (i : Int) (w : List Bool) (T : Nat) : Prop := ∀ t, T ≤ t → evol x t i = letter w (t - T)

theorem letter_add (w : List Bool) (m n : Nat) : letter w (m * w.length + n) = letter w n := by
  rw [letter, letter, Nat.mul_comm, Nat.mul_add_mod]

theorem letter_mod (w : List Bool) (m n : Nat) : letter w (m % w.length + n) = letter w (m + n) := by
  rw [letter, letter, Nat.mod_add_mod]

/-- `base` has the strips of `k` cells that are possible at each place of the word after `m` repetitions, computed with `k + d` cells. -/
def Late (w : List Bool) (d m k : Nat) (base : List Nat) : Prop :=
  ∀ p, p < w.length → proj k d (run w (k + d) (m * w.length + p)) % 2 ^ 2 ^ k = base.getD p 0

theorem late_mem {d m k : Nat} {base : List Nat} (hw : 0 < w.length) (h : Reads x i w T) (l : Late w d m k base) {t : Nat}
    (ht : T + m * w.length ≤ t) : (base.getD ((t - T) % w.length) 0).testBit (encRow x t i k) = true := by
  have hp := Nat.mod_lt (t - T) hw
  have split := Nat.div_add_mod (t - T) w.length
  have hm : m ≤ (t - T) / w.length := (Nat.le_div_iff_mul_le hw).2 (by omega)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hm
  rw [← l _ hp, ← encRow_mod x t i (Nat.le_add_right k d)]
  have s : t = T + c * w.length + (m * w.length + (t - T) % w.length) := by
    rw [hc, Nat.mul_comm, Nat.add_mul] at split; omega
  rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos k)), Bool.true_and]
  refine proj_mem (enc_encRow _ _ i).1 ?_
  have r := run_mem (x := x) (i := i) (w := w) (H := k + d) (t := T + c * w.length) (m * w.length + (t - T) % w.length) fun a _ => by
    rw [h _ (by omega), show T + c * w.length + a - T = c * w.length + a by omega, letter_add]
  rwa [← s] at r

/-- The sets of narrower strips. -/
def cut (k d : Nat) (base : List Nat) : List Nat := base.map (proj k d)

theorem cut_mem {k d : Nat} {base : List Nat} {p t : Nat} (h : (base.getD p 0).testBit (encRow x t i (k + d)) = true) :
    ((cut k d base).getD p 0).testBit (encRow x t i k) = true := by
  have e : (cut k d base).getD p 0 = proj k d (base.getD p 0) := by
    rw [cut, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hp : p < base.length
    · rw [List.getElem?_eq_getElem hp]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h; simp at h
  rw [e, ← encRow_mod x t i (Nat.le_add_right k d)]
  exact proj_mem (enc_encRow _ _ i).1 h

/-! ### The cells on the left -/

/-- The cells `a` and `a - 1` places left of the column, from the place in the word and the strip on the right. -/
def west (w : List Bool) (K : Nat) : Nat → Nat → Nat → Bool × Bool
  | 0, p, r => (letter w p, r.testBit 0)
  | a + 1, p, r => ((west w K a (p + 1) (stripStep K (letter w p) false r)).1 ^^ ((west w K a p r).1 || (west w K a p r).2),
      (west w K a p r).1)

theorem west_mod (w : List Bool) (K : Nat) : ∀ a p r, west w K a (p % w.length) r = west w K a p r
  | 0, p, r => by rw [west, west]; exact congrArg (·, _) (letter_mod w p 0)
  | a + 1, p, r => by
    have l : letter w (p % w.length) = letter w p := letter_mod w p 0
    have n : ∀ r, west w K a (p % w.length + 1) r = west w K a (p + 1) r := fun r => by
      rw [← west_mod w K a (p % w.length + 1), Nat.mod_add_mod, west_mod]
    rw [west, west, west_mod w K a p r, l, n]

/-- The first `n` cells of the strip `r` are those of the row at tick `t`. -/
def Fits (x : Int → Bool) (i : Int) (n t r : Nat) : Prop := ∀ k, k < n → r.testBit k = evol x t (i + 1 + k)

theorem fits_encRow (x : Int → Bool) (i : Int) (K t : Nat) : Fits x i K t (encRow x t i K) := (enc_encRow K t i).2

theorem Fits.step {n K t r : Nat} (f : Fits x i (n + 1) t r) (hr : r < 2 ^ K) (hn : n < K) :
    Fits x i n (t + 1) (stripStep K (evol x t i) false r) := fun k hk => by
  rw [testBit_stripStep K _ _ r hr k (by omega), ite_eq_right (show ¬ k + 1 = K by omega), f k (by omega), f (k + 1) (by omega)]
  show _ = rule (evol x t (i + 1 + k - 1)) (evol x t (i + 1 + k)) (evol x t (i + 1 + k + 1))
  congr 1
  · by_cases z : k = 0
    · subst z; simp
    · rw [ite_eq_right z, f (k - 1) (by omega)]; congr 1; omega
  · congr 1; omega

theorem west_eq (h : Reads x i w T) {K : Nat} : ∀ a t r, T ≤ t → a ≤ K → r < 2 ^ K → Fits x i a t r →
    (west w K a (t - T) r).1 = evol x t (i - a) ∧ (1 ≤ a → (west w K a (t - T) r).2 = evol x t (i - a + 1))
  | 0, t, r, ht, _, _, _ => ⟨by rw [west, ← h t ht]; simp, fun h => by omega⟩
  | a + 1, t, r, ht, ha, hr, f => by
    have now := west_eq h a t r ht (by omega) hr fun k hk => f k (by omega)
    have next := (west_eq h a (t + 1) _ (by omega) (by omega) (stripStep_lt K _ _ _) (f.step hr (by omega))).1
    have e := evol_left x t (i - a)
    rw [h t ht, show t + 1 - T = t - T + 1 by omega] at next
    refine ⟨?_, fun _ => by rw [west, now.1, show i - ((a + 1 : Nat) : Int) + 1 = i - a by omega]⟩
    have second : (west w K a (t - T) r).2 = evol x t (i - a + 1) := by
      cases a with
      | zero => rw [west, f 0 (by omega), show i + 1 + ((0 : Nat) : Int) = i - ((0 : Nat) : Int) + 1 by omega]
      | succ a => exact now.2 (by omega)
    rw [west, now.1, second, next, show i - ((a + 1 : Nat) : Int) = i - a - 1 by omega, e]

/-! ### Large distances: any function of the cells in between -/

/-- The cells `b` and `b + 1` places left of the column depend only on the first `b - 1` cells on the right. -/
def follows (w : List Bool) (b : Nat) (base : List Nat) : Bool :=
  allBelow (fun p => allBelow (fun r => allBelow (fun s =>
    !(base.getD p 0).testBit (r + 2 ^ (b - 1) * (s % 4)) || !(base.getD p 0).testBit (r + 2 ^ (b - 1) * (s / 4)) ||
      ((west w (b + 1) b p (r + 2 ^ (b - 1) * (s % 4))).1 == (west w (b + 1) b p (r + 2 ^ (b - 1) * (s / 4))).1 &&
        (west w (b + 1) (b + 1) p (r + 2 ^ (b - 1) * (s % 4))).1 == (west w (b + 1) (b + 1) p (r + 2 ^ (b - 1) * (s / 4))).1))
    16) (2 ^ (b - 1))) w.length

/-- The strip `r` leads to a white diagonal of `n` cells that ends at a white letter. -/
def diag (w : List Bool) (K : Nat) : Nat → Nat → Nat → Bool
  | 0, p, _ => !letter w p
  | n + 1, p, r => !r.testBit n && diag w K n (p + 1) (stripStep K (letter w p) false r)

theorem diag_mod (w : List Bool) (K : Nat) : ∀ n p r, diag w K n (p % w.length) r = diag w K n p r
  | 0, p, r => by rw [diag, diag]; exact congrArg (!·) (letter_mod w p 0)
  | n + 1, p, r => by
    rw [diag, diag, show letter w (p % w.length) = letter w p from letter_mod w p 0, ← diag_mod w K n (p % w.length + 1),
      Nat.mod_add_mod, diag_mod]

theorem diag_true (h : Reads x i w T) {K : Nat} : ∀ n t r, T ≤ t → n ≤ K → r < 2 ^ K → Fits x i n t r →
    (∀ s, s < n → evol x (t + s) (i + (n - s : Nat)) = false) → evol x (t + n) i = false → diag w K n (t - T) r = true
  | 0, t, r, ht, _, _, _, _, e => by rw [diag, ← h t ht]; simpa using e
  | n + 1, t, r, ht, hn, hr, f, d, e => by
    have first := d 0 (by omega)
    rw [diag, f n (by omega), show i + 1 + (n : Int) = i + (n + 1 - 0 : Nat) by omega]
    rw [Nat.add_zero] at first
    rw [first, ← h t ht, show t - T + 1 = t + 1 - T by omega]
    refine diag_true h n (t + 1) _ (by omega) (by omega) (stripStep_lt K _ _ _) (f.step hr (by omega)) (fun s hs => ?_) ?_
    · have := d (s + 1) (by omega)
      rwa [show n + 1 - (s + 1) = n - s by omega, show t + (s + 1) = t + 1 + s by omega] at this
    · rwa [show t + 1 + n = t + (n + 1) by omega]

/-- No white diagonal of `K` cells ends at a white letter. -/
def noDiag (w : List Bool) (K : Nat) (base : List Nat) : Bool :=
  allBelow (fun p => allBelow (fun r => !(base.getD p 0).testBit r || !diag w K K p r) (2 ^ K)) w.length

/-! ### Small distances: pairs of ticks -/

/-- The XOR of the cells `a` places left and `b` places right of the column. -/
def fold (w : List Bool) (k a b p r : Nat) : Bool := (west w k a p r).1 ^^ r.testBit (b - 1)

/-- The rank of a pair, from a table with `n` bits for each entry. -/
def rank (k n table p r s : Nat) : Nat := (table >>> (n * (r + 2 ^ k * (s + 2 ^ k * p)))) % 2 ^ n

/-- Two possible strips with the same fold. -/
def pair (w : List Bool) (base : List Nat) (k a b p r s : Nat) : Bool :=
  (base.getD p 0).testBit r && (base.getD p 0).testBit s && fold w k a b p r == fold w k a b p s

/-- The rank of a pair never rises, and it tells at each white letter whether the first cells on the right differ. -/
def ranked (w : List Bool) (base : List Nat) (k a b n table mask : Nat) : Bool :=
  allBelow (fun p => allBelow (fun r => allBelow (fun s => !pair w base k a b p r s ||
    ((letter w p || (r.testBit 0 ^^ s.testBit 0) == mask.testBit (rank k n table p r s * w.length + p)) &&
      allBelow (fun z =>
        !pair w base k a b ((p + 1) % w.length) (stripStep k (letter w p) (z.testBit 0) r) (stripStep k (letter w p) (z.testBit 1) s) ||
        decide (rank k n table ((p + 1) % w.length) (stripStep k (letter w p) (z.testBit 0) r)
          (stripStep k (letter w p) (z.testBit 1) s) ≤ rank k n table p r s)) 4)) (2 ^ k)) (2 ^ k)) w.length

theorem encRow_step (h : Reads x i w T) {t : Nat} (ht : T ≤ t) (K : Nat) :
    encRow x (t + 1) i K = stripStep K (letter w (t - T)) (evol x t (i + 1 + K)) (encRow x t i K) := by
  have e := enc_step (enc_encRow (x := x) K t i)
  rw [h t ht] at e
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < K
  · rw [e.2 m hm, (enc_encRow K _ i).2 m hm]
  · have p : 2 ^ K ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (enc_encRow K _ i).1 p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e.1 p)]

section
variable {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (hw : 0 < w.length) (h : Reads x i w T)
include hlo hzero hw h

omit hlo hzero in
theorem periodic_of_reads : ∀ t, T ≤ t → evol x (t + w.length) i = evol x t i := fun t ht => by
  rw [h _ (by omega), h t ht, show t + w.length - T = 1 * w.length + (t - T) by omega, letter_add]

/-- If the table is right, the XOR of the cells `i - a` and `i + b` is not eventually periodic. -/
theorem not_periodic_of_ranked {S : Nat} {k a b n table mask : Nat} {base : List Nat} (hT : T ≤ S)
    (l : ∀ t, S ≤ t → (base.getD ((t - T) % w.length) 0).testBit (encRow x t i k) = true) (ha : a ≤ k) (hb : 1 ≤ b) (hk : b ≤ k)
    (c : ranked w base k a b n table mask = true) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - a)) (evol x t (i + b)) := by
  rintro ⟨F, q, hq, f⟩
  obtain ⟨d, hd⟩ : ∃ d, d = q * w.length := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ Nat.mul_pos hq hw
  have place : ∀ t, T ≤ t → (t + d - T) % w.length = (t - T) % w.length := fun t ht => by
    rw [show t + d - T = t - T + w.length * q by rw [hd, Nat.mul_comm]; omega, Nat.add_mul_mod_self_left]
  have value : ∀ t, S ≤ t → fold w k a b ((t - T) % w.length) (encRow x t i k) = xor (evol x t (i - a)) (evol x t (i + b)) := by
    intro t ht
    rw [fold, west_mod, (west_eq h a t _ (by omega) ha (enc_encRow k t i).1 fun j hj => fits_encRow x i k t j (by omega)).1,
      fits_encRow x i k t (b - 1) (by omega), show i + 1 + ((b - 1 : Nat) : Int) = i + b by omega]
  have same : ∀ t, max S F ≤ t → pair w base k a b ((t - T) % w.length) (encRow x t i k) (encRow x (t + d) i k) = true := by
    intro t ht
    have p := periodic_mul (f := fun t => xor (evol x t (i - a)) (evol x t (i + b))) (T := F) f w.length t (by omega)
    have v := value (t + d) (by omega)
    have m := l (t + d) (by omega)
    rw [place t (by omega)] at v m
    rw [pair, l t (by omega), m, value t (by omega), v, hd, Nat.mul_comm, p]
    simp
  have check : ∀ t, max S F ≤ t → _ := fun t ht => by
    have g := allBelow_spec (allBelow_spec (allBelow_spec c ((t - T) % w.length) (Nat.mod_lt _ hw)) (encRow x t i k) (enc_encRow k t i).1)
      (encRow x (t + d) i k) (enc_encRow k _ i).1
    rw [same t ht, Bool.not_true, Bool.false_or, Bool.and_eq_true] at g
    exact g
  let rk : Nat → Nat := fun t => rank k n table ((t - T) % w.length) (encRow x t i k) (encRow x (t + d) i k)
  have down : ∀ t, max S F ≤ t → rk (t + 1) ≤ rk t := by
    intro t ht
    have g := allBelow_spec (check t ht).2 ((evol x t (i + 1 + k)).toNat + 2 * (evol x (t + d) (i + 1 + k)).toNat)
      (by have := (evol x t (i + 1 + k)).toNat_lt; have := (evol x (t + d) (i + 1 + k)).toNat_lt; omega)
    have bits : ∀ a b : Bool, (a.toNat + 2 * b.toNat).testBit 0 = a ∧ (a.toNat + 2 * b.toNat).testBit 1 = b := by decide
    have lt : letter w ((t - T) % w.length) = letter w (t - T) := letter_mod w _ 0
    have e1 := encRow_step h (t := t) (by omega) k
    have e2 := encRow_step h (t := t + d) (by omega) k
    have l2 : letter w (t + d - T) = letter w (t - T) := by
      rw [← lt, ← place t (by omega)]; exact (letter_mod w _ 0).symm
    rw [l2, show t + d + 1 = t + 1 + d by omega] at e2
    have p1 : ((t - T) % w.length + 1) % w.length = (t + 1 - T) % w.length := by
      rw [Nat.mod_add_mod, show t - T + 1 = t + 1 - T by omega]
    rw [(bits _ _).1, (bits _ _).2, lt, ← e1, ← e2, p1, same (t + 1) (by omega), Bool.not_true, Bool.false_or, decide_eq_true_eq] at g
    exact g
  obtain ⟨N, hN, const⟩ := antitone_eventually_const rk (max S F) down
  have per : ∀ t, T ≤ t → evol x (t + d) i = evol x t i := fun t ht => by
    rw [hd]; exact periodic_mul (f := fun t => evol x t i) (periodic_of_reads hw h) q t ht
  have diff : ∀ t, N ≤ t → evol x t i = false →
      xor (evol x t (i + 1)) (evol x (t + d) (i + 1)) = mask.testBit (rk N * w.length + (t - T) % w.length) := by
    intro t ht white
    have g := (check t (by omega)).1
    rw [show letter w ((t - T) % w.length) = letter w (t - T) from letter_mod w _ 0, ← h t (by omega), white, Bool.false_or, beq_iff_eq,
      fits_encRow x i k t 0 (by omega), fits_encRow x i k (t + d) 0 (by omega)] at g
    rw [← const t ht]
    simpa using g
  refine Rule30FiniteMaskedJen.masked_jen hlo hzero i (T := N) (P := d + d) (by omega)
    (fun t ht => by rw [← Nat.add_assoc, per _ (by omega), per t (by omega)]) fun t ht white => ?_
  have one := diff t ht white
  have two := diff (t + d) (by omega) ((per t (by omega)).trans white)
  rw [place t (by omega), ← one, Nat.add_assoc] at two
  revert two
  cases evol x t (i + 1) <;> cases evol x (t + d) (i + 1) <;> cases evol x (t + (d + d)) (i + 1) <;> simp

/-- If the cells on the left follow, no function of the cells `i - b - 1, …, i + b - 1` has an eventually periodic XOR with the cell
`i + b`. -/
theorem not_periodic_of_follows {S : Nat} {b : Nat} {base : List Nat} (hT : T ≤ S)
    (l : ∀ t, S ≤ t → (base.getD ((t - T) % w.length) 0).testBit (encRow x t i (b + 1)) = true) (hb : 1 ≤ b)
    (c : follows w b base = true) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  refine Rule30FarFolds.not_periodic_of_west hlo hzero i ⟨T, w.length, hw, periodic_of_reads hw h⟩ b hb hw
    ⟨S, fun u v hu hv hm _ near => ?_⟩ g hg
  have place : (u - T) % w.length = (v - T) % w.length := by
    have : ∀ u v, T ≤ u → u ≤ v → u % w.length = v % w.length → (u - T) % w.length = (v - T) % w.length := fun u v h1 h2 e => by
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
      rw [show v - T = u - T + w.length * c by omega, Nat.add_mul_mod_self_left]
    rcases Nat.le_total u v with le | le
    · exact this u v (by omega) le hm
    · exact (this v u (by omega) le hm.symm).symm
  have low : encRow x u i (b + 1) % 2 ^ (b - 1) = encRow x v i (b + 1) % 2 ^ (b - 1) := by
    rw [encRow_mod x u i (by omega), encRow_mod x v i (by omega)]
    apply Nat.eq_of_testBit_eq
    intro m
    rw [testBit_encRow, testBit_encRow]
    by_cases hm : m < b - 1
    · rw [near _ (by omega) (by omega)]
    · simp [hm]
  have four (t : Nat) : encRow x t i (b + 1) / 2 ^ (b - 1) < 4 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), show 4 = 2 ^ 2 from rfl, ← Nat.pow_add, show 2 + (b - 1) = b + 1 by omega]
    exact (enc_encRow _ t i).1
  have c := allBelow_spec (allBelow_spec (allBelow_spec c ((u - T) % w.length) (Nat.mod_lt _ hw)) (encRow x u i (b + 1) % 2 ^ (b - 1))
    (Nat.mod_lt _ (Nat.two_pow_pos _))) (encRow x u i (b + 1) / 2 ^ (b - 1) + 4 * (encRow x v i (b + 1) / 2 ^ (b - 1)))
    (by have := four u; have := four v; omega)
  have cu := l u hu
  have cv := l v hv
  rw [← place] at cv
  have fu := four u
  have pack : ∀ m n : Nat, m < 4 → (m + 4 * n) % 4 = m ∧ (m + 4 * n) / 4 = n := fun m n _ => by omega
  have ru : encRow x u i (b + 1) % 2 ^ (b - 1) + 2 ^ (b - 1) *
      ((encRow x u i (b + 1) / 2 ^ (b - 1) + 4 * (encRow x v i (b + 1) / 2 ^ (b - 1))) % 4) = encRow x u i (b + 1) := by
    rw [(pack _ _ fu).1]
    exact Nat.mod_add_div _ _
  have rv : encRow x u i (b + 1) % 2 ^ (b - 1) + 2 ^ (b - 1) *
      ((encRow x u i (b + 1) / 2 ^ (b - 1) + 4 * (encRow x v i (b + 1) / 2 ^ (b - 1))) / 4) = encRow x v i (b + 1) := by
    rw [(pack _ _ fu).2, low]
    exact Nat.mod_add_div _ _
  rw [ru, rv, cu, cv, west_mod, west_mod, west_mod, west_mod] at c
  have at' (t : Nat) (ht : S ≤ t) (a : Nat) (ha : a ≤ b + 1) := (west_eq h a t _ (by omega) ha (enc_encRow (b + 1) t i).1
    fun j hj => fits_encRow x i (b + 1) t j (by omega)).1
  have pu (a : Nat) : west w (b + 1) a (u - T) (encRow x v i (b + 1)) = west w (b + 1) a (v - T) (encRow x v i (b + 1)) := by
    rw [← west_mod, place, west_mod]
  rw [pu, pu, at' u hu b (by omega), at' v hv b (by omega), at' u hu (b + 1) (by omega), at' v hv (b + 1) (by omega)] at c
  simpa using c

/-- If no white diagonal of `K` cells is possible, the same holds for every `b > K`. -/
theorem not_periodic_of_noDiag {S : Nat} {K b : Nat} {base : List Nat} (hT : T ≤ S)
    (l : ∀ t, S ≤ t → (base.getD ((t - T) % w.length) 0).testBit (encRow x t i K) = true) (hb : K < b)
    (c : noDiag w K base = true) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  refine Rule30FarFolds.not_periodic_of_dark hlo hzero i ⟨T, w.length, hw, periodic_of_reads hw h⟩ b (by omega)
    ⟨S, fun u hu n hn d => ?_⟩ g hg
  obtain ⟨m, rfl⟩ : ∃ m, n = m + K := ⟨n - K, by omega⟩
  have c := allBelow_spec (allBelow_spec c ((u + m - T) % w.length) (Nat.mod_lt _ hw)) (encRow x (u + m) i K) (enc_encRow K (u + m) i).1
  rw [l (u + m) (by omega), diag_mod, diag_true h K (u + m) _ (by omega) (Nat.le_refl K) (enc_encRow K _ i).1 (fits_encRow x i K _)
    (fun s hs => ?_) (by simpa [hist, Nat.add_assoc] using d.1)] at c
  · cases c
  · have := d.2 (m + s) (by omega)
    rwa [hist, show m + K - (m + s) = K - s by omega, ← Nat.add_assoc] at this
end

end Ruliology.CellularAutomata.Rule30ShortFolds
