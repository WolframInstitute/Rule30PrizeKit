module

public import Ruliology.CellularAutomata.Rule30WhiteDiagonalSearch

/-!
# Search for long white diagonals that end beside a repeating column

A history is read back from a tick `u` at which the column is white: `R k j` is the cell `j` places right of the column at tick
`u - k`. Suppose the diagonal `R k k`, `k ≤ K`, is white. Then the cells `0, …, k` of the row `k` are known from those of the row
`k - 1` up to one bit, the cell `k - 1`. `dead P r v` tries both values and compares the letters of the column with the period `P`;
`v` fixes the letters `1, …, r`, so that a search can be split. If every part returns `true`, no such history exists beside a column
of period `P` that has a black letter (`none`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteInflow
open Rule30WhiteDiagonalSearch (force force_eq ite0 ite0_dec)

/-- Six cells of the next row for all values of six cells of this row and two cells of the next one. -/
def table : Nat := 0x9244892492524929134d34e42089a59659669a62279e79c830c29145144a28a30b2cb2cc41038d34d34e38e40f3cf3d05148996596628a25238e38d46185955555565966175d75d871c6a186185a69a71b6db6dc82079d75d75e79e81f7df7e0104ca9a69a72cb2133cf3cc4a28185145146186a071c71e8b2cab1c71c6aaaab2baebaecc30badb6db6ebaec2fbefbf0d340b9e79e42082d030c30f4e38db5d75d76db6e37df7df8f3ce8104107aebaf3befbefc000fbdf7df7efbe03fffffc0
def look (z : Nat) : Nat := Nat.land (Nat.shiftRight table (Nat.mul 6 (Nat.land z 255))) 63
/-- The next row, six cells at a time, without its first two cells. -/
def fill : Nat → Nat → Nat := Nat.rec (fun _ => 0) fun _ rec z =>
  force (look z) fun e => Nat.add e (Nat.mul 64 (rec (Nat.add (Nat.mul 4 (Nat.shiftRight z 8)) (Nat.shiftRight e 4))))
/-- Compares the letter `n` of the column with the word `w`, or adds it. -/
def after (P r v : Nat) (go : Nat → Nat → Nat → Bool) (n w x : Nat) : Bool :=
  force (Nat.land (Nat.shiftRight x n) 1) fun l => ite0 (Nat.sub P n)
    (ite0 (Nat.xor l (Nat.land (Nat.shiftRight w (Nat.mod n P)) 1)) (ite0 w true (go n (Nat.mod x (Nat.pow 2 n)) w)) true)
    (ite0 (Nat.mul (Nat.sub (Nat.succ r) n) (Nat.xor l (Nat.land (Nat.shiftRight v (Nat.pred n)) 1)))
      (go n (Nat.mod x (Nat.pow 2 n)) (Nat.add w (Nat.mul l (Nat.pow 2 n)))) true)
/-- `true`: every branch ends within the given number of steps. Bit `i` of `y` is the cell `n - i` of the row `n`. -/
def dead (P r v : Nat) : Nat → Nat → Nat → Nat → Bool := Nat.rec (fun _ _ _ => false) fun _ go n y w =>
  force y fun y => force w fun w => force (Nat.succ n) fun n' => force (Nat.mul 4 y) fun z => force (Nat.succ (Nat.div n 6)) fun m =>
  and (force (Nat.mul 4 (fill m z)) (after P r v go n' w)) (force (Nat.add 2 (Nat.mul 4 (fill m (Nat.add z 2)))) (after P r v go n' w))

/-! ### The next row -/

/-- The row before a row `y`, from its first two cells. -/
def back (y : Nat) (a b : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | i + 2 => y.testBit i ^^ (back y a b (i + 1) || back y a b i)

theorem back_mod (y : Nat) (a b : Bool) : ∀ i, i < 8 → back y a b i = back (y % 64) a b i
  | 0, _ | 1, _ => rfl
  | i + 2, h => by
    rw [back, back, back_mod y a b (i + 1) (by omega), back_mod y a b i (by omega), show 64 = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow]
    simp [show i < 6 by omega]

theorem back_shift (y : Nat) (a b : Bool) : ∀ i, back (y / 64) (back y a b 6) (back y a b 7) i = back y a b (i + 6)
  | 0 | 1 => rfl
  | i + 2 => by
    show ((y / 2 ^ 6).testBit i ^^ (back (y / 64) _ _ (i + 1) || back (y / 64) _ _ i)) =
      (y.testBit (i + 6) ^^ (back y a b (i + 1 + 6) || back y a b (i + 6)))
    rw [back_shift y a b (i + 1), back_shift y a b i, Nat.testBit_div_two_pow]

theorem look_small : ∀ y, y < 64 → ∀ a b : Bool, look (4 * y + (2 * b.toNat + a.toNat)) < 64 ∧
    look (4 * y + (2 * b.toNat + a.toNat)) / 16 = 2 * (back y a b 7).toNat + (back y a b 6).toNat ∧
    ∀ i, i < 6 → (look (4 * y + (2 * b.toNat + a.toNat))).testBit i = back y a b (i + 2) := by decide +kernel

theorem look_spec (y : Nat) (a b : Bool) : look (4 * y + (2 * b.toNat + a.toNat)) < 64 ∧
    look (4 * y + (2 * b.toNat + a.toNat)) / 16 = 2 * (back y a b 7).toNat + (back y a b 6).toNat ∧
    ∀ i, i < 6 → (look (4 * y + (2 * b.toNat + a.toNat))).testBit i = back y a b (i + 2) := by
  have e : look (4 * y + (2 * b.toNat + a.toNat)) = look (4 * (y % 64) + (2 * b.toNat + a.toNat)) := by
    have land (z : Nat) : Nat.land z 255 = z % 256 := Nat.and_two_pow_sub_one_eq_mod z 8
    unfold look
    rw [land, land]
    have := a.toNat_lt; have := b.toNat_lt
    rw [show (4 * y + (2 * b.toNat + a.toNat)) % 256 = (4 * (y % 64) + (2 * b.toNat + a.toNat)) % 256 by omega]
  have s := look_small (y % 64) (Nat.mod_lt _ (by decide)) a b
  rw [e, back_mod y a b 7 (by omega), back_mod y a b 6 (by omega)]
  exact ⟨s.1, s.2.1, fun i hi => by rw [back_mod y a b (i + 2) (by omega)]; exact s.2.2 i hi⟩

theorem fill_spec : ∀ (m y : Nat) (a b : Bool) (i : Nat), i < 6 * m →
    (fill m (4 * y + (2 * b.toNat + a.toNat))).testBit i = back y a b (i + 2)
  | 0, _, _, _, _, h => by omega
  | m + 1, y, a, b, i, h => by
    obtain ⟨small, carry, low⟩ := look_spec y a b
    have step : fill (m + 1) (4 * y + (2 * b.toNat + a.toNat)) =
        2 ^ 6 * fill m (4 * (y / 64) + (2 * (back y a b 7).toNat + (back y a b 6).toNat)) + look (4 * y + (2 * b.toNat + a.toNat)) := by
      have unfolded (z : Nat) : fill (m + 1) z = force (look z) fun e =>
        Nat.add e (Nat.mul 64 (fill m (Nat.add (Nat.mul 4 (Nat.shiftRight z 8)) (Nat.shiftRight e 4)))) := rfl
      rw [unfolded, force_eq, ← carry]
      have shift (z k : Nat) : Nat.shiftRight z k = z / 2 ^ k := Nat.shiftRight_eq_div_pow z k
      have := a.toNat_lt; have := b.toNat_lt
      rw [shift, shift, show (4 * y + (2 * b.toNat + a.toNat)) / 2 ^ 8 = y / 64 by omega, Nat.add_comm (2 ^ 6 * _)]
      rfl
    rw [step, Nat.testBit_two_pow_mul_add _ small]
    split
    · next h6 => exact low i h6
    · next h6 =>
      rw [fill_spec m _ _ _ _ (by omega), back_shift]
      congr 1; omega

/-! ### Soundness -/

/-- Cells right of a column, read back from a tick at which it is white, with a white diagonal of length `K`. -/
structure Hist (R : Nat → Nat → Bool) (K P : Nat) : Prop where
  step : ∀ k, k < K → ∀ j, R k (j + 1) = (R (k + 1) j ^^ (R (k + 1) (j + 1) || R (k + 1) (j + 2)))
  white : ∀ k, k ≤ K → R k k = false
  period : ∀ k, k + P ≤ K → R (k + P) 0 = R k 0
  letter : ∃ k, k < P ∧ R k 0 = true

/-- What the numbers of the search mean. -/
structure Inv (R : Nat → Nat → Bool) (P n y w : Nat) : Prop where
  row : ∀ i, i < n → y.testBit i = R n (n - i)
  word : ∀ k, w.testBit k = (decide (k < P ∧ k ≤ n) && R k 0)

variable {R : Nat → Nat → Bool} {K P r v : Nat}

theorem Hist.row (H : Hist R K P) {n y w : Nat} (I : Inv R P n y w) (hn : n < K) :
    ∀ i, i ≤ n + 1 → R (n + 1) (n + 1 - i) = back y false (R (n + 1) n) i
  | 0, _ => H.white (n + 1) hn
  | 1, _ => rfl
  | i + 2, h => by
    have s := H.step n hn (n - 1 - i)
    rw [show n - 1 - i + 1 = n - i by omega, show n - 1 - i + 2 = n + 1 - i by omega, ← I.row i (by omega)] at s
    rw [back, ← H.row I hn (i + 1) (by omega), ← H.row I hn i (by omega), show n + 1 - (i + 2) = n - 1 - i by omega,
      show n + 1 - (i + 1) = n - i by omega, s]
    simp

theorem period_mod (H : Hist R K P) (hP : 0 < P) : ∀ k, k ≤ K → R k 0 = R (k % P) 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h : k < P
    · rw [Nat.mod_eq_of_lt h]
    · have e := H.period (k - P) (by omega)
      rw [show k - P + P = k by omega] at e
      rw [e, ih (k - P) (by omega) (by omega), ← Nat.mod_eq_sub_mod (by omega)]

theorem bit_land (x n : Nat) : Nat.land (Nat.shiftRight x n) 1 = (x.testBit n).toNat := Rule30WhiteDiagonalSearch.bit_eq x n

theorem after_sound (H : Hist R K P) (hP : 0 < P) (hv : ∀ k, k < r → v.testBit k = R (k + 1) 0) {go : Nat → Nat → Nat → Bool}
    {n w x : Nat} (hn : n + 1 ≤ K) (row : ∀ i, i ≤ n + 1 → x.testBit i = R (n + 1) (n + 1 - i))
    (word : ∀ k, w.testBit k = (decide (k < P ∧ k ≤ n) && R k 0)) (ok : after P r v go (n + 1) w x = true) :
    ∃ y' w', Inv R P (n + 1) y' w' ∧ go (n + 1) y' w' = true := by
  have cut : ∀ i, i < n + 1 → (Nat.mod x (Nat.pow 2 (n + 1))).testBit i = R (n + 1) (n + 1 - i) := fun i hi => by
    show (x % 2 ^ (n + 1)).testBit i = _
    rw [Nat.testBit_mod_two_pow, row i (by omega)]; simp [hi]
  have top : x.testBit (n + 1) = R (n + 1) 0 := by rw [row _ (Nat.le_refl _), Nat.sub_self]
  have same (a b : Bool) : Nat.xor a.toNat b.toNat = 0 ↔ a = b := by cases a <;> cases b <;> decide
  unfold after at ok
  rw [force_eq, bit_land, top, ite0_dec] at ok
  by_cases hp : Nat.sub P (n + 1) = 0
  · have hp' : P ≤ n + 1 := by have : P - (n + 1) = 0 := hp; omega
    have old : ∀ k, k < P → w.testBit k = R k 0 := fun k hk => by rw [word k]; simp [hk, show k ≤ n by omega]
    have letter : Nat.xor (R (n + 1) 0).toNat (Nat.land (Nat.shiftRight w (Nat.mod (n + 1) P)) 1) = 0 := by
      rw [bit_land, same, period_mod H hP (n + 1) hn]; exact (old _ (Nat.mod_lt _ hP)).symm
    have black : w ≠ 0 := fun e => by
      obtain ⟨k, hk, b⟩ := H.letter
      rw [← old k hk, e, Nat.zero_testBit] at b; cases b
    rw [ite_eq_left hp, ite0_dec, ite_eq_left letter, ite0_dec, ite_eq_right black] at ok
    exact ⟨_, _, ⟨cut, fun k => by
      rw [word k]; congr 1; simp only [decide_eq_decide]; omega⟩, ok⟩
  · have hp' : n + 1 < P := by have : ¬ P - (n + 1) = 0 := hp; omega
    have fits : Nat.mul (Nat.sub (Nat.succ r) (n + 1))
        (Nat.xor (R (n + 1) 0).toNat (Nat.land (Nat.shiftRight v (Nat.pred (n + 1))) 1)) = 0 := by
      show (r + 1 - (n + 1)) * _ = 0
      by_cases hr : n < r
      · rw [Nat.pred_succ, bit_land, (same _ _).2 (hv n hr).symm, Nat.mul_zero]
      · rw [show r + 1 - (n + 1) = 0 by omega, Nat.zero_mul]
    have small : w < 2 ^ (n + 1) := Nat.lt_pow_two_of_testBit _ fun k hk => by
      rw [word k]; simp; omega
    rw [ite_eq_right hp, ite0_dec, ite_eq_left fits] at ok
    refine ⟨_, _, ⟨cut, fun k => ?_⟩, ok⟩
    show (w + (R (n + 1) 0).toNat * 2 ^ (n + 1)).testBit k = _
    rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ small]
    split
    · rw [word k]; congr 1; simp only [decide_eq_decide]; omega
    · by_cases e : k = n + 1
      · rw [e, Nat.sub_self]; cases R (n + 1) 0 <;> simp [hp']
      · obtain ⟨d, hd⟩ : ∃ d, k - (n + 1) = d + 1 := ⟨k - (n + 1) - 1, by omega⟩
        rw [hd]; simp only [show ¬ (k < P ∧ k ≤ n + 1) by omega, decide_false, Bool.false_and]
        cases R (n + 1) 0 <;> simp [Nat.testBit_succ]

theorem dead_sound (H : Hist R K P) (hP : 0 < P) (hv : ∀ k, k < r → v.testBit k = R (k + 1) 0) : ∀ f n y w, n + f = K →
    Inv R P n y w → dead P r v f n y w = true → False := by
  intro f
  induction f with
  | zero => intro n y w _ _ d; cases d
  | succ f ih =>
    intro n y w hK I d
    have d : (force y fun y => force w fun w => force (Nat.succ n) fun n' => force (Nat.mul 4 y) fun z => force (Nat.succ (Nat.div n 6)) fun m =>
      and (force (Nat.mul 4 (fill m z)) (after P r v (dead P r v f) n' w))
        (force (Nat.add 2 (Nat.mul 4 (fill m (Nat.add z 2)))) (after P r v (dead P r v f) n' w))) = true := d
    simp only [force_eq, Bool.and_eq_true] at d
    have bits (b : Bool) : ∀ i, i ≤ n + 1 → (4 * fill (n / 6 + 1) (4 * y + (2 * b.toNat + false.toNat)) + 2 * b.toNat).testBit i =
        back y false b i := by
      intro i hi
      have := b.toNat_lt
      rw [show 4 = 2 ^ 2 from rfl, Nat.testBit_two_pow_mul_add _ (by omega)]
      match i with
      | 0 | 1 => cases b <;> rfl
      | i + 2 => rw [ite_eq_right (by omega)]; exact fill_spec _ y false b i (by omega)
    have go : ∃ y' w', Inv R P (n + 1) y' w' ∧ dead P r v f (n + 1) y' w' = true := by
      have row := H.row I (by omega)
      cases b : R (n + 1) n
      · rw [b] at row
        exact after_sound H hP hv (by omega) (fun i hi => (bits false i hi).trans (row i hi).symm) I.word d.1
      · rw [b] at row
        refine after_sound H hP hv (by omega) (fun i hi => ?_) I.word d.2
        have := bits true i hi
        rw [Nat.add_comm] at this
        exact this.trans (row i hi).symm
    obtain ⟨y', w', I', d'⟩ := go
    exact ih _ _ _ (by omega) I' d'

theorem start (H : Hist R K P) : Inv R P 0 0 0 := by
  refine ⟨fun i hi => by omega, fun k => ?_⟩
  rw [Nat.zero_testBit]
  by_cases h : k = 0
  · rw [h, H.white 0 (Nat.zero_le _)]; simp
  · simp [h]

/-- If every part of the search returns `true`, no white diagonal of length `K` ends at a white cell of a column of period `P` that
has a black letter. -/
theorem none (hP : 0 < P) (r : Nat) (ok : ∀ v, v < 2 ^ r → dead P r v K 0 0 0 = true) (R : Nat → Nat → Bool) : ¬ Hist R K P := fun H => by
  have word : ∀ r, ∃ v, v < 2 ^ r ∧ ∀ k, k < r → v.testBit k = R (k + 1) 0 := by
    intro r
    induction r with
    | zero => exact ⟨0, by decide, fun k hk => by omega⟩
    | succ r ih =>
      obtain ⟨v, hv, h⟩ := ih
      refine ⟨2 ^ r * (R (r + 1) 0).toNat + v, ?_, fun k hk => ?_⟩
      · have := (R (r + 1) 0).toNat_lt
        rw [Nat.pow_succ]
        cases R (r + 1) 0 <;> simp <;> omega
      · rw [Nat.testBit_two_pow_mul_add _ hv]
        split
        · next e => exact h k e
        · next e => obtain rfl : k = r := by omega
                    rw [Nat.sub_self]; cases R (k + 1) 0 <;> rfl
  obtain ⟨v, hv, h⟩ := word r
  exact dead_sound H hP h K 0 0 0 (by omega) (start H) (ok v hv)

end Ruliology.CellularAutomata.Rule30WhiteInflow
