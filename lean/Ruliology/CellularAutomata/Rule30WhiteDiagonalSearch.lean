module

public import Ruliology.CellularAutomata.Rule30HealingBound

/-!
# A search for columns beside an endless white diagonal

Let a left diagonal that starts on column `0` be white for ever. Which words can the column read? The column and the right side determine the left
side (`left = new xor (center or right)`), so the diagonal gives one condition at every even tick. The search follows the last two antidiagonals
and the known nearest cells on the right, tries unknown right cells in both colors, and stops a branch when the diagonal breaks.

* `dead P`: all words of period `P` at once, and all right sides. If it returns `true`, no column of period `P`, not all white, stands beside such a
  diagonal in any history of the line (`whole`; in parts `parts`; for period 14 up to the words of the tile `fourteen`).
* `deadM A B`: all columns, repeating or not, whose white runs have lengths from the set `A` and whose black runs have lengths from the set `B`
  (`deadM_sound`).
* `period_36`: a tile of the plane whose columns have least period 36, with an endless white diagonal. So the periods beside such a diagonal are not
  only the multiples of 14.
-/

@[expose] public noncomputable section

namespace Ruliology.CellularAutomata.Rule30WhiteDiagonalSearch

open Rule30Jen (rule)
open Rule30HealingBound (IsR30Z)

/-! ### The search -/

/-- Evaluates `x` before it is used (for the kernel). -/
def force {α : Type} (x : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) x
theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

/-- One doubling step of the prefix sum. -/
def shx (k x : Nat) : Nat := Nat.xor x (Nat.shiftLeft x k)
def sums32 (x : Nat) : Nat := force (shx 32 x) (shx 64)
def sums16 (x : Nat) : Nat := force (shx 16 x) sums32
def sums8 (x : Nat) : Nat := force (shx 8 x) sums16
def sums4 (x : Nat) : Nat := force (shx 4 x) sums8
def sums2 (x : Nat) : Nat := force (shx 2 x) sums4
/-- Every bit of `sums x` below 128 is the xor of the bits of `x` up to it. -/
def sums (x : Nat) : Nat := force (shx 1 x) sums2

def bit (x i : Nat) : Nat := Nat.land (Nat.shiftRight x i) 1

def ite0 {α : Type} (x : Nat) (a b : α) : α := Nat.rec (motive := fun _ => α) a (fun _ _ => b) x

/-- The next antidiagonal, for the next letter white, before it is cut off. -/
def next (p q a : Nat) : Nat :=
  sums (Nat.shiftLeft (Nat.lor (Nat.mul 2 (Nat.shiftRight (Nat.lor p (Nat.mul 2 q)) 1)) (Nat.lor (bit p 0) (bit a 0))) 1)
def flip (u : Nat) : Nat := Nat.xor u (Nat.sub (Nat.pow 2 128) 1)
/-- The right side after a tick. -/
def east (c a : Nat) : Nat := Nat.xor (Nat.lor (Nat.mul 2 a) c) (Nat.lor a (Nat.shiftRight a 1))
def known (n a : Nat) : Nat := ite0 n 0 (Nat.add (Nat.sub n 1) (bit a (Nat.sub n 1)))

/-! The step is cut into small definitions, so that the kernel never copies a large term. `go` is the rest of the search; `t` is the new tick,
`u` the antidiagonal for a white letter, `n` and `b` the known right cells at the new tick. -/

abbrev Rest := Nat → Nat → Nat → Nat → Nat → Nat → Bool
/-- The antidiagonal of tick `t` for the letter `d`, cut off after `t/2+1` cells. -/
def lettered (u d t : Nat) : Nat := Nat.mod (ite0 d u (flip u)) (Nat.pow 2 (Nat.succ (Nat.div t 2)))
def send (go : Rest) (t p w n b u d : Nat) : Bool := force (lettered u d t) fun y => go t y p w n b
def add (go : Rest) (t p w n b u d : Nat) : Bool := force (Nat.lor w (Nat.shiftLeft d t)) fun w => send go t p w n b u d
/-- The letter that keeps the diagonal white at an even tick; at an odd tick any letter `d`. -/
def fits (u t d : Nat) : Nat := Nat.mul (Nat.sub 1 (Nat.mod t 2)) (Nat.xor d (bit u (Nat.div t 2)))
def known_letter (go : Rest) (t p w n b u d : Nat) : Bool := ite0 (fits u t d) (send go t p w n b u d) true
def wrap (P : Nat) (go : Rest) (t p w n b u : Nat) : Bool := ite0 w true (force (bit w (Nat.mod t P)) (known_letter go t p w n b u))
def new_letter (go : Rest) (t p w n b u : Nat) : Bool :=
  ite0 (Nat.mod t 2) (force (bit u (Nat.div t 2)) (add go t p w n b u)) (and (send go t p w n b u 0) (add go t p w n b u 1))
def tick (P : Nat) (go : Rest) (p w n b u t : Nat) : Bool := ite0 (Nat.sub P t) (wrap P go t p w n b u) (new_letter go t p w n b u)
def tick2 (P : Nat) (go : Rest) (t p w a u n : Nat) : Bool :=
  force (Nat.mod (east (bit p 0) a) (Nat.pow 2 n)) fun b => force (Nat.succ t) (tick P go p w n b u)
def tick1 (P : Nat) (go : Rest) (t p w n a u : Nat) : Bool := force (known n a) (tick2 P go t p w a u)
def reveal (go : Rest) (t p q w n a : Nat) : Bool := and (go t p q w (Nat.succ n) a) (go t p q w (Nat.succ n) (Nat.lor a (Nat.shiftLeft 1 n)))
/-- `0` if the nearest right cells are needed and not known. -/
def missing (P t p n : Nat) : Nat := Nat.add (bit p 0) (Nat.sub (Nat.succ n) (ite0 (Nat.sub (5*P) t) 4 1))
/-- One step of the search: a right cell is tried in both colors, or one tick is made. -/
def step (P : Nat) (go : Rest) (t p q w n a : Nat) : Bool :=
  ite0 (missing P t p n) (reveal go t p q w n a) (force (next p q a) (tick1 P go t p w n a))

/-- `true`: no word of period `P` that goes on from here, except the white one, stands beside a white diagonal, whatever is on the right.
`p`, `q` : the antidiagonals through the column at ticks `t`, `t-1`; `w` : the letters read; `a` : the `n` nearest cells on the right. -/
def dead (P : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ _ _ _ => false) fun _ go => step P go

/-- `s` steps of the search, then `test`. -/
def cut (P : Nat) (test : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (s : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec test (fun _ go => step P go) s
/-- Part `j` of `M` of the search: only the words whose first letters `w` have the remainder `j` (the first letter is white). -/
def part (P M s j : Nat) : Bool :=
  cut P (fun t p q w n a => ite0 (Nat.xor (Nat.mod (Nat.div w 2) M) j) (dead P 200 t p q w n a) true) s 0 0 0 0 0 0

/-! Prefix sums -/

/-- xor of the bits `k, k-1, …` of `x`, `n` of them. -/
def win (x : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, k => x.testBit k ^^ (match k with | 0 => false | k+1 => win x n k)

theorem win_zero (x n : Nat) : win x (n+1) 0 = x.testBit 0 := by simp [win]
theorem win_succ (x n k : Nat) : win x (n+1) (k+1) = (x.testBit (k+1) ^^ win x n k) := by simp [win]

theorem win_add (x : Nat) : ∀ n m k, win x (n+m) k = (win x n k ^^ (if n ≤ k then win x m (k-n) else false))
  | 0, m, k => by simp [win]
  | n+1, m, 0 => by rw [show n+1+m = (n+m)+1 by omega, win_zero, win_zero]; simp
  | n+1, m, k+1 => by
    rw [show n+1+m = (n+m)+1 by omega, win_succ, win_succ, win_add x n m k]
    by_cases h : n ≤ k
    · simp [h]
    · simp [h]

theorem win_step {x y n : Nat} (h : ∀ k, y.testBit k = win x n k) (k : Nat) :
    (Nat.xor y (Nat.shiftLeft y n)).testBit k = win x (n+n) k := by
  show (y ^^^ (y <<< n)).testBit k = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, win_add, h, h]
  by_cases g : n ≤ k <;> simp [g]

theorem sums_bit (x k : Nat) : (sums x).testBit k = win x 128 k := by
  have h0 : ∀ k, x.testBit k = win x 1 k := fun k => by cases k <;> simp [win]
  simp only [sums, sums2, sums4, sums8, sums16, sums32, force_eq]
  exact win_step (win_step (win_step (win_step (win_step (win_step (win_step h0)))))) k

theorem win_le (x : Nat) : ∀ {n m k}, k < n → k < m → win x n k = win x m k
  | n+1, m+1, 0, _, _ => by rw [win_zero, win_zero]
  | n+1, m+1, k+1, h, g => by rw [win_succ, win_succ, win_le x (n := n) (m := m) (by omega) (by omega)]

theorem sums_zero (x : Nat) : (sums x).testBit 0 = x.testBit 0 := by rw [sums_bit]; exact win_zero _ _
theorem sums_succ (x : Nat) {k : Nat} (h : k + 1 < 128) : (sums x).testBit (k+1) = (x.testBit (k+1) ^^ (sums x).testBit k) := by
  rw [sums_bit, sums_bit, win_succ, win_le x (n := 127) (m := 128) (by omega) (by omega)]

theorem ite0_zero {α : Type} (a b : α) : ite0 0 a b = a := rfl
theorem ite0_pos {α : Type} {x : Nat} (h : 0 < x) (a b : α) : ite0 x a b = b := by cases x with | zero => omega | succ n => rfl
theorem bit_eq (x i : Nat) : bit x i = (x.testBit i).toNat := by
  show (x >>> i) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^i) with h | h <;> simp [h]
theorem ite0_dec {α : Type} (x : Nat) (a b : α) : ite0 x a b = if x = 0 then a else b := by cases x <;> rfl

theorem next_zero (p q a : Nat) : (next p q a).testBit 0 = false := by
  rw [next, sums_zero]; show (_ <<< 1).testBit 0 = false; simp

theorem next_one (p q a : Nat) : (next p q a).testBit 1 = (p.testBit 0 || a.testBit 0) := by
  rw [next, sums_succ _ (by omega), sums_zero]
  show (((2 * ((p ||| 2*q) >>> 1) ||| (bit p 0 ||| bit a 0)) <<< 1).testBit 1 ^^ (_ <<< 1).testBit 0) = _
  rw [bit_eq, bit_eq]
  simp only [Nat.testBit_shiftLeft, Nat.testBit_or]
  cases p.testBit 0 <;> cases a.testBit 0 <;> simp

theorem next_succ (p q a : Nat) {k : Nat} (h : k + 2 < 128) :
    (next p q a).testBit (k+2) = ((p.testBit (k+1) || q.testBit k) ^^ (next p q a).testBit (k+1)) := by
  rw [next, sums_succ _ h]
  congr 1
  show ((2 * ((p ||| 2*q) >>> 1) ||| (bit p 0 ||| bit a 0)) <<< 1).testBit (k+2) = _
  rw [bit_eq, bit_eq]
  have two : ∀ x, (2*x).testBit (k+1) = x.testBit k := fun x => by rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)]
  have small : ((p.testBit 0).toNat ||| (a.testBit 0).toNat).testBit (k+1) = false := by
    cases p.testBit 0 <;> cases a.testBit 0 <;> simp [Nat.testBit_succ]
  rw [Nat.testBit_shiftLeft, show k+2-1 = k+1 from rfl, Nat.testBit_or, small, two, Nat.testBit_shiftRight, Nat.testBit_or,
    show 1+k = k+1 by omega, two]
  simp

theorem flip_bit (u : Nat) {k : Nat} (h : k < 128) : (flip u).testBit k = !u.testBit k := by
  show (u ^^^ (2^128-1)).testBit k = _
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]; simp [h]

theorem east_testBit (c a j : Nat) (hc : c ≤ 1) : (east c a).testBit j =
    ((if j = 0 then decide (c = 1) else a.testBit (j-1)) ^^ (a.testBit j || a.testBit (j+1))) := by
  show ((2*a ||| c) ^^^ (a ||| (a >>> 1))).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm 1 j]
  congr 1
  cases j with
  | zero => rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp
  | succ j =>
    rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.testBit_succ, show c/2 = 0 by omega]; simp

/-! ### Soundness -/

/-- What the numbers of the search mean for the history `h`. -/
structure Inv (h : Nat → Int → Bool) (P t p q w n a : Nat) : Prop where
  now : ∀ k, k ≤ t/2 → p.testBit k = h (t-k) (-(k:Int))
  old : ∀ k, 2*k+1 ≤ t → q.testBit k = h (t-1-k) (-(k:Int))
  word : ∀ i, i < P → w.testBit i = (decide (i ≤ t) && h i 0)
  near : ∀ j, j < n → a.testBit j = h t ((j:Int)+1)
  rest : ∀ j, n ≤ j → a.testBit j = false

variable {h : Nat → Int → Bool} {P t p q w n a : Nat}

theorem Inv.more (I : Inv h P t p q w n a) : Inv h P t p q w (n+1) (if h t ((n:Int)+1) then a ||| (1 <<< n) else a) := by
  have b : ∀ j, (if h t ((n:Int)+1) then a ||| (1 <<< n) else a).testBit j = (a.testBit j || (decide (j = n) && h t ((n:Int)+1))) := fun j => by
    cases h t ((n:Int)+1)
    · simp
    · simp only [ite_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.and_true]
      congr 1; simp [eq_comm]
  refine ⟨I.now, I.old, I.word, fun j hj => ?_, fun j hj => ?_⟩
  · rw [b]
    by_cases e : j = n
    · subst e; rw [I.rest j (Nat.le_refl j)]; simp
    · rw [I.near j (by omega)]; simp [e]
  · rw [b, I.rest j (by omega)]; simp; omega

theorem Inv.color (I : Inv h P t p q w n a) : p.testBit 0 = h t 0 := I.now 0 (Nat.zero_le _)

theorem Inv.mask (I : Inv h P t p q w n a) (see : h t 0 = true ∨ 0 < n) : (p.testBit 0 || a.testBit 0) = (h t 0 || h t 1) := by
  rw [I.color]
  rcases see with e | e
  · rw [e]; rfl
  · rw [I.near 0 e]; rfl

/-- The next antidiagonal is right, up to the next letter. -/
theorem Inv.next_bit (hh : IsR30Z h) (I : Inv h P t p q w n a) (see : h t 0 = true ∨ 0 < n) (small : t < 250) :
    ∀ k, k ≤ (t+1)/2 → ((next p q a).testBit k ^^ h (t+1) 0) = h (t+1-k) (-(k:Int))
  | 0, _ => by rw [next_zero]; simp
  | 1, _ => by
    rw [next_one, I.mask see, hh t 0]
    show _ = h t (-1)
    simp only [rule, show (0:Int)-1 = -1 from rfl, show (0:Int)+1 = 1 from rfl]
    cases h t (-1) <;> cases h t 0 <;> cases h t 1 <;> rfl
  | k+2, hk => by
    have ih := Inv.next_bit hh I see small (k+1) (by omega)
    have e := hh (t-(k+1)) (-((k+1:Nat):Int))
    rw [next_succ _ _ _ (by omega), I.now (k+1) (by omega), I.old k (by omega), Bool.xor_assoc, ih]
    rw [show t-(k+1)+1 = t+1-(k+1) by omega, show -((k+1:Nat):Int)-1 = -((k+2:Nat):Int) by omega,
      show -((k+1:Nat):Int)+1 = -(k:Int) by omega] at e
    rw [e, show t-1-k = t-(k+1) by omega, show t+1-(k+2) = t-(k+1) by omega]
    simp only [rule]
    cases h (t-(k+1)) (-((k+2:Nat):Int)) <;> cases h (t-(k+1)) (-((k+1:Nat):Int)) <;> cases h (t-(k+1)) (-(k:Int)) <;> rfl

theorem known_le : known n a ≤ n := by
  unfold known; rw [ite0_dec]; split
  · omega
  · show n-1 + bit a (n-1) ≤ n
    rw [bit_eq]; cases a.testBit (n-1) <;> simp <;> omega

theorem known_full (e : known n a = n) (pos : 0 < n) : a.testBit (n-1) = true := by
  unfold known at e; rw [ite0_pos pos] at e
  replace e : n-1 + bit a (n-1) = n := e
  rw [bit_eq] at e; cases c : a.testBit (n-1)
  · rw [c] at e; simp at e; omega
  · rfl

theorem Inv.east_bit (hh : IsR30Z h) (I : Inv h P t p q w n a) {j : Nat} (hj : j < known n a) :
    (east (bit p 0) a).testBit j = h (t+1) ((j:Int)+1) := by
  have le := known_le (n := n) (a := a)
  rw [east_testBit _ _ _ (by rw [bit_eq]; cases p.testBit 0 <;> simp), hh t ((j:Int)+1)]
  have left : (if j = 0 then decide (bit p 0 = 1) else a.testBit (j-1)) = h t ((j:Int)+1-1) := by
    rw [show (j:Int)+1-1 = j by omega]
    split
    · next z => subst z; rw [bit_eq, I.color]; cases e : h t 0 <;> simp_all
    · next z => rw [I.near (j-1) (by omega), show ((j-1:Nat):Int)+1 = j by omega]
  rw [left, I.near j (by omega)]
  simp only [rule]
  by_cases last : j + 1 < n
  · rw [I.near (j+1) last]; rfl
  · have full : known n a = n := by omega
    have one := known_full full (by omega)
    rw [show n-1 = j by omega, I.near j (by omega)] at one
    rw [one]; simp

theorem Inv.tick (hh : IsR30Z h) (I : Inv h P t p q w n a) (see : h t 0 = true ∨ 0 < n) (small : t < 250) {y w' : Nat}
    (hy : ∀ k, k ≤ (t+1)/2 → y.testBit k = ((next p q a).testBit k ^^ h (t+1) 0))
    (hw : ∀ i, i < P → w'.testBit i = (decide (i ≤ t+1) && h i 0)) :
    Inv h P (t+1) y p w' (known n a) (east (bit p 0) a % 2^(known n a)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, hw, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hy k hk]; exact I.next_bit hh see small k hk
  · rw [I.now k (by omega)]; rfl
  · rw [Nat.testBit_mod_two_pow, I.east_bit hh hj]; simp [hj]
  · rw [Nat.testBit_mod_two_pow]; simp; omega

theorem lettered_eq (u d t : Nat) : lettered u d t = (if d = 0 then u else flip u) % 2^(t/2+1) := by
  unfold lettered; rw [ite0_dec]; rfl

theorem step_eq (go : Rest) : step P go t p q w n a =
    if missing P t p n = 0 then go t p q w (n+1) a && go t p q w (n+1) (a ||| (1 <<< n))
    else if P - (t+1) = 0 then
      if w = 0 then true
      else if (1 - (t+1)%2) * (bit w ((t+1)%P) ^^^ bit (next p q a) ((t+1)/2)) = 0 then
        go (t+1) (lettered (next p q a) (bit w ((t+1)%P)) (t+1)) p w (known n a) (east (bit p 0) a % 2^(known n a))
      else true
    else if (t+1)%2 = 0 then
      go (t+1) (lettered (next p q a) (bit (next p q a) ((t+1)/2)) (t+1)) p (w ||| (bit (next p q a) ((t+1)/2) <<< (t+1))) (known n a)
        (east (bit p 0) a % 2^(known n a))
    else go (t+1) (lettered (next p q a) 0 (t+1)) p w (known n a) (east (bit p 0) a % 2^(known n a)) &&
      go (t+1) (lettered (next p q a) 1 (t+1)) p (w ||| (1 <<< (t+1))) (known n a) (east (bit p 0) a % 2^(known n a)) := by
  simp only [step, reveal, tick1, tick2, tick, wrap, known_letter, fits, new_letter, add, send, ite0_dec, force_eq]
  rfl

/-- What the search is about. -/
structure Bad (h : Nat → Int → Bool) (P : Nat) : Prop where
  hist : IsR30Z h
  pos : 0 < P
  per : ∀ s, h (s+P) 0 = h s 0
  black : ∃ s, s < P ∧ h s 0 = true
  white : ∀ k : Nat, h k (-(k:Int)) = false

/-- **One step is sound:** the history goes on in one of the two next states. -/
theorem descend (B : Bad h P) (small : t < 250) (I : Inv h P t p q w n a) :
    ∃ t' p' q' w' n' a', t' ≤ t+1 ∧ Inv h P t' p' q' w' n' a' ∧ ∀ go, step P go t p q w n a = true → go t' p' q' w' n' a' = true := by
  obtain ⟨hh, hP, per, some_black, white⟩ := B
  have back : ∀ s, h (s % P) 0 = h s 0 := fun s => by
    have : ∀ m r, h (r + P*m) 0 = h r 0 := fun m => by
      induction m with
      | zero => intro r; rfl
      | succ m ih => intro r; rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
    have e := this (s/P) (s%P); rw [Nat.mod_add_div] at e; exact e.symm
  by_cases look : missing P t p n = 0
  · have more := I.more
    cases c : h t ((n:Int)+1) <;> rw [c] at more
    · refine ⟨_, _, _, _, _, _, Nat.le_succ t, more, fun go d => ?_⟩
      rw [step_eq, ite_eq_left look, Bool.and_eq_true] at d; exact d.1
    · refine ⟨_, _, _, _, _, _, Nat.le_succ t, more, fun go d => ?_⟩
      rw [step_eq, ite_eq_left look, Bool.and_eq_true] at d; exact d.2
  have see : h t 0 = true ∨ 0 < n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · left
      have K : 1 ≤ ite0 (5*P-t) 4 1 := by rw [ite0_dec]; split <;> omega
      replace look : ¬ bit p 0 + (n+1 - ite0 (5*P-t) 4 1) = 0 := look
      rw [bit_eq, I.color, e] at look
      cases c : h t 0
      · rw [c] at look; simp at look; omega
      · rfl
    · exact Or.inr e
  generalize hu : next p q a = u at *
  have cells := I.next_bit hh see small
  rw [hu] at cells
  have line : ∀ k, k ≤ (t+1)/2 → (lettered u (h (t+1) 0).toNat (t+1)).testBit k = ((next p q a).testBit k ^^ h (t+1) 0) := fun k hk => by
    rw [lettered_eq, Nat.testBit_mod_two_pow, hu]
    have : k < (t+1)/2+1 := by omega
    cases c : h (t+1) 0
    · simp [this]
    · simp [this, flip_bit u (show k < 128 by omega)]
  have forced : (t+1)%2 = 0 → bit u ((t+1)/2) = (h (t+1) 0).toNat := fun ev => by
    have e := cells ((t+1)/2) (Nat.le_refl _)
    rw [show t+1-(t+1)/2 = (t+1)/2 by omega, white] at e
    rw [bit_eq]; revert e; cases u.testBit ((t+1)/2) <;> cases h (t+1) 0 <;> simp
  have word : ∀ i, i < P → (w ||| ((h (t+1) 0).toNat <<< (t+1))).testBit i = (decide (i ≤ t+1) && h i 0) := fun i hi => by
    rw [Nat.testBit_or, I.word i hi, Nat.testBit_shiftLeft]
    by_cases e : i = t+1
    · subst e; cases h (t+1) 0 <;> simp
    · have a : (i ≤ t+1) = (i ≤ t) := by simp; omega
      simp only [a]
      by_cases g : i ≤ t
      · simp [g] <;> omega
      · have : (h (t+1) 0).toNat.testBit (i-(t+1)) = false := by
          have : i-(t+1) ≠ 0 := by omega
          obtain ⟨m, hm⟩ : ∃ m, i-(t+1) = m+1 := ⟨i-(t+1)-1, by omega⟩
          rw [hm]; cases h (t+1) 0 <;> simp [Nat.testBit_succ]
        simp [g, this]
  by_cases full : P - (t+1) = 0
  · have same : ∀ i, i < P → w.testBit i = (decide (i ≤ t+1) && h i 0) := fun i hi => by
      rw [I.word i hi]; simp [show i ≤ t by omega, show i ≤ t+1 by omega]
    have letter : bit w ((t+1)%P) = (h (t+1) 0).toNat := by
      rw [bit_eq, I.word _ (Nat.mod_lt _ hP), back]
      have := Nat.mod_lt (t+1) hP
      simp [show (t+1)%P ≤ t by omega]
    have two : ¬ w = 0 := fun z => by
      obtain ⟨s, hs, b⟩ := some_black
      have := I.word s hs
      rw [z, b] at this; simp at this; omega
    have good : (1 - (t+1)%2) * (bit w ((t+1)%P) ^^^ bit u ((t+1)/2)) = 0 := by
      by_cases ev : (t+1)%2 = 0
      · rw [letter, forced ev, Nat.xor_self, Nat.mul_zero]
      · rw [show 1 - (t+1)%2 = 0 by omega, Nat.zero_mul]
    refine ⟨_, _, _, _, _, _, Nat.le_refl _, I.tick hh see small line same, fun go d => ?_⟩
    rw [step_eq, hu, ite_eq_right look, ite_eq_left full, ite_eq_right two, ite_eq_left good, letter] at d; exact d
  · refine ⟨_, _, _, _, _, _, Nat.le_refl _, I.tick hh see small line word, fun go d => ?_⟩
    rw [step_eq, hu, ite_eq_right look, ite_eq_right full] at d
    by_cases ev : (t+1)%2 = 0
    · rw [ite_eq_left ev, forced ev] at d; exact d
    · rw [ite_eq_right ev, Bool.and_eq_true] at d
      cases c : h (t+1) 0
      · simpa using d.1
      · exact d.2

/-- **The search is sound.** -/
theorem dead_sound (B : Bad h P) : ∀ f t p q w n a, t + f ≤ 240 → Inv h P t p q w n a → dead P f t p q w n a = true → False := by
  intro f
  induction f with
  | zero => intro t p q w n a _ _ d; cases d
  | succ f ih =>
    intro t p q w n a le I d
    obtain ⟨t', p', q', w', n', a', ht, I', next⟩ := descend B (by omega) I
    exact ih _ _ _ _ _ _ (by omega) I' (next _ d)

/-- After `s` steps the history is in a state that every `test` had to pass. -/
theorem cut_sound (B : Bad h P) : ∀ s t p q w n a, t + s ≤ 240 → Inv h P t p q w n a →
    ∃ t' p' q' w' n' a', t' ≤ t+s ∧ Inv h P t' p' q' w' n' a' ∧ ∀ test, cut P test s t p q w n a = true → test t' p' q' w' n' a' = true := by
  intro s
  induction s with
  | zero => intro t p q w n a _ I; exact ⟨t, p, q, w, n, a, Nat.le_refl _, I, fun _ d => d⟩
  | succ s ih =>
    intro t p q w n a le I
    obtain ⟨t', p', q', w', n', a', ht, I', next⟩ := descend B (by omega) I
    obtain ⟨t'', p'', q'', w'', n'', a'', ht', I'', last⟩ := ih _ _ _ _ _ _ (by omega) I'
    exact ⟨t'', p'', q'', w'', n'', a'', by omega, I'', fun test d => last test (next _ d)⟩

/-- The start of the search. -/
theorem start (h : Nat → Int → Bool) (P : Nat) (c : h 0 0 = false) : Inv h P 0 0 0 0 0 0 := by
  refine ⟨fun k hk => ?_, fun k hk => by omega, fun i hi => ?_, fun j hj => by omega, fun j _ => by simp⟩
  · obtain rfl : k = 0 := by omega
    simp [c]
  · by_cases e : i = 0
    · subst e; simp [c]
    · simp; intro; omega

/-- No column that repeats a word of period `P`, not all white, stands beside an endless white diagonal, if the search says so. -/
theorem whole {P : Nat} (ok : dead P 240 0 0 0 0 0 0 = true) (h : Nat → Int → Bool) : ¬ Bad h P := fun B =>
  dead_sound B 240 0 0 0 0 0 0 (by omega) (start h P (B.white 0)) ok

/-- The same from the parts of the search. -/
theorem parts {P M s : Nat} (hs : s ≤ 40) (hM : 0 < M) (ok : ∀ j, j < M → part P M s j = true) (h : Nat → Int → Bool) : ¬ Bad h P := fun B => by
  obtain ⟨t, p, q, w, n, a, ht, I, pass⟩ := cut_sound B s 0 0 0 0 0 0 (by omega) (start h P (B.white 0))
  have e := pass _ (ok (w/2 % M) (Nat.mod_lt _ hM))
  have z : Nat.xor (Nat.mod (Nat.div w 2) M) (w/2 % M) = 0 := Nat.xor_self _
  rw [z] at e
  exact dead_sound B 200 t p q w n a (by omega) I e
/-! ### Period 14 -/

/-- The four words of the tile, read from its white diagonals, as numbers: bit `i` is the letter `i`. -/
def tileCodes : List Nat := [14870, 2932, 10022, 4942]
/-- The same words as lists: `01101000010111`, `00101110110100`, `01100100111001`, `01110010110010`. -/
def tiles : List (List Bool) := tileCodes.map fun c => (List.range 14).map c.testBit

theorem tiles_eq : tiles.map (fun w => w.map Bool.toNat) = [[0,1,1,0,1,0,0,0,0,1,0,1,1,1], [0,0,1,0,1,1,1,0,1,1,0,1,0,0],
    [0,1,1,0,0,1,0,0,1,1,1,0,0,1], [0,1,1,1,0,0,1,0,1,1,0,0,1,0]] := by decide

/-- After `s` steps all 14 letters are read, and `w` is a word of the tile or it dies. -/
def left14 (M s j : Nat) : Bool :=
  cut 14 (fun t p q w n a => ite0 (Nat.sub 13 t) (ite0 (Nat.xor (Nat.mod (Nat.div w 2) M) j)
    (ite0 (Nat.mul (Nat.mul (Nat.xor w 14870) (Nat.xor w 2932)) (Nat.mul (Nat.xor w 10022) (Nat.xor w 4942))) true
      (dead 14 200 t p q w n a)) true) false) s 0 0 0 0 0 0

theorem xor_zero {x y : Nat} : x ^^^ y = 0 ↔ x = y := by
  refine ⟨fun e => Nat.eq_of_testBit_eq fun i => ?_, fun e => by rw [e, Nat.xor_self]⟩
  have b : (x ^^^ y).testBit i = false := by rw [e, Nat.zero_testBit]
  rw [Nat.testBit_xor] at b
  revert b; cases x.testBit i <;> cases y.testBit i <;> simp

theorem fourteen {M s : Nat} (hs : s ≤ 40) (hM : 0 < M) (ok : ∀ j, j < M → left14 M s j = true) {h : Nat → Int → Bool} (B : Bad h 14) :
    ∃ w ∈ tiles, ∀ i, i < 14 → h i 0 = w.getD i false := by
  obtain ⟨t, p, q, w, n, a, ht, I, pass⟩ := cut_sound B s 0 0 0 0 0 0 (by omega) (start h 14 (B.white 0))
  have e := pass _ (ok (w/2 % M) (Nat.mod_lt _ hM))
  have z : Nat.xor (Nat.mod (Nat.div w 2) M) (w/2 % M) = 0 := Nat.xor_self _
  rw [z] at e
  simp only [ite0_dec] at e
  split at e
  · next late =>
    have late : 13 ≤ t := by replace late : 13 - t = 0 := late; omega
    have word : ∀ i, i < 14 → h i 0 = w.testBit i := fun i hi => by rw [I.word i hi]; simp; omega
    simp only [ite_true] at e
    split at e
    · next hit =>
      replace hit : (w ^^^ 14870) * (w ^^^ 2932) * ((w ^^^ 10022) * (w ^^^ 4942)) = 0 := hit
      simp only [Nat.mul_eq_zero, xor_zero] at hit
      have mem : w ∈ tileCodes := by simp only [tileCodes, List.mem_cons]; omega
      exact ⟨_, List.mem_map_of_mem mem, fun i hi => by rw [word i hi]; simp [List.getD, hi]⟩
    · exact (dead_sound B 200 t p q w n a (by omega) I e).elim
  · cases e
/-! ### A tile with period 36 -/

/-- Cell `(t, p)` of a tile with period 36 in every column: left diagonal `t + p` modulo 36, tick modulo 3. -/
def tile36 (t : Nat) (p : Int) : Bool := Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3 * ((t + p) % 36).toNat + t % 3)

/-- `001011110101011000111111011100000010`. -/
def word36 : List Bool := [false,false,true,false,true,true,true,true,false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,false,false,false,false,true,false]

theorem tile36_rule : IsR30Z tile36 := by
  intro t p
  have key : ∀ d < 36, ∀ s < 3, (Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3 * ((d+2) % 36) + (s+1) % 3)) =
      xor (Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*d+s)) (Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*((d+1) % 36)+s)
          || Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*((d+2) % 36)+s)) := by decide +kernel
  have k := key (((t:Int)+p-1) % 36).toNat (by omega) (t % 3) (by omega)
  unfold tile36
  rw [show (((t:Int)+(p-1)) % 36).toNat = (((t:Int)+p-1) % 36).toNat by omega, show (((t:Int)+p) % 36).toNat = ((((t:Int)+p-1) % 36).toNat+1)
      % 36 by omega,
    show (((t:Int)+(p+1)) % 36).toNat = ((((t:Int)+p-1) % 36).toNat+2) % 36 by omega,
    show ((((t+1:Nat):Int)+p) % 36).toNat = ((((t:Int)+p-1) % 36).toNat+2) % 36 by omega, show (t+1) % 3 = (t % 3 + 1) % 3 by omega]
  exact k

/-- **A repeating column beside an endless white left diagonal need not have a period divisible by 14.** Here it repeats `word36`, whose least period is 36. -/
theorem period_36 : IsR30Z tile36 ∧ (∀ k : Nat, tile36 k (-(k:Int)) = false) ∧ (∀ t, tile36 t 0 = word36.getD (t % 36) false) ∧
    ∀ q, 0 < q → q < 36 → ∃ t < 36, tile36 (t+q) 0 ≠ tile36 t 0 := by
  have least : ∀ q < 36, 0 < q → ∃ t : Fin 36, tile36 (t+q) 0 ≠ tile36 t 0 := by decide +kernel
  refine ⟨tile36_rule, fun k => ?_, fun t => ?_, fun q h0 h => (least q h h0).elim fun t e => ⟨t, t.2, e⟩⟩
  · have key : ∀ s < 3, Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 s = false := by decide +kernel
    unfold tile36; rw [Int.add_right_neg]; simpa using key (k % 3) (by omega)
  · have key : ∀ d < 36, Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*d + d % 3) = word36.getD d false := by decide +kernel
    unfold tile36; have := key (t % 36) (by omega)
    rwa [show ((t:Int)+0) % 36 = ((t % 36 : Nat):Int) by omega, Int.toNat_natCast, show t % 3 = t % 36 % 3 by omega]

/-! ### Run lengths -/

/-! ### Run lengths. A number `A` stands for the allowed lengths: bit `n` for the length `n`, bit `31` for "31 or more". -/

def cap (n : Nat) : Nat := ite0 (Nat.sub 31 n) 31 n
theorem cap_eq (n : Nat) : cap n = min n 31 := by
  unfold cap; rw [ite0_dec]; show (if 31 - n = 0 then 31 else n) = _; split <;> omega

/-- One step of the search with run lengths: `r` is the length of the present run (at most 31). -/
def stepM (A B : Nat) (go : Rest) (t p q r n a : Nat) : Bool :=
  ite0 (Nat.mul (Nat.sub 1 (Nat.mod t 2)) (bit p (Nat.div t 2)))
   (ite0 (Nat.add (bit p 0) (Nat.sub (Nat.succ n) (ite0 (Nat.sub 16 t) 4 1)))
     (and (go t p q r (Nat.succ n) a) (go t p q r (Nat.succ n) (Nat.lor a (Nat.shiftLeft 1 n))))
     (force (next p q a) fun u => force (known n a) fun n' => force (Nat.mod (east (bit p 0) a) (Nat.pow 2 n')) fun b =>
      force (Nat.pow 2 (Nat.succ (Nat.div (Nat.succ t) 2))) fun k => force (cap (Nat.succ r)) fun r' =>
      ite0 (bit p 0)
       (and (ite0 (Nat.shiftRight A r') true (force (Nat.mod u k) fun y => go (Nat.succ t) y p r' n' b))
         (ite0 (bit A r) true (force (Nat.mod (flip u) k) fun y => go (Nat.succ t) y p 1 n' b)))
       (and (ite0 (bit B r) true (force (Nat.mod u k) fun y => go (Nat.succ t) y p 1 n' b))
         (ite0 (Nat.shiftRight B r') true (force (Nat.mod (flip u) k) fun y => go (Nat.succ t) y p r' n' b)))))
   true

def deadM (A B : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ _ _ _ => false) fun _ go => stepM A B go

/-- The runs of column `0` have allowed lengths; `R t` is the length up to tick `t` of the run there. -/
structure Legal (h : Nat → Int → Bool) (A B : Nat) (R : Nat → Nat) : Prop where
  same : ∀ t, h (t+1) 0 = h t 0 → R (t+1) = R t + 1 ∧ (if h t 0 then B else A) >>> cap (R t + 1) ≠ 0
  turn : ∀ t, h (t+1) 0 ≠ h t 0 → R (t+1) = 1 ∧ bit (if h t 0 then B else A) (cap (R t)) = 1

variable {h : Nat → Int → Bool} {A B t p q r n a : Nat} {R : Nat → Nat}

theorem stepM_eq (go : Rest) : stepM A B go t p q r n a =
    if (1 - t%2) * bit p (t/2) = 0 then
      if bit p 0 + (n+1 - ite0 (16-t) 4 1) = 0 then go t p q r (n+1) a && go t p q r (n+1) (a ||| (1 <<< n))
      else if bit p 0 = 0 then
        (if A >>> cap (r+1) = 0 then true else go (t+1) (next p q a % 2^((t+1)/2+1)) p (cap (r+1)) (known n a) (east (bit p 0) a % 2^(known n a))) &&
        (if bit A r = 0 then true else go (t+1) (flip (next p q a) % 2^((t+1)/2+1)) p 1 (known n a) (east (bit p 0) a % 2^(known n a)))
      else
        (if bit B r = 0 then true else go (t+1) (next p q a % 2^((t+1)/2+1)) p 1 (known n a) (east (bit p 0) a % 2^(known n a))) &&
        (if B >>> cap (r+1) = 0 then true else go (t+1) (flip (next p q a) % 2^((t+1)/2+1)) p (cap (r+1)) (known n a) (east (bit p 0)
            a % 2^(known n a)))
    else true := by
  simp only [stepM, ite0_dec, force_eq]
  rfl

theorem deadM_sound (hh : IsR30Z h) (white : ∀ k : Nat, h k (-(k:Int)) = false) (legal : Legal h A B R) :
    ∀ f t p q n a, t + f ≤ 240 → Inv h 0 t p q (cap (R t)) n a → deadM A B f t p q (cap (R t)) n a = true → False := by
  intro f
  induction f with
  | zero => intro t p q n a _ _ d; cases d
  | succ f ih =>
    intro t p q n a le I d
    have one : (1 - t%2) * bit p (t/2) = 0 := by
      rw [bit_eq, I.now (t/2) (Nat.le_refl _)]
      by_cases ev : t % 2 = 0
      · rw [show t - t/2 = t/2 by omega, white]; simp
      · rw [show 1 - t%2 = 0 by omega, Nat.zero_mul]
    replace d : stepM A B (deadM A B f) t p q (cap (R t)) n a = true := d
    rw [stepM_eq, ite_eq_left one] at d
    by_cases look : bit p 0 + (n+1 - ite0 (16-t) 4 1) = 0
    · rw [ite_eq_left look, Bool.and_eq_true] at d
      have more := I.more
      cases c : h t ((n:Int)+1) <;> rw [c] at more
      · exact ih _ _ _ _ _ (by omega) more d.1
      · exact ih _ _ _ _ _ (by omega) more d.2
    rw [ite_eq_right look] at d
    have see : h t 0 = true ∨ 0 < n := by
      rcases Nat.eq_zero_or_pos n with e | e
      · left
        have K : 1 ≤ ite0 (16-t) 4 1 := by rw [ite0_dec]; split <;> omega
        rw [bit_eq, I.color, e] at look
        cases c : h t 0
        · rw [c] at look; simp at look; omega
        · rfl
      · exact Or.inr e
    have y0 : h (t+1) 0 = false → ∀ k, k ≤ (t+1)/2 → (next p q a % 2^((t+1)/2+1)).testBit k = ((next p q a).testBit k ^^ h (t+1) 0)
        := fun c k hk => by
      rw [Nat.testBit_mod_two_pow, c]; simp; omega
    have y1 : h (t+1) 0 = true → ∀ k, k ≤ (t+1)/2 → (flip (next p q a) % 2^((t+1)/2+1)).testBit k = ((next p q a).testBit k ^^ h (t+1) 0)
        := fun c k hk => by
      rw [Nat.testBit_mod_two_pow, flip_bit _ (by omega), c]
      have : k < (t+1)/2+1 := by omega
      simp [this]
    have grow : cap (cap (R t) + 1) = cap (R t + 1) := by simp only [cap_eq]; omega
    have tick : ∀ y w', (∀ k, k ≤ (t+1)/2 → y.testBit k = ((next p q a).testBit k ^^ h (t+1) 0)) →
        Inv h 0 (t+1) y p w' (known n a) (east (bit p 0) a % 2^(known n a)) := fun y w' hy =>
      I.tick hh see (by omega) hy fun i hi => absurd hi (Nat.not_lt_zero _)
    have color : bit p 0 = (h t 0).toNat := by rw [bit_eq, I.color]
    have one1 : cap 1 = 1 := by rw [cap_eq]; rfl
    rw [grow] at d
    cases b : h t 0 <;> cases c : h (t+1) 0
    · obtain ⟨e, z⟩ := legal.same t (by rw [b, c])
      rw [ite_eq_left (by rw [color, b]; rfl), Bool.and_eq_true] at d
      rw [b] at z; replace z : A >>> cap (R t + 1) ≠ 0 := z; have d := d.1; rw [ite_eq_right z, ← e] at d
      exact ih _ _ _ _ _ (by omega) (tick _ _ (y0 c)) d
    · obtain ⟨e, z⟩ := legal.turn t (by rw [b, c]; decide)
      rw [ite_eq_left (by rw [color, b]; rfl), Bool.and_eq_true] at d
      rw [b] at z; replace z : bit A (cap (R t)) = 1 := z; have d := d.2; rw [ite_eq_right (by omega)] at d
      have e' : cap (R (t+1)) = 1 := by rw [e, one1]
      exact ih _ _ _ _ _ (by omega) (tick _ _ (y1 c)) (by rw [e']; exact d)
    · obtain ⟨e, z⟩ := legal.turn t (by rw [b, c]; decide)
      rw [ite_eq_right (by rw [color, b]; decide), Bool.and_eq_true] at d
      rw [b] at z; replace z : bit B (cap (R t)) = 1 := z; have d := d.1; rw [ite_eq_right (by omega)] at d
      have e' : cap (R (t+1)) = 1 := by rw [e, one1]
      exact ih _ _ _ _ _ (by omega) (tick _ _ (y0 c)) (by rw [e']; exact d)
    · obtain ⟨e, z⟩ := legal.same t (by rw [b, c])
      rw [ite_eq_right (by rw [color, b]; decide), Bool.and_eq_true] at d
      rw [b] at z; replace z : B >>> cap (R t + 1) ≠ 0 := z; have d := d.2; rw [ite_eq_right z, ← e] at d
      exact ih _ _ _ _ _ (by omega) (tick _ _ (y1 c)) d

/-- The certificate: from every place in a white run the search ends. -/
def Closed (A B : Nat) : Prop := ∀ r, r < 32 → 0 < r → A >>> r ≠ 0 → deadM A B 240 0 0 0 r 0 0 = true

end Ruliology.CellularAutomata.Rule30WhiteDiagonalSearch
